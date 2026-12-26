use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use crate::common::error::Res;
use crate::storage::btree;
use crate::storage::block::{BlockManager, BlockManagerStats};
use crate::storage::cache::is_virtual_page_id;
use crate::storage::smgr::INVALID_PAGE_ID;

#[derive(Clone, Copy, Debug)]
pub struct TransactionManagerStats {
  // Current transaction count.
  pub txn_count: usize,
  // Whether there is an active/open transaction.
  pub has_active_txn: bool,
  // Underlying block manager stats.
  pub mngr_stats: BlockManagerStats,
}

// Transaction manager.
// Used as a wrapper on block manager to handle transactions.
// All locks should be implemented here.
pub struct TransactionManager {
  counter: usize, // transaction counter
  mngr: Rc<RefCell<dyn BlockManager>>, // block manager for transaction
  // Current active transaction.
  // We only allow one transaction at the time for now.
  curr_txn: Option<TransactionRef>,
}

impl TransactionManager {
  // Creates a new transaction manager.
  pub fn new(mngr: Rc<RefCell<dyn BlockManager>>) -> Self {
    Self {
      counter: 1,
      mngr: mngr,
      curr_txn: None,
    }
  }

  // Returns the statistics of the transaction manager.
  pub fn stats(&self) -> TransactionManagerStats {
    TransactionManagerStats {
      txn_count: self.counter - 1,
      has_active_txn: self.curr_txn.is_some(),
      mngr_stats: self.mngr.borrow().stats(),
    }
  }

  // Starts a new transaction and runs any operations within it.
  // When auto_commit is enabled, commits by the end of the function.
  pub fn with_txn<F, T>(&mut self, auto_commit: bool, func: F) -> Res<T>
      where F: Fn(TransactionRef) -> T, {
    let txn = self.create_txn()?;
    let res = func(txn.clone());
    // Roll back all of the changes if they have not been explicitly committed.
    if !txn.borrow().is_finalised() {
      if auto_commit {
        txn.borrow_mut().commit();
      } else {
        txn.borrow_mut().rollback();
      }
    }
    self.curr_txn = None;
    Ok(res)
  }

  // Creates a new transaction.
  fn create_txn(&mut self) -> Res<TransactionRef> {
    match &self.curr_txn {
      Some(txn) => Err(internal_err!("Transaction {} is active", txn.borrow().id())),
      None => {
        let txn = Transaction {
          id: self.counter,
          mngr: self.mngr.clone(),
          active_sets: HashMap::new(),
          is_finalised: false,
          is_modified: false
        };
        self.counter += 1;

        let txn_ref = Rc::new(RefCell::new(txn));
        self.curr_txn = Some(txn_ref.clone());
        Ok(txn_ref)
      },
    }
  }
}

// State enum for sets.
#[derive(Clone, Copy, Debug, PartialEq)]
enum State {
  Clean,
  Modified,
  Deleted,
}

// Merges state to return the modified one if available.
// Used to determine if we need to commit changes.
#[inline]
fn merge_state(state1: State, state2: State) -> State {
  match (state1, state2) {
    (State::Clean, _) => state2,
    (_, State::Clean) => state1,
    (State::Deleted, _) => state1,
    (_, State::Deleted) => state2,
    _ => state1, // both states are Modified
  }
}

// Returns true if we consider the state to be data changing.
#[inline]
fn is_state_modified(state: State) -> bool {
  state == State::Modified || state == State::Deleted
}

// Alias for a reference counted transaction, easier to work with.
pub type TransactionRef = Rc<RefCell<Transaction>>;

// Transaction for working with sets.
pub struct Transaction {
  id: usize,
  mngr: Rc<RefCell<dyn BlockManager>>, // shared mutability
  active_sets: HashMap<Vec<u8>, (u32, State)>, // mapping of the set id to page id + state
  is_finalised: bool, // whether or not transaction has been committed or rolled back
  is_modified: bool, // whether or not we require commit/rollback
}

impl Transaction {
  // Returns transaction id.
  #[inline]
  pub fn id(&self) -> usize {
    self.id
  }

  // Returns true if the transaction has been finalised.
  // In other words, if we can/cannot perform any operations on the transaction anymore.
  #[inline]
  pub fn is_finalised(&self) -> bool {
    self.is_finalised
  }

  // Returns true if the transaction has made modifications, i.e. read-only or not.
  #[inline]
  pub fn is_modified(&self) -> bool {
    self.is_modified
  }

  // Commits all of the tables updated in the transaction.
  // If nothing was changed in the transaction, we skip commit and sync.
  pub fn commit(&mut self) {
    self.assert_not_finalised();

    // If the transaction is read-only, no checks are required.
    if self.is_modified {
      // 1. Commit all of the written pages.
      let vid_to_pid = self.mngr.borrow_mut().commit();

      // 2. Resolve root page id.
      let mut root = self.get_root_page();
      for (identifier, &(page_id, state)) in &self.active_sets {
        match state {
          State::Clean => {
            // Do nothing, the page was not modified.
          },
          State::Modified => {
            let pid = if is_virtual_page_id(page_id) {
              // The page is a virtual page.
              *vid_to_pid.get(&page_id)
                .expect(
                  &format!("Set {} (root {}) could not be resolved", hex!(identifier), page_id)
                )
            } else {
              page_id // physical page, no need to resolve it
            };
            root = btree::put(root, identifier, &u32_u8!(pid), &mut *self.mngr.borrow_mut());
          },
          State::Deleted => {
            assert_eq!(
              page_id,
              INVALID_PAGE_ID,
              "Set {} (root {}) data was not deleted", hex!(identifier), page_id
            );
            // The set must have been deleted or was never created on disk.
            root = btree::del(root, identifier, &mut *self.mngr.borrow_mut());
          },
        }
      }

      // 3. Update the root tree + commit.
      let vid_to_pid = self.mngr.borrow_mut().commit();
      let root = match root {
        vid if is_virtual_page_id(vid) =>
          *vid_to_pid.get(&vid)
            .expect(&format!("Root page (vid {}) could not be resolved", root)),
        pid => pid,
      };

      // 4. Sync storage manager.
      self.set_root_page(root);
      self.mngr.borrow_mut().get_mngr_mut().sync();
    }
    self.finalise();
  }

  // Rolls back all of the written tables.
  // If nothing was changed in the transaction, we skip rollback and sync.
  pub fn rollback(&mut self) {
    self.assert_not_finalised();
    if self.is_modified {
      self.mngr.borrow_mut().rollback();
      self.mngr.borrow_mut().get_mngr_mut().sync();
    }
    self.finalise();
  }

  // Panics if the current transaction has been finalised.
  // If the transaction is still active, then it is no-op.
  #[inline]
  fn assert_not_finalised(&self) {
    assert!(!self.is_finalised, "Transaction {} has been finalised", self.id);
  }

  // Updates the root page for the table with the provided identifier.
  #[inline]
  fn update(&mut self, identifier: &[u8], root: u32, new_state: State) {
    match self.active_sets.get_mut(identifier) {
      Some((pid, state)) => {
        *pid = root;
        *state = merge_state(*state, new_state);
      },
      None => {
        self.active_sets.insert(identifier.to_vec(), (root, new_state));
      },
    }
    self.is_modified |= is_state_modified(new_state);
  }

  // Invalidates transaction and clears state.
  // This is used in commit and rollback functions.
  #[inline]
  fn finalise(&mut self) {
    self.is_finalised = true;
    self.is_modified = false;
    self.active_sets.clear();
  }

  // Returns the root page id or INVALID_PAGE_ID if none are set.
  #[inline]
  fn get_root_page(&self) -> u32 {
    self.mngr.borrow().get_mngr().root_page().unwrap_or(INVALID_PAGE_ID)
  }

  // Sets root page in the storage manager.
  #[inline]
  fn set_root_page(&mut self, pid: u32) {
    let root = if pid == INVALID_PAGE_ID { None } else { Some(pid) };
    self.mngr.borrow_mut().get_mngr_mut().update_root_page(root);
  }
}

impl Drop for Transaction {
  fn drop(&mut self) {
    // Check the flag to avoid panic in rollback.
    if !self.is_finalised {
      self.rollback();
    }
  }
}

// Creates a new set with the provided identifier.
// If a set with the identifier already exists, an error is returned.
pub fn create_set(txn: &TransactionRef, identifier: &[u8]) -> Res<Set> {
  txn.borrow().assert_not_finalised();

  // Check if there is such identifier in active sets.
  if let Some(_) = txn.borrow().active_sets.get(identifier) {
    return Err(already_exists_err!("Set {} already exists", hex!(identifier)));
  }

  // Check if we already have such a set in the btree.
  let root = txn.borrow().get_root_page();
  if let Some(_) = btree::get(root, identifier, &mut *txn.borrow_mut().mngr.borrow_mut()) {
    return Err(already_exists_err!("Set {} already exists", hex!(identifier)));
  }

  // The new set has an empty page and is not modified.
  // This allows us to ignore writes when no put or del operations have been done.
  txn.borrow_mut().update(identifier, INVALID_PAGE_ID, State::Clean);

  Ok(Set { identifier: identifier.to_vec(), root: INVALID_PAGE_ID, txn: txn.clone() })
}

// Returns a set for the provided identifier if it exists.
pub fn get_set(txn: &TransactionRef, identifier: &[u8]) -> Option<Set> {
  txn.borrow().assert_not_finalised();

  if let Some(&(root, _)) = txn.borrow().active_sets.get(identifier) {
    return Some(Set { identifier: identifier.to_vec(), root: root, txn: txn.clone() })
  }

  let root = txn.borrow().get_root_page();
  match btree::get(root, identifier, &mut *txn.borrow_mut().mngr.borrow_mut()) {
    Some(buf) => {
      let pid = u8_u32!(&buf[..]);
      Some(Set { identifier: identifier.to_vec(), root: pid, txn: txn.clone() })
    },
    None => None,
  }
}

// Drops set so it is no longer accessible, all of the data is also deleted.
// No-op if no such set exists.
pub fn drop_set(txn: &TransactionRef, mut set: Set) {
  set.truncate();
  txn.borrow_mut().update(&set.identifier, set.root, State::Deleted);
}

// Returns the next object id (monotonically increasing u64 value).
#[inline]
pub fn next_object_id(txn: &TransactionRef) -> u64 {
  txn.borrow_mut().mngr.borrow_mut().get_mngr_mut().next_id()
}

// A high-level wrapper on btree module.
// Has a unique identifier and the root page and is associated with a transaction.
pub struct Set {
  identifier: Vec<u8>,
  root: u32,
  txn: TransactionRef,
}

impl Set {
  // Returns true if the key exists, false otherwise.
  pub fn exists(&self, key: &[u8]) -> bool {
    self.txn.borrow().assert_not_finalised();
    let txn = self.txn.borrow_mut();
    let res = btree::exists(self.root, key, &mut *txn.mngr.borrow_mut());
    // The operation is read-only, no need to update the entry.
    res
  }

  // Returns value for the key if exists.
  pub fn get(&self, key: &[u8]) -> Option<Vec<u8>> {
    self.txn.borrow().assert_not_finalised();
    let txn = self.txn.borrow_mut();
    let res = btree::get(self.root, key, &mut *txn.mngr.borrow_mut());
    // The operation is read-only, no need to update the entry.
    res
  }

  // Returns the list of keys and values.
  // `start` and `end` define the range.
  pub fn list(&mut self, start: Option<&[u8]>, end: Option<&[u8]>) -> btree::BTreeIter {
    self.txn.borrow().assert_not_finalised();
    let txn = self.txn.borrow_mut();
    // The operation is read-only, no need to update the entry.
    btree::BTreeIter::new(self.root, start, end, txn.mngr.clone())
  }

  // Inserts key and value into the set.
  pub fn put(&mut self, key: &[u8], value: &[u8]) {
    self.txn.borrow().assert_not_finalised();

    let mut txn = self.txn.borrow_mut();
    let curr_root = self.root;
    self.root = btree::put(curr_root, key, value, &mut *txn.mngr.borrow_mut());

    let new_state = if self.root != curr_root { State::Modified } else { State::Clean };
    txn.update(&self.identifier, self.root, new_state);
  }

  // Deletes key if exists.
  pub fn del(&mut self, key: &[u8]) {
    self.txn.borrow().assert_not_finalised();

    let mut txn = self.txn.borrow_mut();
    let curr_root = self.root;
    self.root = btree::del(curr_root, key, &mut *txn.mngr.borrow_mut());

    let new_state = if self.root != curr_root { State::Modified } else { State::Clean };
    txn.update(&self.identifier, self.root, new_state);
  }

  // Deletes all of the data in the set.
  pub fn truncate(&mut self) {
    self.txn.borrow().assert_not_finalised();

    let mut txn = self.txn.borrow_mut();
    let curr_root = self.root;
    self.root = btree::drop(curr_root, &mut *txn.mngr.borrow_mut());

    assert_eq!(self.root, INVALID_PAGE_ID, "Root must be INVALID_PAGE_ID after truncate");

    let new_state = if self.root != curr_root { State::Modified } else { State::Clean };
    txn.update(&self.identifier, self.root, new_state);
  }

  // Returns btree debug information.
  // Mostly used for testing.
  pub fn btree_debug(&mut self) -> String {
    let mut buf = String::new();
    let txn = self.txn.borrow_mut();
    btree::btree_debug(&mut buf, self.root, &mut *txn.mngr.borrow_mut());
    buf
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use std::collections::BTreeMap;
  use rand::prelude::*;
  use crate::storage::cache::{NoPageCache, PageCache};
  use crate::storage::smgr::{StorageManager, tests::with_tmp_file};

  fn get_block_mngr() -> Rc<RefCell<dyn BlockManager>> {
    let mngr = StorageManager::builder().as_mem(0).with_page_size(256).build();
    Rc::new(RefCell::new(PageCache::new(1 * 1024 * 1024, mngr)))
  }

  // A wrapper for transactions in tests.
  fn with_txn<F>(cache: Rc<RefCell<dyn BlockManager>>, func: F)
      where F: Fn(TransactionRef) {
    let mut mngr = TransactionManager::new(cache);
    mngr.with_txn(/* no auto-commit */ false, func).unwrap();
  }

  // Helper function to check total pages and free pages.
  fn assert_block_mngr(
    cache: Rc<RefCell<dyn BlockManager>>,
    num_pages: usize,
    num_free_pages: usize
  ) {
    assert_eq!(cache.borrow_mut().get_mngr().num_pages(), num_pages, "num_pages");
    assert_eq!(cache.borrow_mut().get_mngr().num_free_pages(), num_free_pages, "num_free_pages");
  }

  #[test]
  fn test_txn_transaction_manager_stats() {
    let cache = get_block_mngr();
    let mut mngr = TransactionManager::new(cache);

    let stats = mngr.stats();
    assert_eq!(stats.txn_count, 0);
    assert!(!stats.has_active_txn);
    assert_eq!(stats.mngr_stats.num_pages, 0);

    mngr.with_txn(false, |txn| {
      let mut set = create_set(&txn, b"abc").unwrap();
      set.put(&[1], &[2]);
      txn.borrow_mut().commit();
    }).unwrap();

    let stats = mngr.stats();
    assert_eq!(stats.txn_count, 1);
    assert!(!stats.has_active_txn);
    assert_eq!(stats.mngr_stats.num_pages, 2);
  }

  #[test]
  fn test_txn_id_increment() {
    let cache = get_block_mngr();
    let mut mngr = TransactionManager::new(cache);

    for i in 1..10 {
      mngr.with_txn(false, |txn| {
        assert_eq!(txn.borrow().id(), i);
      }).unwrap();
    }
  }

  #[test]
  fn test_txn_next_object_id() {
    let cache = get_block_mngr();

    with_txn(cache, |txn| {
      for i in 0..10 {
        assert_eq!(next_object_id(&txn), i);
      }
    });
  }

  #[test]
  fn test_txn_create_set_already_exists() {
    let cache = get_block_mngr();

    with_txn(cache, |txn| {
      assert!(create_set(&txn, b"abc").is_ok());
      // Should return an error.
      assert!(!create_set(&txn, b"abc").is_ok());
    });
  }

  #[test]
  fn test_txn_create_set_already_exists_persistent() {
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let mut set = create_set(&txn, b"abc").unwrap();
      set.put(&[1], &[2]);
      txn.borrow_mut().commit();
    });

    with_txn(cache.clone(), |txn| {
      assert!(!create_set(&txn, b"abc").is_ok());
    });
  }

  #[test]
  fn test_txn_get_set_empty() {
    let cache = get_block_mngr();

    // Set does not exist.
    with_txn(cache.clone(), |txn| {
      assert!(get_set(&txn, b"abc").is_none());
    });

    // Set has been created but not committed yet.
    with_txn(cache.clone(), |txn| {
      create_set(&txn, b"abc").unwrap();
      assert!(get_set(&txn, b"abc").is_some());
    });

    // Set has been created and committed.
    with_txn(cache.clone(), |txn| {
      let mut set = create_set(&txn, b"abc").unwrap();
      set.put(&[1], &[2]);
      txn.borrow_mut().commit();
    });

    with_txn(cache, |txn| {
      assert!(get_set(&txn, b"abc").is_some());
    });
  }

  #[test]
  fn test_txn_commit_empty() {
    let cache = get_block_mngr();
    with_txn(cache, |txn| {
      txn.borrow_mut().commit();
      assert_eq!(txn.borrow().get_root_page(), INVALID_PAGE_ID);
    });
  }

  #[test]
  fn test_txn_commit() {
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let mut t1 = create_set(&txn, b"t1").unwrap();
      let mut t2 = create_set(&txn, b"t2").unwrap();

      t1.put(&[1], &[10]);
      t1.put(&[2], &[20]);

      t2.put(&[8], &[80]);
      t2.put(&[9], &[90]);

      let v = t1.get(&[1]);
      assert_eq!(v, Some(vec![10]));
      assert!(t1.exists(&[1]));

      let v = v.unwrap();
      t2.put(&v, &v);

      assert!(txn.borrow().is_modified());
      txn.borrow_mut().commit();
    });

    // 3 = 1 page for t1, 1 page for t2, 1 page for root.
    assert_block_mngr(cache, 3, 0);
  }

  #[test]
  fn test_txn_commit_ops_order() {
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let mut t1 = create_set(&txn, b"t1").unwrap();

      t1.put(&[1], &[10]);
      assert_eq!(t1.get(&[1]), Some(vec![10])); // should not overwrite Modified state
      assert!(t1.exists(&[1]));

      assert!(txn.borrow().is_modified());
      txn.borrow_mut().commit();
    });

    // 2 = 1 page for t1, 1 page for root.
    assert_block_mngr(cache, 2, 0);
  }


  #[test]
  fn test_txn_commit_put_and_get() {
    // Test verifies that get operations on the existing table don't result in modified pages.
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let mut t = create_set(&txn, b"t").unwrap();
      t.put(&[1], &[10]);

      assert!(txn.borrow().is_modified());
      txn.borrow_mut().commit();
    });

    with_txn(cache.clone(), |txn| {
      let t = get_set(&txn, b"t").unwrap();
      assert_eq!(t.get(&[1]), Some(vec![10]));
      assert!(t.exists(&[1]));

      assert!(!txn.borrow().is_modified());
      txn.borrow_mut().commit();
    });

    // 2 = 1 page for t, 1 page for root.
    assert_block_mngr(cache, 2, 0);
  }

  #[test]
  fn test_txn_commit_multiple_puts() {
    // The test verifies two commits and how the page ids change.
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let mut t = create_set(&txn, b"table").unwrap();
      t.put(&[1], &[10]);

      assert!(txn.borrow().is_modified());
      txn.borrow_mut().commit();
    });

    // 2 = 1 page for table, 1 page for root.
    assert_block_mngr(cache.clone(), 2, 0);

    with_txn(cache.clone(), |txn| {
      let mut t = get_set(&txn, b"table").unwrap();
      t.put(&[2], &[20]);

      assert!(txn.borrow().is_modified());
      txn.borrow_mut().commit();
    });

    // 2 previous pages are empty, so we acquire the other two.
    assert_block_mngr(cache.clone(), 4, 2);

    with_txn(cache.clone(), |txn| {
      let mut t = get_set(&txn, b"table").unwrap();
      t.put(&[3], &[30]);

      assert!(txn.borrow().is_modified());
      txn.borrow_mut().commit();
    });

    // We overwrite the original two pages, the free pages are truncated.
    assert_block_mngr(cache, 2, 0);
  }

  #[test]
  fn test_txn_commit_put_and_del() {
    // Test verifies that get operations on the existing table don't result in modified pages.
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let mut t = create_set(&txn, b"t").unwrap();
      t.put(&[1], &[10]);

      assert!(txn.borrow().is_modified());
      txn.borrow_mut().commit();
    });

    // 2 = 1 page for data + 1 page for root.
    assert_block_mngr(cache.clone(), 2, 0);

    with_txn(cache.clone(), |txn| {
      let mut t = get_set(&txn, b"t").unwrap();
      t.del(&[1]);

      assert!(txn.borrow().is_modified());
      txn.borrow_mut().commit();
    });

    // 3 = 2 free pages + 1 page for root.
    assert_block_mngr(cache, 3, 2);
  }

  #[test]
  fn test_txn_commit_delete_of_non_existent_key() {
    // The test checks for regression when deleting a non-existent key would result in page
    // rewrite. Because we don't modify anything, there is no need to update root pid.
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let mut t = create_set(&txn, b"table").unwrap();
      t.put(&[1], &[10]);

      assert!(txn.borrow().is_modified());
      txn.borrow_mut().commit();
    });

    with_txn(cache.clone(), |txn| {
      let mut t = get_set(&txn, b"table").unwrap();
      t.del(&[2]); // key does not exist in the table

      assert!(!txn.borrow().is_modified());
      txn.borrow_mut().commit();
    });

    // 1 page is for table's btree, 1 page is for root btree.
    // No other pages should be modified.
    assert_block_mngr(cache, 2, 0);
  }

  #[test]
  fn test_txn_commit_list_on_new_table() {
    // We should not create a new table when it is just a list operation.
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let mut t = create_set(&txn, b"table").unwrap();
      assert_eq!(t.list(None, None).next(), None);

      assert!(!txn.borrow().is_modified()); // new trees should not be persisted
      txn.borrow_mut().commit();
    });

    assert_eq!(cache.borrow_mut().get_mngr().root_page(), None);
    assert_eq!(cache.borrow_mut().get_mngr().num_pages(), 0);
    assert_eq!(cache.borrow_mut().get_mngr().num_free_pages(), 0);
  }

  #[test]
  fn test_txn_commit_get_on_new_table() {
    // We should not create a new table when it is just a get operation.
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let t = create_set(&txn, b"table").unwrap();
      assert_eq!(t.get(&[1]), None);
      assert!(!t.exists(&[1]));

      assert!(!txn.borrow().is_modified()); // new trees should not be persisted
      txn.borrow_mut().commit();
    });

    assert_eq!(cache.borrow_mut().get_mngr().root_page(), None);
    assert_eq!(cache.borrow_mut().get_mngr().num_pages(), 0);
    assert_eq!(cache.borrow_mut().get_mngr().num_free_pages(), 0);
  }

  #[test]
  fn test_txn_truncate_commit() {
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let mut t = create_set(&txn, b"table").unwrap();
      t.put(&[1], &[10]);
      t.put(&[2], &[20]);
      t.put(&[3], &[30]);
      txn.borrow_mut().commit();
    });

    // 2 = 1 page for data + 1 page for root.
    assert_block_mngr(cache.clone(), 2, 0);

    with_txn(cache.clone(), |txn| {
      let mut t = get_set(&txn, b"table").unwrap();
      t.truncate();
      txn.borrow_mut().commit();
    });

    // 3 = 2 free pages + 1 page for root.
    assert_block_mngr(cache, 3, 2);
  }

  #[test]
  fn test_txn_truncate_rollback() {
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let mut t = create_set(&txn, b"table").unwrap();
      t.put(&[1], &[10]);
      t.put(&[2], &[20]);
      t.put(&[3], &[30]);
      txn.borrow_mut().commit();
    });

    // 2 = 1 page for data + 1 page for root.
    assert_block_mngr(cache.clone(), 2, 0);

    with_txn(cache.clone(), |txn| {
      let mut t = get_set(&txn, b"table").unwrap();
      t.truncate();
      txn.borrow_mut().rollback();
    });

    // 2 = 1 page for data + 1 page for root.
    assert_block_mngr(cache.clone(), 2, 0);

    with_txn(cache.clone(), |txn| {
      let t = get_set(&txn, b"table").unwrap();
      assert_eq!(t.get(&[1]), Some(vec![10]));
      assert_eq!(t.get(&[2]), Some(vec![20]));
      assert_eq!(t.get(&[3]), Some(vec![30]));

      assert!(t.exists(&[1]));
      assert!(t.exists(&[2]));
      assert!(t.exists(&[3]));
    });
  }

  #[test]
  fn test_txn_drop_commit() {
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let t = create_set(&txn, b"table").unwrap();
      drop_set(&txn, t);
      txn.borrow_mut().commit();
    });

    assert_block_mngr(cache.clone(), 0, 0);

    // Try to insert data into the table and then drop.
    with_txn(cache.clone(), |txn| {
      let mut t = create_set(&txn, b"table").unwrap();
      t.put(&[1], &[10]);
      txn.borrow_mut().commit();
    });

    assert_block_mngr(cache.clone(), 2, 0);

    // Drop should delete all of the pages.
    with_txn(cache.clone(), |txn| {
      let t = get_set(&txn, b"table").unwrap();
      drop_set(&txn, t);
      txn.borrow_mut().commit();
    });

    assert_block_mngr(cache.clone(), 0, 0);
  }

  #[test]
  fn test_txn_drop_rollback() {
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let mut t = create_set(&txn, b"table").unwrap();
      t.put(&[1], &[10]);
      txn.borrow_mut().commit();
    });

    assert_block_mngr(cache.clone(), 2, 0);

    with_txn(cache.clone(), |txn| {
      let t = get_set(&txn, b"table").unwrap();
      drop_set(&txn, t);
      txn.borrow_mut().rollback();
    });

    assert_block_mngr(cache.clone(), 2, 0);
  }

  #[test]
  fn test_txn_rollback_empty() {
    let cache = get_block_mngr();

    with_txn(cache, |txn| {
      assert!(!txn.borrow().is_modified());
      txn.borrow_mut().rollback();
      assert_eq!(txn.borrow().get_root_page(), INVALID_PAGE_ID);
    });
  }

  #[test]
  fn test_txn_rollback_read_only_new_table() {
    let cache = get_block_mngr();

    with_txn(cache.clone(), |txn| {
      let t = create_set(&txn, b"table").unwrap();
      assert_eq!(t.get(&[1]), None);
      assert!(!t.exists(&[1]));

      assert!(!txn.borrow().is_modified());
      txn.borrow_mut().rollback(); // rollback should be a no-op
    });

    assert_eq!(cache.borrow_mut().get_mngr().root_page(), None);
    assert_eq!(cache.borrow_mut().get_mngr().num_pages(), 0);
    assert_eq!(cache.borrow_mut().get_mngr().num_free_pages(), 0);
  }

  #[test]
  fn test_txn_rollback_read_only_existing_table() {
    let cache = get_block_mngr();

    // Test read-only mode for an existing table.
    with_txn(cache.clone(), |txn| {
      let mut t = create_set(&txn, b"table").unwrap();
      t.put(&[1], &[2]);
      txn.borrow_mut().commit();
    });

    with_txn(cache.clone(), |txn| {
      let t = get_set(&txn, b"table").unwrap();
      assert_eq!(t.get(&[2]), None);
      assert!(!t.exists(&[2]));

      assert!(!txn.borrow().is_modified());
      txn.borrow_mut().rollback();
    });

    assert_eq!(cache.borrow_mut().get_mngr().root_page(), Some(1)); // table was stored
    assert_eq!(cache.borrow_mut().get_mngr().num_pages(), 2); // table data + root page
    assert_eq!(cache.borrow_mut().get_mngr().num_free_pages(), 0);
  }

  #[test]
  fn test_txn_rollback_modified() {
    let cache = get_block_mngr();

    // Writes only.
    with_txn(cache.clone(), |txn| {
      let mut t1 = create_set(&txn, b"t1").unwrap();
      t1.put(&[1], &[10]);
      t1.put(&[2], &[20]);

      assert!(txn.borrow().is_modified());
      txn.borrow_mut().rollback();
    });

    assert_eq!(cache.borrow_mut().get_mngr().root_page(), None);
    assert_eq!(cache.borrow_mut().get_mngr().num_pages(), 0);
    assert_eq!(cache.borrow_mut().get_mngr().num_free_pages(), 0);

    // Reads + writes.
    with_txn(cache.clone(), |txn| {
      let mut t1 = create_set(&txn, b"t1").unwrap();
      t1.put(&[1], &[10]);
      assert_eq!(t1.get(&[1]), Some(vec![10]));
      assert!(t1.exists(&[1]));

      assert!(txn.borrow().is_modified());
      txn.borrow_mut().rollback();
    });

    assert_eq!(cache.borrow_mut().get_mngr().root_page(), None);
    assert_eq!(cache.borrow_mut().get_mngr().num_pages(), 0);
    assert_eq!(cache.borrow_mut().get_mngr().num_free_pages(), 0);
  }

  #[test]
  fn test_txn_race() {
    let cache = get_block_mngr();
    let mut mngr = TransactionManager::new(cache);

    let txn1 = mngr.create_txn();
    let txn2 = mngr.create_txn();

    assert!(txn1.is_ok());
    assert!(txn2.is_err());
  }

  #[test]
  fn test_txn_btree_debug() {
    let cache = get_block_mngr();

    with_txn(cache, |txn| {
      let mut t1 = create_set(&txn, b"t1").unwrap();
      assert_eq!(t1.btree_debug(), format!(" ! INVALID PAGE\n"));

      let mut t2 = create_set(&txn, b"t2").unwrap();
      t2.put(&[1], &[2]);
      assert_eq!(t2.btree_debug(), format!(" * 2147483649 | cnt: 1 | min: [1] | max: [1]\n"));

      let mut t3 = create_set(&txn, b"t3").unwrap();
      t3.put(&[1; 128], &[2; 128]);
      assert_eq!(
        t3.btree_debug(),
        format!(
          " * 2147483652 \
          | cnt: 1 \
          | min: [1, 1, 1, 1, 1, 1, 1, 1] trunc. len=128 \
          | max: [1, 1, 1, 1, 1, 1, 1, 1] trunc. len=128\n"
        )
      );
    });
  }

  // Returns block managers to test reads that are interleaved with writes: a cache, a cache that is
  // too small for the data so that pages are evicted, and no cache.
  fn get_read_test_block_mngrs() -> Vec<Rc<RefCell<dyn BlockManager>>> {
    let get_mngr = || StorageManager::builder().as_mem(0).with_page_size(256).build();
    vec![
      Rc::new(RefCell::new(PageCache::new(1 * 1024 * 1024, get_mngr()))),
      Rc::new(RefCell::new(PageCache::new(16 * 256, get_mngr()))),
      Rc::new(RefCell::new(NoPageCache::new(get_mngr()))),
    ]
  }

  // Every 10th value is large and is stored in overflow pages.
  fn read_test_value(i: u32) -> Vec<u8> {
    vec![i as u8; if i % 10 == 0 { 1000 } else { 4 }]
  }

  fn read_test_put(set: &mut Set, range: std::ops::Range<u32>) {
    for i in range {
      set.put(&i.to_be_bytes(), &read_test_value(i));
    }
  }

  // Asserts that the iterator returns the keys and values of the range.
  fn assert_read_test_iter(iter: &mut btree::BTreeIter, range: std::ops::Range<u32>) {
    for i in range {
      let expected = Some((i.to_be_bytes().to_vec(), read_test_value(i)));
      assert_eq!(iter.next(), expected, "key {}", i);
    }
    assert_eq!(iter.next(), None);
  }

  #[test]
  fn test_txn_list_is_a_snapshot() {
    // The data is either committed or written by the same transaction.
    for is_committed in [true, false] {
      for cache in get_read_test_block_mngrs() {
        if is_committed {
          with_txn(cache.clone(), |txn| {
            read_test_put(&mut create_set(&txn, b"table").unwrap(), 0..500);
            txn.borrow_mut().commit();
          });
        }

        with_txn(cache.clone(), |txn| {
          let mut set = if is_committed {
            get_set(&txn, b"table").unwrap()
          } else {
            let mut set = create_set(&txn, b"table").unwrap();
            read_test_put(&mut set, 0..500);
            set
          };

          // Delete each key right after it is returned, and add new ones.
          let mut iter1 = set.list(None, None);
          for i in 0..250u32 {
            assert_eq!(iter1.next(), Some((i.to_be_bytes().to_vec(), read_test_value(i))));
            set.del(&i.to_be_bytes());
            read_test_put(&mut set, 500 + i..501 + i);
          }

          // An iterator that is created later has its own snapshot.
          let mut iter2 = set.list(None, None);
          set.truncate();
          assert_eq!(set.list(None, None).next(), None);

          assert_read_test_iter(&mut iter1, 250..500);
          drop(iter1);
          assert_read_test_iter(&mut iter2, 250..750);
          drop(iter2);

          read_test_put(&mut set, 0..500);
          txn.borrow_mut().commit();
        });

        with_txn(cache.clone(), |txn| {
          let mut set = get_set(&txn, b"table").unwrap();
          assert_read_test_iter(&mut set.list(None, None), 0..500);
        });
      }
    }
  }

  #[test]
  fn test_txn_list_does_not_leak_pages() {
    // Deleting while iterating must leave as many pages in use as deleting without an iterator,
    // including when the iterator is still open at the end of the transaction.
    #[derive(Clone, Copy, Debug)]
    enum Reader { None, Closed, OpenAtEnd }

    for is_commit in [true, false] {
      let mut expected: Vec<usize> = Vec::new();
      for reader in [Reader::None, Reader::Closed, Reader::OpenAtEnd] {
        for (i, cache) in get_read_test_block_mngrs().into_iter().enumerate() {
          with_txn(cache.clone(), |txn| {
            read_test_put(&mut create_set(&txn, b"table").unwrap(), 0..500);
            txn.borrow_mut().commit();
          });

          with_txn(cache.clone(), |txn| {
            let mut set = get_set(&txn, b"table").unwrap();
            let iter = match reader {
              Reader::None => None,
              _ => Some(set.list(None, None)),
            };
            for i in 0..400u32 {
              set.del(&i.to_be_bytes());
            }
            let finish = || if is_commit {
              txn.borrow_mut().commit()
            } else {
              txn.borrow_mut().rollback()
            };
            match reader {
              Reader::OpenAtEnd => { finish(); drop(iter); },
              _ => { drop(iter); finish(); },
            }
          });

          with_txn(cache.clone(), |txn| {
            let mut set = get_set(&txn, b"table").unwrap();
            let start = if is_commit { 400 } else { 0 };
            assert_read_test_iter(&mut set.list(None, None), start..500);
          });

          let mngr = cache.borrow();
          let num_used = mngr.get_mngr().num_pages() - mngr.get_mngr().num_free_pages();
          match reader {
            Reader::None => expected.push(num_used),
            _ => assert_eq!(num_used, expected[i], "{:?}, commit: {}", reader, is_commit),
          }
        }
      }
    }
  }

  #[test]
  fn test_txn_list_is_valid_until_changes_are_finalised() {
    for is_commit in [true, false] {
      for cache in get_read_test_block_mngrs() {
        with_txn(cache.clone(), |txn| {
          read_test_put(&mut create_set(&txn, b"table").unwrap(), 0..100);
          txn.borrow_mut().commit();
        });

        // A read-only transaction does not change any pages.
        let iter = RefCell::new(None);
        with_txn(cache.clone(), |txn| {
          let mut set = get_set(&txn, b"table").unwrap();
          *iter.borrow_mut() = Some((set.list(None, None), set.list(None, None)));
          txn.borrow_mut().commit();
        });
        let (mut iter, mut finished) = iter.into_inner().unwrap();
        assert_read_test_iter(&mut finished, 0..100);
        assert!(iter.is_valid());
        assert!(iter.next().is_some());

        with_txn(cache.clone(), |txn| {
          let mut set = get_set(&txn, b"table").unwrap();
          read_test_put(&mut set, 100..200);
          assert!(iter.is_valid());
          if is_commit {
            txn.borrow_mut().commit();
          } else {
            txn.borrow_mut().rollback();
          }
          assert!(!iter.is_valid());
          // There is nothing left to read.
          assert!(finished.is_valid());
        });
        assert_eq!(finished.next(), None);
      }
    }
  }

  #[test]
  #[should_panic(expected = "Iterator is used after commit or rollback of changes")]
  fn test_txn_list_panics_when_not_valid() {
    with_txn(get_block_mngr(), |txn| {
      let mut set = create_set(&txn, b"table").unwrap();
      read_test_put(&mut set, 0..100);
      let mut iter = set.list(None, None);
      txn.borrow_mut().commit();
      iter.next();
    });
  }

  #[test]
  fn test_txn_rollback_after_storage_is_truncated() {
    for cache in get_read_test_block_mngrs() {
      with_txn(cache.clone(), |txn| {
        read_test_put(&mut create_set(&txn, b"table").unwrap(), 0..500);
        txn.borrow_mut().commit();
      });
      let num_pages = cache.borrow().stats().num_pages;

      // The pages can be used again only after commit, so the first transaction still writes the
      // root page at the end of the storage. The second one moves it, and the storage is truncated.
      for _ in 0..2 {
        with_txn(cache.clone(), |txn| {
          let mut set = get_set(&txn, b"table").unwrap();
          set.put(&[1], &[1]);
          set.truncate();
          txn.borrow_mut().commit();
        });
      }
      assert!(cache.borrow().stats().num_pages < num_pages);

      // Rollback must not restore the pages of the previous transaction.
      with_txn(cache.clone(), |txn| {
        read_test_put(&mut get_set(&txn, b"table").unwrap(), 0..10);
        txn.borrow_mut().rollback();
      });
      with_txn(cache.clone(), |txn| {
        let mut set = get_set(&txn, b"table").unwrap();
        assert_read_test_iter(&mut set.list(None, None), 0..0);
      });
    }
  }

  #[test]
  fn test_txn_rollback_does_not_leak_pages_freed_by_previous_transactions() {
    for cache in get_read_test_block_mngrs() {
      with_txn(cache.clone(), |txn| {
        read_test_put(&mut create_set(&txn, b"table").unwrap(), 0..500);
        txn.borrow_mut().commit();
      });
      // Free many pages, the ones at the start of the storage stay available for reuse.
      with_txn(cache.clone(), |txn| {
        let mut set = get_set(&txn, b"table").unwrap();
        for i in 0..400u32 {
          set.del(&i.to_be_bytes());
        }
        txn.borrow_mut().commit();
      });

      let num_used = || {
        let stats = cache.borrow().stats();
        stats.num_pages - stats.num_free_pages
      };
      let expected = num_used();
      // Every rollback must return the storage to the same state.
      for _ in 0..3 {
        with_txn(cache.clone(), |txn| {
          read_test_put(&mut get_set(&txn, b"table").unwrap(), 0..400);
          txn.borrow_mut().rollback();
        });
        assert_eq!(num_used(), expected);
      }
      with_txn(cache.clone(), |txn| {
        let mut set = get_set(&txn, b"table").unwrap();
        assert_read_test_iter(&mut set.list(None, None), 400..500);
      });
    }
  }

  #[test]
  fn test_txn_rollback_and_list_while_pages_are_reused() {
    for cache in get_read_test_block_mngrs() {
      with_txn(cache.clone(), |txn| {
        read_test_put(&mut create_set(&txn, b"table").unwrap(), 0..500);
        txn.borrow_mut().commit();
      });
      with_txn(cache.clone(), |txn| {
        let mut set = get_set(&txn, b"table").unwrap();
        // The pages of this update are read by the second iterator, and can be reused after that.
        let mut committed = set.list(None, None);
        read_test_put(&mut set, 500..600);
        let mut updated = set.list(None, None);
        for _ in 0..5 {
          for i in 0..600u32 {
            set.put(&i.to_be_bytes(), b"temporary");
          }
        }
        assert_read_test_iter(&mut committed, 0..500);
        assert_read_test_iter(&mut updated, 0..600);
        drop(committed);
        drop(updated);
        for i in 0..600u32 {
          set.del(&i.to_be_bytes());
        }
        txn.borrow_mut().rollback();
      });
      with_txn(cache.clone(), |txn| {
        let mut set = get_set(&txn, b"table").unwrap();
        assert_read_test_iter(&mut set.list(None, None), 0..500);
      });
    }
  }

  //==================
  // Randomized test
  //==================

  // Applies random operations to two sets and to a model of them, and checks that both have the
  // same data: in the reads, in the iterators that are open while the sets change, and after commit
  // and rollback. At the end it checks that no pages have been leaked.
  //
  // The seeds are fixed, so the test is the same in every run. A failure prints the seed, run
  // `random_ops_test(seed, ..)` with that seed only to debug it.

  const RANDOM_SETS: [&[u8]; 2] = [b"set 1", b"set 2"];

  // Expected data of a set.
  type Model = BTreeMap<Vec<u8>, Vec<u8>>;

  // Iterator over a set and the rows that it must still return.
  struct RandomIter {
    actual: btree::BTreeIter,
    expected: std::vec::IntoIter<(Vec<u8>, Vec<u8>)>,
  }

  impl RandomIter {
    // Checks up to `n` of the next rows, or the end of the iterator.
    fn check(&mut self, n: usize, seed: u64) {
      for _ in 0..n {
        let expected = self.expected.next();
        let is_done = expected.is_none();
        assert!(self.actual.next() == expected, "iterator returned a wrong row, seed {}", seed);
        if is_done {
          return;
        }
      }
    }
  }

  // Returns a random key out of `num_keys`. Some of the keys are large and take overflow pages.
  fn random_key(rng: &mut StdRng, num_keys: u32) -> Vec<u8> {
    let id = rng.gen_range(0..num_keys);
    let mut key = id.to_be_bytes().to_vec();
    if id % 7 == 0 {
      key.resize(400, id as u8);
    }
    key
  }

  // Returns a random value. Some of the values are large and take overflow pages.
  fn random_value(rng: &mut StdRng) -> Vec<u8> {
    let len = if rng.gen_bool(0.1) { rng.gen_range(300..1500) } else { rng.gen_range(0..20) };
    vec![rng.gen::<u8>(); len]
  }

  // Applies random operations to the sets and the models in one transaction.
  fn random_ops(txn: &TransactionRef, models: &mut [Model], rng: &mut StdRng, seed: u64) {
    let mut sets: Vec<Set> = RANDOM_SETS.iter()
      .map(|id| get_set(txn, id).unwrap_or_else(|| create_set(txn, id).unwrap()))
      .collect();
    let mut iters: Vec<RandomIter> = Vec::new();
    // A small number of keys updates the same pages many times, a large one builds a deep btree.
    let num_keys = *[20, 200, 1000].choose(rng).unwrap();

    for _ in 0..rng.gen_range(1..400) {
      let i = rng.gen_range(0..sets.len());
      let (set, model) = (&mut sets[i], &mut models[i]);
      let key = random_key(rng, num_keys);
      match rng.gen_range(0..1000) {
        0..=499 => {
          let value = random_value(rng);
          set.put(&key, &value);
          model.insert(key, value);
        },
        500..=849 => {
          set.del(&key);
          model.remove(&key);
        },
        850..=851 => {
          set.truncate();
          model.clear();
        },
        852..=899 => assert!(set.get(&key).as_ref() == model.get(&key), "get, seed {}", seed),
        900..=939 if iters.len() < 4 => {
          let expected: Vec<_> = model.clone().into_iter().collect();
          iters.push(RandomIter {
            actual: set.list(None, None),
            expected: expected.into_iter(),
          });
        },
        940..=979 if !iters.is_empty() => {
          iters.choose_mut(rng).unwrap().check(20, seed);
        },
        980..=999 if !iters.is_empty() => {
          let pos = rng.gen_range(0..iters.len());
          iters.swap_remove(pos);
        },
        _ => {},
      }
    }
    // Some of the iterators are still open at the end of the transaction.
    if rng.gen_bool(0.5) {
      iters.iter_mut().for_each(|iter| iter.check(usize::MAX, seed));
    }
  }

  // Runs random transactions. `open` returns the block manager, it is called again to reopen the
  // storage if `is_disk` is true.
  fn random_ops_test<F>(seed: u64, is_disk: bool, open: F)
      where F: Fn() -> Rc<RefCell<dyn BlockManager>> {
    let mut rng = StdRng::seed_from_u64(seed);
    let mut cache = open();
    let mut committed = vec![Model::new(); RANDOM_SETS.len()];

    for _ in 0..12 {
      let mut mngr = TransactionManager::new(cache.clone());
      let txn = mngr.create_txn().unwrap();
      let mut models = committed.clone();
      random_ops(&txn, &mut models, &mut rng, seed);
      if rng.gen_bool(0.6) {
        txn.borrow_mut().commit();
        committed = models;
      } else {
        txn.borrow_mut().rollback();
      }
      drop(txn);
      drop(mngr);

      if is_disk && rng.gen_bool(0.3) {
        drop(cache); // releases the lock on the file
        cache = open();
      }

      with_txn(cache.clone(), |txn| {
        for (id, model) in RANDOM_SETS.iter().zip(&committed) {
          let actual: Model = match get_set(&txn, id) {
            Some(mut set) => set.list(None, None).collect(),
            None => Model::new(),
          };
          assert!(actual == *model, "wrong data after the transaction, seed {}", seed);
        }
      });
    }

    // Without the sets there must be no pages in use.
    with_txn(cache.clone(), |txn| {
      for id in RANDOM_SETS {
        if let Some(set) = get_set(&txn, id) {
          drop_set(&txn, set);
        }
      }
      txn.borrow_mut().commit();
    });
    let stats = cache.borrow().stats();
    assert_eq!(stats.num_pages, stats.num_free_pages, "leaked pages, seed {}", seed);
  }

  #[test]
  fn test_txn_random_ops_in_memory() {
    for seed in 0..8 {
      for cache in get_read_test_block_mngrs() {
        random_ops_test(seed, false, || cache.clone());
      }
    }
  }

  #[test]
  fn test_txn_random_ops_on_disk() {
    for seed in 0..8 {
      with_tmp_file(|path| {
        random_ops_test(seed, true, || {
          let mngr = StorageManager::builder().as_disk(path).with_page_size(256).build();
          Rc::new(RefCell::new(PageCache::new(16 * 256, mngr)))
        });
      });
    }
  }
}
