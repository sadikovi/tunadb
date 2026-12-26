use std::cmp::Ordering;
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::io::Write;
use std::mem::size_of;
use crate::common::lru::LruCache;
use crate::storage::block::{BlockManager, BlockManagerStats, PageTracker};
use crate::storage::page as pg;
use crate::storage::smgr::{INVALID_PAGE_ID, StorageManager};

//============
// Page cache
//============

// Default memory for page cache.
pub const DEFAULT_PAGE_CACHE_MEM: usize = 128 * 1024 * 1024;
// Max virtual id is 2,147,483,647.
const VID_MASK: u32 = !0x7fffffff;

// Returns true if it is a virtual page id.
#[inline]
pub fn is_virtual_page_id(id: u32) -> bool {
  id != INVALID_PAGE_ID && VID_MASK & id != 0
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum PageInfo {
  // The page is virtual and is fully in memory.
  VirtualMem(u32 /* vid */, usize /* offset within the page cache buffer */, pg::PageType),
  // The page is virtual but the content has been flushed to disk.
  VirtualDisk(u32 /* vid */, u32 /* pid */, pg::PageType),
  // The page is physical, it was committed previously and resides on disk.
  Physical(usize /* offset within the page cache buffer */, pg::PageType),
}

impl PageInfo {
  // A convenient method to return page type for the enum.
  fn page_type(&self) -> pg::PageType {
    match self {
      &PageInfo::VirtualMem(_, _, pg_type) => pg_type,
      &PageInfo::VirtualDisk(_, _, pg_type) => pg_type,
      &PageInfo::Physical(_, pg_type) => pg_type,
    }
  }

  // A convenient method to return virtual page id for the enum.
  fn vid(&self) -> u32 {
    match self {
      &PageInfo::VirtualMem(vid, _, _) => vid,
      &PageInfo::VirtualDisk(vid, _, _) => vid,
      // Physical pages do not have virtual ids.
      &PageInfo::Physical(_, _) => unimplemented!(),
    }
  }
}

// We need to implement special ordering for PageInfo objects.
// This is needed for the priority queue to ensure we commit pages in order in which they are
// created.

impl PartialOrd for PageInfo {
  fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
    Some(self.cmp(other))
  }
}

impl Ord for PageInfo {
  fn cmp(&self, other: &Self) -> Ordering {
    // The heap is a max heap so we need to reverse the order.
    match (self.page_type(), other.page_type()) {
      (pg::PageType::Overflow, pg::PageType::Overflow) => other.vid().cmp(&self.vid()),
      (pg::PageType::Overflow, pg::PageType::Leaf) => Ordering::Greater,
      (pg::PageType::Overflow, pg::PageType::Internal) => Ordering::Greater,
      (pg::PageType::Leaf, pg::PageType::Overflow) => Ordering::Less,
      (pg::PageType::Leaf, pg::PageType::Leaf) => other.vid().cmp(&self.vid()),
      (pg::PageType::Leaf, pg::PageType::Internal) => Ordering::Greater,
      (pg::PageType::Internal, pg::PageType::Overflow) => Ordering::Less,
      (pg::PageType::Internal, pg::PageType::Leaf) => Ordering::Less,
      (pg::PageType::Internal, pg::PageType::Internal) => other.vid().cmp(&self.vid()),
    }
  }
}

// Buffer pool for StorageManager.
pub struct PageCache {
  virtual_page_id: u32, // increment for virtual page ids
  page_size: usize, // page size for fast access
  max_mem: usize, // maximum amount of memory in bytes allowed
  mngr: StorageManager,
  buf: Vec<u8>, // buffer for the cache
  buf_len: usize, // occupied portion of the buffer
  offset_map: HashMap<u32, PageInfo>, // maps page ids to offsets in the buf
  lru: LruCache<u32>, // LRU cache for page ids
  free_offsets: Vec<usize>, // stack of free offsets
  freed_pids: Vec<u32>, // physical pages freed since the last commit or rollback, for rollback
  tracker: PageTracker, // defers freeing of pages that are still being read
  num_cache_hits: usize, // metric
  num_cache_misses: usize, // metric
}

// We have to split the page ids space of u32 into two because we need to maintain virtual ids as
// well as physical page ids in StorageManager. Virtual ids are needed to ensure we don't write
// temporary pages after btree modifications that will be replaced later anyway.
//
// Whenever we need to flush pages backed by virtual ids, we will convert all of the references to
// the corresponding physical ids.

impl PageCache {
  // Creates new page cache.
  pub fn new(max_mem: usize, mngr: StorageManager) -> Self {
    Self {
      virtual_page_id: 1,
      page_size: mngr.page_size(),
      max_mem: max_mem,
      mngr: mngr,
      buf: Vec::new(),
      buf_len: 0,
      offset_map: HashMap::new(),
      lru: LruCache::new(),
      free_offsets: Vec::new(),
      freed_pids: Vec::new(),
      tracker: PageTracker::default(),
      num_cache_hits: 0,
      num_cache_misses: 0,
    }
  }

  // Returns the next virtual id from a counter.
  #[inline]
  fn next_virtual_page_id(&mut self) -> u32 {
    let id = self.virtual_page_id;
    self.virtual_page_id += 1;
    assert!(id < !VID_MASK, "Reached the limit of virtual ids");
    id | VID_MASK
  }

  // Frees the page, there must be no readers that can access it.
  fn free_now(&mut self, id: u32) {
    match self.offset_map.remove(&id) {
      Some(PageInfo::VirtualMem(_, off, _)) => {
        self.free_offsets.push(off);
        self.lru.remove(id);
      },
      Some(PageInfo::VirtualDisk(_, pid, _)) => {
        // The page was written when it was evicted, it is not needed for rollback.
        self.mngr.recycle(pid);
        self.lru.remove(id);
      },
      Some(PageInfo::Physical(off, _)) => {
        self.mngr.mark_as_free(id);
        self.free_offsets.push(off);
        self.lru.remove(id);
        self.freed_pids.push(id);
      },
      None if !is_virtual_page_id(id) => {
        self.mngr.mark_as_free(id);
        self.freed_pids.push(id);
      },
      None => {
        // Virtual pages are expected to always be in the offset map.
        panic!("Attempt to free non-existent virtual page {}", id);
      },
    }
  }

  // Increases capacity of the buffer and returns true if the operation was successful.
  // False means the maximal capacity has been reached.
  fn increase_capacity(&mut self) -> bool {
    let cap = self.buf.capacity();
    if cap >= self.max_mem {
      return false;
    }
    let new_cap = (if cap == 0 { self.page_size } else { cap << 1 }).min(self.max_mem);
    let mut new_buf = Vec::with_capacity(new_cap);
    new_buf.extend_from_slice(&self.buf);
    new_buf.resize(new_cap, 0);
    self.buf = new_buf;
    true
  }

  // Makes room for a page in the cache and returns the start pos to write the bytes.
  // Some of the pages may be evicted.
  fn get_free_offset(&mut self) -> usize {
    match self.free_offsets.pop() {
      Some(off) => {
        // There is an offset available for reuse, return it.
        off
      },
      None => {
        while self.buf_len + self.page_size > self.buf.capacity() {
          if !self.increase_capacity() {
            break;
          }
        }
        if self.buf_len + self.page_size <= self.buf.capacity() {
          // We have space in the buffer, return the offset.
          let off = self.buf_len;
          self.buf_len += self.page_size;
          off
        } else {
          // There is not enough memory in the buffer, we need to evict.
          if let Some(id) = self.lru.evict() {
            match self.offset_map.remove(&id).expect("Evicted page is not in the offset map") {
              PageInfo::VirtualMem(_, off, pg_type) => {
                // Virtual page needs to be written to disk first.
                // We return offset of the virtual page so it can be reused.
                let page = &self.buf[off..off + self.page_size];
                let pid = self.mngr.write_next(page);
                self.offset_map.insert(id, PageInfo::VirtualDisk(id, pid, pg_type));
                off
              },
              PageInfo::VirtualDisk(_, pid, _) => {
                panic!("Virtual page {} was already written to disk (pid {})", id, pid);
              },
              PageInfo::Physical(off, ..) => {
                // A physical page can be evicted safely so simply return the offset.
                off
              },
            }
          } else {
            panic!(
              "Not enough space in cache, mem used: {}, max mem: {}",
              self.mem_used(),
              self.max_mem
            );
          }
        }
      },
    }
  }

  // Memory used by page cache.
  #[inline]
  pub fn mem_used(&self) -> usize {
    self.buf.capacity() +
    self.offset_map.len() * (size_of::<u32>() + size_of::<PageInfo>()) +
    self.lru.mem_usage() +
    self.free_offsets.len() * size_of::<usize>() +
    self.freed_pids.len() * size_of::<u32>()
  }

  // Resolves all virtual ids in the page and returns a boolean flag.
  // When `true`, all virtual ids have been resolved successfully, it is okay to write the page to
  // disk. `false` means that we could not resolve some (or all) virtual ids.
  fn resolve_page(page_type: pg::PageType, buf: &mut [u8], vid_to_pid: &HashMap<u32, u32>) -> bool {
    match page_type {
      pg::PageType::Overflow => {
        let next_pid = pg::next_page(&buf);
        if !is_virtual_page_id(next_pid) {
          // Overflow page does not depend on any other pages, write to disk.
          true
        } else if let Some(&pid) = vid_to_pid.get(&next_pid) {
          // Next page id has already been written to disk which means we can resolve
          // this page. Update next page id and write to disk.
          pg::set_next_page(buf, pid);
          true
        } else {
          false // cannot commit the page just yet
        }
      },
      pg::PageType::Leaf => {
        // All overflow pages should be written before we start processing leaf pages.
        for i in 0..pg::num_slots(&buf) {
          let cell = pg::leaf_get_cell_mut(buf, i);
          let overflow_pid = u8_u32!(&cell[12..16]);
          if is_virtual_page_id(overflow_pid) {
            let pid = vid_to_pid.get(&overflow_pid).expect("Not all overflow pages were resolved");
            write_u32!(&mut cell[12..16], pid);
          }
        }
        true
      },
      pg::PageType::Internal => {
        // All leaf pages should be written before we start processing internal pages.
        for i in 0..pg::num_slots(&buf) {
          let cell = pg::internal_get_cell_mut(buf, i);
          let overflow_pid = u8_u32!(&cell[12..16]);
          if is_virtual_page_id(overflow_pid) {
            let pid = vid_to_pid.get(&overflow_pid).expect("Not all overflow pages were resolved");
            write_u32!(&mut cell[12..16], pid);
          }
        }

        // Check if we can resolve pointers as they could be links to other internal pages that
        // have not yet been processed.
        let mut can_write = true;
        for i in 0..pg::num_slots(&buf) + 1 {
          let ptr = pg::internal_get_ptr(&buf, i);
          if is_virtual_page_id(ptr) {
            if let Some(&pid) = vid_to_pid.get(&ptr) {
              pg::internal_set_ptr(buf, i, pid);
            } else {
              can_write = false;
              break;
            }
          }
        }
        can_write
      },
    }
  }
}

impl BlockManager for PageCache {
  #[inline]
  fn page_size(&self) -> usize {
    self.page_size
  }

  #[inline]
  fn load(&mut self, id: u32, buf: &mut [u8]) {
    match self.offset_map.get(&id) {
      Some(&PageInfo::VirtualMem(_, off, _)) => {
        self.num_cache_hits += 1;
        write_bytes!(&mut buf[..], &self.buf[off..off + self.page_size]);
        self.lru.update(id);
      },
      Some(&PageInfo::VirtualDisk(_, pid, pg_type)) => {
        self.num_cache_misses += 1;
        // Load into the page buffer.
        self.mngr.read(pid, buf);
        // Also copy into the page cache buffer for future access.
        let off = self.get_free_offset();
        write_bytes!(&mut self.buf[off..off + self.page_size], &buf[..]);
        // Update the offset map to point to a new offset.
        self.offset_map.insert(id, PageInfo::VirtualMem(id, off, pg_type));
        // We don't need this page anymore - it is a temporary page.
        self.mngr.recycle(pid);
        // Update LRU entry.
        self.lru.update(id);
      },
      Some(&PageInfo::Physical(off, _)) => {
        self.num_cache_hits += 1;
        write_bytes!(&mut buf[..], &self.buf[off..off + self.page_size]);
        self.lru.update(id);
      },
      None if !is_virtual_page_id(id) => {
        self.num_cache_misses += 1;
        // Simply load from storage.
        self.mngr.read(id, buf);
        let pg_type = pg::page_type(&buf);
        // Also copy into the page cache buffer for future access.
        let off = self.get_free_offset();
        write_bytes!(&mut self.buf[off..off + self.page_size], &buf[..]);
        // Update the offset map to point to a new offset.
        self.offset_map.insert(id, PageInfo::Physical(off, pg_type));
        self.lru.update(id);
      },
      None => {
        // Virtual pages are expected to always be in the offset map.
        panic!("Attempt to read free virtual page {}", id);
      },
    }
  }

  #[inline]
  fn store(&mut self, buf: &[u8]) -> u32 {
    // This method only writes virtual pages.
    let vid = self.next_virtual_page_id();
    let off = self.get_free_offset();
    let pg_type = pg::page_type(buf);
    write_bytes!(&mut self.buf[off..off + self.page_size], &buf[..]);
    self.offset_map.insert(vid, PageInfo::VirtualMem(vid, off, pg_type));
    self.lru.update(vid);
    self.tracker.on_store(vid);
    vid
  }

  #[inline]
  fn free(&mut self, id: u32) {
    if self.tracker.on_free(id) {
      self.free_now(id);
    }
  }

  #[inline]
  fn open_read(&mut self) -> u64 {
    self.tracker.open_read()
  }

  #[inline]
  fn close_read(&mut self, reader: u64) {
    for pid in self.tracker.close_read(reader) {
      self.free_now(pid);
    }
  }

  #[inline]
  fn is_read_open(&self, reader: u64) -> bool {
    self.tracker.is_read_open(reader)
  }

  // Commits (writes) all of the virtual pages to disk.
  // Does NOT call mngr.sync().
  // Returns vid -> pid mapping for any external references.
  #[inline]
  fn commit(&mut self) -> HashMap<u32, u32> {
    // Pages that have been freed must not be committed.
    for pid in self.tracker.reset() {
      self.free_now(pid);
    }

    // When we sync pages to disk, we need to replace all virtual ids with the physical page ids.

    let mut vid_to_pid = HashMap::new();
    let mut queue = BinaryHeap::new();
    let mut page = vec![0; self.page_size];

    // Add all of the virtual pages into the queue for processing.
    for (_, &info) in &self.offset_map {
      match info {
        PageInfo::VirtualMem(_, _, _) => queue.push(info),
        PageInfo::VirtualDisk(_, _, _) => queue.push(info),
        PageInfo::Physical(_, _) => {}, // ignore physical pages, they have already been written
      }
    }

    // Process the queue:
    // - Overflow pages will come before leaf pages.
    // - Leaf pages will come before internal pages.
    // - Older pages will come before newer ones.
    while let Some(info) = queue.pop() {
      match info {
        PageInfo::VirtualMem(vid, off, pg_type) => {
          let buf = &mut self.buf[off..off + self.page_size];
          assert_eq!(pg::page_type(&buf), pg_type);
          let can_write = Self::resolve_page(pg_type, buf, &vid_to_pid);
          assert!(
            can_write,
            "Could not resolve page with vid={}, off={}, type={:?}", vid, off, pg_type
          );
          vid_to_pid.insert(vid, self.mngr.write_next(&buf));

          // Clean up the state in the cache.
          self.offset_map.remove(&vid);
          self.free_offsets.push(off);
          self.lru.remove(vid);
        },
        PageInfo::VirtualDisk(vid, pid, pg_type) => {
          self.mngr.read(pid, &mut page);
          assert_eq!(pg::page_type(&page), pg_type);
          let can_write = Self::resolve_page(pg_type, &mut page, &vid_to_pid);
          assert!(
            can_write,
            "Could not resolve page with vid={}, pid={}, type={:?}", vid, pid, pg_type
          );
          self.mngr.write(pid, &page);
          vid_to_pid.insert(vid, pid);

          // Clean up the state in the cache.
          self.offset_map.remove(&vid);
          self.lru.remove(vid);
        },
        _ => unreachable!("Should never happen"),
      }
    }

    // The changes cannot be rolled back anymore. The freed pages will be used again or truncated,
    // so the next rollback must not restore them.
    self.freed_pids.clear();

    // Return the mapping of vid -> pid so root pages can be resolved.
    vid_to_pid
  }

  // Rolls back all of the pages.
  // Does NOT call mngr.sync().
  #[inline]
  fn rollback(&mut self) {
    // The deferred pages are either restored or cleaned up below, together with the other pages.
    self.tracker.reset();

    let mut queue = Vec::new();

    // Collect all of the pages that we need to clean up without directly modifying the map.
    for (&id, &info) in &self.offset_map {
      match info {
        PageInfo::VirtualMem(_, _, _) => queue.push((id, info)),
        PageInfo::VirtualDisk(_, _, _) => queue.push((id, info)),
        PageInfo::Physical(_, _) => {}, // do nothing, see below
      }
    }

    // Clean up the state in the cache, roll back the changes.
    for (id, info) in &queue {
      match info {
        &PageInfo::VirtualMem(_, off, _) => {
          self.offset_map.remove(id);
          self.free_offsets.push(off);
          self.lru.remove(*id);
        },
        &PageInfo::VirtualDisk(_, pid, _) => {
          // Free all of the temporary pages that we have created.
          self.mngr.mark_as_free(pid);
          self.offset_map.remove(id);
          self.lru.remove(*id);
        },
        _ => unreachable!("Should never happen"),
      }
    }

    // Reinstall all of the freed physical pages to reconstruct the previous state.
    // TODO: maybe we should consider not removing pages from the cache so they stay in the cache
    // after rollback.
    for pid in self.freed_pids.drain(..) {
      self.mngr.restore_from_free(pid);
    }
  }

  #[inline]
  fn get_mngr(&self) -> &StorageManager {
    &self.mngr
  }

  #[inline]
  fn get_mngr_mut(&mut self) -> &mut StorageManager {
    &mut self.mngr
  }

  #[inline]
  fn stats(&self) -> BlockManagerStats {
    BlockManagerStats {
      page_size: self.page_size,
      storage_version: self.mngr.version(),
      num_pages: self.mngr.num_pages(),
      num_free_pages: self.mngr.num_free_pages(),
      is_noop_cache: false,
      cache_mem_used: self.mem_used(),
      cache_mem_max: self.max_mem,
      cache_num_hits: self.num_cache_hits,
      cache_num_misses: self.num_cache_misses,
      num_open_readers: self.tracker.num_open_readers(),
      num_deferred_pages: self.tracker.num_deferred_pages(),
      num_tracked_pages: self.tracker.num_tracked_pages(),
    }
  }
}

//==================
// No-op page cache
//==================

// No-op page cache that delegates to the storage manager directly without any buffering.
pub struct NoPageCache {
  mngr: StorageManager,
  free_set: HashSet<u32>,
  write_set: HashSet<u32>,
  tracker: PageTracker, // defers freeing of pages that are still being read
  num_cache_hits: usize,
}

impl NoPageCache {
  // Creates new no-op page cache.
  pub fn new(mngr: StorageManager) -> Self {
    Self {
      mngr,
      free_set: HashSet::new(),
      write_set: HashSet::new(),
      tracker: PageTracker::default(),
      num_cache_hits: 0
    }
  }

  // Frees the page, there must be no readers that can access it.
  fn free_now(&mut self, pid: u32) {
    if self.write_set.remove(&pid) {
      // We have written this page so we don't need to restore it on rollback.
      self.mngr.recycle(pid);
    } else {
      self.mngr.mark_as_free(pid);
      self.free_set.insert(pid);
    }
  }
}

impl BlockManager for NoPageCache {
  #[inline]
  fn page_size(&self) -> usize {
    self.mngr.page_size()
  }

  #[inline]
  fn load(&mut self, pid: u32, buf: &mut [u8]) {
    self.num_cache_hits += 1;
    self.mngr.read(pid, buf);
  }

  #[inline]
  fn store(&mut self, buf: &[u8]) -> u32 {
    let pid = self.mngr.write_next(buf);
    self.write_set.insert(pid);
    self.tracker.on_store(pid);
    pid
  }

  #[inline]
  fn free(&mut self, pid: u32) {
    if self.tracker.on_free(pid) {
      self.free_now(pid);
    }
  }

  #[inline]
  fn open_read(&mut self) -> u64 {
    self.tracker.open_read()
  }

  #[inline]
  fn close_read(&mut self, reader: u64) {
    for pid in self.tracker.close_read(reader) {
      self.free_now(pid);
    }
  }

  #[inline]
  fn is_read_open(&self, reader: u64) -> bool {
    self.tracker.is_read_open(reader)
  }

  #[inline]
  fn commit(&mut self) -> HashMap<u32, u32> {
    for pid in self.tracker.reset() {
      self.free_now(pid);
    }
    // Everything is already in storage manager, we do not need to commit anything.
    self.write_set.clear();
    self.free_set.clear();
    HashMap::new()
  }

  #[inline]
  fn rollback(&mut self) {
    // The deferred pages have not been freed: the ones that we wrote are in the write set, and the
    // others stay as they are.
    self.tracker.reset();
    for &pid in &self.write_set {
      self.mngr.mark_as_free(pid);
    }
    for &pid in &self.free_set {
      self.mngr.restore_from_free(pid);
    }
    self.write_set.clear();
    self.free_set.clear();
  }

  #[inline]
  fn get_mngr(&self) -> &StorageManager {
    &self.mngr
  }

  #[inline]
  fn get_mngr_mut(&mut self) -> &mut StorageManager {
    &mut self.mngr
  }

  #[inline]
  fn stats(&self) -> BlockManagerStats {
    BlockManagerStats {
      page_size: self.page_size(),
      storage_version: self.mngr.version(),
      num_pages: self.mngr.num_pages(),
      num_free_pages: self.mngr.num_free_pages(),
      is_noop_cache: true,
      cache_mem_used: self.mngr.estimated_mem_usage(),
      // Max memory does not quite make sense in no-op page cache.
      cache_mem_max: self.mngr.estimated_mem_usage(),
      cache_num_hits: self.num_cache_hits,
      cache_num_misses: 0, // everything is in memory
      num_open_readers: self.tracker.num_open_readers(),
      num_deferred_pages: self.tracker.num_deferred_pages(),
      num_tracked_pages: self.tracker.num_tracked_pages(),
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use std::cell::RefCell;
  use std::rc::Rc;
  use rand::prelude::*;
  use crate::storage::btree;

  fn get_mngr(page_size: u32) -> StorageManager {
    StorageManager::builder().as_mem(0).with_page_size(page_size).build()
  }

  #[test]
  fn test_cache_init_mem_usage() {
    let cache = PageCache::new(0, get_mngr(128));
    assert_eq!(cache.mem_used(), 16);

    let mut cache = PageCache::new(1024, get_mngr(128));
    cache.increase_capacity();
    assert_eq!(cache.mem_used(), 128 + 16);
  }

  #[test]
  fn test_cache_increase_capacity() {
    for i in 1..10 {
      let max_mem = i * 1024;
      let mut cache = PageCache::new(max_mem, get_mngr(1024));
      for _ in 0..100 {
        cache.increase_capacity();
      }
      assert!(!cache.increase_capacity());
      assert_eq!(cache.buf.len(), max_mem);
      assert_eq!(cache.buf.capacity(), max_mem);
    }
  }

  #[test]
  fn test_cache_page_info_ordering_in_heap() {
    let pages = vec![
      PageInfo::VirtualMem(1, 1, pg::PageType::Overflow),
      PageInfo::VirtualMem(5, 5, pg::PageType::Overflow),
      PageInfo::VirtualMem(6, 6, pg::PageType::Overflow),
      PageInfo::VirtualMem(2, 2, pg::PageType::Leaf),
      PageInfo::VirtualMem(7, 7, pg::PageType::Leaf),
      PageInfo::VirtualMem(0, 0, pg::PageType::Internal),
      PageInfo::VirtualMem(3, 3, pg::PageType::Internal),
      PageInfo::VirtualMem(4, 4, pg::PageType::Internal)
    ];

    for _ in 0..100 {
      let mut heap = BinaryHeap::new();

      let mut pages_clone = pages.clone();
      pages_clone.shuffle(&mut thread_rng());

      while let Some(item) = pages_clone.pop() {
        heap.push(item);
      }

      assert_eq!(pages_clone.len(), 0);

      while let Some(item) = heap.pop() {
        pages_clone.push(item);
      }

      assert_eq!(pages, pages_clone);
    }
  }

  #[test]
  fn test_cache_eviction() {
    let page_size = 256;
    let mut page = vec![1u8; page_size];
    pg::leaf_init(&mut page);

    let mut cache = PageCache::new(page_size * 3, get_mngr(page_size as u32));
    let pid_1 = cache.store(&page);
    let pid_2 = cache.store(&page);
    let pid_3 = cache.store(&page);

    // One of the pages above will be evicted.
    let pid_4 = cache.store(&page);

    assert_eq!(
      cache.offset_map.get(&pid_4),
      Some(&PageInfo::VirtualMem(pid_4, 0, pg::PageType::Leaf))
    );
    assert_eq!(
      cache.offset_map.get(&pid_1),
      Some(&PageInfo::VirtualDisk(pid_1, 0, pg::PageType::Leaf))
    );

    // When loading a page, the least recently used VirtualMem page will be evicted.
    cache.load(0, &mut page);

    assert_eq!(
      cache.offset_map.get(&0),
      Some(&PageInfo::Physical(256, pg::PageType::Leaf))
    );
    assert_eq!(
      cache.offset_map.get(&pid_2),
      Some(&PageInfo::VirtualDisk(pid_2, 1, pg::PageType::Leaf))
    );

    // Check offset map.
    assert_eq!(cache.offset_map.len(), 5);

    // Check LRU cache, it must only contain VirtualMem pages.
    let mut pids = Vec::new();
    while let Some(pid) = cache.lru.evict() {
      pids.push(pid);
    }
    assert_eq!(pids, vec![pid_3, pid_4, 0]);
  }

  #[test]
  fn test_cache_rollback() {
    let page_size = 256;
    let mut cache = PageCache::new(page_size * 10, get_mngr(page_size as u32));

    let mut root = INVALID_PAGE_ID;

    // 1. Insert values into the page and commit.
    for i in 0..50 {
      root = btree::put(root, &[i; 1024], &[i], &mut cache);
    }

    let vid_to_pid = cache.commit();
    let root = *vid_to_pid.get(&root).unwrap();

    cache.get_mngr_mut().sync();

    let num_pages = cache.get_mngr().num_pages();
    let num_free_pages = cache.get_mngr().num_free_pages();

    // 2. Insert + delete values into the page and roll back.
    let mut root2 = root;
    for i in 0..25 {
      root2 = btree::del(root2, &[i; 1024], &mut cache);
    }
    for i in 0..100 {
      root2 = btree::put(root2, &[i * 2; 1024], &[i * 2], &mut cache);
    }

    // Check that we have more pages written to storage now before rollback.
    assert!(cache.get_mngr().num_pages() > num_pages);

    cache.rollback();
    cache.get_mngr_mut().sync();

    assert_eq!(cache.get_mngr().num_pages(), num_pages);
    assert_eq!(cache.get_mngr().num_free_pages(), num_free_pages);
    for i in 0..50 {
      assert_eq!(btree::get(root, &[i; 1024], &mut cache), Some(vec![i]));
    }
  }

  // Copy of the test_cache_rollback for NoPageCache.
  #[test]
  fn test_cache_noop_page_cache_rollback() {
    let page_size = 256;
    let mut cache = NoPageCache::new(get_mngr(page_size));

    let mut root = INVALID_PAGE_ID;

    // 1. Insert values into the page and commit.
    for i in 0..50 {
      root = btree::put(root, &[i; 1024], &[i], &mut cache);
    }

    let vid_to_pid = cache.commit();
    assert_eq!(vid_to_pid.len(), 0);

    cache.get_mngr_mut().sync();

    let num_pages = cache.get_mngr().num_pages();
    let num_free_pages = cache.get_mngr().num_free_pages();

    // 2. Insert + delete values into the page and roll back.
    let mut root2 = root;
    for i in 0..25 {
      root2 = btree::del(root2, &[i; 1024], &mut cache);
    }
    for i in 0..100 {
      root2 = btree::put(root2, &[i * 2; 1024], &[i * 2], &mut cache);
    }

    // Check that we have more pages written to storage now before rollback.
    assert!(cache.get_mngr().num_pages() > num_pages);

    cache.rollback();
    cache.get_mngr_mut().sync();

    assert_eq!(cache.get_mngr().num_pages(), num_pages);
    assert_eq!(cache.get_mngr().num_free_pages(), num_free_pages);
    for i in 0..50 {
      assert_eq!(btree::get(root, &[i; 1024], &mut cache), Some(vec![i]));
    }
  }

  #[test]
  fn test_cache_reuses_pages_before_commit() {
    // The page cache is small, so most of the pages are evicted to the storage.
    let caches: Vec<Box<dyn BlockManager>> = vec![
      Box::new(PageCache::new(20 * 256, get_mngr(256))),
      Box::new(NoPageCache::new(get_mngr(256))),
    ];
    for mut cache in caches {
      let mut root = INVALID_PAGE_ID;
      let mut num_pages = 0;
      // Every round updates all of the keys, the order is not sequential.
      for round in 0..20u32 {
        for i in 0..1000u32 {
          let key = (i * 377 % 1000).to_be_bytes();
          root = btree::put(root, &key, &round.to_be_bytes(), &mut *cache);
        }
        if round == 0 {
          num_pages = cache.get_mngr().num_pages();
        }
      }
      // Without the reuse, the storage grows by thousands of pages in every round.
      assert!(
        cache.get_mngr().num_pages() <= num_pages * 2,
        "{} pages after the first round, {} at the end", num_pages, cache.get_mngr().num_pages()
      );
      for i in 0..1000u32 {
        let value = btree::get(root, &i.to_be_bytes(), &mut *cache);
        assert_eq!(value, Some(19u32.to_be_bytes().to_vec()));
      }
    }
  }

  #[test]
  fn test_cache_stats() {
    let page_size = 256;
    let mut cache = PageCache::new(1024, get_mngr(page_size as u32));

    let mut page = vec![1u8; page_size];
    pg::leaf_init(&mut page);

    cache.store(&page);
    cache.commit();
    cache.get_mngr_mut().sync();

    cache.store(&page);
    cache.free(0);
    cache.commit();
    cache.get_mngr_mut().sync();

    assert_eq!(cache.stats().page_size, page_size);
    assert_eq!(cache.stats().num_pages, 2);
    assert_eq!(cache.stats().num_free_pages, 1);
  }

  #[test]
  fn test_cache_noop_page_cache_stats() {
    let page_size = 256;
    let cache = NoPageCache::new(get_mngr(page_size as u32));
    // No-op cache routes calls directly to storage manager, we don't need to explicitly check.
    assert_eq!(cache.stats().page_size, page_size);
    assert_eq!(cache.stats().num_pages, 0);
    assert_eq!(cache.stats().num_free_pages, 0);
  }

  // Returns ids of all of the pages of the btree.
  fn btree_pages(root: u32, cache: &Rc<RefCell<PageCache>>) -> HashSet<u32> {
    let mut pages = HashSet::new();
    let mut stack = vec![root];
    let mut page = vec![0u8; cache.borrow().page_size()];
    while let Some(id) = stack.pop() {
      pages.insert(id);
      cache.borrow_mut().load(id, &mut page);
      if pg::page_type(&page) == pg::PageType::Internal {
        for i in 0..pg::num_slots(&page) + 1 {
          stack.push(pg::internal_get_ptr(&page, i));
        }
      }
    }
    pages
  }

  // Asserts that the cache keeps the pages of the provided btrees, and no other virtual pages.
  fn assert_virtual_pages(cache: &Rc<RefCell<PageCache>>, btrees: &[&HashSet<u32>], msg: &str) {
    let expected: HashSet<u32> = btrees.iter().flat_map(|pages| pages.iter().copied()).collect();
    let actual: HashSet<u32> = cache.borrow().offset_map.keys()
      .copied()
      .filter(|&id| is_virtual_page_id(id))
      .collect();
    let num_missing = expected.difference(&actual).count();
    let num_extra = actual.difference(&expected).count();
    assert_eq!((num_missing, num_extra), (0, 0), "(missing, extra) pages, {}", msg);
  }

  #[test]
  fn test_cache_page_tracker_stats() {
    let caches: Vec<Rc<RefCell<dyn BlockManager>>> = vec![
      Rc::new(RefCell::new(PageCache::new(1024, get_mngr(256)))),
      Rc::new(RefCell::new(NoPageCache::new(get_mngr(256)))),
    ];
    for cache in caches {
      let assert_stats = |readers: usize, deferred: usize, tracked: usize| {
        let stats = cache.borrow().stats();
        let actual = (stats.num_open_readers, stats.num_deferred_pages, stats.num_tracked_pages);
        assert_eq!(actual, (readers, deferred, tracked));
      };
      let put = |root: u32, val: u8| btree::put(root, &[1], &[val], &mut *cache.borrow_mut());

      // The btree has one page, every put replaces it.
      let root = put(INVALID_PAGE_ID, 0);
      assert_stats(0, 0, 0);

      let reader1 = btree::BTreeIter::new(root, None, None, cache.clone());
      assert_stats(1, 0, 0);
      let root = put(root, 1);
      assert_stats(1, 1, 1);
      // The previous page was written after the reader was opened, it is not kept.
      let root = put(root, 2);
      assert_stats(1, 1, 1);

      let reader2 = btree::BTreeIter::new(root, None, None, cache.clone());
      let root = put(root, 3);
      assert_stats(2, 2, 1);

      drop(reader1);
      assert_stats(1, 1, 1);
      drop(reader2);
      assert_stats(0, 0, 0);

      // Commit closes the readers.
      let reader = btree::BTreeIter::new(root, None, None, cache.clone());
      put(root, 4);
      assert_stats(1, 1, 1);
      cache.borrow_mut().commit();
      assert_stats(0, 0, 0);
      drop(reader);
      assert_stats(0, 0, 0);
    }
  }

  #[test]
  fn test_cache_keeps_only_pages_that_readers_need() {
    // Readers are closed in both orders.
    for close_first in [0, 1] {
      let cache = Rc::new(RefCell::new(PageCache::new(1 * 1024 * 1024, get_mngr(256))));
      let put = |root: u32, i: u32, val: u8| {
        btree::put(root, &i.to_be_bytes(), &[val; 8], &mut *cache.borrow_mut())
      };
      let del = |root: u32, i: u32| btree::del(root, &i.to_be_bytes(), &mut *cache.borrow_mut());

      let mut root = INVALID_PAGE_ID;
      for i in 0..300 {
        root = put(root, i, 0);
      }
      let pages0 = btree_pages(root, &cache);
      assert_virtual_pages(&cache, &[&pages0], "no readers");

      // Every key is changed several times, all of the intermediate pages must be freed.
      let reader0 = btree::BTreeIter::new(root, None, None, cache.clone());
      for val in 1..4 {
        for i in 0..200 {
          root = put(root, i, val);
        }
      }
      let pages1 = btree_pages(root, &cache);
      assert_virtual_pages(&cache, &[&pages0, &pages1], "one reader");

      let reader1 = btree::BTreeIter::new(root, None, None, cache.clone());
      for i in 100..300 {
        root = del(root, i);
      }
      let pages2 = btree_pages(root, &cache);
      assert_virtual_pages(&cache, &[&pages0, &pages1, &pages2], "two readers");

      // Closing a reader frees the pages that only this reader needs.
      let mut readers = vec![(reader0, &pages0), (reader1, &pages1)];
      let (reader, _) = readers.remove(close_first);
      drop(reader);
      let (reader, pages) = readers.remove(0);
      assert_virtual_pages(&cache, &[pages, &pages2], "one of the readers is closed");

      // The other reader still sees its own data.
      let vals: Vec<u8> = reader.map(|(_, val)| val[0]).collect();
      let expected: Vec<u8> = if close_first == 0 {
        (0..300).map(|i| if i < 200 { 3 } else { 0 }).collect()
      } else {
        vec![0; 300]
      };
      assert_eq!(vals, expected);
      assert_virtual_pages(&cache, &[&pages2], "both readers are closed");
    }
  }
}
