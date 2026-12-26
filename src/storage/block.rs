use std::collections::HashMap;
use crate::storage::smgr::StorageManager;

// BlockManager is wrapper trait on top of StorageManager that allows to implement page cache,
// commit and roll back changes.
pub trait BlockManager {
  // The current page size in bytes.
  fn page_size(&self) -> usize;
  // Loads page from disk or memory into the provided buffer.
  fn load(&mut self, pid: u32, buf: &mut [u8]);
  // Stores the buffer in memory or on disk and returns page id.
  fn store(&mut self, buf: &[u8]) -> u32;
  // Frees the corresponding page id.
  fn free(&mut self, pid: u32);
  // Opens a reader that keeps page ids across calls, e.g. an iterator, and returns its id. All of
  // the pages that exist at this point can be loaded until `close_read()`, even if they are freed.
  // Commit and rollback close all of the readers.
  fn open_read(&mut self) -> u64;
  // Closes the reader. Does nothing if it has already been closed by commit or rollback.
  fn close_read(&mut self, reader: u64);
  // Returns true if the reader is open.
  fn is_read_open(&self, reader: u64) -> bool;
  // Commits all of the pages and returns a mapping of virtual page ids to physical page ids.
  fn commit(&mut self) -> HashMap<u32, u32>;
  // Rolls back all of the changes that have been made so far.
  fn rollback(&mut self);
  // Returns a reference to the underlying StorageManager.
  fn get_mngr(&self) -> &StorageManager;
  // Returns a mutable reference to the underlying StorageManager.
  fn get_mngr_mut(&mut self) -> &mut StorageManager;
  // Statistics and metrics for page cache and StorageManager.
  fn stats(&self) -> BlockManagerStats;
}

// Tracks open readers and pages, to decide if a page can be freed now or must be kept for a reader.
//
// Changes to a btree never modify the existing pages, they write new pages and free the old ones.
// So a reader sees the btree as it was when the reader was opened, for as long as the pages that
// existed at that time are kept.
//
// Time is measured in generations: a counter that increases every time a reader is opened. For
// every page we know the generation in which it was written and the one in which it was freed. The
// generation in which a reader was opened is also its id. The reader needs a page if the page was
// written before the reader was opened, and freed after that:
//
//   written_at <= reader < freed_at
//
// For example, when there is one reader:
//
//   page A: written, reader is opened, freed    the reader can load the page, it must be kept
//   page B: reader is opened, written, freed    the reader never sees the page, free it now
//
// A page that is kept is freed when the last reader that needs it is closed. Page ids are not
// compared, they can be in any order.
#[derive(Debug, Default)]
pub struct PageTracker {
  generation: u64, // current generation, the number of readers that have been opened so far
  readers: Vec<u64>, // open readers
  // Page id -> generation in which the page was written. The btree only passes a page id when it
  // frees a page, and this map tells the pages A and B from the example above apart.
  // Only the pages that are written while there are open readers are added. A page that is not in
  // the map is older than all of the open readers.
  written_at: HashMap<u32, u64>,
  deferred: Vec<DeferredPage>, // freed pages that are kept for at least one reader
}

// Page that the btree has freed, but a reader still needs.
#[derive(Debug)]
struct DeferredPage {
  pid: u32,
  written_at: u64, // generation in which the page was written
  freed_at: u64, // generation in which the page was freed
}

impl PageTracker {
  // Opens a reader and returns its id.
  pub fn open_read(&mut self) -> u64 {
    let reader = self.generation;
    self.readers.push(reader);
    self.generation += 1;
    reader
  }

  // Closes the reader and returns the pages that must be freed now.
  #[must_use]
  pub fn close_read(&mut self, reader: u64) -> Vec<u32> {
    self.readers.retain(|&r| r != reader);
    if self.readers.is_empty() {
      return self.reset();
    }

    let (needed, unused) = std::mem::take(&mut self.deferred)
      .into_iter()
      .partition(|page: &DeferredPage| self.is_needed(page.written_at, page.freed_at));
    self.deferred = needed;
    unused.into_iter().map(|page: DeferredPage| page.pid).collect()
  }

  // Returns true if the reader is open.
  #[inline]
  pub fn is_read_open(&self, reader: u64) -> bool {
    self.readers.contains(&reader)
  }

  // Records a page that has been written.
  #[inline]
  pub fn on_store(&mut self, pid: u32) {
    if !self.readers.is_empty() {
      self.written_at.insert(pid, self.generation);
    }
  }

  // Returns true if the page must be freed now, otherwise it is deferred.
  #[inline]
  #[must_use]
  pub fn on_free(&mut self, pid: u32) -> bool {
    if self.readers.is_empty() {
      return true;
    }
    let written_at = self.written_at.remove(&pid).unwrap_or(0);
    let freed_at = self.generation;
    if self.is_needed(written_at, freed_at) {
      self.deferred.push(DeferredPage { pid, written_at, freed_at });
      false
    } else {
      true
    }
  }

  // Closes all of the readers and returns the pages that have been deferred.
  pub fn reset(&mut self) -> Vec<u32> {
    self.readers.clear();
    self.written_at.clear();
    std::mem::take(&mut self.deferred).into_iter().map(|page| page.pid).collect()
  }

  // Number of open readers.
  #[inline]
  pub fn num_open_readers(&self) -> usize {
    self.readers.len()
  }

  // Number of freed pages that are kept for the readers.
  #[inline]
  pub fn num_deferred_pages(&self) -> usize {
    self.deferred.len()
  }

  // Number of pages that were written while there were open readers, and have not been freed.
  #[inline]
  pub fn num_tracked_pages(&self) -> usize {
    self.written_at.len()
  }

  // Returns true if there is an open reader that needs the page.
  #[inline]
  fn is_needed(&self, written_at: u64, freed_at: u64) -> bool {
    self.readers.iter().any(|&reader| written_at <= reader && reader < freed_at)
  }
}

#[derive(Clone, Copy, Debug)]
pub struct BlockManagerStats {
  // Current page size.
  pub page_size: usize, // in bytes
  // Storage layout version.
  pub storage_version: u32,
  // Total number of pages.
  pub num_pages: usize,
  // Number of free pages.
  pub num_free_pages: usize,
  // Whether we use a no-op page cache.
  pub is_noop_cache: bool,
  pub cache_mem_used: usize, // in bytes
  pub cache_mem_max: usize, // in bytes
  pub cache_num_hits: usize,
  pub cache_num_misses: usize,
  // Number of open readers, e.g. iterators.
  pub num_open_readers: usize,
  // Number of freed pages that are kept, because open readers need them.
  pub num_deferred_pages: usize,
  // Number of pages in use that were written while there were open readers.
  pub num_tracked_pages: usize,
}

impl BlockManagerStats {
  // Returns memory used by cache as percentage, e.g. 58%.
  pub fn cache_mem_used_pcnt(&self) -> f64 {
    if self.cache_mem_max == 0 {
      0f64
    } else {
      self.cache_mem_used as f64 / self.cache_mem_max as f64 * 100f64
    }
  }

  // Returns percentage of cache hits, e.g. 32%.
  pub fn cache_hit_pcnt(&self) -> f64 {
    if self.cache_num_hits + self.cache_num_misses == 0 {
      0f64
    } else {
      self.cache_num_hits as f64 / (self.cache_num_hits + self.cache_num_misses) as f64 * 100f64
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  // Returns stats used in the unit tests below.
  fn get_test_stats() -> BlockManagerStats {
    BlockManagerStats {
      page_size: 1024,
      storage_version: 1,
      num_pages: 10,
      num_free_pages: 2,
      is_noop_cache: false,
      cache_mem_used: 0,
      cache_mem_max: 0,
      cache_num_hits: 0,
      cache_num_misses: 0,
      num_open_readers: 0,
      num_deferred_pages: 0,
      num_tracked_pages: 0,
    }
  }

  #[test]
  fn test_page_tracker_no_readers() {
    let mut tracker = PageTracker::default();
    tracker.on_store(1);
    assert!(tracker.on_free(1));
    // Nothing is tracked without readers.
    assert!(tracker.written_at.is_empty());
    assert!(tracker.deferred.is_empty());
  }

  // Page 1 is needed by the first reader, page 2 by both, and page 3 by the second reader.
  fn get_test_tracker() -> (PageTracker, u64, u64) {
    let mut tracker = PageTracker::default();
    let reader1 = tracker.open_read();
    // No reader has seen this page.
    tracker.on_store(3);
    assert!(tracker.on_free(3));

    assert!(!tracker.on_free(1));
    // The page id is used again.
    tracker.on_store(3);
    let reader2 = tracker.open_read();
    assert!(!tracker.on_free(2));
    assert!(!tracker.on_free(3));
    (tracker, reader1, reader2)
  }

  #[test]
  fn test_page_tracker_overlapping_readers() {
    let (mut tracker, reader1, reader2) = get_test_tracker();
    assert_eq!(tracker.close_read(reader1), vec![1]);
    assert_eq!(tracker.close_read(reader2), vec![2, 3]);

    let (mut tracker, reader1, reader2) = get_test_tracker();
    assert_eq!(tracker.close_read(reader2), vec![3]);
    assert_eq!(tracker.close_read(reader1), vec![1, 2]);
    assert!(tracker.written_at.is_empty());
  }

  #[test]
  fn test_page_tracker_reset() {
    let (mut tracker, reader1, reader2) = get_test_tracker();
    assert!(tracker.is_read_open(reader1));
    assert!(tracker.is_read_open(reader2));
    assert_eq!(tracker.reset(), vec![1, 2, 3]);
    assert!(!tracker.is_read_open(reader1));
    assert!(!tracker.is_read_open(reader2));
    assert!(tracker.on_free(4));

    // The readers have been closed, this must not affect a new one.
    let reader3 = tracker.open_read();
    assert!(!tracker.on_free(5));
    assert!(tracker.close_read(reader1).is_empty());
    assert!(tracker.close_read(reader2).is_empty());
    assert_eq!(tracker.close_read(reader3), vec![5]);
  }

  #[test]
  fn test_block_stats_cache_mem_used_pcnt() {
    let mut stats = get_test_stats();

    stats.cache_mem_used = 0;
    stats.cache_mem_max = 0;
    assert_eq!(stats.cache_mem_used_pcnt(), 0 as f64);

    stats.cache_mem_used = 1024;
    stats.cache_mem_max = 0;
    assert_eq!(stats.cache_mem_used_pcnt(), 0 as f64);

    stats.cache_mem_used = 512;
    stats.cache_mem_max = 1024;
    assert_eq!(stats.cache_mem_used_pcnt(), 50 as f64);

    stats.cache_mem_used = 1024;
    stats.cache_mem_max = 1024;
    assert_eq!(stats.cache_mem_used_pcnt(), 100 as f64);
  }

  #[test]
  fn test_block_stats_cache_hit_pcnt() {
    let mut stats = get_test_stats();

    stats.cache_num_hits = 0;
    stats.cache_num_misses = 0;
    assert_eq!(stats.cache_hit_pcnt(), 0 as f64);

    stats.cache_num_hits = 0;
    stats.cache_num_misses = 10;
    assert_eq!(stats.cache_hit_pcnt(), 0 as f64);

    stats.cache_num_hits = 10;
    stats.cache_num_misses = 0;
    assert_eq!(stats.cache_hit_pcnt(), 100 as f64);

    stats.cache_num_hits = 10;
    stats.cache_num_misses = 10;
    assert_eq!(stats.cache_hit_pcnt(), 50 as f64);
  }
}
