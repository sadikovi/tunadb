//! Query memory accounting.
//!
//! Operators that buffer rows (sort, aggregate, join, etc.) must reserve memory from a shared
//! `MemoryPool` before they store anything. The pool is pure bookkeeping: it does not allocate
//! or limit the allocator, it only tracks what operators have declared they hold.
//!
//! Each operator owns a `Reservation`. Bytes are returned to the pool when the reservation is
//! shrunk, cleared, or dropped.

use std::cell::Cell;
use std::mem::size_of;
use std::rc::Rc;
use crate::common::error::{Error, Res};
use crate::sql::row::Row;

// Default memory budget for query execution. It is separate from the page cache.
pub const DEFAULT_QUERY_MEM: usize = 256 * 1024 * 1024;

// A shared memory budget for query execution.
// The database is single-threaded, so Cell is sufficient.
#[derive(Debug)]
pub struct MemoryPool {
  limit: usize,
  used: Cell<usize>,
  peak: Cell<usize>,
}

impl MemoryPool {
  // Creates a new pool with the given limit in bytes.
  pub fn new(limit: usize) -> Rc<MemoryPool> {
    Rc::new(MemoryPool { limit, used: Cell::new(0), peak: Cell::new(0) })
  }

  // Returns the pool limit in bytes.
  #[inline]
  pub fn limit(&self) -> usize {
    self.limit
  }

  // Returns the number of bytes currently reserved.
  #[inline]
  pub fn used(&self) -> usize {
    self.used.get()
  }

  // Returns the number of bytes that can still be reserved.
  #[inline]
  pub fn available(&self) -> usize {
    self.limit.saturating_sub(self.used.get())
  }

  // Returns the highest number of bytes that were reserved at any one time.
  #[inline]
  pub fn peak(&self) -> usize {
    self.peak.get()
  }

  // Creates an empty reservation (0 bytes) tied to this pool.
  // `owner` labels the reservation in error messages, e.g. "Sort".
  pub fn reservation(self: &Rc<Self>, owner: &'static str) -> Reservation {
    Reservation { pool: self.clone(), owner, bytes: 0 }
  }

  // Takes `n` bytes from the pool; returns false and changes nothing if they do not fit.
  fn try_take(&self, n: usize) -> bool {
    match self.used.get().checked_add(n) {
      Some(total) if total <= self.limit => {
        self.used.set(total);
        if total > self.peak.get() {
          self.peak.set(total);
        }
        true
      },
      _ => false,
    }
  }

  // Returns `n` bytes to the pool.
  fn give_back(&self, n: usize) {
    debug_assert!(n <= self.used.get(), "Returned more memory than was reserved");
    self.used.set(self.used.get().saturating_sub(n));
  }
}

// One operator's share of a MemoryPool.
// The reserved bytes are returned to the pool when the reservation is dropped.
#[derive(Debug)]
pub struct Reservation {
  pool: Rc<MemoryPool>,
  owner: &'static str,
  bytes: usize,
}

impl Reservation {
  // Returns the number of bytes held by this reservation.
  #[inline]
  pub fn size(&self) -> usize {
    self.bytes
  }

  // Returns the pool this reservation belongs to.
  #[inline]
  pub fn pool(&self) -> &Rc<MemoryPool> {
    &self.pool
  }

  // Returns the label of the reservation owner.
  #[inline]
  pub fn owner(&self) -> &'static str {
    self.owner
  }

  // Tries to take `n` more bytes. Returns false, and changes nothing, if the pool cannot
  // cover it. Operators that can spill branch on this.
  pub fn try_grow(&mut self, n: usize) -> bool {
    if self.pool.try_take(n) {
      self.bytes += n;
      true
    } else {
      false
    }
  }

  // Takes `n` more bytes or fails with an execution error.
  // Use this for operators that can never spill.
  pub fn grow(&mut self, n: usize) -> Res<()> {
    if self.try_grow(n) {
      Ok(())
    } else {
      Err(Error::SQLExecutionError(format!(
        "Memory limit exceeded in {}: needed {} bytes, available {} of {}",
        self.owner, n, self.pool.available(), self.pool.limit()
      )))
    }
  }

  // Takes `n` more bytes. If they do not fit, the operator has to spill its rows to disk to free
  // memory. Spilling is not implemented yet, so this aborts with a clear message.
  pub fn grow_or_spill(&mut self, n: usize) {
    if !self.try_grow(n) {
      panic!(
        "Spill to disk is not implemented: {} needed {} bytes, available {} of {}",
        self.owner, n, self.pool.available(), self.pool.limit()
      );
    }
  }

  // Returns `n` bytes to the pool, saturating at the current size of the reservation.
  pub fn shrink(&mut self, n: usize) {
    let n = n.min(self.bytes);
    self.pool.give_back(n);
    self.bytes -= n;
  }

  // Returns all held bytes to the pool.
  pub fn clear(&mut self) {
    self.shrink(self.bytes);
  }
}

impl Drop for Reservation {
  fn drop(&mut self) {
    self.clear();
  }
}

// Approximate size in bytes of an object: inline size plus owned heap memory.
// Estimates are conservative, not exact allocator sizes.
pub trait MemSize {
  fn mem_size(&self) -> usize;
}

impl MemSize for Row {
  fn mem_size(&self) -> usize {
    let heap = match self {
      Row::MutableRow { is_fixed, fixed, nulls, var, .. } => {
        is_fixed.capacity() * size_of::<bool>()
          + fixed.capacity() * size_of::<u64>()
          + nulls.capacity() * size_of::<bool>()
          + var.capacity() * size_of::<Vec<u8>>()
          + var.iter().map(|v| v.capacity()).sum::<usize>()
      },
      Row::BufferRow { buf, .. } => buf.capacity(),
    };
    size_of::<Row>() + heap
  }
}

impl MemSize for Vec<Row> {
  fn mem_size(&self) -> usize {
    size_of::<Vec<Row>>() + self.capacity() * size_of::<Row>()
      + self.iter().map(|r| r.mem_size() - size_of::<Row>()).sum::<usize>()
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn test_pool_initial_state() {
    let pool = MemoryPool::new(100);
    assert_eq!(pool.limit(), 100);
    assert_eq!(pool.used(), 0);
    assert_eq!(pool.available(), 100);
    assert_eq!(pool.peak(), 0);
  }

  #[test]
  fn test_reservation_try_grow() {
    let pool = MemoryPool::new(100);
    let mut res = pool.reservation("test");
    assert!(res.try_grow(60));
    assert_eq!(res.size(), 60);
    assert_eq!(pool.used(), 60);
    assert_eq!(pool.available(), 40);
  }

  #[test]
  fn test_reservation_try_grow_exact_limit() {
    let pool = MemoryPool::new(100);
    let mut res = pool.reservation("test");
    assert!(res.try_grow(100));
    assert_eq!(pool.available(), 0);
    assert!(!res.try_grow(1));
  }

  #[test]
  fn test_reservation_try_grow_fails_without_change() {
    let pool = MemoryPool::new(100);
    let mut res = pool.reservation("test");
    assert!(res.try_grow(80));
    assert!(!res.try_grow(21));
    assert_eq!(res.size(), 80);
    assert_eq!(pool.used(), 80);
  }

  #[test]
  fn test_reservation_try_grow_overflow() {
    let pool = MemoryPool::new(100);
    let mut res = pool.reservation("test");
    assert!(res.try_grow(10));
    assert!(!res.try_grow(usize::MAX));
    assert_eq!(pool.used(), 10);
  }

  #[test]
  fn test_reservation_try_grow_zero() {
    let pool = MemoryPool::new(0);
    let mut res = pool.reservation("test");
    assert!(res.try_grow(0));
    assert_eq!(res.size(), 0);
  }

  #[test]
  fn test_reservation_grow_error() {
    let pool = MemoryPool::new(100);
    let mut res = pool.reservation("Sort");
    res.grow(90).unwrap();
    let err = res.grow(20).unwrap_err();
    assert_eq!(
      err,
      Error::SQLExecutionError(
        "Memory limit exceeded in Sort: needed 20 bytes, available 10 of 100".to_string()
      )
    );
    assert_eq!(res.size(), 90);
  }

  #[test]
  fn test_reservation_shrink() {
    let pool = MemoryPool::new(100);
    let mut res = pool.reservation("test");
    res.grow(70).unwrap();
    res.shrink(30);
    assert_eq!(res.size(), 40);
    assert_eq!(pool.used(), 40);
    // Shrinking by more than is held saturates.
    res.shrink(1000);
    assert_eq!(res.size(), 0);
    assert_eq!(pool.used(), 0);
  }

  #[test]
  fn test_reservation_clear() {
    let pool = MemoryPool::new(100);
    let mut res = pool.reservation("test");
    res.grow(50).unwrap();
    res.clear();
    assert_eq!(res.size(), 0);
    assert_eq!(pool.used(), 0);
    // The reservation is reusable after clear.
    assert!(res.try_grow(100));
  }

  #[test]
  fn test_reservation_drop_returns_memory() {
    let pool = MemoryPool::new(100);
    {
      let mut res = pool.reservation("test");
      res.grow(50).unwrap();
      assert_eq!(pool.used(), 50);
    }
    assert_eq!(pool.used(), 0);
  }

  #[test]
  fn test_reservations_share_pool() {
    let pool = MemoryPool::new(100);
    let mut a = pool.reservation("a");
    let mut b = pool.reservation("b");
    assert!(a.try_grow(60));
    assert!(!b.try_grow(60));
    assert!(b.try_grow(40));
    assert_eq!(pool.used(), 100);
    drop(a);
    assert_eq!(pool.used(), 40);
    assert!(b.try_grow(60));
  }

  #[test]
  fn test_pool_peak() {
    let pool = MemoryPool::new(100);
    let mut res = pool.reservation("test");
    res.grow(80).unwrap();
    res.shrink(50);
    res.grow(10).unwrap();
    assert_eq!(pool.used(), 40);
    assert_eq!(pool.peak(), 80);
  }

  #[test]
  fn test_reservation_accessors() {
    let pool = MemoryPool::new(100);
    let res = pool.reservation("Join");
    assert_eq!(res.owner(), "Join");
    assert_eq!(res.pool().limit(), 100);
  }

  #[test]
  fn test_row_mem_size_grows_with_content() {
    let mut small = Row::new(1);
    small.set_i32(0, 1);
    let mut large = Row::new(1);
    large.set_str(0, &"x".repeat(1000));
    assert!(small.mem_size() >= size_of::<Row>());
    assert!(large.mem_size() >= small.mem_size() + 1000);
  }

  #[test]
  fn test_row_mem_size_buffer_row() {
    let row = Row::from_buf(0, vec![1u8]);
    assert!(row.mem_size() >= size_of::<Row>() + 1);
  }

  #[test]
  fn test_vec_row_mem_size() {
    let rows = vec![Row::new(2), Row::new(2), Row::new(2)];
    let total = rows.mem_size();
    assert!(total >= rows.iter().map(|r| r.mem_size()).sum::<usize>());
    assert!(Vec::<Row>::new().mem_size() < total);
  }

  #[test]
  #[should_panic(expected = "Spill to disk is not implemented: Sort needed 50 bytes")]
  fn test_reservation_grow_or_spill() {
    let pool = MemoryPool::new(10);
    let mut res = pool.reservation("Sort");
    res.grow_or_spill(10);
    assert_eq!(res.size(), 10);
    res.clear();
    res.grow_or_spill(50);
  }
}
