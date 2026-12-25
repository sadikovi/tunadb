//! User session.

use std::rc::Rc;
use crate::sql::mem::{DEFAULT_QUERY_MEM, MemoryPool};

const DEFAULT_SCHEMA: &str = "default";

pub struct SessionBuilder {
  current_schema: String,
  memory_pool: Option<Rc<MemoryPool>>,
}

impl SessionBuilder {
  pub fn with_schema(mut self, schema: &str) -> Self {
    self.current_schema = schema.to_string();
    self
  }

  // Sets the memory pool used by query operators of this session.
  // If not set, the session gets its own pool of DEFAULT_QUERY_MEM bytes.
  pub fn with_memory_pool(mut self, pool: Rc<MemoryPool>) -> Self {
    self.memory_pool = Some(pool);
    self
  }

  pub fn build(self) -> Session {
    Session {
      current_schema: self.current_schema,
      memory_pool: self.memory_pool.unwrap_or_else(|| MemoryPool::new(DEFAULT_QUERY_MEM)),
    }
  }
}

#[derive(Debug)]
pub struct Session {
  current_schema: String,
  memory_pool: Rc<MemoryPool>,
}

impl Session {
  pub fn builder() -> SessionBuilder {
    SessionBuilder { current_schema: DEFAULT_SCHEMA.to_string(), memory_pool: None }
  }

  // Returns current schema set by the user.
  #[inline]
  pub fn current_schema(&self) -> &str {
    &self.current_schema
  }

  // Returns the memory pool that query operators reserve memory from.
  #[inline]
  pub fn memory_pool(&self) -> &Rc<MemoryPool> {
    &self.memory_pool
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn test_session_default_schema() {
    let session = Session::builder().build();
    assert_eq!(session.current_schema(), DEFAULT_SCHEMA);
  }

  #[test]
  fn test_session_custom_schema() {
    let session = Session::builder().with_schema("myschema").build();
    assert_eq!(session.current_schema(), "myschema");
  }

  #[test]
  fn test_session_default_memory_pool() {
    let session = Session::builder().build();
    assert_eq!(session.memory_pool().limit(), DEFAULT_QUERY_MEM);
    assert_eq!(session.memory_pool().used(), 0);
  }

  #[test]
  fn test_session_custom_memory_pool() {
    let pool = MemoryPool::new(1024);
    let session = Session::builder().with_memory_pool(pool.clone()).build();
    assert!(Rc::ptr_eq(session.memory_pool(), &pool));
    assert_eq!(session.memory_pool().limit(), 1024);
  }

  #[test]
  fn test_session_pools_are_independent_by_default() {
    let a = Session::builder().build();
    let b = Session::builder().build();
    let mut res = a.memory_pool().reservation("test");
    res.grow(10).unwrap();
    assert_eq!(a.memory_pool().used(), 10);
    assert_eq!(b.memory_pool().used(), 0);
  }
}
