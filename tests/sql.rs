use tunadb::api::Database;
use tunadb::common::error::Res;
use tunadb::sql::exec::RowIter;
use tunadb::sql::row::Row;

//=========
// Harness
//=========

fn setup() -> Database {
  Database::open(None).unwrap()
}

// Executes multiple SQL statements in the same transaction and returns
// the rows from the last one.
fn _execute_commit(db: &mut Database, stmts: &[&str]) -> Res<Vec<Row>> {
  db.with_transaction(|txn| {
    let mut rows = Vec::new();
    for (i, sql) in stmts.iter().enumerate() {
      let result = txn.execute(sql)?;
      if i == stmts.len() - 1 {
        rows = result.rows.collect::<Res<Vec<Row>>>()?;
      }
    }
    Ok(rows)
  })
}

// Executes multiple SQL statements in the same transaction, then rolls back.
fn _execute_rollback(db: &mut Database, stmts: &[&str]) -> Res<()> {
  db.with_transaction(|txn| {
    for sql in stmts {
      txn.execute(sql)?.rows.for_each(|r| { r.unwrap(); });
    }
    txn.rollback();
    Ok(())
  })
}

// Executes a single SQL statement and returns the result rows.
fn query(db: &mut Database, sql: &str) -> Vec<Row> {
  _execute_commit(db, &[sql]).unwrap()
}

// Executes a single SQL statement and asserts that it returns an error
// containing the expected substring.
fn query_err(db: &mut Database, sql: &str, expected: &str) {
  let res = _execute_commit(db, &[sql]);
  let err = res.expect_err(&format!("expected error for: {}", sql));
  let msg = err.to_string();
  assert!(msg.contains(expected), "error message {:?} does not contain {:?}", msg, expected);
}

// Executes multiple SQL statements in the same transaction and returns
// the rows from the last one. Panics on error.
fn query_txn_commit(db: &mut Database, stmts: &[&str]) -> Vec<Row> {
  _execute_commit(db, stmts).unwrap()
}

// Executes multiple SQL statements in the same transaction, then rolls back.
// Panics on error.
fn query_txn_rollback(db: &mut Database, stmts: &[&str]) {
  _execute_rollback(db, stmts).unwrap();
}

//==========
// Expected
//==========

// Represents an expected column value in assert_rows.
#[derive(Debug, PartialEq)]
#[allow(dead_code)]
enum Val<'a> {
  Null,
  Bool(bool),
  Int(i32),
  BigInt(i64),
  Float(f32),
  Double(f64),
  Text(&'a str),
}

// Asserts that `rows` matches `expected` exactly, row by row and column by column.
// Val variants drive which getter is called, so they must match the actual column types.
fn assert_rows(rows: &[Row], expected: &[&[Val]]) {
  assert_eq!(rows.len(), expected.len(),
    "expected {} row(s), got {}", expected.len(), rows.len());
  for (i, (row, exp)) in rows.iter().zip(expected.iter()).enumerate() {
    assert_eq!(row.num_fields(), exp.len(),
      "row {}: expected {} column(s), got {}", i, exp.len(), row.num_fields());
    for (j, val) in exp.iter().enumerate() {
      match val {
        Val::Null => assert!(row.is_null(j),
          "row {}, col {}: expected NULL, got a value", i, j),
        Val::Bool(v) => {
          assert!(!row.is_null(j), "row {}, col {}: unexpected NULL", i, j);
          assert_eq!(row.get_bool(j), *v, "row {}, col {}", i, j);
        },
        Val::Int(v) => {
          assert!(!row.is_null(j), "row {}, col {}: unexpected NULL", i, j);
          assert_eq!(row.get_i32(j), *v, "row {}, col {}", i, j);
        },
        Val::BigInt(v) => {
          assert!(!row.is_null(j), "row {}, col {}: unexpected NULL", i, j);
          assert_eq!(row.get_i64(j), *v, "row {}, col {}", i, j);
        },
        Val::Float(v) => {
          assert!(!row.is_null(j), "row {}, col {}: unexpected NULL", i, j);
          assert_eq!(row.get_f32(j), *v, "row {}, col {}", i, j);
        },
        Val::Double(v) => {
          assert!(!row.is_null(j), "row {}, col {}: unexpected NULL", i, j);
          assert_eq!(row.get_f64(j), *v, "row {}, col {}", i, j);
        },
        Val::Text(v) => {
          assert!(!row.is_null(j), "row {}, col {}: unexpected NULL", i, j);
          assert_eq!(row.get_str(j), *v, "row {}, col {}", i, j);
        },
      }
    }
  }
}

//=======
// Tests
//=======

#[test]
fn test_select_literal() {
  let mut db = setup();
  let rows = query(&mut db, "SELECT 1, 'hello'");
  assert_rows(&rows, &[&[Val::Int(1), Val::Text("hello")]]);
}

#[test]
fn test_select_literal_null() {
  let mut db = setup();
  let rows = query(&mut db, "SELECT NULL");
  assert_rows(&rows, &[&[Val::Null]]);
}

#[test]
fn test_select_arithmetic() {
  let mut db = setup();
  let rows = query(&mut db, "SELECT 1 + 2");
  assert_rows(&rows, &[&[Val::Int(3)]]);
}

#[test]
fn test_create_table() {
  let mut db = setup();
  let rows = query(&mut db, "CREATE TABLE t (a INT, b TEXT)");
  assert_rows(&rows, &[]);
}

#[test]
fn test_insert_and_select() {
  let mut db = setup();
  let mut rows = query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT, b TEXT)",
    "INSERT INTO t VALUES (1, 'hello')",
    "INSERT INTO t VALUES (2, 'world')",
    "SELECT a, b FROM t",
  ]);
  rows.sort_by_key(|r| r.get_i32(0));
  assert_rows(&rows, &[
    &[Val::Int(1), Val::Text("hello")],
    &[Val::Int(2), Val::Text("world")],
  ]);
}

#[test]
fn test_select_empty_table() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  let rows = query(&mut db, "SELECT a FROM t");
  assert_rows(&rows, &[]);
}

#[test]
fn test_select_with_where() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
    "INSERT INTO t VALUES (2)",
    "INSERT INTO t VALUES (3)",
  ]);
  let rows = query(&mut db, "SELECT a FROM t WHERE a = 2");
  assert_rows(&rows, &[&[Val::Int(2)]]);
}

#[test]
fn test_select_where_null_predicate_excludes_row() {
  // Rows where the predicate is NULL are excluded, like rows where it is false.
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
    "INSERT INTO t VALUES (NULL)",
    "INSERT INTO t VALUES (3)",
  ]);
  let rows = query(&mut db, "SELECT a FROM t WHERE a > 1");
  assert_rows(&rows, &[&[Val::Int(3)]]);
  let rows = query(&mut db, "SELECT a FROM t WHERE NOT (a > 1)");
  assert_rows(&rows, &[&[Val::Int(1)]]);
  let rows = query(&mut db, "SELECT a FROM t WHERE a IS NULL");
  assert_rows(&rows, &[&[Val::Null]]);
}

#[test]
fn test_select_with_limit() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
    "INSERT INTO t VALUES (2)",
    "INSERT INTO t VALUES (3)",
  ]);
  let rows = query(&mut db, "SELECT a FROM t LIMIT 2");
  assert_eq!(rows.len(), 2);
}

#[test]
fn test_select_expression_on_column() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (3)",
  ]);
  let rows = query(&mut db, "SELECT a + 1 FROM t");
  assert_rows(&rows, &[&[Val::Int(4)]]);
}

#[test]
fn test_select_null_column() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT NULL)",
    "INSERT INTO t (a) VALUES (NULL)",
  ]);
  let rows = query(&mut db, "SELECT a FROM t");
  assert_rows(&rows, &[&[Val::Null]]);
}

#[test]
fn test_insert_explicit_columns() {
  // Insert with explicit column list in reverse order.
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT, b TEXT)",
    "INSERT INTO t (b, a) VALUES ('hello', 42)",
  ]);
  let rows = query(&mut db, "SELECT a, b FROM t");
  assert_rows(&rows, &[&[Val::Int(42), Val::Text("hello")]]);
}

#[test]
fn test_insert_multiple_rows() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1), (2), (3)",
  ]);
  let mut rows = query(&mut db, "SELECT a FROM t");
  rows.sort_by_key(|r| r.get_i32(0));
  assert_rows(&rows, &[&[Val::Int(1)], &[Val::Int(2)], &[Val::Int(3)]]);
}

#[test]
fn test_insert_returns_rows_affected() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  let rows = query(&mut db, "INSERT INTO t VALUES (1)");
  assert_rows(&rows, &[&[Val::BigInt(1)]]);
}

#[test]
fn test_insert_multiple_rows_returns_count() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  let rows = query(&mut db, "INSERT INTO t VALUES (1), (2), (3)");
  assert_rows(&rows, &[&[Val::BigInt(3)]]);
}

#[test]
fn test_rollback() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  // Explicit rollback — insert should not be visible afterwards.
  db.with_transaction(|txn| -> tunadb::common::error::Res<()> {
    txn.execute("INSERT INTO t VALUES (1)")?;
    txn.rollback();
    Ok(())
  }).unwrap();
  let rows = query(&mut db, "SELECT a FROM t");
  assert_rows(&rows, &[]);
}

#[test]
fn test_show_schemas() {
  let mut db = setup();
  query(&mut db, "CREATE SCHEMA s1");
  query(&mut db, "CREATE SCHEMA s2");
  let rows = query(&mut db, "SHOW SCHEMAS");
  let names: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  assert!(names.contains(&"s1"));
  assert!(names.contains(&"s2"));
  assert!(names.contains(&"default"));
  assert!(names.contains(&"information_schema"));
}

#[test]
fn test_show_tables() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t1 (a INT)",
    "CREATE TABLE t2 (b TEXT)",
  ]);
  let rows = query(&mut db, "SHOW TABLES");
  let names: Vec<&str> = rows.iter().map(|r| r.get_str(1)).collect();
  assert!(names.contains(&"t1"));
  assert!(names.contains(&"t2"));
}

#[test]
fn test_information_schema_schemata() {
  let mut db = setup();
  query(&mut db, "CREATE SCHEMA s1");
  query(&mut db, "CREATE SCHEMA s2");
  let mut rows = query(&mut db, "SELECT schema_name FROM information_schema.schemata");
  rows.sort_by_key(|r| r.get_str(0).to_string());
  let names: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  assert!(names.contains(&"s1"));
  assert!(names.contains(&"s2"));
  assert!(names.contains(&"default"));
  assert!(names.contains(&"information_schema"));
}

#[test]
fn test_information_schema_relations() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t1 (a INT)",
    "CREATE TABLE t2 (b TEXT)",
  ]);
  let sql = "SELECT relation_schema, relation_name FROM information_schema.relations \
    WHERE relation_schema = 'default'";
  let rows = query(&mut db, sql);
  let names: Vec<(&str, &str)> = rows.iter().map(|r| (r.get_str(0), r.get_str(1))).collect();
  assert!(names.contains(&("default", "t1")));
  assert!(names.contains(&("default", "t2")));
}

#[test]
fn test_select_all_types() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT, b BIGINT, c FLOAT, d DOUBLE, e BOOL, f TEXT)",
    "INSERT INTO t VALUES (1, 2, CAST(1.5 AS FLOAT), 2.5, TRUE, 'hello')",
  ]);
  let rows = query(&mut db, "SELECT a, b, c, d, e, f FROM t");
  assert_rows(&rows, &[&[
    Val::Int(1),
    Val::BigInt(2),
    Val::Float(1.5),
    Val::Double(2.5),
    Val::Bool(true),
    Val::Text("hello"),
  ]]);
}

#[test]
fn test_create_schema() {
  let mut db = setup();
  query(&mut db, "CREATE SCHEMA myschema");
  let rows = query(&mut db, "SHOW SCHEMAS");
  let names: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  assert!(names.contains(&"myschema"));
}

#[test]
fn test_create_schema_duplicate_error() {
  let mut db = setup();
  query(&mut db, "CREATE SCHEMA s");
  query_err(&mut db, "CREATE SCHEMA s", "already exists");
}

#[test]
fn test_drop_schema() {
  let mut db = setup();
  query(&mut db, "CREATE SCHEMA s");
  query(&mut db, "DROP SCHEMA s");
  let rows = query(&mut db, "SHOW SCHEMAS");
  let names: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  assert!(!names.contains(&"s"));
}

#[test]
fn test_drop_schema_cascade_drops_tables() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE SCHEMA s",
    "CREATE TABLE s.t (a INT)",
  ]);
  query(&mut db, "DROP SCHEMA s CASCADE");
  // Schema is gone.
  let schemas = query(&mut db, "SHOW SCHEMAS");
  let schema_names: Vec<&str> = schemas.iter().map(|r| r.get_str(0)).collect();
  assert!(!schema_names.contains(&"s"));
  // Table is also gone from the catalog.
  let sql = "SELECT relation_name FROM information_schema.relations \
    WHERE relation_schema = 's'";
  let rows = query(&mut db, sql);
  assert_rows(&rows, &[]);
}

#[test]
fn test_drop_schema_not_exists_error() {
  let mut db = setup();
  query_err(&mut db, "DROP SCHEMA nonexistent", "does not exist");
}

#[test]
fn test_create_table_duplicate_error() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  query_err(&mut db, "CREATE TABLE t (a INT)", "already exists");
}

#[test]
fn test_drop_table() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
  ]);
  query(&mut db, "DROP TABLE t");
  // Table no longer appears in the catalog.
  let sql = "SELECT relation_name FROM information_schema.relations \
    WHERE relation_schema = 'default'";
  let rows = query(&mut db, sql);
  let names: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  assert!(!names.contains(&"t"));
}

#[test]
fn test_drop_table_not_exists_error() {
  let mut db = setup();
  query_err(&mut db, "DROP TABLE nonexistent", "does not exist");
}

#[test]
fn test_show_schemas_after_drop() {
  let mut db = setup();
  query(&mut db, "CREATE SCHEMA s");
  query(&mut db, "DROP SCHEMA s");
  let rows = query(&mut db, "SHOW SCHEMAS");
  let names: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  assert!(!names.contains(&"s"));
  // Built-in schemas still present.
  assert!(names.contains(&"default"));
  assert!(names.contains(&"information_schema"));
}

#[test]
fn test_show_tables_after_drop() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t1 (a INT)",
    "CREATE TABLE t2 (b TEXT)",
  ]);
  query(&mut db, "DROP TABLE t1");
  let rows = query(&mut db, "SHOW TABLES");
  let names: Vec<&str> = rows.iter().map(|r| r.get_str(1)).collect();
  assert!(!names.contains(&"t1"));
  assert!(names.contains(&"t2"));
}

#[test]
fn test_describe_table() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (id INT, name TEXT NOT NULL, score DOUBLE)");
  let rows = query(&mut db, "DESCRIBE t");
  // Returns one row per column: (table_schema, table_name, column_name, data_type, is_nullable,
  // is_internal).
  // _rowid_ is an internal pseudo-column appended at the end.
  assert_rows(&rows, &[
    &[
      Val::Text("default"),
      Val::Text("t"),
      Val::Text("id"),
      Val::Text("INT"),
      Val::Text("YES"),
      Val::Text("NO")
    ],
    &[
      Val::Text("default"),
      Val::Text("t"),
      Val::Text("name"),
      Val::Text("TEXT"),
      Val::Text("NO"),
      Val::Text("NO")
    ],
    &[
      Val::Text("default"),
      Val::Text("t"),
      Val::Text("score"),
      Val::Text("DOUBLE"),
      Val::Text("YES"),
      Val::Text("NO")
    ],
    &[
      Val::Text("default"),
      Val::Text("t"),
      Val::Text("_rowid_"),
      Val::Text("BIGINT"),
      Val::Text("NO"),
      Val::Text("YES")
    ],
  ]);
}

#[test]
fn test_describe_table_schema_qualified() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE SCHEMA s",
    "CREATE TABLE s.t (x BIGINT NOT NULL)",
  ]);
  let rows = query(&mut db, "DESCRIBE s.t");
  assert_rows(&rows, &[
    &[
      Val::Text("s"),
      Val::Text("t"),
      Val::Text("x"),
      Val::Text("BIGINT"),
      Val::Text("NO"),
      Val::Text("NO")
    ],
    &[
      Val::Text("s"),
      Val::Text("t"),
      Val::Text("_rowid_"),
      Val::Text("BIGINT"),
      Val::Text("NO"),
      Val::Text("YES")
    ],
  ]);
}

#[test]
fn test_describe_table_not_found_error() {
  let mut db = setup();
  query_err(&mut db, "DESCRIBE nonexistent", "does not exist");
}

#[test]
fn test_describe_table_schema_not_found_error() {
  let mut db = setup();
  query_err(&mut db, "DESCRIBE nonexistent.t", "does not exist");
}

#[test]
fn test_show_tables_in_schema() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE SCHEMA s",
    "CREATE TABLE s.t1 (a INT)",
    "CREATE TABLE t2 (b TEXT)",
  ]);
  let rows = query(&mut db, "SHOW TABLES IN s");
  let names: Vec<&str> = rows.iter().map(|r| r.get_str(1)).collect();
  assert!(names.contains(&"t1"));
  assert!(!names.contains(&"t2"));
}

#[test]
fn test_show_tables_in_schema_not_found_error() {
  let mut db = setup();
  query_err(&mut db, "SHOW TABLES IN nonexistent", "does not exist");
}

#[test]
fn test_information_schema_columns() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT, b TEXT NOT NULL)");
  let sql = "SELECT column_name, data_type, is_nullable \
    FROM information_schema.columns \
    WHERE table_schema = 'default' AND table_name = 't'";
  let rows = query(&mut db, sql);
  assert_rows(&rows, &[
    &[Val::Text("a"), Val::Text("INT"), Val::Text("YES")],
    &[Val::Text("b"), Val::Text("TEXT"), Val::Text("NO")],
    &[Val::Text("_rowid_"), Val::Text("BIGINT"), Val::Text("NO")],
  ]);
}

#[test]
fn test_insert_not_null_violation_error() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT NOT NULL, b TEXT)");
  query_err(&mut db, "INSERT INTO t VALUES (NULL, 'hello')", "NOT NULL constraint");
}

#[test]
fn test_insert_not_null_violation_explicit_columns_error() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT NOT NULL, b TEXT)");
  query_err(&mut db, "INSERT INTO t (a) VALUES (NULL)", "NOT NULL constraint");
}

#[test]
fn test_insert_nullable_column_allows_null() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT NOT NULL, b TEXT)",
    "INSERT INTO t VALUES (1, NULL)",
  ]);
  let rows = query(&mut db, "SELECT a, b FROM t");
  assert_rows(&rows, &[&[Val::Int(1), Val::Null]]);
}

#[test]
fn test_insert_not_null_omitted_column_allows_null() {
  // Omitting a nullable column from the explicit list inserts NULL — allowed.
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT NOT NULL, b TEXT)",
    "INSERT INTO t (a) VALUES (42)",
  ]);
  let rows = query(&mut db, "SELECT a, b FROM t");
  assert_rows(&rows, &[&[Val::Int(42), Val::Null]]);
}

#[test]
fn test_insert_not_null_omitted_column_error() {
  // Omitting a NOT NULL column from the explicit list should fail.
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT, b TEXT NOT NULL)");
  query_err(&mut db, "INSERT INTO t (a) VALUES (1)", "NOT NULL constraint");
}

#[test]
fn test_explain_returns_plan_column() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT, b TEXT)",
    "INSERT INTO t VALUES (1, 'x')",
  ]);
  let rows = query(&mut db, "EXPLAIN SELECT a FROM t WHERE a = 1");
  assert!(!rows.is_empty());
  // All rows have exactly one TEXT column.
  for row in &rows {
    assert_eq!(row.num_fields(), 1);
  }
  let plan: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  let joined = plan.join("\n");
  assert!(joined.contains("Project"), "expected Project in plan: {}", joined);
  assert!(joined.contains("Filter"), "expected Filter in plan: {}", joined);
  assert!(joined.contains("SeqScan"), "expected SeqScan in plan: {}", joined);
}

#[test]
fn test_explain_extended_contains_all_sections() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  let rows = query(&mut db, "EXPLAIN EXTENDED SELECT a FROM t");
  let plan: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  let joined = plan.join("\n");
  assert!(joined.contains("== Unresolved Plan =="), "missing unresolved section: {}", joined);
  assert!(joined.contains("== Resolved Plan =="), "missing resolved section: {}", joined);
  assert!(joined.contains("== Physical Plan =="), "missing physical section: {}", joined);
}

#[test]
fn test_explain_extended_unresolved_has_unresolved_nodes() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  let rows = query(&mut db, "EXPLAIN EXTENDED SELECT a FROM t");
  let plan: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  let joined = plan.join("\n");
  // Unresolved section uses Unresolved* node names.
  let unresolved_section = joined.split("== Resolved Plan ==").next().unwrap();
  assert!(
    unresolved_section.contains("Unresolved"),
    "expected Unresolved nodes: {}",
    unresolved_section
  );
  // Physical section uses physical node names (no Unresolved prefix).
  let physical_section = joined.split("== Physical Plan ==").nth(1).unwrap();
  assert!(
    !physical_section.contains("Unresolved"),
    "unexpected Unresolved in physical: {}",
    physical_section
  );
  assert!(
    physical_section.contains("SeqScan"),
    "expected SeqScan in physical: {}",
    physical_section
  );
}

#[test]
fn test_explain_show_tables() {
  // EXPLAIN works on non-SELECT statements too.
  let mut db = setup();
  let rows = query(&mut db, "EXPLAIN SHOW TABLES");
  assert!(!rows.is_empty());
  let joined: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  let plan = joined.join("\n");
  assert!(joined.iter().any(|l| !l.is_empty()), "plan should not be empty: {}", plan);
}

//=========
// _rowid_
//=========

#[test]
fn test_rowid_explicit_select() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (42)",
  ]);
  // _rowid_ can be selected explicitly and returns a non-null BIGINT value.
  let rows = query(&mut db, "SELECT _rowid_ FROM t");
  assert_eq!(rows.len(), 1);
  assert!(!rows[0].is_null(0));
}

#[test]
fn test_rowid_not_in_star() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
  ]);
  // SELECT * must not include _rowid_.
  let rows = query(&mut db, "SELECT * FROM t");
  assert_eq!(rows.len(), 1);
  assert_eq!(rows[0].num_fields(), 1);
  assert_eq!(rows[0].get_i32(0), 1);
}

#[test]
fn test_rowid_unique_per_row() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
    "INSERT INTO t VALUES (2)",
  ]);
  let rows = query(&mut db, "SELECT _rowid_ FROM t");
  assert_eq!(rows.len(), 2);
  // Each row must have a distinct rowid.
  let id0 = rows[0].get_i64(0);
  let id1 = rows[1].get_i64(0);
  assert_ne!(id0, id1);
}

#[test]
fn test_rowid_reserved_name_in_create_table() {
  let mut db = setup();
  query_err(&mut db, "CREATE TABLE t (_rowid_ INT)", "cannot be used in CREATE TABLE");
  query_err(&mut db, "CREATE TABLE t (a INT, _rowid_ TEXT)", "cannot be used in CREATE TABLE");
}

#[test]
fn test_rowid_reserved_name_in_insert() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  query_err(&mut db, "INSERT INTO t (_rowid_) VALUES (1)", "cannot be used in INSERT");
  query_err(&mut db, "INSERT INTO t (a, _rowid_) VALUES (1, 2)", "cannot be used in INSERT");
}

//=============
// DELETE FROM
//=============

#[test]
fn test_delete_all_rows() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
    "INSERT INTO t VALUES (2)",
    "INSERT INTO t VALUES (3)",
  ]);
  let rows = query(&mut db, "DELETE FROM t");
  assert_rows(&rows, &[&[Val::BigInt(3)]]);
  let rows = query(&mut db, "SELECT a FROM t");
  assert_rows(&rows, &[]);
}

#[test]
fn test_delete_with_where() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
    "INSERT INTO t VALUES (2)",
    "INSERT INTO t VALUES (3)",
  ]);
  let rows = query(&mut db, "DELETE FROM t WHERE a > 1");
  assert_rows(&rows, &[&[Val::BigInt(2)]]);
  let rows = query(&mut db, "SELECT a FROM t");
  assert_rows(&rows, &[&[Val::Int(1)]]);
}

#[test]
fn test_delete_no_match() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
    "INSERT INTO t VALUES (2)",
  ]);
  let rows = query(&mut db, "DELETE FROM t WHERE a > 100");
  assert_rows(&rows, &[&[Val::BigInt(0)]]);
  let rows = query(&mut db, "SELECT a FROM t");
  assert_rows(&rows, &[&[Val::Int(1)], &[Val::Int(2)]]);
}

#[test]
fn test_delete_by_rowid() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (10)",
    "INSERT INTO t VALUES (20)",
  ]);
  let rows = query(&mut db, "SELECT _rowid_, a FROM t");
  let rowid = rows[0].get_i64(0);
  query(&mut db, &format!("DELETE FROM t WHERE _rowid_ = {}", rowid));
  let rows = query(&mut db, "SELECT a FROM t");
  assert_rows(&rows, &[&[Val::Int(20)]]);
}

#[test]
fn test_delete_empty_table() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  let rows = query(&mut db, "DELETE FROM t");
  assert_rows(&rows, &[&[Val::BigInt(0)]]);
}

#[test]
fn test_delete_rows_affected() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
    "INSERT INTO t VALUES (2)",
    "INSERT INTO t VALUES (3)",
  ]);
  let rows = query(&mut db, "DELETE FROM t WHERE a = 2");
  assert_rows(&rows, &[&[Val::BigInt(1)]]);
}

#[test]
fn test_delete_rollback() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
    "INSERT INTO t VALUES (2)",
    "INSERT INTO t VALUES (3)",
  ]);
  query_txn_rollback(&mut db, &["DELETE FROM t"]);
  let rows = query(&mut db, "SELECT a FROM t");
  assert_rows(&rows, &[
    &[Val::Int(1)],
    &[Val::Int(2)],
    &[Val::Int(3)],
  ]);
}

#[test]
fn test_delete_from_subquery_is_an_error() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  for sql in [
    "DELETE FROM (SELECT a FROM t)",
    "DELETE FROM (SELECT a FROM t) q WHERE q.a = 1",
  ] {
    query_err(&mut db, sql, "DELETE FROM requires a table");
  }
}

//====================
// Not allowed changes
//====================

#[test]
fn test_drop_schema_not_empty() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE SCHEMA s",
    "CREATE TABLE s.t (a INT)",
    "INSERT INTO s.t VALUES (1)",
  ]);
  query_err(&mut db, "DROP SCHEMA s", "Schema is not empty: s");
  // Nothing has been dropped.
  let rows = query(&mut db, "SELECT a FROM s.t");
  assert_rows(&rows, &[&[Val::Int(1)]]);

  query(&mut db, "DROP SCHEMA s CASCADE");
  query_err(&mut db, "SELECT a FROM s.t", "Schema s does not exist");
}

#[test]
fn test_information_schema_cannot_be_modified() {
  let mut db = setup();
  for sql in [
    "CREATE SCHEMA \"Information_Schema\"",
    "DROP SCHEMA information_schema",
    "DROP SCHEMA information_schema CASCADE",
    "CREATE TABLE information_schema.t (a INT)",
    "DROP TABLE information_schema.columns",
    "INSERT INTO information_schema.schemata VALUES ('s')",
    "INSERT INTO information_schema.schemata SELECT 's'",
    "DELETE FROM information_schema.schemata",
    "DELETE FROM information_schema.schemata s WHERE s.schema_name = 'default'",
  ] {
    query_err(&mut db, sql, "Cannot modify information_schema");
  }
  query_err(&mut db, "CREATE SCHEMA information_schema", "already exists");
  // The views still work.
  let rows = query(&mut db, "SELECT schema_name FROM information_schema.schemata ORDER BY 1");
  assert_rows(&rows, &[&[Val::Text("default")], &[Val::Text("information_schema")]]);
}

// Creates the table `t (a INT, b TEXT)` with the values 0..n in `a`.
// A few hundred rows are enough for the table to take many pages.
fn setup_large_table(db: &mut Database, n: i32) {
  let values: Vec<String> = (0..n).map(|i| format!("({}, 'value {}')", i, i)).collect();
  query_txn_commit(db, &[
    "CREATE TABLE t (a INT, b TEXT)",
    &format!("INSERT INTO t VALUES {}", values.join(", ")),
  ]);
}

#[test]
fn test_delete_all_rows_multiple_pages() {
  let mut db = setup();
  setup_large_table(&mut db, 3000);
  let rows = query(&mut db, "DELETE FROM t");
  assert_rows(&rows, &[&[Val::BigInt(3000)]]);
  let rows = query(&mut db, "SELECT count(*) FROM t");
  assert_rows(&rows, &[&[Val::BigInt(0)]]);
}

#[test]
fn test_delete_with_where_multiple_pages() {
  let mut db = setup();
  setup_large_table(&mut db, 3000);
  // Deletes every other row, so that every page of the table changes.
  let rows = query(&mut db, "DELETE FROM t WHERE a / 2 * 2 = a");
  assert_rows(&rows, &[&[Val::BigInt(1500)]]);
  let rows = query(&mut db, "SELECT a FROM t ORDER BY a");
  let actual: Vec<i32> = rows.iter().map(|row| row.get_i32(0)).collect();
  let expected: Vec<i32> = (0..3000).filter(|i| i % 2 == 1).collect();
  assert_eq!(actual, expected);
}

#[test]
fn test_insert_select_from_same_table_multiple_pages() {
  let mut db = setup();
  setup_large_table(&mut db, 3000);
  let rows = query(&mut db, "INSERT INTO t SELECT a + 3000, b FROM t");
  assert_rows(&rows, &[&[Val::BigInt(3000)]]);
  let rows = query(&mut db, "SELECT a FROM t ORDER BY a");
  let actual: Vec<i32> = rows.iter().map(|row| row.get_i32(0)).collect();
  assert_eq!(actual, (0..6000).collect::<Vec<i32>>());
}

#[test]
fn test_insert_select_from_same_table_in_subquery_multiple_pages() {
  let mut db = setup();
  setup_large_table(&mut db, 3000);
  let rows = query(
    &mut db,
    "INSERT INTO t SELECT q.a, q.b FROM (SELECT * FROM t) q WHERE q.a < 2000"
  );
  assert_rows(&rows, &[&[Val::BigInt(2000)]]);
  let rows = query(&mut db, "SELECT count(*) FROM t");
  assert_rows(&rows, &[&[Val::BigInt(5000)]]);
}

#[test]
fn test_select_is_not_affected_by_later_statements() {
  let mut db = setup();
  setup_large_table(&mut db, 3000);
  let mut actual = db.with_transaction(|txn| {
    // The rows are read after the table has been changed.
    let result = txn.execute("SELECT a FROM t")?;
    txn.execute("DELETE FROM t WHERE a < 2000")?;
    txn.execute("INSERT INTO t VALUES (3000, 'new')")?;
    result.rows.map(|row| row.map(|row| row.get_i32(0))).collect::<Res<Vec<i32>>>()
  }).unwrap();
  actual.sort();
  assert_eq!(actual, (0..3000).collect::<Vec<i32>>());
  let rows = query(&mut db, "SELECT count(*) FROM t");
  assert_rows(&rows, &[&[Val::BigInt(1001)]]);
}

#[test]
fn test_insert_select_from_self_join_multiple_pages() {
  let mut db = setup();
  setup_large_table(&mut db, 400);
  let rows = query(
    &mut db,
    "INSERT INTO t SELECT x.a + 400, y.b FROM t x JOIN t y ON x.a = y.a"
  );
  assert_rows(&rows, &[&[Val::BigInt(400)]]);
  let rows = query(&mut db, "SELECT a FROM t ORDER BY a");
  let actual: Vec<i32> = rows.iter().map(|row| row.get_i32(0)).collect();
  assert_eq!(actual, (0..800).collect::<Vec<i32>>());
}

// Asserts that reading the rows returns an error, because the data has changed since.
fn assert_result_not_valid(mut rows: RowIter, msg: &str) {
  match rows.by_ref().collect::<Res<Vec<Row>>>() {
    Ok(rows) => panic!("expected an error, got {} rows: {}", rows.len(), msg),
    Err(err) => assert!(err.to_string().contains("no longer valid"), "{}: {}", msg, err),
  }
  // The error is returned once.
  assert!(rows.next().is_none(), "{}", msg);
}

#[test]
fn test_result_is_not_valid_after_changes_are_committed() {
  // The table takes one page or many.
  for n in [3, 3000] {
    let mut db = setup();
    setup_large_table(&mut db, n);
    let result = db.with_transaction(|txn| {
      let result = txn.execute("SELECT a FROM t")?;
      txn.execute("INSERT INTO t VALUES (-1, 'new')")?;
      Ok(result)
    }).unwrap();
    assert_result_not_valid(result.rows, &format!("{} rows", n));
  }
}

#[test]
fn test_result_is_not_valid_after_changes_are_rolled_back() {
  for n in [3, 3000] {
    let mut db = setup();
    setup_large_table(&mut db, n);
    let result = db.with_transaction(|txn| {
      txn.execute("INSERT INTO t VALUES (-1, 'new')")?;
      let result = txn.execute("SELECT a FROM t")?;
      txn.rollback();
      Ok(result)
    }).unwrap();
    assert_result_not_valid(result.rows, &format!("{} rows", n));
  }
}

#[test]
fn test_result_is_not_valid_after_changes_in_a_later_transaction() {
  for n in [3, 3000] {
    let mut db = setup();
    setup_large_table(&mut db, n);
    let mut result = db.with_transaction(|txn| txn.execute("SELECT a FROM t")).unwrap();
    // Nothing has changed yet.
    assert!(result.rows.next().unwrap().is_ok());
    query(&mut db, "SELECT count(*) FROM t");
    assert!(result.rows.next().unwrap().is_ok());

    query(&mut db, "DELETE FROM t WHERE a = 0");
    assert_result_not_valid(result.rows, &format!("{} rows", n));
  }
}

#[test]
fn test_result_is_valid_after_a_read_only_transaction() {
  let mut db = setup();
  setup_large_table(&mut db, 3000);
  let result = db.with_transaction(|txn| txn.execute("SELECT a FROM t")).unwrap();
  assert_eq!(result.rows.map(|row| row.unwrap()).count(), 3000);
}

//===========
// CASE WHEN
//===========

#[test]
fn test_case_when_searched_basic() {
  let mut db = setup();
  let rows = query(&mut db, "SELECT CASE WHEN 1 = 1 THEN 'yes' ELSE 'no' END");
  assert_rows(&rows, &[&[Val::Text("yes")]]);
}

#[test]
fn test_case_when_searched_no_match_else() {
  let mut db = setup();
  let rows = query(&mut db, "SELECT CASE WHEN 1 = 2 THEN 'yes' ELSE 'no' END");
  assert_rows(&rows, &[&[Val::Text("no")]]);
}

#[test]
fn test_case_when_searched_no_match_no_else() {
  let mut db = setup();
  let rows = query(&mut db, "SELECT CASE WHEN 1 = 2 THEN 'yes' END");
  assert_rows(&rows, &[&[Val::Null]]);
}

#[test]
fn test_case_when_searched_multiple_branches() {
  let mut db = setup();
  let rows = query(
    &mut db,
    "SELECT CASE WHEN 1 = 2 THEN 'a' WHEN 1 = 1 THEN 'b' ELSE 'c' END",
  );
  assert_rows(&rows, &[&[Val::Text("b")]]);
}


#[test]
fn test_case_when_with_column() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE t (a INT)",
    "INSERT INTO t VALUES (1)",
    "INSERT INTO t VALUES (2)",
    "INSERT INTO t VALUES (3)",
  ]);
  let rows = query(
    &mut db,
    "SELECT CASE WHEN a = 1 THEN 'one' WHEN a = 2 THEN 'two' ELSE 'other' END FROM t",
  );
  assert_rows(&rows, &[
    &[Val::Text("one")],
    &[Val::Text("two")],
    &[Val::Text("other")],
  ]);
}

#[test]
fn test_case_when_type_promotion() {
  let mut db = setup();
  // INT and DOUBLE branches: result should be DOUBLE
  let rows = query(&mut db, "SELECT CASE WHEN true THEN 1 ELSE 2.0 END");
  assert_rows(&rows, &[&[Val::Double(1.0)]]);
}

#[test]
fn test_case_when_null_branch() {
  let mut db = setup();
  let rows = query(&mut db, "SELECT CASE WHEN false THEN 'a' ELSE NULL END");
  assert_rows(&rows, &[&[Val::Null]]);
}


#[test]
fn test_case_when_err_non_bool_condition() {
  let mut db = setup();
  query_err(&mut db, "SELECT CASE WHEN 1 THEN 'a' END", "BOOL type");
}

#[test]
fn test_case_when_err_incompatible_branch_types() {
  let mut db = setup();
  query_err(
    &mut db,
    "SELECT CASE WHEN true THEN 1 ELSE 'text' END",
    "Incompatible CASE WHEN branch result types",
  );
}

//=====================================
// ORDER BY / GROUP BY / JOIN (parsed only)
//=====================================

#[test]
fn test_order_by_parse_error_still_reported() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  query_err(&mut db, "SELECT a FROM t ORDER BY a NULLS", "Expected FIRST or LAST after NULLS");
}

#[test]
fn test_order_by_parse_errors() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  query_err(&mut db, "SELECT a FROM t ORDER a", "Expected BY after ORDER");
  query_err(&mut db, "SELECT * FROM t JOIN u", "Expected ON after the joined table");
}

//=====================================================
// Column positions above projections and subqueries
//=====================================================

fn setup_ab() -> Database {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT, b INT)");
  query(&mut db, "INSERT INTO t VALUES (1, 10), (2, 20), (3, 30)");
  db
}

#[test]
fn test_subquery_reordered_columns_select() {
  let mut db = setup_ab();
  let rows = query(&mut db, "SELECT a FROM (SELECT b, a FROM t) s");
  assert_rows(&rows, &[&[Val::Int(1)], &[Val::Int(2)], &[Val::Int(3)]]);
}

#[test]
fn test_subquery_reordered_columns_star() {
  let mut db = setup_ab();
  let rows = query(&mut db, "SELECT * FROM (SELECT b, a FROM t) s");
  assert_rows(
    &rows,
    &[&[Val::Int(10), Val::Int(1)], &[Val::Int(20), Val::Int(2)], &[Val::Int(30), Val::Int(3)]]
  );
}

#[test]
fn test_subquery_reordered_columns_filter() {
  let mut db = setup_ab();
  let rows = query(&mut db, "SELECT * FROM (SELECT b, a FROM t) s WHERE a > 1");
  assert_rows(&rows, &[&[Val::Int(20), Val::Int(2)], &[Val::Int(30), Val::Int(3)]]);
}

#[test]
fn test_subquery_aliased_expression_not_recomputed() {
  let mut db = setup_ab();
  let rows = query(&mut db, "SELECT * FROM (SELECT a + 1 AS x FROM t) s WHERE x > 2");
  assert_rows(&rows, &[&[Val::Int(3)], &[Val::Int(4)]]);
  let rows = query(&mut db, "SELECT x + 1 FROM (SELECT a + 1 AS x FROM t) s");
  assert_rows(&rows, &[&[Val::Int(3)], &[Val::Int(4)], &[Val::Int(5)]]);
}

#[test]
fn test_subquery_column_dropped_and_reordered() {
  let mut db = setup_ab();
  query(&mut db, "CREATE TABLE w (a INT, b TEXT, c INT)");
  query(&mut db, "INSERT INTO w VALUES (1, 'x', 100), (2, 'y', 200)");
  let rows = query(&mut db, "SELECT c, b FROM (SELECT c, a, b FROM w) s");
  assert_rows(&rows, &[&[Val::Int(100), Val::Text("x")], &[Val::Int(200), Val::Text("y")]]);
}

#[test]
fn test_subquery_nested() {
  let mut db = setup_ab();
  let rows = query(
    &mut db,
    "SELECT q FROM (SELECT b AS p, a AS q FROM (SELECT b, a FROM t) s) r WHERE p > 10"
  );
  assert_rows(&rows, &[&[Val::Int(2)], &[Val::Int(3)]]);
}

#[test]
fn test_subquery_constant_columns() {
  let mut db = setup();
  let rows = query(&mut db, "SELECT y, x FROM (SELECT 1 AS x, 'k' AS y) s");
  assert_rows(&rows, &[&[Val::Text("k"), Val::Int(1)]]);
}

#[test]
fn test_insert_values_widening_keeps_every_row() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a BIGINT, b INT)");
  query(&mut db, "INSERT INTO t VALUES (1, 10), (2, 20), (3, 30)");
  let rows = query(&mut db, "SELECT * FROM t");
  assert_rows(
    &rows,
    &[
      &[Val::BigInt(1), Val::Int(10)],
      &[Val::BigInt(2), Val::Int(20)],
      &[Val::BigInt(3), Val::Int(30)],
    ]
  );
}

#[test]
fn test_insert_select_reordered_columns_with_widening() {
  let mut db = setup_ab();
  query(&mut db, "CREATE TABLE u (x BIGINT, y INT)");
  query(&mut db, "INSERT INTO u (y, x) SELECT b, a FROM t");
  let rows = query(&mut db, "SELECT * FROM u");
  assert_rows(
    &rows,
    &[
      &[Val::BigInt(1), Val::Int(10)],
      &[Val::BigInt(2), Val::Int(20)],
      &[Val::BigInt(3), Val::Int(30)],
    ]
  );
}

//==========
// ORDER BY
//==========

// Table t(a INT, b TEXT) with a NULL, duplicate keys, and rows inserted out of order.
fn setup_sortable() -> Database {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT, b TEXT)");
  query(
    &mut db,
    "INSERT INTO t VALUES (2, 'x'), (NULL, 'n'), (1, 'z'), (3, 'y'), (1, 'a')"
  );
  db
}

#[test]
fn test_order_by_default_is_ascending_nulls_last() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "SELECT a, b FROM t ORDER BY a, b");
  assert_rows(
    &rows,
    &[
      &[Val::Int(1), Val::Text("a")],
      &[Val::Int(1), Val::Text("z")],
      &[Val::Int(2), Val::Text("x")],
      &[Val::Int(3), Val::Text("y")],
      &[Val::Null, Val::Text("n")],
    ]
  );
}

#[test]
fn test_order_by_desc_default_is_nulls_first() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "SELECT a FROM t ORDER BY a DESC");
  assert_rows(
    &rows,
    &[&[Val::Null], &[Val::Int(3)], &[Val::Int(2)], &[Val::Int(1)], &[Val::Int(1)]]
  );
}

#[test]
fn test_order_by_explicit_nulls_placement() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "SELECT a FROM t ORDER BY a NULLS FIRST");
  assert_rows(
    &rows,
    &[&[Val::Null], &[Val::Int(1)], &[Val::Int(1)], &[Val::Int(2)], &[Val::Int(3)]]
  );
  let rows = query(&mut db, "SELECT a FROM t ORDER BY a DESC NULLS LAST");
  assert_rows(
    &rows,
    &[&[Val::Int(3)], &[Val::Int(2)], &[Val::Int(1)], &[Val::Int(1)], &[Val::Null]]
  );
}

#[test]
fn test_order_by_multiple_keys_and_directions() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "SELECT a, b FROM t WHERE a IS NOT NULL ORDER BY a DESC, b DESC");
  assert_rows(
    &rows,
    &[
      &[Val::Int(3), Val::Text("y")],
      &[Val::Int(2), Val::Text("x")],
      &[Val::Int(1), Val::Text("z")],
      &[Val::Int(1), Val::Text("a")],
    ]
  );
}

#[test]
fn test_order_by_text() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "SELECT b FROM t ORDER BY b");
  assert_rows(
    &rows,
    &[&[Val::Text("a")], &[Val::Text("n")], &[Val::Text("x")], &[Val::Text("y")], &[Val::Text("z")]]
  );
}

#[test]
fn test_order_by_alias() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "SELECT b AS name FROM t WHERE a = 1 ORDER BY name DESC");
  assert_rows(&rows, &[&[Val::Text("z")], &[Val::Text("a")]]);
}

#[test]
fn test_order_by_position() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "SELECT b, a FROM t WHERE a IS NOT NULL ORDER BY 2 DESC, 1");
  assert_rows(
    &rows,
    &[
      &[Val::Text("y"), Val::Int(3)],
      &[Val::Text("x"), Val::Int(2)],
      &[Val::Text("a"), Val::Int(1)],
      &[Val::Text("z"), Val::Int(1)],
    ]
  );
}

#[test]
fn test_order_by_column_that_is_not_selected() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "SELECT b FROM t ORDER BY a, b");
  assert_rows(
    &rows,
    &[&[Val::Text("a")], &[Val::Text("z")], &[Val::Text("x")], &[Val::Text("y")], &[Val::Text("n")]]
  );
}

#[test]
fn test_order_by_position_and_not_selected_column() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "SELECT a + 10 AS x FROM t WHERE a IS NOT NULL ORDER BY 1 DESC, b");
  assert_rows(&rows, &[&[Val::Int(13)], &[Val::Int(12)], &[Val::Int(11)], &[Val::Int(11)]]);
}

#[test]
fn test_order_by_keys_are_resolved_independently() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE u (a INT, b INT, c INT)",
    "INSERT INTO u VALUES (1, 10, 5), (2, 10, 4), (3, 20, 3), (3, 20, 2)",
  ]);

  // `a` is the alias, with or without a key that is not selected.
  let expected: &[&[Val]] = &[&[Val::Int(-3)], &[Val::Int(-3)], &[Val::Int(-2)], &[Val::Int(-1)]];
  for sql in [
    "SELECT -a AS a FROM u ORDER BY a",
    "SELECT -a AS a FROM u ORDER BY a, c",
    "SELECT -a AS a FROM u ORDER BY 1, c",
    "SELECT q.a FROM (SELECT -a AS a FROM u ORDER BY a, c) q",
  ] {
    assert_rows(&query(&mut db, sql), expected);
  }

  // An alias, an expression over an alias, and columns that are not selected.
  let rows = query(&mut db, "SELECT b AS x, a FROM u ORDER BY x DESC, c");
  assert_rows(&rows, &[
    &[Val::Int(20), Val::Int(3)],
    &[Val::Int(20), Val::Int(3)],
    &[Val::Int(10), Val::Int(2)],
    &[Val::Int(10), Val::Int(1)],
  ]);
  let rows = query(&mut db, "SELECT a + 1.5 AS x FROM u ORDER BY c / 4, x * 2 DESC, u.b LIMIT 3");
  assert_rows(&rows, &[&[Val::Double(4.5)], &[Val::Double(4.5)], &[Val::Double(3.5)]]);

  // The same for an aggregate query, where `b` is a group that is not selected.
  let rows = query(&mut db, "SELECT -count(*) AS a FROM u GROUP BY a, b ORDER BY a, b");
  assert_rows(&rows, &[&[Val::BigInt(-2)], &[Val::BigInt(-1)], &[Val::BigInt(-1)]]);

  // A single key cannot use both an alias and a column that is not selected.
  query_err(&mut db, "SELECT a AS x FROM u ORDER BY x + c", "Unknown expressions found");
  query_err(&mut db, "SELECT a AS x FROM u ORDER BY x, d", "Unknown expressions found");
  query_err(&mut db, "SELECT a AS x FROM u ORDER BY 2, c", "position 2 is not in select list");
}

#[test]
fn test_order_by_ambiguous_reference() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE u (a INT, b INT, c INT)",
    "INSERT INTO u VALUES (1, 3, 0), (2, 2, 0), (3, 1, 0)",
  ]);

  // `a` is -a in the select list and a column of the table, and `c` or count(*) is not selected.
  for sql in [
    "SELECT -a AS a FROM u ORDER BY a + c",
    "SELECT -a AS a FROM u ORDER BY b, CASE WHEN c = 0 THEN a END",
    "SELECT b AS a FROM u ORDER BY a + c",
    "SELECT -a AS a FROM u GROUP BY a, c ORDER BY a + c",
    "SELECT -a AS a FROM u GROUP BY a ORDER BY a + count(*)",
  ] {
    query_err(&mut db, sql, "Ambiguous reference a in ORDER BY");
  }

  let ascending: &[&[Val]] = &[&[Val::Int(1)], &[Val::Int(2)], &[Val::Int(3)]];
  let negated: &[&[Val]] = &[&[Val::Int(-1)], &[Val::Int(-2)], &[Val::Int(-3)]];
  for (sql, expected) in [
    // The name has the same value in both.
    ("SELECT a FROM u ORDER BY a + c", ascending),
    ("SELECT a AS a FROM u ORDER BY a + c", ascending),
    ("SELECT q.a FROM (SELECT a, c FROM u) q ORDER BY a + c", ascending),
    ("SELECT a FROM u GROUP BY a ORDER BY a + count(*)", ascending),
    // A qualified name is a column of the table.
    ("SELECT -a AS a FROM u ORDER BY u.a + c", negated),
    ("SELECT -a AS a FROM u GROUP BY a ORDER BY u.a + count(*)", negated),
    // The argument of an aggregate function is a column of the table.
    ("SELECT -a AS a FROM u GROUP BY a ORDER BY sum(a)", negated),
  ] {
    assert_rows(&query(&mut db, sql), expected);
  }
}

#[test]
fn test_order_by_expression() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "SELECT a FROM t WHERE a IS NOT NULL ORDER BY 0 - a, b");
  assert_rows(&rows, &[&[Val::Int(3)], &[Val::Int(2)], &[Val::Int(1)], &[Val::Int(1)]]);
}

#[test]
fn test_order_by_with_limit() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "SELECT a, b FROM t ORDER BY a DESC, b LIMIT 2");
  assert_rows(&rows, &[&[Val::Null, Val::Text("n")], &[Val::Int(3), Val::Text("y")]]);
}

#[test]
fn test_order_by_in_subquery() {
  let mut db = setup_sortable();
  let rows = query(
    &mut db,
    "SELECT b FROM (SELECT b, a FROM t WHERE a IS NOT NULL ORDER BY a DESC, b) s LIMIT 3"
  );
  assert_rows(&rows, &[&[Val::Text("y")], &[Val::Text("x")], &[Val::Text("a")]]);
}

#[test]
fn test_order_by_over_subquery() {
  let mut db = setup_sortable();
  let rows = query(
    &mut db,
    "SELECT * FROM (SELECT b, a FROM t) s WHERE a IS NOT NULL ORDER BY b DESC LIMIT 2"
  );
  assert_rows(
    &rows,
    &[&[Val::Text("z"), Val::Int(1)], &[Val::Text("y"), Val::Int(3)]]
  );
}

#[test]
fn test_order_by_empty_table() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  assert_rows(&query(&mut db, "SELECT a FROM t ORDER BY a"), &[]);
}

#[test]
fn test_order_by_without_from() {
  let mut db = setup();
  assert_rows(&query(&mut db, "SELECT 1 AS x ORDER BY 1"), &[&[Val::Int(1)]]);
}

#[test]
fn test_order_by_insert_select_keeps_order() {
  let mut db = setup_sortable();
  query(&mut db, "CREATE TABLE sorted (a BIGINT, b TEXT)");
  query(&mut db, "INSERT INTO sorted SELECT a, b FROM t WHERE a IS NOT NULL ORDER BY a DESC, b");
  let rows = query(&mut db, "SELECT a, b FROM sorted");
  assert_rows(
    &rows,
    &[
      &[Val::BigInt(3), Val::Text("y")],
      &[Val::BigInt(2), Val::Text("x")],
      &[Val::BigInt(1), Val::Text("a")],
      &[Val::BigInt(1), Val::Text("z")],
    ]
  );
}

#[test]
fn test_order_by_numeric_types() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE n (i BIGINT, f FLOAT, d DOUBLE, t BOOL)");
  query(&mut db, "INSERT INTO n VALUES (CAST(5 AS BIGINT), CAST(2.5 AS FLOAT), 0.5, true)");
  query(&mut db, "INSERT INTO n VALUES (CAST(-7 AS BIGINT), CAST(-1.5 AS FLOAT), -0.5, false)");
  query(&mut db, "INSERT INTO n VALUES (9000000000, CAST(0.0 AS FLOAT), 100.0, true)");
  let rows = query(&mut db, "SELECT i FROM n ORDER BY i");
  assert_rows(&rows, &[&[Val::BigInt(-7)], &[Val::BigInt(5)], &[Val::BigInt(9000000000)]]);
  let rows = query(&mut db, "SELECT f FROM n ORDER BY f DESC");
  assert_rows(&rows, &[&[Val::Float(2.5)], &[Val::Float(0.0)], &[Val::Float(-1.5)]]);
  let rows = query(&mut db, "SELECT d FROM n ORDER BY d");
  assert_rows(&rows, &[&[Val::Double(-0.5)], &[Val::Double(0.5)], &[Val::Double(100.0)]]);
  let rows = query(&mut db, "SELECT i FROM n ORDER BY t, i DESC");
  assert_rows(&rows, &[&[Val::BigInt(-7)], &[Val::BigInt(9000000000)], &[Val::BigInt(5)]]);
}

#[test]
fn test_order_by_nan_is_greatest() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE d (x DOUBLE)");
  query(
    &mut db,
    "INSERT INTO d VALUES (1.5), (CAST('NaN' AS DOUBLE)), (-3.0), (NULL), (CAST('NaN' AS DOUBLE))"
  );
  let rows = query(&mut db, "SELECT x FROM d WHERE x IS NOT NULL ORDER BY x");
  assert_eq!(rows.len(), 4);
  assert_eq!(rows[0].get_f64(0), -3.0);
  assert_eq!(rows[1].get_f64(0), 1.5);
  assert!(rows[2].get_f64(0).is_nan());
  assert!(rows[3].get_f64(0).is_nan());
  // NULLs are larger than NaN by default, and come first when descending.
  let rows = query(&mut db, "SELECT x FROM d ORDER BY x DESC");
  assert!(rows[0].is_null(0));
  assert!(rows[1].get_f64(0).is_nan());
  assert!(rows[2].get_f64(0).is_nan());
  assert_eq!(rows[3].get_f64(0), 1.5);
  assert_eq!(rows[4].get_f64(0), -3.0);
}

#[test]
fn test_order_by_runtime_error_in_key() {
  let mut db = setup_sortable();
  query_err(&mut db, "SELECT a FROM t ORDER BY a / (a - a)", "Division by zero");
}

#[test]
fn test_order_by_explain() {
  let mut db = setup_sortable();
  let rows = query(&mut db, "EXPLAIN SELECT b FROM t ORDER BY a DESC");
  let lines: Vec<String> = rows.iter().map(|r| r.get_str(0).to_string()).collect();
  assert_eq!(lines[0], "Project(b:1:TEXT)");
  assert_eq!(lines[1], "+- Sort(a:0:INT DESC NULLS FIRST)");
  assert_eq!(lines[2], "   +- SeqScan(default.t)");
}

#[test]
fn test_order_by_errors() {
  let mut db = setup_sortable();
  query_err(&mut db, "SELECT a FROM t ORDER BY zzz", "Unknown expressions found");
  query_err(&mut db, "SELECT a FROM t ORDER BY 2", "ORDER BY position 2 is not in select list");
  query_err(&mut db, "SELECT a FROM t ORDER BY 0", "ORDER BY position 0 is not in select list");
  query_err(&mut db, "SELECT a, a FROM t ORDER BY a", "Duplicate expressions found");
  query_err(&mut db, "SELECT a FROM t ORDER BY a + 'x'", "Analysis error");
}

//=======================================================
// INSERT ... VALUES with different types across rows
//=======================================================

// The type of each VALUES column is the widest type across all rows, not the type of the first
// row (SQL_SEMANTICS.md sections 3.1 and 11).

#[test]
fn test_insert_values_later_row_is_wider_than_first() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (x BIGINT)");
  query(&mut db, "INSERT INTO t VALUES (5), (9000000000)");
  let rows = query(&mut db, "SELECT x FROM t");
  assert_rows(&rows, &[&[Val::BigInt(5)], &[Val::BigInt(9000000000)]]);
}

#[test]
fn test_insert_values_later_row_too_wide_for_column() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (y INT)");
  // The value is BIGINT, which does not implicitly narrow to INT (section 11.1), so the whole
  // insert is rejected.
  query_err(
    &mut db,
    "INSERT INTO t VALUES (1), (9000000000)",
    "Expected INT type for expression ?col?:#0:BIGINT but received BIGINT in INSERT"
  );
  assert_rows(&query(&mut db, "SELECT y FROM t"), &[]);
}

#[test]
fn test_insert_values_int_then_double() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (z DOUBLE)");
  query(&mut db, "INSERT INTO t VALUES (1), (2.5)");
  let rows = query(&mut db, "SELECT z FROM t");
  assert_rows(&rows, &[&[Val::Double(1.0)], &[Val::Double(2.5)]]);
}

#[test]
fn test_insert_values_null_in_first_row() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a BIGINT)");
  query(&mut db, "INSERT INTO t VALUES (NULL), (9000000000), (NULL), (7)");
  let rows = query(&mut db, "SELECT a FROM t");
  assert_rows(
    &rows,
    &[&[Val::Null], &[Val::BigInt(9000000000)], &[Val::Null], &[Val::BigInt(7)]]
  );
}

#[test]
fn test_insert_values_null_in_later_row() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT, b TEXT)");
  query(&mut db, "INSERT INTO t VALUES (1, 'x'), (NULL, 'y'), (3, NULL)");
  let rows = query(&mut db, "SELECT a, b FROM t");
  assert_rows(
    &rows,
    &[
      &[Val::Int(1), Val::Text("x")],
      &[Val::Null, Val::Text("y")],
      &[Val::Int(3), Val::Null],
    ]
  );
}

#[test]
fn test_insert_values_only_nulls_in_a_column() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT, b TEXT)");
  query(&mut db, "INSERT INTO t VALUES (1, NULL), (2, NULL)");
  let rows = query(&mut db, "SELECT a, b FROM t");
  assert_rows(&rows, &[&[Val::Int(1), Val::Null], &[Val::Int(2), Val::Null]]);
}

#[test]
fn test_insert_values_null_into_not_null_column() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT NOT NULL)");
  // The NULL is in a later row: it is still caught, and nothing is inserted.
  query_err(&mut db, "INSERT INTO t VALUES (1), (NULL)", "violates NOT NULL constraint");
  assert_rows(&query(&mut db, "SELECT a FROM t"), &[]);
}

#[test]
fn test_insert_values_widens_each_column_independently() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a BIGINT, b DOUBLE, c TEXT)");
  query(&mut db, "INSERT INTO t VALUES (1, 2.5, 'x'), (4000000000, 3, NULL), (NULL, NULL, 'z')");
  let rows = query(&mut db, "SELECT a, b, c FROM t");
  assert_rows(
    &rows,
    &[
      &[Val::BigInt(1), Val::Double(2.5), Val::Text("x")],
      &[Val::BigInt(4000000000), Val::Double(3.0), Val::Null],
      &[Val::Null, Val::Null, Val::Text("z")],
    ]
  );
}

#[test]
fn test_insert_values_incompatible_types_across_rows() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  query_err(
    &mut db,
    "INSERT INTO t VALUES (1), ('x')",
    "Incompatible types INT and TEXT in column 1 of the values list"
  );
  query_err(
    &mut db,
    "INSERT INTO t VALUES (true), (false), (1)",
    "Incompatible types BOOL and INT in column 1 of the values list"
  );
  assert_rows(&query(&mut db, "SELECT a FROM t"), &[]);
}

#[test]
fn test_insert_values_multiple_columns_reordered() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a BIGINT, b INT)");
  query(&mut db, "INSERT INTO t (b, a) VALUES (1, 10), (2, 5000000000)");
  let rows = query(&mut db, "SELECT a, b FROM t");
  assert_rows(
    &rows,
    &[&[Val::BigInt(10), Val::Int(1)], &[Val::BigInt(5000000000), Val::Int(2)]]
  );
}

//=============================
// Quoted identifiers (13.2)
//=============================

#[test]
fn test_quoted_identifier_column_keeps_case() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (\"MyCol\" INT, \"my col\" INT, plain INT)");
  query(&mut db, "INSERT INTO t VALUES (1, 2, 3)");
  let rows = query(&mut db, "SELECT \"MyCol\", \"my col\", PLAIN, \"plain\" FROM t");
  assert_rows(&rows, &[&[Val::Int(1), Val::Int(2), Val::Int(3), Val::Int(3)]]);
  // The stored names have no quotes.
  let rows = query(&mut db, "DESCRIBE t");
  assert_rows(&rows, &[
    &[
      Val::Text("default"), Val::Text("t"), Val::Text("MyCol"),
      Val::Text("INT"), Val::Text("YES"), Val::Text("NO"),
    ],
    &[
      Val::Text("default"), Val::Text("t"), Val::Text("my col"),
      Val::Text("INT"), Val::Text("YES"), Val::Text("NO"),
    ],
    &[
      Val::Text("default"), Val::Text("t"), Val::Text("plain"),
      Val::Text("INT"), Val::Text("YES"), Val::Text("NO"),
    ],
    &[
      Val::Text("default"), Val::Text("t"), Val::Text("_rowid_"),
      Val::Text("BIGINT"), Val::Text("NO"), Val::Text("YES"),
    ],
  ]);
}

#[test]
fn test_quoted_identifier_is_case_sensitive() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (\"MyCol\" INT)");
  // A bare identifier is folded to lowercase, so it does not match "MyCol".
  query_err(&mut db, "SELECT MyCol FROM t", "Unknown expressions found");
  query_err(&mut db, "SELECT \"MYCOL\" FROM t", "Unknown expressions found");
  query_err(&mut db, "SELECT \"mycol\" FROM t", "Unknown expressions found");
}

#[test]
fn test_quoted_identifier_table_alias_and_qualifier() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE \"MyTable\" (a INT)");
  query(&mut db, "INSERT INTO \"MyTable\" VALUES (7)");
  let rows = query(&mut db, "SELECT a FROM \"MyTable\"");
  assert_rows(&rows, &[&[Val::Int(7)]]);
  query_err(&mut db, "SELECT a FROM mytable", "default.mytable does not exist");
  let rows = query(&mut db, "SELECT \"MyTable\".a AS \"Out Name\" FROM \"MyTable\"");
  assert_rows(&rows, &[&[Val::Int(7)]]);
  query_err(&mut db, "SELECT mytable.a FROM \"MyTable\"", "Unknown expressions found");
  // The alias of a subquery is a quoted identifier too.
  let rows = query(&mut db, "SELECT \"S\".a FROM (SELECT a FROM \"MyTable\") \"S\"");
  assert_rows(&rows, &[&[Val::Int(7)]]);
  query(&mut db, "DROP TABLE \"MyTable\"");
  query_err(&mut db, "SELECT a FROM \"MyTable\"", "does not exist");
}

#[test]
fn test_quoted_identifier_insert_column_list() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (\"A\" INT, b INT)");
  query(&mut db, "INSERT INTO t (b, \"A\") VALUES (2, 1)");
  let rows = query(&mut db, "SELECT \"A\", b FROM t");
  assert_rows(&rows, &[&[Val::Int(1), Val::Int(2)]]);
  query_err(&mut db, "INSERT INTO t (a) VALUES (1)", "a");
}

#[test]
fn test_quoted_identifier_schema() {
  let mut db = setup();
  query(&mut db, "CREATE SCHEMA \"MySchema\"");
  query(&mut db, "CREATE TABLE \"MySchema\".t (a INT)");
  query(&mut db, "INSERT INTO \"MySchema\".t VALUES (1)");
  let rows = query(&mut db, "SELECT a FROM \"MySchema\".t");
  assert_rows(&rows, &[&[Val::Int(1)]]);
  query_err(&mut db, "SELECT a FROM myschema.t", "myschema");
  query(&mut db, "DROP SCHEMA \"MySchema\" CASCADE");
}

//=========================
// Table aliases (14.3)
//=========================

#[test]
fn test_table_alias_qualifies_columns() {
  let mut db = setup_ab();
  let rows = query(&mut db, "SELECT x.a, x.b FROM t x WHERE x.a = 2");
  assert_rows(&rows, &[&[Val::Int(2), Val::Int(20)]]);
  let rows = query(&mut db, "SELECT x.a FROM t AS x ORDER BY x.a DESC LIMIT 1");
  assert_rows(&rows, &[&[Val::Int(3)]]);
  let rows = query(&mut db, "SELECT x.* FROM t x WHERE x.b = 10");
  assert_rows(&rows, &[&[Val::Int(1), Val::Int(10)]]);
  // Unqualified columns still work.
  let rows = query(&mut db, "SELECT a FROM t x WHERE b = 30");
  assert_rows(&rows, &[&[Val::Int(3)]]);
}

#[test]
fn test_table_alias_hides_table_name() {
  let mut db = setup_ab();
  query_err(&mut db, "SELECT t.a FROM t x", "Unknown expressions found");
  query_err(&mut db, "SELECT a FROM t x WHERE t.b = 10", "Unknown expressions found");
  query_err(&mut db, "SELECT t.* FROM t x", "Unknown expressions found");
  // Without an alias the table name works.
  let rows = query(&mut db, "SELECT t.a FROM t WHERE t.b = 10");
  assert_rows(&rows, &[&[Val::Int(1)]]);
}

#[test]
fn test_table_alias_in_subquery() {
  let mut db = setup_ab();
  let rows = query(&mut db, "SELECT s.a FROM (SELECT x.a FROM t x WHERE x.b > 10) s ORDER BY s.a");
  assert_rows(&rows, &[&[Val::Int(2)], &[Val::Int(3)]]);
}

#[test]
fn test_star_with_unknown_qualifier_is_an_error() {
  let mut db = setup_ab();
  query_err(&mut db, "SELECT zzz.* FROM t", "Unknown expressions found");
  query_err(&mut db, "SELECT t.*, zzz.* FROM t", "Unknown expressions found");
  // A subquery alias hides the names inside it.
  query_err(&mut db, "SELECT t.* FROM (SELECT a FROM t) s", "Unknown expressions found");
  let rows = query(&mut db, "SELECT s.* FROM (SELECT a FROM t) s WHERE s.a = 1");
  assert_rows(&rows, &[&[Val::Int(1)]]);
}

//=======================
// CAST over columns
//=======================

#[test]
fn test_cast_of_column() {
  let mut db = setup_ab();
  let rows = query(&mut db, "SELECT CAST(a AS BIGINT), CAST(b AS DOUBLE) FROM t WHERE a = 2");
  assert_rows(&rows, &[&[Val::BigInt(2), Val::Double(20.0)]]);
  let rows = query(&mut db, "SELECT CAST(a AS BIGINT) + 1 FROM t ORDER BY a LIMIT 1");
  assert_rows(&rows, &[&[Val::BigInt(2)]]);
  let rows = query(&mut db, "SELECT a FROM t WHERE CAST(b AS BIGINT) = 30");
  assert_rows(&rows, &[&[Val::Int(3)]]);
}

//================================
// Aggregates and GROUP BY (17)
//================================

// A table with a column of every type. Every column has a NULL, and a row has all of them.
fn setup_all_types() -> Database {
  let mut db = setup();
  query(&mut db, "CREATE TABLE m (bo BOOL, i INT, l BIGINT, f FLOAT, d DOUBLE, s TEXT)");
  query_txn_commit(&mut db, &[
    "INSERT INTO m VALUES (true, 1, 10, CAST(1.5 AS FLOAT), 1.5, 'b')",
    "INSERT INTO m VALUES (false, 2, 20, CAST(2.5 AS FLOAT), 2.5, 'B')",
    "INSERT INTO m VALUES (true, 3, NULL, NULL, NULL, NULL)",
    "INSERT INTO m VALUES (NULL, NULL, 40, CAST(0.5 AS FLOAT), 0.5, 'a')",
  ]);
  db
}

// Groups of text keys, with a NULL key and NULL values.
fn setup_groups() -> Database {
  let mut db = setup();
  query(&mut db, "CREATE TABLE g (k TEXT, i INT, d DOUBLE)");
  query_txn_commit(&mut db, &[
    "INSERT INTO g VALUES ('x', 1, 1.0)",
    "INSERT INTO g VALUES ('x', 2, 2.0)",
    "INSERT INTO g VALUES ('y', 3, NULL)",
    "INSERT INTO g VALUES ('y', NULL, 4.0)",
    "INSERT INTO g VALUES (NULL, 5, 5.0)",
    "INSERT INTO g VALUES (NULL, 6, 6.0)",
  ]);
  db
}

#[test]
fn test_aggregate_count_of_every_type() {
  let mut db = setup_all_types();
  let rows = query(
    &mut db,
    "SELECT count(*), count(bo), count(i), count(l), count(f), count(d), count(s) FROM m"
  );
  assert_rows(&rows, &[&[
    Val::BigInt(4), Val::BigInt(3), Val::BigInt(3), Val::BigInt(3),
    Val::BigInt(3), Val::BigInt(3), Val::BigInt(3),
  ]]);
}

#[test]
fn test_aggregate_sum_result_types() {
  // SUM of INT and BIGINT is BIGINT, FLOAT stays FLOAT and DOUBLE stays DOUBLE.
  let mut db = setup_all_types();
  let rows = query(&mut db, "SELECT sum(i), sum(l), sum(f), sum(d) FROM m");
  assert_rows(&rows, &[&[Val::BigInt(6), Val::BigInt(70), Val::Float(4.5), Val::Double(4.5)]]);
}

#[test]
fn test_aggregate_avg_is_double_for_every_numeric_type() {
  let mut db = setup_all_types();
  let rows = query(&mut db, "SELECT avg(i), avg(l), avg(f), avg(d) FROM m");
  assert_rows(&rows, &[&[
    Val::Double(2.0), Val::Double(70.0 / 3.0), Val::Double(1.5), Val::Double(1.5),
  ]]);
}

#[test]
fn test_aggregate_min_max_of_every_type() {
  let mut db = setup_all_types();
  let rows = query(&mut db, "SELECT min(bo), min(i), min(l), min(f), min(d), min(s) FROM m");
  assert_rows(&rows, &[&[
    Val::Bool(false), Val::Int(1), Val::BigInt(10), Val::Float(0.5), Val::Double(0.5),
    Val::Text("B"),
  ]]);
  let rows = query(&mut db, "SELECT max(bo), max(i), max(l), max(f), max(d), max(s) FROM m");
  assert_rows(&rows, &[&[
    Val::Bool(true), Val::Int(3), Val::BigInt(40), Val::Float(2.5), Val::Double(2.5),
    Val::Text("b"),
  ]]);
}

#[test]
fn test_aggregate_text_min_max_compare_bytes() {
  // Upper case letters sort before lower case ones, and a prefix before the longer string.
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (s TEXT)");
  query(&mut db, "INSERT INTO t VALUES ('b'), ('B'), ('a'), (''), ('ab'), ('é')");
  let rows = query(&mut db, "SELECT min(s), max(s) FROM t");
  assert_rows(&rows, &[&[Val::Text(""), Val::Text("é")]]);
  let rows = query(&mut db, "SELECT min(s), max(s) FROM t WHERE s <> ''");
  assert_rows(&rows, &[&[Val::Text("B"), Val::Text("é")]]);
}

#[test]
fn test_aggregate_ignores_nulls() {
  let mut db = setup_groups();
  let rows = query(
    &mut db,
    "SELECT count(*), count(i), count(d), sum(i), avg(i), min(d), max(d) FROM g"
  );
  assert_rows(&rows, &[&[
    Val::BigInt(6), Val::BigInt(5), Val::BigInt(5), Val::BigInt(17), Val::Double(17.0 / 5.0),
    Val::Double(1.0), Val::Double(6.0),
  ]]);
}

#[test]
fn test_aggregate_of_only_nulls() {
  // COUNT is 0, all other aggregates are NULL.
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (i INT, d DOUBLE, s TEXT, b BOOL)");
  query(&mut db, "INSERT INTO t VALUES (NULL, NULL, NULL, NULL), (NULL, NULL, NULL, NULL)");
  let rows = query(
    &mut db,
    "SELECT count(*), count(i), sum(i), avg(i), min(i), max(i), sum(d), min(s), max(b) FROM t"
  );
  assert_rows(&rows, &[&[
    Val::BigInt(2), Val::BigInt(0), Val::Null, Val::Null, Val::Null, Val::Null, Val::Null,
    Val::Null, Val::Null,
  ]]);
}

#[test]
fn test_aggregate_of_null_literal() {
  let mut db = setup_groups();
  let rows = query(
    &mut db,
    "SELECT count(null), sum(null), avg(null), min(null), max(null) FROM g"
  );
  assert_rows(&rows, &[&[Val::BigInt(0), Val::Null, Val::Null, Val::Null, Val::Null]]);
}

#[test]
fn test_aggregate_empty_input_without_group_by_is_one_row() {
  let mut db = setup_groups();
  let rows = query(
    &mut db,
    "SELECT count(*), count(i), sum(i), avg(i), min(i), max(k) FROM g WHERE i > 100"
  );
  assert_rows(&rows, &[&[
    Val::BigInt(0), Val::BigInt(0), Val::Null, Val::Null, Val::Null, Val::Null,
  ]]);
  // A table without rows.
  query(&mut db, "CREATE TABLE e (a INT)");
  let rows = query(&mut db, "SELECT count(*), sum(a) FROM e");
  assert_rows(&rows, &[&[Val::BigInt(0), Val::Null]]);
}

#[test]
fn test_aggregate_without_from() {
  // Without FROM there is one input row.
  let mut db = setup();
  let rows = query(
    &mut db,
    "SELECT count(*), count(NULL), sum(2), avg(3), min('a') || 'b', max(1.5) + 1"
  );
  assert_rows(&rows, &[&[
    Val::BigInt(1),
    Val::BigInt(0),
    Val::BigInt(2),
    Val::Double(3.0),
    Val::Text("ab"),
    Val::Double(2.5),
  ]]);

  let rows = query(&mut db, "SELECT count(*) AS n ORDER BY n, sum(1) LIMIT 1");
  assert_rows(&rows, &[&[Val::BigInt(1)]]);
  let rows = query(&mut db, "SELECT q.n + 1 FROM (SELECT count(*) AS n) q");
  assert_rows(&rows, &[&[Val::BigInt(2)]]);

  query_err(&mut db, "SELECT count(a)", "Unknown expressions found");
}

#[test]
fn test_aggregate_in_values_is_an_error() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a BIGINT)");
  for sql in [
    "INSERT INTO t VALUES (count(*))",
    "INSERT INTO t VALUES (1), (max(2) + 1)",
  ] {
    query_err(&mut db, sql, "Aggregate functions are not allowed in VALUES");
  }

  query(&mut db, "INSERT INTO t SELECT count(*)");
  let rows = query(&mut db, "SELECT a FROM t");
  assert_rows(&rows, &[&[Val::BigInt(1)]]);
}

#[test]
fn test_aggregate_empty_input_with_group_by_is_no_rows() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT k, count(*) FROM g WHERE i > 100 GROUP BY k");
  assert_rows(&rows, &[]);
  query(&mut db, "CREATE TABLE e (a INT)");
  let rows = query(&mut db, "SELECT a, count(*) FROM e GROUP BY a");
  assert_rows(&rows, &[]);
}

#[test]
fn test_group_by_text_key_with_null_group() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT k, count(*), sum(i), avg(d) FROM g GROUP BY k ORDER BY k");
  // NULLs are one group and sort last.
  assert_rows(&rows, &[
    &[Val::Text("x"), Val::BigInt(2), Val::BigInt(3), Val::Double(1.5)],
    &[Val::Text("y"), Val::BigInt(2), Val::BigInt(3), Val::Double(4.0)],
    &[Val::Null, Val::BigInt(2), Val::BigInt(11), Val::Double(5.5)],
  ]);
}

#[test]
fn test_group_by_groups_come_in_first_seen_order() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT k, count(*) FROM g GROUP BY k");
  assert_rows(&rows, &[
    &[Val::Text("x"), Val::BigInt(2)],
    &[Val::Text("y"), Val::BigInt(2)],
    &[Val::Null, Val::BigInt(2)],
  ]);
}

#[test]
fn test_group_by_key_of_every_type() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (bo BOOL, i INT, l BIGINT, f FLOAT, d DOUBLE, s TEXT)");
  query_txn_commit(&mut db, &[
    "INSERT INTO t VALUES (true, 1, 1, CAST(1.5 AS FLOAT), 1.5, 'a')",
    "INSERT INTO t VALUES (true, 1, 1, CAST(1.5 AS FLOAT), 1.5, 'a')",
    "INSERT INTO t VALUES (false, 2, 2, CAST(2.5 AS FLOAT), 2.5, 'b')",
    "INSERT INTO t VALUES (NULL, NULL, NULL, NULL, NULL, NULL)",
    "INSERT INTO t VALUES (NULL, NULL, NULL, NULL, NULL, NULL)",
  ]);
  for column in ["bo", "i", "l", "f", "d", "s"] {
    let sql = format!("SELECT {}, count(*) FROM t GROUP BY {} ORDER BY {}", column, column, column);
    let rows = query(&mut db, &sql);
    assert_eq!(rows.len(), 3, "{}", sql);
    // The rows with a value are (true, 1, ...) twice, and (false, 2, ...) once; the rows of the
    // NULL group sort last. The group of true sorts after the group of false.
    let (first, second) = if column == "bo" { (1, 2) } else { (2, 1) };
    assert_eq!(rows[0].get_i64(1), first, "{}", sql);
    assert_eq!(rows[1].get_i64(1), second, "{}", sql);
    assert_eq!(rows[2].get_i64(1), 2, "NULL group of {}", column);
    assert!(rows[2].is_null(0), "NULL group of {}", column);
  }
  let rows = query(
    &mut db,
    "SELECT i, l, f, d, s, count(*) FROM t GROUP BY i, l, f, d, s ORDER BY i"
  );
  assert_rows(&rows, &[
    &[
      Val::Int(1), Val::BigInt(1), Val::Float(1.5), Val::Double(1.5), Val::Text("a"),
      Val::BigInt(2),
    ],
    &[
      Val::Int(2), Val::BigInt(2), Val::Float(2.5), Val::Double(2.5), Val::Text("b"),
      Val::BigInt(1),
    ],
    &[Val::Null, Val::Null, Val::Null, Val::Null, Val::Null, Val::BigInt(2)],
  ]);
}

#[test]
fn test_group_by_float_nan_and_zero() {
  // NaNs are one group, and so are 0.0 and -0.0.
  let mut db = setup();
  query(&mut db, "CREATE TABLE n (d DOUBLE)");
  query(
    &mut db,
    "INSERT INTO n VALUES (CAST('NaN' AS DOUBLE)), (0.0), (-0.0), (CAST('NaN' AS DOUBLE)), (1.5)"
  );
  let rows = query(&mut db, "SELECT d, count(*) FROM n GROUP BY d ORDER BY d");
  assert_eq!(rows.len(), 3);
  assert_eq!(rows[0].get_f64(0), 0.0);
  assert_eq!(rows[0].get_i64(1), 2);
  assert_eq!(rows[1].get_f64(0), 1.5);
  assert_eq!(rows[1].get_i64(1), 1);
  assert!(rows[2].get_f64(0).is_nan());
  assert_eq!(rows[2].get_i64(1), 2);
  // NaN is greater than every number.
  let rows = query(&mut db, "SELECT max(d), min(d) FROM n");
  assert!(rows[0].get_f64(0).is_nan());
  assert_eq!(rows[0].get_f64(1), 0.0);
}

#[test]
fn test_group_by_text_keys_are_exact() {
  // Keys that share a prefix, or contain a NUL-like prefix, stay apart.
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a TEXT, b TEXT)");
  query(
    &mut db,
    "INSERT INTO t VALUES ('a', 'bc'), ('ab', 'c'), ('', 'abc'), ('abc', ''), ('a', 'bc')"
  );
  let rows = query(&mut db, "SELECT a, b, count(*) FROM t GROUP BY a, b ORDER BY a, b");
  assert_rows(&rows, &[
    &[Val::Text(""), Val::Text("abc"), Val::BigInt(1)],
    &[Val::Text("a"), Val::Text("bc"), Val::BigInt(2)],
    &[Val::Text("ab"), Val::Text("c"), Val::BigInt(1)],
    &[Val::Text("abc"), Val::Text(""), Val::BigInt(1)],
  ]);
}

#[test]
fn test_group_by_multiple_columns_and_expressions() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT k, i > 2, count(*) FROM g GROUP BY k, i > 2 ORDER BY k, 2");
  assert_rows(&rows, &[
    &[Val::Text("x"), Val::Bool(false), Val::BigInt(2)],
    &[Val::Text("y"), Val::Bool(true), Val::BigInt(1)],
    &[Val::Text("y"), Val::Null, Val::BigInt(1)],
    &[Val::Null, Val::Bool(true), Val::BigInt(2)],
  ]);
  let rows = query(&mut db, "SELECT i + 1, count(*) FROM g WHERE i < 3 GROUP BY i + 1 ORDER BY 1");
  assert_rows(&rows, &[&[Val::Int(2), Val::BigInt(1)], &[Val::Int(3), Val::BigInt(1)]]);
  // An expression over a grouping column.
  let rows = query(
    &mut db,
    "SELECT k, i * 0 + 7, count(*) FROM g WHERE k = 'x' GROUP BY k, i ORDER BY i"
  );
  assert_rows(&rows, &[
    &[Val::Text("x"), Val::Int(7), Val::BigInt(1)],
    &[Val::Text("x"), Val::Int(7), Val::BigInt(1)],
  ]);
}

#[test]
fn test_group_by_position_and_select_alias() {
  let mut db = setup_groups();
  let rows = query(
    &mut db,
    "SELECT k AS key, count(*) AS n FROM g GROUP BY 1 ORDER BY n DESC, key"
  );
  assert_rows(&rows, &[
    &[Val::Text("x"), Val::BigInt(2)],
    &[Val::Text("y"), Val::BigInt(2)],
    &[Val::Null, Val::BigInt(2)],
  ]);
  query_err(&mut db, "SELECT k AS key, count(*) FROM g GROUP BY key", "Unknown expressions found");
  query_err(&mut db, "SELECT k FROM g GROUP BY 2", "GROUP BY position 2 is not in select list");
}

#[test]
fn test_group_by_without_selecting_the_key() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT count(*) FROM g GROUP BY k ORDER BY k");
  assert_rows(&rows, &[&[Val::BigInt(2)], &[Val::BigInt(2)], &[Val::BigInt(2)]]);
  let rows = query(&mut db, "SELECT 1 FROM g GROUP BY k");
  assert_eq!(rows.len(), 3);
}

#[test]
fn test_having_with_group_by() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT k, sum(i) FROM g GROUP BY k HAVING sum(i) > 3");
  assert_rows(&rows, &[&[Val::Null, Val::BigInt(11)]]);
  // HAVING with an aggregate that is not selected, and with a grouping column.
  let rows = query(&mut db, "SELECT k FROM g GROUP BY k HAVING max(d) > 3 AND k IS NOT NULL");
  assert_rows(&rows, &[&[Val::Text("y")]]);
  let rows = query(&mut db, "SELECT k, count(*) FROM g GROUP BY k HAVING count(*) > 5");
  assert_rows(&rows, &[]);
  // A NULL condition drops the group: the sum of the values of "y" is not NULL, min(d) is.
  let rows = query(&mut db, "SELECT k FROM g GROUP BY k HAVING min(i) > 0 ORDER BY k");
  assert_rows(&rows, &[&[Val::Text("x")], &[Val::Text("y")], &[Val::Null]]);
}

#[test]
fn test_having_without_group_by_filters_the_single_group() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT count(*) FROM g HAVING count(*) > 5");
  assert_rows(&rows, &[&[Val::BigInt(6)]]);
  let rows = query(&mut db, "SELECT count(*) FROM g HAVING count(*) > 6");
  assert_rows(&rows, &[]);
  let rows = query(&mut db, "SELECT sum(i) FROM g WHERE i > 100 HAVING count(*) = 0");
  assert_rows(&rows, &[&[Val::Null]]);
  query_err(&mut db, "SELECT k, count(*) FROM g HAVING count(*) > 1", "Column k must appear");
}

#[test]
fn test_aggregate_order_by_and_limit() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT k, sum(i) AS s FROM g GROUP BY k ORDER BY s DESC LIMIT 2");
  assert_rows(&rows, &[&[Val::Null, Val::BigInt(11)], &[Val::Text("x"), Val::BigInt(3)]]);
  let rows = query(
    &mut db,
    "SELECT k, count(*), sum(i) FROM g GROUP BY k ORDER BY 3 DESC, 1 LIMIT 1"
  );
  assert_rows(&rows, &[&[Val::Null, Val::BigInt(2), Val::BigInt(11)]]);
  // Sorting by a grouping column that is not selected.
  let rows = query(&mut db, "SELECT count(*), sum(i) FROM g GROUP BY k ORDER BY k DESC");
  // NULLs are first when sorting in descending order.
  assert_rows(&rows, &[
    &[Val::BigInt(2), Val::BigInt(11)],
    &[Val::BigInt(2), Val::BigInt(3)],
    &[Val::BigInt(2), Val::BigInt(3)],
  ]);
  // Qualified keys.
  let rows = query(&mut db, "SELECT k, count(*) FROM g GROUP BY k ORDER BY g.k LIMIT 1");
  assert_rows(&rows, &[&[Val::Text("x"), Val::BigInt(2)]]);
}

#[test]
fn test_aggregate_arguments_are_expressions() {
  let mut db = setup_all_types();
  // The argument types are promoted before aggregating.
  let rows = query(&mut db, "SELECT sum(i + l), sum(i * 2), sum(i * 1.5), sum(f + 1) FROM m");
  // Rows with a NULL operand are ignored: 11 + 22.
  assert_rows(&rows, &[&[Val::BigInt(33), Val::BigInt(12), Val::Double(9.0), Val::Float(7.5)]]);
  let rows = query(&mut db, "SELECT min(i + l), max(i + 1.5), min(s || s), max(i > 1) FROM m");
  assert_rows(&rows, &[&[Val::BigInt(11), Val::Double(4.5), Val::Text("BB"), Val::Bool(true)]]);
  let rows = query(&mut db, "SELECT count(i + l), count(s || 'x'), avg(i / 2) FROM m");
  // Integer division: the values are 0, 1 and 1.
  assert_rows(&rows, &[&[Val::BigInt(2), Val::BigInt(3), Val::Double(2.0 / 3.0)]]);
  let rows = query(
    &mut db,
    "SELECT sum(CASE WHEN i > 1 THEN l ELSE i END), max(CASE WHEN i > 1 THEN s END) FROM m"
  );
  // The branch is NULL when the condition is NULL or the value is NULL: 1 + 20.
  assert_rows(&rows, &[&[Val::BigInt(21), Val::Text("B")]]);
  let rows = query(&mut db, "SELECT sum(CAST(i AS DOUBLE)), avg(CAST(l AS FLOAT)), sum(-i) FROM m");
  assert_rows(&rows, &[&[Val::Double(6.0), Val::Double(70.0 / 3.0), Val::BigInt(-6)]]);
}

#[test]
fn test_aggregate_results_in_expressions() {
  let mut db = setup_groups();
  let rows = query(
    &mut db,
    concat!(
      "SELECT k, count(*) + 1, sum(i) * 2, sum(i) - count(i), avg(d) > 3 FROM g GROUP BY k ORDER ",
      "BY k"
    )
  );
  assert_rows(&rows, &[
    &[Val::Text("x"), Val::BigInt(3), Val::BigInt(6), Val::BigInt(1), Val::Bool(false)],
    &[Val::Text("y"), Val::BigInt(3), Val::BigInt(6), Val::BigInt(2), Val::Bool(true)],
    &[Val::Null, Val::BigInt(3), Val::BigInt(22), Val::BigInt(9), Val::Bool(true)],
  ]);
  let rows = query(
    &mut db,
    "SELECT max(i) - min(i), cast(count(*) AS TEXT), max(d) IS NULL FROM g"
  );
  assert_rows(&rows, &[&[Val::Int(5), Val::Text("6"), Val::Bool(false)]]);
  // The same aggregate used several times.
  let rows = query(&mut db, "SELECT count(*), count(*) * 10 FROM g HAVING count(*) > 1");
  assert_rows(&rows, &[&[Val::BigInt(6), Val::BigInt(60)]]);
}

#[test]
fn test_aggregate_over_where_subquery_and_alias() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT count(*), sum(i) FROM g WHERE k = 'x'");
  assert_rows(&rows, &[&[Val::BigInt(2), Val::BigInt(3)]]);
  let rows = query(
    &mut db,
    "SELECT s.k, sum(s.i) FROM (SELECT k, i FROM g WHERE i > 1) s GROUP BY s.k ORDER BY s.k"
  );
  assert_rows(&rows, &[
    &[Val::Text("x"), Val::BigInt(2)],
    &[Val::Text("y"), Val::BigInt(3)],
    &[Val::Null, Val::BigInt(11)],
  ]);
  let rows = query(&mut db, "SELECT x.k, max(x.i) FROM g x GROUP BY x.k ORDER BY x.k LIMIT 1");
  assert_rows(&rows, &[&[Val::Text("x"), Val::Int(2)]]);
  // An aggregate of aggregates through a subquery.
  let rows = query(
    &mut db,
    "SELECT max(n), min(n), count(*) FROM (SELECT k, count(*) AS n FROM g GROUP BY k) c"
  );
  assert_rows(&rows, &[&[Val::BigInt(2), Val::BigInt(2), Val::BigInt(3)]]);
  let rows = query(
    &mut db,
    "SELECT sum(n) FROM (SELECT k, sum(i) AS n FROM g GROUP BY k) c WHERE n > 3"
  );
  assert_rows(&rows, &[&[Val::BigInt(11)]]);
}

#[test]
fn test_aggregate_integer_sum_widens_to_bigint() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (i INT, l BIGINT)");
  query(&mut db, "INSERT INTO t VALUES (2147483647, 1), (2147483647, 2), (1, 3)");
  let rows = query(&mut db, "SELECT sum(i), avg(i), sum(l) FROM t");
  // The sum does not fit into an INT.
  assert_rows(&rows, &[&[
    Val::BigInt(4294967295), Val::Double(4294967295.0 / 3.0), Val::BigInt(6),
  ]]);
}

#[test]
fn test_aggregate_bigint_sum_overflow_is_an_error() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (l BIGINT)");
  query(&mut db, "INSERT INTO t VALUES (9223372036854775807), (1)");
  query_err(&mut db, "SELECT sum(l) FROM t", "out of range");
  // Negative overflow too, and a sum that stays in range is fine.
  query(&mut db, "CREATE TABLE u (l BIGINT)");
  query(&mut db, "INSERT INTO u VALUES (-9223372036854775807), (-2)");
  query_err(&mut db, "SELECT sum(l) FROM u", "out of range");
  let rows = query(&mut db, "SELECT sum(l) FROM t WHERE l = 1");
  assert_rows(&rows, &[&[Val::BigInt(1)]]);
}

#[test]
fn test_aggregate_float_sum_keeps_its_type() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (f FLOAT, d DOUBLE)");
  query(&mut db, "INSERT INTO t VALUES (CAST(0.5 AS FLOAT), 0.25), (CAST(0.25 AS FLOAT), 0.5)");
  let rows = query(&mut db, "SELECT sum(f), sum(d), avg(f), avg(d), min(f), max(d) FROM t");
  assert_rows(&rows, &[&[
    Val::Float(0.75), Val::Double(0.75), Val::Double(0.375), Val::Double(0.375),
    Val::Float(0.25), Val::Double(0.5),
  ]]);
}

#[test]
fn test_aggregate_column_names() {
  let mut db = setup_groups();
  query(&mut db, "CREATE TABLE r (k TEXT, count BIGINT, sum BIGINT)");
  // The names of aggregate columns are the function names, and aliases rename them.
  query(&mut db, "INSERT INTO r SELECT k, count(*), sum(i) FROM g GROUP BY k");
  let rows = query(&mut db, "SELECT k, count, sum FROM r ORDER BY k");
  assert_rows(&rows, &[
    &[Val::Text("x"), Val::BigInt(2), Val::BigInt(3)],
    &[Val::Text("y"), Val::BigInt(2), Val::BigInt(3)],
    &[Val::Null, Val::BigInt(2), Val::BigInt(11)],
  ]);
  let rows = query(&mut db, "SELECT n FROM (SELECT count(*) AS n FROM g) c");
  assert_rows(&rows, &[&[Val::BigInt(6)]]);
  let rows = query(&mut db, "SELECT count FROM (SELECT count(*) FROM g) c");
  assert_rows(&rows, &[&[Val::BigInt(6)]]);
}

#[test]
fn test_aggregate_insert_select_checks_types() {
  let mut db = setup_groups();
  query(&mut db, "CREATE TABLE ok (k TEXT, n BIGINT, a DOUBLE, m INT)");
  query(&mut db, "INSERT INTO ok SELECT k, count(*), avg(i), max(i) FROM g GROUP BY k");
  let rows = query(&mut db, "SELECT k, n, a, m FROM ok ORDER BY k");
  assert_rows(&rows, &[
    &[Val::Text("x"), Val::BigInt(2), Val::Double(1.5), Val::Int(2)],
    &[Val::Text("y"), Val::BigInt(2), Val::Double(3.0), Val::Int(3)],
    &[Val::Null, Val::BigInt(2), Val::Double(5.5), Val::Int(6)],
  ]);
  // COUNT is BIGINT, which does not fit into an INT column.
  query(&mut db, "CREATE TABLE narrow (n INT)");
  query_err(&mut db, "INSERT INTO narrow SELECT count(*) FROM g", "Expected INT type");
}

#[test]
fn test_aggregate_errors() {
  let mut db = setup_all_types();
  for (sql, message) in [
    ("SELECT i, count(*) FROM m", "Column i must appear in the GROUP BY clause"),
    ("SELECT s FROM m GROUP BY i", "Column s must appear in the GROUP BY clause"),
    ("SELECT i + 1 FROM m GROUP BY i + 2", "Column i must appear in the GROUP BY clause"),
    ("SELECT count(*) FROM m WHERE count(*) > 1", "not allowed in WHERE"),
    ("SELECT count(*) FROM m GROUP BY count(*)", "not allowed in GROUP BY"),
    ("SELECT max(sum(i)) FROM m", "cannot contain an aggregate function"),
    ("SELECT sum(s) FROM m", "sum does not support an argument of type TEXT"),
    ("SELECT sum(bo) FROM m", "sum does not support an argument of type BOOL"),
    ("SELECT avg(s) FROM m", "avg does not support an argument of type TEXT"),
    ("SELECT sum(*) FROM m", "sum does not accept *"),
    ("SELECT count(i, l) FROM m", "count takes exactly one argument, got 2"),
    ("SELECT median(i) FROM m", "Unknown function median"),
    ("SELECT count(zzz) FROM m", "Unknown expressions found"),
    ("SELECT i FROM m GROUP BY i HAVING i", "BOOL"),
  ] {
    query_err(&mut db, sql, message);
  }
}

#[test]
fn test_aggregate_explain() {
  let mut db = setup_groups();
  let rows = query(&mut db, "EXPLAIN SELECT k, count(*) FROM g GROUP BY k HAVING count(*) > 1");
  let plan: Vec<&str> = (0..rows.len()).map(|i| rows[i].get_str(0)).collect();
  let text = plan.join("\n");
  assert!(text.contains("Aggregate(groups: [k:0:TEXT], aggregates: [count(*)])"), "{}", text);
  assert!(text.contains("Filter("), "{}", text);
  assert!(text.contains("SeqScan(default.g)"), "{}", text);
}


//======
// JOIN
//======

// Employees and departments. Some employees have no department and some departments no
// employees; the department of `dee` and the id of `ghost` are NULL, which never match.
fn setup_joins() -> Database {
  let mut db = setup();
  query(&mut db, "CREATE TABLE emp (id INT, name TEXT, dept INT)");
  query(&mut db, "CREATE TABLE dept (id INT, title TEXT)");
  query(&mut db, "CREATE TABLE proj (dept INT, pname TEXT)");
  query_txn_commit(&mut db, &[
    "INSERT INTO emp VALUES (1, 'ann', 10)",
    "INSERT INTO emp VALUES (2, 'bob', 10)",
    "INSERT INTO emp VALUES (3, 'cid', 20)",
    "INSERT INTO emp VALUES (4, 'dee', NULL)",
    "INSERT INTO emp VALUES (5, 'eve', 30)",
    "INSERT INTO dept VALUES (10, 'eng')",
    "INSERT INTO dept VALUES (20, 'ops')",
    "INSERT INTO dept VALUES (40, 'hr')",
    "INSERT INTO dept VALUES (NULL, 'ghost')",
    "INSERT INTO proj VALUES (10, 'alpha')",
    "INSERT INTO proj VALUES (10, 'beta')",
    "INSERT INTO proj VALUES (20, 'gamma')",
  ]);
  db
}

#[test]
fn test_join_inner() {
  let mut db = setup_joins();
  for sql in [
    "SELECT e.name, d.title FROM emp e JOIN dept d ON e.dept = d.id ORDER BY 1",
    "SELECT e.name, d.title FROM emp e INNER JOIN dept d ON e.dept = d.id ORDER BY 1",
    "SELECT name, title FROM emp JOIN dept ON dept = dept.id ORDER BY 1",
  ] {
    let rows = query(&mut db, sql);
    assert_rows(&rows, &[
      &[Val::Text("ann"), Val::Text("eng")],
      &[Val::Text("bob"), Val::Text("eng")],
      &[Val::Text("cid"), Val::Text("ops")],
    ]);
  }
}

#[test]
fn test_join_left_keeps_unmatched_left_rows() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT e.name, d.title FROM emp e LEFT JOIN dept d ON e.dept = d.id ORDER BY 1"
  );
  assert_rows(&rows, &[
    &[Val::Text("ann"), Val::Text("eng")],
    &[Val::Text("bob"), Val::Text("eng")],
    &[Val::Text("cid"), Val::Text("ops")],
    &[Val::Text("dee"), Val::Null],
    &[Val::Text("eve"), Val::Null],
  ]);
  let rows = query(
    &mut db,
    "SELECT e.name FROM emp e LEFT OUTER JOIN dept d ON e.dept = d.id ORDER BY 1"
  );
  assert_eq!(rows.len(), 5);
}

#[test]
fn test_join_right_keeps_unmatched_right_rows() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT e.name, d.title FROM emp e RIGHT JOIN dept d ON e.dept = d.id ORDER BY 2, 1"
  );
  assert_rows(&rows, &[
    &[Val::Text("ann"), Val::Text("eng")],
    &[Val::Text("bob"), Val::Text("eng")],
    &[Val::Null, Val::Text("ghost")],
    &[Val::Null, Val::Text("hr")],
    &[Val::Text("cid"), Val::Text("ops")],
  ]);
}

#[test]
fn test_join_full_keeps_unmatched_rows_of_both_sides() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT e.name, d.title FROM emp e FULL OUTER JOIN dept d ON e.dept = d.id ORDER BY 1, 2"
  );
  assert_rows(&rows, &[
    &[Val::Text("ann"), Val::Text("eng")],
    &[Val::Text("bob"), Val::Text("eng")],
    &[Val::Text("cid"), Val::Text("ops")],
    &[Val::Text("dee"), Val::Null],
    &[Val::Text("eve"), Val::Null],
    &[Val::Null, Val::Text("ghost")],
    &[Val::Null, Val::Text("hr")],
  ]);
}

#[test]
fn test_join_cross_and_comma() {
  let mut db = setup_joins();
  for sql in [
    "SELECT count(*) FROM emp CROSS JOIN dept",
    "SELECT count(*) FROM emp, dept",
    "SELECT count(*) FROM emp JOIN dept ON true",
  ] {
    assert_rows(&query(&mut db, sql), &[&[Val::BigInt(20)]]);
  }
  let rows = query(&mut db, "SELECT e.id, d.title FROM emp e, dept d WHERE e.id = 1 ORDER BY 2");
  assert_rows(&rows, &[
    &[Val::Int(1), Val::Text("eng")],
    &[Val::Int(1), Val::Text("ghost")],
    &[Val::Int(1), Val::Text("hr")],
    &[Val::Int(1), Val::Text("ops")],
  ]);
}

#[test]
fn test_join_comma_with_where_is_an_inner_join() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT e.name, d.title FROM emp e, dept d WHERE e.dept = d.id ORDER BY 1"
  );
  assert_rows(&rows, &[
    &[Val::Text("ann"), Val::Text("eng")],
    &[Val::Text("bob"), Val::Text("eng")],
    &[Val::Text("cid"), Val::Text("ops")],
  ]);
}

#[test]
fn test_join_null_keys_never_match() {
  let mut db = setup_joins();
  // dee.dept and ghost.id are NULL: NULL = NULL is not true.
  assert_rows(
    &query(&mut db, "SELECT count(*) FROM emp e JOIN dept d ON e.dept = d.id"),
    &[&[Val::BigInt(3)]]
  );
  // A condition that is NULL for a pair does not match it either.
  assert_rows(
    &query(&mut db, "SELECT count(*) FROM emp e JOIN dept d ON e.dept = NULL"),
    &[&[Val::BigInt(0)]]
  );
  // IS NOT DISTINCT FROM is not supported, but IS NULL can match NULL keys explicitly.
  assert_rows(
    &query(
      &mut db,
      "SELECT e.name, d.title FROM emp e JOIN dept d ON e.dept IS NULL AND d.id IS NULL"
    ),
    &[&[Val::Text("dee"), Val::Text("ghost")]]
  );
}

#[test]
fn test_join_condition_is_not_only_an_equality() {
  let mut db = setup_joins();
  // id * 10 = dept id: 1 -> 10, 2 -> 20, 4 -> 40.
  let rows = query(
    &mut db,
    "SELECT e.name, d.title FROM emp e JOIN dept d ON e.id * 10 = d.id ORDER BY 1"
  );
  assert_rows(&rows, &[
    &[Val::Text("ann"), Val::Text("eng")],
    &[Val::Text("bob"), Val::Text("ops")],
    &[Val::Text("dee"), Val::Text("hr")],
  ]);
  let rows = query(
    &mut db,
    "SELECT count(*) FROM emp e JOIN dept d ON e.dept < d.id AND d.title <> 'hr'"
  );
  // 10 < 20 for ann and bob, nothing is below 10, 20 < 20 is false.
  assert_rows(&rows, &[&[Val::BigInt(2)]]);
}

#[test]
fn test_join_on_versus_where_for_outer_joins() {
  let mut db = setup_joins();
  // A condition in ON only decides what matches: every employee stays.
  let rows = query(
    &mut db,
    "SELECT e.name, d.title FROM emp e LEFT JOIN dept d \
      ON e.dept = d.id AND d.title = 'eng' ORDER BY 1"
  );
  assert_rows(&rows, &[
    &[Val::Text("ann"), Val::Text("eng")],
    &[Val::Text("bob"), Val::Text("eng")],
    &[Val::Text("cid"), Val::Null],
    &[Val::Text("dee"), Val::Null],
    &[Val::Text("eve"), Val::Null],
  ]);
  // The same condition in WHERE removes the NULL-extended rows.
  let rows = query(
    &mut db,
    "SELECT e.name, d.title FROM emp e LEFT JOIN dept d ON e.dept = d.id \
      WHERE d.title = 'eng' ORDER BY 1"
  );
  assert_rows(&rows, &[
    &[Val::Text("ann"), Val::Text("eng")],
    &[Val::Text("bob"), Val::Text("eng")],
  ]);
}

#[test]
fn test_join_anti_join_with_is_null() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT e.name FROM emp e LEFT JOIN dept d ON e.dept = d.id WHERE d.id IS NULL ORDER BY 1"
  );
  assert_rows(&rows, &[&[Val::Text("dee")], &[Val::Text("eve")]]);
}

#[test]
fn test_join_three_tables() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT e.name, p.pname FROM emp e JOIN dept d ON e.dept = d.id \
      JOIN proj p ON p.dept = d.id ORDER BY 1, 2"
  );
  assert_rows(&rows, &[
    &[Val::Text("ann"), Val::Text("alpha")],
    &[Val::Text("ann"), Val::Text("beta")],
    &[Val::Text("bob"), Val::Text("alpha")],
    &[Val::Text("bob"), Val::Text("beta")],
    &[Val::Text("cid"), Val::Text("gamma")],
  ]);
  // A later condition can use the first table, and joins can mix types.
  let rows = query(
    &mut db,
    "SELECT d.title, p.pname FROM dept d LEFT JOIN emp e ON e.dept = d.id \
      LEFT JOIN proj p ON p.dept = e.dept AND e.id = 3 ORDER BY 1, 2"
  );
  assert_rows(&rows, &[
    &[Val::Text("eng"), Val::Null],
    &[Val::Text("eng"), Val::Null],
    &[Val::Text("ghost"), Val::Null],
    &[Val::Text("hr"), Val::Null],
    &[Val::Text("ops"), Val::Text("gamma")],
  ]);
}

#[test]
fn test_join_table_with_itself() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT a.name, b.name FROM emp a JOIN emp b ON a.dept = b.dept AND a.id < b.id"
  );
  assert_rows(&rows, &[&[Val::Text("ann"), Val::Text("bob")]]);
  assert_rows(
    &query(&mut db, "SELECT count(*) FROM emp a CROSS JOIN emp b"),
    &[&[Val::BigInt(25)]]
  );
  query_err(&mut db, "SELECT * FROM emp JOIN emp ON emp.id = emp.id", "Duplicate expressions");
}

#[test]
fn test_join_star_expands_both_sides_in_order() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT * FROM emp e JOIN dept d ON e.dept = d.id WHERE e.id = 1"
  );
  assert_rows(&rows, &[
    &[Val::Int(1), Val::Text("ann"), Val::Int(10), Val::Int(10), Val::Text("eng")],
  ]);
  let rows = query(&mut db, "SELECT d.* FROM emp e JOIN dept d ON e.dept = d.id WHERE e.id = 3");
  assert_rows(&rows, &[&[Val::Int(20), Val::Text("ops")]]);
  let rows = query(
    &mut db,
    "SELECT d.*, e.name FROM emp e JOIN dept d ON e.dept = d.id WHERE e.id = 3"
  );
  assert_rows(&rows, &[&[Val::Int(20), Val::Text("ops"), Val::Text("cid")]]);
}

#[test]
fn test_join_star_of_outer_join_has_nulls_on_the_missing_side() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT * FROM emp e LEFT JOIN dept d ON e.dept = d.id WHERE e.id = 4"
  );
  assert_rows(&rows, &[
    &[Val::Int(4), Val::Text("dee"), Val::Null, Val::Null, Val::Null],
  ]);
  let rows = query(
    &mut db,
    "SELECT * FROM emp e RIGHT JOIN dept d ON e.dept = d.id WHERE d.title = 'hr'"
  );
  assert_rows(&rows, &[
    &[Val::Null, Val::Null, Val::Null, Val::Int(40), Val::Text("hr")],
  ]);
}

#[test]
fn test_join_result_column_names() {
  let mut db = setup_joins();
  let rows = query(&mut db, "SELECT e.id, d.id, e.name AS n FROM emp e JOIN dept d ON true");
  assert_eq!(rows[0].num_fields(), 3);
  // The names come from the schema of the result.
  let plan = query(
    &mut db,
    "EXPLAIN SELECT e.id, d.id, e.name AS n FROM emp e JOIN dept d ON true"
  );
  let text: Vec<&str> = plan.iter().map(|r| r.get_str(0)).collect();
  assert!(text.join("\n").contains("NestedLoopJoin(Inner"), "{:?}", text);
}

#[test]
fn test_join_subqueries() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT s.name, d.title FROM (SELECT name, dept FROM emp WHERE id < 4) s \
      JOIN dept d ON s.dept = d.id ORDER BY 1"
  );
  assert_rows(&rows, &[
    &[Val::Text("ann"), Val::Text("eng")],
    &[Val::Text("bob"), Val::Text("eng")],
    &[Val::Text("cid"), Val::Text("ops")],
  ]);
  // Both sides are subqueries, one of them an aggregate.
  let rows = query(
    &mut db,
    "SELECT d.title, c.n FROM dept d JOIN \
      (SELECT dept, count(*) AS n FROM emp GROUP BY dept) c ON c.dept = d.id ORDER BY 1"
  );
  assert_rows(&rows, &[
    &[Val::Text("eng"), Val::BigInt(2)],
    &[Val::Text("ops"), Val::BigInt(1)],
  ]);
  // A join inside a subquery.
  let rows = query(
    &mut db,
    "SELECT s.title FROM (SELECT d.title FROM emp e JOIN dept d ON e.dept = d.id) s \
      ORDER BY 1"
  );
  assert_rows(&rows, &[&[Val::Text("eng")], &[Val::Text("eng")], &[Val::Text("ops")]]);
}

#[test]
fn test_join_with_group_by_and_aggregates() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT d.title, count(*) FROM emp e JOIN dept d ON e.dept = d.id GROUP BY d.title ORDER BY 1"
  );
  assert_rows(&rows, &[
    &[Val::Text("eng"), Val::BigInt(2)],
    &[Val::Text("ops"), Val::BigInt(1)],
  ]);
  // COUNT of a column of the nullable side ignores the NULL-extended rows, COUNT(*) does not.
  let rows = query(
    &mut db,
    "SELECT d.title, count(*), count(e.id) FROM dept d LEFT JOIN emp e ON e.dept = d.id \
      GROUP BY d.title ORDER BY 1"
  );
  assert_rows(&rows, &[
    &[Val::Text("eng"), Val::BigInt(2), Val::BigInt(2)],
    &[Val::Text("ghost"), Val::BigInt(1), Val::BigInt(0)],
    &[Val::Text("hr"), Val::BigInt(1), Val::BigInt(0)],
    &[Val::Text("ops"), Val::BigInt(1), Val::BigInt(1)],
  ]);
  let rows = query(
    &mut db,
    "SELECT d.title FROM emp e JOIN dept d ON e.dept = d.id \
      GROUP BY d.title HAVING count(*) > 1"
  );
  assert_rows(&rows, &[&[Val::Text("eng")]]);
  // An aggregate over a join without GROUP BY.
  let rows = query(&mut db, "SELECT count(*), max(e.id), sum(d.id) FROM emp e JOIN dept d ON true");
  assert_rows(&rows, &[&[Val::BigInt(20), Val::Int(5), Val::BigInt(350)]]);
}

#[test]
fn test_join_with_order_by_and_limit() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT e.name, d.title FROM emp e JOIN dept d ON e.dept = d.id \
      ORDER BY e.name DESC LIMIT 2"
  );
  assert_rows(&rows, &[
    &[Val::Text("cid"), Val::Text("ops")],
    &[Val::Text("bob"), Val::Text("eng")],
  ]);
  assert_eq!(query(&mut db, "SELECT * FROM emp, dept LIMIT 3").len(), 3);
}

#[test]
fn test_join_with_an_empty_side() {
  let mut db = setup_joins();
  query(&mut db, "CREATE TABLE nothing (id INT)");
  assert_rows(&query(&mut db, "SELECT * FROM emp JOIN nothing ON emp.id = nothing.id"), &[]);
  assert_rows(&query(&mut db, "SELECT * FROM nothing JOIN emp ON emp.id = nothing.id"), &[]);
  assert_rows(&query(&mut db, "SELECT * FROM emp, nothing"), &[]);
  assert_rows(
    &query(&mut db, "SELECT count(*) FROM emp e LEFT JOIN nothing n ON e.id = n.id"),
    &[&[Val::BigInt(5)]]
  );
  assert_rows(
    &query(&mut db, "SELECT count(*) FROM nothing n RIGHT JOIN emp e ON e.id = n.id"),
    &[&[Val::BigInt(5)]]
  );
  assert_rows(
    &query(&mut db, "SELECT count(*) FROM emp e FULL JOIN nothing n ON e.id = n.id"),
    &[&[Val::BigInt(5)]]
  );
  assert_rows(
    &query(&mut db, "SELECT count(*) FROM nothing a FULL JOIN nothing b ON a.id = b.id"),
    &[&[Val::BigInt(0)]]
  );
}

#[test]
fn test_join_carries_every_column_type() {
  let mut db = setup_all_types();
  let rows = query(
    &mut db,
    "SELECT a.bo, a.i, a.l, a.f, a.d, a.s, b.bo, b.i, b.l, b.f, b.d, b.s \
      FROM m a JOIN m b ON a.i = b.i WHERE a.i = 2"
  );
  assert_rows(&rows, &[&[
    Val::Bool(false), Val::Int(2), Val::BigInt(20), Val::Float(2.5), Val::Double(2.5),
    Val::Text("B"),
    Val::Bool(false), Val::Int(2), Val::BigInt(20), Val::Float(2.5), Val::Double(2.5),
    Val::Text("B"),
  ]]);
  // NULLs of every type are carried too.
  let rows = query(
    &mut db,
    "SELECT a.bo, a.l, a.f, a.d, a.s FROM m a JOIN m b ON a.i = b.i WHERE a.i = 3"
  );
  assert_rows(&rows, &[&[Val::Bool(true), Val::Null, Val::Null, Val::Null, Val::Null]]);
  // Join on a column of every type.
  for column in ["bo", "i", "l", "f", "d", "s"] {
    let sql = format!(
      "SELECT count(*) FROM m a JOIN m b ON a.{} = b.{}", column, column
    );
    let count = query(&mut db, &sql)[0].get_i64(0);
    // Every row matches itself unless its value is NULL, and rows of equal values match too.
    let expected = match column {
      "bo" => 5, // true: 2 x 2, false: 1
      _ => 3,
    };
    assert_eq!(count, expected, "{}", column);
  }
}

#[test]
fn test_join_condition_type_promotion() {
  let mut db = setup_all_types();
  // INT = BIGINT and INT = DOUBLE compare after widening.
  assert_rows(
    &query(&mut db, "SELECT count(*) FROM m a JOIN m b ON a.i * 10 = b.l"),
    &[&[Val::BigInt(2)]]
  );
  assert_rows(
    &query(&mut db, "SELECT count(*) FROM m a JOIN m b ON a.i + 0.5 = b.d"),
    &[&[Val::BigInt(2)]]
  );
}

#[test]
fn test_join_of_literal_relations() {
  let mut db = setup();
  let rows = query(
    &mut db,
    "SELECT a.x, b.y FROM (SELECT 1 AS x) a JOIN (SELECT 'z' AS y) b ON a.x = 1"
  );
  assert_rows(&rows, &[&[Val::Int(1), Val::Text("z")]]);
  let rows = query(
    &mut db,
    "SELECT a.x, b.y FROM (SELECT 1 AS x) a FULL JOIN (SELECT 2 AS y) b ON a.x = b.y ORDER BY 1"
  );
  assert_rows(&rows, &[&[Val::Int(1), Val::Null], &[Val::Null, Val::Int(2)]]);
}

#[test]
fn test_join_with_nulls_of_type_null() {
  let mut db = setup();
  let rows = query(
    &mut db,
    "SELECT a.x, b.y FROM (SELECT NULL AS x) a CROSS JOIN (SELECT 1 AS y) b"
  );
  assert_rows(&rows, &[&[Val::Null, Val::Int(1)]]);
}

#[test]
fn test_join_insert_select() {
  let mut db = setup_joins();
  query(&mut db, "CREATE TABLE pairs (name TEXT, title TEXT)");
  let rows = query(
    &mut db,
    "INSERT INTO pairs SELECT e.name, d.title FROM emp e JOIN dept d ON e.dept = d.id"
  );
  assert_rows(&rows, &[&[Val::BigInt(3)]]);
  let rows = query(&mut db, "SELECT name, title FROM pairs ORDER BY 1");
  assert_rows(&rows, &[
    &[Val::Text("ann"), Val::Text("eng")],
    &[Val::Text("bob"), Val::Text("eng")],
    &[Val::Text("cid"), Val::Text("ops")],
  ]);
}

#[test]
fn test_join_sees_changes_of_its_transaction() {
  let mut db = setup_joins();
  let rows = query_txn_commit(&mut db, &[
    "INSERT INTO dept VALUES (30, 'sales')",
    "SELECT e.name, d.title FROM emp e JOIN dept d ON e.dept = d.id WHERE e.id = 5",
  ]);
  assert_rows(&rows, &[&[Val::Text("eve"), Val::Text("sales")]]);
  query_txn_rollback(&mut db, &["DELETE FROM dept WHERE id = 10"]);
  assert_rows(
    &query(&mut db, "SELECT count(*) FROM emp e JOIN dept d ON e.dept = d.id"),
    &[&[Val::BigInt(4)]]
  );
}

#[test]
fn test_join_result_is_a_snapshot() {
  // The left side is read lazily, after the rows of both tables have been deleted.
  let mut db = setup();
  setup_large_table(&mut db, 3000);
  let result = db.with_transaction(|txn| {
    let result = txn.execute(
      "SELECT x.a, y.b FROM t x LEFT JOIN (SELECT 1 AS b) y ON x.a = y.b"
    )?;
    txn.execute("DELETE FROM t")?;
    let rows = result.rows.collect::<Res<Vec<Row>>>()?;
    assert_eq!(rows.len(), 3000);
    assert_eq!(rows.iter().filter(|row| !row.is_null(1)).count(), 1);

    let count = txn.execute("SELECT count(*) FROM t")?.rows.next().unwrap()?;
    assert_eq!(count.get_i64(0), 0);
    txn.execute("INSERT INTO t VALUES (1, 'one')")?;
    txn.execute("SELECT x.a FROM t x CROSS JOIN t y")
  }).unwrap();
  assert_result_not_valid(result.rows, "join");
}

#[test]
fn test_join_with_limit_does_not_read_all_rows() {
  // The condition fails for the second left row, which is not needed.
  let mut db = setup();
  query(&mut db, "CREATE TABLE l (a INT)");
  query(&mut db, "INSERT INTO l VALUES (1), (0)");
  let join = "SELECT x.a FROM l x JOIN (SELECT 1 AS b) y ON 1 / x.a = y.b";
  assert_eq!(query(&mut db, &format!("{} LIMIT 1", join)).len(), 1);
  query_err(&mut db, join, "Division by zero");
}

#[test]
fn test_join_errors() {
  let mut db = setup_joins();
  for (sql, message) in [
    ("SELECT id FROM emp e JOIN dept d ON e.dept = d.id", "Duplicate expressions found"),
    ("SELECT * FROM emp e JOIN dept d ON id = 1", "Duplicate expressions found"),
    ("SELECT * FROM emp e JOIN dept d ON e.dept = d.zzz", "Unknown expressions found"),
    ("SELECT * FROM emp e JOIN dept d ON e.dept = x.id", "Unknown expressions found"),
    ("SELECT emp.id FROM emp e JOIN dept d ON e.dept = d.id", "Unknown expressions found"),
    ("SELECT _rowid_ FROM emp e JOIN dept d ON e.dept = d.id", "Unknown expressions found"),
    ("SELECT * FROM emp e JOIN dept d ON e.dept", "must be BOOL"),
    ("SELECT * FROM emp e JOIN dept d ON e.name = d.id", "TEXT"),
    ("SELECT * FROM emp e JOIN dept d ON count(*) > 1", "not allowed in JOIN conditions"),
    ("SELECT * FROM emp e JOIN nope n ON true", "does not exist"),
    ("SELECT * FROM emp e JOIN dept d", "Expected ON"),
    ("SELECT * FROM emp e CROSS JOIN dept d ON true", "Unexpected token 'ON'"),
    ("SELECT * FROM emp e JOIN dept d ON NULL", "must be BOOL"),
    ("SELECT e.id, count(*) FROM emp e JOIN dept d ON true", "must appear in the GROUP BY"),
    ("SELECT * FROM emp e JOIN dept d ON e.dept = d.id JOIN proj p ON p.dept = z.id", "Unknown"),
  ] {
    query_err(&mut db, sql, message);
  }
}

#[test]
fn test_join_explain() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "EXPLAIN SELECT e.name FROM emp e LEFT JOIN dept d ON e.dept = d.id"
  );
  let text: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  let text = text.join("\n");
  assert!(text.contains("NestedLoopJoin(Left, "), "{}", text);
  assert!(text.contains("SeqScan(default.emp)"), "{}", text);
  assert!(text.contains("SeqScan(default.dept)"), "{}", text);
}

//=============================
// Aggregates in ORDER BY
//=============================

// The groups of `setup_groups`, as (k, count(*), sum(i), max(d)):
//   x: 2, 3, 2.0    y: 2, 3, 4.0    NULL: 2, 11, 6.0

fn keys_of(rows: &[Row]) -> Vec<Option<String>> {
  rows.iter().map(|row| {
    if row.is_null(0) { None } else { Some(row.get_str(0).to_string()) }
  }).collect()
}

fn some(key: &str) -> Option<String> {
  Some(key.to_string())
}

#[test]
fn test_order_by_aggregate_that_is_not_selected() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT k FROM g GROUP BY k ORDER BY sum(i) DESC, k");
  assert_eq!(rows[0].num_fields(), 1);
  assert_eq!(keys_of(&rows), vec![None, some("x"), some("y")]);
  let rows = query(&mut db, "SELECT k FROM g GROUP BY k ORDER BY max(d) DESC");
  assert_eq!(keys_of(&rows), vec![None, some("y"), some("x")]);
  let rows = query(&mut db, "SELECT k FROM g GROUP BY k ORDER BY max(d)");
  assert_eq!(keys_of(&rows), vec![some("x"), some("y"), None]);
  // COUNT of a column ignores NULLs: x has 2 values of i, y 1 and the NULL group 2.
  let rows = query(&mut db, "SELECT k FROM g GROUP BY k ORDER BY count(i), k");
  assert_eq!(keys_of(&rows), vec![some("y"), some("x"), None]);
  let rows = query(&mut db, "SELECT k FROM g GROUP BY k ORDER BY avg(d)");
  assert_eq!(keys_of(&rows), vec![some("x"), some("y"), None]);
  let rows = query(&mut db, "SELECT k FROM g GROUP BY k ORDER BY min(i) DESC, k");
  // min(i): x 1, y 3, NULL 5.
  assert_eq!(keys_of(&rows), vec![None, some("y"), some("x")]);
}

#[test]
fn test_order_by_aggregate_that_is_selected() {
  let mut db = setup_groups();
  let rows = query(
    &mut db,
    "SELECT k, sum(i) FROM g GROUP BY k ORDER BY sum(i) DESC, k"
  );
  assert_rows(&rows, &[
    &[Val::Null, Val::BigInt(11)],
    &[Val::Text("x"), Val::BigInt(3)],
    &[Val::Text("y"), Val::BigInt(3)],
  ]);
  // The same aggregate through an alias and a position.
  let rows = query(
    &mut db,
    "SELECT k, sum(i) AS s FROM g GROUP BY k ORDER BY s DESC, 1"
  );
  assert_eq!(keys_of(&rows), vec![None, some("x"), some("y")]);
  // A selected aggregate and one that is not.
  let rows = query(
    &mut db,
    "SELECT k, count(*) FROM g GROUP BY k ORDER BY count(*) DESC, sum(i) DESC, k"
  );
  assert_rows(&rows, &[
    &[Val::Null, Val::BigInt(2)],
    &[Val::Text("x"), Val::BigInt(2)],
    &[Val::Text("y"), Val::BigInt(2)],
  ]);
}

#[test]
fn test_order_by_expression_of_aggregates() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT k FROM g GROUP BY k ORDER BY sum(i) * -1, k");
  assert_eq!(keys_of(&rows), vec![None, some("x"), some("y")]);
  let rows = query(&mut db, "SELECT k FROM g GROUP BY k ORDER BY sum(i) + count(*) DESC, k");
  assert_eq!(keys_of(&rows), vec![None, some("x"), some("y")]);
  let rows = query(
    &mut db,
    "SELECT k FROM g GROUP BY k ORDER BY CASE WHEN sum(i) > 5 THEN 0 ELSE 1 END, k DESC"
  );
  assert_eq!(keys_of(&rows), vec![None, some("y"), some("x")]);
  // A grouping column in the same expression as an aggregate.
  let rows = query(&mut db, "SELECT i FROM g GROUP BY i ORDER BY i * 10 - count(*), i LIMIT 3");
  // i is NULL, 1, 2, 3, 5, 6: NULL sorts last.
  assert_eq!(rows.iter().map(|r| r.get_i32(0)).collect::<Vec<_>>(), vec![1, 2, 3]);
}

#[test]
fn test_order_by_aggregate_with_nulls() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE n (g INT, v INT)");
  query_txn_commit(&mut db, &[
    "INSERT INTO n VALUES (1, NULL)",
    "INSERT INTO n VALUES (2, 5)",
    "INSERT INTO n VALUES (3, NULL)",
    "INSERT INTO n VALUES (3, NULL)",
  ]);
  // SUM of only NULLs is NULL, and NULLs are last in ascending and first in descending order.
  let ints = |rows: &[Row]| rows.iter().map(|r| r.get_i32(0)).collect::<Vec<_>>();
  let rows = query(&mut db, "SELECT g FROM n GROUP BY g ORDER BY sum(v), g");
  assert_eq!(ints(&rows), vec![2, 1, 3]);
  let rows = query(&mut db, "SELECT g FROM n GROUP BY g ORDER BY sum(v) DESC, g DESC");
  assert_eq!(ints(&rows), vec![3, 1, 2]);
  let rows = query(&mut db, "SELECT g FROM n GROUP BY g ORDER BY sum(v) NULLS FIRST, g");
  assert_eq!(ints(&rows), vec![1, 3, 2]);
  let rows = query(&mut db, "SELECT g FROM n GROUP BY g ORDER BY count(*) DESC, g");
  assert_eq!(ints(&rows), vec![3, 1, 2]);
}

#[test]
fn test_order_by_aggregate_with_having_and_limit() {
  let mut db = setup_groups();
  let rows = query(
    &mut db,
    "SELECT k FROM g GROUP BY k HAVING count(*) > 1 ORDER BY sum(i) DESC, k"
  );
  assert_eq!(keys_of(&rows), vec![None, some("x"), some("y")]);
  // HAVING on a different aggregate than the key.
  let rows = query(
    &mut db,
    "SELECT k FROM g GROUP BY k HAVING max(d) > 2.5 ORDER BY sum(i)"
  );
  assert_eq!(keys_of(&rows), vec![some("y"), None]);
  let rows = query(&mut db, "SELECT k FROM g GROUP BY k ORDER BY sum(i) DESC LIMIT 1");
  assert_eq!(keys_of(&rows), vec![None]);
  let rows = query(&mut db, "SELECT k, count(*) FROM g GROUP BY k ORDER BY sum(d) LIMIT 2");
  assert_eq!(keys_of(&rows), vec![some("x"), some("y")]);
}

#[test]
fn test_order_by_aggregate_without_group_by() {
  let mut db = setup_groups();
  let rows = query(&mut db, "SELECT max(i) FROM g ORDER BY min(i)");
  assert_rows(&rows, &[&[Val::Int(6)]]);
  // An empty input still has one group.
  let rows = query(&mut db, "SELECT count(*) FROM g WHERE i > 100 ORDER BY sum(i)");
  assert_rows(&rows, &[&[Val::BigInt(0)]]);
}

#[test]
fn test_order_by_aggregate_over_a_join() {
  let mut db = setup_joins();
  let rows = query(
    &mut db,
    "SELECT d.title FROM emp e JOIN dept d ON e.dept = d.id \
      GROUP BY d.title ORDER BY count(*) DESC, d.title"
  );
  assert_rows(&rows, &[&[Val::Text("eng")], &[Val::Text("ops")]]);
  let rows = query(
    &mut db,
    "SELECT d.title FROM dept d LEFT JOIN emp e ON e.dept = d.id \
      GROUP BY d.title ORDER BY count(e.id), max(e.name) DESC, d.title"
  );
  // count(e.id): ghost 0, hr 0, ops 1, eng 2. max(name) is NULL for ghost and hr: first when
  // descending.
  assert_rows(&rows, &[
    &[Val::Text("ghost")],
    &[Val::Text("hr")],
    &[Val::Text("ops")],
    &[Val::Text("eng")],
  ]);
}

#[test]
fn test_order_by_aggregate_in_a_subquery() {
  let mut db = setup_groups();
  let rows = query(
    &mut db,
    "SELECT s.k FROM (SELECT k FROM g GROUP BY k ORDER BY sum(i) DESC, k LIMIT 2) s ORDER BY 1"
  );
  assert_eq!(keys_of(&rows), vec![some("x"), None]);
}

#[test]
fn test_order_by_aggregate_errors() {
  let mut db = setup_groups();
  for (sql, message) in [
    ("SELECT k FROM g ORDER BY count(*)", "require GROUP BY or an aggregate in the select list"),
    ("SELECT k FROM g WHERE i > 1 ORDER BY sum(i)", "require GROUP BY or an aggregate"),
    ("SELECT k FROM g GROUP BY k ORDER BY sum(i) + i", "must appear in the GROUP BY clause"),
    ("SELECT k FROM g GROUP BY k ORDER BY sum(zzz)", "Unknown expressions found"),
    ("SELECT k FROM g GROUP BY k ORDER BY sum(k)", "sum does not support an argument of type TEXT"),
    ("SELECT k FROM g GROUP BY k ORDER BY max(sum(i))", "cannot contain an aggregate function"),
    ("SELECT k FROM g GROUP BY k ORDER BY sum(i), 5", "ORDER BY position 5 is not in select list"),
  ] {
    query_err(&mut db, sql, message);
  }
}

#[test]
fn test_order_by_aggregate_explain() {
  let mut db = setup_groups();
  let rows = query(&mut db, "EXPLAIN SELECT k FROM g GROUP BY k ORDER BY sum(i) DESC");
  let text: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
  let text = text.join("\n");
  // The sum is computed by the aggregate although it is not selected.
  assert!(text.contains("aggregates: [sum("), "{}", text);
  let sort = text.find("Sort").expect("Sort");
  let project = text.find("Project").expect("Project");
  let aggregate = text.find("Aggregate").expect("Aggregate");
  assert!(project < sort && sort < aggregate, "{}", text);
}

#[test]
fn test_and_or_short_circuit() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE u (a INT, b INT)",
    "INSERT INTO u VALUES (10, 5), (20, 0), (30, 40)",
  ]);

  let rows = query(&mut db, "SELECT a FROM u WHERE b <> 0 AND a / b > 1");
  assert_rows(&rows, &[&[Val::Int(10)]]);
  let rows = query(&mut db, "SELECT a FROM u WHERE b = 0 OR a / b > 1 ORDER BY a");
  assert_rows(&rows, &[&[Val::Int(10)], &[Val::Int(20)]]);
  let rows = query(&mut db, "SELECT x.a FROM u x JOIN u y ON x.b <> 0 AND y.a / x.b = 6");
  assert_rows(&rows, &[&[Val::Int(10)]]);

  // The left operand is always evaluated. The sort reads all rows, so execute returns the error.
  let sql = "SELECT a FROM u WHERE a / b > 1 AND b <> 0 ORDER BY a";
  query_err(&mut db, sql, "Division by zero");
}

#[test]
fn test_float_overflow_is_an_error() {
  let mut db = setup();
  query_txn_commit(&mut db, &[
    "CREATE TABLE u (d DOUBLE, f FLOAT)",
    "INSERT INTO u VALUES (1e308, CAST(3e38 AS FLOAT)), (1e308, CAST(3e38 AS FLOAT))",
  ]);

  // The aggregate and the sort read all of the rows, so execute returns the error.
  query_err(&mut db, "SELECT sum(d) FROM u", "Double (1e308 + 1e308) out of range");
  query_err(&mut db, "SELECT avg(d) FROM u", "Double (1e308 + 1e308) out of range");
  query_err(&mut db, "SELECT sum(f) FROM u", "Float (3e38 + 3e38) out of range");
  query_err(&mut db, "SELECT d FROM u ORDER BY d * 10", "Double (1e308 * 1e1) out of range");

  // The average of FLOAT values is computed in DOUBLE.
  let rows = query(&mut db, "SELECT avg(f) FROM u");
  assert_rows(&rows, &[&[Val::Double(3e38f32 as f64)]]);

  // Explicit infinity is a value.
  query_txn_commit(&mut db, &["INSERT INTO u VALUES (CAST('inf' AS DOUBLE), NULL)"]);
  let rows = query(&mut db, "SELECT sum(d) FROM u WHERE d > 1.7e308");
  assert_rows(&rows, &[&[Val::Double(f64::INFINITY)]]);
}
