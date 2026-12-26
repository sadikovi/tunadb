use tunadb::api::Database;
use tunadb::common::error::Res;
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
        rows = result.rows.map(|r| r.unwrap()).collect();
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
fn test_group_by_not_supported_yet() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  query_err(&mut db, "SELECT a FROM t GROUP BY a HAVING a > 1", "GROUP BY and HAVING");
}

#[test]
fn test_join_not_supported_yet() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT)");
  query(&mut db, "CREATE TABLE u (a INT)");
  query_err(&mut db, "SELECT * FROM t LEFT JOIN u ON t.a = u.a", "JOIN is not supported");
  query_err(&mut db, "SELECT * FROM t, u", "JOIN is not supported");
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

//==================================================
// Aggregate functions (resolved, not executed yet)
//==================================================

#[test]
fn test_aggregate_function_not_executable_yet() {
  let mut db = setup();
  query(&mut db, "CREATE TABLE t (a INT, c TEXT)");
  // Resolution works, planning stops it until the aggregate operator exists.
  query_err(&mut db, "SELECT count(*) FROM t", "Aggregate functions are not supported yet");
  query_err(&mut db, "SELECT max(a) + 1 FROM t", "Aggregate functions are not supported yet");
  // Errors found by analysis come first.
  query_err(&mut db, "SELECT sum(c) FROM t", "sum does not support an argument of type TEXT");
  query_err(&mut db, "SELECT foo(a) FROM t", "Unknown function foo");
  query_err(&mut db, "SELECT count(a) FROM t WHERE count(*) > 1", "not allowed in WHERE");
  query_err(&mut db, "SELECT count(* FROM t", "Expected ')' to close the function call");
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

