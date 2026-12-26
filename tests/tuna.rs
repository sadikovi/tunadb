use std::io::Write;
use std::process::{Command, Stdio};

// Runs the shell on an in-memory database with the given input and returns its output.
// Panics if the shell does not exit successfully.
fn run_shell(input: &str) -> String {
  let mut shell = Command::new(env!("CARGO_BIN_EXE_tuna"))
    .stdin(Stdio::piped())
    .stdout(Stdio::piped())
    .stderr(Stdio::piped())
    .spawn()
    .unwrap();
  // Stdin is closed at the end of the statement, which stops the shell.
  shell.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
  let output = shell.wait_with_output().unwrap();
  assert!(
    output.status.success(),
    "shell failed: {}",
    String::from_utf8_lossy(&output.stderr)
  );
  String::from_utf8(output.stdout).unwrap()
}

#[test]
fn test_shell_continues_after_row_error() {
  let output = run_shell(concat!(
    "CREATE TABLE t (a INT, b INT);\n",
    "INSERT INTO t VALUES (10, 5), (20, 0);\n",
    "SELECT a / b FROM t;\n",
    "SELECT count(*) AS total FROM t;\n",
  ));
  let (_, after_error) = output
    .split_once("Error: Execution error: Division by zero")
    .unwrap_or_else(|| panic!("no error in the output: {}", output));
  // The table is still there.
  assert!(after_error.contains("total"), "unexpected output: {}", output);
  assert!(after_error.contains("(1 row)"), "unexpected output: {}", output);
}
