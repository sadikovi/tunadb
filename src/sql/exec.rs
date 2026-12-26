use std::cmp::Ordering;
use std::collections::HashMap;
use std::convert::TryFrom;
use std::fmt::LowerExp;
use std::iter::FusedIterator;
use std::mem::size_of;
use std::rc::Rc;
use std::str::FromStr;
use crate::common::error::{Error, Res};
use crate::sql::catalog::{
  self,
  RelationInfo,
  RelationType,
  INFORMATION_SCHEMA_COLUMNS,
  INFORMATION_SCHEMA_RELATIONS,
  INFORMATION_SCHEMA_SCHEMATA,
};
use crate::sql::key::{KeyValue, cmp_key_values, encode_key_part};
use crate::sql::mem::{MemSize, MemoryPool, Reservation, spill_unimplemented};
use crate::sql::plan::{
  AggregateKind,
  Expression,
  JoinType,
  LogicalPlan,
  PhysicalPlan,
  SortKey,
};
use crate::sql::trees;
use crate::sql::row::Row;
use crate::sql::session::Session;
use crate::sql::types::{Fields, Type};
use crate::storage::btree::BTreeIter;
use crate::storage::txn::{TransactionRef, next_object_id};

// The runtime value produced by evaluating a single expression against a row.
// Mirrors the SQL type system (Section 1.1 of SQL_SEMANTICS.md) but lives only
// inside the evaluator — it is never stored or returned to callers of `execute`.
#[derive(Debug, PartialEq)]
enum ExprEvalResult {
  // Represents an absent / unknown value (SQL NULL).
  Null,
  Bool(bool),
  Int(i32),
  BigInt(i64),
  Float(f32),
  Double(f64),
  Text(String),
}

// Writes `value` into the column at position `idx` of `row`.
fn set_value(row: &mut Row, idx: usize, value: &ExprEvalResult) {
  match value {
    ExprEvalResult::Null => row.set_null(idx, true),
    ExprEvalResult::Bool(v) => row.set_bool(idx, *v),
    ExprEvalResult::Int(v) => row.set_i32(idx, *v),
    ExprEvalResult::BigInt(v) => row.set_i64(idx, *v),
    ExprEvalResult::Float(v) => row.set_f32(idx, *v),
    ExprEvalResult::Double(v) => row.set_f64(idx, *v),
    ExprEvalResult::Text(v) => row.set_str(idx, v),
  }
}

// Truncates the value toward zero and returns None if the result does not fit in INT (§4.2).
// The bounds are checked after truncation, and before `as`, which saturates. NaN is out of range.
fn truncate_to_i32(value: f64) -> Option<i32> {
  let value = value.trunc();
  if value >= i32::MIN as f64 && value <= i32::MAX as f64 {
    Some(value as i32)
  } else {
    None
  }
}

// The same as `truncate_to_i32` for BIGINT.
fn truncate_to_i64(value: f64) -> Option<i64> {
  let value = value.trunc();
  // i64::MAX is not representable as f64 and rounds up to 2^63, which is already out of range.
  if value >= i64::MIN as f64 && value < i64::MAX as f64 {
    Some(value as i64)
  } else {
    None
  }
}

// Returns the `result` of a floating point operation, or an error if it overflowed (§8.4).
// The result is infinite only if one of the operands is.
fn check_overflow<T>(tpe: &str, left: T, op: &str, right: T, result: T) -> Res<T>
  where T: Copy + LowerExp + Into<f64>
{
  if result.into().is_infinite() && left.into().is_finite() && right.into().is_finite() {
    return Err(
      Error::SQLExecutionError(
        format!("{} ({:e} {} {:e}) out of range", tpe, left, op, right)
      )
    );
  }
  Ok(result)
}

// Parses the text as FLOAT or DOUBLE, `tpe` is used in the error message (§4.2).
fn parse_float<T>(text: &str, tpe: &Type) -> Res<T> where T: Copy + FromStr + Into<f64> {
  match text.parse::<T>() {
    // A number that is too large is parsed as infinity. The names of infinity have no digits.
    Ok(value) if value.into().is_infinite() && text.bytes().any(|c| c.is_ascii_digit()) => {
      Err(Error::SQLExecutionError(format!("Cast \"{}\" as {} out of range", text, tpe)))
    },
    Ok(value) => Ok(value),
    Err(_) => Err(Error::SQLExecutionError(format!("Cast \"{}\" as {} invalid", text, tpe))),
  }
}

// Reads the column at position `idx` of `row` as the given type.
fn read_column(row: &Row, idx: usize, tpe: &Type) -> Res<ExprEvalResult> {
  if row.is_null(idx) {
    return Ok(ExprEvalResult::Null);
  }
  match tpe {
    Type::BOOL => Ok(ExprEvalResult::Bool(row.get_bool(idx))),
    Type::INT => Ok(ExprEvalResult::Int(row.get_i32(idx))),
    Type::BIGINT => Ok(ExprEvalResult::BigInt(row.get_i64(idx))),
    Type::FLOAT => Ok(ExprEvalResult::Float(row.get_f32(idx))),
    Type::DOUBLE => Ok(ExprEvalResult::Double(row.get_f64(idx))),
    Type::TEXT => Ok(ExprEvalResult::Text(row.get_str(idx).to_string())),
    tpe => unreachable!("Column read: unsupported column type {:?}", tpe),
  }
}

// Recursively evaluates `expr` against the given `row`.
//
// The analysis pass guarantees that every `Expression` reaching this function
// is fully type-resolved, so type mismatches hit `unreachable!` rather than
// returning errors. Runtime errors (overflow, division by zero, out-of-range
// casts, unparseable strings) are returned as `Err(SQLExecutionError(...))`.
//
// NULL semantics follow SQL_SEMANTICS.md §2: any operation with a NULL operand
// propagates NULL, except IS NULL / IS NOT NULL which always return a Bool.
fn expr_eval(expr: &Expression, row: &Row) -> Res<ExprEvalResult> {
  match expr {
    Expression::Add(ref left, ref right) => {
      let lvalue = expr_eval(left, row)?;
      let rvalue = expr_eval(right, row)?;
      match (lvalue, rvalue) {
        (ExprEvalResult::Null, _) | (_, ExprEvalResult::Null) => Ok(ExprEvalResult::Null),
        (ExprEvalResult::Int(l), ExprEvalResult::Int(r)) => {
          match l.checked_add(r) {
            Some(value) => Ok(ExprEvalResult::Int(value)),
            None => Err(Error::SQLExecutionError(format!("Int ({} + {}) out of range", l, r)))
          }
        },
        (ExprEvalResult::BigInt(l), ExprEvalResult::BigInt(r)) => {
          match l.checked_add(r) {
            Some(value) => Ok(ExprEvalResult::BigInt(value)),
            None => Err(Error::SQLExecutionError(format!("BigInt ({} + {}) out of range", l, r)))
          }
        },
        (ExprEvalResult::Float(l), ExprEvalResult::Float(r)) => {
          check_overflow("Float", l, "+", r, l + r).map(ExprEvalResult::Float)
        },
        (ExprEvalResult::Double(l), ExprEvalResult::Double(r)) => {
          check_overflow("Double", l, "+", r, l + r).map(ExprEvalResult::Double)
        },
        (l, r) => unreachable!("Add: unexpected type combination {:?} + {:?}", l, r),
      }
    },
    Expression::Alias(ref child, _) => expr_eval(child, row),
    // The right operand is not evaluated when the left one is FALSE (§2.6).
    Expression::And(ref left, ref right) => {
      let lvalue = expr_eval(left, row)?;
      if lvalue == ExprEvalResult::Bool(false) {
        return Ok(lvalue);
      }
      let rvalue = expr_eval(right, row)?;
      match (lvalue, rvalue) {
        // NULL AND FALSE = FALSE (§2.6).
        (_, ExprEvalResult::Bool(false)) => Ok(ExprEvalResult::Bool(false)),
        (ExprEvalResult::Null, _) | (_, ExprEvalResult::Null) => Ok(ExprEvalResult::Null),
        (ExprEvalResult::Bool(l), ExprEvalResult::Bool(r)) => Ok(ExprEvalResult::Bool(l && r)),
        (l, r) => unreachable!("And: unexpected type combination {:?} AND {:?}", l, r),
      }
    },
    // Returns the first THEN whose WHEN condition evaluates to TRUE.
    // If no branch matches and there is no ELSE, returns NULL.
    Expression::CaseWhen(ref pairs, ref else_expr) => {
      for (when, then) in pairs.iter() {
        if expr_eval(when, row)? == ExprEvalResult::Bool(true) {
          return expr_eval(then, row);
        }
      }
      match else_expr {
        Some(ref e) => expr_eval(e, row),
        None => Ok(ExprEvalResult::Null),
      }
    },
    // Cast rules follow §4 of SQL_SEMANTICS.md.
    // Widening casts (§4.1) always succeed. Narrowing casts (§4.2) are checked
    // at runtime and return SQLExecutionError on overflow or parse failure.
    Expression::Cast(ref expr, ref tpe) => {
      match expr_eval(expr, row)? {
        // NULL cast to any type remains NULL (§4.1).
        ExprEvalResult::Null => Ok(ExprEvalResult::Null),
        ExprEvalResult::Bool(v) => match tpe.as_ref() {
          Type::BOOL => Ok(ExprEvalResult::Bool(v)),
          Type::TEXT => Ok(ExprEvalResult::Text(v.to_string())),
          t => unreachable!("Cast: unexpected type combination Bool({}) as {:?}", v, t),
        },
        ExprEvalResult::Int(v) => match tpe.as_ref() {
          Type::INT => Ok(ExprEvalResult::Int(v)),
          Type::BIGINT => Ok(ExprEvalResult::BigInt(v as i64)),
          Type::FLOAT => Ok(ExprEvalResult::Float(v as f32)),
          Type::DOUBLE => Ok(ExprEvalResult::Double(v as f64)),
          Type::TEXT => Ok(ExprEvalResult::Text(v.to_string())),
          t => unreachable!("Cast: unexpected type combination Int({}) as {:?}", v, t),
        },
        ExprEvalResult::BigInt(v) => match tpe.as_ref() {
          // Narrowing: fails if v is outside i32 range (§4.2).
          Type::INT => {
            i32::try_from(v)
              .map(ExprEvalResult::Int)
              .map_err(|_| Error::SQLExecutionError(format!("Cast {} as INT out of range", v)))
          },
          Type::BIGINT => Ok(ExprEvalResult::BigInt(v)),
          Type::FLOAT => Ok(ExprEvalResult::Float(v as f32)),
          Type::DOUBLE => Ok(ExprEvalResult::Double(v as f64)),
          Type::TEXT => Ok(ExprEvalResult::Text(v.to_string())),
          t => unreachable!("Cast: unexpected type combination BigInt({}) as {:?}", v, t),
        },
        ExprEvalResult::Float(v) => match tpe.as_ref() {
          // Widening to f64 is exact.
          Type::INT => match truncate_to_i32(v as f64) {
            Some(value) => Ok(ExprEvalResult::Int(value)),
            None => Err(Error::SQLExecutionError(format!("Cast {} as INT out of range", v))),
          },
          Type::BIGINT => match truncate_to_i64(v as f64) {
            Some(value) => Ok(ExprEvalResult::BigInt(value)),
            None => Err(Error::SQLExecutionError(format!("Cast {} as BIGINT out of range", v))),
          },
          Type::FLOAT => Ok(ExprEvalResult::Float(v)),
          Type::DOUBLE => Ok(ExprEvalResult::Double(v as f64)),
          Type::TEXT => Ok(ExprEvalResult::Text(v.to_string())),
          t => unreachable!("Cast: unexpected type combination Float({}) as {:?}", v, t),
        },
        ExprEvalResult::Double(v) => match tpe.as_ref() {
          Type::INT => match truncate_to_i32(v) {
            Some(value) => Ok(ExprEvalResult::Int(value)),
            None => Err(Error::SQLExecutionError(format!("Cast {} as INT out of range", v))),
          },
          Type::BIGINT => match truncate_to_i64(v) {
            Some(value) => Ok(ExprEvalResult::BigInt(value)),
            None => Err(Error::SQLExecutionError(format!("Cast {} as BIGINT out of range", v))),
          },
          // Narrowing: fails if a finite value becomes infinite (§4.2).
          Type::FLOAT => {
            let value = v as f32;
            if value.is_infinite() && v.is_finite() {
              return Err(Error::SQLExecutionError(format!("Cast {:e} as FLOAT out of range", v)));
            }
            Ok(ExprEvalResult::Float(value))
          },
          Type::DOUBLE => Ok(ExprEvalResult::Double(v)),
          Type::TEXT => Ok(ExprEvalResult::Text(v.to_string())),
          t => unreachable!("Cast: unexpected type combination Double({}) as {:?}", v, t),
        },
        ExprEvalResult::Text(v) => match tpe.as_ref() {
          // All TEXT narrowing casts parse at runtime; invalid strings are errors (§4.2).
          Type::INT => v.parse::<i32>()
            .map(ExprEvalResult::Int)
            .map_err(|_| Error::SQLExecutionError(format!("Cast \"{}\" as {} invalid", v, tpe))),
          Type::BIGINT => v.parse::<i64>()
            .map(ExprEvalResult::BigInt)
            .map_err(|_| Error::SQLExecutionError(format!("Cast \"{}\" as {} invalid", v, tpe))),
          Type::FLOAT => parse_float::<f32>(&v, tpe).map(ExprEvalResult::Float),
          Type::DOUBLE => parse_float::<f64>(&v, tpe).map(ExprEvalResult::Double),
          // Accepted case-insensitively per §4.2; anything else is a runtime error.
          Type::BOOL => match v.to_ascii_lowercase().as_str() {
            "true"  => Ok(ExprEvalResult::Bool(true)),
            "false" => Ok(ExprEvalResult::Bool(false)),
            _ => Err(Error::SQLExecutionError(format!("Cast \"{}\" as {} invalid", v, tpe))),
          },
          Type::TEXT => Ok(ExprEvalResult::Text(v)),
          t => unreachable!("Cast: unexpected type combination Text({}) as {}", v, t),
        },
      }
    },
    Expression::Concat(ref left, ref right) => {
      let lvalue = expr_eval(left, row)?;
      let rvalue = expr_eval(right, row)?;
      match (lvalue, rvalue) {
        (ExprEvalResult::Null, _) | (_, ExprEvalResult::Null) => Ok(ExprEvalResult::Null),
        (ExprEvalResult::Text(l), ExprEvalResult::Text(r)) => {
          Ok(ExprEvalResult::Text(format!("{}{}", l, r)))
        },
        (l, r) => unreachable!("Concat: unexpected type combination {:?} || {:?}", l, r),
      }
    },
    // Reads the column at `index` from the row. The static type comes from the
    // table schema rather than the value, so we always know which Row getter to call.
    Expression::ColumnRef(_, ref table_info, _, ref index) => {
      read_column(row, *index, table_info.field_at(*index).data_type())
    },
    Expression::InputRef(ref index, _, ref tpe, _) => read_column(row, *index, tpe),
    // Integer division truncates toward zero (§3.3). Division by zero and
    // MIN / -1 (which would overflow) are both runtime errors (§8.5).
    // Float / double division by zero is also a runtime error (§8.5).
    Expression::Divide(ref left, ref right) => {
      let lvalue = expr_eval(left, row)?;
      let rvalue = expr_eval(right, row)?;
      match (lvalue, rvalue) {
        (ExprEvalResult::Null, _) | (_, ExprEvalResult::Null) => Ok(ExprEvalResult::Null),
        (ExprEvalResult::Int(l), ExprEvalResult::Int(r)) => {
          match l.checked_div(r) {
            Some(value) => Ok(ExprEvalResult::Int(value)),
            None if r == 0 => Err(Error::SQLExecutionError("Division by zero".to_string())),
            None => Err(Error::SQLExecutionError(format!("Int ({} / {}) out of range", l, r))),
          }
        },
        (ExprEvalResult::BigInt(l), ExprEvalResult::BigInt(r)) => {
          match l.checked_div(r) {
            Some(value) => Ok(ExprEvalResult::BigInt(value)),
            None if r == 0 => Err(Error::SQLExecutionError("Division by zero".to_string())),
            None => Err(Error::SQLExecutionError(format!("BigInt ({} / {}) out of range", l, r))),
          }
        },
        (ExprEvalResult::Float(l), ExprEvalResult::Float(r)) => {
          if r == 0.0 { return Err(Error::SQLExecutionError("Division by zero".to_string())); }
          check_overflow("Float", l, "/", r, l / r).map(ExprEvalResult::Float)
        },
        (ExprEvalResult::Double(l), ExprEvalResult::Double(r)) => {
          if r == 0.0 { return Err(Error::SQLExecutionError("Division by zero".to_string())); }
          check_overflow("Double", l, "/", r, l / r).map(ExprEvalResult::Double)
        },
        (l, r) => unreachable!("Divide: unexpected type combination {:?} / {:?}", l, r),
      }
    },
    // The comparison operators order values as ORDER BY does, NaN included (§8.6).
    Expression::Equals(ref left, ref right) => {
      compare(left, right, row, |ordering| ordering == Ordering::Equal)
    },
    Expression::GreaterThan(ref left, ref right) => {
      compare(left, right, row, |ordering| ordering == Ordering::Greater)
    },
    Expression::GreaterThanEquals(ref left, ref right) => {
      compare(left, right, row, |ordering| ordering != Ordering::Less)
    },
    Expression::AggregateFunction(kind, _) => {
      unreachable!("AggregateFunction: {} is evaluated by the aggregate operator", kind.name())
    },
    Expression::Function(name, _) => {
      unreachable!("Function: unresolved function {}", name)
    },
    Expression::Identifier(parts, name) => {
      unreachable!("Identifier: unresolved expression for parts {:?} and name {}", parts, name)
    },
    // IS NULL / IS NOT NULL always return a non-nullable Bool, even when the
    // child is NULL — they are the only expressions that consume NULL without
    // propagating it (§2.4, §7).
    Expression::IsNull(ref child) => {
      Ok(ExprEvalResult::Bool(expr_eval(child, row)? == ExprEvalResult::Null))
    },
    Expression::IsNotNull(ref child) => {
      Ok(ExprEvalResult::Bool(expr_eval(child, row)? != ExprEvalResult::Null))
    },
    Expression::LessThan(ref left, ref right) => {
      compare(left, right, row, |ordering| ordering == Ordering::Less)
    },
    Expression::LessThanEquals(ref left, ref right) => {
      compare(left, right, row, |ordering| ordering != Ordering::Greater)
    },
    Expression::LiteralBool(value) => Ok(ExprEvalResult::Bool(*value)),
    Expression::LiteralInt(value) => Ok(ExprEvalResult::Int(*value)),
    Expression::LiteralBigInt(value) => Ok(ExprEvalResult::BigInt(*value)),
    Expression::LiteralFloat(value) => Ok(ExprEvalResult::Float(*value)),
    Expression::LiteralDouble(value) => Ok(ExprEvalResult::Double(*value)),
    Expression::LiteralString(value) => Ok(ExprEvalResult::Text(value.as_ref().clone())),
    Expression::Multiply(ref left, ref right) => {
      let lvalue = expr_eval(left, row)?;
      let rvalue = expr_eval(right, row)?;
      match (lvalue, rvalue) {
        (ExprEvalResult::Null, _) | (_, ExprEvalResult::Null) => Ok(ExprEvalResult::Null),
        (ExprEvalResult::Int(l), ExprEvalResult::Int(r)) => {
          match l.checked_mul(r) {
            Some(value) => Ok(ExprEvalResult::Int(value)),
            None => Err(Error::SQLExecutionError(format!("Int ({} * {}) out of range", l, r))),
          }
        },
        (ExprEvalResult::BigInt(l), ExprEvalResult::BigInt(r)) => {
          match l.checked_mul(r) {
            Some(value) => Ok(ExprEvalResult::BigInt(value)),
            None => Err(Error::SQLExecutionError(format!("BigInt ({} * {}) out of range", l, r))),
          }
        },
        (ExprEvalResult::Float(l), ExprEvalResult::Float(r)) => {
          check_overflow("Float", l, "*", r, l * r).map(ExprEvalResult::Float)
        },
        (ExprEvalResult::Double(l), ExprEvalResult::Double(r)) => {
          check_overflow("Double", l, "*", r, l * r).map(ExprEvalResult::Double)
        },
        (l, r) => unreachable!("Multiply: unexpected type combination {:?} * {:?}", l, r),
      }
    },
    Expression::Not(ref child) => {
      match expr_eval(child, row)? {
        ExprEvalResult::Null => Ok(ExprEvalResult::Null),
        ExprEvalResult::Bool(v) => Ok(ExprEvalResult::Bool(!v)),
        v => unreachable!("Not: unexpected type combination {:?}", v),
      }
    },
    Expression::NotEquals(ref left, ref right) => {
      compare(left, right, row, |ordering| ordering != Ordering::Equal)
    },
    Expression::Null => Ok(ExprEvalResult::Null),
    // The right operand is not evaluated when the left one is TRUE (§2.6).
    Expression::Or(ref left, ref right) => {
      let lvalue = expr_eval(left, row)?;
      if lvalue == ExprEvalResult::Bool(true) {
        return Ok(lvalue);
      }
      let rvalue = expr_eval(right, row)?;
      match (lvalue, rvalue) {
        // NULL OR TRUE = TRUE (§2.6).
        (_, ExprEvalResult::Bool(true)) => Ok(ExprEvalResult::Bool(true)),
        (ExprEvalResult::Null, _) | (_, ExprEvalResult::Null) => Ok(ExprEvalResult::Null),
        (ExprEvalResult::Bool(l), ExprEvalResult::Bool(r)) => Ok(ExprEvalResult::Bool(l || r)),
        (l, r) => unreachable!("Or: unexpected type combination {:?} OR {:?}", l, r),
      }
    },
    Expression::Star(ref parts) => {
      unreachable!("Star: unresolved expression for parts {:?}", parts)
    },
    Expression::Subtract(ref left, ref right) => {
      let lvalue = expr_eval(left, row)?;
      let rvalue = expr_eval(right, row)?;
      match (lvalue, rvalue) {
        (ExprEvalResult::Null, _) | (_, ExprEvalResult::Null) => Ok(ExprEvalResult::Null),
        (ExprEvalResult::Int(l), ExprEvalResult::Int(r)) => {
          match l.checked_sub(r) {
            Some(value) => Ok(ExprEvalResult::Int(value)),
            None => Err(Error::SQLExecutionError(format!("Int ({} - {}) out of range", l, r))),
          }
        },
        (ExprEvalResult::BigInt(l), ExprEvalResult::BigInt(r)) => {
          match l.checked_sub(r) {
            Some(value) => Ok(ExprEvalResult::BigInt(value)),
            None => Err(Error::SQLExecutionError(format!("BigInt ({} - {}) out of range", l, r))),
          }
        },
        (ExprEvalResult::Float(l), ExprEvalResult::Float(r)) => {
          check_overflow("Float", l, "-", r, l - r).map(ExprEvalResult::Float)
        },
        (ExprEvalResult::Double(l), ExprEvalResult::Double(r)) => {
          check_overflow("Double", l, "-", r, l - r).map(ExprEvalResult::Double)
        },
        (l, r) => unreachable!("Subtract: unexpected type combination {:?} - {:?}", l, r),
      }
    },
    Expression::UnaryPlus(ref child) => {
      match expr_eval(child, row)? {
        ExprEvalResult::Null => Ok(ExprEvalResult::Null),
        ExprEvalResult::Int(v) => Ok(ExprEvalResult::Int(v)),
        ExprEvalResult::BigInt(v) => Ok(ExprEvalResult::BigInt(v)),
        ExprEvalResult::Float(v) => Ok(ExprEvalResult::Float(v)),
        ExprEvalResult::Double(v) => Ok(ExprEvalResult::Double(v)),
        v => unreachable!("UnaryPlus: unexpected type combination {:?}", v),
      }
    },
    Expression::UnaryMinus(ref child) => {
      match expr_eval(child, row)? {
        ExprEvalResult::Null => Ok(ExprEvalResult::Null),
        ExprEvalResult::Int(v) => {
          match v.checked_neg() {
            Some(value) => Ok(ExprEvalResult::Int(value)),
            None => Err(Error::SQLExecutionError(format!("Int -({}) out of range", v))),
          }
        },
        ExprEvalResult::BigInt(v) => {
          match v.checked_neg() {
            Some(value) => Ok(ExprEvalResult::BigInt(value)),
            None => Err(Error::SQLExecutionError(format!("BigInt -({}) out of range", v))),
          }
        },
        ExprEvalResult::Float(v) => Ok(ExprEvalResult::Float(-v)),
        ExprEvalResult::Double(v) => Ok(ExprEvalResult::Double(-v)),
        v => unreachable!("UnaryMinus: unexpected type combination {:?}", v),
      }
    },
  }
}

pub enum RowIter {
  EmptyIter,
  FromVecIter { rows: Vec<Row>, reservation: Reservation },
  FilterIter { is_stopped: bool, expr: Rc<Expression>, parent: Box<RowIter> },
  LimitIter { is_stopped: bool, limit: usize, parent: Box<RowIter> },
  ProjectIter { is_stopped: bool, exprs: Rc<Vec<Expression>>, parent: Box<RowIter> },
  ScanIter { table_info: Rc<RelationInfo>, iter: BTreeIter },
}

impl RowIter {
  // Returns an empty iterator.
  #[inline]
  fn empty() -> Self {
    Self::EmptyIter
  }

  // Returns an iterator over the buffered rows.
  // The rows are already allocated, so their size is charged to the pool after the fact; if
  // the pool cannot cover it, an error is returned. Memory is released as rows are consumed
  // and the remainder is released when the iterator is dropped.
  fn from_vec(pool: &Rc<MemoryPool>, owner: &'static str, rows: Vec<Row>) -> Res<Self> {
    let mut reservation = pool.reservation(owner);
    reservation.grow(rows.mem_size())?;
    Ok(Self::from_reserved(rows, reservation))
  }

  // Returns an iterator over rows whose memory is already held by `reservation`.
  fn from_reserved(mut rows: Vec<Row>, reservation: Reservation) -> Self {
    rows.reverse();
    Self::FromVecIter { rows, reservation }
  }

  // Returns an iterator that yields only rows for which `expr` evaluates to true.
  fn filter(expr: Rc<Expression>, plan: RowIter) -> Self {
    Self::FilterIter { is_stopped: false, expr, parent: Box::new(plan) }
  }

  // Returns an iterator that projects each row from `parent` through `exprs`.
  fn project(exprs: Rc<Vec<Expression>>, plan: RowIter) -> Self {
    Self::ProjectIter { is_stopped: false, exprs, parent: Box::new(plan) }
  }

  // Returns an iterator that is limited to `limit` rows from the `parent`.
  #[inline]
  fn limit(limit: usize, plan: RowIter) -> Self {
    Self::LimitIter { is_stopped: false, limit: limit, parent: Box::new(plan) }
  }
}

impl Iterator for RowIter {
  type Item = Res<Row>;

  fn next(&mut self) -> Option<Self::Item> {
    match self {
      RowIter::EmptyIter => None,
      RowIter::FromVecIter { rows, reservation } => {
        let row = rows.pop()?;
        reservation.shrink(row.mem_size());
        Some(Ok(row))
      },
      RowIter::FilterIter { ref mut is_stopped, ref expr, parent } => {
        while !*is_stopped {
          match parent.next() {
            Some(Ok(row)) => {
              match expr_eval(expr.as_ref(), &row) {
                Ok(ExprEvalResult::Bool(true)) => {
                  return Some(Ok(row));
                },
                // A NULL predicate does not pass the row (SQL_SEMANTICS.md section 2.7).
                Ok(ExprEvalResult::Bool(false)) | Ok(ExprEvalResult::Null) => {
                  continue;
                },
                Ok(res) => {
                  unreachable!("FilterIter: unexpected eval result {:?}", res)
                },
                Err(err) => {
                  *is_stopped = true;
                  return Some(Err(err));
                },
              }
            },
            Some(Err(err)) => {
              *is_stopped = true;
              return Some(Err(err));
            }
            None => {
              return None;
            }
          }
        }

        None
      },
      RowIter::LimitIter { ref mut is_stopped, ref mut limit, parent } => {
        if *limit > 0 && !*is_stopped {
          *limit -= 1;
          let row = parent.next();
          if let Some(Err(_)) = row {
            *is_stopped = true;
          }
          row
        } else {
          None
        }
      },
      RowIter::ProjectIter { ref mut is_stopped, ref exprs, parent } => {
        if *is_stopped {
          return None;
        }
        match parent.next() {
          Some(Ok(row)) => {
            let mut out = Row::new(exprs.len());
            for (i, expr) in exprs.iter().enumerate() {
              match expr_eval(expr, &row) {
                Ok(value) => set_value(&mut out, i, &value),
                Err(err) => {
                  *is_stopped = true;
                  return Some(Err(err));
                },
              }
            }
            Some(Ok(out))
          },
          Some(Err(err)) => {
            *is_stopped = true;
            Some(Err(err))
          },
          None => None,
        }
      },
      RowIter::ScanIter { table_info, iter } => {
        // The rows are read lazily, which can happen after the end of the transaction.
        if !iter.is_valid() {
          *self = RowIter::EmptyIter;
          return Some(Err(
            Error::SQLExecutionError(
              "The result is no longer valid, the data has been changed since".to_string()
            )
          ));
        }
        iter.next().map(|(key, data)| {
          let user_row = Row::from_buf(table_info.relation_fields().len(), data);
          let mut dst = Row::new(table_info.num_fields());
          for (i, field) in table_info.relation_fields().get().iter().enumerate() {
            if !user_row.is_null(i) {
              match field.data_type() {
                Type::BOOL => dst.set_bool(i, user_row.get_bool(i)),
                Type::INT => dst.set_i32(i, user_row.get_i32(i)),
                Type::BIGINT => dst.set_i64(i, user_row.get_i64(i)),
                Type::FLOAT => dst.set_f32(i, user_row.get_f32(i)),
                Type::DOUBLE => dst.set_f64(i, user_row.get_f64(i)),
                Type::TEXT => dst.set_str(i, user_row.get_str(i)),
                Type::NULL => {},
                Type::STRUCT(_) => unreachable!("ScanIter: STRUCT fields are not supported"),
              }
            }
          }
          // Append values for internal fields. Currently only _rowid_ exists,
          // whose value is the B+tree key.
          for i in 0..table_info.internal_fields().len() {
            dst.set_i64(table_info.relation_fields().len() + i, u8_u64!(key) as i64);
          }
          Ok(dst)
        })
      },
    }
  }
}

impl FusedIterator for RowIter {}

// Converts an evaluated value to the key value used for ordering.
fn key_value(value: &ExprEvalResult) -> KeyValue<'_> {
  match value {
    ExprEvalResult::Null => KeyValue::Null,
    ExprEvalResult::Bool(v) => KeyValue::Bool(*v),
    ExprEvalResult::Int(v) => KeyValue::Int(*v),
    ExprEvalResult::BigInt(v) => KeyValue::BigInt(*v),
    ExprEvalResult::Float(v) => KeyValue::Float(*v),
    ExprEvalResult::Double(v) => KeyValue::Double(*v),
    ExprEvalResult::Text(v) => KeyValue::Text(v),
  }
}

// Returns the types of the columns of a schema.
fn column_types(fields: &Fields) -> Vec<Type> {
  fields.get().iter().map(|field| field.data_type().clone()).collect()
}

// Copies the columns `0..types.len()` of `src` into `dst` starting at the column `offset`. Columns
// of `src` after those, such as the internal ones of a table row, are not copied.
fn copy_columns(src: &Row, dst: &mut Row, offset: usize, types: &[Type]) -> Res<()> {
  for (i, tpe) in types.iter().enumerate() {
    set_value(dst, offset + i, &read_column(src, i, tpe)?);
  }
  Ok(())
}

// Joins the rows of `left` and `right` with a nested loop (SQL_SEMANTICS.md section 18). A joined
// row is the columns of the left row followed by the columns of the right row, `condition` is
// evaluated against it and None matches every pair.
// This is a blocking operator: the right side is read into memory once, and the joined rows are
// buffered, both charged to the memory pool. Rows are returned in the order of the left side,
// followed by the right rows that have no match for RIGHT and FULL joins.
fn join_rows(
  pool: &Rc<MemoryPool>,
  join_type: JoinType,
  condition: Option<&Expression>,
  left_types: &[Type],
  right_types: &[Type],
  left: RowIter,
  right: RowIter,
) -> Res<RowIter> {
  let mut reservation = pool.reservation("Join");
  let preserves_left = matches!(join_type, JoinType::Left | JoinType::Full);
  let preserves_right = matches!(join_type, JoinType::Right | JoinType::Full);
  let width = left_types.len() + right_types.len();

  let mut right_rows: Vec<Row> = Vec::new();
  let mut right_bytes = 0usize;
  for result in right {
    let row = result?;
    let cost = row.mem_size();
    if !reservation.try_grow(cost) {
      // TODO: partition both sides by the join key and join the partitions one by one.
      spill_unimplemented("Join", cost, pool);
    }
    right_bytes += cost;
    right_rows.push(row);
  }

  let mut right_matched = vec![false; right_rows.len()];
  let mut joined_rows: Vec<Row> = Vec::new();
  let mut push = |reservation: &mut Reservation, row: Row| {
    let cost = row.mem_size();
    if !reservation.try_grow(cost) {
      spill_unimplemented("Join", cost, pool);
    }
    joined_rows.push(row);
  };

  for result in left {
    let left_row = result?;
    // The left columns stay in the scratch row, the right ones are replaced for every pair.
    let mut scratch = Row::new(width);
    copy_columns(&left_row, &mut scratch, 0, left_types)?;

    let mut matched = false;
    for (i, right_row) in right_rows.iter().enumerate() {
      copy_columns(right_row, &mut scratch, left_types.len(), right_types)?;
      let is_match = match condition {
        None => true,
        Some(condition) => match expr_eval(condition, &scratch)? {
          ExprEvalResult::Bool(value) => value,
          // A NULL condition does not match (SQL_SEMANTICS.md section 18.2).
          ExprEvalResult::Null => false,
          other => unreachable!("Join: unexpected condition result {:?}", other),
        },
      };
      if is_match {
        matched = true;
        right_matched[i] = true;
        push(&mut reservation, scratch.clone());
      }
    }

    if !matched && preserves_left {
      // The right columns are NULL.
      let mut row = Row::new(width);
      copy_columns(&left_row, &mut row, 0, left_types)?;
      push(&mut reservation, row);
    }
  }

  if preserves_right {
    for (i, right_row) in right_rows.iter().enumerate() {
      if !right_matched[i] {
        let mut row = Row::new(width);
        copy_columns(right_row, &mut row, left_types.len(), right_types)?;
        push(&mut reservation, row);
      }
    }
  }

  // The right rows are no longer needed, only the joined rows stay reserved.
  drop(right_rows);
  reservation.shrink(right_bytes);
  Ok(RowIter::from_reserved(joined_rows, reservation))
}

// Drains `child`, orders its rows by `keys`, and returns an iterator over the sorted rows.
// This is a blocking operator: all rows are buffered, charged to the memory pool as they arrive.
// Rows with equal keys keep their input order.
fn sort_rows(
  pool: &Rc<MemoryPool>,
  keys: &[SortKey],
  child: RowIter,
) -> Res<RowIter> {
  let mut reservation = pool.reservation("Sort");
  let mut entries: Vec<(Vec<u8>, Row)> = Vec::new();
  // Bytes that are only needed while sorting: the encoded keys and their bookkeeping.
  let mut key_bytes = 0usize;

  for result in child {
    let row = result?;

    let mut key = Vec::new();
    for sort_key in keys {
      let value = expr_eval(&sort_key.expr, &row)?;
      encode_key_part(&mut key, key_value(&value), sort_key.ascending, sort_key.nulls_first);
    }

    let key_cost = size_of::<Vec<u8>>() + key.capacity();
    let cost = row.mem_size() + key_cost;
    if !reservation.try_grow(cost) {
      // TODO: sort what is buffered, write it out as a run, and merge the runs at the end.
      spill_unimplemented("Sort", cost, pool);
    }
    key_bytes += key_cost;
    entries.push((key, row));
  }

  // The sort is stable: rows with equal keys stay in their input order.
  entries.sort_by(|a, b| a.0.cmp(&b.0));

  // The keys are no longer needed once the order is known.
  let rows: Vec<Row> = entries.into_iter().map(|(_, row)| row).collect();
  reservation.shrink(key_bytes);
  Ok(RowIter::from_reserved(rows, reservation))
}

// Compares two non-NULL values of the same type in the order of ORDER BY.
fn cmp_values(a: &ExprEvalResult, b: &ExprEvalResult) -> Ordering {
  cmp_key_values(key_value(a), key_value(b))
}

// Evaluates a comparison operator: NULL if an operand is NULL, otherwise `matches` applied to the
// order of the operands.
fn compare(
  left: &Expression,
  right: &Expression,
  row: &Row,
  matches: fn(Ordering) -> bool,
) -> Res<ExprEvalResult> {
  let lvalue = expr_eval(left, row)?;
  let rvalue = expr_eval(right, row)?;
  if lvalue == ExprEvalResult::Null || rvalue == ExprEvalResult::Null {
    return Ok(ExprEvalResult::Null);
  }
  Ok(ExprEvalResult::Bool(matches(cmp_values(&lvalue, &rvalue))))
}

// Heap memory held by a value, on top of the size of the value itself.
fn value_heap_size(value: &ExprEvalResult) -> usize {
  match value {
    ExprEvalResult::Text(v) => v.capacity(),
    _ => 0,
  }
}

// The running state of one aggregate function for one group (SQL_SEMANTICS.md section 17.4).
// NULL arguments are ignored by every function.
#[derive(Debug)]
enum Accumulator {
  Count(i64),
  // The sum of INT and BIGINT values, which is a BIGINT.
  SumBigInt { sum: i64, seen: bool },
  SumFloat { sum: f32, seen: bool },
  SumDouble { sum: f64, seen: bool },
  // The argument has type NULL, so there is never a value to add.
  SumNull,
  Avg { sum: f64, count: i64 },
  Extreme { is_max: bool, value: Option<ExprEvalResult> },
}

impl Accumulator {
  // Creates the state for `kind` applied to an argument of `arg_type`, None for COUNT(*).
  fn new(kind: AggregateKind, arg_type: Option<&Type>) -> Self {
    match kind {
      AggregateKind::Count => Accumulator::Count(0),
      AggregateKind::Sum => match arg_type {
        Some(Type::INT) | Some(Type::BIGINT) => Accumulator::SumBigInt { sum: 0, seen: false },
        Some(Type::FLOAT) => Accumulator::SumFloat { sum: 0.0, seen: false },
        Some(Type::DOUBLE) => Accumulator::SumDouble { sum: 0.0, seen: false },
        Some(Type::NULL) => Accumulator::SumNull,
        other => unreachable!("Aggregate: SUM of {:?} should be rejected by analysis", other),
      },
      AggregateKind::Avg => Accumulator::Avg { sum: 0.0, count: 0 },
      AggregateKind::Min => Accumulator::Extreme { is_max: false, value: None },
      AggregateKind::Max => Accumulator::Extreme { is_max: true, value: None },
    }
  }

  // Adds a value of the group. Returns the change in the heap memory held by the state.
  fn update(&mut self, value: &ExprEvalResult) -> Res<isize> {
    if *value == ExprEvalResult::Null {
      return Ok(0);
    }

    match (self, value) {
      (Accumulator::Count(count), _) => *count += 1,
      (Accumulator::SumBigInt { sum, seen }, ExprEvalResult::Int(v)) => {
        *sum = add_to_bigint_sum(*sum, *v as i64)?;
        *seen = true;
      },
      (Accumulator::SumBigInt { sum, seen }, ExprEvalResult::BigInt(v)) => {
        *sum = add_to_bigint_sum(*sum, *v)?;
        *seen = true;
      },
      (Accumulator::SumFloat { sum, seen }, ExprEvalResult::Float(v)) => {
        *sum = check_overflow("Float", *sum, "+", *v, *sum + *v)?;
        *seen = true;
      },
      (Accumulator::SumDouble { sum, seen }, ExprEvalResult::Double(v)) => {
        *sum = check_overflow("Double", *sum, "+", *v, *sum + *v)?;
        *seen = true;
      },
      (Accumulator::Avg { sum, count }, ExprEvalResult::Int(v)) => {
        *sum += *v as f64;
        *count += 1;
      },
      (Accumulator::Avg { sum, count }, ExprEvalResult::BigInt(v)) => {
        *sum += *v as f64;
        *count += 1;
      },
      (Accumulator::Avg { sum, count }, ExprEvalResult::Float(v)) => {
        *sum += *v as f64;
        *count += 1;
      },
      (Accumulator::Avg { sum, count }, ExprEvalResult::Double(v)) => {
        *sum = check_overflow("Double", *sum, "+", *v, *sum + *v)?;
        *count += 1;
      },
      (Accumulator::Extreme { is_max, value: current }, new) => {
        let replace = match current {
          None => true,
          Some(current) => {
            let ordering = cmp_values(new, current);
            if *is_max {
              ordering == Ordering::Greater
            } else {
              ordering == Ordering::Less
            }
          },
        };
        if replace {
          let delta = value_heap_size(new) as isize
            - current.as_ref().map(value_heap_size).unwrap_or(0) as isize;
          *current = Some(clone_value(new));
          return Ok(delta);
        }
      },
      (acc, value) => unreachable!("Aggregate: unexpected value {:?} for {:?}", value, acc),
    }
    Ok(0)
  }

  // Returns the result for the values added so far.
  fn finish(&self) -> ExprEvalResult {
    match self {
      Accumulator::Count(count) => ExprEvalResult::BigInt(*count),
      Accumulator::SumBigInt { sum, seen } => {
        if *seen {
          ExprEvalResult::BigInt(*sum)
        } else {
          ExprEvalResult::Null
        }
      },
      Accumulator::SumFloat { sum, seen } => {
        if *seen {
          ExprEvalResult::Float(*sum)
        } else {
          ExprEvalResult::Null
        }
      },
      Accumulator::SumDouble { sum, seen } => {
        if *seen {
          ExprEvalResult::Double(*sum)
        } else {
          ExprEvalResult::Null
        }
      },
      Accumulator::SumNull => ExprEvalResult::Null,
      Accumulator::Avg { sum, count } => {
        if *count > 0 {
          ExprEvalResult::Double(*sum / *count as f64)
        } else {
          ExprEvalResult::Null
        }
      },
      Accumulator::Extreme { value, .. } => match value {
        Some(value) => clone_value(value),
        None => ExprEvalResult::Null,
      },
    }
  }
}

fn add_to_bigint_sum(sum: i64, value: i64) -> Res<i64> {
  sum.checked_add(value).ok_or_else(|| {
    Error::SQLExecutionError(format!("BigInt (SUM {} + {}) out of range", sum, value))
  })
}

// ExprEvalResult does not implement Clone on purpose, values are normally moved.
fn clone_value(value: &ExprEvalResult) -> ExprEvalResult {
  match value {
    ExprEvalResult::Null => ExprEvalResult::Null,
    ExprEvalResult::Bool(v) => ExprEvalResult::Bool(*v),
    ExprEvalResult::Int(v) => ExprEvalResult::Int(*v),
    ExprEvalResult::BigInt(v) => ExprEvalResult::BigInt(*v),
    ExprEvalResult::Float(v) => ExprEvalResult::Float(*v),
    ExprEvalResult::Double(v) => ExprEvalResult::Double(*v),
    ExprEvalResult::Text(v) => ExprEvalResult::Text(v.clone()),
  }
}

// One group of an aggregation.
struct Group {
  values: Vec<ExprEvalResult>,
  accumulators: Vec<Accumulator>,
}

// Drains `child`, groups its rows by the values of `groups`, and returns one row per group: the
// grouping values followed by the aggregate results. Without grouping expressions all rows form
// one group, which exists even if there are no rows (SQL_SEMANTICS.md section 17.5).
// This is a blocking operator: the state of every group is held in memory and charged to the
// memory pool. Groups are returned in the order in which they first appear.
fn aggregate_rows(
  pool: &Rc<MemoryPool>,
  groups: &[Expression],
  aggregates: &[Expression],
  child: RowIter,
) -> Res<RowIter> {
  let mut reservation = pool.reservation("Aggregate");

  // Every aggregate is a function over an optional argument, COUNT(*) has none.
  let mut functions: Vec<(AggregateKind, Option<&Expression>, Option<Type>)> = Vec::new();
  for aggregate in aggregates {
    match aggregate {
      Expression::AggregateFunction(kind, arg) => {
        let arg = arg.as_ref().map(|arg| arg.as_ref());
        let arg_type = match arg {
          Some(arg) => Some(arg.data_type()?),
          None => None,
        };
        functions.push((*kind, arg, arg_type));
      },
      other => unreachable!("Aggregate: {:?} is not an aggregate function", other),
    }
  }

  let new_group = |values: Vec<ExprEvalResult>| Group {
    values,
    accumulators: functions
      .iter()
      .map(|(kind, _, arg_type)| Accumulator::new(*kind, arg_type.as_ref()))
      .collect(),
  };
  let group_cost = |group: &Group, key_bytes: usize| {
    size_of::<Group>()
      + group.values.iter().map(|v| size_of::<ExprEvalResult>() + value_heap_size(v)).sum::<usize>()
      + group.accumulators.len() * size_of::<Accumulator>()
      // The encoded key and its entry in the lookup table.
      + key_bytes + size_of::<Vec<u8>>() + size_of::<usize>()
  };

  let mut index: HashMap<Vec<u8>, usize> = HashMap::new();
  let mut states: Vec<Group> = Vec::new();

  for result in child {
    let row = result?;

    // Equal values have equal keys, NULLs are equal to each other.
    let mut key = Vec::new();
    let mut values = Vec::with_capacity(groups.len());
    for expr in groups {
      let value = expr_eval(expr, &row)?;
      encode_key_part(&mut key, key_value(&value), true, false);
      values.push(value);
    }

    let position = match index.get(&key) {
      Some(position) => *position,
      None => {
        let group = new_group(values);
        let cost = group_cost(&group, key.capacity());
        if !reservation.try_grow(cost) {
          // TODO: write the groups out and merge them, or aggregate partitions one at a time.
          spill_unimplemented("Aggregate", cost, pool);
        }
        states.push(group);
        index.insert(key, states.len() - 1);
        states.len() - 1
      },
    };

    for ((_, arg, _), accumulator) in functions.iter().zip(states[position].accumulators.iter_mut())
    {
      let value = match arg {
        Some(arg) => expr_eval(arg, &row)?,
        // COUNT(*) counts every row.
        None => ExprEvalResult::Bool(true),
      };
      let delta = accumulator.update(&value)?;
      if delta > 0 {
        if !reservation.try_grow(delta as usize) {
          spill_unimplemented("Aggregate", delta as usize, pool);
        }
      } else if delta < 0 {
        reservation.shrink((-delta) as usize);
      }
    }
  }

  if groups.is_empty() && states.is_empty() {
    states.push(new_group(Vec::new()));
  }

  let mut rows = Vec::with_capacity(states.len());
  for group in &states {
    let mut out = Row::new(groups.len() + aggregates.len());
    for (i, value) in group.values.iter().enumerate() {
      set_value(&mut out, i, value);
    }
    for (i, accumulator) in group.accumulators.iter().enumerate() {
      set_value(&mut out, groups.len() + i, &accumulator.finish());
    }
    rows.push(out);
  }

  // The groups are no longer needed, the output rows take their place.
  drop(states);
  drop(index);
  reservation.clear();
  let cost = rows.mem_size();
  if !reservation.try_grow(cost) {
    spill_unimplemented("Aggregate", cost, pool);
  }
  Ok(RowIter::from_reserved(rows, reservation))
}

// Executes a system view scan and returns rows built from catalog metadata.
fn scan_system_view(
  session: &Session,
  txn: &TransactionRef,
  view_name: &str,
) -> Res<RowIter> {
  let pool = session.memory_pool();
  match view_name {
    INFORMATION_SCHEMA_SCHEMATA => {
      let rows = catalog::list_schemas(txn)?
        .map(|schema| {
          let mut row = Row::new(1);
          row.set_str(0, schema.schema_name());
          row
        })
        .collect();
      RowIter::from_vec(pool, "SystemView", rows)
    },
    INFORMATION_SCHEMA_RELATIONS => {
      let mut rows = Vec::new();
      for schema in catalog::list_schemas(txn)? {
        let (_, relations) = catalog::list_relations(txn, schema.schema_name())?;
        for relation in relations {
          let mut row = Row::new(3);
          row.set_str(0, schema.schema_name());
          row.set_str(1, relation.relation_name());
          row.set_str(2, match relation.relation_type() {
            RelationType::TABLE => "TABLE",
            RelationType::SYSTEM_VIEW => "SYSTEM VIEW",
          });
          rows.push(row);
        }
      }
      RowIter::from_vec(pool, "SystemView", rows)
    },
    INFORMATION_SCHEMA_COLUMNS => {
      let mut rows = Vec::new();
      for schema in catalog::list_schemas(txn)? {
        let (_, relations) = catalog::list_relations(txn, schema.schema_name())?;
        for relation in relations {
          for idx in 0..relation.num_fields() {
            let field = relation.field_at(idx);
            let mut row = Row::new(6);
            row.set_str(0, schema.schema_name());
            row.set_str(1, relation.relation_name());
            row.set_str(2, field.name());
            row.set_str(3, &field.data_type().to_string());
            row.set_str(4, if field.nullable() { "YES" } else { "NO" });
            row.set_str(5, if field.internal() { "YES" } else { "NO" });
            rows.push(row);
          }
        }
      }
      RowIter::from_vec(pool, "SystemView", rows)
    },
    name => unreachable!("Unknown system view: {}", name),
  }
}


// Executes a physical plan inside the given transaction and returns the result
// to the caller via the session.
pub fn execute(session: &Session, txn: &TransactionRef, plan: &PhysicalPlan) -> Res<RowIter> {
  match plan {
    PhysicalPlan::CreateSchema(ref schema_name) => {
      catalog::create_schema(txn, schema_name.as_ref(), false)?;
      Ok(RowIter::empty())
    },
    PhysicalPlan::CreateTable(ref schema_name, ref table_name, ref fields) => {
      catalog::create_relation(
        txn,
        schema_name.as_ref(),
        table_name.as_ref(),
        catalog::RelationType::TABLE,
        // TODO: remove clone.
        fields.as_ref().clone(),
        false
      )?;
      Ok(RowIter::empty())
    },
    PhysicalPlan::DeleteFrom(ref child) => {
      let mut node = child.as_ref();
      let table_info = loop {
        match node {
          PhysicalPlan::SeqScan(_, ref table_info) => break table_info.clone(),
          PhysicalPlan::Filter(_, ref child) => node = child.as_ref(),
          other => unreachable!("DeleteFrom: unexpected plan node {:?}", other),
        }
      };
      let mut set = catalog::get_relation_data_for_write(txn, &table_info)?;
      let rowid_idx = table_info.field_pos(catalog::INTERNAL_ROWID_COLUMN_NAME)
        .expect("_rowid_ column not found in table schema");
      let mut child_iter = execute(session, txn, child)?;
      let mut rows_affected = 0i64;
      while let Some(result) = child_iter.next() {
        let row = result?;
        set.del(&u64_u8!(row.get_i64(rowid_idx) as u64));
        rows_affected += 1;
      }
      let mut row = Row::new(1);
      row.set_i64(0, rows_affected);
      RowIter::from_vec(session.memory_pool(), "DeleteFrom", vec![row])
    },
    PhysicalPlan::DropSchema(ref schema_info, cascade) => {
      // Fails if the schema is not empty and there is no CASCADE.
      catalog::drop_schema(txn, schema_info.schema_name(), *cascade, false)?;
      Ok(RowIter::empty())
    },
    PhysicalPlan::DropTable(ref schema_info, ref table_info) => {
      catalog::drop_relation(txn, schema_info.schema_name(), table_info.relation_name(), false)?;
      Ok(RowIter::empty())
    },
    PhysicalPlan::Explain(extended, ref unresolved, ref resolved, ref physical) => {
      let mut lines: Vec<String> = Vec::new();
      if *extended {
        lines.push("== Unresolved Plan ==".to_string());
        lines.extend(trees::tree_output::<LogicalPlan>(unresolved).lines().map(str::to_string));
        lines.push(String::new());
        lines.push("== Resolved Plan ==".to_string());
        lines.extend(trees::tree_output::<LogicalPlan>(resolved).lines().map(str::to_string));
        lines.push(String::new());
        lines.push("== Physical Plan ==".to_string());
      }
      lines.extend(trees::tree_output::<PhysicalPlan>(physical).lines().map(str::to_string));
      let rows = lines.into_iter().map(|line| {
        let mut row = Row::new(1);
        row.set_str(0, &line);
        row
      }).collect();
      RowIter::from_vec(session.memory_pool(), "Explain", rows)
    },
    PhysicalPlan::Filter(ref expression, ref child) => {
      let child_iter = execute(session, txn, child)?;
      Ok(RowIter::filter(expression.clone(), child_iter))
    },
    PhysicalPlan::InsertInto(_, ref table_info, ref col_positions, ref query) => {
      let mut child_iter = execute(session, txn, query)?;
      let mut set = catalog::get_relation_data_for_write(txn, table_info)?;
      let table_fields = table_info.relation_fields();
      let num_table_fields = table_fields.get().len();
      // Map each table column position to its source index, or None if omitted.
      let mut src_map = vec![None::<usize>; num_table_fields];
      for (i, &pos) in col_positions.iter().enumerate() {
        src_map[pos] = Some(i);
      }
      let mut rows_affected = 0i64;
      while let Some(result) = child_iter.next() {
        let src = result?;
        let mut dst = Row::new(num_table_fields);
        for (pos, field) in table_fields.get().iter().enumerate() {
          match src_map[pos] {
            Some(i) if !src.is_null(i) => match field.data_type() {
              Type::BOOL => dst.set_bool(pos, src.get_bool(i)),
              Type::INT => dst.set_i32(pos, src.get_i32(i)),
              Type::BIGINT => dst.set_i64(pos, src.get_i64(i)),
              Type::FLOAT => dst.set_f32(pos, src.get_f32(i)),
              Type::DOUBLE => dst.set_f64(pos, src.get_f64(i)),
              Type::TEXT => dst.set_str(pos, src.get_str(i)),
              Type::NULL => {},
              Type::STRUCT(_) => unreachable!("InsertInto: STRUCT fields are not supported"),
            },
            _ if !field.nullable() => return Err(Error::SQLExecutionError(
              format!("NULL value in column '{}' violates NOT NULL constraint", field.name())
            )),
            _ => {},
          }
        }
        let key = u64_u8!(next_object_id(txn));
        set.put(&key, &dst.to_vec());
        rows_affected += 1;
      }
      let mut row = Row::new(1);
      row.set_i64(0, rows_affected);
      RowIter::from_vec(session.memory_pool(), "InsertInto", vec![row])
    },
    PhysicalPlan::NestedLoopJoin(join_type, ref condition, ref left, ref right) => {
      let left_types = column_types(&left.schema()?);
      let right_types = column_types(&right.schema()?);
      let left_iter = execute(session, txn, left)?;
      let right_iter = execute(session, txn, right)?;
      join_rows(
        session.memory_pool(),
        *join_type,
        condition.as_deref(),
        &left_types,
        &right_types,
        left_iter,
        right_iter,
      )
    },
    PhysicalPlan::Limit(ref limit, ref child) => {
      let child_iter = execute(session, txn, child)?;
      Ok(RowIter::limit(*limit, child_iter))
    },
    PhysicalPlan::LocalRelation(ref expressions) => {
      let empty_row = Row::new(0);
      let mut rows = Vec::with_capacity(expressions.len());
      for row_exprs in expressions.as_ref() {
        let mut row = Row::new(row_exprs.len());
        for (i, expr) in row_exprs.iter().enumerate() {
          match expr_eval(expr, &empty_row)? {
            ExprEvalResult::Null => row.set_null(i, true),
            ExprEvalResult::Bool(v) => row.set_bool(i, v),
            ExprEvalResult::Int(v) => row.set_i32(i, v),
            ExprEvalResult::BigInt(v) => row.set_i64(i, v),
            ExprEvalResult::Float(v) => row.set_f32(i, v),
            ExprEvalResult::Double(v) => row.set_f64(i, v),
            ExprEvalResult::Text(v) => row.set_str(i, &v),
          }
        }
        rows.push(row);
      }
      RowIter::from_vec(session.memory_pool(), "LocalRelation", rows)
    },
    PhysicalPlan::Project(ref expressions, ref child) => {
      let child_iter = execute(session, txn, child)?;
      Ok(RowIter::project(expressions.clone(), child_iter))
    },
    PhysicalPlan::Sort(ref keys, ref child) => {
      let child_iter = execute(session, txn, child)?;
      sort_rows(session.memory_pool(), keys, child_iter)
    },
    PhysicalPlan::Aggregate(ref groups, ref aggregates, ref child) => {
      let child_iter = execute(session, txn, child)?;
      aggregate_rows(session.memory_pool(), groups, aggregates, child_iter)
    },
    PhysicalPlan::SeqScan(ref _schema_info, ref table_info) => {
      match table_info.relation_type() {
        RelationType::SYSTEM_VIEW => scan_system_view(session, txn, table_info.relation_name()),
        RelationType::TABLE => match catalog::get_relation_data(&txn, table_info) {
          Some(mut set) => {
            let iter = set.list(None, None);
            Ok(RowIter::ScanIter { table_info: table_info.clone(), iter })
          },
          None => Ok(RowIter::empty()),
        },
      }
    },
  }
}

#[cfg(test)]
mod tests {
  use std::rc::Rc;
  use super::{
    Accumulator, ExprEvalResult, RowIter, aggregate_rows, execute, expr_eval, join_rows,
    sort_rows,
  };
  use crate::common::error::Error;
  use crate::sql::mem::{MemSize, MemoryPool};
  use crate::sql::catalog::{
    self,
    RelationInfo,
    RelationType,
    SchemaInfo,
    INFORMATION_SCHEMA,
    INFORMATION_SCHEMA_RELATIONS,
    INFORMATION_SCHEMA_SCHEMATA,
  };
  use crate::sql::plan::{AggregateKind, Expression, PhysicalPlan, dsl::*};
  use crate::sql::row::Row;
  use crate::sql::session::Session;
  use crate::sql::types::{Field, Fields, Type};
  use crate::storage::db;

  // Convenience: evaluate a literal-only expression against an empty row.
  fn eval(expr: Expression) -> ExprEvalResult {
    expr_eval(&expr, &Row::new(0)).unwrap()
  }

  fn eval_err(expr: Expression) -> Error {
    expr_eval(&expr, &Row::new(0)).unwrap_err()
  }

  // Build a RelationInfo with the given fields for ColumnRef tests.
  fn make_table(fields: Vec<Field>) -> Rc<RelationInfo> {
    Rc::new(RelationInfo::new(0, 0, "t".to_string(), RelationType::TABLE, Fields::new(fields)))
  }

  fn col_ref(table: Rc<RelationInfo>, idx: usize) -> crate::sql::plan::Expression {
    let schema = Rc::new(SchemaInfo::new(0, "default".to_string()));
    Expression::ColumnRef(schema, table, Some(Rc::new("col".to_string())), idx)
  }

  //==========
  // Literals
  //==========

  #[test]
  fn test_literal_null() {
    assert_eq!(eval(null()), ExprEvalResult::Null);
  }

  #[test]
  fn test_literal_bool() {
    assert_eq!(eval(boolean(true)),  ExprEvalResult::Bool(true));
    assert_eq!(eval(boolean(false)), ExprEvalResult::Bool(false));
  }

  #[test]
  fn test_literal_int() {
    assert_eq!(eval(int(42)),  ExprEvalResult::Int(42));
    assert_eq!(eval(int(-1)), ExprEvalResult::Int(-1));
  }

  #[test]
  fn test_literal_bigint() {
    assert_eq!(eval(bigint(i64::MAX)), ExprEvalResult::BigInt(i64::MAX));
  }

  #[test]
  fn test_literal_float() {
    assert_eq!(eval(float(1.5)), ExprEvalResult::Float(1.5));
  }

  #[test]
  fn test_literal_double() {
    assert_eq!(eval(double(3.14)), ExprEvalResult::Double(3.14));
  }

  #[test]
  fn test_literal_string() {
    assert_eq!(eval(string("hello")), ExprEvalResult::Text("hello".to_string()));
  }

  //=======
  // Alias
  //=======

  #[test]
  fn test_alias_passthrough() {
    assert_eq!(eval(alias(int(7), "x")), ExprEvalResult::Int(7));
  }

  //===========
  // ColumnRef
  //===========

  #[test]
  fn test_column_ref_non_null() {
    let table = make_table(vec![
      Field::new("a".to_string(), Type::INT,    false),
      Field::new("b".to_string(), Type::TEXT,   false),
      Field::new("c".to_string(), Type::BIGINT, false),
      Field::new("d".to_string(), Type::BOOL,   false),
      Field::new("e".to_string(), Type::FLOAT,  false),
      Field::new("f".to_string(), Type::DOUBLE, false),
    ]);
    let mut row = Row::new(6);
    row.set_i32(0, 99);
    row.set_str(1, "hi");
    row.set_i64(2, 12345678901);
    row.set_bool(3, true);
    row.set_f32(4, 2.5);
    row.set_f64(5, 9.9);

    assert_eq!(expr_eval(&col_ref(table.clone(), 0), &row).unwrap(), ExprEvalResult::Int(99));
    assert_eq!(
      expr_eval(&col_ref(table.clone(), 1), &row).unwrap(),
      ExprEvalResult::Text("hi".to_string())
    );
    assert_eq!(
      expr_eval(&col_ref(table.clone(), 2), &row).unwrap(),
      ExprEvalResult::BigInt(12345678901)
    );
    assert_eq!(expr_eval(&col_ref(table.clone(), 3), &row).unwrap(), ExprEvalResult::Bool(true));
    assert_eq!(expr_eval(&col_ref(table.clone(), 4), &row).unwrap(), ExprEvalResult::Float(2.5));
    assert_eq!(expr_eval(&col_ref(table.clone(), 5), &row).unwrap(), ExprEvalResult::Double(9.9));
  }

  #[test]
  fn test_input_ref() {
    // An InputRef reads the position of the row it is evaluated against, using its own type,
    // independent of any base table.
    let mut row = Row::new(3);
    row.set_str(0, "hi");
    row.set_i64(1, 7);
    row.set_null(2, true);
    let text = |i| input_ref(i, "x", Type::TEXT, true);
    assert_eq!(
      expr_eval(&text(0), &row).unwrap(),
      ExprEvalResult::Text("hi".to_string())
    );
    assert_eq!(
      expr_eval(&input_ref(1, "y", Type::BIGINT, false), &row).unwrap(),
      ExprEvalResult::BigInt(7)
    );
    assert_eq!(expr_eval(&text(2), &row).unwrap(), ExprEvalResult::Null);
    // It composes with other expressions.
    assert_eq!(
      expr_eval(&add(input_ref(1, "y", Type::BIGINT, false), bigint(1)), &row).unwrap(),
      ExprEvalResult::BigInt(8)
    );
  }

  #[test]
  fn test_column_ref_null() {
    let table = make_table(vec![Field::new("a".to_string(), Type::INT, true)]);
    let mut row = Row::new(1);
    row.set_null(0, true);
    assert_eq!(expr_eval(&col_ref(table, 0), &row).unwrap(), ExprEvalResult::Null);
  }

  //============
  // Arithmetic
  //============

  #[test]
  fn test_add_int() {
    assert_eq!(eval(add(int(3), int(4))), ExprEvalResult::Int(7));
  }

  #[test]
  fn test_add_int_overflow() {
    let err = eval_err(add(int(i32::MAX), int(1)));
    assert!(matches!(err, Error::SQLExecutionError(_)));
  }

  #[test]
  fn test_add_null_propagation() {
    assert_eq!(eval(add(null(), int(1))), ExprEvalResult::Null);
    assert_eq!(eval(add(int(1), null())), ExprEvalResult::Null);
  }

  #[test]
  fn test_subtract_int() {
    assert_eq!(eval(subtract(int(10), int(3))), ExprEvalResult::Int(7));
  }

  #[test]
  fn test_subtract_int_overflow() {
    let err = eval_err(subtract(int(i32::MIN), int(1)));
    assert!(matches!(err, Error::SQLExecutionError(_)));
  }

  #[test]
  fn test_multiply_int() {
    assert_eq!(eval(multiply(int(6), int(7))), ExprEvalResult::Int(42));
  }

  #[test]
  fn test_multiply_int_overflow() {
    let err = eval_err(multiply(int(i32::MAX), int(2)));
    assert!(matches!(err, Error::SQLExecutionError(_)));
  }

  #[test]
  fn test_divide_int() {
    assert_eq!(eval(divide(int(7), int(2))), ExprEvalResult::Int(3));  // truncates
    assert_eq!(eval(divide(int(-7), int(2))), ExprEvalResult::Int(-3)); // toward zero
  }

  #[test]
  fn test_divide_int_by_zero() {
    let err = eval_err(divide(int(1), int(0)));
    assert!(matches!(err, Error::SQLExecutionError(_)));
  }

  #[test]
  fn test_divide_float_by_zero() {
    let err = eval_err(divide(float(1.0), float(0.0)));
    assert!(matches!(err, Error::SQLExecutionError(_)));
  }

  #[test]
  fn test_divide_double_by_zero() {
    let err = eval_err(divide(double(1.0), double(0.0)));
    assert!(matches!(err, Error::SQLExecutionError(_)));
  }

  #[test]
  fn test_unary_minus_int() {
    assert_eq!(eval(Expression::UnaryMinus(Rc::new(int(5)))), ExprEvalResult::Int(-5));
  }

  #[test]
  fn test_unary_minus_int_overflow() {
    let err = eval_err(Expression::UnaryMinus(Rc::new(int(i32::MIN))));
    assert!(matches!(err, Error::SQLExecutionError(_)));
  }

  //=============
  // Comparisons
  //=============

  #[test]
  fn test_equals_int() {
    assert_eq!(eval(equals(int(1), int(1))), ExprEvalResult::Bool(true));
    assert_eq!(eval(equals(int(1), int(2))), ExprEvalResult::Bool(false));
  }

  #[test]
  fn test_equals_null_propagation() {
    assert_eq!(eval(equals(null(), int(1))), ExprEvalResult::Null);
  }

  #[test]
  fn test_not_equals_int() {
    assert_eq!(eval(not_equals(int(1), int(2))), ExprEvalResult::Bool(true));
    assert_eq!(eval(not_equals(int(1), int(1))), ExprEvalResult::Bool(false));
  }

  #[test]
  fn test_less_than_int() {
    assert_eq!(eval(less_than(int(1), int(2))), ExprEvalResult::Bool(true));
    assert_eq!(eval(less_than(int(2), int(1))), ExprEvalResult::Bool(false));
    assert_eq!(eval(less_than(int(1), int(1))), ExprEvalResult::Bool(false));
  }

  #[test]
  fn test_less_than_equals_int() {
    assert_eq!(eval(less_than_equals(int(1), int(1))), ExprEvalResult::Bool(true));
    assert_eq!(eval(less_than_equals(int(2), int(1))), ExprEvalResult::Bool(false));
  }

  #[test]
  fn test_greater_than_int() {
    assert_eq!(eval(greater_than(int(2), int(1))), ExprEvalResult::Bool(true));
    assert_eq!(eval(greater_than(int(1), int(2))), ExprEvalResult::Bool(false));
  }

  #[test]
  fn test_greater_than_equals_int() {
    assert_eq!(eval(greater_than_equals(int(1), int(1))), ExprEvalResult::Bool(true));
    assert_eq!(eval(greater_than_equals(int(1), int(2))), ExprEvalResult::Bool(false));
  }

  // NaN semantics (PostgreSQL: NaN = NaN, NaN > all non-NaN)
  #[test]
  fn test_nan_equals_nan() {
    let nan = float(f32::NAN);
    assert_eq!(eval(equals(nan.clone(), nan.clone())), ExprEvalResult::Bool(true));
    assert_eq!(eval(not_equals(nan.clone(), nan.clone())), ExprEvalResult::Bool(false));
  }

  #[test]
  fn test_nan_greater_than_non_nan() {
    let nan = float(f32::NAN);
    assert_eq!(eval(greater_than(nan.clone(), float(1e30))), ExprEvalResult::Bool(true));
    assert_eq!(eval(less_than(float(1e30), nan.clone())), ExprEvalResult::Bool(true));
    assert_eq!(eval(greater_than(nan.clone(), nan.clone())), ExprEvalResult::Bool(false));
    assert_eq!(eval(greater_than_equals(nan.clone(), nan.clone())), ExprEvalResult::Bool(true));
  }

  //=========
  // Logical
  //=========

  #[test]
  fn test_and() {
    assert_eq!(eval(and(boolean(true),  boolean(true))),  ExprEvalResult::Bool(true));
    assert_eq!(eval(and(boolean(true),  boolean(false))), ExprEvalResult::Bool(false));
    assert_eq!(eval(and(boolean(false), boolean(true))),  ExprEvalResult::Bool(false));
    // FALSE AND NULL = FALSE (short-circuit)
    assert_eq!(eval(and(boolean(false), null())), ExprEvalResult::Bool(false));
    assert_eq!(eval(and(null(), boolean(false))), ExprEvalResult::Bool(false));
    // TRUE AND NULL = NULL
    assert_eq!(eval(and(boolean(true), null())), ExprEvalResult::Null);
  }

  #[test]
  fn test_or() {
    assert_eq!(eval(or(boolean(false), boolean(false))), ExprEvalResult::Bool(false));
    assert_eq!(eval(or(boolean(true),  boolean(false))), ExprEvalResult::Bool(true));
    // TRUE OR NULL = TRUE (short-circuit)
    assert_eq!(eval(or(boolean(true), null())), ExprEvalResult::Bool(true));
    assert_eq!(eval(or(null(), boolean(true))), ExprEvalResult::Bool(true));
    // FALSE OR NULL = NULL
    assert_eq!(eval(or(boolean(false), null())), ExprEvalResult::Null);
  }

  #[test]
  fn test_and_or_short_circuit() {
    let fails = || equals(divide(int(1), int(0)), int(1));

    assert_eq!(eval(and(boolean(false), fails())), ExprEvalResult::Bool(false));
    assert_eq!(eval(or(boolean(true), fails())), ExprEvalResult::Bool(true));

    // The right operand is needed, or the operand on the left fails.
    for expr in [
      and(boolean(true), fails()),
      and(null(), fails()),
      and(fails(), boolean(false)),
      or(boolean(false), fails()),
      or(null(), fails()),
      or(fails(), boolean(true)),
    ] {
      assert_eq!(eval_err(expr), Error::SQLExecutionError("Division by zero".to_string()));
    }
  }

  #[test]
  fn test_not() {
    assert_eq!(eval(not(boolean(true))),  ExprEvalResult::Bool(false));
    assert_eq!(eval(not(boolean(false))), ExprEvalResult::Bool(true));
    assert_eq!(eval(not(null())), ExprEvalResult::Null);
  }

  //=======================
  // IS NULL / IS NOT NULL
  //=======================

  #[test]
  fn test_is_null() {
    assert_eq!(eval(is_null(null())),    ExprEvalResult::Bool(true));
    assert_eq!(eval(is_null(int(1))),    ExprEvalResult::Bool(false));
    assert_eq!(eval(is_null(boolean(false))), ExprEvalResult::Bool(false));
  }

  #[test]
  fn test_is_not_null() {
    assert_eq!(eval(is_not_null(null())),  ExprEvalResult::Bool(false));
    assert_eq!(eval(is_not_null(int(1))),  ExprEvalResult::Bool(true));
  }

  //======================
  // String concatenation
  //======================

  #[test]
  fn test_concat() {
    assert_eq!(
      eval(concat(string("foo"), string("bar"))),
      ExprEvalResult::Text("foobar".to_string())
    );
  }

  #[test]
  fn test_concat_null_propagation() {
    assert_eq!(eval(concat(null(), string("x"))), ExprEvalResult::Null);
  }

  //======
  // Cast
  //======

  #[test]
  fn test_cast_int_to_bigint() {
    assert_eq!(eval(cast(int(42), Type::BIGINT)), ExprEvalResult::BigInt(42));
  }

  #[test]
  fn test_cast_bigint_to_int_ok() {
    assert_eq!(eval(cast(bigint(100), Type::INT)), ExprEvalResult::Int(100));
  }

  #[test]
  fn test_cast_bigint_to_int_overflow() {
    let err = eval_err(cast(bigint(i64::MAX), Type::INT));
    assert!(matches!(err, Error::SQLExecutionError(_)));
  }

  #[test]
  fn test_cast_int_to_text() {
    assert_eq!(eval(cast(int(7), Type::TEXT)), ExprEvalResult::Text("7".to_string()));
  }

  #[test]
  fn test_cast_bool_to_text() {
    assert_eq!(eval(cast(boolean(true), Type::TEXT)),  ExprEvalResult::Text("true".to_string()));
    assert_eq!(eval(cast(boolean(false), Type::TEXT)), ExprEvalResult::Text("false".to_string()));
  }

  #[test]
  fn test_cast_text_to_int_ok() {
    assert_eq!(eval(cast(string("42"), Type::INT)), ExprEvalResult::Int(42));
  }

  #[test]
  fn test_cast_text_to_int_invalid() {
    let err = eval_err(cast(string("abc"), Type::INT));
    assert!(matches!(err, Error::SQLExecutionError(_)));
  }

  #[test]
  fn test_cast_text_to_bool_ok() {
    assert_eq!(eval(cast(string("true"),  Type::BOOL)), ExprEvalResult::Bool(true));
    assert_eq!(eval(cast(string("false"), Type::BOOL)), ExprEvalResult::Bool(false));
    // case-insensitive
    assert_eq!(eval(cast(string("TRUE"),  Type::BOOL)), ExprEvalResult::Bool(true));
    assert_eq!(eval(cast(string("FaLsE"),  Type::BOOL)), ExprEvalResult::Bool(false));
  }

  #[test]
  fn test_cast_text_to_bool_invalid() {
    let err = eval_err(cast(string("yes"), Type::BOOL));
    assert!(matches!(err, Error::SQLExecutionError(_)));
  }

  #[test]
  fn test_cast_float_to_int_out_of_range() {
    let err = eval_err(cast(float(f32::INFINITY), Type::INT));
    assert!(matches!(err, Error::SQLExecutionError(_)));
  }

  #[test]
  fn test_cast_to_int_truncates_before_range_check() {
    for (value, expected) in [
      (2147483647.5, i32::MAX),
      (-2147483648.5, i32::MIN),
      (1.9, 1),
      (-1.9, -1),
      (-0.5, 0),
    ] {
      assert_eq!(eval(cast(double(value), Type::INT)), ExprEvalResult::Int(expected));
    }
    assert_eq!(eval(cast(float(-1.9), Type::INT)), ExprEvalResult::Int(-1));
    assert_eq!(eval(cast(float(-2147483648.0), Type::INT)), ExprEvalResult::Int(i32::MIN));

    for value in [2147483648.0, -2147483649.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
      let err = eval_err(cast(double(value), Type::INT));
      assert_eq!(err, Error::SQLExecutionError(format!("Cast {} as INT out of range", value)));
    }
    // The closest FLOAT to i32::MAX is 2^31.
    assert!(matches!(
      eval_err(cast(float(2147483647.0), Type::INT)),
      Error::SQLExecutionError(_)
    ));
  }

  #[test]
  fn test_cast_to_bigint_range() {
    // The largest DOUBLE below 2^63.
    let max = 9223372036854774784;
    assert_eq!(eval(cast(double(max as f64), Type::BIGINT)), ExprEvalResult::BigInt(max));
    assert_eq!(eval(cast(double(-1.9), Type::BIGINT)), ExprEvalResult::BigInt(-1));
    assert_eq!(eval(cast(float(-1.9), Type::BIGINT)), ExprEvalResult::BigInt(-1));
    let min = i64::MIN as f64;
    assert_eq!(eval(cast(double(min), Type::BIGINT)), ExprEvalResult::BigInt(i64::MIN));

    for value in [-min, min * 1.5, f64::NAN, f64::INFINITY] {
      let err = eval_err(cast(double(value), Type::BIGINT));
      assert_eq!(err, Error::SQLExecutionError(format!("Cast {} as BIGINT out of range", value)));
    }
  }

  #[test]
  fn test_float_arithmetic_overflow() {
    let (fmax, dmax) = (|| float(f32::MAX), || double(f64::MAX));
    for (expr, expected) in [
      (add(fmax(), fmax()), "Float (3.4028235e38 + 3.4028235e38) out of range"),
      (subtract(float(f32::MIN), fmax()), "Float (-3.4028235e38 - 3.4028235e38) out of range"),
      (multiply(fmax(), float(2.0)), "Float (3.4028235e38 * 2e0) out of range"),
      (divide(fmax(), float(0.5)), "Float (3.4028235e38 / 5e-1) out of range"),
      (add(double(1e308), double(1e308)), "Double (1e308 + 1e308) out of range"),
      (subtract(double(-1e308), double(1e308)), "Double (-1e308 - 1e308) out of range"),
      (multiply(dmax(), double(-2.0)), "Double (1.7976931348623157e308 * -2e0) out of range"),
      (divide(double(1e308), double(0.1)), "Double (1e308 / 1e-1) out of range"),
    ] {
      assert_eq!(eval_err(expr), Error::SQLExecutionError(expected.to_string()));
    }

    // The largest values are not an overflow, and an infinite operand is not either.
    assert_eq!(eval(add(dmax(), double(0.0))), ExprEvalResult::Double(f64::MAX));
    let inf = || double(f64::INFINITY);
    assert_eq!(eval(add(inf(), double(1.0))), ExprEvalResult::Double(f64::INFINITY));
    assert_eq!(eval(multiply(inf(), double(-2.0))), ExprEvalResult::Double(f64::NEG_INFINITY));
    assert_eq!(eval(divide(double(1.0), inf())), ExprEvalResult::Double(0.0));
    assert!(matches!(eval(subtract(inf(), inf())), ExprEvalResult::Double(v) if v.is_nan()));
  }

  #[test]
  fn test_cast_float_overflow() {
    for (expr, expected) in [
      (cast(double(1e300), Type::FLOAT), "Cast 1e300 as FLOAT out of range"),
      (cast(double(-1e39), Type::FLOAT), "Cast -1e39 as FLOAT out of range"),
      (cast(string("1e39"), Type::FLOAT), "Cast \"1e39\" as FLOAT out of range"),
      (cast(string("1e999"), Type::DOUBLE), "Cast \"1e999\" as DOUBLE out of range"),
      (cast(string("-1e999"), Type::DOUBLE), "Cast \"-1e999\" as DOUBLE out of range"),
      (cast(string("1e"), Type::DOUBLE), "Cast \"1e\" as DOUBLE invalid"),
    ] {
      assert_eq!(eval_err(expr), Error::SQLExecutionError(expected.to_string()));
    }

    // Explicit infinity is a value.
    for text in ["inf", "Infinity", "+inf"] {
      assert_eq!(eval(cast(string(text), Type::DOUBLE)), ExprEvalResult::Double(f64::INFINITY));
      assert_eq!(eval(cast(string(text), Type::FLOAT)), ExprEvalResult::Float(f32::INFINITY));
    }
    assert_eq!(
      eval(cast(double(f64::NEG_INFINITY), Type::FLOAT)),
      ExprEvalResult::Float(f32::NEG_INFINITY)
    );
    assert_eq!(eval(cast(double(f32::MAX as f64), Type::FLOAT)), ExprEvalResult::Float(f32::MAX));
  }

  #[test]
  fn test_cast_null_passthrough() {
    assert_eq!(eval(cast(null(), Type::INT)),  ExprEvalResult::Null);
    assert_eq!(eval(cast(null(), Type::TEXT)), ExprEvalResult::Null);
  }

  //=========
  // RowIter
  //=========

  // Creates a buffered iterator backed by an effectively unlimited pool.
  fn vec_iter(rows: Vec<Row>) -> RowIter {
    RowIter::from_vec(&MemoryPool::new(usize::MAX), "test", rows).unwrap()
  }

  fn int_row(value: i32) -> Row {
    let mut row = Row::new(1);
    row.set_i32(0, value);
    row
  }

  fn row_val(result: Option<Result<Row, Error>>) -> i32 {
    result.unwrap().unwrap().get_i32(0)
  }

  // An iterator that yields one error (division by zero on the first row).
  fn error_iter() -> RowIter {
    RowIter::filter(
      Rc::new(divide(int(1), int(0))),
      vec_iter(vec![int_row(1)]),
    )
  }

  #[test]
  fn test_row_iter_empty() {
    let mut iter = RowIter::empty();
    assert!(iter.next().is_none());
    assert!(iter.next().is_none()); // stays None (fused)
  }

  #[test]
  fn test_row_iter_from_vec_empty() {
    let mut iter = vec_iter(vec![]);
    assert!(iter.next().is_none());
  }

  #[test]
  fn test_row_iter_from_vec_preserves_order() {
    let mut iter = vec_iter(vec![int_row(1), int_row(2), int_row(3)]);
    assert_eq!(row_val(iter.next()), 1);
    assert_eq!(row_val(iter.next()), 2);
    assert_eq!(row_val(iter.next()), 3);
    assert!(iter.next().is_none());
  }

  #[test]
  fn test_row_iter_filter_all_pass() {
    let mut iter = RowIter::filter(
      Rc::new(boolean(true)),
      vec_iter(vec![int_row(1), int_row(2)]),
    );
    assert_eq!(row_val(iter.next()), 1);
    assert_eq!(row_val(iter.next()), 2);
    assert!(iter.next().is_none());
  }

  #[test]
  fn test_row_iter_filter_none_pass() {
    let mut iter = RowIter::filter(
      Rc::new(boolean(false)),
      vec_iter(vec![int_row(1), int_row(2)]),
    );
    assert!(iter.next().is_none());
  }

  #[test]
  fn test_row_iter_filter_partial() {
    let table = make_table(vec![Field::new("a".to_string(), Type::INT, false)]);
    let expr = equals(col_ref(table, 0), int(2));
    let mut iter = RowIter::filter(
      Rc::new(expr),
      vec_iter(vec![int_row(1), int_row(2), int_row(3)]),
    );
    assert_eq!(row_val(iter.next()), 2);
    assert!(iter.next().is_none());
  }

  #[test]
  fn test_row_iter_filter_excludes_null_predicate() {
    // `a = 2` is NULL for the NULL row: it is dropped like a false one instead of failing.
    let table = make_table(vec![Field::new("a".to_string(), Type::INT, true)]);
    let expr = equals(col_ref(table, 0), int(2));
    let null_row = Row::new(1); // all fields start as NULL
    let mut iter = RowIter::filter(
      Rc::new(expr),
      vec_iter(vec![int_row(1), null_row, int_row(2)]),
    );
    assert_eq!(row_val(iter.next()), 2);
    assert!(iter.next().is_none());
  }

  #[test]
  fn test_row_iter_filter_stops_after_error() {
    let mut iter = RowIter::filter(
      Rc::new(divide(int(1), int(0))),
      vec_iter(vec![int_row(1), int_row(2)]),
    );
    assert!(matches!(iter.next(), Some(Err(Error::SQLExecutionError(_)))));
    assert!(iter.next().is_none());
  }

  #[test]
  fn test_row_iter_filter_propagates_parent_error() {
    let mut iter = RowIter::filter(Rc::new(boolean(true)), error_iter());
    assert!(matches!(iter.next(), Some(Err(Error::SQLExecutionError(_)))));
    assert!(iter.next().is_none());
  }

  #[test]
  fn test_row_iter_limit_basic() {
    let mut iter = RowIter::limit(2, vec_iter(vec![int_row(1), int_row(2), int_row(3)]));
    assert_eq!(row_val(iter.next()), 1);
    assert_eq!(row_val(iter.next()), 2);
    assert!(iter.next().is_none());
  }

  #[test]
  fn test_row_iter_limit_zero() {
    let mut iter = RowIter::limit(0, vec_iter(vec![int_row(1)]));
    assert!(iter.next().is_none());
  }

  #[test]
  fn test_row_iter_limit_exceeds_rows() {
    let mut iter = RowIter::limit(10, vec_iter(vec![int_row(1), int_row(2)]));
    assert_eq!(row_val(iter.next()), 1);
    assert_eq!(row_val(iter.next()), 2);
    assert!(iter.next().is_none());
  }

  #[test]
  fn test_row_iter_limit_stops_after_error() {
    let mut iter = RowIter::limit(5, error_iter());
    assert!(matches!(iter.next(), Some(Err(Error::SQLExecutionError(_)))));
    assert!(iter.next().is_none());
  }

  //=========
  // execute
  //=========

  fn init_db() -> db::DB {
    let mut dbc = db::open(None).try_build().unwrap();
    dbc.with_txn(true, |txn| {
      catalog::init_catalog(&txn).unwrap();
      catalog::create_schema(&txn, "default", false).unwrap();
    });
    dbc
  }

  fn setup_table(dbc: &mut db::DB, table: &str, cols: &[(&str, Type)]) {
    let fields = Fields::new(
      cols.iter().map(|(name, tpe)| Field::new(name.to_string(), tpe.clone(), true)).collect()
    );
    dbc.with_txn(true, |txn| {
      catalog::create_relation(&txn, "default", table, RelationType::TABLE, fields.clone(), false)
        .unwrap();
    });
  }

  fn collect_rows(iter: RowIter) -> Vec<Row> {
    iter.map(|r| r.unwrap()).collect()
  }

  #[test]
  fn test_exec_create_schema() {
    let mut dbc = init_db();
    dbc.with_txn(true, |txn| {
      let plan = PhysicalPlan::CreateSchema(Rc::new("s".to_string()));
      let rows = collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap());
      assert!(rows.is_empty());
      assert!(catalog::get_schema(&txn, "s").is_ok());
    });
  }

  #[test]
  fn test_exec_create_table() {
    let mut dbc = init_db();
    dbc.with_txn(true, |txn| {
      let fields = Rc::new(Fields::new(vec![Field::new("a".to_string(), Type::INT, true)]));
      let plan = PhysicalPlan::CreateTable(
        Rc::new("default".to_string()), Rc::new("t".to_string()), fields
      );
      let rows = collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap());
      assert!(rows.is_empty());
      assert!(catalog::get_relation(&txn, "default", "t").is_ok());
    });
  }

  #[test]
  fn test_exec_drop_schema() {
    let mut dbc = init_db();
    dbc.with_txn(true, |txn| {
      catalog::create_schema(&txn, "todelete", false).unwrap();
    });
    dbc.with_txn(true, |txn| {
      let schema_info = Rc::new(catalog::get_schema(&txn, "todelete").unwrap());
      let plan = PhysicalPlan::DropSchema(schema_info, false);
      let rows = collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap());
      assert!(rows.is_empty());
      assert!(catalog::get_schema(&txn, "todelete").is_err());
    });
  }

  #[test]
  fn test_exec_drop_table() {
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    dbc.with_txn(true, |txn| {
      let (schema_info, table_info) = catalog::get_relation(&txn, "default", "t").unwrap();
      let plan = PhysicalPlan::DropTable(Rc::new(schema_info), Rc::new(table_info));
      let rows = collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap());
      assert!(rows.is_empty());
      assert!(catalog::get_relation(&txn, "default", "t").is_err());
    });
  }

  #[test]
  fn test_exec_local_relation() {
    let mut dbc = init_db();
    let rows = dbc.with_txn(false, |txn| {
      let plan = PhysicalPlan::LocalRelation(Rc::new(vec![
        vec![int(1), string("hello")],
        vec![int(2), string("world")],
      ]));
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0].get_i32(0), 1);
    assert_eq!(rows[0].get_str(1), "hello");
    assert_eq!(rows[1].get_i32(0), 2);
    assert_eq!(rows[1].get_str(1), "world");
  }

  #[test]
  fn test_row_iter_from_vec_charges_and_releases_memory() {
    let pool = MemoryPool::new(usize::MAX);
    let rows = vec![int_row(1), int_row(2), int_row(3)];
    let total = rows.mem_size();
    let mut iter = RowIter::from_vec(&pool, "test", rows).unwrap();
    assert_eq!(pool.used(), total);
    // Consuming rows returns their memory to the pool.
    let first = row_val(iter.next());
    assert_eq!(first, 1);
    assert!(pool.used() < total);
    // Dropping the iterator returns the remainder.
    drop(iter);
    assert_eq!(pool.used(), 0);
  }

  //======
  // Sort
  //======

  // A row of (key, tag): the tag identifies the row so that stability can be checked.
  fn tagged_row(key: Option<i32>, tag: i32) -> Row {
    let mut row = Row::new(2);
    match key {
      Some(v) => row.set_i32(0, v),
      None => row.set_null(0, true),
    }
    row.set_i32(1, tag);
    row
  }

  fn key_ref() -> Expression {
    input_ref(0, "k", Type::INT, true)
  }

  // Sorts the rows and returns (key, tag) pairs.
  fn sorted(keys: Vec<crate::sql::plan::SortKey>, rows: Vec<Row>) -> Vec<(Option<i32>, i32)> {
    let pool = MemoryPool::new(usize::MAX);
    let iter = sort_rows(&pool, &keys, vec_iter(rows)).unwrap();
    collect_rows(iter)
      .iter()
      .map(|r| (if r.is_null(0) { None } else { Some(r.get_i32(0)) }, r.get_i32(1)))
      .collect()
  }

  fn input() -> Vec<Row> {
    vec![
      tagged_row(Some(3), 0),
      tagged_row(None, 1),
      tagged_row(Some(1), 2),
      tagged_row(Some(3), 3),
      tagged_row(Some(2), 4),
      tagged_row(None, 5),
      tagged_row(Some(1), 6),
    ]
  }

  #[test]
  fn test_sort_ascending_nulls_last_and_stable() {
    assert_eq!(
      sorted(vec![sort_key(key_ref(), true, false)], input()),
      vec![
        (Some(1), 2), (Some(1), 6), (Some(2), 4), (Some(3), 0), (Some(3), 3),
        (None, 1), (None, 5),
      ]
    );
  }

  #[test]
  fn test_sort_descending_nulls_first_and_stable() {
    assert_eq!(
      sorted(vec![sort_key(key_ref(), false, true)], input()),
      vec![
        (None, 1), (None, 5), (Some(3), 0), (Some(3), 3), (Some(2), 4),
        (Some(1), 2), (Some(1), 6),
      ]
    );
  }

  #[test]
  fn test_sort_null_placement_is_independent_of_direction() {
    let first = sorted(vec![sort_key(key_ref(), true, true)], input());
    assert_eq!(&first[..2], &[(None, 1), (None, 5)]);
    assert_eq!(first[2], (Some(1), 2));
    let last = sorted(vec![sort_key(key_ref(), false, false)], input());
    assert_eq!(&last[5..], &[(None, 1), (None, 5)]);
    assert_eq!(last[0], (Some(3), 0));
  }

  #[test]
  fn test_sort_multiple_keys() {
    let tag = input_ref(1, "t", Type::INT, false);
    // Key ascending, then tag descending.
    assert_eq!(
      sorted(
        vec![sort_key(key_ref(), true, false), sort_key(tag, false, false)],
        input()
      ),
      vec![
        (Some(1), 6), (Some(1), 2), (Some(2), 4), (Some(3), 3), (Some(3), 0),
        (None, 5), (None, 1),
      ]
    );
  }

  #[test]
  fn test_sort_expression_key() {
    // ORDER BY -k: same as k descending, with NULLs still last.
    let neg = _minus(key_ref());
    assert_eq!(
      sorted(vec![sort_key(neg, true, false)], input()),
      sorted(vec![sort_key(key_ref(), false, false)], input())
    );
  }

  #[test]
  fn test_sort_empty_and_single_row() {
    assert_eq!(sorted(vec![sort_key(key_ref(), true, false)], vec![]), vec![]);
    assert_eq!(
      sorted(vec![sort_key(key_ref(), true, false)], vec![tagged_row(Some(5), 0)]),
      vec![(Some(5), 0)]
    );
  }

  #[test]
  fn test_sort_error_in_key_expression() {
    let pool = MemoryPool::new(usize::MAX);
    let keys = vec![sort_key(divide(int(1), int(0)), true, false)];
    let err = sort_rows(&pool, &keys, vec_iter(input())).err().unwrap();
    assert_eq!(err, Error::SQLExecutionError("Division by zero".to_string()));
    // A failed sort leaves nothing charged.
    assert_eq!(pool.used(), 0);
  }

  #[test]
  fn test_sort_propagates_child_error() {
    let pool = MemoryPool::new(usize::MAX);
    let keys = vec![sort_key(key_ref(), true, false)];
    assert!(sort_rows(&pool, &keys, error_iter()).is_err());
    assert_eq!(pool.used(), 0);
  }

  #[test]
  fn test_sort_memory_is_charged_and_released() {
    let pool = MemoryPool::new(usize::MAX);
    let keys = vec![sort_key(key_ref(), true, false)];
    let rows = input();
    let rows_size = rows.mem_size();
    let mut iter = sort_rows(&pool, &keys, vec_iter(rows)).unwrap();
    // The sorted rows stay charged; the sort keys have already been released.
    let held = pool.used();
    assert!(held > 0);
    assert!(held <= rows_size);
    iter.next().unwrap().unwrap();
    assert!(pool.used() < held);
    drop(iter);
    assert_eq!(pool.used(), 0);
    assert!(pool.peak() > held, "the keys were charged while sorting");
  }

  #[test]
  #[should_panic(expected = "Spill to disk is not implemented: Sort needed")]
  fn test_sort_exceeding_the_pool_aborts() {
    let rows = input();
    // Enough for one row but not for all of them.
    let pool = MemoryPool::new(rows[0].mem_size() * 2);
    let keys = vec![sort_key(key_ref(), true, false)];
    let _ = sort_rows(&pool, &keys, vec_iter(rows));
  }

  #[test]
  fn test_exec_sort_plan() {
    let mut dbc = init_db();
    let rows = dbc.with_txn(false, |txn| {
      let plan = PhysicalPlan::Sort(
        Rc::new(vec![sort_key(input_ref(0, "x", Type::INT, false), false, true)]),
        Rc::new(PhysicalPlan::LocalRelation(Rc::new(vec![
          vec![int(2)], vec![int(3)], vec![int(1)],
        ]))),
      );
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    let values: Vec<i32> = rows.iter().map(|r| r.get_i32(0)).collect();
    assert_eq!(values, vec![3, 2, 1]);
  }

  #[test]
  fn test_row_iter_from_vec_exceeds_pool() {
    let pool = MemoryPool::new(1);
    let err = RowIter::from_vec(&pool, "test", vec![int_row(1)]).err().unwrap();
    assert!(err.to_string().contains("Memory limit exceeded in test"), "{}", err);
    assert_eq!(pool.used(), 0);
  }

  #[test]
  fn test_exec_local_relation_memory_limit() {
    let mut dbc = init_db();
    dbc.with_txn(false, |txn| {
      let session = Session::builder().with_memory_pool(MemoryPool::new(1)).build();
      let plan = PhysicalPlan::LocalRelation(Rc::new(vec![vec![int(1)]]));
      let err = execute(&session, &txn, &plan).err().unwrap();
      assert!(err.to_string().contains("Memory limit exceeded in LocalRelation"), "{}", err);
    });
  }

  #[test]
  fn test_exec_local_relation_releases_memory() {
    let mut dbc = init_db();
    dbc.with_txn(false, |txn| {
      let session = Session::builder().build();
      let plan = PhysicalPlan::LocalRelation(Rc::new(vec![vec![int(1)], vec![int(2)]]));
      let iter = execute(&session, &txn, &plan).unwrap();
      assert!(session.memory_pool().used() > 0);
      assert_eq!(collect_rows(iter).len(), 2);
      assert_eq!(session.memory_pool().used(), 0);
    });
  }

  #[test]
  fn test_exec_local_relation_empty() {
    let mut dbc = init_db();
    let rows = dbc.with_txn(false, |txn| {
      collect_rows(
        execute(
          &Session::builder().build(),
          &txn,
          &PhysicalPlan::LocalRelation(Rc::new(vec![]))
        ).unwrap()
      )
    });
    assert!(rows.is_empty());
  }

  #[test]
  fn test_exec_filter_passes_all() {
    let mut dbc = init_db();
    let rows = dbc.with_txn(false, |txn| {
      let source = PhysicalPlan::LocalRelation(Rc::new(vec![vec![int(1)], vec![int(2)]]));
      let plan = PhysicalPlan::Filter(Rc::new(boolean(true)), Rc::new(source));
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    assert_eq!(rows.len(), 2);
  }

  #[test]
  fn test_exec_filter_blocks_all() {
    let mut dbc = init_db();
    let rows = dbc.with_txn(false, |txn| {
      let source = PhysicalPlan::LocalRelation(Rc::new(vec![vec![int(1)], vec![int(2)]]));
      let plan = PhysicalPlan::Filter(Rc::new(boolean(false)), Rc::new(source));
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    assert!(rows.is_empty());
  }

  #[test]
  fn test_exec_filter_by_column_value() {
    let mut dbc = init_db();
    let table = make_table(vec![Field::new("a".to_string(), Type::INT, false)]);
    let rows = dbc.with_txn(false, |txn| {
      let source = PhysicalPlan::LocalRelation(Rc::new(vec![
        vec![int(1)], vec![int(2)], vec![int(3)],
      ]));
      let plan = PhysicalPlan::Filter(
        Rc::new(equals(col_ref(table.clone(), 0), int(2))),
        Rc::new(source),
      );
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].get_i32(0), 2);
  }

  #[test]
  fn test_exec_limit() {
    let mut dbc = init_db();
    let rows = dbc.with_txn(false, |txn| {
      let source = PhysicalPlan::LocalRelation(Rc::new(vec![
        vec![int(1)], vec![int(2)], vec![int(3)],
      ]));
      let plan = PhysicalPlan::Limit(2, Rc::new(source));
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    assert_eq!(rows.len(), 2);
  }

  #[test]
  fn test_exec_limit_zero() {
    let mut dbc = init_db();
    let rows = dbc.with_txn(false, |txn| {
      let source = PhysicalPlan::LocalRelation(Rc::new(vec![vec![int(1)]]));
      let plan = PhysicalPlan::Limit(0, Rc::new(source));
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    assert!(rows.is_empty());
  }

  #[test]
  fn test_exec_project() {
    let mut dbc = init_db();
    let table = make_table(vec![
      Field::new("a".to_string(), Type::INT, false),
      Field::new("b".to_string(), Type::INT, false),
    ]);
    let rows = dbc.with_txn(false, |txn| {
      // Source rows have 2 columns; project swaps their order.
      let source = PhysicalPlan::LocalRelation(Rc::new(vec![vec![int(1), int(2)]]));
      let plan = PhysicalPlan::Project(
        Rc::new(vec![col_ref(table.clone(), 1), col_ref(table.clone(), 0)]),
        Rc::new(source),
      );
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].get_i32(0), 2); // col 1 is now at position 0
    assert_eq!(rows[0].get_i32(1), 1); // col 0 is now at position 1
  }

  #[test]
  fn test_exec_seq_scan_empty_table() {
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    let rows = dbc.with_txn(false, |txn| {
      let (schema_info, table_info) = catalog::get_relation(&txn, "default", "t").unwrap();
      let plan = PhysicalPlan::SeqScan(Rc::new(schema_info), Rc::new(table_info));
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    assert!(rows.is_empty());
  }

  #[test]
  fn test_exec_insert_into_and_seq_scan() {
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT), ("b", Type::TEXT)]);

    dbc.with_txn(true, |txn| {
      let (schema_info, table_info) = catalog::get_relation(&txn, "default", "t").unwrap();
      let plan = PhysicalPlan::InsertInto(
        Rc::new(schema_info),
        Rc::new(table_info),
        Rc::new(vec![0, 1]),
        Rc::new(PhysicalPlan::LocalRelation(Rc::new(vec![
          vec![int(1), string("hello")],
          vec![int(2), string("world")],
        ]))),
      );
      let rows = collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap());
      assert_eq!(rows.len(), 1);
      assert_eq!(rows[0].get_i64(0), 2); // 2 rows inserted
    });

    let mut rows = dbc.with_txn(false, |txn| {
      let (schema_info, table_info) = catalog::get_relation(&txn, "default", "t").unwrap();
      let plan = PhysicalPlan::SeqScan(Rc::new(schema_info), Rc::new(table_info));
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    assert_eq!(rows.len(), 2);
    rows.sort_by_key(|r| r.get_i32(0));
    assert_eq!(rows[0].get_i32(0), 1);
    assert_eq!(rows[0].get_str(1), "hello");
    assert_eq!(rows[1].get_i32(0), 2);
    assert_eq!(rows[1].get_str(1), "world");
  }

  #[test]
  fn test_exec_insert_into_with_explicit_col_positions() {
    // Insert into (b, a) order — positions [1, 0] map query col 0 -> table col 1,
    // query col 1 -> table col 0.
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT), ("b", Type::TEXT)]);

    dbc.with_txn(true, |txn| {
      let (schema_info, table_info) = catalog::get_relation(&txn, "default", "t").unwrap();
      let plan = PhysicalPlan::InsertInto(
        Rc::new(schema_info),
        Rc::new(table_info),
        Rc::new(vec![1, 0]), // b first, then a
        Rc::new(PhysicalPlan::LocalRelation(Rc::new(vec![
          vec![string("hello"), int(42)],
        ]))),
      );
      execute(&Session::builder().build(), &txn, &plan).unwrap();
    });

    let rows = dbc.with_txn(false, |txn| {
      let (schema_info, table_info) = catalog::get_relation(&txn, "default", "t").unwrap();
      let plan = PhysicalPlan::SeqScan(Rc::new(schema_info), Rc::new(table_info));
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].get_i32(0), 42);   // a (table col 0)
    assert_eq!(rows[0].get_str(1), "hello"); // b (table col 1)
  }

  #[test]
  fn test_exec_scan_system_view_schemata() {
    let mut dbc = init_db();
    dbc.with_txn(true, |txn| {
      catalog::create_schema(&txn, "myschema", false).unwrap();
    });
    let rows = dbc.with_txn(false, |txn| {
      let (schema_info, table_info) = catalog::get_relation(
        &txn, INFORMATION_SCHEMA, INFORMATION_SCHEMA_SCHEMATA
      ).unwrap();
      let plan = PhysicalPlan::SeqScan(Rc::new(schema_info), Rc::new(table_info));
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    let names: Vec<&str> = rows.iter().map(|r| r.get_str(0)).collect();
    assert!(names.contains(&INFORMATION_SCHEMA));
    assert!(names.contains(&"default"));
    assert!(names.contains(&"myschema"));
  }

  #[test]
  fn test_exec_scan_system_view_relations() {
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    let rows = dbc.with_txn(false, |txn| {
      let (schema_info, table_info) = catalog::get_relation(
        &txn, INFORMATION_SCHEMA, INFORMATION_SCHEMA_RELATIONS
      ).unwrap();
      let plan = PhysicalPlan::SeqScan(Rc::new(schema_info), Rc::new(table_info));
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    // information_schema system views and the user table should all appear.
    let names: Vec<(&str, &str)> = rows.iter().map(|r| (r.get_str(0), r.get_str(1))).collect();
    assert!(names.contains(&(INFORMATION_SCHEMA, INFORMATION_SCHEMA_SCHEMATA)));
    assert!(names.contains(&(INFORMATION_SCHEMA, INFORMATION_SCHEMA_RELATIONS)));
    assert!(names.contains(&("default", "t")));
  }

  //============
  // Aggregates
  //============

  fn update_all(acc: &mut Accumulator, values: Vec<ExprEvalResult>) {
    for value in values {
      acc.update(&value).unwrap();
    }
  }

  fn text(value: &str) -> ExprEvalResult {
    ExprEvalResult::Text(value.to_string())
  }

  #[test]
  fn test_accumulator_count_ignores_nulls() {
    let mut acc = Accumulator::new(AggregateKind::Count, Some(&Type::INT));
    assert_eq!(acc.finish(), ExprEvalResult::BigInt(0));
    update_all(
      &mut acc,
      vec![ExprEvalResult::Int(1), ExprEvalResult::Null, ExprEvalResult::Int(1)]
    );
    assert_eq!(acc.finish(), ExprEvalResult::BigInt(2));
    // COUNT(*) is given a non-NULL value for every row.
    let mut acc = Accumulator::new(AggregateKind::Count, None);
    for _ in 0..3 {
      acc.update(&ExprEvalResult::Bool(true)).unwrap();
    }
    assert_eq!(acc.finish(), ExprEvalResult::BigInt(3));
  }

  #[test]
  fn test_accumulator_count_of_every_type() {
    for (tpe, value) in [
      (Type::BOOL, ExprEvalResult::Bool(false)),
      (Type::INT, ExprEvalResult::Int(0)),
      (Type::BIGINT, ExprEvalResult::BigInt(0)),
      (Type::FLOAT, ExprEvalResult::Float(0.0)),
      (Type::DOUBLE, ExprEvalResult::Double(0.0)),
      (Type::TEXT, text("")),
    ] {
      let mut acc = Accumulator::new(AggregateKind::Count, Some(&tpe));
      acc.update(&value).unwrap();
      acc.update(&ExprEvalResult::Null).unwrap();
      assert_eq!(acc.finish(), ExprEvalResult::BigInt(1), "{}", tpe);
    }
  }

  #[test]
  fn test_accumulator_sum_of_integers_is_bigint() {
    let mut acc = Accumulator::new(AggregateKind::Sum, Some(&Type::INT));
    assert_eq!(acc.finish(), ExprEvalResult::Null);
    update_all(&mut acc, vec![
      ExprEvalResult::Int(i32::MAX), ExprEvalResult::Null, ExprEvalResult::Int(i32::MAX),
    ]);
    assert_eq!(acc.finish(), ExprEvalResult::BigInt(2 * i32::MAX as i64));

    let mut acc = Accumulator::new(AggregateKind::Sum, Some(&Type::BIGINT));
    update_all(&mut acc, vec![ExprEvalResult::BigInt(-5), ExprEvalResult::BigInt(2)]);
    assert_eq!(acc.finish(), ExprEvalResult::BigInt(-3));
    // The sum of values that add up to zero is 0, not NULL.
    let mut acc = Accumulator::new(AggregateKind::Sum, Some(&Type::INT));
    update_all(&mut acc, vec![ExprEvalResult::Int(1), ExprEvalResult::Int(-1)]);
    assert_eq!(acc.finish(), ExprEvalResult::BigInt(0));
  }

  #[test]
  fn test_accumulator_sum_overflow() {
    let mut acc = Accumulator::new(AggregateKind::Sum, Some(&Type::BIGINT));
    acc.update(&ExprEvalResult::BigInt(i64::MAX)).unwrap();
    let err = acc.update(&ExprEvalResult::BigInt(1)).unwrap_err();
    assert_eq!(
      err,
      Error::SQLExecutionError("BigInt (SUM 9223372036854775807 + 1) out of range".to_string())
    );
    let mut acc = Accumulator::new(AggregateKind::Sum, Some(&Type::BIGINT));
    acc.update(&ExprEvalResult::BigInt(i64::MIN)).unwrap();
    assert!(acc.update(&ExprEvalResult::BigInt(-1)).is_err());
  }

  #[test]
  fn test_accumulator_sum_of_floating_point_keeps_the_type() {
    let mut acc = Accumulator::new(AggregateKind::Sum, Some(&Type::FLOAT));
    update_all(&mut acc, vec![ExprEvalResult::Float(0.5), ExprEvalResult::Float(0.25)]);
    assert_eq!(acc.finish(), ExprEvalResult::Float(0.75));
    let mut acc = Accumulator::new(AggregateKind::Sum, Some(&Type::DOUBLE));
    update_all(&mut acc, vec![ExprEvalResult::Double(0.5), ExprEvalResult::Null]);
    assert_eq!(acc.finish(), ExprEvalResult::Double(0.5));
    // NaN and infinity are values like the others.
    update_all(&mut acc, vec![ExprEvalResult::Double(f64::NAN)]);
    match acc.finish() {
      ExprEvalResult::Double(v) => assert!(v.is_nan()),
      other => panic!("expected Double, got {:?}", other),
    }
  }

  #[test]
  fn test_accumulator_sum_of_null_type() {
    let mut acc = Accumulator::new(AggregateKind::Sum, Some(&Type::NULL));
    update_all(&mut acc, vec![ExprEvalResult::Null, ExprEvalResult::Null]);
    assert_eq!(acc.finish(), ExprEvalResult::Null);
  }

  #[test]
  fn test_accumulator_avg() {
    let mut acc = Accumulator::new(AggregateKind::Avg, Some(&Type::INT));
    assert_eq!(acc.finish(), ExprEvalResult::Null);
    update_all(&mut acc, vec![
      ExprEvalResult::Int(1), ExprEvalResult::Null, ExprEvalResult::Int(2),
    ]);
    assert_eq!(acc.finish(), ExprEvalResult::Double(1.5));
    for (tpe, values) in [
      (Type::BIGINT, vec![ExprEvalResult::BigInt(1), ExprEvalResult::BigInt(4)]),
      (Type::FLOAT, vec![ExprEvalResult::Float(1.0), ExprEvalResult::Float(4.0)]),
      (Type::DOUBLE, vec![ExprEvalResult::Double(1.0), ExprEvalResult::Double(4.0)]),
    ] {
      let mut acc = Accumulator::new(AggregateKind::Avg, Some(&tpe));
      update_all(&mut acc, values);
      assert_eq!(acc.finish(), ExprEvalResult::Double(2.5), "{}", tpe);
    }
    // The sum of integers is not limited to the range of BIGINT.
    let mut acc = Accumulator::new(AggregateKind::Avg, Some(&Type::BIGINT));
    update_all(&mut acc, vec![ExprEvalResult::BigInt(i64::MAX), ExprEvalResult::BigInt(i64::MAX)]);
    assert_eq!(acc.finish(), ExprEvalResult::Double(i64::MAX as f64));
  }

  #[test]
  fn test_accumulator_min_max() {
    let min = |tpe: Type, values: Vec<ExprEvalResult>| {
      let mut acc = Accumulator::new(AggregateKind::Min, Some(&tpe));
      update_all(&mut acc, values);
      acc.finish()
    };
    let max = |tpe: Type, values: Vec<ExprEvalResult>| {
      let mut acc = Accumulator::new(AggregateKind::Max, Some(&tpe));
      update_all(&mut acc, values);
      acc.finish()
    };
    let ints = || vec![ExprEvalResult::Int(2), ExprEvalResult::Null, ExprEvalResult::Int(-1)];
    assert_eq!(min(Type::INT, ints()), ExprEvalResult::Int(-1));
    assert_eq!(max(Type::INT, ints()), ExprEvalResult::Int(2));
    assert_eq!(min(Type::INT, vec![]), ExprEvalResult::Null);
    assert_eq!(max(Type::INT, vec![ExprEvalResult::Null]), ExprEvalResult::Null);

    let bools = || vec![ExprEvalResult::Bool(true), ExprEvalResult::Bool(false)];
    assert_eq!(min(Type::BOOL, bools()), ExprEvalResult::Bool(false));
    assert_eq!(max(Type::BOOL, bools()), ExprEvalResult::Bool(true));

    let bigints = || vec![ExprEvalResult::BigInt(i64::MIN), ExprEvalResult::BigInt(i64::MAX)];
    assert_eq!(min(Type::BIGINT, bigints()), ExprEvalResult::BigInt(i64::MIN));
    assert_eq!(max(Type::BIGINT, bigints()), ExprEvalResult::BigInt(i64::MAX));

    let floats = || vec![ExprEvalResult::Float(1.5), ExprEvalResult::Float(-2.5)];
    assert_eq!(min(Type::FLOAT, floats()), ExprEvalResult::Float(-2.5));
    assert_eq!(max(Type::FLOAT, floats()), ExprEvalResult::Float(1.5));

    let doubles = || vec![ExprEvalResult::Double(1.5), ExprEvalResult::Double(-2.5)];
    assert_eq!(min(Type::DOUBLE, doubles()), ExprEvalResult::Double(-2.5));
    assert_eq!(max(Type::DOUBLE, doubles()), ExprEvalResult::Double(1.5));

    // Strings are compared by their bytes.
    let texts = || vec![text("b"), text("B"), text(""), text("é"), text("ab")];
    assert_eq!(min(Type::TEXT, texts()), text(""));
    assert_eq!(max(Type::TEXT, texts()), text("é"));
  }

  #[test]
  fn test_accumulator_min_max_nan_is_the_greatest() {
    // The order in which the values arrive does not matter.
    let doubles = |nan_first: bool| {
      let (nan, one) = (ExprEvalResult::Double(f64::NAN), ExprEvalResult::Double(1.0));
      if nan_first { vec![nan, one] } else { vec![one, nan] }
    };
    let floats = |nan_first: bool| {
      let (nan, one) = (ExprEvalResult::Float(f32::NAN), ExprEvalResult::Float(1.0));
      if nan_first { vec![nan, one] } else { vec![one, nan] }
    };

    for nan_first in [true, false] {
      let mut acc = Accumulator::new(AggregateKind::Max, Some(&Type::DOUBLE));
      update_all(&mut acc, doubles(nan_first));
      assert!(matches!(acc.finish(), ExprEvalResult::Double(v) if v.is_nan()));
      let mut acc = Accumulator::new(AggregateKind::Min, Some(&Type::DOUBLE));
      update_all(&mut acc, doubles(nan_first));
      assert_eq!(acc.finish(), ExprEvalResult::Double(1.0));

      let mut acc = Accumulator::new(AggregateKind::Max, Some(&Type::FLOAT));
      update_all(&mut acc, floats(nan_first));
      assert!(matches!(acc.finish(), ExprEvalResult::Float(v) if v.is_nan()));
      let mut acc = Accumulator::new(AggregateKind::Min, Some(&Type::FLOAT));
      update_all(&mut acc, floats(nan_first));
      assert_eq!(acc.finish(), ExprEvalResult::Float(1.0));
    }
  }

  #[test]
  fn test_accumulator_min_max_text_reports_memory_change() {
    let mut acc = Accumulator::new(AggregateKind::Max, Some(&Type::TEXT));
    let first = acc.update(&text("abc")).unwrap();
    assert!(first >= 3);
    // A value that does not replace the maximum holds nothing.
    assert_eq!(acc.update(&text("abb")).unwrap(), 0);
    // A longer string replaces it, the difference is reported.
    let delta = acc.update(&text("abcdefghij")).unwrap();
    assert!(delta > 0);
    // A shorter string that replaces a longer maximum releases memory.
    let mut acc = Accumulator::new(AggregateKind::Min, Some(&Type::TEXT));
    acc.update(&text("zzzzzzzzzz")).unwrap();
    assert!(acc.update(&text("a")).unwrap() < 0);
    // Numbers hold no heap memory.
    let mut acc = Accumulator::new(AggregateKind::Max, Some(&Type::INT));
    assert_eq!(acc.update(&ExprEvalResult::Int(1)).unwrap(), 0);
  }

  // Rows (k, v) of nullable INT columns.
  fn kv(k: Option<i32>, v: Option<i32>) -> Row {
    let mut row = Row::new(2);
    match k {
      Some(k) => row.set_i32(0, k),
      None => row.set_null(0, true),
    }
    match v {
      Some(v) => row.set_i32(1, v),
      None => row.set_null(1, true),
    }
    row
  }

  fn k_ref() -> Expression {
    input_ref(0, "k", Type::INT, true)
  }

  fn v_ref() -> Expression {
    input_ref(1, "v", Type::INT, true)
  }

  fn count_star() -> Expression {
    agg(AggregateKind::Count, None)
  }

  fn aggregated(
    groups: Vec<Expression>,
    aggregates: Vec<Expression>,
    rows: Vec<Row>,
  ) -> Vec<Row> {
    let pool = MemoryPool::new(usize::MAX);
    collect_rows(aggregate_rows(&pool, &groups, &aggregates, vec_iter(rows)).unwrap())
  }

  #[test]
  fn test_aggregate_rows_groups_in_first_seen_order() {
    let rows = aggregated(
      vec![k_ref()],
      vec![count_star(), agg(AggregateKind::Sum, Some(v_ref()))],
      vec![
        kv(Some(2), Some(10)), kv(Some(1), Some(1)), kv(Some(2), Some(20)),
        kv(Some(3), None), kv(Some(1), Some(2)),
      ],
    );
    let out: Vec<(i32, i64, Option<i64>)> = rows.iter().map(|r| {
      (r.get_i32(0), r.get_i64(1), if r.is_null(2) { None } else { Some(r.get_i64(2)) })
    }).collect();
    assert_eq!(out, vec![(2, 2, Some(30)), (1, 2, Some(3)), (3, 1, None)]);
  }

  #[test]
  fn test_aggregate_rows_null_is_a_group() {
    let rows = aggregated(
      vec![k_ref()],
      vec![count_star()],
      vec![kv(None, Some(1)), kv(Some(0), Some(1)), kv(None, Some(2)), kv(None, None)],
    );
    assert_eq!(rows.len(), 2);
    assert!(rows[0].is_null(0));
    assert_eq!(rows[0].get_i64(1), 3);
    assert_eq!(rows[1].get_i32(0), 0);
    assert_eq!(rows[1].get_i64(1), 1);
  }

  #[test]
  fn test_aggregate_rows_without_groups_is_one_group() {
    let rows = aggregated(
      vec![],
      vec![count_star(), agg(AggregateKind::Max, Some(v_ref()))],
      vec![kv(Some(1), Some(5)), kv(Some(2), Some(7)), kv(Some(3), None)],
    );
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].num_fields(), 2);
    assert_eq!(rows[0].get_i64(0), 3);
    assert_eq!(rows[0].get_i32(1), 7);
  }

  #[test]
  fn test_aggregate_rows_empty_input() {
    // Without grouping expressions there is still one group.
    let rows = aggregated(
      vec![],
      vec![
        count_star(),
        agg(AggregateKind::Sum, Some(v_ref())),
        agg(AggregateKind::Avg, Some(v_ref())),
      ],
      vec![],
    );
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].get_i64(0), 0);
    assert!(rows[0].is_null(1));
    assert!(rows[0].is_null(2));
    // With them there is none.
    assert!(aggregated(vec![k_ref()], vec![count_star()], vec![]).is_empty());
  }

  #[test]
  fn test_aggregate_rows_grouping_expression() {
    // Group by k % 2 is not available, use k + k: 1 and 1 are one group, 2 is another.
    let rows = aggregated(
      vec![add(k_ref(), k_ref())],
      vec![count_star()],
      vec![kv(Some(1), None), kv(Some(2), None), kv(Some(1), None)],
    );
    let out: Vec<(i32, i64)> = rows.iter().map(|r| (r.get_i32(0), r.get_i64(1))).collect();
    assert_eq!(out, vec![(2, 2), (4, 1)]);
  }

  #[test]
  fn test_aggregate_rows_without_aggregates_returns_distinct_groups() {
    let rows = aggregated(
      vec![k_ref()],
      vec![],
      vec![kv(Some(1), None), kv(Some(1), None), kv(Some(2), None), kv(None, None)],
    );
    assert_eq!(rows.len(), 3);
    assert_eq!(rows[0].num_fields(), 1);
  }

  #[test]
  fn test_aggregate_rows_error_in_argument() {
    let pool = MemoryPool::new(usize::MAX);
    let aggregates = vec![agg(AggregateKind::Sum, Some(divide(int(1), int(0))))];
    let err = aggregate_rows(&pool, &[], &aggregates, vec_iter(vec![kv(Some(1), None)]))
      .err().unwrap();
    assert_eq!(err, Error::SQLExecutionError("Division by zero".to_string()));
    // A failed aggregation leaves nothing charged.
    assert_eq!(pool.used(), 0);
  }

  #[test]
  fn test_aggregate_rows_error_in_grouping_expression() {
    let pool = MemoryPool::new(usize::MAX);
    let groups = vec![divide(int(1), int(0))];
    let err = aggregate_rows(&pool, &groups, &[], vec_iter(vec![kv(Some(1), None)]))
      .err().unwrap();
    assert_eq!(err, Error::SQLExecutionError("Division by zero".to_string()));
    assert_eq!(pool.used(), 0);
  }

  #[test]
  fn test_aggregate_rows_sum_overflow_is_an_error() {
    let pool = MemoryPool::new(usize::MAX);
    let mut row = Row::new(1);
    row.set_i64(0, i64::MAX);
    let mut other = Row::new(1);
    other.set_i64(0, 1);
    let aggregates = vec![agg(AggregateKind::Sum, Some(input_ref(0, "l", Type::BIGINT, false)))];
    let err = aggregate_rows(&pool, &[], &aggregates, vec_iter(vec![row, other])).err().unwrap();
    assert!(err.to_string().contains("out of range"), "{}", err);
    assert_eq!(pool.used(), 0);
  }

  #[test]
  fn test_aggregate_rows_propagates_child_error() {
    let pool = MemoryPool::new(usize::MAX);
    assert!(aggregate_rows(&pool, &[k_ref()], &[count_star()], error_iter()).is_err());
    assert_eq!(pool.used(), 0);
  }

  #[test]
  fn test_aggregate_rows_memory_is_charged_and_released() {
    let pool = MemoryPool::new(usize::MAX);
    let rows = (0..100).map(|i| kv(Some(i), Some(i))).collect();
    let mut iter = aggregate_rows(&pool, &[k_ref()], &[count_star()], vec_iter(rows)).unwrap();
    // The 100 output rows stay charged, the state of the groups is gone.
    let held = pool.used();
    assert!(held > 0);
    iter.next().unwrap().unwrap();
    assert!(pool.used() < held);
    drop(iter);
    assert_eq!(pool.used(), 0);
    assert!(pool.peak() >= held, "the groups were charged while aggregating");
  }

  #[test]
  fn test_aggregate_rows_memory_grows_with_the_number_of_groups() {
    let used = |groups: i32| {
      let pool = MemoryPool::new(usize::MAX);
      let rows = (0..groups).map(|i| kv(Some(i), None)).collect();
      let iter = aggregate_rows(&pool, &[k_ref()], &[count_star()], vec_iter(rows)).unwrap();
      let _ = &iter;
      pool.peak()
    };
    // The same number of rows with one group is much smaller than with a group per row.
    let one_group = {
      let pool = MemoryPool::new(usize::MAX);
      let rows = (0..200).map(|_| kv(Some(1), None)).collect();
      let _ = aggregate_rows(&pool, &[k_ref()], &[count_star()], vec_iter(rows)).unwrap();
      pool.peak()
    };
    assert!(used(200) > used(100));
    assert!(used(200) > one_group);
  }

  #[test]
  #[should_panic(expected = "Spill to disk is not implemented: Aggregate needed")]
  fn test_aggregate_rows_exceeding_the_pool_aborts() {
    let rows: Vec<Row> = (0..50).map(|i| kv(Some(i), None)).collect();
    // Enough for a few groups, not for fifty.
    let pool = MemoryPool::new(1024);
    let _ = aggregate_rows(&pool, &[k_ref()], &[count_star()], vec_iter(rows));
  }

  #[test]
  fn test_aggregate_rows_many_rows_one_group_fit_in_a_small_pool() {
    // Many rows of one group need the memory of one group: the rows are not kept.
    let pool = MemoryPool::new(4096);
    let rows = (0..10_000).map(|_| Row::new(2)).map(|mut row| {
      row.set_i32(0, 1);
      row.set_i32(1, 2);
      row
    });
    let child = RowIter::from_vec(&MemoryPool::new(usize::MAX), "test", rows.collect()).unwrap();
    let out = collect_rows(aggregate_rows(&pool, &[k_ref()], &[count_star()], child).unwrap());
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].get_i64(1), 10_000);
  }

  #[test]
  fn test_exec_aggregate_plan() {
    let mut dbc = init_db();
    let rows = dbc.with_txn(false, |txn| {
      let plan = PhysicalPlan::Aggregate(
        Rc::new(vec![input_ref(0, "x", Type::INT, false)]),
        Rc::new(vec![
          count_star(),
          agg(AggregateKind::Sum, Some(input_ref(0, "x", Type::INT, false))),
        ]),
        Rc::new(PhysicalPlan::LocalRelation(Rc::new(vec![
          vec![int(2)], vec![int(3)], vec![int(2)],
        ]))),
      );
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    let out: Vec<(i32, i64, i64)> =
      rows.iter().map(|r| (r.get_i32(0), r.get_i64(1), r.get_i64(2))).collect();
    assert_eq!(out, vec![(2, 2, 4), (3, 1, 3)]);
  }

  //======
  // Join
  //======

  fn nullable_int_row(value: Option<i32>) -> Row {
    match value {
      Some(value) => int_row(value),
      None => {
        let mut row = Row::new(1);
        row.set_null(0, true);
        row
      },
    }
  }

  // The condition `left = right` over a joined row of two INT columns.
  fn left_equals_right() -> Expression {
    equals(input_ref(0, "l", Type::INT, true), input_ref(1, "r", Type::INT, true))
  }

  // Joins rows of one INT column on both sides and returns the (left, right) pairs, sorted.
  fn joined_ints(
    join_type: crate::sql::plan::JoinType,
    condition: Option<&Expression>,
    left: &[Option<i32>],
    right: &[Option<i32>],
  ) -> Vec<(Option<i32>, Option<i32>)> {
    let pool = MemoryPool::new(usize::MAX);
    let left_rows = left.iter().map(|v| nullable_int_row(*v)).collect();
    let right_rows = right.iter().map(|v| nullable_int_row(*v)).collect();
    let iter = join_rows(
      &pool,
      join_type,
      condition,
      &[Type::INT],
      &[Type::INT],
      vec_iter(left_rows),
      vec_iter(right_rows),
    ).unwrap();
    let get = |row: &Row, i: usize| if row.is_null(i) { None } else { Some(row.get_i32(i)) };
    let mut pairs: Vec<(Option<i32>, Option<i32>)> =
      collect_rows(iter).iter().map(|row| (get(row, 0), get(row, 1))).collect();
    pairs.sort();
    pairs
  }

  #[test]
  fn test_join_rows_inner() {
    use crate::sql::plan::JoinType;
    let condition = left_equals_right();
    let pairs = joined_ints(
      JoinType::Inner,
      Some(&condition),
      &[Some(1), Some(2), Some(3)],
      &[Some(2), Some(3), Some(3), Some(4)]
    );
    assert_eq!(pairs, vec![(Some(2), Some(2)), (Some(3), Some(3)), (Some(3), Some(3))]);
  }

  #[test]
  fn test_join_rows_left() {
    use crate::sql::plan::JoinType;
    let condition = left_equals_right();
    let pairs = joined_ints(
      JoinType::Left,
      Some(&condition),
      &[Some(1), Some(2), Some(3)],
      &[Some(2), Some(4)]
    );
    assert_eq!(pairs, vec![(Some(1), None), (Some(2), Some(2)), (Some(3), None)]);
  }

  #[test]
  fn test_join_rows_right() {
    use crate::sql::plan::JoinType;
    let condition = left_equals_right();
    let pairs = joined_ints(
      JoinType::Right,
      Some(&condition),
      &[Some(1), Some(2), Some(3)],
      &[Some(2), Some(4)]
    );
    assert_eq!(pairs, vec![(None, Some(4)), (Some(2), Some(2))]);
  }

  #[test]
  fn test_join_rows_full() {
    use crate::sql::plan::JoinType;
    let condition = left_equals_right();
    let pairs = joined_ints(
      JoinType::Full,
      Some(&condition),
      &[Some(1), Some(2), Some(3)],
      &[Some(2), Some(4)]
    );
    assert_eq!(
      pairs,
      vec![(None, Some(4)), (Some(1), None), (Some(2), Some(2)), (Some(3), None)]
    );
  }

  #[test]
  fn test_join_rows_cross_pairs_every_row() {
    use crate::sql::plan::JoinType;
    let pairs = joined_ints(
      JoinType::Cross,
      None,
      &[Some(1), Some(2), Some(3)],
      &[Some(7), Some(8)]
    );
    assert_eq!(
      pairs,
      vec![
        (Some(1), Some(7)), (Some(1), Some(8)),
        (Some(2), Some(7)), (Some(2), Some(8)),
        (Some(3), Some(7)), (Some(3), Some(8)),
      ]
    );
  }

  #[test]
  fn test_join_rows_inner_without_condition_matches_every_pair() {
    use crate::sql::plan::JoinType;
    let pairs = joined_ints(JoinType::Inner, None, &[Some(1), Some(2)], &[Some(5)]);
    assert_eq!(pairs, vec![(Some(1), Some(5)), (Some(2), Some(5))]);
  }

  #[test]
  fn test_join_rows_null_condition_does_not_match() {
    use crate::sql::plan::JoinType;
    let condition = left_equals_right();
    // NULL = NULL is NULL, not TRUE.
    let pairs = joined_ints(JoinType::Inner, Some(&condition), &[None, Some(1)], &[None, Some(1)]);
    assert_eq!(pairs, vec![(Some(1), Some(1))]);
    // The NULL rows are unmatched and kept by a full join.
    let pairs = joined_ints(JoinType::Full, Some(&condition), &[None, Some(1)], &[None, Some(1)]);
    assert_eq!(
      pairs,
      vec![(None, None), (None, None), (Some(1), Some(1))]
    );
  }

  #[test]
  fn test_join_rows_false_condition_keeps_only_unmatched_rows() {
    use crate::sql::plan::JoinType;
    let never = boolean(false);
    assert_eq!(joined_ints(JoinType::Inner, Some(&never), &[Some(1)], &[Some(2)]), vec![]);
    assert_eq!(
      joined_ints(JoinType::Left, Some(&never), &[Some(1)], &[Some(2)]),
      vec![(Some(1), None)]
    );
    assert_eq!(
      joined_ints(JoinType::Right, Some(&never), &[Some(1)], &[Some(2)]),
      vec![(None, Some(2))]
    );
    assert_eq!(
      joined_ints(JoinType::Full, Some(&never), &[Some(1)], &[Some(2)]),
      vec![(None, Some(2)), (Some(1), None)]
    );
  }

  #[test]
  fn test_join_rows_with_an_empty_side() {
    use crate::sql::plan::JoinType;
    let condition = left_equals_right();
    let some = [Some(1), Some(2)];
    for join_type in [JoinType::Inner, JoinType::Cross, JoinType::Right] {
      assert_eq!(joined_ints(join_type, Some(&condition), &some, &[]), vec![], "{}", join_type);
    }
    for join_type in [JoinType::Inner, JoinType::Cross, JoinType::Left] {
      assert_eq!(joined_ints(join_type, Some(&condition), &[], &some), vec![], "{}", join_type);
    }
    assert_eq!(
      joined_ints(JoinType::Left, Some(&condition), &some, &[]),
      vec![(Some(1), None), (Some(2), None)]
    );
    assert_eq!(
      joined_ints(JoinType::Right, Some(&condition), &[], &some),
      vec![(None, Some(1)), (None, Some(2))]
    );
    assert_eq!(
      joined_ints(JoinType::Full, Some(&condition), &some, &some),
      vec![(Some(1), Some(1)), (Some(2), Some(2))]
    );
    assert_eq!(joined_ints(JoinType::Full, Some(&condition), &[], &[]), vec![]);
  }

  #[test]
  fn test_join_rows_every_column_type_and_null() {
    use crate::sql::plan::JoinType;
    let left_types = [Type::BOOL, Type::INT, Type::TEXT, Type::DOUBLE];
    let right_types = [Type::BIGINT, Type::FLOAT, Type::TEXT];

    let mut left = Row::new(4);
    left.set_bool(0, true);
    left.set_i32(1, -7);
    left.set_str(2, "héllo");
    left.set_null(3, true);
    let mut right = Row::new(3);
    right.set_i64(0, i64::MIN);
    right.set_null(1, true);
    right.set_str(2, "");

    let pool = MemoryPool::new(usize::MAX);
    let iter = join_rows(
      &pool, JoinType::Cross, None, &left_types, &right_types,
      vec_iter(vec![left]), vec_iter(vec![right])
    ).unwrap();
    let rows = collect_rows(iter);
    assert_eq!(rows.len(), 1);
    let row = &rows[0];
    assert_eq!(row.num_fields(), 7);
    assert!(row.get_bool(0));
    assert_eq!(row.get_i32(1), -7);
    assert_eq!(row.get_str(2), "héllo");
    assert!(row.is_null(3));
    assert_eq!(row.get_i64(4), i64::MIN);
    assert!(row.is_null(5));
    assert_eq!(row.get_str(6), "");
  }

  #[test]
  fn test_join_rows_unmatched_rows_keep_their_values() {
    use crate::sql::plan::JoinType;
    let types = [Type::TEXT, Type::DOUBLE];
    let make = |s: &str, d: f64| {
      let mut row = Row::new(2);
      row.set_str(0, s);
      row.set_f64(1, d);
      row
    };
    let pool = MemoryPool::new(usize::MAX);
    let iter = join_rows(
      &pool, JoinType::Full, Some(&boolean(false)), &types, &types,
      vec_iter(vec![make("left", 1.5)]), vec_iter(vec![make("right", 2.5)])
    ).unwrap();
    let rows = collect_rows(iter);
    assert_eq!(rows.len(), 2);
    // The unmatched left rows come first, then the unmatched right rows.
    assert_eq!(rows[0].get_str(0), "left");
    assert_eq!(rows[0].get_f64(1), 1.5);
    assert!(rows[0].is_null(2) && rows[0].is_null(3));
    assert!(rows[1].is_null(0) && rows[1].is_null(1));
    assert_eq!(rows[1].get_str(2), "right");
    assert_eq!(rows[1].get_f64(3), 2.5);
  }

  #[test]
  fn test_join_rows_ignores_columns_after_the_schema() {
    use crate::sql::plan::JoinType;
    // A table row ends with the internal `_rowid_` column, which is not part of the schema.
    let with_rowid = |value: i32, rowid: i64| {
      let mut row = Row::new(2);
      row.set_i32(0, value);
      row.set_i64(1, rowid);
      row
    };
    let pool = MemoryPool::new(usize::MAX);
    let iter = join_rows(
      &pool, JoinType::Cross, None, &[Type::INT], &[Type::INT],
      vec_iter(vec![with_rowid(1, 100)]), vec_iter(vec![with_rowid(2, 200)])
    ).unwrap();
    let rows = collect_rows(iter);
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].num_fields(), 2);
    assert_eq!((rows[0].get_i32(0), rows[0].get_i32(1)), (1, 2));
  }

  #[test]
  fn test_join_rows_condition_error_is_returned() {
    use crate::sql::plan::JoinType;
    // 1 / l fails for l = 0.
    let condition = equals(divide(int(1), input_ref(0, "l", Type::INT, true)), int(1));
    let pool = MemoryPool::new(usize::MAX);
    let result = join_rows(
      &pool, JoinType::Inner, Some(&condition), &[Type::INT], &[Type::INT],
      vec_iter(vec![int_row(1), int_row(0)]), vec_iter(vec![int_row(5)])
    );
    assert!(result.is_err());
  }

  #[test]
  fn test_join_rows_child_error_is_returned() {
    use crate::sql::plan::JoinType;
    let pool = MemoryPool::new(usize::MAX);
    let failing = || {
      let rows = vec![int_row(1)];
      let filter = RowIter::filter(
        Rc::new(equals(divide(int(1), int(0)), int(1))),
        vec_iter(rows)
      );
      filter
    };
    let result = join_rows(
      &pool, JoinType::Cross, None, &[Type::INT], &[Type::INT], failing(), vec_iter(vec![])
    );
    assert!(result.is_err(), "the left side fails");
    let result = join_rows(
      &pool, JoinType::Cross, None, &[Type::INT], &[Type::INT], vec_iter(vec![]), failing()
    );
    assert!(result.is_err(), "the right side fails");
  }

  #[test]
  fn test_join_rows_memory_is_charged_and_released() {
    use crate::sql::plan::JoinType;
    let pool = MemoryPool::new(usize::MAX);
    let rows = |n: i32| (0..n).map(int_row).collect::<Vec<_>>();
    let mut iter = join_rows(
      &pool, JoinType::Cross, None, &[Type::INT], &[Type::INT],
      vec_iter(rows(10)), vec_iter(rows(10))
    ).unwrap();
    // The right rows are released, the 100 joined rows stay charged until they are consumed.
    let held = pool.used();
    assert!(held > 0);
    iter.next().unwrap().unwrap();
    assert!(pool.used() < held);
    drop(iter);
    assert_eq!(pool.used(), 0);
    assert!(pool.peak() >= held, "the right side was charged while joining");
  }

  #[test]
  #[should_panic(expected = "Spill to disk is not implemented: Join needed")]
  fn test_join_rows_right_side_exceeding_the_pool_aborts() {
    use crate::sql::plan::JoinType;
    let pool = MemoryPool::new(1024);
    let right = (0..100).map(int_row).collect();
    let _ = join_rows(
      &pool, JoinType::Inner, None, &[Type::INT], &[Type::INT],
      vec_iter(vec![int_row(1)]), vec_iter(right)
    );
  }

  #[test]
  #[should_panic(expected = "Spill to disk is not implemented: Join needed")]
  fn test_join_rows_result_exceeding_the_pool_aborts() {
    use crate::sql::plan::JoinType;
    // The right side fits, the cross product does not.
    let pool = MemoryPool::new(8 * 1024);
    let side = || (0..20).map(int_row).collect::<Vec<_>>();
    let _ = join_rows(
      &pool, JoinType::Cross, None, &[Type::INT], &[Type::INT],
      vec_iter(side()), vec_iter(side())
    );
  }

  #[test]
  fn test_exec_join_plan() {
    use crate::sql::plan::JoinType;
    let mut dbc = init_db();
    let rows = dbc.with_txn(false, |txn| {
      let left = PhysicalPlan::LocalRelation(Rc::new(vec![vec![int(1)], vec![int(2)]]));
      let right = PhysicalPlan::LocalRelation(Rc::new(vec![vec![int(2)], vec![int(3)]]));
      let plan = PhysicalPlan::NestedLoopJoin(
        JoinType::Full,
        Some(Rc::new(left_equals_right())),
        Rc::new(left),
        Rc::new(right),
      );
      collect_rows(execute(&Session::builder().build(), &txn, &plan).unwrap())
    });
    let get = |row: &Row, i: usize| if row.is_null(i) { None } else { Some(row.get_i32(i)) };
    let mut pairs: Vec<_> = rows.iter().map(|r| (get(r, 0), get(r, 1))).collect();
    pairs.sort();
    assert_eq!(pairs, vec![(None, Some(3)), (Some(1), None), (Some(2), Some(2))]);
  }

  #[test]
  fn test_exec_join_of_tables_ignores_the_rowid() {
    use crate::sql::plan::JoinType;
    let mut dbc = init_db();
    setup_table(&mut dbc, "l", &[("a", Type::INT)]);
    setup_table(&mut dbc, "r", &[("b", Type::TEXT)]);
    let session = Session::builder().build();
    let insert = |dbc: &mut db::DB, table: &str, values: Vec<Vec<Expression>>| {
      let values = Rc::new(values);
      dbc.with_txn(true, |txn| {
        let (schema_info, table_info) = catalog::get_relation(&txn, "default", table).unwrap();
        let plan = PhysicalPlan::InsertInto(
          Rc::new(schema_info),
          Rc::new(table_info),
          Rc::new(vec![0]),
          Rc::new(PhysicalPlan::LocalRelation(values.clone())),
        );
        collect_rows(execute(&session, &txn, &plan).unwrap());
      });
    };
    insert(&mut dbc, "l", vec![vec![int(1)], vec![int(2)]]);
    insert(&mut dbc, "r", vec![vec![string("x")]]);
    let rows = dbc.with_txn(false, |txn| {
      let (left_schema, left_table) = catalog::get_relation(&txn, "default", "l").unwrap();
      let (right_schema, right_table) = catalog::get_relation(&txn, "default", "r").unwrap();
      let plan = PhysicalPlan::NestedLoopJoin(
        JoinType::Cross,
        None,
        Rc::new(PhysicalPlan::SeqScan(Rc::new(left_schema), Rc::new(left_table))),
        Rc::new(PhysicalPlan::SeqScan(Rc::new(right_schema), Rc::new(right_table))),
      );
      collect_rows(execute(&session, &txn, &plan).unwrap())
    });
    assert_eq!(rows.len(), 2);
    for row in &rows {
      assert_eq!(row.num_fields(), 2);
      assert_eq!(row.get_str(1), "x");
    }
    let mut left: Vec<i32> = rows.iter().map(|r| r.get_i32(0)).collect();
    left.sort();
    assert_eq!(left, vec![1, 2]);
  }

  //==========
  // Ordering
  //==========

  // Every place that orders values must agree: the key encoding of ORDER BY and GROUP BY, the
  // comparison function, the operators and MIN/MAX.
  #[test]
  fn test_ordering_agrees_everywhere() {
    use crate::sql::key::{KeyValue, cmp_key_values, encode_key_part};
    use std::cmp::Ordering;

    let literal = |value: &KeyValue| match value {
      KeyValue::Bool(v) => Expression::LiteralBool(*v),
      KeyValue::Int(v) => Expression::LiteralInt(*v),
      KeyValue::BigInt(v) => Expression::LiteralBigInt(*v),
      KeyValue::Float(v) => Expression::LiteralFloat(*v),
      KeyValue::Double(v) => Expression::LiteralDouble(*v),
      KeyValue::Text(v) => Expression::LiteralString(Rc::new(v.to_string())),
      KeyValue::Null => unreachable!(),
    };
    let eval_bool = |expr: Expression| match expr_eval(&expr, &Row::new(0)).unwrap() {
      ExprEvalResult::Bool(value) => value,
      other => panic!("expected BOOL, got {:?}", other),
    };
    let encode = |value: KeyValue| {
      let mut buf = Vec::new();
      encode_key_part(&mut buf, value, true, false);
      buf
    };

    let groups: Vec<Vec<KeyValue>> = vec![
      vec![KeyValue::Bool(false), KeyValue::Bool(true)],
      vec![
        KeyValue::Int(i32::MIN), KeyValue::Int(-1), KeyValue::Int(0), KeyValue::Int(1),
        KeyValue::Int(i32::MAX),
      ],
      vec![
        KeyValue::BigInt(i64::MIN), KeyValue::BigInt(-1), KeyValue::BigInt(0),
        KeyValue::BigInt(1), KeyValue::BigInt(i64::MAX),
      ],
      vec![
        KeyValue::Float(f32::NEG_INFINITY), KeyValue::Float(-1.5), KeyValue::Float(-0.0),
        KeyValue::Float(0.0), KeyValue::Float(f32::MIN_POSITIVE), KeyValue::Float(f32::MAX),
        KeyValue::Float(f32::INFINITY), KeyValue::Float(f32::NAN),
      ],
      vec![
        KeyValue::Double(f64::NEG_INFINITY), KeyValue::Double(-1.5), KeyValue::Double(-0.0),
        KeyValue::Double(0.0), KeyValue::Double(f64::MIN_POSITIVE), KeyValue::Double(f64::MAX),
        KeyValue::Double(f64::INFINITY), KeyValue::Double(f64::NAN),
      ],
      vec![
        KeyValue::Text(""), KeyValue::Text("\0"), KeyValue::Text("a"), KeyValue::Text("a\0"),
        KeyValue::Text("ab"), KeyValue::Text("b"), KeyValue::Text("é"), KeyValue::Text("日本"),
      ],
    ];

    for values in &groups {
      for a in values {
        for b in values {
          let expected = cmp_key_values(*a, *b);
          let context = format!("{:?} and {:?}", a, b);
          assert_eq!(encode(*a).cmp(&encode(*b)), expected, "key order of {}", context);
          assert_eq!(cmp_key_values(*b, *a), expected.reverse(), "symmetry of {}", context);
          let (l, r) = (literal(a), literal(b));
          let op = |make: fn(Rc<Expression>, Rc<Expression>) -> Expression| {
            eval_bool(make(Rc::new(l.clone()), Rc::new(r.clone())))
          };
          assert_eq!(op(Expression::Equals), expected == Ordering::Equal, "= {}", context);
          assert_eq!(op(Expression::NotEquals), expected != Ordering::Equal, "<> {}", context);
          assert_eq!(op(Expression::LessThan), expected == Ordering::Less, "< {}", context);
          assert_eq!(
            op(Expression::LessThanEquals), expected != Ordering::Greater, "<= {}", context
          );
          assert_eq!(op(Expression::GreaterThan), expected == Ordering::Greater, "> {}", context);
          assert_eq!(
            op(Expression::GreaterThanEquals), expected != Ordering::Less, ">= {}", context
          );
        }
      }
    }
  }
}

