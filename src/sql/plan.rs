use std::fmt;
use std::rc::Rc;
use crate::common::error::{Error, Res};
use crate::sql::catalog::{SchemaInfo, RelationInfo};
use crate::sql::trees::TreeNode;
use crate::sql::types::{Field, Fields, Type};

pub const DEFAULT_EXPRESSION_NAME: &str = "?col?";
pub const DEFAULT_SUBQUERY_NAME: &str = "?subquery?";

// Returns the unary child from `children` while asserting the `children` length.
macro_rules! get_unary {
  ($name:expr, $children:expr) => {{
    assert_eq!(
      $children.len(),
      1,
      "Expected 1 child node for unary expression '{}' but found {}",
      $name,
      $children.len()
    );
    $children.pop().unwrap()
  }}
}

// Returns left and right nodes from `children` while asserting the `children` length.
macro_rules! get_binary {
  ($name:expr, $children:expr) => {{
    assert_eq!(
      $children.len(),
      2,
      "Expected 2 child nodes for binary expression '{}' but found {}",
      $name,
      $children.len()
    );
    let right = $children.pop().unwrap();
    let left = $children.pop().unwrap();
    (left, right)
  }}
}

macro_rules! display_unary {
  ($f:expr, $op:expr, $child:expr) => {{
    write!($f, "{}", $op)?;
    $child.display($f)
  }}
}

macro_rules! display_binary {
  ($f:expr, $left:expr, $op:expr, $right:expr) => {{
    write!($f, "(")?;
    $left.display($f)?;
    write!($f, ")")?;
    write!($f, " {} ", $op)?;
    write!($f, "(")?;
    $right.display($f)?;
    write!($f, ")")
  }}
}

#[inline]
fn identifier_display_name(parts: &[String], name: &str) -> String {
  format!("{}{}{}", parts.join("."), if parts.len() == 0 { "" } else { "." }, name)
}

#[inline]
pub fn can_numeric_and_null_upcast(from: &Type, to: &Type) -> bool {
  if from == to {
    return true;
  }

  match (from, to) {
    (&Type::INT, &Type::BIGINT) |
    (&Type::INT, &Type::FLOAT) |
    (&Type::INT, &Type::DOUBLE) => true,
    (&Type::BIGINT, &Type::FLOAT) |
    (&Type::BIGINT, &Type::DOUBLE) => true,
    (&Type::FLOAT, &Type::DOUBLE) => true,
    (&Type::NULL, _) => true,
    _ => false,
  }
}

#[inline]
fn can_numeric_and_null_downcast(from: &Type, to: &Type) -> bool {
  if from == to {
    return true;
  }

  match (from, to) {
    (&Type::BIGINT, &Type::INT) => true,
    (&Type::DOUBLE, &Type::FLOAT) |
    (&Type::DOUBLE, &Type::BIGINT) |
    (&Type::DOUBLE, &Type::INT) => true,
    (&Type::FLOAT, &Type::BIGINT) |
    (&Type::FLOAT, &Type::INT) => true,
    _ => false,
  }
}

#[inline]
fn can_upcast(from: &Type, to: &Type) -> bool {
  can_numeric_and_null_upcast(from, to) ||
  match (from, to) {
    (&Type::INT, &Type::TEXT) => true,
    (&Type::BIGINT, &Type::TEXT) => true,
    (&Type::FLOAT, &Type::TEXT) => true,
    (&Type::DOUBLE, &Type::TEXT) => true,
    (&Type::BOOL, &Type::TEXT) => true,
    _ => false,
  }
}

#[inline]
fn can_downcast(from: &Type, to: &Type) -> bool {
  can_numeric_and_null_downcast(from, to) ||
  match (from, to) {
    (&Type::TEXT, &Type::INT) |
    (&Type::TEXT, &Type::BIGINT) |
    (&Type::TEXT, &Type::FLOAT) |
    (&Type::TEXT, &Type::DOUBLE) |
    (&Type::TEXT, &Type::BOOL) => true,
    _ => false,
  }
}

#[inline]
pub fn can_cast(from: &Type, to: &Type) -> bool {
  can_upcast(from, to) || can_downcast(from, to)
}

#[inline]
pub fn promote_arithmetic_type(left: &Type, right: &Type) -> Res<Type> {
  match (left, right) {
    (&Type::NULL, &Type::NULL) => Ok(Type::NULL),
    (&Type::INT, &Type::INT) | (&Type::INT, &Type::NULL) |
    (&Type::NULL, &Type::INT) => Ok(Type::INT),

    (&Type::BIGINT, &Type::INT) | (&Type::INT, &Type::BIGINT) |
    (&Type::BIGINT, &Type::NULL) | (&Type::NULL, &Type::BIGINT) |
    (&Type::BIGINT, &Type::BIGINT) => Ok(Type::BIGINT),

    (&Type::FLOAT, &Type::INT) | (&Type::INT, &Type::FLOAT) |
    (&Type::FLOAT, &Type::BIGINT) | (&Type::BIGINT, &Type::FLOAT) |
    (&Type::FLOAT, &Type::NULL) | (&Type::NULL, &Type::FLOAT) |
    (&Type::FLOAT, &Type::FLOAT) => Ok(Type::FLOAT),

    (&Type::DOUBLE, &Type::INT) | (&Type::INT, &Type::DOUBLE) |
    (&Type::DOUBLE, &Type::BIGINT) | (&Type::BIGINT, &Type::DOUBLE) |
    (&Type::DOUBLE, &Type::FLOAT) | (&Type::FLOAT, &Type::DOUBLE) |
    (&Type::DOUBLE, &Type::NULL) | (&Type::NULL, &Type::DOUBLE) |
    (&Type::DOUBLE, &Type::DOUBLE) => Ok(Type::DOUBLE),

    (left, right) => {
      Err(
        Error::SQLAnalysisExpressionError(
          format!("Cannot reconcile data types {} and {}", left, right)
        )
      )
    },
  }
}

// Aggregate functions, see SQL_SEMANTICS.md section 17.4.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AggregateKind {
  Count,
  Sum,
  Avg,
  Min,
  Max,
}

impl AggregateKind {
  // Returns the aggregate function for a normalised (lowercase) function name.
  pub fn from_name(name: &str) -> Option<Self> {
    match name {
      "count" => Some(AggregateKind::Count),
      "sum" => Some(AggregateKind::Sum),
      "avg" => Some(AggregateKind::Avg),
      "min" => Some(AggregateKind::Min),
      "max" => Some(AggregateKind::Max),
      _ => None,
    }
  }

  pub fn name(&self) -> &'static str {
    match self {
      AggregateKind::Count => "count",
      AggregateKind::Sum => "sum",
      AggregateKind::Avg => "avg",
      AggregateKind::Min => "min",
      AggregateKind::Max => "max",
    }
  }

  // COUNT is the only aggregate that is never NULL; the others are NULL for a group without
  // non-NULL values.
  pub fn nullable(&self) -> bool {
    *self != AggregateKind::Count
  }

  // Returns the result type for the argument type, or an error if the function does not accept
  // the argument type. `None` is the argument of COUNT(*).
  pub fn result_type(&self, arg: Option<&Type>) -> Res<Type> {
    let arg = match arg {
      Some(tpe) => tpe,
      None if *self == AggregateKind::Count => return Ok(Type::BIGINT),
      None => {
        return Err(
          Error::SQLAnalysisExpressionError(format!("{} requires an argument", self.name()))
        );
      },
    };

    let unsupported = || {
      Error::SQLAnalysisExpressionError(
        format!("{} does not support an argument of type {}", self.name(), arg)
      )
    };

    match self {
      AggregateKind::Count => Ok(Type::BIGINT),
      AggregateKind::Sum => match arg {
        Type::NULL => Ok(Type::NULL),
        Type::INT | Type::BIGINT => Ok(Type::BIGINT),
        Type::FLOAT => Ok(Type::FLOAT),
        Type::DOUBLE => Ok(Type::DOUBLE),
        _ => Err(unsupported()),
      },
      AggregateKind::Avg => match arg {
        Type::NULL | Type::INT | Type::BIGINT | Type::FLOAT | Type::DOUBLE => Ok(Type::DOUBLE),
        _ => Err(unsupported()),
      },
      AggregateKind::Min | AggregateKind::Max => match arg {
        Type::STRUCT(_) => Err(unsupported()),
        _ => Ok(arg.clone()),
      },
    }
  }
}

// Contains metadata for one or more expressions.
pub struct ExpressionContext {
  // Origin of the expression, e.g. `schema.table` or `alias` path to find the expression.
  // Does not include expression name.
  origin: Vec<String>,
}

impl ExpressionContext {
  // Creates new expression context from origin.
  fn new(origin: Vec<String>) -> Self {
    Self { origin }
  }

  // Returns true if the suffix is a subset or the context origin or is empty.
  pub fn matches_suffix(&self, suffix: &[String]) -> bool {
    let origin_len = self.origin.len();
    let suffix_len = suffix.len();

    // Suffix must be within origin.
    if suffix_len > origin_len {
      return false;
    }

    for i in 0..suffix_len {
      if &suffix[i] != &self.origin[origin_len - suffix_len + i] {
        return false;
      }
    }

    true
  }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Expression {
  Add(Rc<Expression>, Rc<Expression>),
  // Resolved aggregate function, e.g. `sum(a)`. The argument is None for `COUNT(*)`, so it is
  // never a Star.
  AggregateFunction(AggregateKind, Option<Rc<Expression>>),
  Alias(Rc<Expression>, Rc<String> /* alias name */),
  And(Rc<Expression>, Rc<Expression>),
  CaseWhen(
    Rc<Vec<(Rc<Expression>, Rc<Expression>)>> /* (when, then) pairs */,
    Option<Rc<Expression>> /* else expression */,
  ),
  Cast(Rc<Expression>, Rc<Type>),
  Concat(Rc<Expression>, Rc<Expression>),
  ColumnRef(
    Rc<SchemaInfo> /* schema info */,
    Rc<RelationInfo> /* table info */,
    Option<Rc<String>> /* alias */,
    usize /* column index */,
  ),
  Divide(Rc<Expression>, Rc<Expression>),
  Equals(Rc<Expression>, Rc<Expression>),
  GreaterThan(Rc<Expression>, Rc<Expression>),
  GreaterThanEquals(Rc<Expression>, Rc<Expression>),
  // Unresolved function call, e.g. `count(*)`. `COUNT(*)` has a single `Star` argument.
  Function(Rc<String> /* normalised function name */, Rc<Vec<Expression>> /* arguments */),
  Identifier(Rc<Vec<String>> /* identifier parts/origin */, Rc<String> /* name */),
  // Reads the value at a position of the row produced by the child plan.
  // Unlike ColumnRef, whose index refers to a column of a base table, an InputRef is relative to
  // the child's output row, so it stays correct above projections, subqueries, and other nodes
  // that change the row layout.
  InputRef(
    usize /* position in the child's output row */,
    Rc<String> /* name */,
    Rc<Type> /* data type */,
    bool /* nullable */,
  ),
  IsNull(Rc<Expression>),
  IsNotNull(Rc<Expression>),
  LessThan(Rc<Expression>, Rc<Expression>),
  LessThanEquals(Rc<Expression>, Rc<Expression>),
  LiteralBool(bool),
  LiteralInt(i32),
  LiteralBigInt(i64),
  LiteralFloat(f32),
  LiteralDouble(f64),
  LiteralString(Rc<String> /* string value */),
  Multiply(Rc<Expression>, Rc<Expression>),
  Not(Rc<Expression>),
  NotEquals(Rc<Expression>, Rc<Expression>),
  Null,
  Or(Rc<Expression>, Rc<Expression>),
  Star(Rc<Vec<String>> /* identifier parts/origin */),
  Subtract(Rc<Expression>, Rc<Expression>),
  UnaryPlus(Rc<Expression>),
  UnaryMinus(Rc<Expression>),
}

impl Expression {
  // Returns expression name.
  pub fn name(&self) -> &str {
    match self {
      Expression::Add(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::AggregateFunction(ref kind, _) => kind.name(),
      Expression::Alias(_, ref name) => name,
      Expression::And(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::CaseWhen(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::Cast(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::Concat(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::ColumnRef(_, ref table_info, _, ref idx) => table_info.field_at(*idx).name(),
      Expression::Divide(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::Equals(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::GreaterThan(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::GreaterThanEquals(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::Function(ref name, _) => name,
      Expression::Identifier(_, ref name) => name,
      Expression::InputRef(_, ref name, _, _) => name,
      Expression::IsNull(_) => DEFAULT_EXPRESSION_NAME,
      Expression::IsNotNull(_) => DEFAULT_EXPRESSION_NAME,
      Expression::LessThan(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::LessThanEquals(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::LiteralBool(_) => DEFAULT_EXPRESSION_NAME,
      Expression::LiteralInt(_) => DEFAULT_EXPRESSION_NAME,
      Expression::LiteralBigInt(_) => DEFAULT_EXPRESSION_NAME,
      Expression::LiteralFloat(_) => DEFAULT_EXPRESSION_NAME,
      Expression::LiteralDouble(_) => DEFAULT_EXPRESSION_NAME,
      Expression::LiteralString(_) => DEFAULT_EXPRESSION_NAME,
      Expression::Multiply(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::Not(_) => DEFAULT_EXPRESSION_NAME,
      Expression::NotEquals(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::Null => DEFAULT_EXPRESSION_NAME,
      Expression::Or(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::Star(_) => DEFAULT_EXPRESSION_NAME,
      Expression::Subtract(_, _) => DEFAULT_EXPRESSION_NAME,
      Expression::UnaryPlus(_) => DEFAULT_EXPRESSION_NAME,
      Expression::UnaryMinus(_) => DEFAULT_EXPRESSION_NAME,
    }
  }

  // Returns true if the expression is, or contains, an aggregate function.
  pub fn contains_aggregate(&self) -> bool {
    match self {
      Expression::AggregateFunction(_, _) => true,
      _ => self.children().iter().any(|child| child.contains_aggregate()),
    }
  }

  // Returns expression data type or promoted data type.
  pub fn data_type(&self) -> Res<Type> {
    match self {
      Expression::Add(ref left, ref right) => {
        promote_arithmetic_type(&left.data_type()?, &right.data_type()?)
      },
      Expression::AggregateFunction(ref kind, ref arg) => {
        match arg {
          Some(arg) => kind.result_type(Some(&arg.data_type()?)),
          None => kind.result_type(None),
        }
      },
      Expression::Alias(ref child, _) => child.data_type(),
      Expression::And(_, _) => Ok(Type::BOOL),
      Expression::CaseWhen(ref pairs, ref else_expr) => {
        let mut result_type = Type::NULL;
        for (_, then) in pairs.iter() {
          let then_type = then.data_type()?;
          if result_type == Type::NULL {
            result_type = then_type;
          } else if then_type != Type::NULL && then_type != result_type {
            result_type = promote_arithmetic_type(&result_type, &then_type)?;
          }
        }
        if let Some(ref e) = else_expr {
          let else_type = e.data_type()?;
          if result_type == Type::NULL {
            result_type = else_type;
          } else if else_type != Type::NULL && else_type != result_type {
            result_type = promote_arithmetic_type(&result_type, &else_type)?;
          }
        }
        Ok(result_type)
      },
      Expression::Cast(_, ref tpe) => Ok(tpe.as_ref().clone()),
      Expression::Concat(_, _) => Ok(Type::TEXT),
      Expression::ColumnRef(_, ref table_info, _, ref idx) => {
        Ok(table_info.field_at(*idx).data_type().clone())
      },
      Expression::Divide(ref left, ref right) => {
        promote_arithmetic_type(&left.data_type()?, &right.data_type()?)
      },
      Expression::Equals(_, _) => Ok(Type::BOOL),
      Expression::GreaterThan(_, _) => Ok(Type::BOOL),
      Expression::GreaterThanEquals(_, _) => Ok(Type::BOOL),
      Expression::InputRef(_, _, ref tpe, _) => Ok(tpe.as_ref().clone()),
      Expression::Function(ref name, _) => {
        Err(
          Error::SQLAnalysisExpressionError(
            format!("Function {} does not have a data type", name)
          )
        )
      },
      Expression::Identifier(ref parts, ref name) => {
        Err(
          Error::SQLAnalysisExpressionError(
            format!(
              "Identifier {} does not have a data type",
              identifier_display_name(parts, name)
            )
          )
        )
      },
      Expression::IsNull(_) => Ok(Type::BOOL),
      Expression::IsNotNull(_) => Ok(Type::BOOL),
      Expression::LessThan(_, _) => Ok(Type::BOOL),
      Expression::LessThanEquals(_, _) => Ok(Type::BOOL),
      Expression::LiteralBool(_) => Ok(Type::BOOL),
      Expression::LiteralInt(_) => Ok(Type::INT),
      Expression::LiteralBigInt(_) => Ok(Type::BIGINT),
      Expression::LiteralFloat(_) => Ok(Type::FLOAT),
      Expression::LiteralDouble(_) => Ok(Type::DOUBLE),
      Expression::LiteralString(_) => Ok(Type::TEXT),
      Expression::Multiply(ref left, ref right) => {
        promote_arithmetic_type(&left.data_type()?, &right.data_type()?)
      },
      Expression::Not(_) => Ok(Type::BOOL),
      Expression::NotEquals(_, _) => Ok(Type::BOOL),
      Expression::Null => Ok(Type::NULL),
      Expression::Or(_, _) => Ok(Type::BOOL),
      Expression::Star(ref parts) => {
        Err(
          Error::SQLAnalysisExpressionError(
            format!(
              "Star expression {} does not have a data type",
              identifier_display_name(parts, "*")
            )
          )
        )
      },
      Expression::Subtract(ref left, ref right) => {
        promote_arithmetic_type(&left.data_type()?, &right.data_type()?)
      },
      Expression::UnaryPlus(ref child) => child.data_type(),
      Expression::UnaryMinus(ref child) => child.data_type(),
    }
  }

  // Returns true if the expression is nullable.
  pub fn nullable(&self) -> Res<bool> {
    match self {
      Expression::Add(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::AggregateFunction(ref kind, _) => Ok(kind.nullable()),
      Expression::Alias(ref child, _) => child.nullable(),
      Expression::And(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::CaseWhen(ref pairs, ref else_expr) => {
        // No ELSE clause means NULL is returned when no branch matches.
        if else_expr.is_none() {
          return Ok(true);
        }
        for (_, then) in pairs.iter() {
          if then.nullable()? {
            return Ok(true);
          }
        }
        else_expr.as_ref().unwrap().nullable()
      },
      Expression::Cast(ref expr, _) => expr.nullable(),
      Expression::Concat(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::ColumnRef(_, ref table_info, _, ref idx) => {
        Ok(table_info.field_at(*idx).nullable())
      },
      Expression::Divide(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::Equals(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::GreaterThan(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::GreaterThanEquals(ref left, ref right) => {
        Ok(left.nullable()? || right.nullable()?)
      },
      Expression::InputRef(_, _, _, nullable) => Ok(*nullable),
      Expression::Function(ref name, _) => {
        Err(
          Error::SQLAnalysisExpressionError(
            format!("Function {} does not have nullable status", name)
          )
        )
      },
      Expression::Identifier(ref parts, ref name) => {
        Err(
          Error::SQLAnalysisExpressionError(
            format!(
              "Identifier {} does not have nullable status",
              identifier_display_name(parts, name)
            )
          )
        )
      },
      Expression::IsNull(_) => Ok(false),
      Expression::IsNotNull(_) => Ok(false),
      Expression::LessThan(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::LessThanEquals(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::LiteralBool(_) => Ok(false),
      Expression::LiteralInt(_) => Ok(false),
      Expression::LiteralBigInt(_) => Ok(false),
      Expression::LiteralFloat(_) => Ok(false),
      Expression::LiteralDouble(_) => Ok(false),
      Expression::LiteralString(_) => Ok(false),
      Expression::Multiply(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::Not(ref child) => child.nullable(),
      Expression::NotEquals(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::Null => Ok(true),
      Expression::Or(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::Star(ref parts) => {
        Err(
          Error::SQLAnalysisExpressionError(
            format!(
              "Star expression {} does not have nullable status",
              identifier_display_name(parts, "*")
            )
          )
        )
      },
      Expression::Subtract(ref left, ref right) => Ok(left.nullable()? || right.nullable()?),
      Expression::UnaryPlus(ref child) => child.nullable(),
      Expression::UnaryMinus(ref child) => child.nullable(),
    }
  }
}

impl TreeNode<Expression> for Expression {
  #[inline]
  fn display(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      Expression::Add(ref left, ref right) => display_binary!(f, left, "+", right),
      Expression::AggregateFunction(ref kind, ref arg) => {
        write!(f, "{}(", kind.name())?;
        match arg {
          Some(arg) => arg.display(f)?,
          None => write!(f, "*")?,
        }
        write!(f, ")")
      },
      Expression::Alias(ref child, ref name) => {
        child.display(f)?;
        write!(f, " as {}", name)
      },
      Expression::And(ref left, ref right) => display_binary!(f, left, "and", right),
      Expression::CaseWhen(ref pairs, ref else_expr) => {
        write!(f, "case")?;
        for (when, then) in pairs.iter() {
          write!(f, " when ")?;
          when.display(f)?;
          write!(f, " then ")?;
          then.display(f)?;
        }
        if let Some(ref e) = else_expr {
          write!(f, " else ")?;
          e.display(f)?;
        }
        write!(f, " end")
      },
      Expression::Cast(ref expr, ref tpe) => {
        write!(f, "cast(")?;
        expr.display(f)?;
        write!(f, " as {})", tpe)
      },
      Expression::Concat(ref left, ref right) => display_binary!(f, left, "||", right),
      Expression::ColumnRef(_, ref table_info, _, ref index) => {
        let name = table_info.field_at(*index).name();
        let tpe = table_info.field_at(*index).data_type();
        write!(f, "{}:{}:{}", name, index, tpe)
      },
      Expression::Divide(ref left, ref right) => display_binary!(f, left, "/", right),
      Expression::Equals(ref left, ref right) => display_binary!(f, left, "=", right),
      Expression::GreaterThan(ref left, ref right) => display_binary!(f, left, ">", right),
      Expression::GreaterThanEquals(ref left, ref right) => display_binary!(f, left, ">=", right),
      Expression::InputRef(ref index, ref name, ref tpe, _) => {
        write!(f, "{}:#{}:{}", name, index, tpe)
      },
      Expression::Function(ref name, ref args) => {
        write!(f, "{}(", name)?;
        for (i, arg) in args.iter().enumerate() {
          if i > 0 {
            write!(f, ", ")?;
          }
          arg.display(f)?;
        }
        write!(f, ")")
      },
      Expression::Identifier(ref parts, ref name) => {
        write!(f, "${}{}{}", parts.join("."), if parts.len() == 0 { "" } else { "." }, name)
      },
      Expression::IsNull(ref expr) => { expr.display(f)?; write!(f, " is null") },
      Expression::IsNotNull(ref expr) => { expr.display(f)?; write!(f, " is not null") },
      Expression::LessThan(ref left, ref right) => display_binary!(f, left, "<", right),
      Expression::LessThanEquals(ref left, ref right) => display_binary!(f, left, "<=", right),
      Expression::LiteralBool(value) => write!(f, "{}", value),
      Expression::LiteralInt(value) => write!(f, "{}", value),
      Expression::LiteralBigInt(value) => write!(f, "{}", value),
      Expression::LiteralFloat(value) => write!(f, "{}", value),
      Expression::LiteralDouble(value) => write!(f, "{}", value),
      Expression::LiteralString(value) => write!(f, "{}", value),
      Expression::Multiply(ref left, ref right) => display_binary!(f, left, "x", right),
      Expression::Not(ref child) => display_unary!(f, "not ", child),
      Expression::NotEquals(ref left, ref right) => display_binary!(f, left, "<>", right),
      Expression::Null => write!(f, "null"),
      Expression::Or(ref left, ref right) => display_binary!(f, left, "or", right),
      Expression::Star(ref parts) => {
        write!(f, "${}{}*", parts.join("."), if parts.len() == 0 { "" } else { "." })
      },
      Expression::Subtract(ref left, ref right) => display_binary!(f, left, "-", right),
      Expression::UnaryPlus(ref child) => display_unary!(f, "+", child),
      Expression::UnaryMinus(ref child) => display_unary!(f, "-", child),
    }
  }

  #[inline]
  fn as_ref(&self) -> &Expression {
    self
  }

  #[inline]
  fn children(&self) -> Vec<&Expression> {
    match self {
      Expression::Add(ref left, ref right) => vec![left, right],
      Expression::AggregateFunction(_, ref arg) => arg.iter().map(|a| a.as_ref()).collect(),
      Expression::Alias(ref child, _) => vec![child],
      Expression::And(ref left, ref right) => vec![left, right],
      Expression::CaseWhen(ref pairs, ref else_expr) => {
        let mut out: Vec<&Expression> = Vec::new();
        for (when, then) in pairs.iter() {
          out.push(when.as_ref());
          out.push(then.as_ref());
        }
        if let Some(ref e) = else_expr { out.push(e.as_ref()); }
        out
      },
      Expression::Cast(ref expr, _) => vec![expr],
      Expression::Concat(ref left, ref right) => vec![left, right],
      Expression::ColumnRef(_, _, _, _) => Vec::new(),
      Expression::Divide(ref left, ref right) => vec![left, right],
      Expression::Equals(ref left, ref right) => vec![left, right],
      Expression::GreaterThan(ref left, ref right) => vec![left, right],
      Expression::GreaterThanEquals(ref left, ref right) => vec![left, right],
      Expression::Function(_, ref args) => args.iter().collect(),
      Expression::Identifier(_, _) => Vec::new(),
      Expression::InputRef(_, _, _, _) => Vec::new(),
      Expression::IsNull(ref expr) => vec![expr],
      Expression::IsNotNull(ref expr) => vec![expr],
      Expression::LessThan(ref left, ref right) => vec![left, right],
      Expression::LessThanEquals(ref left, ref right) => vec![left, right],
      Expression::LiteralBool(_) => Vec::new(),
      Expression::LiteralInt(_) => Vec::new(),
      Expression::LiteralBigInt(_) => Vec::new(),
      Expression::LiteralFloat(_) => Vec::new(),
      Expression::LiteralDouble(_) => Vec::new(),
      Expression::LiteralString(_) => Vec::new(),
      Expression::Multiply(ref left, ref right) => vec![left, right],
      Expression::Not(ref child) => vec![child],
      Expression::NotEquals(ref left, ref right) => vec![left, right],
      Expression::Null => Vec::new(),
      Expression::Or(ref left, ref right) => vec![left, right],
      Expression::Star(_) => Vec::new(),
      Expression::Subtract(ref left, ref right) => vec![left, right],
      Expression::UnaryPlus(ref child) => vec![child],
      Expression::UnaryMinus(ref child) => vec![child],
    }
  }

  #[inline]
  fn copy(&self, mut children: Vec<Expression>) -> Expression {
    match self {
      Expression::Add(_, _) => {
        let (left, right) = get_binary!("Add", children);
        Expression::Add(Rc::new(left), Rc::new(right))
      },
      Expression::AggregateFunction(ref kind, ref arg) => {
        // COUNT(*) has no argument, and so no child.
        let new_arg = if arg.is_some() {
          Some(Rc::new(get_unary!("AggregateFunction", children)))
        } else {
          assert!(children.is_empty(), "AggregateFunction without an argument has no children");
          None
        };
        Expression::AggregateFunction(*kind, new_arg)
      },
      Expression::Alias(_, ref name) => {
        let child = get_unary!("Alias", children);
        Expression::Alias(Rc::new(child), name.clone())
      },
      Expression::And(_, _) => {
        let (left, right) = get_binary!("And", children);
        Expression::And(Rc::new(left), Rc::new(right))
      },
      Expression::CaseWhen(ref pairs, ref else_expr) => {
        let mut iter = children.into_iter();
        let new_pairs = pairs.iter()
          .map(|_| (Rc::new(iter.next().unwrap()), Rc::new(iter.next().unwrap())))
          .collect();
        let new_else = if else_expr.is_some() {
          Some(Rc::new(iter.next().unwrap()))
        } else {
          None
        };
        Expression::CaseWhen(Rc::new(new_pairs), new_else)
      },
      Expression::Cast(_, ref tpe) => {
        let child = get_unary!("Cast", children);
        Expression::Cast(Rc::new(child), tpe.clone())
      },
      Expression::Concat(_, _) => {
        let (left, right) = get_binary!("Concat", children);
        Expression::Concat(Rc::new(left), Rc::new(right))
      },
      Expression::ColumnRef(ref schema_info, ref table_info, ref alias, ref index) => {
        Expression::ColumnRef(schema_info.clone(), table_info.clone(), alias.clone(), *index)
      },
      Expression::Divide(_, _) => {
        let (left, right) = get_binary!("Divide", children);
        Expression::Divide(Rc::new(left), Rc::new(right))
      },
      Expression::Equals(_, _) => {
        let (left, right) = get_binary!("Equals", children);
        Expression::Equals(Rc::new(left), Rc::new(right))
      },
      Expression::GreaterThan(_, _) => {
        let (left, right) = get_binary!("GreaterThan", children);
        Expression::GreaterThan(Rc::new(left), Rc::new(right))
      },
      Expression::GreaterThanEquals(_, _) => {
        let (left, right) = get_binary!("GreaterThanEquals", children);
        Expression::GreaterThanEquals(Rc::new(left), Rc::new(right))
      },
      Expression::Function(name, _) => Expression::Function(name.clone(), Rc::new(children)),
      Expression::Identifier(parts, name) => Expression::Identifier(parts.clone(), name.clone()),
      Expression::InputRef(index, name, tpe, nullable) => {
        Expression::InputRef(*index, name.clone(), tpe.clone(), *nullable)
      },
      Expression::IsNull(_) => {
        let child = get_unary!("IsNull", children);
        Expression::IsNull(Rc::new(child))
      },
      Expression::IsNotNull(_) => {
        let child = get_unary!("IsNotNull", children);
        Expression::IsNotNull(Rc::new(child))
      },
      Expression::LessThan(_, _) => {
        let (left, right) = get_binary!("LessThan", children);
        Expression::LessThan(Rc::new(left), Rc::new(right))
      },
      Expression::LessThanEquals(_, _) => {
        let (left, right) = get_binary!("LessThanEquals", children);
        Expression::LessThanEquals(Rc::new(left), Rc::new(right))
      },
      Expression::LiteralBool(value) => Expression::LiteralBool(*value),
      Expression::LiteralInt(value) => Expression::LiteralInt(*value),
      Expression::LiteralBigInt(value) => Expression::LiteralBigInt(*value),
      Expression::LiteralFloat(value) => Expression::LiteralFloat(*value),
      Expression::LiteralDouble(value) => Expression::LiteralDouble(*value),
      Expression::LiteralString(value) => Expression::LiteralString(value.clone()),
      Expression::Multiply(_, _) => {
        let (left, right) = get_binary!("Multiply", children);
        Expression::Multiply(Rc::new(left), Rc::new(right))
      },
      Expression::Not(_) => {
        let child = get_unary!("Not", children);
        Expression::Not(Rc::new(child))
      },
      Expression::NotEquals(_, _) => {
        let (left, right) = get_binary!("NotEquals", children);
        Expression::NotEquals(Rc::new(left), Rc::new(right))
      },
      Expression::Null => Expression::Null,
      Expression::Or(_, _) => {
        let (left, right) = get_binary!("Or", children);
        Expression::Or(Rc::new(left), Rc::new(right))
      },
      Expression::Star(parts) => Expression::Star(parts.clone()),
      Expression::Subtract(_, _) => {
        let (left, right) = get_binary!("Subtract", children);
        Expression::Subtract(Rc::new(left), Rc::new(right))
      },
      Expression::UnaryPlus(_) => {
        let child = get_unary!("UnaryPlus", children);
        Expression::UnaryPlus(Rc::new(child))
      },
      Expression::UnaryMinus(_) => {
        let child = get_unary!("UnaryMinus", children);
        Expression::UnaryMinus(Rc::new(child))
      },
    }
  }
}

// Type of the join between two relations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum JoinType {
  Inner,
  Left,
  Right,
  Full,
  Cross,
}

impl fmt::Display for JoinType {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      JoinType::Inner => write!(f, "Inner"),
      JoinType::Left => write!(f, "Left"),
      JoinType::Right => write!(f, "Right"),
      JoinType::Full => write!(f, "Full"),
      JoinType::Cross => write!(f, "Cross"),
    }
  }
}

// A single ORDER BY item. Null placement is always explicit: when the query does not specify
// NULLS FIRST / NULLS LAST, the parser applies the default (NULLs are the largest values,
// i.e. last for ASC and first for DESC).
#[derive(Clone, Debug, PartialEq)]
pub struct SortKey {
  pub expr: Rc<Expression>,
  pub ascending: bool,
  pub nulls_first: bool,
}

impl SortKey {
  pub fn new(expr: Expression, ascending: bool, nulls_first: bool) -> Self {
    Self { expr: Rc::new(expr), ascending, nulls_first }
  }

  // Writes the key as `<expression> ASC|DESC NULLS FIRST|LAST`.
  fn display(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    self.expr.display(f)?;
    write!(
      f,
      " {} NULLS {}",
      if self.ascending { "ASC" } else { "DESC" },
      if self.nulls_first { "FIRST" } else { "LAST" }
    )
  }
}

// Writes the sort keys separated by commas.
fn display_sort_keys(f: &mut fmt::Formatter<'_>, keys: &[SortKey]) -> fmt::Result {
  for (i, key) in keys.iter().enumerate() {
    if i > 0 {
      write!(f, ", ")?;
    }
    key.display(f)?;
  }
  Ok(())
}

// Writes `expressions` as a bracketed, comma-separated list.
fn display_expressions(f: &mut fmt::Formatter<'_>, expressions: &[Expression]) -> fmt::Result {
  write!(f, "[")?;
  for (i, expr) in expressions.iter().enumerate() {
    if i > 0 {
      write!(f, ", ")?;
    }
    expr.display(f)?;
  }
  write!(f, "]")
}

// Returns the output of a node that computes `expressions` into a new row, one column per
// expression. Parents must refer to these columns by position in that row (InputRef), not by
// the defining expression: the expression is only valid against the node's own input.
fn output_refs(
  expressions: &[Expression],
) -> Res<Vec<(Rc<ExpressionContext>, Expression)>> {
  let ctx = Rc::new(ExpressionContext::new(Vec::new()));
  let mut output = Vec::with_capacity(expressions.len());
  for (i, expr) in expressions.iter().enumerate() {
    output.push((
      ctx.clone(),
      Expression::InputRef(
        i,
        Rc::new(expr.name().to_string()),
        Rc::new(expr.data_type()?),
        expr.nullable()?,
      )
    ));
  }
  Ok(output)
}

// Returns whether the columns of the (left, right) side of a join can be NULL because of the join:
// the side that does not preserve its rows is padded with NULLs by an outer join.
pub fn join_nullability(join_type: JoinType) -> (bool, bool) {
  match join_type {
    JoinType::Inner | JoinType::Cross => (false, false),
    JoinType::Left => (false, true),
    JoinType::Right => (true, false),
    JoinType::Full => (true, true),
  }
}

// Returns the output of a join of two children with the given outputs. A column is referenced by
// its position in the joined row, the left columns first, and keeps the qualifier it has in its
// own side. Internal columns such as `_rowid_` are not part of a joined row.
pub fn join_output(
  join_type: JoinType,
  left: Vec<(Rc<ExpressionContext>, Expression)>,
  right: Vec<(Rc<ExpressionContext>, Expression)>,
) -> Res<Vec<(Rc<ExpressionContext>, Expression)>> {
  let (left_nullable, right_nullable) = join_nullability(join_type);
  let mut output = Vec::with_capacity(left.len() + right.len());
  for (columns, nullable) in [(left, left_nullable), (right, right_nullable)] {
    for (ctx, expr) in columns {
      if is_internal_column(&expr) {
        continue;
      }
      output.push((
        ctx,
        Expression::InputRef(
          output.len(),
          Rc::new(expr.name().to_string()),
          Rc::new(expr.data_type()?),
          expr.nullable()? || nullable,
        )
      ));
    }
  }
  Ok(output)
}

// Returns true if the expression is a reference to an internal pseudo-column such as `_rowid_`.
// Star expansion skips these columns, and a join leaves them out of its output: the schema of
// a physical child has only the user columns, which the joined row is made of.
pub fn is_internal_column(expr: &Expression) -> bool {
  match expr {
    Expression::ColumnRef(_, ref table_info, _, ref idx) => table_info.field_at(*idx).internal(),
    _ => false,
  }
}

// Returns the output of a local relation. Names and types come from the first row, analysis makes
// the types of all rows agree. A column is nullable if the value in any row is nullable.
fn local_relation_output_refs(
  rows: &[Vec<Expression>],
) -> Res<Vec<(Rc<ExpressionContext>, Expression)>> {
  let mut output = match rows.first() {
    Some(first) => output_refs(first)?,
    None => return Ok(Vec::new()),
  };

  for (i, (_, expr)) in output.iter_mut().enumerate() {
    if let Expression::InputRef(position, name, tpe, false) = expr {
      for row in rows {
        if row[i].nullable()? {
          *expr = Expression::InputRef(*position, name.clone(), tpe.clone(), true);
          break;
        }
      }
    }
  }

  Ok(output)
}

#[derive(Debug, PartialEq)]
pub enum LogicalPlan {
  // Groups the rows of the child. Outputs one row per group: the values of the grouping
  // expressions followed by the values of the aggregate functions. Without grouping expressions
  // the whole input is one group.
  Aggregate(
    Rc<Vec<Expression>> /* grouping expressions */,
    Rc<Vec<Expression>> /* aggregate functions */,
    Rc<LogicalPlan> /* child */,
  ),
  CreateSchema(Rc<String> /* schema name */),
  CreateTable(
    Rc<String> /* schema name */,
    Rc<String> /* table name */,
    Rc<Fields> /* table schema */,
  ),
  DeleteFrom(Rc<LogicalPlan> /* child */),
  DropSchema(Rc<SchemaInfo> /* schema info */, bool /* cascade */),
  DropTable(Rc<SchemaInfo> /* schema info */, Rc<RelationInfo> /* table info */),
  Explain(
    bool /* extended */,
    Rc<LogicalPlan> /* unresolved snapshot */,
    Rc<LogicalPlan> /* child */,
  ),
  Filter(Rc<Expression> /* filter expression */, Rc<LogicalPlan> /* child */),
  InsertInto(
    Rc<SchemaInfo> /* schema info */,
    Rc<RelationInfo> /* table info */,
    Rc<Vec<usize>> /* insert order of fields' positions, guaranteed to be non-empty and valid */,
    Rc<LogicalPlan> /* query */,
  ),
  // Joins the rows of two children. The output is the columns of the left child followed by the
  // columns of the right child. The condition is resolved against that output, None for CROSS.
  Join(
    JoinType /* join type */,
    Option<Rc<Expression>> /* join condition */,
    Rc<LogicalPlan> /* left child */,
    Rc<LogicalPlan> /* right child */,
  ),
  Limit(usize /* limit */, Rc<LogicalPlan> /* child */),
  LocalRelation(Rc<Vec<Vec<Expression>>> /* expressions */),
  Project(Rc<Vec<Expression>> /* expressions */, Rc<LogicalPlan> /* child */),
  Sort(Rc<Vec<SortKey>> /* sort keys */, Rc<LogicalPlan> /* child */),
  Subquery(Rc<String> /* alias */, Rc<LogicalPlan> /* child */),
  TableScan(
    Rc<SchemaInfo> /* schema info */,
    Rc<RelationInfo> /* table info */,
    Option<Rc<String>> /* alias */,
  ),
  UnresolvedAggregate(
    Rc<Vec<Expression>> /* grouping expressions, empty if there is no GROUP BY */,
    Rc<Vec<Expression>> /* output (select) expressions */,
    Option<Rc<Expression>> /* HAVING condition */,
    Rc<LogicalPlan> /* child */,
  ),
  UnresolvedCreateSchema(Rc<String> /* schema name */),
  UnresolvedCreateTable(
    Option<Rc<String>> /* schema name */,
    Rc<String> /* table name */,
    Rc<Fields> /* table schema/fields */,
  ),
  UnresolvedDeleteFrom(Rc<LogicalPlan> /* child */),
  UnresolvedDropSchema(Rc<String> /* schema name */, bool /* cascade */),
  UnresolvedDropTable(Option<Rc<String>> /* optional schema name */, Rc<String> /* table name */),
  UnresolvedExplain(
    bool /* extended */,
    Rc<LogicalPlan> /* snapshot */,
    Rc<LogicalPlan> /* child to resolve */,
  ),
  UnresolvedFilter(Rc<Expression> /* filter expression */, Rc<LogicalPlan> /* child */),
  UnresolvedInsertInto(
    Option<Rc<String>> /* optional schema name */,
    Rc<String> /* table name */,
    Rc<Vec<String>> /* columns */,
    Rc<LogicalPlan> /* query */,
  ),
  UnresolvedJoin(
    JoinType /* join type */,
    Option<Rc<Expression>> /* join condition, None for CROSS JOIN */,
    Rc<LogicalPlan> /* left child */,
    Rc<LogicalPlan> /* right child */,
  ),
  UnresolvedLimit(usize /* limit */, Rc<LogicalPlan> /* child */),
  UnresolvedLocalRelation(Rc<Vec<Vec<Expression>>> /* expressions */),
  UnresolvedProject(Rc<Vec<Expression>> /* expressions */, Rc<LogicalPlan> /* child */),
  UnresolvedDescribe(Option<Rc<String>> /* optional schema name */, Rc<String> /* table name */),
  UnresolvedShowSchemas,
  UnresolvedShowTables(Option<Rc<String>> /* schema */),
  UnresolvedSort(Rc<Vec<SortKey>> /* sort keys */, Rc<LogicalPlan> /* child */),
  UnresolvedSubquery(Option<Rc<String>> /* alias */, Rc<LogicalPlan> /* child */),
  UnresolvedTableScan(
    Option<Rc<String>> /* optional schema name */,
    Rc<String> /* table name */,
    Option<Rc<String>> /* alias */,
  ),
}

impl LogicalPlan {
  // Returns the list of output expressions available to parent nodes during analysis.
  // Used by analysis to resolve identifiers in expressions (e.g. column names in WHERE/SELECT)
  // against the columns produced by a child plan. Each entry carries an ExpressionContext
  // (the qualifier scope, e.g. schema.table or subquery alias) and the expression itself.
  // This is not the user-facing output schema — for that, see PhysicalPlan::schema().
  pub fn output(&self) -> Res<Vec<(Rc<ExpressionContext>, Expression)>> {
    match self {
      LogicalPlan::Aggregate(ref groups, ref aggregates, ref child) => {
        let mut output = output_refs(&[groups.as_slice(), aggregates.as_slice()].concat())?;
        // A grouping column stays reachable through the qualifier of the column: `t.a`.
        let child_output = child.output()?;
        for (i, group) in groups.iter().enumerate() {
          if let Some((ctx, _)) = child_output.iter().find(|(_, expr)| expr == group) {
            output[i].0 = ctx.clone();
          }
        }
        Ok(output)
      },
      LogicalPlan::CreateSchema(_) => Ok(Vec::new()),
      LogicalPlan::CreateTable(_, _, _) => Ok(Vec::new()),
      LogicalPlan::DeleteFrom(_) => Ok(Vec::new()),
      LogicalPlan::DropSchema(_, _) => Ok(Vec::new()),
      LogicalPlan::DropTable(_, _) => Ok(Vec::new()),
      LogicalPlan::Explain(_, _, _) => Ok(Vec::new()),
      LogicalPlan::Filter(_, ref child) => child.output(),
      LogicalPlan::InsertInto(_, _, _, _) => Ok(Vec::new()),
      LogicalPlan::Join(join_type, _, ref left, ref right) => {
        join_output(*join_type, left.output()?, right.output()?)
      },
      LogicalPlan::Limit(_, ref child) => child.output(),
      LogicalPlan::LocalRelation(ref expressions) => local_relation_output_refs(expressions),
      LogicalPlan::Project(ref expressions, _) => output_refs(expressions),
      // Sorting only reorders rows, the row layout is the child's.
      LogicalPlan::Sort(_, ref child) => child.output(),
      LogicalPlan::Subquery(ref alias, ref child) => {
        let ctx = Rc::new(ExpressionContext::new(vec![alias.to_string()]));
        let mut output = child.output()?;
        for i in 0..output.len() {
          output[i].0 = ctx.clone();
        }
        Ok(output)
      },
      LogicalPlan::TableScan(ref schema_info, ref table_info, ref alias) => {
        // An alias replaces the table name: `FROM x t` is referenced as `t.a`, not `x.a`.
        let origin = match alias {
          Some(name) => vec![name.to_string()],
          None => vec![
            schema_info.schema_name().to_string(),
            table_info.relation_name().to_string(),
          ],
        };
        let ctx = Rc::new(ExpressionContext::new(origin));
        let num_fields = table_info.num_fields();
        let mut expressions = Vec::new();
        for idx in 0..num_fields {
          expressions.push(
            (
              ctx.clone(),
              Expression::ColumnRef(schema_info.clone(), table_info.clone(), alias.clone(), idx)
            )
          );
        }
        Ok(expressions)
      },
      LogicalPlan::UnresolvedAggregate(_, _, _, _) => {
        Err(Error::SQLAnalysisError("UnresolvedAggregate".to_string()))
      },
      LogicalPlan::UnresolvedCreateSchema(_) => {
        Err(Error::SQLAnalysisError("UnresolvedCreateSchema".to_string()))
      },
      LogicalPlan::UnresolvedCreateTable(_, _, _) => {
        Err(Error::SQLAnalysisError("UnresolvedCreateTable".to_string()))
      },
      LogicalPlan::UnresolvedDeleteFrom(_) => {
        Err(Error::SQLAnalysisError("UnresolvedDeleteFrom".to_string()))
      },
      LogicalPlan::UnresolvedDropSchema(_, _) => {
        Err(Error::SQLAnalysisError("UnresolvedDropSchema".to_string()))
      },
      LogicalPlan::UnresolvedDropTable(_, _) => {
        Err(Error::SQLAnalysisError("UnresolvedDropTable".to_string()))
      },
      LogicalPlan::UnresolvedExplain(_, _, _) => {
        Err(Error::SQLAnalysisError("UnresolvedExplain".to_string()))
      },
      LogicalPlan::UnresolvedFilter(_, _) => {
        Err(Error::SQLAnalysisError("UnresolvedFilter".to_string()))
      },
      LogicalPlan::UnresolvedInsertInto(_, _, _, _) => {
        Err(Error::SQLAnalysisError("UnresolvedInsertInto".to_string()))
      },
      LogicalPlan::UnresolvedJoin(_, _, _, _) => {
        Err(Error::SQLAnalysisError("UnresolvedJoin".to_string()))
      },
      LogicalPlan::UnresolvedLimit(_, _) => {
        Err(Error::SQLAnalysisError("UnresolvedLimit".to_string()))
      },
      LogicalPlan::UnresolvedLocalRelation(_) => {
        Err(Error::SQLAnalysisError("UnresolvedLocalRelation".to_string()))
      },
      LogicalPlan::UnresolvedProject(_, _) => {
        Err(Error::SQLAnalysisError("UnresolvedProject".to_string()))
      },
      LogicalPlan::UnresolvedDescribe(_, _) => {
        Err(Error::SQLAnalysisError("UnresolvedDescribe".to_string()))
      },
      LogicalPlan::UnresolvedShowSchemas => {
        Err(Error::SQLAnalysisError("UnresolvedShowSchemas".to_string()))
      },
      LogicalPlan::UnresolvedShowTables(_) => {
        Err(Error::SQLAnalysisError("UnresolvedShowTables".to_string()))
      },
      LogicalPlan::UnresolvedSort(_, _) => {
        Err(Error::SQLAnalysisError("UnresolvedSort".to_string()))
      },
      LogicalPlan::UnresolvedSubquery(_, _) => {
        Err(Error::SQLAnalysisError("UnresolvedSubquery".to_string()))
      },
      LogicalPlan::UnresolvedTableScan(_, _, _) => {
        Err(Error::SQLAnalysisError("UnresolvedTableScan".to_string()))
      },
    }
  }
}

impl TreeNode<LogicalPlan> for LogicalPlan {
  #[inline]
  fn display(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      LogicalPlan::Aggregate(ref groups, ref aggregates, _) => {
        write!(f, "Aggregate(groups: ")?;
        display_expressions(f, groups)?;
        write!(f, ", aggregates: ")?;
        display_expressions(f, aggregates)?;
        write!(f, ")")
      },
      LogicalPlan::CreateSchema(ref schema_name) => write!(f, "CreateSchema({})", schema_name),
      LogicalPlan::CreateTable(ref schema_name, ref table_name, ref fields) => {
        write!(f, "CreateTable({}.{}, {})", schema_name, table_name, fields)
      },
      LogicalPlan::DeleteFrom(_) => write!(f, "DeleteFrom"),
      LogicalPlan::DropSchema(ref schema_info, cascade) => {
        write!(f, "DropSchema({}, {})", schema_info.schema_name(), cascade)
      },
      LogicalPlan::DropTable(ref schema_info, ref table_info) => {
        write!(f, "DropTable({}.{})", schema_info.schema_name(), table_info.relation_name())
      },
      LogicalPlan::Explain(extended, _, _) => write!(f, "Explain(extended: {})", extended),
      LogicalPlan::Filter(ref expression, _) => {
        write!(f, "Filter(")?;
        expression.display(f)?;
        write!(f, ")")
      },
      LogicalPlan::InsertInto(ref schema_info, ref table_info, _, _) => {
        write!(f, "InsertInto({}.{})", schema_info.schema_name(), table_info.relation_name())
      },
      LogicalPlan::Join(join_type, ref condition, _, _) => {
        write!(f, "Join({}", join_type)?;
        if let Some(condition) = condition {
          write!(f, ", ")?;
          condition.display(f)?;
        }
        write!(f, ")")
      },
      LogicalPlan::Limit(ref limit, _) => write!(f, "Limit({})", limit),
      LogicalPlan::LocalRelation(ref expressions) => {
        write!(f, "LocalRelation({} rows)", expressions.len())
      },
      LogicalPlan::Project(ref expressions, _) => {
        write!(f, "Project(")?;
        for i in 0..expressions.len() {
          if i > 0 {
            write!(f, ", ")?;
          }
          expressions[i].display(f)?;
        }
        write!(f, ")")
      },
      LogicalPlan::Sort(ref keys, _) => {
        write!(f, "Sort(")?;
        display_sort_keys(f, keys)?;
        write!(f, ")")
      },
      LogicalPlan::Subquery(ref alias, _) => write!(f, "Subquery({})", alias),
      LogicalPlan::TableScan(ref schema_info, ref table_info, ref alias) => {
        write!(
          f, "TableScan({}.{}, {:?})",
          schema_info.schema_name(),
          table_info.relation_name(),
          alias
        )
      },
      LogicalPlan::UnresolvedAggregate(_, _, _, _) => write!(f, "UnresolvedAggregate"),
      LogicalPlan::UnresolvedCreateSchema(_) => write!(f, "UnresolvedCreateSchema"),
      LogicalPlan::UnresolvedCreateTable(_, _, _) => write!(f, "UnresolvedCreateTable"),
      LogicalPlan::UnresolvedDeleteFrom(_) => write!(f, "UnresolvedDeleteFrom"),
      LogicalPlan::UnresolvedDropSchema(_, _) => write!(f, "UnresolvedDropSchema"),
      LogicalPlan::UnresolvedDropTable(_, _) => write!(f, "UnresolvedDropTable"),
      LogicalPlan::UnresolvedExplain(_, _, _) => write!(f, "UnresolvedExplain"),
      LogicalPlan::UnresolvedFilter(_, _) => write!(f, "UnresolvedFilter"),
      LogicalPlan::UnresolvedInsertInto(_, _, _, _) => write!(f, "UnresolvedInsertInto"),
      LogicalPlan::UnresolvedJoin(join_type, _, _, _) => {
        write!(f, "UnresolvedJoin({})", join_type)
      },
      LogicalPlan::UnresolvedLimit(_, _) => write!(f, "UnresolvedLimit"),
      LogicalPlan::UnresolvedLocalRelation(_) => write!(f, "UnresolvedLocalRelation"),
      LogicalPlan::UnresolvedProject(_, _) => write!(f, "UnresolvedProject"),
      LogicalPlan::UnresolvedDescribe(_, _) => write!(f, "UnresolvedDescribe"),
      LogicalPlan::UnresolvedShowSchemas => write!(f, "UnresolvedShowSchemas"),
      LogicalPlan::UnresolvedShowTables(_) => write!(f, "UnresolvedShowTables"),
      LogicalPlan::UnresolvedSort(_, _) => write!(f, "UnresolvedSort"),
      LogicalPlan::UnresolvedSubquery(_, _) => write!(f, "UnresolvedSubquery"),
      LogicalPlan::UnresolvedTableScan(_, _, _) => write!(f, "UnresolvedTableScan"),
    }
  }

  #[inline]
  fn as_ref(&self) -> &LogicalPlan {
    self
  }

  #[inline]
  fn children(&self) -> Vec<&LogicalPlan> {
    match self {
      LogicalPlan::Aggregate(_, _, ref child) => vec![child],
      LogicalPlan::CreateSchema(_) => Vec::new(),
      LogicalPlan::CreateTable(_, _, _) => Vec::new(),
      LogicalPlan::DeleteFrom(ref child) => vec![child],
      LogicalPlan::DropSchema(_, _) => Vec::new(),
      LogicalPlan::DropTable(_, _) => Vec::new(),
      LogicalPlan::Explain(_, _, ref child) => vec![child],
      LogicalPlan::Filter(_, ref child) => vec![child],
      LogicalPlan::InsertInto(_, _, _, ref query) => vec![query],
      LogicalPlan::Join(_, _, ref left, ref right) => vec![left, right],
      LogicalPlan::Limit(_, ref child) => vec![child],
      LogicalPlan::LocalRelation(_) => Vec::new(),
      LogicalPlan::Project(_, ref child) => vec![child],
      LogicalPlan::Sort(_, ref child) => vec![child],
      LogicalPlan::Subquery(_, ref child) => vec![child],
      LogicalPlan::TableScan(_, _, _) => Vec::new(),
      LogicalPlan::UnresolvedAggregate(_, _, _, ref child) => vec![child],
      LogicalPlan::UnresolvedCreateSchema(_) => Vec::new(),
      LogicalPlan::UnresolvedCreateTable(_, _, _) => Vec::new(),
      LogicalPlan::UnresolvedDeleteFrom(ref child) => vec![child],
      LogicalPlan::UnresolvedDropSchema(_, _) => Vec::new(),
      LogicalPlan::UnresolvedDropTable(_, _) => Vec::new(),
      LogicalPlan::UnresolvedExplain(_, _, ref child) => vec![child],
      LogicalPlan::UnresolvedFilter(_, ref child) => vec![child],
      LogicalPlan::UnresolvedInsertInto(_, _, _, ref query) => vec![query],
      LogicalPlan::UnresolvedJoin(_, _, ref left, ref right) => vec![left, right],
      LogicalPlan::UnresolvedLimit(_, ref child) => vec![child],
      LogicalPlan::UnresolvedLocalRelation(_) => Vec::new(),
      LogicalPlan::UnresolvedProject(_, ref child) => vec![child],
      LogicalPlan::UnresolvedDescribe(_, _) => Vec::new(),
      LogicalPlan::UnresolvedShowSchemas => Vec::new(),
      LogicalPlan::UnresolvedShowTables(_) => Vec::new(),
      LogicalPlan::UnresolvedSort(_, ref child) => vec![child],
      LogicalPlan::UnresolvedSubquery(_, ref child) => vec![child],
      LogicalPlan::UnresolvedTableScan(_, _, _) => Vec::new(),
    }
  }

  #[inline]
  fn copy(&self, mut children: Vec<LogicalPlan>) -> LogicalPlan {
    match self {
      LogicalPlan::Aggregate(ref groups, ref aggregates, _) => {
        let child = get_unary!("Aggregate", children);
        LogicalPlan::Aggregate(groups.clone(), aggregates.clone(), Rc::new(child))
      },
      LogicalPlan::CreateSchema(ref schema_name) => {
        LogicalPlan::CreateSchema(schema_name.clone())
      },
      LogicalPlan::CreateTable(ref schema_name, ref table_name, ref schema) => {
        LogicalPlan::CreateTable(schema_name.clone(), table_name.clone(), schema.clone())
      },
      LogicalPlan::DeleteFrom(_) => {
        let child = get_unary!("DeleteFrom", children);
        LogicalPlan::DeleteFrom(Rc::new(child))
      },
      LogicalPlan::DropSchema(ref schema_info, cascade) => {
        LogicalPlan::DropSchema(schema_info.clone(), *cascade)
      },
      LogicalPlan::DropTable(ref schema_info, ref table_info) => {
        LogicalPlan::DropTable(schema_info.clone(), table_info.clone())
      },
      LogicalPlan::Explain(extended, ref unresolved_child, _) => {
        let child = get_unary!("Explain", children);
        LogicalPlan::Explain(*extended, unresolved_child.clone(), Rc::new(child))
      },
      LogicalPlan::Filter(ref expression, _) => {
        let child = get_unary!("Filter", children);
        LogicalPlan::Filter(expression.clone(), Rc::new(child))
      },
      LogicalPlan::InsertInto(ref schema_info, ref table_info, ref cols, _) => {
        let child = get_unary!("InsertInto", children);
        LogicalPlan::InsertInto(
          schema_info.clone(),
          table_info.clone(),
          cols.clone(),
          Rc::new(child)
        )
      },
      LogicalPlan::Join(join_type, ref condition, _, _) => {
        let (left, right) = get_binary!("Join", children);
        LogicalPlan::Join(*join_type, condition.clone(), Rc::new(left), Rc::new(right))
      },
      LogicalPlan::Limit(limit, _) => {
        let child = get_unary!("Limit", children);
        LogicalPlan::Limit(*limit, Rc::new(child))
      },
      LogicalPlan::LocalRelation(ref expressions) => {
        LogicalPlan::LocalRelation(expressions.clone())
      },
      LogicalPlan::Project(ref expressions, _) => {
        let child = get_unary!("Project", children);
        LogicalPlan::Project(expressions.clone(), Rc::new(child))
      },
      LogicalPlan::Sort(ref keys, _) => {
        let child = get_unary!("Sort", children);
        LogicalPlan::Sort(keys.clone(), Rc::new(child))
      },
      LogicalPlan::Subquery(ref alias, _) => {
        let child = get_unary!("Subquery", children);
        LogicalPlan::Subquery(alias.clone(), Rc::new(child))
      },
      LogicalPlan::TableScan(ref schema_info, ref table_info, ref table_alias) => {
        LogicalPlan::TableScan(schema_info.clone(), table_info.clone(), table_alias.clone())
      },
      LogicalPlan::UnresolvedAggregate(ref groups, ref exprs, ref having, _) => {
        let child = get_unary!("UnresolvedAggregate", children);
        LogicalPlan::UnresolvedAggregate(
          groups.clone(),
          exprs.clone(),
          having.clone(),
          Rc::new(child)
        )
      },
      LogicalPlan::UnresolvedCreateSchema(ref schema_name) => {
        LogicalPlan::UnresolvedCreateSchema(schema_name.clone())
      },
      LogicalPlan::UnresolvedCreateTable(ref schema_name, ref table_name, ref fields) => {
        LogicalPlan::UnresolvedCreateTable(schema_name.clone(), table_name.clone(), fields.clone())
      },
      LogicalPlan::UnresolvedDeleteFrom(_) => {
        let child = get_unary!("UnresolvedDeleteFrom", children);
        LogicalPlan::UnresolvedDeleteFrom(Rc::new(child))
      }
      LogicalPlan::UnresolvedDropSchema(ref schema_name, cascade) => {
        LogicalPlan::UnresolvedDropSchema(schema_name.clone(), *cascade)
      },
      LogicalPlan::UnresolvedDropTable(ref schema_name, ref table_name) => {
        LogicalPlan::UnresolvedDropTable(schema_name.clone(), table_name.clone())
      },
      LogicalPlan::UnresolvedExplain(extended, ref snapshot, _) => {
        let child = get_unary!("UnresolvedExplain", children);
        LogicalPlan::UnresolvedExplain(*extended, snapshot.clone(), Rc::new(child))
      },
      LogicalPlan::UnresolvedFilter(ref expressions, _) => {
        let child = get_unary!("UnresolvedFilter", children);
        LogicalPlan::UnresolvedFilter(expressions.clone(), Rc::new(child))
      },
      LogicalPlan::UnresolvedInsertInto(ref schema_name, ref table_name, ref columns, _) => {
        let child = get_unary!("UnresolvedInsertInto", children);
        LogicalPlan::UnresolvedInsertInto(
          schema_name.clone(),
          table_name.clone(),
          columns.clone(),
          Rc::new(child)
        )
      },
      LogicalPlan::UnresolvedJoin(join_type, ref condition, _, _) => {
        let (left, right) = get_binary!("UnresolvedJoin", children);
        LogicalPlan::UnresolvedJoin(
          *join_type,
          condition.clone(),
          Rc::new(left),
          Rc::new(right)
        )
      },
      LogicalPlan::UnresolvedLimit(limit, _) => {
        let child = get_unary!("UnresolvedLimit", children);
        LogicalPlan::UnresolvedLimit(*limit, Rc::new(child))
      },
      LogicalPlan::UnresolvedLocalRelation(ref expressions) => {
        LogicalPlan::UnresolvedLocalRelation(expressions.clone())
      },
      LogicalPlan::UnresolvedProject(ref expressions, _) => {
        let child = get_unary!("UnresolvedProject", children);
        LogicalPlan::UnresolvedProject(expressions.clone(), Rc::new(child))
      },
      LogicalPlan::UnresolvedDescribe(ref schema, ref table) => {
        LogicalPlan::UnresolvedDescribe(schema.clone(), table.clone())
      },
      LogicalPlan::UnresolvedShowSchemas => LogicalPlan::UnresolvedShowSchemas,
      LogicalPlan::UnresolvedShowTables(ref schema_name) => {
        LogicalPlan::UnresolvedShowTables(schema_name.clone())
      },
      LogicalPlan::UnresolvedSort(ref keys, _) => {
        let child = get_unary!("UnresolvedSort", children);
        LogicalPlan::UnresolvedSort(keys.clone(), Rc::new(child))
      },
      LogicalPlan::UnresolvedSubquery(ref alias, _) => {
        let child = get_unary!("UnresolvedSubquery", children);
        LogicalPlan::UnresolvedSubquery(alias.clone(), Rc::new(child))
      },
      LogicalPlan::UnresolvedTableScan(ref schema_name, ref table_name, ref table_alias) => {
        LogicalPlan::UnresolvedTableScan(
          schema_name.clone(),
          table_name.clone(),
          table_alias.clone()
        )
      },
    }
  }
}

#[derive(Debug, PartialEq)]
pub enum PhysicalPlan {
  // See LogicalPlan::Aggregate.
  Aggregate(
    Rc<Vec<Expression>> /* grouping expressions */,
    Rc<Vec<Expression>> /* aggregate functions */,
    Rc<PhysicalPlan> /* child */,
  ),
  CreateSchema(Rc<String> /* schema name */),
  CreateTable(
    Rc<String> /* schema name */,
    Rc<String> /* table name */,
    Rc<Fields> /* table schema */,
  ),
  DeleteFrom(Rc<PhysicalPlan> /* child */),
  DropSchema(Rc<SchemaInfo> /* schema info */, bool /* cascade */),
  DropTable(Rc<SchemaInfo> /* schema info */, Rc<RelationInfo> /* table info */),
  Explain(
    bool,
    Rc<LogicalPlan> /* unresolved snapshot */,
    Rc<LogicalPlan> /* resolved snapshot */,
    Rc<PhysicalPlan> /* child */,
  ),
  Filter(Rc<Expression> /* filter expression */, Rc<PhysicalPlan> /* child */),
  InsertInto(
    Rc<SchemaInfo> /* schema info */,
    Rc<RelationInfo> /* table info */,
    Rc<Vec<usize>> /* col_positions */,
    Rc<PhysicalPlan> /* query */,
  ),
  // See LogicalPlan::Join. Compares every left row with every right row, the right child is read
  // into memory. Other join algorithms are separate nodes.
  NestedLoopJoin(
    JoinType /* join type */,
    Option<Rc<Expression>> /* join condition */,
    Rc<PhysicalPlan> /* left child */,
    Rc<PhysicalPlan> /* right child */,
  ),
  Limit(usize /* limit */, Rc<PhysicalPlan> /* child */),
  LocalRelation(Rc<Vec<Vec<Expression>>> /* expressions */),
  Project(Rc<Vec<Expression>> /* expressions */, Rc<PhysicalPlan> /* child */),
  Sort(Rc<Vec<SortKey>> /* sort keys */, Rc<PhysicalPlan> /* child */),
  SeqScan(Rc<SchemaInfo> /* schema info */, Rc<RelationInfo> /* table info */),
}

impl PhysicalPlan {
  // Returns the output schema of rows produced by this plan node.
  pub fn schema(&self) -> Res<Fields> {
    match self {
      PhysicalPlan::Aggregate(ref groups, ref aggregates, _) => {
        groups.iter().chain(aggregates.iter()).map(|expr| {
          Ok(Field::new(expr.name().to_string(), expr.data_type()?, expr.nullable()?))
        }).collect::<Res<Vec<_>>>().map(Fields::new)
      },
      PhysicalPlan::CreateSchema(_) => Ok(Fields::new(Vec::new())),
      PhysicalPlan::CreateTable(_, _, _) => Ok(Fields::new(Vec::new())),
      PhysicalPlan::DeleteFrom(_) => Ok(Fields::new(vec![
        Field::new("rows_affected".to_string(), Type::BIGINT, false),
      ])),
      PhysicalPlan::DropSchema(_, _) => Ok(Fields::new(Vec::new())),
      PhysicalPlan::DropTable(_, _) => Ok(Fields::new(Vec::new())),
      PhysicalPlan::InsertInto(_, _, _, _) => Ok(Fields::new(vec![
        Field::new("rows_affected".to_string(), Type::BIGINT, false),
      ])),
      PhysicalPlan::Explain(_, _, _, _) => Ok(Fields::new(vec![
        Field::new("plan".to_string(), Type::TEXT, false),
      ])),
      PhysicalPlan::Filter(_, ref child) => child.schema(),
      PhysicalPlan::NestedLoopJoin(join_type, _, ref left, ref right) => {
        let (left_nullable, right_nullable) = join_nullability(*join_type);
        let mut fields = Vec::new();
        for (child, nullable) in [(left, left_nullable), (right, right_nullable)] {
          for field in child.schema()?.get() {
            fields.push(
              Field::new(
                field.name().to_string(),
                field.data_type().clone(),
                field.nullable() || nullable
              )
            );
          }
        }
        Ok(Fields::new(fields))
      },
      PhysicalPlan::Limit(_, ref child) => child.schema(),
      PhysicalPlan::LocalRelation(ref expressions) => {
        if expressions.is_empty() {
          return Ok(Fields::new(Vec::new()));
        }
        // Analysis makes all rows homogeneous (same count and types), so names and types come
        // from the first row. A column is nullable if the value in any row is nullable.
        expressions[0].iter().enumerate().map(|(i, expr)| {
          let mut nullable = false;
          for row in expressions.iter() {
            nullable = nullable || row[i].nullable()?;
          }
          Ok(Field::new(expr.name().to_string(), expr.data_type()?, nullable))
        }).collect::<Res<Vec<_>>>().map(Fields::new)
      },
      PhysicalPlan::Project(ref exprs, _) => {
        exprs.iter().map(|expr| {
          Ok(Field::new(expr.name().to_string(), expr.data_type()?, expr.nullable()?))
        }).collect::<Res<Vec<_>>>().map(Fields::new)
      },
      PhysicalPlan::SeqScan(_, ref table_info) => Ok(table_info.relation_fields().clone()),
      PhysicalPlan::Sort(_, ref child) => child.schema(),
    }
  }
}

impl TreeNode<PhysicalPlan> for PhysicalPlan {
  #[inline]
  fn display(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      PhysicalPlan::Aggregate(ref groups, ref aggregates, _) => {
        write!(f, "Aggregate(groups: ")?;
        display_expressions(f, groups)?;
        write!(f, ", aggregates: ")?;
        display_expressions(f, aggregates)?;
        write!(f, ")")
      },
      PhysicalPlan::CreateSchema(ref schema_name) => write!(f, "CreateSchema({})", schema_name),
      PhysicalPlan::CreateTable(ref schema_name, ref table_name, ref fields) => {
        write!(f, "CreateTable({}.{}, {})", schema_name, table_name, fields)
      },
      PhysicalPlan::DeleteFrom(_) => write!(f, "DeleteFrom"),
      PhysicalPlan::DropSchema(ref schema_info, cascade) => {
        write!(f, "DropSchema({}, {})", schema_info.schema_name(), cascade)
      },
      PhysicalPlan::DropTable(ref schema_info, ref table_info) => {
        write!(f, "DropTable({}.{})", schema_info.schema_name(), table_info.relation_name())
      },
      PhysicalPlan::Explain(extended, _, _, _) => {
        write!(f, "Explain(extended: {})", extended)
      },
      PhysicalPlan::Filter(ref expression, _) => {
        write!(f, "Filter(")?;
        expression.display(f)?;
        write!(f, ")")
      },
      PhysicalPlan::InsertInto(ref schema_info, ref table_info, _, _) => {
        write!(f, "InsertInto({}.{})", schema_info.schema_name(), table_info.relation_name())
      },
      PhysicalPlan::NestedLoopJoin(join_type, ref condition, _, _) => {
        write!(f, "NestedLoopJoin({}", join_type)?;
        if let Some(condition) = condition {
          write!(f, ", ")?;
          condition.display(f)?;
        }
        write!(f, ")")
      },
      PhysicalPlan::Limit(ref limit, _) => write!(f, "Limit({})", limit),
      PhysicalPlan::LocalRelation(ref expressions) => {
        write!(f, "LocalRelation({} rows)", expressions.len())
      },
      PhysicalPlan::Project(ref expressions, _) => {
        write!(f, "Project(")?;
        for i in 0..expressions.len() {
          if i > 0 {
            write!(f, ", ")?;
          }
          expressions[i].display(f)?;
        }
        write!(f, ")")
      },
      PhysicalPlan::Sort(ref keys, _) => {
        write!(f, "Sort(")?;
        display_sort_keys(f, keys)?;
        write!(f, ")")
      },
      PhysicalPlan::SeqScan(ref schema_info, ref table_info) => {
        write!(f, "SeqScan({}.{})", schema_info.schema_name(), table_info.relation_name())
      },
    }
  }

  #[inline]
  fn as_ref(&self) -> &PhysicalPlan {
    self
  }

  #[inline]
  fn children(&self) -> Vec<&PhysicalPlan> {
    match self {
      PhysicalPlan::Aggregate(_, _, ref child) => vec![child],
      PhysicalPlan::CreateSchema(_) => Vec::new(),
      PhysicalPlan::CreateTable(_, _, _) => Vec::new(),
      PhysicalPlan::DeleteFrom(ref child) => vec![child],
      PhysicalPlan::DropSchema(_, _) => Vec::new(),
      PhysicalPlan::DropTable(_, _) => Vec::new(),
      PhysicalPlan::Explain(_, _, _, ref child) => vec![child],
      PhysicalPlan::Filter(_, ref child) => vec![child],
      PhysicalPlan::InsertInto(_, _, _, ref query) => vec![query],
      PhysicalPlan::NestedLoopJoin(_, _, ref left, ref right) => vec![left, right],
      PhysicalPlan::Limit(_, ref child) => vec![child],
      PhysicalPlan::LocalRelation(_) => Vec::new(),
      PhysicalPlan::Project(_, ref child) => vec![child],
      PhysicalPlan::SeqScan(_, _) => Vec::new(),
      PhysicalPlan::Sort(_, ref child) => vec![child],
    }
  }

  #[inline]
  fn copy(&self, mut children: Vec<PhysicalPlan>) -> PhysicalPlan {
    match self {
      PhysicalPlan::Aggregate(ref groups, ref aggregates, _) => {
        let child = get_unary!("Aggregate", children);
        PhysicalPlan::Aggregate(groups.clone(), aggregates.clone(), Rc::new(child))
      },
      PhysicalPlan::CreateSchema(ref schema_name) => {
        PhysicalPlan::CreateSchema(schema_name.clone())
      },
      PhysicalPlan::CreateTable(ref schema_name, ref table_name, ref schema) => {
        PhysicalPlan::CreateTable(schema_name.clone(), table_name.clone(), schema.clone())
      },
      PhysicalPlan::DeleteFrom(_) => {
        let child = get_unary!("DeleteFrom", children);
        PhysicalPlan::DeleteFrom(Rc::new(child))
      },
      PhysicalPlan::DropSchema(ref schema_info, cascade) => {
        PhysicalPlan::DropSchema(schema_info.clone(), *cascade)
      },
      PhysicalPlan::DropTable(ref schema_info, ref table_info) => {
        PhysicalPlan::DropTable(schema_info.clone(), table_info.clone())
      },
      PhysicalPlan::Explain(extended, ref unresolved_snapshot, ref resolved_snapshot, _) => {
        let child = get_unary!("Explain", children);
        PhysicalPlan::Explain(
          *extended,
          unresolved_snapshot.clone(),
          resolved_snapshot.clone(),
          Rc::new(child)
        )
      },
      PhysicalPlan::Filter(ref expression, _) => {
        let child = get_unary!("Filter", children);
        PhysicalPlan::Filter(expression.clone(), Rc::new(child))
      },
      PhysicalPlan::InsertInto(ref schema_info, ref table_info, ref cols, _) => {
        let child = get_unary!("InsertInto", children);
        PhysicalPlan::InsertInto(
          schema_info.clone(),
          table_info.clone(),
          cols.clone(),
          Rc::new(child)
        )
      },
      PhysicalPlan::NestedLoopJoin(join_type, ref condition, _, _) => {
        let (left, right) = get_binary!("Join", children);
        PhysicalPlan::NestedLoopJoin(*join_type, condition.clone(), Rc::new(left), Rc::new(right))
      },
      PhysicalPlan::Limit(limit, _) => {
        let child = get_unary!("Limit", children);
        PhysicalPlan::Limit(*limit, Rc::new(child))
      },
      PhysicalPlan::LocalRelation(ref expressions) => {
        PhysicalPlan::LocalRelation(expressions.clone())
      },
      PhysicalPlan::Project(ref expressions, _) => {
        let child = get_unary!("Project", children);
        PhysicalPlan::Project(expressions.clone(), Rc::new(child))
      },
      PhysicalPlan::SeqScan(ref schema_info, ref table_info) => {
        PhysicalPlan::SeqScan(schema_info.clone(), table_info.clone())
      },
      PhysicalPlan::Sort(ref keys, _) => {
        let child = get_unary!("Sort", children);
        PhysicalPlan::Sort(keys.clone(), Rc::new(child))
      },
    }
  }
}

//=========================
// Plan and Expression DSL
//=========================

pub mod dsl {
  use std::rc::Rc;
  use super::{Expression, Fields, LogicalPlan, SortKey, Type};
  pub use super::JoinType;

  // Expressions.

  pub fn agg(kind: super::AggregateKind, arg: Option<Expression>) -> Expression {
    Expression::AggregateFunction(kind, arg.map(Rc::new))
  }

  pub fn function(name: &str, args: Vec<Expression>) -> Expression {
    Expression::Function(Rc::new(name.to_string()), Rc::new(args))
  }

  pub fn input_ref(index: usize, name: &str, tpe: Type, nullable: bool) -> Expression {
    Expression::InputRef(index, Rc::new(name.to_string()), Rc::new(tpe), nullable)
  }

  pub fn qualified_identifier(parts: Vec<&str>, name: &str) -> Expression {
    Expression::Identifier(
      Rc::new(parts.into_iter().map(|x| x.to_string()).collect()),
      Rc::new(name.to_string())
    )
  }

  pub fn identifier(name: &str) -> Expression {
    qualified_identifier(Vec::new(), name)
  }

  pub fn boolean(value: bool) -> Expression {
    Expression::LiteralBool(value)
  }

  pub fn int(value: i32) -> Expression {
    Expression::LiteralInt(value)
  }

  pub fn bigint(value: i64) -> Expression {
    Expression::LiteralBigInt(value)
  }

  pub fn float(value: f32) -> Expression {
    Expression::LiteralFloat(value)
  }

  pub fn double(value: f64) -> Expression {
    Expression::LiteralDouble(value)
  }

  pub fn string(value: &str) -> Expression {
    Expression::LiteralString(Rc::new(format!("{}", value)))
  }

  pub fn null() -> Expression {
    Expression::Null
  }

  pub fn star() -> Expression {
    Expression::Star(Rc::new(Vec::new()))
  }

  pub fn qualified_star(parts: Vec<&str>) -> Expression {
    Expression::Star(Rc::new(parts.into_iter().map(|x| x.to_string()).collect()))
  }

  pub fn alias(child: Expression, name: &str) -> Expression {
    Expression::Alias(Rc::new(child), Rc::new(name.to_string()))
  }

  pub fn add(left: Expression, right: Expression) -> Expression {
    Expression::Add(Rc::new(left), Rc::new(right))
  }

  pub fn cast(expr: Expression, tpe: Type) -> Expression {
    Expression::Cast(Rc::new(expr), Rc::new(tpe))
  }

  pub fn subtract(left: Expression, right: Expression) -> Expression {
    Expression::Subtract(Rc::new(left), Rc::new(right))
  }

  pub fn multiply(left: Expression, right: Expression) -> Expression {
    Expression::Multiply(Rc::new(left), Rc::new(right))
  }

  pub fn divide(left: Expression, right: Expression) -> Expression {
    Expression::Divide(Rc::new(left), Rc::new(right))
  }

  pub fn _plus(child: Expression) -> Expression {
    Expression::UnaryPlus(Rc::new(child))
  }

  pub fn _minus(child: Expression) -> Expression {
    Expression::UnaryMinus(Rc::new(child))
  }

  pub fn equals(left: Expression, right: Expression) -> Expression {
    Expression::Equals(Rc::new(left), Rc::new(right))
  }

  pub fn less_than(left: Expression, right: Expression) -> Expression {
    Expression::LessThan(Rc::new(left), Rc::new(right))
  }

  pub fn greater_than(left: Expression, right: Expression) -> Expression {
    Expression::GreaterThan(Rc::new(left), Rc::new(right))
  }

  pub fn and(left: Expression, right: Expression) -> Expression {
    Expression::And(Rc::new(left), Rc::new(right))
  }

  pub fn or(left: Expression, right: Expression) -> Expression {
    Expression::Or(Rc::new(left), Rc::new(right))
  }

  pub fn concat(left: Expression, right: Expression) -> Expression {
    Expression::Concat(Rc::new(left), Rc::new(right))
  }

  pub fn is_null(child: Expression) -> Expression {
    Expression::IsNull(Rc::new(child))
  }

  pub fn is_not_null(child: Expression) -> Expression {
    Expression::IsNotNull(Rc::new(child))
  }

  pub fn not(child: Expression) -> Expression {
    Expression::Not(Rc::new(child))
  }

  pub fn not_equals(left: Expression, right: Expression) -> Expression {
    Expression::NotEquals(Rc::new(left), Rc::new(right))
  }

  pub fn case_when(
    pairs: Vec<(Expression, Expression)>,
    else_expr: Option<Expression>,
  ) -> Expression {
    Expression::CaseWhen(
      Rc::new(pairs.into_iter().map(|(w, t)| (Rc::new(w), Rc::new(t))).collect()),
      else_expr.map(|e| Rc::new(e)),
    )
  }

  pub fn less_than_equals(left: Expression, right: Expression) -> Expression {
    Expression::LessThanEquals(Rc::new(left), Rc::new(right))
  }

  pub fn greater_than_equals(left: Expression, right: Expression) -> Expression {
    Expression::GreaterThanEquals(Rc::new(left), Rc::new(right))
  }

  // LogicalPlan nodes.

  pub fn aggregate(
    groups: Vec<Expression>,
    expressions: Vec<Expression>,
    child: LogicalPlan
  ) -> LogicalPlan {
    LogicalPlan::UnresolvedAggregate(Rc::new(groups), Rc::new(expressions), None, Rc::new(child))
  }

  pub fn aggregate_node(
    groups: Vec<Expression>,
    aggregates: Vec<Expression>,
    child: LogicalPlan
  ) -> LogicalPlan {
    LogicalPlan::Aggregate(Rc::new(groups), Rc::new(aggregates), Rc::new(child))
  }

  pub fn aggregate_having(
    groups: Vec<Expression>,
    expressions: Vec<Expression>,
    having: Expression,
    child: LogicalPlan
  ) -> LogicalPlan {
    LogicalPlan::UnresolvedAggregate(
      Rc::new(groups),
      Rc::new(expressions),
      Some(Rc::new(having)),
      Rc::new(child)
    )
  }

  pub fn join(
    join_type: JoinType,
    condition: Option<Expression>,
    left: LogicalPlan,
    right: LogicalPlan
  ) -> LogicalPlan {
    LogicalPlan::UnresolvedJoin(
      join_type,
      condition.map(Rc::new),
      Rc::new(left),
      Rc::new(right)
    )
  }

  pub fn join_node(
    join_type: JoinType,
    condition: Option<Expression>,
    left: LogicalPlan,
    right: LogicalPlan
  ) -> LogicalPlan {
    LogicalPlan::Join(join_type, condition.map(Rc::new), Rc::new(left), Rc::new(right))
  }

  pub fn sort(keys: Vec<SortKey>, child: LogicalPlan) -> LogicalPlan {
    LogicalPlan::UnresolvedSort(Rc::new(keys), Rc::new(child))
  }

  pub fn sort_key(expr: Expression, ascending: bool, nulls_first: bool) -> SortKey {
    SortKey::new(expr, ascending, nulls_first)
  }

  pub fn create_schema(schema: &str) -> LogicalPlan {
    LogicalPlan::UnresolvedCreateSchema(Rc::new(schema.to_string()))
  }

  pub fn create_table(schema: Option<&str>, table: &str, fields: Fields) -> LogicalPlan {
    LogicalPlan::UnresolvedCreateTable(
      schema.map(|x| Rc::new(x.to_string())),
      Rc::new(table.to_string()),
      Rc::new(fields)
    )
  }

  pub fn delete_from(child: LogicalPlan) -> LogicalPlan {
    LogicalPlan::UnresolvedDeleteFrom(Rc::new(child))
  }

  pub fn drop_schema(schema: &str, is_cascade: bool) -> LogicalPlan {
    LogicalPlan::UnresolvedDropSchema(Rc::new(schema.to_string()), is_cascade)
  }

  pub fn drop_table(schema: Option<&str>, table: &str) -> LogicalPlan {
    LogicalPlan::UnresolvedDropTable(
      schema.map(|x| Rc::new(x.to_string())),
      Rc::new(table.to_string())
    )
  }

  // Returns a local relation with a single row that has no columns.
  pub fn empty() -> LogicalPlan {
    LogicalPlan::UnresolvedLocalRelation(Rc::new(vec![vec![]]))
  }

  pub fn filter(expression: Expression, child: LogicalPlan) -> LogicalPlan {
    LogicalPlan::UnresolvedFilter(Rc::new(expression), Rc::new(child))
  }

  pub fn from(schema: Option<&str>, table: &str, alias: Option<&str>) -> LogicalPlan {
    LogicalPlan::UnresolvedTableScan(
      schema.map(|x| Rc::new(x.to_string())),
      Rc::new(table.to_string()),
      alias.map(|x| Rc::new(x.to_string()))
    )
  }

  pub fn insert_into_values(
    schema: Option<&str>,
    table: &str,
    cols: Vec<String>,
    expr: Vec<Vec<Expression>>
  ) -> LogicalPlan {
    insert_into_select(schema, table, cols, LogicalPlan::UnresolvedLocalRelation(Rc::new(expr)))
  }

  pub fn insert_into_select(
    schema: Option<&str>,
    table: &str,
    cols: Vec<String>,
    query: LogicalPlan
  ) -> LogicalPlan {
    LogicalPlan::UnresolvedInsertInto(
      schema.map(|x| Rc::new(x.to_string())),
      Rc::new(table.to_string()),
      Rc::new(cols),
      Rc::new(query)
    )
  }

  pub fn limit(value: usize, child: LogicalPlan) -> LogicalPlan {
    LogicalPlan::UnresolvedLimit(value, Rc::new(child))
  }

  pub fn local(expressions: Vec<Expression>) -> LogicalPlan {
    LogicalPlan::UnresolvedLocalRelation(Rc::new(vec![expressions]))
  }

  pub fn project(expressions: Vec<Expression>, child: LogicalPlan) -> LogicalPlan {
    LogicalPlan::UnresolvedProject(Rc::new(expressions), Rc::new(child))
  }

  // SELECT without FROM.
  pub fn select(expressions: Vec<Expression>) -> LogicalPlan {
    project(expressions, empty())
  }

  pub fn subquery(child: LogicalPlan, alias: Option<&str>) -> LogicalPlan {
    LogicalPlan::UnresolvedSubquery(alias.map(|x| Rc::new(x.to_string())), Rc::new(child))
  }
}

#[cfg(test)]
pub mod tests {
  use super::*;
  use super::dsl::*;
  use crate::sql::trees;

  #[test]
  fn test_plan_expression_type_promotion() {
    assert_eq!(
      Expression::Alias(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new("foo".to_string())
      ).data_type(),
      Ok(Type::INT)
    );
    assert_eq!(
      Expression::Add(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Expression::LiteralBigInt(2)),
      ).data_type(),
      Ok(Type::BIGINT)
    );
    assert_eq!(
      Expression::And(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Expression::LiteralInt(2)),
      ).data_type(),
      Ok(Type::BOOL)
    );

    // §3.3: Integer division stays integer.
    assert_eq!(
      Expression::Divide(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Expression::LiteralInt(2)),
      ).data_type(),
      Ok(Type::INT)
    );
    assert_eq!(
      Expression::Divide(
        Rc::new(Expression::LiteralBigInt(1)),
        Rc::new(Expression::LiteralInt(2)),
      ).data_type(),
      Ok(Type::BIGINT)
    );
    assert_eq!(
      Expression::Divide(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Expression::LiteralBigInt(2)),
      ).data_type(),
      Ok(Type::BIGINT)
    );
    assert_eq!(
      Expression::Divide(
        Rc::new(Expression::LiteralBigInt(1)),
        Rc::new(Expression::LiteralBigInt(2)),
      ).data_type(),
      Ok(Type::BIGINT)
    );
    assert_eq!(
      Expression::Divide(
        Rc::new(Expression::LiteralFloat(1.0)),
        Rc::new(Expression::LiteralInt(2)),
      ).data_type(),
      Ok(Type::FLOAT)
    );
    assert_eq!(
      Expression::Divide(
        Rc::new(Expression::LiteralDouble(1.0)),
        Rc::new(Expression::LiteralInt(2)),
      ).data_type(),
      Ok(Type::DOUBLE)
    );
    assert_eq!(
      Expression::Cast(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Type::BIGINT),
      ).data_type(),
      Ok(Type::BIGINT)
    );
    assert_eq!(
      Expression::Equals(Rc::new(Expression::Null), Rc::new(Expression::Null)).data_type(),
      Ok(Type::BOOL)
    );
    assert_eq!(
      Expression::GreaterThan(Rc::new(Expression::Null), Rc::new(Expression::Null)).data_type(),
      Ok(Type::BOOL)
    );
    assert_eq!(
      Expression::GreaterThanEquals(
        Rc::new(Expression::Null),
        Rc::new(Expression::Null)
      ).data_type(),
      Ok(Type::BOOL)
    );
    assert_eq!(
      Expression::Identifier(
        Rc::new(vec!["foo".to_string()]),
        Rc::new("bar".to_string())
      ).data_type(),
      Err(
        Error::SQLAnalysisExpressionError(
          "Identifier foo.bar does not have a data type".to_string()
        )
      )
    );
    assert_eq!(
      Expression::Identifier(Rc::new(Vec::new()), Rc::new("bar".to_string())).data_type(),
      Err(
        Error::SQLAnalysisExpressionError(
          "Identifier bar does not have a data type".to_string()
        )
      )
    );
    assert_eq!(
      Expression::LessThan(Rc::new(Expression::Null), Rc::new(Expression::Null)).data_type(),
      Ok(Type::BOOL)
    );
    assert_eq!(
      Expression::LessThanEquals(Rc::new(Expression::Null), Rc::new(Expression::Null)).data_type(),
      Ok(Type::BOOL)
    );
    assert_eq!(Expression::LiteralBool(true).data_type(), Ok(Type::BOOL));
    assert_eq!(Expression::LiteralInt(1i32).data_type(), Ok(Type::INT));
    assert_eq!(Expression::LiteralBigInt(1i64).data_type(), Ok(Type::BIGINT));
    assert_eq!(Expression::LiteralFloat(1f32).data_type(), Ok(Type::FLOAT));
    assert_eq!(Expression::LiteralDouble(1f64).data_type(), Ok(Type::DOUBLE));
    assert_eq!(Expression::LiteralString(Rc::new("foo".to_string())).data_type(), Ok(Type::TEXT));
    assert_eq!(
      Expression::Multiply(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Expression::LiteralFloat(1f32)),
      ).data_type(),
      Ok(Type::FLOAT)
    );
    assert_eq!(Expression::Null.data_type(), Ok(Type::NULL));

    // §3.2: NULL op T infers type T; NULL op NULL infers NULL.
    assert_eq!(
      Expression::Add(Rc::new(Expression::Null), Rc::new(Expression::LiteralInt(1))).data_type(),
      Ok(Type::INT)
    );
    assert_eq!(
      Expression::Add(
        Rc::new(Expression::LiteralDouble(1.0)), Rc::new(Expression::Null)
      ).data_type(),
      Ok(Type::DOUBLE)
    );
    assert_eq!(
      Expression::Add(Rc::new(Expression::Null), Rc::new(Expression::Null)).data_type(),
      Ok(Type::NULL)
    );
    assert_eq!(
      Expression::Divide(
        Rc::new(Expression::Null), Rc::new(Expression::LiteralBigInt(1))
      ).data_type(),
      Ok(Type::BIGINT)
    );

    // §3.4 / §8.2: Non-numeric operands in arithmetic are a type error.
    assert_eq!(
      Expression::Add(
        Rc::new(Expression::LiteralDouble(1.0)),
        Rc::new(Expression::LiteralString(Rc::new("x".to_string()))),
      ).data_type(),
      Err(Error::SQLAnalysisExpressionError(
        "Cannot reconcile data types DOUBLE and TEXT".to_string()
      ))
    );
    assert_eq!(
      Expression::Multiply(
        Rc::new(Expression::LiteralFloat(1.0)),
        Rc::new(Expression::LiteralBool(true)),
      ).data_type(),
      Err(Error::SQLAnalysisExpressionError(
        "Cannot reconcile data types FLOAT and BOOL".to_string()
      ))
    );
    assert_eq!(
      Expression::Or(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Expression::LiteralInt(2)),
      ).data_type(),
      Ok(Type::BOOL)
    );
    assert_eq!(
      Expression::Star(Rc::new(vec!["foo".to_string()])).data_type(),
      Err(
        Error::SQLAnalysisExpressionError(
          "Star expression foo.* does not have a data type".to_string()
        )
      )
    );
    assert_eq!(
      Expression::Star(Rc::new(Vec::new())).data_type(),
      Err(
        Error::SQLAnalysisExpressionError(
          "Star expression * does not have a data type".to_string()
        )
      )
    );
    assert_eq!(
      Expression::Subtract(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Expression::LiteralDouble(2f64)),
      ).data_type(),
      Ok(Type::DOUBLE)
    );
    assert_eq!(
      Expression::UnaryPlus(Rc::new(Expression::LiteralInt(1))).data_type(),
      Ok(Type::INT)
    );
    assert_eq!(
      Expression::UnaryMinus(Rc::new(Expression::LiteralFloat(1.1))).data_type(),
      Ok(Type::FLOAT)
    );
    assert_eq!(
      Expression::Concat(
        Rc::new(Expression::LiteralString(Rc::new("a".to_string()))),
        Rc::new(Expression::LiteralString(Rc::new("b".to_string()))),
      ).data_type(),
      Ok(Type::TEXT)
    );
    assert_eq!(Expression::IsNull(Rc::new(Expression::Null)).data_type(), Ok(Type::BOOL));
    assert_eq!(Expression::IsNotNull(Rc::new(Expression::Null)).data_type(), Ok(Type::BOOL));
    assert_eq!(Expression::Not(Rc::new(Expression::LiteralBool(true))).data_type(), Ok(Type::BOOL));
    assert_eq!(
      Expression::NotEquals(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Expression::LiteralInt(2)),
      ).data_type(),
      Ok(Type::BOOL)
    );

    // CaseWhen: result type is the widest THEN/ELSE branch type.
    // Single THEN, no ELSE.
    assert_eq!(
      dsl::case_when(
        vec![(Expression::LiteralBool(true), Expression::LiteralInt(1))],
        None,
      ).data_type(),
      Ok(Type::INT)
    );
    // THEN branches of different numeric types widen to the widest.
    assert_eq!(
      dsl::case_when(
        vec![
          (Expression::LiteralBool(true), Expression::LiteralInt(1)),
          (Expression::LiteralBool(false), Expression::LiteralDouble(2.0)),
        ],
        None,
      ).data_type(),
      Ok(Type::DOUBLE)
    );
    // ELSE narrows result type when THEN is NULL.
    assert_eq!(
      dsl::case_when(
        vec![(Expression::LiteralBool(true), Expression::Null)],
        Some(Expression::LiteralBigInt(99)),
      ).data_type(),
      Ok(Type::BIGINT)
    );
    // All NULL branches → NULL.
    assert_eq!(
      dsl::case_when(vec![(Expression::LiteralBool(true), Expression::Null)], None).data_type(),
      Ok(Type::NULL)
    );
    // Incompatible branch types (TEXT vs INT) → error.
    assert!(
      dsl::case_when(
        vec![
          (Expression::LiteralBool(true), Expression::LiteralInt(1)),
          (
            Expression::LiteralBool(false),
            Expression::LiteralString(Rc::new("x".to_string())),
          ),
        ],
        None,
      ).data_type().is_err()
    );
  }

  #[test]
  fn test_plan_expression_nullable() {
    // Literals: never nullable.
    assert_eq!(Expression::LiteralBool(true).nullable(), Ok(false));
    assert_eq!(Expression::LiteralInt(1).nullable(), Ok(false));
    assert_eq!(Expression::LiteralBigInt(1).nullable(), Ok(false));
    assert_eq!(Expression::LiteralFloat(1.0).nullable(), Ok(false));
    assert_eq!(Expression::LiteralDouble(1.0).nullable(), Ok(false));
    assert_eq!(Expression::LiteralString(Rc::new("a".to_string())).nullable(), Ok(false));
    // NULL literal: always nullable.
    assert_eq!(Expression::Null.nullable(), Ok(true));

    // Unary: propagates child.
    assert_eq!(Expression::UnaryMinus(Rc::new(Expression::LiteralInt(1))).nullable(), Ok(false));
    assert_eq!(Expression::UnaryMinus(Rc::new(Expression::Null)).nullable(), Ok(true));
    assert_eq!(Expression::UnaryPlus(Rc::new(Expression::LiteralInt(1))).nullable(), Ok(false));
    assert_eq!(Expression::Not(Rc::new(Expression::LiteralBool(true))).nullable(), Ok(false));
    assert_eq!(Expression::Not(Rc::new(Expression::Null)).nullable(), Ok(true));

    // Arithmetic: nullable if either side is.
    assert_eq!(
      Expression::Add(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Expression::LiteralInt(2)),
      ).nullable(),
      Ok(false)
    );
    assert_eq!(
      Expression::Add(
        Rc::new(Expression::Null),
        Rc::new(Expression::LiteralInt(2)),
      ).nullable(),
      Ok(true)
    );
    assert_eq!(
      Expression::Subtract(Rc::new(Expression::Null), Rc::new(Expression::Null)).nullable(),
      Ok(true)
    );
    assert_eq!(
      Expression::Multiply(
        Rc::new(Expression::LiteralInt(1)), Rc::new(Expression::Null)
      ).nullable(),
      Ok(true)
    );
    assert_eq!(
      Expression::Divide(
        Rc::new(Expression::LiteralInt(1)), Rc::new(Expression::LiteralInt(2))
      ).nullable(),
      Ok(false)
    );

    // Comparisons: nullable if either operand is nullable.
    assert_eq!(
      Expression::Equals(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Expression::LiteralInt(2)),
      ).nullable(),
      Ok(false)
    );
    assert_eq!(
      Expression::Equals(
        Rc::new(Expression::Null),
        Rc::new(Expression::LiteralInt(2)),
      ).nullable(),
      Ok(true)
    );
    assert_eq!(
      Expression::NotEquals(
        Rc::new(Expression::Null),
        Rc::new(Expression::LiteralInt(1)),
      ).nullable(),
      Ok(true)
    );
    assert_eq!(
      Expression::NotEquals(
        Rc::new(Expression::LiteralInt(1)),
        Rc::new(Expression::LiteralInt(2)),
      ).nullable(),
      Ok(false)
    );
    assert_eq!(
      Expression::LessThan(Rc::new(Expression::Null), Rc::new(Expression::Null)).nullable(),
      Ok(true)
    );
    assert_eq!(
      Expression::GreaterThan(
        Rc::new(Expression::LiteralInt(1)), Rc::new(Expression::LiteralInt(2))
      ).nullable(),
      Ok(false)
    );

    // Logical: nullable if either operand is.
    assert_eq!(
      Expression::And(
        Rc::new(Expression::LiteralBool(true)),
        Rc::new(Expression::LiteralBool(false)),
      ).nullable(),
      Ok(false)
    );
    assert_eq!(
      Expression::And(
        Rc::new(Expression::Null),
        Rc::new(Expression::LiteralBool(false)),
      ).nullable(),
      Ok(true)
    );
    assert_eq!(
      Expression::Or(
        Rc::new(Expression::Null),
        Rc::new(Expression::LiteralBool(true)),
      ).nullable(),
      Ok(true)
    );
    assert_eq!(
      Expression::Or(
        Rc::new(Expression::LiteralBool(false)),
        Rc::new(Expression::LiteralBool(true)),
      ).nullable(),
      Ok(false)
    );

    // IS NULL / IS NOT NULL: always non-nullable regardless of input.
    assert_eq!(Expression::IsNull(Rc::new(Expression::Null)).nullable(), Ok(false));
    assert_eq!(Expression::IsNull(Rc::new(Expression::LiteralInt(1))).nullable(), Ok(false));
    assert_eq!(Expression::IsNotNull(Rc::new(Expression::Null)).nullable(), Ok(false));
    assert_eq!(Expression::IsNotNull(Rc::new(Expression::LiteralInt(1))).nullable(), Ok(false));

    // Concat: propagates nullability.
    assert_eq!(
      Expression::Concat(
        Rc::new(Expression::LiteralString(Rc::new("a".to_string()))),
        Rc::new(Expression::LiteralString(Rc::new("b".to_string()))),
      ).nullable(),
      Ok(false)
    );
    assert_eq!(
      Expression::Concat(
        Rc::new(Expression::Null),
        Rc::new(Expression::LiteralString(Rc::new("b".to_string()))),
      ).nullable(),
      Ok(true)
    );

    // Alias and Cast preserve child nullability.
    assert_eq!(
      Expression::Alias(Rc::new(Expression::Null), Rc::new("x".to_string())).nullable(),
      Ok(true)
    );
    assert_eq!(
      Expression::Alias(Rc::new(Expression::LiteralInt(1)), Rc::new("x".to_string())).nullable(),
      Ok(false)
    );
    assert_eq!(
      Expression::Cast(Rc::new(Expression::Null), Rc::new(Type::INT)).nullable(),
      Ok(true)
    );
    assert_eq!(
      Expression::Cast(Rc::new(Expression::LiteralInt(1)), Rc::new(Type::BIGINT)).nullable(),
      Ok(false)
    );
  }

  #[test]
  fn test_plan_expression_copy() {
    use crate::sql::trees;

    // Verify that copy() correctly rebuilds each new expression type.
    // We use transform_up with a no-op rule which exercises copy() on every node.
    struct NoopRule;
    impl trees::Rule<Expression> for NoopRule {
      fn apply(&self, _: &Expression) -> crate::common::error::Res<Option<Expression>> {
        Ok(None)
      }
    }

    let exprs = vec![
      concat(string("a"), string("b")),
      is_null(int(1)),
      is_not_null(null()),
      not(boolean(true)),
      not_equals(int(1), int(2)),
    ];

    for expr in exprs {
      let result = trees::transform_up(&expr, &NoopRule).unwrap();
      assert_eq!(result, expr);
    }
  }

  #[test]
  fn test_plan_can_cast() {
    // Identity: T → T is always valid.
    assert!(can_cast(&Type::NULL, &Type::NULL));
    assert!(can_cast(&Type::BOOL, &Type::BOOL));
    assert!(can_cast(&Type::INT, &Type::INT));
    assert!(can_cast(&Type::BIGINT, &Type::BIGINT));
    assert!(can_cast(&Type::FLOAT, &Type::FLOAT));
    assert!(can_cast(&Type::DOUBLE, &Type::DOUBLE));
    assert!(can_cast(&Type::TEXT, &Type::TEXT));

    // §4.1 Widening: always succeed at runtime.
    assert!(can_cast(&Type::NULL, &Type::BOOL));
    assert!(can_cast(&Type::NULL, &Type::INT));
    assert!(can_cast(&Type::NULL, &Type::BIGINT));
    assert!(can_cast(&Type::NULL, &Type::FLOAT));
    assert!(can_cast(&Type::NULL, &Type::DOUBLE));
    assert!(can_cast(&Type::NULL, &Type::TEXT));
    assert!(can_cast(&Type::INT, &Type::BIGINT));
    assert!(can_cast(&Type::INT, &Type::FLOAT));
    assert!(can_cast(&Type::INT, &Type::DOUBLE));
    assert!(can_cast(&Type::INT, &Type::TEXT));
    assert!(can_cast(&Type::BIGINT, &Type::FLOAT));
    assert!(can_cast(&Type::BIGINT, &Type::DOUBLE));
    assert!(can_cast(&Type::BIGINT, &Type::TEXT));
    assert!(can_cast(&Type::FLOAT, &Type::DOUBLE));
    assert!(can_cast(&Type::FLOAT, &Type::TEXT));
    assert!(can_cast(&Type::DOUBLE, &Type::TEXT));
    assert!(can_cast(&Type::BOOL, &Type::TEXT));

    // §4.2 Narrowing: validated at analysis, may fail at runtime.
    assert!(can_cast(&Type::BIGINT, &Type::INT));
    assert!(can_cast(&Type::DOUBLE, &Type::FLOAT));
    assert!(can_cast(&Type::DOUBLE, &Type::BIGINT));
    assert!(can_cast(&Type::DOUBLE, &Type::INT));
    assert!(can_cast(&Type::FLOAT, &Type::BIGINT));
    assert!(can_cast(&Type::FLOAT, &Type::INT));
    assert!(can_cast(&Type::TEXT, &Type::INT));
    assert!(can_cast(&Type::TEXT, &Type::BIGINT));
    assert!(can_cast(&Type::TEXT, &Type::FLOAT));
    assert!(can_cast(&Type::TEXT, &Type::DOUBLE));
    assert!(can_cast(&Type::TEXT, &Type::BOOL));

    // §4.3 Invalid: rejected at analysis time.
    assert!(!can_cast(&Type::BOOL, &Type::INT));
    assert!(!can_cast(&Type::BOOL, &Type::BIGINT));
    assert!(!can_cast(&Type::BOOL, &Type::FLOAT));
    assert!(!can_cast(&Type::BOOL, &Type::DOUBLE));
    assert!(!can_cast(&Type::BOOL, &Type::NULL));
    assert!(!can_cast(&Type::INT, &Type::BOOL));
    assert!(!can_cast(&Type::BIGINT, &Type::BOOL));
    assert!(!can_cast(&Type::FLOAT, &Type::BOOL));
    assert!(!can_cast(&Type::DOUBLE, &Type::BOOL));
    assert!(!can_cast(&Type::TEXT, &Type::NULL));
    assert!(!can_cast(&Type::INT, &Type::NULL));
    assert!(!can_cast(&Type::BIGINT, &Type::NULL));
    assert!(!can_cast(&Type::FLOAT, &Type::NULL));
    assert!(!can_cast(&Type::DOUBLE, &Type::NULL));
  }

  #[test]
  fn test_plan_can_numeric_and_null_downcast() {
    // Identity.
    assert!(can_numeric_and_null_downcast(&Type::INT, &Type::INT));
    assert!(can_numeric_and_null_downcast(&Type::BIGINT, &Type::BIGINT));
    assert!(can_numeric_and_null_downcast(&Type::FLOAT, &Type::FLOAT));
    assert!(can_numeric_and_null_downcast(&Type::DOUBLE, &Type::DOUBLE));
    assert!(can_numeric_and_null_downcast(&Type::NULL, &Type::NULL));

    // Numeric narrowing.
    assert!(can_numeric_and_null_downcast(&Type::BIGINT, &Type::INT));
    assert!(can_numeric_and_null_downcast(&Type::DOUBLE, &Type::FLOAT));
    assert!(can_numeric_and_null_downcast(&Type::DOUBLE, &Type::BIGINT));
    assert!(can_numeric_and_null_downcast(&Type::DOUBLE, &Type::INT));
    assert!(can_numeric_and_null_downcast(&Type::FLOAT, &Type::BIGINT));
    assert!(can_numeric_and_null_downcast(&Type::FLOAT, &Type::INT));

    // Widening not allowed.
    assert!(!can_numeric_and_null_downcast(&Type::INT, &Type::BIGINT));
    assert!(!can_numeric_and_null_downcast(&Type::INT, &Type::FLOAT));
    assert!(!can_numeric_and_null_downcast(&Type::INT, &Type::DOUBLE));
    assert!(!can_numeric_and_null_downcast(&Type::FLOAT, &Type::DOUBLE));

    // Non-numeric not allowed.
    assert!(!can_numeric_and_null_downcast(&Type::TEXT, &Type::INT));
    assert!(!can_numeric_and_null_downcast(&Type::BOOL, &Type::INT));
    assert!(!can_numeric_and_null_downcast(&Type::NULL, &Type::INT));
    assert!(!can_numeric_and_null_downcast(&Type::INT, &Type::TEXT));
    assert!(!can_numeric_and_null_downcast(&Type::INT, &Type::BOOL));
  }

  #[test]
  fn test_plan_can_upcast() {
    // Numeric and NULL widening (via can_numeric_and_null_upcast).
    assert!(can_upcast(&Type::INT, &Type::BIGINT));
    assert!(can_upcast(&Type::INT, &Type::FLOAT));
    assert!(can_upcast(&Type::INT, &Type::DOUBLE));
    assert!(can_upcast(&Type::BIGINT, &Type::FLOAT));
    assert!(can_upcast(&Type::BIGINT, &Type::DOUBLE));
    assert!(can_upcast(&Type::FLOAT, &Type::DOUBLE));
    assert!(can_upcast(&Type::NULL, &Type::INT));
    assert!(can_upcast(&Type::NULL, &Type::TEXT));
    assert!(can_upcast(&Type::NULL, &Type::BOOL));

    // Identity.
    assert!(can_upcast(&Type::INT, &Type::INT));
    assert!(can_upcast(&Type::TEXT, &Type::TEXT));
    assert!(can_upcast(&Type::BOOL, &Type::BOOL));

    // → TEXT widening.
    assert!(can_upcast(&Type::INT, &Type::TEXT));
    assert!(can_upcast(&Type::BIGINT, &Type::TEXT));
    assert!(can_upcast(&Type::FLOAT, &Type::TEXT));
    assert!(can_upcast(&Type::DOUBLE, &Type::TEXT));
    assert!(can_upcast(&Type::BOOL, &Type::TEXT));

    // Narrowing not allowed.
    assert!(!can_upcast(&Type::BIGINT, &Type::INT));
    assert!(!can_upcast(&Type::DOUBLE, &Type::FLOAT));
    assert!(!can_upcast(&Type::TEXT, &Type::INT));
    assert!(!can_upcast(&Type::TEXT, &Type::BOOL));
    assert!(!can_upcast(&Type::BOOL, &Type::INT));
    assert!(!can_upcast(&Type::INT, &Type::BOOL));
  }

  #[test]
  fn test_plan_can_downcast() {
    // Numeric narrowing (via can_numeric_and_null_downcast).
    assert!(can_downcast(&Type::BIGINT, &Type::INT));
    assert!(can_downcast(&Type::DOUBLE, &Type::FLOAT));
    assert!(can_downcast(&Type::DOUBLE, &Type::BIGINT));
    assert!(can_downcast(&Type::DOUBLE, &Type::INT));
    assert!(can_downcast(&Type::FLOAT, &Type::BIGINT));
    assert!(can_downcast(&Type::FLOAT, &Type::INT));

    // Identity.
    assert!(can_downcast(&Type::INT, &Type::INT));
    assert!(can_downcast(&Type::TEXT, &Type::TEXT));
    assert!(can_downcast(&Type::BOOL, &Type::BOOL));

    // TEXT → narrowing.
    assert!(can_downcast(&Type::TEXT, &Type::INT));
    assert!(can_downcast(&Type::TEXT, &Type::BIGINT));
    assert!(can_downcast(&Type::TEXT, &Type::FLOAT));
    assert!(can_downcast(&Type::TEXT, &Type::DOUBLE));
    assert!(can_downcast(&Type::TEXT, &Type::BOOL));

    // Widening not allowed.
    assert!(!can_downcast(&Type::INT, &Type::BIGINT));
    assert!(!can_downcast(&Type::INT, &Type::TEXT));
    assert!(!can_downcast(&Type::BOOL, &Type::TEXT));
    assert!(!can_downcast(&Type::INT, &Type::BOOL));
    assert!(!can_downcast(&Type::BOOL, &Type::INT));
  }

  #[test]
  fn test_plan_can_numeric_and_null_upcast() {
    // Identity.
    assert!(can_numeric_and_null_upcast(&Type::INT, &Type::INT));
    assert!(can_numeric_and_null_upcast(&Type::BIGINT, &Type::BIGINT));
    assert!(can_numeric_and_null_upcast(&Type::FLOAT, &Type::FLOAT));
    assert!(can_numeric_and_null_upcast(&Type::DOUBLE, &Type::DOUBLE));
    assert!(can_numeric_and_null_upcast(&Type::NULL, &Type::NULL));

    // Numeric widening.
    assert!(can_numeric_and_null_upcast(&Type::INT, &Type::BIGINT));
    assert!(can_numeric_and_null_upcast(&Type::INT, &Type::FLOAT));
    assert!(can_numeric_and_null_upcast(&Type::INT, &Type::DOUBLE));
    assert!(can_numeric_and_null_upcast(&Type::BIGINT, &Type::FLOAT));
    assert!(can_numeric_and_null_upcast(&Type::BIGINT, &Type::DOUBLE));
    assert!(can_numeric_and_null_upcast(&Type::FLOAT, &Type::DOUBLE));

    // NULL → any.
    assert!(can_numeric_and_null_upcast(&Type::NULL, &Type::INT));
    assert!(can_numeric_and_null_upcast(&Type::NULL, &Type::BIGINT));
    assert!(can_numeric_and_null_upcast(&Type::NULL, &Type::FLOAT));
    assert!(can_numeric_and_null_upcast(&Type::NULL, &Type::DOUBLE));
    assert!(can_numeric_and_null_upcast(&Type::NULL, &Type::TEXT));
    assert!(can_numeric_and_null_upcast(&Type::NULL, &Type::BOOL));

    // Narrowing not allowed.
    assert!(!can_numeric_and_null_upcast(&Type::BIGINT, &Type::INT));
    assert!(!can_numeric_and_null_upcast(&Type::DOUBLE, &Type::FLOAT));
    assert!(!can_numeric_and_null_upcast(&Type::FLOAT, &Type::INT));

    // Non-numeric not allowed (no implicit TEXT/BOOL widening).
    assert!(!can_numeric_and_null_upcast(&Type::TEXT, &Type::INT));
    assert!(!can_numeric_and_null_upcast(&Type::BOOL, &Type::INT));
    assert!(!can_numeric_and_null_upcast(&Type::INT, &Type::TEXT));
    assert!(!can_numeric_and_null_upcast(&Type::INT, &Type::BOOL));
    assert!(!can_numeric_and_null_upcast(&Type::TEXT, &Type::BOOL));
    assert!(!can_numeric_and_null_upcast(&Type::BOOL, &Type::TEXT));
  }

  #[test]
  fn test_plan_expression_context_matches_suffix() {
    let ctx = ExpressionContext::new(Vec::new());
    assert!(ctx.matches_suffix(&[]));

    let ctx = ExpressionContext::new(vec!["a".to_string(), "b".to_string(), "c".to_string()]);
    assert!(ctx.matches_suffix(&[]));
    assert!(ctx.matches_suffix(&["c".to_string()]));
    assert!(ctx.matches_suffix(&["b".to_string(), "c".to_string()]));
    assert!(ctx.matches_suffix(&["a".to_string(), "b".to_string(), "c".to_string()]));

    assert!(!ctx.matches_suffix(&["".to_string()]));
    assert!(!ctx.matches_suffix(&["a".to_string()]));
    assert!(!ctx.matches_suffix(&["b".to_string()]));
    assert!(!ctx.matches_suffix(&["a".to_string(), "b".to_string()]));
    assert!(!ctx.matches_suffix(&["c".to_string(), "b".to_string()]));
    assert!(!ctx.matches_suffix(&["c".to_string(), "b".to_string(), "a".to_string()]));
  }

  #[test]
  fn test_plan_display() {
    let expr = and(equals(int(1), int(2)), less_than(identifier("a"), string("abc")));
    assert_eq!(trees::plan_output(&expr), "((1) = (2)) and (($a) < (abc))");

    let expr = equals(alias(qualified_identifier(vec!["a", "b"], "c"), "col"), string("abc"));
    assert_eq!(trees::plan_output(&expr), "($a.b.c as col) = (abc)");

    let expr = equals(alias(identifier("a"), "A"), _minus(int(2)));
    assert_eq!(trees::plan_output(&expr), "($a as A) = (-2)");
  }

  #[test]
  fn test_plan_input_ref_properties() {
    let expr = input_ref(2, "x", Type::BIGINT, true);
    assert_eq!(expr.name(), "x");
    assert_eq!(expr.data_type(), Ok(Type::BIGINT));
    assert_eq!(expr.nullable(), Ok(true));
    assert_eq!(trees::plan_output(&expr), "x:#2:BIGINT");
    assert!(trees::TreeNode::children(&expr).is_empty());

    let expr = input_ref(0, "y", Type::TEXT, false);
    assert_eq!(expr.nullable(), Ok(false));
  }

  #[test]
  fn test_plan_project_output_is_positional() {
    // The output of a projection refers to positions in its own row, not to the expressions
    // that define it.
    let plan = LogicalPlan::Project(
      Rc::new(vec![
        alias(add(int(1), int(2)), "x"),
        Expression::Null,
        cast(int(1), Type::BIGINT),
      ]),
      Rc::new(LogicalPlan::LocalRelation(Rc::new(vec![vec![]]))),
    );
    let output: Vec<Expression> = plan.output().unwrap().into_iter().map(|(_, e)| e).collect();
    assert_eq!(
      output,
      vec![
        input_ref(0, "x", Type::INT, false),
        input_ref(1, DEFAULT_EXPRESSION_NAME, Type::NULL, true),
        input_ref(2, DEFAULT_EXPRESSION_NAME, Type::BIGINT, false),
      ]
    );
  }

  #[test]
  fn test_plan_local_relation_output_is_positional() {
    let plan = LogicalPlan::LocalRelation(Rc::new(vec![
      vec![alias(int(1), "a"), string("b")],
      vec![int(2), string("c")],
    ]));
    let output: Vec<Expression> = plan.output().unwrap().into_iter().map(|(_, e)| e).collect();
    assert_eq!(
      output,
      vec![
        input_ref(0, "a", Type::INT, false),
        input_ref(1, DEFAULT_EXPRESSION_NAME, Type::TEXT, false),
      ]
    );
  }

  #[test]
  fn test_plan_local_relation_output_nullable_if_any_row_is_nullable() {
    let plan = LogicalPlan::LocalRelation(Rc::new(vec![
      vec![int(1), Expression::Null, int(3)],
      vec![Expression::Null, Expression::Null, int(4)],
      vec![int(5), Expression::Null, int(6)],
    ]));
    let output: Vec<Expression> = plan.output().unwrap().into_iter().map(|(_, e)| e).collect();
    assert_eq!(
      output,
      vec![
        input_ref(0, DEFAULT_EXPRESSION_NAME, Type::INT, true),
        input_ref(1, DEFAULT_EXPRESSION_NAME, Type::NULL, true),
        input_ref(2, DEFAULT_EXPRESSION_NAME, Type::INT, false),
      ]
    );
  }

  #[test]
  fn test_plan_function_is_unresolved() {
    let expr = function("count", vec![star()]);
    assert_eq!(expr.name(), "count");
    assert_eq!(
      expr.data_type(),
      Err(Error::SQLAnalysisExpressionError("Function count does not have a data type".to_string()))
    );
    assert_eq!(
      expr.nullable(),
      Err(Error::SQLAnalysisExpressionError(
        "Function count does not have nullable status".to_string()
      ))
    );
  }

  #[test]
  fn test_plan_function_display() {
    assert_eq!(trees::plan_output(&function("f", vec![])), "f()");
    assert_eq!(trees::plan_output(&function("count", vec![star()])), "count($*)");
    assert_eq!(
      trees::plan_output(&function("g", vec![add(int(1), int(2)), string("x")])),
      "g((1) + (2), x)"
    );
  }

  #[test]
  fn test_plan_function_children_and_copy() {
    let expr = function("g", vec![int(1), int(2)]);
    assert_eq!(trees::TreeNode::children(&expr), vec![&int(1), &int(2)]);
    // Copying with new children keeps the name and replaces the arguments.
    let copy = trees::TreeNode::copy(&expr, vec![int(3), int(4), int(5)]);
    assert_eq!(copy, function("g", vec![int(3), int(4), int(5)]));
    assert!(trees::TreeNode::children(&function("f", vec![])).is_empty());
  }

  #[test]
  fn test_plan_aggregate_kind_from_name() {
    assert_eq!(AggregateKind::from_name("count"), Some(AggregateKind::Count));
    assert_eq!(AggregateKind::from_name("sum"), Some(AggregateKind::Sum));
    assert_eq!(AggregateKind::from_name("avg"), Some(AggregateKind::Avg));
    assert_eq!(AggregateKind::from_name("min"), Some(AggregateKind::Min));
    assert_eq!(AggregateKind::from_name("max"), Some(AggregateKind::Max));
    // Names are normalised by the parser, so only lowercase names match.
    assert_eq!(AggregateKind::from_name("COUNT"), None);
    assert_eq!(AggregateKind::from_name("median"), None);
    assert_eq!(AggregateKind::from_name(""), None);
    for kind in [
      AggregateKind::Count, AggregateKind::Sum, AggregateKind::Avg,
      AggregateKind::Min, AggregateKind::Max
    ] {
      assert_eq!(AggregateKind::from_name(kind.name()), Some(kind));
    }
  }

  #[test]
  fn test_plan_aggregate_kind_result_type() {
    let k = |kind: AggregateKind, tpe: Type| kind.result_type(Some(&tpe));
    assert_eq!(AggregateKind::Count.result_type(None).unwrap(), Type::BIGINT);
    for tpe in [Type::NULL, Type::BOOL, Type::INT, Type::DOUBLE, Type::TEXT] {
      assert_eq!(k(AggregateKind::Count, tpe).unwrap(), Type::BIGINT);
    }

    assert_eq!(k(AggregateKind::Sum, Type::INT).unwrap(), Type::BIGINT);
    assert_eq!(k(AggregateKind::Sum, Type::BIGINT).unwrap(), Type::BIGINT);
    assert_eq!(k(AggregateKind::Sum, Type::FLOAT).unwrap(), Type::FLOAT);
    assert_eq!(k(AggregateKind::Sum, Type::DOUBLE).unwrap(), Type::DOUBLE);
    assert_eq!(k(AggregateKind::Sum, Type::NULL).unwrap(), Type::NULL);
    assert!(k(AggregateKind::Sum, Type::TEXT).is_err());
    assert!(k(AggregateKind::Sum, Type::BOOL).is_err());

    for tpe in [Type::INT, Type::BIGINT, Type::FLOAT, Type::DOUBLE, Type::NULL] {
      assert_eq!(k(AggregateKind::Avg, tpe).unwrap(), Type::DOUBLE);
    }
    assert!(k(AggregateKind::Avg, Type::TEXT).is_err());
    assert!(k(AggregateKind::Avg, Type::BOOL).is_err());

    for kind in [AggregateKind::Min, AggregateKind::Max] {
      for tpe in [Type::NULL, Type::BOOL, Type::INT, Type::BIGINT, Type::FLOAT, Type::TEXT] {
        assert_eq!(k(kind, tpe.clone()).unwrap(), tpe);
      }
      assert!(k(kind, Type::STRUCT(Fields::new(Vec::new()))).is_err());
    }

    // Only COUNT can be called without an argument.
    for kind in [AggregateKind::Sum, AggregateKind::Avg, AggregateKind::Min, AggregateKind::Max] {
      assert!(kind.result_type(None).is_err());
    }
  }

  #[test]
  fn test_plan_aggregate_kind_nullable() {
    assert!(!AggregateKind::Count.nullable());
    for kind in [AggregateKind::Sum, AggregateKind::Avg, AggregateKind::Min, AggregateKind::Max] {
      assert!(kind.nullable());
    }
  }

  #[test]
  fn test_plan_aggregate_function_expression() {
    let count_star = agg(AggregateKind::Count, None);
    assert_eq!(count_star.name(), "count");
    assert_eq!(count_star.data_type().unwrap(), Type::BIGINT);
    assert_eq!(count_star.nullable().unwrap(), false);
    assert!(TreeNode::children(&count_star).is_empty());
    assert_eq!(trees::plan_output(&count_star), "count(*)");

    let sum = agg(AggregateKind::Sum, Some(add(int(1), int(2))));
    assert_eq!(sum.name(), "sum");
    assert_eq!(sum.data_type().unwrap(), Type::BIGINT);
    assert_eq!(sum.nullable().unwrap(), true);
    assert_eq!(TreeNode::children(&sum), vec![&add(int(1), int(2))]);
    assert_eq!(trees::plan_output(&sum), "sum((1) + (2))");
  }

  #[test]
  fn test_plan_aggregate_function_copy() {
    let sum = agg(AggregateKind::Sum, Some(int(1)));
    assert_eq!(TreeNode::copy(&sum, vec![int(7)]), agg(AggregateKind::Sum, Some(int(7))));
    let count_star = agg(AggregateKind::Count, None);
    assert_eq!(TreeNode::copy(&count_star, vec![]), count_star);
  }

  #[test]
  fn test_plan_contains_aggregate() {
    assert!(agg(AggregateKind::Count, None).contains_aggregate());
    assert!(add(int(1), agg(AggregateKind::Sum, Some(int(1)))).contains_aggregate());
    assert!(alias(cast(agg(AggregateKind::Max, Some(int(1))), Type::BIGINT), "m")
      .contains_aggregate());
    assert!(!add(int(1), int(2)).contains_aggregate());
    assert!(!int(1).contains_aggregate());
    // A function call that has not been resolved is not an aggregate yet.
    assert!(!function("count", vec![star()]).contains_aggregate());
  }

  #[test]
  fn test_plan_cast_copy_uses_new_child() {
    // The analyser rewrites children and passes them to copy, they must not be discarded.
    let expr = cast(int(1), Type::BIGINT);
    assert_eq!(TreeNode::copy(&expr, vec![int(2)]), cast(int(2), Type::BIGINT));
  }

  fn aggregate_over_values() -> LogicalPlan {
    aggregate_node(
      vec![input_ref(0, "k", Type::INT, true)],
      vec![
        agg(AggregateKind::Count, None),
        agg(AggregateKind::Sum, Some(input_ref(1, "v", Type::INT, true))),
        agg(AggregateKind::Max, Some(input_ref(2, "s", Type::TEXT, true))),
      ],
      LogicalPlan::LocalRelation(Rc::new(vec![vec![int(1), int(2), string("x")]]))
    )
  }

  #[test]
  fn test_plan_aggregate_output_is_groups_then_aggregates() {
    let output = aggregate_over_values().output().unwrap();
    let describe: Vec<(usize, String, Type, bool)> = output.iter().map(|(_, e)| match e {
      Expression::InputRef(i, name, tpe, nullable) => {
        (*i, name.to_string(), tpe.as_ref().clone(), *nullable)
      },
      other => panic!("expected InputRef, got {:?}", other),
    }).collect();
    assert_eq!(
      describe,
      vec![
        (0, "k".to_string(), Type::INT, true),
        (1, "count".to_string(), Type::BIGINT, false),
        (2, "sum".to_string(), Type::BIGINT, true),
        (3, "max".to_string(), Type::TEXT, true),
      ]
    );
  }

  #[test]
  fn test_plan_aggregate_without_groups_outputs_only_aggregates() {
    let plan = aggregate_node(
      vec![],
      vec![agg(AggregateKind::Count, None)],
      LogicalPlan::LocalRelation(Rc::new(vec![vec![int(1)]]))
    );
    let output = plan.output().unwrap();
    assert_eq!(output.len(), 1);
    assert!(matches!(&output[0].1, Expression::InputRef(0, _, _, false)));
  }

  #[test]
  fn test_plan_cast_display() {
    let expr = cast(input_ref(0, "a", Type::INT, true), Type::BIGINT);
    assert_eq!(trees::plan_output(&expr), "cast(a:#0:INT as BIGINT)");
  }

  #[test]
  fn test_plan_aggregate_display_children_and_copy() {
    let plan = aggregate_over_values();
    assert_eq!(
      trees::plan_output(&plan),
      "Aggregate(groups: [k:#0:INT], aggregates: [count(*), sum(v:#1:INT), max(s:#2:TEXT)])"
    );
    assert_eq!(TreeNode::children(&plan).len(), 1);
    let new_child = || LogicalPlan::LocalRelation(Rc::new(vec![vec![int(9), int(9), string("y")]]));
    match TreeNode::copy(&plan, vec![new_child()]) {
      LogicalPlan::Aggregate(groups, aggregates, child) => {
        assert_eq!(groups.len(), 1);
        assert_eq!(aggregates.len(), 3);
        assert_eq!(child.as_ref(), &new_child());
      },
      other => panic!("expected Aggregate, got {:?}", other),
    }
  }

  #[test]
  fn test_plan_physical_aggregate_schema() {
    let plan = PhysicalPlan::Aggregate(
      Rc::new(vec![input_ref(0, "k", Type::INT, true)]),
      Rc::new(vec![
        agg(AggregateKind::Count, None),
        agg(AggregateKind::Avg, Some(input_ref(1, "v", Type::INT, true))),
      ]),
      Rc::new(PhysicalPlan::LocalRelation(Rc::new(vec![vec![int(1), int(2)]]))),
    );
    let fields = plan.schema().unwrap();
    let described: Vec<(String, Type, bool)> = fields.get().iter()
      .map(|f| (f.name().to_string(), f.data_type().clone(), f.nullable()))
      .collect();
    assert_eq!(
      described,
      vec![
        ("k".to_string(), Type::INT, true),
        ("count".to_string(), Type::BIGINT, false),
        ("avg".to_string(), Type::DOUBLE, true),
      ]
    );
    assert_eq!(TreeNode::children(&plan).len(), 1);
    assert!(trees::plan_output(&plan).starts_with("Aggregate(groups: [k:#0:INT]"));
  }

  fn values(row: Vec<Expression>) -> LogicalPlan {
    LogicalPlan::LocalRelation(Rc::new(vec![row]))
  }

  // Describes the output of a node as (position, type, nullable).
  fn describe_output(plan: &LogicalPlan) -> Vec<(usize, Type, bool)> {
    plan.output().unwrap().iter().map(|(_, e)| match e {
      Expression::InputRef(i, _, tpe, nullable) => (*i, tpe.as_ref().clone(), *nullable),
      other => panic!("expected InputRef, got {:?}", other),
    }).collect()
  }

  #[test]
  fn test_plan_join_output_is_left_then_right() {
    let plan = join_node(
      JoinType::Inner,
      None,
      values(vec![int(1), string("x")]),
      values(vec![boolean(true)])
    );
    assert_eq!(
      describe_output(&plan),
      vec![(0, Type::INT, false), (1, Type::TEXT, false), (2, Type::BOOL, false)]
    );
  }

  #[test]
  fn test_plan_join_output_nullability_by_join_type() {
    // (join type, left columns nullable, right columns nullable)
    let cases = [
      (JoinType::Inner, false, false),
      (JoinType::Cross, false, false),
      (JoinType::Left, false, true),
      (JoinType::Right, true, false),
      (JoinType::Full, true, true),
    ];
    for (join_type, left_nullable, right_nullable) in cases {
      let plan = join_node(join_type, None, values(vec![int(1)]), values(vec![int(2)]));
      assert_eq!(
        describe_output(&plan),
        vec![(0, Type::INT, left_nullable), (1, Type::INT, right_nullable)],
        "{}",
        join_type
      );
    }
  }

  #[test]
  fn test_plan_join_output_keeps_nullable_columns_nullable() {
    let plan = join_node(
      JoinType::Inner,
      None,
      values(vec![null()]),
      LogicalPlan::Subquery(Rc::new("s".to_string()), Rc::new(values(vec![int(1)])))
    );
    assert_eq!(describe_output(&plan), vec![(0, Type::NULL, true), (1, Type::INT, false)]);
  }

  #[test]
  fn test_plan_join_output_keeps_qualifiers() {
    let plan = join_node(
      JoinType::Inner,
      None,
      LogicalPlan::Subquery(Rc::new("l".to_string()), Rc::new(values(vec![int(1)]))),
      LogicalPlan::Subquery(Rc::new("r".to_string()), Rc::new(values(vec![int(2)])))
    );
    let output = plan.output().unwrap();
    assert!(output[0].0.matches_suffix(&["l".to_string()]));
    assert!(!output[0].0.matches_suffix(&["r".to_string()]));
    assert!(output[1].0.matches_suffix(&["r".to_string()]));
    assert!(!output[1].0.matches_suffix(&["l".to_string()]));
  }

  #[test]
  fn test_plan_join_nested_output_is_positional() {
    let inner = join_node(
      JoinType::Left,
      None,
      values(vec![int(1)]),
      values(vec![int(2), int(3)])
    );
    let plan = join_node(JoinType::Right, None, inner, values(vec![int(4)]));
    assert_eq!(
      describe_output(&plan),
      vec![
        (0, Type::INT, true),
        (1, Type::INT, true),
        (2, Type::INT, true),
        (3, Type::INT, false),
      ]
    );
  }

  #[test]
  fn test_plan_join_display_children_and_copy() {
    let condition = equals(input_ref(0, "a", Type::INT, true), input_ref(1, "b", Type::INT, true));
    let plan = join_node(
      JoinType::Left,
      Some(condition.clone()),
      values(vec![int(1)]),
      values(vec![int(2)])
    );
    assert_eq!(trees::plan_output(&plan), "Join(Left, (a:#0:INT) = (b:#1:INT))");
    assert_eq!(TreeNode::children(&plan).len(), 2);

    match TreeNode::copy(&plan, vec![values(vec![int(7)]), values(vec![int(8)])]) {
      LogicalPlan::Join(JoinType::Left, Some(copied), left, right) => {
        assert_eq!(copied.as_ref(), &condition);
        assert_eq!(left.as_ref(), &values(vec![int(7)]));
        assert_eq!(right.as_ref(), &values(vec![int(8)]));
      },
      other => panic!("expected Join, got {:?}", other),
    }

    let cross = join_node(JoinType::Cross, None, values(vec![int(1)]), values(vec![int(2)]));
    assert_eq!(trees::plan_output(&cross), "Join(Cross)");
  }

  #[test]
  fn test_plan_physical_join_schema() {
    let left = || Rc::new(PhysicalPlan::LocalRelation(Rc::new(vec![vec![int(1), string("x")]])));
    let right = || Rc::new(PhysicalPlan::LocalRelation(Rc::new(vec![vec![boolean(true)]])));
    let describe = |join_type: JoinType| -> Vec<(Type, bool)> {
      let plan = PhysicalPlan::NestedLoopJoin(join_type, None, left(), right());
      plan.schema().unwrap().get().iter()
        .map(|f| (f.data_type().clone(), f.nullable()))
        .collect()
    };
    assert_eq!(
      describe(JoinType::Inner),
      vec![(Type::INT, false), (Type::TEXT, false), (Type::BOOL, false)]
    );
    assert_eq!(
      describe(JoinType::Left),
      vec![(Type::INT, false), (Type::TEXT, false), (Type::BOOL, true)]
    );
    assert_eq!(
      describe(JoinType::Right),
      vec![(Type::INT, true), (Type::TEXT, true), (Type::BOOL, false)]
    );
    assert_eq!(
      describe(JoinType::Full),
      vec![(Type::INT, true), (Type::TEXT, true), (Type::BOOL, true)]
    );

    let plan = PhysicalPlan::NestedLoopJoin(JoinType::Cross, None, left(), right());
    assert_eq!(TreeNode::children(&plan).len(), 2);
    assert_eq!(trees::plan_output(&plan), "NestedLoopJoin(Cross)");
    let swapped = vec![
      PhysicalPlan::LocalRelation(Rc::new(vec![vec![boolean(true)]])),
      PhysicalPlan::LocalRelation(Rc::new(vec![vec![int(1), string("x")]])),
    ];
    match TreeNode::copy(&plan, swapped) {
      PhysicalPlan::NestedLoopJoin(JoinType::Cross, None, l, r) => {
        assert_eq!(l.schema().unwrap().len(), 1);
        assert_eq!(r.schema().unwrap().len(), 2);
      },
      other => panic!("expected Join, got {:?}", other),
    }
  }
}

