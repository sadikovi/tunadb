use std::collections::HashSet;
use std::rc::Rc;
use crate::common::error::{Error, Res};
use crate::sql::catalog;
use crate::sql::plan::{
  AggregateKind,
  DEFAULT_SUBQUERY_NAME,
  Expression,
  ExpressionContext,
  LogicalPlan,
  SortKey,
  can_cast,
  can_numeric_and_null_upcast,
  is_internal_column,
  join_output,
  promote_arithmetic_type,
};
use crate::sql::session::Session;
use crate::sql::trees;
use crate::sql::types::{Fields, Type};
use crate::storage::txn::TransactionRef;

// Returns the current schema from the schema name or default session schema.
#[inline]
fn current_schema<'a>(session: &'a Session, schema_name: &'a Option<Rc<String>>) -> &'a str {
  schema_name.as_ref().map_or(session.current_schema(), |x| x.as_str())
}

// Asserts if the schema contains only unique column names.
// Recursive and works for structs.
fn assert_unique_fields(fields: &Fields) -> Res<()> {
  let mut set = HashSet::new();

  for field in fields.get() {
    if !set.insert(field.name()) {
      return Err(
        Error::SQLAnalysisExpressionError(format!("Duplicate column name {}", field.name()))
      );
    }

    match field.data_type() {
      Type::STRUCT(ref inner_fields) => assert_unique_fields(inner_fields)?,
      _ => {}, // Do nothing.
    }
  }

  Ok(())
}

// Resolves types for a binary comparison by casting one operand to match the other when possible.
fn resolve_types_for_binary_comparison<F>(
  left: &Rc<Expression>,
  right: &Rc<Expression>,
  make: F,
) -> Res<Option<Expression>>
where
  F: FnOnce(Rc<Expression>, Rc<Expression>) -> Expression,
{
  let left_tpe = left.data_type()?;
  let right_tpe = right.data_type()?;

  if left_tpe == right_tpe {
    Ok(None)
  } else if can_numeric_and_null_upcast(&left_tpe, &right_tpe) {
    Ok(
      Some(
        make(
          Rc::new(Expression::Cast(left.clone(), Rc::new(right_tpe))),
          right.clone(),
        )
      )
    )
  } else if can_numeric_and_null_upcast(&right_tpe, &left_tpe) {
    Ok(
      Some(
        make(
          left.clone(),
          Rc::new(Expression::Cast(right.clone(), Rc::new(left_tpe))),
        )
      )
    )
  } else {
    Err(
      Error::SQLAnalysisExpressionError(
        format!(
          "Incompatible comparison types {} != {} between {} and {}",
          left_tpe,
          right_tpe,
          trees::plan_output(left.as_ref()),
          trees::plan_output(right.as_ref())
        )
      )
    )
  }
}

// Resolves types for binary arithmetic by casting operands to the promoted type when needed.
fn resolve_types_for_binary_arithmetic<F>(
  left: &Rc<Expression>,
  right: &Rc<Expression>,
  make: F,
) -> Res<Option<Expression>>
where
  F: FnOnce(Rc<Expression>, Rc<Expression>) -> Expression,
{
  let ltpe = left.data_type()?;
  let rtpe = right.data_type()?;

  let result_tpe = match promote_arithmetic_type(&ltpe, &rtpe) {
    Ok(result_tpe) => result_tpe,
    Err(_) => {
      return Err(
        Error::SQLAnalysisExpressionError(
          format!(
            "Incompatible arithmetic types {} != {} between {} and {}",
            ltpe,
            rtpe,
            trees::plan_output(left.as_ref()),
            trees::plan_output(right.as_ref())
          )
        )
      )
    },
  };

  if ltpe == result_tpe && rtpe == result_tpe {
    return Ok(None);
  }

  // promote_arithmetic_type already validated that a promotion path exists, so casting
  // unconditionally here is safe: if the operand type already matches result_tpe we skip it,
  // otherwise the cast is guaranteed to be a valid numeric widening or NULL conversion.
  let new_left = if ltpe == result_tpe {
    left.clone()
  } else {
    Rc::new(Expression::Cast(left.clone(), Rc::new(result_tpe.clone())))
  };

  let new_right = if rtpe == result_tpe {
    right.clone()
  } else {
    Rc::new(Expression::Cast(right.clone(), Rc::new(result_tpe)))
  };

  Ok(Some(make(new_left, new_right)))
}

// Returns the widest type of two values that must share one type, e.g. the branches of a CASE
// WHEN or the same column in different rows of VALUES. Equal types stay as they are, NULL fits
// any type, and numeric types widen (SQL_SEMANTICS.md section 3.1). Anything else is an error.
fn widest_type(left: &Type, right: &Type) -> Res<Type> {
  if left == right || *right == Type::NULL {
    Ok(left.clone())
  } else if *left == Type::NULL {
    Ok(right.clone())
  } else {
    promote_arithmetic_type(left, right)
  }
}

// Resolves types for a CASE WHEN expression. Mirrors the pattern used in
// resolve_types_for_binary_arithmetic: collect all branch types in one pass (validating WHEN
// conditions along the way), then insert implicit CASTs where a branch is narrower than the
// result type. Returns Ok(None) when no changes are required.
fn resolve_types_for_case_when(
  pairs: &Rc<Vec<(Rc<Expression>, Rc<Expression>)>>,
  else_expr: &Option<Rc<Expression>>,
) -> Res<Option<Expression>> {
  // Single pass: validate WHEN types and collect THEN types; accumulate result_type.
  let mut result_type = Type::NULL;
  let mut then_types = Vec::with_capacity(pairs.len());
  for (when, then) in pairs.iter() {
    let when_type = when.data_type()?;
    if when_type != Type::BOOL {
      return Err(Error::SQLAnalysisExpressionError(
        format!("CASE WHEN condition must have BOOL type, got {}", when_type)
      ));
    }
    let then_type = then.data_type()?;
    result_type = widest_type(&result_type, &then_type).map_err(|_| {
      Error::SQLAnalysisExpressionError(
        format!("Incompatible CASE WHEN branch result types {} and {}", result_type, then_type)
      )
    })?;
    then_types.push(then_type);
  }
  let else_type = else_expr.as_ref().map(|e| e.data_type()).transpose()?;
  if let Some(ref et) = else_type {
    result_type = widest_type(&result_type, et).map_err(|_| {
      Error::SQLAnalysisExpressionError(
        format!("Incompatible CASE WHEN branch result types {} and {}", result_type, et)
      )
    })?;
  }

  // Insert casts where a branch type is narrower than result_type.
  let mut changed = false;
  let mut new_pairs = Vec::with_capacity(pairs.len());
  for ((when, then), then_type) in pairs.iter().zip(then_types.iter()) {
    let new_then = if result_type != Type::NULL && then_type != &result_type {
      changed = true;
      Rc::new(Expression::Cast(then.clone(), Rc::new(result_type.clone())))
    } else {
      then.clone()
    };
    new_pairs.push((when.clone(), new_then));
  }
  let new_else = match (else_expr, else_type) {
    (Some(ref e), Some(ref et)) if result_type != Type::NULL && et != &result_type => {
      changed = true;
      Some(Rc::new(Expression::Cast(e.clone(), Rc::new(result_type.clone()))))
    },
    (other, _) => other.clone(),
  };

  if changed {
    Ok(Some(Expression::CaseWhen(Rc::new(new_pairs), new_else)))
  } else {
    Ok(None)
  }
}

//=======================
// Expression resolution
//=======================

// Error message prefix for identifiers that do not match any input column.
const UNKNOWN_EXPRESSIONS_MESSAGE: &str = "Unknown expressions found";

enum ExpressionRule<'a> {
  ResolveIdentifiers(&'a [(Rc<ExpressionContext>, Expression)]),
  ResolveTypes,
}

impl<'a> trees::Rule<Expression> for ExpressionRule<'a> {
  fn apply(&self, expr: &Expression) -> Res<Option<Expression>> {
    match self {
      ExpressionRule::ResolveIdentifiers(ref input) => {
        match expr {
          Expression::Identifier(ref parts, _) => {
            let mut identifier_matches = Vec::new();
            for (ctx, input_expr) in *input {
              if ctx.matches_suffix(parts) && input_expr.name() == expr.name() {
                identifier_matches.push(input_expr);
              }
            }

            if identifier_matches.is_empty() {
              // We could not resolve the identifier.
              Err(
                Error::SQLAnalysisExpressionError(
                  format!("{}: {:?}", UNKNOWN_EXPRESSIONS_MESSAGE, expr)
                )
              )
            } else if identifier_matches.len() == 1 {
              Ok(identifier_matches.pop().cloned())
            } else {
              Err(
                Error::SQLAnalysisExpressionError(
                  format!("Duplicate expressions found: {:?}", identifier_matches)
                )
              )
            }
          },
          // Function arguments are resolved before the function itself.
          Expression::Function(ref name, ref args) => resolve_function(name, args).map(Some),
          _ => Ok(None),
        }
      },
      ExpressionRule::ResolveTypes => {
        match expr {
          Expression::Add(ref left, ref right) => {
            resolve_types_for_binary_arithmetic(left, right, Expression::Add)
          },
          Expression::Alias(_, _) => Ok(None),
          Expression::And(ref left, ref right) => {
            let left_tpe = left.data_type()?;
            let right_tpe = right.data_type()?;
            if left_tpe != Type::BOOL || right_tpe != Type::BOOL {
              Err(
                Error::SQLAnalysisExpressionError(
                  format!("And requires BOOL operands, got {} and {}", left_tpe, right_tpe)
                )
              )
            } else {
              Ok(None)
            }
          },
          Expression::CaseWhen(ref pairs, ref else_expr) => {
            resolve_types_for_case_when(pairs, else_expr)
          },
          Expression::Cast(ref child, ref tpe) => {
            let from_tpe = child.data_type()?;
            if !can_cast(&from_tpe, tpe) {
              Err(
                Error::SQLAnalysisExpressionError(
                  format!("Cannot cast {} to {}", from_tpe, tpe)
                )
              )
            } else {
              Ok(None)
            }
          },
          Expression::Concat(ref left, ref right) => {
            let left_tpe = left.data_type()?;
            let right_tpe = right.data_type()?;
            if left_tpe != Type::TEXT || right_tpe != Type::TEXT {
              Err(
                Error::SQLAnalysisExpressionError(
                  format!("Concat requires TEXT operands, got {} and {}", left_tpe, right_tpe)
                )
              )
            } else {
              Ok(None)
            }
          },
          Expression::ColumnRef(_, _, _, _) => Ok(None),
          Expression::InputRef(_, _, _, _) => Ok(None),
          Expression::Divide(ref left, ref right) => {
            resolve_types_for_binary_arithmetic(left, right, Expression::Divide)
          }
          Expression::Equals(ref left, ref right) => {
            resolve_types_for_binary_comparison(left, right, Expression::Equals)
          },
          Expression::GreaterThan(ref left, ref right) => {
            resolve_types_for_binary_comparison(left, right, Expression::GreaterThan)
          },
          Expression::GreaterThanEquals(ref left, ref right) => {
            resolve_types_for_binary_comparison(left, right, Expression::GreaterThanEquals)
          }
          Expression::AggregateFunction(ref kind, ref arg) => {
            // Reports an argument type that the function does not accept.
            match arg {
              Some(arg) => kind.result_type(Some(&arg.data_type()?))?,
              None => kind.result_type(None)?,
            };
            Ok(None)
          },
          Expression::Function(_, _) => {
            // Should never happen, all functions must be resolved before this step runs.
            Err(Error::SQLAnalysisExpressionError(format!("Function is unresolved")))
          },
          Expression::Identifier(_, _) => {
            // Should never happen, all identifiers must be resolved before this step runs.
            Err(Error::SQLAnalysisExpressionError(format!("Identifier is unresolved")))
          },
          Expression::IsNull(_) => Ok(None),
          Expression::IsNotNull(_) => Ok(None),
          Expression::LessThan(ref left, ref right) => {
            resolve_types_for_binary_comparison(left, right, Expression::LessThan)
          }
          Expression::LessThanEquals(ref left, ref right) => {
            resolve_types_for_binary_comparison(left, right, Expression::LessThanEquals)
          }
          Expression::LiteralBool(_) => Ok(None),
          Expression::LiteralInt(_) => Ok(None),
          Expression::LiteralBigInt(_) => Ok(None),
          Expression::LiteralFloat(_) => Ok(None),
          Expression::LiteralDouble(_) => Ok(None),
          Expression::LiteralString(_) => Ok(None),
          Expression::Multiply(ref left, ref right) => {
            resolve_types_for_binary_arithmetic(left, right, Expression::Multiply)
          }
          Expression::Not(ref child) => {
            let tpe = child.data_type()?;
            if tpe != Type::BOOL {
              Err(
                Error::SQLAnalysisExpressionError(
                  format!(
                    "{} must have BOOL data type, got {}",
                    trees::plan_output(child.as_ref()),
                    tpe
                  )
                )
              )
            } else {
              Ok(None)
            }
          },
          Expression::NotEquals(ref left, ref right) => {
            resolve_types_for_binary_comparison(left, right, Expression::NotEquals)
          }
          Expression::Null => Ok(None),
          Expression::Or(ref left, ref right) => {
            let left_tpe = left.data_type()?;
            let right_tpe = right.data_type()?;
            if left_tpe != Type::BOOL || right_tpe != Type::BOOL {
              Err(
                Error::SQLAnalysisExpressionError(
                  format!("Or requires BOOL operands, got {} and {}", left_tpe, right_tpe)
                )
              )
            } else {
              Ok(None)
            }
          },
          Expression::Star(_) => {
            // Should never happen, all stars must be resolved before this step runs.
            Err(Error::SQLAnalysisExpressionError(format!("Star is unresolved")))
          },
          Expression::Subtract(ref left, ref right) => {
            resolve_types_for_binary_arithmetic(left, right, Expression::Subtract)
          }
          Expression::UnaryPlus(ref child) |
          Expression::UnaryMinus(ref child) => {
            let tpe = child.data_type()?;
            if !tpe.is_numeric() && !tpe.is_null() {
              Err(
                Error::SQLAnalysisExpressionError(
                  format!(
                    "{} must have numeric data type, got {}",
                    trees::plan_output(child.as_ref()),
                    tpe
                  )
                )
              )
            } else {
              Ok(None)
            }
          },
        }
      },
    }
  }
}

// Resolves expression 1-to-1.
fn resolve_expression(
  expr: &Expression,
  input: &[(Rc<ExpressionContext>, Expression)]
) -> Res<Expression> {
  trees::transform_up(expr, &ExpressionRule::ResolveIdentifiers(input))
}

// Resolves a function call whose arguments are already resolved. All functions are aggregates for
// now. The argument types are checked later, when the types of the arguments are final.
fn resolve_function(name: &str, args: &[Expression]) -> Res<Expression> {
  let kind = match AggregateKind::from_name(name) {
    Some(kind) => kind,
    None => {
      return Err(Error::SQLAnalysisExpressionError(format!("Unknown function {}", name)));
    },
  };

  let arg = match args {
    [Expression::Star(parts)] if kind == AggregateKind::Count && parts.is_empty() => None,
    [Expression::Star(_)] => {
      return Err(
        Error::SQLAnalysisExpressionError(
          format!(
            "{} does not accept {}",
            name,
            if kind == AggregateKind::Count {
              "a qualified *, use count(*)"
            } else {
              "*"
            }
          )
        )
      );
    },
    [arg] => {
      if arg.contains_aggregate() {
        return Err(
          Error::SQLAnalysisExpressionError(
            format!("Aggregate function {} cannot contain an aggregate function", name)
          )
        );
      }
      Some(Rc::new(arg.clone()))
    },
    _ => {
      return Err(
        Error::SQLAnalysisExpressionError(
          format!("{} takes exactly one argument, got {}", name, args.len())
        )
      );
    },
  };

  Ok(Expression::AggregateFunction(kind, arg))
}

// Resolves single expression into one or more expressions provided the input.
// Expressions like `Star` could result in more than one expression.
fn resolve_expressions(
  expressions: &[Expression],
  input: &[(Rc<ExpressionContext>, Expression)]
) -> Res<Vec<Expression>> {
  let mut resolved_expressions = Vec::new();

  for expr in expressions {
    match expr {
      Expression::Star(ref parts) => {
        let mut matched = false;
        for (ctx, input_expr) in input {
          if ctx.matches_suffix(parts) {
            matched = true;
            // Internal pseudo-columns (e.g. _rowid_) are excluded from star expansion.
            // They can still be selected explicitly by name.
            if !is_internal_column(input_expr) {
              resolved_expressions.push(input_expr.clone());
            }
          }
        }

        // A qualifier that matches no relation is an error, as for a column.
        if !matched && !parts.is_empty() {
          return Err(
            Error::SQLAnalysisExpressionError(
              format!("{}: {:?}", UNKNOWN_EXPRESSIONS_MESSAGE, expr)
            )
          );
        }
      },
      _ => resolved_expressions.push(resolve_expression(expr, input)?),
    }
  }

  Ok(resolved_expressions)
}

// Returns the index of the select list column at `position`, which starts from 1. The `clause` is
// used in the error message.
fn select_list_index(clause: &str, position: i32, select_len: usize) -> Res<usize> {
  if position < 1 || position as usize > select_len {
    return Err(
      Error::SQLAnalysisError(
        format!("{} position {} is not in select list", clause, position)
      )
    );
  }
  Ok(position as usize - 1)
}

// Returns the value of a select list expression, an alias only names the column.
fn strip_alias(expr: &Expression) -> &Expression {
  match expr {
    Expression::Alias(ref child, _) => child.as_ref(),
    other => other,
  }
}

// Resolves ORDER BY keys, `resolve` returns the resolved expression of a key.
fn resolve_sort_keys(
  keys: &[SortKey],
  mut resolve: impl FnMut(&Expression) -> Res<Expression>,
) -> Res<Vec<SortKey>> {
  keys
    .iter()
    .map(|key| Ok(SortKey::new(resolve(&key.expr)?, key.ascending, key.nulls_first)))
    .collect()
}

// Resolves the expression of an ORDER BY key against the output of the select list.
// A bare integer literal `n` is the n-th column of the output (SQL_SEMANTICS.md section 16.3).
fn resolve_sort_expression(
  expr: &Expression,
  output: &[(Rc<ExpressionContext>, Expression)],
) -> Res<Expression> {
  match expr {
    Expression::LiteralInt(position) => {
      Ok(output[select_list_index("ORDER BY", *position, output.len())?].1.clone())
    },
    other => resolve_expression(other, output),
  }
}

// Returns true if the expression calls an aggregate function, resolved or not. Sort keys are
// still unresolved when they are checked, so they hold `Function` calls.
fn contains_aggregate_call(expr: &Expression) -> bool {
  match expr {
    Expression::AggregateFunction(_, _) => true,
    Expression::Function(name, _) if AggregateKind::from_name(name).is_some() => true,
    _ => trees::TreeNode::children(expr).into_iter().any(contains_aggregate_call),
  }
}

// Returns a reference to the column at `position` of the output of an aggregate, which holds the
// value of `expr`.
fn aggregate_output_ref(position: usize, expr: &Expression) -> Res<Expression> {
  Ok(
    Expression::InputRef(
      position,
      Rc::new(expr.name().to_string()),
      Rc::new(expr.data_type()?),
      expr.nullable()?,
    )
  )
}

// Rewrites an expression that is evaluated once per group so that it reads the output of an
// aggregate operator: the grouping expressions, followed by the aggregate functions.
// A part of the expression that is a grouping expression, or an aggregate function, becomes a
// reference to the output column. Aggregate functions that are not in `aggregates` yet are
// added to it. Any other column cannot be evaluated per group, so it is an error.
fn rewrite_over_aggregate(
  expr: &Expression,
  groups: &[Expression],
  aggregates: &mut Vec<Expression>,
) -> Res<Expression> {
  if let Some(position) = groups.iter().position(|group| group == expr) {
    return aggregate_output_ref(position, expr);
  }

  match expr {
    Expression::AggregateFunction(_, _) => {
      let position = match aggregates.iter().position(|aggregate| aggregate == expr) {
        Some(position) => position,
        None => {
          aggregates.push(expr.clone());
          aggregates.len() - 1
        },
      };
      aggregate_output_ref(groups.len() + position, expr)
    },
    Expression::ColumnRef(_, _, _, _) | Expression::InputRef(_, _, _, _) => {
      Err(
        Error::SQLAnalysisError(
          format!(
            "Column {} must appear in the GROUP BY clause or be used in an aggregate function",
            expr.name()
          )
        )
      )
    },
    _ => {
      let children = trees::TreeNode::children(expr)
        .into_iter()
        .map(|child| rewrite_over_aggregate(child, groups, aggregates))
        .collect::<Res<Vec<_>>>()?;
      Ok(trees::TreeNode::copy(expr, children))
    },
  }
}

// Plans an aggregate query: the groups of `child` are computed by an aggregate operator, and
// the select list and the HAVING condition are evaluated for each group (SQL_SEMANTICS.md
// section 17.3). The input expressions must be resolved.
//
//   Project(select list)
//     Filter(HAVING)
//       Aggregate(grouping expressions, aggregate functions)
//         child
fn plan_aggregate(
  groups: Vec<Expression>,
  select: &[Expression],
  having: Option<&Expression>,
  child: &Rc<LogicalPlan>,
) -> Res<LogicalPlan> {
  let mut aggregates = Vec::new();
  let projection = select
    .iter()
    .map(|expr| rewrite_over_aggregate(expr, &groups, &mut aggregates))
    .collect::<Res<Vec<_>>>()?;
  let having = match having {
    Some(expr) => Some(rewrite_over_aggregate(expr, &groups, &mut aggregates)?),
    None => None,
  };

  let mut plan = LogicalPlan::Aggregate(Rc::new(groups), Rc::new(aggregates), child.clone());
  if let Some(condition) = having {
    plan = LogicalPlan::Filter(Rc::new(condition), Rc::new(plan));
  }
  Ok(LogicalPlan::Project(Rc::new(projection), Rc::new(plan)))
}

// Returns true if the error says that an identifier is unknown.
fn is_unknown_expression_error(err: &Error) -> bool {
  matches!(
    err,
    Error::SQLAnalysisExpressionError(msg) if msg.starts_with(UNKNOWN_EXPRESSIONS_MESSAGE)
  )
}

// Checks an ORDER BY key that is resolved against the input of the select list, because not all of
// its names are in the select list. A name that is there too, but has a different value, is
// ambiguous: SELECT -a AS a FROM t ORDER BY a + b.
// `resolve` returns the value that the key uses for a name.
fn assert_unambiguous_sort_names(
  expr: &Expression,
  select: &[Expression],
  resolve: &mut dyn FnMut(&Expression) -> Res<Expression>,
) -> Res<()> {
  match expr {
    Expression::Identifier(ref parts, ref name) if parts.is_empty() => {
      let value = resolve(expr)?;
      let is_ambiguous = select
        .iter()
        .any(|column| column.name() == name.as_str() && strip_alias(column) != &value);
      if is_ambiguous {
        return Err(
          Error::SQLAnalysisError(
            format!(
              "Ambiguous reference {} in ORDER BY, it is both in the select list and in the \
              FROM clause",
              name
            )
          )
        );
      }
      Ok(())
    },
    // Arguments of aggregate functions are always columns of the FROM clause.
    Expression::Function(_, _) => Ok(()),
    _ => {
      for child in trees::TreeNode::children(expr) {
        assert_unambiguous_sort_names(child, select, resolve)?;
      }
      Ok(())
    },
  }
}

// Replaces the references to the output of a projection in `expr` with the expressions that the
// projection computes, so that `expr` can be evaluated below the projection. An alias only names
// a column, the value is the expression it wraps.
fn inline_projection(expr: &Expression, projection: &[Expression]) -> Expression {
  match expr {
    Expression::InputRef(position, _, _, _) => strip_alias(&projection[*position]).clone(),
    _ => {
      let children = trees::TreeNode::children(expr)
        .into_iter()
        .map(|child| inline_projection(child, projection))
        .collect();
      trees::TreeNode::copy(expr, children)
    },
  }
}

// Resolves the expression of an ORDER BY key for a sort that is below the projection `select`.
// The key is resolved against the output of the projection first, so it can use aliases and
// positions. A key that is not in the select list is resolved against the input of the projection.
fn resolve_sort_expression_below(
  expr: &Expression,
  select: &[Expression],
  select_output: &[(Rc<ExpressionContext>, Expression)],
  input_output: &[(Rc<ExpressionContext>, Expression)],
) -> Res<Expression> {
  match resolve_sort_expression(expr, select_output) {
    Ok(resolved) => Ok(inline_projection(&resolved, select)),
    Err(err) if is_unknown_expression_error(&err) => {
      let resolved = resolve_expression(expr, input_output)?;
      assert_unambiguous_sort_names(expr, select, &mut |name| {
        resolve_expression(name, input_output)
      })?;
      Ok(resolved)
    },
    Err(err) => Err(err),
  }
}

// Plans the ORDER BY of an aggregate query whose keys call aggregate functions
// (SQL_SEMANTICS.md section 17.6). `child` must be the projection of an aggregate query:
//
//   Project(select list)                    Project(select list)
//     [Filter(HAVING)]                 =>     Sort(keys)
//       Aggregate(groups, aggregates)           [Filter(HAVING)]
//                                                 Aggregate(groups, aggregates + keys')
//
// The sort goes below the projection so it can use values that are not selected. A key that calls
// an aggregate function is resolved against the input of the aggregate, and the functions are
// added to the aggregate operator. Appending them does not move the columns that the projection
// and HAVING read. The other keys are resolved as in Section 16.3.
fn plan_aggregate_sort(keys: &[SortKey], child: &Rc<LogicalPlan>) -> Res<LogicalPlan> {
  let not_an_aggregate_query = || {
    Error::SQLAnalysisError(
      "Aggregate functions in ORDER BY require GROUP BY or an aggregate in the select list"
        .to_string()
    )
  };
  let (select, input) = match child.as_ref() {
    LogicalPlan::Project(ref select, ref input) => (select, input),
    _ => return Err(not_an_aggregate_query()),
  };
  let (having, aggregate) = match input.as_ref() {
    LogicalPlan::Filter(ref condition, ref aggregate) => (Some(condition), aggregate),
    _ => (None, input),
  };
  let (groups, aggregates, source) = match aggregate.as_ref() {
    LogicalPlan::Aggregate(ref groups, ref aggregates, ref source) => {
      (groups, aggregates, source)
    },
    _ => return Err(not_an_aggregate_query()),
  };

  let source_output = source.output()?;
  let select_output = child.output()?;
  let aggregate_output = input.output()?;
  let mut aggregates = aggregates.as_ref().clone();
  let resolved = resolve_sort_keys(keys, |expr| {
    if contains_aggregate_call(expr) {
      let mut resolve = |expr: &Expression| {
        let resolved = resolve_expression(expr, &source_output)?;
        rewrite_over_aggregate(&resolved, groups, &mut aggregates)
      };
      let resolved = resolve(expr)?;
      assert_unambiguous_sort_names(expr, select, &mut resolve)?;
      Ok(resolved)
    } else {
      // The key can be a grouping column or an aggregate that is not selected.
      resolve_sort_expression_below(expr, select, &select_output, &aggregate_output)
    }
  })?;

  let mut plan = LogicalPlan::Aggregate(groups.clone(), Rc::new(aggregates), source.clone());
  if let Some(condition) = having {
    plan = LogicalPlan::Filter(condition.clone(), Rc::new(plan));
  }
  let sorted = LogicalPlan::Sort(Rc::new(resolved), Rc::new(plan));
  Ok(LogicalPlan::Project(select.clone(), Rc::new(sorted)))
}

// Resolves a GROUP BY expression. A bare integer literal `n` is the n-th expression of the
// select list (SQL_SEMANTICS.md section 17.2). Aggregate functions cannot be grouped by.
fn resolve_group_expression(
  expr: &Expression,
  input: &[(Rc<ExpressionContext>, Expression)],
  select: &[Expression],
) -> Res<Expression> {
  let resolved = match expr {
    Expression::LiteralInt(position) => {
      // An alias only names the column, the grouping needs the value.
      strip_alias(&select[select_list_index("GROUP BY", *position, select.len())?]).clone()
    },
    other => resolve_expression(other, input)?,
  };

  if resolved.contains_aggregate() {
    return Err(
      Error::SQLAnalysisError("Aggregate functions are not allowed in GROUP BY".to_string())
    );
  }
  Ok(resolved)
}

fn resolve_expression_type(expr: &Expression) -> Res<Expression> {
  trees::transform_up(expr, &ExpressionRule::ResolveTypes)
}

enum AnalysisRule<'a> {
  ExpandCommands(&'a Session, &'a TransactionRef),
  ResolveNodes(&'a Session, &'a TransactionRef),
  ResolveTypes,
}

impl<'a> trees::Rule<LogicalPlan> for AnalysisRule<'a> {
  fn apply(&self, plan: &LogicalPlan) -> Res<Option<LogicalPlan>> {
    match self {
      AnalysisRule::ExpandCommands(session, txn) => {
        analysis_expand_unresolved(session, txn, plan)
      },
      AnalysisRule::ResolveNodes(ref session, ref txn) => {
        analysis_resolve_nodes(session, txn, plan)
      },
      AnalysisRule::ResolveTypes => {
        analysis_resolve_types(plan)
      },
    }
  }
}

// Expands high-level command nodes (SHOW TABLES, DESCRIBE, etc.) into sub-trees of lower-level
// unresolved nodes that are processed by subsequent analysis rules. Also validates catalog
// existence (schema, table) eagerly so that commands fail fast with a clear error.
fn analysis_expand_unresolved(
  session: &Session,
  txn: &TransactionRef,
  plan: &LogicalPlan
) -> Res<Option<LogicalPlan>> {
  let info_schema = Some(Rc::new(catalog::INFORMATION_SCHEMA.to_string()));
  let star = Rc::new(vec![Expression::Star(Rc::new(Vec::new()))]);

  match plan {
    LogicalPlan::UnresolvedShowSchemas => {
      let scan = Rc::new(LogicalPlan::UnresolvedTableScan(
        info_schema,
        Rc::new(catalog::INFORMATION_SCHEMA_SCHEMATA.to_string()),
        None,
      ));
      Ok(Some(LogicalPlan::UnresolvedProject(star, scan)))
    },
    LogicalPlan::UnresolvedShowTables(ref schema_name) => {
      if let Some(ref name) = schema_name {
        if let Err(Error::SchemaDoesNotExist(s)) = catalog::get_schema(txn, name) {
          return Err(Error::SQLAnalysisError(format!("Schema {} does not exist", s)));
        }
      }
      let schema_str = current_schema(session, schema_name);
      let scan = Rc::new(LogicalPlan::UnresolvedTableScan(
        info_schema,
        Rc::new(catalog::INFORMATION_SCHEMA_RELATIONS.to_string()),
        None,
      ));
      let filter_expr = Rc::new(Expression::Equals(
        Rc::new(Expression::Identifier(
          Rc::new(Vec::new()),
          Rc::new(catalog::INFORMATION_SCHEMA_RELATIONS_RELATION_SCHEMA.to_string()),
        )),
        Rc::new(Expression::LiteralString(Rc::new(schema_str.to_string()))),
      ));
      let filter = Rc::new(LogicalPlan::UnresolvedFilter(filter_expr, scan));
      Ok(Some(LogicalPlan::UnresolvedProject(star, filter)))
    },
    LogicalPlan::UnresolvedDescribe(ref schema_name, ref table_name) => {
      let schema_str = current_schema(session, schema_name);
      match catalog::get_relation(txn, schema_str, table_name) {
        Ok(_) => {},
        Err(Error::SchemaDoesNotExist(s)) => {
          return Err(Error::SQLAnalysisError(format!("Schema {} does not exist", s)));
        },
        Err(Error::RelationDoesNotExist(s, t)) => {
          return Err(Error::SQLAnalysisError(format!("Table {}.{} does not exist", s, t)));
        },
        Err(err) => return Err(err),
      }
      let schema = Rc::new(schema_str.to_string());
      let scan = Rc::new(LogicalPlan::UnresolvedTableScan(
        info_schema,
        Rc::new(catalog::INFORMATION_SCHEMA_COLUMNS.to_string()),
        None,
      ));
      let schema_filter = Rc::new(Expression::Equals(
        Rc::new(Expression::Identifier(
          Rc::new(Vec::new()),
          Rc::new(catalog::INFORMATION_SCHEMA_COLUMNS_TABLE_SCHEMA.to_string()),
        )),
        Rc::new(Expression::LiteralString(schema)),
      ));
      let table_filter = Rc::new(Expression::Equals(
        Rc::new(Expression::Identifier(
          Rc::new(Vec::new()),
          Rc::new(catalog::INFORMATION_SCHEMA_COLUMNS_TABLE_NAME.to_string()),
        )),
        Rc::new(Expression::LiteralString(table_name.clone())),
      ));
      let filter = Rc::new(Expression::And(schema_filter, table_filter));
      let filtered = Rc::new(LogicalPlan::UnresolvedFilter(filter, scan));
      Ok(Some(LogicalPlan::UnresolvedProject(star, filtered)))
    },
    _ => Ok(None),
  }
}

// Checks that the child of DELETE FROM is a table, optionally with a WHERE filter. A subquery is
// not allowed: its rows are computed, so there are no stored rows to delete.
fn assert_delete_target(child: &LogicalPlan) -> Res<()> {
  match child {
    LogicalPlan::Filter(_, ref child) => assert_delete_target(child),
    LogicalPlan::TableScan(_, _, _) => Ok(()),
    _ => Err(Error::SQLAnalysisError("DELETE FROM requires a table".to_string())),
  }
}

fn analysis_resolve_nodes(
  session: &Session,
  txn: &TransactionRef,
  plan: &LogicalPlan
) -> Res<Option<LogicalPlan>> {
  match plan {
    LogicalPlan::UnresolvedCreateSchema(ref schema_name) => {
      match catalog::get_schema(txn, schema_name) {
        Ok(info) => Err(
          Error::SQLAnalysisError(format!("Schema {} already exists", info.into_schema_name()))
        ),
        Err(Error::SchemaDoesNotExist(_)) => {
          Ok(Some(LogicalPlan::CreateSchema(schema_name.clone())))
        },
        Err(err) => Err(err),
      }
    },
    LogicalPlan::UnresolvedCreateTable(ref schema_name, ref table_name, ref fields) => {
      match catalog::get_relation(txn, current_schema(session, schema_name), table_name) {
        Ok((schema_info, table_info)) => {
          Err(
            Error::SQLAnalysisError(
              format!(
                "Table {}.{} already exists",
                schema_info.into_schema_name(),
                table_info.into_relation_name()
              )
            )
          )
        },
        Err(Error::SchemaDoesNotExist(schema_name)) => {
          Err(Error::SQLAnalysisError(format!("Schema {} does not exist", schema_name)))
        },
        Err(Error::RelationDoesNotExist(ref schema_name, ref table_name)) => {
          // Reject reserved internal pseudo-column names.
          let reserved = catalog::build_internal_fields(catalog::RelationType::TABLE);
          for field in fields.get() {
            if reserved.get_field(field.name()).is_some() {
              return Err(Error::SQLAnalysisError(
                format!("Column {} is reserved and cannot be used in CREATE TABLE", field.name())
              ));
            }
          }
          // Validate fields to make sure there are no duplicates.
          assert_unique_fields(fields)?;
          Ok(
            Some(
              LogicalPlan::CreateTable(
                Rc::new(schema_name.to_string()),
                Rc::new(table_name.to_string()),
                fields.clone()
              )
            )
          )
        },
        Err(err) => Err(err),
      }
    },
    LogicalPlan::UnresolvedDeleteFrom(ref child) => {
      assert_delete_target(child)?;
      Ok(Some(LogicalPlan::DeleteFrom(child.clone())))
    },
    LogicalPlan::UnresolvedDropSchema(ref schema_name, cascade) => {
      match catalog::get_schema(txn, schema_name) {
        Ok(info) => {
          Ok(Some(LogicalPlan::DropSchema(Rc::new(info), *cascade)))
        },
        Err(Error::SchemaDoesNotExist(schema_name)) => {
          Err(Error::SQLAnalysisError(format!("Schema {} does not exist", schema_name)))
        },
        Err(err) => Err(err),
      }
    },
    LogicalPlan::UnresolvedDropTable(ref schema_name, ref table_name) => {
      match catalog::get_relation(txn, current_schema(session, schema_name), table_name) {
        Ok((schema_info, table_info)) => {
          Ok(Some(LogicalPlan::DropTable(Rc::new(schema_info), Rc::new(table_info))))
        },
        Err(Error::SchemaDoesNotExist(schema_name)) => {
          Err(Error::SQLAnalysisError(format!("Schema {} does not exist", schema_name)))
        },
        Err(Error::RelationDoesNotExist(schema_name, table_name)) => {
          Err(Error::SQLAnalysisError(
            format!("Table {}.{} does not exist", schema_name, table_name)
          ))
        },
        Err(err) => Err(err),
      }
    },
    LogicalPlan::UnresolvedExplain(extended, ref snapshot, ref child) => {
      Ok(Some(LogicalPlan::Explain(*extended, snapshot.clone(), child.clone())))
    },
    LogicalPlan::UnresolvedFilter(ref expression, ref child) => {
      let output = resolve_expression(expression, &child.output()?)?;
      if output.contains_aggregate() {
        return Err(
          Error::SQLAnalysisError("Aggregate functions are not allowed in WHERE".to_string())
        );
      }
      Ok(Some(LogicalPlan::Filter(Rc::new(output), child.clone())))
    },
    LogicalPlan::UnresolvedInsertInto(ref schema_name, ref table_name, ref columns, ref query) => {
      match catalog::get_relation(txn, current_schema(session, schema_name), table_name) {
        Ok((schema_info, table_info)) => {
          // Insert is always positional, not based on column names.
          // We only check top-level fields.
          let query_cols = query.output()?;
          // Column positions are at most length of table fields.
          let mut col_positions = Vec::with_capacity(table_info.relation_fields().len());

          if !columns.is_empty() {
            let mut set = HashSet::new();

            for col in columns.as_slice() {
              if !set.insert(col) {
                return Err(
                  Error::SQLAnalysisError(
                    format!("Duplicate column {} in INSERT", col)
                  )
                );
              }
            }

            for col in columns.as_slice() {
              if table_info.internal_fields().get_field(col).is_some() {
                return Err(
                  Error::SQLAnalysisError(
                    format!("Column {} is reserved and cannot be used in INSERT", col)
                  )
                );
              }
              match table_info.relation_fields().get_field_pos(col) {
                Some(pos) => col_positions.push(pos),
                None => {
                  return Err(
                    Error::SQLAnalysisError(
                      format!(
                        "Column {} does not exist in the table {} schema",
                        col,
                        table_info.relation_name()
                      )
                    )
                  );
                },
              }
            }
          } else {
            for i in 0..table_info.relation_fields().len() {
              col_positions.push(i);
            }
          }

          // populate columns from the table.
          if col_positions.len() != query_cols.len() {
            return Err(
              Error::SQLAnalysisError(
                format!(
                  "Input columns match for INSERT, expected {} columns, found {}",
                  col_positions.len(),
                  query_cols.len()
                )
              )
            );
          }

          Ok(
            Some(
              LogicalPlan::InsertInto(
                Rc::new(schema_info),
                Rc::new(table_info),
                Rc::new(col_positions),
                query.clone()
              )
            )
          )
        },
        Err(Error::SchemaDoesNotExist(schema_name)) => {
          Err(Error::SQLAnalysisError(format!("Schema {} does not exist", schema_name)))
        },
        Err(Error::RelationDoesNotExist(schema_name, table_name)) => {
          Err(Error::SQLAnalysisError(
            format!("Table {}.{} does not exist", schema_name, table_name)
          ))
        },
        Err(err) => Err(err),
      }
    },
    LogicalPlan::UnresolvedSort(ref keys, ref child) => {
      // The arguments of an aggregate are columns of the input of the aggregate, which cannot be
      // resolved against the output of the child.
      if keys.iter().any(|key| contains_aggregate_call(&key.expr)) {
        return plan_aggregate_sort(keys, child).map(Some);
      }

      // Keys are resolved against the child's output first, so they can use select aliases and
      // positions: SELECT a AS x FROM t ORDER BY x.
      let output = child.output()?;
      match resolve_sort_keys(keys, |expr| resolve_sort_expression(expr, &output)) {
        Ok(resolved) => Ok(Some(LogicalPlan::Sort(Rc::new(resolved), child.clone()))),
        Err(err) if is_unknown_expression_error(&err) => {
          // A key may use a column that is not selected: SELECT a FROM t ORDER BY b. Sort the
          // projection's input instead; the projection keeps the order of its input.
          match child.as_ref() {
            LogicalPlan::Project(ref select, ref input) => {
              let input_output = input.output()?;
              let resolved = resolve_sort_keys(keys, |expr| {
                resolve_sort_expression_below(expr, select, &output, &input_output)
              })?;
              Ok(Some(LogicalPlan::Project(
                select.clone(),
                Rc::new(LogicalPlan::Sort(Rc::new(resolved), input.clone())),
              )))
            },
            _ => Err(err),
          }
        },
        Err(err) => Err(err),
      }
    },
    LogicalPlan::UnresolvedAggregate(ref groups, ref select, ref having, ref child) => {
      let input = child.output()?;
      let select = resolve_expressions(select, &input)?;
      let groups = groups
        .iter()
        .map(|group| resolve_group_expression(group, &input, &select))
        .collect::<Res<Vec<_>>>()?;
      let having = match having {
        Some(condition) => Some(resolve_expression(condition, &input)?),
        None => None,
      };
      plan_aggregate(groups, &select, having.as_ref(), child).map(Some)
    },
    // These nodes are parsed but not analysed or executed yet.
    LogicalPlan::UnresolvedJoin(join_type, ref condition, ref left, ref right) => {
      // The condition sees the columns of both children, as the parents of the join will.
      let input = join_output(*join_type, left.output()?, right.output()?)?;
      let condition = match condition {
        Some(condition) => {
          let resolved = resolve_expression(condition, &input)?;
          if resolved.contains_aggregate() {
            return Err(
              Error::SQLAnalysisError(
                "Aggregate functions are not allowed in JOIN conditions".to_string()
              )
            );
          }
          Some(Rc::new(resolved))
        },
        None => None,
      };
      Ok(Some(LogicalPlan::Join(*join_type, condition, left.clone(), right.clone())))
    },
    LogicalPlan::UnresolvedLimit(ref limit, ref child) => {
      Ok(Some(LogicalPlan::Limit(*limit, child.clone())))
    },
    LogicalPlan::UnresolvedLocalRelation(ref expressions) => {
      let mut output = Vec::new();
      for expr_row in expressions.as_slice() {
        let output_row = resolve_expressions(expr_row, &[])?;
        if output_row.iter().any(|expr| expr.contains_aggregate()) {
          return Err(
            Error::SQLAnalysisError("Aggregate functions are not allowed in VALUES".to_string())
          );
        }
        output.push(output_row);
      }
      Ok(Some(LogicalPlan::LocalRelation(Rc::new(output))))
    },
    LogicalPlan::UnresolvedProject(ref expressions, ref child) => {
      let output = resolve_expressions(expressions, &child.output()?)?;
      if output.iter().any(|expr| expr.contains_aggregate()) {
        // Aggregate functions without GROUP BY: the whole input is one group.
        return plan_aggregate(Vec::new(), &output, None, child).map(Some);
      }
      Ok(Some(LogicalPlan::Project(Rc::new(output), child.clone())))
    },
    LogicalPlan::UnresolvedSubquery(ref alias, ref child) => {
      let resolved_alias = alias.clone().unwrap_or(Rc::new(DEFAULT_SUBQUERY_NAME.to_string()));
      Ok(Some(LogicalPlan::Subquery(resolved_alias, child.clone())))
    },
    LogicalPlan::UnresolvedTableScan(ref schema_name, ref table_name, ref alias) => {
      match catalog::get_relation(txn, current_schema(session, schema_name), table_name) {
        Ok((schema_info, table_info)) => {
          Ok(
            Some(
              LogicalPlan::TableScan(
                Rc::new(schema_info),
                Rc::new(table_info),
                alias.clone()
              )
            )
          )
        },
        Err(Error::SchemaDoesNotExist(schema_name)) => {
          Err(Error::SQLAnalysisError(format!("Schema {} does not exist", schema_name)))
        },
        Err(Error::RelationDoesNotExist(schema_name, table_name)) => {
          Err(Error::SQLAnalysisError(
            format!("Table {}.{} does not exist", schema_name, table_name)
          ))
        },
        Err(err) => Err(err),
      }
    },
    _ => Ok(None),
  }
}

// Gives every column of a local relation (e.g. a VALUES list) a single type: the widest type of
// the column across all rows. Cells with a narrower type are cast to it, so every row matches the
// relation's schema, which is derived from the first row. Returns true if any cell was changed.
fn unify_local_relation_types(rows: &mut Vec<Vec<Expression>>) -> Res<bool> {
  let num_columns = match rows.first() {
    Some(row) => row.len(),
    None => return Ok(false),
  };

  if rows.iter().any(|row| row.len() != num_columns) {
    return Err(Error::SQLAnalysisError("All rows must have the same number of values".to_string()));
  }

  let mut changed = false;
  for column in 0..num_columns {
    let mut column_type = Type::NULL;
    for row in rows.iter() {
      let cell_type = row[column].data_type()?;
      column_type = widest_type(&column_type, &cell_type).map_err(|_| {
        Error::SQLAnalysisError(
          format!(
            "Incompatible types {} and {} in column {} of the values list",
            column_type, cell_type, column + 1
          )
        )
      })?;
    }

    // A column of only NULLs stays NULL, there is nothing to cast to.
    if column_type == Type::NULL {
      continue;
    }

    for row in rows.iter_mut() {
      if row[column].data_type()? != column_type {
        row[column] = Expression::Cast(Rc::new(row[column].clone()), Rc::new(column_type.clone()));
        changed = true;
      }
    }
  }

  Ok(changed)
}

fn analysis_resolve_types(plan: &LogicalPlan) -> Res<Option<LogicalPlan>> {
  match plan {
    LogicalPlan::Filter(ref expression, ref child) => {
      let resolved = resolve_expression_type(expression.as_ref())?;
      if resolved.data_type()? != Type::BOOL {
        return Err(
          Error::SQLAnalysisError(
            format!("Filter expression {} must be BOOL", trees::plan_output(&resolved))
          )
        );
      }
      if &resolved != expression.as_ref() {
        Ok(Some(LogicalPlan::Filter(Rc::new(resolved), child.clone())))
      } else {
        Ok(None)
      }
    },
    LogicalPlan::Join(join_type, Some(ref condition), ref left, ref right) => {
      let resolved = resolve_expression_type(condition.as_ref())?;
      if resolved.data_type()? != Type::BOOL {
        return Err(
          Error::SQLAnalysisError(
            format!("Join condition {} must be BOOL", trees::plan_output(&resolved))
          )
        );
      }
      if &resolved != condition.as_ref() {
        Ok(
          Some(
            LogicalPlan::Join(*join_type, Some(Rc::new(resolved)), left.clone(), right.clone())
          )
        )
      } else {
        Ok(None)
      }
    },
    LogicalPlan::InsertInto(ref schema_info, ref table_info, ref col_pos, ref query) => {
      let table_fields = table_info.relation_fields().get();
      let output = query.output()?;
      // This should have been already verified in ResolveNodes.
      assert_eq!(col_pos.len(), output.len());

      let mut requires_projection = false;
      let mut projection = Vec::with_capacity(col_pos.len());

      for (query_pos, (_ctx, out_expr)) in output.into_iter().enumerate() {
        let in_field = &table_fields[col_pos[query_pos]];
        let in_field_tpe = in_field.data_type();
        let out_expr_tpe = out_expr.data_type()?;

        if *in_field_tpe == out_expr_tpe {
          projection.push(out_expr);
        } else if can_numeric_and_null_upcast(&out_expr_tpe, &in_field_tpe) {
          projection.push(Expression::Cast(Rc::new(out_expr), Rc::new(in_field_tpe.clone())));
          requires_projection = true;
        } else {
          return Err(
            Error::SQLAnalysisError(
              format!(
                "Expected {} type for expression {} but received {} in INSERT",
                in_field_tpe,
                trees::plan_output(&out_expr),
                out_expr_tpe
              )
            )
          );
        }
      }

      if requires_projection {
        Ok(
          Some(
            LogicalPlan::InsertInto(
              schema_info.clone(),
              table_info.clone(),
              col_pos.clone(),
              Rc::new(
                LogicalPlan::Project(
                  Rc::new(projection),
                  query.clone()
                )
              )
            )
          )
        )
      } else {
        Ok(None)
      }
    },
    LogicalPlan::LocalRelation(ref expressions) => {
      let mut resolved_exprs: Vec<Vec<Expression>> = Vec::with_capacity(expressions.len());
      let mut changed = false;

      for row in expressions.iter() {
        let mut row_buf = Vec::with_capacity(row.len());
        for expr in row.iter() {
          let resolved = resolve_expression_type(expr)?;
          if &resolved != expr {
            changed = true;
          }
          resolved.data_type()?;
          row_buf.push(resolved);
        }
        resolved_exprs.push(row_buf);
      }

      changed |= unify_local_relation_types(&mut resolved_exprs)?;

      if changed {
        Ok(Some(LogicalPlan::LocalRelation(Rc::new(resolved_exprs))))
      } else {
        Ok(None)
      }
    },
    LogicalPlan::Aggregate(ref groups, ref aggregates, ref child) => {
      let mut changed = false;
      let mut resolve_all = |expressions: &[Expression]| -> Res<Vec<Expression>> {
        let mut resolved_all = Vec::with_capacity(expressions.len());
        for expr in expressions {
          let resolved = resolve_expression_type(expr)?;
          if &resolved != expr {
            changed = true;
          }
          resolved.data_type()?;
          resolved_all.push(resolved);
        }
        Ok(resolved_all)
      };
      let resolved_groups = resolve_all(groups)?;
      let resolved_aggregates = resolve_all(aggregates)?;

      if changed {
        Ok(Some(
          LogicalPlan::Aggregate(
            Rc::new(resolved_groups),
            Rc::new(resolved_aggregates),
            child.clone()
          )
        ))
      } else {
        Ok(None)
      }
    },
    LogicalPlan::Sort(ref keys, ref child) => {
      let mut resolved_keys = Vec::with_capacity(keys.len());
      let mut changed = false;

      for key in keys.as_ref() {
        let resolved = resolve_expression_type(key.expr.as_ref())?;
        if &resolved != key.expr.as_ref() {
          changed = true;
        }
        if let Type::STRUCT(_) = resolved.data_type()? {
          return Err(
            Error::SQLAnalysisError(
              format!("Cannot ORDER BY {}", trees::plan_output(&resolved))
            )
          );
        }
        resolved_keys.push(SortKey::new(resolved, key.ascending, key.nulls_first));
      }

      if changed {
        Ok(Some(LogicalPlan::Sort(Rc::new(resolved_keys), child.clone())))
      } else {
        Ok(None)
      }
    },
    LogicalPlan::Project(ref expressions, ref child) => {
      let mut resolved_exprs: Vec<Expression> = Vec::with_capacity(expressions.len());
      let mut changed = false;

      for expr in expressions.as_ref() {
        let resolved = resolve_expression_type(expr)?;
        if &resolved != expr {
          changed = true;
        }
        resolved.data_type()?;
        resolved_exprs.push(resolved);
      }

      if changed {
        Ok(Some(LogicalPlan::Project(Rc::new(resolved_exprs), child.clone())))
      } else {
        Ok(None)
      }
    },
    _ => Ok(None),
  }
}

// Analyses the plan and returns fully resolved and analysed plan.
// If it is not possible, returns an error.
pub fn analyse(session: &Session, txn: &TransactionRef, plan: LogicalPlan) -> Res<LogicalPlan> {
  let rules = vec![
    AnalysisRule::ExpandCommands(session, txn),
    AnalysisRule::ResolveNodes(session, txn),
    AnalysisRule::ResolveTypes,
  ];

  let mut curr_plan: LogicalPlan = plan;

  for rule in rules {
    let tmp = trees::transform_up(&curr_plan, &rule)?;
    curr_plan = tmp;
  }

  Ok(curr_plan)
}

#[cfg(test)]
mod tests {
  use std::rc::Rc;
  use super::*;
  use crate::sql::catalog::{self, RelationType};
  use crate::sql::plan::dsl::*;
  use crate::sql::session::Session;
  use crate::sql::types::{Field, Fields, Type};
  use crate::storage::db;

  // Convenience: resolve types and unwrap.
  fn resolve(expr: Expression) -> Res<Expression> {
    resolve_expression_type(&expr)
  }

  //=====================================
  // resolve_types_for_binary_arithmetic
  //=====================================

  #[test]
  fn test_resolve_types_arithmetic_same_type() {
    // Same type on both sides: no rewrite.
    assert_eq!(resolve(add(int(1), int(2))), Ok(add(int(1), int(2))));
    assert_eq!(resolve(subtract(double(1.0), double(2.0))), Ok(subtract(double(1.0), double(2.0))));
  }

  #[test]
  fn test_resolve_types_arithmetic_left_widened() {
    // Left is narrower: left gets Cast.
    assert_eq!(
      resolve(add(int(1), bigint(2))),
      Ok(add(cast(int(1), Type::BIGINT), bigint(2)))
    );
    assert_eq!(
      resolve(multiply(float(1.0), double(2.0))),
      Ok(multiply(cast(float(1.0), Type::DOUBLE), double(2.0)))
    );
  }

  #[test]
  fn test_resolve_types_arithmetic_right_widened() {
    // Right is narrower: right gets Cast.
    assert_eq!(
      resolve(add(bigint(1), int(2))),
      Ok(add(bigint(1), cast(int(2), Type::BIGINT)))
    );
    assert_eq!(
      resolve(subtract(double(1.0), float(2.0))),
      Ok(subtract(double(1.0), cast(float(2.0), Type::DOUBLE)))
    );
  }

  #[test]
  fn test_resolve_types_arithmetic_incompatible() {
    // TEXT / BOOL in arithmetic: error.
    assert!(resolve(add(double(1.0), string("x"))).is_err());
    assert!(resolve(multiply(float(1.0), boolean(true))).is_err());
    assert!(resolve(divide(string("a"), int(1))).is_err());
  }

  #[test]
  fn test_resolve_types_arithmetic_null() {
    // NULL op T: NULL is cast to T (§3.2).
    assert_eq!(resolve(add(null(), int(1))), Ok(add(cast(null(), Type::INT), int(1))));
    assert_eq!(
      resolve(multiply(bigint(1), null())),
      Ok(multiply(bigint(1), cast(null(), Type::BIGINT)))
    );
    assert_eq!(
      resolve(subtract(null(), double(1.0))),
      Ok(subtract(cast(null(), Type::DOUBLE), double(1.0)))
    );
    // NULL op NULL: both sides stay NULL, no cast needed (result type is NULL).
    assert_eq!(resolve(add(null(), null())), Ok(add(null(), null())));
  }

  //=====================================
  // resolve_types_for_binary_comparison
  //=====================================

  #[test]
  fn test_resolve_types_comparison_same_type() {
    // Same type: no rewrite.
    assert_eq!(resolve(equals(int(1), int(2))), Ok(equals(int(1), int(2))));
    assert_eq!(
      resolve(less_than(string("a"), string("b"))),
      Ok(less_than(string("a"), string("b")))
    );
    assert_eq!(
      resolve(equals(boolean(true), boolean(false))),
      Ok(equals(boolean(true), boolean(false)))
    );
  }

  #[test]
  fn test_resolve_types_comparison_left_widened() {
    // Left is narrower: left gets Cast to right's type.
    assert_eq!(
      resolve(equals(int(1), bigint(2))),
      Ok(equals(cast(int(1), Type::BIGINT), bigint(2)))
    );
    assert_eq!(
      resolve(less_than(float(1.0), double(2.0))),
      Ok(less_than(cast(float(1.0), Type::DOUBLE), double(2.0)))
    );
  }

  #[test]
  fn test_resolve_types_comparison_right_widened() {
    // Right is narrower: right gets Cast to left's type.
    assert_eq!(
      resolve(equals(bigint(1), int(2))),
      Ok(equals(bigint(1), cast(int(2), Type::BIGINT)))
    );
  }

  #[test]
  fn test_resolve_types_comparison_incompatible() {
    // TEXT vs INT, BOOL vs INT: error.
    assert!(resolve(equals(string("a"), int(1))).is_err());
    assert!(resolve(less_than(boolean(true), int(1))).is_err());
  }

  //==========
  // And / Or
  //==========

  #[test]
  fn test_resolve_types_and_valid() {
    assert_eq!(resolve(and(boolean(true), boolean(false))), Ok(and(boolean(true), boolean(false))));
  }

  #[test]
  fn test_resolve_types_and_invalid() {
    assert!(resolve(and(int(1), boolean(true))).is_err());
    assert!(resolve(and(boolean(true), int(1))).is_err());
  }

  #[test]
  fn test_resolve_types_or_valid() {
    assert_eq!(resolve(or(boolean(true), boolean(false))), Ok(or(boolean(true), boolean(false))));
  }

  #[test]
  fn test_resolve_types_or_invalid() {
    assert!(resolve(or(int(1), boolean(true))).is_err());
    assert!(resolve(or(boolean(false), string("x"))).is_err());
  }

  //=====
  // Not
  //=====

  #[test]
  fn test_resolve_types_not_valid() {
    assert_eq!(resolve(not(boolean(true))), Ok(not(boolean(true))));
  }

  #[test]
  fn test_resolve_types_not_invalid() {
    assert!(resolve(not(int(1))).is_err());
    assert!(resolve(not(string("x"))).is_err());
  }

  //========
  // Concat
  //========

  #[test]
  fn test_resolve_types_concat_valid() {
    assert_eq!(resolve(concat(string("a"), string("b"))), Ok(concat(string("a"), string("b"))));
  }

  #[test]
  fn test_resolve_types_concat_invalid() {
    assert!(resolve(concat(int(1), string("b"))).is_err());
    assert!(resolve(concat(string("a"), int(1))).is_err());
  }

  //======
  // Cast
  //======

  #[test]
  fn test_resolve_types_cast_valid() {
    // Widening.
    assert_eq!(resolve(cast(int(1), Type::BIGINT)), Ok(cast(int(1), Type::BIGINT)));
    assert_eq!(resolve(cast(int(1), Type::TEXT)), Ok(cast(int(1), Type::TEXT)));
    assert_eq!(resolve(cast(boolean(true), Type::TEXT)), Ok(cast(boolean(true), Type::TEXT)));
    // Narrowing.
    assert_eq!(resolve(cast(bigint(1), Type::INT)), Ok(cast(bigint(1), Type::INT)));
    assert_eq!(resolve(cast(string("1"), Type::INT)), Ok(cast(string("1"), Type::INT)));
    // Identity.
    assert_eq!(resolve(cast(int(1), Type::INT)), Ok(cast(int(1), Type::INT)));
  }

  #[test]
  fn test_resolve_types_cast_invalid() {
    assert!(resolve(cast(boolean(true), Type::INT)).is_err());
    assert!(resolve(cast(int(1), Type::BOOL)).is_err());
  }

  //========================
  // UnaryPlus / UnaryMinus
  //========================

  #[test]
  fn test_resolve_types_unary_valid() {
    assert_eq!(resolve(_plus(int(1))), Ok(_plus(int(1))));
    assert_eq!(resolve(_minus(double(1.0))), Ok(_minus(double(1.0))));
    assert_eq!(resolve(_minus(null())), Ok(_minus(null())));
  }

  #[test]
  fn test_resolve_types_unary_invalid() {
    assert!(resolve(_plus(string("x"))).is_err());
    assert!(resolve(_minus(boolean(true))).is_err());
  }

  //===========================================================
  // analysis_resolve_types — plan level (no catalog required)
  //===========================================================

  #[test]
  fn test_analysis_resolve_types_filter_bool_no_change() {
    let child = Rc::new(LogicalPlan::LocalRelation(Rc::new(vec![vec![]])));
    let plan = LogicalPlan::Filter(Rc::new(boolean(true)), child);
    assert_eq!(analysis_resolve_types(&plan), Ok(None));
  }

  #[test]
  fn test_analysis_resolve_types_filter_widened() {
    // Comparison of INT < BIGINT: INT operand gets a Cast node inserted.
    let child = Rc::new(LogicalPlan::LocalRelation(Rc::new(vec![vec![]])));
    let plan = LogicalPlan::Filter(Rc::new(less_than(int(1), bigint(2))), child.clone());
    assert_eq!(
      analysis_resolve_types(&plan),
      Ok(Some(LogicalPlan::Filter(
        Rc::new(less_than(cast(int(1), Type::BIGINT), bigint(2))),
        child,
      )))
    );
  }

  #[test]
  fn test_analysis_resolve_types_filter_non_bool_error() {
    let child = Rc::new(LogicalPlan::LocalRelation(Rc::new(vec![vec![]])));
    let plan = LogicalPlan::Filter(Rc::new(int(1)), child);
    assert!(analysis_resolve_types(&plan).is_err());
  }

  #[test]
  fn test_analysis_resolve_types_local_relation_no_change() {
    let plan = LogicalPlan::LocalRelation(Rc::new(vec![vec![int(1), boolean(true)]]));
    assert_eq!(analysis_resolve_types(&plan), Ok(None));
  }

  #[test]
  fn test_analysis_resolve_types_local_relation_widened() {
    let plan = LogicalPlan::LocalRelation(Rc::new(vec![vec![add(int(1), bigint(2))]]));
    assert_eq!(
      analysis_resolve_types(&plan),
      Ok(Some(LogicalPlan::LocalRelation(
        Rc::new(vec![vec![add(cast(int(1), Type::BIGINT), bigint(2))]])
      )))
    );
  }

  #[test]
  fn test_analysis_resolve_types_project_no_change() {
    let child = Rc::new(LogicalPlan::LocalRelation(Rc::new(vec![vec![]])));
    let plan = LogicalPlan::Project(Rc::new(vec![int(1), boolean(true)]), child);
    assert_eq!(analysis_resolve_types(&plan), Ok(None));
  }

  #[test]
  fn test_analysis_resolve_types_project_widened() {
    let child = Rc::new(LogicalPlan::LocalRelation(Rc::new(vec![vec![]])));
    let plan = LogicalPlan::Project(Rc::new(vec![add(int(1), bigint(2))]), child.clone());
    assert_eq!(
      analysis_resolve_types(&plan),
      Ok(Some(LogicalPlan::Project(
        Rc::new(vec![add(cast(int(1), Type::BIGINT), bigint(2))]),
        child,
      )))
    );
  }

  //=========================================
  // analyse — end-to-end (catalog required)
  //=========================================

  fn init_db() -> db::DB {
    let mut dbc = db::open(None).try_build().unwrap();
    dbc.with_txn(true, |txn| {
      catalog::init_catalog(&txn).unwrap();
      catalog::create_schema(&txn, "default", false).unwrap();
    });
    dbc
  }

  // Creates a table in the "default" schema.
  fn setup_table(dbc: &mut db::DB, table: &str, cols: &[(&str, Type)]) {
    let fields = Fields::new(
      cols.iter().map(|(name, tpe)| Field::new(name.to_string(), tpe.clone(), true)).collect()
    );
    dbc.with_txn(true, |txn| {
      catalog::create_relation(
        &txn, "default", table, RelationType::TABLE, fields.clone(), false
      ).unwrap();
    });
  }

  #[test]
  fn test_analyse_create_table() {
    let mut dbc = init_db();
    let fields = Fields::new(vec![Field::new("a".to_string(), Type::INT, false)]);
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, create_table(None, "t", fields.clone()))
    });
    assert!(matches!(result, Ok(LogicalPlan::CreateTable(_, _, _))));
  }

  #[test]
  fn test_analyse_create_table_already_exists_error() {
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    let fields = Fields::new(vec![Field::new("a".to_string(), Type::INT, false)]);
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, create_table(None, "t", fields.clone()))
    });
    assert!(result.is_err());
  }

  #[test]
  fn test_analyse_drop_table() {
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, drop_table(None, "t"))
    });
    assert!(matches!(result, Ok(LogicalPlan::DropTable(_, _))));
  }

  #[test]
  fn test_analyse_drop_table_not_exists_error() {
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, drop_table(None, "t"))
    });
    assert!(result.is_err());
  }

  #[test]
  fn test_analyse_table_scan() {
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, from(None, "t", None))
    });
    assert!(matches!(result, Ok(LogicalPlan::TableScan(_, _, _))));
  }

  #[test]
  fn test_analyse_table_scan_not_exists_error() {
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, from(None, "t", None))
    });
    assert!(result.is_err());
  }

  #[test]
  fn test_analyse_insert_all_cols() {
    // INSERT INTO t VALUES (1, 'x') — no column list, all columns in definition order.
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT), ("b", Type::TEXT)]);
    let result = dbc.with_txn(false, |txn| {
      let plan = insert_into_values(None, "t", vec![], vec![vec![int(1), string("x")]]);
      analyse(&Session::builder().build(), &txn, plan)
    });
    match result.unwrap() {
      LogicalPlan::InsertInto(_, _, col_pos, _) => {
        assert_eq!(col_pos.as_ref(), &vec![0, 1]);
      },
      other => panic!("expected InsertInto, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_insert_explicit_cols() {
    // INSERT INTO t (b, a) VALUES ('x', 1) — explicit reverse order, positions must reflect it.
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT), ("b", Type::TEXT)]);
    let result = dbc.with_txn(false, |txn| {
      let plan = insert_into_values(
        None, "t",
        vec!["b".to_string(), "a".to_string()],
        vec![vec![string("x"), int(1)]]
      );
      analyse(&Session::builder().build(), &txn, plan)
    });
    match result.unwrap() {
      LogicalPlan::InsertInto(_, _, col_pos, _) => {
        assert_eq!(col_pos.as_ref(), &vec![1, 0]);
      },
      other => panic!("expected InsertInto, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_insert_duplicate_col_error() {
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT), ("b", Type::INT)]);
    let result = dbc.with_txn(false, |txn| {
      let plan = insert_into_values(
        None, "t",
        vec!["a".to_string(), "a".to_string()],
        vec![vec![int(1), int(2)]]
      );
      analyse(&Session::builder().build(), &txn, plan)
    });
    assert!(result.is_err());
  }

  #[test]
  fn test_analyse_insert_unknown_col_error() {
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    let result = dbc.with_txn(false, |txn| {
      let plan = insert_into_values(
        None, "t",
        vec!["z".to_string()],
        vec![vec![int(1)]]
      );
      analyse(&Session::builder().build(), &txn, plan)
    });
    assert!(result.is_err());
  }

  #[test]
  fn test_analyse_insert_count_mismatch_error() {
    // Table has 2 columns but only 1 value is provided.
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT), ("b", Type::INT)]);
    let result = dbc.with_txn(false, |txn| {
      let plan = insert_into_values(None, "t", vec![], vec![vec![int(1)]]);
      analyse(&Session::builder().build(), &txn, plan)
    });
    assert!(result.is_err());
  }

  #[test]
  fn test_analyse_insert_type_widening() {
    // INT value into BIGINT column — analysis wraps the query in a Project with Cast.
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::BIGINT)]);
    let result = dbc.with_txn(false, |txn| {
      let plan = insert_into_values(None, "t", vec![], vec![vec![int(1)]]);
      analyse(&Session::builder().build(), &txn, plan)
    });
    match result.unwrap() {
      LogicalPlan::InsertInto(_, _, _, query) => {
        match query.as_ref() {
          LogicalPlan::Project(exprs, _) => {
            // The cast reads the query's output column by position; it must not embed the
            // literal, otherwise every row would get the value of the first one.
            assert_eq!(
              &exprs[0],
              &cast(input_ref(0, "?col?", Type::INT, false), Type::BIGINT)
            );
          },
          other => panic!("expected Project wrapping the query, got {:?}", other),
        }
      },
      other => panic!("expected InsertInto, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_insert_incompatible_type_error() {
    // TEXT into INT column is incompatible — no implicit cast exists.
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    let result = dbc.with_txn(false, |txn| {
      let plan = insert_into_values(None, "t", vec![], vec![vec![string("hello")]]);
      analyse(&Session::builder().build(), &txn, plan)
    });
    // The message names the column type, the offending expression, and the expression's type.
    assert_eq!(
      result.unwrap_err(),
      Error::SQLAnalysisError(
        "Expected INT type for expression ?col?:#0:TEXT but received TEXT in INSERT".to_string()
      )
    );
  }

  #[test]
  fn test_analyse_filter() {
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, filter(boolean(true), empty()))
    });
    assert!(matches!(result, Ok(LogicalPlan::Filter(_, _))));
  }

  #[test]
  fn test_analyse_project() {
    // Projection with implicit widening: INT + BIGINT becomes Cast(INT, BIGINT) + BIGINT.
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, project(vec![add(int(1), bigint(2))], empty()))
    });
    match result.unwrap() {
      LogicalPlan::Project(exprs, _) => {
        assert_eq!(&exprs[0], &add(cast(int(1), Type::BIGINT), bigint(2)));
      },
      other => panic!("expected Project, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_local_relation() {
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, local(vec![int(1), string("hello")]))
    });
    match result.unwrap() {
      LogicalPlan::LocalRelation(rows) => {
        assert_eq!(rows[0], vec![int(1), string("hello")]);
      },
      other => panic!("expected LocalRelation, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_subquery_with_alias() {
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, subquery(empty(), Some("sq")))
    });
    match result.unwrap() {
      LogicalPlan::Subquery(alias, _) => assert_eq!(alias.as_str(), "sq"),
      other => panic!("expected Subquery, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_subquery_no_alias() {
    // A subquery without an alias gets the default alias (§14.1).
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, subquery(empty(), None))
    });
    match result.unwrap() {
      LogicalPlan::Subquery(alias, _) => assert_eq!(alias.as_str(), DEFAULT_SUBQUERY_NAME),
      other => panic!("expected Subquery, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_stacked_projection_refers_to_positions() {
    // SELECT a FROM (SELECT b, a FROM t) s: the outer projection must read position 1 of the
    // inner projection's row, not the base table index of `a`.
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT), ("b", Type::TEXT)]);
    let result = dbc.with_txn(false, |txn| {
      let inner = project(vec![identifier("b"), identifier("a")], from(None, "t", None));
      let plan = project(vec![identifier("a")], subquery(inner, Some("s")));
      analyse(&Session::builder().build(), &txn, plan)
    });
    match result.unwrap() {
      LogicalPlan::Project(exprs, child) => {
        assert_eq!(exprs.as_ref(), &vec![input_ref(1, "a", Type::INT, true)]);
        assert!(matches!(child.as_ref(), LogicalPlan::Subquery(_, _)));
      },
      other => panic!("expected Project, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_stacked_projection_alias_is_not_inlined() {
    // The outer query refers to the alias by position instead of repeating the expression.
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    let result = dbc.with_txn(false, |txn| {
      let inner = project(
        vec![alias(add(identifier("a"), int(1)), "x")],
        from(None, "t", None)
      );
      let plan = project(vec![identifier("x")], subquery(inner, Some("s")));
      analyse(&Session::builder().build(), &txn, plan)
    });
    match result.unwrap() {
      LogicalPlan::Project(exprs, _) => {
        assert_eq!(exprs.as_ref(), &vec![input_ref(0, "x", Type::INT, true)]);
      },
      other => panic!("expected Project, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_limit() {
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, limit(10, empty()))
    });
    assert!(matches!(result, Ok(LogicalPlan::Limit(10, _))));
  }

  //============================
  // analysis_expand_unresolved
  //============================

  #[test]
  fn test_expand_commands_show_schemas() {
    let session = Session::builder().build();
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analysis_expand_unresolved(&session, &txn, &LogicalPlan::UnresolvedShowSchemas)
    }).unwrap();
    match result {
      Some(LogicalPlan::UnresolvedProject(exprs, scan)) => {
        assert!(matches!(exprs[0], Expression::Star(_)));
        match scan.as_ref() {
          LogicalPlan::UnresolvedTableScan(schema, name, None) => {
            assert_eq!(schema.as_deref().map(|s| s.as_str()), Some(catalog::INFORMATION_SCHEMA));
            assert_eq!(name.as_str(), catalog::INFORMATION_SCHEMA_SCHEMATA);
          },
          other => panic!("expected UnresolvedTableScan, got {:?}", other),
        }
      },
      other => panic!("expected UnresolvedProject, got {:?}", other),
    }
  }

  #[test]
  fn test_expand_commands_show_tables() {
    let session = Session::builder().build();
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analysis_expand_unresolved(&session, &txn, &LogicalPlan::UnresolvedShowTables(None))
    }).unwrap();
    match result {
      Some(LogicalPlan::UnresolvedProject(exprs, filter)) => {
        assert!(matches!(exprs[0], Expression::Star(_)));
        match filter.as_ref() {
          LogicalPlan::UnresolvedFilter(filter_expr, scan) => {
            // Filter is on relation_schema = current_schema.
            match filter_expr.as_ref() {
              Expression::Equals(left, right) => {
                assert!(
                  matches!(
                    left.as_ref(),
                    Expression::Identifier(_, name) if name.as_str() ==
                      catalog::INFORMATION_SCHEMA_RELATIONS_RELATION_SCHEMA
                  )
                );
                assert!(
                  matches!(
                    right.as_ref(),
                    Expression::LiteralString(s) if s.as_str() == session.current_schema()
                  )
                );
              },
              other => panic!("expected Equals filter, got {:?}", other),
            }
            match scan.as_ref() {
              LogicalPlan::UnresolvedTableScan(schema, name, None) => {
                assert_eq!(
                  schema.as_deref().map(|s| s.as_str()),
                  Some(catalog::INFORMATION_SCHEMA)
                );
                assert_eq!(name.as_str(), catalog::INFORMATION_SCHEMA_RELATIONS);
              },
              other => panic!("expected UnresolvedTableScan, got {:?}", other),
            }
          },
          other => panic!("expected UnresolvedFilter, got {:?}", other),
        }
      },
      other => panic!("expected UnresolvedProject, got {:?}", other),
    }
  }

  #[test]
  fn test_expand_commands_other_unchanged() {
    let session = Session::builder().build();
    let mut dbc = init_db();
    // Non-SHOW plan nodes return None (no expansion).
    let result = dbc.with_txn(false, |txn| {
      analysis_expand_unresolved(&session, &txn, &empty())
    }).unwrap();
    assert!(result.is_none());
  }

  #[test]
  fn test_analyse_show_schemas() {
    // Full analyse() of UnresolvedShowSchemas resolves to Project(TableScan).
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, LogicalPlan::UnresolvedShowSchemas)
    });
    assert!(matches!(result, Ok(LogicalPlan::Project(_, _))));
    match result.unwrap() {
      LogicalPlan::Project(_, child) => {
        assert!(matches!(child.as_ref(), LogicalPlan::TableScan(_, _, _)))
      },
      _ => unreachable!(),
    }
  }

  #[test]
  fn test_analyse_show_tables() {
    // Full analyse() of UnresolvedShowTables resolves to Project(Filter(TableScan)).
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(&Session::builder().build(), &txn, LogicalPlan::UnresolvedShowTables(None))
    });
    assert!(matches!(result, Ok(LogicalPlan::Project(_, _))));
    match result.unwrap() {
      LogicalPlan::Project(_, child) => {
        match child.as_ref() {
          LogicalPlan::Filter(_, scan) => {
            assert!(matches!(scan.as_ref(), LogicalPlan::TableScan(_, _, _)))
          },
          other => panic!("expected Filter, got {:?}", other),
        }
      },
      _ => unreachable!(),
    }
  }

  #[test]
  fn test_expand_commands_show_tables_with_schema() {
    let session = Session::builder().build();
    let mut dbc = init_db();
    let schema_name = Some(Rc::new("default".to_string()));
    let result = dbc.with_txn(false, |txn| {
      analysis_expand_unresolved(
        &session,
        &txn,
        &LogicalPlan::UnresolvedShowTables(schema_name.clone())
      )
    }).unwrap();
    match result {
      Some(LogicalPlan::UnresolvedProject(_, filter)) => {
        match filter.as_ref() {
          LogicalPlan::UnresolvedFilter(filter_expr, _) => {
            // Filter uses the explicitly provided schema name, not the session default.
            assert!(
              matches!(
                filter_expr.as_ref(),
                Expression::Equals(_, right) if matches!(
                  right.as_ref(),
                  Expression::LiteralString(s) if s.as_str() == "default"
                )
              )
            );
          },
          other => panic!("expected UnresolvedFilter, got {:?}", other),
        }
      },
      other => panic!("expected UnresolvedProject, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_show_tables_with_schema() {
    // SHOW TABLES IN <existing schema> resolves to Project(Filter(TableScan)).
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(
        &Session::builder().build(),
        &txn,
        LogicalPlan::UnresolvedShowTables(Some(Rc::new("default".to_string()))),
      )
    });
    assert!(matches!(result, Ok(LogicalPlan::Project(_, _))));
    match result.unwrap() {
      LogicalPlan::Project(_, child) => {
        match child.as_ref() {
          LogicalPlan::Filter(_, scan) => {
            assert!(matches!(scan.as_ref(), LogicalPlan::TableScan(_, _, _)))
          },
          other => panic!("expected Filter, got {:?}", other),
        }
      },
      _ => unreachable!(),
    }
  }

  #[test]
  fn test_analyse_show_tables_nonexistent_schema() {
    // SHOW TABLES IN <nonexistent schema> returns a SQLAnalysisError.
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(
        &Session::builder().build(),
        &txn,
        LogicalPlan::UnresolvedShowTables(Some(Rc::new("nonexistent".to_string()))),
      )
    });
    assert!(
      matches!(&result, Err(Error::SQLAnalysisError(msg)) if msg.contains("nonexistent")),
      "expected SQLAnalysisError mentioning schema name, got {:?}",
      result,
    );
  }

  #[test]
  fn test_analyse_describe_existing_table() {
    // DESCRIBE <existing table> resolves to Project(Filter(TableScan)).
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    let result = dbc.with_txn(false, |txn| {
      analyse(
        &Session::builder().build(),
        &txn,
        LogicalPlan::UnresolvedDescribe(None, Rc::new("t".to_string())),
      )
    });
    assert!(matches!(result, Ok(LogicalPlan::Project(_, _))));
    match result.unwrap() {
      LogicalPlan::Project(_, child) => {
        assert!(matches!(child.as_ref(), LogicalPlan::Filter(_, _)))
      },
      _ => unreachable!(),
    }
  }

  #[test]
  fn test_analyse_describe_nonexistent_table() {
    // DESCRIBE <nonexistent table> returns a SQLAnalysisError.
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(
        &Session::builder().build(),
        &txn,
        LogicalPlan::UnresolvedDescribe(None, Rc::new("nonexistent".to_string())),
      )
    });
    assert!(
      matches!(&result, Err(Error::SQLAnalysisError(msg)) if msg.contains("nonexistent")),
      "expected SQLAnalysisError mentioning table name, got {:?}",
      result,
    );
  }

  #[test]
  fn test_analyse_describe_nonexistent_schema() {
    // DESCRIBE <nonexistent schema>.<table> returns a SQLAnalysisError.
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(
        &Session::builder().build(),
        &txn,
        LogicalPlan::UnresolvedDescribe(
          Some(Rc::new("badschema".to_string())),
          Rc::new("t".to_string()),
        ),
      )
    });
    assert!(
      matches!(&result, Err(Error::SQLAnalysisError(msg)) if msg.contains("badschema")),
      "expected SQLAnalysisError mentioning schema name, got {:?}",
      result,
    );
  }

  #[test]
  fn test_analyse_delete_from() {
    // DELETE FROM t — resolves to DeleteFrom(Filter?(TableScan)).
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    let result = dbc.with_txn(false, |txn| {
      analyse(
        &Session::builder().build(),
        &txn,
        delete_from(from(None, "t", None)),
      )
    });
    assert!(
      matches!(result.unwrap(), LogicalPlan::DeleteFrom(_)),
      "expected DeleteFrom"
    );
  }

  #[test]
  fn test_analyse_delete_from_with_where() {
    // DELETE FROM t WHERE a > 1 — child resolves to Filter(TableScan).
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT)]);
    let result = dbc.with_txn(false, |txn| {
      analyse(
        &Session::builder().build(),
        &txn,
        delete_from(filter(greater_than(identifier("a"), int(1)), from(None, "t", None))),
      )
    });
    assert!(
      matches!(result.unwrap(), LogicalPlan::DeleteFrom(_)),
      "expected DeleteFrom"
    );
  }

  #[test]
  fn test_analyse_delete_from_nonexistent_table_error() {
    let mut dbc = init_db();
    let result = dbc.with_txn(false, |txn| {
      analyse(
        &Session::builder().build(),
        &txn,
        delete_from(from(None, "nonexistent", None)),
      )
    });
    assert!(result.is_err());
  }

  fn analyse_sql_err(sql: &str) -> Error {
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT), ("b", Type::INT)]);
    setup_table(&mut dbc, "u", &[("a", Type::INT), ("c", Type::INT)]);
    dbc.with_txn(false, |txn| {
      let plan = crate::sql::parser::parse(sql).unwrap().pop().unwrap();
      analyse(&Session::builder().build(), &txn, plan)
    }).unwrap_err()
  }

  // Analyses `sql` against tables t(a INT, b INT, c TEXT), u(a INT, c INT) and w, which has one
  // column of every type: w(bo BOOL, i INT, l BIGINT, f FLOAT, d DOUBLE, s TEXT).
  fn analyse_sql(sql: &str) -> Res<LogicalPlan> {
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::INT), ("b", Type::INT), ("c", Type::TEXT)]);
    setup_table(&mut dbc, "u", &[("a", Type::INT), ("c", Type::INT)]);
    setup_table(
      &mut dbc,
      "w",
      &[
        ("bo", Type::BOOL), ("i", Type::INT), ("l", Type::BIGINT),
        ("f", Type::FLOAT), ("d", Type::DOUBLE), ("s", Type::TEXT),
      ]
    );
    dbc.with_txn(false, |txn| {
      let plan = crate::sql::parser::parse(sql).unwrap().pop().unwrap();
      analyse(&Session::builder().build(), &txn, plan)
    })
  }

  // Returns the keys of a Sort at the root and its child.
  fn root_sort(plan: LogicalPlan) -> (Vec<SortKey>, Rc<LogicalPlan>) {
    match plan {
      LogicalPlan::Sort(keys, child) => (keys.as_ref().clone(), child),
      other => panic!("expected Sort, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_order_by_output_column() {
    // The key refers to the position of the column in the projection's output.
    let (keys, child) = root_sort(analyse_sql("select b, a from t order by a").unwrap());
    assert_eq!(keys, vec![sort_key(input_ref(1, "a", Type::INT, true), true, false)]);
    assert!(matches!(child.as_ref(), LogicalPlan::Project(_, _)));
  }

  #[test]
  fn test_analyse_order_by_direction_and_nulls() {
    let (keys, _) = root_sort(
      analyse_sql("select a, b from t order by a desc, b asc nulls first").unwrap()
    );
    assert_eq!(
      keys,
      vec![
        sort_key(input_ref(0, "a", Type::INT, true), false, true),
        sort_key(input_ref(1, "b", Type::INT, true), true, true),
      ]
    );
  }

  #[test]
  fn test_analyse_order_by_alias() {
    let (keys, _) = root_sort(analyse_sql("select c as name, a from t order by name").unwrap());
    assert_eq!(keys, vec![sort_key(input_ref(0, "name", Type::TEXT, true), true, false)]);
  }

  #[test]
  fn test_analyse_order_by_position() {
    let (keys, _) = root_sort(analyse_sql("select a, b from t order by 2 desc, 1").unwrap());
    assert_eq!(
      keys,
      vec![
        sort_key(input_ref(1, "b", Type::INT, true), false, true),
        sort_key(input_ref(0, "a", Type::INT, true), true, false),
      ]
    );
  }

  #[test]
  fn test_analyse_order_by_position_out_of_range() {
    for sql in [
      "select a from t order by 0",
      "select a from t order by 2",
      "select a, b from t order by 1, 3",
    ] {
      let err = analyse_sql(sql).unwrap_err();
      assert!(
        err.to_string().contains("ORDER BY position"),
        "{}: unexpected error {}", sql, err
      );
    }
  }

  #[test]
  fn test_analyse_order_by_other_constants_are_expressions() {
    // Only a bare integer literal is a position.
    let (keys, _) = root_sort(analyse_sql("select a from t order by -1, 'x'").unwrap());
    assert_eq!(keys.len(), 2);
    assert_eq!(keys[0].expr.as_ref(), &_minus(int(1)));
    assert_eq!(keys[1].expr.as_ref(), &string("x"));
  }

  #[test]
  fn test_analyse_order_by_expression() {
    // INT + DOUBLE is widened by type resolution like in any other expression.
    let (keys, _) = root_sort(analyse_sql("select a from t order by a + 1.5").unwrap());
    assert_eq!(
      keys[0].expr.as_ref(),
      &add(cast(input_ref(0, "a", Type::INT, true), Type::DOUBLE), double(1.5))
    );
  }

  #[test]
  fn test_analyse_order_by_column_not_selected() {
    // The sort moves below the projection and reads the table's own columns.
    match analyse_sql("select a from t order by b").unwrap() {
      LogicalPlan::Project(exprs, child) => {
        assert_eq!(exprs.len(), 1);
        match child.as_ref() {
          LogicalPlan::Sort(keys, grandchild) => {
            assert_eq!(keys.len(), 1);
            assert!(matches!(keys[0].expr.as_ref(), Expression::ColumnRef(_, _, _, 1)));
            assert!(matches!(grandchild.as_ref(), LogicalPlan::TableScan(_, _, _)));
          },
          other => panic!("expected Sort, got {:?}", other),
        }
      },
      other => panic!("expected Project, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_order_by_mixed_selected_and_not_selected() {
    // A position in the same list refers to the select list, even when the sort moves below.
    match analyse_sql("select a + 1 as x from t order by 1, b").unwrap() {
      LogicalPlan::Project(_, child) => {
        match child.as_ref() {
          LogicalPlan::Sort(keys, _) => {
            assert_eq!(keys.len(), 2);
            // The alias is dropped, the expression is evaluated against the table's rows.
            assert!(matches!(keys[0].expr.as_ref(), Expression::Add(_, _)));
            assert!(matches!(keys[1].expr.as_ref(), Expression::ColumnRef(_, _, _, 1)));
          },
          other => panic!("expected Sort, got {:?}", other),
        }
      },
      other => panic!("expected Project, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_order_by_output_name_wins_over_input() {
    // `a` is both an output alias and an input column: the output column is used.
    let (keys, _) = root_sort(analyse_sql("select b as a from t order by a").unwrap());
    assert_eq!(keys, vec![sort_key(input_ref(0, "a", Type::INT, true), true, false)]);
  }

  #[test]
  fn test_analyse_order_by_unknown_column() {
    let err = analyse_sql("select a from t order by zzz").unwrap_err();
    assert!(err.to_string().contains("Unknown expressions found"), "{}", err);
    // The fallback does not apply when the child is not a projection.
    let err = analyse_sql("select * from (select a from t) s order by b").unwrap_err();
    assert!(err.to_string().contains("Unknown expressions found"), "{}", err);
  }

  #[test]
  fn test_analyse_order_by_ambiguous_output_column() {
    let err = analyse_sql("select a, a from t order by a").unwrap_err();
    assert!(err.to_string().contains("Duplicate expressions found"), "{}", err);
  }

  #[test]
  fn test_analyse_order_by_subquery_and_limit() {
    match analyse_sql("select * from (select b, a from t order by a) s order by b limit 3")
      .unwrap()
    {
      LogicalPlan::Limit(3, child) => {
        match child.as_ref() {
          LogicalPlan::Sort(keys, grandchild) => {
            assert_eq!(
              keys.as_ref(),
              &vec![sort_key(input_ref(0, "b", Type::INT, true), true, false)]
            );
            assert!(matches!(grandchild.as_ref(), LogicalPlan::Project(_, _)));
          },
          other => panic!("expected Sort, got {:?}", other),
        }
      },
      other => panic!("expected Limit, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_order_by_without_from() {
    let (keys, child) = root_sort(analyse_sql("select 2 as x order by 1").unwrap());
    assert_eq!(keys.len(), 1);
    assert!(matches!(child.as_ref(), LogicalPlan::Project(_, _)));
  }

  // Returns the type, condition and children of the first Join in `sql`.
  fn find_join(
    sql: &str
  ) -> (JoinType, Option<Expression>, Rc<LogicalPlan>, Rc<LogicalPlan>) {
    fn find(
      plan: &LogicalPlan
    ) -> Option<(JoinType, Option<Expression>, Rc<LogicalPlan>, Rc<LogicalPlan>)> {
      if let LogicalPlan::Join(join_type, condition, left, right) = plan {
        let condition = condition.as_ref().map(|c| c.as_ref().clone());
        return Some((*join_type, condition, left.clone(), right.clone()));
      }
      trees::TreeNode::children(plan).into_iter().find_map(find)
    }
    find(&analyse_sql(sql).unwrap()).expect("expected a Join node")
  }

  fn join_condition(sql: &str) -> Expression {
    find_join(sql).1.expect("expected a join condition")
  }

  #[test]
  fn test_analyse_join_plan_shape() {
    // Project(Join(TableScan t, TableScan u)). The condition and the projection read the joined
    // row by position: t(a, b, c) is 0..3 and u(a, c) is 3..5. `_rowid_` is not part of it.
    match analyse_sql("select * from t join u on t.a = u.a").unwrap() {
      LogicalPlan::Project(exprs, child) => {
        assert_eq!(exprs.len(), 5);
        match child.as_ref() {
          LogicalPlan::Join(JoinType::Inner, Some(condition), left, right) => {
            assert_eq!(
              condition.as_ref(),
              &equals(input_ref(0, "a", Type::INT, true), input_ref(3, "a", Type::INT, true))
            );
            assert!(matches!(left.as_ref(), LogicalPlan::TableScan(_, _, _)));
            assert!(matches!(right.as_ref(), LogicalPlan::TableScan(_, _, _)));
          },
          other => panic!("expected Join, got {:?}", other),
        }
      },
      other => panic!("expected Project, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_join_types() {
    let cases = [
      ("select * from t join u on t.a = u.a", JoinType::Inner),
      ("select * from t inner join u on t.a = u.a", JoinType::Inner),
      ("select * from t left join u on t.a = u.a", JoinType::Left),
      ("select * from t left outer join u on t.a = u.a", JoinType::Left),
      ("select * from t right join u on t.a = u.a", JoinType::Right),
      ("select * from t full outer join u on t.a = u.a", JoinType::Full),
    ];
    for (sql, expected) in cases {
      let (join_type, condition, _, _) = find_join(sql);
      assert_eq!(join_type, expected, "{}", sql);
      assert!(condition.is_some(), "{}", sql);
    }
  }

  #[test]
  fn test_analyse_cross_join_has_no_condition() {
    for sql in ["select * from t cross join u", "select * from t, u"] {
      let (join_type, condition, _, _) = find_join(sql);
      assert_eq!(join_type, JoinType::Cross, "{}", sql);
      assert_eq!(condition, None, "{}", sql);
    }
  }

  #[test]
  fn test_analyse_join_output_columns() {
    let sql = "select * from t join u on t.a = u.a";
    assert_eq!(output_names(sql), vec!["a", "b", "c", "a", "c"]);
    assert_eq!(
      output_types(sql),
      vec![Type::INT, Type::INT, Type::TEXT, Type::INT, Type::INT]
    );
  }

  #[test]
  fn test_analyse_join_star_of_one_side() {
    assert_eq!(output_names("select t.* from t join u on t.a = u.a"), vec!["a", "b", "c"]);
    assert_eq!(output_names("select u.* from t join u on t.a = u.a"), vec!["a", "c"]);
    assert_eq!(
      output_names("select u.*, t.b from t join u on t.a = u.a"),
      vec!["a", "c", "b"]
    );
    assert_eq!(
      output_names("select x.* from t x join u y on x.a = y.a"),
      vec!["a", "b", "c"]
    );
    assert!(analysis_err_message("select v.* from t join u on t.a = u.a").contains("Unknown"));
  }

  #[test]
  fn test_analyse_join_qualified_columns_by_position() {
    let exprs = project_exprs("select u.c, t.b, u.a from t join u on t.a = u.a");
    assert_eq!(
      exprs,
      vec![
        input_ref(4, "c", Type::INT, true),
        input_ref(1, "b", Type::INT, true),
        input_ref(3, "a", Type::INT, true),
      ]
    );
  }

  #[test]
  fn test_analyse_join_unqualified_column_of_one_side() {
    // `b` only exists in t and `c` is in both.
    assert_eq!(
      project_exprs("select b from t join u on t.a = u.a"),
      vec![input_ref(1, "b", Type::INT, true)]
    );
  }

  #[test]
  fn test_analyse_join_ambiguous_column() {
    let message = analysis_err_message("select a from t join u on t.a = u.a");
    assert!(message.contains("Duplicate expressions found"), "{}", message);
    let message = analysis_err_message("select * from t join u on a = 1");
    assert!(message.contains("Duplicate expressions found"), "{}", message);
    let message = analysis_err_message("select c from t join u on t.a = u.a");
    assert!(message.contains("Duplicate expressions found"), "{}", message);
    assert!(analyse_sql("select t.c, u.c from t join u on t.a = u.a").is_ok());
  }

  #[test]
  fn test_analyse_join_unknown_columns() {
    for sql in [
      "select * from t join u on t.zzz = u.a",
      "select * from t join u on t.a = v.a",
      "select x.a from t join u on t.a = u.a",
      "select zzz from t join u on t.a = u.a",
      // The tables that come later in the chain are not visible to a condition.
      "select * from t join u on t.a = w.i join w on t.a = w.i",
    ] {
      let message = analysis_err_message(sql);
      assert!(message.contains("Unknown expressions found"), "{}: {}", sql, message);
    }
  }

  #[test]
  fn test_analyse_join_condition_must_be_bool() {
    for sql in [
      "select * from t join u on t.a",
      "select * from t join u on 'x'",
      "select * from t join u on t.a + u.a",
    ] {
      let message = analysis_err_message(sql);
      assert!(message.contains("Join condition"), "{}: {}", sql, message);
      assert!(message.contains("must be BOOL"), "{}: {}", sql, message);
    }
    assert!(analyse_sql("select * from t join u on true").is_ok());
    assert!(analyse_sql("select * from t join u on t.a > u.a and t.b is null").is_ok());
  }

  #[test]
  fn test_analyse_join_condition_rejects_aggregates() {
    for sql in [
      "select * from t join u on count(*) > 1",
      "select * from t join u on sum(t.a) = u.a",
    ] {
      assert_eq!(
        analyse_sql(sql).unwrap_err(),
        Error::SQLAnalysisError("Aggregate functions are not allowed in JOIN conditions".into()),
        "{}",
        sql
      );
    }
  }

  #[test]
  fn test_analyse_join_condition_types_are_resolved() {
    // t.a is INT and w.l is BIGINT: the INT side is widened.
    match join_condition("select * from t join w on t.a = w.l") {
      Expression::Equals(left, right) => {
        assert!(
          matches!(left.as_ref(), Expression::Cast(_, tpe) if **tpe == Type::BIGINT),
          "{:?}",
          left
        );
        assert!(matches!(right.as_ref(), Expression::InputRef(5, _, _, _)), "{:?}", right);
      },
      other => panic!("expected Equals, got {:?}", other),
    }
    // Incomparable types are an error, as they are in WHERE.
    assert!(analyse_sql("select * from t join w on t.a = w.s").is_err());
  }

  #[test]
  fn test_analyse_join_chain_is_left_associative() {
    // (t JOIN u) JOIN w: the second condition reads the columns of t, u and w by position.
    let (join_type, condition, left, right) =
      find_join("select * from t join u on t.a = u.a left join w on w.i = t.b");
    assert_eq!(join_type, JoinType::Left);
    assert_eq!(
      condition,
      Some(equals(input_ref(6, "i", Type::INT, true), input_ref(1, "b", Type::INT, true)))
    );
    assert!(matches!(left.as_ref(), LogicalPlan::Join(JoinType::Inner, Some(_), _, _)));
    assert!(matches!(right.as_ref(), LogicalPlan::TableScan(_, _, _)));
    assert_eq!(
      output_names("select * from t join u on t.a = u.a left join w on w.i = t.b").len(),
      11
    );
  }

  #[test]
  fn test_analyse_join_comma_and_where() {
    // The WHERE clause is applied to the joined rows.
    match analyse_sql("select t.a from t, u where t.a = u.a").unwrap() {
      LogicalPlan::Project(_, child) => match child.as_ref() {
        LogicalPlan::Filter(condition, grandchild) => {
          assert_eq!(
            condition.as_ref(),
            &equals(input_ref(0, "a", Type::INT, true), input_ref(3, "a", Type::INT, true))
          );
          assert!(matches!(grandchild.as_ref(), LogicalPlan::Join(JoinType::Cross, None, _, _)));
        },
        other => panic!("expected Filter, got {:?}", other),
      },
      other => panic!("expected Project, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_join_table_aliases() {
    assert_eq!(
      project_exprs("select x.a, y.b from t x join t y on x.a = y.a"),
      vec![input_ref(0, "a", Type::INT, true), input_ref(4, "b", Type::INT, true)]
    );
    assert_eq!(
      join_condition("select * from t as x join t as y on x.a = y.b"),
      equals(input_ref(0, "a", Type::INT, true), input_ref(4, "b", Type::INT, true))
    );
    // The alias replaces the table name.
    let message = analysis_err_message("select t.a from t x join u on x.a = u.a");
    assert!(message.contains("Unknown expressions found"), "{}", message);
  }

  #[test]
  fn test_analyse_join_table_with_itself_needs_aliases() {
    let message = analysis_err_message("select t.a from t join t on true");
    assert!(message.contains("Duplicate expressions found"), "{}", message);
    let message = analysis_err_message("select * from t join t on t.a = t.a");
    assert!(message.contains("Duplicate expressions found"), "{}", message);
    assert!(analyse_sql("select * from t join t on true").is_ok());
  }

  #[test]
  fn test_analyse_join_subqueries() {
    assert_eq!(
      project_exprs("select s.a, u.c from (select a from t) s join u on s.a = u.a"),
      vec![input_ref(0, "a", Type::INT, true), input_ref(2, "c", Type::INT, true)]
    );
    assert_eq!(
      output_names("select * from (select a, b from t) p join (select c from u) q on p.a = q.c"),
      vec!["a", "b", "c"]
    );
    // A join in a subquery.
    assert_eq!(
      output_names("select s.c from (select u.c from t join u on t.a = u.a) s"),
      vec!["c"]
    );
    // A subquery without an alias is not ambiguous with the other side.
    assert!(analyse_sql("select * from (select a from t) join u on true").is_ok());
  }

  #[test]
  fn test_analyse_join_hides_rowid() {
    assert!(analyse_sql("select _rowid_ from t").is_ok());
    let message = analysis_err_message("select _rowid_ from t join u on t.a = u.a");
    assert!(message.contains("Unknown expressions found"), "{}", message);
    let message = analysis_err_message("select t._rowid_ from t join u on t.a = u.a");
    assert!(message.contains("Unknown expressions found"), "{}", message);
  }

  #[test]
  fn test_analyse_join_with_group_by_and_order_by() {
    let (groups, aggregates) =
      aggregate_node("select u.c, count(*), max(t.b) from t join u on t.a = u.a group by u.c");
    assert_eq!(groups, vec![input_ref(4, "c", Type::INT, true)]);
    assert_eq!(aggregates.len(), 2);
    let message = analysis_err_message(
      "select c, count(*) from t join u on t.a = u.a group by u.c"
    );
    assert!(message.contains("Duplicate expressions found"), "{}", message);
    let message = analysis_err_message(
      "select t.a, count(*) from t join u on t.a = u.a group by u.c"
    );
    assert!(message.contains("must appear in the GROUP BY"), "{}", message);
    assert!(analyse_sql("select t.a, u.c from t join u on t.a = u.a order by u.c").is_ok());
    assert!(analyse_sql("select t.a from t join u on t.a = u.a order by u.c desc limit 2").is_ok());
  }

  #[test]
  fn test_analyse_join_explain_and_insert() {
    assert!(analyse_sql("explain select * from t join u on t.a = u.a").is_ok());
    assert!(analyse_sql("insert into t select u.a, u.c, 'x' from t join u on t.a = u.a").is_ok());
  }

  //=============================
  // unify_local_relation_types
  //=============================

  fn unify(mut rows: Vec<Vec<Expression>>) -> Res<(bool, Vec<Vec<Expression>>)> {
    let changed = unify_local_relation_types(&mut rows)?;
    Ok((changed, rows))
  }

  #[test]
  fn test_unify_local_relation_same_types_no_change() {
    let rows = vec![vec![int(1), string("a")], vec![int(2), string("b")]];
    assert_eq!(unify(rows.clone()), Ok((false, rows)));
  }

  #[test]
  fn test_unify_local_relation_empty_and_single_row() {
    assert_eq!(unify(vec![]), Ok((false, vec![])));
    assert_eq!(unify(vec![vec![int(1)]]), Ok((false, vec![vec![int(1)]])));
    assert_eq!(unify(vec![vec![]]), Ok((false, vec![vec![]])));
  }

  #[test]
  fn test_unify_local_relation_widens_narrower_rows() {
    let rows = vec![vec![int(1), int(1)], vec![bigint(2), double(2.5)], vec![int(3), int(3)]];
    assert_eq!(
      unify(rows),
      Ok((
        true,
        vec![
          vec![cast(int(1), Type::BIGINT), cast(int(1), Type::DOUBLE)],
          vec![bigint(2), double(2.5)],
          vec![cast(int(3), Type::BIGINT), cast(int(3), Type::DOUBLE)],
        ]
      ))
    );
  }

  #[test]
  fn test_unify_local_relation_null_in_first_row() {
    let rows = vec![vec![null()], vec![int(1)], vec![null()]];
    assert_eq!(
      unify(rows),
      Ok((
        true,
        vec![vec![cast(null(), Type::INT)], vec![int(1)], vec![cast(null(), Type::INT)]]
      ))
    );
  }

  #[test]
  fn test_unify_local_relation_null_in_later_row() {
    let rows = vec![vec![string("a")], vec![null()]];
    assert_eq!(
      unify(rows),
      Ok((true, vec![vec![string("a")], vec![cast(null(), Type::TEXT)]]))
    );
  }

  #[test]
  fn test_unify_local_relation_only_nulls_stays_null() {
    let rows = vec![vec![null(), int(1)], vec![null(), int(2)]];
    assert_eq!(unify(rows.clone()), Ok((false, rows)));
  }

  #[test]
  fn test_unify_local_relation_incompatible_types() {
    for (rows, expected) in [
      (vec![vec![int(1)], vec![string("a")]], "INT and TEXT in column 1"),
      (
        vec![vec![string("a"), int(1)], vec![string("b"), boolean(true)]],
        "INT and BOOL in column 2"
      ),
      (vec![vec![boolean(true)], vec![bigint(1)]], "BOOL and BIGINT in column 1"),
    ] {
      let err = unify(rows).unwrap_err();
      assert!(err.to_string().contains(expected), "{} not in {}", expected, err);
    }
  }

  #[test]
  fn test_unify_local_relation_ragged_rows() {
    let err = unify(vec![vec![int(1)], vec![int(2), int(3)]]).unwrap_err();
    assert!(err.to_string().contains("same number of values"), "{}", err);
  }

  #[test]
  fn test_widest_type() {
    assert_eq!(widest_type(&Type::INT, &Type::INT), Ok(Type::INT));
    assert_eq!(widest_type(&Type::INT, &Type::BIGINT), Ok(Type::BIGINT));
    assert_eq!(widest_type(&Type::DOUBLE, &Type::FLOAT), Ok(Type::DOUBLE));
    assert_eq!(widest_type(&Type::NULL, &Type::TEXT), Ok(Type::TEXT));
    assert_eq!(widest_type(&Type::BOOL, &Type::NULL), Ok(Type::BOOL));
    assert_eq!(widest_type(&Type::NULL, &Type::NULL), Ok(Type::NULL));
    assert_eq!(widest_type(&Type::TEXT, &Type::TEXT), Ok(Type::TEXT));
    assert!(widest_type(&Type::TEXT, &Type::INT).is_err());
    assert!(widest_type(&Type::BOOL, &Type::INT).is_err());
  }

  #[test]
  fn test_analyse_values_unified_before_insert() {
    // The query below the INSERT has one type per column: the first row is widened too.
    let mut dbc = init_db();
    setup_table(&mut dbc, "t", &[("a", Type::BIGINT)]);
    let result = dbc.with_txn(false, |txn| {
      let plan = insert_into_values(None, "t", vec![], vec![vec![int(1)], vec![bigint(2)]]);
      analyse(&Session::builder().build(), &txn, plan)
    });
    match result.unwrap() {
      LogicalPlan::InsertInto(_, _, _, query) => {
        match query.as_ref() {
          LogicalPlan::LocalRelation(rows) => {
            assert_eq!(rows.as_ref(), &vec![vec![cast(int(1), Type::BIGINT)], vec![bigint(2)]]);
          },
          other => panic!("expected LocalRelation, got {:?}", other),
        }
      },
      other => panic!("expected InsertInto, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_table_alias_replaces_table_name() {
    assert!(analyse_sql("select x.a from t x").is_ok());
    assert!(analyse_sql("select x.a, x.b from t as x where x.a > 1").is_ok());
    // The table name and the schema-qualified name are hidden by the alias.
    for sql in ["select t.a from t x", "select default.t.a from t x"] {
      let err = analyse_sql_err(sql);
      assert!(err.to_string().contains("Unknown expressions found"), "{}: {}", sql, err);
    }
  }

  #[test]
  fn test_analyse_table_without_alias_keeps_its_names() {
    assert!(analyse_sql("select t.a from t").is_ok());
    assert!(analyse_sql("select default.t.a from t").is_ok());
  }

  #[test]
  fn test_analyse_star_with_unknown_qualifier() {
    for sql in ["select zzz.* from t", "select t.*, zzz.* from t", "select t.* from t x"] {
      let err = analyse_sql_err(sql);
      assert!(err.to_string().contains("Unknown expressions found"), "{}: {}", sql, err);
    }
    assert!(analyse_sql("select t.* from t").is_ok());
    assert!(analyse_sql("select default.t.* from t").is_ok());
    assert!(analyse_sql("select x.* from t x").is_ok());
  }

  // Returns the expressions of the top-level projection of `sql`.
  fn project_exprs(sql: &str) -> Vec<Expression> {
    match analyse_sql(sql).unwrap() {
      LogicalPlan::Project(exprs, _) => exprs.as_ref().clone(),
      other => panic!("expected Project, got {:?}", other),
    }
  }

  fn analysis_err_message(sql: &str) -> String {
    analyse_sql(sql).unwrap_err().to_string()
  }

  // Returns the grouping expressions and the aggregate functions of the Aggregate node of `sql`.
  fn aggregate_node(sql: &str) -> (Vec<Expression>, Vec<Expression>) {
    fn find(plan: &LogicalPlan) -> Option<(Vec<Expression>, Vec<Expression>)> {
      if let LogicalPlan::Aggregate(groups, aggregates, _) = plan {
        return Some((groups.as_ref().clone(), aggregates.as_ref().clone()));
      }
      trees::TreeNode::children(plan).into_iter().find_map(find)
    }
    find(&analyse_sql(sql).unwrap()).expect("expected an Aggregate node")
  }

  #[test]
  fn test_analyse_aggregate_functions_are_resolved() {
    let (groups, aggregates) =
      aggregate_node("select count(*), count(a), sum(a), avg(a), min(a), max(a) from t");
    assert!(groups.is_empty());
    let kinds: Vec<AggregateKind> = aggregates.iter().map(|e| match e {
      Expression::AggregateFunction(kind, _) => *kind,
      other => panic!("expected AggregateFunction, got {:?}", other),
    }).collect();
    assert_eq!(
      kinds,
      vec![
        AggregateKind::Count, AggregateKind::Count, AggregateKind::Sum,
        AggregateKind::Avg, AggregateKind::Min, AggregateKind::Max
      ]
    );
    // COUNT(*) has no argument, the others have a resolved one.
    assert!(matches!(&aggregates[0], Expression::AggregateFunction(_, None)));
    assert!(matches!(&aggregates[1], Expression::AggregateFunction(_, Some(_))));
    // The projection reads the results, it does not contain aggregate functions.
    let exprs = project_exprs("select count(*), sum(a) from t");
    assert!(exprs.iter().all(|e| !e.contains_aggregate()));
  }

  #[test]
  fn test_analyse_aggregate_function_names_are_case_insensitive() {
    let (_, aggregates) = aggregate_node("select COUNT(*), Sum(a), MAX(b) from t");
    assert!(matches!(&aggregates[0], Expression::AggregateFunction(AggregateKind::Count, None)));
    assert!(matches!(&aggregates[1], Expression::AggregateFunction(AggregateKind::Sum, Some(_))));
    assert!(matches!(&aggregates[2], Expression::AggregateFunction(AggregateKind::Max, Some(_))));
  }

  #[test]
  fn test_analyse_aggregate_function_result_types() {
    // Table t is (a INT, b INT, c TEXT); u is (a INT, c INT).
    let types = |sql: &str| -> Vec<Type> {
      project_exprs(sql).iter().map(|e| e.data_type().unwrap()).collect()
    };
    assert_eq!(
      types("select count(*), count(a), count(c), count(null) from t"),
      vec![Type::BIGINT; 4]
    );
    assert_eq!(
      types("select sum(a), sum(a + 1), sum(cast(a as bigint)) from t"),
      vec![Type::BIGINT, Type::BIGINT, Type::BIGINT]
    );
    assert_eq!(
      types("select sum(cast(a as float)), sum(cast(a as double)), sum(null) from t"),
      vec![Type::FLOAT, Type::DOUBLE, Type::NULL]
    );
    assert_eq!(
      types("select avg(a), avg(cast(a as float)), avg(null) from t"),
      vec![Type::DOUBLE; 3]
    );
    assert_eq!(
      types("select min(a), max(c), min(cast(a as double)), max(a > 1), min(null) from t"),
      vec![Type::INT, Type::TEXT, Type::DOUBLE, Type::BOOL, Type::NULL]
    );
  }

  #[test]
  fn test_analyse_aggregate_function_nullable() {
    let exprs = project_exprs("select count(*), count(a), sum(a), avg(a), min(a), max(a) from t");
    let nullable: Vec<bool> = exprs.iter().map(|e| e.nullable().unwrap()).collect();
    assert_eq!(nullable, vec![false, false, true, true, true, true]);
  }

  #[test]
  fn test_analyse_aggregate_function_in_expression() {
    // Aggregates can be used inside other expressions, and take expressions as arguments.
    let sql = "select count(*) + 1, -sum(a), max(a + b) as m from t";
    let exprs = project_exprs(sql);
    assert_eq!(exprs.len(), 3);
    assert_eq!(exprs[0].data_type().unwrap(), Type::BIGINT);
    assert_eq!(exprs[1].data_type().unwrap(), Type::BIGINT);
    assert_eq!(exprs[2].data_type().unwrap(), Type::INT);
    assert_eq!(exprs[2].name(), "m");
    let (_, aggregates) = aggregate_node(sql);
    assert_eq!(aggregates.len(), 3);
  }

  #[test]
  fn test_analyse_aggregate_function_argument_type_errors() {
    assert_eq!(
      analysis_err_message("select sum(c) from t"),
      "Analysis error: sum does not support an argument of type TEXT"
    );
    assert_eq!(
      analysis_err_message("select avg(c) from t"),
      "Analysis error: avg does not support an argument of type TEXT"
    );
    assert_eq!(
      analysis_err_message("select sum(a > 1) from t"),
      "Analysis error: sum does not support an argument of type BOOL"
    );
    assert_eq!(
      analysis_err_message("select avg(a = 1) from t"),
      "Analysis error: avg does not support an argument of type BOOL"
    );
  }

  #[test]
  fn test_analyse_aggregate_function_argument_errors() {
    let cases = [
      ("select f(a) from t", "Unknown function f"),
      ("select count() from t", "count takes exactly one argument, got 0"),
      ("select count(a, b) from t", "count takes exactly one argument, got 2"),
      ("select sum(*) from t", "sum does not accept *"),
      ("select max(t.*) from t", "max does not accept *"),
      ("select count(t.*) from t", "count does not accept a qualified *, use count(*)"),
      (
        "select max(sum(a)) from t",
        "Aggregate function max cannot contain an aggregate function"
      ),
      (
        "select count(a + count(*)) from t",
        "Aggregate function count cannot contain an aggregate function"
      ),
    ];
    for (sql, message) in cases {
      let err = analysis_err_message(sql);
      assert!(err.contains(message), "{}: expected '{}', got '{}'", sql, message, err);
    }
  }

  #[test]
  fn test_analyse_aggregate_function_not_allowed_in_where() {
    for sql in ["select a from t where count(*) > 1", "select a from t where max(a) = a"] {
      assert_eq!(
        analysis_err_message(sql),
        "Analysis error: Aggregate functions are not allowed in WHERE",
        "{}",
        sql
      );
    }
  }

  #[test]
  fn test_analyse_aggregate_function_with_qualified_arguments() {
    assert!(analyse_sql("select sum(t.a), count(t.b) from t").is_ok());
    assert!(analyse_sql("select sum(x.a) from t x").is_ok());
    assert!(analyse_sql("select sum(t.a) from t x").is_err());
    assert!(analyse_sql("select max(u.c), min(t.c) from t, u").is_ok());
    assert!(analyse_sql("select max(c) from t, u").is_err()); // ambiguous
  }

  #[test]
  fn test_analyse_function_arguments_are_resolved_first() {
    // An unknown column inside a function call is reported before the function itself.
    let err = analyse_sql("select max(zzz) from t").unwrap_err();
    assert!(err.to_string().contains("Unknown expressions found"), "{}", err);
  }

  //===================
  // Aggregate queries
  //===================

  // Returns the types of the output columns of `sql`.
  fn output_types(sql: &str) -> Vec<Type> {
    match analyse_sql(sql).unwrap() {
      LogicalPlan::Project(exprs, _) => exprs.iter().map(|e| e.data_type().unwrap()).collect(),
      other => panic!("expected Project, got {:?}", other),
    }
  }

  fn output_names(sql: &str) -> Vec<String> {
    project_exprs(sql).iter().map(|e| e.name().to_string()).collect()
  }

  #[test]
  fn test_analyse_group_by_plan_shape() {
    // Project(Aggregate(TableScan)), the projection reads the output of the aggregate.
    match analyse_sql("select a, count(*) from t group by a").unwrap() {
      LogicalPlan::Project(exprs, child) => {
        assert_eq!(exprs.len(), 2);
        assert!(matches!(&exprs[0], Expression::InputRef(0, name, _, _) if name.as_str() == "a"));
        assert!(
          matches!(&exprs[1], Expression::InputRef(1, name, _, _) if name.as_str() == "count")
        );
        match child.as_ref() {
          LogicalPlan::Aggregate(groups, aggregates, grandchild) => {
            assert_eq!(groups.len(), 1);
            assert!(matches!(&groups[0], Expression::ColumnRef(_, _, _, 0)));
            assert_eq!(aggregates.len(), 1);
            assert!(matches!(grandchild.as_ref(), LogicalPlan::TableScan(_, _, _)));
          },
          other => panic!("expected Aggregate, got {:?}", other),
        }
      },
      other => panic!("expected Project, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_having_is_a_filter_over_the_aggregate() {
    match analyse_sql("select a from t group by a having count(*) > 1").unwrap() {
      LogicalPlan::Project(_, child) => match child.as_ref() {
        LogicalPlan::Filter(condition, grandchild) => {
          assert!(!condition.contains_aggregate());
          assert_eq!(condition.data_type().unwrap(), Type::BOOL);
          assert!(matches!(grandchild.as_ref(), LogicalPlan::Aggregate(_, _, _)));
        },
        other => panic!("expected Filter, got {:?}", other),
      },
      other => panic!("expected Project, got {:?}", other),
    }
  }

  #[test]
  fn test_analyse_having_aggregate_that_is_not_selected() {
    let (_, aggregates) = aggregate_node("select a from t group by a having max(b) > 1");
    assert_eq!(aggregates.len(), 1);
    assert_eq!(output_names("select a from t group by a having max(b) > 1"), vec!["a"]);
  }

  #[test]
  fn test_analyse_equal_aggregates_are_computed_once() {
    let sql = "select count(*), count(*) + 1, sum(a), sum(a) * 2 from t having sum(a) > 1";
    let (_, aggregates) = aggregate_node(sql);
    assert_eq!(aggregates.len(), 2);
    // Different arguments are different aggregates.
    let (_, aggregates) = aggregate_node("select sum(a), sum(b), sum(a + b) from t");
    assert_eq!(aggregates.len(), 3);
  }

  #[test]
  fn test_analyse_having_without_group_by_is_one_group() {
    let (groups, aggregates) = aggregate_node("select count(*) from t having count(*) > 2");
    assert!(groups.is_empty());
    assert_eq!(aggregates.len(), 1);
    let (groups, _) = aggregate_node("select 1 from t having true");
    assert!(groups.is_empty());
  }

  #[test]
  fn test_analyse_group_by_expressions() {
    // A grouping expression is recognised in the select list when it is the same expression.
    assert!(analyse_sql("select a + 1, count(*) from t group by a + 1").is_ok());
    // An expression over a grouping column is fine, and so is a constant.
    assert!(analyse_sql("select a + 1, 7, count(*) from t group by a").is_ok());
    assert!(analyse_sql("select cast(a as bigint), count(*) from t group by a").is_ok());
    assert!(analyse_sql("select a, b, count(*) from t group by a, b").is_ok());
    // Grouping by an expression does not make its columns available.
    let err = analysis_err_message("select a from t group by a + 1");
    assert!(err.contains("Column a must appear in the GROUP BY clause"), "{}", err);
    // The same column twice is one group.
    assert!(analyse_sql("select a, count(*) from t group by a, a").is_ok());
  }

  #[test]
  fn test_analyse_group_by_position_and_alias() {
    assert!(analyse_sql("select a, count(*) from t group by 1").is_ok());
    let (groups, _) = aggregate_node("select b as x, count(*) from t group by 1");
    assert!(matches!(&groups[0], Expression::ColumnRef(_, _, _, 1)));
    assert_eq!(output_names("select b as x, count(*) from t group by 1"), vec!["x", "count"]);
    for (sql, message) in [
      ("select a from t group by 0", "GROUP BY position 0 is not in select list"),
      ("select a from t group by 2", "GROUP BY position 2 is not in select list"),
      ("select count(*) from t group by 1", "Aggregate functions are not allowed in GROUP BY"),
      // Select aliases are not available in GROUP BY.
      ("select a as x from t group by x", "Unknown expressions found"),
    ] {
      let err = analysis_err_message(sql);
      assert!(err.contains(message), "{}: expected '{}', got '{}'", sql, message, err);
    }
  }

  #[test]
  fn test_analyse_aggregate_query_errors() {
    for (sql, message) in [
      ("select a, count(*) from t", "Column a must appear in the GROUP BY clause"),
      ("select a from t group by b", "Column a must appear in the GROUP BY clause"),
      ("select a from t having count(*) > 1", "Column a must appear in the GROUP BY clause"),
      ("select count(*) from t group by a having b > 1", "Column b must appear in the GROUP BY"),
      ("select count(*) from t group by count(*)", "not allowed in GROUP BY"),
      ("select count(*) from t group by sum(a)", "not allowed in GROUP BY"),
      ("select count(*) from t group by zzz", "Unknown expressions found"),
      ("select zzz, count(*) from t group by a", "Unknown expressions found"),
      ("select count(*) from t group by a having zzz > 1", "Unknown expressions found"),
      ("select a from t group by a having a", "BOOL"),
    ] {
      let err = analysis_err_message(sql);
      assert!(err.contains(message), "{}: expected '{}', got '{}'", sql, message, err);
    }
  }

  #[test]
  fn test_analyse_aggregate_order_by() {
    // The sort keys are the select list: aliases, positions, grouping columns.
    for sql in [
      "select a, count(*) as n from t group by a order by n desc",
      "select a, count(*) from t group by a order by 2, 1",
      "select a, count(*) from t group by a order by a",
      // A grouping column that is not selected.
      "select count(*) from t group by a order by a",
      "select count(*) as n from t order by n",
    ] {
      assert!(analyse_sql(sql).is_ok(), "{}: {:?}", sql, analyse_sql(sql).err());
    }
  }

  // Returns the keys of the first Sort of `sql` and its child.
  fn find_sort(sql: &str) -> (Vec<SortKey>, Rc<LogicalPlan>) {
    fn find(plan: &LogicalPlan) -> Option<(Vec<SortKey>, Rc<LogicalPlan>)> {
      if let LogicalPlan::Sort(keys, child) = plan {
        return Some((keys.as_ref().clone(), child.clone()));
      }
      trees::TreeNode::children(plan).into_iter().find_map(find)
    }
    find(&analyse_sql(sql).unwrap()).expect("expected a Sort node")
  }

  fn key_positions(keys: &[SortKey]) -> Vec<usize> {
    keys.iter().map(|key| match key.expr.as_ref() {
      Expression::InputRef(position, _, _, _) => *position,
      other => panic!("expected InputRef, got {:?}", other),
    }).collect()
  }

  #[test]
  fn test_analyse_aggregate_order_by_aggregate_not_selected() {
    // Project(Sort(Aggregate)): the aggregate is added to the operator and the sort reads it.
    let sql = "select a from t group by a order by count(*)";
    match analyse_sql(sql).unwrap() {
      LogicalPlan::Project(exprs, child) => {
        assert_eq!(exprs.as_ref(), &vec![input_ref(0, "a", Type::INT, true)]);
        match child.as_ref() {
          LogicalPlan::Sort(keys, grandchild) => {
            assert_eq!(
              keys.as_ref(),
              &vec![sort_key(input_ref(1, "count", Type::BIGINT, false), true, false)]
            );
            assert!(matches!(grandchild.as_ref(), LogicalPlan::Aggregate(_, _, _)));
          },
          other => panic!("expected Sort, got {:?}", other),
        }
      },
      other => panic!("expected Project, got {:?}", other),
    }
    let (groups, aggregates) = aggregate_node(sql);
    assert_eq!(groups.len(), 1);
    assert_eq!(aggregates, vec![agg(AggregateKind::Count, None)]);
  }

  #[test]
  fn test_analyse_aggregate_order_by_reuses_selected_aggregates() {
    // The select list and the key share the aggregate, which is computed once.
    let sql = "select a, count(*) from t group by a order by count(*) desc";
    let (groups, aggregates) = aggregate_node(sql);
    assert_eq!(groups.len(), 1);
    assert_eq!(aggregates.len(), 1);
    let (keys, _) = find_sort(sql);
    assert_eq!(key_positions(&keys), vec![1]);
    assert!(!keys[0].ascending);
    // A new aggregate is appended after the existing ones.
    let sql = "select a, count(*) from t group by a order by sum(b)";
    let (_, aggregates) = aggregate_node(sql);
    assert_eq!(aggregates.len(), 2);
    assert_eq!(key_positions(&find_sort(sql).0), vec![2]);
  }

  #[test]
  fn test_analyse_aggregate_order_by_with_having_keeps_the_filter_below_the_sort() {
    let sql = "select a from t group by a having count(*) > 1 order by sum(b)";
    match analyse_sql(sql).unwrap() {
      LogicalPlan::Project(_, child) => match child.as_ref() {
        LogicalPlan::Sort(keys, grandchild) => {
          // HAVING reads the count at position 1, the key reads the sum at position 2.
          assert_eq!(key_positions(keys), vec![2]);
          match grandchild.as_ref() {
            LogicalPlan::Filter(condition, aggregate) => {
              assert!(matches!(
                condition.as_ref(),
                Expression::GreaterThan(left, _)
                  if matches!(left.as_ref(), Expression::InputRef(1, _, _, _))
              ));
              assert!(matches!(aggregate.as_ref(), LogicalPlan::Aggregate(_, _, _)));
            },
            other => panic!("expected Filter, got {:?}", other),
          }
        },
        other => panic!("expected Sort, got {:?}", other),
      },
      other => panic!("expected Project, got {:?}", other),
    }
    assert_eq!(aggregate_node(sql).1.len(), 2);
  }

  #[test]
  fn test_analyse_aggregate_order_by_expressions_and_several_keys() {
    for sql in [
      "select a from t group by a order by sum(b) + count(*)",
      "select a from t group by a order by sum(b) desc, a",
      "select a, count(*) as n from t group by a order by max(b) nulls first, n desc, 1",
      "select count(*) from t group by a order by a + 1, min(b)",
      "select a from t group by a order by -sum(b), avg(b) * 2",
      "select a from t group by a order by case when count(*) > 1 then 0 else 1 end",
      // Without GROUP BY.
      "select max(a) from t order by min(b)",
      // The key can use a column that the grouping makes available by its qualifier.
      "select a from t group by a order by t.a, sum(t.b)",
      "select u.c from t join u on t.a = u.a group by u.c order by max(t.b)",
      "select a from t group by a order by sum(b) limit 1",
    ] {
      assert!(analyse_sql(sql).is_ok(), "{}: {:?}", sql, analyse_sql(sql).err());
    }
    // The grouping column is the one of the aggregate operator.
    let (keys, _) = find_sort("select a from t group by a order by sum(b) desc, a");
    assert_eq!(key_positions(&keys), vec![1, 0]);
    // Only the aggregates of the key are added once.
    let (_, aggregates) =
      aggregate_node("select a from t group by a order by sum(b), sum(b) + 1, sum(b) * 2");
    assert_eq!(aggregates.len(), 1);
  }

  #[test]
  fn test_analyse_aggregate_order_by_errors() {
    for (sql, message) in [
      (
        "select a from t order by count(*)",
        "Aggregate functions in ORDER BY require GROUP BY or an aggregate in the select list"
      ),
      (
        "select * from (select a, count(*) as n from t group by a) s order by sum(n)",
        "Aggregate functions in ORDER BY require GROUP BY or an aggregate in the select list"
      ),
      ("select a from t group by a order by sum(b) + b", "must appear in the GROUP BY clause"),
      ("select a from t group by a order by sum(zzz)", "Unknown expressions found"),
      // A select alias is not a column of the input of the aggregate.
      (
        "select a, count(*) as n from t group by a order by n + sum(b)",
        "Unknown expressions found"
      ),
      ("select a from t group by a order by sum(sum(b))", "cannot contain an aggregate"),
      ("select a from t group by a order by sum(c)", "sum does not support an argument"),
      ("select a from t group by a order by median(a)", "Unknown function median"),
      ("select a from t group by a order by sum(b), 3", "ORDER BY position 3 is not in"),
    ] {
      let err = analysis_err_message(sql);
      assert!(err.contains(message), "{}: expected '{}', got '{}'", sql, message, err);
    }
  }

  #[test]
  fn test_analyse_aggregate_order_by_qualified_grouping_column() {
    // The grouping column is reachable by its qualifier, as in a query without aggregates.
    assert!(analyse_sql("select a, count(*) from t group by a order by t.a").is_ok());
    assert!(analyse_sql("select count(*) from t group by t.a order by a").is_ok());
    assert!(analyse_sql("select s.a, count(*) from (select a from t) s group by s.a order by s.a")
      .is_ok());
    // The qualifier must name the table, and the column must be a grouping column.
    assert!(analyse_sql("select a, count(*) from t group by a order by u.a").is_err());
    assert!(analyse_sql("select a, count(*) from t group by a order by t.b").is_err());
    assert!(analyse_sql("select x.a, count(*) from t x group by x.a order by t.a").is_err());
  }

  #[test]
  fn test_analyse_aggregate_over_subquery_and_alias() {
    assert!(analyse_sql("select s.a, count(*) from (select a, b from t) s group by s.a").is_ok());
    assert!(analyse_sql("select x.a, sum(x.b) from t x group by x.a").is_ok());
    assert!(analyse_sql("select x.a, sum(t.b) from t x group by x.a").is_err());
    assert!(analyse_sql("select sum(s.b) from (select a, b from t) s").is_ok());
    // A column that is not grouped, in a subquery.
    assert!(analyse_sql("select s.b, count(*) from (select a, b from t) s group by s.a").is_err());
  }

  #[test]
  fn test_analyse_aggregate_output_names() {
    assert_eq!(
      output_names("select a, count(*), sum(b), avg(b), min(b), max(b) from t group by a"),
      vec!["a", "count", "sum", "avg", "min", "max"]
    );
    assert_eq!(
      output_names("select count(*) as n, sum(a) total, a + 1 from t group by a"),
      vec!["n", "total", "?col?"]
    );
  }

  //===================================
  // Types of aggregate query outputs
  //===================================

  #[test]
  fn test_analyse_aggregate_types_by_column_type() {
    // Table w has a column of every type.
    assert_eq!(
      output_types(
        "select count(*), count(bo), count(i), count(l), count(f), count(d), count(s) from w"
      ),
      vec![Type::BIGINT; 7]
    );
    assert_eq!(
      output_types("select sum(i), sum(l), sum(f), sum(d) from w"),
      vec![Type::BIGINT, Type::BIGINT, Type::FLOAT, Type::DOUBLE]
    );
    assert_eq!(output_types("select avg(i), avg(l), avg(f), avg(d) from w"), vec![Type::DOUBLE; 4]);
    assert_eq!(
      output_types("select min(bo), min(i), min(l), min(f), min(d), min(s) from w"),
      vec![Type::BOOL, Type::INT, Type::BIGINT, Type::FLOAT, Type::DOUBLE, Type::TEXT]
    );
    assert_eq!(
      output_types("select max(bo), max(i), max(l), max(f), max(d), max(s) from w"),
      vec![Type::BOOL, Type::INT, Type::BIGINT, Type::FLOAT, Type::DOUBLE, Type::TEXT]
    );
  }

  #[test]
  fn test_analyse_aggregate_rejects_unsupported_column_types() {
    for sql in ["select sum(s) from w", "select sum(bo) from w", "select avg(s) from w",
      "select avg(bo) from w"] {
      let err = analysis_err_message(sql);
      assert!(err.contains("does not support an argument of type"), "{}: {}", sql, err);
    }
  }

  #[test]
  fn test_analyse_aggregate_types_of_argument_expressions() {
    // The type of the argument follows the usual promotion rules, the result follows the
    // aggregate.
    assert_eq!(
      output_types("select sum(i + l), sum(i + 1), sum(i * 1.5), sum(f + 1) from w"),
      vec![Type::BIGINT, Type::BIGINT, Type::DOUBLE, Type::FLOAT]
    );
    assert_eq!(
      output_types("select avg(i / 2), avg(f), avg(i + d) from w"),
      vec![Type::DOUBLE; 3]
    );
    assert_eq!(
      output_types(
        "select min(i + l), max(i + 1.5), min(s || s), max(i > 1), min(cast(i as double)) from w"
      ),
      vec![Type::BIGINT, Type::DOUBLE, Type::TEXT, Type::BOOL, Type::DOUBLE]
    );
    assert_eq!(
      output_types(
        "select max(case when i > 1 then s end), sum(case when i > 1 then l else i end) from w"
      ),
      vec![Type::TEXT, Type::BIGINT]
    );
    assert_eq!(
      output_types("select count(i + l), count(s || 'x'), sum(-i), min(+l) from w"),
      vec![Type::BIGINT, Type::BIGINT, Type::BIGINT, Type::BIGINT]
    );
  }

  #[test]
  fn test_analyse_aggregate_types_of_null_arguments() {
    assert_eq!(
      output_types("select count(null), sum(null), avg(null), min(null), max(null) from w"),
      vec![Type::BIGINT, Type::NULL, Type::DOUBLE, Type::NULL, Type::NULL]
    );
  }

  #[test]
  fn test_analyse_aggregate_types_of_expressions_over_results() {
    // Arithmetic and comparison over aggregate results use the types of the results.
    assert_eq!(
      output_types("select count(*) + 1, sum(i) + l from w group by l"),
      vec![Type::BIGINT, Type::BIGINT]
    );
    assert_eq!(
      output_types("select sum(f) + sum(d), sum(i) * 1.5, avg(i) + 1, max(l) - min(i) from w"),
      vec![Type::DOUBLE, Type::DOUBLE, Type::DOUBLE, Type::BIGINT]
    );
    assert_eq!(
      output_types("select count(*) > 1, max(i) = min(l), sum(d) is null, not (avg(f) > 1) from w"),
      vec![Type::BOOL; 4]
    );
    assert_eq!(
      output_types(
        "select cast(count(*) as int), cast(sum(i) as text), cast(avg(l) as float) from w"
      ),
      vec![Type::INT, Type::TEXT, Type::FLOAT]
    );
  }

  #[test]
  fn test_analyse_group_by_column_types() {
    // The grouping columns keep their types.
    assert_eq!(
      output_types("select bo, i, l, f, d, s, count(*) from w group by bo, i, l, f, d, s"),
      vec![Type::BOOL, Type::INT, Type::BIGINT, Type::FLOAT, Type::DOUBLE, Type::TEXT, Type::BIGINT]
    );
    // Grouping by expressions.
    assert_eq!(
      output_types(
        "select i + l, i > 1, s || 'x', count(*) from w group by i + l, i > 1, s || 'x'"
      ),
      vec![Type::BIGINT, Type::BOOL, Type::TEXT, Type::BIGINT]
    );
  }

  #[test]
  fn test_analyse_aggregate_nullability() {
    // COUNT is never NULL; the other aggregates are NULL for a group without values.
    let exprs = project_exprs("select count(*), count(i), sum(i), avg(i), min(i), max(i) from w");
    let nullable: Vec<bool> = exprs.iter().map(|e| e.nullable().unwrap()).collect();
    assert_eq!(nullable, vec![false, false, true, true, true, true]);
    // A grouping column keeps the nullability of the column.
    let exprs = project_exprs("select i, count(*) from w group by i");
    assert_eq!(exprs[0].nullable().unwrap(), true);
  }
}

