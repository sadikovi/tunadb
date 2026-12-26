//! Parser to convert a SQL string into list of plans.

use std::rc::Rc;
use crate::common::error::{Error, Res};
use crate::sql::plan::{BinaryOp, Expression, JoinType, LogicalPlan, SortKey};
use crate::sql::scanner::{Scanner, Token, TokenType};
use crate::sql::types::{Field, Fields, Type};

// Maximum nesting of expressions, subqueries, etc. in a statement. The parser and all of the steps
// after it are recursive, so the nesting is limited to avoid a stack overflow.
// Chains of operators such as `a OR b OR c` are not nested and can be longer than this.
const MAX_NESTING_DEPTH: usize = 200;

// Returns the name of an identifier from the raw text of its token.
// A quoted identifier ("My Col") keeps its case and loses the quotes, and a doubled quote
// inside it ("a "" b") stands for a single quote. A bare identifier is case-insensitive and
// is normalised to lowercase.
fn identifier_name(raw: &str) -> String {
  if raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"') {
    raw[1..raw.len() - 1].replace("\"\"", "\"")
  } else {
    raw.to_lowercase()
  }
}

// Parser for the SQL queries.
pub struct Parser<'a> {
  sql: &'a str,
  scanner: Scanner<'a>,
  current: Token,
  depth: usize, // current nesting depth
}

impl<'a> Parser<'a> {
  // Returns true if there are no more tokens left.
  #[inline]
  fn done(&self) -> bool {
    self.current.token_type() == TokenType::EOF
  }

  // Returns true if the current token has the provided type.
  #[inline]
  fn check(&self, tpe: TokenType) -> bool {
    self.current.token_type() == tpe
  }

  // Advances the parser to the next token.
  // Only returns an error if an error token was encountered.
  #[inline]
  fn advance(&mut self) -> Res<()> {
    self.current = self.scanner.next_token();
    self.check_error_token()
  }

  // Returns an error if the current token is an error token.
  #[inline]
  fn check_error_token(&self) -> Res<()> {
    // Check if we could not parse the token. In this case, we always return an error regardless
    // of where we are in the parsing.
    if self.current.token_type() == TokenType::ERROR {
      Err(self.error_at(&self.current, self.current.error_message().unwrap_or("Internal error")))
    } else {
      Ok(())
    }
  }

  // If the token matches, advances by consuming the token and returns true.
  // If the token does not match, false is returned.
  #[inline]
  fn matches(&mut self, tpe: TokenType) -> Res<bool> {
    if self.check(tpe) {
      self.advance()?;
      Ok(true)
    } else {
      Ok(false)
    }
  }

  // Consumes the current token and returns it if it matches the provided token type.
  // If there is no match, an error is returned.
  #[inline]
  fn consume(&mut self, tpe: TokenType, msg: &str) -> Res<Token> {
    if self.check(tpe) {
      let res = self.current;
      self.advance()?;
      Ok(res)
    } else {
      Err(self.error_at(&self.current, msg))
    }
  }

  // Methods that can be called recursively call `enter()` before the recursion and `leave()` after
  // it, which limits the nesting depth. There is no need to call `leave()` when returning an error,
  // because parsing stops at the first one.
  #[inline]
  fn enter(&mut self) -> Res<()> {
    if self.depth >= MAX_NESTING_DEPTH {
      let msg = format!("Exceeded the maximum nesting depth of {}", MAX_NESTING_DEPTH);
      return Err(self.error_at(&self.current, &msg));
    }
    self.depth += 1;
    Ok(())
  }

  #[inline]
  fn leave(&mut self) {
    self.depth -= 1;
  }

  // Returns parse error with a custom message and context.
  #[inline]
  fn error_at(&self, token: &Token, msg: &str) -> Error {
    // If the token spans multiple lines, we need to truncate up to new line.
    let context_prefix = format!("Line {}: ", token.line_num() + 1);
    let context = &self.sql[token.line_pos()..token.pos() + token.len()];
    let context_len = context.find('\n').unwrap_or(context.len());
    // Offset of the token within the line, in characters.
    let offset = self.sql[token.line_pos()..token.pos()].chars().count();

    let full_msg = format!(
      concat!(
        "Syntax error at or near the position {} (line {}):",
        "\n",
        "  {}", // user-provided message
        "\n",
        "\n",
        "{}{}",
        "\n",
        "{5:->6$}", // cursor offset
        "{7:^>8$}", // cursor label
      ),
      // Relative position to the beginning of the token, 1-based.
      offset + 1,
      // Line number of the beginning of the token, 1-based.
      token.line_num() + 1,
      // User-provided message.
      msg,
      // Context.
      context_prefix,
      &context[..context_len],
      "-",
      context_prefix.len() + offset,
      "^",
      3,
    );
    Error::SQLParseError(full_msg)
  }

  //=============
  // Expressions
  //=============

  // Special function to parse the type.
  #[inline]
  fn column_type(&mut self) -> Res<Type> {
    let token = self.consume(TokenType::IDENTIFIER, "Expected column type")?;
    let type_str = token.value(&self.sql);

    if type_str.eq_ignore_ascii_case("BOOL") {
      Ok(Type::BOOL)
    } else if type_str.eq_ignore_ascii_case("INT") {
      Ok(Type::INT)
    } else if type_str.eq_ignore_ascii_case("BIGINT") {
      Ok(Type::BIGINT)
    } else if type_str.eq_ignore_ascii_case("FLOAT") {
      Ok(Type::FLOAT)
    } else if type_str.eq_ignore_ascii_case("DOUBLE") {
      Ok(Type::DOUBLE)
    } else if type_str.eq_ignore_ascii_case("TEXT") {
      Ok(Type::TEXT)
    } else {
      Err(self.error_at(&self.current, &format!("Unknown column type '{}'", type_str)))
    }
  }

  #[inline]
  fn primary(&mut self) -> Res<Expression> {
    // CAST expression — allowed as a primary so it can appear anywhere in arithmetic.
    if self.matches(TokenType::CAST)? {
      self.consume(TokenType::PAREN_LEFT, "Expected '('")?;
      let expr = self.expression()?;
      self.consume(TokenType::AS, "Expected 'AS'")?;
      let tpe = self.column_type()?;
      self.consume(TokenType::PAREN_RIGHT, "Expected ')'")?;
      return Ok(Expression::Cast(Rc::new(expr), Rc::new(tpe)));
    }

    // CASE WHEN expression: CASE WHEN cond THEN result ... [ELSE default] END
    if self.matches(TokenType::CASE)? {
      let mut pairs = Vec::new();
      while self.matches(TokenType::WHEN)? {
        let when_expr = self.expression()?;
        self.consume(TokenType::THEN, "Expected THEN after WHEN expression")?;
        let then_expr = self.expression()?;
        pairs.push((Rc::new(when_expr), Rc::new(then_expr)));
      }

      if pairs.is_empty() {
        return Err(self.error_at(&self.current, "CASE requires at least one WHEN clause"));
      }

      let else_expr = if self.matches(TokenType::ELSE)? {
        Some(Rc::new(self.expression()?))
      } else {
        None
      };

      self.consume(TokenType::END, "Expected END to close CASE expression")?;
      return Ok(Expression::CaseWhen(Rc::new(pairs), else_expr));
    }

    // Global star.
    if self.matches(TokenType::STAR)? {
      return Ok(Expression::Star(Rc::new(Vec::new())));
    }

    // Identifier.
    if self.check(TokenType::IDENTIFIER) {
      let mut parts = Vec::new();
      loop {
        let token = self.consume(TokenType::IDENTIFIER, "Expected identifier")?;

        parts.push(identifier_name(token.value(&self.sql)));

        // Function call: name(arg, ...). The name cannot be qualified.
        if parts.len() == 1 && self.matches(TokenType::PAREN_LEFT)? {
          let name = parts.pop().expect("Function should have a name");
          let mut args = Vec::new();
          if !self.check(TokenType::PAREN_RIGHT) {
            loop {
              args.push(self.expression()?);
              if !self.matches(TokenType::COMMA)? {
                break;
              }
            }
          }
          self.consume(TokenType::PAREN_RIGHT, "Expected ')' to close the function call")?;
          return Ok(Expression::Function(Rc::new(name), Rc::new(args)));
        }

        if !self.matches(TokenType::DOT)? {
          let identifier_name = parts.pop().expect("Identifier should have at least one part");
          return Ok(Expression::Identifier(Rc::new(parts), Rc::new(identifier_name)));
        }

        // For the cases "identifer.*".
        if self.matches(TokenType::STAR)? {
          return Ok(Expression::Star(Rc::new(parts)));
        }
      }
    }

    // Literals.
    if self.matches(TokenType::FALSE)? {
      return Ok(Expression::LiteralBool(false));
    } else if self.matches(TokenType::TRUE)? {
      return Ok(Expression::LiteralBool(true));
    } else if self.check(TokenType::NUMBER) {
      let value = self.current.value(&self.sql).to_string();

      if let Ok(int_value) = value.parse::<i64>() {
        self.advance()?;
        if int_value >= i32::MIN.into() && int_value <= i32::MAX.into() {
          return Ok(Expression::LiteralInt(int_value as i32));
        } else {
          return Ok(Expression::LiteralBigInt(int_value));
        }
      }

      // Only digits: this is an integer that is too large, not a DOUBLE.
      if value.bytes().all(|c| c.is_ascii_digit()) {
        let msg = format!("Integer '{}' is out of range for BIGINT", value);
        return Err(self.error_at(&self.current, &msg));
      }

      if let Ok(double_value) = value.parse::<f64>() {
        // Parsing returns infinity for a number that is too large.
        if double_value.is_infinite() {
          let msg = format!("Number '{}' is out of range for DOUBLE", value);
          return Err(self.error_at(&self.current, &msg));
        }
        self.advance()?;
        return Ok(Expression::LiteralDouble(double_value));
      }

      return Err(self.error_at(&self.current, &format!("Invalid number '{}'", value)));
    } else if self.check(TokenType::STRING) {
      let mut literal = String::new();
      let mut last_char = '\''; // removes the first single quote.
      for c in self.current.value(&self.sql).chars() {
        if c == '\'' && last_char == c {
          // Reset to avoid removal of the next, non-paired, single quote.
          last_char = '\0';
        } else {
          literal.push(c);
          last_char = c;
        }
      }
      if last_char == '\'' {
        literal.pop(); // removes the last single quote.
      }
      self.advance()?;
      return Ok(Expression::LiteralString(Rc::new(literal)));
    } else if self.check(TokenType::NULL) {
      self.advance()?;
      return Ok(Expression::Null);
    }

    if self.matches(TokenType::PAREN_LEFT)? {
      let expr = self.expression()?;
      self.consume(TokenType::PAREN_RIGHT, "Expected ')'")?;
      return Ok(expr);
    }

    Err(
      self.error_at(
        &self.current,
        &format!(
          "Expected expression but found '{}'",
          &self.current.value(&self.sql)
        )
      )
    )
  }

  #[inline]
  fn unary(&mut self) -> Res<Expression> {
    if self.matches(TokenType::MINUS)? {
      // Call unary again to handle "--1" and "-+1".
      self.enter()?;
      let child = self.unary()?;
      self.leave();
      Ok(Expression::UnaryMinus(Rc::new(child)))
    } else if self.matches(TokenType::PLUS)? {
      // Call unary again to handle "++1" and "+-1".
      self.enter()?;
      let child = self.unary()?;
      self.leave();
      Ok(Expression::UnaryPlus(Rc::new(child)))
    } else {
      self.primary()
    }
  }

  #[inline]
  fn multiplication(&mut self) -> Res<Expression> {
    let mut expr = self.unary()?;

    loop {
      if self.matches(TokenType::STAR)? {
        let right = self.unary()?;
        expr = Expression::binary(BinaryOp::Multiply, expr, right);
      } else if self.matches(TokenType::SLASH)? {
        let right = self.unary()?;
        expr = Expression::binary(BinaryOp::Divide, expr, right);
      } else {
        break;
      }
    }

    Ok(expr)
  }

  #[inline]
  fn addition(&mut self) -> Res<Expression> {
    let mut expr = self.multiplication()?;

    loop {
      if self.matches(TokenType::PLUS)? {
        let right = self.multiplication()?;
        expr = Expression::binary(BinaryOp::Add, expr, right);
      } else if self.matches(TokenType::MINUS)? {
        let right = self.multiplication()?;
        expr = Expression::binary(BinaryOp::Subtract, expr, right);
      } else {
        break;
      }
    }

    Ok(expr)
  }

  #[inline]
  fn comparison(&mut self) -> Res<Expression> {
    let left = self.concatenation()?;

    if self.matches(TokenType::EQUALS)? {
      let right = self.concatenation()?;
      Ok(Expression::binary(BinaryOp::Equals, left, right))
    } else if self.matches(TokenType::NOT_EQUALS)? {
      let right = self.concatenation()?;
      Ok(Expression::binary(BinaryOp::NotEquals, left, right))
    } else if self.matches(TokenType::GREATER_THAN)? {
      let right = self.concatenation()?;
      Ok(Expression::binary(BinaryOp::GreaterThan, left, right))
    } else if self.matches(TokenType::GREATER_THAN_EQUALS)? {
      let right = self.concatenation()?;
      Ok(Expression::binary(BinaryOp::GreaterThanEquals, left, right))
    } else if self.matches(TokenType::LESS_THAN)? {
      let right = self.concatenation()?;
      Ok(Expression::binary(BinaryOp::LessThan, left, right))
    } else if self.matches(TokenType::LESS_THAN_EQUALS)? {
      let right = self.concatenation()?;
      Ok(Expression::binary(BinaryOp::LessThanEquals, left, right))
    } else if self.matches(TokenType::IS)? {
      if self.matches(TokenType::NOT)? {
        self.consume(TokenType::NULL, "Expected NULL after IS NOT")?;
        Ok(Expression::IsNotNull(Rc::new(left)))
      } else {
        self.consume(TokenType::NULL, "Expected NULL after IS")?;
        Ok(Expression::IsNull(Rc::new(left)))
      }
    } else {
      // Technically, a single left-hand side can be a boolean expression already, e.g. boolean
      // literal or a column evaluated to a boolean, so absence of the comparison operator does
      // not necessarily mean an error.
      Ok(left)
    }
  }

  #[inline]
  fn concatenation(&mut self) -> Res<Expression> {
    let mut expr = self.addition()?;
    while self.matches(TokenType::VERTICAL_DOUBLE)? {
      let right = self.addition()?;
      expr = Expression::binary(BinaryOp::Concat, expr, right);
    }
    Ok(expr)
  }

  #[inline]
  fn logical_and(&mut self) -> Res<Expression> {
    let mut expr = self.logical_not()?;

    while self.matches(TokenType::AND)? {
      let right = self.logical_not()?;
      expr = Expression::binary(BinaryOp::And, expr, right);
    }

    Ok(expr)
  }

  #[inline]
  fn logical_not(&mut self) -> Res<Expression> {
    if self.matches(TokenType::NOT)? {
      self.enter()?;
      let child = self.logical_not()?;
      self.leave();
      Ok(Expression::Not(Rc::new(child)))
    } else {
      self.comparison()
    }
  }

  #[inline]
  fn logical_or(&mut self) -> Res<Expression> {
    let mut expr = self.logical_and()?;

    while self.matches(TokenType::OR)? {
      let right = self.logical_and()?;
      expr = Expression::binary(BinaryOp::Or, expr, right);
    }

    Ok(expr)
  }

  #[inline]
  fn expression(&mut self) -> Res<Expression> {
    self.enter()?;
    let expr = self.logical_or()?;
    self.leave();
    Ok(expr)
  }

  //============
  // Statements
  //============

  // Returns a tuple of (schema, table) where schema is optional.
  #[inline]
  fn table_identifier(&mut self) -> Res<(Option<Rc<String>>, Rc<String>)> {
    // We expect:
    //   [schema].[table]
    //   [table] (implies the currently selected schema)
    let part1_token = self.consume(
      TokenType::IDENTIFIER,
      "Expected a table name or schema.table qualifier"
    )?;

    if self.matches(TokenType::DOT)? {
      let part2_token = self.consume(
        TokenType::IDENTIFIER,
        "Expected a table name after the schema"
      )?;

      Ok(
        (
          Some(Rc::new(identifier_name(part1_token.value(&self.sql)))),
          Rc::new(identifier_name(part2_token.value(&self.sql)))
        )
      )
    } else {
      // We have [table] with the current schema.
      Ok((None, Rc::new(identifier_name(part1_token.value(&self.sql)))))
    }
  }

  // Parses an optional alias.
  // The position is only advanced if the alias exists.
  #[inline]
  fn optional_alias(&mut self) -> Res<Option<Rc<String>>> {
    if self.check(TokenType::IDENTIFIER) {
      let value = identifier_name(self.current.value(&self.sql));
      self.advance()?;
      Ok(Some(Rc::new(value)))
    } else if self.matches(TokenType::AS)? {
      let token = self.consume(TokenType::IDENTIFIER, "Expected an identifier after AS")?;
      let value = identifier_name(token.value(&self.sql));
      Ok(Some(Rc::new(value)))
    } else {
      // There is no alias.
      Ok(None)
    }
  }

  #[inline]
  fn expression_list(&mut self) -> Res<Vec<Expression>> {
    let mut expressions = Vec::new();

    loop {
      let mut expr = self.expression()?;

      // Parse optional alias:
      //   Expression [alias]
      //   Expression [AS alias]
      if let Some(alias) = self.optional_alias()? {
        expr = Expression::Alias(Rc::new(expr), alias);
      }

      expressions.push(expr);

      if self.check(TokenType::COMMA) {
        self.advance()?;
      } else {
        break;
      }
    }

    Ok(expressions)
  }

  // Parses a comma-separated list of expressions without aliases, e.g. for GROUP BY.
  #[inline]
  fn expressions(&mut self) -> Res<Vec<Expression>> {
    let mut expressions = vec![self.expression()?];
    while self.matches(TokenType::COMMA)? {
      expressions.push(self.expression()?);
    }
    Ok(expressions)
  }

  // Parses the FROM clause of a SELECT: a table reference followed by any number of joins.
  // Joins are left-associative: `a JOIN b ON .. JOIN c ON ..` is `(a JOIN b) JOIN c`.
  //   FROM a, b                              (cross join)
  //   FROM a [INNER] JOIN b ON <condition>
  //   FROM a LEFT|RIGHT|FULL [OUTER] JOIN b ON <condition>
  //   FROM a CROSS JOIN b
  #[inline]
  fn from_clause(&mut self) -> Res<LogicalPlan> {
    let mut plan = self.from_statement()?;

    loop {
      let join_type = if self.matches(TokenType::COMMA)? {
        // The comma is a cross join without the JOIN keyword.
        let right = self.from_statement()?;
        plan = LogicalPlan::UnresolvedJoin(JoinType::Cross, None, Rc::new(plan), Rc::new(right));
        continue;
      } else if self.matches(TokenType::CROSS)? {
        self.consume(TokenType::JOIN, "Expected JOIN after CROSS")?;
        JoinType::Cross
      } else if self.matches(TokenType::INNER)? {
        self.consume(TokenType::JOIN, "Expected JOIN after INNER")?;
        JoinType::Inner
      } else if self.matches(TokenType::LEFT)? {
        self.matches(TokenType::OUTER)?;
        self.consume(TokenType::JOIN, "Expected JOIN after LEFT")?;
        JoinType::Left
      } else if self.matches(TokenType::RIGHT)? {
        self.matches(TokenType::OUTER)?;
        self.consume(TokenType::JOIN, "Expected JOIN after RIGHT")?;
        JoinType::Right
      } else if self.matches(TokenType::FULL)? {
        self.matches(TokenType::OUTER)?;
        self.consume(TokenType::JOIN, "Expected JOIN after FULL")?;
        JoinType::Full
      } else if self.matches(TokenType::JOIN)? {
        JoinType::Inner
      } else {
        break;
      };

      let right = self.from_statement()?;
      let condition = if join_type == JoinType::Cross {
        None
      } else {
        self.consume(TokenType::ON, "Expected ON after the joined table")?;
        Some(Rc::new(self.expression()?))
      };
      plan = LogicalPlan::UnresolvedJoin(join_type, condition, Rc::new(plan), Rc::new(right));
    }

    Ok(plan)
  }

  #[inline]
  fn from_statement(&mut self) -> Res<LogicalPlan> {
    // FROM <table reference>
    //   (Subquery)
    //   Table reference
    if self.matches(TokenType::PAREN_LEFT)? {
      self.consume(TokenType::SELECT, "Expected SELECT in a subquery")?;
      let plan = self.select_statement()?;
      self.consume(TokenType::PAREN_RIGHT, "Expected ')' to close the subquery")?;
      let alias = self.optional_alias()?;
      Ok(LogicalPlan::UnresolvedSubquery(alias, Rc::new(plan)))
    } else {
      let (schema_name, table_name) = self.table_identifier()?;
      // Parse optional alias:
      //   FROM table [alias]
      //   FROM table [AS alias]
      let table_alias = self.optional_alias()?;
      Ok(LogicalPlan::UnresolvedTableScan(schema_name, table_name, table_alias))
    }
  }

  #[inline]
  fn where_statement(&mut self, plan: LogicalPlan) -> Res<LogicalPlan> {
    let expression = self.expression()?;
    Ok(LogicalPlan::UnresolvedFilter(Rc::new(expression), Rc::new(plan)))
  }

  #[inline]
  fn order_by_statement(&mut self, plan: LogicalPlan) -> Res<LogicalPlan> {
    // ORDER BY <expression> [ASC | DESC] [NULLS FIRST | NULLS LAST] [, ...]
    // When NULLS is not specified, NULLs are treated as the largest values: they go last for
    // ASC and first for DESC.
    // NULLS, FIRST and LAST are not reserved words, so they are matched as identifiers.
    let mut keys = Vec::new();
    loop {
      let expr = self.expression()?;
      let ascending = if self.matches(TokenType::DESC)? {
        false
      } else {
        self.matches(TokenType::ASC)?;
        true
      };

      let is_nulls = self.check(TokenType::IDENTIFIER)
        && self.current.value(&self.sql).eq_ignore_ascii_case("nulls");
      let nulls_first = if is_nulls {
        self.advance()?;
        let token = self.consume(TokenType::IDENTIFIER, "Expected FIRST or LAST after NULLS")?;
        let value = token.value(&self.sql);
        if value.eq_ignore_ascii_case("first") {
          true
        } else if value.eq_ignore_ascii_case("last") {
          false
        } else {
          return Err(self.error_at(&token, "Expected FIRST or LAST after NULLS"));
        }
      } else {
        !ascending
      };

      keys.push(SortKey::new(expr, ascending, nulls_first));

      if !self.matches(TokenType::COMMA)? {
        break;
      }
    }

    Ok(LogicalPlan::UnresolvedSort(Rc::new(keys), Rc::new(plan)))
  }

  #[inline]
  fn limit_statement(&mut self, plan: LogicalPlan) -> Res<LogicalPlan> {
    // LIMIT <number>.
    let token = self.consume(TokenType::NUMBER, "Expected LIMIT value")?;
    match token.value(&self.sql).parse() {
      Ok(value) => Ok(LogicalPlan::UnresolvedLimit(value, Rc::new(plan))),
      // We failed to parse the value for the limit node.
      Err(_) => Err(self.error_at(&token, "Invalid LIMIT number")),
    }
  }

  #[inline]
  fn select_statement(&mut self) -> Res<LogicalPlan> {
    self.enter()?;
    // Parse the list of columns for projection.
    let expressions = self.expression_list()?;

    let mut plan = if self.matches(TokenType::FROM)? {
      let mut from = self.from_clause()?;
      if self.matches(TokenType::WHERE)? {
        from = self.where_statement(from)?;
      }

      // GROUP BY <expression> [, ...]
      let group_by = if self.matches(TokenType::GROUP)? {
        self.consume(TokenType::BY, "Expected BY after GROUP")?;
        Some(self.expressions()?)
      } else {
        None
      };

      // HAVING <condition>, which filters the groups.
      let having = if self.matches(TokenType::HAVING)? {
        Some(self.expression()?)
      } else {
        None
      };

      if group_by.is_none() && having.is_none() {
        LogicalPlan::UnresolvedProject(Rc::new(expressions), Rc::new(from))
      } else {
        LogicalPlan::UnresolvedAggregate(
          Rc::new(group_by.unwrap_or_default()),
          Rc::new(expressions),
          having.map(Rc::new),
          Rc::new(from),
        )
      }
    } else {
      // SELECT without FROM evaluates the expressions over a single row that has no columns.
      let row = LogicalPlan::UnresolvedLocalRelation(Rc::new(vec![Vec::new()]));
      LogicalPlan::UnresolvedProject(Rc::new(expressions), Rc::new(row))
    };

    if self.matches(TokenType::ORDER)? {
      self.consume(TokenType::BY, "Expected BY after ORDER")?;
      plan = self.order_by_statement(plan)?;
    }

    if self.matches(TokenType::LIMIT)? {
      plan = self.limit_statement(plan)?;
    }

    self.leave();
    Ok(plan)
  }

  #[inline]
  fn insert_statement(&mut self) -> Res<LogicalPlan> {
    self.consume(TokenType::INTO, "Expected INTO keyword")?;
    // Extract the table name.
    let (schema_name, table_name) = self.table_identifier()?;

    // Parse the target columns.
    let mut columns = Vec::new();
    if self.matches(TokenType::PAREN_LEFT)? {
      loop {
        let col_name = self.consume(TokenType::IDENTIFIER, "Expected column name")?;
        columns.push(identifier_name(col_name.value(&self.sql)));

        if self.matches(TokenType::COMMA)? {
          // Continue parsing identifiers.
        } else {
          break;
        }
      }

      self.consume(TokenType::PAREN_RIGHT, "Expected ')'")?;
    }

    // Parse values or the query.
    let query = if self.matches(TokenType::VALUES)? {
      let mut rows = Vec::new();
      // The initial number of expressions must equal to the number of columns.
      // If columns are empty, then no columns were provided.
      let mut expected_expr_len: usize = columns.len();
      loop {
        self.consume(TokenType::PAREN_LEFT, "Expected '('")?;
        // Parse expression list.
        let mut expr = Vec::new();
        loop {
          expr.push(self.expression()?);
          if !self.matches(TokenType::COMMA)? {
            break;
          }
        }

        if expected_expr_len == 0 {
          expected_expr_len = expr.len();
        }

        if expr.len() != expected_expr_len {
          return Err(
            self.error_at(
              &self.current,
              &format!(
                "Mismatch in the number of expressions: expected {} but found {}",
                expected_expr_len,
                expr.len(),
              )
            )
          );
        }

        rows.push(expr);

        self.consume(TokenType::PAREN_RIGHT, "Expected ')'")?;

        // Check if we need to continue parsing expressions.
        if !self.matches(TokenType::COMMA)? {
          break;
        }
      }
      LogicalPlan::UnresolvedLocalRelation(Rc::new(rows))
    } else if self.matches(TokenType::SELECT)? {
      self.select_statement()?
    } else {
      return Err(
        self.error_at(
          &self.current,
          "Expected SELECT query or VALUES list"
        )
      );
    };

    Ok(
      LogicalPlan::UnresolvedInsertInto(schema_name, table_name, Rc::new(columns), Rc::new(query))
    )
  }

  #[inline]
  fn delete_statement(&mut self) -> Res<LogicalPlan> {
    self.consume(TokenType::FROM, "Expected FROM keyword")?;
    let mut from = self.from_statement()?;
    if self.matches(TokenType::WHERE)? {
      from = self.where_statement(from)?;
    }
    Ok(LogicalPlan::UnresolvedDeleteFrom(Rc::new(from)))
  }

  #[inline]
  fn create_schema_statement(&mut self) -> Res<LogicalPlan> {
    let token = self.consume(TokenType::IDENTIFIER, "Expected schema identifier")?;
    Ok(
      LogicalPlan::UnresolvedCreateSchema(Rc::new(identifier_name(token.value(&self.sql))))
    )
  }

  #[inline]
  fn create_table_statement(&mut self) -> Res<LogicalPlan> {
    let (schema_name, table_name) = self.table_identifier()?;
    let mut fields = Vec::new();

    self.consume(TokenType::PAREN_LEFT, "Expected '('")?;

    loop {
      let col_name = self.consume(TokenType::IDENTIFIER, "Expected column name")?;
      let col_type = self.column_type()?;
      let mut col_nullable = true; // column is nullable by default.
      // Parse optional constraints.
      if self.matches(TokenType::NULL)? {
        // The field is null.
        col_nullable = true;
      } else if self.matches(TokenType::NOT)? {
        self.consume(TokenType::NULL, "Expected NOT NULL constraint")?;
        col_nullable = false;
      }

      fields.push(
        Field::new(identifier_name(col_name.value(&self.sql)), col_type, col_nullable)
      );

      if self.matches(TokenType::COMMA)? {
        // Continue parsing fields.
      } else {
        break;
      }
    }

    self.consume(TokenType::PAREN_RIGHT, "Expected ')'")?;

    Ok(LogicalPlan::UnresolvedCreateTable(schema_name, table_name, Rc::new(Fields::new(fields))))
  }

  #[inline]
  fn drop_schema_statement(&mut self) -> Res<LogicalPlan> {
    let token = self.consume(TokenType::IDENTIFIER, "Expected schema identifier")?;
    let is_cascade = self.matches(TokenType::CASCADE)?;
    Ok(
      LogicalPlan::UnresolvedDropSchema(
        Rc::new(identifier_name(token.value(&self.sql))),
        is_cascade
      )
    )
  }

  #[inline]
  fn drop_table_statement(&mut self) -> Res<LogicalPlan> {
    let (schema_name, table_name) = self.table_identifier()?;
    Ok(LogicalPlan::UnresolvedDropTable(schema_name, table_name))
  }

  #[inline]
  fn show_tables_statement(&mut self) -> Res<LogicalPlan> {
    let schema_name = if self.matches(TokenType::IN)? {
      let token = self.consume(TokenType::IDENTIFIER, "Expected schema identifier")?;
      Some(Rc::new(identifier_name(token.value(&self.sql))))
    } else {
      None
    };
    Ok(LogicalPlan::UnresolvedShowTables(schema_name))
  }

  #[inline]
  fn statement(&mut self) -> Res<LogicalPlan> {
    let stmt = self.statement_body()?;
    // Each statement can have an optional `;` at the end.
    // We need to capture errors when there are extra tokens at the end of the statement.
    if !self.matches(TokenType::SEMICOLON)? && !self.done() {
      return Err(
        self.error_at(
          &self.current,
          &format!("Unexpected token '{}'", self.current.value(&self.sql))
        )
      );
    }
    Ok(stmt)
  }

  // Parses a statement without the `;` at the end. EXPLAIN uses it for the statement it explains,
  // the `;` belongs to EXPLAIN.
  fn statement_body(&mut self) -> Res<LogicalPlan> {
    let mut stmt: Option<LogicalPlan> = None;

    if self.matches(TokenType::CREATE)? {
      if self.matches(TokenType::SCHEMA)? {
        stmt = Some(self.create_schema_statement()?);
      } else if self.matches(TokenType::TABLE)? {
        stmt = Some(self.create_table_statement()?);
      }
    } else if self.matches(TokenType::DELETE)? {
      stmt = Some(self.delete_statement()?);
    } else if self.matches(TokenType::DROP)? {
      if self.matches(TokenType::SCHEMA)? {
        stmt = Some(self.drop_schema_statement()?);
      } else if self.matches(TokenType::TABLE)? {
        stmt = Some(self.drop_table_statement()?);
      }
    } else if self.matches(TokenType::EXPLAIN)? {
      let extended = self.matches(TokenType::EXTENDED)?;
      self.enter()?;
      let inner = Rc::new(self.statement_body()?);
      self.leave();
      stmt = Some(LogicalPlan::UnresolvedExplain(extended, inner.clone(), inner))
    } else if self.matches(TokenType::INSERT)? {
      stmt = Some(self.insert_statement()?);
    } else if self.matches(TokenType::SELECT)? {
      stmt = Some(self.select_statement()?);
    } else if self.matches(TokenType::DESCRIBE)? {
      let (schema_name, table_name) = self.table_identifier()?;
      stmt = Some(LogicalPlan::UnresolvedDescribe(schema_name, table_name));
    } else if self.matches(TokenType::SHOW)? {
      if self.matches(TokenType::SCHEMAS)? {
        stmt = Some(LogicalPlan::UnresolvedShowSchemas);
      } else if self.matches(TokenType::TABLES)? {
        stmt = Some(self.show_tables_statement()?);
      }
    }

    stmt.ok_or_else(|| {
      self.error_at(
        &self.current,
        &format!("Unsupported token '{}'", self.current.value(&self.sql))
      )
    })
  }
}

// Returns a sequence of Plans corresponding to the input SQL string.
// SQL string can contain one or more statements, each plan represents a statement/query.
pub fn parse(sql: &str) -> Res<Vec<LogicalPlan>> {
  let mut scanner = Scanner::new(sql.as_bytes());
  let token = scanner.next_token();

  let mut parser = Parser {
    sql: sql,
    scanner: scanner,
    current: token,
    depth: 0,
  };
  parser.check_error_token()?;

  let mut plans = Vec::new();

  while !parser.done() {
    plans.push(parser.statement()?);
  }

  Ok(plans)
}

#[cfg(test)]
pub mod tests {
  use super::*;
  use crate::sql::plan::dsl::*;

  // Helper method to check the query plan.
  fn assert_plans(query: &str, plans: Vec<LogicalPlan>) {
    match parse(query) {
      Ok(v) => {
        assert_eq!(v.len(), plans.len());
        for i in 0..plans.len() {
          assert_eq!(v[i], plans[i]);
        }
      },
      Err(Error::SQLParseError(ref msg)) => {
        panic!("SQLParseError: Failed to parse the query: \n{}", msg);
      },
      Err(err) => {
        panic!("Unexpected error during query parsing: \n{:?}", err);
      },
    }
  }

  fn assert_plan(query: &str, plan: LogicalPlan) {
    assert_plans(query, vec![plan]);
  }

  #[test]
  fn test_parser_empty_query() {
    assert_plans("", vec![]);
  }

  #[test]
  #[should_panic(expected = "Unsupported token ';'")]
  fn test_parser_empty_query_semicolon() {
    assert_plan(";", empty());
  }

  #[test]
  fn test_parser_explain_multiple_statements() {
    for (sql, single) in [
      ("explain select 1; select 2", ["explain select 1", "select 2"]),
      ("select 1; explain select 2;", ["select 1", "explain select 2"]),
      ("explain extended select 1; explain select 2;", [
        "explain extended select 1", "explain select 2"
      ]),
      ("explain explain select 1; select 2;", ["explain explain select 1", "select 2"]),
    ] {
      let expected: Vec<LogicalPlan> = single.iter().flat_map(|x| parse(x).unwrap()).collect();
      assert_plans(sql, expected);
    }
    // EXPLAIN is terminated by one semicolon, as the other statements.
    assert_parse_error("explain select 1;;", "Unsupported token ';'");
    assert_parse_error("explain; select 1", "Unsupported token ';'");
    assert_parse_error("explain select 1 select 2", "Unexpected token 'select'");
  }

  // Asserts that the query cannot be parsed and that the error contains the message.
  fn assert_parse_error(query: &str, expected: &str) {
    match parse(query) {
      Err(Error::SQLParseError(ref msg)) => {
        assert!(msg.contains(expected), "error {:?} does not contain {:?}", msg, expected);
      },
      other => panic!("Expected a parse error for {:?}, got {:?}", query, other),
    }
  }

  #[test]
  fn test_parser_illegal_non_ascii_character() {
    assert_parse_error("é", "Illegal character");
    assert_parse_error("select 日本", "Illegal character");
    assert_parse_error("select 1 as 😀 from t", "Illegal character");
    // The cursor is aligned by characters, not bytes.
    assert_parse_error(
      "select 'éé' é",
      concat!(
        "near the position 13 (line 1):\n",
        "  Illegal character\n",
        "\n",
        "Line 1: select 'éé' é\n",
        "--------------------^^^"
      )
    );
  }

  #[test]
  fn test_parser_error_in_first_token() {
    assert_parse_error("'abc", "Unterminated string");
    assert_parse_error("\"abc", "Unterminated identifier");
  }

  #[test]
  fn test_parser_integer_out_of_range() {
    assert_plan("select 9223372036854775807", select(vec![bigint(i64::MAX)]));
    assert_parse_error(
      "select 9223372036854775808",
      "Integer '9223372036854775808' is out of range for BIGINT"
    );
    assert_parse_error("select 99999999999999999999", "is out of range for BIGINT");
    assert_plan(
      "select 99999999999999999999.0, 1e20",
      select(vec![double(1e20), double(1e20)])
    );
  }

  #[test]
  fn test_parser_double_out_of_range() {
    assert_plan("select 1.7976931348623157e308", select(vec![double(f64::MAX)]));
    assert_parse_error("select 1e999", "Number '1e999' is out of range for DOUBLE");
    assert_parse_error("select -1.5e309", "Number '1.5e309' is out of range for DOUBLE");
  }

  #[test]
  fn test_parser_malformed_subquery() {
    assert_parse_error("select * from (a from t)", "Expected SELECT in a subquery");
    assert_parse_error("select * from (t)", "Expected SELECT in a subquery");
    for query in [
      "select * from (select a from t",
      "select * from (select a from t;",
      "select * from (select a from t where a > 1",
      "select * from (select a from t join u on true",
    ] {
      assert_parse_error(query, "Expected ')' to close the subquery");
    }
  }

  #[test]
  fn test_parser_nesting_depth() {
    let queries: Vec<fn(usize) -> String> = vec![
      |n| format!("select {}1{}", "(".repeat(n), ")".repeat(n)),
      |n| format!("select {}1", "- ".repeat(n)),
      |n| format!("select {}1", "+ ".repeat(n)),
      |n| format!("select {}true", "not ".repeat(n)),
      |n| format!("select {}1{}", "f(".repeat(n), ")".repeat(n)),
      |n| format!("select {}1{}", "cast(".repeat(n), " as int)".repeat(n)),
      |n| format!("select {}1{}", "case when true then ".repeat(n), " end".repeat(n)),
      |n| format!("select * from {}t{}", "(select * from ".repeat(n), ")".repeat(n)),
      |n| format!("{}select 1", "explain ".repeat(n)),
    ];
    // Test threads have a small stack, which is not enough for the frames of a debug build.
    let test = move || {
      for query in queries {
        // The outermost SELECT and its expressions take two levels.
        assert!(parse(&query(MAX_NESTING_DEPTH - 2)).is_ok());
        for depth in [MAX_NESTING_DEPTH + 1, 100_000] {
          assert_parse_error(&query(depth), "Exceeded the maximum nesting depth of 200");
        }
      }
      // The depth is about nesting, not about the number of expressions.
      let list = vec!["(1)"; MAX_NESTING_DEPTH * 2].join(", ");
      assert!(parse(&format!("select {}", list)).is_ok());
      // Chains of operators are not nested either.
      for operator in [" or ", " and ", " + ", " * ", " || "] {
        let chain = vec!["a"; MAX_NESTING_DEPTH * 5].join(operator);
        assert!(parse(&format!("select * from t where {}", chain)).is_ok());
      }
    };
    std::thread::Builder::new().stack_size(32 * 1024 * 1024).spawn(test).unwrap().join().unwrap();
  }

  #[test]
  fn test_parser_comment() {
    assert_plans("-- comment", vec![]);
  }

  #[test]
  fn test_parser_literals() {
    assert_plan(
      "select 1, 1.2, -3.4, +5.6, '7.8', (9), true, FALSE, null;",
      select(
        vec![
          int(1),
          double(1.2),
          _minus(double(3.4)),
          _plus(double(5.6)),
          string("7.8"),
          int(9),
          boolean(true),
          boolean(false),
          null(),
        ]
      )
    );
  }

  #[test]
  fn test_parser_literals_strings() {
    assert_plan(
      "select 'a', 'a b', 'a''b''c''d', 'a\"''b', '\"aa''s bb\"', 'quotes: ''\"''';",
      select(
        vec![
          string("a"),
          string("a b"),
          string("a'b'c'd"),
          string("a\"'b"),
          string("\"aa's bb\""),
          string("quotes: '\"'"),
        ]
      )
    );

    assert_plan(
      "select '', ' ', '''', '\"'",
      select(
        vec![
          string(""),
          string(" "),
          string("'"),
          string("\""),
        ]
      )
    );
  }

  #[test]
  fn test_parser_expressions() {
    assert_plan(
      "select *, 1 * 2",
      select(
        vec![
          star(),
          multiply(int(1), int(2)),
        ]
      )
    );

    assert_plan(
      "select 1 + 2, (2 - 1) / 3 * 5, (2 - 1) / (3 * 5), 100000000000, 1e50;",
      select(
        vec![
          add(int(1), int(2)),
          multiply(
            divide(
              subtract(
                int(2),
                int(1)
              ),
              int(3)
            ),
            int(5)
          ),
          divide(
            subtract(
              int(2),
              int(1)
            ),
            multiply(
              int(3),
              int(5)
            )
          ),
          bigint(100000000000),
          double(1e50),
        ]
      )
    );
  }

  #[test]
  fn test_parser_unary_chained() {
    // Note: "--" starts a comment in SQL, so chained minus requires spaces.
    assert_plan("select - -1", select(vec![_minus(_minus(int(1)))]));
    assert_plan("select ++1", select(vec![_plus(_plus(int(1)))]));
    assert_plan("select -+1", select(vec![_minus(_plus(int(1)))]));
    assert_plan("select +-1", select(vec![_plus(_minus(int(1)))]));
  }

  #[test]
  fn test_parser_expressions_identifier_functions() {
    // Quoted identifiers lose the quotes and keep their case.
    assert_eq!(identifier_name("\"\""), "".to_string());
    assert_eq!(identifier_name("\"MyCol\""), "MyCol".to_string());
    assert_eq!(identifier_name("\"ABC\""), "ABC".to_string());
    assert_eq!(identifier_name("\"abc\""), "abc".to_string());
    assert_eq!(identifier_name("\"ABC DEF\""), "ABC DEF".to_string());
    assert_eq!(identifier_name("\" abc\""), " abc".to_string());
    assert_eq!(identifier_name("\"a.b\""), "a.b".to_string());
    // A doubled quote stands for one quote.
    assert_eq!(identifier_name("\"a \"\" b\""), "a \" b".to_string());
    assert_eq!(identifier_name("\"ab\"\"\""), "ab\"".to_string());
    assert_eq!(identifier_name("\"\"\"\""), "\"".to_string());
    assert_eq!(identifier_name("\"\"\"a\"\"\""), "\"a\"".to_string());

    // Bare identifiers are case-insensitive.
    assert_eq!(identifier_name("_"), "_".to_string());
    assert_eq!(identifier_name("01234"), "01234".to_string());
    assert_eq!(identifier_name("_123"), "_123".to_string());
    assert_eq!(identifier_name("1abc"), "1abc".to_string());
    assert_eq!(identifier_name("summary"), "summary".to_string());
    assert_eq!(identifier_name("SUMMARY"), "summary".to_string());
    assert_eq!(identifier_name("SuMmArY"), "summary".to_string());
    assert_eq!(identifier_name("S1_2_3_4"), "s1_2_3_4".to_string());
    assert_eq!(identifier_name("aBcDeF_123"), "abcdef_123".to_string());
    assert_eq!(identifier_name("S"), "s".to_string());
  }

  #[test]
  fn test_parser_quoted_identifier_keeps_case() {
    assert_plan(
      "select \"MyCol\", MyCol, \"MYCOL\", \"mycol\" from \"MyTable\" \"T\"",
      project(
        vec![identifier("MyCol"), identifier("mycol"), identifier("MYCOL"), identifier("mycol")],
        from(None, "MyTable", Some("T"))
      )
    );
    assert_plan(
      "select \"T\".\"A\", \"S\".\"T\".\"A\" as \"Out\" from \"S\".\"T\"",
      project(
        vec![
          qualified_identifier(vec!["T"], "A"),
          alias(qualified_identifier(vec!["S", "T"], "A"), "Out"),
        ],
        from(Some("S"), "T", None)
      )
    );
  }

  #[test]
  fn test_parser_quoted_identifier_in_statements() {
    assert_plan("create schema \"MySchema\"", create_schema("MySchema"));
    assert_plan("drop schema \"MySchema\" cascade", drop_schema("MySchema", true));
    assert_plan(
      "show tables in \"MySchema\"",
      LogicalPlan::UnresolvedShowTables(Some(Rc::new("MySchema".to_string())))
    );
    assert_plan("drop table \"S\".\"T\"", drop_table(Some("S"), "T"));
    assert_plan(
      "create table \"T\" (\"MyCol\" int, \"my col\" text not null, plain int)",
      create_table(
        None,
        "T",
        Fields::new(
          vec![
            Field::new("MyCol".to_string(), Type::INT, true),
            Field::new("my col".to_string(), Type::TEXT, false),
            Field::new("plain".to_string(), Type::INT, true),
          ]
        )
      )
    );
    assert_plan(
      "insert into t (\"A\", b) values (1, 2)",
      insert_into_values(
        None,
        "t",
        vec!["A".to_string(), "b".to_string()],
        vec![vec![int(1), int(2)]]
      )
    );
  }

  #[test]
  fn test_parser_expressions_identifier() {
    assert_plan(
      "select 1abc1",
      select(
        vec![
          alias(int(1), "abc1"),
        ]
      ),
    );

    assert_plan(
      "select \"a b\", \"a \"\" b\", \"ab\"\"\"",
      select(
        vec![
          identifier("a b"),
          identifier("a \" b"),
          identifier("ab\""),
        ]
      ),
    );
  }

  #[test]
  fn test_parser_expressions_chain() {
    assert_plan(
      "select a.b.c, 'a.b.c', \"a.b.c\", \"a\".\"b\".\"c\", \"a.b\".c",
      select(
        vec![
          qualified_identifier(vec!["a", "b"], "c"),
          string("a.b.c"),
          identifier("a.b.c"),
          qualified_identifier(vec!["a", "b"], "c"),
          qualified_identifier(vec!["a.b"], "c"),
        ]
      ),
    );

    assert_plan(
      "select 1.2",
      select(vec![double(1.2)]),
    );
  }

  #[test]
  fn test_parser_expressions_star() {
    assert_plan(
      "select *",
      select(vec![star()]),
    );

    assert_plan(
      "select *, *",
      select(vec![star(), star()]),
    );

    assert_plan(
      "select t.* from test t",
      project(vec![qualified_star(vec!["t"])], from(None, "test", Some("t"))),
    );

    assert_plan(
      "select s.t.*",
      select(vec![qualified_star(vec!["s", "t"])]),
    );
  }

  #[test]
  #[should_panic(expected = "Unexpected token '.'")]
  fn test_parser_expressions_star_invalid_0() {
    assert_plan(
      "select *.a",
      empty(),
    );
  }

  #[test]
  #[should_panic(expected = "Unexpected token '.'")]
  fn test_parser_expressions_star_invalid_1() {
    assert_plan(
      "select *.*",
      empty(),
    );
  }

  #[test]
  #[should_panic(expected = "Unexpected token '.'")]
  fn test_parser_expressions_star_invalid_2() {
    assert_plan(
      "select t.*.*",
      empty(),
    );
  }

  #[test]
  #[should_panic(expected = "Unexpected token '2'")]
  fn test_parser_expressions_star_invalid_3() {
    assert_plan(
      "select * 2",
      empty(),
    );
  }

  #[test]
  #[should_panic(expected = "Expected identifier")]
  fn test_parser_expressions_chain_fail_extra_dot() {
    assert_plan(
      "select a.b.",
      empty(),
    );
  }

  #[test]
  #[should_panic(expected = "Expected identifier")]
  fn test_parser_expressions_chain_fail_missing_identifier() {
    assert_plan(
      "select a.1",
      empty(),
    );
  }

  #[test]
  fn test_parser_alias() {
    assert_plan(
      "select a as col1, b col2, c as col3, d col4;",
      select(
        vec![
          alias(identifier("a"), "col1"),
          alias(identifier("b"), "col2"),
          alias(identifier("c"), "col3"),
          alias(identifier("d"), "col4"),
        ]
      )
    );
  }

  #[test]
  fn test_parser_expressions_cast() {
    assert_plan(
      "select cast(1 as bool)",
      select(vec![cast(int(1), Type::BOOL)])
    );
    assert_plan(
      "select cast('1' as int)",
      select(vec![cast(string("1"), Type::INT)])
    );
    assert_plan(
      "select cast(foo as bigint)",
      select(vec![cast(identifier("foo"), Type::BIGINT)])
    );
  }

  #[test]
  #[should_panic(expected = "Expected an identifier after AS")]
  fn test_parser_alias_fail_as() {
    // The test verifies that an identifier follows AS.
    assert_plan(
      "select a col1, b as, c as col3;",
      empty()
    );
  }

  #[test]
  fn test_parser_from() {
    assert_plan(
      "select * from test_table",
      project(
        vec![
          star(),
        ],
        from(None, "test_table", None)
      )
    );

    assert_plan(
      "select * from test_schema.test_table",
      project(
        vec![
          star(),
        ],
        from(Some("test_schema"), "test_table", None)
      )
    );
  }

  #[test]
  fn test_parser_from_project() {
    assert_plan(
      "select * from (select a, b from foo.bar)",
      project(
        vec![
          star(),
        ],
        subquery(
          project(
            vec![
              identifier("a"),
              identifier("b"),
            ],
            from(Some("foo"), "bar", None)
          ),
          None
        )
      )
    );

    assert_plan(
      "select * from (select 1 as a, 2 as b)",
      project(
        vec![
          star(),
        ],
        subquery(
          select(
            vec![
              alias(int(1), "a"),
              alias(int(2), "b"),
            ]
          ),
          None
        )
      )
    );

    assert_plan(
      "select foo.* from (select 1 as a, 2 as b) as foo",
      project(
        vec![
          qualified_star(vec!["foo"]),
        ],
        subquery(
          select(
            vec![
              alias(int(1), "a"),
              alias(int(2), "b"),
            ]
          ),
          Some("foo")
        )
      )
    );
  }

  #[test]
  fn test_parser_from_alias() {
    assert_plan(
      "select col1 as a from test as t",
      project(
        vec![
          alias(identifier("col1"), "a"),
        ],
        from(None, "test", Some("t"))
      ),
    );

    assert_plan(
      "select col1 a from test t",
      project(
        vec![
          alias(identifier("col1"), "a"),
        ],
        from(None, "test", Some("t"))
      ),
    );
  }

  #[test]
  #[should_panic(expected = "Expected an identifier after AS")]
  fn test_parser_from_alias_fail_as() {
    assert_plan(
      "select a from test as",
      empty(),
    );
  }

  #[test]
  fn test_parser_where() {
    assert_plan(
      "select * from TEST where a",
      project(vec![star()], filter(
        identifier("a"), // boolean column
        from(None, "test", None)
      ))
    );

    assert_plan(
      "select * from TEST where 1 = 2 and a > b or c < d",
      project(vec![star()], filter(
        or(
          and(
            equals(
              int(1),
              int(2)
            ),
            greater_than(
              identifier("a"),
              identifier("b")
            )
          ),
          less_than(
            identifier("c"),
            identifier("d")
          )
        ),
        from(None, "test", None)
      ))
    );

    assert_plan(
      "select * from test where 1 = 2 and (a > b or c < d)",
      project(vec![star()], filter(
        and(
          equals(
            int(1),
            int(2)
          ),
          or(
            greater_than(
              identifier("a"),
              identifier("b")
            ),
            less_than(
              identifier("c"),
              identifier("d")
            )
          )
        ),
        from(None, "test", None)
      ))
    );

    assert_plan(
      "select * from test where ((b) = ('def') or (a > 1)) and b = 'abc'",
      project(vec![star()], filter(
        and(
          or(
            equals(
              identifier("b"),
              string("def")
            ),
            greater_than(
              identifier("a"),
              int(1)
            )
          ),
          equals(
            identifier("b"),
            string("abc")
          )
        ),
        from(None, "test", None)
      ))
    );
  }

  #[test]
  fn test_parser_limit() {
    assert_plan(
      "select * from TEST_SCHEMA.TEST_TABLE as ABC limit 123",
      limit(
        123,
        project(vec![star()], from(Some("test_schema"), "test_table", Some("abc")))
      )
    );

    assert_plan(
      "select * from test limit 123",
      limit(
        123,
        project(vec![star()], from(None, "test", None))
      )
    );
  }

  #[test]
  #[should_panic(expected = "Expected SELECT query or VALUES list")]
  fn test_parser_insert_into_error() {
    assert_plan(
      "insert into test_table",
      empty()
    );
  }

  #[test]
  #[should_panic(expected = "Expected expression but found ')'")]
  fn test_parser_insert_into_values_unclosed_list() {
    assert_plan(
      "insert into test_table values (1, 'a', )",
      empty()
    );
  }

  #[test]
  #[should_panic(expected = "Expected '('")]
  fn test_parser_insert_into_values_unclosed_sequence() {
    assert_plan(
      "insert into test_table values (1, 'a'),",
      empty()
    );
  }

  #[test]
  #[should_panic(expected = "Mismatch in the number of expressions: expected 2 but found 3")]
  fn test_parser_insert_into_values_expr_mismatch() {
    assert_plan(
      "insert into test_table values (1, 'a'), (2, 'b', 'c')",
      empty()
    )
  }

  #[test]
  #[should_panic(expected = "Mismatch in the number of expressions: expected 3 but found 2")]
  fn test_parser_insert_into_values_cols_mismatch() {
    assert_plan(
      "insert into test_table (a, b, c) values (1, 'a'), (2, 'b')",
      empty()
    )
  }

  #[test]
  #[should_panic(expected = "Expected expression but found ')'")]
  fn test_parser_insert_into_values_empty_list() {
    assert_plan(
      "insert into test_table (a, b, c) values (), (2, 'b')",
      empty()
    )
  }

  #[test]
  fn test_parser_insert_into_values_star() {
    assert_plan(
      "insert into test_table (a, b, c) values (*, 1, 2 + 3)",
      insert_into_values(
        None,
        "test_table",
        vec!["a".to_string(), "b".to_string(), "c".to_string()],
        vec![
          vec![
            star(),
            int(1),
            add(int(2), int(3))
          ],
        ]
      )
    )
  }

  #[test]
  fn test_parser_insert_into_values() {
    assert_plan(
      "insert into TEST_TABLE values (1, 'a'), (2, 'b')",
      insert_into_values(
        None,
        "test_table",
        vec![],
        vec![
          vec![int(1), string("a")],
          vec![int(2), string("b")],
        ]
      )
    );

    assert_plan(
      "insert into TEST_SCHEMA.TEST_TABLE values (1, 'a'), (2, 'b')",
      insert_into_values(
        Some("test_schema"),
        "test_table",
        vec![],
        vec![
          vec![int(1), string("a")],
          vec![int(2), string("b")],
        ]
      )
    );

    assert_plan(
      "insert into test_schema.test_table (a, b) values (1, 'a'), (1 + 2, 'b')",
      insert_into_values(
        Some("test_schema"),
        "test_table",
        vec!["a".to_string(), "b".to_string()],
        vec![
          vec![int(1), string("a")],
          vec![add(int(1), int(2)), string("b")],
        ]
      )
    );
  }

  #[test]
  fn test_parser_insert_into_select() {
    assert_plan(
      "insert into TEST_SCHEMA.TEST_TABLE select 1 as a, 2 as b",
      insert_into_select(
        Some("test_schema"),
        "test_table",
        vec![],
        select(
          vec![
            alias(int(1), "a"),
            alias(int(2), "b"),
          ]
        )
      )
    );

    assert_plan(
      "insert into test_schema.test_table (a, b) select 1 as a, 2 as b",
      insert_into_select(
        Some("test_schema"),
        "test_table",
        vec!["a".to_string(), "b".to_string()],
        select(
          vec![
            alias(int(1), "a"),
            alias(int(2), "b"),
          ]
        )
      )
    );
  }

  #[test]
  fn test_parser_create_schema() {
    assert_plan(
      "create schema TEST;",
      create_schema("test")
    );

    assert_plan(
      "create schema test;",
      create_schema("test")
    );
  }

  #[test]
  #[should_panic(expected = "Expected schema identifier")]
  fn test_parser_create_schema_error() {
    assert_plan(
      "create schema 123;",
      empty()
    );
  }

  #[test]
  #[should_panic(expected = "Expected '('")]
  fn test_parser_create_table_error_no_columns() {
    assert_plan(
      "create table test_schema.test_table;",
      empty()
    );
  }

  #[test]
  #[should_panic(expected = "Expected column name")]
  fn test_parser_create_table_error_no_column_name() {
    assert_plan(
      "create table test_schema.test_table ();",
      empty()
    );
  }

  #[test]
  #[should_panic(expected = "Expected column type")]
  fn test_parser_create_table_error_no_column_type() {
    assert_plan(
      "create table test_schema.test_table (c1);",
      empty()
    );
  }

  #[test]
  #[should_panic(expected = "Expected NOT NULL constraint")]
  fn test_parser_create_table_error_column_non_null() {
    assert_plan(
      "create table test_schema.test_table (c1 int not);",
      empty()
    );
  }

  #[test]
  #[should_panic(expected = "Unknown column type 'int2'")]
  fn test_parser_create_table_error_unknown_column_type() {
    assert_plan(
      "create table test_schema.test_table (c1 int2);",
      empty()
    );
  }

  #[test]
  fn test_parser_create_table() {
    assert_plan(
      "create table TEST_SCHEMA.TEST_TABLE (c0 int);",
      create_table(
        Some("test_schema"),
        "test_table",
        Fields::new(
          vec![
            Field::new("c0".to_string(), Type::INT, true),
          ]
        )
      )
    );

    assert_plan(
      "create table test_schema.test_table (\n
        c0 bool, \n
        c1 int not null, \n
        c2 bigint, \n
        c3 float not null, \n
        c4 double, \n
        c5 text null\n
      );",
      create_table(
        Some("test_schema"),
        "test_table",
        Fields::new(
          vec![
            Field::new("c0".to_string(), Type::BOOL, true),
            Field::new("c1".to_string(), Type::INT, false),
            Field::new("c2".to_string(), Type::BIGINT, true),
            Field::new("c3".to_string(), Type::FLOAT, false),
            Field::new("c4".to_string(), Type::DOUBLE, true),
            Field::new("c5".to_string(), Type::TEXT, true),
          ]
        )
      )
    );
  }

  #[test]
  fn test_parser_drop_schema() {
    assert_plan(
      "drop schema TEST_SCHEMA;",
      drop_schema("test_schema", false)
    );

    assert_plan(
      "drop schema test_schema;",
      drop_schema("test_schema", false)
    );

    assert_plan(
      "drop schema test_schema cascade;",
      drop_schema("test_schema", true)
    );
  }

  #[test]
  fn test_parser_drop_table() {
    assert_plan(
      "drop table TEST_TABLE;",
      drop_table(None, "test_table")
    );

    assert_plan(
      "drop table test_table;",
      drop_table(None, "test_table")
    );

    assert_plan(
      "drop table test_schema.test_table;",
      drop_table(Some("test_schema"), "test_table")
    );
  }

  #[test]
  fn test_parser_multiple_statements() {
    assert_plans(
      "select 1; select 2; select 3",
      vec![
        select(vec![int(1)]),
        select(vec![int(2)]),
        select(vec![int(3)]),
      ],
    );
  }

  #[test]
  fn test_parser_not_equals() {
    assert_plan(
      "select * from test where a <> 1",
      project(vec![star()], filter(
        not_equals(identifier("a"), int(1)),
        from(None, "test", None)
      ))
    );

    assert_plan(
      "select * from test where a <> b",
      project(vec![star()], filter(
        not_equals(identifier("a"), identifier("b")),
        from(None, "test", None)
      ))
    );
  }

  #[test]
  fn test_parser_not() {
    assert_plan(
      "select * from test where not a",
      project(vec![star()], filter(
        not(identifier("a")),
        from(None, "test", None)
      ))
    );

    assert_plan(
      "select * from test where not not a",
      project(vec![star()], filter(
        not(not(identifier("a"))),
        from(None, "test", None)
      ))
    );

    assert_plan(
      "select * from test where not a and b",
      project(vec![star()], filter(
        and(not(identifier("a")), identifier("b")),
        from(None, "test", None)
      ))
    );
  }

  #[test]
  fn test_parser_is_null() {
    assert_plan(
      "select * from test where a is null",
      project(vec![star()], filter(
        is_null(identifier("a")),
        from(None, "test", None)
      ))
    );

    assert_plan(
      "select * from test where a is not null",
      project(vec![star()], filter(
        is_not_null(identifier("a")),
        from(None, "test", None)
      ))
    );

    assert_plan(
      "select * from test where a is null and b is not null",
      project(vec![star()], filter(
        and(is_null(identifier("a")), is_not_null(identifier("b"))),
        from(None, "test", None)
      ))
    );
  }

  #[test]
  fn test_parser_concat() {
    assert_plan(
      "select 'a' || 'b'",
      select(vec![concat(string("a"), string("b"))])
    );

    assert_plan(
      "select 'a' || 'b' || 'c'",
      select(vec![concat(concat(string("a"), string("b")), string("c"))])
    );
  }

  #[test]
  fn test_parser_cast_as_primary() {
    // CAST must be usable inside arithmetic expressions, not just at the top level.
    assert_plan(
      "select 1 + cast(2 as bigint)",
      select(vec![add(int(1), cast(int(2), Type::BIGINT))])
    );

    assert_plan(
      "select cast(1 as bigint) * cast(2 as double)",
      select(vec![multiply(cast(int(1), Type::BIGINT), cast(int(2), Type::DOUBLE))])
    );

    assert_plan(
      "select cast(a as text) || 'suffix'",
      select(vec![concat(cast(identifier("a"), Type::TEXT), string("suffix"))])
    );
  }

  #[test]
  fn test_parser_float_literals_are_double() {
    // All decimal and exponent literals must parse as DOUBLE (spec Rule 10.2).
    assert_plan("select 1.0", select(vec![double(1.0)]));
    assert_plan("select 1.5", select(vec![double(1.5)]));
    assert_plan("select 0.001", select(vec![double(0.001)]));
    assert_plan("select 1e3", select(vec![double(1e3)]));
    assert_plan("select 1.5e-2", select(vec![double(1.5e-2)]));
    // Integer literals still parse as INT or BIGINT.
    assert_plan("select 1", select(vec![int(1)]));
    assert_plan("select 100000000000", select(vec![bigint(100000000000)]));
  }

  #[test]
  fn test_parser_show_schemas() {
    assert_plan("show schemas", LogicalPlan::UnresolvedShowSchemas);
    assert_plan("SHOW SCHEMAS", LogicalPlan::UnresolvedShowSchemas);
  }

  #[test]
  fn test_parser_show_tables() {
    assert_plan("show tables", LogicalPlan::UnresolvedShowTables(None));
    assert_plan("SHOW TABLES", LogicalPlan::UnresolvedShowTables(None));
    assert_plan(
      "SHOW TABLES IN myschema",
      LogicalPlan::UnresolvedShowTables(Some(Rc::new("myschema".to_string()))),
    );
    assert_plan(
      "show tables in MySchema",
      LogicalPlan::UnresolvedShowTables(Some(Rc::new("myschema".to_string()))),
    );
  }

  #[test]
  #[should_panic(expected = "Expected FROM keyword")]
  fn test_parser_delete_from_missing_from() {
    assert_plan("delete t", empty());
  }

  #[test]
  #[should_panic(expected = "Expected a table name or schema.table qualifier")]
  fn test_parser_delete_from_missing_table() {
    assert_plan("delete from", empty());
  }

  #[test]
  fn test_parser_delete_from() {
    assert_plan(
      "delete from t",
      delete_from(from(None, "t", None))
    );

    assert_plan(
      "DELETE FROM TEST_SCHEMA.T",
      delete_from(from(Some("test_schema"), "t", None))
    );

    assert_plan(
      "delete from t where a > 1",
      delete_from(filter(greater_than(identifier("a"), int(1)), from(None, "t", None)))
    );
  }

  #[test]
  #[should_panic(expected = "Unsupported token 'indexes'")]
  fn test_parser_show_unknown() {
    assert_plan("show indexes", empty());
  }

  #[test]
  fn test_parser_case_when() {
    // Multiple WHEN branches with an ELSE.
    assert_plan(
      "select case when a = 1 then 'one' when a = 2 then 'two' else 'other' end",
      select(vec![
        case_when(
          vec![
            (equals(identifier("a"), int(1)), string("one")),
            (equals(identifier("a"), int(2)), string("two")),
          ],
          Some(string("other")),
        )
      ])
    );
  }

  //==========
  // ORDER BY
  //==========

  #[test]
  fn test_parser_order_by() {
    // Defaults: ASC, with NULLs last.
    assert_plan(
      "select a from test order by a",
      sort(
        vec![sort_key(identifier("a"), true, false)],
        project(vec![identifier("a")], from(None, "test", None))
      )
    );
  }

  #[test]
  fn test_parser_order_by_direction_and_nulls() {
    // DESC defaults to NULLs first.
    assert_plan(
      "select a from test order by a desc",
      sort(
        vec![sort_key(identifier("a"), false, true)],
        project(vec![identifier("a")], from(None, "test", None))
      )
    );

    assert_plan(
      "select a from test order by a asc",
      sort(
        vec![sort_key(identifier("a"), true, false)],
        project(vec![identifier("a")], from(None, "test", None))
      )
    );

    assert_plan(
      "select a from test order by a asc nulls first, b DESC NULLS LAST, c nulls first",
      sort(
        vec![
          sort_key(identifier("a"), true, true),
          sort_key(identifier("b"), false, false),
          sort_key(identifier("c"), true, true),
        ],
        project(vec![identifier("a")], from(None, "test", None))
      )
    );
  }

  #[test]
  fn test_parser_order_by_expressions() {
    assert_plan(
      "select a from test order by a + 1 desc, 2, case when b then 1 else 2 end",
      sort(
        vec![
          sort_key(add(identifier("a"), int(1)), false, true),
          sort_key(int(2), true, false),
          sort_key(
            case_when(vec![(identifier("b"), int(1))], Some(int(2))),
            true,
            false
          ),
        ],
        project(vec![identifier("a")], from(None, "test", None))
      )
    );
  }

  #[test]
  fn test_parser_order_by_with_where_and_limit() {
    assert_plan(
      "select a from test where a > 1 order by a limit 10",
      limit(
        10,
        sort(
          vec![sort_key(identifier("a"), true, false)],
          project(
            vec![identifier("a")],
            filter(greater_than(identifier("a"), int(1)), from(None, "test", None))
          )
        )
      )
    );
  }

  #[test]
  fn test_parser_order_by_without_from() {
    assert_plan(
      "select 1 order by 1",
      sort(vec![sort_key(int(1), true, false)], select(vec![int(1)]))
    );
  }

  #[test]
  fn test_parser_order_by_subquery() {
    assert_plan(
      "select * from (select a from test order by a desc) s order by a",
      sort(
        vec![sort_key(identifier("a"), true, false)],
        project(
          vec![star()],
          subquery(
            sort(
              vec![sort_key(identifier("a"), false, true)],
              project(vec![identifier("a")], from(None, "test", None))
            ),
            Some("s")
          )
        )
      )
    );
  }

  #[test]
  fn test_parser_order_by_nulls_not_reserved() {
    // NULLS, FIRST and LAST are not reserved words.
    assert_plan(
      "select nulls, first, last from test order by first, last desc",
      sort(
        vec![
          sort_key(identifier("first"), true, false),
          sort_key(identifier("last"), false, true),
        ],
        project(
          vec![identifier("nulls"), identifier("first"), identifier("last")],
          from(None, "test", None)
        )
      )
    );
  }

  #[test]
  #[should_panic(expected = "Expected BY after ORDER")]
  fn test_parser_order_by_missing_by() {
    assert_plan("select a from test order a", empty());
  }

  #[test]
  #[should_panic(expected = "Expected FIRST or LAST after NULLS")]
  fn test_parser_order_by_nulls_invalid() {
    assert_plan("select a from test order by a nulls middle", empty());
  }

  #[test]
  #[should_panic(expected = "Expected FIRST or LAST after NULLS")]
  fn test_parser_order_by_nulls_missing_position() {
    assert_plan("select a from test order by a nulls", empty());
  }

  #[test]
  #[should_panic]
  fn test_parser_order_by_empty() {
    assert_plan("select a from test order by", empty());
  }

  //==========
  // GROUP BY
  //==========

  #[test]
  fn test_parser_group_by() {
    assert_plan(
      "select a, b from test group by a, b",
      aggregate(
        vec![identifier("a"), identifier("b")],
        vec![identifier("a"), identifier("b")],
        from(None, "test", None)
      )
    );
  }

  #[test]
  fn test_parser_group_by_expressions() {
    assert_plan(
      "select a + 1 as x from test group by a + 1, b",
      aggregate(
        vec![add(identifier("a"), int(1)), identifier("b")],
        vec![alias(add(identifier("a"), int(1)), "x")],
        from(None, "test", None)
      )
    );
  }

  #[test]
  fn test_parser_group_by_where() {
    assert_plan(
      "select a from test where b > 1 group by a",
      aggregate(
        vec![identifier("a")],
        vec![identifier("a")],
        filter(greater_than(identifier("b"), int(1)), from(None, "test", None))
      )
    );
  }

  #[test]
  fn test_parser_group_by_having() {
    // HAVING is part of the aggregate: it can use aggregates that are not selected.
    assert_plan(
      "select a from test group by a having a > 1",
      aggregate_having(
        vec![identifier("a")],
        vec![identifier("a")],
        greater_than(identifier("a"), int(1)),
        from(None, "test", None)
      )
    );
  }

  #[test]
  fn test_parser_having_without_group_by() {
    // The aggregate has no grouping expressions: the whole input is one group.
    assert_plan(
      "select a from test having a > 1",
      aggregate_having(
        vec![],
        vec![identifier("a")],
        greater_than(identifier("a"), int(1)),
        from(None, "test", None)
      )
    );
  }

  #[test]
  fn test_parser_group_by_order_by_limit() {
    assert_plan(
      "select a from test group by a having a > 1 order by a desc limit 5",
      limit(
        5,
        sort(
          vec![sort_key(identifier("a"), false, true)],
          aggregate_having(
            vec![identifier("a")],
            vec![identifier("a")],
            greater_than(identifier("a"), int(1)),
            from(None, "test", None)
          )
        )
      )
    );
  }

  #[test]
  #[should_panic(expected = "Expected BY after GROUP")]
  fn test_parser_group_by_missing_by() {
    assert_plan("select a from test group a", empty());
  }

  #[test]
  #[should_panic]
  fn test_parser_group_by_empty() {
    assert_plan("select a from test group by", empty());
  }

  //=======
  // JOIN
  //=======

  fn t(name: &str, alias: Option<&str>) -> LogicalPlan {
    from(None, name, alias)
  }

  #[test]
  fn test_parser_join_inner() {
    let cond = equals(
      qualified_identifier(vec!["a"], "id"),
      qualified_identifier(vec!["b"], "id")
    );
    for sql in [
      "select * from t1 a join t2 b on a.id = b.id",
      "select * from t1 a inner join t2 b on a.id = b.id",
      "select * from t1 as a INNER JOIN t2 as b ON a.id = b.id",
    ] {
      assert_plan(
        sql,
        project(
          vec![star()],
          join(JoinType::Inner, Some(cond.clone()), t("t1", Some("a")), t("t2", Some("b")))
        )
      );
    }
  }

  #[test]
  fn test_parser_join_outer() {
    let cond = equals(identifier("x"), identifier("y"));
    for (sql, join_type) in [
      ("select * from t1 left join t2 on x = y", JoinType::Left),
      ("select * from t1 left outer join t2 on x = y", JoinType::Left),
      ("select * from t1 right join t2 on x = y", JoinType::Right),
      ("select * from t1 RIGHT OUTER JOIN t2 ON x = y", JoinType::Right),
      ("select * from t1 full join t2 on x = y", JoinType::Full),
      ("select * from t1 full outer join t2 on x = y", JoinType::Full),
    ] {
      assert_plan(
        sql,
        project(
          vec![star()],
          join(join_type, Some(cond.clone()), t("t1", None), t("t2", None))
        )
      );
    }
  }

  #[test]
  fn test_parser_join_cross() {
    for sql in [
      "select * from t1 cross join t2",
      "select * from t1, t2",
    ] {
      assert_plan(
        sql,
        project(vec![star()], join(JoinType::Cross, None, t("t1", None), t("t2", None)))
      );
    }
  }

  #[test]
  fn test_parser_join_multiple_is_left_associative() {
    assert_plan(
      "select * from t1 join t2 on a = b left join t3 on c = d, t4",
      project(
        vec![star()],
        join(
          JoinType::Cross,
          None,
          join(
            JoinType::Left,
            Some(equals(identifier("c"), identifier("d"))),
            join(
              JoinType::Inner,
              Some(equals(identifier("a"), identifier("b"))),
              t("t1", None),
              t("t2", None)
            ),
            t("t3", None)
          ),
          t("t4", None)
        )
      )
    );
  }

  #[test]
  fn test_parser_join_schema_qualified_and_subquery() {
    assert_plan(
      "select * from s.t1 join (select a from t2) q on t1.a = q.a",
      project(
        vec![star()],
        join(
          JoinType::Inner,
          Some(equals(
            qualified_identifier(vec!["t1"], "a"),
            qualified_identifier(vec!["q"], "a")
          )),
          from(Some("s"), "t1", None),
          subquery(project(vec![identifier("a")], t("t2", None)), Some("q"))
        )
      )
    );
  }

  #[test]
  fn test_parser_join_complex_condition() {
    assert_plan(
      "select * from t1 join t2 on t1.a = t2.a and t1.b > 1",
      project(
        vec![star()],
        join(
          JoinType::Inner,
          Some(and(
            equals(
              qualified_identifier(vec!["t1"], "a"),
              qualified_identifier(vec!["t2"], "a")
            ),
            greater_than(qualified_identifier(vec!["t1"], "b"), int(1))
          )),
          t("t1", None),
          t("t2", None)
        )
      )
    );
  }

  #[test]
  fn test_parser_join_with_all_clauses() {
    assert_plan(
      "select t1.a from t1 join t2 on t1.a = t2.a where t2.b > 1 group by t1.a order by t1.a",
      sort(
        vec![sort_key(qualified_identifier(vec!["t1"], "a"), true, false)],
        aggregate(
          vec![qualified_identifier(vec!["t1"], "a")],
          vec![qualified_identifier(vec!["t1"], "a")],
          filter(
            greater_than(qualified_identifier(vec!["t2"], "b"), int(1)),
            join(
              JoinType::Inner,
              Some(equals(
                qualified_identifier(vec!["t1"], "a"),
                qualified_identifier(vec!["t2"], "a")
              )),
              t("t1", None),
              t("t2", None)
            )
          )
        )
      )
    );
  }

  #[test]
  fn test_parser_join_insert_select() {
    assert_plan(
      "insert into x select t1.a from t1 join t2 on t1.a = t2.a",
      insert_into_select(
        None,
        "x",
        vec![],
        project(
          vec![qualified_identifier(vec!["t1"], "a")],
          join(
            JoinType::Inner,
            Some(equals(
              qualified_identifier(vec!["t1"], "a"),
              qualified_identifier(vec!["t2"], "a")
            )),
            t("t1", None),
            t("t2", None)
          )
        )
      )
    );
  }

  #[test]
  #[should_panic(expected = "Expected ON after the joined table")]
  fn test_parser_join_missing_on() {
    assert_plan("select * from t1 join t2", empty());
  }

  #[test]
  #[should_panic(expected = "Expected ON after the joined table")]
  fn test_parser_left_join_missing_on() {
    assert_plan("select * from t1 left join t2 where a", empty());
  }

  #[test]
  #[should_panic(expected = "Expected JOIN after LEFT")]
  fn test_parser_left_missing_join() {
    assert_plan("select * from t1 left t2", empty());
  }

  #[test]
  #[should_panic(expected = "Expected JOIN after CROSS")]
  fn test_parser_cross_missing_join() {
    assert_plan("select * from t1 cross t2", empty());
  }

  #[test]
  #[should_panic]
  fn test_parser_cross_join_with_on() {
    assert_plan("select * from t1 cross join t2 on a = b", empty());
  }

  #[test]
  #[should_panic]
  fn test_parser_delete_from_join_not_allowed() {
    assert_plan("delete from t1 join t2 on a = b", empty());
  }

  //================
  // Function calls
  //================

  #[test]
  fn test_parser_function_count_star() {
    assert_plan(
      "select count(*) from test",
      project(vec![function("count", vec![star()])], from(None, "test", None))
    );
  }

  #[test]
  fn test_parser_function_arguments() {
    assert_plan(
      "select count(a), sum(a + 1), max(b), f(), g(1, 'x', null) from test",
      project(
        vec![
          function("count", vec![identifier("a")]),
          function("sum", vec![add(identifier("a"), int(1))]),
          function("max", vec![identifier("b")]),
          function("f", vec![]),
          function("g", vec![int(1), string("x"), null()]),
        ],
        from(None, "test", None)
      )
    );
  }

  #[test]
  fn test_parser_function_name_is_normalised() {
    assert_plan(
      "select COUNT(*), Sum(a), MAX(a) from test",
      project(
        vec![
          function("count", vec![star()]),
          function("sum", vec![identifier("a")]),
          function("max", vec![identifier("a")]),
        ],
        from(None, "test", None)
      )
    );
  }

  #[test]
  fn test_parser_function_alias_and_whitespace() {
    assert_plan(
      "select count (*) as n, max(a) m from test",
      project(
        vec![
          alias(function("count", vec![star()]), "n"),
          alias(function("max", vec![identifier("a")]), "m"),
        ],
        from(None, "test", None)
      )
    );
  }

  #[test]
  fn test_parser_function_in_expressions() {
    assert_plan(
      "select count(*)+1, -sum(a), cast(max(a) as bigint), case when min(a)>1 then 1 end from t",
      project(
        vec![
          add(function("count", vec![star()]), int(1)),
          _minus(function("sum", vec![identifier("a")])),
          cast(function("max", vec![identifier("a")]), Type::BIGINT),
          case_when(
            vec![(greater_than(function("min", vec![identifier("a")]), int(1)), int(1))],
            None
          ),
        ],
        from(None, "t", None)
      )
    );
  }

  #[test]
  fn test_parser_function_nested() {
    assert_plan(
      "select max(sum(a)) from test",
      project(
        vec![function("max", vec![function("sum", vec![identifier("a")])])],
        from(None, "test", None)
      )
    );
  }

  #[test]
  fn test_parser_function_qualified_argument() {
    assert_plan(
      "select count(t.*), sum(t.a) from test t",
      project(
        vec![
          function("count", vec![Expression::Star(Rc::new(vec!["t".to_string()]))]),
          function("sum", vec![qualified_identifier(vec!["t"], "a")]),
        ],
        from(None, "test", Some("t"))
      )
    );
  }

  #[test]
  fn test_parser_function_with_group_by_having_order_by() {
    assert_plan(
      "select a, count(*) from test group by a having count(*) > 1 order by count(*) desc",
      sort(
        vec![sort_key(function("count", vec![star()]), false, true)],
        aggregate_having(
          vec![identifier("a")],
          vec![identifier("a"), function("count", vec![star()])],
          greater_than(function("count", vec![star()]), int(1)),
          from(None, "test", None)
        )
      )
    );
  }

  #[test]
  fn test_parser_function_in_where_and_values() {
    assert_plan(
      "select a from test where f(a) = 1",
      project(
        vec![identifier("a")],
        filter(equals(function("f", vec![identifier("a")]), int(1)), from(None, "test", None))
      )
    );
    assert_plan("select f(1)", select(vec![function("f", vec![int(1)])]));
  }

  #[test]
  fn test_parser_identifier_followed_by_paren_in_other_statements() {
    // Parentheses after a table name or in column lists are not function calls.
    assert_plan(
      "insert into t (a, b) values (1, 2)",
      insert_into_values(
        None,
        "t",
        vec!["a".to_string(), "b".to_string()],
        vec![vec![int(1), int(2)]]
      )
    );
  }

  #[test]
  #[should_panic(expected = "Expected ')' to close the function call")]
  fn test_parser_function_unclosed() {
    assert_plan("select count(* from test", empty());
  }

  #[test]
  #[should_panic(expected = "Expected ')' to close the function call")]
  fn test_parser_function_missing_comma() {
    assert_plan("select count(a b) from test", empty());
  }

  #[test]
  #[should_panic(expected = "Expected expression but found ')'")]
  fn test_parser_function_trailing_comma() {
    assert_plan("select count(a,) from test", empty());
  }

  #[test]
  #[should_panic(expected = "Expected expression but found ','")]
  fn test_parser_function_leading_comma() {
    assert_plan("select count(,) from test", empty());
  }

  #[test]
  #[should_panic(expected = "Unexpected token '('")]
  fn test_parser_function_qualified_name() {
    assert_plan("select s.count(*) from test", empty());
  }
}
