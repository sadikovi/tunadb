# tunadb SQL Semantics

This document is the authoritative reference for SQL semantics in tunadb. When implementing any expression, plan node, or runtime evaluator, these rules take precedence over any prior behaviour. The semantics follow PostgreSQL except where explicitly noted.

---

## 1. Type System

### 1.1 Primitive types

| Type     | Rust type | Description                        |
|----------|-----------|------------------------------------|
| `NULL`   | —         | Absence of a value. Used only as a type-level sentinel during analysis; not a storable column type. |
| `BOOL`   | `bool`    | Boolean: `true` or `false`         |
| `INT`    | `i32`     | 32-bit signed integer              |
| `BIGINT` | `i64`     | 64-bit signed integer              |
| `FLOAT`  | `f32`     | 32-bit IEEE 754 floating point     |
| `DOUBLE` | `f64`     | 64-bit IEEE 754 floating point     |
| `TEXT`   | `String`  | UTF-8 string of arbitrary length   |

### 1.2 Type vs nullability

Every expression has two independent properties: a **static type** and a **nullability flag**. A `BOOL` column can be nullable. A `NULL` literal has type `NULL` and is always nullable. The static type is determined at analysis time; nullability propagates according to the rules in Section 2.

---

## 2. NULL Semantics

### 2.1 NULL is unknown

NULL represents an unknown value. It is not a value itself. No assumption can be made about what a NULL value would be if it were known.

### 2.2 NULL propagation in expressions

Any arithmetic or comparison operation with a NULL operand produces NULL at runtime. The static type is still inferred from the non-null operands (see Section 3.2). This means analysis can always determine a result type even when inputs may be NULL at runtime.

### 2.3 Equality and NULL

`x = NULL` is always NULL, never TRUE or FALSE. This follows from Rule 2.2: comparing an unknown value to anything yields an unknown result. To test whether a value is NULL, use `IS NULL` or `IS NOT NULL` (Section 7).

### 2.4 IS NULL and IS NOT NULL

`NULL IS NULL` → `TRUE`. `NULL IS NOT NULL` → `FALSE`. These are the only expressions that produce a definite non-NULL result from a NULL input.

### 2.5 Nullability propagation table

| Expression                                | nullable?                              |
|-------------------------------------------|----------------------------------------|
| `+`, `-`, `*`, `/` (binary)               | `left.nullable OR right.nullable`      |
| `=`, `<>`, `<`, `>`, `<=`, `>=`          | `left.nullable OR right.nullable`      |
| `AND`                                     | `left.nullable OR right.nullable`      |
| `OR`                                      | `left.nullable OR right.nullable`      |
| `\|\|` (concat)                           | `left.nullable OR right.nullable`      |
| `NOT expr`                                | `expr.nullable`                        |
| `CAST(x AS T)`                            | `x.nullable`                           |
| `IS NULL`, `IS NOT NULL`                  | always `false`                         |
| `x AS alias`                              | `x.nullable`                           |
| Unary `+`, unary `-`                      | `child.nullable`                       |
| Column reference                          | from column definition                 |
| Literals (`1`, `'text'`, `true`, …)      | always `false`                         |
| `NULL` literal                            | always `true`                          |

### 2.6 Three-valued logic for AND / OR

**AND truth table:**

| AND       | TRUE  | FALSE     | NULL  |
|-----------|-------|-----------|-------|
| **TRUE**  | TRUE  | FALSE     | NULL  |
| **FALSE** | FALSE | FALSE     | FALSE |
| **NULL**  | NULL  | **FALSE** | NULL  |

`FALSE AND NULL = FALSE` because one false operand makes the conjunction false regardless of the other.

**OR truth table:**

| OR        | TRUE      | FALSE | NULL  |
|-----------|-----------|-------|-------|
| **TRUE**  | TRUE      | TRUE  | TRUE  |
| **FALSE** | TRUE      | FALSE | NULL  |
| **NULL**  | **TRUE**  | NULL  | NULL  |

`TRUE OR NULL = TRUE` because one true operand makes the disjunction true regardless of the other.

The bold cells are short-circuit results where one operand dominates. These apply at runtime. The type system does not track short-circuit behaviour — nullability is always conservatively propagated at analysis time.

**Evaluation order.** The left operand is evaluated first. The right operand is not evaluated if the left one decides the result: `FALSE AND x` is `FALSE` and `TRUE OR x` is `TRUE`, even if `x` would fail. A condition can therefore guard the next one: `b <> 0 AND a / b > 1` does not fail with a division by zero. A `NULL` on the left does not decide the result, so the right operand is evaluated. PostgreSQL does not guarantee the order.

### 2.7 Filter / WHERE and NULL

A `WHERE` or `FILTER` clause passes a row if and only if the predicate evaluates to `TRUE`. Rows where the predicate evaluates to `NULL` or `FALSE` are excluded.

---

## 3. Implicit Type Promotion

Implicit promotion happens automatically during analysis when operand types differ. It **only widens — it never narrows**. If no implicit promotion path exists, analysis fails with a type error and the user must write an explicit `CAST`.

### 3.1 Numeric widening order

```
DOUBLE > FLOAT > BIGINT > INT
```

For any binary operation between two numeric types, the result type is the wider of the two.

### 3.2 NULL in arithmetic — type inference

`NULL op T` and `T op NULL` both infer result type `T` statically. At runtime the result is NULL. `NULL op NULL` infers type `NULL`.

### 3.3 Division result types — integer division

Integer division truncates toward zero: `7 / 2 = 3`, `-7 / 2 = -3`.

| Left              | Right             | Result  |
|-------------------|-------------------|---------|
| `INT`             | `INT`             | `INT`   |
| `BIGINT`          | `INT`             | `BIGINT`|
| `INT`             | `BIGINT`          | `BIGINT`|
| `BIGINT`          | `BIGINT`          | `BIGINT`|
| `FLOAT`           | any numeric       | `FLOAT` |
| any numeric       | `FLOAT`           | `FLOAT` |
| `DOUBLE`          | any numeric       | `DOUBLE`|
| any numeric       | `DOUBLE`          | `DOUBLE`|
| `NULL`            | `T`               | `T`     |
| `T`               | `NULL`            | `T`     |
| `NULL`            | `NULL`            | `NULL`  |

To obtain a fractional result from integer operands, cast explicitly: `CAST(x AS DOUBLE) / y`.

### 3.4 Implicit promotion is numeric-only

`TEXT` cannot be implicitly promoted to or from any other type. `BOOL` cannot be implicitly promoted to or from any other type. Mixed-type comparisons or arithmetic involving `TEXT` or `BOOL` require explicit `CAST`.

---

## 4. Explicit Casts — `CAST(x AS T)`

Explicit casts are a user instruction to convert a value. They are validated at analysis time for plausibility. Widening casts always succeed at runtime. Narrowing casts are checked at analysis and may fail at runtime if the value is out of range or unparseable.

### 4.1 Widening casts — always succeed at runtime

```
INT    → BIGINT, FLOAT, DOUBLE, TEXT
BIGINT → FLOAT, DOUBLE, TEXT
FLOAT  → DOUBLE, TEXT
DOUBLE → TEXT
BOOL   → TEXT  ('true' / 'false')
NULL   → any type  (result is NULL with the target type)
```

### 4.2 Narrowing casts — validated at analysis, may fail at runtime

```
BIGINT → INT       fails if value is outside i32 range
DOUBLE → FLOAT     may lose precision; fails if a finite value is outside f32 range
DOUBLE → BIGINT    truncates toward zero; fails if outside i64 range
DOUBLE → INT       truncates toward zero; fails if outside i32 range
FLOAT  → BIGINT    truncates toward zero; fails if outside i64 range
FLOAT  → INT       truncates toward zero; fails if outside i32 range
TEXT   → INT       fails if not a valid integer string
TEXT   → BIGINT    fails if not a valid integer string
TEXT   → FLOAT     fails if not a valid float string or if a number is outside f32 range
TEXT   → DOUBLE    fails if not a valid float string or if a number is outside f64 range
TEXT   → BOOL      accepts 'true'/'false' case-insensitively; fails otherwise
```

### 4.3 Invalid casts

Any cast not listed in 4.1 or 4.2 is rejected at analysis time with a type error.

### 4.4 String concatenation and TEXT casts

The `||` operator requires both operands to be `TEXT`. To concatenate a non-text value, cast it explicitly: `CAST(count AS TEXT) || ' rows'`. This is intentionally stricter than PostgreSQL's implicit-cast behaviour and may be relaxed in a future version.

---

## 5. Comparison Operators

### 5.1 Operators

`=`, `<>`, `!=`, `<`, `>`, `<=`, `>=`

`<>` and `!=` are both accepted as not-equals operators and are interchangeable.

### 5.2 Type compatibility

Both operands must have compatible types. If they differ and a numeric widening path exists (Section 3.1), the narrower operand is implicitly widened to match the wider type. Analysis inserts an implicit `CAST` node. If the types are incompatible (e.g. `TEXT` vs `INT`), a type error is raised and the user must write an explicit `CAST`.

### 5.3 Result type and nullability

The result type of any comparison is always `BOOL`. The result is nullable if either operand is nullable, because a NULL operand produces a NULL result (Rule 2.2).

### 5.4 Comparing with NULL

`x = NULL` is always NULL (not FALSE). Use `IS NULL` to test for NULL.

### 5.5 TEXT comparisons

`TEXT` values are compared lexicographically by byte value (UTF-8 order).

### 5.6 BOOL comparisons

`BOOL` values are comparable: `FALSE < TRUE`.

---

## 6. Logical Operators

### 6.1 AND, OR, NOT

Operands of `AND`, `OR`, and `NOT` must be of type `BOOL`. Operands with a nullable `BOOL` type are accepted; the NULL value is handled at runtime per the three-valued logic tables in Section 2.6.

### 6.2 Result type

Always `BOOL`.

### 6.3 Nullability

Propagates as defined in Section 2.5.

### 6.4 NOT truth table

| Input | Result |
|-------|--------|
| TRUE  | FALSE  |
| FALSE | TRUE   |
| NULL  | NULL   |

---

## 7. IS NULL / IS NOT NULL

### 7.1 IS NULL

`x IS NULL` returns `TRUE` if `x` evaluates to NULL, `FALSE` otherwise. The result is always a non-nullable `BOOL`.

### 7.2 IS NOT NULL

`x IS NOT NULL` returns `TRUE` if `x` is not NULL, `FALSE` if it is NULL. The result is always a non-nullable `BOOL`.

### 7.3 Always non-nullable

These are the only expressions that consume a potentially nullable input and always produce a non-null result.

---

## 8. Arithmetic Operators

### 8.1 Operators

Binary: `+`, `-`, `*`, `/`. Unary: `+`, `-`.

### 8.2 Operand types

Operands must be numeric (`INT`, `BIGINT`, `FLOAT`, `DOUBLE`) or `NULL`. Mixed numeric types are promoted per Section 3.1. Non-numeric operands are a type error.

### 8.3 Result type

Follows Sections 3.1–3.3.

### 8.4 Overflow

Overflow is a **runtime error** for all numeric types. Integers do not wrap silently, and floating point operations do not return infinity when the operands are finite: `1e308 * 10` is an error.

Infinity is a value only if it is explicitly cast from a string (`CAST('inf' AS DOUBLE)`, `CAST('-Infinity' AS FLOAT)`). Arithmetic with an infinite operand follows IEEE 754 and is not an overflow: `inf + 1` is `inf`.

Floating point underflow is not an error. A result that is too small becomes `0`: `1e-300 * 1e-300` is `0`.

### 8.5 Division by zero

Division by zero is a **runtime error** for both integer and float operands. Division of finite operands never returns infinity or NaN, see Section 8.4 for the overflow and Section 8.6 for NaN.

### 8.6 NaN

NaN can arise only if explicitly cast from a string (`CAST('NaN' AS FLOAT)`, `CAST('NaN' AS DOUBLE)`), or from an operation on infinity that has no defined result (`inf - inf`, `inf * 0`, `inf / inf`). Arithmetic with a NaN operand propagates NaN. NULL propagation (Section 2.2) takes precedence: if either operand is NULL the result is NULL regardless of NaN.

NaN is ordered **greater than all non-NaN values**. This matches PostgreSQL sort semantics and deviates from IEEE 754 in order to give NaN a stable, consistent position in sort order and index structures.

Full truth table for comparisons where `x` and `y` are non-NaN finite-or-infinite values:

| Op   | NaN ○ NaN | NaN ○ x | x ○ NaN | x ○ y    |
|------|-----------|---------|---------|----------|
| `=`  | TRUE      | FALSE   | FALSE   | `x = y`  |
| `<>` | FALSE     | TRUE    | TRUE    | `x ≠ y`  |
| `>`  | FALSE     | TRUE    | FALSE   | `x > y`  |
| `>=` | TRUE      | TRUE    | FALSE   | `x ≥ y`  |
| `<`  | FALSE     | FALSE   | TRUE    | `x < y`  |
| `<=` | TRUE      | FALSE   | TRUE    | `x ≤ y`  |

---

## 9. String Concatenation

### 9.1 Operator

`x || y` concatenates two `TEXT` values. The result type is `TEXT`.

### 9.2 NULL propagation

If either operand is NULL, the result is NULL.

### 9.3 Type requirement

Both operands must be `TEXT`. To concatenate a non-text value, cast it explicitly:

```sql
CAST(123 AS TEXT) || ' items'
```

This is intentionally stricter than PostgreSQL's behaviour (which auto-casts to text). It may be relaxed in a future version.

---

## 10. Number Literals

### 10.1 Integer literals

An integer literal that fits in `i32` range is parsed as `INT`. One that requires more than 32 bits is parsed as `BIGINT`. A value that overflows `i64` is a parse error.

### 10.2 Float literals

Any literal containing a decimal point or exponent (`1.0`, `1e3`, `1.5e-2`) is parsed as `DOUBLE`. A value that is too large for a `DOUBLE`, such as `1e999`, is a parse error. There is no implicit `FLOAT` literal. To produce a `FLOAT` value, use an explicit cast:

```sql
CAST(1.0 AS FLOAT)
```

### 10.3 Unary minus on literals

In expression context, `-` is always parsed as the unary minus operator applied to the following primary expression. It is not folded into the literal at parse time. The result is `UnaryMinus(literal)` which the analyser may constant-fold. This means `-2147483648` is `UnaryMinus(LiteralBigInt(2147483648))` and has type `BIGINT`, not `INT`.

---

## 11. INSERT Type Compatibility

### 11.1 Column assignment rules

When inserting a value of type `S` into a column of type `T`:

- `S = T` → allowed
- `S` implicitly widens to `T` (Section 3.1, widening only) → allowed without explicit cast
- `S` is `NULL` → allowed into any **nullable** column; rejected at runtime for `NOT NULL` columns
- Otherwise → rejected at analysis time; user must write `CAST(expr AS T)`

### 11.2 Column count

The number of value expressions must exactly match the number of named columns.

---

## 12. Filter / WHERE

### 12.1 Type requirement

The filter expression must have static type `BOOL` after type resolution. A non-`BOOL` expression is a type error.

### 12.2 Runtime NULL exclusion

At runtime, a row passes the filter only when the expression evaluates to `TRUE`. Rows where the predicate evaluates to `NULL` or `FALSE` are excluded (Rule 2.7). A nullable `BOOL` expression is valid in a filter — NULL rows are simply excluded at runtime.

---

## 13. Identifiers and Name Resolution

### 13.1 Case normalisation

Unquoted identifiers are case-insensitive and normalised to lowercase during parsing.

### 13.2 Quoted identifiers

Identifiers wrapped in double quotes (`"My Column"`) are case-sensitive and preserve their original casing. A literal double-quote inside a quoted identifier is escaped by doubling it: `"say ""hello"""`.

### 13.3 Resolution

Identifier resolution follows the output schema of the child plan node. An identifier that matches zero columns is an unresolved expression error. An identifier that matches more than one column is an ambiguity error.

---

## 14. Subqueries and Aliases

### 14.1 Default subquery alias

A subquery without an explicit alias is assigned the internal alias `?subquery?`.

### 14.2 Column qualification

Column references into a subquery must be qualified with the subquery alias when ambiguity exists between the outer and inner scopes.

### 14.3 Table aliases

A table alias (`FROM t x` or `FROM t AS x`) replaces the name of the table for the whole query: its columns are qualified with the alias (`x.a`, `x.*`), and the table name and the schema-qualified name (`t.a`, `s.t.a`) no longer refer to them. Without an alias, a table's columns are qualified with the table name, optionally preceded by the schema name. Unqualified column names are not affected.

---

## 15. CASE WHEN

### 15.1 Syntax

```sql
CASE
  WHEN condition1 THEN result1
  WHEN condition2 THEN result2
  ...
  [ELSE default]
END
```

### 15.2 Evaluation order

Branches are evaluated left-to-right. The first WHEN that evaluates to `TRUE` determines the result; remaining branches are not evaluated.

### 15.3 WHEN condition type

Each WHEN expression must have type `BOOL` after type resolution. A non-`BOOL` condition is a type error.

### 15.4 Result type

All THEN branches and the ELSE branch must have compatible types. The result type is the widest type across all branches using the numeric widening order from Section 3.1. `NULL` literals are compatible with any type. `TEXT` and `BOOL` branches must all be the same type; mixing `TEXT` with a numeric type is an error.

Implicit casts are inserted automatically where a branch is narrower than the result type.

### 15.5 No ELSE clause

When no ELSE is provided and no WHEN branch matches, the result is `NULL`. The result type is still inferred from the THEN branches (or `NULL` if all are `NULL` literals).

### 15.6 Nullability

A `CASE WHEN` expression is nullable if:
- No `ELSE` clause is present (implicit `NULL` result when nothing matches), or
- Any `THEN` branch is nullable, or
- The `ELSE` expression is nullable.

---

## 16. ORDER BY

### 16.1 Syntax

```sql
SELECT ... [WHERE ...] ORDER BY key [, key ...] [LIMIT n]

key := expression [ASC | DESC] [NULLS FIRST | NULLS LAST]
```

`ORDER BY` is applied after `WHERE` and the select list, and before `LIMIT`. `ASC` is the default direction. `NULLS`, `FIRST` and `LAST` are not reserved words.

### 16.2 Ordering

Rows are ordered by the first key; rows that are equal on it are ordered by the second key, and so on.

- **Direction.** `ASC` orders from smallest to largest, `DESC` reverses that order.
- **NULL.** NULLs are placed before or after all non-NULL values, as given by `NULLS FIRST` or `NULLS LAST`. Without it, NULLs are treated as larger than every other value: last for `ASC`, first for `DESC`. The placement is independent of the direction, so `DESC NULLS LAST` puts NULLs at the end.
- **Equal values.** NULLs are equal to each other, as are NaNs.
- **Types.** Every storable type can be ordered: numbers numerically, `BOOL` as `FALSE < TRUE` (Section 5.6), and `TEXT` by UTF-8 byte value (Section 5.5). Floating point follows Section 8.6: NaN is greater than all other values and equal to itself, and `0.0` equals `-0.0`.
- **Mixed numeric types** in one key expression are promoted as in Section 3.1.

The order of rows that are equal on every key is unspecified.

### 16.3 Resolving keys

Every key is resolved on its own, so the meaning of a key does not depend on the other keys. A key is resolved in this order:

1. **Position.** A bare integer literal `n` refers to the `n`-th column of the select list (starting at 1). It is an error if `n` is outside the list. Any other constant, including `-1` or `1 + 0`, is an ordinary expression and orders nothing.
2. **Output column.** Identifiers are matched against the names of the select list, including aliases: `SELECT a AS x FROM t ORDER BY x`. A name that matches more than one output column is an ambiguity error.
3. **Input column.** If the name is not in the select list, it is resolved against the columns of the `FROM` clause, so a query can be ordered by a column it does not select: `SELECT a FROM t ORDER BY b`. This only applies to a plain `SELECT`.

A key is resolved as a whole, either against the select list or against the `FROM` clause. Different keys can use different ones, `SELECT a AS x FROM t ORDER BY x, b`, but a single key cannot mix them: `ORDER BY x + b` is an error, because `x` is not a column of `t`. If a key is resolved against the `FROM` clause, but one of its unqualified names is also in the select list with a different value, the name is ambiguous and it is an error: `SELECT -a AS a FROM t ORDER BY a + b`. Qualify the name to use the column (`t.a + b`).

A key can be any expression over the columns that resolve in the steps above. An identifier that resolves in none of them is an unresolved expression error.

### 16.4 Memory

`ORDER BY` has to see all of its input before it can return a row, so the input is buffered. The buffered rows are accounted against the query memory pool. Spilling to disk is not implemented: a sort that exceeds the pool aborts with a "spill to disk is not implemented" error.

---

## 17. GROUP BY and Aggregate Functions

### 17.1 Syntax

```sql
SELECT select_list FROM ... [WHERE ...] [GROUP BY expr [, ...]] [HAVING condition]
  [ORDER BY ...] [LIMIT n]
```

Aggregate functions: `COUNT(*)`, `COUNT(expr)`, `SUM(expr)`, `AVG(expr)`, `MIN(expr)`, `MAX(expr)`. Function names are case-insensitive. Every function takes exactly one argument, and `*` is only accepted as the argument of `COUNT`: `SUM(*)` and `COUNT(t.*)` are errors. `DISTINCT` inside an aggregate is not supported. A query is an *aggregate query* if it has a `GROUP BY` or a `HAVING` clause, or if its select list contains an aggregate function.

### 17.2 Groups

The rows that pass `WHERE` are divided into groups of rows that have equal values for all grouping expressions, and the query returns one row per group. Values are equal for grouping purposes if they are equal in the sense of `=`, except that NULLs are equal to each other and NaNs are equal to each other (Section 8.6); `0.0` and `-0.0` are equal. Without a `GROUP BY`, all rows form a single group. The order of the groups is not defined; use `ORDER BY` to sort them.

A grouping expression is an expression over the columns of the `FROM` clause. A bare integer literal `n` refers to the `n`-th expression of the select list, which must not contain an aggregate function. Select aliases are not allowed in `GROUP BY`. Aggregate functions are not allowed in `GROUP BY` or in `WHERE`.

### 17.3 The select list and HAVING

Every expression of the select list and of `HAVING` is evaluated once per group, and may be:

- a grouping expression, or an expression built only from grouping expressions and constants;
- an aggregate function, whose argument is evaluated for every row of the group, or an expression that uses aggregate functions.

A column of the input that is used outside of an aggregate function must therefore be part of a grouping expression, otherwise analysis fails with an error. Aggregate functions cannot be nested. A grouping expression is recognised in the select list when it is the same expression, so `SELECT a + 1 ... GROUP BY a + 1` is valid and `SELECT a ... GROUP BY a + 1` is not.

`HAVING` has type `BOOL` and keeps the groups for which it evaluates to `TRUE`, as `WHERE` does (Section 12). `HAVING` without `GROUP BY` filters the single group.

### 17.4 Aggregate functions

All aggregate functions ignore NULL argument values.

| Function | Argument | Result type | Result |
|----------|----------|-------------|--------|
| `COUNT(*)` | none | `BIGINT` | The number of rows in the group. |
| `COUNT(e)` | any type | `BIGINT` | The number of rows where `e` is not NULL. |
| `SUM(e)` | numeric | `INT` and `BIGINT`: `BIGINT`; `FLOAT`: `FLOAT`; `DOUBLE`: `DOUBLE` | The sum of the non-NULL values. |
| `AVG(e)` | numeric | `DOUBLE` | The arithmetic mean of the non-NULL values. |
| `MIN(e)` | numeric, `TEXT`, `BOOL` | the type of `e` | The smallest non-NULL value. |
| `MAX(e)` | numeric, `TEXT`, `BOOL` | the type of `e` | The largest non-NULL value. |

- `COUNT` is never NULL. All other aggregates return NULL if the group has no non-NULL values.
- `SUM` overflow is a runtime error, as for `+` (Section 8.4). The sum of `INT` values is a `BIGINT`, so it overflows only after 2^32 maximal values. `FLOAT` and `DOUBLE` sums are computed in the type of the argument. Values are added one by one, so it is an error if any intermediate sum overflows, even if the total would fit.
- `AVG` is computed in `DOUBLE`: the values are converted to `DOUBLE` and added, so `AVG` of `BIGINT` values larger than 2^53 is not exact. It is an error if the sum overflows.
- `MIN` and `MAX` order values as `ORDER BY` does (Section 16.2): `FALSE < TRUE`, text by UTF-8 bytes, and NaN greater than every other number, so `MAX` of a group that contains a NaN is NaN.
- A `NULL` literal argument has type `NULL`: `COUNT` of it is 0, and the other functions return NULL, with the type `NULL` for `SUM`, `MIN` and `MAX`.
- `SUM` and `AVG` of a non-numeric argument, and `MIN` and `MAX` of a type that cannot be ordered, are analysis errors.

### 17.5 Empty input

An aggregate query without `GROUP BY` always returns exactly one row, even if there are no input rows: `COUNT` is 0 and the other aggregates are NULL. `HAVING` can remove that row. With `GROUP BY`, no input rows means no groups, so no output rows.

A `SELECT` without `FROM` has one input row that has no columns, so `SELECT count(*)` is 1 and `SELECT max(5)` is 5. Aggregate functions are not allowed in a `VALUES` list.

### 17.6 ORDER BY and LIMIT

`ORDER BY` of an aggregate query sorts the groups. A key is resolved in one of these ways:

- A key that calls no aggregate function is resolved against the select list as in Section 16.3, so it can use select aliases, positions, and expressions over them. It can also use a grouping column, or an expression over grouping columns, that is not in the select list, and grouping columns can be qualified (`ORDER BY t.a`).
- A key that calls an aggregate function is evaluated for each group, like an expression in the select list, so its columns must be grouping columns or arguments of aggregate functions (`ORDER BY sum(b) DESC`, `ORDER BY count(*) + a`). The function does not have to be selected, and one that is selected is computed once. Its arguments are columns of the input, so a select alias cannot be used in the same key (`ORDER BY n + sum(b)` is an error, where `n` is an alias): write the aggregate itself instead of its alias.

A query that has neither `GROUP BY` nor an aggregate in the select list is not an aggregate query: `SELECT a FROM t ORDER BY count(*)` is an error, whereas PostgreSQL treats it as one. The sort does not change the columns of the result.

### 17.7 Memory

Aggregation keeps the state of every group in memory, one entry per distinct combination of grouping values, accounted against the query memory pool. Spilling to disk is not implemented: an aggregation that exceeds the pool aborts with a "spill to disk is not implemented" error.

---

## 18. JOIN

### 18.1 Syntax

```
FROM a [INNER] JOIN b ON <condition>
FROM a LEFT  [OUTER] JOIN b ON <condition>
FROM a RIGHT [OUTER] JOIN b ON <condition>
FROM a FULL  [OUTER] JOIN b ON <condition>
FROM a CROSS JOIN b
FROM a, b
```

`a, b` is the same as `a CROSS JOIN b`. Joins are left-associative: `a JOIN b ON .. JOIN c ON ..` is `(a JOIN b) JOIN c`. Each side is a table, optionally with an alias, or a subquery. `ON` is required for every join except `CROSS JOIN`, which does not take one. `USING` and `NATURAL` are not supported.

### 18.2 Result rows

The columns of the result are the columns of the left side followed by the columns of the right side. A pair of a left row and a right row *matches* if the condition is `TRUE` for it; a condition that is `FALSE` or `NULL` does not match (Section 2.7).

| Join type | Rows |
|-----------|------|
| `INNER` | Every matching pair. |
| `CROSS`, `,` | Every pair, there is no condition. |
| `LEFT` | Every matching pair, and every left row that has no match, with `NULL` for all right columns. |
| `RIGHT` | Every matching pair, and every right row that has no match, with `NULL` for all left columns. |
| `FULL` | Every matching pair, and the unmatched rows of both sides, each with `NULL` for the other side. |

A row that matches several rows of the other side appears once for each pair. The order of the result rows is not defined; use `ORDER BY` to sort them.

### 18.3 The condition

The condition must have type `BOOL`, as for `WHERE` (Section 12.1). It cannot contain an aggregate function. It can refer to the columns of both sides, which includes the columns of every table joined earlier in the chain, but not to the tables that come later. `WHERE` is applied to the joined rows, after the join: for an outer join, a condition in `ON` decides which rows are matched, whereas a condition in `WHERE` removes rows from the result, including the `NULL`-extended ones.

### 18.4 Columns and names

Every column keeps the qualifier it has in its own side (Section 14): the table name or alias, or the subquery alias. An unqualified column name that exists on both sides is ambiguous and is an error ("Duplicate expressions found"); qualify it (`t.a`). A table that is joined with itself needs an alias for each side, otherwise a qualified reference matches both sides and is ambiguous.

`*` expands to all the columns of the left side followed by those of the right side, in order, so duplicate names can appear in the result. `t.*` expands to the columns of `t` only. The pseudo-column `_rowid_` belongs to a table and is not visible through a join.

### 18.5 Nullability

For `LEFT` and `FULL` joins every column of the right side is nullable, and for `RIGHT` and `FULL` joins every column of the left side is nullable, whatever they are in the table.

### 18.6 Memory

The join is a nested loop: the right side is read into memory once, accounted against the query memory pool. The left side is read row by row while the result is read, so the result is not kept in memory, and with `LIMIT` the remaining left rows are not read. Spilling to disk is not implemented: a join whose right side exceeds the pool aborts with a "spill to disk is not implemented" error.

---

## 19. Reading and Writing

### 19.1 A statement sees the data as of its start

A statement sees the data as it was when the statement started, including the changes of earlier statements in the same transaction. It never sees its own changes, which matches PostgreSQL.

With a table `t` that contains 1, 2 and 3:

| Statements | Result |
|---|---|
| `INSERT INTO t SELECT a + 10 FROM t` | Adds exactly 11, 12 and 13. The new rows are not read again. |
| `DELETE FROM t WHERE a > 1` | Checks every original row once, and deletes 2 and 3. |
| `DELETE FROM t`, then `SELECT a FROM t` in the same transaction | No rows. |

### 19.2 Reading a result while the data changes

The rows of a query can be read lazily, after other statements have been executed in the same transaction. The query still returns the data as of its start: if a `SELECT` is followed by a `DELETE`, and the rows of the `SELECT` are read after that, the result includes the deleted rows.

A result is valid until changes are committed or rolled back, in the same transaction or in a later one. Reading more rows after that is a runtime error, because the data may no longer exist. A result of a read-only transaction can be read after the transaction, until the data changes. Results that are already computed when the query returns, such as the result of an `ORDER BY` or an aggregate query, are not affected.

---

## Appendix: PostgreSQL Compatibility Notes

tunadb follows PostgreSQL semantics with the following intentional differences:

| Topic | tunadb | PostgreSQL | Rationale |
|-------|--------|-----------|-----------|
| `\|\|` operand types | Both must be `TEXT`; explicit cast required | Auto-casts any type to text | Simplicity; may be relaxed later |
| NaN in comparisons | `NaN = NaN → TRUE`, NaN sorts greatest | Same | Intentional alignment with PostgreSQL (deviation from IEEE 754) |
| Float division by zero | Runtime error | Runtime error | Intentional alignment with PostgreSQL (deviation from IEEE 754) |
| Float overflow | Runtime error | Runtime error | Intentional alignment with PostgreSQL (deviation from IEEE 754) |
| Float underflow | `0` | Runtime error | The lost value is negligible; follows IEEE 754 |
| `SUM` of `BIGINT` | `BIGINT`, overflow is a runtime error | `NUMERIC` | There is no arbitrary precision type |
| `AVG` of integers | `DOUBLE` | `NUMERIC` | There is no arbitrary precision type |
| `GROUP BY` select alias | Not allowed | Allowed when it names no input column | Simplicity; may be relaxed later |
| `ORDER BY` aggregate in a query that is not an aggregate query | Error | Makes it an aggregate query | Simplicity; may be relaxed later |
