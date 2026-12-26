//! Order-preserving key encoding.
//!
//! Encodes SQL values into bytes such that comparing the encoded keys with a plain byte-wise
//! comparison gives the SQL ordering: NULL placement is explicit, NaN sorts greater than every
//! other floating point value and equals itself (SQL_SEMANTICS.md section 8.6), text is ordered
//! by UTF-8 bytes (section 5.5), and FALSE < TRUE (section 5.6).
//!
//! Every part is self-delimiting, so the parts of a multi-column key can be concatenated and the
//! result still orders column by column. Two values are SQL-equal for grouping purposes (NULL
//! equals NULL, NaN equals NaN, 0.0 equals -0.0) exactly when their encodings are equal, so the
//! same encoding can key a hash table.

use std::cmp::Ordering;

// A single value to encode.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum KeyValue<'a> {
  Null,
  Bool(bool),
  Int(i32),
  BigInt(i64),
  Float(f32),
  Double(f64),
  Text(&'a str),
}

// Marker bytes that precede every value. They are never inverted, so NULL placement does not
// depend on the sort direction.
const TAG_NULL_FIRST: u8 = 0x00;
const TAG_VALUE: u8 = 0x01;
const TAG_NULL_LAST: u8 = 0x02;

// Text is terminated by [0x00, 0x00]; a 0x00 byte inside the text is escaped as [0x00, 0xFF].
// The terminator is smaller than any escaped or regular byte that could follow a shared prefix,
// so a string sorts before every string it is a prefix of.
const TEXT_ESCAPE: u8 = 0xFF;

// Appends the encoding of `value` to `buf`.
// `ascending` is the sort direction; `nulls_first` is where NULL sorts relative to every value.
pub fn encode_key_part(buf: &mut Vec<u8>, value: KeyValue, ascending: bool, nulls_first: bool) {
  if value == KeyValue::Null {
    buf.push(if nulls_first { TAG_NULL_FIRST } else { TAG_NULL_LAST });
    return;
  }

  buf.push(TAG_VALUE);
  let start = buf.len();

  match value {
    KeyValue::Null => unreachable!(),
    KeyValue::Bool(v) => buf.push(v as u8),
    KeyValue::Int(v) => buf.extend_from_slice(&((v as u32) ^ (1 << 31)).to_be_bytes()),
    KeyValue::BigInt(v) => buf.extend_from_slice(&((v as u64) ^ (1 << 63)).to_be_bytes()),
    KeyValue::Float(v) => buf.extend_from_slice(&float_bits(v).to_be_bytes()),
    KeyValue::Double(v) => buf.extend_from_slice(&double_bits(v).to_be_bytes()),
    KeyValue::Text(v) => {
      for &byte in v.as_bytes() {
        buf.push(byte);
        if byte == 0 {
          buf.push(TEXT_ESCAPE);
        }
      }
      buf.push(0);
      buf.push(0);
    },
  }

  if !ascending {
    // Every encoding above is prefix-free, so inverting the bytes exactly reverses the order.
    for byte in &mut buf[start..] {
      *byte = !*byte;
    }
  }
}

// Compares two values of the same type that are not NULL, in the SQL order that the encoding
// above preserves: numbers numerically, NaN greater than every other floating point value and
// equal to itself, 0.0 equal to -0.0, text by UTF-8 bytes, and FALSE < TRUE. The comparison
// operators and MIN/MAX use it, so every part of the engine orders values the same way.
// Floats compare as their encoded bits, which are the definition of their order.
pub fn cmp_key_values(a: KeyValue, b: KeyValue) -> Ordering {
  match (a, b) {
    (KeyValue::Bool(l), KeyValue::Bool(r)) => l.cmp(&r),
    (KeyValue::Int(l), KeyValue::Int(r)) => l.cmp(&r),
    (KeyValue::BigInt(l), KeyValue::BigInt(r)) => l.cmp(&r),
    // An f32 widens to an f64 without loss, and NaN stays NaN.
    (KeyValue::Float(l), KeyValue::Float(r)) => double_bits(l as f64).cmp(&double_bits(r as f64)),
    (KeyValue::Double(l), KeyValue::Double(r)) => double_bits(l).cmp(&double_bits(r)),
    (KeyValue::Text(l), KeyValue::Text(r)) => l.as_bytes().cmp(r.as_bytes()),
    (l, r) => unreachable!("Cannot compare {:?} and {:?}", l, r),
  }
}

// Maps an f32 to a u32 that orders like the float, with NaN greatest and 0.0 == -0.0.
fn float_bits(v: f32) -> u32 {
  if v.is_nan() {
    return u32::MAX;
  }
  let v = if v == 0.0 { 0.0 } else { v }; // normalise -0.0
  let bits = v.to_bits();
  if bits & (1 << 31) != 0 { !bits } else { bits ^ (1 << 31) }
}

// Maps an f64 to a u64 that orders like the float, with NaN greatest and 0.0 == -0.0.
fn double_bits(v: f64) -> u64 {
  if v.is_nan() {
    return u64::MAX;
  }
  let v = if v == 0.0 { 0.0 } else { v }; // normalise -0.0
  let bits = v.to_bits();
  if bits & (1 << 63) != 0 { !bits } else { bits ^ (1 << 63) }
}

#[cfg(test)]
mod tests {
  use super::*;

  fn enc(value: KeyValue, ascending: bool, nulls_first: bool) -> Vec<u8> {
    let mut buf = Vec::new();
    encode_key_part(&mut buf, value, ascending, nulls_first);
    buf
  }

  fn asc(value: KeyValue) -> Vec<u8> {
    enc(value, true, false)
  }

  fn desc(value: KeyValue) -> Vec<u8> {
    enc(value, false, true)
  }

  // Asserts that the values are strictly increasing when encoded ascending, and strictly
  // decreasing when encoded descending.
  fn assert_strictly_ordered(values: &[KeyValue]) {
    for pair in values.windows(2) {
      assert!(asc(pair[0]) < asc(pair[1]), "asc: {:?} should be < {:?}", pair[0], pair[1]);
      assert!(desc(pair[0]) > desc(pair[1]), "desc: {:?} should be > {:?}", pair[0], pair[1]);
    }
  }

  #[test]
  fn test_key_bool() {
    assert_strictly_ordered(&[KeyValue::Bool(false), KeyValue::Bool(true)]);
  }

  #[test]
  fn test_key_int() {
    assert_strictly_ordered(&[
      KeyValue::Int(i32::MIN),
      KeyValue::Int(-1000),
      KeyValue::Int(-1),
      KeyValue::Int(0),
      KeyValue::Int(1),
      KeyValue::Int(256),
      KeyValue::Int(i32::MAX),
    ]);
  }

  #[test]
  fn test_key_bigint() {
    assert_strictly_ordered(&[
      KeyValue::BigInt(i64::MIN),
      KeyValue::BigInt(-(1 << 40)),
      KeyValue::BigInt(-1),
      KeyValue::BigInt(0),
      KeyValue::BigInt(1),
      KeyValue::BigInt(1 << 40),
      KeyValue::BigInt(i64::MAX),
    ]);
  }

  #[test]
  fn test_key_float() {
    assert_strictly_ordered(&[
      KeyValue::Float(f32::NEG_INFINITY),
      KeyValue::Float(f32::MIN),
      KeyValue::Float(-1.5),
      KeyValue::Float(-f32::MIN_POSITIVE),
      KeyValue::Float(0.0),
      KeyValue::Float(f32::MIN_POSITIVE),
      KeyValue::Float(1.5),
      KeyValue::Float(f32::MAX),
      KeyValue::Float(f32::INFINITY),
      KeyValue::Float(f32::NAN),
    ]);
  }

  #[test]
  fn test_key_double() {
    assert_strictly_ordered(&[
      KeyValue::Double(f64::NEG_INFINITY),
      KeyValue::Double(f64::MIN),
      KeyValue::Double(-1.5),
      KeyValue::Double(-f64::MIN_POSITIVE),
      KeyValue::Double(0.0),
      KeyValue::Double(f64::MIN_POSITIVE),
      KeyValue::Double(1.5),
      KeyValue::Double(f64::MAX),
      KeyValue::Double(f64::INFINITY),
      KeyValue::Double(f64::NAN),
    ]);
  }

  #[test]
  fn test_key_nan_equals_nan() {
    // Different NaN bit patterns and signs are the same value.
    let negative_nan = f64::from_bits(f64::NAN.to_bits() | (1 << 63));
    assert_eq!(asc(KeyValue::Double(f64::NAN)), asc(KeyValue::Double(negative_nan)));
    assert_eq!(
      asc(KeyValue::Float(f32::NAN)),
      asc(KeyValue::Float(f32::from_bits(0xFFC0_0001)))
    );
  }

  #[test]
  fn test_key_negative_zero_equals_zero() {
    assert_eq!(asc(KeyValue::Double(-0.0)), asc(KeyValue::Double(0.0)));
    assert_eq!(asc(KeyValue::Float(-0.0)), asc(KeyValue::Float(0.0)));
    assert_eq!(desc(KeyValue::Double(-0.0)), desc(KeyValue::Double(0.0)));
  }

  #[test]
  fn test_key_text() {
    assert_strictly_ordered(&[
      KeyValue::Text(""),
      KeyValue::Text("\0"),
      KeyValue::Text("\0\0"),
      KeyValue::Text("\0a"),
      KeyValue::Text("a"),
      KeyValue::Text("a\0"),
      KeyValue::Text("a\0b"),
      KeyValue::Text("a\u{1}"),
      KeyValue::Text("aa"),
      KeyValue::Text("ab"),
      KeyValue::Text("b"),
      KeyValue::Text("é"),
      KeyValue::Text("日本"),
    ]);
  }

  #[test]
  fn test_key_text_is_utf8_byte_order() {
    // U+FF5E (3 bytes) sorts before U+1F600 (4 bytes) by code point and by UTF-8 bytes.
    assert!(asc(KeyValue::Text("\u{FF5E}")) < asc(KeyValue::Text("\u{1F600}")));
    // 'z' (0x7A) < 'é' (0xC3 0xA9) by bytes.
    assert!(asc(KeyValue::Text("z")) < asc(KeyValue::Text("é")));
  }

  #[test]
  fn test_key_null_placement() {
    let values = [
      KeyValue::Bool(false),
      KeyValue::Int(i32::MIN),
      KeyValue::BigInt(i64::MIN),
      KeyValue::Float(f32::NEG_INFINITY),
      KeyValue::Double(f64::NAN),
      KeyValue::Text(""),
    ];
    for value in values {
      for ascending in [true, false] {
        // NULLs first: before every value; NULLs last: after every value.
        assert!(enc(KeyValue::Null, ascending, true) < enc(value, ascending, true));
        assert!(enc(KeyValue::Null, ascending, false) > enc(value, ascending, false));
      }
    }
    assert_eq!(enc(KeyValue::Null, true, true), enc(KeyValue::Null, false, true));
    assert_eq!(enc(KeyValue::Null, true, false), enc(KeyValue::Null, false, false));
  }

  #[test]
  fn test_key_equal_values_have_equal_encodings() {
    assert_eq!(asc(KeyValue::Int(42)), asc(KeyValue::Int(42)));
    assert_eq!(asc(KeyValue::Text("abc")), asc(KeyValue::Text("abc")));
    assert_ne!(asc(KeyValue::Int(42)), asc(KeyValue::Int(43)));
    assert_ne!(asc(KeyValue::Int(1)), desc(KeyValue::Int(1)));
  }

  #[test]
  fn test_key_composite_orders_column_by_column() {
    let key = |a: KeyValue, b: KeyValue| {
      let mut buf = Vec::new();
      encode_key_part(&mut buf, a, true, false);
      encode_key_part(&mut buf, b, false, true);
      buf
    };
    // First column ascending, second descending with NULLs first.
    let ordered = [
      key(KeyValue::Text("a"), KeyValue::Null),
      key(KeyValue::Text("a"), KeyValue::Int(9)),
      key(KeyValue::Text("a"), KeyValue::Int(1)),
      key(KeyValue::Text("a\0"), KeyValue::Int(5)),
      key(KeyValue::Text("ab"), KeyValue::Int(5)),
      key(KeyValue::Text("b"), KeyValue::Int(5)),
    ];
    for pair in ordered.windows(2) {
      assert!(pair[0] < pair[1]);
    }
  }

  #[test]
  fn test_cmp_key_values_orders_every_type() {
    use std::cmp::Ordering::{Equal, Greater, Less};
    assert_eq!(cmp_key_values(KeyValue::Bool(false), KeyValue::Bool(true)), Less);
    assert_eq!(cmp_key_values(KeyValue::Int(i32::MIN), KeyValue::Int(i32::MAX)), Less);
    assert_eq!(cmp_key_values(KeyValue::BigInt(2), KeyValue::BigInt(-2)), Greater);
    assert_eq!(cmp_key_values(KeyValue::Text("a\0"), KeyValue::Text("a")), Greater);
    assert_eq!(cmp_key_values(KeyValue::Text("é"), KeyValue::Text("z")), Greater);
    for (l, r, expected) in [
      (1.0, 2.0, Less),
      (0.0, -0.0, Equal),
      (f64::NAN, f64::NAN, Equal),
      (f64::NAN, f64::INFINITY, Greater),
      (f64::NEG_INFINITY, f64::NAN, Less),
      (f64::NEG_INFINITY, f64::INFINITY, Less),
    ] {
      assert_eq!(cmp_key_values(KeyValue::Double(l), KeyValue::Double(r)), expected);
      assert_eq!(cmp_key_values(KeyValue::Float(l as f32), KeyValue::Float(r as f32)), expected);
    }
  }

  #[test]
  #[should_panic(expected = "Cannot compare")]
  fn test_cmp_key_values_rejects_other_types() {
    cmp_key_values(KeyValue::Int(1), KeyValue::BigInt(1));
  }
}
