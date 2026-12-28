//! Unit tests for `CI64` signed 64-bit C integer literal formatting.

use super::CI64;

#[test]
fn ci64_formats_boundaries_with_signed_64bit_types() {
    assert_eq!(CI64(i64::MIN).to_string(), "INT64_MIN");
    assert_eq!(CI64(i64::MIN + 1).to_string(), "(-9223372036854775807LL)");
    assert_eq!(CI64(-1).to_string(), "(-1LL)");
    assert_eq!(CI64(0).to_string(), "0LL");
    assert_eq!(CI64(1).to_string(), "1LL");
    assert_eq!(CI64(i64::MAX).to_string(), "9223372036854775807LL");
}
