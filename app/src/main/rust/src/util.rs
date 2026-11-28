//! Small helpers that reproduce C library behaviour the puzzles rely on.

/// C's `atoi`: optional white space, optional sign, then digits. Anything
/// else ends the number; no digits at all gives 0.
pub fn atoi(s: &[u8]) -> i32 {
    let mut i = 0;
    while i < s.len() && matches!(s[i], b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r') {
        i += 1;
    }
    let mut negative = false;
    if i < s.len() && (s[i] == b'+' || s[i] == b'-') {
        negative = s[i] == b'-';
        i += 1;
    }
    // Accumulate as a negative number so that i32::MIN parses; on overflow
    // C leaves the result undefined, and we wrap.
    let mut n: i32 = 0;
    while i < s.len() && s[i].is_ascii_digit() {
        n = n.wrapping_mul(10).wrapping_sub((s[i] - b'0') as i32);
        i += 1;
    }
    if negative {
        n
    } else {
        n.wrapping_neg()
    }
}

/// The number of leading ASCII digits in `s`.
pub fn digits(s: &[u8]) -> usize {
    s.iter().take_while(|c| c.is_ascii_digit()).count()
}

/// Parses `%d` as `sscanf` would: optional white space and sign, then at
/// least one digit. Returns the value and the rest of the input.
pub fn scan_int(s: &[u8]) -> Option<(i32, &[u8])> {
    let mut i = 0;
    while i < s.len() && matches!(s[i], b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r') {
        i += 1;
    }
    let start = i;
    if i < s.len() && (s[i] == b'+' || s[i] == b'-') {
        i += 1;
    }
    let n = digits(&s[i..]);
    if n == 0 {
        return None;
    }
    Some((atoi(&s[start..i + n]), &s[i + n..]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn atoi_matches_c() {
        assert_eq!(atoi(b"42"), 42);
        assert_eq!(atoi(b"  -17x"), -17);
        assert_eq!(atoi(b"+8,9"), 8);
        assert_eq!(atoi(b""), 0);
        assert_eq!(atoi(b"x12"), 0);
        assert_eq!(atoi(b"-2147483648"), i32::MIN);
        assert_eq!(atoi(b"2147483647"), i32::MAX);
    }

    #[test]
    fn scan_int_needs_a_digit() {
        assert_eq!(scan_int(b"12,3"), Some((12, &b",3"[..])));
        assert_eq!(scan_int(b" -4"), Some((-4, &b""[..])));
        assert_eq!(scan_int(b"-"), None);
        assert_eq!(scan_int(b",1"), None);
    }
}
