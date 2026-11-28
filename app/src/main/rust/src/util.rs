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

/// Whether `perm`, a permutation of `0..perm.len()`, is odd.
///
/// A permutation with `c` cycles (counting fixed points) on `n` elements
/// is a product of `n - c` transpositions, which takes linear time to
/// count. The C counted inversions instead, which gives the same answer
/// but takes quadratic time, far too slow for very large boards.
pub fn permutation_is_odd(perm: &[i32]) -> bool {
    let n = perm.len();
    let mut seen = alloc::vec![false; n];
    let mut cycles = 0;
    for start in 0..n {
        if seen[start] {
            continue;
        }
        cycles += 1;
        let mut i = start;
        while !seen[i] {
            seen[i] = true;
            i = perm[i] as usize;
        }
    }
    (n - cycles) % 2 == 1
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

    /// Counts inversions, as the C does.
    fn odd_by_inversions(perm: &[i32]) -> bool {
        let mut odd = false;
        for i in 0..perm.len() {
            for j in i + 1..perm.len() {
                odd ^= perm[i] > perm[j];
            }
        }
        odd
    }

    #[test]
    fn parity_by_cycles_agrees_with_counting_inversions() {
        let mut rs = crate::random::RandomState::new(b"parity");
        for n in 0..40usize {
            for _ in 0..20 {
                let mut perm: Vec<i32> = (0..n as i32).collect();
                for i in (1..n).rev() {
                    perm.swap(i, rs.upto(i as u64 + 1) as usize);
                }
                assert_eq!(permutation_is_odd(&perm), odd_by_inversions(&perm), "{perm:?}");
            }
        }
    }

    #[test]
    fn scan_int_needs_a_digit() {
        assert_eq!(scan_int(b"12,3"), Some((12, &b",3"[..])));
        assert_eq!(scan_int(b" -4"), Some((-4, &b""[..])));
        assert_eq!(scan_int(b"-"), None);
        assert_eq!(scan_int(b",1"), None);
    }
}
