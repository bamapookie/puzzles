//! The collection's own sort: a port of `sort.c`.
//!
//! It is a heapsort, written out here rather than replaced by the standard
//! library's because it is not stable: when the comparison calls two
//! elements equal, where they end up depends on the algorithm, and puzzles
//! built on it must get the same order as the C did.

use core::cmp::Ordering;

fn downheap<T>(array: &mut [T], nmemb: usize, cmp: &mut impl FnMut(&T, &T) -> Ordering, mut i: usize) {
    while 2 * i + 1 < nmemb {
        let (left, right) = (2 * i + 1, 2 * i + 2);
        // Identify the largest element out of i and its children.
        let mut j = i;
        if cmp(&array[j], &array[left]) == Ordering::Less {
            j = left;
        }
        if right < nmemb && cmp(&array[j], &array[right]) == Ordering::Less {
            j = right;
        }
        if j == i {
            return; // already where it should be
        }
        array.swap(j, i);
        i = j;
    }
}

/// Sorts `array` into the order given by `cmp`, exactly as `arraysort`
/// does.
pub fn arraysort<T>(array: &mut [T], mut cmp: impl FnMut(&T, &T) -> Ordering) {
    let nmemb = array.len();
    if nmemb < 2 {
        return; // trivial
    }
    for i in (0..=(nmemb - 2) / 2).rev() {
        downheap(array, nmemb, &mut cmp, i);
    }
    for i in (1..nmemb).rev() {
        array.swap(0, i);
        downheap(array, i, &mut cmp, 0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::RandomState;
    use alloc::vec::Vec;
    use core::ffi::{c_int, c_void};

    type CCmp = unsafe extern "C" fn(*const c_void, *const c_void, *mut c_void) -> c_int;
    extern "C" {
        fn arraysort_fn(array: *mut c_void, nmemb: usize, size: usize, cmp: CCmp, ctx: *mut c_void);
    }

    /// Compares pairs by their first halves only, so that the second
    /// halves show where equal elements ended up.
    unsafe extern "C" fn c_cmp(a: *const c_void, b: *const c_void, ctx: *mut c_void) -> c_int {
        unsafe {
            *(ctx as *mut usize) += 1;
            let (a, b) = (*(a as *const [i32; 2]), *(b as *const [i32; 2]));
            (a[0] > b[0]) as c_int - (a[0] < b[0]) as c_int
        }
    }

    #[test]
    fn matches_c_including_where_equal_elements_land() {
        let mut rs = RandomState::new(b"sort");
        for round in 0..300 {
            let len = rs.upto(if round < 100 { 8 } else { 200 }) as usize;
            let keys = 1 + rs.upto(1 + len as u64 / 2);
            let original: Vec<[i32; 2]> = (0..len).map(|i| [rs.upto(keys) as i32, i as i32]).collect();

            let mut by_c = original.clone();
            let mut c_calls = 0usize;
            unsafe {
                arraysort_fn(
                    by_c.as_mut_ptr() as *mut c_void,
                    len,
                    core::mem::size_of::<[i32; 2]>(),
                    c_cmp,
                    &mut c_calls as *mut usize as *mut c_void,
                );
            }

            let mut by_rust = original.clone();
            let mut rust_calls = 0usize;
            arraysort(&mut by_rust, |a, b| {
                rust_calls += 1;
                a[0].cmp(&b[0])
            });

            assert_eq!(by_rust, by_c, "{original:?}");
            assert_eq!(rust_calls, c_calls, "the same comparisons too");
            assert!(by_rust.windows(2).all(|w| w[0][0] <= w[1][0]));
        }
    }

    #[test]
    fn sorts_the_easy_cases() {
        let mut empty: [i32; 0] = [];
        arraysort(&mut empty, |a, b| a.cmp(b));
        let mut one = [7];
        arraysort(&mut one, |a, b| a.cmp(b));
        assert_eq!(one, [7]);
        let mut two = [2, 1];
        arraysort(&mut two, |a, b| a.cmp(b));
        assert_eq!(two, [1, 2]);
        let mut many = [5, 3, 9, 1, 4, 1, 8, 2, 7, 6, 0];
        arraysort(&mut many, |a, b| a.cmp(b));
        assert_eq!(many, [0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
        arraysort(&mut many, |a, b| b.cmp(a));
        assert_eq!(many, [9, 8, 7, 6, 5, 4, 3, 2, 1, 1, 0]);
    }
}
