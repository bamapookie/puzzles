//! A sorted collection with access by position, standing in for the
//! counted 2-3-4 trees of `tree234.c`.
//!
//! The C puzzles use those trees as sorted sets that can also be indexed:
//! "the k-th smallest element", "how many elements are below this one".
//! Here the elements are simply kept in a sorted vector. Lookups are a
//! binary search, and an insertion or removal moves the elements after it,
//! which for the sizes the puzzles use is as fast as walking a tree.
//!
//! Only sorted use is supported (no `addpos234`), which is all the puzzles
//! ported so far need.

use alloc::vec::Vec;
use core::cmp::Ordering;

/// Which neighbour of a key to look for, as `REL234_*` in the C.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rel {
    /// The greatest element less than the key.
    Lt,
    /// The greatest element less than or equal to the key.
    Le,
    /// The least element greater than the key.
    Gt,
    /// The least element greater than or equal to the key.
    Ge,
}

/// A set of `T` kept in the order given by a comparison function.
pub struct Tree234<T> {
    items: Vec<T>,
    cmp: fn(&T, &T) -> Ordering,
}

impl<T> Tree234<T> {
    pub fn new(cmp: fn(&T, &T) -> Ordering) -> Self {
        Tree234 { items: Vec::new(), cmp }
    }

    /// The number of elements (`count234`).
    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    fn search(&self, e: &T) -> Result<usize, usize> {
        self.items.binary_search_by(|probe| (self.cmp)(probe, e))
    }

    /// Adds an element (`add234`). If an equal element is already
    /// present nothing changes and the new one is handed back.
    pub fn add(&mut self, e: T) -> Result<(), T> {
        match self.search(&e) {
            Ok(_) => Err(e),
            Err(at) => {
                self.items.insert(at, e);
                Ok(())
            }
        }
    }

    /// The element at a position in sorted order (`index234`).
    pub fn index(&self, index: usize) -> Option<&T> {
        self.items.get(index)
    }

    /// The element equal to `e` and its position (`findpos234`).
    pub fn find(&self, e: &T) -> Option<(usize, &T)> {
        self.search(e).ok().map(|at| (at, &self.items[at]))
    }

    /// The nearest element in the given relation to `e`, and its position
    /// (`findrelpos234`). `e` itself need not be present.
    pub fn find_rel(&self, e: &T, rel: Rel) -> Option<(usize, &T)> {
        let found = self.search(e);
        let at = match (rel, found) {
            (Rel::Le, Ok(at)) | (Rel::Ge, Ok(at)) => Some(at),
            (Rel::Lt, Ok(at)) | (Rel::Lt, Err(at)) | (Rel::Le, Err(at)) => at.checked_sub(1),
            (Rel::Gt, Ok(at)) => Some(at + 1),
            (Rel::Gt, Err(at)) | (Rel::Ge, Err(at)) => Some(at),
        }?;
        self.items.get(at).map(|item| (at, item))
    }

    /// Removes and returns the element equal to `e` (`del234`).
    pub fn del(&mut self, e: &T) -> Option<T> {
        self.search(e).ok().map(|at| self.items.remove(at))
    }

    /// Removes and returns the element at a position (`delpos234`).
    pub fn del_pos(&mut self, index: usize) -> Option<T> {
        (index < self.items.len()).then(|| self.items.remove(index))
    }

    /// The elements in order.
    pub fn iter(&self) -> core::slice::Iter<'_, T> {
        self.items.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::random::RandomState;
    use core::ffi::{c_int, c_void};

    // The original, for comparison.
    #[repr(C)]
    struct CTree {
        _private: [u8; 0],
    }
    type CCmp = unsafe extern "C" fn(*mut c_void, *mut c_void) -> c_int;
    extern "C" {
        fn newtree234(cmp: CCmp) -> *mut CTree;
        fn freetree234(t: *mut CTree);
        fn add234(t: *mut CTree, e: *mut c_void) -> *mut c_void;
        fn index234(t: *mut CTree, index: c_int) -> *mut c_void;
        fn findrelpos234(
            t: *mut CTree,
            e: *mut c_void,
            cmp: Option<CCmp>,
            relation: c_int,
            index: *mut c_int,
        ) -> *mut c_void;
        fn del234(t: *mut CTree, e: *mut c_void) -> *mut c_void;
        fn delpos234(t: *mut CTree, index: c_int) -> *mut c_void;
        fn count234(t: *mut CTree) -> c_int;
    }

    unsafe extern "C" fn c_cmp(a: *mut c_void, b: *mut c_void) -> c_int {
        unsafe {
            // Ordered by tens then units in reverse, so that the order is not
            // simply numeric.
            match rust_cmp(&*(a as *const i32), &*(b as *const i32)) {
                Ordering::Less => -1,
                Ordering::Equal => 0,
                Ordering::Greater => 1,
            }
        }
    }

    fn rust_cmp(a: &i32, b: &i32) -> Ordering {
        (a / 10, -(a % 10)).cmp(&(b / 10, -(b % 10)))
    }

    #[test]
    fn behaves_like_the_c_tree() {
        const RANGE: i32 = 200;
        // Stable addresses for the C tree to point at.
        let mut values: Vec<i32> = (0..RANGE).collect();
        let base = values.as_mut_ptr();
        let ptr = |v: i32| unsafe { base.add(v as usize) as *mut c_void };
        let val = |p: *mut c_void| (!p.is_null()).then(|| unsafe { *(p as *const i32) });

        let mut rs = RandomState::new(b"tree234");
        for _ in 0..20 {
            let c = unsafe { newtree234(c_cmp) };
            let mut r = Tree234::new(rust_cmp);
            for _ in 0..3000 {
                let v = rs.upto(RANGE as _) as i32;
                match rs.upto(7) {
                    0..=2 => {
                        let added_c = unsafe { add234(c, ptr(v)) } == ptr(v);
                        // The C hands back the element that is in the
                        // tree: a different pointer if it was already
                        // there, though here equal elements share one.
                        let had = r.find(&v).is_some();
                        let added_r = r.add(v).is_ok();
                        assert_eq!(added_r, !had);
                        assert!(added_c);
                    }
                    3 => assert_eq!(val(unsafe { del234(c, ptr(v)) }), r.del(&v)),
                    4 => {
                        let at = rs.upto(r.len() as u64 + 2) as usize;
                        assert_eq!(val(unsafe { index234(c, at as c_int) }), r.index(at).copied());
                        assert_eq!(val(unsafe { delpos234(c, at as c_int) }), r.del_pos(at));
                    }
                    _ => {
                        for (code, rel) in [(1, Rel::Lt), (2, Rel::Le), (3, Rel::Gt), (4, Rel::Ge)] {
                            let mut index = -1;
                            let found = val(unsafe { findrelpos234(c, ptr(v), None, code, &mut index) });
                            let expected = r.find_rel(&v, rel).map(|(at, &item)| (at as c_int, item));
                            assert_eq!(found.map(|item| (index, item)), expected, "{rel:?} {v}");
                        }
                        let mut index = -1;
                        let found = val(unsafe { findrelpos234(c, ptr(v), None, 0, &mut index) });
                        assert_eq!(
                            found.map(|item| (index, item)),
                            r.find(&v).map(|(at, &item)| (at as c_int, item))
                        );
                    }
                }
                assert_eq!(unsafe { count234(c) } as usize, r.len());
            }
            let in_order: Vec<i32> =
                (0..r.len()).map(|i| val(unsafe { index234(c, i as c_int) }).unwrap()).collect();
            assert_eq!(in_order, r.iter().copied().collect::<Vec<_>>());
            unsafe { freetree234(c) };
        }
    }

    #[test]
    fn relations_at_the_ends() {
        let mut t = Tree234::new(i32::cmp);
        for v in [10, 20, 30] {
            assert!(t.add(v).is_ok());
        }
        assert_eq!(t.add(20), Err(20));
        assert_eq!(t.find_rel(&10, Rel::Lt), None);
        assert_eq!(t.find_rel(&10, Rel::Le), Some((0, &10)));
        assert_eq!(t.find_rel(&5, Rel::Le), None);
        assert_eq!(t.find_rel(&30, Rel::Gt), None);
        assert_eq!(t.find_rel(&30, Rel::Ge), Some((2, &30)));
        assert_eq!(t.find_rel(&25, Rel::Gt), Some((2, &30)));
        assert_eq!(t.find_rel(&25, Rel::Lt), Some((1, &20)));
        assert_eq!(t.del_pos(3), None);
        assert_eq!(t.del(&15), None);
        assert!(!t.is_empty());
    }
}
