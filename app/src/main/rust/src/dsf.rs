//! Disjoint set forests: a port of `dsf.c`.
//!
//! Elements `0..size` start each in a class of their own, and classes can
//! be merged. Three kinds exist, as in the C: plain; "flip", where every
//! element is also the same as or the opposite of its class's root, and
//! merges say which; and "min", which can report the least element of a
//! class.
//!
//! The choice of root and the path compression follow the C exactly, since
//! some puzzles' output depends on which element comes back as canonical.

use alloc::vec;
use alloc::vec::Vec;

const INDEX_MASK: u32 = u32::MAX >> 1;
const FLAG_CANONICAL: u32 = !INDEX_MASK;

#[derive(Clone, Debug)]
pub struct Dsf {
    /// For a root, its class's size with `FLAG_CANONICAL` set; for any
    /// other element, its parent.
    parent_or_size: Vec<u32>,
    /// Whether each non-root element is the opposite of its parent.
    flip: Option<Vec<u8>>,
    /// The least element of each root's class.
    min: Option<Vec<u32>>,
}

impl Dsf {
    fn new_internal(size: usize, flip: bool, min: bool) -> Dsf {
        assert!(0 < size && size <= INDEX_MASK as usize + 1, "Bad dsf size");
        let mut dsf = Dsf {
            parent_or_size: vec![0; size],
            flip: flip.then(|| vec![0; size]),
            min: min.then(|| vec![0; size]),
        };
        dsf.reinit();
        dsf
    }

    /// A plain forest of `size` separate elements.
    pub fn new(size: usize) -> Dsf {
        Dsf::new_internal(size, false, false)
    }

    /// A forest that also tracks whether elements are inverses of each
    /// other.
    pub fn new_flip(size: usize) -> Dsf {
        Dsf::new_internal(size, true, false)
    }

    /// A forest that also tracks the least element of each class.
    pub fn new_min(size: usize) -> Dsf {
        Dsf::new_internal(size, false, true)
    }

    /// The number of elements.
    pub fn len(&self) -> usize {
        self.parent_or_size.len()
    }

    pub fn is_empty(&self) -> bool {
        self.parent_or_size.is_empty()
    }

    /// Puts every element back in a class of its own.
    pub fn reinit(&mut self) {
        // Every element starts as the root of an equivalence class of
        // size 1.
        self.parent_or_size.fill(FLAG_CANONICAL | 1);
        // If we're tracking minima then every element is also its own min.
        if let Some(min) = &mut self.min {
            for (i, m) in min.iter_mut().enumerate() {
                *m = i as u32;
            }
        }
        // The flip entries of roots are never read, so they can stay.
    }

    /// Makes this forest a copy of `from`, which must be the same size
    /// and have at least the same extras.
    pub fn copy_from(&mut self, from: &Dsf) {
        assert!(self.len() == from.len(), "Mismatch in dsf_copy");
        self.parent_or_size.copy_from_slice(&from.parent_or_size);
        if let Some(flip) = &mut self.flip {
            flip.copy_from_slice(from.flip.as_ref().expect("Copying a non-flip dsf to a flip one"));
        }
        if let Some(min) = &mut self.min {
            min.copy_from_slice(from.min.as_ref().expect("Copying a non-min dsf to a min one"));
        }
    }

    fn is_root(&self, n: usize) -> bool {
        self.parent_or_size[n] & FLAG_CANONICAL != 0
    }

    fn find_root(&self, mut n: usize) -> usize {
        while !self.is_root(n) {
            n = self.parent_or_size[n] as usize;
        }
        n
    }

    fn path_compress(&mut self, mut n: usize, root: usize) {
        while !self.is_root(n) {
            let prev = n;
            n = self.parent_or_size[n] as usize;
            self.parent_or_size[prev] = root as u32;
        }
        debug_assert!(n == root);
    }

    /// The canonical element of `n`'s class.
    pub fn canonify(&mut self, n: usize) -> usize {
        assert!(n < self.len(), "Overrun in dsf_canonify");
        let root = self.find_root(n);
        self.path_compress(n, root);
        root
    }

    fn class_size(&self, root: usize) -> u32 {
        self.parent_or_size[root] & INDEX_MASK
    }

    /// Joins the two classes' roots, larger class on top (the second on a
    /// tie), and returns the new root.
    fn link(&mut self, r1: usize, r2: usize) -> usize {
        let (s1, s2) = (self.class_size(r1), self.class_size(r2));
        let root = if s1 > s2 {
            self.parent_or_size[r2] = r1 as u32;
            r1
        } else {
            self.parent_or_size[r1] = r2 as u32;
            r2
        };
        self.parent_or_size[root] = (s1 + s2) | FLAG_CANONICAL;
        if let Some(min) = &mut self.min {
            // Update the min of the merged class.
            min[root] = min[r1].min(min[r2]);
        }
        root
    }

    /// Merges the classes of `n1` and `n2`.
    pub fn merge(&mut self, n1: usize, n2: usize) {
        assert!(n1 < self.len() && n2 < self.len(), "Overrun in dsf_merge");
        assert!(self.flip.is_none(), "dsf_merge on a flip dsf");
        let r1 = self.find_root(n1);
        let r2 = self.find_root(n2);
        let root = if r1 == r2 { r1 } else { self.link(r1, r2) };
        // Path-compress both paths so they point at the new root.
        self.path_compress(n1, root);
        self.path_compress(n2, root);
    }

    /// Whether two elements are in the same class.
    pub fn equivalent(&mut self, n1: usize, n2: usize) -> bool {
        self.canonify(n1) == self.canonify(n2)
    }

    /// The number of elements in `n`'s class.
    pub fn size(&mut self, n: usize) -> usize {
        let root = self.canonify(n);
        self.class_size(root) as usize
    }

    fn flips(&self) -> &[u8] {
        self.flip.as_deref().expect("flip operation on a non-flip dsf")
    }

    fn find_root_flip(&self, mut n: usize) -> (usize, u8) {
        let flips = self.flips();
        let mut flip = 0;
        while !self.is_root(n) {
            flip ^= flips[n];
            n = self.parent_or_size[n] as usize;
        }
        (n, flip)
    }

    fn path_compress_flip(&mut self, mut n: usize, root: usize, mut flip: u8) {
        while !self.is_root(n) {
            let prev = n;
            let flip_prev = flip;
            n = self.parent_or_size[n] as usize;
            let flips = self.flip.as_mut().expect("flip operation on a non-flip dsf");
            flip ^= flips[prev];
            flips[prev] = flip_prev;
            self.parent_or_size[prev] = root as u32;
        }
        debug_assert!(n == root);
    }

    /// The canonical element of `n`'s class, and whether `n` is the
    /// opposite of it.
    pub fn canonify_flip(&mut self, n: usize) -> (usize, bool) {
        assert!(n < self.len(), "Overrun in dsf_canonify_flip");
        let (root, flip) = self.find_root_flip(n);
        self.path_compress_flip(n, root, flip);
        (root, flip != 0)
    }

    /// Merges the classes of `n1` and `n2`, recording that the two are
    /// opposites if `inverse` and the same if not.
    pub fn merge_flip(&mut self, n1: usize, n2: usize, inverse: bool) {
        assert!(n1 < self.len() && n2 < self.len(), "Overrun in dsf_merge_flip");
        let inverse = inverse as u8;
        let (r1, mut f1) = self.find_root_flip(n1);
        let (r2, mut f2) = self.find_root_flip(n2);
        let root = if r1 == r2 {
            assert!(f1 ^ f2 ^ inverse == 0, "Inconsistency in dsf_merge_flip");
            r1
        } else {
            let root = self.link(r1, r2);
            let flips = self.flip.as_mut().expect("flip operation on a non-flip dsf");
            if root == r1 {
                flips[r2] = f1 ^ f2 ^ inverse;
                f2 ^= flips[r2];
            } else {
                flips[r1] = f1 ^ f2 ^ inverse;
                f1 ^= flips[r1];
            }
            root
        };
        self.path_compress_flip(n1, root, f1);
        self.path_compress_flip(n2, root, f2);
    }

    /// The least element of `n`'s class.
    pub fn minimal(&mut self, n: usize) -> usize {
        assert!(self.min.is_some(), "dsf_minimal on a non-min dsf");
        let root = self.canonify(n);
        self.min.as_ref().expect("checked above")[root] as usize
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::random::RandomState;
    use core::ffi::c_int;

    // The original, for comparison.
    #[repr(C)]
    pub(crate) struct CDsf {
        _private: [u8; 0],
    }
    extern "C" {
        fn dsf_new(size: c_int) -> *mut CDsf;
        fn dsf_new_flip(size: c_int) -> *mut CDsf;
        fn dsf_new_min(size: c_int) -> *mut CDsf;
        fn dsf_free(dsf: *mut CDsf);
        fn dsf_reinit(dsf: *mut CDsf);
        fn dsf_copy(to: *mut CDsf, from: *mut CDsf);
        fn dsf_canonify(dsf: *mut CDsf, n: c_int) -> c_int;
        fn dsf_merge(dsf: *mut CDsf, n1: c_int, n2: c_int);
        fn dsf_equivalent(dsf: *mut CDsf, n1: c_int, n2: c_int) -> bool;
        fn dsf_size(dsf: *mut CDsf, n: c_int) -> c_int;
        fn dsf_canonify_flip(dsf: *mut CDsf, n: c_int, inverse: *mut bool) -> c_int;
        fn dsf_merge_flip(dsf: *mut CDsf, n1: c_int, n2: c_int, inverse: bool);
        fn dsf_minimal(dsf: *mut CDsf, n: c_int) -> c_int;
    }

    /// Every element's canonical element (and flip) in both forests.
    fn assert_agree(c: *mut CDsf, r: &mut Dsf, flip: bool, min: bool) {
        for i in 0..r.len() {
            unsafe {
                if flip {
                    let mut inverse = false;
                    let root = dsf_canonify_flip(c, i as c_int, &mut inverse);
                    assert_eq!(r.canonify_flip(i), (root as usize, inverse), "element {i}");
                } else {
                    assert_eq!(r.canonify(i), dsf_canonify(c, i as c_int) as usize, "element {i}");
                }
                assert_eq!(r.size(i), dsf_size(c, i as c_int) as usize);
                if min {
                    assert_eq!(r.minimal(i), dsf_minimal(c, i as c_int) as usize);
                }
            }
        }
    }

    #[test]
    fn matches_c_through_random_merges() {
        let mut rs = RandomState::new(b"dsf");
        for round in 0..60 {
            let size = 1 + rs.upto(if round < 30 { 12 } else { 300 }) as usize;
            let min = round % 3 == 1;
            let (c, mut r) = unsafe {
                if min {
                    (dsf_new_min(size as c_int), Dsf::new_min(size))
                } else {
                    (dsf_new(size as c_int), Dsf::new(size))
                }
            };
            for step in 0..size * 3 {
                let (a, b) = (rs.upto(size as u64) as usize, rs.upto(size as u64) as usize);
                match rs.upto(8) {
                    0 => unsafe {
                        assert_eq!(r.canonify(a), dsf_canonify(c, a as c_int) as usize);
                    },
                    1 => unsafe {
                        assert_eq!(r.equivalent(a, b), dsf_equivalent(c, a as c_int, b as c_int));
                    },
                    2 => unsafe {
                        assert_eq!(r.size(a), dsf_size(c, a as c_int) as usize);
                    },
                    _ => unsafe {
                        dsf_merge(c, a as c_int, b as c_int);
                        r.merge(a, b);
                    },
                }
                if step % 16 == 0 {
                    assert_agree(c, &mut r, false, min);
                }
            }
            assert_agree(c, &mut r, false, min);

            // Copies and reinitialisation.
            unsafe {
                let c2 = if min { dsf_new_min(size as c_int) } else { dsf_new(size as c_int) };
                let mut r2 = if min { Dsf::new_min(size) } else { Dsf::new(size) };
                dsf_copy(c2, c);
                r2.copy_from(&r);
                assert_agree(c2, &mut r2, false, min);
                dsf_reinit(c2);
                r2.reinit();
                assert_agree(c2, &mut r2, false, min);
                dsf_free(c2);
                dsf_free(c);
            }
        }
    }

    #[test]
    fn matches_c_through_random_flip_merges() {
        let mut rs = RandomState::new(b"flip");
        for round in 0..60 {
            let size = 1 + rs.upto(if round < 30 { 12 } else { 300 }) as usize;
            let c = unsafe { dsf_new_flip(size as c_int) };
            let mut r = Dsf::new_flip(size);
            // A hidden truth value for each element keeps the merges
            // consistent.
            let truth: Vec<bool> = (0..size).map(|_| rs.upto(2) == 1).collect();
            for step in 0..size * 3 {
                let (a, b) = (rs.upto(size as u64) as usize, rs.upto(size as u64) as usize);
                if rs.upto(4) == 0 {
                    let mut inverse = false;
                    let root = unsafe { dsf_canonify_flip(c, a as c_int, &mut inverse) };
                    assert_eq!(r.canonify_flip(a), (root as usize, inverse));
                } else {
                    unsafe { dsf_merge_flip(c, a as c_int, b as c_int, truth[a] != truth[b]) };
                    r.merge_flip(a, b, truth[a] != truth[b]);
                }
                if step % 16 == 0 {
                    assert_agree(c, &mut r, true, false);
                }
            }
            assert_agree(c, &mut r, true, false);
            // Within a class, the recorded flips reproduce the truth.
            for a in 0..size {
                let (root, flip) = r.canonify_flip(a);
                assert_eq!(flip, truth[a] != truth[root]);
            }
            unsafe { dsf_free(c) };
        }
    }

    #[test]
    fn classes_merge_and_report_sizes_and_minima() {
        let mut d = Dsf::new_min(10);
        assert_eq!(d.len(), 10);
        assert!(!d.is_empty());
        assert!((0..10).all(|i| d.canonify(i) == i && d.size(i) == 1 && d.minimal(i) == i));
        d.merge(3, 7);
        d.merge(7, 9);
        d.merge(0, 1);
        assert!(d.equivalent(3, 9) && d.equivalent(1, 0) && !d.equivalent(1, 3));
        assert_eq!((d.size(9), d.size(0), d.size(5)), (3, 2, 1));
        assert_eq!((d.minimal(9), d.minimal(1), d.minimal(5)), (3, 0, 5));
        // Equal sizes: the second element's root wins.
        assert_eq!(Dsf::new(2).tap(|d| d.merge(0, 1)).canonify(0), 1);
        // Otherwise the larger class's root does.
        assert_eq!(d.canonify(0), 1);
        d.merge(0, 3);
        assert_eq!(d.canonify(0), d.canonify(9));
        assert_eq!(d.canonify(0), 7, "the class of three kept its root");
        assert_eq!(d.size(1), 5);
        assert_eq!(d.minimal(7), 0);
        // Merging within a class changes nothing.
        d.merge(9, 1);
        assert_eq!(d.size(1), 5);
        d.reinit();
        assert!((0..10).all(|i| d.canonify(i) == i && d.size(i) == 1 && d.minimal(i) == i));
    }

    trait Tap: Sized {
        fn tap(mut self, f: impl FnOnce(&mut Self)) -> Self {
            f(&mut self);
            self
        }
    }
    impl Tap for Dsf {}

    #[test]
    fn flips_compose_along_chains() {
        let mut d = Dsf::new_flip(6);
        d.merge_flip(0, 1, true);
        d.merge_flip(1, 2, true);
        d.merge_flip(2, 3, false);
        d.merge_flip(4, 5, true);
        let rel = |d: &mut Dsf, a: usize, b: usize| {
            let ((ra, fa), (rb, fb)) = (d.canonify_flip(a), d.canonify_flip(b));
            (ra == rb).then_some(fa != fb)
        };
        assert_eq!(rel(&mut d, 0, 2), Some(false));
        assert_eq!(rel(&mut d, 0, 3), Some(false));
        assert_eq!(rel(&mut d, 1, 3), Some(true));
        assert_eq!(rel(&mut d, 0, 4), None);
        d.merge_flip(3, 5, true);
        assert_eq!(rel(&mut d, 0, 4), Some(false));
        assert_eq!(rel(&mut d, 0, 5), Some(true));
        // A merge that agrees with what is known is accepted.
        d.merge_flip(0, 5, true);
    }

    #[test]
    #[should_panic(expected = "Inconsistency in dsf_merge_flip")]
    fn a_contradictory_flip_merge_is_refused() {
        let mut d = Dsf::new_flip(3);
        d.merge_flip(0, 1, true);
        d.merge_flip(1, 2, true);
        d.merge_flip(0, 2, true);
    }
}
