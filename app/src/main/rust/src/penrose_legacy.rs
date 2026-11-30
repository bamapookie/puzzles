//! The Penrose tilings as Loopy first made them (`penrose-legacy.c`):
//! one huge fixed patch, made by cutting triangles into smaller
//! triangles, of which a grid was a window somewhere. Kept so that the
//! old descriptions still give the grids they gave.
//!
//! Every point is a whole-number sum of four unit vectors 36 degrees
//! apart, so that turning by 36 degrees and scaling by the golden ratio
//! are exact.

use crate::sys;

pub use crate::penrose::{PENROSE_P2, PENROSE_P3};

const PHI: f64 = 1.6180339887;

/// A point: `a`, `b`, `c` and `d` times the unit vectors at -54, -18,
/// 18 and 54 degrees.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
#[repr(C)]
pub struct Vector {
    pub a: i32,
    pub b: i32,
    pub c: i32,
    pub d: i32,
}

const COS54: f64 = 0.5877852;
const SIN54: f64 = 0.8090169;
const COS18: f64 = 0.9510565;
const SIN18: f64 = 0.3090169;

impl Vector {
    pub fn x(&self) -> f64 {
        self.a.wrapping_add(self.d) as f64 * COS54 + self.b.wrapping_add(self.c) as f64 * COS18
    }

    pub fn y(&self) -> f64 {
        self.a.wrapping_sub(self.d) as f64 * SIN54 + self.b.wrapping_sub(self.c) as f64 * SIN18
    }

    fn trans(self, by: Vector) -> Vector {
        Vector {
            a: self.a.wrapping_add(by.a),
            b: self.b.wrapping_add(by.b),
            c: self.c.wrapping_add(by.c),
            d: self.d.wrapping_add(by.d),
        }
    }

    fn rotate_36(self) -> Vector {
        Vector {
            a: self.d.wrapping_neg(),
            b: self.d.wrapping_add(self.a),
            c: self.b.wrapping_sub(self.d),
            d: self.d.wrapping_add(self.c),
        }
    }

    /// Turned by a multiple of 36 degrees.
    fn rotate(self, mut ang: i32) -> Vector {
        assert!(ang % 36 == 0);
        while ang < 0 {
            ang += 360;
        }
        ang = 360 - ang;
        let mut v = self;
        for _ in 0..ang / 36 {
            v = v.rotate_36();
        }
        v
    }

    /// Longer by the golden ratio.
    fn growphi(self) -> Vector {
        Vector {
            a: self.a.wrapping_add(self.b).wrapping_sub(self.d),
            b: self.c.wrapping_add(self.d),
            c: self.a.wrapping_add(self.b),
            d: self.c.wrapping_add(self.d).wrapping_sub(self.a),
        }
    }

    /// Shorter by the golden ratio.
    fn shrinkphi(self) -> Vector {
        Vector {
            a: self.b.wrapping_sub(self.d),
            b: self.c.wrapping_add(self.d).wrapping_sub(self.b),
            c: self.a.wrapping_add(self.b).wrapping_sub(self.c),
            d: self.c.wrapping_sub(self.a),
        }
    }
}

/// `edge`, made longer or shorter or left alone, turned, and moved to
/// start from `from`.
fn xform(edge: Vector, shrink: i32, from: Vector, ang: i32) -> Vector {
    let v = match shrink {
        s if s < 0 => edge.shrinkphi(),
        s if s > 0 => edge.growphi(),
        _ => edge,
    };
    v.rotate(ang).trans(from)
}

struct Tiler<'a> {
    max_depth: i32,
    /// Told of each tile of the last generation, by its four corners.
    new_tile: &'a mut dyn FnMut(&[Vector; 4]),
}

impl Tiler<'_> {
    fn tile(&mut self, depth: i32, vs: [Vector; 4]) {
        // (The C tells its caller of every generation, and the caller
        // takes the last.)
        if depth >= self.max_depth {
            (self.new_tile)(&vs);
        }
    }

    // The triangles: each is half a tile, and the one with `flip`
    // positive speaks for the pair.

    fn p2_large(&mut self, depth: i32, flip: i32, orig: Vector, edge: Vector) {
        if flip > 0 {
            self.tile(
                depth,
                [orig, xform(edge, 0, orig, -36), xform(edge, 0, orig, 0), xform(edge, 0, orig, 36)],
            );
        }
        if depth >= self.max_depth {
            return;
        }
        let vv_orig = orig.trans(edge.rotate(-36 * flip));
        let vv_edge = edge.rotate(108 * flip);
        self.p2_small(depth + 1, flip, orig, edge.shrinkphi());
        self.p2_large(depth + 1, flip, vv_orig, vv_edge.shrinkphi());
        self.p2_large(depth + 1, -flip, vv_orig, vv_edge.shrinkphi());
    }

    fn p2_small(&mut self, depth: i32, flip: i32, orig: Vector, edge: Vector) {
        if flip > 0 {
            self.tile(
                depth,
                [orig, xform(edge, 0, orig, -72), xform(edge, -1, orig, -36), xform(edge, 0, orig, 0)],
            );
        }
        if depth >= self.max_depth {
            return;
        }
        let vv_orig = orig.trans(edge);
        self.p2_large(depth + 1, -flip, orig, edge.rotate(-36 * flip).shrinkphi());
        self.p2_small(depth + 1, flip, vv_orig, edge.rotate(-144 * flip).shrinkphi());
    }

    fn p3_large(&mut self, depth: i32, flip: i32, orig: Vector, edge: Vector) {
        if flip > 0 {
            self.tile(
                depth,
                [orig, xform(edge, 0, orig, -36), xform(edge, 1, orig, 0), xform(edge, 0, orig, 36)],
            );
        }
        if depth >= self.max_depth {
            return;
        }
        let vv_orig = orig.trans(edge);
        self.p3_large(depth + 1, -flip, vv_orig, edge.rotate(180).shrinkphi());
        self.p3_small(depth + 1, flip, vv_orig, edge.rotate(-108 * flip).shrinkphi());
        let vv_orig = orig.trans(edge.growphi());
        self.p3_large(depth + 1, flip, vv_orig, edge.rotate(-144 * flip).shrinkphi());
    }

    fn p3_small(&mut self, depth: i32, flip: i32, orig: Vector, edge: Vector) {
        if flip > 0 {
            let v3 = xform(edge, 0, orig, 0);
            self.tile(depth, [orig, xform(edge, 0, orig, -36), xform(edge, 0, v3, -36), v3]);
        }
        if depth >= self.max_depth {
            return;
        }
        let vv_orig = orig.trans(edge);
        self.p3_large(depth + 1, -flip, vv_orig, edge.rotate(180).shrinkphi());
        self.p3_small(depth + 1, flip, vv_orig, edge.rotate(-108 * flip).shrinkphi());
    }
}

/// Makes the patch: a first triangle with sides of `start_size`, turned
/// by `angle` degrees, cut up `max_depth` times. `new_tile` hears of
/// each tile at the end.
pub fn generate(
    which: i32,
    start_size: i32,
    max_depth: i32,
    angle: i32,
    new_tile: &mut dyn FnMut(&[Vector; 4]),
) {
    let mut vo = Vector { a: 0, b: start_size.wrapping_neg(), c: start_size.wrapping_neg(), d: 0 };
    vo = vo.shrinkphi().shrinkphi();
    let mut vb = Vector { a: 0, b: start_size, c: 0, d: 0 };
    vo = vo.rotate(angle);
    vb = vb.rotate(angle);

    let mut tiler = Tiler { max_depth, new_tile };
    if which == PENROSE_P2 {
        tiler.p2_large(0, 1, vo, vb);
    } else {
        tiler.p3_small(0, 1, vo, vb);
    }
}

/// The radius of the circle that fits in the first triangle, as a part
/// of its side.
const INCIRCLE_RADIUS: f64 = 0.22426;

/// How large a patch a grid of `w` by `h` tiles needs: the radius it
/// must cover, and the size of the first triangle and the number of
/// times to cut it up that give tiles of `tilesize`.
pub fn calculate_size(which: i32, tilesize: i32, w: i32, h: i32) -> (f64, i32, i32) {
    // Kites and rhombs are scaled differently, for looks.
    let tilesize = if which == PENROSE_P2 { tilesize * 3 / 2 } else { tilesize * 5 / 4 };
    let squares = w.wrapping_mul(w).wrapping_add(h.wrapping_mul(h));
    let rradius = tilesize as f64 * 3.11 * unsafe { sys::sqrt(squares as f64) };
    let mut size = tilesize as f64;
    let mut n = 0;
    while size * INCIRCLE_RADIUS < rradius {
        n += 1;
        size *= PHI;
    }
    (rradius, size as i32, n)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;
    use core::ffi::{c_int, c_void};

    #[repr(C)]
    struct CState {
        start_size: c_int,
        max_depth: c_int,
        new_tile: extern "C" fn(*mut CState, *mut Vector, c_int, c_int) -> c_int,
        ctx: *mut c_void,
    }

    extern "C" {
        fn penrose_legacy_vx(vs: *mut Vector, i: c_int) -> f64;
        fn penrose_legacy_vy(vs: *mut Vector, i: c_int) -> f64;
        fn penrose_legacy(state: *mut CState, which: c_int, angle: c_int) -> c_int;
        fn penrose_legacy_calculate_size(
            which: c_int,
            tilesize: c_int,
            w: c_int,
            h: c_int,
            required_radius: *mut f64,
            start_size: *mut c_int,
            depth: *mut c_int,
        );
    }

    /// A tile's corners, and where the C puts them.
    type Tile = ([Vector; 4], [(u64, u64); 4]);

    extern "C" fn collect(state: *mut CState, vs: *mut Vector, n: c_int, depth: c_int) -> c_int {
        unsafe {
            if depth < (*state).max_depth {
                return 0;
            }
            assert_eq!(n, 4);
            let out = &mut *((*state).ctx as *mut Vec<Tile>);
            let corners: [Vector; 4] = core::array::from_fn(|i| *vs.add(i));
            let places = core::array::from_fn(|i| {
                (penrose_legacy_vx(vs, i as c_int).to_bits(), penrose_legacy_vy(vs, i as c_int).to_bits())
            });
            out.push((corners, places));
            0
        }
    }

    #[test]
    fn tiles_match_c() {
        for which in [PENROSE_P2, PENROSE_P3] {
            for (start_size, max_depth) in [(100, 0), (150, 1), (377, 3), (2584, 7), (17711, 10)] {
                for angle in [0, 36, 108, 180, 324] {
                    let mut c: Vec<Tile> = Vec::new();
                    let mut state = CState {
                        start_size,
                        max_depth,
                        new_tile: collect,
                        ctx: &mut c as *mut Vec<Tile> as *mut c_void,
                    };
                    unsafe { penrose_legacy(&mut state, which, angle) };
                    let mut rust: Vec<Tile> = Vec::new();
                    generate(which, start_size, max_depth, angle, &mut |vs| {
                        rust.push((*vs, vs.map(|v| (v.x().to_bits(), v.y().to_bits()))))
                    });
                    assert!(!c.is_empty());
                    assert!(rust == c, "which {which} size {start_size} depth {max_depth} angle {angle}");
                }
            }
        }
    }

    #[test]
    fn sizes_match_c() {
        for which in [PENROSE_P2, PENROSE_P3] {
            for tilesize in [1, 20, 100] {
                for (w, h) in [(1, 1), (3, 3), (5, 8), (10, 10), (40, 25), (300, 200), (50000, 50000)] {
                    let (mut r, mut s, mut d) = (0.0, 0, 0);
                    unsafe { penrose_legacy_calculate_size(which, tilesize, w, h, &mut r, &mut s, &mut d) };
                    let rust = calculate_size(which, tilesize, w, h);
                    assert_eq!(
                        (rust.0.to_bits(), rust.1, rust.2),
                        (r.to_bits(), s, d),
                        "{which} {tilesize} {w}x{h}"
                    );
                }
            }
        }
    }
}
