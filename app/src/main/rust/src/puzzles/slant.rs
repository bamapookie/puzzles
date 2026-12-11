//! Slant: put a diagonal line in every square so that each numbered
//! point has that many lines meeting at it, and no lines form a loop.
//!
//! Ported from `slant.c` in Simon Tatham's Portable Puzzle Collection.

use crate::dsf::Dsf;
use crate::ffi;
use crate::findloop::FindLoop;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;

const COL_BACKGROUND: i32 = 0;
const COL_GRID: i32 = 1;
const COL_INK: i32 = 2;
const COL_SLANT1: i32 = 3;
const COL_SLANT2: i32 = 4;
const COL_ERROR: i32 = 5;
const COL_CURSOR: i32 = 6;
const COL_FILLEDSQUARE: i32 = 7;
const COL_GROUNDED: i32 = 8;
const NCOLOURS: usize = 9;

const PREF_MOUSE_BUTTON_ORDER: usize = 0;
const PREF_FADE_GROUNDED: usize = 1;

const DIFF_EASY: i32 = 0;
const DIFF_HARD: i32 = 1;
const DIFF_NAMES: [&str; 2] = ["Easy", "Hard"];
const DIFF_CHARS: [u8; 2] = *b"eh";

/// A line from top left to bottom right.
const BACK: i8 = -1;
/// A line from bottom left to top right.
const FORW: i8 = 1;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
    diff: i32,
}

// What is wrong, or notable, at a place in the grid.
/// A point with too many lines, or too few possible.
const ERR_VERTEX: u8 = 1;
/// A square whose line is part of a loop.
const ERR_SQUARE: u8 = 2;
/// A square whose line is connected to the edge of the grid: not an
/// error, but kept with them.
const BORDER_EDGE: u8 = 4;

#[derive(Clone)]
pub struct State {
    p: Params,
    /// A number for each point of the grid, or -1. These never change,
    /// so every state of a game shares them.
    clues: Rc<Vec<i8>>,
    /// `BACK`, `FORW` or 0 for each square.
    soln: Vec<i8>,
    /// `ERR_VERTEX` is indexed by point. So is `ERR_SQUARE`, by the
    /// square's top left point; but `BORDER_EDGE` is indexed by square.
    /// (The C has it so, and since they are different bits it works.)
    errors: Vec<u8>,
    completed: bool,
    /// Solved for the player, who then gets no flash.
    used_solve: bool,
}

const PRESETS: [Params; 6] = [
    Params { w: 5, h: 5, diff: DIFF_EASY },
    Params { w: 5, h: 5, diff: DIFF_HARD },
    Params { w: 8, h: 8, diff: DIFF_EASY },
    Params { w: 8, h: 8, diff: DIFF_HARD },
    Params { w: 12, h: 10, diff: DIFF_EASY },
    Params { w: 12, h: 10, diff: DIFF_HARD },
];

// ---- The solver ----
//
// The C makes pass after pass over the whole grid until a pass finds
// nothing, which on a large grid is a hundred passes or more for each of
// the thousands of times the generator runs it. This does exactly what
// those passes do, in the same order, but visits only the places where
// something has changed since they were last looked at: looking at any
// other place would find what it found before, which was nothing.

/// A set of places still to look at.
struct Dirty(Vec<u64>);

impl Dirty {
    fn new(n: usize) -> Dirty {
        Dirty(vec![0; n.div_ceil(64)])
    }
    fn clear(&mut self) {
        self.0.fill(0);
    }
    fn set(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }
    /// Takes out, and returns, the first member not below `from`.
    fn take_from(&mut self, from: usize) -> Option<usize> {
        let mut word = from / 64;
        let mut mask = !0u64 << (from % 64);
        while word < self.0.len() {
            let bits = self.0[word] & mask;
            if bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                self.0[word] &= !(1 << bit);
                return Some(word * 64 + bit);
            }
            word += 1;
            mask = !0;
        }
        None
    }
}

/// What the solver knows besides the lines themselves.
struct Scratch {
    w: usize,
    h: usize,
    hard: bool,
    /// Squares still empty.
    unfilled: usize,
    /// Which points are joined by lines.
    connected: Dsf,
    /// The points of each such set, in a ring.
    next_point: Vec<u32>,
    /// For each connected set of points (at its canonical one), how many
    /// more lines could leave it, counting four for a point with no clue.
    exits: Vec<i32>,
    /// Whether the set includes a point on the edge of the grid.
    border: Vec<bool>,
    /// Squares known to slant the same way as each other.
    equiv: Dsf,
    /// The squares of each such set, in a ring.
    next_square: Vec<u32>,
    /// That way, for each such set, once known.
    slashval: Vec<i8>,
    /// For each square, which v shapes it might still make with the one
    /// to its right (bit 0 for `\/`, bit 1 for `/\`) and with the one
    /// below (bit 2 for `\` above `/`, bit 3 for `/` above `\`).
    vbitmap: Vec<u8>,
    /// The clue points to look at again.
    dirty_points: Dirty,
    /// The squares to look at again for a line that is ruled out.
    dirty_squares: Dirty,
    /// The squares to look at again for v shapes.
    dirty_shapes: Dirty,
    /// Why each square was filled in, at Easy level (see `Taker`).
    reason: Vec<u32>,
}

impl Scratch {
    fn new(w: usize, h: usize) -> Scratch {
        let (pw, ph) = (w + 1, h + 1);
        Scratch {
            w,
            h,
            hard: false,
            unfilled: 0,
            connected: Dsf::new(pw * ph),
            next_point: vec![0; pw * ph],
            exits: vec![0; pw * ph],
            border: vec![false; pw * ph],
            equiv: Dsf::new(w * h),
            next_square: vec![0; w * h],
            slashval: vec![0; w * h],
            vbitmap: vec![0; w * h],
            dirty_points: Dirty::new(pw * ph),
            dirty_squares: Dirty::new(w * h),
            dirty_shapes: Dirty::new(w * h),
            reason: vec![0; w * h],
        }
    }

    /// Has the squares round a point looked at again.
    fn dirty_squares_at(&mut self, p: usize) {
        let (w, h, pw) = (self.w, self.h, self.w + 1);
        let (x, y) = (p % pw, p / pw);
        if x > 0 && y > 0 {
            self.dirty_squares.set((y - 1) * w + x - 1);
        }
        if x < w && y > 0 {
            self.dirty_squares.set((y - 1) * w + x);
        }
        if x > 0 && y < h {
            self.dirty_squares.set(y * w + x - 1);
        }
        if x < w && y < h {
            self.dirty_squares.set(y * w + x);
        }
    }

    /// Has the squares round every point of a connected set looked at
    /// again.
    fn dirty_component(&mut self, start: usize) {
        let mut p = start;
        loop {
            self.dirty_squares_at(p);
            p = self.next_point[p] as usize;
            if p == start {
                break;
            }
        }
    }

    /// Whether a set of points could not take another set like it: it
    /// does not reach the edge, and has at most one way left to grow.
    fn dead_end(&self, root: usize) -> bool {
        !self.border[root] && self.exits[root] <= 1
    }

    /// Joins two points, which are not yet connected, keeping the count
    /// of exits and the border flag of the set they are now both in.
    fn merge_vertices(&mut self, i: usize, j: usize) {
        let a = self.connected.canonify(i);
        let b = self.connected.canonify(j);
        let exits = self.exits[a] + self.exits[b] - 2;
        let border = self.border[a] || self.border[b];

        // A square with a corner in each set can no longer join them;
        // every such square touches the smaller set. And if the whole is
        // a dead end where a part was not, any square touching that part
        // may now be affected.
        let dead_end = self.hard && !border && exits <= 1;
        let a_smaller = self.connected.size(a) <= self.connected.size(b);
        if a_smaller || (dead_end && !self.dead_end(a)) {
            self.dirty_component(a);
        }
        if !a_smaller || (dead_end && !self.dead_end(b)) {
            self.dirty_component(b);
        }

        self.connected.merge(a, b);
        self.next_point.swap(a, b);
        let r = self.connected.canonify(a);
        self.exits[r] = exits;
        self.border[r] = border;
    }

    /// Notes that a line that could have reached point `i` now cannot.
    fn decr_exits(&mut self, clues: &[i8], i: usize) {
        if clues[i] < 0 {
            let r = self.connected.canonify(i);
            self.exits[r] -= 1;
            if self.hard && !self.border[r] && self.exits[r] == 1 {
                self.dirty_component(r);
            }
        }
    }

    /// Puts line `v` in a square. Returns false if the square holds the
    /// other line already or if this one would close a loop.
    fn fill_square(&mut self, clues: &[i8], sq: usize, v: i8, soln: &mut [i8], reason: u32) -> bool {
        let (w, pw) = (self.w, self.w + 1);
        let (x, y) = (sq % w, sq / w);
        if soln[sq] == v {
            return true;
        }
        if soln[sq] != 0 {
            return false;
        }

        // The two points the line joins, and the two it parts.
        let (ci1, ci2, di1, di2) = if v < 0 {
            (y * pw + x, (y + 1) * pw + x + 1, y * pw + x + 1, (y + 1) * pw + x)
        } else {
            (y * pw + x + 1, (y + 1) * pw + x, y * pw + x, (y + 1) * pw + x + 1)
        };
        if self.connected.equivalent(ci1, ci2) {
            return false;
        }

        soln[sq] = v;
        self.reason[sq] = reason;
        self.unfilled -= 1;
        for p in [ci1, ci2, di1, di2] {
            self.dirty_points.set(p);
        }
        self.dirty_shapes.set(sq);

        let c = self.equiv.canonify(sq);
        if self.slashval[c] != v {
            self.slashval[c] = v;
            if self.hard {
                self.dirty_class(c);
            }
        }
        self.merge_vertices(ci1, ci2);
        self.decr_exits(clues, di1);
        self.decr_exits(clues, di2);
        true
    }

    /// Has every square of a set that slants one way looked at again.
    fn dirty_class(&mut self, start: usize) {
        let mut m = start;
        loop {
            self.dirty_squares.set(m);
            m = self.next_square[m] as usize;
            if m == start {
                break;
            }
        }
    }

    /// Records that two squares slant the same way, and with `slash`
    /// which way that is, if known (0 if not; `None` leaves whatever the
    /// set's canonical square happens to have, as the C does when the
    /// news comes from v shapes). Returns whether that was news.
    fn join_equiv(&mut self, a: usize, b: usize, slash: Option<i8>) -> bool {
        let (w, h, pw) = (self.w, self.h, self.w + 1);
        let ra = self.equiv.canonify(a);
        let rb = self.equiv.canonify(b);
        if ra == rb {
            if let Some(slash) = slash {
                self.slashval[ra] = slash;
            }
            return false;
        }
        let (sa, sb) = (self.slashval[ra], self.slashval[rb]);

        // The clue points between a square of one set and a square next
        // to it of the other have something new to count.
        let (small, other) = if self.equiv.size(ra) <= self.equiv.size(rb) { (ra, rb) } else { (rb, ra) };
        let mut m = small;
        loop {
            let (x, y) = (m % w, m / w);
            if x + 1 < w && self.equiv.canonify(m + 1) == other {
                self.dirty_points.set(y * pw + x + 1);
                self.dirty_points.set((y + 1) * pw + x + 1);
            }
            if x > 0 && self.equiv.canonify(m - 1) == other {
                self.dirty_points.set(y * pw + x);
                self.dirty_points.set((y + 1) * pw + x);
            }
            if y + 1 < h && self.equiv.canonify(m + w) == other {
                self.dirty_points.set((y + 1) * pw + x);
                self.dirty_points.set((y + 1) * pw + x + 1);
            }
            if y > 0 && self.equiv.canonify(m - w) == other {
                self.dirty_points.set(y * pw + x);
                self.dirty_points.set(y * pw + x + 1);
            }
            m = self.next_square[m] as usize;
            if m == small {
                break;
            }
        }

        self.equiv.merge(ra, rb);
        self.next_square.swap(ra, rb);
        let r = self.equiv.canonify(ra);
        if let Some(slash) = slash {
            self.slashval[r] = slash;
        }
        // Squares that now know which way they slant.
        let s = self.slashval[r];
        if s != 0 && (sa != s || sb != s) {
            self.dirty_class(r);
        }
        true
    }

    /// Rules out some v shapes at a square; returns whether any of them
    /// was still thought possible.
    fn vbitmap_clear(&mut self, sq: usize, vbits: u8) -> bool {
        if self.vbitmap[sq] & vbits == 0 {
            return false;
        }
        self.vbitmap[sq] &= !vbits;
        // This square's own pairs, and the clues at its corners, which
        // the squares to the right and below look at.
        for i in [sq, sq + 1, sq + self.w, sq + self.w + 1] {
            if i < self.vbitmap.len() {
                self.dirty_shapes.set(i);
            }
        }
        true
    }

    /// Looks at a clue point for squares that must all point at it, or
    /// all away from it. Returns whether any square was filled, or `Err`
    /// if the clue cannot be met.
    fn clue_point(&mut self, clues: &[i8], p: usize, soln: &mut [i8]) -> Result<bool, ()> {
        let (w, h, pw) = (self.w, self.h, self.w + 1);
        let hard = self.hard;
        let c = clues[p] as i32;
        if c < 0 {
            return Ok(false);
        }
        let (x, y) = (p % pw, p / pw);

        // The squares round the point, anticlockwise from the top left,
        // with the line each would have to point here.
        let mut neighbours = [(0usize, 0i8); 4];
        let mut nn = 0;
        if x > 0 && y > 0 {
            neighbours[nn] = ((y - 1) * w + (x - 1), BACK);
            nn += 1;
        }
        if x > 0 && y < h {
            neighbours[nn] = (y * w + (x - 1), FORW);
            nn += 1;
        }
        if x < w && y < h {
            neighbours[nn] = (y * w + x, BACK);
            nn += 1;
        }
        if x < w && y > 0 {
            neighbours[nn] = ((y - 1) * w + x, FORW);
            nn += 1;
        }
        let neighbours = &neighbours[..nn];

        // Count the undecided squares and the lines still needed. Two
        // undecided squares next to each other that are known to slant
        // the same way give exactly one line between them, so (when
        // playing Hard) the first such pair is counted as that and left
        // alone.
        let mut nu = 0i32;
        let mut nl = c;
        let mut last = neighbours[nn - 1].0;
        let mut eq = if soln[last] == 0 { self.equiv.canonify(last) as i32 } else { -1 };
        let mut meq = -1i32;
        let (mut mj1, mut mj2) = (usize::MAX, usize::MAX);
        for &(j, s) in neighbours {
            if soln[j] == 0 {
                nu += 1;
                if meq < 0 && hard {
                    let eq2 = self.equiv.canonify(j) as i32;
                    if eq == eq2 && last != j {
                        meq = eq;
                        mj1 = last;
                        mj2 = j;
                        nl -= 1;
                        nu -= 2;
                    } else {
                        eq = eq2;
                    }
                }
            } else {
                eq = -1;
                if soln[j] == s {
                    nl -= 1;
                }
            }
            last = j;
        }

        if nl < 0 || nl > nu {
            return Err(());
        }

        if nu > 0 && (nl == 0 || nl == nu) {
            let reason = (p * 2 + usize::from(nl != 0)) as u32;
            for &(j, s) in neighbours {
                if soln[j] == 0
                    && j != mj1
                    && j != mj2
                    && !self.fill_square(clues, j, if nl != 0 { s } else { -s }, soln, reason)
                {
                    return Err(());
                }
            }
            return Ok(true);
        }

        if nu == 2 && nl == 1 && hard {
            // One line is still to come from two squares. If the two are
            // next to each other, they must slant the same way.
            let mut first: Option<usize> = None;
            let mut pair = None;
            for (i, &(j, _)) in neighbours.iter().enumerate() {
                if soln[j] == 0 && j != mj1 && j != mj2 {
                    match first {
                        None => first = Some(i),
                        Some(f) => {
                            if f + 1 == i || (f == 0 && i == 3) {
                                pair = Some((f, i));
                                break;
                            }
                        }
                    }
                }
            }
            if let Some((f, i)) = pair {
                let (m1, m2) = (neighbours[f].0, neighbours[i].0);
                let sv1 = self.slashval[self.equiv.canonify(m1)];
                let sv2 = self.slashval[self.equiv.canonify(m2)];
                if sv1 != 0 && sv2 != 0 && sv1 != sv2 {
                    return Err(());
                }
                self.join_equiv(m1, m2, Some(if sv1 != 0 { sv1 } else { sv2 }));
            }
        }
        Ok(false)
    }

    /// Looks at an empty square for a line that is ruled out: because it
    /// would close a loop; or (Hard) because it would join two sets of
    /// points into one with no way left to reach the edge; or (Hard)
    /// because the square is known to match one already filled. Returns
    /// whether the square was filled, or `Err` if neither line can go
    /// there.
    fn square(&mut self, clues: &[i8], sq: usize, soln: &mut [i8]) -> Result<bool, ()> {
        if soln[sq] != 0 {
            return Ok(false);
        }
        let (w, pw) = (self.w, self.w + 1);
        let (x, y) = (sq % w, sq / w);
        let v = if self.hard { self.slashval[self.equiv.canonify(sq)] } else { 0 };

        let mut ruled_out = |a: usize, b: usize| {
            let c1 = self.connected.canonify(a);
            let c2 = self.connected.canonify(b);
            c1 == c2 || (self.hard && self.dead_end(c1) && self.dead_end(c2))
        };
        // No `\`, so it must be `/`; and the other way round.
        let fs = ruled_out(y * pw + x, (y + 1) * pw + x + 1) || v == FORW;
        let bs = ruled_out(y * pw + x + 1, (y + 1) * pw + x) || v == BACK;

        if fs && bs {
            return Err(());
        }
        if !(fs || bs) {
            return Ok(false);
        }
        if self.fill_square(clues, sq, if fs { FORW } else { BACK }, soln, BY_LOOP) {
            Ok(true)
        } else {
            Err(())
        }
    }

    /// Looks at which v shapes a square can still make with the squares
    /// to its right and below, and at what the clue at its top left
    /// corner says of the shapes round it. Two squares that can make
    /// neither v must slant the same way. Returns whether anything was
    /// learnt.
    fn shapes(&mut self, clues: &[i8], sq: usize, soln: &[i8]) -> bool {
        let (w, h, pw) = (self.w, self.h, self.w + 1);
        let (x, y) = (sq % w, sq / w);
        let mut done_something = false;

        let s = soln[sq];
        if s != 0 {
            if x > 0 {
                done_something |= self.vbitmap_clear(sq - 1, if s < 0 { 0x1 } else { 0x2 });
            }
            if x + 1 < w {
                done_something |= self.vbitmap_clear(sq, if s < 0 { 0x2 } else { 0x1 });
            }
            if y > 0 {
                done_something |= self.vbitmap_clear(sq - w, if s < 0 { 0x4 } else { 0x8 });
            }
            if y + 1 < h {
                done_something |= self.vbitmap_clear(sq, if s < 0 { 0x8 } else { 0x4 });
            }
        }

        if x + 1 < w && self.vbitmap[sq] & 0x3 == 0 {
            done_something |= self.join_equiv(sq, sq + 1, None);
        }
        if y + 1 < h && self.vbitmap[sq] & 0xC == 0 {
            done_something |= self.join_equiv(sq, sq + w, None);
        }

        // Now the clue, if any, at the top left point of the square,
        // when that is inside the grid.
        if y == 0 || x == 0 {
            return done_something;
        }
        let (ul, l, u) = (sq - w - 1, sq - 1, sq - w);
        match clues[y * pw + x] {
            1 => {
                // No v can point at a 1.
                done_something |= self.vbitmap_clear(ul, 0x5);
                done_something |= self.vbitmap_clear(l, 0x2);
                done_something |= self.vbitmap_clear(u, 0x8);
            }
            3 => {
                // No v can point away from a 3.
                done_something |= self.vbitmap_clear(ul, 0xA);
                done_something |= self.vbitmap_clear(l, 0x1);
                done_something |= self.vbitmap_clear(u, 0x4);
            }
            2 => {
                // A v on one side of a 2 needs the same v on the other.
                let bits = (self.vbitmap[l] & 0x3) ^ 0x3;
                done_something |= self.vbitmap_clear(ul, bits);
                let bits = (self.vbitmap[u] & 0xC) ^ 0xC;
                done_something |= self.vbitmap_clear(ul, bits);
                let bits = (self.vbitmap[ul] & 0x3) ^ 0x3;
                done_something |= self.vbitmap_clear(l, bits);
                let bits = (self.vbitmap[ul] & 0xC) ^ 0xC;
                done_something |= self.vbitmap_clear(u, bits);
            }
            _ => {}
        }
        done_something
    }
}

/// Solves as far as the given difficulty allows. Returns 0 if the clues
/// contradict each other, 1 if `soln` is the solution, 2 if the solver
/// got stuck.
fn slant_solve(w: usize, h: usize, clues: &[i8], soln: &mut [i8], sc: &mut Scratch, difficulty: i32) -> i32 {
    let (pw, ph) = (w + 1, h + 1);
    let hard = difficulty > DIFF_EASY;

    soln.fill(0);
    sc.hard = hard;
    sc.unfilled = w * h;
    sc.connected.reinit();
    sc.equiv.reinit();
    sc.slashval.fill(0);
    // To begin with every v shape is possible.
    sc.vbitmap.fill(0xF);
    for (i, next) in sc.next_point.iter_mut().enumerate() {
        *next = i as u32;
    }
    for (i, next) in sc.next_square.iter_mut().enumerate() {
        *next = i as u32;
    }

    // And everything is still to be looked at.
    sc.dirty_points.clear();
    sc.dirty_squares.clear();
    sc.dirty_shapes.clear();
    for sq in 0..w * h {
        sc.dirty_squares.set(sq);
        sc.dirty_shapes.set(sq);
    }

    for y in 0..ph {
        for x in 0..pw {
            let i = y * pw + x;
            sc.border[i] = y == 0 || y == ph - 1 || x == 0 || x == pw - 1;
            sc.exits[i] = if clues[i] < 0 { 4 } else { clues[i] as i32 };
            if clues[i] >= 0 {
                sc.dirty_points.set(i);
            }
        }
    }

    // Deduce what we can, over and over, until nothing more comes. Each
    // loop below is one pass of the C's over the grid, in the same
    // order: a place that comes to need looking at during a pass is
    // looked at in that pass if the pass has yet to reach it, and in the
    // next one if not.
    loop {
        let mut done_something = false;

        // The clue points.
        let mut from = 0;
        while let Some(p) = sc.dirty_points.take_from(from) {
            from = p + 1;
            match sc.clue_point(clues, p, soln) {
                Ok(filled) => done_something |= filled,
                Err(()) => return 0,
            }
        }
        if done_something {
            continue;
        }

        // The squares with a line ruled out.
        let mut from = 0;
        while let Some(sq) = sc.dirty_squares.take_from(from) {
            from = sq + 1;
            match sc.square(clues, sq, soln) {
                Ok(filled) => done_something |= filled,
                Err(()) => return 0,
            }
        }
        if done_something {
            continue;
        }
        if !hard {
            break;
        }

        // The v shapes.
        let mut from = 0;
        while let Some(sq) = sc.dirty_shapes.take_from(from) {
            from = sq + 1;
            done_something |= sc.shapes(clues, sq, soln);
        }
        if !done_something {
            break;
        }
    }

    if sc.unfilled > 0 {
        2
    } else {
        1
    }
}

// ---- Taking clues away from an Easy puzzle ----
//
// The generator takes each clue away in turn and puts it back if the
// puzzle can then no longer be solved; which, done by solving the whole
// grid each time, is as many solutions as the grid has points. But at
// Easy level the solver has just two rules, and since the lines are
// known, each can be written down once and for all:
//
// - At a clue point, once every square that points at it is filled in,
//   the others can be; and the other way round.
// - A square can be filled in once every square is that lies on the way
//   round, by the lines of the solution, from one end to the other of
//   the line it does not have (for then that line would close a loop).
//
// The solver fills in everything these rules reach, in whatever order it
// comes to them. So it is enough to remember, for each square, one rule
// that filled it in. With a clue gone, the squares that owed their place
// to it, and those that owed theirs to those, are in doubt; if the rules
// that are left reach them all again from the rest, the puzzle is still
// one the solver finishes, and if not then not. Either way the answer is
// the one a whole solution would give, for a fraction of the work.

/// The reason for a square that the loop rule filled in. Other reasons
/// are twice a clue point's index, plus one if it was the squares that
/// do not point at it that were all known.
const BY_LOOP: u32 = u32::MAX;

/// The longest way round that is listed square by square. (Few are
/// more than a few dozen squares; this is against a grid whose lines
/// make one long snake.)
const LONG_WAY: usize = 2000;

struct Taker<'a> {
    w: usize,
    h: usize,
    soln: &'a [i8],
    /// The lines of the solution join the points into trees. For each
    /// point: its parent in its tree, the square whose line leads there,
    /// its depth, when a walk of the tree comes to it, the last time of
    /// any point below it, and the tree's root.
    parent: Vec<u32>,
    parent_sq: Vec<u32>,
    depth: Vec<u32>,
    tin: Vec<u32>,
    tout: Vec<u32>,
    tree: Vec<u32>,
    /// For each square, the lower end of its line.
    child: Vec<u32>,
    /// Why each square can be filled in.
    reason: Vec<u32>,
    /// False for the squares in doubt.
    known: Vec<bool>,
    /// For each square, the squares whose way round passes through it
    /// (as far as each way is listed), once they have been looked at.
    watchers: Vec<Vec<u32>>,
    /// Whether a square's way round is not listed yet, listed, or too
    /// long to list in full.
    way: Vec<Way>,
    /// The squares with a long way round that have had the loop rule for
    /// their reason.
    long: Vec<u32>,
    in_long: Vec<bool>,
    /// More squares in doubt than this, and the grid is solved afresh.
    limit: usize,
    /// More squares than this on a way round, and it is not listed.
    long_way: usize,
    /// The squares in doubt, the reasons they had, and those of them
    /// with a long way round.
    doubt: Vec<u32>,
    old_reason: Vec<u32>,
    doubt_long: Vec<u32>,
    /// The squares in doubt to look at, or look at again.
    todo: Vec<u32>,
    queued: Vec<bool>,
}

#[derive(Clone, Copy, PartialEq)]
enum Way {
    Unlisted,
    Listed,
    Long,
}

impl<'a> Taker<'a> {
    /// For a puzzle that the Easy solver has just solved in `sc`.
    fn new(w: usize, h: usize, soln: &'a [i8], sc: &Scratch, limit: usize, long_way: usize) -> Taker<'a> {
        let (pw, ph) = (w + 1, h + 1);
        let np = pw * ph;
        let mut t = Taker {
            w,
            h,
            soln,
            parent: vec![u32::MAX; np],
            parent_sq: vec![u32::MAX; np],
            depth: vec![0; np],
            tin: vec![0; np],
            tout: vec![0; np],
            tree: vec![u32::MAX; np],
            child: vec![0; w * h],
            reason: sc.reason.clone(),
            known: vec![true; w * h],
            watchers: vec![Vec::new(); w * h],
            way: vec![Way::Unlisted; w * h],
            long: Vec::new(),
            in_long: vec![false; w * h],
            limit,
            long_way,
            doubt: Vec::new(),
            old_reason: Vec::new(),
            doubt_long: Vec::new(),
            todo: Vec::new(),
            queued: vec![false; w * h],
        };

        // Walk each tree from its first point.
        let mut time = 0u32;
        let mut stack: Vec<(usize, usize)> = Vec::new();
        for start in 0..np {
            if t.tree[start] != u32::MAX {
                continue;
            }
            t.tree[start] = start as u32;
            t.parent[start] = start as u32;
            t.tin[start] = time;
            time += 1;
            stack.push((start, 0));
            while let Some(top) = stack.last_mut() {
                let (p, dir) = *top;
                if dir == 4 {
                    t.tout[p] = time - 1;
                    stack.pop();
                    continue;
                }
                top.1 += 1;
                let (x, y) = (p % pw, p / pw);
                // The square in that direction, the line that would
                // reach this point, and the point at its other end.
                let step = match dir {
                    0 if x > 0 && y > 0 => Some(((y - 1) * w + x - 1, BACK, p - pw - 1)),
                    1 if x < w && y > 0 => Some(((y - 1) * w + x, FORW, p - pw + 1)),
                    2 if x > 0 && y < h => Some((y * w + x - 1, FORW, p + pw - 1)),
                    3 if x < w && y < h => Some((y * w + x, BACK, p + pw + 1)),
                    _ => None,
                };
                let Some((sq, line, q)) = step else {
                    continue;
                };
                if soln[sq] == line && t.tree[q] == u32::MAX {
                    t.tree[q] = start as u32;
                    t.parent[q] = p as u32;
                    t.parent_sq[q] = sq as u32;
                    t.depth[q] = t.depth[p] + 1;
                    t.child[sq] = q as u32;
                    t.tin[q] = time;
                    time += 1;
                    stack.push((q, 0));
                }
            }
        }

        t.note_loop_reasons();
        t
    }

    /// The four corners of a square: the two its line joins, then the
    /// two it parts.
    fn corners(&self, sq: usize) -> [usize; 4] {
        let pw = self.w + 1;
        let tl = sq / self.w * pw + sq % self.w;
        if self.soln[sq] < 0 {
            [tl, tl + pw + 1, tl + 1, tl + pw]
        } else {
            [tl + 1, tl + pw, tl, tl + pw + 1]
        }
    }

    /// The squares round a point.
    fn squares_at(&self, p: usize) -> ([usize; 4], usize) {
        let (w, h, pw) = (self.w, self.h, self.w + 1);
        let (x, y) = (p % pw, p / pw);
        let mut out = [0; 4];
        let mut n = 0;
        if x > 0 && y > 0 {
            out[n] = (y - 1) * w + x - 1;
            n += 1;
        }
        if x < w && y > 0 {
            out[n] = (y - 1) * w + x;
            n += 1;
        }
        if x > 0 && y < h {
            out[n] = y * w + x - 1;
            n += 1;
        }
        if x < w && y < h {
            out[n] = y * w + x;
            n += 1;
        }
        (out, n)
    }

    /// Whether a square's line reaches a point that is one of its
    /// corners.
    fn touches(&self, sq: usize, p: usize) -> bool {
        let c = self.corners(sq);
        c[0] == p || c[1] == p
    }

    /// Whether, of the squares round a point, all those that point at it
    /// (or all those that do not) are known.
    fn side_known(&self, p: usize, touching: bool) -> bool {
        let (squares, n) = self.squares_at(p);
        squares[..n].iter().all(|&sq| self.known[sq] || self.touches(sq, p) != touching)
    }

    /// Whether the line of square `f` is on the way between two points of
    /// one tree: it is if just one of them is below it.
    fn on_way(&self, f: usize, c: usize, d: usize) -> bool {
        let x = self.child[f] as usize;
        let below = |u: usize| self.tin[x] <= self.tin[u] && self.tin[u] <= self.tout[x];
        below(c) != below(d)
    }

    /// Notes which squares a square's way round passes through, the
    /// first time that matters.
    fn list_way_round(&mut self, sq: usize) {
        if self.way[sq] != Way::Unlisted {
            return;
        }
        self.way[sq] = Way::Listed;
        let [_, _, mut a, mut b] = self.corners(sq);
        if self.tree[a] != self.tree[b] {
            return; // no way round at all
        }
        let mut steps = 0;
        while a != b {
            let lower = if self.depth[a] >= self.depth[b] { &mut a } else { &mut b };
            self.watchers[self.parent_sq[*lower] as usize].push(sq as u32);
            *lower = self.parent[*lower] as usize;
            steps += 1;
            if steps > self.long_way {
                self.way[sq] = Way::Long;
                return;
            }
        }
    }

    /// Whether every square on a square's way round is known, so that
    /// the loop rule fills it in.
    fn way_round_known(&self, sq: usize) -> bool {
        let [_, _, mut a, mut b] = self.corners(sq);
        if self.tree[a] != self.tree[b] {
            return false;
        }
        while a != b {
            let lower = if self.depth[a] >= self.depth[b] { &mut a } else { &mut b };
            if !self.known[self.parent_sq[*lower] as usize] {
                return false;
            }
            *lower = self.parent[*lower] as usize;
        }
        true
    }

    /// Sees to the squares that have the loop rule for their reason.
    fn note_loop_reasons(&mut self) {
        for sq in 0..self.reason.len() {
            if self.reason[sq] == BY_LOOP {
                self.note_loop_reason(sq);
            }
        }
    }

    fn note_loop_reason(&mut self, sq: usize) {
        self.list_way_round(sq);
        if self.way[sq] == Way::Long && !self.in_long[sq] {
            self.in_long[sq] = true;
            self.long.push(sq as u32);
        }
    }

    fn put_in_doubt(&mut self, sq: usize) {
        self.known[sq] = false;
        self.doubt.push(sq as u32);
        self.old_reason.push(self.reason[sq]);
        self.list_way_round(sq);
        if self.way[sq] == Way::Long {
            self.doubt_long.push(sq as u32);
        }
    }

    fn look_again(&mut self, sq: usize) {
        if !self.known[sq] && !self.queued[sq] {
            self.queued[sq] = true;
            self.todo.push(sq as u32);
        }
    }

    /// Takes the clue at `p` away if the puzzle can be solved without
    /// it, and returns whether it did.
    fn take(&mut self, p: usize, clues: &mut [i8], sc: &mut Scratch, tmpsoln: &mut [i8]) -> bool {
        let v = clues[p];
        clues[p] = -1;
        self.doubt.clear();
        self.old_reason.clear();
        self.doubt_long.clear();

        // The squares the clue was the reason for; then, again and
        // again, those whose reason rests on a square in doubt.
        let (squares, n) = self.squares_at(p);
        for &sq in &squares[..n] {
            if self.reason[sq] != BY_LOOP && (self.reason[sq] >> 1) as usize == p {
                self.put_in_doubt(sq);
            }
        }
        let mut i = 0;
        while i < self.doubt.len() && self.doubt.len() <= self.limit {
            let f = self.doubt[i] as usize;
            i += 1;
            for q in self.corners(f) {
                if clues[q] < 0 {
                    continue;
                }
                // The rule at q that counts this square is the one for
                // the squares on the other side.
                let r = (q * 2 + usize::from(!self.touches(f, q))) as u32;
                let (squares, n) = self.squares_at(q);
                for &t in &squares[..n] {
                    if self.known[t] && self.reason[t] == r {
                        self.put_in_doubt(t);
                    }
                }
            }
            for k in 0..self.watchers[f].len() {
                let t = self.watchers[f][k] as usize;
                if self.known[t] && self.reason[t] == BY_LOOP {
                    self.put_in_doubt(t);
                }
            }
            for k in 0..self.long.len() {
                let t = self.long[k] as usize;
                if self.known[t] && self.reason[t] == BY_LOOP {
                    let [_, _, c, d] = self.corners(t);
                    if self.on_way(f, c, d) {
                        self.put_in_doubt(t);
                    }
                }
            }
        }

        if self.doubt.len() > self.limit {
            // Too much to go into: ask the solver, and take its reasons.
            self.restore();
            if slant_solve(self.w, self.h, clues, tmpsoln, sc, DIFF_EASY) != 1 {
                clues[p] = v;
                return false;
            }
            self.reason.copy_from_slice(&sc.reason);
            self.note_loop_reasons();
            return true;
        }

        // Now see which of them the rules still reach. A square that is
        // not reached at first is looked at again whenever one comes to
        // be known that a rule for it counts: one that shares a corner
        // with it, or is on its way round.
        self.todo.clear();
        for k in 0..self.doubt.len() {
            let t = self.doubt[k] as usize;
            self.queued[t] = true;
            self.todo.push(t as u32);
        }
        let mut left = self.doubt.len();
        while let Some(t) = self.todo.pop() {
            let t = t as usize;
            self.queued[t] = false;
            if self.known[t] {
                continue;
            }
            let corners = self.corners(t);
            let mut how = None;
            for (i, &q) in corners.iter().enumerate() {
                // (The first two corners are the ones it points at.)
                if clues[q] >= 0 && self.side_known(q, i >= 2) {
                    how = Some((q * 2 + usize::from(i < 2)) as u32);
                    break;
                }
            }
            if how.is_none() && self.way_round_known(t) {
                how = Some(BY_LOOP);
                self.note_loop_reason(t);
            }
            let Some(how) = how else {
                continue;
            };
            self.reason[t] = how;
            self.known[t] = true;
            left -= 1;

            for q in corners {
                let (squares, n) = self.squares_at(q);
                for &u in &squares[..n] {
                    self.look_again(u);
                }
            }
            for k in 0..self.watchers[t].len() {
                self.look_again(self.watchers[t][k] as usize);
            }
            for k in 0..self.doubt_long.len() {
                self.look_again(self.doubt_long[k] as usize);
            }
        }
        if left > 0 {
            self.restore();
            clues[p] = v;
            return false;
        }
        true
    }

    /// Puts the squares in doubt back as they were.
    fn restore(&mut self) {
        for (&sq, &r) in self.doubt.iter().zip(&self.old_reason) {
            self.known[sq as usize] = true;
            self.reason[sq as usize] = r;
        }
    }
}

// ---- The generator ----

/// Fills a grid with lines at random, without loops.
fn slant_generate(w: usize, h: usize, soln: &mut [i8], rs: &mut RandomState) {
    let pw = w + 1;
    soln.fill(0);
    let mut connected = Dsf::new(pw * (h + 1));

    let mut indices: Vec<i32> = (0..(w * h) as i32).collect();
    rs.shuffle(&mut indices);

    for &i in &indices {
        let (x, y) = (i as usize % w, i as usize / w);
        // A square whose opposite corners are already connected can
        // take only the line between the other two.
        let fs = connected.canonify(y * pw + x) == connected.canonify((y + 1) * pw + x + 1);
        let bs = connected.canonify((y + 1) * pw + x) == connected.canonify(y * pw + x + 1);
        debug_assert!(!(fs && bs));
        let v = if fs {
            FORW
        } else if bs {
            BACK
        } else {
            2 * rs.upto(2) as i8 - 1
        };
        soln[y * w + x] = v;
        if v < 0 {
            connected.merge(y * pw + x, (y + 1) * pw + x + 1);
        } else {
            connected.merge(y * pw + x + 1, (y + 1) * pw + x);
        }
    }
}

/// When taking a clue from an Easy puzzle puts more than this share of
/// the squares in doubt, it is as quick to solve the grid again.
const DOUBT_SHARE: usize = 8;

/// Makes a puzzle: the clues, and the lines of its solution. With
/// `taker` of `None`, every clue of an Easy puzzle is tried by solving
/// the whole grid without it, as the C does; otherwise by a [`Taker`]
/// with those limits (on squares in doubt, and on the length of a way
/// round), which comes to the same.
fn make_puzzle(params: &Params, rs: &mut RandomState, taker: Option<(usize, usize)>) -> (Vec<i8>, Vec<i8>) {
    let (w, h) = (params.w as usize, params.h as usize);
    let (pw, ph) = (w + 1, h + 1);
    let mut soln = vec![0i8; w * h];
    let mut tmpsoln = vec![0i8; w * h];
    let mut sc = Scratch::new(w, h);
    let mut clues;

    loop {
        // A full grid of lines, and every number it gives.
        slant_generate(w, h, &mut soln, rs);
        clues = full_clues(w, h, &soln);

        // Take the numbers away, in a random order, as long as the
        // puzzle can still be solved. When aiming for Hard, the ones an
        // Easy solver finds most useful go first: every 0 and 4, 2s on
        // the edges and 1s in the corners.
        let mut clueindices: Vec<i32> = (0..(pw * ph) as i32).collect();
        rs.shuffle(&mut clueindices);

        if let (DIFF_EASY, Some((limit, long_way))) = (params.diff, taker) {
            let solved = slant_solve(w, h, &clues, &mut tmpsoln, &mut sc, DIFF_EASY);
            debug_assert_eq!(solved, 1);
            let mut taker = Taker::new(w, h, &soln, &sc, limit, long_way);
            for &ci in &clueindices {
                taker.take(ci as usize, &mut clues, &mut sc, &mut tmpsoln);
            }
            break;
        }

        for j in 0..2 {
            for &ci in &clueindices {
                let ci = ci as usize;
                let (x, y) = (ci % pw, ci / pw);
                let v = clues[ci];
                let xb = x == 0 || x == pw - 1;
                let yb = y == 0 || y == ph - 1;
                let pass = if params.diff == DIFF_EASY
                    || v == 4
                    || v == 0
                    || (v == 2 && (xb || yb))
                    || (v == 1 && xb && yb)
                {
                    0
                } else {
                    1
                };
                if pass == j {
                    clues[ci] = -1;
                    if slant_solve(w, h, &clues, &mut tmpsoln, &mut sc, params.diff) != 1 {
                        clues[ci] = v; // put it back
                    }
                }
            }
        }

        // And again, if the result is easier than was asked for.
        if !(params.diff > 0 && slant_solve(w, h, &clues, &mut tmpsoln, &mut sc, params.diff - 1) <= 1) {
            break;
        }
    }

    (clues, soln)
}

/// The number at each point for a full grid of lines.
fn full_clues(w: usize, h: usize, soln: &[i8]) -> Vec<i8> {
    let (pw, ph) = (w + 1, h + 1);
    let mut clues = vec![0i8; pw * ph];
    for y in 0..ph {
        for x in 0..pw {
            let mut v = 0;
            if x > 0 && y > 0 && soln[(y - 1) * w + (x - 1)] == BACK {
                v += 1;
            }
            if x > 0 && y < h && soln[y * w + (x - 1)] == FORW {
                v += 1;
            }
            if x < w && y > 0 && soln[(y - 1) * w + x] == FORW {
                v += 1;
            }
            if x < w && y < h && soln[y * w + x] == BACK {
                v += 1;
            }
            clues[y * pw + x] = v;
        }
    }
    clues
}

/// How many lines meet at a point; or, with `anti`, how many more could
/// at most (four less the squares that have a line pointing elsewhere).
fn vertex_degree(w: usize, h: usize, soln: &[i8], x: usize, y: usize, anti: bool) -> i32 {
    let a = anti as i8;
    let mut ret = 0;
    if x > 0 && y > 0 && soln[(y - 1) * w + (x - 1)] - a < 0 {
        ret += 1;
    }
    if x > 0 && y < h && soln[y * w + (x - 1)] + a > 0 {
        ret += 1;
    }
    if x < w && y > 0 && soln[(y - 1) * w + x] + a > 0 {
        ret += 1;
    }
    if x < w && y < h && soln[y * w + x] - a < 0 {
        ret += 1;
    }
    if anti {
        4 - ret
    } else {
        ret
    }
}

/// Marks the errors in a state and returns whether it is solved.
fn check_completion(state: &mut State) -> bool {
    let (w, h) = (state.p.w as usize, state.p.h as usize);
    let (pw, ph) = (w + 1, h + 1);
    let mut err = false;

    state.errors.fill(0);

    // The lines connected to the edge of the grid ("grounded").
    {
        let mut connected = Dsf::new(pw * ph);
        for x in 0..=w {
            connected.merge(x, 0);
            connected.merge(h * pw + x, 0);
        }
        for y in 0..=h {
            connected.merge(y * pw, 0);
            connected.merge(y * pw + w, 0);
        }
        for y in 0..h {
            for x in 0..w {
                match state.soln[y * w + x] {
                    BACK => connected.merge(y * pw + x, (y + 1) * pw + x + 1),
                    FORW => connected.merge(y * pw + x + 1, (y + 1) * pw + x),
                    _ => {}
                }
            }
        }
        let root = connected.canonify(0);
        for y in 0..h {
            for x in 0..w {
                let slash = state.soln[y * w + x];
                if slash != 0 && connected.canonify(y * pw + x + (slash == FORW) as usize) == root {
                    state.errors[y * w + x] |= BORDER_EDGE;
                }
            }
        }
    }

    // The lines that are part of a loop.
    {
        let soln = &state.soln;
        let mut fls = FindLoop::new(pw * ph);
        if fls.run(pw * ph, |vertex, out| {
            let (x, y) = (vertex % pw, vertex / pw);
            if x < w && y < h && soln[y * w + x] < 0 {
                out.push(((y + 1) * pw + x + 1) as i32);
            }
            if x > 0 && y > 0 && soln[(y - 1) * w + (x - 1)] < 0 {
                out.push(((y - 1) * pw + x - 1) as i32);
            }
            if x > 0 && y < h && soln[y * w + (x - 1)] > 0 {
                out.push(((y + 1) * pw + x - 1) as i32);
            }
            if x < w && y > 0 && soln[(y - 1) * w + x] > 0 {
                out.push(((y - 1) * pw + x + 1) as i32);
            }
        }) {
            err = true;
        }
        for y in 0..h {
            for x in 0..w {
                let (u, v) = match soln[y * w + x] {
                    0 => continue,
                    s if s > 0 => (y * pw + x + 1, (y + 1) * pw + x),
                    _ => ((y + 1) * pw + x + 1, y * pw + x),
                };
                if fls.is_loop_edge(u, v) {
                    state.errors[y * pw + x] |= ERR_SQUARE;
                }
            }
        }
    }

    // The clues that can no longer be met.
    for y in 0..ph {
        for x in 0..pw {
            let c = state.clues[y * pw + x] as i32;
            if c < 0 {
                continue;
            }
            if vertex_degree(w, h, &state.soln, x, y, false) > c
                || vertex_degree(w, h, &state.soln, x, y, true) > 4 - c
            {
                state.errors[y * pw + x] |= ERR_VERTEX;
                err = true;
            }
        }
    }

    !err && !state.soln.contains(&0)
}

pub struct Ui {
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
    /// The left button draws `/` first, not `\`.
    swap_buttons: bool,
    /// Lines connected to the edge of the grid are drawn fainter.
    fade_grounded: bool,
}

const FLASH_TIME: f32 = 0.30;

// What to draw in a square (the grid as drawn has a margin of one square
// all round, since lines and clue circles overlap into their
// neighbours).
const BACKSLASH: i32 = 0x0000_0001;
const FORWSLASH: i32 = 0x0000_0002;
// The ends of neighbouring squares' lines that reach into this one: on
// the left edge at the top and at the bottom, on the top edge at the
// left and at the right, and in the top left corner.
const L_T: i32 = 0x0000_0004;
const ERR_L_T: i32 = 0x0000_0008;
const L_B: i32 = 0x0000_0010;
const ERR_L_B: i32 = 0x0000_0020;
const T_L: i32 = 0x0000_0040;
const ERR_T_L: i32 = 0x0000_0080;
const T_R: i32 = 0x0000_0100;
const ERR_T_R: i32 = 0x0000_0200;
const C_TL: i32 = 0x0000_0400;
const ERR_C_TL: i32 = 0x0000_0800;
const FLASH: i32 = 0x0000_1000;
const ERRSLASH: i32 = 0x0000_2000;
// Clues in error at each corner.
const ERR_TL: i32 = 0x0000_4000;
const ERR_TR: i32 = 0x0000_8000;
const ERR_BL: i32 = 0x0001_0000;
const ERR_BR: i32 = 0x0002_0000;
const CURSOR: i32 = 0x0004_0000;
const GROUNDED: i32 = 0x0008_0000;

pub struct DrawState {
    tilesize: i32,
    /// What is on screen, with the margin: (w+2) by (h+2).
    grid: Vec<i32>,
    todraw: Vec<i32>,
}

impl DrawState {
    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.tilesize
    }
    fn square_at(&self, x: i32) -> i32 {
        x / self.tilesize - 1
    }
}

fn draw_clue(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, v: i8, err: bool) {
    if v < 0 {
        return;
    }
    let ccol = if (x ^ y) & 1 != 0 { COL_SLANT1 } else { COL_SLANT2 };
    let tcol = if err { COL_ERROR } else { COL_INK };
    let text = [b'0' + v as u8];
    dr.circle(ds.coord(x), ds.coord(y), ds.tilesize / 3, COL_BACKGROUND, ccol);
    dr.text(
        ds.coord(x),
        ds.coord(y),
        ffi::FONT_VARIABLE,
        ds.tilesize / 2,
        ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
        tcol,
        core::str::from_utf8(&text).unwrap_or(""),
    );
}

#[allow(clippy::too_many_arguments)]
fn draw_tile(dr: &mut Drawing, ds: &DrawState, w: i32, h: i32, clues: &[i8], x: i32, y: i32, v: i32) {
    let pw = w + 1;
    let ts = ds.tilesize;
    let chess = (x ^ y) & 1 != 0;
    let fscol = if chess { COL_SLANT2 } else { COL_SLANT1 };
    let bscol = if chess { COL_SLANT1 } else { COL_SLANT2 };
    let (cx, cy, cx1, cy1) = (ds.coord(x), ds.coord(y), ds.coord(x + 1), ds.coord(y + 1));

    dr.clip(cx, cy, ts, ts);

    dr.rect(
        cx,
        cy,
        ts,
        ts,
        if v & FLASH != 0 {
            COL_GRID
        } else if v & CURSOR != 0 {
            COL_CURSOR
        } else if v & (BACKSLASH | FORWSLASH) != 0 {
            COL_FILLEDSQUARE
        } else {
            COL_BACKGROUND
        },
    );

    // The grid lines.
    if x >= 0 && x < w && y >= 0 {
        dr.rect(cx, cy, ts + 1, 1, COL_GRID);
    }
    if x >= 0 && x < w && y < h {
        dr.rect(cx, cy1, ts + 1, 1, COL_GRID);
    }
    if y >= 0 && y < h && x >= 0 {
        dr.rect(cx, cy, 1, ts + 1, COL_GRID);
    }
    if y >= 0 && y < h && x < w {
        dr.rect(cx1, cy, 1, ts + 1, COL_GRID);
    }
    if x == -1 && y == -1 {
        dr.rect(cx1, cy1, 1, 1, COL_GRID);
    }
    if x == -1 && y == h {
        dr.rect(cx1, cy, 1, 1, COL_GRID);
    }
    if x == w && y == -1 {
        dr.rect(cx, cy1, 1, 1, COL_GRID);
    }
    if x == w && y == h {
        dr.rect(cx, cy, 1, 1, COL_GRID);
    }

    // The line, three pixels thick.
    let slash_colour = |plain: i32| {
        if v & ERRSLASH != 0 {
            COL_ERROR
        } else if v & GROUNDED != 0 {
            COL_GROUNDED
        } else {
            plain
        }
    };
    if v & BACKSLASH != 0 {
        let scol = slash_colour(bscol);
        dr.line(cx, cy, cx1, cy1, scol);
        dr.line(cx + 1, cy, cx1, cy1 - 1, scol);
        dr.line(cx, cy + 1, cx1 - 1, cy1, scol);
    } else if v & FORWSLASH != 0 {
        let scol = slash_colour(fscol);
        dr.line(cx1, cy, cx, cy1, scol);
        dr.line(cx1 - 1, cy, cx, cy1 - 1, scol);
        dr.line(cx1, cy + 1, cx + 1, cy1, scol);
    }

    // The pixels where the thick lines of this square and of its
    // neighbours cross the edges.
    let end = |err: i32, plain: i32| if v & err != 0 { COL_ERROR } else { plain };
    if v & (L_T | BACKSLASH) != 0 {
        dr.rect(cx, cy + 1, 1, 1, end(ERR_L_T, bscol));
    }
    if v & (L_B | FORWSLASH) != 0 {
        dr.rect(cx, cy1 - 1, 1, 1, end(ERR_L_B, fscol));
    }
    if v & (T_L | BACKSLASH) != 0 {
        dr.rect(cx + 1, cy, 1, 1, end(ERR_T_L, bscol));
    }
    if v & (T_R | FORWSLASH) != 0 {
        dr.rect(cx1 - 1, cy, 1, 1, end(ERR_T_R, fscol));
    }
    if v & (C_TL | BACKSLASH) != 0 {
        dr.rect(cx, cy, 1, 1, end(ERR_C_TL, bscol));
    }

    // And the clues at the corners.
    let clue = |x: i32, y: i32| clues[(y * pw + x) as usize];
    if x >= 0 && y >= 0 {
        draw_clue(dr, ds, x, y, clue(x, y), v & ERR_TL != 0);
    }
    if x < w && y >= 0 {
        draw_clue(dr, ds, x + 1, y, clue(x + 1, y), v & ERR_TR != 0);
    }
    if x >= 0 && y < h {
        draw_clue(dr, ds, x, y + 1, clue(x, y + 1), v & ERR_BL != 0);
    }
    if x < w && y < h {
        draw_clue(dr, ds, x + 1, y + 1, clue(x + 1, y + 1), v & ERR_BR != 0);
    }

    dr.unclip();
    dr.update(cx, cy, ts, ts);
}

pub struct Slant;

impl Game for Slant {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Slant";
    const WINHELP_TOPIC: &'static CStr = c"games.slant";
    const HTMLHELP_TOPIC: &'static CStr = c"slant";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = 32;
    const WANTS_STATUSBAR: bool = false;
    const HAS_PREFS: bool = true;
    const HAS_KEY_LABELS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        Params { w: 8, h: 8, diff: DIFF_EASY }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{}x{} {}", p.w, p.h, DIFF_NAMES[p.diff as usize]), p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut p = string;
        params.w = atoi(p);
        params.h = params.w;
        p = &p[digits(p)..];
        if let Some(rest) = p.strip_prefix(b"x") {
            p = rest;
            params.h = atoi(p);
            p = &p[digits(p)..];
        }
        if let Some(rest) = p.strip_prefix(b"d") {
            if let Some(i) = rest.first().and_then(|c| DIFF_CHARS.iter().position(|d| d == c)) {
                params.diff = i as i32;
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut out = format!("{}x{}", params.w, params.h);
        if full {
            out.push('d');
            out.extend(DIFF_CHARS.get(params.diff as usize).map(|&c| c as char));
        }
        out
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        let item = |name, value: i32| ConfigItem::String { name, kw: None, value: format!("{value}") };
        vec![
            item(c"Width", params.w),
            item(c"Height", params.h),
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Easy:Hard",
                kws: None,
                selected: params.diff,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), diff: cfg.choice(2) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w < 2 || params.h < 2 {
            return Some(c"Width and height must both be at least two");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (clues, soln) =
            make_puzzle(params, rs, Some(((params.w * params.h) as usize / DOUBT_SHARE, LONG_WAY)));

        // The numbers in reading order, with a letter for each run of
        // points without one: `a` for one, up to `z` for 26.
        let mut desc = String::with_capacity(clues.len());
        let mut run = 0usize;
        for &n in &clues {
            if n < 0 {
                run += 1;
            } else {
                push_run(&mut desc, run);
                run = 0;
                desc.push((b'0' + n as u8) as char);
            }
        }
        push_run(&mut desc, run);

        let aux = soln.iter().map(|&s| if s < 0 { '\\' } else { '/' }).collect();

        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let area = (params.w as i64 + 1) * (params.h as i64 + 1);
        let mut squares = 0i64;
        for &n in desc {
            if n.is_ascii_lowercase() {
                squares += (n - b'a') as i64 + 1;
            } else if (b'0'..=b'4').contains(&n) {
                squares += 1;
            } else {
                return Some(c"Invalid character in game description");
            }
        }
        if squares < area {
            return Some(c"Not enough data to fill grid");
        }
        if squares > area {
            return Some(c"Too much data to fit in grid");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let (w, h) = (params.w as usize, params.h as usize);
        let (pw, ph) = (w + 1, h + 1);
        let mut clues = vec![-1i8; pw * ph];
        let mut squares = 0usize;
        for &n in desc {
            if n.is_ascii_lowercase() {
                squares += (n - b'a') as usize + 1;
            } else if (b'0'..=b'4').contains(&n) {
                if let Some(clue) = clues.get_mut(squares) {
                    *clue = (n - b'0') as i8;
                }
                squares += 1;
            }
        }
        State {
            p: params.clone(),
            clues: Rc::new(clues),
            soln: vec![0; w * h],
            errors: vec![0; pw * ph],
            completed: false,
            used_solve: false,
        }
    }

    fn solve(state: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let (w, h) = (state.p.w as usize, state.p.h as usize);

        let soln: Vec<i8> = if let Some(aux) = aux {
            (0..w * h).map(|i| if aux.get(i) == Some(&b'\\') { BACK } else { FORW }).collect()
        } else {
            let mut sc = Scratch::new(w, h);
            let mut soln = vec![0i8; w * h];
            match slant_solve(w, h, &state.clues, &mut soln, &mut sc, DIFF_HARD) {
                1 => soln,
                0 => return Err(c"This puzzle is not self-consistent"),
                _ => return Err(c"Unable to find a unique solution for this puzzle"),
            }
        };

        // Only the squares that are not already right.
        let mut mv = String::from("S");
        for y in 0..h {
            for x in 0..w {
                let v = if soln[y * w + x] == BACK { BACK } else { FORW };
                if state.soln[y * w + x] != v {
                    mv.push_str(&format!(";{}{x},{y}", if v < 0 { '\\' } else { '/' }));
                }
            }
        }
        Ok(mv)
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.p.w as usize, state.p.h as usize);
        let (pw, ph) = (w + 1, h + 1);
        // There are h+ph rows of w+pw columns.
        let mut out = String::with_capacity((h + ph) * (w + pw + 1));
        for y in 0..ph {
            for x in 0..pw {
                let c = state.clues[y * pw + x];
                out.push(if c >= 0 { (b'0' + c as u8) as char } else { '+' });
                if x < w {
                    out.push('-');
                }
            }
            out.push('\n');
            if y < h {
                for x in 0..pw {
                    out.push('|');
                    if x < w {
                        out.push(match state.soln[y * w + x] {
                            0 => ' ',
                            s if s < 0 => '\\',
                            _ => '/',
                        });
                    }
                }
                out.push('\n');
            }
        }
        out
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![
            ConfigItem::Choices {
                name: c"Mouse button order",
                kw: Some(c"left-button"),
                names: c":Left \\, right /:Left /, right \\",
                kws: Some(c":\\:/"),
                selected: ui.swap_buttons as i32,
            },
            ConfigItem::Boolean {
                name: c"Fade grounded components",
                kw: Some(c"fade-grounded"),
                value: ui.fade_grounded,
            },
        ]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.swap_buttons = cfg.choice(PREF_MOUSE_BUTTON_ORDER) != 0;
        ui.fade_grounded = cfg.boolean(PREF_FADE_GROUNDED);
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        // SAFETY: these read environment variables.
        let (show, swap) = unsafe {
            (
                ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0,
                // The old way to set the button order, before there
                // were preferences.
                ffi::getenv_bool(c"SLANT_SWAP_BUTTONS".as_ptr(), -1),
            )
        };
        Ui { cur_x: 0, cur_y: 0, cur_visible: show, swap_buttons: swap > 0, fade_grounded: false }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.used_solve && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if (button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2) && ui.cur_visible {
            let first = button == ffi::CURSOR_SELECT;
            return match (state.soln[(ui.cur_y * state.p.w + ui.cur_x) as usize], first) {
                (0, true) => c"\\",
                (0, false) => c"/",
                (BACK, true) => c"/",
                (BACK, false) => c"Blank",
                (FORW, true) => c"Blank",
                (FORW, false) => c"\\",
                _ => c"",
            };
        }
        c""
    }

    fn interpret_move(
        state: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        x: i32,
        y: i32,
        button: i32,
    ) -> Move {
        let (w, h) = (state.p.w, state.p.h);

        // A click, or the cursor's select keys, steps a square through
        // its three states: one way round or the other.
        let (x, y, clockwise) = if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            let Some(ds) = ds else {
                return Move::Unused;
            };
            let left = (button == ffi::LEFT_BUTTON) != ui.swap_buttons;
            let (x, y) = (ds.square_at(x), ds.square_at(y));
            if x < 0 || y < 0 || x >= w || y >= h {
                return Move::Unused;
            }
            ui.cur_visible = false;
            (x, y, left)
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            (ui.cur_x, ui.cur_y, button != ffi::CURSOR_SELECT2)
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            return move_cursor(button, &mut ui.cur_x, &mut ui.cur_y, w, h, false, Some(&mut ui.cur_visible));
        } else if let Ok(key @ (b'\\' | 0x08 | b'/')) = u8::try_from(button) {
            // The keys put a line straight in, or (backspace) take it
            // out, at the cursor.
            let (x, y) = (ui.cur_x, ui.cur_y);
            let now = [b'\\', 0x08, b'/'][(state.soln[(y * w + x) as usize] + 1) as usize];
            if key == now {
                return Move::NoEffect;
            }
            let c = if key == 0x08 { 'C' } else { key as char };
            return Move::Make(format!("{c}{x},{y}"));
        } else {
            return Move::Unused;
        };

        let old = state.soln[(y * w + x) as usize];
        let v = if clockwise {
            // Blank, `\`, `/`, blank.
            if old == BACK {
                FORW
            } else {
                old - 1
            }
        } else if old == FORW {
            // Blank, `/`, `\`, blank.
            BACK
        } else {
            old + 1
        };
        let c = match v {
            BACK => '\\',
            FORW => '/',
            _ => 'C',
        };
        Move::Make(format!("{c}{x},{y}"))
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let (w, h) = (state.p.w, state.p.h);
        let mut ret = state.clone();
        let mut p = mv;

        // Any number, with semicolons between, of `S` (this is the
        // solver's doing) and of a line or `C` for clear with the
        // square it goes in.
        while let Some((&c, rest)) = p.split_first() {
            if c == b'S' {
                ret.used_solve = true;
                p = rest;
            } else if matches!(c, b'\\' | b'/' | b'C') {
                let (x, rest) = scan_int(rest)?;
                let (y, rest) = scan_int(rest.strip_prefix(b",")?)?;
                if x < 0 || y < 0 || x >= w || y >= h {
                    return None;
                }
                ret.soln[(y * w + x) as usize] = match c {
                    b'\\' => BACK,
                    b'/' => FORW,
                    _ => 0,
                };
                p = rest;
            } else {
                return None;
            }
            match p.split_first() {
                Some((b';', rest)) => p = rest,
                Some(_) => return None,
                None => {}
            }
        }

        // (Always checked, as that is what marks the errors.)
        ret.completed = check_completion(&mut ret) || ret.completed;
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        (2 * tilesize + params.w * tilesize + 1, 2 * tilesize + params.h * tilesize + 1)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        // (The cursor's colour is then replaced, below.)
        fe.mkhighlight_raw(&mut ret, COL_BACKGROUND, COL_CURSOR, -1);
        let background = [ret[0], ret[1], ret[2]];
        let mut set = |colour: i32, rgb: [f32; 3]| {
            let at = 3 * colour as usize;
            ret[at..at + 3].copy_from_slice(&rgb);
        };

        set(COL_FILLEDSQUARE, background);
        set(COL_GRID, background.map(|c| c * 0.7));
        set(COL_INK, [0.0, 0.0, 0.0]);
        set(COL_SLANT1, [0.0, 0.0, 0.0]);
        set(COL_SLANT2, [0.0, 0.0, 0.0]);
        set(COL_ERROR, [1.0, 0.0, 0.0]);
        set(COL_GROUNDED, background.map(|c| c * 0.8));
        set(COL_CURSOR, background.map(|c| (c * 1.4).min(1.0)));

        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let n = ((state.p.w + 2) * (state.p.h + 2)) as usize;
        DrawState { tilesize: 0, grid: vec![-1; n], todraw: vec![-1; n] }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        _old: Option<&State>,
        state: &State,
        _dir: i32,
        ui: &Ui,
        _animtime: f32,
        flashtime: f32,
    ) {
        let (w, h) = (state.p.w, state.p.h);
        let (pw, ph) = (w + 1, h + 1);
        // The square at (x, y) in the grid with its margin.
        let at = |x: i32, y: i32| ((y + 1) * (w + 2) + (x + 1)) as usize;

        let flashing = flashtime > 0.0 && (flashtime * 3.0 / FLASH_TIME) as i32 != 1;

        ds.todraw.fill(0);
        if flashing {
            for y in 0..h {
                for x in 0..w {
                    ds.todraw[at(x, y)] = FLASH;
                }
            }
        }

        for y in 0..h {
            for x in 0..w {
                let err = state.errors[(y * pw + x) as usize] & ERR_SQUARE != 0;
                let s = state.soln[(y * w + x) as usize];

                if s < 0 {
                    ds.todraw[at(x, y)] |= BACKSLASH;
                    ds.todraw[at(x, y + 1)] |= T_R;
                    ds.todraw[at(x + 1, y)] |= L_B;
                    ds.todraw[at(x + 1, y + 1)] |= C_TL;
                    if err {
                        ds.todraw[at(x, y)] |= ERRSLASH | ERR_T_L | ERR_L_T | ERR_C_TL;
                        ds.todraw[at(x, y + 1)] |= ERR_T_R;
                        ds.todraw[at(x + 1, y)] |= ERR_L_B;
                        ds.todraw[at(x + 1, y + 1)] |= ERR_C_TL;
                    }
                } else if s > 0 {
                    ds.todraw[at(x, y)] |= FORWSLASH;
                    ds.todraw[at(x + 1, y)] |= L_T | C_TL;
                    ds.todraw[at(x, y + 1)] |= T_L | C_TL;
                    if err {
                        ds.todraw[at(x, y)] |= ERRSLASH | ERR_L_B | ERR_T_R;
                        ds.todraw[at(x + 1, y)] |= ERR_L_T | ERR_C_TL;
                        ds.todraw[at(x, y + 1)] |= ERR_T_L | ERR_C_TL;
                    }
                }
                if ui.cur_visible && ui.cur_x == x && ui.cur_y == y {
                    ds.todraw[at(x, y)] |= CURSOR;
                }
            }
        }

        // A clue in error shows in all four squares it overlaps.
        for y in 0..ph {
            for x in 0..pw {
                if state.errors[(y * pw + x) as usize] & ERR_VERTEX != 0 {
                    ds.todraw[at(x - 1, y - 1)] |= ERR_BR;
                    ds.todraw[at(x, y - 1)] |= ERR_BL;
                    ds.todraw[at(x - 1, y)] |= ERR_TR;
                    ds.todraw[at(x, y)] |= ERR_TL;
                }
            }
        }

        if ui.fade_grounded {
            for y in 0..h {
                for x in 0..w {
                    if state.errors[(y * w + x) as usize] & BORDER_EDGE != 0 {
                        ds.todraw[at(x, y)] |= GROUNDED;
                    }
                }
            }
        }

        for y in -1..=h {
            for x in -1..=w {
                let i = at(x, y);
                if ds.todraw[i] != ds.grid[i] {
                    draw_tile(dr, ds, w, h, &state.clues, x, y, ds.todraw[i]);
                    ds.grid[i] = ds.todraw[i];
                }
            }
        }
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.completed && new.completed && !old.used_solve && !new.used_solve {
            FLASH_TIME
        } else {
            0.0
        }
    }

    fn cursor_location(
        ui: &Ui,
        ds: &DrawState,
        _state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        ui.cur_visible.then(|| (ds.coord(ui.cur_x), ds.coord(ui.cur_y), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

/// Writes a run of points without clues: `a` for one, up to `z` for 26,
/// and as many letters as it takes.
fn push_run(desc: &mut String, mut run: usize) {
    while run > 0 {
        let n = run.min(26);
        desc.push((b'a' - 1 + n as u8) as char);
        run -= n;
    }
}

crate::export_game!(slant, Slant);

/// The solver as the C has it, pass after pass over everything: what the
/// solver above has to agree with.
#[cfg(test)]
mod plain {
    use super::*;

    /// What the solver knows besides the lines themselves.
    pub(super) struct Scratch {
        /// Which points are joined by lines.
        connected: Dsf,
        /// For each connected set of points (at its canonical one), how many
        /// more lines could leave it, counting four for a point with no clue.
        exits: Vec<i32>,
        /// Whether the set includes a point on the edge of the grid.
        border: Vec<bool>,
        /// Squares known to slant the same way as each other.
        equiv: Dsf,
        /// That way, for each such set, once known.
        slashval: Vec<i8>,
        /// For each square, which v shapes it might still make with the one
        /// to its right (bit 0 for `\/`, bit 1 for `/\`) and with the one
        /// below (bit 2 for `\` above `/`, bit 3 for `/` above `\`).
        vbitmap: Vec<u8>,
    }

    impl Scratch {
        pub(super) fn new(w: usize, h: usize) -> Scratch {
            let (pw, ph) = (w + 1, h + 1);
            Scratch {
                connected: Dsf::new(pw * ph),
                exits: vec![0; pw * ph],
                border: vec![false; pw * ph],
                equiv: Dsf::new(w * h),
                slashval: vec![0; w * h],
                vbitmap: vec![0; w * h],
            }
        }

        /// Joins two points, keeping the count of exits and the border flag
        /// of the set they are now both in.
        fn merge_vertices(&mut self, i: usize, j: usize) {
            let i = self.connected.canonify(i);
            let j = self.connected.canonify(j);
            let exits = self.exits[i] + self.exits[j] - 2;
            let border = self.border[i] || self.border[j];
            self.connected.merge(i, j);
            let i = self.connected.canonify(i);
            self.exits[i] = exits;
            self.border[i] = border;
        }

        /// Notes that a line that could have reached point `i` now cannot.
        fn decr_exits(&mut self, clues: &[i8], i: usize) {
            if clues[i] < 0 {
                let i = self.connected.canonify(i);
                self.exits[i] -= 1;
            }
        }

        /// Puts line `v` in a square. Returns false if the square holds the
        /// other line already or if this one would close a loop.
        fn fill_square(
            &mut self,
            w: usize,
            clues: &[i8],
            x: usize,
            y: usize,
            v: i8,
            soln: &mut [i8],
        ) -> bool {
            let pw = w + 1;
            let sq = y * w + x;
            if soln[sq] == v {
                return true;
            }
            if soln[sq] != 0 {
                return false;
            }

            // The two points the line joins, and the two it parts.
            let (ci1, ci2, di1, di2) = if v < 0 {
                (y * pw + x, (y + 1) * pw + x + 1, y * pw + x + 1, (y + 1) * pw + x)
            } else {
                (y * pw + x + 1, (y + 1) * pw + x, y * pw + x, (y + 1) * pw + x + 1)
            };
            if self.connected.equivalent(ci1, ci2) {
                return false;
            }

            soln[sq] = v;
            let c = self.equiv.canonify(sq);
            self.slashval[c] = v;
            self.merge_vertices(ci1, ci2);
            self.decr_exits(clues, di1);
            self.decr_exits(clues, di2);
            true
        }

        /// Rules out some v shapes at a square; returns whether any of them
        /// was still thought possible.
        fn vbitmap_clear(&mut self, sq: usize, vbits: u8) -> bool {
            let hit = self.vbitmap[sq] & vbits & 0xF != 0;
            self.vbitmap[sq] &= !(vbits & 0xF);
            hit
        }
    }

    /// Solves as far as the given difficulty allows. Returns 0 if the clues
    /// contradict each other, 1 if `soln` is the solution, 2 if the solver
    /// got stuck.
    pub(super) fn slant_solve(
        w: usize,
        h: usize,
        clues: &[i8],
        soln: &mut [i8],
        sc: &mut Scratch,
        difficulty: i32,
    ) -> i32 {
        let (pw, ph) = (w + 1, h + 1);
        let hard = difficulty > DIFF_EASY;

        soln.fill(0);
        sc.connected.reinit();
        sc.equiv.reinit();
        sc.slashval.fill(0);
        // To begin with every v shape is possible.
        sc.vbitmap.fill(0xF);

        for y in 0..ph {
            for x in 0..pw {
                let i = y * pw + x;
                sc.border[i] = y == 0 || y == ph - 1 || x == 0 || x == pw - 1;
                sc.exits[i] = if clues[i] < 0 { 4 } else { clues[i] as i32 };
            }
        }

        // Deduce what we can, over and over, until nothing more comes.
        loop {
            let mut done_something = false;

            // Any clue point whose remaining squares must all point at it,
            // or all away from it.
            for y in 0..ph {
                for x in 0..pw {
                    let c = clues[y * pw + x] as i32;
                    if c < 0 {
                        continue;
                    }

                    // The squares round the point, anticlockwise from the
                    // top left, with the line each would have to point here.
                    let mut neighbours = [(0usize, 0i8); 4];
                    let mut nn = 0;
                    if x > 0 && y > 0 {
                        neighbours[nn] = ((y - 1) * w + (x - 1), BACK);
                        nn += 1;
                    }
                    if x > 0 && y < h {
                        neighbours[nn] = (y * w + (x - 1), FORW);
                        nn += 1;
                    }
                    if x < w && y < h {
                        neighbours[nn] = (y * w + x, BACK);
                        nn += 1;
                    }
                    if x < w && y > 0 {
                        neighbours[nn] = ((y - 1) * w + x, FORW);
                        nn += 1;
                    }
                    let neighbours = &neighbours[..nn];

                    // Count the undecided squares and the lines still
                    // needed. Two undecided squares next to each other that
                    // are known to slant the same way give exactly one line
                    // between them, so (when playing Hard) the first such
                    // pair is counted as that and left alone.
                    let mut nu = 0i32;
                    let mut nl = c;
                    let mut last = neighbours[nn - 1].0;
                    let mut eq = if soln[last] == 0 { sc.equiv.canonify(last) as i32 } else { -1 };
                    let mut meq = -1i32;
                    let (mut mj1, mut mj2) = (usize::MAX, usize::MAX);
                    for &(j, s) in neighbours {
                        if soln[j] == 0 {
                            nu += 1;
                            if meq < 0 && hard {
                                let eq2 = sc.equiv.canonify(j) as i32;
                                if eq == eq2 && last != j {
                                    meq = eq;
                                    mj1 = last;
                                    mj2 = j;
                                    nl -= 1;
                                    nu -= 2;
                                } else {
                                    eq = eq2;
                                }
                            }
                        } else {
                            eq = -1;
                            if soln[j] == s {
                                nl -= 1;
                            }
                        }
                        last = j;
                    }

                    if nl < 0 || nl > nu {
                        return 0; // no way to satisfy this clue
                    }

                    if nu > 0 && (nl == 0 || nl == nu) {
                        for &(j, s) in neighbours {
                            if soln[j] == 0
                                && j != mj1
                                && j != mj2
                                && !sc.fill_square(w, clues, j % w, j / w, if nl != 0 { s } else { -s }, soln)
                            {
                                return 0;
                            }
                        }
                        done_something = true;
                    } else if nu == 2 && nl == 1 && hard {
                        // One line is still to come from two squares. If the
                        // two are next to each other, they must slant the
                        // same way.
                        let mut first: Option<usize> = None;
                        let mut pair = None;
                        for (i, &(j, _)) in neighbours.iter().enumerate() {
                            if soln[j] == 0 && j != mj1 && j != mj2 {
                                match first {
                                    None => first = Some(i),
                                    Some(f) => {
                                        if f + 1 == i || (f == 0 && i == 3) {
                                            pair = Some((f, i));
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        if let Some((f, i)) = pair {
                            let m1 = sc.equiv.canonify(neighbours[f].0);
                            let sv1 = sc.slashval[m1];
                            let m2 = sc.equiv.canonify(neighbours[i].0);
                            let sv2 = sc.slashval[m2];
                            if sv1 != 0 && sv2 != 0 && sv1 != sv2 {
                                return 0;
                            }
                            let sv = if sv1 != 0 { sv1 } else { sv2 };
                            sc.equiv.merge(m1, m2);
                            let m = sc.equiv.canonify(m1);
                            sc.slashval[m] = sv;
                        }
                    }
                }
            }

            if done_something {
                continue;
            }

            // Any square where one of the lines is ruled out: because it
            // would close a loop; or (Hard) because it would make a set of
            // points with no way left to reach the edge; or (Hard) because
            // the square is known to match one already filled.
            for y in 0..h {
                for x in 0..w {
                    if soln[y * w + x] != 0 {
                        continue;
                    }
                    let v = if hard { sc.slashval[sc.equiv.canonify(y * w + x)] } else { 0 };

                    let ruled_out = |sc: &mut Scratch, a: usize, b: usize| {
                        let c1 = sc.connected.canonify(a);
                        let c2 = sc.connected.canonify(b);
                        c1 == c2
                            || (hard
                                && !sc.border[c1]
                                && !sc.border[c2]
                                && sc.exits[c1] <= 1
                                && sc.exits[c2] <= 1)
                    };
                    // No `\`, so it must be `/`; and the other way round.
                    let fs = ruled_out(sc, y * pw + x, (y + 1) * pw + x + 1) || v == FORW;
                    let bs = ruled_out(sc, y * pw + x + 1, (y + 1) * pw + x) || v == BACK;

                    if fs && bs {
                        return 0; // nothing can go here
                    }
                    if fs || bs {
                        if !sc.fill_square(w, clues, x, y, if fs { FORW } else { BACK }, soln) {
                            return 0;
                        }
                        done_something = true;
                    }
                }
            }

            if done_something || !hard {
                if done_something {
                    continue;
                }
                break;
            }

            // Which pairs of neighbouring squares can still make a v shape.
            // A pair that can make neither must slant the same way.
            for y in 0..h {
                for x in 0..w {
                    let sq = y * w + x;
                    let s = soln[sq];
                    if s != 0 {
                        if x > 0 {
                            done_something |= sc.vbitmap_clear(sq - 1, if s < 0 { 0x1 } else { 0x2 });
                        }
                        if x + 1 < w {
                            done_something |= sc.vbitmap_clear(sq, if s < 0 { 0x2 } else { 0x1 });
                        }
                        if y > 0 {
                            done_something |= sc.vbitmap_clear(sq - w, if s < 0 { 0x4 } else { 0x8 });
                        }
                        if y + 1 < h {
                            done_something |= sc.vbitmap_clear(sq, if s < 0 { 0x8 } else { 0x4 });
                        }
                    }

                    if x + 1 < w
                        && sc.vbitmap[sq] & 0x3 == 0
                        && sc.equiv.canonify(sq) != sc.equiv.canonify(sq + 1)
                    {
                        sc.equiv.merge(sq, sq + 1);
                        done_something = true;
                    }
                    if y + 1 < h
                        && sc.vbitmap[sq] & 0xC == 0
                        && sc.equiv.canonify(sq) != sc.equiv.canonify(sq + w)
                    {
                        sc.equiv.merge(sq, sq + w);
                        done_something = true;
                    }

                    // Now the clue, if any, at the top left point of the
                    // square, when that is inside the grid.
                    if y == 0 || x == 0 {
                        continue;
                    }
                    let (ul, l, u) = (sq - w - 1, sq - 1, sq - w);
                    match clues[y * pw + x] {
                        1 => {
                            // No v can point at a 1.
                            done_something |= sc.vbitmap_clear(ul, 0x5);
                            done_something |= sc.vbitmap_clear(l, 0x2);
                            done_something |= sc.vbitmap_clear(u, 0x8);
                        }
                        3 => {
                            // No v can point away from a 3.
                            done_something |= sc.vbitmap_clear(ul, 0xA);
                            done_something |= sc.vbitmap_clear(l, 0x1);
                            done_something |= sc.vbitmap_clear(u, 0x4);
                        }
                        2 => {
                            // A v on one side of a 2 needs the same v on
                            // the other.
                            let bits = (sc.vbitmap[l] & 0x3) ^ 0x3;
                            done_something |= sc.vbitmap_clear(ul, bits);
                            let bits = (sc.vbitmap[u] & 0xC) ^ 0xC;
                            done_something |= sc.vbitmap_clear(ul, bits);
                            let bits = (sc.vbitmap[ul] & 0x3) ^ 0x3;
                            done_something |= sc.vbitmap_clear(l, bits);
                            let bits = (sc.vbitmap[ul] & 0xC) ^ 0xC;
                            done_something |= sc.vbitmap_clear(u, bits);
                        }
                        _ => {}
                    }
                }
            }

            if !done_something {
                break;
            }
        }

        if soln.contains(&0) {
            2
        } else {
            1
        }
    }
}

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the lines are drawn
// over in the victory colour, in a wave that runs from the top left
// corner to the bottom right, with a glint on each as it turns.

use crate::celebrate as party;

const SCENE_SWEEP: f32 = 2.2;

fn scene_length(_state: &State) -> f32 {
    SCENE_SWEEP + 0.8
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize;
    let (w, h) = (state.p.w, state.p.h);
    if ts < 6 {
        return;
    }
    let far = (w + h - 1).max(1) as f32;
    let front = far * party::phase(t, 0.0, SCENE_SWEEP);
    let per_square = SCENE_SWEEP / far;
    let thick = (ts as f32 / 6.0).max(3.0);
    for y in 0..h {
        for x in 0..w {
            let d = (x + y) as f32;
            let s = state.soln[(y * w + x) as usize];
            if s == 0 || front <= d {
                continue;
            }
            let (x0, y0, x1, y1) =
                (ds.coord(x) as f32, ds.coord(y) as f32, ds.coord(x + 1) as f32, ds.coord(y + 1) as f32);
            // Each line is drawn from its upper end as the wave crosses.
            let p = party::phase(front, d, d + 1.0);
            if s == BACK {
                dr.thick_line(thick, x0, y0, x0 + (x1 - x0) * p, y0 + (y1 - y0) * p, party::VICTORY);
            } else {
                dr.thick_line(thick, x1, y0, x1 + (x0 - x1) * p, y0 + (y1 - y0) * p, party::VICTORY);
            }
        }
    }
    // The clues go back on top of the ends of the lines.
    let pw = w + 1;
    for y in 0..=h {
        for x in 0..=w {
            draw_clue(dr, ds, x, y, state.clues[(y * pw + x) as usize], false);
        }
    }
    for y in 0..h {
        for x in 0..w {
            let since = (front - (x + y) as f32 - 1.0) * per_square + (t - SCENE_SWEEP).max(0.0);
            if since > 0.0 && (x * 7 + y * 3) % 4 == 0 {
                let (cx, cy) = (ds.coord(x) as f32 + ts as f32 / 2.0, ds.coord(y) as f32 + ts as f32 / 2.0);
                party::glint(dr, cx, cy, ts as f32 * 0.7, since / 0.5, party::GOLD);
            }
        }
    }
    dr.update(0, 0, (w + 2) * ts, (h + 2) * ts);
}

pub static SCENE: party::Scene = crate::scene!(c"Slant", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_slant: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_slant) }
    }

    /// The keys that put a line in or take it out.
    const KEYS: &str = "\\/\x08";

    fn params(text: &str) -> Params {
        let mut p = Slant::default_params();
        Slant::decode_params(&mut p, text.as_bytes());
        p
    }

    /// The C's parameters for that text, handed to `f`.
    fn with_c_params<T>(text: &str, f: impl FnOnce(*mut ffi::game_params) -> T) -> T {
        unsafe {
            let g = &c().0;
            let p = g.default_params.unwrap()();
            let text = alloc::ffi::CString::new(text).unwrap();
            g.decode_params.unwrap()(p, text.as_ptr());
            let out = f(p);
            g.free_params.unwrap()(p);
            out
        }
    }

    /// A description and its solution, as the C makes them.
    fn c_desc(text: &str, seed: &str) -> (String, String) {
        with_c_params(text, |p| unsafe {
            let rs = cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int);
            let mut aux: *mut c_char = core::ptr::null_mut();
            let desc = c().0.new_desc.unwrap()(p, rs as *mut _, &mut aux, false);
            let out =
                (CStr::from_ptr(desc).to_str().unwrap().into(), CStr::from_ptr(aux).to_str().unwrap().into());
            free(desc as *mut c_void);
            free(aux as *mut c_void);
            cref_random_free(rs);
            out
        })
    }

    /// The same from the Rust.
    fn rust_desc(text: &str, seed: &str) -> (String, String) {
        let p = params(text);
        assert_eq!(Slant::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Slant::new_desc(&p, &mut rs, false);
        assert_eq!(Slant::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        (made.desc, made.aux.unwrap())
    }

    fn c_validate_desc(text: &str, desc: &[u8]) -> Option<String> {
        with_c_params(text, |p| unsafe {
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let err = c().0.validate_desc.unwrap()(p, desc.as_ptr());
            (!err.is_null()).then(|| CStr::from_ptr(err).to_str().unwrap().into())
        })
    }

    fn c_validate_params(text: &str, full: bool) -> Option<String> {
        with_c_params(text, |p| unsafe {
            let err = c().0.validate_params.unwrap()(p, full);
            (!err.is_null()).then(|| CStr::from_ptr(err).to_str().unwrap().into())
        })
    }

    /// Two sessions, C and Rust, on a description written by hand.
    fn sessions_with_desc(p: &str, desc: &str) -> (Session, Session) {
        let make = |game: &'static GameTable| {
            let mut s = Session::new(game, Some("2x2"), "handwritten");
            let save = String::from_utf8(s.save()).unwrap();
            let mut edited = String::new();
            for line in save.lines() {
                if line.starts_with("DESC ") {
                    edited.push_str(&format!("DESC    :{}:{desc}\n", desc.len()));
                } else if line.starts_with("CPARAMS ") {
                    edited.push_str(&format!("CPARAMS :{}:{p}\n", p.len()));
                } else if line.starts_with("PARAMS ") {
                    edited.push_str(&format!("PARAMS  :{}:{p}\n", p.len()));
                } else if !line.starts_with("AUXINFO ") {
                    edited.push_str(line);
                    edited.push('\n');
                }
            }
            s.load(edited.as_bytes()).unwrap();
            s
        };
        (make(c()), make(&slant))
    }

    /// A game from the Rust generator, with its solution.
    fn game(text: &str, seed: &str) -> (State, String) {
        let (desc, aux) = rust_desc(text, seed);
        (Slant::new_game(&params(text), desc.as_bytes()), aux)
    }

    fn played(state: &State, mv: &str) -> State {
        Slant::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            _ => panic!("no move made"),
        }
    }

    /// The move that fills in a whole solution, as the solver's would
    /// but without its mark.
    fn fill(aux: &str, w: usize) -> String {
        let moves: Vec<String> =
            aux.bytes().enumerate().map(|(i, c)| format!("{}{},{}", c as char, i % w, i / w)).collect();
        moves.join(";")
    }

    // ---- Comparison with the C ----

    #[test]
    fn matches_c_on_presets() {
        for p in [None, Some("5x5de"), Some("5x5dh"), Some("8x8dh"), Some("12x10de"), Some("12x10dh")] {
            for seed in 0..4 {
                compare(c(), &slant, p, &format!("seed{seed}"), seed, 300, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in ["2x2de", "2x2dh", "2x9dh", "9x2de", "3x3dh", "7x4dh", "4x11de", "15x15dh", "20x6de"] {
            for seed in 0..3 {
                compare(c(), &slant, Some(p), &format!("odd{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn descriptions_match_c() {
        for p in [
            "5x5de", "5x5dh", "8x8de", "8x8dh", "12x10de", "12x10dh", "2x2dh", "3x17dh", "20x20dh", "25x18de",
        ] {
            for seed in ["a", "b", "c"] {
                assert_eq!(rust_desc(p, seed), c_desc(p, seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn many_small_descriptions_match_c() {
        for p in ["4x4dh", "6x6dh", "6x6de", "7x5dh", "2x7dh", "9x9dh"] {
            for seed in 0..15 {
                let seed = format!("many{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn validate_params_matches_c() {
        for p in [
            "8x8",
            "2x2",
            "1x8",
            "8x1",
            "0x0",
            "",
            "x",
            "5",
            "5dh",
            "5x6dq",
            "5x6d",
            "65536x65536",
            "46341x46341",
            "-3x4",
            "3x-4",
        ] {
            for full in [false, true] {
                let ours = Slant::validate_params(&params(p), full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(p, full), "{p} full={full}");
            }
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        let descs: [&[u8]; 12] = [
            b"",
            b"i",
            b"h",
            b"j",
            b"a1b2c",
            b"111111111",
            b"1111111111",
            b"5h",
            b"A",
            b"4d4c",
            b"z",
            b"a b",
        ];
        for desc in descs {
            let ours = Slant::validate_desc(&params("2x2"), desc).map(|e| e.to_bytes().to_vec());
            let theirs = c_validate_desc("2x2", desc).map(String::into_bytes);
            assert_eq!(ours, theirs, "{desc:?}");
        }
    }

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        for (p, desc) in [
            // No clues at all, which nothing can solve.
            ("2x2", "i"),
            ("5x5", "zj"),
            // Clues that contradict each other.
            ("2x2", "d4d"),
            ("2x2", "1a1c1a1"),
            ("2x2", "a2a2a2a2a"),
            ("3x3", "e44b44e"),
            ("2x2", "000000000"),
            ("3x3", "1111111111111111"),
            // A ring of clues whose lines would close a loop.
            ("2x2", "a1a1a1a1a"),
            ("4x4", "f1a1g1a1f"),
            ("3x3", "e2a2b2a2c"),
            // Clues with one answer.
            ("2x2", "d0d"),
            ("2x2", "1c2c1"),
            ("3x3", "1b1b2a1a2b1a1"),
            // One answer for Hard only, and more than one answer.
            ("3x3", "a1a1c2d2c"),
            ("3x3", "e1j"),
        ] {
            for script in 0..3 {
                let (mut theirs, mut ours) = sessions_with_desc(p, desc);
                theirs.solve();
                ours.solve();
                theirs.run(script, 200, KEYS);
                ours.run(script, 200, KEYS);
                theirs.solve();
                ours.solve();
                theirs.run(script + 10, 40, KEYS);
                ours.run(script + 10, 40, KEYS);
                assert_same(&format!("{p}:{desc} script {script}"), &theirs.transcript(), &ours.transcript());
                assert_eq!(theirs.status(), ours.status(), "{p}:{desc}");
            }
        }
    }

    /// Every way of giving or withholding the nine clues of a 2x2 grid,
    /// for every grid of lines: all the solver's verdicts, wrong clues
    /// included, since one clue in each set is then changed.
    #[test]
    fn solver_agrees_with_c_on_every_small_set_of_clues() {
        for lines in 0..16u32 {
            let soln: Vec<i8> = (0..4).map(|i| if lines >> i & 1 != 0 { FORW } else { BACK }).collect();
            let full = full_clues(2, 2, &soln);
            for mask in (0..512u32).step_by(3) {
                for spoil in [None, Some(lines as usize % 9), Some((mask as usize + 4) % 9)] {
                    let mut desc = String::new();
                    for (i, &clue) in full.iter().enumerate() {
                        if mask >> i & 1 == 0 {
                            desc.push('a');
                        } else if spoil == Some(i) {
                            desc.push((b'0' + (clue as u8 + 1) % 5) as char);
                        } else {
                            desc.push((b'0' + clue as u8) as char);
                        }
                    }
                    let (mut theirs, mut ours) = sessions_with_desc("2x2", &desc);
                    theirs.solve();
                    ours.solve();
                    assert_same(&format!("2x2:{desc}"), &theirs.transcript(), &ours.transcript());
                }
            }
        }
    }

    #[test]
    fn solving_without_the_stored_answer_matches_c() {
        for (p, seed) in [("5x5de", "x"), ("8x8dh", "y"), ("12x10dh", "z"), ("2x9dh", "w"), ("16x16dh", "v")]
        {
            let (desc, aux) = rust_desc(p, seed);
            let (mut theirs, mut ours) = sessions_with_desc(p, &desc);
            theirs.run(5, 60, KEYS);
            ours.run(5, 60, KEYS);
            theirs.solve();
            ours.solve();
            assert_same(&format!("{p} {seed}"), &theirs.transcript(), &ours.transcript());
            assert_eq!((theirs.status(), ours.status()), (1, 1), "{p} {seed}");

            // And the solver's answer is the generator's.
            let state = Slant::new_game(&params(p), desc.as_bytes());
            let mv = Slant::solve(&state, &state, None).unwrap();
            let solved = played(&state, &mv);
            let lines: String = solved.soln.iter().map(|&s| if s < 0 { '\\' } else { '/' }).collect();
            assert_eq!(lines, aux, "{p} {seed}");
            assert!(solved.completed && solved.used_solve);
        }
    }

    // ---- The rules, by themselves ----

    #[test]
    fn params_decode_and_encode() {
        assert_eq!(params("7x9dh"), Params { w: 7, h: 9, diff: DIFF_HARD });
        assert_eq!(params("6"), Params { w: 6, h: 6, diff: DIFF_EASY });
        // An unknown difficulty leaves the one there was.
        let mut p = params("4x4dh");
        Slant::decode_params(&mut p, b"5x3dq");
        assert_eq!(p, Params { w: 5, h: 3, diff: DIFF_HARD });
        assert_eq!(Slant::encode_params(&p, true), "5x3dh");
        assert_eq!(Slant::encode_params(&p, false), "5x3");
        let (name, preset) = Slant::fetch_preset(5).unwrap();
        assert_eq!((name.as_str(), preset), ("12x10 Hard", Params { w: 12, h: 10, diff: DIFF_HARD }));
        assert!(Slant::fetch_preset(6).is_none());
        assert!(Slant::fetch_preset(-1).is_none());
    }

    #[test]
    fn generated_puzzles_have_one_answer_at_their_level() {
        for (p, seed) in [("8x8de", "p"), ("8x8dh", "q"), ("14x9dh", "r"), ("30x30dh", "s"), ("30x30de", "t")]
        {
            let prm = params(p);
            let (state, aux) = game(p, seed);
            let (w, h) = (prm.w as usize, prm.h as usize);
            let mut sc = Scratch::new(w, h);
            let mut soln = vec![0i8; w * h];
            assert_eq!(slant_solve(w, h, &state.clues, &mut soln, &mut sc, prm.diff), 1, "{p}");
            let lines: String = soln.iter().map(|&s| if s < 0 { '\\' } else { '/' }).collect();
            assert_eq!(lines, aux, "{p}");
            if prm.diff == DIFF_HARD {
                // A Hard puzzle is one the Easy solver cannot finish.
                assert_eq!(slant_solve(w, h, &state.clues, &mut soln, &mut sc, DIFF_EASY), 2, "{p}");
            }
            // No clue could be left out: the generator tried each.
            let mut clues = state.clues.to_vec();
            for i in 0..clues.len() {
                let was = clues[i];
                if was >= 0 {
                    clues[i] = -1;
                    assert_ne!(slant_solve(w, h, &clues, &mut soln, &mut sc, prm.diff), 1, "{p} clue {i}");
                    clues[i] = was;
                }
            }
            // Playing the answer in finishes the game, honestly.
            let done = played(&state, &fill(&aux, w));
            assert!(done.completed && !done.used_solve);
            assert!(done.errors.iter().all(|&e| e & (ERR_VERTEX | ERR_SQUARE) == 0));
        }
    }

    #[test]
    fn long_runs_without_clues_take_several_letters() {
        let mut desc = String::new();
        push_run(&mut desc, 26);
        push_run(&mut desc, 27);
        push_run(&mut desc, 53);
        push_run(&mut desc, 0);
        push_run(&mut desc, 3);
        assert_eq!(desc, "zzazzac");
        // 7x7 has 64 points: a run of 62 between two clues.
        let p = params("7x7");
        assert_eq!(Slant::validate_desc(&p, b"1zzj1"), None);
        let state = Slant::new_game(&p, b"1zzj1");
        assert_eq!((state.clues[0], state.clues[63]), (1, 1));
        assert!(state.clues[1..63].iter().all(|&c| c == -1));
    }

    #[test]
    fn loops_and_overfull_points_are_errors() {
        let state = Slant::new_game(&params("3x3"), b"e1j");
        // A diamond round the middle point is a loop.
        let state = played(&state, "/0,0;\\1,0;\\0,1;/1,1");
        assert!(!state.completed);
        for (x, y) in [(0, 0), (1, 0), (0, 1), (1, 1)] {
            assert_ne!(state.errors[y * 4 + x] & ERR_SQUARE, 0, "{x},{y}");
        }
        assert_eq!(state.errors[2 * 4 + 2] & ERR_SQUARE, 0);
        // The point at (1,1) wants one line; turning two squares to
        // point at it is too many.
        let state = played(&state, "\\0,0;/1,0");
        assert_ne!(state.errors[4 + 1] & ERR_VERTEX, 0);
        assert!(state.errors.iter().all(|&e| e & ERR_SQUARE == 0));
        // And with every square round it pointing away, too few.
        let state = played(&state, "/0,0;\\1,0;C0,1;C1,1;\\0,1");
        assert_eq!(state.errors[4 + 1] & ERR_VERTEX, 0);
        let state = played(&state, "/1,1");
        assert_ne!(state.errors[4 + 1] & ERR_VERTEX, 0);
    }

    #[test]
    fn lines_joined_to_the_edge_are_grounded() {
        let state = Slant::new_game(&params("4x4"), b"y");
        // A line in a corner touches the edge; one in the middle that
        // joins two inner points does not, until something reaches it.
        let state = played(&state, "\\0,0;\\1,1");
        assert_ne!(state.errors[0] & BORDER_EDGE, 0);
        assert_ne!(state.errors[4 + 1] & BORDER_EDGE, 0);
        let state = played(&state, "C0,0;C1,1;/1,1;/2,2");
        assert_eq!(state.errors[4 + 1] & BORDER_EDGE, 0);
        assert_eq!(state.errors[2 * 4 + 2] & BORDER_EDGE, 0);
        let state = played(&state, "\\2,1");
        assert_eq!(state.errors[4 + 2] & BORDER_EDGE, 0);
        let state = played(&state, "/3,0");
        assert_ne!(state.errors[3] & BORDER_EDGE, 0);
        assert_eq!(state.errors[4 + 1] & BORDER_EDGE, 0);
    }

    #[test]
    fn moves_are_checked() {
        let state = Slant::new_game(&params("3x3"), b"e1j");
        for bad in
            ["\\3,0", "/0,3", "\\-1,0", "X0,0", "\\0,0/1,1", "\\0", "\\0,", "S\\0,0", "\\0,0;;", "C1,1x"]
        {
            assert!(Slant::execute_move(&state, bad.as_bytes()).is_none(), "{bad}");
        }
        let s = played(&state, "S;\\0,0;/2,2;C0,0;");
        assert!(s.used_solve && !s.completed);
        assert_eq!((s.soln[0], s.soln[8]), (0, FORW));
        assert_eq!(played(&state, "").soln, state.soln);
    }

    #[test]
    fn clicks_and_keys_step_through_the_lines() {
        let state = Slant::new_game(&params("3x3"), b"e1j");
        let ds = DrawState { tilesize: 32, grid: Vec::new(), todraw: Vec::new() };
        let mut ui = Slant::new_ui(Some(&state));
        ui.swap_buttons = false;
        ui.cur_visible = true;
        let click =
            |ui: &mut Ui, s: &State, x: i32, y: i32, b: i32| Slant::interpret_move(s, ui, Some(&ds), x, y, b);

        // Left: blank, `\`, `/`, blank. The square at (1,2).
        let at = (32 + 32 + 5, 32 + 64 + 30);
        assert_eq!(made(click(&mut ui, &state, at.0, at.1, ffi::LEFT_BUTTON)), "\\1,2");
        assert!(!ui.cur_visible);
        let s1 = played(&state, "\\1,2");
        assert_eq!(made(click(&mut ui, &s1, at.0, at.1, ffi::LEFT_BUTTON)), "/1,2");
        let s2 = played(&s1, "/1,2");
        assert_eq!(made(click(&mut ui, &s2, at.0, at.1, ffi::LEFT_BUTTON)), "C1,2");
        // Right goes the other way.
        assert_eq!(made(click(&mut ui, &state, at.0, at.1, ffi::RIGHT_BUTTON)), "/1,2");
        assert_eq!(made(click(&mut ui, &s2, at.0, at.1, ffi::RIGHT_BUTTON)), "\\1,2");
        assert_eq!(made(click(&mut ui, &s1, at.0, at.1, ffi::RIGHT_BUTTON)), "C1,2");
        // And the preference swaps them.
        ui.swap_buttons = true;
        assert_eq!(made(click(&mut ui, &state, at.0, at.1, ffi::LEFT_BUTTON)), "/1,2");
        assert_eq!(made(click(&mut ui, &state, at.0, at.1, ffi::RIGHT_BUTTON)), "\\1,2");
        ui.swap_buttons = false;

        // Outside the grid is not ours.
        for (x, y) in [(31, 40), (40, 31), (32 + 96, 40), (40, 32 + 96)] {
            assert_eq!(click(&mut ui, &state, x, y, ffi::LEFT_BUTTON), Move::Unused);
        }

        // The cursor: shown by the first press, then as the buttons.
        assert_eq!(click(&mut ui, &state, 0, 0, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.cur_visible);
        assert_eq!(click(&mut ui, &state, 0, 0, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!(click(&mut ui, &state, 0, 0, ffi::CURSOR_UP), Move::NoEffect);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 0));
        assert_eq!(made(click(&mut ui, &state, 0, 0, ffi::CURSOR_SELECT)), "\\1,0");
        assert_eq!(made(click(&mut ui, &state, 0, 0, ffi::CURSOR_SELECT2)), "/1,0");

        // The keys set a line outright; setting what is there does
        // nothing.
        assert_eq!(made(click(&mut ui, &state, 0, 0, b'/' as i32)), "/1,0");
        assert_eq!(made(click(&mut ui, &state, 0, 0, b'\\' as i32)), "\\1,0");
        assert_eq!(click(&mut ui, &state, 0, 0, 8), Move::NoEffect);
        let s = played(&state, "/1,0");
        assert_eq!(click(&mut ui, &s, 0, 0, b'/' as i32), Move::NoEffect);
        assert_eq!(made(click(&mut ui, &s, 0, 0, 8)), "C1,0");
        assert_eq!(click(&mut ui, &s, 0, 0, b'x' as i32), Move::Unused);
    }

    #[test]
    fn key_labels_say_what_select_will_do() {
        let state = Slant::new_game(&params("3x3"), b"e1j");
        let mut ui = Slant::new_ui(Some(&state));
        ui.cur_visible = true;
        let label = |ui: &Ui, s: &State, b: i32| Slant::current_key_label(ui, s, b).to_str().unwrap();
        assert_eq!(label(&ui, &state, ffi::CURSOR_SELECT), "\\");
        assert_eq!(label(&ui, &state, ffi::CURSOR_SELECT2), "/");
        let s = played(&state, "\\0,0");
        assert_eq!(label(&ui, &s, ffi::CURSOR_SELECT), "/");
        assert_eq!(label(&ui, &s, ffi::CURSOR_SELECT2), "Blank");
        let s = played(&state, "/0,0");
        assert_eq!(label(&ui, &s, ffi::CURSOR_SELECT), "Blank");
        assert_eq!(label(&ui, &s, ffi::CURSOR_SELECT2), "\\");
        assert_eq!(label(&ui, &s, ffi::CURSOR_UP), "");
        ui.cur_visible = false;
        assert_eq!(label(&ui, &s, ffi::CURSOR_SELECT), "");
        const { assert!(!Slant::HAS_REQUEST_KEYS) };
    }

    #[test]
    fn prefs_round_trip() {
        let mut ui = Slant::new_ui(None);
        ui.swap_buttons = false;
        let prefs = Slant::get_prefs(&ui);
        assert_eq!(prefs.len(), 2);
        match &prefs[PREF_MOUSE_BUTTON_ORDER] {
            ConfigItem::Choices { kw, kws, selected, .. } => {
                assert_eq!(kw.unwrap().to_str().unwrap(), "left-button");
                assert_eq!(kws.unwrap().to_str().unwrap(), ":\\:/");
                assert_eq!(*selected, 0);
            }
            _ => panic!("button order should be a choice"),
        }
        assert!(matches!(&prefs[PREF_FADE_GROUNDED], ConfigItem::Boolean { value: false, .. }));
        ui.swap_buttons = true;
        ui.fade_grounded = true;
        let prefs = Slant::get_prefs(&ui);
        assert!(matches!(&prefs[PREF_MOUSE_BUTTON_ORDER], ConfigItem::Choices { selected: 1, .. }));
        assert!(matches!(&prefs[PREF_FADE_GROUNDED], ConfigItem::Boolean { value: true, .. }));
    }

    #[test]
    fn text_format_draws_the_grid() {
        let state = Slant::new_game(&params("2x2"), b"1c2c1");
        let state = played(&state, "\\0,0;/1,1");
        assert_eq!(
            Slant::text_format(&state),
            "1-+-+\n\
             |\\| |\n\
             +-2-+\n\
             | |/|\n\
             +-+-1\n"
        );
    }

    #[test]
    fn only_an_honest_finish_flashes() {
        let (state, aux) = game("5x5dh", "flash");
        let mut ui = Slant::new_ui(None);
        let done = played(&state, &fill(&aux, 5));
        assert!(done.completed);
        assert_eq!(Slant::flash_length(&state, &done, 1, &mut ui), FLASH_TIME);
        assert_eq!(Slant::flash_length(&done, &done, 1, &mut ui), 0.0);
        assert!(Slant::changed_state(&mut ui, Some(&state), &done));
        assert!(!Slant::changed_state(&mut ui, None, &done));
        let solved = played(&state, &Slant::solve(&state, &state, Some(aux.as_bytes())).unwrap());
        assert!(solved.completed && solved.used_solve);
        assert_eq!(Slant::flash_length(&state, &solved, 1, &mut ui), 0.0);
        assert!(!Slant::changed_state(&mut ui, Some(&state), &solved));
        // Once finished it stays so, whatever is then changed.
        assert!(played(&done, "C0,0").completed);
        assert_eq!(Slant::status(&done), 1);
        assert_eq!(Slant::status(&state), 0);
    }

    #[test]
    fn solve_changes_only_the_wrong_squares() {
        let (state, aux) = game("4x4de", "partial");
        let first = aux.as_bytes()[0] as char;
        let wrong = if aux.as_bytes()[1] == b'/' { '\\' } else { '/' };
        let part = played(&state, &format!("{first}0,0;{wrong}1,0"));
        let mv = Slant::solve(&part, &part, Some(aux.as_bytes())).unwrap();
        assert!(mv.starts_with("S;"));
        assert!(!mv.contains("0,0"));
        assert_eq!(mv.matches(';').count(), 15);
        assert!(played(&part, &mv).completed);
    }

    #[test]
    fn sizes_follow_the_tile() {
        assert_eq!(Slant::compute_size(&params("5x4"), 32, None), (7 * 32 + 1, 6 * 32 + 1));
        let ds = DrawState { tilesize: 20, grid: Vec::new(), todraw: Vec::new() };
        let state = Slant::new_game(&params("3x3"), b"e1j");
        let mut ui = Slant::new_ui(None);
        ui.cur_visible = true;
        ui.cur_x = 2;
        ui.cur_y = 1;
        assert_eq!(Slant::cursor_location(&ui, &ds, &state, &state.p), Some((60, 40, 20, 20)));
        ui.cur_visible = false;
        assert_eq!(Slant::cursor_location(&ui, &ds, &state, &state.p), None);
    }

    /// Random sets of clues, right and wrong, at both levels: the
    /// solver must leave exactly what the C's passes leave, whether it
    /// finishes, sticks or finds a contradiction.
    #[test]
    fn solver_agrees_with_the_plain_passes() {
        let mut rs = RandomState::new(b"plain");
        let mut verdicts = [0usize; 3];
        for round in 0..1500 {
            let w = 2 + rs.upto(11) as usize;
            let h = 2 + rs.upto(11) as usize;
            let mut soln = vec![0i8; w * h];
            slant_generate(w, h, &mut soln, &mut rs);
            let mut clues = full_clues(w, h, &soln);
            // Keep from a tenth to all of the clues, and now and then
            // change some.
            let keep = 1 + rs.upto(10);
            for c in clues.iter_mut() {
                if rs.upto(10) >= keep {
                    *c = -1;
                }
            }
            if round % 3 == 0 {
                for _ in 0..1 + rs.upto(3) {
                    let i = rs.upto(clues.len() as _) as usize;
                    clues[i] = rs.upto(5) as i8;
                }
            }
            for diff in [DIFF_EASY, DIFF_HARD] {
                let mut ours = vec![0i8; w * h];
                let mut theirs = vec![0i8; w * h];
                let a = slant_solve(w, h, &clues, &mut ours, &mut Scratch::new(w, h), diff);
                let b = plain::slant_solve(w, h, &clues, &mut theirs, &mut plain::Scratch::new(w, h), diff);
                assert_eq!((a, &ours), (b, &theirs), "{w}x{h} diff {diff} clues {clues:?}");
                verdicts[a as usize] += 1;
            }
        }
        // All three outcomes were well represented.
        assert!(verdicts.iter().all(|&n| n > 200), "{verdicts:?}");
    }

    /// The same on the grids of a generator at work, where one scratch
    /// space is used again and again: every clue of a puzzle taken away
    /// in turn.
    #[test]
    fn solver_agrees_with_the_plain_passes_on_generated_puzzles() {
        for (p, seed) in [("12x12dh", "u"), ("20x14dh", "v"), ("25x25dh", "w"), ("17x30de", "x")] {
            let prm = params(p);
            let (state, _) = game(p, seed);
            let (w, h) = (prm.w as usize, prm.h as usize);
            let mut sc = Scratch::new(w, h);
            let mut psc = plain::Scratch::new(w, h);
            let mut clues = state.clues.to_vec();
            let (mut ours, mut theirs) = (vec![0i8; w * h], vec![0i8; w * h]);
            for i in 0..clues.len() {
                let was = clues[i];
                clues[i] = -1;
                for diff in [DIFF_EASY, DIFF_HARD] {
                    let a = slant_solve(w, h, &clues, &mut ours, &mut sc, diff);
                    let b = plain::slant_solve(w, h, &clues, &mut theirs, &mut psc, diff);
                    assert_eq!((a, &ours), (b, &theirs), "{p} without clue {i} diff {diff}");
                }
                // Leave every third one out for good, so the grid
                // empties as it goes.
                if i % 3 != 0 {
                    clues[i] = was;
                }
            }
        }
    }

    /// Taking clues from an Easy puzzle by following reasons gives the
    /// puzzle that solving the whole grid for every clue gives: with
    /// the limits as they are, with limits so low that the grid is
    /// solved again all or most of the time, and with ways round counted
    /// as long that are not.
    #[test]
    fn taking_clues_matches_solving_each_time() {
        for (p, seeds) in [("6x6de", 12), ("9x14de", 8), ("20x20de", 5), ("33x27de", 2), ("40x40de", 1)] {
            let prm = params(p);
            let squares = (prm.w * prm.h) as usize;
            for seed in 0..seeds {
                let seed = format!("take{seed}");
                let plain = make_puzzle(&prm, &mut RandomState::new(seed.as_bytes()), None);
                for limits in [
                    (squares / DOUBT_SHARE, LONG_WAY),
                    (0, LONG_WAY),
                    (3, 4),
                    (usize::MAX, 2),
                    (usize::MAX, 0),
                    (usize::MAX, LONG_WAY),
                ] {
                    let ours = make_puzzle(&prm, &mut RandomState::new(seed.as_bytes()), Some(limits));
                    assert_eq!(ours, plain, "{p} {seed} {limits:?}");
                }
            }
        }
    }

    /// A Hard puzzle is never made that way.
    #[test]
    fn hard_puzzles_are_made_by_solving_each_time() {
        let prm = params("10x10dh");
        let a = make_puzzle(&prm, &mut RandomState::new(b"hard"), None);
        let b = make_puzzle(&prm, &mut RandomState::new(b"hard"), Some((0, 0)));
        assert_eq!(a, b);
    }

    /// The trees the taker walks are the solution's lines: every point
    /// but a root has a parent across the line of the square it names,
    /// and a line is on the way between two points when it parts them.
    #[test]
    fn the_taker_knows_its_way_round() {
        let (w, h) = (12, 9);
        let mut rs = RandomState::new(b"trees");
        let mut soln = vec![0i8; w * h];
        slant_generate(w, h, &mut soln, &mut rs);
        let clues = full_clues(w, h, &soln);
        let mut sc = Scratch::new(w, h);
        let mut tmp = vec![0i8; w * h];
        assert_eq!(slant_solve(w, h, &clues, &mut tmp, &mut sc, DIFF_EASY), 1);
        let t = Taker::new(w, h, &soln, &sc, usize::MAX, LONG_WAY);

        let np = (w + 1) * (h + 1);
        let mut roots = 0;
        for p in 0..np {
            let parent = t.parent[p] as usize;
            if parent == p {
                roots += 1;
                assert_eq!((t.tree[p] as usize, t.depth[p]), (p, 0));
                continue;
            }
            let sq = t.parent_sq[p] as usize;
            let [a, b, _, _] = t.corners(sq);
            assert!((a, b) == (p, parent) || (a, b) == (parent, p), "point {p}");
            assert_eq!(t.child[sq] as usize, p);
            assert_eq!(t.depth[p], t.depth[parent] + 1);
            assert_eq!(t.tree[p], t.tree[parent]);
            assert!(t.tin[parent] < t.tin[p] && t.tout[p] <= t.tout[parent]);
        }
        // A forest of np points with one line a square.
        assert_eq!(roots, np - w * h);

        for sq in 0..w * h {
            let [_, _, c, d] = t.corners(sq);
            if t.tree[c] != t.tree[d] {
                assert!(!t.way_round_known(sq));
                continue;
            }
            // Walk up from both ends, as the listing does.
            let mut way = Vec::new();
            let (mut a, mut b) = (c, d);
            while a != b {
                let lower = if t.depth[a] >= t.depth[b] { &mut a } else { &mut b };
                way.push(t.parent_sq[*lower] as usize);
                *lower = t.parent[*lower] as usize;
            }
            for f in 0..w * h {
                assert_eq!(t.on_way(f, c, d), way.contains(&f), "square {sq} line {f}");
            }
            // With everything known the loop rule applies.
            assert!(t.way_round_known(sq));
        }
    }
}
