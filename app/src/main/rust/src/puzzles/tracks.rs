//! Train Tracks: lay a single track from A to B that passes through as
//! many squares of each row and column as the numbers say.
//!
//! Ported from `tracks.c` in Simon Tatham's Portable Puzzle Collection.

use crate::dsf::Dsf;
use crate::ffi;
use crate::findloop::FindLoop;
use crate::game::{ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::sys;
use crate::util::{atoi, digits, original_generators, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::{c_ulong, CStr};
use core::fmt::Write;

const DIFF_EASY: i32 = 0;
const DIFF_TRICKY: i32 = 1;
const DIFF_HARD: i32 = 2;
const DIFFCOUNT: i32 = 3;
const DIFFNAMES: [&str; 3] = ["Easy", "Tricky", "Hard"];
const DIFFCHARS: &[u8; 3] = b"eth";

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
    diff: i32,
    single_ones: bool,
}

const PRESETS: [(i32, i32, i32); 12] = [
    (8, 8, DIFF_EASY),
    (8, 8, DIFF_TRICKY),
    (10, 8, DIFF_EASY),
    (10, 8, DIFF_TRICKY),
    (10, 10, DIFF_EASY),
    (10, 10, DIFF_TRICKY),
    (10, 10, DIFF_HARD),
    (15, 10, DIFF_EASY),
    (15, 10, DIFF_TRICKY),
    (15, 15, DIFF_EASY),
    (15, 15, DIFF_TRICKY),
    (15, 15, DIFF_HARD),
];

// Directions, as bits.
const R: u32 = 1;
const U: u32 = 2;
const L: u32 = 4;
const D: u32 = 8;
const ALLDIR: u32 = 15;

const LR: u32 = L | R;
const UD: u32 = U | D;
const LU: u32 = L | U;
const LD: u32 = L | D;
const RU: u32 = R | U;
const RD: u32 = R | D;

const NBITS: [i32; 16] = [0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4];

fn dx(d: u32) -> i32 {
    (d == R) as i32 - (d == L) as i32
}

fn dy(d: u32) -> i32 {
    (d == D) as i32 - (d == U) as i32
}

/// The opposite direction.
fn flip(d: u32) -> u32 {
    ((d << 2) | (d >> 2)) & 0xF
}

fn movechar(d: u32) -> char {
    match d {
        R => 'R',
        U => 'U',
        L => 'L',
        D => 'D',
        _ => '?',
    }
}

// What is known of a square.
/// A track passes through the square (so through two of its edges).
const S_TRACK: u32 = 1;
/// No track passes through the square.
const S_NOTRACK: u32 = 2;
const S_ERROR: u32 = 4;
const S_CLUE: u32 = 8;
const S_MARK: u32 = 16;

/// Where along the finished track the square is, for the flash.
const S_FLASH_SHIFT: u32 = 8;
const S_FLASH_MASK: u32 = 0xFF;
/// The edges of the square a track crosses.
const S_TRACK_SHIFT: u32 = 16;
/// The edges of the square no track crosses.
const S_NOTRACK_SHIFT: u32 = 20;

// What is known of an edge.
const E_TRACK: u32 = 1;
const E_NOTRACK: u32 = 2;

fn shift_of(eflag: u32) -> u32 {
    if eflag == E_TRACK {
        S_TRACK_SHIFT
    } else {
        S_NOTRACK_SHIFT
    }
}

#[derive(Clone)]
struct Numbers {
    /// The clues of the columns, then of the rows.
    numbers: Vec<i32>,
    /// The row the track enters on (at the left) and the column it leaves
    /// by (at the bottom).
    row_s: i32,
    col_s: i32,
}

#[derive(Clone)]
pub struct State {
    w: i32,
    h: i32,
    sflags: Vec<u32>,
    numbers: Rc<Numbers>,
    num_errors: Vec<i32>,
    completed: bool,
    used_solve: bool,
    impossible: bool,
}

impl State {
    fn blank(w: i32, h: i32) -> State {
        State {
            w,
            h,
            sflags: vec![0; (w * h) as usize],
            numbers: Rc::new(Numbers { numbers: vec![0; (w + h) as usize], row_s: -1, col_s: -1 }),
            num_errors: vec![0; (w + h) as usize],
            completed: false,
            used_solve: false,
            impossible: false,
        }
    }

    fn clear(&mut self) {
        self.sflags.fill(0);
        let numbers = Rc::make_mut(&mut self.numbers);
        numbers.numbers.fill(0);
        numbers.col_s = -1;
        numbers.row_s = -1;
        self.num_errors.fill(0);
        self.completed = false;
        self.used_solve = false;
        self.impossible = false;
    }

    fn at(&self, x: i32, y: i32) -> usize {
        (y * self.w + x) as usize
    }

    fn ingrid(&self, x: i32, y: i32) -> bool {
        x >= 0 && x < self.w && y >= 0 && y < self.h
    }

    /// The directions in which an edge flag is set round a square.
    fn e_dirs(&self, x: i32, y: i32, eflag: u32) -> u32 {
        (self.sflags[self.at(x, y)] >> shift_of(eflag)) & ALLDIR
    }

    /// As `e_dirs`, for a square by its index.
    fn e_dirs_at(&self, i: usize, eflag: u32) -> u32 {
        (self.sflags[i] >> shift_of(eflag)) & ALLDIR
    }

    fn e_count(&self, x: i32, y: i32, eflag: u32) -> i32 {
        NBITS[self.e_dirs(x, y, eflag) as usize]
    }

    fn e_count_at(&self, i: usize, eflag: u32) -> i32 {
        NBITS[self.e_dirs_at(i, eflag) as usize]
    }

    /// The flags set on one edge of a square.
    fn e_flags(&self, x: i32, y: i32, d: u32) -> u32 {
        let f = self.sflags[self.at(x, y)];
        (if f & (d << S_TRACK_SHIFT) != 0 { E_TRACK } else { 0 })
            | (if f & (d << S_NOTRACK_SHIFT) != 0 { E_NOTRACK } else { 0 })
    }

    /// The square on the other side of an edge, and the edge as seen
    /// from there.
    fn e_adj(&self, x: i32, y: i32, d: u32) -> Option<(usize, u32)> {
        if d == L && x > 0 {
            Some((self.at(x - 1, y), R))
        } else if d == R && x < self.w - 1 {
            Some((self.at(x + 1, y), L))
        } else if d == U && y > 0 {
            Some((self.at(x, y - 1), D))
        } else if d == D && y < self.h - 1 {
            Some((self.at(x, y + 1), U))
        } else {
            None
        }
    }

    fn e_set(&mut self, x: i32, y: i32, d: u32, eflag: u32) {
        let shift = shift_of(eflag);
        let i = self.at(x, y);
        self.sflags[i] |= d << shift;
        if let Some((a, ad)) = self.e_adj(x, y, d) {
            self.sflags[a] |= ad << shift;
        }
    }

    fn e_clear(&mut self, x: i32, y: i32, d: u32, eflag: u32) {
        let shift = shift_of(eflag);
        let i = self.at(x, y);
        self.sflags[i] &= !(d << shift);
        if let Some((a, ad)) = self.e_adj(x, y, d) {
            self.sflags[a] &= !(ad << shift);
        }
    }
}

// ----------------------------------------------------------------------
// Generation.

/// A direction the path can leave (x, y) by: off the bottom of the
/// board, or into a square it has not been through. 0 if there is none.
fn find_direction(state: &State, rs: &mut RandomState, x: i32, y: i32) -> u32 {
    let (w, h) = (state.w, state.h);
    let mut dirs = [U, D, L, R];
    rs.shuffle(&mut dirs);
    for d in dirs {
        let (nx, ny) = (x + dx(d), y + dy(d));
        if nx >= 0 && nx < w && ny == h {
            // Off the bottom of the board: the path is finished.
            return d;
        } else if !state.ingrid(nx, ny) || state.e_count(nx, ny, E_TRACK) > 0 {
            continue;
        }
        return d;
    }
    0
}

/// Lays a random path from the left side to the bottom, starting again
/// whenever it runs into a dead end.
fn lay_path(state: &mut State, rs: &mut RandomState) {
    let h = state.h;
    loop {
        state.clear();

        // A random way in, with a track across its left edge.
        let mut py = rs.upto(h as c_ulong) as i32;
        Rc::make_mut(&mut state.numbers).row_s = py;
        let mut px = 0;
        state.e_set(px, py, L, E_TRACK);

        let mut stuck = false;
        while state.ingrid(px, py) {
            let d = find_direction(state, rs, px, py);
            if d == 0 {
                stuck = true;
                break;
            }
            state.e_set(px, py, d, E_TRACK);
            px += dx(d);
            py += dy(d);
        }
        if stuck {
            continue;
        }
        debug_assert!(px >= 0 && px < state.w && py == h);
        Rc::make_mut(&mut state.numbers).col_s = px;
        return;
    }
}

/// Copies the flags of `state` into `ret`, with the clue at `flipcluei`
/// added or removed if that is not -1, and then forgets everything that
/// is not part of a clue.
fn copy_and_strip(state: &State, ret: &mut State, flipcluei: i32) {
    let (w, h) = (state.w, state.h);

    ret.sflags.copy_from_slice(&state.sflags);

    if flipcluei != -1 {
        ret.sflags[flipcluei as usize] ^= S_CLUE;
    }

    for i in 0..(w * h) as usize {
        if ret.sflags[i] & S_CLUE == 0 {
            ret.sflags[i] &= !(S_TRACK | S_NOTRACK | S_ERROR | S_MARK);
            let (x, y) = (i as i32 % w, i as i32 / w);
            for j in 0..4 {
                let f = 1u32 << j;
                let (xx, yy) = (x + dx(f), y + dy(f));
                // An edge is only forgotten if neither side of it is a
                // clue.
                if !state.ingrid(xx, yy) || ret.sflags[(yy * w + xx) as usize] & S_CLUE == 0 {
                    ret.e_clear(x, y, f, E_TRACK);
                    ret.e_clear(x, y, f, E_NOTRACK);
                }
            }
        }
    }
}

/// How many flags are set, to see whether one part-solved board has got
/// further than another.
fn solve_progress(state: &State) -> i32 {
    let mut progress = 0;
    for i in 0..state.sflags.len() {
        if state.sflags[i] & S_TRACK != 0 {
            progress += 1;
        }
        if state.sflags[i] & S_NOTRACK != 0 {
            progress += 1;
        }
        progress += state.e_count_at(i, E_TRACK);
        progress += state.e_count_at(i, E_NOTRACK);
    }
    progress
}

/// Whether a piece of track would show at the start of the game on a
/// square that is not a clue (one with two of its edges set by the clues
/// either side of it).
fn check_phantom_moves(state: &State) -> bool {
    (0..state.sflags.len()).any(|i| state.sflags[i] & S_CLUE == 0 && state.e_count_at(i, E_TRACK) > 1)
}

/// Adds clues to the laid path until the puzzle can be solved at the
/// difficulty asked for, and then takes away those it can do without.
/// Returns whether that worked; if not, the path is no good.
fn add_clues(state: &mut State, rs: &mut RandomState, diff: i32) -> bool {
    let (w, h) = (state.w, state.h);
    let wh = (w * h) as usize;
    let mut scratch = state.clone();

    // Clues are only worth adding where the track is.
    let mut positions: Vec<i32> =
        (0..wh).filter(|&i| state.e_dirs_at(i, E_TRACK) != 0).map(|i| i as i32).collect();
    let mut nedges_previous_solve = vec![0; wh];

    // Is the puzzle already too easy, or just right?
    copy_and_strip(state, &mut scratch, -1);
    let (sr, diff_used) = tracks_solve(&mut scratch, diff);
    if diff_used < diff {
        return false;
    }
    assert!(sr >= 0, "Generator should not have created impossible puzzle");
    if sr > 0 {
        return true;
    }
    let mut progress = solve_progress(&scratch);

    // Lay clues until the puzzle can be solved.
    rs.shuffle(&mut positions);
    let mut soluble = false;
    for &i in &positions {
        let iu = i as usize;
        if state.sflags[iu] & S_CLUE != 0 {
            continue; // the way in or out, perhaps
        }
        if nedges_previous_solve[iu] == 2 {
            continue; // both edges here are found without it
        }

        copy_and_strip(state, &mut scratch, i);
        if check_phantom_moves(&scratch) {
            continue;
        }

        let (sr, diff_used) = tracks_solve(&mut scratch, diff);
        if sr > 0 {
            if diff_used < diff {
                continue; // a clue here makes it too easy
            }
            state.sflags[iu] |= S_CLUE;
            soluble = true;
            break;
        }
        let now = solve_progress(&scratch);
        if now > progress {
            // The solver got further: keep the clue.
            progress = now;
            state.sflags[iu] |= S_CLUE;
            for (j, n) in nedges_previous_solve.iter_mut().enumerate() {
                *n = scratch.e_count_at(j, E_TRACK);
            }
        }
    }
    if !soluble {
        return false;
    }

    // Take away the clues the puzzle can be solved without.
    rs.shuffle(&mut positions);
    strip_clues(state, &mut scratch, &positions, diff);
    true
}

/// Takes away, in the order given, each clue the puzzle can still be
/// solved without.
fn strip_clues(state: &mut State, scratch: &mut State, positions: &[i32], diff: i32) {
    let (w, h) = (state.w, state.h);
    for &i in positions {
        let iu = i as usize;
        if state.sflags[iu] & S_CLUE == 0 {
            continue;
        }
        if (i % w == 0 && i / w == state.numbers.row_s) || (i / w == h - 1 && i % w == state.numbers.col_s) {
            continue; // the clues at the way in and out stay
        }

        copy_and_strip(state, scratch, i);
        if check_phantom_moves(scratch) {
            continue;
        }

        if tracks_solve(scratch, diff).0 > 0 {
            state.sflags[iu] &= !S_CLUE;
        }
    }
}

/// The description of a board whose clues are marked and whose numbers
/// are filled in.
fn encode_desc(state: &State) -> String {
    let (w, h) = (state.w, state.h);
    let mut desc: Vec<u8> = Vec::with_capacity((w * h) as usize + (w + h) as usize * 4);
    for i in 0..(w * h) as usize {
        if state.sflags[i] & S_CLUE == 0 {
            match desc.last_mut() {
                Some(last) if (b'a'..=b'y').contains(last) => *last += 1,
                _ => desc.push(b'a'),
            }
        } else {
            let f = state.e_dirs_at(i, E_TRACK) as u8;
            desc.push(if f < 10 { b'0' + f } else { b'A' + (f - 10) });
        }
    }
    let mut desc = String::from_utf8(desc).expect("ASCII");
    for x in 0..w {
        let s = if x == state.numbers.col_s { "S" } else { "" };
        let _ = write!(desc, ",{s}{}", state.numbers.numbers[x as usize]);
    }
    for y in 0..h {
        let s = if y == state.numbers.row_s { "S" } else { "" };
        let _ = write!(desc, ",{s}{}", state.numbers.numbers[(y + w) as usize]);
    }
    desc
}

/// Marks the squares of a laid path and its two end clues, and counts
/// the rows and columns. Returns whether the numbers will do: none is
/// zero, and (if asked) no two neighbours are both 1.
fn number_path(state: &mut State, single_ones: bool) -> bool {
    let (w, h) = (state.w, state.h);
    let (row_s, col_s) = (state.numbers.row_s, state.numbers.col_s);
    for x in 0..w {
        for y in 0..h {
            let i = state.at(x, y);
            if state.e_count_at(i, E_TRACK) > 0 {
                state.sflags[i] |= S_TRACK;
            }
            if (x == 0 && y == row_s) || (y == h - 1 && x == col_s) {
                state.sflags[i] |= S_CLUE;
            }
        }
    }

    let mut numbers = vec![0; (w + h) as usize];
    for x in 0..w {
        for y in 0..h {
            if state.sflags[state.at(x, y)] & S_TRACK != 0 {
                numbers[x as usize] += 1;
                numbers[(y + w) as usize] += 1;
            }
        }
    }
    let ok = !numbers.contains(&0) && {
        !single_ones || {
            // (No 1 is allowed at the way in or the way out either.)
            let mut last_was_one = true;
            let mut ok = true;
            for &n in &numbers {
                let is_one = n == 1;
                if is_one && last_was_one {
                    ok = false;
                    break;
                }
                last_was_one = is_one;
            }
            ok && numbers[(w + h - 1) as usize] != 1
        }
    };
    Rc::make_mut(&mut state.numbers).numbers = numbers;
    ok
}

// ----------------------------------------------------------------------
// Paths for large boards.
//
// The C lays a path by a random walk that starts again whenever it is
// stuck, and again until the path happens to pass through every row and
// column. The number of walks that takes grows very quickly with the
// board: a few hundred at 20x20, about a hundred thousand at 40x40. So
// a large board has its path made another way (see `docs/RUST_PORT.md`):
// a route through some random points of the board, each stretch of it a
// random walk with its loops taken out, which is then lengthened and
// stirred by small local changes until it is as dense as the C's paths
// are.

/// A small generator for the inner loops of the path maker, seeded from
/// the game's own.
struct Quick(u64);

impl Quick {
    fn new(rs: &mut RandomState) -> Quick {
        let mut seed = 0u64;
        for _ in 0..4 {
            seed = (seed << 16) | u64::from(rs.bits(16) as u32);
        }
        Quick(seed | 1)
    }

    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    /// A number in `0..n`.
    fn upto(&mut self, n: u32) -> u32 {
        (((self.next() >> 32) * n as u64) >> 32) as u32
    }
}

/// Whether `to` can be reached from `from` through squares that are not
/// blocked (`from` itself may be).
fn reachable(
    w: i32,
    h: i32,
    blocked: &[bool],
    from: i32,
    to: i32,
    queue: &mut Vec<i32>,
    seen: &mut [u32],
    stamp: u32,
) -> bool {
    queue.clear();
    queue.push(from);
    seen[from as usize] = stamp;
    let mut head = 0;
    while head < queue.len() {
        let c = queue[head];
        head += 1;
        if c == to {
            return true;
        }
        let (x, y) = (c % w, c / w);
        for d in [R, U, L, D] {
            let (nx, ny) = (x + dx(d), y + dy(d));
            if nx < 0 || nx >= w || ny < 0 || ny >= h {
                continue;
            }
            let n = ny * w + nx;
            if !blocked[n as usize] && seen[n as usize] != stamp {
                seen[n as usize] = stamp;
                queue.push(n);
            }
        }
    }
    false
}

/// A route from the way in to the way out by way of some random
/// squares: the squares in order, or `None` if it did not work out.
fn lay_route(w: i32, h: i32, row_s: i32, col_s: i32, q: &mut Quick) -> Option<Vec<i32>> {
    let wh = (w * h) as usize;
    let entry = row_s * w;
    let exit = (h - 1) * w + col_s;
    let mut blocked = vec![false; wh];
    let mut path = vec![entry];
    blocked[entry as usize] = true;
    // The way out is kept clear until the route is ready to end there.
    blocked[exit as usize] = true;

    let mut queue = Vec::with_capacity(wh);
    let mut seen = vec![0u32; wh];
    let mut stamp = 0;
    let mut pos = vec![-1i32; wh];
    let mut walk: Vec<i32> = Vec::new();

    // The first four are one on each side of the board, so that the
    // route has something in every row and column.
    let mut sides = [0, 1, 2, 3];
    for i in (1..4).rev() {
        sides.swap(i, q.upto(i as u32 + 1) as usize);
    }
    let waypoints = (w + h) / 8 + 4;
    for k in 0..=waypoints {
        let target = if k == waypoints {
            exit
        } else if k < 4 {
            let mut pick = -1;
            for _ in 0..8 {
                let c = match sides[k as usize] {
                    0 => q.upto(w as u32) as i32,
                    1 => (h - 1) * w + q.upto(w as u32) as i32,
                    2 => q.upto(h as u32) as i32 * w,
                    _ => q.upto(h as u32) as i32 * w + w - 1,
                };
                if !blocked[c as usize] {
                    pick = c;
                    break;
                }
            }
            if pick < 0 {
                continue;
            }
            pick
        } else {
            q.upto(wh as u32) as i32
        };
        if target == exit {
            if k != waypoints {
                continue;
            }
            blocked[exit as usize] = false;
        }
        if blocked[target as usize] {
            continue;
        }
        let cur = *path.last().expect("the way in");
        stamp += 1;
        if !reachable(w, h, &blocked, cur, target, &mut queue, &mut seen, stamp) {
            if target == exit {
                return None;
            }
            continue;
        }

        for _attempt in 0..3 {
            // A random walk from the end of the route to the target,
            // with its loops taken out as they are made.
            walk.clear();
            let mut c = cur;
            while c != target {
                let d = 1u32 << q.upto(4);
                let (nx, ny) = (c % w + dx(d), c / w + dy(d));
                if nx < 0 || nx >= w || ny < 0 || ny >= h {
                    continue;
                }
                let n = ny * w + nx;
                if n == cur {
                    // Back at the start (perhaps from a dead end).
                    for &gone in &walk {
                        pos[gone as usize] = -1;
                    }
                    walk.clear();
                    c = n;
                    continue;
                }
                if blocked[n as usize] {
                    continue;
                }
                let at = pos[n as usize];
                if at >= 0 {
                    for &gone in &walk[at as usize + 1..] {
                        pos[gone as usize] = -1;
                    }
                    walk.truncate(at as usize + 1);
                } else {
                    pos[n as usize] = walk.len() as i32;
                    walk.push(n);
                }
                c = n;
            }
            for &c in &walk {
                pos[c as usize] = -1;
                blocked[c as usize] = true;
            }
            stamp += 1;
            if target == exit || reachable(w, h, &blocked, target, exit, &mut queue, &mut seen, stamp) || {
                // (The way out is blocked for now, so look for a way to
                // a square beside it.)
                blocked[exit as usize] = false;
                stamp += 1;
                let ok = reachable(w, h, &blocked, target, exit, &mut queue, &mut seen, stamp);
                blocked[exit as usize] = true;
                ok
            } {
                path.extend_from_slice(&walk);
                break;
            }
            // That cut the way out off: take it back.
            for &c in &walk {
                blocked[c as usize] = false;
            }
        }
    }
    (*path.last().expect("the way in") == exit).then_some(path)
}

/// A path as a list that can be changed in the middle: each square's
/// neighbours along the path, and the squares in no particular order.
struct Chain {
    w: i32,
    h: i32,
    next: Vec<i32>,
    prev: Vec<i32>,
    cells: Vec<i32>,
    /// Where each square is in `cells`, or -1 if it is not on the path.
    slot: Vec<i32>,
}

impl Chain {
    fn new(w: i32, h: i32, path: &[i32]) -> Chain {
        let wh = (w * h) as usize;
        let mut chain =
            Chain { w, h, next: vec![-1; wh], prev: vec![-1; wh], cells: Vec::new(), slot: vec![-1; wh] };
        for (k, &c) in path.iter().enumerate() {
            chain.add(c);
            if k > 0 {
                chain.prev[c as usize] = path[k - 1];
                chain.next[path[k - 1] as usize] = c;
            }
        }
        chain
    }

    fn add(&mut self, c: i32) {
        self.slot[c as usize] = self.cells.len() as i32;
        self.cells.push(c);
    }

    fn remove(&mut self, c: i32) {
        let at = self.slot[c as usize] as usize;
        let last = self.cells.pop().expect("a square");
        if last != c {
            self.cells[at] = last;
            self.slot[last as usize] = at as i32;
        }
        self.slot[c as usize] = -1;
        self.next[c as usize] = -1;
        self.prev[c as usize] = -1;
    }

    fn link(&mut self, a: i32, b: i32) {
        self.next[a as usize] = b;
        self.prev[b as usize] = a;
    }

    /// Tries one small change at a random place: pushing a step of the
    /// path out sideways into two free squares (two squares longer),
    /// pulling such a detour back in (two shorter), or moving a corner
    /// across to the opposite corner of its square (the same length).
    /// `grow` and `shrink` say whether the first two are wanted.
    fn stir(&mut self, q: &mut Quick, grow: bool, shrink: bool) {
        let (w, h) = (self.w, self.h);
        let a = self.cells[q.upto(self.cells.len() as u32) as usize];
        let b = self.next[a as usize];
        if b < 0 {
            return;
        }
        // The squares beside the step, on one side of it.
        let (ax, ay) = (a % w, a / w);
        let (sx, sy) = if (b - a).abs() == 1 { (0, 1) } else { (1, 0) };
        let sign = if q.upto(2) == 0 { 1 } else { -1 };
        let (px, py) = (ax + sx * sign, ay + sy * sign);
        if px < 0 || px >= w || py < 0 || py >= h {
            return;
        }
        let a2 = py * w + px;
        let b2 = a2 + (b - a);
        let (a_on, b_on) = (self.slot[a2 as usize] >= 0, self.slot[b2 as usize] >= 0);

        if !a_on && !b_on {
            if grow {
                self.add(a2);
                self.add(b2);
                self.link(a, a2);
                self.link(a2, b2);
                self.link(b2, b);
            }
        } else if a_on && b_on {
            if shrink && self.prev[a as usize] == a2 && self.next[b as usize] == b2 {
                self.remove(a);
                self.remove(b);
                self.link(a2, b2);
            }
        } else if a_on {
            if self.prev[a as usize] == a2 {
                self.remove(a);
                self.add(b2);
                self.link(a2, b2);
                self.link(b2, b);
            }
        } else if self.next[b as usize] == b2 {
            self.remove(b);
            self.add(a2);
            self.link(a, a2);
            self.link(a2, b2);
        }
    }

    /// Pushes the step that leaves `a` out to one side, if there is
    /// room for it.
    fn grow_at(&mut self, a: i32, sign: i32) -> bool {
        let (w, h) = (self.w, self.h);
        let b = self.next[a as usize];
        if b < 0 {
            return false;
        }
        let (sx, sy) = if (b - a).abs() == 1 { (0, 1) } else { (1, 0) };
        let (px, py) = (a % w + sx * sign, a / w + sy * sign);
        if px < 0 || px >= w || py < 0 || py >= h {
            return false;
        }
        let a2 = py * w + px;
        let b2 = a2 + (b - a);
        if self.slot[a2 as usize] >= 0 || self.slot[b2 as usize] >= 0 {
            return false;
        }
        self.add(a2);
        self.add(b2);
        self.link(a, a2);
        self.link(a2, b2);
        self.link(b2, b);
        true
    }

    /// Lengthens the path where a row or column has none of it, or has
    /// one square of it where one is not allowed: what `number_path`
    /// turns a path down for. Returns whether anything was found to
    /// mend.
    fn mend(&mut self, q: &mut Quick, single_ones: bool) -> bool {
        let (w, h) = (self.w, self.h);
        let mut numbers = vec![0; (w + h) as usize];
        for &c in &self.cells {
            numbers[(c % w) as usize] += 1;
            numbers[(w + c / w) as usize] += 1;
        }
        let last = (w + h - 1) as usize;
        let mut found = false;
        for k in 0..=last {
            // (The numbers are not kept up as the path changes: a line
            // mended already by its neighbour is only made longer.)
            let alone = numbers[k] == 1
                && single_ones
                && (k == 0 || k == last || numbers[k - 1] == 1 || numbers[k + 1] == 1);
            if numbers[k] != 0 && !alone {
                continue;
            }
            found = true;
            // The squares of the line, or of the one beside it that has
            // some path to bring over, and the step between two squares
            // along it.
            let (start, step, n, across) =
                if k < w as usize { (k as i32, w, h, 1) } else { ((k as i32 - w) * w, 1, w, w) };
            let first = q.upto(n as u32) as i32;
            if alone {
                // Its one square, and a step to or from it that leaves
                // the line: pushed sideways, that is two squares here.
                for j in 0..n {
                    let c = start + step * j;
                    if self.slot[c as usize] < 0 {
                        continue;
                    }
                    let sign = if q.upto(2) == 0 { 1 } else { -1 };
                    for a in [c, self.prev[c as usize]] {
                        if a >= 0
                            && (self.next[a as usize] - a).abs() == across
                            && (self.grow_at(a, sign) || self.grow_at(a, -sign))
                        {
                            break;
                        }
                    }
                }
            } else {
                for (beside, sign) in [(-1, 1), (1, -1)] {
                    let line = if k < w as usize { k as i32 + beside } else { k as i32 - w + beside };
                    if line < 0 || line >= (if k < w as usize { w } else { h }) {
                        continue;
                    }
                    let mut done = false;
                    for j in 0..n {
                        let a = start + beside * across + step * ((first + j) % n);
                        if self.slot[a as usize] >= 0
                            && self.next[a as usize] >= 0
                            && (self.next[a as usize] - a).abs() == step
                            && self.grow_at(a, sign)
                        {
                            done = true;
                            break;
                        }
                    }
                    if done {
                        break;
                    }
                }
            }
        }
        found
    }
}

/// Lays a path on a large board. Returns whether its numbers will do.
fn lay_large_path(state: &mut State, q: &mut Quick, single_ones: bool) -> bool {
    let (w, h) = (state.w, state.h);
    let wh = w * h;

    let (row_s, col_s, route) = loop {
        let (row_s, col_s) = (q.upto(h as u32) as i32, q.upto(w as u32) as i32);
        if row_s == h - 1 && col_s == 0 {
            continue; // in and straight out again
        }
        if let Some(route) = lay_route(w, h, row_s, col_s, q) {
            break (row_s, col_s, route);
        }
    };
    let mut chain = Chain::new(w, h, &route);

    // Between about a quarter and a third of the board, as the C's
    // paths are on the largest boards it can manage.
    let target = (wh as i64 * (24 + q.upto(13) as i64) / 100) as usize;
    let mut tries = 0u64;
    while chain.cells.len() < target && tries < wh as u64 * 400 {
        let shrink = q.upto(8) == 0;
        chain.stir(q, true, shrink);
        tries += 1;
    }

    for _ in 0..40 {
        // Stir it about at that length.
        for _ in 0..chain.cells.len() * 20 {
            let short = chain.cells.len() < target;
            let chance = q.upto(4) == 0;
            chain.stir(q, short, !short || chance);
        }
        for _ in 0..4 {
            if !chain.mend(q, single_ones) {
                break;
            }
        }

        state.clear();
        {
            let numbers = Rc::make_mut(&mut state.numbers);
            numbers.row_s = row_s;
            numbers.col_s = col_s;
        }
        let mut c = row_s * w;
        state.e_set(0, row_s, L, E_TRACK);
        loop {
            let n = chain.next[c as usize];
            let (x, y) = (c % w, c / w);
            if n < 0 {
                state.e_set(x, y, D, E_TRACK);
                break;
            }
            let d = if n == c + 1 {
                R
            } else if n == c - 1 {
                L
            } else if n == c + w {
                D
            } else {
                U
            };
            state.e_set(x, y, d, E_TRACK);
            c = n;
        }
        if number_path(state, single_ones) {
            return true;
        }
    }
    false
}

// The C tries each clue by solving the whole puzzle again from the
// start, with a solver that goes over the whole board for every step it
// takes. That is too slow by far for a large board, so the clues of one
// are chosen with the solver below. It makes the same deductions, but
// only looks again at what has changed, and it carries on from where it
// was when a clue is added. The puzzle it arrives at is then checked
// with the solver proper.

const EASY_BIT: u8 = 1;
const TRICKY_BIT: u8 = 2;
const HARD_BIT: u8 = 4;

#[derive(Clone)]
struct Fast {
    w: i32,
    h: i32,
    numbers: Rc<Numbers>,
    /// The flags of the squares, as in a [`State`].
    f: Vec<u32>,
    /// The squares whose flags have changed since they were looked at.
    queue: Vec<u32>,
    queued: Vec<bool>,
    /// For each column and then each row, the kinds of rule that have
    /// not looked at it since it changed.
    line_dirty: Vec<u8>,
    /// For each column and row: the squares known to have a track, those
    /// known to have none, and those with both their edges known.
    ntrack: Vec<i32>,
    nnotrack: Vec<i32>,
    n2: Vec<i32>,
    /// For each column and row, the squares with one edge known to have
    /// a track, that edge lying along the column or row: its loose ends.
    nloose: Vec<i32>,
    /// How the pieces of track are joined up.
    dsf: Dsf,
    /// Whether a track has been found since the rule about loops last
    /// looked (nothing else gives it more to find).
    loop_dirty: bool,
    /// The edges, each as its upper or left square and a direction,
    /// that lie between two squares known to have a track and were not
    /// themselves known when last looked at.
    between: Vec<(u32, u32)>,
    /// The squares an edge of which has become known since the search
    /// for bridges last went by.
    stale: Vec<u32>,
    is_stale: Vec<bool>,
    /// The squares known to have a track.
    tracks: i32,
    impossible: bool,
}

/// The working space of the search for bridges, kept from one search to
/// the next.
struct Search {
    /// When each square was reached, and the earliest square that can
    /// be reached from it or below it without going back up the tree.
    /// Times run on from one search to the next.
    disc: Vec<u64>,
    low: Vec<u64>,
    /// Whether an odd number of track edges are known at the squares
    /// from each square down.
    odd: Vec<bool>,
    parent: Vec<u32>,
    stack: Vec<(u32, u8)>,
    found: Vec<(u32, u32, bool)>,
    time: u64,
}

impl Search {
    fn new(wh: usize) -> Search {
        Search {
            disc: vec![0; wh],
            low: vec![0; wh],
            odd: vec![false; wh],
            parent: vec![u32::MAX; wh],
            stack: Vec::new(),
            found: Vec::new(),
            time: 0,
        }
    }
}

impl Board for Fast {
    fn width(&self) -> i32 {
        self.w
    }

    fn sf(&self, i: usize) -> u32 {
        self.f[i]
    }

    fn number(&self, k: i32) -> i32 {
        self.numbers.numbers[k as usize]
    }

    fn set_mark(&mut self, i: usize, on: bool) {
        if on {
            self.f[i] |= S_MARK;
        } else {
            self.f[i] &= !S_MARK;
        }
    }

    fn set_sflag(&mut self, x: i32, y: i32, f: u32) -> i32 {
        self.set_s((y * self.w + x) as usize, f) as i32
    }

    fn set_eflag(&mut self, x: i32, y: i32, d: u32, f: u32) -> i32 {
        self.set_e((y * self.w + x) as usize, d, f) as i32
    }

    fn set_impossible(&mut self) {
        self.impossible = true;
    }
}

impl Fast {
    fn new(state: &State) -> Fast {
        let (w, h) = (state.w, state.h);
        let wh = (w * h) as usize;
        let lines = (w + h) as usize;
        Fast {
            w,
            h,
            numbers: state.numbers.clone(),
            f: vec![0; wh],
            queue: Vec::new(),
            queued: vec![false; wh],
            line_dirty: vec![0; lines],
            ntrack: vec![0; lines],
            nnotrack: vec![0; lines],
            n2: vec![0; lines],
            nloose: vec![0; lines],
            dsf: Dsf::new(wh),
            loop_dirty: true,
            between: Vec::new(),
            stale: Vec::new(),
            is_stale: vec![false; wh],
            tracks: 0,
            impossible: false,
        }
    }

    /// Becomes a copy of `other`, without allocating.
    fn copy_from(&mut self, other: &Fast) {
        self.f.clone_from(&other.f);
        self.queue.clone_from(&other.queue);
        self.queued.clone_from(&other.queued);
        self.line_dirty.clone_from(&other.line_dirty);
        self.ntrack.clone_from(&other.ntrack);
        self.nnotrack.clone_from(&other.nnotrack);
        self.n2.clone_from(&other.n2);
        self.nloose.clone_from(&other.nloose);
        self.dsf.copy_from(&other.dsf);
        self.loop_dirty = other.loop_dirty;
        self.between.clone_from(&other.between);
        self.stale.clone_from(&other.stale);
        self.is_stale.clone_from(&other.is_stale);
        self.tracks = other.tracks;
        self.impossible = other.impossible;
    }

    /// Starts again with the clues of `state` and nothing else.
    fn load(&mut self, state: &State) {
        let (w, h) = (self.w, self.h);
        self.f.fill(0);
        self.queue.clear();
        self.queued.fill(false);
        self.line_dirty.fill(EASY_BIT | TRICKY_BIT | HARD_BIT);
        self.ntrack.fill(0);
        self.nnotrack.fill(0);
        self.n2.fill(0);
        self.nloose.fill(0);
        self.dsf.reinit();
        self.loop_dirty = true;
        self.between.clear();
        self.stale.clear();
        self.is_stale.fill(false);
        self.tracks = 0;
        self.impossible = false;

        for i in 0..state.sflags.len() {
            let sf = state.sflags[i];
            if sf == 0 {
                continue;
            }
            self.f[i] |= sf & S_CLUE;
            for flag in [S_TRACK, S_NOTRACK] {
                if sf & flag != 0 {
                    self.set_s(i, flag);
                }
            }
            for flag in [E_TRACK, E_NOTRACK] {
                let dirs = state.e_dirs_at(i, flag);
                for k in 0..4 {
                    if dirs & (1 << k) != 0 {
                        self.set_e(i, 1 << k, flag);
                    }
                }
            }
        }

        // No track crosses the outside of the board (but at the ends).
        for x in 0..w {
            self.discount((x) as usize, U);
            self.discount(((h - 1) * w + x) as usize, D);
        }
        for y in 0..h {
            self.discount((y * w) as usize, L);
            self.discount((y * w + w - 1) as usize, R);
        }
    }

    fn discount(&mut self, i: usize, d: u32) {
        if self.dirs(i, E_TRACK) & d == 0 {
            self.set_e(i, d, E_NOTRACK);
        }
    }

    /// Makes a square a clue, given the edges its track crosses.
    fn add_clue(&mut self, i: usize, dirs: u32) {
        self.f[i] |= S_CLUE;
        self.set_s(i, S_TRACK);
        for k in 0..4 {
            if dirs & (1 << k) != 0 {
                self.set_e(i, 1 << k, E_TRACK);
            }
        }
    }

    fn touch(&mut self, i: usize) {
        if !self.queued[i] {
            self.queued[i] = true;
            self.queue.push(i as u32);
        }
        let (x, y) = (i as i32 % self.w, i as i32 / self.w);
        self.line_dirty[x as usize] = EASY_BIT | TRICKY_BIT | HARD_BIT;
        self.line_dirty[(self.w + y) as usize] = EASY_BIT | TRICKY_BIT | HARD_BIT;
    }

    fn set_s(&mut self, i: usize, flag: u32) -> bool {
        if self.f[i] & flag != 0 {
            return false;
        }
        if self.f[i] & (if flag == S_TRACK { S_NOTRACK } else { S_TRACK }) != 0 {
            self.impossible = true;
            return true;
        }
        self.f[i] |= flag;
        let col = (i as i32 % self.w) as usize;
        let row = (self.w + i as i32 / self.w) as usize;
        if flag == S_TRACK {
            self.ntrack[col] += 1;
            self.ntrack[row] += 1;
            self.tracks += 1;
            self.loop_dirty = true;
            // The edges to its neighbours with tracks are ones the rule
            // about loops must look at.
            let (x, y) = (col as i32, i as i32 / self.w);
            let (w, wu) = (self.w, self.w as usize);
            for (there, j, from, d) in [
                (x + 1 < w, i + 1, i, R),
                (x > 0, i.wrapping_sub(1), i.wrapping_sub(1), R),
                (y + 1 < self.h, i + wu, i, D),
                (y > 0, i.wrapping_sub(wu), i.wrapping_sub(wu), D),
            ] {
                if there && self.f[j] & S_TRACK != 0 {
                    self.between.push((from as u32, d));
                }
            }
        } else {
            self.nnotrack[col] += 1;
            self.nnotrack[row] += 1;
        }
        self.touch(i);
        true
    }

    fn set_e(&mut self, i: usize, d: u32, flag: u32) -> bool {
        if self.f[i] & (d << shift_of(flag)) != 0 {
            return false;
        }
        if self.f[i] & (d << shift_of(flag ^ (E_TRACK | E_NOTRACK))) != 0 {
            self.impossible = true;
            return true;
        }
        self.mark_e(i, d, flag);
        let (x, y) = (i as i32 % self.w + dx(d), i as i32 / self.w + dy(d));
        if x >= 0 && x < self.w && y >= 0 && y < self.h {
            let j = (y * self.w + x) as usize;
            self.mark_e(j, flip(d), flag);
            if flag == E_TRACK {
                self.dsf.merge(i, j);
            }
        }
        true
    }

    fn mark_e(&mut self, i: usize, d: u32, flag: u32) {
        self.f[i] |= d << shift_of(flag);
        if !self.is_stale[i] {
            self.is_stale[i] = true;
            self.stale.push(i as u32);
        }
        if flag == E_TRACK {
            let col = (i as i32 % self.w) as usize;
            let row = (self.w + i as i32 / self.w) as usize;
            // The line a single edge lies along: the column for an edge
            // up or down, the row for one to the side.
            let along = |d: u32| if d & (U | D) != 0 { col } else { row };
            let dirs = self.dirs(i, E_TRACK);
            self.loop_dirty = true;
            match NBITS[dirs as usize] {
                1 => self.nloose[along(d)] += 1,
                2 => {
                    self.nloose[along(dirs & !d)] -= 1;
                    self.n2[col] += 1;
                    self.n2[row] += 1;
                }
                3 => {
                    self.n2[col] -= 1;
                    self.n2[row] -= 1;
                    self.impossible = true;
                }
                _ => {}
            }
        }
        self.touch(i);
    }

    /// The rules of `solve_update_flags`, for one square.
    fn update(&mut self, i: usize) {
        if self.f[i] & S_NOTRACK != 0 {
            for k in 0..4 {
                self.set_e(i, 1 << k, E_NOTRACK);
            }
        }
        if self.count(i, E_NOTRACK) >= 3 {
            self.set_s(i, S_NOTRACK);
        }
        if self.count(i, E_TRACK) > 0 {
            self.set_s(i, S_TRACK);
        }
        for (have, give) in [(E_NOTRACK, E_TRACK), (E_TRACK, E_NOTRACK)] {
            if self.f[i] & S_TRACK != 0 && self.count(i, have) == 2 && self.count(i, give) < 2 {
                let unknown = ALLDIR & !self.dirs(i, E_TRACK) & !self.dirs(i, E_NOTRACK);
                for k in 0..4 {
                    if unknown & (1 << k) != 0 {
                        self.set_e(i, 1 << k, give);
                    }
                }
            }
        }
    }

    /// Where a column or row starts, the step between its squares, and
    /// how many it has.
    fn line_of(&self, k: usize) -> (i32, i32, i32) {
        let k = k as i32;
        if k < self.w {
            (k, self.w, self.h)
        } else {
            ((k - self.w) * self.w, 1, self.w)
        }
    }

    /// The rules about single squares and the counts of rows and
    /// columns, until they have no more to say.
    fn local(&mut self) {
        loop {
            while let Some(i) = self.queue.pop() {
                self.queued[i as usize] = false;
                self.update(i as usize);
                if self.impossible {
                    return;
                }
            }
            for k in 0..self.line_dirty.len() {
                if self.line_dirty[k] & EASY_BIT == 0 {
                    continue;
                }
                self.line_dirty[k] &= !EASY_BIT;
                let (si, id, n) = self.line_of(k);
                let target = self.numbers.numbers[k];
                // (Only if that would leave something to fill in.)
                if (self.ntrack[k] == target || self.nnotrack[k] == n.wrapping_sub(target))
                    && self.ntrack[k] + self.nnotrack[k] < n
                {
                    solve_count_clues_sub(self, si, id, n, target);
                }
            }
            if self.queue.is_empty() {
                return;
            }
        }
    }

    /// The rule of `solve_check_loop`: no edge may close a loop, nor
    /// join the two ends before everything else is joined on.
    fn check_loop(&mut self) -> bool {
        if !self.loop_dirty {
            return false;
        }
        self.loop_dirty = false;
        let (w, h) = (self.w, self.h);
        let startc = self.dsf.canonify((self.numbers.row_s * w) as usize);
        let endc = self.dsf.canonify(((h - 1) * w + self.numbers.col_s) as usize);

        // Every piece of track of more than one square is made of
        // squares known to have a track.
        let mut attached = 0;
        for c in if startc == endc { vec![startc] } else { vec![startc, endc] } {
            let size = self.dsf.size(c);
            attached += if size > 1 { size } else { (self.f[c] & S_TRACK != 0) as usize };
        }
        let early = self.tracks as usize != attached
            || (0..self.ntrack.len()).any(|k| self.ntrack[k] < self.numbers.numbers[k]);

        let mut did = false;
        let mut between = core::mem::take(&mut self.between);
        between.retain(|&(i, d)| {
            let i = i as usize;
            if (self.dirs(i, E_TRACK) | self.dirs(i, E_NOTRACK)) & d != 0 {
                return false; // known by now
            }
            let j = if d == R { i + 1 } else { i + w as usize };
            let (ic, jc) = (self.dsf.canonify(i), self.dsf.canonify(j));
            if ic == jc || (early && ((ic == startc && jc == endc) || (ic == endc && jc == startc))) {
                did |= self.set_e(i, d, E_NOTRACK);
                return false;
            }
            true
        });
        // (Nothing was added to the list meanwhile: no square gained a
        // track.)
        debug_assert!(self.between.is_empty());
        self.between = between;
        did
    }

    /// The rules of the Tricky level, on the rows and columns that have
    /// changed since they last looked.
    fn tricky(&mut self) -> bool {
        let mut did = 0;
        for k in 0..self.line_dirty.len() {
            if self.line_dirty[k] & TRICKY_BIT == 0 {
                continue;
            }
            self.line_dirty[k] &= !TRICKY_BIT;
            let (si, id, n) = self.line_of(k);
            let target = self.numbers.numbers[k];
            let (perpf, dir) = if (k as i32) < self.w { (R | L, D) } else { (U | D, R) };
            // Each rule is only worth its walk along the line when the
            // counts kept for the line allow it to find anything.
            let (ntrack, n2, nloose) = (self.ntrack[k], self.n2[k], self.nloose[k]);
            if n - n2 == 1 && ntrack == target - 1 {
                did += solve_check_single_sub(self, si, id, n, target, perpf);
            }
            if nloose > 0 && (nloose >= target - n2 || (nloose == 1 && target - n2 == 2)) {
                did += solve_check_loose_sub(self, si, id, n, target, perpf);
            }
            if target - ntrack == 1 {
                did += solve_check_neighbours_line(self, si, id, n, k as i32, dir, false);
            }
        }
        did > 0
    }

    /// The harder rule about neighbours, likewise.
    fn hard(&mut self) -> bool {
        let mut did = 0;
        for k in 0..self.line_dirty.len() {
            if self.line_dirty[k] & HARD_BIT == 0 {
                continue;
            }
            self.line_dirty[k] &= !HARD_BIT;
            let (si, id, n) = self.line_of(k);
            let dir = if (k as i32) < self.w { D } else { R };
            let target = self.numbers.numbers[k];
            if target - self.ntrack[k] == 1 || n - target - self.nnotrack[k] == 1 {
                did += solve_check_neighbours_line(self, si, id, n, k as i32, dir, true);
            }
        }
        did > 0
    }

    /// The rule of `solve_check_bridge_parity`, for every bridge at
    /// once: one search finds the bridges of the graph of unknown
    /// edges, and for each whether the track crosses the rest of the
    /// boundary of what lies beyond it an odd number of times.
    ///
    /// Once its bridges are filled in, a connected part of that graph
    /// has none until one of its edges becomes known. So the search
    /// only goes where an edge has changed since the last one.
    fn bridges(&mut self, search: &mut Search) -> bool {
        let w = self.w;
        let Search { disc, low, odd, parent, stack, found, time } = search;
        let base = *time;
        found.clear();

        for at in 0..self.stale.len() {
            let root = self.stale[at] as usize;
            self.is_stale[root] = false;
            if disc[root] > base {
                continue;
            }
            parent[root] = u32::MAX;
            stack.push((root as u32, 0));
            while let Some(&(v, k)) = stack.last() {
                let vu = v as usize;
                if k == 0 {
                    *time += 1;
                    disc[vu] = *time;
                    low[vu] = *time;
                    odd[vu] = self.count(vu, E_TRACK) & 1 == 1;
                }
                if k < 4 {
                    stack.last_mut().expect("a square").1 = k + 1;
                    let d = 1u32 << k;
                    if (self.dirs(vu, E_TRACK) | self.dirs(vu, E_NOTRACK)) & d != 0 {
                        continue;
                    }
                    let (x, y) = (v as i32 % w + dx(d), v as i32 / w + dy(d));
                    if x < 0 || x >= w || y < 0 || y >= self.h {
                        continue;
                    }
                    let u = (y * w + x) as usize;
                    if disc[u] <= base {
                        parent[u] = v;
                        stack.push((u as u32, 0));
                    } else if u as u32 != parent[vu] {
                        low[vu] = low[vu].min(disc[u]);
                    }
                } else {
                    stack.pop();
                    let p = parent[vu];
                    if p != u32::MAX {
                        let pu = p as usize;
                        low[pu] = low[pu].min(low[vu]);
                        odd[pu] ^= odd[vu];
                        if low[vu] > disc[pu] {
                            found.push((p, v, odd[vu]));
                        }
                    }
                }
            }
        }
        self.stale.clear();

        for &(p, v, odd) in found.iter() {
            let d = match v as i32 - p as i32 {
                1 => R,
                -1 => L,
                n if n > 0 => D,
                _ => U,
            };
            self.set_e(p as usize, d, if odd { E_TRACK } else { E_NOTRACK });
        }
        !found.is_empty()
    }

    /// Solves as far as the deductions up to `diff` go.
    fn run(&mut self, diff: i32, search: &mut Search) {
        loop {
            self.local();
            if self.impossible {
                return;
            }
            if self.check_loop() {
                continue;
            }
            if diff >= DIFF_TRICKY && self.tricky() {
                continue;
            }
            if diff >= DIFF_HARD && (self.hard() || self.bridges(search)) {
                continue;
            }
            return;
        }
    }

    /// Whether every row and column has all its track.
    fn solved(&self) -> bool {
        !self.impossible && (0..self.n2.len()).all(|k| self.n2[k] == self.numbers.numbers[k])
    }
}

/// What the choosing of clues for a large board works with.
struct Chooser<'a> {
    state: &'a mut State,
    diff: i32,
    search: Search,
    /// A solver for each depth of the taking away of clues.
    pool: Vec<Fast>,
}

impl Chooser<'_> {
    /// The squares either side of a square along the track.
    fn beside(&self, i: usize) -> impl Iterator<Item = usize> {
        let state = &*self.state;
        let w = state.w;
        let dirs = state.e_dirs_at(i, E_TRACK);
        let (x, y) = (i as i32 % w, i as i32 / w);
        let found = [R, U, L, D].map(|d| {
            let (nx, ny) = (x + dx(d), y + dy(d));
            (dirs & d != 0 && state.ingrid(nx, ny)).then(|| (ny * w + nx) as usize)
        });
        found.into_iter().flatten()
    }

    fn is_clue(&self, i: usize) -> bool {
        self.state.sflags[i] & S_CLUE != 0
    }

    /// Takes away those of the clues `cands[lo..hi]` that the puzzle
    /// can be solved without, trying each in turn as the C does. The
    /// solver at `depth` has solved as far as it can with every clue but
    /// these.
    ///
    /// To try the first half, the second half is added to a copy of
    /// that solver; to try the second half, what is left of the first.
    /// So each trial carries on from work that others share, where the
    /// C solves the whole puzzle again for each.
    fn strip(&mut self, cands: &[usize], lo: usize, hi: usize, depth: usize) {
        if hi - lo == 1 {
            // Without this clue the square must not have both its edges
            // shown by the clues either side of it.
            let i = cands[lo];
            if self.pool[depth].solved() && self.beside(i).filter(|&j| self.is_clue(j)).count() < 2 {
                self.state.sflags[i] &= !S_CLUE;
            }
            return;
        }
        if self.pool.len() < depth + 2 {
            let another = self.pool[depth].clone();
            self.pool.push(another);
        }
        let mid = (lo + hi) / 2;
        for (from, to, next_lo, next_hi) in [(mid, hi, lo, mid), (lo, mid, mid, hi)] {
            let (base, next) = self.pool.split_at_mut(depth + 1);
            let (base, next) = (&base[depth], &mut next[0]);
            next.copy_from(base);
            for &i in &cands[from..to] {
                if self.state.sflags[i] & S_CLUE != 0 {
                    next.add_clue(i, self.state.e_dirs_at(i, E_TRACK));
                }
            }
            next.run(self.diff, &mut self.search);
            self.strip(cands, next_lo, next_hi, depth + 1);
        }
    }
}

/// Chooses the clues of a large board: `add_clues`, done another way.
fn add_clues_large(state: &mut State, rs: &mut RandomState, diff: i32) -> bool {
    let (w, h) = (state.w, state.h);
    let wh = (w * h) as usize;
    let ends = [(state.numbers.row_s * w) as usize, ((h - 1) * w + state.numbers.col_s) as usize];
    let mut scratch = state.clone();
    let mut positions: Vec<i32> =
        (0..wh).filter(|&i| state.e_dirs_at(i, E_TRACK) != 0).map(|i| i as i32).collect();

    // The solver as far as it gets with the clues at the two ends.
    let mut fast = Fast::new(state);
    copy_and_strip(state, &mut scratch, -1);
    fast.load(&scratch);
    let mut ch = Chooser { state, diff, search: Search::new(wh), pool: Vec::new() };
    fast.run(diff, &mut ch.search);
    ch.pool.push(fast.clone());
    let mut before = fast.clone();

    // Whether the puzzle can be solved as it is, and with what: here
    // the solver proper decides.
    let check = |state: &State, scratch: &mut State| {
        copy_and_strip(state, scratch, -1);
        tracks_solve(scratch, diff)
    };

    // Lay clues until the puzzle can be solved.
    rs.shuffle(&mut positions);
    let mut soluble = false;
    let mut too_easy = 0;
    if fast.solved() {
        let (sr, diff_used) = check(ch.state, &mut scratch);
        if sr > 0 && diff_used < diff {
            return false;
        }
        soluble = sr > 0;
    }
    if !soluble {
        for &i in &positions {
            let iu = i as usize;
            if ch.is_clue(iu) || fast.count(iu, E_TRACK) == 2 {
                continue; // a clue already, or found without one
            }
            // A square that is not a clue must not have both its edges
            // shown by the clues either side of it.
            if ch.beside(iu).any(|j| !ch.is_clue(j) && ch.beside(j).any(|k| k != iu && ch.is_clue(k))) {
                continue;
            }

            before.copy_from(&fast);
            ch.state.sflags[iu] |= S_CLUE;
            fast.add_clue(iu, ch.state.e_dirs_at(iu, E_TRACK));
            fast.run(diff, &mut ch.search);
            if fast.solved() {
                let (sr, diff_used) = check(ch.state, &mut scratch);
                if sr > 0 && diff_used >= diff {
                    soluble = true;
                    break;
                }
                if sr > 0 {
                    // A clue here makes it too easy.
                    ch.state.sflags[iu] &= !S_CLUE;
                    fast.copy_from(&before);
                    too_easy += 1;
                    if too_easy > 20 {
                        return false;
                    }
                }
            }
        }
    }
    if !soluble {
        return false;
    }

    // Take away the clues the puzzle can be solved without.
    rs.shuffle(&mut positions);
    let kept: Vec<u32> = ch.state.sflags.clone();
    let cands: Vec<usize> =
        positions.iter().map(|&i| i as usize).filter(|&i| ch.is_clue(i) && !ends.contains(&i)).collect();
    if !cands.is_empty() {
        ch.strip(&cands, 0, cands.len(), 0);
    }

    // The solver proper has the last word.
    if check(ch.state, &mut scratch).0 <= 0 {
        ch.state.sflags = kept;
        strip_clues(ch.state, &mut scratch, &positions, diff);
    }
    true
}

/// Whether a board is one the C's generator cannot make in reasonable
/// time, so that its path is made another way.
fn is_large(params: &Params) -> bool {
    let area = params.w as i64 * params.h as i64;
    area > if params.diff >= DIFF_HARD { 400 } else { 900 }
}

fn generate(params: &Params, rs: &mut RandomState) -> String {
    if is_large(params) && !original_generators() {
        let (w, h) = (params.w, params.h);
        let mut state = State::blank(w, h);
        let mut q = Quick::new(rs);
        loop {
            if !lay_large_path(&mut state, &mut q, params.single_ones) {
                continue;
            }
            if !add_clues_large(&mut state, rs, params.diff) {
                continue;
            }
            return encode_desc(&state);
        }
    }

    let (w, h) = (params.w, params.h);
    // 4x4 Tricky cannot be generated, so fall back to Easy.
    let diff = if w == 4 && h == 4 && params.diff > DIFF_EASY { DIFF_EASY } else { params.diff };

    let mut state = State::blank(w, h);
    loop {
        lay_path(&mut state, rs);
        if !number_path(&mut state, params.single_ones) {
            continue; // too boring
        }
        if !add_clues(&mut state, rs, diff) {
            continue; // could not be made soluble, or too easy
        }
        return encode_desc(&state);
    }
}

// ----------------------------------------------------------------------
// The solver.

fn solve_set_sflag(state: &mut State, x: i32, y: i32, f: u32) -> i32 {
    let i = state.at(x, y);
    if state.sflags[i] & f != 0 {
        return 0;
    }
    if state.sflags[i] & (if f == S_TRACK { S_NOTRACK } else { S_TRACK }) != 0 {
        state.impossible = true;
    } else {
        state.sflags[i] |= f;
    }
    1
}

fn solve_set_eflag(state: &mut State, x: i32, y: i32, d: u32, f: u32) -> i32 {
    let sf = state.e_flags(x, y, d);
    if sf & f != 0 {
        return 0;
    }
    if sf & (if f == E_TRACK { E_NOTRACK } else { E_TRACK }) != 0 {
        state.impossible = true;
    } else {
        state.e_set(x, y, d, f);
    }
    1
}

fn solve_update_flags(state: &mut State) -> i32 {
    let (w, h) = (state.w, state.h);
    let mut did = 0;

    for x in 0..w {
        for y in 0..h {
            let i = state.at(x, y);

            // If a square has no track, nor has any of its edges.
            if state.sflags[i] & S_NOTRACK != 0 {
                for k in 0..4 {
                    did += solve_set_eflag(state, x, y, 1 << k, E_NOTRACK);
                }
            }

            // If three or more edges of a square have no track, nor has
            // the square.
            if state.e_count(x, y, E_NOTRACK) >= 3 {
                did += solve_set_sflag(state, x, y, S_NOTRACK);
            }

            // If any edge of a square has a track, so has the square.
            if state.e_count(x, y, E_TRACK) > 0 {
                did += solve_set_sflag(state, x, y, S_TRACK);
            }

            // If a square has a track and two edges have none, the
            // other two have.
            if state.sflags[i] & S_TRACK != 0
                && state.e_count(x, y, E_NOTRACK) == 2
                && state.e_count(x, y, E_TRACK) < 2
            {
                for k in 0..4 {
                    let d = 1 << k;
                    if state.e_flags(x, y, d) & (E_TRACK | E_NOTRACK) == 0 {
                        did += solve_set_eflag(state, x, y, d, E_TRACK);
                    }
                }
            }

            // If a square has a track and two edges have one, the other
            // two have none.
            if state.sflags[i] & S_TRACK != 0
                && state.e_count(x, y, E_TRACK) == 2
                && state.e_count(x, y, E_NOTRACK) < 2
            {
                for k in 0..4 {
                    let d = 1 << k;
                    if state.e_flags(x, y, d) & (E_TRACK | E_NOTRACK) == 0 {
                        did += solve_set_eflag(state, x, y, d, E_NOTRACK);
                    }
                }
            }
        }
    }
    did
}

fn solve_count_col(state: &State, col: i32, f: u32) -> i32 {
    (0..state.h).filter(|&y| state.sflags[state.at(col, y)] & f != 0).count() as i32
}

fn solve_count_row(state: &State, row: i32, f: u32) -> i32 {
    (0..state.w).filter(|&x| state.sflags[state.at(x, row)] & f != 0).count() as i32
}

/// The squares of a row or column: `n` of them from `si`, `id` apart.
fn line(si: i32, id: i32, n: i32) -> impl Iterator<Item = i32> {
    (0..n).map(move |j| si + j * id)
}

/// What the rules that look along one row or column need of a board.
/// The solver proper works on a [`State`]; the generator for large
/// boards has a board of its own that keeps track of what has changed.
trait Board {
    fn width(&self) -> i32;
    /// The flags of a square.
    fn sf(&self, i: usize) -> u32;
    /// The clue of a column, or (after the columns) of a row.
    fn number(&self, k: i32) -> i32;
    /// Sets or clears the mark some rules leave on a square.
    fn set_mark(&mut self, i: usize, on: bool);
    /// Sets a flag on a square: 1 if that was news, else 0.
    fn set_sflag(&mut self, x: i32, y: i32, f: u32) -> i32;
    /// Sets a flag on an edge of a square: 1 if that was news, else 0.
    fn set_eflag(&mut self, x: i32, y: i32, d: u32, f: u32) -> i32;
    fn set_impossible(&mut self);

    fn dirs(&self, i: usize, eflag: u32) -> u32 {
        (self.sf(i) >> shift_of(eflag)) & ALLDIR
    }

    fn count(&self, i: usize, eflag: u32) -> i32 {
        NBITS[self.dirs(i, eflag) as usize]
    }
}

impl Board for State {
    fn width(&self) -> i32 {
        self.w
    }

    fn sf(&self, i: usize) -> u32 {
        self.sflags[i]
    }

    fn number(&self, k: i32) -> i32 {
        self.numbers.numbers[k as usize]
    }

    fn set_mark(&mut self, i: usize, on: bool) {
        if on {
            self.sflags[i] |= S_MARK;
        } else {
            self.sflags[i] &= !S_MARK;
        }
    }

    fn set_sflag(&mut self, x: i32, y: i32, f: u32) -> i32 {
        solve_set_sflag(self, x, y, f)
    }

    fn set_eflag(&mut self, x: i32, y: i32, d: u32, f: u32) -> i32 {
        solve_set_eflag(self, x, y, d, f)
    }

    fn set_impossible(&mut self) {
        self.impossible = true;
    }
}

fn solve_count_clues_sub<B: Board>(b: &mut B, si: i32, id: i32, n: i32, target: i32) -> i32 {
    let w = b.width();
    let (mut ctrack, mut cnotrack, mut did) = (0, 0, 0);

    for i in line(si, id, n) {
        if b.sf(i as usize) & S_TRACK != 0 {
            ctrack += 1;
        }
        if b.sf(i as usize) & S_NOTRACK != 0 {
            cnotrack += 1;
        }
    }
    if ctrack == target {
        // Everything else has no track.
        for i in line(si, id, n) {
            if b.sf(i as usize) & S_TRACK == 0 {
                did += b.set_sflag(i % w, i / w, S_NOTRACK);
            }
        }
    }
    if cnotrack == n.wrapping_sub(target) {
        // Everything else has a track.
        for i in line(si, id, n) {
            if b.sf(i as usize) & S_NOTRACK == 0 {
                did += b.set_sflag(i % w, i / w, S_TRACK);
            }
        }
    }
    did
}

fn solve_count_clues(state: &mut State) -> i32 {
    let (w, h) = (state.w, state.h);
    let mut did = 0;
    for x in 0..w {
        let target = state.number(x);
        did += solve_count_clues_sub(state, x, w, h, target);
    }
    for y in 0..h {
        let target = state.number(w + y);
        did += solve_count_clues_sub(state, y * w, 1, w, target);
    }
    did
}

/// In a row or column with one more square of track to place, the new
/// piece can only cross it (or it would need two squares). If it can
/// cross nowhere, it must go at the end of a piece that is there.
fn solve_check_single_sub<B: Board>(b: &mut B, si: i32, id: i32, n: i32, target: i32, perpf: u32) -> i32 {
    let w = b.width();
    let (mut ctrack, mut nperp, mut did) = (0, 0, 0);
    let (mut n1edge, mut i1edge) = (0, 0);

    for i in line(si, id, n) {
        if b.sf(i as usize) & S_TRACK != 0 {
            ctrack += 1;
        }
        let impossible = b.dirs(i as usize, E_NOTRACK);
        if perpf & impossible == 0 {
            nperp += 1;
        }
        if b.count(i as usize, E_TRACK) <= 1 {
            n1edge += 1;
            i1edge = i;
        }
    }
    if ctrack != target.wrapping_sub(1) {
        return 0;
    }
    if nperp > 0 || n1edge != 1 {
        return 0;
    }

    // Nothing more than one square away from that one can have a track.
    let (ox, oy) = (i1edge % w, i1edge / w);
    for i in line(si, id, n) {
        let (x, y) = (i % w, i / w);
        if ((ox - x).abs() > 1 || (oy - y).abs() > 1) && b.sf(i as usize) & S_TRACK == 0 {
            did += b.set_sflag(x, y, S_NOTRACK);
        }
    }
    did
}

fn solve_check_single(state: &mut State) -> i32 {
    let (w, h) = (state.w, state.h);
    let mut did = 0;
    for x in 0..w {
        let target = state.number(x);
        did += solve_check_single_sub(state, x, w, h, target, R | L);
    }
    for y in 0..h {
        let target = state.number(w + y);
        did += solve_check_single_sub(state, y * w, 1, w, target, U | D);
    }
    did
}

fn solve_check_loose_sub<B: Board>(b: &mut B, si: i32, id: i32, n: i32, target: i32, perpf: u32) -> i32 {
    let w = b.width();
    let (mut nperp, mut nloose, mut e2count, mut did) = (0, 0, 0, 0);
    let parf = ALLDIR & !perpf;

    for i in line(si, id, n) {
        let iu = i as usize;
        let fcount = b.count(iu, E_TRACK);
        if fcount == 2 {
            e2count += 1; // both edges of this square are known
        }
        b.set_mark(iu, false);
        if fcount == 1 && parf & b.dirs(iu, E_TRACK) != 0 {
            // A loose end: one edge set, along the row or column.
            nloose += 1;
            b.set_mark(iu, true);
        }
        if fcount != 2 && perpf & b.dirs(iu, E_NOTRACK) == 0 {
            nperp += 1; // a track could cross here
        }
    }

    let empty = target.wrapping_sub(e2count);
    if nloose > empty {
        b.set_impossible();
    }
    if nloose > 0 && nloose == empty {
        // As many loose ends as squares to fill: those with no other
        // beside them to join must turn aside.
        for (j, i) in line(si, id, n).enumerate() {
            let iu = i as usize;
            if b.sf(iu) & S_MARK == 0 {
                continue;
            }
            if j > 0 && b.sf((i - id) as usize) & S_MARK != 0 {
                continue;
            }
            if (j as i32) < n - 1 && b.sf((i + id) as usize) & S_MARK != 0 {
                continue;
            }
            for k in 0..4 {
                if parf & (1 << k) != 0 && b.dirs(iu, E_TRACK) & (1 << k) == 0 {
                    did += b.set_eflag(i % w, i / w, 1 << k, E_NOTRACK);
                }
            }
        }
    }
    if nloose == 1 && empty == 2 && nperp == 0 {
        // One loose end, two squares to fill and nowhere to cross: it
        // runs on along the row or column.
        for i in line(si, id, n) {
            if b.sf(i as usize) & S_MARK == 0 {
                continue;
            }
            for k in 0..4 {
                if parf & (1 << k) != 0 {
                    did += b.set_eflag(i % w, i / w, 1 << k, E_TRACK);
                }
            }
        }
    }
    did
}

fn solve_check_loose_ends(state: &mut State) -> i32 {
    let (w, h) = (state.w, state.h);
    let mut did = 0;
    for x in 0..w {
        let target = state.number(x);
        did += solve_check_loose_sub(state, x, w, h, target, R | L);
    }
    for y in 0..h {
        let target = state.number(w + y);
        did += solve_check_loose_sub(state, y * w, 1, w, target, U | D);
    }
    did
}

/// Looks at the neighbours p and q, `dir` being the way from the first
/// to the second, for the case where a track in p would have to go on
/// into q (p having too few other ways out). If their row or column
/// has one square left to fill, it cannot be p; if it has one left to
/// leave empty, that cannot be q.
fn solve_check_neighbours_try<B: Board>(
    b: &mut B,
    p: i32,
    q: i32,
    onefill: bool,
    oneempty: bool,
    dir: u32,
) -> i32 {
    let w = b.width();

    if (b.sf(p as usize) | b.sf(q as usize)) & (S_TRACK | S_NOTRACK) != 0 {
        return 0; // something is known of these squares already
    }

    let possible_exits_except_dir = NBITS[(ALLDIR & !dir & !b.dirs(p as usize, E_NOTRACK)) as usize];
    if possible_exits_except_dir >= 2 {
        return 0; // p need not join q, even if it is filled
    }

    let mut did = 0;
    if onefill {
        b.set_sflag(p % w, p / w, S_NOTRACK);
        did += 1;
    }
    if oneempty {
        b.set_sflag(q % w, q / w, S_TRACK);
        did += 1;
    }
    did
}

/// That deduction along one row or column, whose squares run in the
/// direction `dir`. With `both_ways`, the harder half of it is made too.
fn solve_check_neighbours_line<B: Board>(
    b: &mut B,
    start: i32,
    step: i32,
    n: i32,
    clueindex: i32,
    dir: u32,
    both_ways: bool,
) -> i32 {
    // Whether there is exactly one more square to fill, and whether
    // there is exactly one more to leave empty.
    let mut to_fill = b.number(clueindex);
    let mut to_empty = n.wrapping_sub(to_fill);
    for p in line(start, step, n) {
        if b.sf(p as usize) & S_TRACK != 0 {
            to_fill = to_fill.wrapping_sub(1);
        }
        if b.sf(p as usize) & S_NOTRACK != 0 {
            to_empty = to_empty.wrapping_sub(1);
        }
    }
    let onefill = to_fill == 1;
    let oneempty = both_ways && to_empty == 1;
    if !onefill && !oneempty {
        return 0;
    }

    let mut did = 0;
    for p in line(start, step, n - 1) {
        did += solve_check_neighbours_try(b, p, p + step, onefill, oneempty, dir);
        did += solve_check_neighbours_try(b, p + step, p, onefill, oneempty, flip(dir));
    }
    did
}

fn solve_check_neighbours(state: &mut State, both_ways: bool) -> i32 {
    let (w, h) = (state.w, state.h);
    let mut did = 0;
    for x in 0..w {
        did += solve_check_neighbours_line(state, x, w, h, x, D, both_ways);
    }
    for y in 0..h {
        did += solve_check_neighbours_line(state, y * w, 1, w, w + y, R, both_ways);
    }
    did
}

fn solve_check_loop_sub(
    state: &mut State,
    x: i32,
    y: i32,
    dir: u32,
    dsf: &mut Dsf,
    startc: usize,
    endc: usize,
) -> i32 {
    let (w, h) = (state.w, state.h);
    let i = state.at(x, y);
    let j = state.at(x + dx(dir), y + dy(dir));

    if state.sflags[i] & S_TRACK != 0
        && state.sflags[j] & S_TRACK != 0
        && state.e_dirs(x, y, E_TRACK) & dir == 0
        && state.e_dirs(x, y, E_NOTRACK) & dir == 0
    {
        let (ic, jc) = (dsf.canonify(i), dsf.canonify(j));
        if ic == jc {
            return solve_set_eflag(state, x, y, dir, E_NOTRACK); // would close a loop
        }
        if (ic == startc && jc == endc) || (ic == endc && jc == startc) {
            // The start must not be joined to the end while other bits
            // of track are attached to neither, or while the clues are
            // not all met.
            for k in 0..(w * h) as usize {
                if state.sflags[k] & S_TRACK != 0 {
                    let kc = dsf.canonify(k);
                    if kc != startc && kc != endc {
                        return solve_set_eflag(state, x, y, dir, E_NOTRACK);
                    }
                }
            }
            let mut satisfied = true;
            for k in 0..w {
                if solve_count_col(state, k, S_TRACK) < state.numbers.numbers[k as usize] {
                    satisfied = false;
                }
            }
            for k in 0..h {
                if solve_count_row(state, k, S_TRACK) < state.numbers.numbers[(w + k) as usize] {
                    satisfied = false;
                }
            }
            if !satisfied {
                return solve_set_eflag(state, x, y, dir, E_NOTRACK);
            }
        }
    }
    0
}

fn solve_check_loop(state: &mut State) -> i32 {
    let (w, h) = (state.w, state.h);
    let mut did = 0;
    let mut dsf = Dsf::new((w * h) as usize);

    // How the pieces of track are joined up so far.
    for x in 0..w {
        for y in 0..h {
            let i = state.at(x, y);
            if x < w - 1 && state.e_dirs(x, y, E_TRACK) & R != 0 {
                dsf.merge(i, state.at(x + 1, y));
            }
            if y < h - 1 && state.e_dirs(x, y, E_TRACK) & D != 0 {
                dsf.merge(i, state.at(x, y + 1));
            }
        }
    }

    let startc = dsf.canonify((state.numbers.row_s * w) as usize);
    let endc = dsf.canonify(((h - 1) * w + state.numbers.col_s) as usize);

    // An edge between two track squares that are joined already would
    // close a loop.
    for x in 0..w {
        for y in 0..h {
            if x < w - 1 {
                did += solve_check_loop_sub(state, x, y, R, &mut dsf, startc, endc);
            }
            if y < h - 1 {
                did += solve_check_loop_sub(state, x, y, D, &mut dsf, startc, endc);
            }
        }
    }
    did
}

fn solve_discount_edge(state: &mut State, x: i32, y: i32, d: u32) {
    if state.e_dirs(x, y, E_TRACK) & d != 0 {
        return; // (only) clue squares can have outer edges set
    }
    solve_set_eflag(state, x, y, d, E_NOTRACK);
}

/// Fills in the edge from (x, y) in direction `d` (down or right),
/// which is a bridge of the graph that joins neighbouring squares
/// wherever it is not yet known whether a track joins them.
///
/// Without the bridge, the squares still connected to (x, y) have a
/// boundary of which every edge but this one is known. The track starts
/// and ends outside, so it crosses that boundary an even number of
/// times; and that decides this edge.
fn solve_bridge_sub(state: &mut State, x: i32, y: i32, d: u32, dsf: &mut Dsf) -> i32 {
    let (w, h) = (state.w, state.h);
    let (bx, by) = (x + dx(d), y + dy(d));

    dsf.reinit();
    for xi in 0..w {
        for yi in 0..h {
            if yi + 1 < h
                && state.e_flags(xi, yi, D) == 0
                && !(xi == x && yi == y && xi == bx && yi + 1 == by)
            {
                dsf.merge(state.at(xi, yi), state.at(xi, yi + 1));
            }
            if xi + 1 < w
                && state.e_flags(xi, yi, R) == 0
                && !(xi == x && yi == y && xi + 1 == bx && yi == by)
            {
                dsf.merge(state.at(xi, yi), state.at(xi + 1, yi));
            }
        }
    }

    let component = dsf.canonify(state.at(x, y));
    let mut parity = false;
    for xi in 0..w {
        for yi in 0..h {
            if dsf.canonify(state.at(xi, yi)) != component {
                continue;
            }
            for k in 0..4 {
                let di = 1u32 << k;
                let (ax, ay) = (xi + dx(di), yi + dy(di));
                if (!state.ingrid(ax, ay) || dsf.canonify(state.at(ax, ay)) != component)
                    && state.e_dirs(xi, yi, E_TRACK) & di != 0
                {
                    parity = !parity;
                }
            }
        }
    }

    solve_set_eflag(state, x, y, d, if parity { E_TRACK } else { E_NOTRACK });
    1
}

fn solve_check_bridge_parity(state: &mut State, scratch: &mut Option<Dsf>) -> i32 {
    let (w, h) = (state.w, state.h);
    let wh = (w * h) as usize;
    let mut did = 0;

    let mut fls = FindLoop::new(wh);
    fls.run(wh, |v, out| {
        let (x, y) = (v as i32 % w, v as i32 / w);
        let mut dirs = ALLDIR & !state.e_dirs_at(v, E_TRACK) & !state.e_dirs_at(v, E_NOTRACK);
        while dirs != 0 {
            let dir = dirs & dirs.wrapping_neg();
            dirs &= !dir;
            let (xr, yr) = (x + dx(dir), y + dy(dir));
            if state.ingrid(xr, yr) {
                out.push(yr * w + xr);
            }
        }
    });

    for x in 0..w {
        for y in 0..h {
            let i = state.at(x, y);
            if y + 1 < h && !fls.is_loop_edge(i, i + w as usize) {
                did += solve_bridge_sub(state, x, y, D, scratch.get_or_insert_with(|| Dsf::new(wh)));
            }
            if x + 1 < w && !fls.is_loop_edge(i, i + 1) {
                did += solve_bridge_sub(state, x, y, R, scratch.get_or_insert_with(|| Dsf::new(wh)));
            }
        }
    }
    did
}

/// Solves as far as the deductions up to `diff` go. Returns 1 if that
/// finished the puzzle, 0 if not, -1 if it cannot be solved; and the
/// hardest kind of deduction that was used.
fn tracks_solve(state: &mut State, diff: i32) -> (i32, i32) {
    let (w, h) = (state.w, state.h);
    let mut max_diff = DIFF_EASY;
    let mut scratch = None;

    state.impossible = false;

    // No track crosses the outside of the board.
    for x in 0..w {
        solve_discount_edge(state, x, 0, U);
        solve_discount_edge(state, x, h - 1, D);
    }
    for y in 0..h {
        solve_discount_edge(state, 0, y, L);
        solve_discount_edge(state, w - 1, y, R);
    }

    while !state.impossible {
        macro_rules! attempt {
            ($curr_diff:expr, $call:expr) => {
                if diff >= $curr_diff && $call != 0 {
                    if max_diff < $curr_diff {
                        max_diff = $curr_diff;
                    }
                    continue;
                }
            };
        }

        attempt!(DIFF_EASY, solve_update_flags(state));
        attempt!(DIFF_EASY, solve_count_clues(state));
        attempt!(DIFF_EASY, solve_check_loop(state));

        attempt!(DIFF_TRICKY, solve_check_single(state));
        attempt!(DIFF_TRICKY, solve_check_loose_ends(state));
        attempt!(DIFF_TRICKY, solve_check_neighbours(state, false));

        attempt!(DIFF_HARD, solve_check_neighbours(state, true));
        attempt!(DIFF_HARD, solve_check_bridge_parity(state, &mut scratch));

        break;
    }

    let ret = if state.impossible {
        -1
    } else if check_completion(state, false) {
        1
    } else {
        0
    };
    (ret, max_diff)
}

/// The moves that turn one state into another.
fn move_string_diff(before: &State, after: &State, issolve: bool) -> String {
    let w = after.w;
    let mut mv = String::new();
    let mut sep = "";

    if issolve {
        mv.push('S');
        sep = ";";
    }
    for i in 0..after.sflags.len() {
        let (x, y) = (i as i32 % w, i as i32 / w);
        let (otf, ntf) = (before.e_dirs_at(i, E_TRACK), after.e_dirs_at(i, E_TRACK));
        let (onf, nnf) = (before.e_dirs_at(i, E_NOTRACK), after.e_dirs_at(i, E_NOTRACK));

        for j in 0..4 {
            let df = 1u32 << j;
            if otf & df != ntf & df {
                let c = if ntf & df != 0 { 'T' } else { 't' };
                let _ = write!(mv, "{sep}{c}{}{x},{y}", movechar(df));
                sep = ";";
            }
            if onf & df != nnf & df {
                let c = if nnf & df != 0 { 'N' } else { 'n' };
                let _ = write!(mv, "{sep}{c}{}{x},{y}", movechar(df));
                sep = ";";
            }
        }

        if before.sflags[i] & S_NOTRACK != after.sflags[i] & S_NOTRACK {
            let c = if after.sflags[i] & S_NOTRACK != 0 { 'N' } else { 'n' };
            let _ = write!(mv, "{sep}{c}S{x},{y}");
            sep = ";";
        }
        if before.sflags[i] & S_TRACK != after.sflags[i] & S_TRACK {
            let c = if after.sflags[i] & S_TRACK != 0 { 'T' } else { 't' };
            let _ = write!(mv, "{sep}{c}S{x},{y}");
            sep = ";";
        }
    }
    mv
}

/// The character for a clue in the text format: a digit, then letters
/// and whatever follows them. (Clues the C would print as characters
/// that cannot be shown are question marks here and in the C.)
fn clue_char(n: i32) -> char {
    if !(-16..=71).contains(&n) {
        '?'
    } else if n < 10 {
        (b'0' as i32 + n) as u8 as char
    } else {
        (b'A' as i32 + n - 10) as u8 as char
    }
}

/// Labels each square of the finished track with how far along it is,
/// for the flash that runs down the track.
fn set_flash_data(state: &mut State) {
    let w = state.w;
    let ntrack: i32 = state.numbers.numbers[..w as usize].iter().fold(0i32, |a, &n| a.wrapping_add(n));
    if ntrack < 2 {
        // (The C divides by zero for a track of one square.)
        return;
    }
    let step = (S_FLASH_MASK as i32 / (ntrack - 1)) as u32;
    let (mut n, mut x, mut y, mut d) = (0u32, 0, state.numbers.row_s, R);
    // (If the way in is in the middle of the track the C stays on that
    // square, counting, until the count spills into the square's
    // edges: this gives up.)
    for _ in 0..state.sflags.len() {
        let i = state.at(x, y);
        state.sflags[i] &= !(S_FLASH_MASK << S_FLASH_SHIFT);
        state.sflags[i] |= (n * step) << S_FLASH_SHIFT;
        n += 1;
        d = flip(d); // the way we came in
        d = state.e_dirs(x, y, E_TRACK) & !d; // the other track from here
        if NBITS[d as usize] != 1 {
            break;
        }
        x += dx(d);
        y += dy(d);
        if !state.ingrid(x, y) {
            break;
        }
    }
}

/// The squares joined to `v` by a track, in the order the C finds them.
fn track_neighbours(state: &State, v: usize, out: &mut Vec<i32>) {
    let w = state.w;
    let (x, y) = (v as i32 % w, v as i32 / w);
    let dirs = state.e_dirs_at(v, E_TRACK);
    for j in 0..4 {
        let dir = 1u32 << j;
        if dirs & dir != 0 {
            let (nx, ny) = (x + dx(dir), y + dy(dir));
            if state.ingrid(nx, ny) {
                out.push(ny * w + nx);
            }
        }
    }
}

/// Whether the puzzle is solved. With `mark`, also records the errors
/// to show and whether the game is complete.
fn check_completion(state: &mut State, mark: bool) -> bool {
    let (w, h) = (state.w, state.h);
    let wh = (w * h) as usize;
    let mut ret = true;

    if mark {
        state.num_errors.fill(0);
        for i in 0..wh {
            state.sflags[i] &= !S_ERROR;
            if state.e_count_at(i, E_TRACK) > 2 {
                ret = false;
                state.sflags[i] |= S_ERROR;
            }
        }
    }

    let mut fls = FindLoop::new(wh);
    if fls.run(wh, |v, out| track_neighbours(state, v, out)) {
        ret = false; // no loop is allowed
        if mark {
            let mut list = Vec::new();
            for x in 0..w {
                for y in 0..h {
                    let u = state.at(x, y);
                    list.clear();
                    track_neighbours(state, u, &mut list);
                    if list.iter().any(|&v| fls.is_loop_edge(u, v as usize)) {
                        state.sflags[u] |= S_ERROR;
                    }
                }
            }
        }
    }

    if mark {
        let mut dsf = Dsf::new(wh);
        for x in 0..w {
            for y in 0..h {
                for dir in [R, D] {
                    if state.e_dirs(x, y, E_TRACK) & dir != 0 && state.ingrid(x + dx(dir), y + dy(dir)) {
                        dsf.merge(state.at(x, y), state.at(x + dx(dir), y + dy(dir)));
                    }
                }
            }
        }

        let pathclass = dsf.canonify((state.numbers.row_s * w) as usize);
        if pathclass == dsf.canonify(((h - 1) * w + state.numbers.col_s) as usize) {
            // The way in is joined to the way out: any other piece of
            // track is an error.
            for i in 0..wh {
                if dsf.canonify(i) != pathclass
                    && (state.sflags[i] & S_TRACK != 0 || state.e_count_at(i, E_TRACK) > 0)
                {
                    ret = false;
                    state.sflags[i] |= S_ERROR;
                }
            }
        } else {
            ret = false;
        }
    }

    // A square is complete, for finishing the game, if two of its edges
    // have tracks; but one edge, or a track with no edges known, is
    // enough for it to count against the clue of its row and column.
    // Once there is a route from A to B and no other error, any row or
    // column where the laid track does not match the clue is shown.
    let pathret = ret;
    for k in 0..w + h {
        let (si, id, n) = if k < w { (k, w, h) } else { ((k - w) * w, 1, w) };
        let target = state.numbers.numbers[k as usize];
        let (mut ntrack, mut nnotrack, mut ntrackcomplete) = (0, 0, 0);
        for i in line(si, id, n) {
            let iu = i as usize;
            if state.e_count_at(iu, E_TRACK) > 0 || state.sflags[iu] & S_TRACK != 0 {
                ntrack += 1;
            }
            if state.e_count_at(iu, E_TRACK) == 2 {
                ntrackcomplete += 1;
            }
            if state.sflags[iu] & S_NOTRACK != 0 {
                nnotrack += 1;
            }
        }
        if mark
            && (ntrack > target || nnotrack > n.wrapping_sub(target) || (pathret && ntrackcomplete != target))
        {
            state.num_errors[k as usize] = 1;
            ret = false;
        }
        if ntrackcomplete != target {
            ret = false;
        }
    }

    if mark {
        state.completed = ret;
        if ret {
            set_flash_data(state);
        }
    }
    ret
}

// ----------------------------------------------------------------------
// The user interface.

pub struct Ui {
    dragging: bool,
    clearing: bool,
    notrack: bool,
    /// Where a drag starts and ends, in squares.
    drag_sx: i32,
    drag_sy: i32,
    drag_ex: i32,
    drag_ey: i32,
    /// Where the mouse button went down, in pixels.
    clickx: i32,
    clicky: i32,
    /// The keyboard cursor, on a grid of half squares: the centres of
    /// squares are at odd positions and the edges between at even ones.
    curx: i32,
    cury: i32,
    cursor_active: bool,
}

const PREFERRED_TILE_SIZE: i32 = 33;
const FLASH_TIME: f32 = 0.5;

// What a square is drawn with, above its track directions.
const DS_ERROR: u32 = 1 << 8;
const DS_CLUE: u32 = 1 << 9;
const DS_NOTRACK: u32 = 1 << 10;
const DS_FLASH: u32 = 1 << 11;
/// The cursor is in the square, or on one of its edges.
const DS_CURSOR: u32 = 1 << 12;
const DS_TRACK: u32 = 1 << 13;
/// Where the directions of the edges with no track go.
const DS_NSHIFT: u32 = 16;
/// Where the direction of an edge with the cursor on it goes.
const DS_CSHIFT: u32 = 20;

const COL_BACKGROUND: i32 = 0;
const COL_TRACK_BACKGROUND: i32 = 1;
const COL_GRID: i32 = 2;
const COL_CLUE: i32 = 3;
const COL_CURSOR: i32 = 4;
const COL_TRACK: i32 = 5;
const COL_TRACK_CLUE: i32 = 6;
const COL_SLEEPER: i32 = 7;
const COL_DRAGON: i32 = 8;
const COL_DRAGOFF: i32 = 9;
const COL_ERROR: i32 = 10;
const COL_FLASH: i32 = 11;
const COL_ERROR_BACKGROUND: i32 = 12;
const NCOLOURS: usize = 13;

pub struct DrawState {
    /// A sixth of the side of a square.
    sz6: i32,
    border: i32,
    grid_line_all: i32,
    grid_line_tl: i32,
    grid_line_br: i32,
    started: bool,
    w: i32,
    h: i32,
    flags: Vec<u32>,
    flags_drag: Vec<u32>,
    num_errors: Vec<i32>,
}

/// The border for a tile size: an eighth of a square, or less at small
/// sizes, where the steps between sizes are large and a thin border is
/// better than a smaller square.
fn border_for(tilesize: i32) -> i32 {
    let max_border = (tilesize / 6) * 6 / 8;
    if max_border <= 5 {
        (tilesize % 6).min(max_border)
    } else {
        max_border
    }
}

impl DrawState {
    fn tile(&self) -> i32 {
        self.sz6 * 6
    }

    fn halfsz(&self) -> i32 {
        self.sz6 * 3
    }

    fn coord(&self, x: i32) -> i32 {
        (x + 1) * self.tile() + self.border
    }

    fn centered_coord(&self, x: i32) -> i32 {
        self.coord(x) + self.tile() / 2
    }

    /// The square a pixel is in, or -1 off the top or left. (The C
    /// divides by zero when squares are under six pixels; nothing is on
    /// the grid then, here and in the C.)
    fn fromcoord(&self, x: i32) -> i32 {
        if x < self.border || self.tile() == 0 {
            -1
        } else {
            (x - self.border) / self.tile() - 1
        }
    }
}

fn update_ui_drag(state: &State, ui: &mut Ui, gx: i32, gy: i32) {
    let (w, h) = (state.w, state.h);
    let (ddx, ddy) = ((ui.drag_sx - gx).abs(), (ui.drag_sy - gy).abs());

    if ui.drag_sx < 0 || ui.drag_sy < 0 {
        // The drag started off the grid, so there is nothing to drag.
        ui.dragging = false;
        return;
    }

    if ddy == 0 {
        ui.drag_ex = gx.max(0).min(w - 1);
        ui.drag_ey = ui.drag_sy;
        ui.dragging = true;
    } else if ddx == 0 {
        ui.drag_ex = ui.drag_sx;
        ui.drag_ey = gy.max(0).min(h - 1);
        ui.dragging = true;
    } else {
        ui.drag_ex = ui.drag_sx;
        ui.drag_ey = ui.drag_sy;
        ui.dragging = false;
    }
}

fn ui_can_flip_edge(state: &State, x: i32, y: i32, dir: u32, notrack: bool) -> bool {
    let (x2, y2) = (x + dx(dir), y + dy(dir));

    if !state.ingrid(x, y) || !state.ingrid(x2, y2) {
        return false;
    }

    let sf1 = state.sflags[state.at(x, y)];
    let sf2 = state.sflags[state.at(x2, y2)];
    if !notrack && (sf1 & S_CLUE != 0 || sf2 & S_CLUE != 0) {
        return false;
    }

    let ef = state.e_flags(x, y, dir);
    if notrack {
        // An edge with a track cannot be marked as having none. (The
        // squares either side may have tracks: which edges those use is
        // not known.)
        if ef & E_NOTRACK == 0 && ef & E_TRACK != 0 {
            return false;
        }
    } else if ef & E_TRACK == 0 {
        // A track cannot be laid where the edge or either square is
        // marked as having none, nor into a square that has two.
        if sf1 & S_NOTRACK != 0 || sf2 & S_NOTRACK != 0 || ef & E_NOTRACK != 0 {
            return false;
        }
        if state.e_count(x, y, E_TRACK) >= 2 || state.e_count(x2, y2, E_TRACK) >= 2 {
            return false;
        }
    }
    true
}

fn ui_can_flip_square(state: &State, x: i32, y: i32, notrack: bool) -> bool {
    if !state.ingrid(x, y) {
        return false;
    }
    let sf = state.sflags[state.at(x, y)];
    let trackc = state.e_count(x, y, E_TRACK);

    if sf & S_CLUE != 0 {
        return false;
    }

    if notrack {
        // A square with a track, or with a track on any edge, cannot be
        // marked as having none.
        if sf & S_NOTRACK == 0 && (sf & S_TRACK != 0 || trackc > 0) {
            return false;
        }
    } else if sf & S_TRACK == 0 && sf & S_NOTRACK != 0 {
        // Nor one marked as having none as having one (though some of
        // its edges may have none: one or two would not rule it out).
        return false;
    }
    true
}

fn edge_flip_str(state: &State, x: i32, y: i32, dir: u32, notrack: bool) -> String {
    let ef = state.e_flags(x, y, dir);
    let c = match (notrack, ef & (if notrack { E_NOTRACK } else { E_TRACK }) != 0) {
        (true, true) => 'n',
        (true, false) => 'N',
        (false, true) => 't',
        (false, false) => 'T',
    };
    format!("{c}{}{x},{y}", movechar(dir))
}

fn square_flip_str(state: &State, x: i32, y: i32, notrack: bool) -> String {
    let f = state.sflags[state.at(x, y)];
    let c = match (notrack, f & (if notrack { S_NOTRACK } else { S_TRACK }) != 0) {
        (true, true) => 'n',
        (true, false) => 'N',
        (false, true) => 't',
        (false, false) => 'T',
    };
    format!("{c}S{x},{y}")
}

/// The state with the squares of the drag in progress set or cleared.
fn copy_and_apply_drag(state: &State, ui: &Ui) -> State {
    let mut after = state.clone();
    let f = if ui.notrack { S_NOTRACK } else { S_TRACK };

    let (x1, x2) = (ui.drag_sx.min(ui.drag_ex), ui.drag_sx.max(ui.drag_ex));
    let (y1, y2) = (ui.drag_sy.min(ui.drag_ey), ui.drag_sy.max(ui.drag_ey));

    for x in x1..=x2 {
        for y in y1..=y2 {
            if !state.ingrid(x, y) {
                continue;
            }
            let i = state.at(x, y);
            let ff = state.sflags[i];
            if ui.clearing == (ff & f == 0) {
                continue; // clear already, or set already
            }
            if ui_can_flip_square(state, x, y, ui.notrack) {
                after.sflags[i] ^= f;
            }
        }
    }
    after
}

fn is_cursor_select(button: i32) -> bool {
    button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2
}

/// The edge the cursor is on (the left or the top of its square), or 0
/// if it is in the middle of a square.
fn cursor_direction(ui: &Ui) -> u32 {
    if ui.curx % 2 == 0 {
        L
    } else if ui.cury % 2 == 0 {
        U
    } else {
        0
    }
}

// ----------------------------------------------------------------------
// Drawing.

fn draw_circle_sleepers(dr: &mut Drawing, ds: &DrawState, cx: f32, cy: f32, r2: f32, thickness: f32, c: i32) {
    let qr6 = core::f64::consts::PI as f32 / 12.0;
    let qr3 = core::f64::consts::PI as f32 / 6.0;
    let r1 = (ds.sz6 * 2) as f32 / 2.0;

    for i in 0..12 {
        let th = qr6 + (i as f32 * qr3);
        let (cos, sin) = unsafe { (sys::cosf(th), sys::sinf(th)) };
        let (x1, x2) = (r1 * cos, r2 * cos);
        let (y1, y2) = (r1 * sin, r2 * sin);
        dr.thick_line(thickness, cx + x1, cy + y1, cx + x2, cy + y2, c);
    }
}

fn draw_tracks_specific(
    dr: &mut Drawing,
    ds: &DrawState,
    x: i32,
    y: i32,
    flags: u32,
    ctrack: i32,
    csleeper: i32,
) {
    let tile = ds.tile() as f32;
    let (ox, oy) = (ds.coord(x) as f32, ds.coord(y) as f32);
    let (t1, t3, t6) = (tile, tile / 3.0, tile / 6.0);
    let (thick_track, thick_sleeper) = (tile / 8.0, tile / 12.0);

    if flags == LR {
        for i in [1, 3, 5, 7] {
            let cx = ox + tile / 8.0 * i as f32;
            dr.thick_line(thick_sleeper, cx, oy + t6, cx, oy + t6 + 2.0 * t3, csleeper);
        }
        dr.thick_line(thick_track, ox, oy + t3, ox + tile, oy + t3, ctrack);
        dr.thick_line(thick_track, ox, oy + 2.0 * t3, ox + tile, oy + 2.0 * t3, ctrack);
        return;
    }
    if flags == UD {
        for i in [1, 3, 5, 7] {
            let cy = oy + tile / 8.0 * i as f32;
            dr.thick_line(thick_sleeper, ox + t6, cy, ox + t6 + 2.0 * t3, cy, csleeper);
        }
        dr.thick_line(thick_track, ox + t3, oy, ox + t3, oy + tile, ctrack);
        dr.thick_line(thick_track, ox + 2.0 * t3, oy, ox + 2.0 * t3, oy + tile, ctrack);
        return;
    }
    if flags == LU || flags == LD || flags == RU || flags == RD {
        let cx = if flags & L != 0 { ox } else { ox + tile };
        let cy = if flags & U != 0 { oy } else { oy + tile };

        draw_circle_sleepers(dr, ds, cx, cy, 5.0 * t6, thick_sleeper, csleeper);

        dr.thick_circle(thick_track, cx, cy, 2.0 * t3, -1, ctrack);
        dr.thick_circle(thick_track, cx, cy, t3, -1, ctrack);
        return;
    }

    for k in 0..4 {
        let d = 1u32 << k;
        if flags & d == 0 {
            continue;
        }
        for i in 1..=2 {
            let along = i as f32 * t3;
            let (ox1, oy1, ox2, oy2) = match d {
                L => (0.0, along, thick_track, along),
                R => (t1, along, t1 - thick_track, along),
                U => (along, 0.0, along, thick_track),
                _ => (along, t1, along, t1 - thick_track),
            };
            dr.thick_line(thick_track, ox + ox1, oy + oy1, ox + ox2, oy + oy2, ctrack);
        }
    }
}

/// Of what is there and what a drag would leave, whichever has more
/// bits; the colour is changed to show a drag adding or removing.
fn best_bits(flags: u32, flags_drag: u32, col: &mut i32) -> u32 {
    let nb_orig = NBITS[(flags & ALLDIR) as usize];
    let nb_drag = NBITS[(flags_drag & ALLDIR) as usize];

    if nb_orig > nb_drag {
        *col = COL_DRAGOFF;
        flags & ALLDIR
    } else if nb_orig < nb_drag {
        *col = COL_DRAGON;
        flags_drag & ALLDIR
    } else {
        flags & ALLDIR
    }
}

fn draw_square(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, flags: u32, flags_drag: u32) {
    let tile = ds.tile();
    let (t2, t16) = (ds.halfsz(), ds.halfsz() / 4);
    let (ox, oy) = (ds.coord(x), ds.coord(y));
    let mut bg = if flags & DS_TRACK != 0 { COL_TRACK_BACKGROUND } else { COL_BACKGROUND };

    dr.clip(ox, oy, tile, tile);

    // A border in the grid colour round a middle in the background.
    best_bits((flags & DS_TRACK != 0) as u32, (flags_drag & DS_TRACK != 0) as u32, &mut bg);
    dr.rect(ox, oy, tile, tile, COL_GRID);
    dr.rect(ox + ds.grid_line_tl, oy + ds.grid_line_tl, tile - ds.grid_line_all, tile - ds.grid_line_all, bg);

    if flags & DS_CURSOR != 0 {
        let off = t16;
        let (mut curx, mut cury) = (ox + off, oy + off);
        let (mut curw, mut curh) = (tile - 2 * off + 1, tile - 2 * off + 1);

        if flags & (U << DS_CSHIFT) != 0 {
            cury = oy - off;
            curh = 2 * off + 1;
        } else if flags & (D << DS_CSHIFT) != 0 {
            cury = oy + tile - off;
            curh = 2 * off + 1;
        } else if flags & (L << DS_CSHIFT) != 0 {
            curx = ox - off;
            curw = 2 * off + 1;
        } else if flags & (R << DS_CSHIFT) != 0 {
            curx = ox + tile - off;
            curw = 2 * off + 1;
        }

        dr.rect_outline(curx, cury, curw, curh, COL_CURSOR);
        dr.rect_outline(curx + 1, cury + 1, curw - 2, curh - 2, COL_CURSOR);
    }

    // The tracks themselves.
    let mut c = if flags & DS_ERROR != 0 {
        COL_ERROR
    } else if flags & DS_FLASH != 0 {
        COL_FLASH
    } else if flags & DS_CLUE != 0 {
        COL_TRACK_CLUE
    } else {
        COL_TRACK
    };
    let flags_best = best_bits(flags, flags_drag, &mut c);
    draw_tracks_specific(dr, ds, x, y, flags_best, c, COL_SLEEPER);

    // The marks for no track, in the square and on its edges.
    let line_thick = (tile / 16) as f32;
    let cross = |dr: &mut Drawing, cx: i32, cy: i32, off: i32, c: i32| {
        let (l, r, t, b) = ((cx - off) as f32, (cx + off) as f32, (cy - off) as f32, (cy + off) as f32);
        dr.thick_line(line_thick, l, t, r, b, c);
        dr.thick_line(line_thick, l, b, r, t, c);
    };
    let (cx, cy) = (ox + t2, oy + t2);

    let mut c = COL_TRACK;
    let flags_best =
        best_bits((flags & DS_NOTRACK != 0) as u32, (flags_drag & DS_NOTRACK != 0) as u32, &mut c);
    if flags_best != 0 {
        cross(dr, cx, cy, ds.halfsz() / 2, c);
    }

    let mut c = COL_TRACK;
    let flags_best = best_bits(flags >> DS_NSHIFT, flags_drag >> DS_NSHIFT, &mut c);
    for k in 0..4 {
        let d = 1u32 << k;
        if flags_best & d != 0 {
            cross(dr, cx + dx(d) * t2, cy + dy(d) * t2, t16, c);
        }
    }

    dr.unclip();
    dr.update(ox, oy, tile, tile);
}

fn draw_clue(dr: &mut Drawing, ds: &DrawState, w: i32, clue: i32, i: i32, col: i32, bg: i32) {
    let tile = ds.tile();
    let tsz = tile / 2;
    let (cx, cy) = if i < w {
        (ds.centered_coord(i), ds.centered_coord(-1))
    } else {
        (ds.centered_coord(w), ds.centered_coord(i - w))
    };
    let (left, top) = (cx - tsz + ds.grid_line_tl, cy - tsz + ds.grid_line_tl);
    let side = tile - ds.grid_line_all;

    if bg >= 0 {
        dr.rect(left, top, side, side, bg);
    }
    dr.text(
        cx,
        cy,
        ffi::FONT_VARIABLE,
        tsz,
        ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
        col,
        &format!("{clue}"),
    );
    dr.update(left, top, side, side);
}

/// What a square is drawn with.
fn s2d_flags(state: &State, x: i32, y: i32, ui: &Ui) -> u32 {
    let sf = state.sflags[state.at(x, y)];
    let mut f = state.e_dirs(x, y, E_TRACK);
    f |= state.e_dirs(x, y, E_NOTRACK) << DS_NSHIFT;

    if sf & S_ERROR != 0 {
        f |= DS_ERROR;
    }
    if sf & S_CLUE != 0 {
        f |= DS_CLUE;
    }
    if sf & S_NOTRACK != 0 {
        f |= DS_NOTRACK;
    }
    if sf & S_TRACK != 0 || state.e_count(x, y, E_TRACK) > 0 {
        f |= DS_TRACK;
    }

    if ui.cursor_active
        && ui.curx >= x * 2
        && ui.curx <= (x + 1) * 2
        && ui.cury >= y * 2
        && ui.cury <= (y + 1) * 2
    {
        f |= DS_CURSOR;
        if ui.curx == x * 2 {
            f |= L << DS_CSHIFT;
        }
        if ui.curx == (x + 1) * 2 {
            f |= R << DS_CSHIFT;
        }
        if ui.cury == y * 2 {
            f |= U << DS_CSHIFT;
        }
        if ui.cury == (y + 1) * 2 {
            f |= D << DS_CSHIFT;
        }
    }
    f
}

pub struct Tracks;

impl Game for Tracks {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Train Tracks";
    const WINHELP_TOPIC: &'static CStr = c"games.tracks";
    const HTMLHELP_TOPIC: &'static CStr = c"tracks";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = false;
    const HAS_KEY_LABELS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        Params { w: 8, h: 8, diff: DIFF_TRICKY, single_ones: true }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let &(w, h, diff) = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{w}x{h} {}", DIFFNAMES[diff as usize]), Params { w, h, diff, single_ones: true }))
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
            p = rest;
            params.diff = DIFF_TRICKY;
            if let Some((&c, rest)) = p.split_first() {
                if let Some(i) = DIFFCHARS.iter().position(|&d| d == c) {
                    params.diff = i as i32;
                }
                p = rest;
            }
        }
        params.single_ones = p.first() != Some(&b'o');
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}", params.w, params.h);
        if full {
            ret.push('d');
            ret.push(DIFFCHARS[params.diff as usize] as char);
            if !params.single_ones {
                ret.push('o');
            }
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Easy:Tricky:Hard",
                kws: None,
                selected: params.diff,
            },
            ConfigItem::Boolean {
                name: c"Disallow consecutive 1 clues",
                kw: None,
                value: params.single_ones,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            w: atoi(cfg.string(0)),
            h: atoi(cfg.string(1)),
            diff: cfg.choice(2),
            single_ones: cfg.boolean(3),
        }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        // Anything under 4x4 runs into trouble of one kind or another.
        if params.w < 4 || params.h < 4 {
            return Some(c"Width and height must both be at least four");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        NewDesc { desc: generate(params, rs), aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let (w, h) = (params.w, params.h);
        let mut p = desc;
        let mut i = 0;

        while let Some((&c, rest)) = p.split_first() {
            let mut f = 0;
            match c {
                b'0'..=b'9' => f = c - b'0',
                b'A'..=b'F' => f = c - b'A' + 10,
                b'a'..=b'z' => i += (c - b'a') as i32,
                _ => return Some(c"Game description contained unexpected characters"),
            }
            if f != 0 && NBITS[f as usize] != 2 {
                return Some(c"Clue did not provide 2 direction flags");
            }
            i += 1;
            p = rest;
            if i == w * h {
                break;
            }
        }
        let (mut way_in, mut way_out) = (0, 0);
        for i in 0..w + h {
            match p.first() {
                None => return Some(c"Not enough numbers given after grid specification"),
                Some(&b',') => {}
                Some(_) => return Some(c"Invalid character in number list"),
            }
            p = &p[1..];
            if p.first() == Some(&b'S') {
                if i < w {
                    way_out += 1;
                } else {
                    way_in += 1;
                }
                p = &p[1..];
            }
            p = &p[digits(p)..];
        }
        if way_in != 1 || way_out != 1 {
            return Some(c"Puzzle must have one entrance and one exit");
        }
        if !p.is_empty() {
            return Some(c"Unexpected additional character at end of game description");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let (w, h) = (params.w, params.h);
        let mut state = State::blank(w, h);
        let mut numbers = Numbers { numbers: vec![0; (w + h) as usize], row_s: -1, col_s: -1 };
        let mut p = desc;
        let mut i = 0;

        while let Some((&c, rest)) = p.split_first() {
            let mut f = 0u32;
            match c {
                b'0'..=b'9' => f = (c - b'0') as u32,
                b'A'..=b'F' => f = (c - b'A') as u32 + 10,
                b'a'..=b'z' => i += (c - b'a') as i32,
                _ => {}
            }
            if f != 0 {
                let (x, y) = (i % w, i / w);
                assert!(NBITS[f as usize] == 2);
                state.sflags[i as usize] |= S_TRACK | S_CLUE;
                for d in [U, D, L, R] {
                    if f & d != 0 {
                        state.e_set(x, y, d, E_TRACK);
                    }
                }
            }
            i += 1;
            p = rest;
            if i == w * h {
                break;
            }
        }
        for i in 0..w + h {
            assert!(p.first() == Some(&b','));
            p = &p[1..];
            if p.first() == Some(&b'S') {
                if i < w {
                    numbers.col_s = i;
                } else {
                    numbers.row_s = i - w;
                }
                p = &p[1..];
            }
            numbers.numbers[i as usize] = atoi(p);
            p = &p[digits(p)..];
        }
        assert!(p.is_empty());

        state.numbers = Rc::new(numbers);
        state
    }

    fn solve(state: &State, curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let mut solved = curr.clone();
        let mut ret = tracks_solve(&mut solved, DIFFCOUNT).0;
        if ret < 1 {
            solved = state.clone();
            ret = tracks_solve(&mut solved, DIFFCOUNT).0;
        }

        if ret < 1 {
            Err(c"Unable to find solution")
        } else {
            Ok(move_string_diff(curr, &solved, true))
        }
    }

    fn can_format_as_text_now(_params: &Params) -> bool {
        true
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.w, state.h);
        let numbers = &state.numbers;
        let mut ret = String::with_capacity(((w * 2 + 4) * (h * 2 + 4) + 2) as usize);

        // The clues of the columns.
        ret.push_str("  ");
        for x in 0..w {
            ret.push(clue_char(numbers.numbers[x as usize]));
            ret.push(' ');
        }
        ret.push('\n');

        // The top edge.
        ret.push_str(" +");
        for _ in 0..w * 2 - 1 {
            ret.push('-');
        }
        ret.push_str("+\n");

        // A line of squares and a line of edges for each row.
        for y in 0..h {
            ret.push(if y == numbers.row_s { 'A' } else { ' ' });
            ret.push(if y == numbers.row_s { '-' } else { '|' });

            for x in 0..w {
                let f = state.e_dirs(x, y, E_TRACK);
                let sf = state.sflags[state.at(x, y)];
                ret.push(if sf & S_CLUE != 0 {
                    'C'
                } else if f == LU || f == RD {
                    '/'
                } else if f == LD || f == RU {
                    '\\'
                } else if f == UD {
                    '|'
                } else if f == LR {
                    '-'
                } else if sf & S_NOTRACK != 0 {
                    'x'
                } else {
                    ' '
                });

                if x < w - 1 {
                    ret.push(if f & R != 0 { '-' } else { ' ' });
                } else {
                    ret.push('|');
                }
            }
            ret.push(clue_char(numbers.numbers[(w + y) as usize]));
            ret.push('\n');

            if y == h - 1 {
                continue;
            }

            ret.push_str(" |");
            for x in 0..w {
                let f = state.e_dirs(x, y, E_TRACK);
                ret.push(if f & D != 0 { '|' } else { ' ' });
                ret.push(if x < w - 1 { ' ' } else { '|' });
            }
            ret.push('\n');
        }

        // The bottom edge, and the way out.
        ret.push_str(" +");
        for x in 0..w * 2 - 1 {
            ret.push(if x == numbers.col_s * 2 { '|' } else { '-' });
        }
        ret.push_str("+\n");

        ret.push_str("  ");
        for x in 0..w * 2 - 1 {
            ret.push(if x == numbers.col_s * 2 { 'B' } else { ' ' });
        }
        ret.push('\n');
        ret
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui {
            dragging: false,
            clearing: false,
            notrack: false,
            drag_sx: -1,
            drag_sy: -1,
            drag_ex: -1,
            drag_ey: -1,
            // (The C leaves these unset; they are off the grid here and
            // in the C.)
            clickx: -1,
            clicky: -1,
            curx: 1,
            cury: 1,
            cursor_active: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cursor_active = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.used_solve && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if is_cursor_select(button) && ui.cursor_active {
            let (gx, gy) = (ui.curx / 2, ui.cury / 2);
            let direction = cursor_direction(ui);
            let notrack = button == ffi::CURSOR_SELECT2;
            if direction != 0 && ui_can_flip_edge(state, gx, gy, direction, notrack) {
                let ef = state.e_flags(gx, gy, direction);
                return match (notrack, ef & (if notrack { E_NOTRACK } else { E_TRACK }) != 0) {
                    (_, true) => c"Clear",
                    (false, false) => c"Track",
                    (true, false) => c"X",
                };
            }
            if direction == 0 && ui_can_flip_square(state, gx, gy, notrack) {
                let sf = state.sflags[state.at(gx, gy)];
                return match (notrack, sf & (if notrack { S_NOTRACK } else { S_TRACK }) != 0) {
                    (_, true) => c"Clear",
                    (false, false) => c"Track",
                    (true, false) => c"X",
                };
            }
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
        let (w, h) = (state.w, state.h);
        let ds = ds.expect("a drawstate");
        let (gx, gy) = (ds.fromcoord(x), ds.fromcoord(y));

        // The mouse.

        if (ffi::LEFT_BUTTON..=ffi::RIGHT_BUTTON).contains(&button) {
            ui.cursor_active = false;
            ui.dragging = false;

            if !state.ingrid(gx, gy) {
                // No drag starts off the grid.
                ui.drag_sx = -1;
                ui.drag_sy = -1;
                return Move::Unused;
            }

            let sf = state.sflags[state.at(gx, gy)];
            if button == ffi::RIGHT_BUTTON {
                ui.notrack = true;
                ui.clearing = sf & S_NOTRACK != 0;
            } else {
                ui.notrack = false;
                ui.clearing = sf & S_TRACK != 0;
            }

            ui.clickx = x;
            ui.clicky = y;
            ui.drag_sx = gx;
            ui.drag_ex = gx;
            ui.drag_sy = gy;
            ui.drag_ey = gy;

            return Move::UiUpdate;
        }

        if (ffi::LEFT_DRAG..=ffi::RIGHT_DRAG).contains(&button) {
            ui.cursor_active = false;
            update_ui_drag(state, ui, gx, gy);
            return Move::UiUpdate;
        }

        if (ffi::LEFT_RELEASE..=ffi::RIGHT_RELEASE).contains(&button) {
            ui.cursor_active = false;
            if ui.dragging && (ui.drag_sx != ui.drag_ex || ui.drag_sy != ui.drag_ey) {
                let dragged = copy_and_apply_drag(state, ui);
                ui.dragging = false;
                return Move::Make(move_string_diff(state, &dragged, false));
            }

            // A click, or a drag within one square (which is ended, so
            // that an undo does not bring it back).
            ui.dragging = false;

            // Where the button went down decides what was clicked:
            // that is easier to place with care than where it came up.
            let (x, y) = (ui.clickx, ui.clicky);
            let (cx, cy) = (ds.centered_coord(gx), ds.centered_coord(gy));

            if !state.ingrid(gx, gy) || ds.fromcoord(x) != gx || ds.fromcoord(y) != gy {
                return Move::UiUpdate;
            }

            let notrack = button == ffi::RIGHT_RELEASE;
            if (x - cx).abs().max((y - cy).abs()) < ds.tile() / 4 {
                if ui_can_flip_square(state, gx, gy, notrack) {
                    return Move::Make(square_flip_str(state, gx, gy, notrack));
                }
                return Move::UiUpdate;
            }
            let direction = if (x - cx).abs() < (y - cy).abs() {
                // Nearest the top or bottom edge.
                if y < cy {
                    U
                } else {
                    D
                }
            } else if x < cx {
                L
            } else {
                R
            };
            if ui_can_flip_edge(state, gx, gy, direction, notrack) {
                return Move::Make(edge_flip_str(state, gx, gy, direction, notrack));
            }
            return Move::UiUpdate;
        }

        // The keyboard.

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            let ddx = (button == ffi::CURSOR_RIGHT) as i32 - (button == ffi::CURSOR_LEFT) as i32;
            let ddy = (button == ffi::CURSOR_DOWN) as i32 - (button == ffi::CURSOR_UP) as i32;

            if !ui.cursor_active {
                ui.cursor_active = true;
                return Move::UiUpdate;
            }

            ui.curx += ddx;
            ui.cury += ddy;
            if ui.curx % 2 == 0 && ui.cury % 2 == 0 {
                // Not on the corners of squares: centres and edges only.
                ui.curx += ddx;
                ui.cury += ddy;
            }
            ui.curx = ui.curx.max(1).min(2 * w - 1);
            ui.cury = ui.cury.max(1).min(2 * h - 1);
            return Move::UiUpdate;
        }

        if is_cursor_select(button) {
            if !ui.cursor_active {
                ui.cursor_active = true;
                return Move::UiUpdate;
            }
            if ui.curx % 2 == 0 && ui.cury % 2 == 0 {
                return Move::UiUpdate; // a corner (which cannot happen)
            }

            let (gx, gy) = (ui.curx / 2, ui.cury / 2);
            let direction = cursor_direction(ui);
            let notrack = button == ffi::CURSOR_SELECT2;

            if direction != 0 && ui_can_flip_edge(state, gx, gy, direction, notrack) {
                return Move::Make(edge_flip_str(state, gx, gy, direction, notrack));
            } else if direction == 0 && ui_can_flip_square(state, gx, gy, notrack) {
                return Move::Make(square_flip_str(state, gx, gy, notrack));
            }
            return Move::UiUpdate;
        }

        Move::Unused
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let mut ret = state.clone();
        let mut p = mv;
        let mut move_is_solve = false;

        while let Some((&c, rest)) = p.split_first() {
            match c {
                b'S' => {
                    ret.used_solve = true;
                    move_is_solve = true;
                    p = rest;
                }
                b'T' | b't' | b'N' | b'n' => {
                    // Set or clear a track, or a mark for none.
                    let (&d, rest) = rest.split_first()?;
                    let (x, rest) = scan_int(rest)?;
                    let rest = rest.strip_prefix(b",")?;
                    let (y, rest) = scan_int(rest)?;
                    if !state.ingrid(x, y) {
                        return None;
                    }

                    let f = if c == b'T' || c == b't' { S_TRACK } else { S_NOTRACK };
                    let set = c == b'T' || c == b'N';

                    if d == b'S' {
                        if !ui_can_flip_square(&ret, x, y, f == S_NOTRACK) && !move_is_solve {
                            return None;
                        }
                        let i = ret.at(x, y);
                        if set {
                            ret.sflags[i] |= f;
                        } else {
                            ret.sflags[i] &= !f;
                        }
                    } else {
                        let df = match d {
                            b'R' => R,
                            b'U' => U,
                            b'L' => L,
                            b'D' => D,
                            _ => return None,
                        };
                        if !ui_can_flip_edge(&ret, x, y, df, f == S_NOTRACK) && !move_is_solve {
                            return None;
                        }
                        if set {
                            ret.e_set(x, y, df, f);
                        } else {
                            ret.e_clear(x, y, df, f);
                        }
                    }
                    p = rest;
                }
                b'H' => {
                    tracks_solve(&mut ret, DIFFCOUNT);
                    p = rest;
                }
                _ => return None,
            }
            match p.first() {
                Some(&b';') => p = &p[1..],
                Some(_) => return None,
                None => {}
            }
        }

        check_completion(&mut ret, true);
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let tile = (tilesize / 6) * 6;
        let border = border_for(tilesize);
        ((params.w + 2) * tile + 2 * border, (params.h + 2) * tile + 2 * border)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.sz6 = tilesize / 6;
        ds.border = border_for(tilesize);
        ds.grid_line_all = (ds.tile() / 16).max(1);
        ds.grid_line_br = ds.grid_line_all / 2;
        ds.grid_line_tl = ds.grid_line_all - ds.grid_line_br;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        fe.mkhighlight_raw(&mut ret, COL_BACKGROUND, -1, COL_TRACK_BACKGROUND);
        let mut set = |c: i32, rgb: [f32; 3]| ret[c as usize * 3..c as usize * 3 + 3].copy_from_slice(&rgb);

        set(COL_TRACK_CLUE, [0.0; 3]);
        set(COL_TRACK, [0.5; 3]);
        set(COL_CLUE, [0.0; 3]);
        set(COL_GRID, [0.75; 3]);
        set(COL_ERROR_BACKGROUND, [1.0; 3]);
        set(COL_SLEEPER, [0.5, 0.4, 0.1]);
        set(COL_ERROR, [1.0, 0.0, 0.0]);
        set(COL_DRAGON, [0.0, 0.0, 1.0]);
        set(COL_DRAGOFF, [0.8, 0.8, 1.0]);
        set(COL_FLASH, [1.0, 1.0, 1.0]);
        set(COL_CURSOR, [1.0, 0.5, 0.5]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let sz = (state.w * state.h) as usize;
        DrawState {
            sz6: 0,
            border: 0,
            grid_line_all: 0,
            grid_line_tl: 0,
            grid_line_br: 0,
            started: false,
            w: state.w,
            h: state.h,
            flags: vec![0; sz],
            flags_drag: vec![0; sz],
            num_errors: vec![0; (state.w + state.h) as usize],
        }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        _old: Option<&State>,
        state: &State,
        _dir: i32,
        ui: &Ui,
        _anim_time: f32,
        flash_time: f32,
    ) {
        let (w, h) = (ds.w, ds.h);
        let tile = ds.tile();
        let mut force = false;

        if !ds.started {
            // The letters at the ends of the track.
            let tsz = tile / 2;
            let align = ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE;
            dr.text(
                ds.centered_coord(-1),
                ds.centered_coord(state.numbers.row_s),
                ffi::FONT_VARIABLE,
                tsz,
                align,
                COL_CLUE,
                "A",
            );
            dr.text(
                ds.centered_coord(state.numbers.col_s),
                ds.centered_coord(state.h),
                ffi::FONT_VARIABLE,
                tsz,
                align,
                COL_CLUE,
                "B",
            );

            dr.rect(
                ds.coord(0) - ds.grid_line_br,
                ds.coord(0) - ds.grid_line_br,
                w * tile + ds.grid_line_all,
                h * tile + ds.grid_line_all,
                COL_GRID,
            );

            dr.update(0, 0, (w + 2) * tile + 2 * ds.border, (h + 2) * tile + 2 * ds.border);

            ds.started = true;
            force = true;
        }

        for i in 0..(w + h) as usize {
            if force || state.num_errors[i] != ds.num_errors[i] {
                ds.num_errors[i] = state.num_errors[i];
                let error = ds.num_errors[i] != 0;
                draw_clue(
                    dr,
                    ds,
                    w,
                    state.numbers.numbers[i],
                    i as i32,
                    if error { COL_ERROR } else { COL_CLUE },
                    if error { COL_ERROR_BACKGROUND } else { COL_BACKGROUND },
                );
            }
        }

        let drag_state = ui.dragging.then(|| copy_and_apply_drag(state, ui));

        for x in 0..w {
            for y in 0..h {
                let i = (y * w + x) as usize;
                let mut flashing = 0;
                if flash_time > 0.0 {
                    let flashpos =
                        ((state.sflags[i] >> S_FLASH_SHIFT) & S_FLASH_MASK) as f32 / S_FLASH_MASK as f32;
                    if flash_time > FLASH_TIME / 2.0 * flashpos
                        && flash_time <= FLASH_TIME / 2.0 * (flashpos + 1.0)
                    {
                        flashing = DS_FLASH;
                    }
                }

                let f = s2d_flags(state, x, y, ui) | flashing;
                let f_d = drag_state.as_ref().map_or(f, |drag| s2d_flags(drag, x, y, ui));

                if f != ds.flags[i] || f_d != ds.flags_drag[i] || force {
                    ds.flags[i] = f;
                    ds.flags_drag[i] = f_d;
                    draw_square(dr, ds, x, y, f, f_d);
                }
            }
        }
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.completed && new.completed && !new.used_solve {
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
        if !ui.cursor_active {
            return None;
        }
        let off = ds.halfsz() / 4;
        let (mut cx, mut cy) = (ds.coord(ui.curx / 2) + off, ds.coord(ui.cury / 2) + off);
        let (mut cw, mut ch) = (ds.tile() - 2 * off + 1, ds.tile() - 2 * off + 1);

        if ui.curx % 2 == 0 {
            // The left edge.
            cx -= off;
            cw = 2 * off + 1;
        }
        if ui.cury % 2 == 0 {
            // The top edge.
            cy -= off;
            ch = 2 * off + 1;
        }
        Some((cx, cy, cw, ch))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

crate::export_game!(tracks, Tracks);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): a steam train runs
// the finished track from A to B, puffing, the rails turning the victory
// colour behind it, and stops at the far end.

use crate::celebrate as party;

/// The middle of each side the track crosses, from the side it comes in
/// by to the side it leaves by, in pixels.
fn scene_route(ds: &DrawState, state: &State) -> Vec<(f32, f32)> {
    let tile = ds.tile() as f32;
    let centre = |x: i32, y: i32| (ds.centered_coord(x) as f32, ds.centered_coord(y) as f32);
    let (mut x, mut y, mut from) = (0, state.numbers.row_s, L);
    let mut route = Vec::new();
    let (cx, cy) = centre(x, y);
    route.push((cx - tile / 2.0, cy));
    for _ in 0..state.w * state.h {
        if x < 0 || y < 0 || x >= state.w || y >= state.h {
            break;
        }
        let out = state.e_dirs(x, y, E_TRACK) & !from;
        let (dx, dy, back) = match out {
            R => (1, 0, L),
            U => (0, -1, D),
            L => (-1, 0, R),
            D => (0, 1, U),
            _ => break,
        };
        let (cx, cy) = centre(x, y);
        let end = (cx + dx as f32 * tile / 2.0, cy + dy as f32 * tile / 2.0);
        if out != flip(from) {
            // A bend: round the corner of the square that the two
            // sides share, as the rails go.
            let begin = *route.last().expect("the way in");
            let corner = (begin.0 + end.0 - cx, begin.1 + end.1 - cy);
            let angle = |p: (f32, f32)| unsafe {
                crate::sys::atan2((p.1 - corner.1) as f64, (p.0 - corner.0) as f64) as f32
            };
            let (a, mut b) = (angle(begin), angle(end));
            if b - a > party::TURN / 2.0 {
                b -= party::TURN;
            } else if a - b > party::TURN / 2.0 {
                b += party::TURN;
            }
            for k in 1..6 {
                let at = a + (b - a) * k as f32 / 6.0;
                route.push((corner.0 + tile / 2.0 * party::cos(at), corner.1 + tile / 2.0 * party::sin(at)));
            }
        }
        route.push(end);
        (x, y, from) = (x + dx, y + dy, back);
    }
    route
}

fn scene_length(state: &State) -> f32 {
    // A longer track takes longer, within reason.
    let squares = state.sflags.iter().filter(|&&f| f & S_TRACK != 0).count();
    (1.6 + 0.09 * squares as f32).clamp(2.6, 5.0)
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let tile = ds.tile() as f32;
    let route = scene_route(ds, state);
    if route.len() < 2 || tile < 6.0 {
        return;
    }
    let path = party::Path::new(route);
    let total = path.total();
    let place = |s: f32| path.place(s);

    // The engine pulls two wagons; it leaves the first square as the
    // scene begins and stops in the last, its run eased at both ends.
    let run = scene_length(state) - 0.5;
    let p = party::phase(t, 0.0, run);
    let eased = p * p * (3.0 - 2.0 * p);
    let gap = tile * 0.78;
    let front = tile * 0.4 + (total - tile * 0.9) * eased;

    // The rails behind the engine turn the victory colour.
    for side in [-1.0f32, 1.0] {
        path.trace(dr, 0.0, front, side * tile / 6.0, tile / 8.0 + 1.0, party::VICTORY);
    }

    // Steam, left behind where the engine was a moment ago.
    let speed = (total / run).max(1.0);
    let puffs = (front / (tile * 0.8)) as i32;
    for k in (puffs - 8).max(0)..=puffs {
        let at = k as f32 * tile * 0.8;
        let age = (front - at) / speed + if p >= 1.0 { t - run } else { 0.0 };
        let (x, y, _) = place(at);
        party::puff(dr, x, y - tile * 0.15, tile * 0.9, age / 0.9, k as u32 + 3, party::PALE);
    }

    const BODY: [(f32, f32); 4] = [(-0.3, -0.19), (0.3, -0.19), (0.3, 0.19), (-0.3, 0.19)];
    for (car, colour) in [(2, party::GREEN), (1, party::BLUE), (0, party::RED)] {
        let s = front - car as f32 * gap;
        if s < 0.0 {
            continue; // not on the board yet
        }
        let (x, y, a) = place(s);
        // The coupling to the one in front.
        if car > 0 {
            let (fx, fy, _) = place(s + gap);
            dr.thick_line((tile / 14.0).max(1.0), x, y, fx, fy, party::BLACK);
        }
        party::shape(dr, x, y, tile, a, &BODY, colour, party::BLACK);
        if car == 0 {
            // The cab at the back, the boiler's dome and the chimney.
            party::shape(
                dr,
                x,
                y,
                tile,
                a,
                &[(-0.3, -0.19), (-0.1, -0.19), (-0.1, 0.19), (-0.3, 0.19)],
                party::BLACK,
                party::BLACK,
            );
            let (c, sn) = (party::cos(a), party::sin(a));
            let r = (tile * 0.07).max(1.0) as i32;
            dr.circle(
                (x + tile * 0.05 * c) as i32,
                (y + tile * 0.05 * sn) as i32,
                r,
                party::GOLD,
                party::BLACK,
            );
            dr.circle(
                (x + tile * 0.2 * c) as i32,
                (y + tile * 0.2 * sn) as i32,
                r,
                party::BLACK,
                party::BLACK,
            );
        } else {
            // A load.
            let r = (tile * 0.09).max(1.0) as i32;
            dr.circle(x as i32, y as i32, r, party::GOLD, party::BLACK);
        }
    }

    // Arrived: a toot of the whistle.
    let (x, y, _) = place(front);
    party::burst(dr, x, y, tile * 1.2, party::phase(t, run, run + 0.5), 10, 5, party::GOLD);
    let side = (state.w.max(state.h) + 2) * ds.tile() + 2 * ds.border;
    dr.update(0, 0, side, side);
}

pub static SCENE: party::Scene =
    crate::scene!(c"Train Tracks", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use crate::util::with_original_generators;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_tracks: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_tracks) }
    }

    const KEYS: &str = "\u{8}\u{1b}";

    fn params(text: &str) -> Params {
        let mut p = Tracks::default_params();
        Tracks::decode_params(&mut p, text.as_bytes());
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

    /// A description as the C makes it.
    fn c_desc(text: &str, seed: &str) -> String {
        with_c_params(text, |p| unsafe {
            let rs = cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int);
            let mut aux: *mut c_char = core::ptr::null_mut();
            let desc = c().0.new_desc.unwrap()(p, rs as *mut _, &mut aux, false);
            let out = CStr::from_ptr(desc).to_str().unwrap().into();
            free(desc as *mut c_void);
            cref_random_free(rs);
            out
        })
    }

    /// The same from the Rust.
    fn rust_desc(text: &str, seed: &str) -> String {
        let p = params(text);
        assert_eq!(Tracks::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Tracks::new_desc(&p, &mut rs, false);
        assert_eq!(Tracks::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        made.desc
    }

    fn c_validate_params(text: &str, full: bool) -> Option<String> {
        with_c_params(text, |p| unsafe {
            let err = c().0.validate_params.unwrap()(p, full);
            (!err.is_null()).then(|| CStr::from_ptr(err).to_str().unwrap().into())
        })
    }

    fn c_validate_desc(text: &str, desc: &[u8]) -> Option<String> {
        with_c_params(text, |p| unsafe {
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let err = c().0.validate_desc.unwrap()(p, desc.as_ptr());
            (!err.is_null()).then(|| CStr::from_ptr(err).to_str().unwrap().into())
        })
    }

    /// The board as text after the C has made some moves on a new game,
    /// each followed by whether it is finished; or which move it
    /// refused.
    fn c_play(p: &str, desc: &str, moves: &[&str]) -> Result<Vec<(String, i32)>, usize> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let mut state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut out = Vec::new();
            let mut refused = None;
            let text = |state| {
                let t = g.text_format.unwrap()(state);
                let s = CStr::from_ptr(t).to_str().unwrap().into();
                free(t as *mut c_void);
                (s, g.status.unwrap()(state))
            };
            out.push(text(state));
            for (k, mv) in moves.iter().enumerate() {
                let mv = alloc::ffi::CString::new(*mv).unwrap();
                let next = g.execute_move.unwrap()(state, mv.as_ptr());
                if next.is_null() {
                    refused = Some(k);
                    break;
                }
                g.free_game.unwrap()(state);
                state = next;
                out.push(text(state));
            }
            g.free_game.unwrap()(state);
            refused.map_or(Ok(out), Err)
        })
    }

    /// The same from the Rust.
    fn rust_play(p: &str, desc: &str, moves: &[&str]) -> Result<Vec<(String, i32)>, usize> {
        let mut state = game(p, desc);
        let text = |state: &State| (Tracks::text_format(state), Tracks::status(state));
        let mut out = vec![text(&state)];
        for (k, mv) in moves.iter().enumerate() {
            state = Tracks::execute_move(&state, mv.as_bytes()).ok_or(k)?;
            out.push(text(&state));
        }
        Ok(out)
    }

    /// What the C's Solve says, after some moves, or why it cannot.
    fn c_solve(p: &str, desc: &str, moves: &[&str]) -> Result<String, String> {
        with_c_params(p, |params| unsafe {
            let g = &c().0;
            let desc = alloc::ffi::CString::new(desc).unwrap();
            let state = g.new_game.unwrap()(core::ptr::null_mut(), params, desc.as_ptr());
            let mut curr = g.dup_game.unwrap()(state);
            for mv in moves {
                let mv = alloc::ffi::CString::new(*mv).unwrap();
                let next = g.execute_move.unwrap()(curr, mv.as_ptr());
                assert!(!next.is_null());
                g.free_game.unwrap()(curr);
                curr = next;
            }
            let mut err: *const c_char = core::ptr::null();
            let mv = g.solve.unwrap()(state, curr, core::ptr::null(), &mut err);
            let out = if mv.is_null() {
                Err(CStr::from_ptr(err).to_str().unwrap().into())
            } else {
                let out = CStr::from_ptr(mv).to_str().unwrap().into();
                free(mv as *mut c_void);
                Ok(out)
            };
            g.free_game.unwrap()(state);
            g.free_game.unwrap()(curr);
            out
        })
    }

    fn rust_solve(p: &str, desc: &str, moves: &[&str]) -> Result<String, String> {
        let state = game(p, desc);
        let mut curr = state.clone();
        for mv in moves {
            curr = played(&curr, mv);
        }
        Tracks::solve(&state, &curr, None).map_err(|e| e.to_str().unwrap().into())
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Tracks::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Tracks::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Tracks::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("4x4de", 6),
            ("4x4dt", 4),
            ("4x4dh", 4),
            ("5x4de", 6),
            ("4x6dt", 6),
            ("5x5dh", 6),
            ("6x6de", 6),
            ("6x6dto", 6),
            ("8x8de", 6),
            ("8x8dt", 6),
            ("8x8dh", 6),
            ("8x8dho", 4),
            ("10x8dt", 4),
            ("7x11dh", 4),
            ("10x10de", 4),
            ("10x10dt", 4),
            ("10x10dh", 4),
            ("15x10dt", 3),
            ("12x12dh", 3),
            ("15x15de", 2),
            ("15x15dt", 2),
            ("15x15dh", 2),
        ] {
            for seed in 0..seeds {
                let seed = format!("desc{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn matches_c_on_presets() {
        for (i, (w, h, diff)) in PRESETS.iter().enumerate() {
            let p = format!("{w}x{h}d{}", DIFFCHARS[*diff as usize] as char);
            for seed in 0..3 {
                compare(c(), &tracks, Some(&p), &format!("preset{i}-{seed}"), seed, 300, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in ["4x4de", "5x4dt", "4x7dh", "6x6deo", "9x7dt", "12x12dh", "13x6dto"] {
            for seed in 0..3 {
                compare(c(), &tracks, Some(p), &format!("other{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn params_match_c() {
        for text in [
            "8x8dt", "8", "5x9de", "7x6dho", "10x10d", "10x10dx", "10x10dxo", "6x6o", "6dh", "9x4do", "0x0",
            "",
        ] {
            let p = params(text);
            for full in [false, true] {
                let c_text: String = with_c_params(text, |cp| unsafe {
                    let t = c().0.encode_params.unwrap()(cp, full);
                    let out = CStr::from_ptr(t).to_str().unwrap().into();
                    free(t as *mut c_void);
                    out
                });
                assert_eq!(Tracks::encode_params(&p, full), c_text, "{text} {full}");
            }
        }
        assert_eq!(params("7x6dho"), Params { w: 7, h: 6, diff: DIFF_HARD, single_ones: false });
        assert_eq!(Tracks::fetch_preset(0).unwrap().0, "8x8 Easy");
        assert_eq!(Tracks::fetch_preset(11).unwrap().0, "15x15 Hard");
        assert!(Tracks::fetch_preset(12).is_none() && Tracks::fetch_preset(-1).is_none());
        assert_eq!(Tracks::configure(&params("7x6dho")).len(), 4);
    }

    #[test]
    fn validate_params_matches_c() {
        for p in ["8x8", "4x4", "3x8", "8x3", "0x0", "-4x8", "4x200", "50000x50000", "46341x46341"] {
            for full in [false, true] {
                let ours = Tracks::validate_params(&params(p), full).map(|e| e.to_str().unwrap().into());
                assert_eq!(ours, c_validate_params(p, full), "{p}");
            }
        }
    }

    #[test]
    fn validate_desc_matches_c() {
        let good = rust_desc("4x4de", "v");
        let mut cases: Vec<(&str, String)> = [
            "",
            "p",
            "p,S1,1,1,1,S1,1,1,1",
            "p,1,1,1,1,1,1,1,1",
            "p,S1,S1,1,1,S1,1,1,1",
            "p,S1,1,1,1,S1,S1,1,1",
            "p,1,1,1,1,S1,1,1,1",
            "p,S1,1,1,1,S1,1,1",
            "p,S1,1,1,1,S1,1,1,1,1",
            "p,S1,1,1,1,S1,1,1,1x",
            "p,S1,1,1,1,S1,1,1,1,",
            "pS1,1,1,1,S1,1,1,1",
            "p,S,,,,S,,,",
            "p,S-1,1,1,1,S1,1,1,1",
            "p,S1,1,1,1,1S,1,1,1",
            "p,S999999999999,1,1,1,S1,1,1,1",
            "7o,S1,1,1,1,S1,1,1,1",
            "1o,S1,1,1,1,S1,1,1,1",
            "Fo,S1,1,1,1,S1,1,1,1",
            "3o,S1,1,1,1,S1,1,1,1",
            "0o,S1,1,1,1,S1,1,1,1",
            "5nA,1,1,1,S4,S4,1,1,1",
            "5nA5,1,1,1,S4,S4,1,1,1",
            "Go,S1,1,1,1,S1,1,1,1",
            "!",
            "o,S1,1,1,1,S1,1,1,1",
            "q,S1,1,1,1,S1,1,1,1",
            "zz,S1,1,1,1,S1,1,1,1",
            "ob,S1,1,1,1,S1,1,1,1",
            "3333333333333333,S1,1,1,1,S1,1,1,1",
            "33333333333333333,S1,1,1,1,S1,1,1,1",
        ]
        .iter()
        .map(|d| ("4x4", d.to_string()))
        .collect();
        cases.push(("4x4", good.clone()));
        cases.push(("4x4", format!("{good},1")));
        cases.push(("5x4", good.clone()));
        cases.push(("4x5", good));
        for (p, desc) in cases {
            let ours = Tracks::validate_desc(&params(p), desc.as_bytes()).map(|e| e.to_str().unwrap().into());
            assert_eq!(ours, c_validate_desc(p, desc.as_bytes()), "{p} {desc}");
        }
    }

    /// The example in the C's own notes.
    const NOTED: (&str, &str) = ("8x8", "d9s5c6zgAa,1,4,1,4,4,3,S3,5,2,2,4,S5,3,3,5,1");

    #[test]
    fn solve_matches_c() {
        let (p, desc) = NOTED;
        let solution = rust_solve(p, desc, &[]).unwrap();
        assert_eq!(c_solve(p, desc, &[]).unwrap(), solution);
        let done = played(&game(p, desc), &solution);
        assert!(done.used_solve && done.completed && Tracks::status(&done) == 1);

        for (p, seeds) in [("4x4de", 4), ("6x5dt", 6), ("8x8dh", 6), ("10x10dt", 4), ("15x15dh", 2)] {
            for seed in 0..seeds {
                let desc = rust_desc(p, &format!("solve{seed}"));
                let solution = rust_solve(p, &desc, &[]).unwrap();
                assert_eq!(c_solve(p, &desc, &[]).unwrap(), solution, "{p} {desc}");
                let state = game(p, &desc);
                let done = played(&state, &solution);
                assert!(done.completed, "{p} {desc}");

                // From part of the way there, and from a mistake (which
                // Solve gets round by starting again).
                let first = solution.split(';').take(4).collect::<Vec<&str>>().join(";");
                assert_eq!(rust_solve(p, &desc, &[&first]), c_solve(p, &desc, &[&first]), "{p} {desc}");
                let blank = (0..state.sflags.len())
                    .find(|&i| done.sflags[i] & S_TRACK != 0 && state.e_count_at(i, E_TRACK) == 0);
                if let Some(i) = blank {
                    let wrong = format!("NS{},{}", i as i32 % state.w, i as i32 / state.w);
                    let ours = rust_solve(p, &desc, &[&wrong]);
                    assert_eq!(ours, c_solve(p, &desc, &[&wrong]), "{p} {desc}");
                    assert!(played(&played(&state, &wrong), &ours.unwrap()).completed);
                }
            }
        }
    }

    #[test]
    fn solve_says_when_it_cannot() {
        // A track of seven squares to lay with no clue but its ends is
        // more than one puzzle, and numbers nothing fits are none.
        for desc in ["5nA,1,1,2,S3,S2,2,2,1", "5nA,4,4,4,S4,S1,1,1,1", "5nA,0,0,0,S0,S0,0,0,0"] {
            let ours = rust_solve("4x4", desc, &[]);
            assert_eq!(ours, c_solve("4x4", desc, &[]), "{desc}");
            assert_eq!(ours, Err("Unable to find solution".into()), "{desc}");
        }
    }

    /// In along the top row and out down the last column.
    const SMALL: (&str, &str) = ("4x4", "5nA,1,1,1,S4,S4,1,1,1");

    #[test]
    fn moves_match_c() {
        let (p, desc) = SMALL;
        let moves = [
            "TS1,0",
            "NS0,2",
            "ND0,2",
            "nS0,2",
            "TR1,0",
            "tR1,0",
            "TL2,0",
            "NU1,2",
            "nD1,1",
            "TS2,2",
            "tS2,2",
            "TR2,0;TD3,0",
            "",
            "TD3,1",
            "TS1,3",
            "tS1,3",
            "NS1,1;NS2,1;NR1,1",
            "H",
            "tD3,1",
            "S;TD3,1",
            "S",
            "NU 1, 2",
        ];
        let ours = rust_play(p, desc, &moves).unwrap();
        assert_eq!(ours, c_play(p, desc, &moves).unwrap());
        let status: Vec<i32> = ours.iter().map(|(_, status)| *status).collect();
        assert_eq!(status[13..], [0, 1, 0, 1, 1, 1, 0, 1, 1, 1]);
        assert_eq!(
            ours[14].0,
            "  1 1 1 4 \n +-------+\n\
             A-C-----\\|4\n |      ||\n \
             |      ||1\n |      ||\n \
             |      ||1\n |      ||\n \
             |      C|1\n +------|+\n        B\n"
        );

        // What Solve gives is played as the C plays it.
        let solution = rust_solve(p, desc, &[]).unwrap();
        let ours = rust_play(p, desc, &["TS1,1", &solution, "tS1,1"]).unwrap();
        assert_eq!(ours, c_play(p, desc, &["TS1,1", &solution, "tS1,1"]).unwrap());
    }

    #[test]
    fn bad_moves_match_c() {
        let (p, desc) = SMALL;
        for mv in [
            "X",
            "T",
            "TR",
            "TR1",
            "TR1,",
            "TR,1",
            "TR4,0",
            "TR1,4",
            "TR-1,0",
            "TR1,-1",
            "TX1,0",
            "TR3,1",
            "TU1,0",
            "TD1,3",
            "TL0,1",
            "TR0,0",
            "TL1,0",
            "TU3,3",
            "NS0,0",
            "TS0,0",
            "tS3,3",
            "NR0,0",
            "NU3,3",
            "NL0,0",
            "TR1,0x",
            "TR1,0;",
            "TR1,0;;",
            "TR1,0;X",
            "TR1,0;TR1,0",
            "TR1,0;NR1,0",
            "TR1,0;NS1,0",
            "NS1,1;TS1,1",
            "NS1,1;TR1,1",
            "NR1,1;TR1,1",
            "NR1,1;TL2,1",
            "TS1,1;NS1,1",
            "TR1,1;TD1,1;TL1,1",
            "TR1,1;TR2,1;TD2,1",
            "tR1,0",
            "nS1,1",
            "S",
            "H",
            "SH",
            "HS",
            "S;TR0,0",
            "S;NS0,0;TU3,3",
            "S;TR3,1",
            "S;TS4,4",
            "TS1,0;S;NS1,0",
            " TR1,0",
            "TR+1,0",
            "TR1,+0",
            "TR1 ,0",
            "TR1,0 ",
            "ts1,0",
            "TS1,0\n",
        ] {
            let ours = rust_play(p, desc, &[mv]);
            assert_eq!(ours, c_play(p, desc, &[mv]), "{mv:?}");
        }
    }

    #[test]
    fn clues_too_large_for_a_character_are_question_marks() {
        assert_eq!(clue_char(0), '0');
        assert_eq!(clue_char(9), '9');
        assert_eq!(clue_char(10), 'A');
        assert_eq!(clue_char(35), 'Z');
        assert_eq!(clue_char(36), '[');
        assert_eq!(clue_char(71), '~');
        assert_eq!(clue_char(72), '?');
        assert_eq!(clue_char(-1), '/');
        assert_eq!(clue_char(-16), ' ');
        assert_eq!(clue_char(-17), '?');
        assert_eq!(clue_char(i32::MAX), '?');
        assert_eq!(clue_char(i32::MIN), '?');

        let desc = "5nA,72,36,200,S4,S4,71,999999,1";
        let ours = rust_play("4x4", desc, &["TS1,1"]).unwrap();
        assert_eq!(ours, c_play("4x4", desc, &["TS1,1"]).unwrap());
        assert!(ours[0].0.starts_with("  ? [ ? 4 \n"));
    }

    #[test]
    fn a_finished_track_that_cannot_be_followed_still_finishes() {
        // A track of one square: the C divides by zero to space out the
        // flash.
        let one = game("4x4", "lCc,S1,0,0,0,0,0,0,S1");
        let done = played(&one, "NS1,1");
        assert!(done.completed && Tracks::status(&done) == 1);
        assert!(done.sflags.iter().all(|f| f >> S_FLASH_SHIFT & S_FLASH_MASK == 0));

        // A way in to the middle of the track: the C stays there until
        // its count has spilt into the edges of the square, and leaves
        // tracks nobody laid.
        let middle = game("4x4", "AkAc,S4,0,0,0,1,S1,1,1");
        assert!(!middle.completed);
        let done = played(&middle, "TD0,1");
        assert!(done.completed && Tracks::status(&done) == 1);
        assert_eq!(done.e_dirs(0, 1, E_TRACK), UD);

        // And a proper one is numbered from the way in to the way out.
        let (p, desc) = SMALL;
        let done = played(&game(p, desc), "TR1,0;TR2,0;TD3,0;TD3,1");
        assert!(done.completed);
        let along: Vec<u32> =
            [0, 1, 2, 3, 7, 11, 15].iter().map(|&i| done.sflags[i] >> S_FLASH_SHIFT & S_FLASH_MASK).collect();
        assert_eq!(along, [0, 42, 84, 126, 168, 210, 252]);
    }

    fn ui() -> Ui {
        let mut ui = Tracks::new_ui(None);
        ui.cursor_active = false;
        ui
    }

    fn drawstate(state: &State, tilesize: i32) -> DrawState {
        let sz6 = tilesize / 6;
        let all = (sz6 * 6 / 16).max(1);
        DrawState {
            sz6,
            border: border_for(tilesize),
            grid_line_all: all,
            grid_line_tl: all - all / 2,
            grid_line_br: all / 2,
            started: false,
            w: state.w,
            h: state.h,
            flags: vec![0; state.sflags.len()],
            flags_drag: vec![0; state.sflags.len()],
            num_errors: vec![0; (state.w + state.h) as usize],
        }
    }

    #[test]
    fn sizes_are_whole_sixths() {
        let p = params("8x6");
        assert_eq!(Tracks::compute_size(&p, 33, None), (10 * 30 + 6, 8 * 30 + 6));
        assert_eq!(Tracks::compute_size(&p, 48, None), (10 * 48 + 12, 8 * 48 + 12));
        assert_eq!(Tracks::compute_size(&p, 5, None), (0, 0));
        assert_eq!((border_for(33), border_for(30), border_for(47), border_for(48)), (3, 0, 5, 6));
    }

    #[test]
    fn the_mouse_lays_tracks_and_marks() {
        let s = game(SMALL.0, SMALL.1);
        let ds = drawstate(&s, 33);
        assert_eq!((ds.tile(), ds.border), (30, 3));
        let mut ui = ui();
        // The middle of a square, and a way off towards an edge.
        let at = |x: i32, tenths: i32| ds.centered_coord(x) + 3 * tenths;
        let go = |s: &State, ui: &mut Ui, x: i32, y: i32, b: i32| {
            Tracks::interpret_move(s, ui, Some(&ds), x, y, b)
        };
        let click = |s: &State, ui: &mut Ui, x: i32, y: i32, right: bool| {
            let (down, up) = if right {
                (ffi::RIGHT_BUTTON, ffi::RIGHT_RELEASE)
            } else {
                (ffi::LEFT_BUTTON, ffi::LEFT_RELEASE)
            };
            assert_eq!(go(s, ui, x, y, down), Move::UiUpdate);
            go(s, ui, x, y, up)
        };

        // The middle of a square is the square, and near an edge is the
        // edge.
        assert_eq!(click(&s, &mut ui, at(1, 0), at(1, 0), false), Move::Make("TS1,1".into()));
        assert_eq!(click(&s, &mut ui, at(1, 2), at(1, -2), true), Move::Make("NS1,1".into()));
        assert_eq!(click(&s, &mut ui, at(1, 4), at(1, 1), false), Move::Make("TR1,1".into()));
        assert_eq!(click(&s, &mut ui, at(1, -4), at(1, 1), false), Move::Make("TL1,1".into()));
        assert_eq!(click(&s, &mut ui, at(1, 1), at(1, -4), false), Move::Make("TU1,1".into()));
        assert_eq!(click(&s, &mut ui, at(1, 1), at(1, 4), true), Move::Make("ND1,1".into()));
        let t = played(&s, "TS1,1;TR1,1;ND1,1");
        assert_eq!(click(&t, &mut ui, at(1, 0), at(1, 0), false), Move::Make("tS1,1".into()));
        assert_eq!(click(&t, &mut ui, at(1, 4), at(1, 1), false), Move::Make("tR1,1".into()));
        assert_eq!(click(&t, &mut ui, at(2, -4), at(1, 1), false), Move::Make("tL2,1".into()));
        assert_eq!(click(&t, &mut ui, at(1, 1), at(1, 4), true), Move::Make("nD1,1".into()));
        // What cannot be done is not a move: a mark on a track, a track
        // on a mark, anything on a clue, an edge of the grid.
        assert_eq!(click(&t, &mut ui, at(1, 0), at(1, 0), true), Move::UiUpdate);
        assert_eq!(click(&t, &mut ui, at(1, 4), at(1, 1), true), Move::UiUpdate);
        assert_eq!(click(&t, &mut ui, at(1, 1), at(1, 4), false), Move::UiUpdate);
        assert_eq!(click(&s, &mut ui, at(0, 0), at(0, 0), false), Move::UiUpdate);
        assert_eq!(click(&s, &mut ui, at(0, 4), at(0, 0), false), Move::UiUpdate);
        assert_eq!(click(&s, &mut ui, at(1, 0), at(0, -4), false), Move::UiUpdate);
        assert_eq!(click(&s, &mut ui, at(0, -4), at(1, 0), true), Move::UiUpdate);

        // A drag along a row or a column sets its squares, or clears
        // them if it starts on one that is set.
        assert_eq!(go(&s, &mut ui, at(1, 0), at(1, 0), ffi::LEFT_BUTTON), Move::UiUpdate);
        assert!(!ui.dragging && !ui.clearing && !ui.notrack);
        assert_eq!(go(&s, &mut ui, at(1, 0), at(3, 0), ffi::LEFT_DRAG), Move::UiUpdate);
        assert!(ui.dragging);
        assert_eq!((ui.drag_sx, ui.drag_sy, ui.drag_ex, ui.drag_ey), (1, 1, 1, 3));
        assert_eq!(
            go(&s, &mut ui, at(1, 0), at(3, 0), ffi::LEFT_RELEASE),
            Move::Make("TS1,1;TS1,2;TS1,3".into())
        );
        assert!(!ui.dragging);
        let t = played(&s, "TS1,1;TS1,3;NS2,1");
        go(&t, &mut ui, at(1, 0), at(3, 0), ffi::LEFT_BUTTON);
        assert!(ui.clearing);
        go(&t, &mut ui, at(1, 0), at(-7, 0), ffi::LEFT_DRAG);
        assert_eq!((ui.drag_ex, ui.drag_ey), (1, 0));
        assert_eq!(go(&t, &mut ui, at(1, 0), at(-7, 0), ffi::LEFT_RELEASE), Move::Make("tS1,1;tS1,3".into()));
        // The other button does the same with the marks, and leaves
        // alone what it may not mark.
        go(&t, &mut ui, at(0, 0), at(1, 0), ffi::RIGHT_BUTTON);
        assert!(ui.notrack && !ui.clearing);
        go(&t, &mut ui, at(9, 0), at(1, 0), ffi::RIGHT_DRAG);
        assert_eq!((ui.drag_ex, ui.drag_ey), (3, 1));
        assert_eq!(go(&t, &mut ui, at(9, 0), at(1, 0), ffi::RIGHT_RELEASE), Move::Make("NS0,1;NS3,1".into()));

        // A drag off the line is no drag, and nor is one that started
        // off the grid; a release with no press is nothing.
        go(&s, &mut ui, at(1, 0), at(1, 0), ffi::LEFT_BUTTON);
        go(&s, &mut ui, at(2, 0), at(2, 0), ffi::LEFT_DRAG);
        assert!(!ui.dragging && (ui.drag_ex, ui.drag_ey) == (1, 1));
        assert_eq!(go(&s, &mut ui, at(2, 0), at(2, 0), ffi::LEFT_RELEASE), Move::UiUpdate);
        assert_eq!(go(&s, &mut ui, at(-1, 0), at(1, 0), ffi::LEFT_BUTTON), Move::Unused);
        assert_eq!((ui.drag_sx, ui.drag_sy), (-1, -1));
        assert_eq!(go(&s, &mut ui, at(2, 0), at(1, 0), ffi::LEFT_DRAG), Move::UiUpdate);
        assert!(!ui.dragging);
        assert_eq!(go(&s, &mut ui, at(2, 0), at(1, 0), ffi::LEFT_RELEASE), Move::UiUpdate);
        let mut fresh = Tracks::new_ui(None);
        assert_eq!(go(&s, &mut fresh, at(1, 0), at(1, 0), ffi::LEFT_RELEASE), Move::UiUpdate);
        assert_eq!(go(&s, &mut fresh, at(0, 0) - 30, at(0, 0) - 30, ffi::LEFT_RELEASE), Move::UiUpdate);

        // (A drag that changes nothing is a move all the same, of
        // nothing, as in the C.)
        go(&s, &mut ui, at(0, 0), at(0, 0), ffi::LEFT_BUTTON);
        go(&s, &mut ui, at(1, 0), at(0, 0), ffi::LEFT_DRAG);
        assert_eq!(go(&s, &mut ui, at(1, 0), at(0, 0), ffi::LEFT_RELEASE), Move::Make(String::new()));

        // The mouse puts the cursor away; other buttons are not for
        // this game.
        ui.cursor_active = true;
        go(&s, &mut ui, at(1, 0), at(1, 0), ffi::LEFT_DRAG);
        assert!(!ui.cursor_active);
        assert_eq!(go(&s, &mut ui, at(1, 0), at(1, 0), b'x' as i32), Move::Unused);
    }

    #[test]
    fn squares_too_small_to_draw_take_no_clicks() {
        // (The C divided by zero here.)
        let s = game(SMALL.0, SMALL.1);
        for tilesize in 0..6 {
            let ds = drawstate(&s, tilesize);
            assert_eq!(ds.tile(), 0);
            let mut ui = ui();
            for (x, y) in [(0, 0), (3, 3), (40, 7), (-5, 100)] {
                assert_eq!(ds.fromcoord(x), -1);
                assert_eq!(
                    Tracks::interpret_move(&s, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON),
                    Move::Unused
                );
                assert_eq!(
                    Tracks::interpret_move(&s, &mut ui, Some(&ds), x, y, ffi::LEFT_DRAG),
                    Move::UiUpdate
                );
                assert_eq!(
                    Tracks::interpret_move(&s, &mut ui, Some(&ds), x, y, ffi::LEFT_RELEASE),
                    Move::UiUpdate
                );
            }
        }
    }

    #[test]
    fn the_keyboard_lays_tracks_and_marks() {
        use ffi::{CURSOR_DOWN, CURSOR_LEFT, CURSOR_RIGHT, CURSOR_SELECT, CURSOR_SELECT2, CURSOR_UP};
        let s = game(SMALL.0, SMALL.1);
        let ds = drawstate(&s, 33);
        let mut ui = ui();
        let go = |s: &State, ui: &mut Ui, b: i32| Tracks::interpret_move(s, ui, Some(&ds), 0, 0, b);
        let labels = |s: &State, ui: &Ui| {
            (
                Tracks::current_key_label(ui, s, CURSOR_SELECT).to_str().unwrap(),
                Tracks::current_key_label(ui, s, CURSOR_SELECT2).to_str().unwrap(),
            )
        };

        // The first key only shows the cursor, in the first square: a
        // clue, where nothing can be done.
        assert_eq!(labels(&s, &ui), ("", ""));
        assert_eq!(Tracks::cursor_location(&ui, &ds, &s, &params("4x4")), None);
        assert_eq!(go(&s, &mut ui, CURSOR_RIGHT), Move::UiUpdate);
        assert!(ui.cursor_active && (ui.curx, ui.cury) == (1, 1));
        assert_eq!(labels(&s, &ui), ("", ""));
        assert_eq!(go(&s, &mut ui, CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(Tracks::cursor_location(&ui, &ds, &s, &params("4x4")), Some((36, 36, 25, 25)));

        // It stops at the middle of each square and of each edge between
        // two, but not at corners.
        go(&s, &mut ui, CURSOR_RIGHT);
        assert_eq!((ui.curx, ui.cury), (2, 1));
        assert_eq!(Tracks::cursor_location(&ui, &ds, &s, &params("4x4")), Some((63, 36, 7, 25)));
        // (Nothing can be done to the edge of a clue.)
        assert_eq!(labels(&s, &ui), ("", ""));
        go(&s, &mut ui, CURSOR_DOWN);
        assert_eq!((ui.curx, ui.cury), (2, 3));
        go(&s, &mut ui, CURSOR_RIGHT);
        go(&s, &mut ui, CURSOR_UP);
        assert_eq!((ui.curx, ui.cury), (3, 2));
        assert_eq!(Tracks::cursor_location(&ui, &ds, &s, &params("4x4")), Some((66, 63, 25, 7)));
        go(&s, &mut ui, CURSOR_LEFT);
        assert_eq!((ui.curx, ui.cury), (1, 2));
        for _ in 0..3 {
            go(&s, &mut ui, CURSOR_LEFT);
            go(&s, &mut ui, CURSOR_UP);
        }
        assert_eq!((ui.curx, ui.cury), (1, 1));
        for _ in 0..12 {
            go(&s, &mut ui, CURSOR_RIGHT);
            go(&s, &mut ui, CURSOR_DOWN);
        }
        assert_eq!((ui.curx, ui.cury), (7, 7));

        // Enter lays or lifts a track where the cursor is, and the other
        // Enter a mark.
        (ui.curx, ui.cury) = (3, 3);
        assert_eq!(labels(&s, &ui), ("Track", "X"));
        assert_eq!(go(&s, &mut ui, CURSOR_SELECT), Move::Make("TS1,1".into()));
        assert_eq!(go(&s, &mut ui, CURSOR_SELECT2), Move::Make("NS1,1".into()));
        let t = played(&s, "TS1,1");
        assert_eq!(labels(&t, &ui), ("Clear", ""));
        assert_eq!(go(&t, &mut ui, CURSOR_SELECT), Move::Make("tS1,1".into()));
        assert_eq!(go(&t, &mut ui, CURSOR_SELECT2), Move::UiUpdate);
        let t = played(&s, "NS1,1");
        assert_eq!(labels(&t, &ui), ("", "Clear"));
        assert_eq!(go(&t, &mut ui, CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(go(&t, &mut ui, CURSOR_SELECT2), Move::Make("nS1,1".into()));

        (ui.curx, ui.cury) = (4, 3);
        assert_eq!(labels(&s, &ui), ("Track", "X"));
        assert_eq!(go(&s, &mut ui, CURSOR_SELECT), Move::Make("TL2,1".into()));
        assert_eq!(go(&s, &mut ui, CURSOR_SELECT2), Move::Make("NL2,1".into()));
        let t = played(&s, "TL2,1");
        assert_eq!(labels(&t, &ui), ("Clear", ""));
        assert_eq!(go(&t, &mut ui, CURSOR_SELECT), Move::Make("tL2,1".into()));
        (ui.curx, ui.cury) = (3, 4);
        let t = played(&s, "NU1,2");
        assert_eq!(labels(&t, &ui), ("", "Clear"));
        assert_eq!(go(&t, &mut ui, CURSOR_SELECT2), Move::Make("nU1,2".into()));
        assert_eq!(go(&s, &mut ui, CURSOR_SELECT), Move::Make("TU1,2".into()));

        // Hidden, the cursor does nothing until a key brings it back.
        Tracks::set_cursor_visibility(&mut ui, false);
        assert_eq!(labels(&s, &ui), ("", ""));
        assert_eq!(go(&s, &mut ui, CURSOR_SELECT2), Move::UiUpdate);
        assert!(ui.cursor_active && (ui.curx, ui.cury) == (3, 4));
    }

    #[test]
    fn keyboard_play_matches_c() {
        use ffi::{
            CURSOR_DOWN as D, CURSOR_LEFT as L, CURSOR_RIGHT as R, CURSOR_SELECT as A, CURSOR_SELECT2 as B,
            CURSOR_UP as U,
        };
        let keys = [
            R, A, R, A, D, B, D, A, R, R, B, A, U, A, L, L, B, B, D, D, D, A, R, A, A, R, B, U, U, U, U, A,
            L, A, D, R, D, A, B, L, L, L, L, B, D, A,
        ];
        for p in ["4x4de", "8x8dt", "6x9dh"] {
            let mut a = Session::new(c(), Some(p), "keys");
            let mut b = Session::new(&tracks, Some(p), "keys");
            for (i, &key) in keys.iter().enumerate() {
                a.key(0, 0, key);
                b.key(0, 0, key);
                // And now and then the mouse.
                if i % 7 == 6 {
                    for button in [ffi::LEFT_BUTTON, ffi::LEFT_DRAG, ffi::LEFT_RELEASE] {
                        let (x, y) =
                            (40 + 9 * i as i32, 60 + (i as i32 % 5) * 11 + (button - ffi::LEFT_BUTTON) * 19);
                        a.key(x, y, button);
                        b.key(x, y, button);
                    }
                }
            }
            a.solve();
            b.solve();
            assert_same(p, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn finishing_is_noticed_once() {
        let (p, desc) = SMALL;
        let s = game(p, desc);
        let mut ui = ui();
        let nearly = played(&s, "TR1,0;TR2,0;TD3,0");
        assert!(!nearly.completed && Tracks::status(&nearly) == 0);
        let done = played(&nearly, "TD3,1");
        assert!(done.completed && !done.used_solve);
        assert!(Tracks::changed_state(&mut ui, Some(&nearly), &done));
        assert_eq!(Tracks::flash_length(&nearly, &done, 1, &mut ui), FLASH_TIME);
        let more = played(&done, "NS0,2");
        assert!(more.completed);
        assert!(!Tracks::changed_state(&mut ui, Some(&done), &more));
        assert_eq!(Tracks::flash_length(&done, &more, 1, &mut ui), 0.0);
        assert!(!Tracks::changed_state(&mut ui, None, &done));

        // Solve is not a finish to be proud of.
        let solved = played(&s, &rust_solve(p, desc, &[]).unwrap());
        assert!(solved.completed && solved.used_solve);
        assert!(!Tracks::changed_state(&mut ui, Some(&s), &solved));
        assert_eq!(Tracks::flash_length(&s, &solved, 1, &mut ui), 0.0);
    }

    #[test]
    fn mistakes_are_marked() {
        let (p, desc) = SMALL;
        let s = game(p, desc);
        // Two tracks in a column that has one, and in a row that has
        // one (where the edge of a clue counts).
        let t = played(&s, "TS0,2");
        assert_eq!(t.num_errors, [1, 0, 0, 0, 0, 0, 1, 0]);
        // More marks than a row and a column have room for.
        let t = played(&s, "NS0,1;NS1,1;NS2,1;NS3,1");
        assert_eq!(t.num_errors, [0, 0, 0, 1, 0, 1, 0, 0]);
        // A loop.
        let t = played(&s, "TR1,1;TD1,1;TR1,2;TD2,1");
        for i in [5, 6, 9, 10] {
            assert!(t.sflags[i] & S_ERROR != 0);
        }
        assert!(t.sflags[0] & S_ERROR == 0 && !t.completed);
        // A stray piece once the track is whole, and the rows and
        // columns it puts out.
        let t = played(&s, "TR1,0;TR2,0;TD3,0;TD3,1;TR0,2");
        assert!(!t.completed);
        assert!(t.sflags[8] & S_ERROR != 0 && t.sflags[9] & S_ERROR != 0 && t.sflags[3] & S_ERROR == 0);
        assert_eq!(t.num_errors, [1, 1, 0, 0, 0, 0, 1, 0]);
    }

    /// The clues, of the columns and then of the rows.
    fn numbers_of(desc: &str) -> Vec<i32> {
        desc.split(',').skip(1).map(|n| n.trim_start_matches('S').parse().unwrap()).collect()
    }

    #[test]
    fn large_boards_are_made_at_the_difficulty_asked_for() {
        for (p, seed) in [
            ("31x30de", "big0"),
            ("36x36dt", "big1"),
            ("50x30dto", "big2"),
            ("21x20dh", "big3"),
            ("30x30dh", "big4"),
            ("24x45dho", "big5"),
            ("60x60dh", "big6"),
            ("80x64dt", "big7"),
            ("100x12dt", "big8"),
            ("4x230de", "big9"),
        ] {
            let pr = params(p);
            assert!(is_large(&pr), "{p}");
            let desc = with_original_generators(false, || rust_desc(p, seed));
            let state = game(p, &desc);

            // The solver proper solves it, and not with less than was
            // asked for.
            let mut solved = state.clone();
            assert_eq!(tracks_solve(&mut solved, pr.diff), (1, pr.diff), "{p}:{desc}");
            assert!(check_completion(&mut solved, false), "{p}:{desc}");
            let done = played(&state, &rust_solve(p, &desc, &[]).unwrap());
            assert!(done.completed, "{p}:{desc}");

            // Every row and column has some track, and unless they are
            // allowed no two next to each other have one square of it.
            let numbers = numbers_of(&desc);
            assert!(!numbers.contains(&0), "{p}:{desc}");
            if pr.single_ones {
                assert!(numbers[0] != 1 && numbers.last() != Some(&1), "{p}:{desc}");
                assert!(numbers.windows(2).all(|n| n != [1, 1]), "{p}:{desc}");
            }

            // The track is about as dense as the C's are (a narrow
            // board aside, which needs more to have something in every
            // row), and most of it is left to find.
            let track: i32 = numbers[..pr.w as usize].iter().sum();
            let area = pr.w * pr.h;
            if pr.w.min(pr.h) >= 20 {
                assert!(track * 100 >= area * 15 && track * 100 <= area * 45, "{p}: {track} of {area}");
            }
            let clues = state.sflags.iter().filter(|&&f| f & S_CLUE != 0).count() as i32;
            assert!(clues >= 2 && clues * 2 < track, "{p}: {clues} clues for {track}");

            // No clue is one the puzzle can be solved without, but for
            // those kept so that no square is shown from both sides.
            let ends =
                [(state.numbers.row_s * pr.w) as usize, ((pr.h - 1) * pr.w + state.numbers.col_s) as usize];
            let mut spare = 0;
            let mut tried = 0;
            for i in (0..state.sflags.len())
                .filter(|&i| state.sflags[i] & S_CLUE != 0 && !ends.contains(&i))
                .take(20)
            {
                let mut without = state.clone();
                copy_and_strip(&state, &mut without, i as i32);
                tried += 1;
                spare += (tracks_solve(&mut without, pr.diff).0 > 0) as i32;
            }
            assert!(spare * 4 <= tried, "{p}: {spare} of {tried} clues are not needed");
        }
    }

    #[test]
    fn the_original_generator_can_be_asked_for() {
        // Above the limit, the setting gives what the C gives.
        for (p, seed) in [("31x30de", "original0"), ("21x20dh", "original1")] {
            assert!(is_large(&params(p)));
            let c_made = c_desc(p, seed);
            assert_eq!(with_original_generators(true, || rust_desc(p, seed)), c_made, "{p}");
            assert_ne!(with_original_generators(false, || rust_desc(p, seed)), c_made, "{p}");
        }
        // And within the limit it changes nothing.
        for p in ["30x30dt", "20x20dh", "25x16dh", "45x20de"] {
            assert!(!is_large(&params(p)), "{p}");
        }
        for on in [false, true] {
            assert_eq!(
                with_original_generators(on, || rust_desc("12x10dh", "same")),
                c_desc("12x10dh", "same")
            );
        }
    }

    #[test]
    fn large_paths_run_from_the_way_in_to_the_way_out() {
        let mut rs = RandomState::new(b"paths");
        for (w, h) in [(31, 31), (40, 25), (12, 90), (64, 64)] {
            let mut state = State::blank(w, h);
            let mut q = Quick::new(&mut rs);
            let mut made = 0;
            for _ in 0..6 {
                if !lay_large_path(&mut state, &mut q, true) {
                    continue;
                }
                made += 1;
                // Every square of it has two ends, the walk along it
                // from the way in comes to the way out, and nothing is
                // left over.
                let (mut x, mut y, mut d) = (0, state.numbers.row_s, R);
                let mut n = 0;
                while state.ingrid(x, y) {
                    let dirs = state.e_dirs(x, y, E_TRACK);
                    assert!(NBITS[dirs as usize] == 2 && dirs & flip(d) != 0, "{w}x{h} at {x},{y}");
                    d = dirs & !flip(d);
                    x += dx(d);
                    y += dy(d);
                    n += 1;
                    assert!(n <= w * h);
                }
                assert_eq!((x, y, d), (state.numbers.col_s, h, D));
                let laid = (0..state.sflags.len()).filter(|&i| state.e_dirs_at(i, E_TRACK) != 0).count();
                assert_eq!(laid as i32, n);
                assert_eq!(state.numbers.numbers[..w as usize].iter().sum::<i32>(), n);
            }
            assert!(made >= 3, "{w}x{h}: {made}");
        }
    }

    /// What a solver has found out, without the marks it leaves.
    fn known(flags: &[u32]) -> Vec<u32> {
        flags.iter().map(|f| f & !(S_MARK | S_ERROR | S_CLUE | (S_FLASH_MASK << S_FLASH_SHIFT))).collect()
    }

    #[test]
    fn the_quick_solver_finds_what_the_solver_finds() {
        let mut solved = [0; 3];
        let mut stuck = 0;
        for (p, seeds) in [
            ("4x4de", 4),
            ("6x6dt", 6),
            ("8x8dh", 8),
            ("10x8dt", 6),
            ("12x12dh", 6),
            ("15x15dt", 4),
            ("20x20dh", 4),
            ("25x25dt", 3),
            ("30x30dt", 3),
            ("32x32dt", 3),
            ("24x24dh", 3),
            ("40x30dh", 2),
        ] {
            for seed in 0..seeds {
                let desc = rust_desc(p, &format!("quick{seed}"));
                let full = game(p, &desc);
                let mut rs = RandomState::new(format!("drop{seed}").as_bytes());
                // The puzzle itself, and then with some of its clues
                // taken away, where the solvers get stuck.
                for drop in 0..4 {
                    let mut state = full.clone();
                    for _ in 0..drop {
                        let clues: Vec<usize> = (0..state.sflags.len())
                            .filter(|&i| {
                                state.sflags[i] & S_CLUE != 0
                                    && i as i32 != state.numbers.row_s * state.w
                                    && i as i32 != (state.h - 1) * state.w + state.numbers.col_s
                            })
                            .collect();
                        if clues.is_empty() {
                            break;
                        }
                        let gone = clues[rs.upto(clues.len() as c_ulong) as usize];
                        let from = state.clone();
                        copy_and_strip(&from, &mut state, gone as i32);
                    }
                    for diff in 0..DIFFCOUNT {
                        let mut slow = state.clone();
                        let (ret, _) = tracks_solve(&mut slow, diff);
                        let mut fast = Fast::new(&state);
                        fast.load(&state);
                        fast.run(diff, &mut Search::new(state.sflags.len()));
                        assert!(ret >= 0 && !fast.impossible, "{p} {desc}");
                        assert_eq!(known(&fast.f), known(&slow.sflags), "{p} {desc} drop {drop} diff {diff}");
                        assert_eq!(fast.solved(), ret > 0, "{p} {desc} drop {drop} diff {diff}");
                        if ret > 0 {
                            solved[diff as usize] += 1;
                        } else {
                            stuck += 1;
                        }
                    }
                }
            }
        }
        assert!(solved.iter().all(|&n| n > 5) && stuck > 100, "{solved:?} {stuck}");
    }
}
