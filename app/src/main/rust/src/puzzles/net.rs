//! Net: rotate the tiles until every one is connected to the centre.
//!
//! Ported from `net.c` in Simon Tatham's Portable Puzzle Collection, with
//! the dragging controls of the Android port.

use crate::dsf::Dsf;
use crate::ffi;
use crate::findloop::FindLoop;
use crate::game::{ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::random::RandomState;
use crate::sys;
use crate::util::{atoi, digits, format_g, scan_int, strtod};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::{c_int, c_ulong, c_void, CStr};
use core::fmt::Write;

// Directions a tile's wires lead in, and the same for barriers.
const R: u8 = 0x01;
const U: u8 = 0x02;
const L: u8 = 0x04;
const D: u8 = 0x08;
/// On a tile the player has locked, and on one the solver is sure of.
const LOCKED: u8 = 0x10;
/// On a tile connected to the source of power.
const ACTIVE: u8 = 0x20;

const DIRECTIONS: [u8; 4] = [R, U, L, D];

/// The flag for a wire in direction `dir` that is part of a loop or runs
/// into something it cannot join.
fn err(dir: u8) -> i32 {
    (dir as i32) << 6
}

/// A tile turned a quarter turn anticlockwise. Only the four wires are
/// kept.
fn turn_left(x: u8) -> u8 {
    ((x & 0x07) << 1) | ((x & 0x08) >> 3)
}

/// Clockwise.
fn turn_right(x: u8) -> u8 {
    ((x & 0x0E) >> 1) | ((x & 0x01) << 3)
}

/// Half a turn.
fn reverse(x: u8) -> u8 {
    ((x & 0x0C) >> 2) | ((x & 0x03) << 2)
}

/// `n` quarter turns anticlockwise. As in the C, a tile that is not turned
/// keeps its other flags and one that is turned loses them.
fn rotate(x: u8, n: u32) -> u8 {
    match n & 3 {
        0 => x,
        1 => turn_left(x),
        2 => reverse(x),
        _ => turn_right(x),
    }
}

/// The x and y displacements of a direction.
fn dx(dir: u8) -> i32 {
    match dir {
        R => 1,
        L => -1,
        _ => 0,
    }
}

fn dy(dir: u8) -> i32 {
    match dir {
        D => 1,
        U => -1,
        _ => 0,
    }
}

/// How many wires a tile has.
fn count(x: u8) -> u32 {
    (x & 0x0F).count_ones()
}

/// The square next to (x, y) in direction `dir`, wrapping round.
fn offset(w: i32, h: i32, x: i32, y: i32, dir: u8) -> (i32, i32) {
    ((x + w + dx(dir)) % w, (y + h + dy(dir)) % h)
}

const PREFERRED_TILE_SIZE: i32 = 32;
/// The margin round the grid, as built for small screens.
const WINDOW_OFFSET: i32 = 4;
const ROTATE_TIME: f32 = 0.13;
const FLASH_FRAME: f32 = 0.07;

/// The width of a grid line for a given tile size.
fn line_thick(tilesize: i32) -> i32 {
    (tilesize + 47) / 48
}

const COL_BACKGROUND: usize = 0;
const COL_LOCKED: usize = 1;
const COL_BORDER: usize = 2;
const COL_WIRE: usize = 3;
const COL_ENDPOINT: usize = 4;
const COL_POWERED: usize = 5;
const COL_BARRIER: usize = 6;
const COL_ERR: usize = 7;
const NCOLOURS: usize = 8;
/// After the puzzle's own colours the app supplies them again faded, for
/// the rows shown again (`TILE_GHOST`), and then this one: what lies
/// beyond the playing surface, which they are faded towards.
const COL_OUTSIDE: usize = 2 * NCOLOURS;

const PREF_UNLOCKED_LOOPS: usize = 0;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    width: i32,
    height: i32,
    wrapping: bool,
    unique: bool,
    barrier_probability: f32,
}

#[derive(Clone)]
pub struct State {
    width: i32,
    height: i32,
    wrapping: bool,
    completed: bool,
    /// The tile the last move turned and which way, for the animation;
    /// the direction is 0 for a move that is not animated.
    last_rotate_x: i32,
    last_rotate_y: i32,
    last_rotate_dir: i32,
    used_solve: bool,
    tiles: Vec<u8>,
    /// These never change, so every state of a game shares them.
    barriers: Rc<Vec<u8>>,
}

impl State {
    fn at(&self, x: i32, y: i32) -> usize {
        (y * self.width + x) as usize
    }

    fn tile(&self, x: i32, y: i32) -> u8 {
        self.tiles[self.at(x, y)]
    }

    fn barrier(&self, x: i32, y: i32) -> u8 {
        self.barriers[self.at(x, y)]
    }

    fn offset(&self, x: i32, y: i32, dir: u8) -> (i32, i32) {
        offset(self.width, self.height, x, y, dir)
    }
}

/// A square and a direction out of it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Xyd {
    x: i32,
    y: i32,
    direction: u8,
}

// ----------------------------------------------------------------------
// The solver, which the generator uses to make sure of a unique solution.

/// A queue of squares in which each appears at most once.
struct Todo {
    marked: Vec<bool>,
    buffer: Vec<u32>,
    head: usize,
    tail: usize,
}

impl Todo {
    fn new(maxsize: usize) -> Todo {
        Todo { marked: vec![false; maxsize], buffer: vec![0; maxsize + 1], head: 0, tail: 0 }
    }

    fn add(&mut self, index: usize) {
        if self.marked[index] {
            return; // already on the list
        }
        self.marked[index] = true;
        self.buffer[self.tail] = index as u32;
        self.tail += 1;
        if self.tail == self.buffer.len() {
            self.tail = 0;
        }
    }

    fn get(&mut self) -> Option<usize> {
        if self.head == self.tail {
            return None;
        }
        let ret = self.buffer[self.head] as usize;
        self.head += 1;
        if self.head == self.buffer.len() {
            self.head = 0;
        }
        self.marked[ret] = false;
        Some(ret)
    }
}

/// No orientation in this slot.
const NONE: u8 = 255;

/// What the solver made of a grid.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum Solved {
    /// Some square has no orientation left.
    Impossible,
    /// Some squares could not be decided.
    Partly,
    Fully,
}

/// Works out as many tiles as it can by deduction. The tiles it is sure
/// of are left in their solved orientation and marked `LOCKED`; the rest
/// are left as they were, unmarked. With `Solved::Impossible` the tiles
/// are untouched.
///
/// It keeps, for each tile, the orientations still possible; for each
/// edge, whether it is known to be joined or closed; for each edge, a
/// bound on the size of the dead end that lies beyond it; and which
/// squares are known to be connected, since joining two of those again
/// would make a loop.
fn net_solver(w: i32, h: i32, tiles: &mut [u8], barriers: Option<&[u8]>, wrapping: bool) -> Solved {
    let n = (w * h) as usize;
    let wu = w as usize;

    // Four slots per tile, filled from the front: the orientations that
    // look different, each a quarter turn on from the last.
    let mut tilestate = vec![NONE; n * 4];
    let mut area = 0i32;
    for i in 0..n {
        tilestate[i * 4] = tiles[i] & 0xF;
        for j in 1..4 {
            let prev = tilestate[i * 4 + j - 1];
            tilestate[i * 4 + j] =
                if prev == NONE || turn_left(prev) == tilestate[i * 4] { NONE } else { turn_left(prev) };
        }
        if tiles[i] != 0 {
            area += 1;
        }
    }

    // Edges and dead ends are indexed by square and direction. 0 is
    // unknown, 1 joined, 2 closed.
    let edges = (n - 1) * 5 + 9;
    let mut edgestate = vec![0u8; edges];
    let mut deadends = vec![area + 1; edges];
    let mut equivalence = Dsf::new(n);

    let hu = h as usize;
    if !wrapping {
        for i in 0..wu {
            edgestate[i * 5 + 2] = 2;
            edgestate[((hu - 1) * wu + i) * 5 + 8] = 2;
        }
        for i in 0..hu {
            edgestate[(i * wu + wu - 1) * 5 + 1] = 2;
            edgestate[(i * wu) * 5 + 4] = 2;
        }
    }

    if let Some(barriers) = barriers {
        for y in 0..h {
            for x in 0..w {
                let sq = (y * w + x) as usize;
                for d in DIRECTIONS {
                    if barriers[sq] & d != 0 {
                        let (x2, y2) = offset(w, h, x, y, d);
                        edgestate[sq * 5 + d as usize] = 2;
                        edgestate[(y2 * w + x2) as usize * 5 + reverse(d) as usize] = 2;
                    }
                }
            }
        }
    }

    let mut todo = Todo::new(n);

    let mut done_something = true; // so as not to stop at once
    loop {
        // Take a square off the list; when the list runs out, go round
        // all of them again for as long as that achieves anything. (A
        // list that kept track of every square a deduction could matter
        // to would save the rounds, but was no quicker when tried.)
        let sq = match todo.get() {
            Some(sq) => sq,
            None => {
                if !done_something {
                    break;
                }
                for i in 0..n {
                    todo.add(i);
                }
                done_something = false;
                todo.get().unwrap()
            }
        };
        let y = (sq / wu) as i32;
        let x = (sq % wu) as i32;

        let ourclass = equivalence.canonify(sq);
        let mut deadendmax = [0i32; 9];

        // Go through the orientations, dropping those that are ruled out.
        let mut i = 0;
        let mut j = 0;
        while i < 4 && tilestate[sq * 4 + i] != NONE {
            let val = tilestate[sq * 4 + i];
            let mut valid = true;
            let mut nnondeadends = 0;
            let mut nondeadends = [0u8; 4];
            let mut deadendtotal = 0;
            let mut equiv = [ourclass; 5];
            let mut nequiv = 1;

            for d in DIRECTIONS {
                let edge = sq * 5 + d as usize;
                // An orientation must agree with the known edges.
                if (edgestate[edge] == 1 && val & d == 0) || (edgestate[edge] == 2 && val & d != 0) {
                    valid = false;
                }

                if val & d != 0 {
                    // Count up the dead ends this orientation would join.
                    if deadends[edge] <= area {
                        deadendtotal += deadends[edge];
                    } else {
                        nondeadends[nnondeadends] = d;
                        nnondeadends += 1;
                    }

                    // It must not join two squares that are already
                    // connected some other way, or the same one twice.
                    if edgestate[edge] == 0 {
                        let (x2, y2) = offset(w, h, x, y, d);
                        let c = equivalence.canonify((y2 * w + x2) as usize);
                        if equiv[..nequiv].contains(&c) {
                            valid = false;
                        } else {
                            equiv[nequiv] = c;
                            nequiv += 1;
                        }
                    }
                }
            }

            if nnondeadends == 0 {
                // Every wire leads to a dead end, so this would be a
                // closed part of the network: no good unless it is all
                // of it.
                if deadendtotal > 0 && deadendtotal + 1 < area {
                    valid = false;
                }
            } else if nnondeadends == 1 {
                // The one wire that is not a dead end is one seen from
                // the other side, of all the others and this square.
                deadendtotal += 1;
                let d = nondeadends[0] as usize;
                if deadendmax[d] < deadendtotal {
                    deadendmax[d] = deadendtotal;
                }
            } else {
                // Nothing can be said about any of them.
                for &d in &nondeadends[..nnondeadends] {
                    deadendmax[d as usize] = area + 1;
                }
            }

            if valid {
                tilestate[sq * 4 + j] = val;
                j += 1;
            }
            i += 1;
        }

        if j == 0 {
            // No orientation is left, so there is no solution at all.
            return Solved::Impossible;
        }

        if j < i {
            done_something = true;
            while j < 4 {
                tilestate[sq * 4 + j] = NONE;
                j += 1;
            }
        }

        // An edge that is the same in every orientation left is known.
        let (mut all, mut any) = (0xFu8, 0u8);
        for i in 0..4 {
            let val = tilestate[sq * 4 + i];
            if val == NONE {
                break;
            }
            all &= val;
            any |= val;
        }
        for d in DIRECTIONS {
            let edge = sq * 5 + d as usize;
            if edgestate[edge] == 0 {
                let (x2, y2) = offset(w, h, x, y, d);
                let sq2 = (y2 * w + x2) as usize;
                let edge2 = sq2 * 5 + reverse(d) as usize;

                if all & d != 0 {
                    edgestate[edge] = 1;
                    edgestate[edge2] = 1;
                    equivalence.merge(sq, sq2);
                    done_something = true;
                    todo.add(sq2);
                } else if any & d == 0 {
                    edgestate[edge] = 2;
                    edgestate[edge2] = 2;
                    done_something = true;
                    todo.add(sq2);
                }
            }
        }

        // Pass on what is known of dead ends to the neighbours.
        for d in DIRECTIONS {
            let (x2, y2) = offset(w, h, x, y, d);
            let sq2 = (y2 * w + x2) as usize;
            let edge2 = sq2 * 5 + reverse(d) as usize;
            let max = deadendmax[d as usize];

            if max > 0 && deadends[edge2] > max {
                deadends[edge2] = max;
                done_something = true;
                todo.add(sq2);
            }
        }
    }

    // Mark the tiles that are fully decided.
    let mut result = Solved::Fully;
    for i in 0..n {
        if tilestate[i * 4 + 1] == NONE {
            assert!(tilestate[i * 4] != NONE);
            tiles[i] = tilestate[i * 4] | LOCKED;
        } else {
            tiles[i] &= !LOCKED;
            result = Solved::Partly;
        }
    }
    result
}

// ----------------------------------------------------------------------
// Making a puzzle.

/// Changes the grid a little at the edge of what the solver could not
/// decide, in the hope that it can decide more next time.
///
/// (startx, starty) is an undecided square and `startd` points from it to
/// a decided one. This walks round the edge of that undecided region,
/// joins two squares across one of its edges at random, which makes a
/// loop, and breaks the loop at some other edge. Then it marks the region
/// decided, so that the caller does not come back to it in the same pass.
#[allow(clippy::too_many_arguments)]
fn perturb(
    w: i32,
    h: i32,
    tiles: &mut [u8],
    wrapping: bool,
    rs: &mut RandomState,
    startx: i32,
    starty: i32,
    startd: u8,
) {
    let at = |x: i32, y: i32| (y * w + x) as usize;
    let near = |x: i32, y: i32, x2: i32, y2: i32| (x2 - x).abs() <= 1 && (y2 - y).abs() <= 1;

    // Walk the perimeter, keeping the decided squares on the outside.
    let mut perimeter: Vec<Xyd> = Vec::new();
    let (mut x, mut y, mut d) = (startx, starty, startd);
    loop {
        perimeter.push(Xyd { x, y, direction: d });

        // First see whether the square anticlockwise of here is also on
        // the inside; if not, the perimeter turns round this one.
        let d2 = turn_left(d);
        let (x2, y2) = offset(w, h, x, y, d2);
        if (!wrapping && !near(x, y, x2, y2)) || tiles[at(x2, y2)] & LOCKED != 0 {
            d = d2;
        } else {
            // It is. If the square beyond that, in our direction, is as
            // well, the perimeter turns the other way round it.
            x = x2;
            y = y2;
            let (x2, y2) = offset(w, h, x, y, d);
            if (wrapping || near(x, y, x2, y2)) && tiles[at(x2, y2)] & LOCKED == 0 {
                x = x2;
                y = y2;
                d = turn_right(d);
            }
        }

        if x == startx && y == starty && d == startd {
            break;
        }
    }

    // Look along the perimeter, in a random order, for an edge where two
    // squares can be joined.
    let mut perim2 = perimeter.clone();
    rs.shuffle(&mut perim2);
    let mut found = None;
    for p in &perim2 {
        let (x, y, d) = (p.x, p.y, p.direction);
        let (x2, y2) = offset(w, h, x, y, d);
        if !wrapping && !near(x, y, x2, y2) {
            continue; // not across the edge of the grid
        }
        if tiles[at(x, y)] & d != 0 {
            continue; // already joined
        }
        if (tiles[at(x, y)] | d) & 15 == 15 {
            continue; // this tile would become a cross
        }
        if (tiles[at(x2, y2)] | reverse(d)) & 15 == 15 {
            continue; // and so would the other
        }

        tiles[at(x, y)] |= d;
        tiles[at(x2, y2)] |= reverse(d);
        found = Some(*p);
        break;
    }
    drop(perim2);

    let Some(start) = found else {
        return; // nothing can be done
    };

    // The new join has made a loop. Trace it by going round both ways
    // from the join, keeping to the left one way and to the right the
    // other; a side branch is walked out and back again, which takes it
    // off the list. Whichever way gets round first has the loop.
    let mut loops: [Vec<Xyd>; 2] = [Vec::new(), Vec::new()];
    let mut looppos = [start; 2];
    'trace: loop {
        for i in 0..2 {
            let Xyd { x, y, direction: d } = looppos[i];
            let (x2, y2) = offset(w, h, x, y, d);

            if loops[i].last() == Some(&Xyd { x: x2, y: y2, direction: reverse(d) }) {
                loops[i].pop();
            } else {
                loops[i].push(looppos[i]);
            }

            let mut d = reverse(d);
            let mut turned = false;
            for _ in 0..4 {
                d = if i == 0 { turn_left(d) } else { turn_right(d) };
                if tiles[at(x2, y2)] & d != 0 {
                    looppos[i] = Xyd { x: x2, y: y2, direction: d };
                    turned = true;
                    break;
                }
            }
            assert!(turned);
            assert!(!loops[i].is_empty());

            if looppos[i] == loops[i][0] {
                // Round. Break the loop anywhere but at the new join.
                let j = rs.upto(loops[i].len() as c_ulong - 1) as usize + 1;
                let Xyd { x, y, direction: d } = loops[i][j];
                let (x2, y2) = offset(w, h, x, y, d);
                tiles[at(x, y)] &= !d;
                tiles[at(x2, y2)] &= !reverse(d);
                break 'trace;
            }
        }
    }

    // That has dealt with this region. Mark all of it decided: sorted, the
    // perimeter gives for each column the upper and lower edges of each
    // stretch that is inside.
    perimeter.sort_unstable();
    let (mut x, mut y) = (-1, -1);
    for i in 0..=perimeter.len() {
        if i == perimeter.len() || perimeter[i].x > x {
            if x != -1 {
                while y < h {
                    tiles[at(x, y)] |= LOCKED;
                    y += 1;
                }
            }
            if i == perimeter.len() {
                break;
            }
            x = perimeter[i].x;
            y = 0;
        }

        let p = perimeter[i];
        if p.direction == U {
            x = p.x;
            y = p.y;
        } else if p.direction == D {
            // Everything from the last upper edge to here.
            assert!(x == p.x && y <= p.y);
            while y <= p.y {
                tiles[at(x, y)] |= LOCKED;
                y += 1;
            }
            x = -1;
            y = -1;
        }
    }
}

/// A set of numbers below some limit from which the n-th smallest can be
/// taken quickly. It stands in for the sorted tree the C keeps its lists
/// of squares and directions in.
struct RankSet {
    /// A Fenwick tree of how many members lie in each range.
    tree: Vec<u32>,
    present: Vec<bool>,
    len: usize,
}

impl RankSet {
    fn new(limit: usize) -> RankSet {
        RankSet { tree: vec![0; limit + 1], present: vec![false; limit], len: 0 }
    }

    fn adjust(&mut self, k: usize, up: bool) {
        let mut i = k + 1;
        while i < self.tree.len() {
            if up {
                self.tree[i] += 1;
            } else {
                self.tree[i] -= 1;
            }
            i += i & i.wrapping_neg();
        }
    }

    fn add(&mut self, k: usize) {
        if !self.present[k] {
            self.present[k] = true;
            self.len += 1;
            self.adjust(k, true);
        }
    }

    fn remove(&mut self, k: usize) {
        if self.present[k] {
            self.present[k] = false;
            self.len -= 1;
            self.adjust(k, false);
        }
    }

    /// Removes and returns the member with `n` smaller ones before it.
    fn take_nth(&mut self, n: usize) -> usize {
        assert!(n < self.len);
        let mut pos = 0;
        let mut before = n as u32;
        let mut step = (self.tree.len() - 1).next_power_of_two();
        while step > 0 {
            let next = pos + step;
            if next < self.tree.len() && self.tree[next] <= before {
                pos = next;
                before -= self.tree[next];
            }
            step >>= 1;
        }
        self.remove(pos);
        pos
    }
}

/// The square that the wire of square `v` in direction `dir` joins it
/// to, if there is such a wire and one to meet it. Barriers part them,
/// and with `include_unlocked` false both squares must be locked.
fn linked_square(
    w: i32,
    h: i32,
    tiles: &[u8],
    barriers: Option<&[u8]>,
    include_unlocked: bool,
    v: usize,
    dir: u8,
) -> Option<usize> {
    let mut tile = tiles[v];
    if let Some(barriers) = barriers {
        tile &= !barriers[v];
    }
    if tile & dir == 0 {
        return None;
    }
    let (x1, y1) = offset(w, h, v as i32 % w, v as i32 / w, dir);
    let v1 = (y1 * w + x1) as usize;
    if !include_unlocked && tile & tiles[v1] & LOCKED == 0 {
        return None;
    }
    (tiles[v1] & reverse(dir) != 0).then_some(v1)
}

/// Which wires are part of a loop: `err(dir)` for each such wire of each
/// square. With `include_unlocked` false, only wires between two locked
/// squares count.
///
/// Without barriers the grid is taken to wrap round, whether it does or
/// not: the generator relies on that only to turn a few more tiles than
/// it need.
fn compute_loops_inner(
    fls: &mut FindLoop,
    w: i32,
    h: i32,
    tiles: &[u8],
    barriers: Option<&[u8]>,
    include_unlocked: bool,
) -> Vec<i32> {
    let n = (w * h) as usize;
    let link = |v: usize, dir: u8| linked_square(w, h, tiles, barriers, include_unlocked, v, dir);

    fls.run(n, |vertex, neighbours| {
        for dir in DIRECTIONS {
            if let Some(v1) = link(vertex, dir) {
                // On a grid two squares across that wraps round, a square
                // can be joined to the same one on both sides. The loop
                // finder must hear of that neighbour only once.
                if !neighbours.contains(&(v1 as i32)) {
                    neighbours.push(v1 as i32);
                }
            }
        }
    });

    let mut loops = vec![0i32; n];
    for (v, flags) in loops.iter_mut().enumerate() {
        for dir in DIRECTIONS {
            if let Some(v1) = link(v, dir) {
                // Two wires to the same square are a loop in themselves,
                // which the loop finder was not told about.
                let doubled = DIRECTIONS.iter().any(|&other| other != dir && link(v, other) == Some(v1));
                if doubled || fls.is_loop_edge(v, v1) {
                    *flags |= err(dir);
                }
            }
        }
    }
    loops
}

fn compute_loops(state: &State, include_unlocked: bool) -> Vec<i32> {
    let mut fls = FindLoop::new(state.tiles.len());
    compute_loops_inner(
        &mut fls,
        state.width,
        state.height,
        &state.tiles,
        Some(&state.barriers),
        include_unlocked,
    )
}

/// Which tiles are connected to (cx, cy): `ACTIVE` for those, 0 for the
/// rest.
fn compute_active(state: &State, cx: i32, cy: i32) -> Vec<u8> {
    let mut active = vec![0u8; state.tiles.len()];

    assert!(0 <= cx && cx < state.width);
    assert!(0 <= cy && cy < state.height);

    active[state.at(cx, cy)] = ACTIVE;
    let mut todo = vec![(cx, cy)];

    while let Some((x1, y1)) = todo.pop() {
        for d1 in DIRECTIONS {
            let (x2, y2) = state.offset(x1, y1, d1);
            let d2 = reverse(d1);

            if state.tile(x1, y1) & d1 != 0
                && state.tile(x2, y2) & d2 != 0
                && state.barrier(x1, y1) & d1 == 0
                && active[state.at(x2, y2)] == 0
            {
                active[state.at(x2, y2)] = ACTIVE;
                todo.push((x2, y2));
            }
        }
    }

    active
}

pub struct Ui {
    /// The square shown at the top left, which the player can move on a
    /// wrapping grid.
    org_x: i32,
    org_y: i32,
    /// The source of power.
    cx: i32,
    cy: i32,
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
    /// For jumbling. `None` only in a UI made to hold preferences.
    rs: Option<RandomState>,
    /// The tile being dragged, or -1, and where on it the finger went
    /// down, turned along with the tile since.
    dragtilex: i32,
    dragtiley: i32,
    dragstartx: i32,
    dragstarty: i32,
    dragged: bool,
    unlocked_loops: bool,
    /// How many rows and columns of a wrapping grid are shown again past
    /// each edge, faded: none unless the app has asked (`APP_EXTRAS_ON`).
    ghost: i32,
}

/// How many rows a wrapping grid of this size shows again past each edge:
/// one or two for a small one, up to six for a large one.
fn ghost_rows(w: i32, h: i32) -> i32 {
    match w.min(h) {
        ..=5 => 1,
        6..=8 => 2,
        9..=12 => 3,
        13..=20 => 4,
        21..=30 => 5,
        _ => 6,
    }
}

pub struct DrawState {
    width: i32,
    height: i32,
    tilesize: i32,
    /// What is drawn of each tile, and what should be, as `TILE_` flags.
    /// Both include a ring of squares round the grid, where barriers and
    /// wires on the edge show.
    visible: Vec<u32>,
    to_draw: Vec<u32>,
    /// As the UI's, once a redraw has seen it, and what is drawn of each
    /// tile then: of the grid and `ghost` more on every side, row by row.
    ghost: i32,
    ghost_visible: Vec<u32>,
}

impl DrawState {
    fn index(&self, x: i32, y: i32) -> usize {
        ((y + 1) * (self.width + 2) + (x + 1)) as usize
    }
}

// What is to be seen of a tile.
const TILE_BARRIER_SHIFT: u32 = 0; // 4 bits: R U L D
const TILE_BARRIER_CORNER_SHIFT: u32 = 4; // 4 bits: RU UL LD DR
const TILE_KEYBOARD_CURSOR: u32 = 1 << 8;
/// 8 bits, two each for R U L D: 0 for no wire, 1 unpowered, 2 powered,
/// 3 marked as an error.
const TILE_WIRE_SHIFT: u32 = 9;
/// 2 bits: 0 for no endpoint, 1 unpowered, 2 powered, 3 the source.
const TILE_ENDPOINT_SHIFT: u32 = 17;
/// 8 bits as for the wires: the ends of the neighbours' wires, which show
/// on the grid line.
const TILE_WIRE_ON_EDGE_SHIFT: u32 = 19;
const TILE_ROTATING: u32 = 1 << 27;
const TILE_LOCKED: u32 = 1 << 28;
/// A tile shown again past the edge of a wrapping grid, in the faded
/// colours that follow the puzzle's own.
const TILE_GHOST: u32 = 1 << 29;

/// A point of a tile turned about its centre.
fn rotated_coords(matrix: &[f32; 4], cx: f32, cy: f32, ix: f32, iy: f32) -> (f32, f32) {
    (matrix[0] * ix + matrix[2] * iy + cx, matrix[1] * ix + matrix[3] * iy + cy)
}

/// Draws, as one polygon, the wires of a tile whose kind is in `bitmap`.
#[allow(clippy::too_many_arguments)]
fn draw_wires(
    dr: &mut Drawing,
    cx: i32,
    cy: i32,
    radius: i32,
    tile: u32,
    bitmap: u32,
    colour: usize,
    halfwidth: i32,
    matrix: &[f32; 4],
) {
    let mut fpoints = [0f32; 12 * 2];
    let mut npoints = 0;
    let mut any_wire_this_colour = false;

    for (dsh, d) in DIRECTIONS.into_iter().enumerate() {
        let wiretype = (tile >> (TILE_WIRE_SHIFT + 2 * dsh as u32)) & 3;
        let (cw, acw) = (turn_right(d), turn_left(d));

        fpoints[2 * npoints] = (halfwidth * (dx(d) + dx(cw))) as f32;
        fpoints[2 * npoints + 1] = (halfwidth * (dy(d) + dy(cw))) as f32;
        npoints += 1;

        if bitmap & (1 << wiretype) != 0 {
            fpoints[2 * npoints] = (radius * dx(d) + halfwidth * dx(cw)) as f32;
            fpoints[2 * npoints + 1] = (radius * dy(d) + halfwidth * dy(cw)) as f32;
            npoints += 1;
            fpoints[2 * npoints] = (radius * dx(d) + halfwidth * dx(acw)) as f32;
            fpoints[2 * npoints + 1] = (radius * dy(d) + halfwidth * dy(acw)) as f32;
            npoints += 1;

            any_wire_this_colour = true;
        }
    }

    if !any_wire_this_colour {
        return;
    }

    let mut points = [0i32; 12 * 2];
    for i in 0..npoints {
        let (xf, yf) = rotated_coords(matrix, cx as f32, cy as f32, fpoints[2 * i], fpoints[2 * i + 1]);
        points[2 * i] = (0.5f32 + xf) as i32;
        points[2 * i + 1] = (0.5f32 + yf) as i32;
    }

    dr.polygon(&points[..2 * npoints], colour as i32, colour as i32);
}

/// Draws one tile, or the part that shows of one of those round the edge
/// of the grid. `angle` is how far a rotating tile has turned, in degrees.
fn draw_tile(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, tile: u32, angle: f32) {
    let ts = ds.tilesize;
    let lt = line_thick(ts);
    let border_br = lt / 2;
    let border_tl = lt - border_br;
    let barrier_outline_thick = (lt + 1) / 2;

    // With rows shown again past the edges, every tile is drawn whole,
    // those past the edges too, and in colours of their own.
    let whole = ds.ghost > 0;
    let sh = if tile & TILE_GHOST != 0 { NCOLOURS } else { 0 };

    let tx = WINDOW_OFFSET + ts * (x + ds.ghost) + border_br;
    let ty = WINDOW_OFFSET + ts * (y + ds.ghost) + border_br;

    // Only a strip shows of a tile outside the grid.
    let (mut clipx, mut clip_right) = (tx, tx + ts);
    let (mut clipy, mut clip_bottom) = (ty, ty + ts);
    if whole {
        // nothing to cut off
    } else if x == -1 {
        clipx = clip_right - border_br - barrier_outline_thick;
    } else if x == ds.width {
        clip_right = clipx + border_tl + barrier_outline_thick;
    }
    if whole {
        // nor here
    } else if y == -1 {
        clipy = clip_bottom - border_br - barrier_outline_thick;
    } else if y == ds.height {
        clip_bottom = clipy + border_tl + barrier_outline_thick;
    }
    let clipw = clip_right - clipx;
    let cliph = clip_bottom - clipy;

    dr.clip(clipx, clipy, clipw, cliph);

    let bg = if tile & TILE_LOCKED != 0 { COL_LOCKED + sh } else { COL_BACKGROUND + sh } as i32;
    dr.rect(clipx, clipy, clipw, cliph, bg);

    // The grid lines.
    {
        let gridl = if x == -1 && !whole { tx + ts - border_br } else { tx };
        let gridr = if x == ds.width && !whole { tx + border_tl } else { tx + ts };
        let gridu = if y == -1 && !whole { ty + ts - border_br } else { ty };
        let gridd = if y == ds.height && !whole { ty + border_tl } else { ty + ts };
        let border = (COL_BORDER + sh) as i32;
        if x >= 0 || whole {
            dr.rect(tx, gridu, border_tl, gridd - gridu, border);
        }
        if y >= 0 || whole {
            dr.rect(gridl, ty, gridr - gridl, border_tl, border);
        }
        if x < ds.width || whole {
            dr.rect(tx + ts - border_br, gridu, border_br, gridd - gridu, border);
        }
        if y < ds.height || whole {
            dr.rect(gridl, ty + ts - border_br, gridr - gridl, border_br, border);
        }
    }

    // The keyboard cursor: a frame inside the tile.
    if tile & TILE_KEYBOARD_CURSOR != 0 {
        let cursorcol = if tile & TILE_LOCKED != 0 { COL_BACKGROUND + sh } else { COL_LOCKED + sh } as i32;
        let inset_outer = ts / 8;
        let inset_inner = inset_outer + lt;
        dr.rect(tx + inset_outer, ty + inset_outer, ts - 2 * inset_outer, ts - 2 * inset_outer, cursorcol);
        dr.rect(tx + inset_inner, ty + inset_inner, ts - 2 * inset_inner, ts - 2 * inset_inner, bg);
    }

    let mut radius = (ts + 1) / 2;
    let cx = tx + radius;
    let cy = ty + radius;
    radius += 1;

    // The ends of the neighbours' wires, on the grid line.
    for (dsh, d) in DIRECTIONS.into_iter().enumerate() {
        let dsh = dsh as u32;
        let edgetype = (tile >> (TILE_WIRE_ON_EDGE_SHIFT + 2 * dsh)) & 3;
        if edgetype == 0 {
            continue; // no wire there
        }
        if tile & TILE_ROTATING == 0 && (tile >> (TILE_WIRE_SHIFT + 2 * dsh)) & 3 != 0 {
            continue; // our own wire will cover it
        }
        for pass in 0..2 {
            let col = if pass == 0 || edgetype == 1 {
                COL_WIRE + sh
            } else if edgetype == 2 {
                COL_POWERED + sh
            } else {
                COL_ERR + sh
            };
            let halfwidth = if pass == 0 { 2 * lt - 1 } else { lt - 1 };

            let (rx, rw) = if dx(d) < 0 {
                (tx, border_tl)
            } else if dx(d) > 0 {
                (tx + ts - border_br, border_br)
            } else {
                (cx - halfwidth, 2 * halfwidth + 1)
            };
            let (ry, rh) = if dy(d) < 0 {
                (ty, border_tl)
            } else if dy(d) > 0 {
                (ty + ts - border_br, border_br)
            } else {
                (cy - halfwidth, 2 * halfwidth + 1)
            };
            dr.rect(rx, ry, rw, rh, col as i32);
        }
    }

    let mut matrix = [0f32; 4];
    if tile & TILE_ROTATING != 0 {
        let radians = angle * core::f32::consts::PI / 180.0;
        // SAFETY: plain functions of the C maths library.
        unsafe {
            matrix[0] = sys::cosf(radians);
            matrix[2] = sys::sinf(radians);
        }
    } else {
        matrix[0] = 1.0;
        matrix[2] = 0.0;
    }
    matrix[3] = matrix[0];
    matrix[1] = -matrix[2];

    // The wires: all of them in black, then the coloured ones narrower
    // on top.
    draw_wires(dr, cx, cy, radius, tile, 0xE, COL_WIRE + sh, 2 * lt - 1, &matrix);
    draw_wires(dr, cx, cy, radius, tile, 0x4, COL_POWERED + sh, lt - 1, &matrix);
    draw_wires(dr, cx, cy, radius, tile, 0x8, COL_ERR + sh, lt - 1, &matrix);

    // The box in the middle of an endpoint.
    let endtype = (tile >> TILE_ENDPOINT_SHIFT) & 3;
    if endtype != 0 {
        for pass in 0..2 {
            let boxr = ts as f32 * 0.24f32 + (if pass == 0 { lt - 1 } else { 0 }) as f32;
            let col = if pass == 0 || endtype == 3 {
                COL_WIRE + sh
            } else if endtype == 2 {
                COL_POWERED + sh
            } else {
                COL_ENDPOINT + sh
            };

            let mut points = [1, 1, 1, -1, -1, -1, -1, 1];
            for i in (0..8).step_by(2) {
                let (px, py) = rotated_coords(
                    &matrix,
                    cx as f32,
                    cy as f32,
                    boxr * points[i] as f32,
                    boxr * points[i + 1] as f32,
                );
                points[i] = (px + 0.5f32) as i32;
                points[i + 1] = (py + 0.5f32) as i32;
            }
            dr.polygon(&points, col as i32, (COL_WIRE + sh) as i32);
        }
    }

    // Barriers along the grid lines: outlines first, then the red.
    for pass in 0..2 {
        let (mut btl, mut bbr, mut col) = (border_tl, border_br, (COL_BARRIER + sh) as i32);
        if pass == 0 {
            btl += barrier_outline_thick;
            bbr += barrier_outline_thick;
            col = (COL_WIRE + sh) as i32;
        }
        let side = |d: u8| tile & ((d as u32) << TILE_BARRIER_SHIFT) != 0;
        let corner = |d: u8| tile & ((d as u32) << TILE_BARRIER_CORNER_SHIFT) != 0;

        if side(L) {
            dr.rect(tx, ty, btl, ts, col);
        }
        if side(R) {
            dr.rect(tx + ts - bbr, ty, bbr, ts, col);
        }
        if side(U) {
            dr.rect(tx, ty, ts, btl, col);
        }
        if side(D) {
            dr.rect(tx, ty + ts - bbr, ts, bbr, col);
        }

        if corner(R) {
            dr.rect(tx + ts - bbr, ty, bbr, btl, col);
        }
        if corner(U) {
            dr.rect(tx, ty, btl, btl, col);
        }
        if corner(L) {
            dr.rect(tx, ty + ts - bbr, btl, bbr, col);
        }
        if corner(D) {
            dr.rect(tx + ts - bbr, ty + ts - bbr, bbr, bbr, col);
        }
    }

    dr.unclip();
    dr.update(clipx, clipy, clipw, cliph);
}

const PRESETS: [(i32, bool); 8] =
    [(5, false), (7, false), (9, false), (11, false), (5, true), (7, true), (9, true), (11, true)];

fn hex_value(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

const HEX: &[u8; 16] = b"0123456789abcdef";

/// Where a square and direction come in the order the C sorts them in:
/// by column, then row, then direction.
fn xyd_key(h: i32, x: i32, y: i32, d: u8) -> usize {
    ((x * h + y) * 4) as usize + d.trailing_zeros() as usize
}

fn xyd_from_key(h: i32, key: usize) -> Xyd {
    let sq = (key / 4) as i32;
    Xyd { x: sq / h, y: sq % h, direction: 1 << (key % 4) }
}

/// What a key or click asks for.
#[derive(PartialEq, Eq, Clone, Copy)]
enum Action {
    None,
    RotateLeft,
    Rotate180,
    RotateRight,
    ToggleLock,
    Jumble,
    MoveOrigin,
    MoveSource,
    MoveOriginAndSource,
    MoveCursor,
}

pub struct Net;

impl Game for Net {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Net";
    const WINHELP_TOPIC: &'static CStr = c"games.net";
    const HTMLHELP_TOPIC: &'static CStr = c"net";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = false;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const HAS_PREFS: bool = true;
    const HAS_UI_ENCODING: bool = true;
    const HAS_KEY_LABELS: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        Params { width: 5, height: 5, wrapping: false, unique: true, barrier_probability: 0.0 }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let &(size, wrapping) = PRESETS.get(usize::try_from(i).ok()?)?;
        let name = if wrapping { format!("{size}x{size} wrapping") } else { format!("{size}x{size}") };
        Some((name, Params { width: size, height: size, wrapping, unique: true, barrier_probability: 0.0 }))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut p = string;

        params.width = atoi(p);
        p = &p[digits(p)..];
        if let Some(rest) = p.strip_prefix(b"x") {
            p = rest;
            params.height = atoi(p);
            p = &p[digits(p)..];
        } else {
            params.height = params.width;
        }

        while let Some((&c, rest)) = p.split_first() {
            p = rest;
            match c {
                b'w' => params.wrapping = true,
                b'b' => {
                    params.barrier_probability = strtod(p) as f32;
                    let n = p.iter().take_while(|&&c| c.is_ascii_digit() || c == b'.').count();
                    p = &p[n..];
                }
                b'a' => params.unique = false,
                _ => {} // skip anything else
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}", params.width, params.height);
        if params.wrapping {
            ret.push('w');
        }
        if full && params.barrier_probability != 0.0 {
            ret.push('b');
            ret.push_str(&format_g(params.barrier_probability as f64));
        }
        if full && !params.unique {
            ret.push('a');
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        let item = |name, value: String| ConfigItem::String { name, kw: None, value };
        vec![
            item(c"Width", format!("{}", params.width)),
            item(c"Height", format!("{}", params.height)),
            ConfigItem::Boolean { name: c"Walls wrap around", kw: None, value: params.wrapping },
            item(c"Barrier probability", format_g(params.barrier_probability as f64)),
            ConfigItem::Boolean { name: c"Ensure unique solution", kw: None, value: params.unique },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            width: atoi(cfg.string(0)),
            height: atoi(cfg.string(1)),
            wrapping: cfg.boolean(2),
            barrier_probability: strtod(cfg.string(3)) as f32,
            unique: cfg.boolean(4),
        }
    }

    fn validate_params(params: &Params, full: bool) -> Option<&'static CStr> {
        if params.width <= 0 || params.height <= 0 {
            return Some(c"Width and height must both be greater than zero");
        }
        if params.width <= 1 && params.height <= 1 {
            return Some(c"At least one of width and height must be greater than one");
        }
        if params.width > i32::MAX / params.height {
            return Some(c"Width times height must not be unreasonably large");
        }
        if params.barrier_probability < 0.0 {
            return Some(c"Barrier probability may not be negative");
        }
        if params.barrier_probability > 1.0 {
            return Some(c"Barrier probability may not be greater than 1");
        }

        // A wrapping grid two squares across cannot have a unique
        // solution: there, two squares are next to each other on both
        // sides, and a wire from one to the other can go either way
        // round. So such a grid is refused when one is to be made; a game
        // someone else made that way can still be played.
        if full && params.unique && params.wrapping && (params.width == 2 || params.height == 2) {
            return Some(c"No wrapping puzzle with a width or height of 2 can have a unique solution");
        }

        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h) = (params.width, params.height);
        let n = (w * h) as usize;
        let at = |x: i32, y: i32| (y * w + x) as usize;
        let (cx, cy) = (w / 2, h / 2);
        let mut tiles = vec![0u8; n];

        'generation: loop {
            tiles.fill(0);

            // Build a random spanning tree outwards from the centre. Each
            // possibility is a square already in the tree and a direction
            // to a square not yet in it. No tile may get four wires, since
            // a cross looks the same whichever way it is, and no loops
            // may form.
            let mut possibilities = RankSet::new(n * 4);
            if cx + 1 < w {
                possibilities.add(xyd_key(h, cx, cy, R));
            }
            if cy > 0 {
                possibilities.add(xyd_key(h, cx, cy, U));
            }
            if cx > 0 {
                possibilities.add(xyd_key(h, cx, cy, L));
            }
            if cy + 1 < h {
                possibilities.add(xyd_key(h, cx, cy, D));
            }

            while possibilities.len > 0 {
                let i = rs.upto(possibilities.len as _) as usize;
                let Xyd { x: x1, y: y1, direction: d1 } = xyd_from_key(h, possibilities.take_nth(i));

                let (x2, y2) = offset(w, h, x1, y1, d1);
                let d2 = reverse(d1);

                // Join the two squares.
                tiles[at(x1, y1)] |= d1;
                assert!(tiles[at(x2, y2)] == 0);
                tiles[at(x2, y2)] |= d2;

                // A tile with three wires must not get a fourth.
                if count(tiles[at(x1, y1)]) == 3 {
                    possibilities.remove(xyd_key(h, x1, y1, 0x0F ^ tiles[at(x1, y1)]));
                }

                // Nothing else may now lead to the new square.
                for d in DIRECTIONS {
                    let (x3, y3) = offset(w, h, x2, y2, d);
                    possibilities.remove(xyd_key(h, x3, y3, reverse(d)));
                }

                // And the new square can lead on to its empty neighbours.
                for d in DIRECTIONS {
                    if d == d2 {
                        continue; // where it came from
                    }
                    if !params.wrapping
                        && ((d == U && y2 == 0)
                            || (d == D && y2 == h - 1)
                            || (d == L && x2 == 0)
                            || (d == R && x2 == w - 1))
                    {
                        continue;
                    }

                    let (x3, y3) = offset(w, h, x2, y2, d);
                    if tiles[at(x3, y3)] != 0 {
                        continue; // this would make a loop
                    }
                    possibilities.add(xyd_key(h, x2, y2, d));
                }
            }

            if params.unique {
                // See whether the solver can do the whole grid. While it
                // cannot, change the grid along each edge of what it has
                // done and try again; and if a round of that gets no
                // further than the one before, start afresh.
                let mut prevn = -1;
                while net_solver(w, h, &mut tiles, None, params.wrapping) != Solved::Fully {
                    let mut edges = 0;

                    for y in 0..h {
                        for x in 0..w {
                            if x + 1 < w && (tiles[at(x, y)] ^ tiles[at(x + 1, y)]) & LOCKED != 0 {
                                edges += 1;
                                if tiles[at(x, y)] & LOCKED != 0 {
                                    perturb(w, h, &mut tiles, params.wrapping, rs, x + 1, y, L);
                                } else {
                                    perturb(w, h, &mut tiles, params.wrapping, rs, x, y, R);
                                }
                            }
                            if y + 1 < h && (tiles[at(x, y)] ^ tiles[at(x, y + 1)]) & LOCKED != 0 {
                                edges += 1;
                                if tiles[at(x, y)] & LOCKED != 0 {
                                    perturb(w, h, &mut tiles, params.wrapping, rs, x, y + 1, U);
                                } else {
                                    perturb(w, h, &mut tiles, params.wrapping, rs, x, y, D);
                                }
                            }
                        }
                    }

                    if prevn != -1 && prevn <= edges {
                        continue 'generation;
                    }
                    prevn = edges;
                }

                // The solver marked every tile; take the marks off.
                for tile in tiles.iter_mut() {
                    *tile &= !LOCKED;
                }
            }

            break;
        }

        // Where barriers could go: between squares that are not joined.
        let mut barriertree = RankSet::new(n * 4);
        for y in 0..h {
            for x in 0..w {
                if tiles[at(x, y)] & R == 0 && (params.wrapping || x < w - 1) {
                    barriertree.add(xyd_key(h, x, y, R));
                }
                if tiles[at(x, y)] & D == 0 && (params.wrapping || y < h - 1) {
                    barriertree.add(xyd_key(h, x, y, D));
                }
            }
        }

        // The grid as it stands is the solution.
        let aux: String = tiles.iter().map(|&t| HEX[(t & 0xF) as usize] as char).collect();

        // Now turn every tile at random. Then, while that leaves any
        // loops, turn the tiles in them again: a loop in the starting
        // position gives away that those tiles are wrong. Should that
        // ever make things worse, or leave nothing at all out of place,
        // start the shuffle again.
        let mut fls = FindLoop::new(n);
        'shuffle: loop {
            for tile in tiles.iter_mut() {
                *tile = rotate(*tile, rs.upto(4) as u32);
            }

            let mut prev_loopsquares = n + 1;
            loop {
                let loops = compute_loops_inner(&mut fls, w, h, &tiles, None, true);
                let mut this_loopsquares = 0;
                for (tile, _) in tiles.iter_mut().zip(&loops).filter(|(_, &flags)| flags != 0) {
                    *tile = rotate(*tile, rs.upto(4) as u32);
                    this_loopsquares += 1;
                }
                if this_loopsquares > prev_loopsquares {
                    continue 'shuffle;
                }
                if this_loopsquares == 0 {
                    break;
                }
                prev_loopsquares = this_loopsquares;
            }

            let mut mismatches = 0;
            for y in 0..h {
                for x in 0..w {
                    if x + 1 < w && (reverse(tiles[at(x, y)]) ^ tiles[at(x + 1, y)]) & L != 0 {
                        mismatches += 1;
                    }
                    if y + 1 < h && (reverse(tiles[at(x, y)]) ^ tiles[at(x, y + 1)]) & U != 0 {
                        mismatches += 1;
                    }
                }
            }
            if mismatches != 0 {
                break;
            }
        }

        // Choose the barriers.
        let mut barriers = vec![0u8; n];
        let mut nbarriers = (params.barrier_probability * barriertree.len as f32) as i32;
        assert!(nbarriers >= 0 && nbarriers as usize <= barriertree.len);
        while nbarriers > 0 {
            let i = rs.upto(barriertree.len as _) as usize;
            let Xyd { x: x1, y: y1, direction: d1 } = xyd_from_key(h, barriertree.take_nth(i));
            let (x2, y2) = offset(w, h, x1, y1, d1);

            barriers[at(x1, y1)] |= d1;
            barriers[at(x2, y2)] |= reverse(d1);
            nbarriers -= 1;
        }

        // A hex digit for each tile, with `v` after it for a barrier to
        // its right and `h` for one below.
        let mut desc = String::with_capacity(n * 3);
        for y in 0..h {
            for x in 0..w {
                desc.push(HEX[tiles[at(x, y)] as usize] as char);
                if (params.wrapping || x < w - 1) && barriers[at(x, y)] & R != 0 {
                    desc.push('v');
                }
                if (params.wrapping || y < h - 1) && barriers[at(x, y)] & D != 0 {
                    desc.push('h');
                }
            }
        }

        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let mut p = desc;
        for _ in 0..params.width * params.height {
            match p.split_first() {
                None => return Some(c"Game description shorter than expected"),
                Some((&c, rest)) => {
                    if hex_value(c).is_none() {
                        return Some(c"Invalid character in game description");
                    }
                    p = rest;
                }
            }
            while let Some(rest) = p.strip_prefix(b"h").or_else(|| p.strip_prefix(b"v")) {
                p = rest;
            }
        }
        if !p.is_empty() {
            return Some(c"Game description longer than expected");
        }
        None
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        let key = |button: u8, label: &str, needs_arrows| KeyLabel {
            label: Some(String::from(label)),
            button: button as i32,
            needs_arrows,
        };
        (
            vec![
                key(b'J', "Jumble", false),
                key(b'A', "Anticlockwise", true),
                key(b'S', "Lock", true),
                key(b'D', "Clockwise", true),
                key(b'F', "Flip", true),
            ],
            ffi::ANDROID_ARROWS_ONLY,
        )
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let (w, h) = (params.width, params.height);
        assert!(w > 0 && h > 0);
        assert!(w > 1 || h > 1);

        let at = |x: i32, y: i32| (y * w + x) as usize;
        let mut tiles = vec![0u8; (w * h) as usize];
        let mut barriers = vec![0u8; (w * h) as usize];

        let mut p = desc;
        for y in 0..h {
            for x in 0..w {
                if let Some((&c, rest)) = p.split_first() {
                    if let Some(v) = hex_value(c) {
                        tiles[at(x, y)] = v;
                    }
                    p = rest;
                }
                while let Some((&c, rest)) = p.split_first() {
                    let d1 = match c {
                        b'v' => R,
                        b'h' => D,
                        _ => break,
                    };
                    let (x2, y2) = offset(w, h, x, y, d1);
                    barriers[at(x, y)] |= d1;
                    barriers[at(x2, y2)] |= reverse(d1);
                    p = rest;
                }
            }
        }

        let mut wrapping = params.wrapping;
        if !wrapping {
            // The edge of the grid is a barrier.
            for x in 0..w {
                barriers[at(x, 0)] |= U;
                barriers[at(x, h - 1)] |= D;
            }
            for y in 0..h {
                barriers[at(0, y)] |= L;
                barriers[at(w - 1, y)] |= R;
            }
        } else {
            // A wrapping game with barriers all round the edge is not one
            // really, which matters for moving the origin.
            wrapping = false;
            for x in 0..w {
                if barriers[at(x, 0)] & U == 0 || barriers[at(x, h - 1)] & D == 0 {
                    wrapping = true;
                }
            }
            for y in 0..h {
                if barriers[at(0, y)] & L == 0 || barriers[at(w - 1, y)] & R == 0 {
                    wrapping = true;
                }
            }
        }

        State {
            width: w,
            height: h,
            wrapping,
            completed: false,
            last_rotate_x: 0,
            last_rotate_y: 0,
            last_rotate_dir: 0,
            used_solve: false,
            tiles,
            barriers: Rc::new(barriers),
        }
    }

    fn solve(orig: &State, curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let mut tiles;
        match aux {
            None => {
                // Run the solver, and aim for as much as it could do.
                tiles = orig.tiles.clone();
                let result =
                    net_solver(orig.width, orig.height, &mut tiles, Some(&orig.barriers), orig.wrapping);
                if result == Solved::Impossible {
                    return Err(c"No solution exists for this puzzle");
                }
            }
            Some(aux) => {
                // The solution is known.
                tiles = vec![0u8; orig.tiles.len()];
                for (tile, c) in tiles.iter_mut().zip(aux.iter().chain(core::iter::repeat(&0))) {
                    *tile = hex_value(*c).unwrap_or(0) | LOCKED;
                }
            }
        }

        // Turn each tile to its place and lock it; one that is locked the
        // wrong way round has to be unlocked first.
        let mut ret = String::from("S");
        for (i, (&from, &to)) in curr.tiles.iter().zip(&tiles).enumerate() {
            let (ft, tt) = (from & 0xF, to & 0xF);
            let (x, y) = (i as i32 % orig.width, i as i32 / orig.width);

            if from == to {
                continue;
            }

            if from & LOCKED != 0 {
                let _ = write!(ret, ";L{x},{y}");
            }

            let chr = if tt == turn_left(ft) {
                Some('A')
            } else if tt == turn_right(ft) {
                Some('C')
            } else if tt == reverse(ft) {
                Some('F')
            } else {
                None
            };
            if let Some(chr) = chr {
                let _ = write!(ret, ";{chr}{x},{y}");
            }

            if to & LOCKED != 0 {
                let _ = write!(ret, ";L{x},{y}");
            }
        }

        Ok(ret)
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![ConfigItem::Boolean {
            name: c"Highlight loops involving unlocked squares",
            kw: Some(c"unlocked-loops"),
            value: ui.unlocked_loops,
        }]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.unlocked_loops = cfg.boolean(PREF_UNLOCKED_LOOPS);
    }

    fn new_ui(state: Option<&State>) -> Ui {
        let mut ui = Ui {
            org_x: 0,
            org_y: 0,
            cx: 0,
            cy: 0,
            cur_x: 0,
            cur_y: 0,
            cur_visible: false,
            rs: None,
            dragtilex: -1,
            dragtiley: -1,
            dragstartx: -1,
            dragstarty: -1,
            dragged: false,
            unlocked_loops: true,
            ghost: 0,
        };
        if let Some(state) = state {
            ui.cx = state.width / 2;
            ui.cy = state.height / 2;
            ui.cur_x = ui.cx;
            ui.cur_y = ui.cy;
            // SAFETY: the front end returns a block of the size it says,
            // which is ours to free.
            unsafe {
                ui.cur_visible = ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) != 0;
                let mut seed: *mut c_void = core::ptr::null_mut();
                let mut size: c_int = 0;
                ffi::get_random_seed(&mut seed, &mut size);
                ui.rs = Some(RandomState::new(core::slice::from_raw_parts(seed as *const u8, size as usize)));
                sys::free(seed);
            }
        }
        ui
    }

    fn encode_ui(ui: &Ui) -> Option<String> {
        Some(format!("O{},{};C{},{}", ui.org_x, ui.org_y, ui.cx, ui.cy))
    }

    fn decode_ui(ui: &mut Ui, encoding: &[u8], state: Option<&State>) {
        let Some(state) = state else {
            return;
        };
        let parse = || {
            let (org_x, p) = scan_int(encoding.strip_prefix(b"O")?)?;
            let (org_y, p) = scan_int(p.strip_prefix(b",")?)?;
            let (cx, p) = scan_int(p.strip_prefix(b";C")?)?;
            let (cy, _) = scan_int(p.strip_prefix(b",")?)?;
            Some((org_x, org_y, cx, cy))
        };
        if let Some((org_x, org_y, cx, cy)) = parse() {
            if 0 <= org_x && org_x < state.width && 0 <= org_y && org_y < state.height {
                ui.org_x = org_x;
                ui.org_y = org_y;
            }
            if 0 <= cx && cx < state.width && 0 <= cy && cy < state.height {
                ui.cx = cx;
                ui.cy = cy;
            }
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.used_solve && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if state.tile(ui.cur_x, ui.cur_y) & LOCKED != 0 {
            if button == ffi::CURSOR_SELECT2 {
                return c"Unlock";
            }
        } else {
            if button == ffi::CURSOR_SELECT {
                return c"Rotate";
            }
            if button == ffi::CURSOR_SELECT2 {
                return c"Lock";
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
        let shift = button & ffi::MOD_SHFT != 0;
        let ctrl = button & ffi::MOD_CTRL != 0;
        let button = button & !ffi::MOD_MASK;

        // What to answer when nothing comes of the event: a click hides
        // the keyboard cursor, which needs a redraw.
        let mut cursor_hidden = false;
        let nullret = |cursor_hidden: bool| if cursor_hidden { Move::UiUpdate } else { Move::Unused };

        // The app's own: whether to show a wrapping grid's rows again
        // past its edges. The size of the puzzle changes with it, which
        // the app knows to ask for again.
        if button == ffi::APP_EXTRAS_ON || button == ffi::APP_EXTRAS_OFF {
            let ghost = if button == ffi::APP_EXTRAS_ON && state.wrapping {
                ghost_rows(state.width, state.height)
            } else {
                0
            };
            if ui.ghost == ghost {
                return Move::NoEffect;
            }
            ui.ghost = ghost;
            return Move::UiUpdate;
        }

        let (mut tx, mut ty) = (-1, -1);
        let mut dir = 0u8;
        let mut action = Action::None;

        if matches!(
            button,
            ffi::LEFT_BUTTON
                | ffi::MIDDLE_BUTTON
                | ffi::RIGHT_BUTTON
                | ffi::LEFT_DRAG
                | ffi::LEFT_RELEASE
                | ffi::RIGHT_DRAG
                | ffi::RIGHT_RELEASE
        ) {
            if ui.cur_visible {
                ui.cur_visible = false;
                cursor_hidden = true;
            }
            let Some(ds) = ds else {
                return nullret(cursor_hidden);
            };
            let ts = ds.tilesize;
            let lt = line_thick(ts);

            // The click must be on a tile.
            let x = x - (WINDOW_OFFSET + lt) - ui.ghost * ts;
            let y = y - (WINDOW_OFFSET + lt) - ui.ghost * ts;
            tx = x / ts;
            ty = y / ts;
            let pressed = matches!(button, ffi::LEFT_BUTTON | ffi::MIDDLE_BUTTON | ffi::RIGHT_BUTTON);
            if (x < 0 || y < 0 || tx >= state.width || ty >= state.height) && pressed {
                // A drag may wander off the grid, but may not start there.
                ui.dragstartx = -1;
                ui.dragstarty = -1;
                ui.dragtilex = -1;
                ui.dragtiley = -1;
                return nullret(cursor_hidden);
            }
            // From where it is on the screen to where it is in the grid.
            tx = (tx + ui.org_x) % state.width;
            ty = (ty + ui.org_y) % state.height;
            // And not on a grid line.
            if x % ts >= ts - lt || y % ts >= ts - lt {
                return nullret(cursor_hidden);
            }

            if button == ffi::MIDDLE_BUTTON || button == ffi::RIGHT_BUTTON {
                // A long press, which is what a right click is on a touch
                // screen, toggles the lock and never drags.
                action = Action::ToggleLock;
            } else if button == ffi::LEFT_BUTTON {
                // Note where a drag may be starting.
                ui.dragtilex = tx;
                ui.dragtiley = ty;
                ui.dragstartx = x % ts;
                ui.dragstarty = y % ts;
                ui.dragged = false;
                return nullret(cursor_hidden);
            } else if button == ffi::LEFT_DRAG {
                if ui.dragtilex < 0 {
                    return nullret(cursor_hidden);
                }
                // The point of the tile that was first touched may now be
                // in any of four places, as the tile has been turned.
                // Whichever is nearest the finger is the way the tile
                // should be.
                tx = ui.dragtilex;
                ty = ui.dragtiley;
                let mx = x - ui.dragtilex * ts;
                let my = y - ui.dragtiley * ts;

                let (x0, y0) = (ui.dragstartx, ui.dragstarty);
                let (xa, ya) = (ui.dragstarty, ts - 1 - ui.dragstartx);
                let (xf, yf) = (ts - 1 - ui.dragstartx, ts - 1 - ui.dragstarty);
                let (xc, yc) = (ts - 1 - ui.dragstarty, ui.dragstartx);

                let dist = |px: i32, py: i32| {
                    (mx - px).wrapping_mul(mx - px).wrapping_add((my - py).wrapping_mul(my - py))
                };
                let (d0, da, df, dc) = (dist(x0, y0), dist(xa, ya), dist(xf, yf), dist(xc, yc));
                let dmin = d0.min(da).min(df.min(dc));

                if d0 == dmin {
                    return nullret(cursor_hidden);
                } else if df == dmin {
                    action = Action::Rotate180;
                    ui.dragstartx = xf;
                    ui.dragstarty = yf;
                } else if da == dmin {
                    action = Action::RotateLeft;
                    ui.dragstartx = xa;
                    ui.dragstarty = ya;
                } else {
                    action = Action::RotateRight;
                    ui.dragstartx = xc;
                    ui.dragstarty = yc;
                }
                ui.dragged = true;
            } else if button == ffi::LEFT_RELEASE {
                // A tap, with no drag, turns the tile anticlockwise.
                if !ui.dragged && ui.dragtilex >= 0 {
                    tx = ui.dragtilex;
                    ty = ui.dragtiley;
                    action = Action::RotateLeft;
                } else {
                    return nullret(cursor_hidden);
                }
            }
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            dir = match button {
                ffi::CURSOR_UP => U,
                ffi::CURSOR_DOWN => D,
                ffi::CURSOR_LEFT => L,
                _ => R,
            };
            action = match (shift, ctrl) {
                (true, true) => Action::MoveOriginAndSource,
                (true, false) => Action::MoveOrigin,
                (false, true) => Action::MoveSource,
                (false, false) => Action::MoveCursor,
            };
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            tx = ui.cur_x;
            ty = ui.cur_y;
            action = if button == ffi::CURSOR_SELECT { Action::RotateLeft } else { Action::ToggleLock };
            ui.cur_visible = true;
        } else if let Ok(key @ (b'a' | b's' | b'd' | b'f')) =
            u8::try_from(button).map(|key| key.to_ascii_lowercase())
        {
            tx = ui.cur_x;
            ty = ui.cur_y;
            action = match key {
                b'a' => Action::RotateLeft,
                b's' => Action::ToggleLock,
                b'd' => Action::RotateRight,
                _ => Action::Rotate180,
            };
            ui.cur_visible = true;
        } else if button == b'j' as i32 || button == b'J' as i32 {
            action = Action::Jumble;
        } else {
            return nullret(cursor_hidden);
        }

        match action {
            Action::ToggleLock => Move::Make(format!("L{tx},{ty}")),
            Action::RotateLeft | Action::RotateRight | Action::Rotate180 => {
                if state.tile(tx, ty) & LOCKED != 0 {
                    return nullret(cursor_hidden);
                }
                let chr = match action {
                    Action::RotateLeft => 'A',
                    Action::RotateRight => 'C',
                    _ => 'F',
                };
                Move::Make(format!("{chr}{tx},{ty}"))
            }
            Action::Jumble => {
                // Turn every tile that is not locked to a random
                // orientation.
                let mut ret = String::from("J");
                for jy in 0..state.height {
                    for jx in 0..state.width {
                        if state.tile(jx, jy) & LOCKED == 0 {
                            let rot = ui.rs.as_mut().map_or(0, |rs| rs.upto(4));
                            if rot != 0 {
                                let chr = b"AFC"[rot as usize - 1] as char;
                                let _ = write!(ret, ";{chr}{jx},{jy}");
                            }
                        }
                    }
                }
                Move::Make(ret)
            }
            Action::MoveOrigin | Action::MoveSource | Action::MoveOriginAndSource | Action::MoveCursor => {
                assert!(dir != 0);
                if action == Action::MoveOrigin || action == Action::MoveOriginAndSource {
                    if !state.wrapping {
                        return nullret(cursor_hidden); // nowhere to move it to
                    }
                    (ui.org_x, ui.org_y) = state.offset(ui.org_x, ui.org_y, dir);
                }
                if action == Action::MoveSource || action == Action::MoveOriginAndSource {
                    (ui.cx, ui.cy) = state.offset(ui.cx, ui.cy, dir);
                }
                if action == Action::MoveCursor {
                    (ui.cur_x, ui.cur_y) = state.offset(ui.cur_x, ui.cur_y, dir);
                    ui.cur_visible = true;
                }
                Move::UiUpdate
            }
            Action::None => Move::Unused,
        }
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        let mut ret = from.clone();
        let mut p = mv;
        let (mut tx, mut ty) = (-1, -1);

        // A jumble or a solution is many moves at once, and is not
        // animated.
        let noanim = matches!(p.first(), Some(b'J' | b'S'));
        if noanim {
            if p[0] == b'S' {
                ret.used_solve = true;
            }
            p = &p[1..];
            p = p.strip_prefix(b";").unwrap_or(p);
        }

        ret.last_rotate_dir = 0;
        ret.last_rotate_x = 0;
        ret.last_rotate_y = 0;

        while let Some((&c, rest)) = p.split_first() {
            if !matches!(c, b'A' | b'C' | b'F' | b'L') {
                return None;
            }
            let (x, rest) = scan_int(rest)?;
            let (y, rest) = scan_int(rest.strip_prefix(b",")?)?;
            tx = x;
            ty = y;
            if !(tx >= 0 && tx < from.width && ty >= 0 && ty < from.height) {
                return None;
            }

            let at = ret.at(tx, ty);
            let orig = ret.tiles[at];
            match c {
                b'A' => {
                    ret.tiles[at] = turn_left(orig);
                    if !noanim {
                        ret.last_rotate_dir = 1;
                    }
                }
                b'F' => {
                    ret.tiles[at] = reverse(orig);
                    if !noanim {
                        ret.last_rotate_dir = 2; // either way would do
                    }
                }
                b'C' => {
                    ret.tiles[at] = turn_right(orig);
                    if !noanim {
                        ret.last_rotate_dir = -1;
                    }
                }
                _ => ret.tiles[at] ^= LOCKED,
            }

            p = rest.strip_prefix(b";").unwrap_or(rest);
        }
        if !noanim {
            if tx == -1 || ty == -1 {
                return None;
            }
            ret.last_rotate_x = tx;
            ret.last_rotate_y = ty;
        }

        // The game is complete when every tile with wires is connected to
        // every other; so start from any one of them.
        let complete = match ret.tiles.iter().position(|&t| t & 0xF != 0) {
            None => true,
            Some(pos) => {
                let active = compute_active(&ret, pos as i32 % ret.width, pos as i32 / ret.width);
                ret.tiles.iter().zip(&active).all(|(&t, &a)| t & 0xF == 0 || a != 0)
            }
        };
        if complete {
            ret.completed = true;
        }

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, ui: Option<&Ui>) -> (i32, i32) {
        let lt = line_thick(tilesize);
        let ghost = 2 * ui.map_or(0, |ui| ui.ghost);
        (
            WINDOW_OFFSET * 2 + tilesize * (params.width + ghost) + lt,
            WINDOW_OFFSET * 2 + tilesize * (params.height + ghost) + lt,
        )
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let background = fe.default_colour();
        let mut set = |colour: usize, rgb: [f32; 3]| ret[3 * colour..3 * colour + 3].copy_from_slice(&rgb);

        set(COL_BACKGROUND, background);
        // Wires are black; powered wires and endpoints cyan; barriers and
        // errors red; unpowered endpoints blue.
        set(COL_WIRE, [0.0, 0.0, 0.0]);
        set(COL_POWERED, [0.0, 1.0, 1.0]);
        set(COL_BARRIER, [1.0, 0.0, 0.0]);
        set(COL_ERR, [1.0, 0.0, 0.0]);
        set(COL_ENDPOINT, [0.0, 0.0, 1.0]);
        // Grid lines are darker than the background, and locked tiles
        // in between.
        set(COL_BORDER, background.map(|c| 0.5 * c));
        set(COL_LOCKED, background.map(|c| 0.75 * c));

        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let ncells = ((state.width + 2) * (state.height + 2)) as usize;
        DrawState {
            width: state.width,
            height: state.height,
            tilesize: 0, // not decided yet
            visible: vec![u32::MAX; ncells],
            to_draw: vec![0; ncells],
            ghost: 0,
            ghost_visible: Vec::new(),
        }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        old: Option<&State>,
        state: &State,
        dir: i32,
        ui: &Ui,
        t: f32,
        ft: f32,
    ) {
        let mut state = state;
        let (mut tx, mut ty) = (-1, -1);
        let mut angle = 0.0f32;

        // While a tile is turning, the old position is drawn with that
        // tile part of the way round.
        let turned = if dir == -1 { old.unwrap_or(state) } else { state };
        let last_rotate_dir = turned.last_rotate_dir;
        if let Some(old) = old {
            if t < ROTATE_TIME && last_rotate_dir != 0 {
                tx = turned.last_rotate_x;
                ty = turned.last_rotate_y;
                angle = (last_rotate_dir * dir) as f32 * 90.0f32 * (t / ROTATE_TIME);
                state = old;
            }
        }

        let frame = if ft > 0.0 { (ft / FLASH_FRAME) as i32 } else { 0 };

        let active = compute_active(state, ui.cx, ui.cy);
        let loops = compute_loops(state, ui.unlocked_loops);

        ds.to_draw.fill(0);

        let (w, h) = (ds.width, ds.height);
        for dy_ in 0..h {
            let gy = (dy_ + ui.org_y) % h;
            for dx_ in 0..w {
                let gx = (dx_ + ui.org_x) % w;
                let at = state.at(gx, gy);
                let mut t = state.tiles[at] as i32 | loops[at] | active[at] as i32;
                let here = ds.index(dx_, dy_);

                for (dsh, d) in DIRECTIONS.into_iter().enumerate() {
                    let dsh = dsh as u32;
                    let (acw, cw) = (turn_left(d), turn_right(d));

                    if state.barriers[at] & d != 0 {
                        // A barrier shows on both squares it lies
                        // between, and its ends on the four beyond.
                        let mut mark = |ox: i32, oy: i32, flags: u32| {
                            let i = ds.index(dx_ + ox, dy_ + oy);
                            ds.to_draw[i] |= flags;
                        };
                        mark(0, 0, (d as u32) << TILE_BARRIER_SHIFT);
                        mark(dx(d), dy(d), (reverse(d) as u32) << TILE_BARRIER_SHIFT);
                        mark(dx(acw), dy(acw), (cw as u32) << TILE_BARRIER_CORNER_SHIFT);
                        mark(
                            dx(acw) + dx(d),
                            dy(acw) + dy(d),
                            (reverse(d) as u32) << TILE_BARRIER_CORNER_SHIFT,
                        );
                        mark(dx(cw), dy(cw), (d as u32) << TILE_BARRIER_CORNER_SHIFT);
                        mark(dx(cw) + dx(d), dy(cw) + dy(d), (acw as u32) << TILE_BARRIER_CORNER_SHIFT);
                    }

                    if t & d as i32 != 0 {
                        // A wire of a locked tile is in error if it runs
                        // into a barrier, or into a locked tile with no
                        // wire to meet it.
                        if t & LOCKED as i32 != 0 {
                            if state.barriers[at] & d != 0 {
                                t |= err(d);
                            } else {
                                let (ox, oy) = state.offset(gx, gy, d);
                                let t2 = state.tile(ox, oy);
                                if t2 & LOCKED != 0 && t2 & reverse(d) == 0 {
                                    t |= err(d);
                                }
                            }
                        }

                        let edgeval: u32 = if t & err(d) != 0 {
                            3
                        } else if t & ACTIVE as i32 != 0 {
                            2
                        } else {
                            1
                        };
                        ds.to_draw[here] |= edgeval << (TILE_WIRE_SHIFT + dsh * 2);
                        if !(gx == tx && gy == ty) {
                            let i = ds.index(dx_ + dx(d), dy_ + dy(d));
                            ds.to_draw[i] |= edgeval << (TILE_WIRE_ON_EDGE_SHIFT + (dsh ^ 2) * 2);
                        }
                    }
                }

                if ui.cur_visible && gx == ui.cur_x && gy == ui.cur_y {
                    ds.to_draw[here] |= TILE_KEYBOARD_CURSOR;
                }

                if gx == tx && gy == ty {
                    ds.to_draw[here] |= TILE_ROTATING;
                }

                let wires = (t & 0xF) as u8;
                if gx == ui.cx && gy == ui.cy {
                    ds.to_draw[here] |= 3 << TILE_ENDPOINT_SHIFT;
                } else if !DIRECTIONS.contains(&wires) {
                    // not an endpoint
                } else if t & ACTIVE as i32 != 0 {
                    ds.to_draw[here] |= 2 << TILE_ENDPOINT_SHIFT;
                } else {
                    ds.to_draw[here] |= 1 << TILE_ENDPOINT_SHIFT;
                }

                if t & LOCKED as i32 != 0 {
                    ds.to_draw[here] |= TILE_LOCKED;
                }

                // The flash on completion spreads out from the source in
                // square rings, each blinking twice.
                let rcx = (ui.cx + w - ui.org_x) % w;
                let rcy = (ui.cy + h - ui.org_y) % h;
                let dist = (dx_ - rcx).abs().max((dy_ - rcy).abs());
                if frame >= dist && frame < dist + 4 && (frame - dist) & 1 != 0 {
                    ds.to_draw[here] ^= TILE_LOCKED;
                }
            }
        }

        if ds.ghost != ui.ghost {
            ds.ghost = ui.ghost;
            let g = ds.ghost;
            ds.ghost_visible = vec![u32::MAX; ((w + 2 * g) * (h + 2 * g)) as usize];
            ds.visible.fill(u32::MAX);
            if g > 0 {
                // The margin round the rows shown again is beyond the
                // playing surface too.
                let ts = ds.tilesize;
                let (aw, ah) = (
                    WINDOW_OFFSET * 2 + ts * (w + 2 * g) + line_thick(ts),
                    WINDOW_OFFSET * 2 + ts * (h + 2 * g) + line_thick(ts),
                );
                dr.rect(0, 0, aw, ah, COL_OUTSIDE as i32);
                dr.update(0, 0, aw, ah);
            }
        }
        if ds.ghost > 0 {
            // Each tile of the grid with what the ring round the grid
            // holds for it: on a grid that wraps, what shows past one
            // edge belongs to the tile at the other.
            let g = ds.ghost;
            let mut whole = vec![0u32; (w * h) as usize];
            for ry in -1..=h {
                for rx in -1..=w {
                    whole[(ry.rem_euclid(h) * w + rx.rem_euclid(w)) as usize] |= ds.to_draw[ds.index(rx, ry)];
                }
            }
            for ey in -g..h + g {
                for ex in -g..w + g {
                    let mut curr = whole[(ey.rem_euclid(h) * w + ex.rem_euclid(w)) as usize];
                    if ex < 0 || ey < 0 || ex >= w || ey >= h {
                        curr = (curr & !TILE_KEYBOARD_CURSOR) | TILE_GHOST;
                    }
                    let i = ((ey + g) * (w + 2 * g) + ex + g) as usize;
                    let prev = ds.ghost_visible[i];
                    if prev != curr || (prev | curr) & TILE_ROTATING != 0 {
                        draw_tile(dr, ds, ex, ey, curr, angle);
                        ds.ghost_visible[i] = curr;
                    }
                }
            }
        }

        // Draw what has changed. A turning tile is drawn every time, and
        // once more when it stops.
        for dy_ in (-1..=h).filter(|_| ds.ghost == 0) {
            for dx_ in -1..=w {
                let i = ds.index(dx_, dy_);
                let (prev, curr) = (ds.visible[i], ds.to_draw[i]);
                if prev != curr || (prev | curr) & TILE_ROTATING != 0 {
                    draw_tile(dr, ds, dx_, dy_, curr, angle);
                    ds.visible[i] = curr;
                }
            }
        }

        // The status bar.
        let mut status = String::new();
        let mut complete = false;
        if state.used_solve {
            status.push_str("Auto-solved. ");
            complete = true;
        } else if state.completed {
            status.push_str("COMPLETED! ");
            complete = true;
        }
        if state.tile(ui.cx, ui.cy) & 0xF != 0 {
            let a = active.iter().filter(|&&a| a != 0).count();
            let n2 = state.tiles.iter().filter(|&&t| t & 0xF != 0).count();

            // Once the game is complete the count is of no interest; but
            // it may be complete without the source being connected, if
            // the source has been moved to an empty square and back.
            if !complete || a < n2 {
                let _ = write!(status, "Active: {a}/{n2}");
            }
        }
        dr.status_bar(&status);
    }

    fn anim_length(old: &State, new: &State, dir: i32, _ui: &mut Ui) -> f32 {
        // No animation unless the move says which way a tile turned.
        let last_rotate_dir = if dir == -1 { old.last_rotate_dir } else { new.last_rotate_dir };
        if last_rotate_dir != 0 {
            ROTATE_TIME
        } else {
            0.0
        }
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        // Flash on completion, unless the solver did it.
        if !old.completed && new.completed && !old.used_solve && !new.used_solve {
            let size = new.width.max(new.height).max(0);
            return FLASH_FRAME * (size + 4) as f32;
        }
        0.0
    }

    fn cursor_location(
        ui: &Ui,
        ds: &DrawState,
        _state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        let ts = ds.tilesize;
        let g = ui.ghost;
        ui.cur_visible
            .then(|| (WINDOW_OFFSET + ts * (ui.cur_x + g), WINDOW_OFFSET + ts * (ui.cur_y + g), ts, ts))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

crate::export_game!(net, Net);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the power comes on.
// A pulse runs down the wires from the source and every terminal lights
// as it arrives; the little beast that has been standing on the board
// with its "no connection" sign sees the sign turn good, takes fright
// and runs off the edge.

use crate::celebrate as party;

/// How far each tile is from the source along the wires, or -1.
fn scene_distances(state: &State, cx: i32, cy: i32) -> Vec<i32> {
    let mut dist = vec![-1; state.tiles.len()];
    if !(0..state.width).contains(&cx) || !(0..state.height).contains(&cy) {
        return dist;
    }
    dist[state.at(cx, cy)] = 0;
    let mut todo = alloc::collections::VecDeque::from([(cx, cy)]);
    while let Some((x1, y1)) = todo.pop_front() {
        for d1 in DIRECTIONS {
            let (x2, y2) = state.offset(x1, y1, d1);
            if state.tile(x1, y1) & d1 != 0
                && state.tile(x2, y2) & reverse(d1) != 0
                && state.barrier(x1, y1) & d1 == 0
                && dist[state.at(x2, y2)] < 0
            {
                dist[state.at(x2, y2)] = dist[state.at(x1, y1)] + 1;
                todo.push_back((x2, y2));
            }
        }
    }
    dist
}

fn scene_length(_state: &State) -> f32 {
    3.6
}

/// When the pulse has reached the last terminal.
const SCENE_LIT: f32 = 1.9;

/// The beast, `u` tall, standing on `base` with its middle at `x`.
/// `stride` moves its legs; `fright` opens its eyes and mouth.
fn scene_beast(dr: &mut Drawing, x: f32, base: f32, u: f32, stride: f32, fright: bool, facing: f32) {
    let y = base - u * 0.5;
    let leg = (u * 0.09).max(1.0);
    for side in [-1.0f32, 1.0] {
        let lift = (party::sin(stride + side * party::TURN / 4.0)).max(0.0) * u * 0.1;
        dr.rect(
            (x + side * u * 0.16 - leg) as i32,
            (base - u * 0.16 - lift) as i32,
            (2.0 * leg) as i32,
            (u * 0.16) as i32,
            party::BLACK,
        );
    }
    dr.circle(x as i32, y as i32, (u * 0.36) as i32, party::NIGHT, party::BLACK);
    // An aerial with a red tip, for a signal it never gets.
    dr.thick_line((u * 0.05).max(1.0), x, y - u * 0.34, x + u * 0.1, y - u * 0.56, party::BLACK);
    dr.circle(
        (x + u * 0.1) as i32,
        (y - u * 0.56) as i32,
        (u * 0.06).max(1.0) as i32,
        party::RED,
        party::RED,
    );
    for side in [-1.0f32, 1.0] {
        let (ex, ey) = (x + side * u * 0.14 + facing * u * 0.04, y - u * 0.06);
        let white = if fright { u * 0.12 } else { u * 0.1 };
        dr.circle(ex as i32, ey as i32, white.max(1.0) as i32, party::WHITE, party::BLACK);
        dr.circle(
            (ex + facing * u * 0.04) as i32,
            ey as i32,
            (u * 0.045).max(1.0) as i32,
            party::BLACK,
            party::BLACK,
        );
    }
    if fright {
        dr.circle(x as i32, (y + u * 0.16) as i32, (u * 0.06).max(1.0) as i32, party::BLACK, party::BLACK);
    } else {
        dr.thick_line(
            (u * 0.04).max(1.0),
            x - u * 0.08,
            y + u * 0.17,
            x + u * 0.08,
            y + u * 0.17,
            party::BLACK,
        );
    }
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, ui: &Ui, t: f32) {
    let ts = ds.tilesize;
    let tsf = ts as f32;
    let (w, h, g) = (state.width, state.height, ds.ghost);
    let lt = line_thick(ts);
    let centre = |x: i32, y: i32| {
        let (sx, sy) = ((x - ui.org_x).rem_euclid(w), (y - ui.org_y).rem_euclid(h));
        (
            (WINDOW_OFFSET + ts * (sx + g) + lt / 2 + ts / 2) as f32,
            (WINDOW_OFFSET + ts * (sy + g) + lt / 2 + ts / 2) as f32,
        )
    };

    // The pulse: a bright bead on every tile the front is passing, and
    // a spark at each terminal it lights.
    let dist = scene_distances(state, ui.cx, ui.cy);
    let far = dist.iter().copied().max().unwrap_or(0).max(1) as f32;
    let front = (far + 2.0) * party::phase(t, 0.15, SCENE_LIT);
    let per_tile = (SCENE_LIT - 0.15) / (far + 2.0);
    for y in 0..h {
        for x in 0..w {
            let d = dist[state.at(x, y)];
            if d < 0 {
                continue;
            }
            let behind = front - d as f32;
            if behind <= 0.0 {
                continue;
            }
            let (cx, cy) = centre(x, y);
            if behind < 2.0 && t < SCENE_LIT {
                let r = tsf * 0.2 * (1.0 - behind / 2.0);
                if r >= 1.0 {
                    dr.circle(cx as i32, cy as i32, r as i32, party::GOLD, party::WHITE);
                }
            }
            let wires = state.tile(x, y) & (R | U | L | D);
            if wires.count_ones() == 1 && d > 0 {
                let since = behind * per_tile;
                party::burst(dr, cx, cy, tsf * 0.6, since / 0.5, 8, (x * 31 + y) as u32, party::GOLD);
            }
        }
    }

    // The beast stands at the foot of the board under its sign.
    let (left, top) = ((WINDOW_OFFSET + ts * g) as f32, (WINDOW_OFFSET + ts * g) as f32);
    let (bw, bh) = ((ts * w) as f32, (ts * h) as f32);
    let u = tsf * 1.1;
    let base = top + bh - tsf * 0.08;
    let home = left + bw / 2.0;
    let arrive = party::ease_out(party::phase(t, 0.0, 0.3));
    let flee = party::ease_in(party::phase(t, SCENE_LIT + 0.45, 3.3));
    let jump = {
        let p = party::phase(t, SCENE_LIT + 0.1, SCENE_LIT + 0.45);
        if p > 0.0 && p < 1.0 {
            party::sin(p * party::TURN / 2.0) * u * 0.35
        } else {
            0.0
        }
    };
    let x = home + flee * (bw / 2.0 + lt as f32 + WINDOW_OFFSET as f32 + (ts * g) as f32 + u);
    if arrive > 0.0 && flee < 1.0 {
        if flee > 0.0 {
            // Dust at its heels.
            party::puff(
                dr,
                x - u * 0.5,
                base - u * 0.1,
                u * 0.5,
                (t * 5.0) % 1.0,
                (t * 5.0) as u32,
                party::PALE,
            );
        }
        scene_beast(
            dr,
            x,
            base - jump - (1.0 - arrive) * u * 0.3,
            u * (0.4 + 0.6 * arrive),
            if flee > 0.0 { t * 30.0 } else { 0.0 },
            t > SCENE_LIT,
            if flee > 0.0 { 1.0 } else { 0.0 },
        );
    }

    // Its sign: a cross while there is no connection, a tick once there
    // is. The tick stays a moment after the beast has gone, then goes.
    let leaving = party::phase(t, 3.1, 3.5);
    let size = u * 0.34 * arrive * (1.0 - leaving);
    if size >= 2.0 {
        let (sx, sy) = (home, base - u * 1.25);
        let good = t > SCENE_LIT;
        let half = size as i32;
        dr.round_rect(
            (sx as i32) - half,
            (sy as i32) - half,
            2 * half + 1,
            2 * half + 1,
            half / 3,
            party::BLACK,
        );
        let inset = (half / 8).max(1);
        dr.round_rect(
            (sx as i32) - half + inset,
            (sy as i32) - half + inset,
            2 * (half - inset) + 1,
            2 * (half - inset) + 1,
            half / 3 - inset,
            if good { party::GREEN } else { party::RED },
        );
        let pen = (size * 0.22).max(1.0);
        let k = size * 0.45;
        if good {
            dr.thick_line(pen, sx - k, sy, sx - k * 0.25, sy + k * 0.7, party::WHITE);
            dr.thick_line(pen, sx - k * 0.25, sy + k * 0.7, sx + k, sy - k * 0.65, party::WHITE);
        } else {
            dr.thick_line(pen, sx - k, sy - k, sx + k, sy + k, party::WHITE);
            dr.thick_line(pen, sx - k, sy + k, sx + k, sy - k, party::WHITE);
        }
        party::burst(dr, sx, sy, u * 1.1, party::phase(t, SCENE_LIT, SCENE_LIT + 0.6), 12, 9, party::GREEN);
    }
    let side = 2 * WINDOW_OFFSET + ts * (w.max(h) + 2 * g) + lt;
    dr.update(0, 0, side, side);
}

pub static SCENE: party::Scene = crate::scene!(c"Net", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use core::ffi::c_char;

    extern "C" {
        /// The original C implementation.
        static cref_net: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(state: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_net) }
    }

    const KEYS: &str = "asdfASDFjJ";

    fn params(text: &str) -> Params {
        let mut p = Net::default_params();
        Net::decode_params(&mut p, text.as_bytes());
        assert_eq!(Net::validate_params(&p, true), None, "{text}");
        p
    }

    /// A description and its solution, as the C makes them.
    fn c_desc(params: &str, seed: &str) -> (String, String) {
        unsafe {
            let g = &c().0;
            let p = g.default_params.unwrap()();
            let text = alloc::ffi::CString::new(params).unwrap();
            g.decode_params.unwrap()(p, text.as_ptr());
            let rs = cref_random_new(seed.as_ptr() as *const c_char, seed.len() as c_int);
            let mut aux: *mut c_char = core::ptr::null_mut();
            let desc = g.new_desc.unwrap()(p, rs as *mut _, &mut aux, false);
            let out =
                (CStr::from_ptr(desc).to_str().unwrap().into(), CStr::from_ptr(aux).to_str().unwrap().into());
            free(desc as *mut c_void);
            free(aux as *mut c_void);
            cref_random_free(rs);
            g.free_params.unwrap()(p);
            out
        }
    }

    /// The same from the Rust.
    fn rust_desc(text: &str, seed: &str) -> (String, String) {
        let p = params(text);
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Net::new_desc(&p, &mut rs, false);
        assert_eq!(Net::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        (made.desc, made.aux.unwrap())
    }

    // ---- Comparison with the C ----

    #[test]
    fn matches_c_on_presets() {
        for p in [None, Some("7x7"), Some("9x9"), Some("11x11"), Some("5x5w"), Some("7x7w"), Some("9x9w")] {
            for seed in 0..4 {
                compare(c(), &net, p, &format!("seed{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_with_barriers() {
        for p in ["5x5b0.3", "7x7b1", "6x4wb0.5", "9x9wb0.05", "8x8b0.75a", "7x5wb1", "4x4b0.999"] {
            for seed in 0..4 {
                compare(c(), &net, Some(p), &format!("bar{seed}"), seed, 200, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_without_uniqueness() {
        for p in ["5x5a", "7x7wa", "2x2wa", "2x6wa", "6x2wa", "3x3wa", "10x10a", "9x4wab0.2"] {
            for seed in 0..4 {
                compare(c(), &net, Some(p), &format!("amb{seed}"), seed, 200, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_small_and_odd_sizes() {
        for p in [
            "1x2", "2x1", "1x5", "6x1", "2x2", "2x3", "3x2", "3x3", "3x3w", "4x3w", "3x7", "12x3", "4x9w",
            "1x4a", "1x5w", "5x1w", "2x9", "9x2", "1x3wa",
        ] {
            for seed in 0..5 {
                compare(c(), &net, Some(p), &format!("odd{seed}"), seed, 150, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (p, steps) in [("20x20", 60), ("25x18w", 60), ("30x30", 30), ("32x24wb0.1", 30), ("40x40a", 30)] {
            compare(c(), &net, Some(p), "big", 1, steps, KEYS);
        }
    }

    #[test]
    fn generator_matches_c() {
        for (p, seeds) in [
            ("5x5", 12),
            ("7x7w", 8),
            ("13x11", 6),
            ("13x11w", 6),
            ("2x7", 8),
            ("8x2", 8),
            ("1x9", 4),
            ("9x1w", 4),
            ("2x5wa", 6),
            ("6x6b0.4", 6),
            ("10x7wb0.9a", 6),
            ("25x25", 2),
            ("40x30w", 1),
            ("50x50b0.2", 1),
            ("80x80a", 1),
        ] {
            for seed in 0..seeds {
                let seed = format!("gen{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    /// Two sessions, C and Rust, on a description written by hand.
    fn sessions_with_desc(p: &str, desc: &str) -> (Session, Session) {
        let make = |game: &'static GameTable| {
            let mut s = Session::new(game, Some(p), "handwritten");
            let save = String::from_utf8(s.save()).unwrap();
            let mut edited = String::new();
            for line in save.lines() {
                if line.starts_with("DESC ") {
                    edited.push_str(&format!("DESC    :{}:{desc}\n", desc.len()));
                } else if !line.starts_with("AUXINFO ") {
                    edited.push_str(line);
                    edited.push('\n');
                }
            }
            s.load(edited.as_bytes()).unwrap();
            s
        };
        (make(c()), make(&net))
    }

    /// Where the middle of a tile is on the screen at 32 pixels a tile.
    fn px(tx: i32, ty: i32) -> (i32, i32) {
        (5 + 32 * tx + 15, 5 + 32 * ty + 15)
    }

    #[test]
    fn matches_c_on_handwritten_descriptions() {
        for (p, desc) in [
            // Solved already, and with capitals.
            ("3x3", "1d41e8176"),
            ("3x3", "1D41E8176"),
            // Barriers, some of them cutting wires.
            ("3x3", "1vd4h1e8v1h7v6"),
            ("3x3w", "1vhdvh4vh1vhevh8vh1vh7vh6vh"),
            ("3x3w", "1d4v1e8v1h7h6vh"),
            // No solution.
            ("2x2", "ffff"),
            ("3x2", "f0f0f0"),
            // Empty squares.
            ("3x3", "000050000"),
            ("3x3", "000000000"),
            // Joined on both sides, which the loop finder used to hang on.
            ("2x2wa", "5555"),
            ("2x3wa", "5a5a5f"),
            ("3x2wa", "aaaaaa"),
            ("1x3wa", "555"),
            ("1x3wa", "fff"),
        ] {
            let what = format!("{p} {desc}");
            let (mut a, mut b) = sessions_with_desc(p, desc);
            assert_same(&what, &a.transcript(), &b.transcript());
            for seed in 0..3 {
                a.run(seed, 80, KEYS);
                b.run(seed, 80, KEYS);
                assert_same(&what, &a.transcript(), &b.transcript());
                a.solve();
                b.solve();
                assert_same(&what, &a.transcript(), &b.transcript());
                assert_eq!(a.save(), b.save(), "{what}");
            }
        }
    }

    #[test]
    fn matches_c_moving_the_origin_and_the_source() {
        use ffi::{CURSOR_DOWN, CURSOR_LEFT, CURSOR_RIGHT, CURSOR_UP, MOD_CTRL, MOD_SHFT};
        for p in ["5x5w", "5x5", "4x6wb0.3", "2x4wa", "1x4w"] {
            let mut a = Session::new(c(), Some(p), "origin");
            let mut b = Session::new(&net, Some(p), "origin");
            let mut rng = stream(7);
            for step in 0..120 {
                let arrow = [CURSOR_UP, CURSOR_DOWN, CURSOR_LEFT, CURSOR_RIGHT][rng(4) as usize];
                let mods = [MOD_SHFT, MOD_CTRL, MOD_SHFT | MOD_CTRL, 0][rng(4) as usize];
                let (x, y) = px(rng(4) as i32, rng(4) as i32);
                let events: &[(i32, i32, i32)] = match rng(5) {
                    0 => &[(x, y, ffi::LEFT_BUTTON), (x, y, ffi::LEFT_RELEASE)],
                    1 => &[(x, y, ffi::RIGHT_BUTTON), (x, y, ffi::RIGHT_RELEASE)],
                    2 => &[(0, 0, b'a' as i32)],
                    _ => &[(0, 0, arrow | mods)],
                };
                for &(x, y, button) in events {
                    a.key(x, y, button);
                    b.key(x, y, button);
                }
                if step % 40 == 39 {
                    let (save_a, save_b) = (a.save(), b.save());
                    assert_eq!(String::from_utf8_lossy(&save_a), String::from_utf8_lossy(&save_b), "{p}");
                    a.load(&save_b).unwrap();
                    b.load(&save_a).unwrap();
                }
            }
            assert_same(p, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn matches_c_on_drags() {
        for p in ["5x5", "6x4w", "3x3b0.5"] {
            let mut a = Session::new(c(), Some(p), "drag");
            let mut b = Session::new(&net, Some(p), "drag");
            let mut rng = stream(11);
            for _ in 0..150 {
                // A press somewhere, on the grid or just off it, then a
                // few drags near it and perhaps a release.
                let x = rng(190) as i32 - 10;
                let y = rng(190) as i32 - 10;
                let press = [ffi::LEFT_BUTTON, ffi::LEFT_BUTTON, ffi::RIGHT_BUTTON, ffi::MIDDLE_BUTTON]
                    [rng(4) as usize];
                let (drag, release) = if press == ffi::LEFT_BUTTON {
                    (ffi::LEFT_DRAG, ffi::LEFT_RELEASE)
                } else if press == ffi::RIGHT_BUTTON {
                    (ffi::RIGHT_DRAG, ffi::RIGHT_RELEASE)
                } else {
                    (ffi::MIDDLE_DRAG, ffi::MIDDLE_RELEASE)
                };
                let mut events = vec![(x, y, press)];
                if rng(6) == 0 {
                    events.clear(); // a drag with no press
                }
                for _ in 0..rng(5) {
                    events.push((x + rng(70) as i32 - 35, y + rng(70) as i32 - 35, drag));
                }
                if rng(5) != 0 {
                    events.push((x + rng(9) as i32 - 4, y + rng(9) as i32 - 4, release));
                }
                for (x, y, button) in events {
                    a.key(x, y, button);
                    b.key(x, y, button);
                }
            }
            assert_same(p, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn matches_c_when_solving_without_the_stored_solution() {
        for p in ["5x5", "7x7w", "6x6b0.3", "4x4wa", "9x5a", "2x5wa"] {
            for seed in 0..4 {
                let what = format!("{p} {seed}");
                let (desc, _) = rust_desc(p, &format!("solve{seed}"));
                let (mut a, mut b) = sessions_with_desc(p, &desc);
                a.run(seed, 30, KEYS);
                b.run(seed, 30, KEYS);
                a.solve();
                b.solve();
                a.run(seed + 9, 30, KEYS);
                b.run(seed + 9, 30, KEYS);
                a.solve();
                b.solve();
                assert_same(&what, &a.transcript(), &b.transcript());
                if !p.contains('a') {
                    assert_eq!(b.status(), 1, "{what}");
                }
            }
        }
    }

    /// A deterministic stream of small numbers.
    fn stream(seed: u64) -> impl FnMut(u64) -> u64 {
        let mut rng = seed.wrapping_mul(0x9e3779b97f4a7c15) | 1;
        move |limit| {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            (rng >> 11) % limit
        }
    }

    // ---- The pieces ----

    fn game(text: &str, desc: &str) -> State {
        let p = params(text);
        assert_eq!(Net::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Net::new_game(&p, desc.as_bytes())
    }

    fn play(state: &State, mv: &str) -> State {
        Net::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            other => panic!("expected a move, not {other:?}"),
        }
    }

    fn drawstate(state: &State) -> DrawState {
        DrawState {
            width: state.width,
            height: state.height,
            tilesize: 32,
            visible: Vec::new(),
            to_draw: Vec::new(),
            ghost: 0,
            ghost_visible: Vec::new(),
        }
    }

    #[test]
    fn the_app_can_have_a_wrapping_grid_shown_again_past_its_edges() {
        // The app's own; the original has nothing like it.
        let mut s = Session::new(&net, Some("5x5w"), "ghost");
        let (ts, w0, h0) = s.fit(400, 400, false, 1.0);
        let before = s.save();
        s.key(-1, -1, ffi::APP_EXTRAS_ON);
        // One more row on every side at this size, in the same space.
        let (ts1, w1, h1) = s.fit(w0 + 2 * ts, h0 + 2 * ts, false, 1.0);
        assert_eq!((ts1, w1, h1), (ts, w0 + 2 * ts, h0 + 2 * ts));
        // They are drawn in the colours past the puzzle's own.
        let log = s.transcript();
        let drawn = &log[log.rfind("size ").unwrap()..];
        let colours = |line: &str| -> Vec<usize> {
            let mut words = line.split(' ');
            match words.next() {
                Some("rect") => words.skip(4).take(1).map(|v| v.parse().unwrap()).collect(),
                Some("poly") => words.take(2).map(|v| v.parse().unwrap()).collect(),
                _ => Vec::new(),
            }
        };
        let used: Vec<usize> = drawn.lines().flat_map(colours).collect();
        assert!(used.iter().any(|&c| c >= NCOLOURS) && used.iter().any(|&c| c < NCOLOURS));
        assert!(used.iter().all(|&c| c <= COL_OUTSIDE));
        assert!(drawn.contains(&format!("rect 0 0 {w1} {h1} {COL_OUTSIDE}")));

        // A touch on them does nothing; one on the grid lands a tile
        // further in than before.
        let at = |tile: i32| WINDOW_OFFSET + ts * tile + ts / 2;
        for button in [ffi::LEFT_BUTTON, ffi::LEFT_RELEASE] {
            s.key(at(0), at(2), button);
        }
        assert_eq!(s.save(), before);
        let mut plain = Session::new(&net, Some("5x5w"), "ghost");
        plain.fit(400, 400, false, 1.0);
        for button in [ffi::LEFT_BUTTON, ffi::LEFT_RELEASE] {
            s.key(at(1), at(3), button);
            plain.key(at(0), at(2), button);
        }
        assert_ne!(s.save(), before);
        assert_eq!(s.save(), plain.save());

        // Taken away again, the size is as it was.
        s.key(-1, -1, ffi::APP_EXTRAS_OFF);
        assert_eq!(s.fit(400, 400, false, 1.0), (ts, w0, h0));

        // A grid that does not wrap has nothing to show.
        let mut flat = Session::new(&net, Some("5x5"), "ghost");
        let size = flat.fit(400, 400, false, 1.0);
        flat.key(-1, -1, ffi::APP_EXTRAS_ON);
        assert_eq!(flat.fit(400, 400, false, 1.0), size);
    }

    /// A 3x3 grid in its solved position: a tree with the T-pieces down
    /// the middle column.
    const SOLVED: &str = "1d41e8176";

    fn hex(tiles: &[u8]) -> String {
        tiles.iter().map(|&t| HEX[(t & 0xF) as usize] as char).collect()
    }

    #[test]
    fn rotations() {
        assert_eq!([R, U, L, D].map(turn_left), [U, L, D, R]);
        assert_eq!([R, U, L, D].map(turn_right), [D, R, U, L]);
        assert_eq!([R, U, L, D].map(reverse), [L, D, R, U]);
        for tile in 0..16u8 {
            assert_eq!(turn_right(turn_left(tile)), tile);
            assert_eq!(reverse(tile), turn_left(turn_left(tile)));
            assert_eq!(count(turn_left(tile)), count(tile));
            assert_eq!(rotate(tile, 0), tile);
            assert_eq!(rotate(tile, 1), turn_left(tile));
            assert_eq!(rotate(tile, 2), reverse(tile));
            assert_eq!(rotate(tile, 3), turn_right(tile));
            assert_eq!(rotate(tile, 7), turn_right(tile));
        }
        // A tile that is not turned keeps its lock; one that is loses it.
        assert_eq!(rotate(R | LOCKED, 0), R | LOCKED);
        assert_eq!(rotate(R | LOCKED, 1), U);
        assert_eq!((dx(R), dy(R), dx(U), dy(U), dx(L), dy(L), dx(D), dy(D)), (1, 0, 0, -1, -1, 0, 0, 1));
        assert_eq!(offset(4, 3, 3, 0, R), (0, 0));
        assert_eq!(offset(4, 3, 0, 0, U), (0, 2));
        assert_eq!(err(D), 0x200);
    }

    #[test]
    fn params_decode_and_encode() {
        let p = params("7x4wb0.25a");
        assert_eq!(
            p,
            Params { width: 7, height: 4, wrapping: true, unique: false, barrier_probability: 0.25 }
        );
        assert_eq!(Net::encode_params(&p, true), "7x4wb0.25a");
        assert_eq!(Net::encode_params(&p, false), "7x4w");

        // One number is both sides, and what is not said is left alone.
        let mut p = Params { width: 1, height: 1, wrapping: true, unique: false, barrier_probability: 0.5 };
        Net::decode_params(&mut p, b"6");
        assert_eq!(
            p,
            Params { width: 6, height: 6, wrapping: true, unique: false, barrier_probability: 0.5 }
        );

        // The flags come in any order, and anything else is skipped.
        let p = params("3x5azb1w");
        assert_eq!(
            p,
            Params { width: 3, height: 5, wrapping: true, unique: false, barrier_probability: 1.0 }
        );
        assert_eq!(Net::encode_params(&p, true), "3x5wb1a");
        assert_eq!(Net::encode_params(&Net::default_params(), true), "5x5");
    }

    #[test]
    fn presets() {
        let names: Vec<String> = (0..9).filter_map(Net::fetch_preset).map(|(name, _)| name).collect();
        assert_eq!(
            names,
            ["5x5", "7x7", "9x9", "11x11", "5x5 wrapping", "7x7 wrapping", "9x9 wrapping", "11x11 wrapping"]
        );
        assert!(Net::fetch_preset(-1).is_none());
        let (_, p) = Net::fetch_preset(6).unwrap();
        assert_eq!(p, Params { width: 9, height: 9, wrapping: true, unique: true, barrier_probability: 0.0 });
        assert_eq!(Net::fetch_preset(0).unwrap().1, Net::default_params());
    }

    #[test]
    fn params_validation() {
        let check = |text: &str, full: bool| {
            let mut p = Net::default_params();
            Net::decode_params(&mut p, text.as_bytes());
            Net::validate_params(&p, full).map(|m| m.to_str().unwrap())
        };
        assert_eq!(check("5x5", true), None);
        assert_eq!(check("1x2", true), None);
        assert_eq!(check("0x5", true), Some("Width and height must both be greater than zero"));
        assert_eq!(check("5x0", true), Some("Width and height must both be greater than zero"));
        assert_eq!(check("1x1", true), Some("At least one of width and height must be greater than one"));
        assert_eq!(check("65536x65536", true), Some("Width times height must not be unreasonably large"));
        assert_eq!(check("5x5b1.5", true), Some("Barrier probability may not be greater than 1"));
        let negative = Params { barrier_probability: -0.1, ..Net::default_params() };
        assert_eq!(
            Net::validate_params(&negative, true).map(|m| m.to_str().unwrap()),
            Some("Barrier probability may not be negative")
        );

        // A wrapping grid two across cannot be made with one solution,
        // but can be played, and can be made without that promise.
        let two = "No wrapping puzzle with a width or height of 2 can have a unique solution";
        assert_eq!(check("2x5w", true), Some(two));
        assert_eq!(check("5x2w", true), Some(two));
        assert_eq!(check("2x5w", false), None);
        assert_eq!(check("2x5wa", true), None);
        assert_eq!(check("2x5", true), None);
    }

    #[test]
    fn description_validation() {
        let p = params("3x3");
        let check = |desc: &str| Net::validate_desc(&p, desc.as_bytes()).map(|m| m.to_str().unwrap());
        assert_eq!(check(SOLVED), None);
        assert_eq!(check("1D41E8176"), None);
        assert_eq!(check("1vhd4hv1e8176hhvv"), None);
        assert_eq!(check("1d41e817"), Some("Game description shorter than expected"));
        assert_eq!(check(""), Some("Game description shorter than expected"));
        assert_eq!(check("1d41e81766"), Some("Game description longer than expected"));
        assert_eq!(check("1d41g8176"), Some("Invalid character in game description"));
        assert_eq!(check("v1d41e8176"), Some("Invalid character in game description"));
    }

    #[test]
    fn new_game_reads_tiles_and_barriers() {
        let state = game("3x3", "1vd4h1e8176");
        assert_eq!(hex(&state.tiles), SOLVED);
        assert!(!state.wrapping && !state.completed && !state.used_solve);
        // The edge of the grid, the barrier right of (0,0) and the one
        // below (2,0), each seen from both sides.
        assert_eq!(state.barrier(0, 0), U | L | R);
        assert_eq!(state.barrier(1, 0), U | L);
        assert_eq!(state.barrier(2, 0), U | R | D);
        assert_eq!(state.barrier(2, 1), R | U);
        assert_eq!(state.barrier(1, 1), 0);
        assert_eq!(state.barrier(1, 2), D);

        // On a wrapping grid they go round the edge.
        let state = game("3x3w", "1d4v1e817h6");
        assert!(state.wrapping);
        assert_eq!(state.barrier(2, 0), R);
        assert_eq!(state.barrier(0, 0), L);
        assert_eq!(state.barrier(1, 2), D);
        assert_eq!(state.barrier(1, 0), U);

        // A wrapping grid walled in all round does not wrap after all.
        let state = game("3x3w", "1d4v1e8v1h7h6vh");
        assert!(!state.wrapping);
        let state = game("3x3w", "1d4v1e8v1h7h6v");
        assert!(state.wrapping);

        // Capitals are the same, and a short description leaves the rest
        // empty.
        assert_eq!(hex(&game("3x3", "1D41E8176").tiles), SOLVED);
        assert_eq!(hex(&Net::new_game(&params("3x3"), b"1d4").tiles), "1d4000000");
    }

    #[test]
    fn solver_solves_a_small_grid() {
        // Every tile but one turned some way.
        let state = game("3x3", "2b81728ec");
        let mut tiles = state.tiles.clone();
        assert_eq!(net_solver(3, 3, &mut tiles, Some(&state.barriers), false), Solved::Fully);
        assert_eq!(hex(&tiles), SOLVED);
        assert!(tiles.iter().all(|&t| t & LOCKED != 0));

        // The same without being told where the edge is, as the
        // generator uses it.
        let mut tiles = state.tiles.clone();
        assert_eq!(net_solver(3, 3, &mut tiles, None, false), Solved::Fully);
        assert_eq!(hex(&tiles), SOLVED);
    }

    #[test]
    fn solver_reports_what_it_cannot_do() {
        // A cross in a corner cannot be.
        let mut tiles = vec![0xF, 0xF, 0xF, 0xF];
        assert_eq!(net_solver(2, 2, &mut tiles, None, false), Solved::Impossible);
        assert_eq!(tiles, [0xF; 4], "left alone");

        // A wire into a barrier cannot be either.
        let state = game("2x1", "1v4");
        let mut tiles = state.tiles.clone();
        assert_eq!(net_solver(2, 1, &mut tiles, Some(&state.barriers), false), Solved::Impossible);

        // Four corners on a wrapping grid can be joined up more than one
        // way, so nothing is decided; and what is not decided is left as
        // it was, unmarked.
        let mut tiles = vec![R | D | LOCKED, R | D, R | D, R | D];
        assert_eq!(net_solver(2, 2, &mut tiles, None, true), Solved::Partly);
        assert_eq!(tiles, [R | D; 4]);

        // An empty grid is solved, for what that is worth.
        let mut tiles = vec![0; 6];
        assert_eq!(net_solver(3, 2, &mut tiles, None, false), Solved::Fully);
        assert_eq!(tiles, [LOCKED; 6]);
    }

    #[test]
    fn solver_uses_dead_ends() {
        // Two endpoints facing each other would be a network of their
        // own, so in a row of four the ends must face inwards and the
        // middle two join them: only the dead end reasoning rules out
        // the middle tiles turning away.
        let mut tiles = vec![U, U | D, U | D, D];
        assert_eq!(net_solver(4, 1, &mut tiles, None, false), Solved::Fully);
        assert_eq!(hex(&tiles), "1554");
    }

    /// Checks everything that should be true of a generated puzzle.
    fn check_puzzle(text: &str, seed: &str) {
        let what = format!("{text} {seed}");
        let p = params(text);
        let (w, h) = (p.width, p.height);
        let (desc, aux) = rust_desc(text, seed);
        let state = game(text, &desc);
        let solution: Vec<u8> = aux.bytes().map(|c| hex_value(c).unwrap()).collect();
        assert_eq!(solution.len(), state.tiles.len(), "{what}");

        // The solution is a tree that spans the grid: every wire is met,
        // no tile is a cross or empty, there is one wire fewer than
        // there are tiles and all of them are connected.
        let mut wires = 0;
        for y in 0..h {
            for x in 0..w {
                let tile = solution[(y * w + x) as usize];
                assert!((1..=3).contains(&count(tile)), "{what}");
                for d in DIRECTIONS {
                    if tile & d != 0 {
                        let (x2, y2) = offset(w, h, x, y, d);
                        if !p.wrapping {
                            assert!(
                                (x2 - x).abs() <= 1 && (y2 - y).abs() <= 1,
                                "{what}: a wire off the edge"
                            );
                        }
                        assert!(solution[(y2 * w + x2) as usize] & reverse(d) != 0, "{what}: a loose end");
                        wires += 1;
                    }
                }
                // No barrier is in the way of it.
                assert_eq!(tile & state.barrier(x, y), 0, "{what}");
            }
        }
        assert_eq!(wires, 2 * (w * h - 1), "{what}");
        let solved = State { tiles: solution.clone(), ..state.clone() };
        assert!(compute_active(&solved, 0, 0).iter().all(|&a| a == ACTIVE), "{what}");
        assert!(compute_loops(&solved, true).iter().all(|&l| l == 0), "{what}");

        // The puzzle is the solution with the tiles turned; it is not
        // solved to begin with, and shows no loops.
        for (&tile, &want) in state.tiles.iter().zip(&solution) {
            assert!((0..4).any(|n| rotate(want, n) == tile), "{what}");
        }
        assert!(compute_active(&state, w / 2, h / 2).contains(&0), "{what}");
        assert!(compute_loops(&state, true).iter().all(|&l| l == 0), "{what}");

        // As many barriers as were asked for.
        let internal = |x: i32, y: i32, d: u8| {
            let edge = match d {
                R => x == w - 1,
                _ => y == h - 1,
            };
            p.wrapping || !edge
        };
        let (mut candidates, mut barriers) = (0, 0);
        for y in 0..h {
            for x in 0..w {
                for d in [R, D] {
                    if internal(x, y, d) {
                        candidates += (solution[(y * w + x) as usize] & d == 0) as i32;
                        barriers += (state.barrier(x, y) & d != 0) as i32;
                    }
                }
            }
        }
        assert_eq!(barriers, (p.barrier_probability * candidates as f32) as i32, "{what}");

        // The solver can do it, if that was promised, and gets the
        // solution that was stored.
        if p.unique {
            let mut tiles = state.tiles.clone();
            assert_eq!(
                net_solver(w, h, &mut tiles, Some(&state.barriers), state.wrapping),
                Solved::Fully,
                "{what}"
            );
            assert_eq!(hex(&tiles), aux, "{what}");
            let mut tiles = state.tiles.clone();
            assert_eq!(net_solver(w, h, &mut tiles, None, p.wrapping), Solved::Fully, "{what}");
            assert_eq!(hex(&tiles), aux, "{what}");
        }

        // Solve gets there, from the stored solution or by working it
        // out.
        let by_aux = play(&state, &Net::solve(&state, &state, Some(aux.as_bytes())).unwrap());
        assert!(by_aux.completed && by_aux.used_solve, "{what}");
        assert_eq!(hex(&by_aux.tiles), aux, "{what}");
        assert!(by_aux.tiles.iter().all(|&t| t & LOCKED != 0), "{what}");
        let by_solver = play(&state, &Net::solve(&state, &state, None).unwrap());
        assert_eq!(by_solver.completed, p.unique || by_solver.completed, "{what}");
        if p.unique {
            assert_eq!(by_solver.tiles, by_aux.tiles, "{what}");
        }
    }

    #[test]
    fn generated_puzzles_are_sound() {
        for text in [
            "5x5",
            "7x7",
            "5x5w",
            "9x9w",
            "3x3",
            "1x6",
            "6x1",
            "2x2",
            "2x5",
            "5x2",
            "1x4w",
            "3x8w",
            "6x6b0.5",
            "5x7wb1",
            "4x4b1",
            "8x3b0.01",
            "6x6a",
            "2x4wa",
            "4x2wa",
            "5x5wab0.3",
            "12x12",
            "15x10w",
        ] {
            for seed in 0..6 {
                check_puzzle(text, &format!("sound{seed}"));
            }
        }
    }

    #[test]
    fn generated_large_puzzles_are_sound() {
        check_puzzle("30x30", "large");
        check_puzzle("36x24w", "large");
        check_puzzle("40x40b0.3", "large");
    }

    #[test]
    fn puzzles_without_the_promise_can_be_ambiguous() {
        // On a wrapping grid two across, the solver must sometimes be
        // left with tiles it cannot decide; it never finds such a puzzle
        // impossible.
        let mut undecided = 0;
        for seed in 0..30 {
            let (desc, _) = rust_desc("2x4wa", &format!("amb{seed}"));
            let state = game("2x4wa", &desc);
            let mut tiles = state.tiles.clone();
            match net_solver(2, 4, &mut tiles, Some(&state.barriers), true) {
                Solved::Impossible => panic!("{desc}"),
                Solved::Partly => undecided += 1,
                Solved::Fully => {}
            }
        }
        assert!(undecided > 0);
    }

    #[test]
    fn rank_set_matches_a_sorted_list() {
        let mut rng = stream(3);
        for limit in [1usize, 2, 7, 64, 65, 300] {
            let mut set = RankSet::new(limit);
            let mut model: Vec<usize> = Vec::new();
            for _ in 0..2000 {
                let k = rng(limit as u64) as usize;
                match rng(4) {
                    0 | 1 => {
                        set.add(k);
                        if let Err(at) = model.binary_search(&k) {
                            model.insert(at, k);
                        }
                    }
                    2 => {
                        set.remove(k);
                        if let Ok(at) = model.binary_search(&k) {
                            model.remove(at);
                        }
                    }
                    _ => {
                        if !model.is_empty() {
                            let n = rng(model.len() as u64) as usize;
                            assert_eq!(set.take_nth(n), model.remove(n));
                        }
                    }
                }
                assert_eq!(set.len, model.len());
            }
            while !model.is_empty() {
                assert_eq!(set.take_nth(0), model.remove(0));
            }
        }
    }

    #[test]
    fn square_and_direction_keys_sort_as_the_c_does() {
        let (w, h) = (4, 3);
        let mut all = Vec::new();
        for x in 0..w {
            for y in 0..h {
                for d in DIRECTIONS {
                    all.push(Xyd { x, y, direction: d });
                }
            }
        }
        let mut sorted = all.clone();
        sorted.sort();
        assert_eq!(all, sorted);
        for (i, xyd) in all.iter().enumerate() {
            assert_eq!(xyd_key(h, xyd.x, xyd.y, xyd.direction), i);
            assert_eq!(xyd_from_key(h, i), *xyd);
        }
    }

    #[test]
    fn active_squares_stop_at_barriers_and_loose_ends() {
        let state = game("3x3", SOLVED);
        assert!(compute_active(&state, 1, 1).iter().all(|&a| a == ACTIVE));
        assert!(compute_active(&state, 2, 0).iter().all(|&a| a == ACTIVE));

        // Turn the top T-piece to point up, right and down, and the top
        // left corner is cut off.
        let turned = play(&state, "A1,0");
        let mut expected = [ACTIVE; 9];
        expected[0] = 0;
        assert_eq!(compute_active(&turned, 1, 1), expected);
        assert_eq!(compute_active(&turned, 0, 0), [ACTIVE, 0, 0, 0, 0, 0, 0, 0, 0]);

        // A barrier cuts a wire.
        let state = game("3x3", "1vd41e8176");
        assert_eq!(compute_active(&state, 0, 0), [ACTIVE, 0, 0, 0, 0, 0, 0, 0, 0]);
    }

    #[test]
    fn loops_are_found() {
        // A square of four corners, in a 2x2 grid.
        let state = game("2x2", "9c36");
        let loops = compute_loops(&state, true);
        assert_eq!(loops, [err(R) | err(D), err(L) | err(D), err(R) | err(U), err(L) | err(U)]);
        // Not if only locked tiles count, until all four are locked.
        assert_eq!(compute_loops(&state, false), [0; 4]);
        let three = play(&state, "L0,0;L1,0;L0,1");
        assert_eq!(compute_loops(&three, false), [0; 4]);
        let four = play(&three, "L1,1");
        assert_eq!(compute_loops(&four, false), loops);

        // A barrier breaks it.
        let state = game("2x2", "9vc36");
        assert_eq!(compute_loops(&state, true), [0; 4]);

        // A tree has none.
        assert!(compute_loops(&game("3x3", SOLVED), true).iter().all(|&l| l == 0));
    }

    #[test]
    fn loops_through_the_edge_of_a_narrow_wrapping_grid() {
        // Two across: the two tiles of a row are joined on both sides.
        let state = game("2x2wa", "5500");
        assert_eq!(compute_loops(&state, true), [err(R) | err(L), err(R) | err(L), 0, 0]);
        // Joined on one side only is no loop.
        let state = game("2x2wa", "1400");
        assert_eq!(compute_loops(&state, true), [0; 4]);
        // With a barrier on one side it is no loop either.
        let state = game("2x2wa", "5v500");
        assert_eq!(compute_loops(&state, true), [0; 4]);

        // One across: a tile is joined to itself.
        let state = game("1x3wa", "500");
        assert_eq!(compute_loops(&state, true), [err(R) | err(L), 0, 0]);
        // And a column of three is a loop round the other way.
        let state = game("1x3wa", "aaa");
        assert_eq!(compute_loops(&state, true), [err(U) | err(D); 3]);

        // The generator looks for loops as if every grid wrapped.
        let mut fls = FindLoop::new(4);
        assert_eq!(
            compute_loops_inner(&mut fls, 2, 2, &[5, 5, 0, 0], None, true),
            [err(R) | err(L), err(R) | err(L), 0, 0]
        );
    }

    #[test]
    fn narrow_grids_are_generated() {
        // These used to hang, in the C as well, when a tile was joined
        // to its neighbour on both sides.
        for text in ["2x3", "3x2", "2x6wa", "6x2wa", "2x9", "9x2", "2x2wa"] {
            for seed in 0..12 {
                check_puzzle(text, &format!("narrow{seed}"));
            }
        }
    }

    #[test]
    fn taps_and_long_presses() {
        let state = game("3x3", SOLVED);
        let ds = drawstate(&state);
        let mut ui = Net::new_ui(Some(&state));
        let (x, y) = px(2, 1);

        // Nothing happens until the finger comes up; then the tile turns
        // anticlockwise.
        assert_eq!(Net::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON), Move::Unused);
        assert_eq!((ui.dragtilex, ui.dragtiley, ui.dragstartx, ui.dragstarty), (2, 1, 15, 15));
        assert_eq!(made(Net::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_RELEASE)), "A2,1");

        // A long press locks, and a locked tile does not turn.
        assert_eq!(made(Net::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::RIGHT_BUTTON)), "L2,1");
        assert_eq!(made(Net::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::MIDDLE_BUTTON)), "L2,1");
        let locked = play(&state, "L2,1");
        assert_eq!(Net::interpret_move(&locked, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON), Move::Unused);
        assert_eq!(Net::interpret_move(&locked, &mut ui, Some(&ds), x, y, ffi::LEFT_RELEASE), Move::Unused);
        assert_eq!(made(Net::interpret_move(&locked, &mut ui, Some(&ds), x, y, ffi::RIGHT_BUTTON)), "L2,1");
        assert_eq!(Net::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::RIGHT_RELEASE), Move::Unused);

        // A press off the grid, or on a grid line, does nothing, and
        // forgets the tile.
        for (x, y) in [(2, 50), (50, 2), (5 + 96, 50), (50, 5 + 96), (500, 50)] {
            ui.dragtilex = 1;
            assert_eq!(Net::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON), Move::Unused);
            assert_eq!(ui.dragtilex, -1, "{x},{y}");
            assert_eq!(
                Net::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_RELEASE),
                Move::Unused
            );
        }
        assert_eq!(
            Net::interpret_move(&state, &mut ui, Some(&ds), 5 + 31, 50, ffi::LEFT_BUTTON),
            Move::Unused
        );
        assert_eq!(
            Net::interpret_move(&state, &mut ui, Some(&ds), 50, 5 + 63, ffi::RIGHT_BUTTON),
            Move::Unused
        );

        // A click hides the keyboard cursor, which needs a redraw.
        ui.cur_visible = true;
        assert_eq!(Net::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert!(!ui.cur_visible);
    }

    #[test]
    fn dragging_turns_a_tile_to_follow_the_finger() {
        let state = game("3x3", SOLVED);
        let ds = drawstate(&state);
        let mut ui = Net::new_ui(Some(&state));
        // Tile (1,1) covers x and y from 37 to 68. Press near the middle
        // of its right side.
        let press = |ui: &mut Ui| {
            assert_eq!(
                Net::interpret_move(&state, ui, Some(&ds), 37 + 28, 37 + 16, ffi::LEFT_BUTTON),
                Move::Unused
            );
        };
        let drag = |ui: &mut Ui, x: i32, y: i32| {
            Net::interpret_move(&state, ui, Some(&ds), 37 + x, 37 + y, ffi::LEFT_DRAG)
        };

        press(&mut ui);
        // A small movement is nothing.
        assert_eq!(drag(&mut ui, 27, 12), Move::Unused);
        assert!(!ui.dragged);
        // Up to the top is a quarter turn anticlockwise.
        assert_eq!(made(drag(&mut ui, 16, 2)), "A1,1");
        assert!(ui.dragged);
        assert_eq!((ui.dragstartx, ui.dragstarty), (16, 3));
        // Staying there asks for nothing more.
        assert_eq!(drag(&mut ui, 15, 4), Move::Unused);
        // On round to the left, another.
        assert_eq!(made(drag(&mut ui, 2, 14)), "A1,1");
        // Back to the top is clockwise.
        assert_eq!(made(drag(&mut ui, 16, 2)), "C1,1");
        // Straight across to the bottom is half a turn.
        assert_eq!(made(drag(&mut ui, 16, 29)), "F1,1");
        // The finger may leave the tile, and the grid.
        assert_eq!(made(drag(&mut ui, 60, 16)), "A1,1");
        assert_eq!(drag(&mut ui, 400, 16), Move::Unused);
        assert_eq!(made(drag(&mut ui, -60, 16)), "F1,1");
        // Lifting after a drag does not turn it again.
        assert_eq!(Net::interpret_move(&state, &mut ui, Some(&ds), 40, 40, ffi::LEFT_RELEASE), Move::Unused);

        // A locked tile is not dragged round.
        let locked = play(&state, "L1,1");
        press(&mut ui);
        assert_eq!(
            Net::interpret_move(&locked, &mut ui, Some(&ds), 37 + 16, 37 + 2, ffi::LEFT_DRAG),
            Move::Unused
        );

        // Nor is anything without a press on a tile first.
        ui.dragtilex = -1;
        assert_eq!(drag(&mut ui, 16, 2), Move::Unused);
    }

    #[test]
    fn keys_turn_lock_and_move() {
        let state = game("3x3", SOLVED);
        let mut ui = Net::new_ui(Some(&state));
        assert_eq!((ui.cur_x, ui.cur_y, ui.cx, ui.cy), (1, 1, 1, 1));
        let key = |ui: &mut Ui, button: i32| Net::interpret_move(&state, ui, None, 0, 0, button);

        assert_eq!(made(key(&mut ui, b'a' as i32)), "A1,1");
        assert!(ui.cur_visible);
        assert_eq!(made(key(&mut ui, b'A' as i32)), "A1,1");
        assert_eq!(made(key(&mut ui, b'd' as i32)), "C1,1");
        assert_eq!(made(key(&mut ui, b'D' as i32)), "C1,1");
        assert_eq!(made(key(&mut ui, b'f' as i32)), "F1,1");
        assert_eq!(made(key(&mut ui, b'F' as i32)), "F1,1");
        assert_eq!(made(key(&mut ui, b's' as i32)), "L1,1");
        assert_eq!(made(key(&mut ui, b'S' as i32)), "L1,1");
        assert_eq!(made(key(&mut ui, ffi::CURSOR_SELECT)), "A1,1");
        assert_eq!(made(key(&mut ui, ffi::CURSOR_SELECT2)), "L1,1");
        assert_eq!(key(&mut ui, b'q' as i32), Move::Unused);

        // The cursor goes round the edges even when the grid does not.
        assert_eq!(key(&mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!(key(&mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (0, 1));
        assert_eq!(key(&mut ui, ffi::CURSOR_UP), Move::UiUpdate);
        assert_eq!(key(&mut ui, ffi::CURSOR_UP), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (0, 2));
        assert_eq!(made(key(&mut ui, b'd' as i32)), "C0,2");

        // Ctrl moves the source of power. Shift would move the origin,
        // but this grid does not wrap.
        assert_eq!(key(&mut ui, ffi::CURSOR_LEFT | ffi::MOD_CTRL), Move::UiUpdate);
        assert_eq!((ui.cx, ui.cy, ui.org_x, ui.org_y), (0, 1, 0, 0));
        assert_eq!(key(&mut ui, ffi::CURSOR_LEFT | ffi::MOD_SHFT), Move::Unused);
        assert_eq!(key(&mut ui, ffi::CURSOR_DOWN | ffi::MOD_SHFT | ffi::MOD_CTRL), Move::Unused);
        assert_eq!((ui.cx, ui.cy, ui.org_x, ui.org_y), (0, 1, 0, 0));

        // A locked tile is not turned, though it can be unlocked.
        let locked = play(&state, "L0,2");
        assert_eq!(Net::interpret_move(&locked, &mut ui, None, 0, 0, b'a' as i32), Move::Unused);
        assert_eq!(made(Net::interpret_move(&locked, &mut ui, None, 0, 0, b's' as i32)), "L0,2");
        assert_eq!(Net::current_key_label(&ui, &locked, ffi::CURSOR_SELECT2), c"Unlock");
        assert_eq!(Net::current_key_label(&ui, &locked, ffi::CURSOR_SELECT), c"");
        assert_eq!(Net::current_key_label(&ui, &state, ffi::CURSOR_SELECT2), c"Lock");
        assert_eq!(Net::current_key_label(&ui, &state, ffi::CURSOR_SELECT), c"Rotate");
        assert_eq!(Net::current_key_label(&ui, &state, ffi::CURSOR_UP), c"");
    }

    #[test]
    fn the_origin_moves_on_a_wrapping_grid() {
        let state = game("4x3w", "000000000000");
        let ds = drawstate(&state);
        let mut ui = Net::new_ui(Some(&state));
        let key = |ui: &mut Ui, button: i32| Net::interpret_move(&state, ui, None, 0, 0, button);

        assert_eq!(key(&mut ui, ffi::CURSOR_RIGHT | ffi::MOD_SHFT), Move::UiUpdate);
        assert_eq!(key(&mut ui, ffi::CURSOR_UP | ffi::MOD_SHFT), Move::UiUpdate);
        assert_eq!((ui.org_x, ui.org_y, ui.cx, ui.cy), (1, 2, 2, 1));
        assert_eq!(key(&mut ui, ffi::CURSOR_DOWN | ffi::MOD_SHFT | ffi::MOD_CTRL), Move::UiUpdate);
        assert_eq!((ui.org_x, ui.org_y, ui.cx, ui.cy), (1, 0, 2, 2));

        // A click is on the tile that is drawn there.
        let (x, y) = px(3, 2);
        assert_eq!(made(Net::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::RIGHT_BUTTON)), "L0,2");
        let (x, y) = px(0, 0);
        assert_eq!(made(Net::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::RIGHT_BUTTON)), "L1,0");

        // It is saved with the game.
        assert_eq!(Net::encode_ui(&ui).unwrap(), "O1,0;C2,2");
    }

    #[test]
    fn ui_encoding() {
        let state = game("4x3w", "000000000000");
        let mut ui = Net::new_ui(Some(&state));
        assert_eq!(Net::encode_ui(&ui).unwrap(), "O0,0;C2,1");

        Net::decode_ui(&mut ui, b"O3,2;C0,1", Some(&state));
        assert_eq!((ui.org_x, ui.org_y, ui.cx, ui.cy), (3, 2, 0, 1));
        // Each pair is taken only if it is on the grid.
        Net::decode_ui(&mut ui, b"O4,0;C1,1", Some(&state));
        assert_eq!((ui.org_x, ui.org_y, ui.cx, ui.cy), (3, 2, 1, 1));
        Net::decode_ui(&mut ui, b"O1,1;C0,3", Some(&state));
        assert_eq!((ui.org_x, ui.org_y, ui.cx, ui.cy), (1, 1, 1, 1));
        Net::decode_ui(&mut ui, b"O-1,0;C0,-1", Some(&state));
        assert_eq!((ui.org_x, ui.org_y, ui.cx, ui.cy), (1, 1, 1, 1));
        // And nothing at all of a string that is not complete.
        for bad in ["", "O2,2", "O2,2;C0", "O2,2C0,0", "C0,0;O2,2", "O2;C0,0"] {
            Net::decode_ui(&mut ui, bad.as_bytes(), Some(&state));
            assert_eq!((ui.org_x, ui.org_y, ui.cx, ui.cy), (1, 1, 1, 1), "{bad}");
        }
        // Anything after it is ignored.
        Net::decode_ui(&mut ui, b"O0,2;C3,0;X", Some(&state));
        assert_eq!((ui.org_x, ui.org_y, ui.cx, ui.cy), (0, 2, 3, 0));
    }

    #[test]
    fn preferences_and_a_ui_without_a_game() {
        let mut ui = Net::new_ui(None);
        assert!(ui.rs.is_none() && ui.unlocked_loops);
        match &Net::get_prefs(&ui)[..] {
            [ConfigItem::Boolean { name, kw, value }] => {
                assert_eq!(*name, c"Highlight loops involving unlocked squares");
                assert_eq!(*kw, Some(c"unlocked-loops"));
                assert!(*value);
            }
            _ => panic!("expected one boolean"),
        }
        ui.unlocked_loops = false;
        assert!(matches!(&Net::get_prefs(&ui)[..], [ConfigItem::Boolean { value: false, .. }]));

        Net::set_cursor_visibility(&mut ui, true);
        assert!(ui.cur_visible);
    }

    #[test]
    fn jumbling_turns_only_unlocked_tiles() {
        let state = play(&game("3x3", SOLVED), "L0,0;L1,1;L2,2");
        let mut ui = Net::new_ui(Some(&state));
        let mut seen = [0u8; 4];
        for _ in 0..20 {
            let mv = made(Net::interpret_move(&state, &mut ui, None, 0, 0, b'j' as i32));
            assert!(mv.starts_with('J'), "{mv}");
            for item in mv[1..].split(';').filter(|item| !item.is_empty()) {
                assert!(!["0,0", "1,1", "2,2"].contains(&&item[1..]), "{mv}");
                seen["AFC".find(&item[..1]).unwrap()] += 1;
            }
            let after = play(&state, &mv);
            // Not animated, not solved by the computer, and the locked
            // tiles are where they were.
            assert_eq!((after.last_rotate_dir, after.used_solve), (0, false));
            for at in [0, 4, 8] {
                assert_eq!(after.tiles[at], state.tiles[at]);
            }
            for (&was, &now) in state.tiles.iter().zip(&after.tiles) {
                assert!((0..4).any(|n| rotate(was, n) & 0xF == now & 0xF));
            }
        }
        assert!(seen[..3].iter().all(|&n| n > 0), "every kind of turn turns up: {seen:?}");
        assert_eq!(made(Net::interpret_move(&state, &mut ui, None, 0, 0, b'J' as i32)).as_bytes()[0], b'J');
    }

    #[test]
    fn moves_are_executed() {
        let state = game("3x3", "1d41e8176");

        let a = play(&state, "A2,1");
        assert_eq!(a.tile(2, 1), R);
        assert_eq!((a.last_rotate_x, a.last_rotate_y, a.last_rotate_dir), (2, 1, 1));
        let c = play(&state, "C2,1");
        assert_eq!(c.tile(2, 1), L);
        assert_eq!((c.last_rotate_x, c.last_rotate_y, c.last_rotate_dir), (2, 1, -1));
        let f = play(&state, "F2,1");
        assert_eq!(f.tile(2, 1), U);
        assert_eq!(f.last_rotate_dir, 2);
        let l = play(&state, "L2,1");
        assert_eq!(l.tile(2, 1), D | LOCKED);
        assert_eq!((l.last_rotate_x, l.last_rotate_y, l.last_rotate_dir), (2, 1, 0));
        assert_eq!(play(&l, "L2,1").tile(2, 1), D);

        // Turning a locked tile by hand-written move takes the lock off,
        // as it does in the C.
        assert_eq!(play(&l, "A2,1").tile(2, 1), R);

        // Several at once, as a jumble or a solution: no animation.
        let j = play(&state, "J;A0,0;C1,1;F2,2");
        assert_eq!(hex(&j.tiles), "2d4178179");
        assert_eq!((j.last_rotate_x, j.last_rotate_y, j.last_rotate_dir, j.used_solve), (0, 0, 0, false));
        let s = play(&state, "S;A0,0");
        assert!(s.used_solve);
        assert!(play(&state, "S").used_solve);
        assert!(!play(&state, "J").used_solve);
        // Without the letter in front the last one is the one animated.
        let m = play(&state, "A0,0;C1,1");
        assert_eq!((m.last_rotate_x, m.last_rotate_y, m.last_rotate_dir), (1, 1, -1));

        for bad in ["", "A", "A1", "A1,", "A3,0", "A0,3", "A-1,0", "X1,1", "A1,1;", "A1,1;X", "a1,1", "A1,1 "]
        {
            let refused = Net::execute_move(&state, bad.as_bytes()).is_none();
            // A stray semicolon at the end is let through.
            assert_eq!(refused, bad != "A1,1;", "{bad:?}");
        }
    }

    #[test]
    fn completion() {
        // One tile away from solved.
        let state = game("3x3", "1d41e8276");
        assert!(!state.completed);
        let wrong = play(&state, "A0,2");
        assert!(!wrong.completed);
        assert_eq!(Net::status(&wrong), 0);
        let done = play(&state, "C0,2");
        assert!(done.completed && !done.used_solve);
        assert_eq!(Net::status(&done), 1);
        // Once complete, always complete.
        assert!(play(&done, "A0,0").completed);

        let mut ui = Net::new_ui(Some(&state));
        assert!(Net::changed_state(&mut ui, Some(&state), &done));
        assert!(!Net::changed_state(&mut ui, Some(&done), &done));
        assert!(!Net::changed_state(&mut ui, None, &done));
        assert!(!Net::changed_state(&mut ui, Some(&state), &wrong));
        let solved = play(&state, "S;C0,2");
        assert!(solved.completed);
        assert!(!Net::changed_state(&mut ui, Some(&state), &solved));

        // It flashes for long enough to cross the grid, unless the
        // computer did it.
        assert_eq!(Net::flash_length(&state, &done, 1, &mut ui), FLASH_FRAME * 7.0);
        assert_eq!(Net::flash_length(&done, &done, 1, &mut ui), 0.0);
        assert_eq!(Net::flash_length(&state, &solved, 1, &mut ui), 0.0);
        assert_eq!(Net::flash_length(&state, &wrong, 1, &mut ui), 0.0);
        let wide = game("7x2", "00000000000000");
        assert_eq!(Net::flash_length(&wide, &play(&wide, "L0,0"), 1, &mut ui), FLASH_FRAME * 11.0);

        // Empty squares do not have to be connected to anything.
        let sparse = game("3x3", "000140000");
        assert!(play(&sparse, "L0,0").completed);
        let sparse = game("3x3", "000240000");
        assert!(!play(&sparse, "L0,0").completed);
        assert!(play(&sparse, "C0,1").completed);
    }

    #[test]
    fn animation_follows_the_move_made_or_undone() {
        let state = game("3x3", SOLVED);
        let mut ui = Net::new_ui(Some(&state));
        let turned = play(&state, "A0,0");
        let locked = play(&turned, "L0,0");
        assert_eq!(Net::anim_length(&state, &turned, 1, &mut ui), ROTATE_TIME);
        assert_eq!(Net::anim_length(&turned, &locked, 1, &mut ui), 0.0);
        // Undoing: from `turned` back to `state`, the move undone is the
        // one that made `turned`.
        assert_eq!(Net::anim_length(&turned, &state, -1, &mut ui), ROTATE_TIME);
        assert_eq!(Net::anim_length(&locked, &turned, -1, &mut ui), 0.0);
        assert_eq!(Net::anim_length(&state, &play(&state, "J;A0,0"), 1, &mut ui), 0.0);
    }

    #[test]
    fn solving() {
        let state = game("3x3", "2b81728ec");
        // From the start: turn each tile and lock it.
        let mv = Net::solve(&state, &state, None).unwrap();
        assert_eq!(
            mv,
            "S;C0,0;L0,0;C1,0;L1,0;C2,0;L2,0;L0,1;A1,1;L1,1;F2,1;L2,1;A0,2;L0,2;C1,2;L1,2;C2,2;L2,2"
        );
        let done = play(&state, &mv);
        assert!(done.completed && done.used_solve);
        assert_eq!(hex(&done.tiles), SOLVED);

        // From a position with some of it done, some locked rightly and
        // some wrongly: a tile locked the wrong way round is unlocked,
        // turned and locked again, and one locked rightly is left.
        let part = play(&state, "C0,0;L0,0;L1,0;L0,1");
        let mv = Net::solve(&state, &part, None).unwrap();
        assert_eq!(mv, "S;L1,0;C1,0;L1,0;C2,0;L2,0;A1,1;L1,1;F2,1;L2,1;A0,2;L0,2;C1,2;L1,2;C2,2;L2,2");
        assert_eq!(play(&part, &mv).tiles, done.tiles);
        // When all is as it should be there is nothing to do.
        assert_eq!(Net::solve(&state, &done, None).unwrap(), "S");

        // The stored solution is used as it is.
        assert_eq!(Net::solve(&state, &part, Some(SOLVED.as_bytes())).unwrap(), mv);
        let mv = Net::solve(&state, &state, Some(b"1D41E8176")).unwrap();
        assert_eq!(hex(&play(&state, &mv).tiles), SOLVED);

        // What the solver cannot decide is left as it is, unlocked.
        let ambiguous = game("2x2wa", "9999");
        assert_eq!(Net::solve(&ambiguous, &ambiguous, None).unwrap(), "S");
        let locked = play(&ambiguous, "L0,0");
        assert_eq!(Net::solve(&ambiguous, &locked, None).unwrap(), "S;L0,0");

        let impossible = game("2x2", "ffff");
        assert_eq!(Net::solve(&impossible, &impossible, None), Err(c"No solution exists for this puzzle"));
    }

    #[test]
    fn sizes_colours_and_keys() {
        let p = params("7x4");
        assert_eq!(Net::compute_size(&p, 32, None), (8 + 224 + 1, 8 + 128 + 1));
        assert_eq!(Net::compute_size(&p, 48, None), (8 + 336 + 1, 8 + 192 + 1));
        assert_eq!(Net::compute_size(&p, 49, None), (8 + 343 + 2, 8 + 196 + 2));
        assert_eq!([1, 2, 48, 49, 96, 97].map(line_thick), [1, 1, 1, 2, 2, 3]);

        let (keys, arrows) = Net::request_keys(&p);
        assert_eq!(arrows, ffi::ANDROID_ARROWS_ONLY);
        let summary: Vec<(u8, &str, bool)> =
            keys.iter().map(|k| (k.button as u8, k.label.as_deref().unwrap(), k.needs_arrows)).collect();
        assert_eq!(
            summary,
            [
                (b'J', "Jumble", false),
                (b'A', "Anticlockwise", true),
                (b'S', "Lock", true),
                (b'D', "Clockwise", true),
                (b'F', "Flip", true)
            ]
        );

        let state = game("3x3", SOLVED);
        let ds = drawstate(&state);
        let mut ui = Net::new_ui(Some(&state));
        assert_eq!(Net::cursor_location(&ui, &ds, &state, &params("3x3")), None);
        ui.cur_visible = true;
        ui.cur_x = 2;
        assert_eq!(Net::cursor_location(&ui, &ds, &state, &params("3x3")), Some((68, 36, 32, 32)));
    }

    #[test]
    fn configuration() {
        let p = params("7x4wb0.25a");
        match &Net::configure(&p)[..] {
            [ConfigItem::String { name: n0, value: v0, .. }, ConfigItem::String { name: n1, value: v1, .. }, ConfigItem::Boolean { name: n2, value: true, .. }, ConfigItem::String { name: n3, value: v3, .. }, ConfigItem::Boolean { name: n4, value: false, .. }] =>
            {
                assert_eq!((*n0, v0.as_str()), (c"Width", "7"));
                assert_eq!((*n1, v1.as_str()), (c"Height", "4"));
                assert_eq!(*n2, c"Walls wrap around");
                assert_eq!((*n3, v3.as_str()), (c"Barrier probability", "0.25"));
                assert_eq!(*n4, c"Ensure unique solution");
            }
            _ => panic!("unexpected configuration"),
        }
    }
}
