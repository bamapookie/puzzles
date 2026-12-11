//! Bridges: join the islands with bridges, as many at each as its
//! number says, so that all of them are connected (Nikoli's
//! Hashiwokakero).
//!
//! Ported from `bridges.c` in Simon Tatham's Portable Puzzle Collection.

use crate::dsf::Dsf;
use crate::ffi;
use crate::findloop::FindLoop;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, original_generators, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cell::RefCell;
use core::ffi::{c_ulong, CStr};
use core::fmt::Write;

const MAX_BRIDGES: i32 = 4;
const PREFERRED_TILE_SIZE: i32 = 24;
const FLASH_TIME: f32 = 0.5;

const COL_BACKGROUND: i32 = 0;
const COL_FOREGROUND: i32 = 1;
const COL_HIGHLIGHT: i32 = 2;
const COL_LOWLIGHT: i32 = 3;
const COL_SELECTED: i32 = 4;
const COL_MARK: i32 = 5;
const COL_HINT: i32 = 6;
const COL_GRID: i32 = 7;
const COL_WARNING: i32 = 8;
const COL_CURSOR: i32 = 9;
const NCOLOURS: usize = 10;

const PREF_SHOW_HINTS: usize = 0;

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Params {
    w: i32,
    h: i32,
    maxb: i32,
    /// The islands, as a percentage of the squares.
    islands: i32,
    /// The chance in a hundred of going as far as possible.
    expansion: i32,
    allowloops: bool,
    difficulty: i32,
}

// What a square of the grid holds.
const G_ISLAND: u16 = 0x0001;
const G_LINEV: u16 = 0x0002;
/// (Never with `G_LINEV`.)
const G_LINEH: u16 = 0x0004;
const G_LINE: u16 = G_LINEV | G_LINEH;
const G_MARKV: u16 = 0x0008;
const G_MARKH: u16 = 0x0010;
const G_MARK: u16 = G_MARKV | G_MARKH;
const G_NOLINEV: u16 = 0x0020;
const G_NOLINEH: u16 = 0x0040;
/// Set by the check for mistakes.
const G_WARN: u16 = 0x0080;
/// Used by the solver.
const G_SWEEP: u16 = 0x1000;

/// One of the squares beside an island, and how far off in that
/// direction the next island is (0 if there is none).
#[derive(Clone, Copy, Default)]
struct Point {
    x: i32,
    y: i32,
    dx: i32,
    dy: i32,
    off: i32,
}

#[derive(Clone, Copy)]
struct Island {
    x: i32,
    y: i32,
    count: i32,
    points: [Point; 4],
    npoints: usize,
}

impl Island {
    /// Where the island in a direction is (or this one, if none).
    fn orth(&self, j: usize) -> (i32, i32) {
        let p = &self.points[j];
        (self.x + p.off * p.dx, self.y + p.off * p.dy)
    }
}

/// What the solver keeps between its steps. The C shares one of these
/// among all the states of a game, and so does this; everything that
/// uses it sets it up first.
struct Solver {
    dsf: Dsf,
    /// The stretches between two islands where bridges, marks for
    /// none or limits have changed since the possibles were last
    /// worked out: whether it runs down, its column (or row), and the
    /// rows (or columns) of the two islands.
    dirty: Vec<(bool, i32, i32, i32)>,
    /// Whether each island is known to be impossible to finish (1 for
    /// no, 2 for yes, 0 for not known), how many are, and the islands
    /// to look at again.
    impossible: Vec<u8>,
    nimpossible: i32,
    stale: Vec<u32>,
}

#[derive(Clone)]
pub struct State {
    w: i32,
    h: i32,
    maxb: i32,
    completed: bool,
    solved: bool,
    allowloops: bool,
    grid: Vec<u16>,
    islands: Rc<Vec<Island>>,
    /// The island at each square, or -1.
    gridi: Rc<Vec<i32>>,
    /// How many bridges could still run through each square each way,
    params: Params,
    possv: Vec<i8>,
    possh: Vec<i8>,
    /// how many do,
    lines: Vec<i8>,
    /// and the most the solver has found may.
    maxv: Vec<i8>,
    maxh: Vec<i8>,
    solver: Rc<RefCell<Solver>>,
}

impl State {
    fn ingrid(&self, x: i32, y: i32) -> bool {
        x >= 0 && x < self.w && y >= 0 && y < self.h
    }

    fn at(&self, x: i32, y: i32) -> usize {
        (y * self.w + x) as usize
    }

    fn grid(&self, x: i32, y: i32) -> u16 {
        self.grid[self.at(x, y)]
    }

    fn island_at(&self, x: i32, y: i32) -> Option<usize> {
        let i = self.gridi[self.at(x, y)];
        (i >= 0).then_some(i as usize)
    }

    fn possibles(&self, dx: i32, x: i32, y: i32) -> i32 {
        (if dx != 0 { self.possh[self.at(x, y)] } else { self.possv[self.at(x, y)] }) as i32
    }

    fn maximum(&self, dx: i32, x: i32, y: i32) -> i32 {
        (if dx != 0 { self.maxh[self.at(x, y)] } else { self.maxv[self.at(x, y)] }) as i32
    }

    /// The bridges through a square, if it has the flag given.
    fn gridcount(&self, x: i32, y: i32, flag: u16) -> i32 {
        if self.grid(x, y) & flag != 0 {
            self.lines[self.at(x, y)] as i32
        } else {
            0
        }
    }
}

fn line_flag(dx: i32) -> u16 {
    if dx != 0 {
        G_LINEH
    } else {
        G_LINEV
    }
}

fn mark_flag(dx: i32) -> u16 {
    if dx != 0 {
        G_MARKH
    } else {
        G_MARKV
    }
}

// ----------------------------------------------------------------------
// Islands.

fn island_surrounds(w: i32, h: i32, x: i32, y: i32) -> ([Point; 4], usize) {
    let mut points = [Point::default(); 4];
    let mut n = 0;
    for (cond, dx, dy) in [(x > 0, -1, 0), (x < w - 1, 1, 0), (y > 0, 0, -1), (y < h - 1, 0, 1)] {
        if cond {
            points[n] = Point { x: x + dx, y: y + dy, dx, dy, off: 0 };
            n += 1;
        }
    }
    (points, n)
}

/// Finds the next island in each direction, once all are in place.
fn island_find_orthogonal(state: &mut State, i: usize) {
    let mut is = state.islands[i];
    for p in is.points[..is.npoints].iter_mut() {
        let (mut x, mut y) = (is.x + p.dx, is.y + p.dy);
        let mut off = 1;
        p.off = 0;
        while state.ingrid(x, y) {
            if state.grid(x, y) & G_ISLAND != 0 {
                p.off = off;
                break;
            }
            off += 1;
            x += p.dx;
            y += p.dy;
        }
    }
    Rc::make_mut(&mut state.islands)[i] = is;
}

fn island_hasbridge(state: &State, is: &Island, direction: usize) -> bool {
    let p = &is.points[direction];
    state.grid(p.x, p.y) & line_flag(p.dx) != 0
}

/// The island joined to this one by a bridge in a direction.
fn island_find_connection(state: &State, is: &Island, adjpt: usize) -> Option<usize> {
    if is.points[adjpt].off == 0 || !island_hasbridge(state, is, adjpt) {
        return None;
    }
    let (x, y) = is.orth(adjpt);
    Some(state.island_at(x, y).expect("an island"))
}

fn island_add(state: &mut State, x: i32, y: i32, count: i32) -> usize {
    let at = state.at(x, y);
    assert!(state.grid[at] & G_ISLAND == 0);
    state.grid[at] |= G_ISLAND;
    let (points, npoints) = island_surrounds(state.w, state.h, x, y);
    let islands = Rc::make_mut(&mut state.islands);
    islands.push(Island { x, y, count, points, npoints });
    let i = islands.len() - 1;
    Rc::make_mut(&mut state.gridi)[at] = i as i32;
    i
}

/// Sets the bridges between two islands in line (or, with `is_max`,
/// the most there may be). -1 for `n` flips the mark for no bridge.
fn island_join(state: &mut State, i1: &Island, i2: &Island, n: i32, is_max: bool) {
    assert!(n >= -1 && n <= state.maxb);
    let (horizontal, range): (bool, Vec<usize>) = if i1.x == i2.x {
        let (s, e) = if i1.y < i2.y { (i1.y + 1, i2.y - 1) } else { (i2.y + 1, i1.y - 1) };
        (false, (s..=e).map(|y| state.at(i1.x, y)).collect())
    } else if i1.y == i2.y {
        let (s, e) = if i1.x < i2.x { (i1.x + 1, i2.x - 1) } else { (i2.x + 1, i1.x - 1) };
        (true, (s..=e).map(|x| state.at(x, i1.y)).collect())
    } else {
        panic!("island_join: islands not orthogonal.");
    };
    let (line, noline) = if horizontal { (G_LINEH, G_NOLINEH) } else { (G_LINEV, G_NOLINEV) };
    for at in range {
        if is_max {
            if horizontal {
                state.maxh[at] = n as i8;
            } else {
                state.maxv[at] = n as i8;
            }
        } else if n < 0 {
            state.grid[at] ^= noline;
        } else if n == 0 {
            state.grid[at] &= !line;
        } else {
            state.grid[at] |= line;
            state.lines[at] = n as i8;
        }
    }
}

/// The bridges at an island.
fn island_countbridges(state: &State, is: &Island) -> i32 {
    is.points[..is.npoints].iter().map(|p| state.gridcount(p.x, p.y, line_flag(p.dx))).sum()
}

/// How many more bridges an island could have in a direction.
fn island_adjspace(state: &State, is: &Island, marks: bool, missing: i32, direction: usize) -> i32 {
    let p = &is.points[direction];
    if marks && state.grid(p.x, p.y) & mark_flag(p.dx) != 0 {
        return 0;
    }
    let poss = state.possibles(p.dx, p.x, p.y).min(missing);
    let curr = state.gridcount(p.x, p.y, line_flag(p.dx));
    poss.min(state.maximum(p.dx, p.x, p.y) - curr)
}

/// The room for bridges left round an island; the possibles must be
/// up to date.
fn island_countspaces(state: &State, is: &Island, marks: bool) -> i32 {
    let missing = is.count - island_countbridges(state, is);
    if missing < 0 {
        return 0;
    }
    (0..is.npoints).map(|i| island_adjspace(state, is, marks, missing, i)).sum()
}

/// How many bridges there are or could be in a direction.
fn island_isadj(state: &State, is: &Island, direction: usize) -> i32 {
    let p = &is.points[direction];
    if state.grid(p.x, p.y) & mark_flag(p.dx) != 0 {
        // Marked (the island at the other end is finished): only what
        // is there already.
        state.gridcount(p.x, p.y, line_flag(p.dx))
    } else {
        state.possibles(p.dx, p.x, p.y)
    }
}

/// The islands this one is or could be joined to.
fn island_countadj(state: &State, is: &Island) -> i32 {
    (0..is.npoints).filter(|&i| island_isadj(state, is, i) != 0).count() as i32
}

fn island_togglemark(state: &mut State, is: &Island) {
    // Mark the island,
    let at = state.at(is.x, is.y);
    state.grid[at] ^= G_MARK;

    // take the marks off every square that is not an island,
    for g in state.grid.iter_mut() {
        if *g & G_ISLAND == 0 {
            *g &= !G_MARK;
        }
    }

    // and put them back on the squares between a marked island and the
    // next.
    let islands = state.islands.clone();
    for is_loop in islands.iter() {
        if state.grid(is_loop.x, is_loop.y) & G_MARK == 0 {
            continue;
        }
        for p in &is_loop.points[..is_loop.npoints] {
            if p.off == 0 {
                continue;
            }
            assert!(p.off > 1);
            for o in 1..p.off {
                let at = state.at(is_loop.x + p.dx * o, is_loop.y + p.dy * o);
                state.grid[at] |= if p.dy != 0 { G_MARKV } else { G_MARKH };
            }
        }
    }
}

/// Marks an island that is not marked. With every mark where
/// `island_togglemark` leaves it, this comes to the same and does not
/// go over the whole board.
fn island_mark(state: &mut State, is: &Island) {
    let at = state.at(is.x, is.y);
    state.grid[at] |= G_MARK;
    for p in &is.points[..is.npoints] {
        for o in 1..p.off {
            let at = state.at(is.x + p.dx * o, is.y + p.dy * o);
            state.grid[at] |= if p.dy != 0 { G_MARKV } else { G_MARKH };
        }
    }
}

fn island_impossible(state: &State, is: &Island, strict: bool) -> bool {
    let curr = island_countbridges(state, is);
    let nspc = is.count - curr;

    if nspc < 0 {
        return true; // too many bridges
    } else if curr + island_countspaces(state, is, false) < is.count {
        return true; // no room for enough
    } else if strict && curr < is.count {
        return true; // not enough, and locked
    }

    // The room at the islands round about.
    let mut nsurrspc = 0;
    for (i, p) in is.points[..is.npoints].iter().enumerate() {
        if p.off == 0 {
            continue;
        }
        if state.possibles(p.dx, p.x, p.y) == 0 {
            continue;
        }
        let (ox, oy) = is.orth(i);
        let is_orth = &state.islands[state.island_at(ox, oy).expect("an island")];
        let ifree = is_orth.count - island_countbridges(state, is_orth);
        if ifree > 0 {
            // No more can go to that island than it still wants, nor
            // than the line to it has room for.
            let bmax = state.maximum(p.dx, p.x, p.y);
            let bcurr = state.gridcount(p.x, p.y, line_flag(p.dx));
            assert!(bcurr <= bmax);
            nsurrspc += ifree.min(bmax - bcurr);
        }
    }
    nsurrspc < nspc
}

// ----------------------------------------------------------------------
// Parameters.

const PRESETS: [Params; 9] = {
    const fn preset(size: i32, difficulty: i32) -> Params {
        Params { w: size, h: size, maxb: 2, islands: 30, expansion: 10, allowloops: true, difficulty }
    }
    [
        preset(7, 0),
        preset(7, 1),
        preset(7, 2),
        preset(10, 0),
        preset(10, 1),
        preset(10, 2),
        preset(15, 0),
        preset(15, 1),
        preset(15, 2),
    ]
};

// ----------------------------------------------------------------------
// Descriptions and differences.

fn encode_game(state: &State) -> String {
    let mut ret = String::new();
    let mut run = 0u8;
    for &i in state.gridi.iter() {
        if i >= 0 {
            if run != 0 {
                ret.push((b'a' - 1 + run) as char);
                run = 0;
            }
            let count = state.islands[i as usize].count;
            ret.push((if count < 10 { b'0' + count as u8 } else { b'A' + (count - 10) as u8 }) as char);
        } else {
            if run == 26 {
                ret.push((b'a' - 1 + run) as char);
                run = 0;
            }
            run += 1;
        }
    }
    if run != 0 {
        ret.push((b'a' - 1 + run) as char);
    }
    ret
}

/// The move that turns one state into another, as Solve gives it.
fn game_state_diff(src: &State, dest: &State) -> String {
    let mut mv = String::from("S");
    assert!(src.islands.len() == dest.islands.len());
    for (is_s, is_d) in src.islands.iter().zip(dest.islands.iter()) {
        for (d, p) in is_s.points[..is_s.npoints].iter().enumerate() {
            if p.dx == -1 || p.dy == -1 {
                continue;
            }
            let (gline, nline) = if p.dx != 0 { (G_LINEH, G_NOLINEH) } else { (G_LINEV, G_NOLINEV) };
            let (ox, oy) = is_d.orth(d);
            let orth = || &dest.islands[dest.island_at(ox, oy).expect("an island")];
            if src.gridcount(p.x, p.y, gline) != dest.gridcount(p.x, p.y, gline) {
                let o = orth();
                let _ =
                    write!(mv, ";L{},{},{},{},{}", is_s.x, is_s.y, o.x, o.y, dest.gridcount(p.x, p.y, gline));
            }
            if src.grid(p.x, p.y) & nline != dest.grid(p.x, p.y) & nline {
                let o = orth();
                let _ = write!(mv, ";N{},{},{},{}", is_s.x, is_s.y, o.x, o.y);
            }
        }
        if src.grid(is_s.x, is_s.y) & G_MARK != dest.grid(is_d.x, is_d.y) & G_MARK {
            let _ = write!(mv, ";M{},{}", is_s.x, is_s.y);
        }
    }
    mv
}

// ----------------------------------------------------------------------
// The state of the whole map.

/// Works out how many bridges could run through each square, each way:
/// between two islands with nothing in the way, as many as the smaller
/// of them could take and the solver's limits allow.
fn map_update_possibles(state: &mut State) {
    for x in 0..state.w {
        update_possibles_col(state, x);
    }
    for y in 0..state.h {
        update_possibles_row(state, y);
    }
}

/// The same for one column,
fn update_possibles_col(state: &mut State, x: i32) {
    let (w, h) = (state.w, state.h);
    let State { islands, gridi, possv, maxv, grid, .. } = state;
    let count_at = |idx: usize| (gridi[idx] >= 0).then(|| islands[gridi[idx] as usize].count);

    let mut idx = x as usize;
    let (mut s, mut e) = (-1, -1);
    let mut bl = false;
    let mut maxb = state.params.maxb;
    // Nothing is possible before the first island,
    let mut y = 0;
    while y < h {
        if let Some(count) = count_at(idx) {
            maxb = count;
            break;
        }
        possv[idx] = 0;
        idx += w as usize;
        y += 1;
    }
    while y < h {
        maxb = maxb.min(maxv[idx] as i32);
        if let Some(count) = count_at(idx) {
            let np = maxb.min(count);
            if s != -1 {
                for i in s..=e {
                    possv[(i * w + x) as usize] = if bl { 0 } else { np as i8 };
                }
            }
            s = y + 1;
            bl = false;
            maxb = count;
        } else {
            e = y;
            if grid[idx] & (G_LINEH | G_NOLINEV) != 0 {
                bl = true;
            }
        }
        idx += w as usize;
        y += 1;
    }
    // nor after the last.
    if s != -1 {
        for i in s..=e {
            possv[(i * w + x) as usize] = 0;
        }
    }
}

/// The same for the squares between two islands next to each other in
/// a column (or a row), which is all that a change between them can
/// alter there.
fn update_possibles_between(state: &mut State, vertical: bool, fixed: i32, a: i32, b: i32) {
    let w = state.w;
    let at = |t: i32| if vertical { (t * w + fixed) as usize } else { (fixed * w + t) as usize };
    let State { islands, gridi, possv, possh, maxv, maxh, grid, .. } = state;
    let (poss, max, block) =
        if vertical { (possv, maxv, G_LINEH | G_NOLINEV) } else { (possh, maxh, G_LINEV | G_NOLINEH) };
    let mut maxb = islands[gridi[at(a)] as usize].count;
    let mut bl = false;
    for t in a + 1..b {
        maxb = maxb.min(max[at(t)] as i32);
        bl |= grid[at(t)] & block != 0;
    }
    let np = maxb.min(max[at(b)] as i32).min(islands[gridi[at(b)] as usize].count);
    for t in a + 1..b {
        poss[at(t)] = if bl { 0 } else { np as i8 };
    }
}

/// and for one row.
fn update_possibles_row(state: &mut State, y: i32) {
    let w = state.w;
    let State { islands, gridi, possh, maxh, grid, .. } = state;
    let count_at = |idx: usize| (gridi[idx] >= 0).then(|| islands[gridi[idx] as usize].count);

    let mut idx = (y * w) as usize;
    let (mut s, mut e) = (-1, -1);
    let mut bl = false;
    let mut maxb = state.params.maxb;
    let mut x = 0;
    while x < w {
        if let Some(count) = count_at(idx) {
            maxb = count;
            break;
        }
        possh[idx] = 0;
        idx += 1;
        x += 1;
    }
    while x < w {
        maxb = maxb.min(maxh[idx] as i32);
        if let Some(count) = count_at(idx) {
            let np = maxb.min(count);
            if s != -1 {
                for i in s..=e {
                    possh[(y * w + i) as usize] = if bl { 0 } else { np as i8 };
                }
            }
            s = x + 1;
            bl = false;
            maxb = count;
        } else {
            e = x;
            if grid[idx] & (G_LINEV | G_NOLINEH) != 0 {
                bl = true;
            }
        }
        idx += 1;
        x += 1;
    }
    if s != -1 {
        for i in s..=e {
            possh[(y * w + i) as usize] = 0;
        }
    }
}

/// Sets the number of each island from the bridges at it.
fn map_count(state: &mut State) {
    for i in 0..state.islands.len() {
        let is = state.islands[i];
        let mut count = 0;
        for p in &is.points[..is.npoints] {
            let flag = if p.x == is.x { G_LINEV } else { G_LINEH };
            if state.grid(p.x, p.y) & flag != 0 {
                count += state.lines[state.at(p.x, p.y)] as i32;
            }
        }
        Rc::make_mut(&mut state.islands)[i].count = count;
    }
}

fn map_find_orthogonal(state: &mut State) {
    for i in 0..state.islands.len() {
        island_find_orthogonal(state, i);
    }
}

/// The squares joined to a square by the bridges.
fn bridges_neighbours(state: &State, vertex: usize, out: &mut Vec<i32>) {
    let w = state.w;
    let (x, y) = (vertex as i32 % w, vertex as i32 / w);
    let gline = state.grid(x, y) & G_LINE;
    if let Some(i) = state.island_at(x, y) {
        let is = &state.islands[i];
        for p in &is.points[..is.npoints] {
            if state.grid(p.x, p.y) & line_flag(p.dx) != 0 {
                out.push(p.y * w + p.x);
            }
        }
    } else if gline != 0 {
        let (x1, y1, x2, y2) = if gline & G_LINEV != 0 { (x, y - 1, x, y + 1) } else { (x - 1, y, x + 1, y) };
        // (A square with a bridge is between two islands, so neither
        // is off the grid.)
        assert!(state.ingrid(x1, y1) && state.ingrid(x2, y2));
        if state.grid(x1, y1) & (gline | G_ISLAND) != 0 {
            out.push(y1 * w + x1);
        }
        if state.grid(x2, y2) & (gline | G_ISLAND) != 0 {
            out.push(y2 * w + x2);
        }
    }
}

fn map_hasloops(state: &mut State, mark: bool) -> bool {
    let n = (state.w * state.h) as usize;
    let mut fls = FindLoop::new(n);
    let ret = fls.run(n, |u, out| bridges_neighbours(state, u, out));

    if mark {
        let mut out = Vec::new();
        for u in 0..n {
            out.clear();
            bridges_neighbours(state, u, &mut out);
            if out.iter().any(|&v| fls.is_loop_edge(u, v as usize)) {
                state.grid[u] |= G_WARN;
            }
        }
    }
    ret
}

/// Puts the squares of each connected group of islands, with the
/// bridges between them, in one class.
fn map_group(state: &mut State) {
    let solver = state.solver.clone();
    let dsf = &mut solver.borrow_mut().dsf;
    dsf.reinit();

    for x in 0..state.w {
        for y in 0..state.h {
            let d1 = state.at(x, y);
            state.grid[d1] &= !(G_SWEEP | G_WARN); // for `map_group_full`
            let Some(i) = state.island_at(x, y) else { continue };
            let is = state.islands[i];
            for (j, p) in is.points[..is.npoints].iter().enumerate() {
                // Right and down only.
                if p.dx == -1 || p.dy == -1 {
                    continue;
                }
                let Some(join) = island_find_connection(state, &is, j) else { continue };
                let join = state.islands[join];
                // Every square from the one island to the other.
                for x2 in x..=join.x {
                    for y2 in y..=join.y {
                        let d2 = state.at(x2, y2);
                        if d1 != d2 {
                            dsf.merge(d1, d2);
                        }
                    }
                }
            }
        }
    }
}

/// Looks at the group of a square: whether every island of it has all
/// its bridges, and how many islands it has.
fn map_group_check(state: &mut State, canon: usize, warn: bool) -> (bool, usize) {
    let solver = state.solver.clone();
    let dsf = &mut solver.borrow_mut().dsf;
    let mut nislands = 0;
    let mut allfull = true;
    let islands = state.islands.clone();

    for is in islands.iter() {
        let at = state.at(is.x, is.y);
        if dsf.canonify(at) != canon {
            continue;
        }
        state.grid[at] |= G_SWEEP;
        nislands += 1;
        if island_countbridges(state, is) != is.count {
            allfull = false;
        }
    }
    if warn && allfull && nislands != islands.len() {
        // Finished, and not the whole map: a mistake.
        for at in 0..state.grid.len() {
            if dsf.canonify(at) == canon {
                state.grid[at] |= G_WARN;
            }
        }
    }
    (allfull, nislands)
}

/// Whether any group is finished, and how many groups there are.
/// (`map_group` must have cleared `G_SWEEP`.)
fn map_group_full(state: &mut State) -> (bool, i32) {
    let mut ngroups = 0;
    let mut anyfull = false;
    let islands = state.islands.clone();

    for is in islands.iter() {
        let at = state.at(is.x, is.y);
        if state.grid[at] & G_SWEEP != 0 {
            continue;
        }
        ngroups += 1;
        let canon = state.solver.borrow_mut().dsf.canonify(at);
        if map_group_check(state, canon, true).0 {
            anyfull = true;
        }
    }
    (anyfull, ngroups)
}

/// Whether the puzzle is solved; marks mistakes on the way.
fn map_check(state: &mut State) -> bool {
    if !state.allowloops && map_hasloops(state, true) {
        return false;
    }

    map_group(state); // clears G_WARN and G_SWEEP
    let (anyfull, ngroups) = map_group_full(state);
    anyfull && ngroups == 1
}

fn map_clear(state: &mut State) {
    for g in state.grid.iter_mut() {
        *g &= G_ISLAND;
    }
}

// ----------------------------------------------------------------------
// The solver.
//
// This does what the C's solver does, step for step, but spares itself
// four things the C does over and over, each of which costs as much
// as the whole board:
//
//  - After every bridge it tries or places, the C works out afresh how
//    many bridges could run through every square. Here that is done
//    only between the two islands the bridge joins, and between the
//    pairs of islands whose line it crosses, which is all it can
//    alter.
//  - To try a bridge the C copies its record of which islands are
//    joined, adds to it, and copies it back. Here the question that
//    is asked of it (is the group this island is in finished?) is
//    asked of the groups that the bridge would make one, and the
//    record is left alone.
//  - After each bridge it tries, the C asks of every island whether it
//    can still be finished. Here the answer for each island is kept,
//    and asked again only of the islands that the change could bear
//    on: the two it joins, their neighbours, and the islands at the
//    ends of the lines it crosses.
//  - To mark an island as finished the C clears and redoes the marks
//    of the whole board. Here the marks of that island are added.
//
// With these a large board is solved many times sooner, which is what
// lets large boards be made at all.

/// Gets ready to solve: the lists of islands, and nothing known.
fn solver_prepare(state: &State) {
    let s = &mut *state.solver.borrow_mut();
    s.dirty.clear();
    s.impossible = vec![0; state.islands.len()];
    s.nimpossible = 0;
    s.stale = (0..state.islands.len() as u32).collect();
}

/// Brings the possibles up to date with what the solver has done.
fn solver_update_possibles(state: &mut State) {
    let solver = state.solver.clone();
    let s = &mut *solver.borrow_mut();
    for (vertical, fixed, a, b) in s.dirty.drain(..) {
        update_possibles_between(state, vertical, fixed, a, b);
    }
}

fn solve_join(state: &mut State, i: usize, direction: usize, n: i32, is_max: bool) {
    solve_join_as(state, i, direction, n, is_max, false);
}

/// Sets the bridges from an island in a direction. Unless it is only
/// a trial, the two islands are recorded as joined.
fn solve_join_as(state: &mut State, i: usize, direction: usize, n: i32, is_max: bool, trial: bool) {
    let is = state.islands[i];
    let (ox, oy) = is.orth(direction);
    let is_orth = state.islands[state.island_at(ox, oy).expect("an island")];
    island_join(state, &is, &is_orth, n, is_max);

    let s = &mut *state.solver.borrow_mut();
    // What this could bear on: the possibles along the line and of the
    // lines across it, and whether the islands at the ends of any of
    // those, or next to either end of this one, can be finished.
    let Solver { dirty, impossible, nimpossible, stale, .. } = s;
    let mut forget = |k: usize| {
        let known = &mut impossible[k];
        if *known != 0 {
            *nimpossible -= (*known == 2) as i32;
            *known = 0;
            stale.push(k as u32);
        }
    };
    let vertical = is.x == is_orth.x;
    let (fixed, a, b, limit) = if vertical {
        (is.x, is.y.min(is_orth.y), is.y.max(is_orth.y), state.w)
    } else {
        (is.y, is.x.min(is_orth.x), is.x.max(is_orth.x), state.h)
    };
    dirty.push((vertical, fixed, a, b));
    for end in [&is, &is_orth] {
        forget(state.island_at(end.x, end.y).expect("an island"));
        for d in 0..end.npoints {
            if end.points[d].off != 0 {
                let (ox, oy) = end.orth(d);
                forget(state.island_at(ox, oy).expect("an island"));
            }
        }
    }
    for c in a + 1..b {
        let cell = |t: i32| if vertical { state.island_at(t, c) } else { state.island_at(c, t) };
        let lo = (0..fixed).rev().find(|&t| cell(t).is_some());
        let hi = (fixed + 1..limit).find(|&t| cell(t).is_some());
        if let (Some(lo), Some(hi)) = (lo, hi) {
            dirty.push((!vertical, c, lo, hi));
            forget(cell(lo).expect("an island"));
            forget(cell(hi).expect("an island"));
        }
    }

    if n > 0 && !is_max && !trial {
        let (d1, d2) = (state.at(is.x, is.y), state.at(is_orth.x, is_orth.y));
        if !s.dsf.equivalent(d1, d2) {
            s.dsf.merge(d1, d2);
        }
    }
}

/// A bridge in every direction that could have one and has none.
fn solve_fillone(state: &mut State, i: usize) -> i32 {
    let is = state.islands[i];
    let mut nadded = 0;
    for d in 0..is.npoints {
        if island_isadj(state, &is, d) != 0 && !island_hasbridge(state, &is, d) {
            solve_join(state, i, d, 1, false);
            nadded += 1;
        }
    }
    nadded
}

/// Every bridge the island has room for.
fn solve_fill(state: &mut State, i: usize) -> i32 {
    let is = state.islands[i];
    let missing = is.count - island_countbridges(state, &is);
    if missing < 0 {
        return 0;
    }
    let mut nadded = 0;
    for d in 0..is.npoints {
        let nnew = island_adjspace(state, &is, true, missing, d);
        if nnew != 0 {
            let p = &is.points[d];
            let ncurr = state.gridcount(p.x, p.y, line_flag(p.dx));
            solve_join(state, i, d, nnew + ncurr, false);
            nadded += nnew;
        }
    }
    nadded
}

/// What can be told from one island as a whole. False for a
/// contradiction.
fn solve_island_stage1(state: &mut State, i: usize, didsth_r: &mut bool) -> bool {
    let is = state.islands[i];
    let have = island_countbridges(state, &is);
    let nspaces = island_countspaces(state, &is, true);
    let nadj = island_countadj(state, &is);
    let mut didsth = false;

    if have > is.count {
        // Bridges are only added where they must go: no solution.
        return false;
    } else if have == is.count {
        // Full: see that it is marked.
        if state.grid(is.x, is.y) & G_MARK == 0 {
            island_mark(state, &is);
            didsth = true;
        }
    } else if state.grid(is.x, is.y) & G_MARK != 0 {
        // Marked and not full: no solution from here.
        return false;
    } else if is.count == have + nspaces {
        if solve_fill(state, i) > 0 {
            didsth = true;
        }
    } else if is.count > (nadj - 1) * state.maxb {
        // At least one bridge each way.
        if solve_fillone(state, i) > 0 {
            didsth = true;
        }
    }
    if didsth {
        solver_update_possibles(state);
        *didsth_r = true;
    }
    true
}

/// Whether a new bridge in a direction would close a loop that is not
/// allowed.
fn solve_island_checkloop(state: &State, is: &Island, direction: usize) -> bool {
    if state.allowloops || island_hasbridge(state, is, direction) || island_isadj(state, is, direction) == 0 {
        return false;
    }
    let (ox, oy) = is.orth(direction);
    let Some(orth) = state.island_at(ox, oy) else { return false };
    let is_orth = &state.islands[orth];
    let (d1, d2) = (state.at(is.x, is.y), state.at(is_orth.x, is_orth.y));
    state.solver.borrow_mut().dsf.equivalent(d1, d2)
}

/// What can be told from the single connections of an island.
fn solve_island_stage2(state: &mut State, i: usize, didsth_r: &mut bool) -> bool {
    let is = state.islands[i];
    let mut navail = 0;
    let (mut added, mut removed) = (false, false);

    for d in 0..is.npoints {
        if solve_island_checkloop(state, &is, d) {
            solve_join(state, i, d, -1, false);
            solver_update_possibles(state);
            removed = true;
        } else {
            navail += island_isadj(state, &is, d);
        }
    }

    for d in 0..is.npoints {
        if !island_hasbridge(state, &is, d) {
            let nadj = island_isadj(state, &is, d);
            if nadj > 0 && navail - nadj < is.count {
                // The island cannot be finished without a bridge here.
                solve_join(state, i, d, 1, false);
                added = true;
            }
        }
    }
    if added {
        solver_update_possibles(state);
    }
    if added || removed {
        *didsth_r = true;
    }
    true
}

/// Whether an island (and, given a direction, the one that way) is
/// full and its group is full without being the whole map. The group
/// is that of the island, with those of the islands in `with` that
/// the bridges being tried join it to.
fn solve_island_subgroup(state: &mut State, i: usize, direction: Option<usize>, with: &[(i32, i32)]) -> bool {
    let is = state.islands[i];
    if island_countbridges(state, &is) < is.count {
        return false;
    }

    if let Some(direction) = direction {
        let (ox, oy) = is.orth(direction);
        let is_join = state.islands[state.island_at(ox, oy).expect("an island")];
        if island_countbridges(state, &is_join) < is_join.count {
            return false;
        }
    }

    let solver = state.solver.clone();
    let dsf = &mut solver.borrow_mut().dsf;
    let mut canons = [usize::MAX; 5];
    canons[0] = dsf.canonify(state.at(is.x, is.y));
    for (k, &(x, y)) in with.iter().enumerate() {
        canons[k + 1] = dsf.canonify(state.at(x, y));
    }
    let mut nislands = 0;
    for other in state.islands.iter() {
        if !canons.contains(&dsf.canonify(state.at(other.x, other.y))) {
            continue;
        }
        nislands += 1;
        if island_countbridges(state, other) != other.count {
            return false;
        }
    }
    nislands < state.islands.len()
}

/// Whether any island cannot be finished.
fn solve_island_impossible(state: &State) -> bool {
    let s = &mut *state.solver.borrow_mut();
    while let Some(k) = s.stale.pop() {
        if s.impossible[k as usize] == 0 {
            let yes = island_impossible(state, &state.islands[k as usize], false);
            s.impossible[k as usize] = 1 + yes as u8;
            s.nimpossible += yes as i32;
        }
    }
    s.nimpossible > 0
}

/// What can only be told from groups of islands.
fn solve_island_stage3(state: &mut State, i: usize, didsth_r: &mut bool) -> bool {
    let is = state.islands[i];
    let mut didsth = false;

    let missing = is.count - island_countbridges(state, &is);
    if missing <= 0 {
        return true;
    }

    for d in 0..is.npoints {
        let p = is.points[d];
        let spc = island_adjspace(state, &is, true, missing, d);
        if spc == 0 {
            continue;
        }
        let curr = state.gridcount(p.x, p.y, line_flag(p.dx));

        // There could be from curr+1 to curr+spc bridges here: try
        // each, and see whether it leaves a finished group that is not
        // the whole map, or an island that cannot be finished.
        let mut maxb = -1;
        let there = is.orth(d);
        for n in curr + 1..=curr + spc {
            solve_join_as(state, i, d, n, false, true);
            solver_update_possibles(state);

            if solve_island_subgroup(state, i, Some(d), &[there]) || solve_island_impossible(state) {
                maxb = n - 1;
                break;
            }
        }
        solve_join_as(state, i, d, curr, false, true); // as it was

        if maxb != -1 {
            if maxb == 0 {
                solve_join(state, i, d, -1, false); // none at all
            } else {
                solve_join(state, i, d, maxb, true);
            }
            didsth = true;
        }
        solver_update_possibles(state);
    }

    for d in 0..is.npoints {
        // Now see whether a direction with no bridge must have one, to
        // keep the island from making a finished group with all the
        // others it could be joined to at once.
        let spc = island_adjspace(state, &is, true, missing, d);
        if spc == 0 {
            continue;
        }

        let mut before = [0; 4];
        for j in 0..is.npoints {
            let p = &is.points[j];
            before[j] = state.gridcount(p.x, p.y, line_flag(p.dx));
        }
        if before[d] != 0 {
            continue;
        }

        let mut joined = [(0, 0); 4];
        let mut njoined = 0;
        for j in 0..is.npoints {
            let spc = island_adjspace(state, &is, true, missing, j);
            if spc == 0 || j == d {
                continue;
            }
            solve_join_as(state, i, j, before[j] + spc, false, true);
            joined[njoined] = is.orth(j);
            njoined += 1;
        }
        solver_update_possibles(state);

        let got = solve_island_subgroup(state, i, None, &joined[..njoined]);

        for j in 0..is.npoints {
            solve_join_as(state, i, j, before[j], false, true);
        }

        if got {
            solve_join(state, i, d, 1, false);
            didsth = true;
        }

        solver_update_possibles(state);
    }

    if didsth {
        *didsth_r = true;
    }
    true
}

/// Solves as far as a level of difficulty goes: 1 if that finishes the
/// puzzle, 0 if not.
fn solve_sub(state: &mut State, difficulty: i32) -> i32 {
    let n = state.islands.len();
    loop {
        let mut didsth = false;

        for i in 0..n {
            if !solve_island_stage1(state, i, &mut didsth) {
                return 0;
            }
        }
        if didsth {
            continue;
        } else if difficulty < 1 {
            break;
        }

        for i in 0..n {
            let is = &state.islands[i];
            if state.grid(is.x, is.y) & G_MARK != 0 {
                continue; // full
            }
            if !solve_island_stage2(state, i, &mut didsth) {
                return 0;
            }
        }
        if didsth {
            continue;
        } else if difficulty < 2 {
            break;
        }

        for i in 0..n {
            if !solve_island_stage3(state, i, &mut didsth) {
                return 0;
            }
        }
        if didsth {
            continue;
        }
        break;
    }
    map_check(state) as i32
}

fn solve_for_hint(state: &mut State) {
    solver_prepare(state);
    map_group(state);
    solve_sub(state, 10);
}

fn solve_from_scratch(state: &mut State, difficulty: i32) -> i32 {
    solver_prepare(state);
    map_clear(state);
    map_group(state);
    map_update_possibles(state);
    solve_sub(state, difficulty)
}

// ----------------------------------------------------------------------
// New games.

fn new_state(params: &Params) -> State {
    let wh = (params.w * params.h) as usize;
    State {
        w: params.w,
        h: params.h,
        allowloops: params.allowloops,
        maxb: params.maxb,
        params: *params,
        grid: vec![0; wh],
        possv: vec![0; wh],
        possh: vec![0; wh],
        lines: vec![0; wh],
        maxv: vec![params.maxb as i8; wh],
        maxh: vec![params.maxb as i8; wh],
        islands: Rc::new(Vec::new()),
        gridi: Rc::new(vec![-1; wh]),
        solved: false,
        completed: false,
        solver: Rc::new(RefCell::new(Solver {
            dsf: Dsf::new(wh),
            dirty: Vec::new(),
            impossible: Vec::new(),
            nimpossible: 0,
            stale: Vec::new(),
        })),
    }
}

const MAX_NEWISLAND_TRIES: i32 = 50;
const MIN_SENSIBLE_ISLANDS: i32 = 3;

/// Lays out islands and the bridges of a solution: one island, then
/// more, each joined to one that is there, until there are as many as
/// were asked for or `patience` tries in a row have found no room. None
/// if that leaves one island, or a side of the grid with none.
fn build(params: &Params, rs: &mut RandomState, patience: &dyn Fn(usize) -> i32) -> Option<(State, i32)> {
    let wh = params.w * params.h;
    let ni_req = (params.islands * wh / 100).max(MIN_SENSIBLE_ISLANDS);
    // (The C compares the random number with the expansion as an
    // unsigned number.)
    let expansion = params.expansion as core::ffi::c_long as c_ulong;

    {
        let mut tobuild = new_state(params);

        // The first island, anywhere.
        let x = rs.upto(params.w as c_ulong) as i32;
        let y = rs.upto(params.h as c_ulong) as i32;
        island_add(&mut tobuild, x, y, 0);
        let mut ni_curr = 1;
        let mut ni_bad = 0;

        while ni_curr < ni_req {
            // A random island to go on from, and a random direction.
            let i = rs.upto(tobuild.islands.len() as c_ulong) as usize;
            let is = tobuild.islands[i];
            let j = rs.upto(is.npoints as c_ulong) as usize;
            let (dx, dy) = (is.points[j].x - is.x, is.points[j].y - is.y);

            let ok = 'attempt: {
                // Where a new island could go.
                let (mut joinx, mut joiny) = (-1, -1);
                let (minx, miny) = (is.x + 2 * dx, is.y + 2 * dy); // no nearer than two away
                let (mut x, mut y) = (is.x + dx, is.y + dy);
                if tobuild.grid(x, y) & G_LINE != 0 {
                    // A bridge beside the island already.
                    break 'attempt false;
                }
                let (maxx, maxy);
                loop {
                    if !tobuild.ingrid(x, y) {
                        // The edge.
                        (maxx, maxy) = (x - dx, y - dy);
                        break;
                    }
                    if tobuild.grid(x, y) & G_ISLAND != 0 {
                        // An island: join to it, or stop two short.
                        (joinx, joiny) = (x, y);
                        (maxx, maxy) = (x - 2 * dx, y - 2 * dy);
                        break;
                    } else if tobuild.grid(x, y) & G_LINE != 0 {
                        // A bridge: stop one short.
                        (maxx, maxy) = (x - dx, y - dy);
                        break;
                    }
                    x += dx;
                    y += dy;
                }

                let mut is2 = None;
                if params.allowloops && joinx != -1 && joiny != -1 && rs.upto(100) < expansion {
                    is2 = tobuild.island_at(joinx, joiny);
                }
                let is2 = match is2 {
                    Some(is2) => is2,
                    None => {
                        let (diffx, diffy) = ((maxx - minx) * dx, (maxy - miny) * dy);
                        if diffx < 0 || diffy < 0 {
                            break 'attempt false;
                        }
                        let (newx, newy);
                        if rs.upto(100) < expansion {
                            (newx, newy) = (maxx, maxy);
                        } else {
                            newx = minx + rs.upto((diffx + 1) as c_ulong) as i32 * dx;
                            newy = miny + rs.upto((diffy + 1) as c_ulong) as i32 * dy;
                        }
                        // Not beside an island on either side.
                        let island =
                            |x: i32, y: i32| tobuild.ingrid(x, y) && tobuild.grid(x, y) & G_ISLAND != 0;
                        if island(newx + dy, newy + dx) || island(newx - dy, newy - dx) {
                            break 'attempt false;
                        }
                        ni_curr += 1;
                        ni_bad = 0;
                        island_add(&mut tobuild, newx, newy, 0)
                    }
                };
                let is2 = tobuild.islands[is2];
                let n = rs.upto(tobuild.maxb as c_ulong) as i32 + 1;
                island_join(&mut tobuild, &is, &is2, n, false);
                true
            };

            if !ok {
                ni_bad += 1;
                if ni_bad > patience(tobuild.islands.len()) {
                    break;
                }
            }
        }

        if ni_curr == 1 {
            return None;
        }

        // An island on every side of the grid.
        let (w, h) = (params.w, params.h);
        let any = |mut squares: core::ops::Range<i32>, at: &dyn Fn(i32) -> (i32, i32)| {
            squares.any(|k| {
                let (x, y) = at(k);
                tobuild.island_at(x, y).is_some()
            })
        };
        if !(any(0..w, &|x| (x, 0))
            && any(0..w, &|x| (x, h - 1))
            && any(0..h, &|y| (0, y))
            && any(0..h, &|y| (w - 1, y)))
        {
            return None;
        }
        Some((tobuild, ni_curr))
    }
}

/// Makes a puzzle: the state solved, with the islands numbered.
/// Whether a puzzle can need the level asked for and not the one below.
///
/// With one bridge at most between two islands, and loops allowed,
/// what the solver has at Medium comes to exactly what it has at Easy:
/// an island needs a bridge in a direction if it cannot be finished
/// without, and with single bridges that is when it needs as many as
/// it has directions, which Easy sees. The C, asked for Medium there,
/// throws away every layout as too easy and never comes back (but on
/// a 3x3, where there are too few islands for it to mind). Here such
/// a puzzle is made as hard as it can be, which is Easy, unless the
/// original generators are asked for.
fn level_below_differs(params: &Params) -> bool {
    !(params.maxb == 1 && params.allowloops && params.difficulty == 1)
}

fn generate(params: &Params, rs: &mut RandomState) -> State {
    let graded = level_below_differs(params) || original_generators();
    loop {
        let Some((mut tobuild, ni_curr)) = build(params, rs, &|_| MAX_NEWISLAND_TRIES) else { continue };

        map_count(&mut tobuild);
        map_find_orthogonal(&mut tobuild);

        if params.difficulty > 0
            && graded
            && ni_curr > MIN_SENSIBLE_ISLANDS
            && solve_from_scratch(&mut tobuild, params.difficulty - 1) > 0
        {
            // Too easy.
            continue;
        }

        if solve_from_scratch(&mut tobuild, params.difficulty) == 0 {
            // Too hard.
            continue;
        }

        // Solved: Solve's answer is made from this.
        return tobuild;
    }
}

/// The largest board, in squares, that is made the C's way.
///
/// The C lays islands out at random and throws the layout away unless
/// the solver can finish it, and the larger the board the less often
/// a well-filled one can be finished: the layouts that get through are
/// the ones that happen to have few islands. Islands take a quarter of
/// a 7x7, a tenth of a 30x30 and a twentieth of a 45x45; a 60x60 takes
/// the C ten seconds and more, and comes out with as few as fourteen
/// islands in its 3600 squares. With more than two bridges allowed
/// between islands it goes the same way sooner: a 40x40 takes several
/// seconds even with the solver here, which is far quicker than the
/// C's.
fn original_area(params: &Params) -> i32 {
    if params.maxb > 2 {
        900
    } else {
        1600
    }
}

/// How many more failures to place an island are put up with, for each
/// island there is, when a large board is laid out.
const PATIENCE_PER_ISLAND: i32 = 4;

/// The islands the solver left unfinished, and whether it finished the
/// puzzle, with the state it came to.
fn unfinished(solution: &State, difficulty: i32) -> (bool, Vec<usize>, State) {
    let mut st = solution.clone();
    let solved = solve_from_scratch(&mut st, difficulty) > 0;
    let left = (0..st.islands.len())
        .filter(|&i| island_countbridges(&st, &st.islands[i]) != st.islands[i].count)
        .collect();
    (solved, left, st)
}

/// Makes a large puzzle.
///
/// A layout the solver cannot finish is mended, not thrown away. The
/// solver says which islands it could not finish; near one of them a
/// bridge of the solution is made single or double (or, where loops
/// are allowed, a bridge is put where there was none), the numbers are
/// counted again, and the change is kept if the solver is left with no
/// more unfinished islands than before. So the islands stay where the
/// C's way of laying them out put them, and the board stays as full as
/// that makes it, which is fuller than the C's since the layout goes on
/// for longer. Should a layout not come right, the next is laid out
/// with less patience, down to the C's own.
fn generate_large(params: &Params, rs: &mut RandomState) -> State {
    let mut per_island = PATIENCE_PER_ISLAND;
    loop {
        let patience = per_island;
        per_island = (per_island - 1).max(0);
        let Some((mut sol, ni_curr)) = build(params, rs, &|n| MAX_NEWISLAND_TRIES + patience * n as i32)
        else {
            continue;
        };
        map_count(&mut sol);
        map_find_orthogonal(&mut sol);

        let (mut solved, mut left, mut solver_state) = unfinished(&sol, params.difficulty);
        let mut tries = 200 + 20 * left.len();
        while !solved && tries > 0 && !left.is_empty() {
            tries -= 1;
            let is = sol.islands[left[rs.upto(left.len() as c_ulong) as usize]];
            let d = rs.upto(is.npoints as c_ulong) as usize;
            let pt = is.points[d];
            if pt.off == 0 {
                continue;
            }
            let (ox, oy) = is.orth(d);
            let other = sol.islands[sol.island_at(ox, oy).expect("an island")];
            let now = sol.gridcount(pt.x, pt.y, line_flag(pt.dx));
            let new = if now > 0 {
                if sol.maxb == 1 {
                    continue;
                }
                // As many bridges as may be, which pins the islands
                // down best; or if there are that many, some other
                // number but not none: the map must stay in one piece.
                if now < sol.maxb {
                    sol.maxb
                } else {
                    1 + rs.upto(sol.maxb as c_ulong - 1) as i32
                }
            } else {
                let across = if pt.dx != 0 { G_LINEV } else { G_LINEH };
                if !sol.allowloops
                    || (1..pt.off).any(|o| sol.grid(is.x + pt.dx * o, is.y + pt.dy * o) & across != 0)
                {
                    continue;
                }
                1 + rs.upto(sol.maxb as c_ulong) as i32
            };
            let mut trial = sol.clone();
            island_join(&mut trial, &is, &other, new, false);
            map_count(&mut trial);
            let (trial_solved, trial_left, trial_state) = unfinished(&trial, params.difficulty);
            if trial_solved || trial_left.len() <= left.len() {
                sol = trial;
                solved = trial_solved;
                left = trial_left;
                solver_state = trial_state;
            }
        }
        if !solved {
            continue;
        }
        if params.difficulty > 0
            && level_below_differs(params)
            && ni_curr > MIN_SENSIBLE_ISLANDS
            && unfinished(&sol, params.difficulty - 1).0
        {
            // Too easy.
            continue;
        }
        return solver_state;
    }
}

// ----------------------------------------------------------------------
// The user interface.

pub struct Ui {
    /// Where a drag began (-1 if there is none),
    dragx_src: i32,
    dragy_src: i32,
    /// and the island it would join that one to.
    dragx_dst: i32,
    dragy_dst: i32,
    todraw: u16,
    dragging: bool,
    drag_is_noline: bool,
    nlines: i32,
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
    show_hints: bool,
}

fn ui_cancel_drag(ui: &mut Ui) -> Move {
    ui.dragx_src = -1;
    ui.dragy_src = -1;
    ui.dragx_dst = -1;
    ui.dragy_dst = -1;
    ui.dragging = false;
    Move::UiUpdate
}

pub struct DrawState {
    tilesize: i32,
    w: i32,
    h: i32,
    grid: Vec<u64>,
    newgrid: Vec<u64>,
    started: bool,
    dragging: bool,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize / 2
    }

    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }

    fn fromcoord(&self, x: i32) -> i32 {
        (x - self.border() + self.tilesize) / self.tilesize - 1
    }

    fn line_width(&self) -> i32 {
        self.tilesize / 8
    }

    fn ts8(&self, x: i32) -> i32 {
        x * self.tilesize / 8
    }

    fn island_radius(&self) -> i32 {
        self.tilesize * 12 / 20
    }
}

// What is drawn for a bridge: how many (or crosses, or a hint), in what
// colour, and whether it is locked.
const DL_COUNTMASK: u64 = 0x07;
const DL_COUNT_CROSS: u64 = 0x06;
const DL_COUNT_HINT: u64 = 0x07;
const DL_COLMASK: u64 = 0x18;
const DL_COL_NORMAL: u64 = 0x00;
const DL_COL_WARNING: u64 = 0x08;
const DL_COL_FLASH: u64 = 0x10;
const DL_COL_SELECTED: u64 = 0x18;
const DL_LOCK: u64 = 0x20;
const DL_MASK: u64 = 0x3F;

// And for an island: its colour and what is behind it.
const DI_COLMASK: u64 = 0x03;
const DI_COL_NORMAL: u64 = 0x00;
const DI_COL_FLASH: u64 = 0x01;
const DI_COL_WARNING: u64 = 0x02;
const DI_COL_SELECTED: u64 = 0x03;
const DI_BGMASK: u64 = 0x0C;
const DI_BG_NO_ISLAND: u64 = 0x00;
const DI_BG_NORMAL: u64 = 0x04;
const DI_BG_MARK: u64 = 0x08;
const DI_BG_CURSOR: u64 = 0x0C;
const DI_MASK: u64 = 0x0F;

// A square with an island holds one of the second and four of the
// first, and any other square four of the second (the islands that
// reach into it from each side) and two of the first (a bridge and a
// row of crosses may cross).
const D_I_ISLAND_SHIFT: u32 = 0;
const D_I_LINE_SHIFT_L: u32 = 4;
const D_I_LINE_SHIFT_R: u32 = 10;
const D_I_LINE_SHIFT_U: u32 = 16;
const D_I_LINE_SHIFT_D: u32 = 24;

const D_L_ISLAND_SHIFT_L: u32 = 0;
const D_L_ISLAND_SHIFT_R: u32 = 4;
const D_L_ISLAND_SHIFT_U: u32 = 8;
const D_L_ISLAND_SHIFT_D: u32 = 12;
const D_L_LINE_SHIFT_H: u32 = 16;
const D_L_LINE_SHIFT_V: u32 = 22;

/// Works out what a drag towards a point from its island would do, and
/// which island it would do it with.
fn update_drag_dst(state: &State, ui: &mut Ui, ds: &DrawState, nx: i32, ny: i32) -> Move {
    if ui.dragx_src == -1 || ui.dragy_src == -1 {
        return Move::Unused;
    }

    ui.dragx_dst = -1;
    ui.dragy_dst = -1;

    // Which of the four directions is nearest,
    let ox = ds.coord(ui.dragx_src) + ds.tilesize / 2;
    let oy = ds.coord(ui.dragy_src) + ds.tilesize / 2;

    let (dx, dy) = if (nx - ox).abs() < (ny - oy).abs() {
        (0, if ny - oy < 0 { -1 } else { 1 })
    } else {
        (if nx - ox < 0 { -1 } else { 1 }, 0)
    };
    let (sx, sy) = (ui.dragx_src + dx, ui.dragy_src + dy);
    if !state.ingrid(sx, sy) {
        return Move::UiUpdate;
    }
    let (gtype, ntype, mtype) =
        if dx == 0 { (G_LINEV, G_NOLINEV, G_MARKV) } else { (G_LINEH, G_NOLINEH, G_MARKH) };
    let maxb = state.maximum(dx, sx, sy);

    if ui.drag_is_noline {
        ui.todraw = ntype;
    } else {
        let curr = state.grid(sx, sy);
        let currl = state.lines[state.at(sx, sy)] as i32;

        if curr & gtype != 0 {
            if currl == maxb {
                ui.todraw = 0;
                ui.nlines = 0;
            } else {
                ui.todraw = gtype;
                ui.nlines = currl + 1;
            }
        } else {
            ui.todraw = gtype;
            ui.nlines = 1;
        }
    }

    // and whether there is an island off that way.
    let is = &state.islands[state.island_at(ui.dragx_src, ui.dragy_src).expect("an island")];
    for (i, p) in is.points[..is.npoints].iter().enumerate() {
        if p.off == 0 {
            continue;
        }
        let curr = state.grid(is.x + dx, is.y + dy);
        if curr & mtype != 0 {
            continue; // nothing changes where it is marked
        }
        if ui.drag_is_noline {
            if curr & gtype != 0 {
                continue; // no mark for none where there is a bridge
            }
        } else {
            if state.possibles(dx, is.x + dx, is.y + dy) == 0 {
                continue; // no bridge where none is possible
            }
            if curr & ntype != 0 {
                continue; // nor where it is marked as none
            }
        }

        if p.dx == dx && p.dy == dy {
            (ui.dragx_dst, ui.dragy_dst) = is.orth(i);
        }
    }
    Move::UiUpdate
}

fn finish_drag(ui: &mut Ui) -> Move {
    if ui.dragx_src == -1 || ui.dragy_src == -1 {
        return Move::Unused;
    }
    if ui.dragx_dst == -1 || ui.dragy_dst == -1 {
        return ui_cancel_drag(ui);
    }

    let mv = if ui.drag_is_noline {
        format!("N{},{},{},{}", ui.dragx_src, ui.dragy_src, ui.dragx_dst, ui.dragy_dst)
    } else {
        format!("L{},{},{},{},{}", ui.dragx_src, ui.dragy_src, ui.dragx_dst, ui.dragy_dst, ui.nlines)
    };

    ui_cancel_drag(ui);
    Move::Make(mv)
}

/// Whether a square has an island on both sides along a line.
fn between_island(state: &State, sx: i32, sy: i32, dx: i32, dy: i32) -> bool {
    let island_towards = |dx: i32, dy: i32| {
        let (mut x, mut y) = (sx + dx, sy + dy);
        while state.ingrid(x, y) {
            if state.grid(x, y) & G_ISLAND != 0 {
                return true;
            }
            x += dx;
            y += dy;
        }
        false
    };
    island_towards(-dx, -dy) && island_towards(dx, dy)
}

fn draw_cross(dr: &mut Drawing, ds: &DrawState, ox: i32, oy: i32, col: i32) {
    let off = ds.ts8(2);
    dr.line(ox, oy, ox + off, oy + off, col);
    dr.line(ox + off, oy, ox, oy + off, col);
}

/// Draws what there is one way in a square: `f` is the direction along
/// the bridges and `a` the direction across them. The background of a
/// locked bridge is drawn if `which & 1`, and the bridges if
/// `which & 2`, so that two locked bridges that meet do not rub each
/// other out.
#[allow(clippy::too_many_arguments)]
fn draw_general_line(
    dr: &mut Drawing,
    ds: &DrawState,
    ox: i32,
    oy: i32,
    (fx, fy): (i32, i32),
    (ax, ay): (i32, i32),
    len: i32,
    ldata: u64,
    which: i32,
) {
    let ts = ds.tilesize;
    let fg = if ldata & DL_COUNTMASK == DL_COUNT_HINT {
        COL_HINT
    } else {
        match ldata & DL_COLMASK {
            DL_COL_SELECTED => COL_SELECTED,
            DL_COL_FLASH => COL_HIGHLIGHT,
            DL_COL_WARNING => COL_WARNING,
            _ => COL_FOREGROUND,
        }
    };

    if ldata & DL_COUNTMASK == DL_COUNT_CROSS {
        draw_cross(dr, ds, ox + ds.ts8(1) * fx + ds.ts8(3) * ax, oy + ds.ts8(1) * fy + ds.ts8(3) * ay, fg);
        draw_cross(dr, ds, ox + ds.ts8(5) * fx + ds.ts8(3) * ax, oy + ds.ts8(5) * fy + ds.ts8(3) * ay, fg);
    } else if ldata & DL_COUNTMASK != 0 {
        let mut lh = (ldata & DL_COUNTMASK) as i32;
        if lh as u64 == DL_COUNT_HINT {
            lh = 1;
        }

        let lw = ds.line_width();
        let mut gw = lw;
        let mut bw;
        loop {
            bw = lw * lh + gw * (lh + 1);
            if bw <= ts {
                break;
            }
            gw -= 1;
        }

        let mut loff = ts / 2 - bw / 2;

        if which & 1 != 0 && ldata & DL_LOCK != 0 && fg != COL_HINT {
            dr.rect(ox + loff * ax, oy + loff * ay, len * fx + bw * ax, len * fy + bw * ay, COL_MARK);
        }
        if which & 2 != 0 {
            for _ in 0..lh {
                dr.rect(
                    ox + (loff + gw) * ax,
                    oy + (loff + gw) * ay,
                    len * fx + lw * ax,
                    len * fy + lw * ay,
                    fg,
                );
                loff += lw + gw;
            }
        }
    }
}

fn draw_hline(dr: &mut Drawing, ds: &DrawState, ox: i32, oy: i32, w: i32, vdata: u64, which: i32) {
    draw_general_line(dr, ds, ox, oy, (1, 0), (0, 1), w, vdata, which);
}

fn draw_vline(dr: &mut Drawing, ds: &DrawState, ox: i32, oy: i32, h: i32, vdata: u64, which: i32) {
    draw_general_line(dr, ds, ox, oy, (0, 1), (1, 0), h, vdata, which);
}

fn draw_island(dr: &mut Drawing, ds: &DrawState, ox: i32, oy: i32, clue: i32, idata: u64) {
    if idata & DI_BGMASK == DI_BG_NO_ISLAND {
        return;
    }

    let ts = ds.tilesize;
    let half = ts / 2;
    let orad = ds.island_radius();
    let irad = orad - ds.line_width();
    let fg = match idata & DI_COLMASK {
        DI_COL_SELECTED => COL_SELECTED,
        DI_COL_WARNING => COL_WARNING,
        DI_COL_FLASH => COL_HIGHLIGHT,
        _ => COL_FOREGROUND,
    };
    let bg = match idata & DI_BGMASK {
        DI_BG_CURSOR => COL_CURSOR,
        DI_BG_MARK => COL_MARK,
        _ => COL_BACKGROUND,
    };

    // A thick circle.
    dr.circle(ox + half, oy + half, orad, fg, fg);
    dr.circle(ox + half, oy + half, irad, bg, bg);

    if clue > 0 {
        let textcolour = if fg == COL_SELECTED { COL_FOREGROUND } else { fg };
        let size = if clue < 10 { ts * 7 / 10 } else { ts * 5 / 10 };
        dr.text(
            ox + half,
            oy + half,
            ffi::FONT_VARIABLE,
            size,
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
            textcolour,
            &format!("{clue}"),
        );
    }
}

fn draw_island_tile(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, clue: i32, data: u64) {
    let ts = ds.tilesize;
    let (ox, oy) = (ds.coord(x), ds.coord(y));

    dr.clip(ox, oy, ts, ts);
    dr.rect(ox, oy, ts, ts, COL_BACKGROUND);

    // Bridges may just meet at a corner, so the backgrounds are all
    // drawn before the bridges.
    for which in [1, 2] {
        draw_hline(dr, ds, ox, oy, ts / 2, (data >> D_I_LINE_SHIFT_L) & DL_MASK, which);
        draw_hline(dr, ds, ox + ts - ts / 2, oy, ts / 2, (data >> D_I_LINE_SHIFT_R) & DL_MASK, which);
        draw_vline(dr, ds, ox, oy, ts / 2, (data >> D_I_LINE_SHIFT_U) & DL_MASK, which);
        draw_vline(dr, ds, ox, oy + ts - ts / 2, ts / 2, (data >> D_I_LINE_SHIFT_D) & DL_MASK, which);
    }
    draw_island(dr, ds, ox, oy, clue, (data >> D_I_ISLAND_SHIFT) & DI_MASK);

    dr.unclip();
    dr.update(ox, oy, ts, ts);
}

fn draw_line_tile(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, data: u64) {
    let ts = ds.tilesize;
    let (ox, oy) = (ds.coord(x), ds.coord(y));

    dr.clip(ox, oy, ts, ts);
    dr.rect(ox, oy, ts, ts, COL_BACKGROUND);

    // Hints go at the bottom, then crosses, then bridges; the numbers
    // that stand for them are in that order.
    let hdata = (data >> D_L_LINE_SHIFT_H) & DL_MASK;
    let vdata = (data >> D_L_LINE_SHIFT_V) & DL_MASK;
    if hdata & DL_COUNTMASK > vdata & DL_COUNTMASK {
        draw_hline(dr, ds, ox, oy, ts, hdata, 3);
        draw_vline(dr, ds, ox, oy, ts, vdata, 3);
    } else {
        draw_vline(dr, ds, ox, oy, ts, vdata, 3);
        draw_hline(dr, ds, ox, oy, ts, hdata, 3);
    }

    // The parts of the islands either side that reach in here.
    draw_island(dr, ds, ox - ts, oy, -1, (data >> D_L_ISLAND_SHIFT_L) & DI_MASK);
    draw_island(dr, ds, ox + ts, oy, -1, (data >> D_L_ISLAND_SHIFT_R) & DI_MASK);
    draw_island(dr, ds, ox, oy - ts, -1, (data >> D_L_ISLAND_SHIFT_U) & DI_MASK);
    draw_island(dr, ds, ox, oy + ts, -1, (data >> D_L_ISLAND_SHIFT_D) & DI_MASK);

    dr.unclip();
    dr.update(ox, oy, ts, ts);
}

/// The part of an island at the edge of the grid that is in the border.
fn draw_edge_tile(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, dx: i32, dy: i32, data: u64) {
    let ts = ds.tilesize;
    let (ox, oy) = (ds.coord(x), ds.coord(y));
    let (mut cx, mut cy, mut cw, mut ch) = (ox, oy, ts, ts);

    if dy != 0 {
        if dy > 0 {
            cy += ts / 2;
        }
        ch -= ts / 2;
    } else {
        if dx > 0 {
            cx += ts / 2;
        }
        cw -= ts / 2;
    }
    dr.clip(cx, cy, cw, ch);
    dr.rect(cx, cy, cw, ch, COL_BACKGROUND);

    draw_island(dr, ds, ox + ts * dx, oy + ts * dy, -1, (data >> D_I_ISLAND_SHIFT) & DI_MASK);

    dr.unclip();
    dr.update(cx, cy, cw, ch);
}

pub struct Bridges;

impl Game for Bridges {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Bridges";
    const WINHELP_TOPIC: &'static CStr = c"games.bridges";
    const HTMLHELP_TOPIC: &'static CStr = c"bridges";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON;
    const HAS_PREFS: bool = true;
    const HAS_KEY_LABELS: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        PRESETS[0]
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = *PRESETS.get(usize::try_from(i).ok()?)?;
        let name = match p.difficulty {
            0 => "Easy",
            1 => "Medium",
            _ => "Hard",
        };
        Some((format!("{}x{} {}", p.w, p.h, name), p))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut s = string;
        fn eatnum(s: &mut &[u8]) -> i32 {
            let n = atoi(s);
            *s = &s[digits(s)..];
            n
        }
        params.w = eatnum(&mut s);
        params.h = params.w;
        if s.first() == Some(&b'x') {
            s = &s[1..];
            params.h = eatnum(&mut s);
        }
        if s.first() == Some(&b'i') {
            s = &s[1..];
            params.islands = eatnum(&mut s);
        }
        if s.first() == Some(&b'e') {
            s = &s[1..];
            params.expansion = eatnum(&mut s);
        }
        if s.first() == Some(&b'm') {
            s = &s[1..];
            params.maxb = eatnum(&mut s);
        }
        params.allowloops = true;
        if s.first() == Some(&b'L') {
            s = &s[1..];
            params.allowloops = false;
        }
        if s.first() == Some(&b'd') {
            s = &s[1..];
            params.difficulty = eatnum(&mut s);
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let loops = if params.allowloops { "" } else { "L" };
        if full {
            format!(
                "{}x{}i{}e{}m{}{}d{}",
                params.w, params.h, params.islands, params.expansion, params.maxb, loops, params.difficulty
            )
        } else {
            format!("{}x{}m{}{}", params.w, params.h, params.maxb, loops)
        }
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Easy:Medium:Hard",
                kws: None,
                selected: params.difficulty,
            },
            ConfigItem::Boolean { name: c"Allow loops", kw: None, value: params.allowloops },
            ConfigItem::Choices {
                name: c"Max. bridges per direction",
                kw: None,
                names: c":1:2:3:4",
                kws: None,
                selected: params.maxb - 1,
            },
            ConfigItem::Choices {
                name: c"%age of island squares",
                kw: None,
                names: c":5%:10%:15%:20%:25%:30%",
                kws: None,
                selected: params.islands / 5 - 1,
            },
            ConfigItem::Choices {
                name: c"Expansion factor (%age)",
                kw: None,
                names: c":0%:10%:20%:30%:40%:50%:60%:70%:80%:90%:100%",
                kws: None,
                selected: params.expansion / 10,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            w: atoi(cfg.string(0)),
            h: atoi(cfg.string(1)),
            difficulty: cfg.choice(2),
            allowloops: cfg.boolean(3),
            maxb: cfg.choice(4) + 1,
            islands: (cfg.choice(5) + 1) * 5,
            expansion: cfg.choice(6) * 10,
        }
    }

    fn validate_params(params: &Params, full: bool) -> Option<&'static CStr> {
        if params.w < 3 || params.h < 3 {
            return Some(c"Width and height must be at least 3");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        if params.maxb < 1 || params.maxb > MAX_BRIDGES {
            return Some(c"Too many bridges.");
        }
        if full {
            if params.islands <= 0 || params.islands > 30 {
                return Some(c"%age of island squares must be between 1% and 30%");
            }
            if params.expansion < 0 || params.expansion > 100 {
                return Some(c"Expansion factor must be between 0 and 100");
            }
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let large = params.w * params.h > original_area(params);
        let tobuild =
            if large && !original_generators() { generate_large(params, rs) } else { generate(params, rs) };
        let desc = encode_game(&tobuild);
        let mut clean = tobuild.clone();
        map_clear(&mut clean);
        map_update_possibles(&mut clean);
        NewDesc { desc, aux: Some(game_state_diff(&clean, &tobuild)) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let (w, wh) = (params.w as usize, (params.w * params.h) as usize);
        let mut nislands = 0;
        let mut last_row = vec![false; w];
        let mut desc = desc;

        let mut i = 0;
        while i < wh {
            match desc.first() {
                Some(b'1'..=b'9' | b'A'..=b'G') => {
                    nislands += 1;
                    // No island to the left or above.
                    if (i % w > 0 && last_row[i % w - 1]) || last_row[i % w] {
                        return Some(c"Game description contains joined islands");
                    }
                    last_row[i % w] = true;
                }
                Some(&c @ b'a'..=b'z') => {
                    let run = (c - b'a') as usize + 1;
                    for j in 0..run {
                        last_row[(i + j) % w] = false;
                    }
                    i += run - 1;
                }
                None => return Some(c"Game description shorter than expected"),
                Some(_) => return Some(c"Game description contains unexpected character"),
            }
            desc = &desc[1..];
            i += 1;
        }
        if !desc.is_empty() || i > wh {
            return Some(c"Game description longer than expected");
        }
        if nislands < 2 {
            return Some(c"Game description has too few islands");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let mut state = new_state(params);
        let mut desc = desc.iter();
        let mut run = 0;

        for y in 0..params.h {
            for x in 0..params.w {
                if run == 0 {
                    match *desc.next().expect("a description of the right length") {
                        c @ b'a'..=b'z' => run = (c - b'a') as i32 + 1,
                        c @ b'1'..=b'9' => {
                            island_add(&mut state, x, y, (c - b'0') as i32);
                        }
                        c @ b'A'..=b'G' => {
                            island_add(&mut state, x, y, (c - b'A') as i32 + 10);
                        }
                        _ => panic!("Malformed desc."),
                    }
                }
                if run > 0 {
                    run -= 1;
                }
            }
        }
        assert!(desc.next().is_none(), "Over-long desc.");

        map_find_orthogonal(&mut state);
        map_update_possibles(&mut state);
        state
    }

    fn solve(state: &State, curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let solved = if let Some(aux) = aux {
            Self::execute_move(state, aux).ok_or(c"Generated aux string is not a valid move (!).")?
        } else {
            let mut solved = state.clone();
            // With everything the solver has.
            if solve_from_scratch(&mut solved, 10) == 0 {
                return Err(c"Game does not have a (non-recursive) solution.");
            }
            solved
        };
        Ok(game_state_diff(curr, &solved))
    }

    fn text_format(state: &State) -> String {
        let mut ret = String::new();
        for y in 0..state.h {
            for x in 0..state.w {
                let grid = state.grid(x, y);
                let nl = state.lines[state.at(x, y)];
                ret.push(if let Some(i) = state.island_at(x, y) {
                    (b'0' as i32 + state.islands[i].count) as u8 as char
                } else if grid & G_LINEV != 0 {
                    match nl {
                        2.. => '"',
                        1 => '|',
                        _ => '!',
                    }
                } else if grid & G_LINEH != 0 {
                    match nl {
                        2.. => '=',
                        1 => '-',
                        _ => '~',
                    }
                } else {
                    '.'
                });
            }
            ret.push('\n');
        }
        ret
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![ConfigItem::Boolean {
            name: c"Show possible bridge locations",
            kw: Some(c"show-hints"),
            value: ui.show_hints,
        }]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.show_hints = cfg.boolean(PREF_SHOW_HINTS);
    }

    fn new_ui(state: Option<&State>) -> Ui {
        let (cur_x, cur_y) = state.map_or((0, 0), |s| (s.islands[0].x, s.islands[0].y));
        Ui {
            dragx_src: -1,
            dragy_src: -1,
            dragx_dst: -1,
            dragy_dst: -1,
            todraw: 0,
            dragging: false,
            drag_is_noline: false,
            nlines: 0,
            cur_x,
            cur_y,
            cur_visible: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
            show_hints: false,
        }
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        let keys = vec![
            KeyLabel { label: Some(String::from("Grid")), button: b'G' as i32, needs_arrows: false },
            KeyLabel {
                label: Some(String::from("Solve from here")),
                button: b'H' as i32,
                needs_arrows: false,
            },
            KeyLabel { label: Some(String::from("Lock")), button: b'L' as i32, needs_arrows: true },
        ];
        (keys, ffi::ANDROID_ARROWS_LEFT_RIGHT)
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.solved && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if !ui.cur_visible {
                return c""; // it shows the cursor
            }
            if ui.dragging || button == ffi::CURSOR_SELECT2 {
                return c"Finished";
            }
            if state.grid(ui.cur_x, ui.cur_y) & G_ISLAND != 0 {
                return c"Select";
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
        let ds = ds.expect("a drawstate");
        let (gx, gy) = (ds.fromcoord(x), ds.fromcoord(y));
        let ggrid = if state.ingrid(gx, gy) { state.grid(gx, gy) } else { 0 };
        let shift = button & ffi::MOD_SHFT != 0;
        let control = button & ffi::MOD_CTRL != 0;
        let button = button & !ffi::MOD_MASK;

        if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            if !state.ingrid(gx, gy) {
                return Move::Unused;
            }
            ui.cur_visible = false;
            if ggrid & G_ISLAND != 0 {
                ui.dragx_src = gx;
                ui.dragy_src = gy;
                Move::UiUpdate
            } else {
                ui_cancel_drag(ui)
            }
        } else if button == ffi::LEFT_DRAG || button == ffi::RIGHT_DRAG {
            if state.ingrid(ui.dragx_src, ui.dragy_src)
                && (gx != ui.dragx_src || gy != ui.dragy_src)
                && state.grid(ui.dragx_src, ui.dragy_src) & G_MARK == 0
            {
                ui.dragging = true;
                ui.drag_is_noline = button == ffi::RIGHT_DRAG;
                update_drag_dst(state, ui, ds, x, y)
            } else {
                // Back where it began: no drag.
                ui.dragx_dst = -1;
                ui.dragy_dst = -1;
                Move::UiUpdate
            }
        } else if button == ffi::LEFT_RELEASE || button == ffi::RIGHT_RELEASE {
            if ui.dragging {
                finish_drag(ui)
            } else {
                if !state.ingrid(ui.dragx_src, ui.dragy_src) || gx != ui.dragx_src || gy != ui.dragy_src {
                    return ui_cancel_drag(ui);
                }
                ui_cancel_drag(ui);
                if !state.ingrid(gx, gy) {
                    return Move::Unused;
                }
                if state.grid(gx, gy) & G_ISLAND == 0 {
                    return Move::NoEffect;
                }
                Move::Make(format!("M{gx},{gy}"))
            }
        } else if button == b'h' as i32 || button == b'H' as i32 {
            let mut solved = state.clone();
            solve_for_hint(&mut solved);
            Move::Make(game_state_diff(state, &solved))
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            ui.cur_visible = true;
            if control || shift {
                ui.dragx_src = ui.cur_x;
                ui.dragy_src = ui.cur_y;
                ui.dragging = true;
                ui.drag_is_noline = !control;
            }
            if ui.dragging {
                let (mut nx, mut ny) = (ui.cur_x, ui.cur_y);

                move_cursor(button, &mut nx, &mut ny, state.w, state.h, false, None);
                if nx == ui.cur_x && ny == ui.cur_y {
                    return Move::NoEffect;
                }
                update_drag_dst(
                    state,
                    ui,
                    ds,
                    ds.coord(nx) + ds.tilesize / 2,
                    ds.coord(ny) + ds.tilesize / 2,
                );
                finish_drag(ui)
            } else {
                let dx: i32 = match button {
                    ffi::CURSOR_RIGHT => 1,
                    ffi::CURSOR_LEFT => -1,
                    _ => 0,
                };
                let dy: i32 = match button {
                    ffi::CURSOR_DOWN => 1,
                    ffi::CURSOR_UP => -1,
                    _ => 0,
                };
                let (dorthx, dorthy) = (1 - dx.abs(), 1 - dy.abs());
                // (So that after Right has gone up a little, Left
                // tends down again.)
                let orthorder = if button == ffi::CURSOR_LEFT || button == ffi::CURSOR_UP { 1 } else { -1 };

                // Look for an island in the direction asked for,
                // broadly: straight on, then further and further to
                // either side, within a cone that widens with distance.
                assert!(state.grid(ui.cur_x, ui.cur_y) & G_ISLAND != 0);
                let mut orth = 0;
                loop {
                    let mut oingrid = false;
                    let mut dir = 1;
                    loop {
                        let mut dingrid = false;
                        if orth > dir {
                            dir += 1;
                            continue; // only in the cone
                        }

                        for side in [1, -1] {
                            let nx = ui.cur_x + dir * dx + side * orth * dorthx * orthorder;
                            let ny = ui.cur_y + dir * dy + side * orth * dorthy * orthorder;
                            if state.ingrid(nx, ny) {
                                dingrid = true;
                                oingrid = true;
                                if state.grid(nx, ny) & G_ISLAND != 0 {
                                    ui.cur_x = nx;
                                    ui.cur_y = ny;
                                    return Move::UiUpdate;
                                }
                            }
                        }

                        if !dingrid {
                            break;
                        }
                        dir += 1;
                    }
                    if !oingrid {
                        return Move::UiUpdate;
                    }
                    orth += 1;
                }
            }
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            if ui.dragging || button == ffi::CURSOR_SELECT2 {
                ui_cancel_drag(ui);
                // (The C goes on to ask whether the drag had found an
                // island, having just forgotten: so this always locks.)
                Move::Make(format!("M{},{}", ui.cur_x, ui.cur_y))
            } else {
                if state.grid(ui.cur_x, ui.cur_y) & G_ISLAND != 0 {
                    ui.dragging = true;
                    ui.dragx_src = ui.cur_x;
                    ui.dragy_src = ui.cur_y;
                    ui.dragx_dst = -1;
                    ui.dragy_dst = -1;
                    ui.drag_is_noline = false;
                    return Move::UiUpdate;
                }
                Move::Unused
            }
        } else if button == b'l' as i32 || button == b'L' as i32 {
            ui.cur_visible = true;
            if ui.dragging {
                ui_cancel_drag(ui);
            }
            Move::Make(format!("M{},{}", ui.cur_x, ui.cur_y))
        } else if let Some(number) = match u8::try_from(button).unwrap_or(0) {
            b'0' => Some(16),
            c @ b'1'..=b'9' => Some((c - b'0') as i32),
            c @ b'a'..=b'f' => Some(10 + (c - b'a') as i32),
            c @ b'A'..=b'F' => Some(10 + (c - b'A') as i32),
            _ => None,
        } {
            // Go to the nearest island with that number.
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }

            let mut best: Option<(i32, i32, i32)> = None;
            for is in state.islands.iter() {
                let (dx, dy) = (is.x - ui.cur_x, is.y - ui.cur_y);
                let sqdist = dx * dx + dy * dy;

                if is.count != number || (is.x == ui.cur_x && is.y == ui.cur_y) {
                    continue;
                }

                // The islands are in the order of reading, so of two
                // as near, the first in that order is taken, which a
                // player can learn.
                if best.is_none_or(|(_, _, d)| sqdist < d) {
                    best = Some((is.x, is.y, sqdist));
                }
            }
            match best {
                Some((bx, by, _)) => {
                    ui.cur_x = bx;
                    ui.cur_y = by;
                    Move::UiUpdate
                }
                None => Move::NoEffect,
            }
        } else if button == b'g' as i32 || button == b'G' as i32 {
            ui.show_hints = !ui.show_hints;
            Move::UiUpdate
        } else {
            Move::Unused
        }
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let mut ret = state.clone();
        let mut p = mv;

        if p.is_empty() {
            return None;
        }

        // Numbers as `sscanf` reads them, with commas between.
        fn numbers<const N: usize>(mut p: &[u8]) -> Option<([i32; N], &[u8])> {
            let mut out = [0; N];
            for (k, slot) in out.iter_mut().enumerate() {
                if k > 0 {
                    p = p.strip_prefix(b",")?;
                }
                (*slot, p) = scan_int(p)?;
            }
            Some((out, p))
        }

        while let Some((&c, rest)) = p.split_first() {
            p = rest;
            match c {
                b'S' => ret.solved = true,
                b'L' | b'N' => {
                    let (x1, y1, x2, y2, nl);
                    if c == b'L' {
                        ([x1, y1, x2, y2, nl], p) = numbers::<5>(p)?;
                    } else {
                        ([x1, y1, x2, y2], p) = numbers::<4>(p)?;
                        nl = -1;
                    }
                    if !ret.ingrid(x1, y1) || !ret.ingrid(x2, y2) {
                        return None;
                    }
                    // In line: exactly one coordinate differs.
                    if (x1 != x2) as i32 + (y1 != y2) as i32 != 1 {
                        return None;
                    }
                    let is1 = ret.islands[ret.island_at(x1, y1)?];
                    let is2 = ret.islands[ret.island_at(x2, y2)?];
                    if c == b'L' && (nl < 0 || nl > state.maxb) {
                        return None;
                    }
                    island_join(&mut ret, &is1, &is2, nl, false);
                }
                b'M' => {
                    let ([x1, y1], rest) = numbers::<2>(p)?;
                    p = rest;
                    if !ret.ingrid(x1, y1) {
                        return None;
                    }
                    let is1 = ret.islands[ret.island_at(x1, y1)?];
                    island_togglemark(&mut ret, &is1);
                }
                _ => return None,
            }

            match p.first() {
                Some(&b';') => p = &p[1..],
                Some(_) => return None,
                None => {}
            }
        }

        map_update_possibles(&mut ret);
        if map_check(&mut ret) {
            ret.completed = true;
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let border = tilesize / 2;
        (tilesize * params.w + 2 * border, tilesize * params.h + 2 * border)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        fe.mkhighlight(&mut ret, COL_BACKGROUND as usize, COL_HIGHLIGHT as usize, COL_LOWLIGHT as usize);

        let at = |col: i32, i: usize| col as usize * 3 + i;
        for i in 0..3 {
            ret[at(COL_FOREGROUND, i)] = 0.0;
            ret[at(COL_HINT, i)] = ret[at(COL_LOWLIGHT, i)];
            ret[at(COL_GRID, i)] = (ret[at(COL_HINT, i)] + ret[at(COL_BACKGROUND, i)]) * 0.5;
            ret[at(COL_MARK, i)] = ret[at(COL_HIGHLIGHT, i)];
        }
        ret[at(COL_WARNING, 0)] = 1.0;
        ret[at(COL_WARNING, 1)] = 0.25;
        ret[at(COL_WARNING, 2)] = 0.25;

        ret[at(COL_SELECTED, 0)] = 0.25;
        ret[at(COL_SELECTED, 1)] = 1.0;
        ret[at(COL_SELECTED, 2)] = 0.25;

        ret[at(COL_CURSOR, 0)] = (ret[at(COL_BACKGROUND, 0)] * 1.4).min(1.0);
        ret[at(COL_CURSOR, 1)] = ret[at(COL_BACKGROUND, 1)] * 0.8;
        ret[at(COL_CURSOR, 2)] = ret[at(COL_BACKGROUND, 2)] * 0.8;
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let wh = (state.w * state.h) as usize;
        DrawState {
            tilesize: 0,
            w: state.w,
            h: state.h,
            started: false,
            dragging: false,
            grid: vec![!0; wh],
            newgrid: vec![0; wh],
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
        let ts = ds.tilesize;
        let mut flash = false;
        if flash_time != 0.0 {
            let f = (flash_time * 5.0 / FLASH_TIME) as i32;
            if f == 1 || f == 3 {
                flash = true;
            }
        }

        if !ds.started {
            dr.update(0, 0, ts * ds.w + 2 * ds.border(), ts * ds.h + 2 * ds.border());
            ds.started = true;
        }

        let (mut drag_src, mut drag_dst) = (None, None);
        if ui.dragx_src != -1 && ui.dragy_src != -1 {
            ds.dragging = true;
            let src = state.island_at(ui.dragx_src, ui.dragy_src).expect("an island");
            drag_src = Some(src);
            if ui.dragx_dst != -1 && ui.dragy_dst != -1 {
                drag_dst = Some(state.island_at(ui.dragx_dst, ui.dragy_dst).expect("an island"));
            }
        } else {
            ds.dragging = false;
        }

        // What each square should show.
        ds.newgrid.fill(0);
        let within = |x: i32, a: i32, b: i32| x >= a.min(b) && x <= a.max(b);

        for x in 0..ds.w {
            for y in 0..ds.h {
                let v = state.grid(x, y);
                let here = state.at(x, y);

                if v & G_ISLAND != 0 {
                    // An island: it goes in this square and in the
                    // squares round it.
                    let i = state.island_at(x, y).expect("an island");
                    let is = &state.islands[i];
                    let mut idata = 0u64;

                    if flash {
                        idata |= DI_COL_FLASH;
                    }
                    if drag_src.is_some() && (Some(i) == drag_src || Some(i) == drag_dst) {
                        idata |= DI_COL_SELECTED;
                    } else if island_impossible(state, is, v & G_MARK != 0) || v & G_WARN != 0 {
                        idata |= DI_COL_WARNING;
                    } else {
                        idata |= DI_COL_NORMAL;
                    }

                    if ui.cur_visible && ui.cur_x == is.x && ui.cur_y == is.y {
                        idata |= DI_BG_CURSOR;
                    } else if v & G_MARK != 0 {
                        idata |= DI_BG_MARK;
                    } else {
                        idata |= DI_BG_NORMAL;
                    }

                    ds.newgrid[here] |= idata << D_I_ISLAND_SHIFT;
                    if x > 0 && state.grid(x - 1, y) & G_ISLAND == 0 {
                        ds.newgrid[here - 1] |= idata << D_L_ISLAND_SHIFT_R;
                    }
                    if x + 1 < state.w && state.grid(x + 1, y) & G_ISLAND == 0 {
                        ds.newgrid[here + 1] |= idata << D_L_ISLAND_SHIFT_L;
                    }
                    if y > 0 && state.grid(x, y - 1) & G_ISLAND == 0 {
                        ds.newgrid[here - state.w as usize] |= idata << D_L_ISLAND_SHIFT_D;
                    }
                    if y + 1 < state.h && state.grid(x, y + 1) & G_ISLAND == 0 {
                        ds.newgrid[here + state.w as usize] |= idata << D_L_ISLAND_SHIFT_U;
                    }
                } else {
                    // Any other square: what there is each way, here
                    // and in the islands beside it.
                    let (mut selh, mut selv) = (false, false);

                    if let (Some(src), Some(dst)) = (drag_src, drag_dst) {
                        let (src, dst) = (&state.islands[src], &state.islands[dst]);
                        if within(x, src.x, dst.x) && within(y, src.y, dst.y) {
                            if src.x != dst.x {
                                selh = true;
                            } else {
                                selv = true;
                            }
                        }
                    }
                    let nl = state.lines[here] as u64;
                    let mut hdata = if v & G_NOLINEH != 0 {
                        DL_COUNT_CROSS
                    } else if v & G_LINEH != 0 {
                        nl
                    } else if ui.show_hints && between_island(state, x, y, 1, 0) {
                        DL_COUNT_HINT
                    } else {
                        0
                    };
                    let mut vdata = if v & G_NOLINEV != 0 {
                        DL_COUNT_CROSS
                    } else if v & G_LINEV != 0 {
                        nl
                    } else if ui.show_hints && between_island(state, x, y, 0, 1) {
                        DL_COUNT_HINT
                    } else {
                        0
                    };

                    let colour = |sel: bool| {
                        if flash {
                            DL_COL_FLASH
                        } else if v & G_WARN != 0 {
                            DL_COL_WARNING
                        } else if sel {
                            DL_COL_SELECTED
                        } else {
                            DL_COL_NORMAL
                        }
                    };
                    hdata |= colour(selh);
                    vdata |= colour(selv);

                    if v & G_MARKH != 0 {
                        hdata |= DL_LOCK;
                    }
                    if v & G_MARKV != 0 {
                        vdata |= DL_LOCK;
                    }

                    ds.newgrid[here] |= hdata << D_L_LINE_SHIFT_H;
                    ds.newgrid[here] |= vdata << D_L_LINE_SHIFT_V;

                    if x > 0 && state.grid(x - 1, y) & G_ISLAND != 0 {
                        ds.newgrid[here - 1] |= hdata << D_I_LINE_SHIFT_R;
                    }
                    if x + 1 < state.w && state.grid(x + 1, y) & G_ISLAND != 0 {
                        ds.newgrid[here + 1] |= hdata << D_I_LINE_SHIFT_L;
                    }
                    if y > 0 && state.grid(x, y - 1) & G_ISLAND != 0 {
                        ds.newgrid[here - state.w as usize] |= vdata << D_I_LINE_SHIFT_D;
                    }
                    if y + 1 < state.h && state.grid(x, y + 1) & G_ISLAND != 0 {
                        ds.newgrid[here + state.w as usize] |= vdata << D_I_LINE_SHIFT_U;
                    }
                }
            }
        }

        // Draw the squares that have changed.
        for x in 0..ds.w {
            for y in 0..ds.h {
                let here = state.at(x, y);
                let newval = ds.newgrid[here];
                if ds.grid[here] != newval {
                    if let Some(i) = state.island_at(x, y) {
                        draw_island_tile(dr, ds, x, y, state.islands[i].count, newval);

                        // And the part of an island at the edge that
                        // is outside the grid.
                        if x == 0 {
                            draw_edge_tile(dr, ds, x - 1, y, 1, 0, newval);
                        }
                        if y == 0 {
                            draw_edge_tile(dr, ds, x, y - 1, 0, 1, newval);
                        }
                        if x == state.w - 1 {
                            draw_edge_tile(dr, ds, x + 1, y, -1, 0, newval);
                        }
                        if y == state.h - 1 {
                            draw_edge_tile(dr, ds, x, y + 1, 0, -1, newval);
                        }
                    } else {
                        draw_line_tile(dr, ds, x, y, newval);
                    }
                    ds.grid[here] = newval;
                }
            }
        }
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.completed && new.completed && !old.solved && !new.solved {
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

crate::export_game!(bridges, Bridges);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the islands are
// joined up. From the first island the bridges turn the victory colour
// one crossing at a time, and each island they reach lights up with a
// sparkle.

use crate::celebrate as party;

/// For each island, the islands it has bridges to, to the right and
/// down, with how many bridges there are.
fn scene_bridges(state: &State) -> Vec<(usize, usize, i32)> {
    let mut spans = Vec::new();
    for (a, is) in state.islands.iter().enumerate() {
        for (dx, dy, line) in [(1, 0, G_LINEH), (0, 1, G_LINEV)] {
            let (mut x, mut y) = (is.x + dx, is.y + dy);
            let mut count = 0;
            while x < state.w && y < state.h {
                let i = (y * state.w + x) as usize;
                if state.gridi[i] >= 0 {
                    if count > 0 {
                        spans.push((a, state.gridi[i] as usize, count));
                    }
                    break;
                }
                if state.grid[i] & line == 0 {
                    break;
                }
                count = state.lines[i] as i32;
                x += dx;
                y += dy;
            }
        }
    }
    spans
}

/// When the last island has been reached.
const SCENE_JOINED: f32 = 2.6;

fn scene_length(_state: &State) -> f32 {
    SCENE_JOINED + 0.9
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize;
    let n = state.islands.len();
    if ts < 6 || n == 0 {
        return;
    }
    // How many crossings each island is from the first.
    let spans = scene_bridges(state);
    let mut dist = vec![-1i32; n];
    dist[0] = 0;
    let mut todo = alloc::collections::VecDeque::from([0usize]);
    while let Some(a) = todo.pop_front() {
        for &(p, q, _) in &spans {
            let b = if p == a {
                q
            } else if q == a {
                p
            } else {
                continue;
            };
            if dist[b] < 0 {
                dist[b] = dist[a] + 1;
                todo.push_back(b);
            }
        }
    }
    let far = dist.iter().copied().max().unwrap_or(0).max(1) as f32;
    let front = (far + 1.0) * party::phase(t, 0.1, SCENE_JOINED);
    let per_hop = (SCENE_JOINED - 0.1) / (far + 1.0);
    let centre = |i: usize| (ds.coord(state.islands[i].x) + ts / 2, ds.coord(state.islands[i].y) + ts / 2);

    // The bridges, each filling from its nearer island to the other.
    let lw = ds.line_width().max(1);
    for &(p, q, count) in &spans {
        if dist[p] < 0 || dist[q] < 0 {
            continue;
        }
        let (a, b) = if dist[p] <= dist[q] { (p, q) } else { (q, p) };
        let filled = party::phase(front, dist[a] as f32, dist[a] as f32 + 1.0);
        if filled <= 0.0 {
            continue;
        }
        let ((ax, ay), (bx, by)) = (centre(a), centre(b));
        let (ex, ey) = (ax + ((bx - ax) as f32 * filled) as i32, ay + ((by - ay) as f32 * filled) as i32);
        // As the board lays them out: side by side with gaps between.
        let mut gw = lw;
        while lw * count + gw * (count + 1) > ts && gw > 0 {
            gw -= 1;
        }
        let across = ts / 2 - (lw * count + gw * (count + 1)) / 2 - ts / 2;
        for k in 0..count {
            let off = across + gw + k * (lw + gw);
            if ay == by {
                dr.rect(ax.min(ex), ay + off, (ex - ax).abs() + 1, lw, party::VICTORY);
            } else {
                dr.rect(ax + off, ay.min(ey), lw, (ey - ay).abs() + 1, party::VICTORY);
            }
        }
    }

    // The islands over the ends of the bridges: those reached in the
    // victory colour, the rest as they were.
    let (orad, irad) = (ds.island_radius(), ds.island_radius() - ds.line_width());
    for (i, is) in state.islands.iter().enumerate() {
        let (cx, cy) = centre(i);
        let reached = dist[i] >= 0 && front >= dist[i] as f32;
        let colour = if reached { party::VICTORY } else { COL_FOREGROUND };
        dr.circle(cx, cy, orad, colour, colour);
        dr.circle(cx, cy, irad, COL_BACKGROUND, COL_BACKGROUND);
        let size = if is.count < 10 { ts * 7 / 10 } else { ts * 5 / 10 };
        dr.text(
            cx,
            cy,
            ffi::FONT_VARIABLE,
            size,
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
            colour,
            &format!("{}", is.count),
        );
        dr.unclip();
        if reached {
            let since = (front - dist[i] as f32) * per_hop + (t - SCENE_JOINED).max(0.0);
            party::glint(dr, cx as f32, cy as f32, ts as f32 * 0.9, since / 0.6, party::GOLD);
            party::burst(dr, cx as f32, cy as f32, ts as f32 * 0.8, since / 0.7, 8, i as u32, party::GOLD);
        }
    }
    dr.update(0, 0, state.w * ts + 2 * ds.border(), state.h * ts + 2 * ds.border());
}

pub static SCENE: party::Scene = crate::scene!(c"Bridges", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use crate::util::with_original_generators;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_bridges: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_bridges) }
    }

    const KEYS: &str = "hHgGlL0123456789abcdefABCDEF\u{8}\u{1b}";

    fn params(text: &str) -> Params {
        let mut p = Bridges::default_params();
        Bridges::decode_params(&mut p, text.as_bytes());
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

    /// A description as the C makes it, and the solution that goes with
    /// it.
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
        assert_eq!(Bridges::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Bridges::new_desc(&p, &mut rs, false);
        assert_eq!(Bridges::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        (made.desc, made.aux.unwrap())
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
        let text = |state: &State| (Bridges::text_format(state), Bridges::status(state));
        let mut out = vec![text(&state)];
        for (k, mv) in moves.iter().enumerate() {
            state = Bridges::execute_move(&state, mv.as_bytes()).ok_or(k)?;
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
        Bridges::solve(&state, &curr, None).map_err(|e| e.to_str().unwrap().into())
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Bridges::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Bridges::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Bridges::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("7x7i30e10m2d0", 6),
            ("7x7i30e10m2d1", 6),
            ("7x7i30e10m2d2", 6),
            ("10x10i30e10m2d0", 4),
            ("10x10i30e10m2d1", 4),
            ("10x10i30e10m2d2", 4),
            ("15x15i30e10m2d0", 3),
            ("15x15i30e10m2d1", 3),
            ("15x15i30e10m2d2", 3),
            ("9x6i20e50m4d1", 4),
            ("8x8i25e0m1Ld2", 4),
            ("12x5i10e100m3Ld0", 4),
            ("3x3i30e10m2d0", 4),
        ] {
            for seed in 0..seeds {
                let seed = format!("desc{seed}");
                assert_eq!(rust_desc(p, &seed), c_desc(p, &seed), "{p} {seed}");
            }
        }
    }

    #[test]
    fn matches_c_on_presets() {
        for (i, p) in PRESETS.iter().enumerate() {
            let p = Bridges::encode_params(p, true);
            for seed in 0..3 {
                compare(c(), &bridges, Some(&p), &format!("preset{i}-{seed}"), seed, 300, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in ["3x3", "5x9m1", "8x8Ld2", "6x6m4d1", "12x7i10e50m3", "9x9i20e30m1Ld1", "4x11m2d1"] {
            for seed in 0..3 {
                compare(c(), &bridges, Some(p), &format!("other{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn params_match_c() {
        for text in [
            "7x7i30e10m2d0",
            "10",
            "15x10",
            "7x7m4",
            "9x9L",
            "8x8i20e50m3Ld2",
            "12d1",
            "5x5e0",
            "6x4i5",
            "9m1L",
            "0x0",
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
                assert_eq!(Bridges::encode_params(&p, full), c_text, "{text} {full}");
            }
        }
        assert_eq!(
            params("8x6i20e50m3Ld2"),
            Params { w: 8, h: 6, maxb: 3, islands: 20, expansion: 50, allowloops: false, difficulty: 2 }
        );
        // What is not given stays as it was, but for the loops.
        let mut p = params("8x6i20e50m3Ld2");
        Bridges::decode_params(&mut p, b"9");
        assert_eq!(
            p,
            Params { w: 9, h: 9, maxb: 3, islands: 20, expansion: 50, allowloops: true, difficulty: 2 }
        );
    }

    #[test]
    fn params_are_validated_as_in_c() {
        for text in [
            "7x7",
            "3x3",
            "2x7",
            "7x2",
            "0x0",
            "7x7m0",
            "7x7m1",
            "7x7m4",
            "7x7m5",
            "7x7i0",
            "7x7i1",
            "7x7i30",
            "7x7i31",
            "7x7e0",
            "7x7e100",
            "7x7e101",
            "7x7d5",
            "50000x50000",
            "46341x46341",
        ] {
            let p = params(text);
            for full in [false, true] {
                let ours = Bridges::validate_params(&p, full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(text, full), "{text} {full}");
            }
        }
        assert_eq!(
            Bridges::validate_params(&params("2x7"), false),
            Some(c"Width and height must be at least 3")
        );
        assert_eq!(Bridges::validate_params(&params("7x7m5"), false), Some(c"Too many bridges."));
        // The share of islands and the expansion only matter when a
        // game is to be made.
        assert_eq!(Bridges::validate_params(&params("7x7i31"), false), None);
        assert!(Bridges::validate_params(&params("7x7i31"), true).is_some());
        assert!(Bridges::validate_params(&params("7x7e101"), true).is_some());
    }

    #[test]
    fn presets_are_the_nine_of_the_c() {
        let names: Vec<String> = (0..).map_while(Bridges::fetch_preset).map(|(name, _)| name).collect();
        assert_eq!(
            names,
            [
                "7x7 Easy",
                "7x7 Medium",
                "7x7 Hard",
                "10x10 Easy",
                "10x10 Medium",
                "10x10 Hard",
                "15x15 Easy",
                "15x15 Medium",
                "15x15 Hard"
            ]
        );
        assert!(Bridges::fetch_preset(-1).is_none());
        assert_eq!(Bridges::default_params(), Bridges::fetch_preset(0).unwrap().1);
        let (_, p) = Bridges::fetch_preset(5).unwrap();
        assert_eq!(Bridges::encode_params(&p, true), "10x10i30e10m2d2");
    }

    #[test]
    fn configuration_shows_the_parameters() {
        let items = Bridges::configure(&params("8x6i20e50m3Ld2"));
        assert_eq!(items.len(), 7);
        let string = |i: usize| match &items[i] {
            ConfigItem::String { value, .. } => value.clone(),
            _ => panic!("item {i} is not a string"),
        };
        let choice = |i: usize| match &items[i] {
            ConfigItem::Choices { selected, .. } => *selected,
            _ => panic!("item {i} is not a choice"),
        };
        assert_eq!((string(0), string(1)), ("8".into(), "6".into()));
        assert_eq!(choice(2), 2);
        assert!(matches!(items[3], ConfigItem::Boolean { value: false, .. }));
        assert_eq!(choice(4), 2);
        assert_eq!(choice(5), 3);
        assert_eq!(choice(6), 5);
    }

    #[test]
    fn descriptions_are_validated_as_in_c() {
        let (good, _) = rust_desc("5x5", "validate");
        let mut cases: Vec<(&str, Vec<u8>)> = vec![("5x5", good.clone().into_bytes())];
        // Too short, too long, and what does not belong.
        cases.push(("5x5", good.as_bytes()[..good.len() - 1].to_vec()));
        cases.push(("5x5", [good.as_bytes(), b"a"].concat()));
        cases.push(("5x5", [good.as_bytes(), b"1"].concat()));
        for text in [
            "",
            "y",
            "z",
            "2a3a1e4a4g2a2b",
            "2a3a1e4a4g2a2c",
            "2a3a1e4a4g2a2",
            "2a3a1e4a4g2a2a1",
            "2a3a1e4a4g2a20",
            "2a3a1e4a4g2a2bb",
            "0a3a1e4a4g2a2b",
            "2a3a1e4a4g2aHb",
            "2a3a1e4a4g2aGb",
            "2a3a1e4a4g2a-b",
            "2a3a1e4a4g2a2B",
            // Islands side by side, and one above another.
            "23b1e4a4g2a2b",
            "2a3a1d1",
            "2d2s",
            // One island, and none.
            "1x",
            "l1l",
            // A run that goes past the end, or round the corner.
            "2a3a1e4a4g2a2z",
            "2w3",
            "x2",
            "2x2",
        ] {
            cases.push(("5x5", text.as_bytes().to_vec()));
        }
        cases.push(("3x3", b"1a1f".to_vec()));
        cases.push(("3x3", b"1g1".to_vec()));
        cases.push(("3x3", b"11g".to_vec()));
        cases.push(("3x3", b"1b1e".to_vec()));
        cases.push(("3x4", b"1a1i".to_vec()));
        for (p, desc) in cases {
            let ours = Bridges::validate_desc(&params(p), &desc).map(|e| e.to_str().unwrap().to_string());
            assert_eq!(ours, c_validate_desc(p, &desc), "{p} {}", String::from_utf8_lossy(&desc));
        }
        let v = |d: &str| Bridges::validate_desc(&params("5x5"), d.as_bytes());
        assert_eq!(v("2a3a1e4a4g2a2b"), None);
        assert_eq!(v("2a3a1e4a4g2a2"), Some(c"Game description shorter than expected"));
        assert_eq!(v("2a3a1e4a4g2a2bb"), Some(c"Game description longer than expected"));
        assert_eq!(v("0a3a1e4a4g2a2b"), Some(c"Game description contains unexpected character"));
        assert_eq!(v("23b1e4a4g2a2b"), Some(c"Game description contains joined islands"));
        assert_eq!(v("l1l"), Some(c"Game description has too few islands"));
    }

    /// A small board for the user interface: islands two squares apart
    /// on a 5x5, with one in the corner that has neighbours on two sides
    /// only.
    ///
    /// ```text
    /// 2.3.1
    /// .....
    /// 4.4..
    /// .....
    /// 2.2..
    /// ```
    const SMALL: &str = "2a3a1e4a4g2a2b";

    /// The moves of a generated solution, one at a time: the bridges,
    /// and the marks the solver left on the islands it finished.
    fn steps(aux: &str) -> Vec<&str> {
        let mut steps = aux.split(';');
        assert_eq!(steps.next(), Some("S"));
        steps.collect()
    }

    /// Only the bridges.
    fn bridges_of(aux: &str) -> Vec<&str> {
        steps(aux).into_iter().filter(|mv| mv.starts_with('L')).collect()
    }

    /// The board as text after a move.
    fn after(state: &State, mv: &str) -> String {
        Bridges::text_format(&played(state, mv))
    }

    #[test]
    fn games_read_and_print_as_in_c() {
        let state = game("5x5", SMALL);
        assert_eq!(Bridges::text_format(&state), "2.3.1\n.....\n4.4..\n.....\n2.2..\n");
        assert_eq!(state.islands.len(), 7);
        assert_eq!(rust_play("5x5", SMALL, &[]), c_play("5x5", SMALL, &[]));
        // Counts over nine are letters in a description; as text they
        // come out as the characters after '9', in the C too.
        let big = "b4g4aAa4g4b";
        let state = game("5x5m4", big);
        assert_eq!(state.islands[2].count, 10);
        assert_eq!(Bridges::text_format(&state), "..4..\n.....\n4.:.4\n.....\n..4..\n");
        assert_eq!(rust_play("5x5m4", big, &[]), c_play("5x5m4", big, &[]));
        let state = game("5x5m4", "b4g4aGa4g4b");
        assert_eq!(state.islands[2].count, 16);
        // A description is its own encoding.
        for p in ["7x7", "10x10d2", "9x5m4"] {
            let (desc, _) = rust_desc(p, "encode");
            assert_eq!(encode_game(&game(p, &desc)), desc);
        }
    }

    #[test]
    fn moves_play_as_in_c() {
        for p in ["7x7i30e10m2d0", "10x10i30e10m2d2", "8x8i25e0m1Ld2", "9x6i20e50m4d1"] {
            for seed in ["play0", "play1"] {
                let (desc, aux) = rust_desc(p, seed);
                let moves = steps(&aux);
                let ours = rust_play(p, &desc, &moves).unwrap();
                assert_eq!(Ok(&ours), c_play(p, &desc, &moves).as_ref(), "{p} {seed}");
                // Finished with the last bridge and not before.
                let last = moves.iter().rposition(|mv| mv.starts_with('L')).unwrap();
                assert!(ours[..=last].iter().all(|(_, status)| *status == 0));
                assert!(ours[last + 1..].iter().all(|(_, status)| *status == 1));
                // The whole solution at once is one move.
                let all = rust_play(p, &desc, &[&aux]).unwrap();
                assert_eq!(Ok(&all), c_play(p, &desc, &[&aux]).as_ref());
                assert_eq!(all[1].0, ours.last().unwrap().0);
            }
        }
    }

    #[test]
    fn marks_and_bridges_play_as_in_c() {
        let moves = [
            "L0,0,2,0,1",
            "L0,0,2,0,2",
            "L2,0,0,0,1",
            "N0,0,0,2",
            "M0,0",
            "L0,0,0,2,1",
            "N0,0,0,2",
            "M2,2",
            "M0,0",
            "L0,0,2,0,0",
            "L2,2,2,0,2;N2,2,0,2;M2,4",
            "S",
            "S;L0,2,0,4,1",
            "M2,2;M2,4;M4,0",
        ];
        let ours = rust_play("5x5", SMALL, &moves).unwrap();
        assert_eq!(Ok(&ours), c_play("5x5", SMALL, &moves).as_ref());
        assert_eq!(ours[1].0, "2-3.1\n.....\n4.4..\n.....\n2.2..\n");
        assert_eq!(ours[2].0, "2=3.1\n.....\n4.4..\n.....\n2.2..\n");
        // A bridge can be laid where it is marked that there is none;
        // the two are kept apart.
        let state = played(&played(&game("5x5", SMALL), "N0,0,0,2"), "L0,0,0,2,1");
        assert_eq!(state.grid(0, 1) & (G_LINEV | G_NOLINEV), G_LINEV | G_NOLINEV);
        // A mark on an island marks the squares to its neighbours,
        let marked = played(&game("5x5", SMALL), "M0,0");
        assert_eq!(marked.grid(0, 0) & G_MARK, G_MARK);
        assert_eq!(marked.grid(1, 0) & G_MARK, G_MARKH);
        assert_eq!(marked.grid(0, 1) & G_MARK, G_MARKV);
        assert_eq!(marked.grid(3, 0) & G_MARK, 0);
        // and taking it off clears them, unless the neighbour is marked.
        let both = played(&marked, "M2,0");
        assert_eq!(both.grid(1, 0) & G_MARK, G_MARKH);
        assert_eq!(both.grid(3, 0) & G_MARK, G_MARKH);
        let one = played(&both, "M0,0");
        assert_eq!(one.grid(1, 0) & G_MARK, G_MARKH);
        assert_eq!(one.grid(0, 1) & G_MARK, 0);
        assert_eq!(played(&one, "M2,0").grid.iter().filter(|&&g| g & G_MARK != 0).count(), 0);
    }

    #[test]
    fn bad_moves_are_refused_as_in_c() {
        for mv in [
            "",
            "X",
            "L",
            "L0,0,2,0",
            "L0,0,2,0,3",
            "L0,0,2,0,-1",
            "L0,0,1,0,1",
            "L1,0,2,0,1",
            "L0,0,0,0,1",
            "L0,0,2,2,1",
            "L0,0,5,0,1",
            "L-1,0,2,0,1",
            "L0,0,2,0,1x",
            "L0,0,2,0,1;;",
            "L0,0,2,0,1;",
            "L0,0;2,0,1",
            "L 0, 0,2,0,1",
            "L0,0,2,0,+2",
            "N0,0,2",
            "N0,0,2,0",
            "N0,0,2,0;",
            "N0,0,2,0,1",
            "N0,0,2,2",
            "N0,0,1,0",
            "M",
            "M1,1",
            "M9,9",
            "M0,-1",
            "M0,0x",
            "M0,0;M0,0",
            "S",
            "SS",
            "S;M0,0",
            "S;",
            "s",
            // Islands in line with another between them: taken, by the
            // C and so here, and the bridge goes over the island.
            "L0,0,4,0,1",
            "N0,0,0,4",
        ] {
            assert_eq!(rust_play("5x5", SMALL, &[mv]), c_play("5x5", SMALL, &[mv]), "{mv:?}");
        }
        assert!(Bridges::execute_move(&game("5x5", SMALL), b"L0,0,2,0,3").is_none());
        let over = played(&game("5x5", SMALL), "L0,0,4,0,1");
        assert_eq!(over.grid(2, 0) & (G_ISLAND | G_LINEH), G_ISLAND | G_LINEH);
        // With more bridges allowed, more are taken.
        let big = "b4g4aAa4g4b";
        for mv in ["L2,0,2,2,4", "L2,0,2,2,5", "L2,2,4,2,3"] {
            assert_eq!(rust_play("5x5m4", big, &[mv]), c_play("5x5m4", big, &[mv]), "{mv:?}");
        }
    }

    #[test]
    fn solve_matches_c() {
        for p in ["7x7i30e10m2d0", "10x10i30e10m2d2", "8x8i25e0m1Ld2", "9x6i20e50m4d1", "15x15i30e10m2d1"] {
            let (desc, aux) = rust_desc(p, "solve");
            let ours = rust_solve(p, &desc, &[]).unwrap();
            assert_eq!(Ok(&ours), c_solve(p, &desc, &[]).as_ref(), "{p}");
            // It comes to what the generator had in mind,
            let state = game(p, &desc);
            assert_eq!(after(&state, &ours), after(&state, &aux));
            // and from part of the way there, or from a mistake, it is
            // what is left to change.
            let all = bridges_of(&aux);
            let part = &all[..all.len() / 2];
            let rest = rust_solve(p, &desc, part).unwrap();
            assert_eq!(Ok(&rest), c_solve(p, &desc, part).as_ref(), "{p}");
            assert!(rest.len() < ours.len());
            let mut state = game(p, &desc);
            for mv in part {
                state = played(&state, mv);
            }
            let done = played(&state, &rest);
            assert!(done.completed && done.solved);
            let first = game(p, &desc).islands[0];
            let wrong = [
                format!("M{},{}", first.x, first.y),
                all[0].replace("L", "N").rsplit_once(',').unwrap().0.into(),
            ];
            let wrong: Vec<&str> = wrong.iter().map(String::as_str).collect();
            let fixed = rust_solve(p, &desc, &wrong).unwrap();
            assert_eq!(Ok(&fixed), c_solve(p, &desc, &wrong).as_ref(), "{p}");
            let mut state = game(p, &desc);
            for mv in &wrong {
                state = played(&state, mv);
            }
            let done = played(&state, &fixed);
            assert!(done.completed);
            assert_eq!(Bridges::text_format(&done), after(&game(p, &desc), &aux));
            // With the solution to hand, that is used.
            let state = game(p, &desc);
            let given = Bridges::solve(&state, &state, Some(aux.as_bytes())).unwrap();
            assert_eq!(after(&state, &given), after(&state, &aux));
        }
    }

    #[test]
    fn solve_says_when_it_cannot() {
        // Numbers that cannot be met,
        let none = "1a1g1a1l";
        assert_eq!(
            rust_solve("5x5", none, &[]),
            Err("Game does not have a (non-recursive) solution.".into())
        );
        assert_eq!(rust_solve("5x5", none, &[]), c_solve("5x5", none, &[]));
        // and a board with more than one answer, or none the solver
        // can reason its way to.
        assert_eq!(rust_solve("5x5", SMALL, &[]), c_solve("5x5", SMALL, &[]));
        let big = "b4g4aAa4g4b";
        assert_eq!(rust_solve("5x5m4", big, &[]), c_solve("5x5m4", big, &[]));
        // A solution that is not a move is refused.
        let state = game("5x5", SMALL);
        assert_eq!(
            Bridges::solve(&state, &state, Some(b"S;L0,0,1,1,1")),
            Err(c"Generated aux string is not a valid move (!).")
        );
    }

    #[test]
    fn solver_grades_as_the_generator_asks() {
        // A puzzle is made to need its level and no more: the solver
        // finishes it at that level, and (with more than a few islands)
        // not at the one below.
        for (p, diff) in
            [("10x10i30e10m2d0", 0), ("10x10i30e10m2d1", 1), ("10x10i30e10m2d2", 2), ("12x12m3Ld2", 2)]
        {
            for seed in ["grade0", "grade1", "grade2"] {
                let (desc, aux) = rust_desc(p, seed);
                let state = game(p, &desc);
                let mut at = state.clone();
                assert_eq!(solve_from_scratch(&mut at, diff), 1, "{p} {seed}");
                assert_eq!(Bridges::text_format(&at), after(&state, &aux));
                if diff > 0 && state.islands.len() > MIN_SENSIBLE_ISLANDS as usize {
                    let mut below = state.clone();
                    assert_eq!(solve_from_scratch(&mut below, diff - 1), 0, "{p} {seed}");
                    assert!(!map_check(&mut below));
                }
                // The solver's state is not left on the game it was
                // given.
                let mut again = state.clone();
                assert_eq!(solve_from_scratch(&mut again, 10), 1);
                assert_eq!(Bridges::text_format(&again), after(&state, &aux));
            }
        }
    }

    fn drawstate(state: &State) -> DrawState {
        let wh = (state.w * state.h) as usize;
        DrawState {
            tilesize: 32,
            w: state.w,
            h: state.h,
            grid: vec![0; wh],
            newgrid: vec![0; wh],
            started: false,
            dragging: false,
        }
    }

    /// The middle of a square, at the size of `drawstate`.
    fn mid(x: i32) -> i32 {
        32 + 32 * x
    }

    /// A drag from the middle of one square to that of another.
    fn drag(state: &State, ui: &mut Ui, from: (i32, i32), to: (i32, i32), right: bool) -> Move {
        let ds = drawstate(state);
        let (down, moved, up) = if right {
            (ffi::RIGHT_BUTTON, ffi::RIGHT_DRAG, ffi::RIGHT_RELEASE)
        } else {
            (ffi::LEFT_BUTTON, ffi::LEFT_DRAG, ffi::LEFT_RELEASE)
        };
        assert_eq!(
            Bridges::interpret_move(state, ui, Some(&ds), mid(from.0), mid(from.1), down),
            Move::UiUpdate
        );
        assert_eq!(
            Bridges::interpret_move(state, ui, Some(&ds), mid(to.0), mid(to.1), moved),
            Move::UiUpdate
        );
        Bridges::interpret_move(state, ui, Some(&ds), mid(to.0), mid(to.1), up)
    }

    #[test]
    fn mouse_drags_lay_bridges() {
        let mut state = game("5x5", SMALL);
        let mut ui = Bridges::new_ui(Some(&state));
        // One bridge, then two, then none again.
        for (n, text) in [(1, "2-3.1"), (2, "2=3.1"), (0, "2.3.1")] {
            let mv = drag(&state, &mut ui, (0, 0), (2, 0), false);
            assert_eq!(mv, Move::Make(format!("L0,0,2,0,{n}")));
            assert!(!ui.dragging && ui.dragx_src == -1);
            state = played(&state, &format!("L0,0,2,0,{n}"));
            assert!(Bridges::text_format(&state).starts_with(text));
        }
        // The drag need only set off towards the island: one square
        // down from the corner is enough, and it may wander sideways
        // by less than it has gone down.
        let ds = drawstate(&state);
        let key = |ui: &mut Ui, x, y, b| Bridges::interpret_move(&state, ui, Some(&ds), x, y, b);
        assert_eq!(key(&mut ui, mid(0), mid(0), ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!((ui.dragx_src, ui.dragy_src, ui.dragging), (0, 0, false));
        assert_eq!(key(&mut ui, mid(0) + 20, mid(1), ffi::LEFT_DRAG), Move::UiUpdate);
        assert!(ui.dragging && !ui.drag_is_noline);
        assert_eq!((ui.dragx_dst, ui.dragy_dst, ui.todraw, ui.nlines), (0, 2, G_LINEV, 1));
        // Further across than down, it turns to the island that way,
        assert_eq!(key(&mut ui, mid(0) + 40, mid(1), ffi::LEFT_DRAG), Move::UiUpdate);
        assert_eq!((ui.dragx_dst, ui.dragy_dst, ui.todraw), (2, 0, G_LINEH));
        // and off the side where there is none, to nothing.
        assert_eq!(key(&mut ui, mid(0) - 40, mid(0), ffi::LEFT_DRAG), Move::UiUpdate);
        assert_eq!((ui.dragx_dst, ui.dragy_dst), (-1, -1));
        assert_eq!(key(&mut ui, mid(0) - 40, mid(0), ffi::LEFT_RELEASE), Move::UiUpdate);
        assert!(!ui.dragging && ui.dragx_src == -1);
        // Back on the island it began at, the drag is off, and letting
        // go there marks the island.
        assert_eq!(key(&mut ui, mid(0), mid(0), ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(key(&mut ui, mid(1), mid(0), ffi::LEFT_DRAG), Move::UiUpdate);
        assert_eq!(key(&mut ui, mid(0) + 3, mid(0) - 3, ffi::LEFT_DRAG), Move::UiUpdate);
        assert_eq!((ui.dragx_dst, ui.dragy_dst), (-1, -1));
        // (It still counts as a drag, as in the C, so nothing is
        // marked.)
        assert_eq!(key(&mut ui, mid(0), mid(0), ffi::LEFT_RELEASE), Move::UiUpdate);
        // Towards the edge with no island that way.
        assert_eq!(drag(&state, &mut ui, (4, 0), (4, 3), false), Move::UiUpdate);
        assert_eq!(drag(&state, &mut ui, (2, 4), (4, 4), false), Move::UiUpdate);
    }

    #[test]
    fn mouse_clicks_mark_islands() {
        let state = game("5x5", SMALL);
        let ds = drawstate(&state);
        let mut ui = Bridges::new_ui(Some(&state));
        ui.cur_visible = true;
        let mut key = |state: &State, x, y, b| Bridges::interpret_move(state, &mut ui, Some(&ds), x, y, b);
        assert_eq!(key(&state, mid(2), mid(2), ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(key(&state, mid(2), mid(2), ffi::LEFT_RELEASE), Move::Make("M2,2".into()));
        // The right button does the same.
        assert_eq!(key(&state, mid(2), mid(2), ffi::RIGHT_BUTTON), Move::UiUpdate);
        assert_eq!(key(&state, mid(2), mid(2), ffi::RIGHT_RELEASE), Move::Make("M2,2".into()));
        // Anywhere in the square will do.
        assert_eq!(key(&state, mid(2) - 16, mid(2) + 15, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(key(&state, mid(2) + 15, mid(2) - 16, ffi::LEFT_RELEASE), Move::Make("M2,2".into()));
        // An empty square is nothing to click on, nor is letting go
        // somewhere else, nor a click off the board.
        assert_eq!(key(&state, mid(1), mid(1), ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(key(&state, mid(1), mid(1), ffi::LEFT_RELEASE), Move::UiUpdate);
        assert_eq!(key(&state, mid(2), mid(2), ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(key(&state, mid(2) + 16, mid(2), ffi::LEFT_RELEASE), Move::UiUpdate);
        assert_eq!(key(&state, 3, mid(2), ffi::LEFT_BUTTON), Move::Unused);
        assert_eq!(key(&state, mid(5), mid(2), ffi::LEFT_BUTTON), Move::Unused);
        assert_eq!(key(&state, mid(2), mid(5), ffi::RIGHT_BUTTON), Move::Unused);
        // A marked island cannot be dragged from: its bridges are
        // settled. Letting go on it takes the mark off.
        let marked = played(&state, "M2,2");
        assert_eq!(key(&marked, mid(2), mid(2), ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(key(&marked, mid(2), mid(0), ffi::LEFT_DRAG), Move::UiUpdate);
        assert_eq!(key(&marked, mid(2), mid(0), ffi::LEFT_RELEASE), Move::UiUpdate);
        assert_eq!(key(&marked, mid(2), mid(2), ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(key(&marked, mid(2), mid(2), ffi::LEFT_RELEASE), Move::Make("M2,2".into()));
        // Nor does a drag towards it from a neighbour change anything.
        assert_eq!(key(&marked, mid(2), mid(0), ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(key(&marked, mid(2), mid(1), ffi::LEFT_DRAG), Move::UiUpdate);
        assert_eq!(key(&marked, mid(2), mid(1), ffi::LEFT_RELEASE), Move::UiUpdate);
        // The mouse puts the cursor away.
        assert!(!ui.cur_visible);
    }

    #[test]
    fn right_drags_mark_where_no_bridge_goes() {
        let state = game("5x5", SMALL);
        let mut ui = Bridges::new_ui(Some(&state));
        assert_eq!(drag(&state, &mut ui, (0, 0), (0, 1), true), Move::Make("N0,0,0,2".into()));
        // Where that is marked no bridge can be dragged, but the mark
        // can be dragged off again.
        let none = played(&state, "N0,0,0,2");
        assert_eq!(drag(&none, &mut ui, (0, 0), (0, 1), false), Move::UiUpdate);
        assert_eq!(drag(&none, &mut ui, (0, 2), (0, 1), false), Move::UiUpdate);
        assert_eq!(drag(&none, &mut ui, (0, 2), (0, 1), true), Move::Make("N0,2,0,0".into()));
        // Nor can it be marked where there is a bridge.
        let bridge = played(&state, "L0,0,0,2,1");
        assert_eq!(drag(&bridge, &mut ui, (0, 0), (0, 1), true), Move::UiUpdate);
        // A bridge that would cross another cannot be dragged. (On
        // this board: the 3 in the top row and the 3 in the bottom,
        // across the bridge between the two 2s.)
        let cross = "a3c2b2g3c";
        let state = game("5x4", cross);
        assert_eq!(Bridges::text_format(&state), ".3...\n2..2.\n.....\n.3...\n");
        assert_eq!(drag(&state, &mut ui, (1, 0), (1, 2), false), Move::Make("L1,0,1,3,1".into()));
        let crossed = played(&state, "L0,1,3,1,1");
        assert_eq!(drag(&crossed, &mut ui, (1, 0), (1, 2), false), Move::UiUpdate);
        assert_eq!(drag(&crossed, &mut ui, (1, 0), (1, 2), true), Move::Make("N1,0,1,3".into()));
    }

    #[test]
    fn cursor_keys_go_from_island_to_island() {
        let state = game("5x5", SMALL);
        let ds = drawstate(&state);
        let mut ui = Bridges::new_ui(Some(&state));
        ui.cur_visible = false;
        assert_eq!((ui.cur_x, ui.cur_y), (0, 0));
        assert_eq!(
            Bridges::interpret_move(&state, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_RIGHT),
            Move::UiUpdate
        );
        assert!(ui.cur_visible);
        assert_eq!((ui.cur_x, ui.cur_y), (2, 0));
        for (b, to) in [
            (ffi::CURSOR_DOWN, (2, 2)),
            (ffi::CURSOR_LEFT, (0, 2)),
            (ffi::CURSOR_DOWN, (0, 4)),
            (ffi::CURSOR_RIGHT, (2, 4)),
            // Nothing that way, even to one side within a cone that
            // widens by a square for each square on: it stays.
            (ffi::CURSOR_RIGHT, (2, 4)),
            (ffi::CURSOR_UP, (2, 2)),
            // Nothing straight on, but one in the cone: two on and
            // two up.
            (ffi::CURSOR_RIGHT, (4, 0)),
            (ffi::CURSOR_LEFT, (2, 0)),
            (ffi::CURSOR_UP, (2, 0)),
            (ffi::CURSOR_RIGHT, (4, 0)),
            (ffi::CURSOR_RIGHT, (4, 0)),
            (ffi::CURSOR_UP, (4, 0)),
            (ffi::CURSOR_DOWN, (2, 2)),
        ] {
            assert_eq!(Bridges::interpret_move(&state, &mut ui, Some(&ds), 0, 0, b), Move::UiUpdate);
            assert_eq!((ui.cur_x, ui.cur_y), to, "{b:#x}");
        }
        let ds = drawstate(&state);
        assert_eq!(Bridges::cursor_location(&ui, &ds, &state, &state.params), Some((80, 80, 32, 32)));
        ui.cur_visible = false;
        assert_eq!(Bridges::cursor_location(&ui, &ds, &state, &state.params), None);
    }

    #[test]
    fn number_keys_go_to_the_nearest_island_with_that_number() {
        let state = game("5x5", SMALL);
        let ds = drawstate(&state);
        let mut ui = Bridges::new_ui(Some(&state));
        ui.cur_visible = false;
        let mut key = |c: char| {
            let mv = Bridges::interpret_move(&state, &mut ui, Some(&ds), 0, 0, c as i32);
            (mv, ui.cur_x, ui.cur_y, ui.cur_visible)
        };
        // The first only shows the cursor.
        assert_eq!(key('4'), (Move::UiUpdate, 0, 0, true));
        assert_eq!(key('4'), (Move::UiUpdate, 0, 2, true));
        assert_eq!(key('4'), (Move::UiUpdate, 2, 2, true));
        assert_eq!(key('1'), (Move::UiUpdate, 4, 0, true));
        // Of the 2s, the corner is 16 away (squared), the others 20
        // and 32.
        assert_eq!(key('2'), (Move::UiUpdate, 0, 0, true));
        // Never the one it is on.
        assert_eq!(key('2'), (Move::UiUpdate, 0, 4, true));
        assert_eq!(key('2'), (Move::UiUpdate, 2, 4, true));
        assert_eq!(key('3'), (Move::UiUpdate, 2, 0, true));
        // None other with that number.
        assert_eq!(key('3'), (Move::NoEffect, 2, 0, true));
        for c in ['5', '9', '0', 'a', 'f', 'A', 'F'] {
            assert_eq!(key(c), (Move::NoEffect, 2, 0, true), "{c}");
        }
        // Of two as near, the first in reading order.
        let mut ui = Bridges::new_ui(Some(&state));
        ui.cur_visible = true;
        (ui.cur_x, ui.cur_y) = (0, 2);
        assert_eq!(Bridges::interpret_move(&state, &mut ui, Some(&ds), 0, 0, '2' as i32), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (0, 0));
        // Letters are ten and up; 0 is sixteen.
        let big = game("5x5m4", "b4g4aAa4g4b");
        let mut ui = Bridges::new_ui(Some(&big));
        ui.cur_visible = true;
        for c in ['a', 'A'] {
            (ui.cur_x, ui.cur_y) = (2, 0);
            assert_eq!(Bridges::interpret_move(&big, &mut ui, Some(&ds), 0, 0, c as i32), Move::UiUpdate);
            assert_eq!((ui.cur_x, ui.cur_y), (2, 2));
        }
        let sixteen = game("5x5m4", "b4g4aGa4g4b");
        (ui.cur_x, ui.cur_y) = (2, 0);
        assert_eq!(Bridges::interpret_move(&sixteen, &mut ui, Some(&ds), 0, 0, '0' as i32), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (2, 2));
    }

    #[test]
    fn keyboard_lays_bridges_and_marks() {
        let state = game("5x5", SMALL);
        let ds = drawstate(&state);
        let mut ui = Bridges::new_ui(Some(&state));
        ui.cur_visible = false;
        let label = |ui: &Ui, b: i32| Bridges::current_key_label(ui, &state, b).to_str().unwrap();
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "");
        let key = |ui: &mut Ui, b: i32| Bridges::interpret_move(&state, ui, Some(&ds), 0, 0, b);
        // The first Select only shows the cursor,
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.cur_visible && !ui.dragging);
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "Select");
        assert_eq!(label(&ui, ffi::CURSOR_SELECT2), "Finished");
        assert_eq!(label(&ui, 'x' as i32), "");
        // the next picks the island up,
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.dragging && (ui.dragx_src, ui.dragy_src) == (0, 0));
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "Finished");
        // and an arrow lays a bridge that way, and lets go.
        assert_eq!(key(&mut ui, ffi::CURSOR_RIGHT), Move::Make("L0,0,2,0,1".into()));
        assert!(!ui.dragging && (ui.cur_x, ui.cur_y) == (0, 0));
        // Off the board, nothing; the island is still held.
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(key(&mut ui, ffi::CURSOR_UP), Move::NoEffect);
        assert!(ui.dragging);
        assert_eq!(key(&mut ui, ffi::CURSOR_DOWN), Move::Make("L0,0,0,2,1".into()));
        // Select twice marks the island as finished,
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), Move::Make("M0,0".into()));
        assert!(!ui.dragging);
        // as the other Select does at once, and L.
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT2), Move::Make("M0,0".into()));
        assert_eq!(key(&mut ui, 'l' as i32), Move::Make("M0,0".into()));
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(key(&mut ui, 'L' as i32), Move::Make("M0,0".into()));
        assert!(!ui.dragging);
        // With Ctrl an arrow lays a bridge without Select; with Shift
        // it marks that none goes there.
        assert_eq!(key(&mut ui, ffi::CURSOR_RIGHT | ffi::MOD_CTRL), Move::Make("L0,0,2,0,1".into()));
        assert_eq!(key(&mut ui, ffi::CURSOR_DOWN | ffi::MOD_SHFT), Move::Make("N0,0,0,2".into()));
        assert_eq!(key(&mut ui, ffi::CURSOR_LEFT | ffi::MOD_SHFT), Move::NoEffect);
        ui_cancel_drag(&mut ui);
        // An arrow towards no island lets go and does nothing.
        (ui.cur_x, ui.cur_y) = (4, 0);
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(key(&mut ui, ffi::CURSOR_DOWN), Move::UiUpdate);
        assert!(!ui.dragging);
        // L shows the cursor if it was hidden, and marks all the same.
        ui.cur_visible = false;
        assert_eq!(key(&mut ui, 'l' as i32), Move::Make("M4,0".into()));
        assert!(ui.cur_visible);
        // The bridges already there count: a second, then none.
        let one = played(&state, "L0,0,2,0,1");
        let two = played(&one, "L0,0,2,0,2");
        (ui.cur_x, ui.cur_y) = (0, 0);
        let mv = Bridges::interpret_move(&one, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_RIGHT | ffi::MOD_CTRL);
        assert_eq!(mv, Move::Make("L0,0,2,0,2".into()));
        let mv = Bridges::interpret_move(&two, &mut ui, Some(&ds), 0, 0, ffi::CURSOR_RIGHT | ffi::MOD_CTRL);
        assert_eq!(mv, Move::Make("L0,0,2,0,0".into()));
        // Other keys are not for this game.
        assert_eq!(key(&mut ui, 'x' as i32), Move::Unused);
        assert_eq!(key(&mut ui, ' ' as i32), Move::Unused);
    }

    #[test]
    fn keyboard_play_matches_c() {
        // A whole game by keyboard, on both: the solution's bridges,
        // each laid from its island with Ctrl and an arrow as often as
        // it has bridges.
        for (p, seed) in
            [("7x7i30e10m2d1", "keys0"), ("8x8i25e0m3Ld2", "keys1"), ("10x10i30e10m2d2", "keys2")]
        {
            let mut ours = Session::new(&bridges, Some(p), seed);
            let mut theirs = Session::new(c(), Some(p), seed);
            let (desc, aux) = rust_desc(p, seed);
            let state = game(p, &desc);
            let mut both = |x: i32, y: i32, b: i32| {
                ours.key(x, y, b);
                theirs.key(x, y, b);
            };
            both(0, 0, ffi::CURSOR_SELECT);
            let mut at = (state.islands[0].x, state.islands[0].y);
            for step in bridges_of(&aux) {
                let n: Vec<i32> = step[1..].split(',').map(|v| v.parse().unwrap()).collect();
                let (from, to, count) = ((n[0], n[1]), (n[2], n[3]), n[4]);
                // Walk to the island: by its number, as often as it
                // takes, or failing that by the arrows.
                let target = state.islands[state.island_at(from.0, from.1).unwrap()];
                let digit = char::from_digit(target.count as u32, 17).unwrap();
                let mut ui = Bridges::new_ui(Some(&state));
                ui.cur_visible = true;
                (ui.cur_x, ui.cur_y) = at;
                let ds = drawstate(&state);
                let mut tries = 0;
                while (ui.cur_x, ui.cur_y) != from && tries < 40 {
                    let b = if tries < 20 {
                        digit as i32
                    } else if ui.cur_y != from.1 {
                        if ui.cur_y < from.1 {
                            ffi::CURSOR_DOWN
                        } else {
                            ffi::CURSOR_UP
                        }
                    } else if ui.cur_x < from.0 {
                        ffi::CURSOR_RIGHT
                    } else {
                        ffi::CURSOR_LEFT
                    };
                    Bridges::interpret_move(&state, &mut ui, Some(&ds), 0, 0, b);
                    both(0, 0, b);
                    tries += 1;
                }
                at = (ui.cur_x, ui.cur_y);
                if at != from {
                    // Not reached this way; the bridge is left out, on
                    // both.
                    continue;
                }
                let arrow = if to.0 > from.0 {
                    ffi::CURSOR_RIGHT
                } else if to.0 < from.0 {
                    ffi::CURSOR_LEFT
                } else if to.1 > from.1 {
                    ffi::CURSOR_DOWN
                } else {
                    ffi::CURSOR_UP
                };
                for _ in 0..count {
                    both(0, 0, arrow | ffi::MOD_CTRL);
                }
            }
            both(0, 0, 'g' as i32);
            both(0, 0, 'h' as i32);
            assert_same(&format!("{p} {seed}"), &theirs.transcript(), &ours.transcript());
            assert_eq!(ours.status(), theirs.status());
        }
    }

    #[test]
    fn hints_are_what_the_solver_can_tell_from_here() {
        let p = "10x10i30e10m2d2";
        let (desc, aux) = rust_desc(p, "hint");
        let state = game(p, &desc);
        let ds = drawstate(&state);
        let mut ui = Bridges::new_ui(Some(&state));
        // On a new game, with all the solver has, that is the answer;
        let Move::Make(hint) = Bridges::interpret_move(&state, &mut ui, Some(&ds), 0, 0, 'h' as i32) else {
            panic!("no hint");
        };
        let hinted = played(&state, &hint);
        assert!(hinted.completed && hinted.solved);
        let all = played(&state, &aux);
        assert_eq!(Bridges::text_format(&hinted), Bridges::text_format(&all));
        // the islands it finished are marked on the way.
        assert!(hinted.islands.iter().all(|is| hinted.grid(is.x, is.y) & G_MARK != 0));
        // From a bridge too many it gets as far as it can, and takes
        // nothing away.
        let single = bridges_of(&aux).into_iter().find(|mv| mv.ends_with(",1")).unwrap();
        let wrong = played(&state, &format!("{}2", single.strip_suffix('1').unwrap()));
        let Move::Make(hint) = Bridges::interpret_move(&wrong, &mut ui, Some(&ds), 0, 0, 'H' as i32) else {
            panic!("no hint");
        };
        let after = played(&wrong, &hint);
        assert!(!after.completed);
        for (k, &g) in wrong.grid.iter().enumerate() {
            if g & G_LINE != 0 {
                assert!(after.grid[k] & G_LINE != 0 && after.lines[k] >= wrong.lines[k]);
            }
        }
    }

    #[test]
    fn grid_key_and_preference_show_where_bridges_could_go() {
        let state = game("5x5", SMALL);
        let ds = drawstate(&state);
        let mut ui = Bridges::new_ui(Some(&state));
        assert!(!ui.show_hints);
        let shown = |ui: &Ui| match Bridges::get_prefs(ui).as_slice() {
            [ConfigItem::Boolean { name, kw, value }] => {
                assert_eq!(*name, c"Show possible bridge locations");
                assert_eq!(*kw, Some(c"show-hints"));
                *value
            }
            _ => panic!("one preference"),
        };
        assert!(!shown(&ui));
        assert_eq!(Bridges::interpret_move(&state, &mut ui, Some(&ds), 0, 0, 'g' as i32), Move::UiUpdate);
        assert!(ui.show_hints && shown(&ui));
        assert_eq!(Bridges::interpret_move(&state, &mut ui, Some(&ds), 0, 0, 'G' as i32), Move::UiUpdate);
        assert!(!ui.show_hints && !shown(&ui));
        // A user interface with no game has its preferences all the
        // same.
        assert!(!shown(&Bridges::new_ui(None)));
    }

    #[test]
    fn buttons_are_grid_hint_and_lock() {
        let (keys, arrows) = Bridges::request_keys(&params("7x7"));
        let got: Vec<(Option<&str>, i32, bool)> =
            keys.iter().map(|k| (k.label.as_deref(), k.button, k.needs_arrows)).collect();
        assert_eq!(
            got,
            [
                (Some("Grid"), 'G' as i32, false),
                (Some("Solve from here"), 'H' as i32, false),
                (Some("Lock"), 'L' as i32, true)
            ]
        );
        assert_eq!(arrows, ffi::ANDROID_ARROWS_LEFT_RIGHT);
    }

    #[test]
    fn finishing_flashes_unless_solve_did_it() {
        let p = "7x7i30e10m2d1";
        let (desc, aux) = rust_desc(p, "finish");
        let state = game(p, &desc);
        let all = bridges_of(&aux);
        let mut last = state.clone();
        for mv in &all[..all.len() - 1] {
            last = played(&last, mv);
        }
        assert!(!last.completed && Bridges::status(&last) == 0);
        let done = played(&last, all[all.len() - 1]);
        assert!(done.completed && !done.solved && Bridges::status(&done) == 1);
        let mut ui = Bridges::new_ui(Some(&state));
        assert!(Bridges::flash_length(&last, &done, 1, &mut ui) > 0.0);
        assert_eq!(Bridges::flash_length(&done, &done, 1, &mut ui), 0.0);
        assert_eq!(Bridges::flash_length(&state, &last, 1, &mut ui), 0.0);
        assert_eq!(Bridges::anim_length(&last, &done, 1, &mut ui), 0.0);
        assert!(Bridges::changed_state(&mut ui, Some(&last), &done));
        assert!(!Bridges::changed_state(&mut ui, Some(&done), &done));
        assert!(!Bridges::changed_state(&mut ui, None, &done));
        let solved = played(&state, &aux);
        assert!(solved.completed && solved.solved);
        assert_eq!(Bridges::flash_length(&state, &solved, 1, &mut ui), 0.0);
        assert!(!Bridges::changed_state(&mut ui, Some(&state), &solved));
        // Once finished it stays so, whatever is undone on it.
        let undone = played(&done, &format!("{},0", all[0].rsplit_once(',').unwrap().0));
        assert!(undone.completed);
    }

    #[test]
    fn a_wrong_answer_is_not_finished() {
        // Every island with its number, in two groups: not done.
        let two = "2a2l2a2g";
        let state = game("5x5", two);
        assert_eq!(Bridges::text_format(&state), "2.2..\n.....\n.....\n2.2..\n.....\n");
        let apart = played(&state, "L0,0,2,0,2;L0,3,2,3,2");
        assert!(!apart.completed);
        let joined = played(&state, "L0,0,2,0,1;L0,3,2,3,1;L0,0,0,3,1;L2,0,2,3,1");
        assert!(joined.completed);
        assert_eq!(
            rust_play("5x5", two, &["L0,0,2,0,2;L0,3,2,3,2"]),
            c_play("5x5", two, &["L0,0,2,0,2;L0,3,2,3,2"])
        );
        // That answer is a loop: where loops are not allowed it is not
        // one.
        let ring = "L0,0,2,0,1;L0,3,2,3,1;L0,0,0,3,1;L2,0,2,3,1";
        assert!(!played(&game("5x5L", two), ring).completed);
        assert_eq!(rust_play("5x5L", two, &[ring]), c_play("5x5L", two, &[ring]));
        assert_eq!(rust_play("5x5", two, &[ring]), c_play("5x5", two, &[ring]));
    }

    #[test]
    fn single_bridges_at_medium_are_made_as_easy() {
        // With single bridges and loops allowed Medium has nothing
        // over Easy, and the C never finds a puzzle that needs it.
        for p in ["4x4i30e10m1d1", "7x7i30e10m1d1", "10x10i30e10m1d1", "15x15i30e10m1d1"] {
            for seed in ["single0", "single1"] {
                let (desc, aux) = with_original_generators(false, || rust_desc(p, seed));
                let state = game(p, &desc);
                assert!(state.islands.len() > MIN_SENSIBLE_ISLANDS as usize);
                for diff in [0, 1] {
                    let mut at = state.clone();
                    assert_eq!(solve_from_scratch(&mut at, diff), 1, "{p} {seed}");
                    assert_eq!(Bridges::text_format(&at), after(&state, &aux));
                }
                // It is the puzzle the C makes at Easy from that seed.
                assert_eq!(desc, c_desc(&p.replace("d1", "d0"), seed).0);
            }
        }
        // The level below is the same one only there.
        for (p, same) in [
            ("7x7m1d1", true),
            ("7x7m1Ld1", false),
            ("7x7m1d2", false),
            ("7x7m2d1", false),
            ("7x7m1d0", false),
        ] {
            assert_eq!(!level_below_differs(&params(p)), same, "{p}");
        }
        // Where a board is too small for the C to mind, it is the C's.
        let p = "3x3i30e10m1d1";
        assert_eq!(rust_desc(p, "single"), c_desc(p, "single"));
    }

    /// A large board made the new way, checked for all that is asked
    /// of it; the share of its squares that are islands, in percent.
    fn check_large(p: &str, seed: &str) -> i32 {
        let pr = params(p);
        let (desc, aux) = with_original_generators(false, || rust_desc(p, seed));
        let state = game(p, &desc);
        // The solver finishes it at the level asked for, so it has one
        // answer, which is the one that goes with it,
        let mut at = state.clone();
        assert_eq!(solve_from_scratch(&mut at, pr.difficulty), 1, "{p} {seed}");
        assert_eq!(Bridges::text_format(&at), after(&state, &aux), "{p} {seed}");
        // and not at the level below.
        if pr.difficulty > 0 && level_below_differs(&pr) {
            let mut below = state.clone();
            assert_eq!(solve_from_scratch(&mut below, pr.difficulty - 1), 0, "{p} {seed}");
        }
        let mut done = played(&state, &aux);
        assert!(done.completed, "{p} {seed}");
        // No more bridges than may be, no loops where none may be, and
        // an island on every side.
        assert!(done.lines.iter().all(|&n| n as i32 <= pr.maxb));
        if !pr.allowloops {
            assert!(!map_hasloops(&mut done, false), "{p} {seed}");
        }
        assert!(state.islands.iter().any(|is| is.x == 0) && state.islands.iter().any(|is| is.x == pr.w - 1));
        assert!(state.islands.iter().any(|is| is.y == 0) && state.islands.iter().any(|is| is.y == pr.h - 1));
        state.islands.len() as i32 * 100 / (pr.w * pr.h)
    }

    #[test]
    fn large_boards_are_made_at_the_difficulty_asked_for() {
        // (With how full each is at the least: the C's way leaves
        // boards of these sizes a twentieth islands or less, and a
        // long expansion makes for fewer islands either way.)
        for (p, seeds, least) in [
            ("45x45i30e10m2d2", 2, 10),
            ("60x60i30e10m2d0", 1, 10),
            ("60x60i30e10m2d1", 1, 10),
            ("50x35i30e10m2Ld2", 2, 10),
            ("45x45i30e10m1d1", 2, 10),
            ("45x45i30e10m1Ld2", 2, 8),
            ("31x31i30e10m4d2", 2, 10),
            ("40x30i30e10m3Ld1", 2, 10),
            ("90x20i30e50m2d1", 2, 6),
        ] {
            for seed in 0..seeds {
                let share = check_large(p, &format!("large{seed}"));
                assert!(share >= least, "{p} {seed}: {share}%");
            }
        }
        // No more islands than asked for.
        for seed in ["few0", "few1"] {
            assert_eq!(check_large("60x60i5e10m2d1", seed), 5);
        }
    }

    #[test]
    fn large_boards_are_not_the_c_s() {
        // Over the limit the two ways part; at it and under they are
        // one.
        for (p, same) in [
            ("40x40i30e10m1d0", true),
            ("41x41i30e10m1d0", false),
            ("30x30i30e10m3d0", true),
            ("31x30i30e10m3d0", false),
        ] {
            let ours = with_original_generators(false, || rust_desc(p, "limit"));
            assert_eq!(ours == c_desc(p, "limit"), same, "{p}");
        }
    }

    #[test]
    fn original_generators_make_large_boards_the_c_s_way() {
        for p in ["41x41i30e10m1d0", "45x40i30e10m2d2", "31x30i30e10m3d0"] {
            let ours = with_original_generators(true, || rust_desc(p, "original"));
            assert_eq!(ours, c_desc(p, "original"), "{p}");
        }
        // Small boards are the C's either way.
        let p = "10x10i30e10m2d2";
        assert_eq!(with_original_generators(true, || rust_desc(p, "original")), c_desc(p, "original"));
        assert_eq!(with_original_generators(false, || rust_desc(p, "original")), c_desc(p, "original"));
    }

    #[test]
    fn large_boards_play_as_in_c() {
        // A board the C did not make is one it can still read, play and
        // solve.
        let p = "45x45i30e10m2d1";
        let (desc, aux) = with_original_generators(false, || rust_desc(p, "play"));
        assert_eq!(c_validate_desc(p, desc.as_bytes()), None);
        let ours = rust_play(p, &desc, &[&aux]).unwrap();
        assert_eq!(Ok(&ours), c_play(p, &desc, &[&aux]).as_ref());
        assert_eq!(ours[1].1, 1);
        let solved = rust_solve(p, &desc, &[]).unwrap();
        assert_eq!(c_solve(p, &desc, &[]), Ok(solved.clone()));
        assert_eq!(after(&game(p, &desc), &solved), ours[1].0);
    }
}
