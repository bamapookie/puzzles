//! Galaxies: divide the grid into regions, each with one dot at its
//! centre and the same when turned half way round it (Nikoli's Tentai
//! Show).
//!
//! Ported from `galaxies.c` in Simon Tatham's Portable Puzzle
//! Collection, by James Harvey.

use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{move_cursor, Blitter, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::sys;
use crate::util::{self, atoi, digits, scan_int};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::{c_ulong, CStr};
use core::fmt::Write;

const COL_BACKGROUND: i32 = 0;
const COL_WHITEBG: i32 = 1;
const COL_BLACKBG: i32 = 2;
const COL_WHITEDOT: i32 = 3;
const COL_BLACKDOT: i32 = 4;
const COL_GRID: i32 = 5;
const COL_EDGE: i32 = 6;
const COL_ARROW: i32 = 7;
const COL_CURSOR: i32 = 8;
const NCOLOURS: usize = 9;

const DIFF_NORMAL: i32 = 0;
const DIFF_UNREASONABLE: i32 = 1;
const DIFF_IMPOSSIBLE: i32 = 2;
const DIFF_AMBIGUOUS: i32 = 3;
const DIFF_UNFINISHED: i32 = 4;
const DIFFCHARS: &[u8] = b"nu";
const DIFFNAMES: [&str; 2] = ["Normal", "Unreasonable"];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Params {
    /// The size of the board as the player sees it.
    w: i32,
    h: i32,
    diff: i32,
}

/// What a place on the doubled grid is: the middle of a square, the
/// middle of an edge between two, or a corner.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Tile,
    Edge,
    Vertex,
}

/// There is a dot here.
const F_DOT: u32 = 1;
/// The edge is drawn.
const F_EDGE_SET: u32 = 2;
/// The tile belongs to a dot.
const F_TILE_ASSOC: u32 = 4;
/// The dot is black (never so in a generated game).
const F_DOT_BLACK: u32 = 8;
// For the solver.
const F_MARK: u32 = 16;
const F_REACHABLE: u32 = 32;
const F_MULTIPLE: u32 = 128;
/// The dot's tiles are not to be changed.
const F_DOT_HOLD: u32 = 256;

/// A place on the doubled grid.
#[derive(Clone, Copy, Default)]
struct Space {
    flags: u32,
    /// The dot a tile belongs to, if `F_TILE_ASSOC`. (Left as it was
    /// when the flag is cleared by anything but `remove_assoc`, and
    /// read in a few places all the same, as in the C.)
    dotx: i32,
    doty: i32,
    /// How many tiles belong to this dot, if `F_DOT`.
    nassoc: i32,
}

pub struct State {
    w: i32,
    h: i32,
    /// The size of the doubled grid: one place for each square, edge
    /// and corner.
    sx: i32,
    sy: i32,
    grid: Vec<Space>,
    completed: bool,
    used_solve: bool,
    /// Where the dots are, in the order of the grid. (Brought up to
    /// date by `update_dots` and by copying the state, as in the C.)
    dots: Vec<usize>,
}

impl Clone for State {
    fn clone(&self) -> State {
        let mut ret = State {
            w: self.w,
            h: self.h,
            sx: self.sx,
            sy: self.sy,
            grid: self.grid.clone(),
            completed: self.completed,
            used_solve: self.used_solve,
            dots: Vec::new(),
        };
        ret.update_dots();
        ret
    }
}

impl State {
    fn blank(w: i32, h: i32) -> State {
        let (sx, sy) = (w * 2 + 1, h * 2 + 1);
        let mut state = State {
            w,
            h,
            sx,
            sy,
            grid: vec![Space::default(); (sx * sy) as usize],
            completed: false,
            used_solve: false,
            dots: Vec::new(),
        };
        for x in 0..sx {
            for y in 0..sy {
                if state.kind(x, y) == Kind::Edge && (x == 0 || y == 0 || x == sx - 1 || y == sy - 1) {
                    let i = state.at(x, y);
                    state.grid[i].flags |= F_EDGE_SET;
                }
            }
        }
        state
    }

    fn at(&self, x: i32, y: i32) -> usize {
        (y * self.sx + x) as usize
    }

    fn xy(&self, i: usize) -> (i32, i32) {
        (i as i32 % self.sx, i as i32 / self.sx)
    }

    fn sp(&self, x: i32, y: i32) -> &Space {
        &self.grid[self.at(x, y)]
    }

    fn kind(&self, x: i32, y: i32) -> Kind {
        if x % 2 == 0 && y % 2 == 0 {
            Kind::Vertex
        } else if x % 2 == 0 || y % 2 == 0 {
            Kind::Edge
        } else {
            Kind::Tile
        }
    }

    fn kind_of(&self, i: usize) -> Kind {
        let (x, y) = self.xy(i);
        self.kind(x, y)
    }

    fn ingrid(&self, x: i32, y: i32) -> bool {
        x >= 0 && y >= 0 && x < self.sx && y < self.sy
    }

    /// Inside the outline of the board.
    fn inui(&self, x: i32, y: i32) -> bool {
        x > 0 && y > 0 && x < self.sx - 1 && y < self.sy - 1
    }

    fn update_dots(&mut self) {
        self.dots = (0..self.grid.len()).filter(|&i| self.grid[i].flags & F_DOT != 0).collect();
    }

    /// Takes everything off the board but its outline (and, unless
    /// `cleardots`, its dots).
    fn clear(&mut self, cleardots: bool) {
        for x in 1..self.sx - 1 {
            for y in 1..self.sy - 1 {
                let i = self.at(x, y);
                if cleardots {
                    self.grid[i].flags = 0;
                } else {
                    self.grid[i].flags &= F_DOT | F_DOT_BLACK;
                }
            }
        }
        if cleardots {
            self.update_dots();
        }
    }
}

// ----------------------------------------------------------------------
// Dots and the tiles that belong to them.

fn add_dot(state: &mut State, i: usize) {
    assert!(state.grid[i].flags & F_DOT == 0);
    state.grid[i].flags |= F_DOT;
    state.grid[i].nassoc = 0;
}

fn remove_dot(state: &mut State, i: usize) {
    assert!(state.grid[i].flags & F_DOT != 0);
    state.grid[i].flags &= !F_DOT;
}

fn remove_assoc(state: &mut State, tile: usize) {
    if state.grid[tile].flags & F_TILE_ASSOC != 0 {
        let dot = state.at(state.grid[tile].dotx, state.grid[tile].doty);
        state.grid[dot].nassoc -= 1;
        let t = &mut state.grid[tile];
        t.flags &= !F_TILE_ASSOC;
        t.dotx = -1;
        t.doty = -1;
    }
}

fn remove_assoc_with_opposite(state: &mut State, tile: usize) {
    if state.grid[tile].flags & F_TILE_ASSOC == 0 {
        return;
    }
    let opposite = tile_opposite(state, tile);
    remove_assoc(state, tile);
    if let Some(opposite) = opposite {
        if opposite != tile {
            remove_assoc(state, opposite);
        }
    }
}

fn add_assoc(state: &mut State, tile: usize, dot: usize) {
    remove_assoc(state, tile);
    let (dx, dy) = state.xy(dot);
    let t = &mut state.grid[tile];
    t.flags |= F_TILE_ASSOC;
    t.dotx = dx;
    t.doty = dy;
    state.grid[dot].nassoc += 1;
}

/// Whether a tile and the one opposite may be given to a dot by the
/// player: both squares clear of dots, and neither in a region that
/// is already finished.
fn ok_to_add_assoc_with_opposite_internal(state: &State, tile: usize, opposite: Option<usize>) -> bool {
    if state.kind_of(tile) != Kind::Tile || state.grid[tile].flags & F_DOT != 0 {
        return false;
    }
    let Some(opposite) = opposite else { return false };
    if state.grid[opposite].flags & F_DOT != 0 {
        return false;
    }

    let mut colours = vec![0; (state.w * state.h) as usize];
    check_complete(state, Some(&mut colours));
    let square = |i: usize| {
        let (x, y) = state.xy(i);
        ((y - 1) / 2 * state.w + (x - 1) / 2) as usize
    };
    colours[square(tile)] == 0 && colours[square(opposite)] == 0
}

fn ok_to_add_assoc_with_opposite(state: &State, tile: usize, dot: usize) -> bool {
    let opposite = space_opposite_dot(state, tile, dot);
    ok_to_add_assoc_with_opposite_internal(state, tile, opposite)
}

fn add_assoc_with_opposite(state: &mut State, tile: usize, dot: usize) {
    let opposite = space_opposite_dot(state, tile, dot);
    if let Some(opp) = opposite {
        if ok_to_add_assoc_with_opposite_internal(state, tile, opposite) {
            remove_assoc_with_opposite(state, tile);
            add_assoc(state, tile, dot);
            remove_assoc_with_opposite(state, opp);
            add_assoc(state, opp, dot);
        }
    }
}

fn is_vertical_edge(x: i32) -> bool {
    x % 2 == 0
}

/// The place opposite another across a dot, if it is on the grid.
fn space_opposite_dot(state: &State, sp: usize, dot: usize) -> Option<usize> {
    let (x, y) = state.xy(sp);
    let (dx, dy) = state.xy(dot);
    let (tx, ty) = (dx - (x - dx), dy - (y - dy));
    if !state.ingrid(tx, ty) {
        return None;
    }
    assert!(state.kind(tx, ty) == state.kind(x, y));
    Some(state.at(tx, ty))
}

/// The tile opposite a tile across the dot it belongs to.
fn tile_opposite(state: &State, sp: usize) -> Option<usize> {
    let s = &state.grid[sp];
    assert!(s.flags & F_TILE_ASSOC != 0);
    space_opposite_dot(state, sp, state.at(s.dotx, s.doty))
}

/// Whether a tile could belong to a dot as far as the tile opposite
/// goes.
fn dotfortile(state: &State, tile: usize, dot: usize) -> bool {
    let Some(opp) = space_opposite_dot(state, tile, dot) else { return false };
    let (dx, dy) = state.xy(dot);
    let o = &state.grid[opp];
    !(o.flags & F_TILE_ASSOC != 0 && (o.dotx != dx || o.doty != dy))
}

/// The places one and two steps from a place, left, right, up and
/// down.
fn adjacencies(state: &State, sp: usize) -> ([Option<usize>; 4], [Option<usize>; 4]) {
    const DXS: [i32; 4] = [-1, 1, 0, 0];
    const DYS: [i32; 4] = [0, 0, -1, 1];
    let (sx, sy) = state.xy(sp);
    let (mut a1s, mut a2s) = ([None; 4], [None; 4]);
    for n in 0..4 {
        let (x, y) = (sx + DXS[n], sy + DYS[n]);
        if state.ingrid(x, y) {
            a1s[n] = Some(state.at(x, y));
            let (x, y) = (x + DXS[n], y + DYS[n]);
            if state.ingrid(x, y) {
                a2s[n] = Some(state.at(x, y));
            }
        }
    }
    (a1s, a2s)
}

/// Whether the edges round a tile are not those its dot calls for: an
/// edge wherever the tile next door has another dot or none. With
/// `mark`, makes them so.
fn outline_tile_fordot(state: &mut State, tile: usize, mark: bool) -> bool {
    assert!(state.kind_of(tile) == Kind::Tile);
    let (eadj, tadj) = adjacencies(state, tile);
    let mut didsth = false;
    for i in 0..4 {
        let Some(e) = eadj[i] else { continue };
        let edge = state.grid[e].flags & F_EDGE_SET != 0;
        let same = match tadj[i] {
            Some(t) => {
                let (tile, t) = (&state.grid[tile], &state.grid[t]);
                if tile.flags & F_TILE_ASSOC == 0 {
                    t.flags & F_TILE_ASSOC == 0
                } else {
                    t.flags & F_TILE_ASSOC != 0 && tile.dotx == t.dotx && tile.doty == t.doty
                }
            }
            None => false,
        };
        if !edge && !same {
            if mark {
                state.grid[e].flags |= F_EDGE_SET;
            }
            didsth = true;
        } else if edge && same {
            if mark {
                state.grid[e].flags &= !F_EDGE_SET;
            }
            didsth = true;
        }
    }
    didsth
}

/// The tiles on the two sides of an edge.
fn tiles_from_edge(state: &State, sp: usize) -> [Option<usize>; 2] {
    let (x, y) = state.xy(sp);
    let (xs, ys) = if is_vertical_edge(x) { ([x - 1, x + 1], [y, y]) } else { ([x, x], [y - 1, y + 1]) };
    [0, 1].map(|n| state.ingrid(xs[n], ys[n]).then(|| state.at(xs[n], ys[n])))
}

/// The move that turns one state into another: for Solve, with its
/// `S` and with tiles given to dots one at a time (`a`); otherwise as
/// the player gives them (`A`).
fn diff_game(src: &State, dest: &State, issolve: bool) -> String {
    assert!(src.sx == dest.sx && src.sy == dest.sy);
    let mut mv = String::new();
    let mut sep = "";
    let achar = if issolve { 'a' } else { 'A' };
    if issolve {
        mv.push('S');
        sep = ";";
    }
    for x in 0..src.sx {
        for y in 0..src.sy {
            let (sps, spd) = (src.sp(x, y), dest.sp(x, y));
            let before = mv.len();
            match src.kind(x, y) {
                Kind::Tile => {
                    let (sa, da) = (sps.flags & F_TILE_ASSOC != 0, spd.flags & F_TILE_ASSOC != 0);
                    if sa && da {
                        if sps.dotx != spd.dotx || sps.doty != spd.doty {
                            let _ = write!(mv, "{sep}{achar}{x},{y},{},{}", spd.dotx, spd.doty);
                        }
                    } else if sa {
                        let _ = write!(mv, "{sep}U{x},{y}");
                    } else if da {
                        let _ = write!(mv, "{sep}{achar}{x},{y},{},{}", spd.dotx, spd.doty);
                    }
                }
                Kind::Edge => {
                    if sps.flags & F_EDGE_SET != spd.flags & F_EDGE_SET {
                        let _ = write!(mv, "{sep}E{x},{y}");
                    }
                }
                Kind::Vertex => {}
            }
            if mv.len() != before {
                sep = ";";
            }
        }
    }
    mv
}

/// Whether a dot could go here: no other dot too near, no edge
/// through it, and (unless `allow_assoc`) no tile under it that
/// belongs to a dot.
fn dot_is_possible(state: &State, sp: usize, allow_assoc: bool) -> bool {
    let (x, y) = state.xy(sp);
    let (bx, by) = match state.kind(x, y) {
        Kind::Tile => (1, 1),
        Kind::Edge => {
            if is_vertical_edge(x) {
                (2, 1)
            } else {
                (1, 2)
            }
        }
        Kind::Vertex => (2, 2),
    };

    for dx in -bx..=bx {
        for dy in -by..=by {
            if !state.ingrid(x + dx, y + dy) {
                continue;
            }
            let adj = state.sp(x + dx, y + dy);
            if !allow_assoc && adj.flags & F_TILE_ASSOC != 0 {
                return false;
            }
            if (dx != 0 || dy != 0) && adj.flags & F_DOT != 0 {
                return false;
            }
            // No edges inside the rectangle (those on its border do
            // not matter).
            if dx.abs() < bx && dy.abs() < by && adj.flags & F_EDGE_SET != 0 {
                return false;
            }
        }
    }
    true
}

/// A description: for each dot a letter for the places since the last
/// one (`a` for none to `y` for 24, capitals for a black dot), with
/// `z` for 25 places and no dot.
fn encode_game(state: &State) -> String {
    let mut desc = String::new();
    let mut run = 0;
    for y in 1..state.sy - 1 {
        for x in 1..state.sx - 1 {
            let f = state.sp(x, y).flags;
            if f & F_DOT == 0 {
                run += 1;
            } else {
                while run > 24 {
                    desc.push('z');
                    run -= 25;
                }
                desc.push(((if f & F_DOT_BLACK != 0 { b'A' } else { b'a' }) + run as u8) as char);
                run = 0;
            }
        }
    }
    desc
}

// ----------------------------------------------------------------------
// New games.

/// Calls `cb` on every other place of every other row from a starting
/// corner: 1 if any call made progress, -1 if any found the position
/// impossible (at once, if `quits`).
fn foreach_sub(
    state: &mut State,
    quits: bool,
    startx: i32,
    starty: i32,
    cb: &mut dyn FnMut(&mut State, usize) -> i32,
) -> i32 {
    let (mut progress, mut impossible) = (false, false);
    let mut y = starty;
    while y < state.sy {
        let mut x = startx;
        while x < state.sx {
            let sp = state.at(x, y);
            match cb(state, sp) {
                -1 => {
                    if quits {
                        return -1;
                    }
                    impossible = true;
                }
                1 => progress = true,
                _ => {}
            }
            x += 2;
        }
        y += 2;
    }
    if impossible {
        -1
    } else {
        progress as i32
    }
}

fn foreach_tile(state: &mut State, quits: bool, cb: &mut dyn FnMut(&mut State, usize) -> i32) -> i32 {
    foreach_sub(state, quits, 1, 1, cb)
}

fn foreach_edge(state: &mut State, quits: bool, cb: &mut dyn FnMut(&mut State, usize) -> i32) -> i32 {
    let ret1 = foreach_sub(state, quits, 0, 1, cb);
    let ret2 = foreach_sub(state, quits, 1, 0, cb);
    if ret1 == -1 || ret2 == -1 {
        -1
    } else {
        (ret1 != 0 || ret2 != 0) as i32
    }
}

/// For a tile of the old dot, whether it could belong to the new one
/// (`check`), or the giving of it and its opposite to the new one.
fn movedot(state: &mut State, tile: usize, olddot: usize, newdot: usize, check: bool) -> i32 {
    assert!(state.kind_of(tile) == Kind::Tile);
    let (ox, oy) = state.xy(olddot);
    let t = &state.grid[tile];
    if t.flags & F_TILE_ASSOC == 0 || t.dotx != ox || t.doty != oy {
        return 0;
    }
    let newopp = space_opposite_dot(state, tile, newdot);

    if check {
        // The tile opposite across the new dot must be empty or
        // belong to the old one too.
        let Some(newopp) = newopp else { return -1 };
        let o = &state.grid[newopp];
        if o.flags & F_TILE_ASSOC != 0 && (o.dotx != ox || o.doty != oy) {
            return -1;
        }
        0
    } else {
        let newopp = newopp.expect("an opposite tile");
        add_assoc(state, tile, newdot);
        add_assoc(state, newopp, newdot);
        1
    }
}

/// Gives some tiles to a dot: with their opposites as the dot stands,
/// if those are free, or else by moving the dot to the centre of what
/// it would then have, if everything is still symmetrical there.
fn dot_expand_or_move(state: &mut State, dot: usize, toadd: &[usize]) -> bool {
    assert!(state.grid[dot].flags & F_DOT != 0);

    let free = |state: &State, t: usize| {
        space_opposite_dot(state, t, dot).filter(|&opp| state.grid[opp].flags & F_TILE_ASSOC == 0)
    };
    if toadd.iter().all(|&t| free(state, t).is_some()) {
        for &t in toadd {
            let opp = space_opposite_dot(state, t, dot).expect("an opposite tile");
            add_assoc(state, t, dot);
            add_assoc(state, opp, dot);
        }
        return true;
    }

    // Otherwise the centre of gravity of the dot's tiles with the new
    // ones, which must be a place on the grid.
    let (dotx, doty) = state.xy(dot);
    let nassoc = state.grid[dot].nassoc;
    let nnew = nassoc + toadd.len() as i32;
    let (mut cx, mut cy) = (dotx * nassoc, doty * nassoc);
    for &t in toadd {
        let (x, y) = state.xy(t);
        cx += x;
        cy += y;
    }
    if cx % nnew != 0 || cy % nnew != 0 {
        return false;
    }
    let newdot = state.at(cx / nnew, cy / nnew);

    // Every tile of the old dot needs a good opposite across the new,
    if foreach_tile(state, true, &mut |state, tile| movedot(state, tile, dot, newdot, true)) == -1 {
        return false;
    }
    // and so does each tile being added.
    for &t in toadd {
        let ok = space_opposite_dot(state, t, newdot).is_some_and(|opp| {
            let o = &state.grid[opp];
            !(o.flags & F_TILE_ASSOC != 0 && (o.dotx != dotx || o.doty != doty))
        });
        if !ok {
            return false;
        }
    }

    // The new tiles go to the old dot, so that the move takes them
    // and their opposites with the rest.
    for &t in toadd {
        add_assoc(state, t, dot);
    }
    remove_dot(state, dot);
    add_dot(state, newdot);

    let ret = foreach_tile(state, false, &mut |state, tile| movedot(state, tile, dot, newdot, false));
    assert!(ret == 1);
    true
}

/// Tries to give a block of one, two or four free tiles to a dot next
/// to it.
fn generate_try_block(
    state: &mut State,
    rs: &mut RandomState,
    maxsz: i32,
    (x1, y1): (i32, i32),
    (x2, y2): (i32, i32),
) -> bool {
    if !state.ingrid(x1, y1) || !state.ingrid(x2, y2) {
        return false;
    }

    let mut toadd = Vec::with_capacity(4);
    let mut x = x1;
    while x <= x2 {
        let mut y = y1;
        while y <= y2 {
            let sp = state.at(x, y);
            assert!(state.kind(x, y) == Kind::Tile);
            if state.grid[sp].flags & F_TILE_ASSOC != 0 {
                return false;
            }
            toadd.push(sp);
            y += 2;
        }
        x += 2;
    }

    // The tiles outside the block, in a random order.
    let mut outside = Vec::with_capacity(8);
    let mut add = |x: i32, y: i32| {
        if state.ingrid(x, y) {
            outside.push(state.at(x, y));
        }
    };
    let mut x = x1;
    while x <= x2 {
        add(x, y1 - 2);
        add(x, y2 + 2);
        x += 2;
    }
    let mut y = y1;
    while y <= y2 {
        add(x1 - 2, y);
        add(x2 + 2, y);
        y += 2;
    }
    rs.shuffle(&mut outside);

    for &out in &outside {
        let o = &state.grid[out];
        if o.flags & F_TILE_ASSOC == 0 {
            continue;
        }
        let dot = state.at(o.dotx, o.doty);
        if state.grid[dot].nassoc >= maxsz {
            continue;
        }
        if dot_expand_or_move(state, dot, &toadd) {
            return true;
        }
    }
    false
}

/// Goes over every place of the board in a random order, growing a
/// region into it where one will, and putting a dot there where one
/// may go.
fn generate_pass(state: &mut State, rs: &mut RandomState, scratch: &mut [i32], maxsz: i32) {
    let sz = (state.sx * state.sy) as usize;
    for (i, s) in scratch.iter_mut().enumerate() {
        *s = i as i32;
    }
    rs.shuffle(scratch);

    for i in 0..sz {
        let sp = scratch[i] as usize;
        let (x, y) = state.xy(sp);
        let kind = state.kind(x, y);
        let (mut x1, mut y1, mut x2, mut y2) = (x, y, x, y);

        if kind == Kind::Edge {
            if is_vertical_edge(x) {
                x1 -= 1;
                x2 += 1;
            } else {
                y1 -= 1;
                y2 += 1;
            }
        }
        // (Growing from corners makes for too many large regions.)
        if kind != Kind::Vertex && generate_try_block(state, rs, maxsz, (x1, y1), (x2, y2)) {
            continue;
        }

        if kind == Kind::Edge && i % 2 != 0 {
            continue; // half the edges are left out
        }

        if dot_is_possible(state, sp, false) {
            add_dot(state, sp);
            let ret = solver_obvious_dot(state, sp);
            assert!(ret != -1);
        }
    }
}

/// How often several layouts are made, to keep the one with the most
/// inward corners: regions that are not all rectangles are what make
/// the puzzle interesting, but they are not required, so that a player
/// cannot count on them.
const GENERATE_TRIES: i32 = 10;

fn is_wiggle(state: &State, x: i32, y: i32, dx: i32, dy: i32) -> bool {
    let (x1, y1) = (x + 2 * dx, y + 2 * dy);
    let (x2, y2) = (x - 2 * dy, y + 2 * dx);
    if !state.ingrid(x1, y1) || !state.ingrid(x2, y2) {
        return false;
    }
    let (t, t1, t2) = (state.sp(x, y), state.sp(x1, y1), state.sp(x2, y2));
    t1.dotx == t2.dotx && t1.doty == t2.doty && !(t1.dotx == t.dotx && t1.doty == t.doty)
}

fn measure_wiggliness(state: &State) -> i32 {
    let mut nwiggles = 0;
    let mut y = 1;
    while y < state.sy {
        let mut x = 1;
        while x < state.sx {
            // (So the bottom row is not looked at from, as in the C.)
            if y + 2 < state.sy {
                nwiggles += is_wiggle(state, x, y, 0, 1) as i32;
                nwiggles += is_wiggle(state, x, y, 0, -1) as i32;
                nwiggles += is_wiggle(state, x, y, 1, 0) as i32;
                nwiggles += is_wiggle(state, x, y, -1, 0) as i32;
            }
            x += 2;
        }
        y += 2;
    }
    nwiggles
}

/// No region larger than about twice the square root of the area.
fn max_region(state: &State) -> i32 {
    unsafe { sys::sqrt((state.w * state.h) as f64) as i32 * 2 }
}

/// The layout with the most inward corners of several.
fn generate_layout(state: &mut State, rs: &mut RandomState, scratch: &mut [i32], maxsz: i32) {
    let mut best_wiggliness = -1;
    let mut best: Option<State> = None;
    for _ in 0..GENERATE_TRIES {
        loop {
            state.clear(true);
            generate_pass(state, rs, scratch, maxsz);
            state.update_dots();
            if state.dots.len() != 1 {
                break;
            }
        }
        let this_wiggliness = measure_wiggliness(state);
        if this_wiggliness > best_wiggliness {
            best_wiggliness = this_wiggliness;
            best = Some(state.clone());
        }
    }
    *state = best.expect("a layout");
}

/// Draws the edges around every region.
fn outline(state: &mut State) {
    for i in 0..state.grid.len() {
        if state.kind_of(i) == Kind::Tile {
            outline_tile_fordot(state, i, true);
        }
    }
    assert!(check_complete(state, None));
}

/// The largest board, in squares, that is made the C's way at each
/// difficulty. Above it a layout made at random is so seldom of the
/// difficulty asked for that the C goes on for seconds and then
/// minutes.
fn original_area(params: &Params) -> i32 {
    if params.diff == DIFF_NORMAL {
        625
    } else {
        400
    }
}

/// How the solver gets on with a layout from its dots alone, and the
/// dots of the regions it could not finish.
fn stuck_regions(state: &State, maxdiff: i32) -> (i32, Vec<usize>) {
    let mut copy = state.clone();
    copy.clear(false);
    let diff = solver_state(&mut copy, maxdiff);
    let mut stuck = Vec::new();
    if diff != DIFF_NORMAL {
        for (i, sp) in copy.grid.iter().enumerate() {
            if copy.kind_of(i) == Kind::Tile && sp.flags & F_TILE_ASSOC == 0 {
                stuck.push(state.at(state.grid[i].dotx, state.grid[i].doty));
            }
        }
        stuck.sort_unstable();
        stuck.dedup();
    }
    (diff, stuck)
}

/// Takes regions out of a layout and fills the room again, with
/// regions of at most `maxsz` tiles.
fn remake_regions(state: &mut State, rs: &mut RandomState, scratch: &mut [i32], dots: &[usize], maxsz: i32) {
    for i in 0..state.grid.len() {
        let sp = &state.grid[i];
        if state.kind_of(i) == Kind::Tile
            && sp.flags & F_TILE_ASSOC != 0
            && dots.binary_search(&state.at(sp.dotx, sp.doty)).is_ok()
        {
            remove_assoc(state, i);
        }
    }
    for &dot in dots {
        remove_dot(state, dot);
    }
    generate_pass(state, rs, scratch, maxsz);
    state.update_dots();
}

/// Remakes the regions the solver cannot finish until it can finish
/// them all, with less room for large regions the longer that takes.
fn mend(state: &mut State, rs: &mut RandomState, scratch: &mut [i32]) {
    let maxsz = max_region(state);
    let mut rounds = 0;
    loop {
        let (diff, stuck) = stuck_regions(state, DIFF_NORMAL);
        if diff == DIFF_NORMAL {
            return;
        }
        rounds += 1;
        let limit = if rounds < MEND_ROUNDS { maxsz } else { (maxsz * MEND_ROUNDS / rounds).max(1) };
        remake_regions(state, rs, scratch, &stuck, limit);
    }
}

/// How many times stuck regions are remade at full size.
const MEND_ROUNDS: i32 = 30;

/// A large board: a layout as the C makes it, mended where the solver
/// is stuck instead of thrown away whole.
fn generate_large(params: &Params, rs: &mut RandomState) -> State {
    let mut state = State::blank(params.w, params.h);
    let mut scratch = vec![0i32; (state.sx * state.sy) as usize];
    let maxsz = max_region(&state);

    generate_layout(&mut state, rs, &mut scratch, maxsz);
    mend(&mut state, rs, &mut scratch);

    if params.diff == DIFF_UNREASONABLE {
        // Now one that needs a guess, and has one answer: remake a
        // region and those around it, and see.
        loop {
            let saved = state.grid.clone();
            let dot = state.dots[rs.upto(state.dots.len() as c_ulong) as usize];
            let mut dots = vec![dot];
            for i in 0..state.grid.len() {
                let sp = state.grid[i];
                if state.kind_of(i) != Kind::Tile || state.at(sp.dotx, sp.doty) != dot {
                    continue;
                }
                let (_, tiles) = adjacencies(&state, i);
                for t in tiles.into_iter().flatten() {
                    let t = &state.grid[t];
                    dots.push(state.at(t.dotx, t.doty));
                }
            }
            dots.sort_unstable();
            dots.dedup();
            remake_regions(&mut state, rs, &mut scratch, &dots, maxsz);

            match stuck_regions(&state, DIFF_UNREASONABLE).0 {
                DIFF_UNREASONABLE => break,
                DIFF_NORMAL => {}
                _ => {
                    state.grid = saved;
                    state.update_dots();
                }
            }
        }
    }

    outline(&mut state);
    state
}

/// A finished board, edges and all, that the solver rates at the
/// difficulty asked for.
fn generate(params: &Params, rs: &mut RandomState) -> State {
    let mut state = State::blank(params.w, params.h);
    let mut scratch = vec![0i32; (state.sx * state.sy) as usize];
    let maxsz = max_region(&state);
    // No 3x3 board needs a guess and has one answer, so that the C
    // never comes back from being asked for one.
    let want = if params.w == 3 && params.h == 3 && !util::original_generators() {
        DIFF_NORMAL
    } else {
        params.diff
    };

    loop {
        generate_layout(&mut state, rs, &mut scratch, maxsz);
        outline(&mut state);

        let mut copy = state.clone();
        copy.clear(false);
        let diff = solver_state(&mut copy, want);
        assert!(diff != DIFF_IMPOSSIBLE);
        if diff == want {
            return state;
        }
        // Too hard, or too easy: again.
    }
}

/// Reads a description.
fn load_game(params: &Params, desc: &[u8]) -> Result<State, &'static CStr> {
    let mut state = State::blank(params.w, params.h);
    let mut i = 0;
    for &n in desc {
        let df = match n {
            b'z' => {
                i += 25;
                continue;
            }
            b'a'..=b'y' => {
                i += (n - b'a') as i32;
                0
            }
            b'A'..=b'Y' => {
                i += (n - b'A') as i32;
                F_DOT_BLACK
            }
            _ => return Err(c"Invalid character in game description"),
        };
        let y = i / (state.sx - 2) + 1;
        let x = i % (state.sx - 2) + 1;
        if !state.inui(x, y) {
            return Err(c"Too much data to fit in grid");
        }
        let sp = state.at(x, y);
        add_dot(&mut state, sp);
        state.grid[sp].flags |= df;
        i += 1;
    }
    state.update_dots();

    // The first step of the solver fails only when two dots are too
    // close for the tiles next to each.
    let mut tmp = state.clone();
    if solver_obvious(&mut tmp) == -1 {
        return Err(c"Dots too close together");
    }
    Ok(state)
}

// ----------------------------------------------------------------------
// The solver.

struct SolverCtx {
    scratch: Vec<usize>,
    dsf: Dsf,
    iscratch: Vec<i32>,
    /// The tiles `solver_expand_fromdot` last marked, once it has run.
    marked: Option<Vec<usize>>,
}

impl SolverCtx {
    fn new(state: &State) -> SolverCtx {
        let sz = (state.sx * state.sy) as usize;
        SolverCtx { scratch: vec![0; sz], dsf: Dsf::new(sz), iscratch: vec![0; sz], marked: None }
    }
}

/// Gives a tile and its opposite to a dot: 1 if that is new, 0 if the
/// tile had it already, -1 if it cannot be.
fn solver_add_assoc(state: &mut State, tile: usize, dx: i32, dy: i32) -> i32 {
    let dot = state.at(dx, dy);
    let tile_opp = space_opposite_dot(state, tile, dot);

    assert!(state.kind_of(tile) == Kind::Tile);
    let t = &state.grid[tile];
    if t.flags & F_TILE_ASSOC != 0 {
        return if t.dotx != dx || t.doty != dy { -1 } else { 0 };
    }
    let Some(tile_opp) = tile_opp else { return -1 };
    let o = &state.grid[tile_opp];
    if o.flags & F_TILE_ASSOC != 0 && (o.dotx != dx || o.doty != dy) {
        return -1;
    }

    add_assoc(state, tile, dot);
    add_assoc(state, tile_opp, dot);
    1
}

/// The tiles a dot touches are its own.
fn solver_obvious_dot(state: &mut State, dot: usize) -> i32 {
    assert!(state.grid[dot].flags & F_DOT != 0);
    let (x, y) = state.xy(dot);
    let mut didsth = 0;
    for dx in -1..=1 {
        for dy in -1..=1 {
            if !state.ingrid(x + dx, y + dy) {
                continue;
            }
            if state.kind(x + dx, y + dy) == Kind::Tile {
                let tile = state.at(x + dx, y + dy);
                let ret = solver_add_assoc(state, tile, x, y);
                if ret < 0 {
                    return -1;
                }
                if ret > 0 {
                    didsth = 1;
                }
            }
        }
    }
    didsth
}

fn solver_obvious(state: &mut State) -> i32 {
    let mut didsth = 0;
    for i in 0..state.dots.len() {
        let ret = solver_obvious_dot(state, state.dots[i]);
        if ret < 0 {
            return -1;
        }
        if ret > 0 {
            didsth = 1;
        }
    }
    didsth
}

/// An edge between tiles of two dots is drawn, and an edge that is
/// drawn has its opposite across the dot of the tile on either side.
fn solver_lines_opposite(state: &mut State, edge: usize) -> i32 {
    assert!(state.kind_of(edge) == Kind::Edge);
    let mut didsth = 0;
    let tiles = tiles_from_edge(state, edge);

    if state.grid[edge].flags & F_EDGE_SET == 0 {
        if let [Some(t0), Some(t1)] = tiles {
            let (t0, t1) = (&state.grid[t0], &state.grid[t1]);
            if t0.flags & F_TILE_ASSOC != 0
                && t1.flags & F_TILE_ASSOC != 0
                && (t0.dotx != t1.dotx || t0.doty != t1.doty)
            {
                state.grid[edge].flags |= F_EDGE_SET;
                didsth = 1;
            }
        }
    }

    if state.grid[edge].flags & F_EDGE_SET == 0 {
        return didsth;
    }
    let (ex, ey) = state.xy(edge);
    for tile in tiles.into_iter().flatten() {
        if state.grid[tile].flags & F_TILE_ASSOC == 0 {
            continue;
        }
        // An edge of a tile with no opposite (it would be off the
        // grid) cannot be.
        let Some(tile_opp) = tile_opposite(state, tile) else { return -1 };

        let (tx, ty) = state.xy(tile);
        let (ox, oy) = state.xy(tile_opp);
        let (dx, dy) = (tx - ex, ty - ey);
        assert!(state.ingrid(ox + dx, oy + dy));
        let edge_opp = state.at(ox + dx, oy + dy);
        if state.grid[edge_opp].flags & F_EDGE_SET == 0 {
            state.grid[edge_opp].flags |= F_EDGE_SET;
            didsth = 1;
        }
    }
    didsth
}

/// An empty tile with an edge or a tile of one same dot on every side
/// belongs to that dot.
fn solver_spaces_oneposs(state: &mut State, tile: usize) -> i32 {
    assert!(state.kind_of(tile) == Kind::Tile);
    if state.grid[tile].flags & F_TILE_ASSOC != 0 {
        return 0;
    }

    let (edgeadj, tileadj) = adjacencies(state, tile);
    let (mut eset, mut dotx, mut doty) = (0, -1, -1);
    for n in 0..4 {
        let e = edgeadj[n].expect("an edge");
        if state.grid[e].flags & F_EDGE_SET != 0 {
            eset += 1;
        } else {
            let t = &state.grid[tileadj[n].expect("a tile")];
            // Nothing to tell from an empty neighbour, or from
            // neighbours of two dots.
            if t.flags & F_TILE_ASSOC == 0 {
                return 0;
            }
            if dotx != -1 && doty != -1 && (t.dotx != dotx || t.doty != doty) {
                return 0;
            }
            dotx = t.dotx;
            doty = t.doty;
        }
    }
    if eset == 4 {
        return -1; // an empty tile shut in
    }
    assert!(dotx != -1 && doty != -1);

    let ret = solver_add_assoc(state, tile, dotx, doty);
    if ret == -1 {
        return -1;
    }
    assert!(ret != 0);
    1
}

/// Whether a tile is empty or belongs to this dot.
fn solver_expand_checkdot(state: &State, tile: usize, dot: usize) -> bool {
    let t = &state.grid[tile];
    let (dx, dy) = state.xy(dot);
    t.flags & F_TILE_ASSOC == 0 || (t.dotx == dx && t.doty == dy)
}

/// Spreads out from a dot, by pairs of opposite tiles, through its own
/// tiles and empty ones without crossing an edge, and notes on each
/// empty tile reached that this dot could have it (or that more than
/// one could).
fn solver_expand_fromdot(state: &mut State, dot: usize, sctx: &mut SolverCtx) {
    // No tile is marked. (The C goes over the whole board for that,
    // for every dot.)
    let mut marked = match sctx.marked.take() {
        Some(mut marked) => {
            for i in marked.drain(..) {
                state.grid[i].flags &= !F_MARK;
            }
            marked
        }
        None => {
            let mut y = 1;
            while y < state.sy {
                let mut x = 1;
                while x < state.sx {
                    let i = state.at(x, y);
                    state.grid[i].flags &= !F_MARK;
                    x += 2;
                }
                y += 2;
            }
            Vec::new()
        }
    };

    // Two tiles that must be the dot's, opposite each other (or the
    // same one).
    let (dx, dy) = state.xy(dot);
    match state.kind(dx, dy) {
        Kind::Tile => {
            sctx.scratch[0] = dot;
            sctx.scratch[1] = dot;
        }
        Kind::Edge => {
            let ts = tiles_from_edge(state, dot);
            sctx.scratch[0] = ts[0].expect("a tile");
            sctx.scratch[1] = ts[1].expect("a tile");
        }
        Kind::Vertex => {
            sctx.scratch[0] = state.at(dx - 1, dy - 1);
            sctx.scratch[1] = state.at(dx + 1, dy + 1);
        }
    }
    assert!(state.grid[sctx.scratch[0]].flags & F_TILE_ASSOC != 0);
    assert!(state.grid[sctx.scratch[1]].flags & F_TILE_ASSOC != 0);
    state.grid[sctx.scratch[0]].flags |= F_MARK;
    state.grid[sctx.scratch[1]].flags |= F_MARK;
    marked.push(sctx.scratch[0]);
    marked.push(sctx.scratch[1]);

    let (mut start, mut end, mut next) = (0, 2, 2);
    loop {
        let mut i = start;
        while i < end {
            let t1 = sctx.scratch[i];
            let (edges, tileadj) = adjacencies(state, t1);
            for j in 0..4 {
                if state.grid[edges[j].expect("an edge")].flags & F_EDGE_SET != 0 {
                    continue;
                }
                let adj = tileadj[j].expect("a tile");
                if state.grid[adj].flags & F_MARK != 0 {
                    continue; // seen before
                }

                marked.push(adj);
                let Some(adj2) = space_opposite_dot(state, adj, dot) else {
                    state.grid[adj].flags |= F_MARK;
                    continue;
                };
                marked.push(adj2);
                // Of a tile and its opposite, both have been seen
                // before or neither.
                assert!(state.grid[adj2].flags & F_MARK == 0);

                if solver_expand_checkdot(state, adj, dot) && solver_expand_checkdot(state, adj2, dot) {
                    sctx.scratch[next] = adj;
                    sctx.scratch[next + 1] = adj2;
                    next += 2;
                }
                state.grid[adj].flags |= F_MARK;
                state.grid[adj2].flags |= F_MARK;
            }
            i += 2;
        }
        if next > end {
            start = end;
            end = next;
        } else {
            break;
        }
    }

    sctx.marked = Some(marked);

    for &t in &sctx.scratch[..end] {
        let t = &mut state.grid[t];
        if t.flags & F_TILE_ASSOC != 0 {
            continue;
        }
        if t.flags & F_REACHABLE != 0 {
            t.flags |= F_MULTIPLE;
        } else {
            t.flags |= F_REACHABLE;
            t.dotx = dx;
            t.doty = dy;
        }
    }
}

/// An empty tile that only one dot can reach belongs to it; one that
/// none can reach is impossible.
fn solver_expand_dots(state: &mut State, sctx: &mut SolverCtx) -> i32 {
    for sp in state.grid.iter_mut() {
        sp.flags &= !(F_REACHABLE | F_MULTIPLE);
    }
    for i in 0..state.dots.len() {
        solver_expand_fromdot(state, state.dots[i], sctx);
    }
    foreach_tile(state, true, &mut |state, tile| {
        let t = state.grid[tile];
        if t.flags & F_TILE_ASSOC != 0 {
            return 0;
        }
        if t.flags & F_REACHABLE == 0 {
            return -1;
        }
        if t.flags & F_MULTIPLE != 0 {
            return 0;
        }
        solver_add_assoc(state, tile, t.dotx, t.doty)
    })
}

/// A group of a dot's tiles that is cut off from the dot, with only
/// one empty tile next to it, must grow into that tile.
fn solver_extend_exclaves(state: &mut State, sctx: &mut SolverCtx) -> i32 {
    let sx = state.sx;
    let mut done_something = 0;
    let odd = |limit: i32| (1..limit).step_by(2);

    // The connected groups of tiles with the same dot.
    sctx.dsf.reinit();
    for x in odd(state.sx) {
        for y in odd(state.sy) {
            let tile = *state.sp(x, y);
            if tile.flags & F_TILE_ASSOC == 0 {
                continue;
            }
            for (ox, oy) in [(x + 2, y), (x, y + 2)] {
                if state.ingrid(ox, oy) {
                    let other = state.sp(ox, oy);
                    if other.flags & F_TILE_ASSOC != 0 && other.dotx == tile.dotx && other.doty == tile.doty {
                        sctx.dsf.merge((y * sx + x) as usize, (oy * sx + ox) as usize);
                    }
                }
            }
        }
    }

    // For each group (at the place of its canonical tile) the number
    // of empty tiles next to it, and (in the place to the left of
    // that) one of them. -1 for a tile that is not canonical.
    for x in odd(state.sx) {
        for y in odd(state.sy) {
            let index = (y * sx + x) as usize;
            if state.sp(x, y).flags & F_TILE_ASSOC == 0 || sctx.dsf.canonify(index) != index {
                sctx.iscratch[index] = -1;
            } else {
                sctx.iscratch[index] = 0;
                sctx.iscratch[index - 1] = 0;
            }
        }
    }

    for x in odd(state.sx) {
        for y in odd(state.sy) {
            if state.sp(x, y).flags & F_TILE_ASSOC != 0 {
                continue;
            }
            // The distinct groups next to this empty tile.
            let mut ni = [0usize; 4];
            let mut nn = 0;
            for dx in -1..=1 {
                for dy in -1..=1 {
                    if (dx != 0) == (dy != 0) {
                        continue;
                    }
                    let (ax, ay) = (x + 2 * dx, y + 2 * dy);
                    if state.ingrid(ax, ay) && state.sp(ax, ay).flags & F_TILE_ASSOC != 0 {
                        let nindex = sctx.dsf.canonify((ay * sx + ax) as usize);
                        if !ni[..nn].contains(&nindex) {
                            sctx.iscratch[nindex] += 1;
                            assert!(nindex > 0);
                            sctx.iscratch[nindex - 1] = y * sx + x;
                            ni[nn] = nindex;
                            nn += 1;
                        }
                    }
                }
            }
        }
    }

    for x in odd(state.sx) {
        for y in odd(state.sy) {
            let index = (y * sx + x) as usize;
            if sctx.iscratch[index] == -1 {
                continue; // was not canonical when the groups were made
            }
            let tile = *state.sp(x, y);
            if tile.flags & F_TILE_ASSOC == 0 {
                continue;
            }
            let (dotx, doty) = (tile.dotx, tile.doty);

            if index == sctx.dsf.canonify(((doty | 1) * sx + (dotx | 1)) as usize) {
                continue; // has its own dot
            }
            if sctx.iscratch[index] == 0 {
                return -1; // cut off for good
            }
            if sctx.iscratch[index] != 1 {
                continue;
            }

            assert!(sctx.iscratch[index - 1] != 0);
            let liberty = sctx.iscratch[index - 1] as usize;
            if state.grid[liberty].flags & F_TILE_ASSOC != 0 {
                continue; // done earlier in this loop
            }
            let added = solver_add_assoc(state, liberty, dotx, doty);
            if added < 0 {
                return -1;
            }
            if added > 0 {
                done_something = 1;
            }
        }
    }
    done_something
}

const MAXRECURSE: i32 = 5;

/// Tries each dot in turn for the empty tile with the most dots to
/// choose from, and solves on from there.
fn solver_recurse(state: &mut State, maxdiff: i32, depth: i32) -> i32 {
    if depth >= MAXRECURSE {
        return DIFF_UNFINISHED;
    }

    let (mut best, mut bestn) = (None, 0);
    foreach_tile(state, false, &mut |state, tile| {
        if state.grid[tile].flags & F_TILE_ASSOC != 0 {
            return 0;
        }
        let n = state.dots.iter().filter(|&&dot| dotfortile(state, tile, dot)).count();
        if n > bestn {
            bestn = n;
            best = Some(tile);
        }
        0
    });
    if bestn == 0 {
        return DIFF_IMPOSSIBLE;
    }
    let best = best.expect("a tile");

    let ingrid = state.grid.clone();
    let mut outgrid: Option<Vec<Space>> = None;
    let mut diff = DIFF_IMPOSSIBLE;

    for n in 0..state.dots.len() {
        state.grid.copy_from_slice(&ingrid);
        let dot = state.dots[n];
        if !dotfortile(state, best, dot) {
            continue;
        }

        let (dx, dy) = state.xy(dot);
        solver_add_assoc(state, best, dx, dy);
        let ret = solver_state_inner(state, maxdiff, depth + 1);

        if diff == DIFF_IMPOSSIBLE && ret != DIFF_IMPOSSIBLE {
            // The first solved grid: kept.
            assert!(outgrid.is_none());
            outgrid = Some(state.grid.clone());
        }
        // The tile is empty again.
        let bestopp = tile_opposite(state, best).expect("an opposite tile");
        assert!(state.grid[bestopp].flags & F_TILE_ASSOC != 0);
        remove_assoc(state, best);
        remove_assoc(state, bestopp);

        if ret == DIFF_AMBIGUOUS || ret == DIFF_UNFINISHED {
            diff = ret;
        } else if ret != DIFF_IMPOSSIBLE {
            // Exactly one solution that way.
            diff = if diff == DIFF_IMPOSSIBLE { DIFF_UNREASONABLE } else { DIFF_AMBIGUOUS };
        }
        // More than one solution, or too deep: enough.
        if diff == DIFF_AMBIGUOUS || diff == DIFF_UNFINISHED {
            break;
        }
    }

    if let Some(outgrid) = outgrid {
        state.grid = outgrid;
    }
    diff
}

fn solver_state_inner(state: &mut State, maxdiff: i32, depth: i32) -> i32 {
    let mut sctx = SolverCtx::new(state);

    if solver_obvious(state) < 0 {
        return DIFF_IMPOSSIBLE;
    }

    loop {
        let ret = foreach_edge(state, true, &mut |state, edge| solver_lines_opposite(state, edge));
        if ret < 0 {
            return DIFF_IMPOSSIBLE;
        }
        if ret > 0 {
            continue;
        }

        let ret = foreach_tile(state, true, &mut |state, tile| solver_spaces_oneposs(state, tile));
        if ret < 0 {
            return DIFF_IMPOSSIBLE;
        }
        if ret > 0 {
            continue;
        }

        let ret = solver_expand_dots(state, &mut sctx);
        if ret < 0 {
            return DIFF_IMPOSSIBLE;
        }
        if ret > 0 {
            continue;
        }

        let ret = solver_extend_exclaves(state, &mut sctx);
        if ret < 0 {
            return DIFF_IMPOSSIBLE;
        }
        if ret > 0 {
            continue;
        }
        break;
    }

    if check_complete(state, None) {
        return DIFF_NORMAL;
    }
    if maxdiff >= DIFF_UNREASONABLE {
        solver_recurse(state, maxdiff, depth)
    } else {
        DIFF_UNFINISHED
    }
}

fn solver_state(state: &mut State, maxdiff: i32) -> i32 {
    solver_state_inner(state, maxdiff, 0)
}

// ----------------------------------------------------------------------
// Completion.

/// Whether the edges divide the whole board into regions that each
/// have one dot, at their centre, and are the same turned half way
/// round it, with no edge inside. With `colours`, also says for each
/// square whether its region is such a one: 1 or 2 for the colour of
/// its dot, 0 if not.
fn check_complete(state: &State, colours: Option<&mut [i32]>) -> bool {
    let (w, h) = (state.w, state.h);
    let at = |x: i32, y: i32| (y * w + x) as usize;
    let mut dsf = Dsf::new((w * h) as usize);

    // The regions the edges make.
    for y in 0..h {
        for x in 0..w {
            if y + 1 < h && state.sp(2 * x + 1, 2 * y + 2).flags & F_EDGE_SET == 0 {
                dsf.merge(at(x, y), at(x, y + 1));
            }
            if x + 1 < w && state.sp(2 * x + 2, 2 * y + 1).flags & F_EDGE_SET == 0 {
                dsf.merge(at(x, y), at(x + 1, y));
            }
        }
    }

    #[derive(Clone, Copy)]
    struct SqData {
        minx: i32,
        miny: i32,
        maxx: i32,
        maxy: i32,
        cx: i32,
        cy: i32,
        valid: bool,
        colour: i32,
    }
    let mut sqdata =
        vec![
            SqData { minx: w + 1, miny: h + 1, maxx: -1, maxy: -1, cx: 0, cy: 0, valid: false, colour: 0 };
            (w * h) as usize
        ];

    // The bounding box of each,
    for y in 0..h {
        for x in 0..w {
            let sq = &mut sqdata[dsf.canonify(at(x, y))];
            sq.minx = sq.minx.min(x);
            sq.maxx = sq.maxx.max(x);
            sq.miny = sq.miny.min(y);
            sq.maxy = sq.maxy.max(y);
            sq.valid = true;
        }
    }

    // and so where its centre must be, which needs a dot, and one in
    // the region.
    for i in 0..(w * h) as usize {
        if sqdata[i].valid {
            let cx = sqdata[i].minx + sqdata[i].maxx + 1;
            let cy = sqdata[i].miny + sqdata[i].maxy + 1;
            sqdata[i].cx = cx;
            sqdata[i].cy = cy;
            let centre = state.sp(cx, cy);
            if centre.flags & F_DOT == 0 {
                sqdata[i].valid = false;
            }
            if dsf.canonify(at((cx - 1) / 2, (cy - 1) / 2)) != i
                || dsf.canonify(at((cx - 1) / 2, cy / 2)) != i
                || dsf.canonify(at(cx / 2, (cy - 1) / 2)) != i
                || dsf.canonify(at(cx / 2, cy / 2)) != i
            {
                sqdata[i].valid = false;
            }
            sqdata[i].colour = if centre.flags & F_DOT_BLACK != 0 { 2 } else { 1 };
        }
    }

    // A dot anywhere else on a region's squares spoils it, and so does
    // an edge between two of them.
    for y in 1..state.sy - 1 {
        for x in 1..state.sx - 1 {
            let sp = state.sp(x, y);
            if sp.flags & F_DOT != 0 {
                for cy in (y - 1) >> 1..=y >> 1 {
                    for cx in (x - 1) >> 1..=x >> 1 {
                        let i = dsf.canonify(at(cx, cy));
                        if x != sqdata[i].cx || y != sqdata[i].cy {
                            sqdata[i].valid = false;
                        }
                    }
                }
            }
            if sp.flags & F_EDGE_SET != 0 {
                let (cx1, cx2) = ((x - 1) >> 1, x >> 1);
                let (cy1, cy2) = ((y - 1) >> 1, y >> 1);
                assert!((cx1 == cx2) ^ (cy1 == cy2));
                let i = dsf.canonify(at(cx1, cy1));
                if i == dsf.canonify(at(cx2, cy2)) {
                    sqdata[i].valid = false;
                }
            }
        }
    }

    // Every square needs its opposite in the same region.
    for y in 0..h {
        for x in 0..w {
            let i = dsf.canonify(at(x, y));
            let (x2, y2) = (sqdata[i].cx - 1 - x, sqdata[i].cy - 1 - y);
            if i != dsf.canonify(at(x2, y2)) {
                sqdata[i].valid = false;
            }
        }
    }

    let mut ret = true;
    let mut colours = colours;
    for i in 0..(w * h) as usize {
        let sq = &sqdata[dsf.canonify(i)];
        if let Some(colours) = colours.as_deref_mut() {
            colours[i] = if sq.valid { sq.colour } else { 0 };
        }
        ret = ret && sq.valid;
    }
    ret
}

// ----------------------------------------------------------------------
// The user interface.

pub struct Ui {
    dragging: bool,
    /// Where the drag is, in pixels,
    dx: i32,
    dy: i32,
    /// the dot it is from,
    dotx: i32,
    doty: i32,
    /// and the place it began.
    srcx: i32,
    srcy: i32,
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
}

const FLASH_TIME: f32 = 0.15;
const PREFERRED_TILE_SIZE: i32 = 32;

pub struct DrawState {
    started: bool,
    w: i32,
    h: i32,
    tilesize: i32,
    grid: Vec<u64>,
    dx: Vec<i32>,
    dy: Vec<i32>,
    bl: Option<Blitter>,
    blmirror: Option<Blitter>,
    dragging: bool,
    dragx: i32,
    dragy: i32,
    oppx: i32,
    oppy: i32,
    colour_scratch: Vec<i32>,
    cx: i32,
    cy: i32,
    cur_visible: bool,
    cur_bl: Option<Blitter>,
}

impl DrawState {
    fn dot_size(&self) -> i32 {
        self.tilesize / 4
    }

    fn edge_thickness(&self) -> i32 {
        (self.tilesize / 16).max(2)
    }

    fn border(&self) -> i32 {
        self.tilesize
    }

    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }

    /// The pixel of a place on the doubled grid.
    fn scoord(&self, x: i32) -> i32 {
        (x * self.tilesize) / 2 + self.border()
    }

    fn fromcoord(&self, x: i32) -> i32 {
        (x - self.border()) / self.tilesize
    }

    fn fromcoord_f(&self, x: i32) -> f32 {
        (x as f32 - self.border() as f32) / self.tilesize as f32
    }
}

fn fabs(v: f32) -> f32 {
    if v < 0.0 {
        -v
    } else {
        v
    }
}

/// The edge nearest a point given in squares.
fn coord_round_to_edge(x: f32, y: f32) -> (i32, i32) {
    let floor = |v: f32| unsafe { sys::floorf(v) };
    // The middle of the square the point is in, and the nearest
    // corner.
    let (xs, ys) = (floor(x) + 0.5, floor(y) + 0.5);
    let (xv, yv) = (floor(x + 0.5), floor(y + 0.5));

    // Of the two edges from that corner along that square, the nearer
    // is the one the point is further from the middle towards.
    let (dx, dy) = (fabs(x - xs), fabs(y - ys));
    if dx > dy {
        (2 * xv as i32, 1 + 2 * floor(ys) as i32)
    } else {
        (1 + 2 * floor(xs) as i32, 2 * yv as i32)
    }
}

/// Whether an edge may be drawn here: it is an edge, and no dot is on
/// it or on either end of it.
fn edge_placement_legal(state: &State, x: i32, y: i32) -> bool {
    if state.kind(x, y) != Kind::Edge {
        return false;
    }
    let flags =
        state.sp(x, y).flags | state.sp(x & !1, y & !1).flags | state.sp((x + 1) & !1, (y + 1) & !1).flags;
    flags & F_DOT == 0
}

/// The end of a drag of an arrow, on a place of the doubled grid.
fn drop_arrow(state: &State, ui: &mut Ui, px: i32, py: i32) -> Move {
    ui.dragging = false;
    // Back where it began: nothing.
    if px == ui.srcx && py == ui.srcy {
        return Move::UiUpdate;
    }

    let mut buf = String::new();
    let mut sep = "";
    // The arrow leaves the square it began on, unless that was the
    // dot,
    if (ui.srcx != ui.dotx || ui.srcy != ui.doty) && state.sp(ui.srcx, ui.srcy).flags & F_TILE_ASSOC != 0 {
        let _ = write!(buf, "{sep}U{},{}", ui.srcx, ui.srcy);
        sep = ";";
    }
    // and goes on the square it was dropped on, if it may (if not,
    // there is no move to make of it, which would be an empty entry in
    // the undo chain).
    if state.inui(px, py)
        && ok_to_add_assoc_with_opposite(state, state.at(px, py), state.at(ui.dotx, ui.doty))
    {
        let _ = write!(buf, "{sep}A{px},{py},{},{}", ui.dotx, ui.doty);
    }

    if buf.is_empty() {
        Move::UiUpdate
    } else {
        Move::Make(buf)
    }
}

const DRAW_EDGE_L: u64 = 0x0001;
const DRAW_EDGE_R: u64 = 0x0002;
const DRAW_EDGE_U: u64 = 0x0004;
const DRAW_EDGE_D: u64 = 0x0008;
const DRAW_CORNER_UL: u64 = 0x0010;
const DRAW_CORNER_UR: u64 = 0x0020;
const DRAW_CORNER_DL: u64 = 0x0040;
const DRAW_CORNER_DR: u64 = 0x0080;
const DRAW_WHITE: u64 = 0x0100;
const DRAW_BLACK: u64 = 0x0200;
const DRAW_ARROW: u64 = 0x0400;
const DRAW_CURSOR: u64 = 0x0800;
const DOT_SHIFT_C: u32 = 12;
const DOT_SHIFT_M: u32 = 2;
const DOT_WHITE: u64 = 1;
const DOT_BLACK: u64 = 2;

/// An arrow with its middle at (cx, cy), pointing towards (cx+ddx,
/// cy+ddy).
fn draw_arrow(dr: &mut Drawing, ds: &DrawState, cx: i32, cy: i32, ddx: i32, ddy: i32, col: i32) {
    let sqdist = ddx * ddx + ddy * ddy;
    if sqdist == 0 {
        return;
    }
    let ts = ds.tilesize as f32;
    let vlen = unsafe { sys::sqrt(sqdist as f64) } as f32;
    let (xdx, xdy) = (ddx as f32 / vlen, ddy as f32 / vlen);
    let (ydx, ydy) = (-xdy, xdx);
    let (e1x, e1y) = (cx + (xdx * ts / 3.0) as i32, cy + (xdy * ts / 3.0) as i32);
    let (e2x, e2y) = (cx - (xdx * ts / 3.0) as i32, cy - (xdy * ts / 3.0) as i32);
    let (adx, ady) = (((ydx - xdx) * ts / 8.0) as i32, ((ydy - xdy) * ts / 8.0) as i32);
    let (adx2, ady2) = (((-ydx - xdx) * ts / 8.0) as i32, ((-ydy - xdy) * ts / 8.0) as i32);

    dr.line(e1x, e1y, e2x, e2y, col);
    dr.line(e1x, e1y, e1x + adx, e1y + ady, col);
    dr.line(e1x, e1y, e1x + adx2, e1y + ady2, col);
}

fn draw_square(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, flags: u64, ddx: i32, ddy: i32) {
    let (lx, ly) = (ds.coord(x), ds.coord(y));
    let ts = ds.tilesize;
    let et = ds.edge_thickness();

    dr.clip(lx, ly, ts, ts);

    // The background,
    let bg = if flags & DRAW_WHITE != 0 {
        COL_WHITEBG
    } else if flags & DRAW_BLACK != 0 {
        COL_BLACKBG
    } else {
        COL_BACKGROUND
    };
    dr.rect(lx, ly, ts, ts, bg);

    // the grid,
    let gridcol = if flags & DRAW_BLACK != 0 { COL_BLACKDOT } else { COL_GRID };
    dr.rect(lx, ly, 1, ts, gridcol);
    dr.rect(lx, ly, ts, 1, gridcol);

    // the arrow, or the cursor,
    if flags & DRAW_ARROW != 0 {
        let col = if flags & DRAW_CURSOR != 0 { COL_CURSOR } else { COL_ARROW };
        draw_arrow(dr, ds, lx + ts / 2, ly + ts / 2, ddx, ddy, col);
    } else if flags & DRAW_CURSOR != 0 {
        let cs = ds.dot_size();
        dr.rect_outline(lx + ts / 2 - cs, ly + ts / 2 - cs, 2 * cs + 1, 2 * cs + 1, COL_CURSOR);
    }

    // the edges,
    if flags & DRAW_EDGE_L != 0 {
        dr.rect(lx, ly, et, ts, COL_EDGE);
    }
    if flags & DRAW_EDGE_R != 0 {
        dr.rect(lx + ts - et + 1, ly, et - 1, ts, COL_EDGE);
    }
    if flags & DRAW_EDGE_U != 0 {
        dr.rect(lx, ly, ts, et, COL_EDGE);
    }
    if flags & DRAW_EDGE_D != 0 {
        dr.rect(lx, ly + ts - et + 1, ts, et - 1, COL_EDGE);
    }
    if flags & DRAW_CORNER_UL != 0 {
        dr.rect(lx, ly, et, et, COL_EDGE);
    }
    if flags & DRAW_CORNER_UR != 0 {
        dr.rect(lx + ts - et + 1, ly, et - 1, et, COL_EDGE);
    }
    if flags & DRAW_CORNER_DL != 0 {
        dr.rect(lx, ly + ts - et + 1, et, et - 1, COL_EDGE);
    }
    if flags & DRAW_CORNER_DR != 0 {
        dr.rect(lx + ts - et + 1, ly + ts - et + 1, et - 1, et - 1, COL_EDGE);
    }

    // and the dots.
    for dy in 0..3 {
        for dx in 0..3 {
            let dotval =
                (flags >> (DOT_SHIFT_C + DOT_SHIFT_M * (dy * 3 + dx) as u32)) & ((1 << DOT_SHIFT_M) - 1);
            if dotval != 0 {
                dr.circle(
                    lx + dx * ts / 2,
                    ly + dy * ts / 2,
                    ds.dot_size(),
                    if dotval == 1 { COL_WHITEDOT } else { COL_BLACKDOT },
                    COL_BLACKDOT,
                );
            }
        }
    }

    dr.unclip();
    dr.update(lx, ly, ts, ts);
}

pub struct Galaxies;

impl Game for Galaxies {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Galaxies";
    const WINHELP_TOPIC: &'static CStr = c"games.galaxies";
    const HTMLHELP_TOPIC: &'static CStr = c"galaxies";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = ffi::REQUIRE_RBUTTON;
    const HAS_KEY_LABELS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        PRESETS[0]
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = *PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{}x{} {}", p.w, p.h, DIFFNAMES[p.diff as usize]), p))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut s = string;
        params.w = atoi(s);
        params.h = params.w;
        params.diff = DIFF_NORMAL;
        s = &s[digits(s)..];
        if s.first() == Some(&b'x') {
            s = &s[1..];
            params.h = atoi(s);
            s = &s[digits(s)..];
        }
        if s.first() == Some(&b'd') {
            if let Some(i) = s.get(1).and_then(|c| DIFFCHARS.iter().position(|d| d == c)) {
                params.diff = i as i32;
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut s = format!("{}x{}", params.w, params.h);
        if full {
            s.push('d');
            s.push(DIFFCHARS[params.diff as usize] as char);
        }
        s
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::Choices {
                name: c"Difficulty",
                kw: None,
                names: c":Normal:Unreasonable",
                kws: None,
                selected: params.diff,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), diff: cfg.choice(2) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w < 3 || params.h < 3 {
            return Some(c"Width and height must both be at least 3");
        }
        if params.w > i32::MAX / 2
            || params.h > i32::MAX / 2
            || params.w > (i32::MAX - params.w * 2 - params.h * 2 - 1) / 4 / params.h
        {
            return Some(c"Width times height must not be unreasonably large");
        }
        assert!(params.diff <= DIFF_UNREASONABLE);
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let state = if params.w * params.h > original_area(params) && !util::original_generators() {
            generate_large(params, rs)
        } else {
            generate(params, rs)
        };
        let desc = encode_game(&state);
        let blank = State::blank(params.w, params.h);
        NewDesc { desc, aux: Some(diff_game(&blank, &state, true)) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        load_game(params, desc).err()
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        load_game(params, desc).expect("a validated description")
    }

    fn solve(state: &State, curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let solved = |start: &State| {
            let mut tosolve = start.clone();
            let diff = solver_state(&mut tosolve, DIFF_UNREASONABLE);
            (diff != DIFF_UNFINISHED && diff != DIFF_IMPOSSIBLE).then_some(tosolve)
        };
        let mut tosolve = match aux {
            // (An answer that is not a move would be a null pointer in
            // the C. The generator's own are moves.)
            Some(aux) => Self::execute_move(state, aux).ok_or(c"")?,
            // From where the player is, or failing that from the
            // start. With neither, the C gives no reason.
            None => solved(curr).or_else(|| solved(state)).ok_or(c"")?,
        };

        // The answer is the edges alone.
        for sp in tosolve.grid.iter_mut() {
            sp.flags &= !F_TILE_ASSOC;
        }
        Ok(diff_game(curr, &tosolve, true))
    }

    fn text_format(state: &State) -> String {
        let mut ret = String::new();
        for y in 0..state.sy {
            for x in 0..state.sx {
                let sp = state.sp(x, y);
                ret.push(if sp.flags & F_DOT != 0 {
                    'o'
                } else {
                    match state.kind(x, y) {
                        Kind::Tile => {
                            if sp.flags & F_TILE_ASSOC != 0 {
                                let dot = state.sp(sp.dotx, sp.doty);
                                if dot.flags & F_DOT == 0 {
                                    '?' // it belongs to what is not a dot
                                } else if dot.flags & F_DOT_BLACK != 0 {
                                    'B'
                                } else {
                                    'W'
                                }
                            } else {
                                ' '
                            }
                        }
                        Kind::Vertex => '+',
                        Kind::Edge => {
                            if sp.flags & F_EDGE_SET == 0 {
                                ' '
                            } else if is_vertical_edge(x) {
                                '|'
                            } else {
                                '-'
                            }
                        }
                    }
                });
            }
            ret.push('\n');
        }
        ret
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui {
            dragging: false,
            dx: 0,
            dy: 0,
            dotx: 0,
            doty: 0,
            srcx: 0,
            srcy: 0,
            cur_x: 1,
            cur_y: 1,
            cur_visible: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.used_solve && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if (button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2) && ui.cur_visible {
            let sp = state.sp(ui.cur_x, ui.cur_y);
            if ui.dragging {
                if ui.cur_x == ui.srcx && ui.cur_y == ui.srcy {
                    return c"Cancel";
                }
                if ok_to_add_assoc_with_opposite(
                    state,
                    state.at(ui.cur_x, ui.cur_y),
                    state.at(ui.dotx, ui.doty),
                ) {
                    return c"Place";
                }
                return if ui.srcx == ui.dotx && ui.srcy == ui.doty { c"Cancel" } else { c"Remove" };
            } else if sp.flags & F_DOT != 0 {
                return c"New arrow";
            } else if sp.flags & F_TILE_ASSOC != 0 {
                return c"Move arrow";
            } else if state.kind(ui.cur_x, ui.cur_y) == Kind::Edge
                && edge_placement_legal(state, ui.cur_x, ui.cur_y)
            {
                return if sp.flags & F_EDGE_SET != 0 { c"Clear" } else { c"Edge" };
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
        let ts = ds.tilesize;

        if button == b'H' as i32 || button == b'h' as i32 {
            // The tiles next to each dot.
            let mut tmp = state.clone();
            solver_obvious(&mut tmp);
            return Move::Make(diff_game(state, &tmp, false));
        }

        if button == ffi::LEFT_BUTTON {
            ui.cur_visible = false;
            let (px, py) = coord_round_to_edge(ds.fromcoord_f(x), ds.fromcoord_f(y));

            if !state.inui(px, py) {
                return Move::Unused;
            }
            if !edge_placement_legal(state, px, py) {
                return Move::NoEffect;
            }
            Move::Make(format!("E{px},{py}"))
        } else if button == ffi::RIGHT_BUTTON {
            ui.cur_visible = false;

            let px = (2.0 * ds.fromcoord_f(x) + 0.5) as i32;
            let py = (2.0 * ds.fromcoord_f(y) + 0.5) as i32;
            let mut dot = None;

            // A dot anywhere near: an arrow to it is picked up.
            'found: for py1 in py - 1..=py + 1 {
                for px1 in px - 1..=px + 1 {
                    if px1 >= 0
                        && px1 < state.sx
                        && py1 >= 0
                        && py1 < state.sy
                        && x >= ds.scoord(px1 - 1)
                        && x < ds.scoord(px1 + 1)
                        && y >= ds.scoord(py1 - 1)
                        && y < ds.scoord(py1 + 1)
                        && state.sp(px1, py1).flags & F_DOT != 0
                    {
                        dot = Some((px1, py1));
                        ui.srcx = px1;
                        ui.srcy = py1;
                        break 'found;
                    }
                }
            }

            // Otherwise the arrow of the nearest square, if it has
            // one.
            if dot.is_none() {
                let px = 2 * ds.fromcoord(x + ts) - 1;
                let py = 2 * ds.fromcoord(y + ts) - 1;
                if px >= 0 && px < state.sx && py >= 0 && py < state.sy {
                    let sp = state.sp(px, py);
                    if sp.flags & F_TILE_ASSOC != 0 {
                        dot = Some((sp.dotx, sp.doty));
                        ui.srcx = px;
                        ui.srcy = py;
                    }
                }
            }

            match dot {
                Some((dotx, doty)) => {
                    ui.dragging = true;
                    ui.dx = x;
                    ui.dy = y;
                    ui.dotx = dotx;
                    ui.doty = doty;
                    Move::UiUpdate
                }
                None => Move::NoEffect,
            }
        } else if button == ffi::RIGHT_DRAG && ui.dragging {
            ui.dx = x;
            ui.dy = y;
            Move::UiUpdate
        } else if button == ffi::RIGHT_RELEASE && ui.dragging {
            // A drag ends on one square.
            let px = 2 * ds.fromcoord(x + ts) - 1;
            let py = 2 * ds.fromcoord(y + ts) - 1;
            drop_arrow(state, ui, px, py)
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            let (mut cx, mut cy) = (ui.cur_x - 1, ui.cur_y - 1);
            let ret = move_cursor(
                button,
                &mut cx,
                &mut cy,
                state.sx - 2,
                state.sy - 2,
                false,
                Some(&mut ui.cur_visible),
            );
            ui.cur_x = cx + 1;
            ui.cur_y = cy + 1;
            if ui.dragging {
                ui.dx = ds.scoord(ui.cur_x);
                ui.dy = ds.scoord(ui.cur_y);
            }
            ret
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
            let sp = state.sp(ui.cur_x, ui.cur_y);
            if ui.dragging {
                let (px, py) = (ui.cur_x, ui.cur_y);
                drop_arrow(state, ui, px, py)
            } else if sp.flags & F_DOT != 0 {
                ui.dragging = true;
                ui.dx = ds.scoord(ui.cur_x);
                ui.dy = ds.scoord(ui.cur_y);
                ui.dotx = ui.cur_x;
                ui.srcx = ui.cur_x;
                ui.doty = ui.cur_y;
                ui.srcy = ui.cur_y;
                Move::UiUpdate
            } else if sp.flags & F_TILE_ASSOC != 0 {
                assert!(state.kind(ui.cur_x, ui.cur_y) == Kind::Tile);
                ui.dragging = true;
                ui.dx = ds.scoord(ui.cur_x);
                ui.dy = ds.scoord(ui.cur_y);
                ui.dotx = sp.dotx;
                ui.doty = sp.doty;
                ui.srcx = ui.cur_x;
                ui.srcy = ui.cur_y;
                Move::UiUpdate
            } else if state.kind(ui.cur_x, ui.cur_y) == Kind::Edge
                && edge_placement_legal(state, ui.cur_x, ui.cur_y)
            {
                Move::Make(format!("E{},{}", ui.cur_x, ui.cur_y))
            } else {
                Move::Unused
            }
        } else {
            Move::Unused
        }
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let mut ret = state.clone();
        let mut p = mv;
        let mut currently_solving = false;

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
                b'E' | b'U' | b'M' => {
                    let ([x, y], rest) = numbers::<2>(p)?;
                    p = rest;
                    if !ret.inui(x, y) {
                        return None;
                    }
                    let sp = ret.at(x, y);
                    match c {
                        b'E' => {
                            if ret.kind(x, y) != Kind::Edge {
                                return None;
                            }
                            ret.grid[sp].flags ^= F_EDGE_SET;
                        }
                        b'U' => {
                            if ret.kind(x, y) != Kind::Tile || ret.grid[sp].flags & F_TILE_ASSOC == 0 {
                                return None;
                            }
                            // (Solve's moves are tile by tile.)
                            if currently_solving {
                                remove_assoc(&mut ret, sp);
                            } else {
                                remove_assoc_with_opposite(&mut ret, sp);
                            }
                        }
                        _ => {
                            if ret.grid[sp].flags & F_DOT == 0 {
                                return None;
                            }
                            ret.grid[sp].flags ^= F_DOT_HOLD;
                        }
                    }
                }
                b'A' | b'a' => {
                    let ([x, y, ax, ay], rest) = numbers::<4>(p)?;
                    p = rest;
                    if !ret.inui(x, y) || !ret.inui(ax, ay) {
                        return None;
                    }
                    let dot = ret.at(ax, ay);
                    if ret.grid[dot].flags & F_DOT == 0 || ret.grid[dot].flags & F_DOT_HOLD != 0 {
                        return None;
                    }

                    for dx in -1..=1 {
                        for dy in -1..=1 {
                            if ret.kind(x + dx, y + dy) != Kind::Tile {
                                continue;
                            }
                            let sp = ret.at(x + dx, y + dy);
                            let s = &ret.grid[sp];
                            if s.flags & F_TILE_ASSOC != 0 && ret.sp(s.dotx, s.doty).flags & F_DOT_HOLD != 0 {
                                continue;
                            }
                            if currently_solving {
                                add_assoc(&mut ret, sp, dot);
                            } else {
                                add_assoc_with_opposite(&mut ret, sp, dot);
                            }
                        }
                    }
                }
                b'S' => {
                    ret.used_solve = true;
                    currently_solving = true;
                }
                _ => return None,
            }

            match p.first() {
                Some(&b';') => p = &p[1..],
                Some(_) => return None,
                None => {}
            }
        }
        if check_complete(&ret, None) {
            ret.completed = true;
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        (tilesize * 2 + params.w * tilesize, tilesize * 2 + params.h * tilesize)
    }

    fn set_size(dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
        assert!(tilesize > 0);
        assert!(ds.bl.is_none() && ds.blmirror.is_none() && ds.cur_bl.is_none());
        ds.bl = Some(dr.blitter_new(tilesize, tilesize));
        ds.blmirror = Some(dr.blitter_new(tilesize, tilesize));
        ds.cur_bl = Some(dr.blitter_new(tilesize, tilesize));
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        // (Only for a background that is not pure white: the highlight
        // and lowlight it makes are overwritten.)
        fe.mkhighlight(&mut ret, COL_BACKGROUND as usize, COL_WHITEBG as usize, COL_BLACKBG as usize);

        let at = |col: i32, i: usize| col as usize * 3 + i;
        for i in 0..3 {
            ret[at(COL_WHITEDOT, i)] = 1.0;
            ret[at(COL_WHITEBG, i)] = 1.0;
            ret[at(COL_BLACKDOT, i)] = 0.0;
            ret[at(COL_BLACKBG, i)] = ret[at(COL_BACKGROUND, i)] * 0.3;
            ret[at(COL_GRID, i)] = ret[at(COL_BACKGROUND, i)] * 0.8;
            ret[at(COL_EDGE, i)] = 0.0;
            ret[at(COL_ARROW, i)] = 0.0;
        }

        ret[at(COL_CURSOR, 0)] = (ret[at(COL_BACKGROUND, 0)] * 1.4).min(1.0);
        ret[at(COL_CURSOR, 1)] = ret[at(COL_BACKGROUND, 0)] * 0.8;
        ret[at(COL_CURSOR, 2)] = ret[at(COL_BACKGROUND, 0)] * 0.8;
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        let wh = (state.w * state.h) as usize;
        DrawState {
            started: false,
            w: state.w,
            h: state.h,
            tilesize: 0,
            grid: vec![0xFFFF_FFFF; wh],
            dx: vec![0; wh],
            dy: vec![0; wh],
            bl: None,
            blmirror: None,
            dragging: false,
            dragx: 0,
            dragy: 0,
            oppx: 0,
            oppy: 0,
            colour_scratch: vec![0; wh],
            cx: 0,
            cy: 0,
            cur_visible: false,
            cur_bl: None,
        }
    }

    fn free_drawstate(dr: &mut Drawing, ds: DrawState) {
        for bl in [ds.cur_bl, ds.blmirror, ds.bl].into_iter().flatten() {
            dr.blitter_free(bl);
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
        let ts = ds.tilesize;
        let cs = ds.dot_size();
        let et = ds.edge_thickness();
        let flashing = flash_time > 0.0 && (flash_time / FLASH_TIME) as i32 % 2 == 0;

        if ds.dragging {
            dr.blitter_load(ds.blmirror.as_ref().expect("a blitter"), ds.oppx, ds.oppy);
            dr.update(ds.oppx, ds.oppy, ts, ts);
            dr.blitter_load(ds.bl.as_ref().expect("a blitter"), ds.dragx, ds.dragy);
            dr.update(ds.dragx, ds.dragy, ts, ts);
            ds.dragging = false;
        }
        if ds.cur_visible {
            dr.blitter_load(ds.cur_bl.as_ref().expect("a blitter"), ds.cx, ds.cy);
            dr.update(ds.cx, ds.cy, cs * 2 + 1, cs * 2 + 1);
            ds.cur_visible = false;
        }

        if !ds.started {
            let b = ds.border();
            dr.rect(b - et + 1, b - et + 1, w * ts + et * 2 - 1, h * ts + et * 2 - 1, COL_EDGE);
            dr.update(0, 0, b * 2 + w * ts, b * 2 + h * ts);
            ds.started = true;
        }

        check_complete(state, Some(&mut ds.colour_scratch));

        let edge = |x: i32, y: i32| state.sp(x, y).flags & F_EDGE_SET != 0;
        for y in 0..h {
            for x in 0..w {
                let mut flags = 0u64;
                let (mut ddx, mut ddy) = (0, 0);
                let at = (y * w + x) as usize;

                // The edges of this square,
                if edge(x * 2, y * 2 + 1) {
                    flags |= DRAW_EDGE_L;
                }
                if edge(x * 2 + 2, y * 2 + 1) {
                    flags |= DRAW_EDGE_R;
                }
                if edge(x * 2 + 1, y * 2) {
                    flags |= DRAW_EDGE_U;
                }
                if edge(x * 2 + 1, y * 2 + 2) {
                    flags |= DRAW_EDGE_D;
                }

                // and the ends of its neighbours' edges at its corners.
                if (x > 0 && edge(x * 2 - 1, y * 2)) || (y > 0 && edge(x * 2, y * 2 - 1)) {
                    flags |= DRAW_CORNER_UL;
                }
                if (x + 1 < w && edge(x * 2 + 3, y * 2)) || (y > 0 && edge(x * 2 + 2, y * 2 - 1)) {
                    flags |= DRAW_CORNER_UR;
                }
                if (x > 0 && edge(x * 2 - 1, y * 2 + 2)) || (y + 1 < h && edge(x * 2, y * 2 + 3)) {
                    flags |= DRAW_CORNER_DL;
                }
                if (x + 1 < w && edge(x * 2 + 3, y * 2 + 2)) || (y + 1 < h && edge(x * 2 + 2, y * 2 + 3)) {
                    flags |= DRAW_CORNER_DR;
                }

                // A square of a finished region has the colour of its
                // dot, but not during a flash.
                let tile = state.at(x * 2 + 1, y * 2 + 1);
                let sp = &state.grid[tile];
                let opp = if sp.flags & F_TILE_ASSOC != 0 { tile_opposite(state, tile) } else { None };
                if ds.colour_scratch[at] != 0 && !flashing {
                    flags |= if ds.colour_scratch[at] == 2 { DRAW_BLACK } else { DRAW_WHITE };
                }

                // A square that belongs to a dot and is not in a
                // finished region has an arrow pointing to the dot,
                // unless it is the one being dragged from, or its
                // opposite.
                if sp.flags & F_TILE_ASSOC != 0 && ds.colour_scratch[at] == 0 {
                    let is_src = |i: usize| ui.dragging && state.xy(i) == (ui.srcx, ui.srcy);
                    if !is_src(tile)
                        && !opp.is_some_and(is_src)
                        && (sp.doty != y * 2 + 1 || sp.dotx != x * 2 + 1)
                    {
                        flags |= DRAW_ARROW;
                        ddy = sp.doty - (y * 2 + 1);
                        ddx = sp.dotx - (x * 2 + 1);
                    }
                }

                // The nine places a dot could be.
                for dy in 0..3 {
                    for dx in 0..3 {
                        let sp = state.sp(x * 2 + dx, y * 2 + dy);
                        if sp.flags & F_DOT != 0 {
                            let dotval = if sp.flags & F_DOT_BLACK != 0 { DOT_BLACK } else { DOT_WHITE };
                            flags |= dotval << (DOT_SHIFT_C + DOT_SHIFT_M * (dy * 3 + dx) as u32);
                        }
                    }
                }

                // The cursor on this square (on an edge or a corner it
                // is drawn below).
                if ui.cur_visible && ui.cur_x == x * 2 + 1 && ui.cur_y == y * 2 + 1 && sp.flags & F_DOT == 0 {
                    flags |= DRAW_CURSOR;
                }

                if ds.grid[at] != flags || ds.dx[at] != ddx || ds.dy[at] != ddy {
                    draw_square(dr, ds, x, y, flags, ddx, ddy);
                    ds.grid[at] = flags;
                    ds.dx[at] = ddx;
                    ds.dy[at] = ddy;
                }
            }
        }

        // The cursor elsewhere, over what is there, which is put back
        // before the next drawing.
        if ui.cur_visible {
            let sp = state.sp(ui.cur_x, ui.cur_y);
            ds.cur_visible = true;
            ds.cx = ds.scoord(ui.cur_x) - cs;
            ds.cy = ds.scoord(ui.cur_y) - cs;
            dr.blitter_save(ds.cur_bl.as_ref().expect("a blitter"), ds.cx, ds.cy);
            if sp.flags & F_DOT != 0 {
                dr.circle(ds.scoord(ui.cur_x), ds.scoord(ui.cur_y), cs, COL_CURSOR, COL_BLACKDOT);
            } else if state.kind(ui.cur_x, ui.cur_y) != Kind::Tile {
                let dx = if ui.cur_x % 2 != 0 { cs } else { cs / 3 };
                let dy = if ui.cur_y % 2 != 0 { cs } else { cs / 3 };
                dr.rect(
                    ds.scoord(ui.cur_x) - dx,
                    ds.scoord(ui.cur_y) - dy,
                    dx * 2 + 1,
                    dy * 2 + 1,
                    COL_CURSOR,
                );
            }
            dr.update(ds.cx, ds.cy, cs * 2 + 1, cs * 2 + 1);
        }

        if ui.dragging {
            ds.dragging = true;
            ds.dragx = ui.dx - ts / 2;
            ds.dragy = ui.dy - ts / 2;
            // The opposite point across the dot.
            let (dotx, doty) = (ds.scoord(ui.dotx), ds.scoord(ui.doty));
            let (oppx, oppy) = (2 * dotx - ui.dx, 2 * doty - ui.dy);
            ds.oppx = oppx - ts / 2;
            ds.oppy = oppy - ts / 2;

            dr.blitter_save(ds.bl.as_ref().expect("a blitter"), ds.dragx, ds.dragy);
            dr.clip(ds.dragx, ds.dragy, ts, ts);
            draw_arrow(dr, ds, ui.dx, ui.dy, dotx - ui.dx, doty - ui.dy, COL_ARROW);
            dr.unclip();
            dr.update(ds.dragx, ds.dragy, ts, ts);

            dr.blitter_save(ds.blmirror.as_ref().expect("a blitter"), ds.oppx, ds.oppy);
            dr.clip(ds.oppx, ds.oppy, ts, ts);
            draw_arrow(dr, ds, oppx, oppy, dotx - oppx, doty - oppy, COL_ARROW);
            dr.unclip();
            dr.update(ds.oppx, ds.oppy, ts, ts);
        }
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.completed && new.completed && !new.used_solve {
            3.0 * FLASH_TIME
        } else {
            0.0
        }
    }

    fn cursor_location(
        ui: &Ui,
        ds: &DrawState,
        state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        if !ui.cur_visible {
            return None;
        }
        let cs = ds.dot_size();
        let (sx, sy) = (ds.scoord(ui.cur_x), ds.scoord(ui.cur_y));
        if state.sp(ui.cur_x, ui.cur_y).flags & F_DOT != 0 || state.kind(ui.cur_x, ui.cur_y) == Kind::Tile {
            Some((sx - cs, sy - cs, 2 * cs + 1, 2 * cs + 1))
        } else {
            let dx = if ui.cur_x % 2 != 0 { cs } else { cs / 3 };
            let dy = if ui.cur_y % 2 != 0 { cs } else { cs / 3 };
            Some((sx - dx, sy - dy, dx * 2 + 1, dy * 2 + 1))
        }
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

const PRESETS: [Params; 6] = [
    Params { w: 7, h: 7, diff: DIFF_NORMAL },
    Params { w: 7, h: 7, diff: DIFF_UNREASONABLE },
    Params { w: 10, h: 10, diff: DIFF_NORMAL },
    Params { w: 10, h: 10, diff: DIFF_UNREASONABLE },
    Params { w: 15, h: 15, diff: DIFF_NORMAL },
    Params { w: 15, h: 15, diff: DIFF_UNREASONABLE },
];

crate::export_game!(galaxies, Galaxies);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): each galaxy in turn
// fills with the victory tint from its centre outwards, so that the two
// halves are seen to grow as mirror images of one another, and the
// centre sparkles when it is full.

use crate::celebrate as party;

/// How long one galaxy takes to fill, and the longest all of them take.
const SCENE_FILL: f32 = 0.7;
const SCENE_SHOW: f32 = 4.5;

/// The gap between one galaxy starting to fill and the next.
fn scene_gap(count: usize) -> f32 {
    if count < 2 {
        0.0
    } else {
        (SCENE_FILL * 0.6).min((SCENE_SHOW - SCENE_FILL) / (count - 1) as f32)
    }
}

fn scene_length(state: &State) -> f32 {
    scene_gap(state.dots.len()) * state.dots.len().saturating_sub(1) as f32 + SCENE_FILL + 1.2
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize;
    if ts < 6 {
        return;
    }
    let (w, h) = (state.w, state.h);
    // A side of a tile is a border if it has an edge drawn on it or is
    // the edge of the board.
    let fenced = |x: i32, y: i32| {
        x <= 0 || y <= 0 || x >= state.sx - 1 || y >= state.sy - 1 || state.sp(x, y).flags & F_EDGE_SET != 0
    };
    let gap = scene_gap(state.dots.len());
    let mut taken = vec![false; (w * h) as usize];
    for (i, &dot) in state.dots.iter().enumerate() {
        let (gx, gy) = state.xy(dot);
        // The galaxy: the tiles reached from those the dot is on without
        // crossing a border.
        let across = |g: i32| if g % 2 == 1 { (g - 1) / 2..(g - 1) / 2 + 1 } else { g / 2 - 1..g / 2 + 1 };
        let mut tiles: Vec<(i32, i32)> = Vec::new();
        for ty in across(gy) {
            for tx in across(gx) {
                if tx >= 0 && tx < w && ty >= 0 && ty < h && !taken[(ty * w + tx) as usize] {
                    taken[(ty * w + tx) as usize] = true;
                    tiles.push((tx, ty));
                }
            }
        }
        let mut next = 0;
        while next < tiles.len() {
            let (tx, ty) = tiles[next];
            next += 1;
            for (dx, dy) in [(0, -1), (1, 0), (0, 1), (-1, 0)] {
                let (nx, ny) = (tx + dx, ty + dy);
                if !fenced(2 * tx + 1 + dx, 2 * ty + 1 + dy) && !taken[(ny * w + nx) as usize] {
                    taken[(ny * w + nx) as usize] = true;
                    tiles.push((nx, ny));
                }
            }
        }

        let since = t - gap * i as f32;
        if since <= 0.0 {
            continue;
        }
        // One circle grows from the dot until it covers the furthest
        // corner of the galaxy, and each tile shows the part of it that
        // falls inside its borders: the tint spreads smoothly, and by the
        // same amount on both sides of the dot.
        let (cx, cy) = (ds.coord(0) + gx * ts / 2, ds.coord(0) + gy * ts / 2);
        let furthest = tiles
            .iter()
            .map(|&(tx, ty)| {
                let (dx, dy) = ((2 * tx + 1 - gx).abs() + 1, (2 * ty + 1 - gy).abs() + 1);
                unsafe { crate::sys::sqrt((dx * dx + dy * dy) as f64) as f32 }
            })
            .fold(1.0f32, f32::max);
        let radius = (furthest * ts as f32 / 2.0 * party::phase(since, 0.0, SCENE_FILL)) as i32;
        let edge = ds.edge_thickness() + 1;
        if radius >= 1 {
            for &(tx, ty) in &tiles {
                let (px, py) = (2 * tx + 1, 2 * ty + 1);
                let inset = |fence: bool| if fence { edge } else { 0 };
                let (l, r) = (inset(fenced(px - 1, py)), inset(fenced(px + 1, py)));
                let (u, d) = (inset(fenced(px, py - 1)), inset(fenced(px, py + 1)));
                dr.clip(ds.coord(tx) + l, ds.coord(ty) + u, ts - l - r, ts - u - d);
                dr.circle(cx, cy, radius, party::TINT, party::TINT);
                dr.unclip();
            }
        }
        // The dot again, over the tint, and its sparkle once full.
        dr.circle(cx, cy, ds.dot_size(), party::VICTORY, party::INK);
        party::glint(dr, cx as f32, cy as f32, ts as f32 * 0.9, (since - SCENE_FILL) / 0.6, party::GOLD);
    }
    dr.update(0, 0, (w + 2) * ts, (h + 2) * ts);
}

pub static SCENE: party::Scene = crate::scene!(c"Galaxies", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};
    use crate::util::with_original_generators;
    use core::ffi::{c_char, c_int, c_void};

    extern "C" {
        /// The original C implementation.
        static cref_galaxies: GameTable;
        fn cref_random_new(seed: *const c_char, len: c_int) -> *mut RandomState;
        fn cref_random_free(rs: *mut RandomState);
        fn free(p: *mut c_void);
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_galaxies) }
    }

    const KEYS: &str = "hH\u{8}\u{1b}";

    fn params(text: &str) -> Params {
        let mut p = Galaxies::default_params();
        Galaxies::decode_params(&mut p, text.as_bytes());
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
        assert_eq!(Galaxies::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let made = Galaxies::new_desc(&p, &mut rs, false);
        assert_eq!(Galaxies::validate_desc(&p, made.desc.as_bytes()), None, "{}", made.desc);
        (made.desc, made.aux.unwrap())
    }

    #[test]
    fn descriptions_match_c() {
        for (p, seeds) in [
            ("7x7dn", 6),
            ("7x7du", 6),
            ("10x10dn", 4),
            ("10x10du", 4),
            ("15x15dn", 2),
            ("3x3dn", 4),
            ("9x5dn", 4),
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
            let p = Galaxies::encode_params(p, true);
            for seed in 0..3 {
                compare(c(), &galaxies, Some(&p), &format!("preset{i}-{seed}"), seed, 300, KEYS);
            }
        }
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
        let text = |state: &State| (Galaxies::text_format(state), Galaxies::status(state));
        let mut out = vec![text(&state)];
        for (k, mv) in moves.iter().enumerate() {
            state = Galaxies::execute_move(&state, mv.as_bytes()).ok_or(k)?;
            out.push(text(&state));
        }
        Ok(out)
    }

    /// What the C's Solve says, after some moves, or why it cannot
    /// (nothing, when it gives no reason).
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
            let out = if !mv.is_null() {
                let out = CStr::from_ptr(mv).to_str().unwrap().into();
                free(mv as *mut c_void);
                Ok(out)
            } else if err.is_null() {
                Err(String::new())
            } else {
                Err(CStr::from_ptr(err).to_str().unwrap().into())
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
        Galaxies::solve(&state, &curr, None).map_err(|e| e.to_str().unwrap().into())
    }

    fn game(p: &str, desc: &str) -> State {
        let p = params(p);
        assert_eq!(Galaxies::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Galaxies::new_game(&p, desc.as_bytes())
    }

    fn played(state: &State, mv: &str) -> State {
        Galaxies::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    /// The generator's answer without its arrows.
    fn edges_of(aux: &str) -> String {
        let moves: Vec<&str> = aux.split(';').filter(|m| !m.starts_with('a')).collect();
        moves.join(";")
    }

    /// How the solver rates a description.
    fn grade(p: &str, desc: &str, maxdiff: i32) -> i32 {
        solver_state(&mut game(p, desc), maxdiff)
    }

    /// Four squares by three: a block of six on the left with its dot
    /// on the edge in the middle of it, a pair at the top right with
    /// its dot on the edge between, and a block of four under that with
    /// its dot on the corner in the middle.
    const SMALL: &str = "fjk";
    /// The edges that finish it.
    const SMALL_EDGES: [&str; 5] = ["E4,1", "E4,3", "E4,5", "E5,2", "E7,2"];

    fn small() -> State {
        game("4x3dn", SMALL)
    }

    fn drawstate(state: &State) -> DrawState {
        let wh = (state.w * state.h) as usize;
        DrawState {
            started: false,
            w: state.w,
            h: state.h,
            tilesize: 32,
            grid: vec![0xFFFF_FFFF; wh],
            dx: vec![0; wh],
            dy: vec![0; wh],
            bl: None,
            blmirror: None,
            dragging: false,
            dragx: 0,
            dragy: 0,
            oppx: 0,
            oppy: 0,
            colour_scratch: vec![0; wh],
            cx: 0,
            cy: 0,
            cur_visible: false,
            cur_bl: None,
        }
    }

    /// The pixel of a place on the doubled grid, at the size of
    /// `drawstate`.
    fn px(x: i32) -> i32 {
        32 + 16 * x
    }

    #[test]
    fn matches_c_on_other_sizes() {
        for p in ["3x3dn", "3x4du", "4x4du", "5x9dn", "12x6du", "9x13dn", "20x20dn", "3x15du"] {
            for seed in 0..3 {
                compare(c(), &galaxies, Some(p), &format!("other{seed}"), seed, 250, KEYS);
            }
        }
    }

    #[test]
    fn params_match_c() {
        for text in ["7x7dn", "7x7du", "10", "15x10", "9du", "12x5dn", "8x8dx", "8x8d", "0x0", "", "5x", "x5"]
        {
            let p = params(text);
            for full in [false, true] {
                let c_text: String = with_c_params(text, |cp| unsafe {
                    let t = c().0.encode_params.unwrap()(cp, full);
                    let out = CStr::from_ptr(t).to_str().unwrap().into();
                    free(t as *mut c_void);
                    out
                });
                assert_eq!(Galaxies::encode_params(&p, full), c_text, "{text} {full}");
            }
        }
        let p = params("12x5du");
        assert_eq!((p.w, p.h, p.diff), (12, 5, DIFF_UNREASONABLE));
        assert_eq!(Galaxies::encode_params(&p, false), "12x5");
        assert_eq!(Galaxies::encode_params(&p, true), "12x5du");
        // With no difficulty given it is Normal, whatever it was.
        let mut p = params("12x5du");
        Galaxies::decode_params(&mut p, b"9");
        assert_eq!((p.w, p.h, p.diff), (9, 9, DIFF_NORMAL));
    }

    #[test]
    fn params_are_validated_as_in_c() {
        for text in ["7x7", "3x3", "2x7", "7x2", "0x0", "3x100", "50000x50000", "23170x23170", "23171x23171"]
        {
            let p = params(text);
            for full in [false, true] {
                let ours = Galaxies::validate_params(&p, full).map(|e| e.to_str().unwrap().to_string());
                assert_eq!(ours, c_validate_params(text, full), "{text} {full}");
            }
        }
        assert_eq!(
            Galaxies::validate_params(&params("2x7"), false),
            Some(c"Width and height must both be at least 3")
        );
        assert_eq!(
            Galaxies::validate_params(&params("50000x50000"), false),
            Some(c"Width times height must not be unreasonably large")
        );
    }

    #[test]
    fn presets_are_the_six_of_the_c() {
        let names: Vec<String> = (0..).map_while(Galaxies::fetch_preset).map(|(name, _)| name).collect();
        assert_eq!(
            names,
            [
                "7x7 Normal",
                "7x7 Unreasonable",
                "10x10 Normal",
                "10x10 Unreasonable",
                "15x15 Normal",
                "15x15 Unreasonable"
            ]
        );
        assert!(Galaxies::fetch_preset(-1).is_none());
        let d = Galaxies::default_params();
        assert_eq!(Galaxies::encode_params(&d, true), "7x7dn");
        let (_, p) = Galaxies::fetch_preset(3).unwrap();
        assert_eq!(Galaxies::encode_params(&p, true), "10x10du");
    }

    #[test]
    fn configuration_shows_the_parameters() {
        let items = Galaxies::configure(&params("12x5du"));
        assert_eq!(items.len(), 3);
        assert!(matches!(&items[0], ConfigItem::String { value, .. } if value == "12"));
        assert!(matches!(&items[1], ConfigItem::String { value, .. } if value == "5"));
        assert!(matches!(&items[2], ConfigItem::Choices { selected: 1, .. }));
    }

    #[test]
    fn descriptions_are_validated_as_in_c() {
        let (good, _) = rust_desc("5x5dn", "validate");
        let mut cases: Vec<(&str, Vec<u8>)> = vec![
            ("5x5dn", good.clone().into_bytes()),
            ("4x3dn", SMALL.into()),
            // No dots at all is a game, if not one with an answer.
            ("3x3dn", vec![]),
            ("3x3dn", b"a".to_vec()),
            // A black dot, as the picture generator of the C would
            // make.
            ("4x3dn", b"fJk".to_vec()),
            ("4x3dn", b"FJK".to_vec()),
            // Dots next to each other.
            ("3x3dn", b"aa".to_vec()),
            ("3x3dn", b"ab".to_vec()),
            ("3x3dn", b"ac".to_vec()),
            ("3x3dn", b"ae".to_vec()),
            ("3x3dn", b"af".to_vec()),
            ("3x3dn", b"ak".to_vec()),
            // The last place of the board, and one past it.
            ("3x3dn", b"y".to_vec()),
            ("3x3dn", b"za".to_vec()),
            ("3x3dn", b"zz".to_vec()),
            ("3x3dn", b"z".to_vec()),
            ("3x3dn", b"yy".to_vec()),
            ("4x3dn", b"zj".to_vec()),
            ("4x3dn", b"zk".to_vec()),
            ("4x3dn", b"fjk1".to_vec()),
            ("4x3dn", b"f,j".to_vec()),
            ("4x3dn", b"fj k".to_vec()),
            ("4x3dn", b"fjZ".to_vec()),
            ("4x3dn", b"fj{".to_vec()),
            ("4x3dn", b"fj`".to_vec()),
            ("4x3dn", b"fj@".to_vec()),
        ];
        // The good one with each character changed, dropped or
        // doubled.
        let g = good.as_bytes();
        for i in 0..g.len() {
            for ch in *b"abzA0-" {
                let mut d = g.to_vec();
                d[i] = ch;
                cases.push(("5x5dn", d));
            }
            let mut d = g.to_vec();
            d.remove(i);
            cases.push(("5x5dn", d));
            let mut d = g.to_vec();
            d.insert(i, g[i]);
            cases.push(("5x5dn", d));
        }
        // And at random.
        let mut rs = RandomState::new(b"descriptions");
        for _ in 0..600 {
            let len = rs.upto(8) as usize;
            let d = (0..len).map(|_| b"aabcdefghijklmnyzAQ1"[rs.upto(20) as usize]).collect();
            cases.push(("4x3dn", d));
        }
        let mut refused = 0;
        for (p, desc) in &cases {
            let ours = Galaxies::validate_desc(&params(p), desc).map(|e| e.to_str().unwrap().to_string());
            assert_eq!(ours, c_validate_desc(p, desc), "{p} {:?}", String::from_utf8_lossy(desc));
            refused += ours.is_some() as i32;
        }
        assert!(refused > 100 && refused < cases.len() as i32 - 100);
        let p = params("3x3dn");
        assert_eq!(Galaxies::validate_desc(&p, b"a!"), Some(c"Invalid character in game description"));
        assert_eq!(Galaxies::validate_desc(&p, b"za"), Some(c"Too much data to fit in grid"));
        assert_eq!(Galaxies::validate_desc(&p, b"aa"), Some(c"Dots too close together"));
    }

    #[test]
    fn games_read_and_print_as_in_c() {
        for (p, desc) in [("4x3dn", SMALL), ("4x3dn", "fJk"), ("3x3dn", ""), ("3x3dn", "m")] {
            assert_eq!(rust_play(p, desc, &[]), c_play(p, desc, &[]), "{p} {desc}");
        }
        for (p, seed) in [("7x7dn", "print0"), ("10x10du", "print1"), ("9x4dn", "print2")] {
            let (desc, aux) = rust_desc(p, seed);
            let ours = rust_play(p, &desc, &[&aux]).unwrap();
            assert_eq!(Ok(&ours), c_play(p, &desc, &[&aux]).as_ref(), "{p} {seed}");
            assert_eq!((ours[0].1, ours[1].1), (0, 1));
        }
        let text = Galaxies::text_format(&small());
        assert_eq!(
            text,
            "\
+-+-+-+-+
|     o |
+ + + + +
| o     |
+ + + o +
|       |
+-+-+-+-+
"
        );
    }

    #[test]
    fn moves_play_as_in_c() {
        // Edges, arrows, holds and Solve's own moves, at random and
        // often wrong, one after another on both.
        let mut rs = RandomState::new(b"moves");
        let (mut ntaken, mut nrefused) = (0, 0);
        for round in 0..40 {
            let (p, desc) = match round % 4 {
                0 => ("4x3dn".to_string(), SMALL.to_string()),
                1 => ("7x7dn".to_string(), rust_desc("7x7dn", &format!("moves{round}")).0),
                2 => ("5x8du".to_string(), rust_desc("5x8du", &format!("moves{round}")).0),
                _ => ("3x3dn".to_string(), rust_desc("3x3dn", &format!("moves{round}")).0),
            };
            let state = game(&p, &desc);
            let mut moves: Vec<String> = Vec::new();
            for _ in 0..60 {
                // On the board, mostly.
                let coord = |rs: &mut RandomState, limit: i32| {
                    if rs.upto(12) == 0 {
                        rs.upto(limit as c_ulong + 3) as i32 - 1
                    } else {
                        1 + rs.upto(limit as c_ulong - 2) as i32
                    }
                };
                let (x, y) = (coord(&mut rs, state.sx), coord(&mut rs, state.sy));
                let dot = state.dots[rs.upto(state.dots.len() as c_ulong) as usize];
                let (dx, dy) = if rs.upto(8) == 0 {
                    (coord(&mut rs, state.sx), coord(&mut rs, state.sy))
                } else {
                    state.xy(dot)
                };
                let one = match rs.upto(10) {
                    0..=2 => format!("E{x},{y}"),
                    3..=5 => format!("A{x},{y},{dx},{dy}"),
                    6 => format!("a{x},{y},{dx},{dy}"),
                    7 => format!("U{x},{y}"),
                    8 => format!("M{dx},{dy}"),
                    _ => format!("S;A{x},{y},{dx},{dy};U{x},{y};a{x},{y},{dx},{dy}"),
                };
                // Sometimes two in one.
                match moves.last_mut() {
                    Some(last) if rs.upto(6) == 0 => *last = format!("{last};{one}"),
                    _ => moves.push(one),
                }
            }
            // Each move on its own first, so that the refused ones do
            // not end the game, then those that were taken in a row.
            let mut taken = Vec::new();
            let mut at = state.clone();
            for mv in &moves {
                let ours = Galaxies::execute_move(&at, mv.as_bytes());
                let mut all: Vec<&str> = taken.clone();
                all.push(mv);
                let theirs = c_play(&p, &desc, &all);
                match ours {
                    Some(next) => {
                        let theirs =
                            theirs.unwrap_or_else(|k| panic!("{p} {desc}: the C refuses {}", all[k]));
                        let last = theirs.last().unwrap();
                        assert_eq!(
                            (Galaxies::text_format(&next), Galaxies::status(&next)),
                            *last,
                            "{p} {desc} {mv}"
                        );
                        taken.push(mv.as_str());
                        at = next;
                    }
                    None => assert_eq!(theirs.err(), Some(taken.len()), "{p} {desc} {mv}"),
                }
            }
            ntaken += taken.len();
            nrefused += moves.len() - taken.len();
        }
        assert!(ntaken > 800 && nrefused > 500, "{ntaken} {nrefused}");
    }

    #[test]
    fn bad_moves_are_refused_as_in_c() {
        for mv in [
            "",
            "E2,1",
            "E0,1",
            "E8,1",
            "E1,1",
            "E2,2",
            "E-2,1",
            "E2,1;",
            "E2,1;;",
            "E2,1x",
            "E2,1;E2,1",
            "E",
            "E2",
            "E2,",
            "E,1",
            "E 2,1",
            "E2, 1",
            "E2 ,1",
            "E+2,1",
            "E02,01",
            "E2.0,1",
            "U1,3",
            "A1,3,2,3;U1,3",
            "A1,3,2,3;U2,3",
            "A1,3,2,3;U3,3",
            "M2,3",
            "M1,3",
            "M2,3;M2,3",
            "M2,3;A1,3,2,3",
            "A1,3,2,3;M2,3;A1,3,2,3",
            "A1,3,2,3;M2,3;A1,3,6,4",
            "A1,3,2,3;M2,3;U1,3",
            "A1,3,2,3",
            "A1,3,1,3",
            "A1,3,2",
            "A1,3,2,3,4",
            "A0,3,2,3",
            "A1,6,2,3",
            "A1,3,0,3",
            "A1,3,2,6",
            "A2,3,2,3",
            "A2,2,2,3",
            "A7,1,2,3",
            "A1,1,6,1",
            "A5,3,6,1",
            "A5,3,6,4;A5,3,2,3",
            "a1,3,2,3",
            "S",
            "S;",
            "S;A1,1,6,1",
            "S;A5,3,6,4;U5,3",
            "S;A5,3,6,4;S;U7,5",
            "s",
            "X2,1",
            "D2,1",
            "C",
            "E4,1;E4,3;E4,5;E5,2;E7,2",
            "E4,1;E4,3;E4,5;E5,2;E7,2;A1,1,6,1",
            "E4,1;E4,3;E4,5;E5,2;E7,2;A5,1,6,1",
        ] {
            let ours = rust_play("4x3dn", SMALL, &[mv]);
            assert_eq!(ours, c_play("4x3dn", SMALL, &[mv]), "{mv:?}");
        }
        let s = small();
        assert!(Galaxies::execute_move(&s, b"E1,1").is_none());
        assert!(Galaxies::execute_move(&s, b"U1,3").is_none());
        assert!(Galaxies::execute_move(&s, b"M1,3").is_none());
        assert!(Galaxies::execute_move(&s, b"M2,3;A1,3,2,3").is_none());
        assert!(Galaxies::execute_move(&s, b"").is_some());
        // An arrow that cannot be (its other end would be off the
        // board) is no error, and changes nothing.
        let same = played(&s, "A1,1,6,1");
        assert_eq!(Galaxies::text_format(&same), Galaxies::text_format(&s));
        assert!(same.grid.iter().all(|sp| sp.flags & F_TILE_ASSOC == 0));
        // An arrow goes on with the one opposite it; Solve's go on
        // alone.
        let pair = played(&s, "A1,3,2,3");
        assert!(pair.sp(1, 3).flags & pair.sp(3, 3).flags & F_TILE_ASSOC != 0);
        let alone = played(&s, "S;A1,3,2,3");
        assert!(alone.sp(1, 3).flags & F_TILE_ASSOC != 0 && alone.sp(3, 3).flags & F_TILE_ASSOC == 0);
        assert!(alone.used_solve && !pair.used_solve);
        // No arrow goes into a region that is finished.
        let done = played(&s, &SMALL_EDGES.join(";"));
        let after = played(&done, "A5,1,6,1");
        assert!(after.grid.iter().all(|sp| sp.flags & F_TILE_ASSOC == 0));
    }

    #[test]
    fn solve_matches_c() {
        for moves in
            [&[][..], &["E2,1"], &["E4,1;E4,3", "A1,3,2,3"], &["E2,1;E3,2;E6,5", "A5,3,6,4;A1,1,2,3"]]
        {
            let ours = rust_solve("4x3dn", SMALL, moves);
            assert_eq!(ours, c_solve("4x3dn", SMALL, moves), "{moves:?}");
            let mut curr = small();
            for mv in moves {
                curr = played(&curr, mv);
            }
            let solved = played(&curr, &ours.unwrap());
            assert!(solved.completed && solved.used_solve);
            // Solve leaves edges only.
            assert!(solved.grid.iter().all(|sp| sp.flags & F_TILE_ASSOC == 0));
        }
        assert_eq!(rust_solve("4x3dn", SMALL, &[]).unwrap(), "S;E4,1;E4,3;E4,5;E5,2;E7,2");
        for (p, seed) in
            [("7x7dn", "solve0"), ("7x7du", "solve1"), ("10x10du", "solve2"), ("15x15dn", "solve3")]
        {
            let (desc, aux) = rust_desc(p, seed);
            let ours = rust_solve(p, &desc, &[]);
            assert_eq!(ours, c_solve(p, &desc, &[]), "{p} {seed}");
            // Without the generator's answer it is the solver's, which
            // is the same one (less the arrows the generator's has).
            assert_eq!(ours.unwrap(), edges_of(&aux));
            // From a wrong start, too.
            let wrong = ["E2,1;E3,2;E4,3;E6,5"];
            assert_eq!(rust_solve(p, &desc, &wrong), c_solve(p, &desc, &wrong), "{p} {seed}");
            // The generator's answer is taken as it is.
            let state = game(p, &desc);
            assert_eq!(Galaxies::solve(&state, &state, Some(aux.as_bytes())).unwrap(), edges_of(&aux));
        }
    }

    #[test]
    fn solve_gives_no_reason_when_it_cannot() {
        // No dots, a dot that cannot have the whole board, and two that
        // leave a square to neither: the C comes back with nothing, and
        // the midend puts its own words to that.
        for (p, desc) in [("3x3dn", ""), ("3x3dn", "a"), ("3x3dn", "ax")] {
            assert_eq!(rust_solve(p, desc, &[]), Err(String::new()), "{desc}");
            assert_eq!(c_solve(p, desc, &[]), Err(String::new()), "{desc}");
            assert_eq!(grade(p, desc, DIFF_UNREASONABLE), DIFF_IMPOSSIBLE);
        }
        // One with more than one answer is solved, one way: two dots
        // side by side in the middle of a board four wide, each of
        // which could have the corners.
        let (p, desc) = ("4x4dn", "za");
        if Galaxies::validate_desc(&params(p), desc.as_bytes()).is_none() {
            assert_eq!(rust_solve(p, desc, &[]), c_solve(p, desc, &[]));
        }
    }

    #[test]
    fn solver_grades_as_the_generator_asks() {
        for (p, want) in [
            ("7x7dn", DIFF_NORMAL),
            ("7x7du", DIFF_UNREASONABLE),
            ("10x10dn", DIFF_NORMAL),
            ("10x10du", DIFF_UNREASONABLE),
            ("15x15du", DIFF_UNREASONABLE),
            ("4x9du", DIFF_UNREASONABLE),
        ] {
            for seed in 0..4 {
                let (desc, _) = rust_desc(p, &format!("grade{seed}"));
                assert_eq!(grade(p, &desc, DIFF_UNREASONABLE), want, "{p} {seed}");
                // Without guessing, the harder ones are left
                // unfinished.
                let plain = grade(p, &desc, DIFF_NORMAL);
                assert_eq!(plain, if want == DIFF_NORMAL { DIFF_NORMAL } else { DIFF_UNFINISHED });
            }
        }
        assert_eq!(grade("4x3dn", SMALL, DIFF_NORMAL), DIFF_NORMAL);
    }

    #[test]
    fn left_clicks_draw_and_rub_out_edges() {
        let state = small();
        let ds = drawstate(&state);
        let mut ui = Galaxies::new_ui(Some(&state));
        ui.cur_visible = true;
        let mut click =
            |state: &State, x, y| Galaxies::interpret_move(state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON);
        // Just left of the line between the second and third columns,
        // in the top row, and just right of it.
        assert_eq!(click(&state, px(4) - 2, px(1)), Move::Make("E4,1".into()));
        assert_eq!(click(&state, px(4) + 5, px(1) + 3), Move::Make("E4,1".into()));
        // Nearer the line under the square than the one beside it.
        assert_eq!(click(&state, px(3) + 3, px(2) - 4), Move::Make("E3,2".into()));
        // The same move takes the edge off again.
        let with = played(&state, "E4,1");
        assert!(with.sp(4, 1).flags & F_EDGE_SET != 0);
        assert_eq!(click(&with, px(4) - 2, px(1)), Move::Make("E4,1".into()));
        assert!(played(&with, "E4,1").sp(4, 1).flags & F_EDGE_SET == 0);
        // No edge through a dot, or ending on one.
        assert_eq!(click(&state, px(2) + 2, px(3)), Move::NoEffect);
        assert_eq!(click(&state, px(6) - 1, px(3)), Move::NoEffect);
        assert_eq!(click(&state, px(5), px(4) + 1), Move::NoEffect);
        // The outline of the board is not the player's, nor anything
        // beyond it.
        assert_eq!(click(&state, px(0) + 1, px(1)), Move::Unused);
        assert_eq!(click(&state, px(1), px(0) + 1), Move::Unused);
        assert_eq!(click(&state, 5, px(1)), Move::Unused);
        assert_eq!(click(&state, px(8) + 20, px(5)), Move::Unused);
        assert_eq!(click(&state, px(8) - 1, px(5)), Move::Unused);
        // (A click hides the keyboard cursor.)
        assert!(!ui.cur_visible);
    }

    #[test]
    fn right_drags_carry_arrows() {
        let state = small();
        let ds = drawstate(&state);
        let mut ui = Galaxies::new_ui(Some(&state));
        let key =
            |state: &State, ui: &mut Ui, x, y, b| Galaxies::interpret_move(state, ui, Some(&ds), x, y, b);
        // From the dot of the pair to the square on its left.
        assert_eq!(key(&state, &mut ui, px(6), px(1), ffi::RIGHT_BUTTON), Move::UiUpdate);
        assert!(ui.dragging);
        assert_eq!((ui.dotx, ui.doty, ui.srcx, ui.srcy), (6, 1, 6, 1));
        assert_eq!(key(&state, &mut ui, px(5) + 3, px(1) + 2, ffi::RIGHT_DRAG), Move::UiUpdate);
        assert_eq!((ui.dx, ui.dy), (px(5) + 3, px(1) + 2));
        assert_eq!(key(&state, &mut ui, px(5), px(1), ffi::RIGHT_RELEASE), Move::Make("A5,1,6,1".into()));
        assert!(!ui.dragging);
        // To a square that has none opposite it across the dot:
        // nothing.
        assert_eq!(key(&state, &mut ui, px(6), px(1), ffi::RIGHT_BUTTON), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, px(5), px(3), ffi::RIGHT_RELEASE), Move::UiUpdate);
        assert!(!ui.dragging);
        // A drag and a release with no drag begun are not the game's.
        assert_eq!(key(&state, &mut ui, px(5), px(3), ffi::RIGHT_DRAG), Move::Unused);
        assert_eq!(key(&state, &mut ui, px(5), px(3), ffi::RIGHT_RELEASE), Move::Unused);
        // A square with no arrow, away from any dot: nothing to pick
        // up.
        assert_eq!(key(&state, &mut ui, px(1), px(1), ffi::RIGHT_BUTTON), Move::NoEffect);
        assert!(!ui.dragging);

        // With the arrow on, it is picked up from the far side of its
        // square (the near side is the dot's),
        let state = played(&state, "A5,1,6,1");
        assert!(state.sp(5, 1).flags & state.sp(7, 1).flags & F_TILE_ASSOC != 0);
        let pick = |ui: &mut Ui| {
            assert_eq!(key(&state, ui, px(5) - 12, px(1), ffi::RIGHT_BUTTON), Move::UiUpdate);
            assert_eq!((ui.dotx, ui.doty, ui.srcx, ui.srcy), (6, 1, 5, 1));
        };
        // and dropped where it was, stays;
        pick(&mut ui);
        assert_eq!(key(&state, &mut ui, px(5), px(1), ffi::RIGHT_RELEASE), Move::UiUpdate);
        // on the square opposite, moves there;
        pick(&mut ui);
        assert_eq!(
            key(&state, &mut ui, px(7), px(1), ffi::RIGHT_RELEASE),
            Move::Make("U5,1;A7,1,6,1".into())
        );
        // where it cannot be, or off the board, is taken off.
        pick(&mut ui);
        assert_eq!(key(&state, &mut ui, px(1), px(1), ffi::RIGHT_RELEASE), Move::Make("U5,1".into()));
        pick(&mut ui);
        assert_eq!(key(&state, &mut ui, 0, 0, ffi::RIGHT_RELEASE), Move::Make("U5,1".into()));
        pick(&mut ui);
        assert_eq!(
            key(&state, &mut ui, px(8) + 40, px(6) + 40, ffi::RIGHT_RELEASE),
            Move::Make("U5,1".into())
        );
        // Taking one off takes its opposite too.
        let off = played(&state, "U5,1");
        assert!(off.grid.iter().all(|sp| sp.flags & F_TILE_ASSOC == 0));
        // Near the dot it is a new arrow from the dot.
        assert_eq!(key(&state, &mut ui, px(5) + 4, px(1), ffi::RIGHT_BUTTON), Move::UiUpdate);
        assert_eq!((ui.srcx, ui.srcy), (6, 1));
    }

    #[test]
    fn keyboard_draws_edges_and_carries_arrows() {
        let state = small();
        let ds = drawstate(&state);
        let mut ui = Galaxies::new_ui(Some(&state));
        let key = |state: &State, ui: &mut Ui, b| Galaxies::interpret_move(state, ui, Some(&ds), 0, 0, b);
        let label = |state: &State, ui: &Ui| {
            Galaxies::current_key_label(ui, state, ffi::CURSOR_SELECT).to_str().unwrap()
        };
        // The first press shows the cursor, on the top left square.
        assert_eq!(label(&state, &ui), "");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.cur_visible);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 1));
        // A square with nothing on it.
        assert_eq!(label(&state, &ui), "");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::Unused);
        // It goes by half squares, and not off the board.
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_LEFT), Move::NoEffect);
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_UP), Move::NoEffect);
        assert_eq!((ui.cur_x, ui.cur_y), (1, 1));
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (2, 1));
        // On an edge.
        assert_eq!(label(&state, &ui), "Edge");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT2), Move::Make("E2,1".into()));
        let with = played(&state, "E2,1");
        assert_eq!(label(&with, &ui), "Clear");
        assert_eq!(key(&with, &mut ui, ffi::CURSOR_SELECT), Move::Make("E2,1".into()));
        // On a corner.
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_DOWN), Move::UiUpdate);
        assert_eq!(label(&state, &ui), "");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::Unused);
        // On a dot: an arrow from it, to the square beside it.
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_DOWN), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (2, 3));
        assert_eq!(label(&state, &ui), "New arrow");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.dragging);
        assert_eq!((ui.dotx, ui.doty, ui.srcx, ui.srcy), (2, 3, 2, 3));
        assert_eq!((ui.dx, ui.dy), (px(2), px(3)));
        assert_eq!(label(&state, &ui), "Cancel");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_LEFT), Move::UiUpdate);
        assert_eq!((ui.dx, ui.dy), (px(1), px(3)));
        assert_eq!(label(&state, &ui), "Place");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::Make("A1,3,2,3".into()));
        assert!(!ui.dragging);
        // From the dot to a place no arrow can go: nothing.
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_UP), Move::UiUpdate);
        assert_eq!(label(&state, &ui), "Cancel");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(!ui.dragging);

        // The arrow on a square is picked up from there,
        let state = played(&state, "A1,3,2,3");
        ui.cur_x = 1;
        ui.cur_y = 3;
        assert_eq!(label(&state, &ui), "Move arrow");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert_eq!((ui.dotx, ui.doty, ui.srcx, ui.srcy), (2, 3, 1, 3));
        // put back,
        assert_eq!(label(&state, &ui), "Cancel");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(!ui.dragging);
        // moved to another square of the block,
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_UP), Move::UiUpdate);
        assert_eq!(label(&state, &ui), "Remove");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_UP), Move::UiUpdate);
        assert_eq!(label(&state, &ui), "Place");
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::Make("U1,3;A1,1,2,3".into()));
        // or taken off, by dropping it on an edge.
        ui.cur_x = 1;
        ui.cur_y = 3;
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_UP), Move::UiUpdate);
        assert_eq!(key(&state, &mut ui, ffi::CURSOR_SELECT), Move::Make("U1,3".into()));
        // Other keys are not the game's, and the labels are for the
        // select keys with the cursor showing.
        assert_eq!(key(&state, &mut ui, b'x' as i32), Move::Unused);
        assert_eq!(Galaxies::current_key_label(&ui, &state, b'h' as i32), c"");
        ui.cur_x = 2;
        ui.cur_y = 3;
        assert_eq!(Galaxies::current_key_label(&ui, &state, ffi::CURSOR_SELECT2), c"New arrow");
        Galaxies::set_cursor_visibility(&mut ui, false);
        assert_eq!(label(&state, &ui), "");
    }

    #[test]
    fn keyboard_play_matches_c() {
        // A whole game by keyboard on both: the cursor to each edge of
        // the answer in turn, and an arrow from each dot on the way.
        for (p, seed) in [("7x7dn", "keys0"), ("6x9du", "keys1"), ("10x10dn", "keys2")] {
            let mut ours = Session::new(&galaxies, Some(p), seed);
            let mut theirs = Session::new(c(), Some(p), seed);
            let (desc, aux) = rust_desc(p, seed);
            let state = game(p, &desc);
            let mut both = |b: i32| {
                ours.key(0, 0, b);
                theirs.key(0, 0, b);
            };
            both(ffi::CURSOR_SELECT);
            let mut at = (1, 1);
            let mut go = |both: &mut dyn FnMut(i32), to: (i32, i32)| {
                while at.0 != to.0 {
                    both(if at.0 < to.0 { ffi::CURSOR_RIGHT } else { ffi::CURSOR_LEFT });
                    at.0 += (to.0 - at.0).signum();
                }
                while at.1 != to.1 {
                    both(if at.1 < to.1 { ffi::CURSOR_DOWN } else { ffi::CURSOR_UP });
                    at.1 += (to.1 - at.1).signum();
                }
            };
            for (k, &dot) in state.dots.iter().enumerate() {
                if k % 3 == 0 {
                    let (x, y) = state.xy(dot);
                    go(&mut both, (x, y));
                    both(ffi::CURSOR_SELECT);
                    go(&mut both, ((x + 1).min(state.sx - 2), y));
                    both(ffi::CURSOR_SELECT);
                    both(ffi::CURSOR_SELECT);
                    both(ffi::CURSOR_SELECT);
                }
            }
            for edge in aux.split(';').filter(|m| m.starts_with('E')) {
                let (x, y) = edge[1..].split_once(',').unwrap();
                go(&mut both, (x.parse().unwrap(), y.parse().unwrap()));
                both(ffi::CURSOR_SELECT);
            }
            assert_same(&format!("{p} {seed}"), &theirs.transcript(), &ours.transcript());
            assert_eq!((ours.status(), theirs.status()), (1, 1), "{p} {seed}");
        }
    }

    #[test]
    fn hints_give_each_dot_the_squares_it_touches() {
        let state = small();
        let ds = drawstate(&state);
        let mut ui = Galaxies::new_ui(Some(&state));
        let hint = "A1,3,2,3;A3,3,2,3;A5,1,6,1;A5,3,6,4;A5,5,6,4;A7,1,6,1;A7,3,6,4;A7,5,6,4";
        for k in *b"hH" {
            assert_eq!(
                Galaxies::interpret_move(&state, &mut ui, Some(&ds), 0, 0, k as i32),
                Move::Make(hint.into())
            );
        }
        assert_eq!(rust_play("4x3dn", SMALL, &[hint]), c_play("4x3dn", SMALL, &[hint]));
        // Asked again there is nothing more to say, which is an empty
        // move as in the C.
        let state = played(&state, hint);
        assert_eq!(
            Galaxies::interpret_move(&state, &mut ui, Some(&ds), 0, 0, b'h' as i32),
            Move::Make(String::new())
        );
        // There are no buttons to ask for.
        const { assert!(!Galaxies::HAS_REQUEST_KEYS) };
    }

    #[test]
    fn finishing_flashes_unless_solve_did_it() {
        let state = small();
        let mut last = state.clone();
        for mv in &SMALL_EDGES[..4] {
            last = played(&last, mv);
            assert!(!last.completed && Galaxies::status(&last) == 0);
        }
        let done = played(&last, SMALL_EDGES[4]);
        assert!(done.completed && !done.used_solve && Galaxies::status(&done) == 1);
        let mut ui = Galaxies::new_ui(Some(&state));
        assert!(Galaxies::flash_length(&last, &done, 1, &mut ui) > 0.0);
        assert_eq!(Galaxies::flash_length(&done, &done, 1, &mut ui), 0.0);
        assert_eq!(Galaxies::flash_length(&state, &last, 1, &mut ui), 0.0);
        assert_eq!(Galaxies::anim_length(&last, &done, 1, &mut ui), 0.0);
        assert!(Galaxies::changed_state(&mut ui, Some(&last), &done));
        assert!(!Galaxies::changed_state(&mut ui, Some(&done), &done));
        assert!(!Galaxies::changed_state(&mut ui, None, &done));
        let solved = played(&state, &rust_solve("4x3dn", SMALL, &[]).unwrap());
        assert!(solved.completed && solved.used_solve);
        assert_eq!(Galaxies::flash_length(&state, &solved, 1, &mut ui), 0.0);
        assert!(!Galaxies::changed_state(&mut ui, Some(&state), &solved));
        // Once finished it stays so, whatever is done to it after.
        let undone = played(&done, "E4,1");
        assert!(undone.completed);
        // Arrows are no part of the answer: with them or without.
        let arrows = played(&played(&last, "A1,3,2,3;A5,1,6,1"), SMALL_EDGES[4]);
        assert!(arrows.completed);
    }

    #[test]
    fn a_wrong_answer_is_not_finished() {
        let all = SMALL_EDGES.join(";");
        // An edge inside a region,
        assert!(!played(&small(), &format!("{all};E2,1")).completed);
        // a region cut in two halves (each the other turned round, but
        // with the dot on the line between),
        assert!(!played(&small(), &format!("{all};E2,1;E2,3;E2,5")).completed);
        // regions joined, with two dots in one,
        assert!(!played(&small(), "E4,1;E4,3;E4,5").completed);
        // and one that is not the same turned round its dot.
        assert!(!played(&small(), "E4,1;E4,3;E2,5;E3,4;E5,2;E7,2").completed);
        assert!(played(&small(), &format!("{all};E2,1;E2,1")).completed);
        for moves in
            [&["E4,1;E4,3;E4,5"][..], &["E4,1;E4,3;E2,5;E3,4;E5,2;E7,2"], &["E4,1;E4,3;E4,5;E5,2;E7,2;E2,1"]]
        {
            assert_eq!(rust_play("4x3dn", SMALL, moves), c_play("4x3dn", SMALL, moves));
        }
    }

    #[test]
    fn three_by_three_unreasonable_is_made_as_normal() {
        // No board of nine squares needs a guess and has one answer,
        // and the C looks for one for ever.
        for seed in 0..5 {
            let seed = format!("tiny{seed}");
            let made = with_original_generators(false, || rust_desc("3x3du", &seed));
            assert_eq!(made, c_desc("3x3dn", &seed));
            assert_eq!(grade("3x3du", &made.0, DIFF_UNREASONABLE), DIFF_NORMAL);
        }
        // One square more and there are some.
        for p in ["3x4du", "4x3du"] {
            let made = rust_desc(p, "tiny");
            assert_eq!(made, c_desc(p, "tiny"));
            assert_eq!(grade(p, &made.0, DIFF_UNREASONABLE), DIFF_UNREASONABLE);
        }
    }

    /// A large board made the new way: valid, of the difficulty asked
    /// for, and with its answer. Gives the number of dots.
    fn check_large(p: &str, seed: &str) -> usize {
        let (desc, aux) = with_original_generators(false, || rust_desc(p, seed));
        let want = params(p).diff;
        assert_eq!(grade(p, &desc, DIFF_UNREASONABLE), want, "{p} {seed}");
        let state = game(p, &desc);
        let done = played(&state, &aux);
        assert!(done.completed, "{p} {seed}");
        // No region is larger than the C allows.
        let mut copy = state.clone();
        assert_eq!(solver_state(&mut copy, DIFF_UNREASONABLE), want);
        let most = state.dots.iter().map(|&d| copy.grid[d].nassoc).max().unwrap();
        assert!(most <= max_region(&state), "{p} {seed}: {most}");
        state.dots.len()
    }

    #[test]
    fn large_boards_are_made_at_the_difficulty_asked_for() {
        // (With how many squares there are to a dot at the most: the
        // C's own boards have about five.)
        for (p, seeds) in [
            ("26x26dn", 3),
            ("40x40dn", 2),
            ("21x21du", 3),
            ("30x30du", 2),
            ("60x20dn", 2),
            ("8x100du", 2),
            ("3x220dn", 2),
            ("50x50du", 1),
        ] {
            for seed in 0..seeds {
                let dots = check_large(p, &format!("large{seed}"));
                let p = params(p);
                assert!(
                    dots as i32 * 7 >= p.w * p.h && dots as i32 * 3 <= p.w * p.h,
                    "{}x{}: {dots}",
                    p.w,
                    p.h
                );
            }
        }
    }

    #[test]
    fn large_boards_are_not_the_c_s() {
        // Over the limit the two ways part; at it and under they are
        // one.
        for (p, same) in [("25x25dn", true), ("26x25dn", false), ("20x20du", true), ("21x20du", false)] {
            let ours = with_original_generators(false, || rust_desc(p, "limit"));
            assert_eq!(ours == c_desc(p, "limit"), same, "{p}");
        }
    }

    #[test]
    fn original_generators_make_large_boards_the_c_s_way() {
        for p in ["26x25dn", "21x20du"] {
            let ours = with_original_generators(true, || rust_desc(p, "original"));
            assert_eq!(ours, c_desc(p, "original"), "{p}");
        }
        // Small boards are the C's either way.
        let p = "10x10du";
        assert_eq!(with_original_generators(true, || rust_desc(p, "original")), c_desc(p, "original"));
        assert_eq!(with_original_generators(false, || rust_desc(p, "original")), c_desc(p, "original"));
    }

    #[test]
    fn large_boards_play_as_in_c() {
        // A board the C did not make is one it can still read, play and
        // solve, with the same answer.
        for p in ["30x30dn", "24x24du"] {
            let (desc, aux) = with_original_generators(false, || rust_desc(p, "play"));
            assert_eq!(c_validate_desc(p, desc.as_bytes()), None);
            let ours = rust_play(p, &desc, &[&aux]).unwrap();
            assert_eq!(Ok(&ours), c_play(p, &desc, &[&aux]).as_ref());
            assert_eq!(ours[1].1, 1);
            let solved = rust_solve(p, &desc, &[]).unwrap();
            assert_eq!(c_solve(p, &desc, &[]), Ok(solved.clone()));
            assert_eq!(solved, edges_of(&aux));
        }
    }
}
