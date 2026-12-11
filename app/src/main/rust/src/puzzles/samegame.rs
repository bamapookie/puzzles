//! Same Game: clear the grid by removing touching groups of the same
//! colour squares.
//!
//! Ported from `samegame.c` in Simon Tatham's Portable Puzzle Collection.
//!
//! Three things are done differently from the C, with the same results:
//! selecting a region is a flood fill rather than repeated sweeps of the
//! whole grid, making the squares fall is one pass per column rather than
//! repeated swaps, and the generator's check that each step it takes is a
//! legal move in reverse only runs in debug builds (which the tests are).
//! These matter on large boards.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

const PREFERRED_TILE_SIZE: i32 = 32;
const HIGHLIGHT_WIDTH: i32 = 2;
const FLASH_FRAME: f32 = 0.13;

const COL_BACKGROUND: usize = 0;
const COL_1: usize = 1;
const COL_IMPOSSIBLE: usize = 10;
const COL_SEL: usize = 11;
const COL_HIGHLIGHT: usize = 12;
const COL_LOWLIGHT: usize = 13;
const NCOLOURS: usize = 14;

// What the draw state remembers of each square.
const TILE_COLMASK: i32 = 0x00ff;
const TILE_SELECTED: i32 = 0x0100;
const TILE_JOINRIGHT: i32 = 0x0200;
const TILE_JOINDOWN: i32 = 0x0400;
const TILE_JOINDIAG: i32 = 0x0800;
const TILE_HASSEL: i32 = 0x1000;
const TILE_IMPOSSIBLE: i32 = 0x2000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    w: i32,
    h: i32,
    ncols: i32,
    /// 1 or 2, for scoring (n-1)^2 or (n-2)^2.
    scoresub: i32,
    /// Which generator to use.
    soluble: bool,
}

const PRESETS: [Params; 5] = [
    Params { w: 5, h: 5, ncols: 3, scoresub: 2, soluble: true },
    Params { w: 10, h: 5, ncols: 3, scoresub: 2, soluble: true },
    Params { w: 15, h: 10, ncols: 3, scoresub: 2, soluble: true },
    Params { w: 15, h: 10, ncols: 4, scoresub: 2, soluble: true },
    Params { w: 20, h: 15, ncols: 4, scoresub: 2, soluble: true },
];

/// The score for removing `nsel` squares at once.
fn npoints(params: &Params, nsel: i32) -> i32 {
    let sdiff = nsel.wrapping_sub(params.scoresub);
    if sdiff > 0 {
        sdiff.wrapping_mul(sdiff)
    } else {
        0
    }
}

#[derive(Clone)]
pub struct State {
    params: Params,
    /// The colour of each square, row by row; 0 is empty.
    tiles: Vec<u8>,
    score: i32,
    complete: bool,
    impossible: bool,
}

impl State {
    fn col(&self, x: i32, y: i32) -> u8 {
        self.tiles[(self.params.w * y + x) as usize]
    }
}

pub struct Ui {
    w: i32,
    /// Which squares are selected.
    selected: Vec<bool>,
    nselected: i32,
    xsel: i32,
    ysel: i32,
    displaysel: bool,
    /// Whether squares are shown going, falling and closing up: only when
    /// the app has asked (`APP_EXTRAS_ON`).
    extras: bool,
    /// The move being shown that way.
    slide: Option<Slide>,
}

/// A square that stays through a move.
struct Kept {
    colour: u8,
    /// Where it was.
    x: i32,
    y: i32,
    /// The column it ends in, and how far down that it comes to rest.
    x1: i32,
    y1: i32,
}

/// What a move does to the squares, for showing it happen: the ones it
/// removes shrink away, the rest fall, and then the columns close up.
struct Slide {
    w: i32,
    h: i32,
    removed: Vec<(i32, i32, u8)>,
    kept: Vec<Kept>,
    /// How long each of the three parts takes.
    clear: f32,
    fall: f32,
    close: f32,
    /// A move being undone runs the other way.
    backwards: bool,
    /// The squares anything happens in: left, top, right, bottom.
    area: (i32, i32, i32, i32),
}

const SLIDE_CLEAR: f32 = 0.12;
/// A fall or a closing up takes this long, and this much more for each
/// square of the longest way anything goes, up to a limit.
const SLIDE_BASE: f32 = 0.08;
const SLIDE_STEP: f32 = 0.03;
const SLIDE_LIMIT: f32 = 0.25;

impl Slide {
    fn total(&self) -> f32 {
        self.clear + self.fall + self.close
    }

    /// Works out the move that turns one position into the other: the
    /// removal of one group of squares of a colour. None if there is no
    /// such move.
    fn find(before: &State, after: &State) -> Option<Slide> {
        let (w, h) = (before.params.w, before.params.h);
        if (w, h) != (after.params.w, after.params.h) {
            return None;
        }
        let (ww, wh) = (w as usize, (w * h) as usize);

        // The colour there is less of, and how much less.
        let mut counts = [0i32; 256];
        for &t in &before.tiles {
            counts[t as usize] += 1;
        }
        for &t in &after.tiles {
            counts[t as usize] -= 1;
        }
        let mut gone = None;
        for (colour, &n) in counts.iter().enumerate().skip(1) {
            if n < 0 || (n > 0 && gone.is_some()) {
                return None;
            }
            if n > 0 {
                gone = Some((colour as u8, n as usize));
            }
        }
        let (colour, n) = gone?;

        // The group of that colour and size which leaves the right squares.
        let mut seen = vec![false; wh];
        let mut left = None;
        for start in 0..wh {
            if seen[start] || before.tiles[start] != colour {
                continue;
            }
            seen[start] = true;
            let mut group = vec![start];
            let mut head = 0;
            while head < group.len() {
                let i = group[head];
                head += 1;
                let (x, y) = (i % ww, i / ww);
                let mut visit = |ok: bool, j: usize| {
                    if ok && !seen[j] && before.tiles[j] == colour {
                        seen[j] = true;
                        group.push(j);
                    }
                };
                visit(x > 0, i.wrapping_sub(1));
                visit(x + 1 < ww, i + 1);
                visit(y > 0, i.wrapping_sub(ww));
                visit(i + ww < wh, i + ww);
            }
            if group.len() != n {
                continue;
            }
            let mut without = before.clone();
            for &i in &group {
                without.tiles[i] = 0;
            }
            let mut settled = without.clone();
            sg_snuggle(&mut settled);
            if settled.tiles == after.tiles {
                left = Some((group, without));
                break;
            }
        }
        let (group, without) = left?;

        let removed: Vec<(i32, i32, u8)> =
            group.iter().map(|&i| ((i % ww) as i32, (i / ww) as i32, colour)).collect();
        let mut kept = Vec::new();
        let mut x1 = 0;
        for x in 0..w {
            let mut y1 = h;
            for y in (0..h).rev() {
                let c = without.col(x, y);
                if c != 0 {
                    y1 -= 1;
                    kept.push(Kept { colour: c, x, y, x1, y1 });
                }
            }
            if y1 < h {
                x1 += 1;
            }
        }

        let mut area = (w, h, -1, -1);
        let mut include = |x: i32, y: i32| {
            area = (area.0.min(x), area.1.min(y), area.2.max(x), area.3.max(y));
        };
        for &(x, y, _) in &removed {
            include(x, y);
        }
        let (mut furthest_down, mut furthest_left) = (0, 0);
        for k in &kept {
            if (k.x, k.y) != (k.x1, k.y1) {
                include(k.x, k.y);
                include(k.x1, k.y1);
                furthest_down = furthest_down.max(k.y1 - k.y);
                furthest_left = furthest_left.max(k.x - k.x1);
            }
        }
        let time = |furthest: i32| {
            if furthest > 0 {
                (SLIDE_BASE + SLIDE_STEP * furthest as f32).min(SLIDE_LIMIT)
            } else {
                0.0
            }
        };

        Some(Slide {
            w,
            h,
            removed,
            kept,
            clear: SLIDE_CLEAR,
            fall: time(furthest_down),
            close: time(furthest_left),
            backwards: false,
            area,
        })
    }

    /// Draws the squares as they are `t` seconds into the move.
    fn draw(&self, dr: &mut Drawing, ds: &DrawState, t: f32, bgcolour: i32) {
        let (inner, gap, size) = (ds.tileinner, ds.tilegap, ds.tile_size());
        let (w, h) = (self.w, self.h);

        // How far through each part: going, falling, closing up.
        let part = |from: f32, length: f32| {
            if t >= from + length {
                1.0
            } else if t <= from {
                0.0
            } else {
                (t - from) / length
            }
        };
        let going = part(0.0, self.clear);
        let fall = part(self.clear, self.fall);
        let close = part(self.clear + self.fall, self.close);
        let closing = fall >= 1.0 && self.close > 0.0;
        // Falling gathers speed; closing up starts and stops gently.
        let fall = fall * fall;
        let close = close * close * (3.0 - 2.0 * close);

        // Where each square is at the start of this part, and how far it
        // goes in it: neighbours of a colour that go the same way stay
        // joined.
        let start = |k: &Kept| if closing { (k.x, k.y1) } else { (k.x, k.y) };
        let travel = |k: &Kept| {
            if closing {
                k.x - k.x1
            } else if going >= 1.0 {
                k.y1 - k.y
            } else {
                0
            }
        };
        let mut at = vec![usize::MAX; (w * h) as usize];
        for (i, k) in self.kept.iter().enumerate() {
            let (x, y) = start(k);
            at[(y * w + x) as usize] = i;
        }
        let joined = |k: &Kept, dx: i32, dy: i32| {
            let (x, y) = start(k);
            let (x, y) = (x + dx, y + dy);
            if x >= w || y >= h {
                return false;
            }
            self.kept
                .get(at[(y * w + x) as usize])
                .is_some_and(|other| other.colour == k.colour && travel(other) == travel(k))
        };

        let (left, top, right, bottom) = self.area;
        let (ax, ay) = (ds.coord(left), ds.coord(top));
        let aw = ds.coord(right + 1) - ax - if right == w - 1 { gap } else { 0 };
        let ah = ds.coord(bottom + 1) - ay - if bottom == h - 1 { gap } else { 0 };
        dr.clip(ax, ay, aw, ah);
        dr.rect(ax, ay, aw, ah, bgcolour);

        if going < 1.0 {
            let shrunk = (inner as f32 * (1.0 - going) + 0.5) as i32;
            let inset = (inner - shrunk) / 2;
            if shrunk > 0 {
                for &(x, y, colour) in &self.removed {
                    dr.rect(ds.coord(x) + inset, ds.coord(y) + inset, shrunk, shrunk, colour as i32);
                }
            }
        }

        for k in &self.kept {
            if k.x < left || k.x > right || k.y < top || k.y > bottom {
                continue;
            }
            let down = ((k.y1 - k.y) as f32 * size as f32 * fall + 0.5) as i32;
            let along = ((k.x - k.x1) as f32 * size as f32 * close + 0.5) as i32;
            let (px, py) = (ds.coord(k.x) - along, ds.coord(k.y) + down);
            let (join_right, join_down) = (joined(k, 1, 0), joined(k, 0, 1));
            dr.rect(
                px,
                py,
                inner + if join_right { gap } else { 0 },
                inner + if join_down { gap } else { 0 },
                k.colour as i32,
            );
            if join_right && join_down && !joined(k, 1, 1) && gap != 0 {
                dr.rect(px + inner, py + inner, gap, gap, bgcolour);
            }
        }

        dr.unclip();
        dr.update(ax, ay, aw, ah);
    }
}

impl Ui {
    fn is_sel(&self, x: i32, y: i32) -> bool {
        self.selected[(self.w * y + x) as usize]
    }

    fn sel_clear(&mut self) {
        self.selected.fill(false);
        self.nselected = 0;
    }
}

pub struct DrawState {
    started: bool,
    bgcolour: i32,
    tileinner: i32,
    tilegap: i32,
    /// Colour and flags of each square as last drawn.
    tiles: Vec<i32>,
}

impl DrawState {
    fn tile_size(&self) -> i32 {
        self.tileinner + self.tilegap
    }

    fn border(&self) -> i32 {
        self.tile_size() / 2
    }

    fn coord(&self, x: i32) -> i32 {
        x * self.tile_size() + self.border()
    }

    fn square_at(&self, x: i32) -> i32 {
        (x - self.border() + self.tile_size()) / self.tile_size() - 1
    }
}

/// The generator that guarantees a solution: it starts from two or three
/// squares and repeatedly makes a move in reverse, inserting a two-square
/// group that could be removed again to give the grid before.
fn gen_grid(w: usize, h: usize, nc: i32, grid: &mut [u8], rs: &mut RandomState) {
    let wh = w * h;

    // The places to try the next insertion. A column of height n has n+1
    // of them, except that a full column has none, so at most h each; and
    // likewise at most w places for a new column.
    let mut list = vec![0usize; wh + w];
    let mut grid1 = vec![0u8; wh];
    let mut grid2 = vec![0u8; wh];

    loop {
        // Start with two or three squares, depending on the parity of the
        // area, of a random colour.
        grid1.fill(0);
        let j = 2 + wh % 2;
        let c = 1 + rs.upto(nc as _) as u8;
        if j <= w {
            for i in 0..j {
                grid1[(h - 1) * w + i] = c;
            }
        } else {
            assert!(j <= h);
            for i in 0..j {
                grid1[(h - 1 - i) * w] = c;
            }
        }

        loop {
            // List the insertion points: y*w+x within a column, and h*w+x
            // for a new column at x.
            let mut n = 0;

            if grid1[wh - 1] == 0 {
                // The last column is empty, so there is room for another.
                for i in 0..w {
                    list[n] = wh + i;
                    n += 1;
                    if grid1[(h - 1) * w + i] == 0 {
                        break;
                    }
                }
            }

            for i in 0..w {
                if grid1[(h - 1) * w + i] == 0 {
                    break; // no more columns
                }
                if grid1[i] != 0 {
                    continue; // this column is full
                }
                for j in (0..h).rev() {
                    list[n] = j * w + i;
                    n += 1;
                    if grid1[j * w + i] == 0 {
                        break;
                    }
                }
            }

            if n == 0 {
                break; // the grid is full
            }

            // Try them in random order until one works.
            let mut placed = false;
            while n > 0 {
                n -= 1;
                let i = rs.upto((n + 1) as _) as usize;
                let pos = list[i];
                list[i] = list[n];

                if try_insert(w, h, nc, &grid1, &mut grid2, pos, rs) {
                    core::mem::swap(&mut grid1, &mut grid2);
                    placed = true;
                    break;
                }
            }

            if !placed {
                break;
            }
        }

        // Every now and then no insertion is possible with squares still
        // empty; start again.
        if grid1.iter().all(|&t| t != 0) {
            break;
        }
    }

    grid.copy_from_slice(&grid1);
}

/// Tries to insert a two-square group into `grid` at `pos`, leaving the
/// result in `grid2`. Returns false if it cannot be done there.
fn try_insert(
    w: usize,
    h: usize,
    nc: i32,
    grid: &[u8],
    grid2: &mut [u8],
    pos: usize,
    rs: &mut RandomState,
) -> bool {
    // A colour no square has, to mark the new group until it is verified.
    let tc = (nc + 1) as u8;
    let (x, mut y) = (pos % w, pos / w);

    grid2.copy_from_slice(grid);

    if y == h {
        // Insert an empty column at x.
        for i in (x + 1..w).rev() {
            for j in 0..h {
                grid2[j * w + i] = grid2[j * w + i - 1];
            }
        }
        for j in 0..h {
            grid2[j * w + x] = 0;
        }
        // The first square goes in the grid, not just below it.
        y -= 1;
    }

    // Make room for a square in column x at height y.
    for i in 0..y {
        grid2[i * w + x] = grid2[(i + 1) * w + x];
    }

    // Choose a colour that none of its neighbours has.
    let mut wrongcol = [0u8; 4];
    let mut nwrong = 0;
    {
        let mut neighbour = |v: u8| {
            // Sorted, without duplicates or empty squares.
            if v != 0 && !wrongcol[..nwrong].contains(&v) {
                wrongcol[nwrong] = v;
                nwrong += 1;
            }
        };
        if x > 0 {
            neighbour(grid2[y * w + x - 1]);
        }
        if x + 1 < w {
            neighbour(grid2[y * w + x + 1]);
        }
        if y > 0 {
            neighbour(grid2[(y - 1) * w + x]);
        }
        if y + 1 < h {
            neighbour(grid2[(y + 1) * w + x]);
        }
    }
    let wrongcol = &mut wrongcol[..nwrong];
    wrongcol.sort_unstable();

    if nwrong as i32 == nc {
        return false; // no colour will go here
    }

    let mut c = 1 + rs.upto((nc - nwrong as i32) as _) as u8;
    for &wrong in wrongcol.iter() {
        if c >= wrong {
            c += 1;
        } else {
            break;
        }
    }

    grid2[y * w + x] = tc;

    // Extend it by a second square to the left, to the right or upwards.
    let mut dirs = [0isize; 4];
    let mut ndirs = 0;
    if x > 0
        && grid2[y * w + x - 1] != c
        && grid2[x - 1] == 0
        && (y + 1 >= h || grid2[(y + 1) * w + x - 1] != c)
        && (y + 1 >= h || grid2[(y + 1) * w + x - 1] != 0)
        && (x <= 1 || grid2[y * w + x - 2] != c)
    {
        dirs[ndirs] = -1;
        ndirs += 1;
    }
    if x + 1 < w
        && grid2[y * w + x + 1] != c
        && grid2[x + 1] == 0
        && (y + 1 >= h || grid2[(y + 1) * w + x + 1] != c)
        && (y + 1 >= h || grid2[(y + 1) * w + x + 1] != 0)
        && (x + 2 >= w || grid2[y * w + x + 2] != c)
    {
        dirs[ndirs] = 1;
        ndirs += 1;
    }
    if y > 0
        && grid2[x] == 0
        && (x == 0 || grid2[(y - 1) * w + x - 1] != c)
        && (x + 1 >= w || grid2[(y - 1) * w + x + 1] != c)
    {
        // Twice, so that a vertical pair is about as likely as a
        // horizontal one.
        dirs[ndirs] = 0;
        dirs[ndirs + 1] = 0;
        ndirs += 2;
    }

    if ndirs == 0 {
        return false;
    }

    let dir = dirs[rs.upto(ndirs as _) as usize];
    let x2 = (x as isize + dir) as usize;

    // Make room in that column too, and place the second square.
    for i in 0..y {
        grid2[i * w + x2] = grid2[(i + 1) * w + x2];
    }
    grid2[y * w + x2] = tc;

    // The empty space above the columns may now be divided into separate
    // areas, and each needs an even number of squares to be filled in
    // pairs. With an odd height an unused column can be inserted into an
    // area to fix it, so that many odd areas are allowed.
    let (mut nerrs, mut nfix) = (0, 0);
    let mut k = 0; // size of the current area
    for i in 0..w {
        if grid2[(h - 1) * w + i] == 0 {
            if h % 2 == 1 {
                nfix += 1;
            }
            continue;
        }
        let j = (0..h).position(|j| grid2[j * w + i] != 0).unwrap();
        if j == 0 {
            // A full column ends the area.
            if k % 2 == 1 {
                nerrs += 1;
            }
            k = 0;
        } else {
            k += j;
        }
    }
    if k % 2 == 1 {
        nerrs += 1;
    }
    if nerrs > nfix {
        return false;
    }

    debug_assert!(is_reverse_move(w, h, grid, grid2, c, tc), "This should never happen");

    // Give the two new squares their real colour.
    let second = if dir == 0 { (y - 1) * w + x } else { y * w + x2 };
    debug_assert!(grid2[y * w + x] == tc && grid2[second] == tc);
    grid2[y * w + x] = c;
    grid2[second] = c;
    debug_assert!(!grid2.contains(&tc));

    true
}

/// Whether removing the squares of colour `tc` from `grid2` and closing up
/// gives `grid`, with no `tc` square next to one of colour `c`.
fn is_reverse_move(w: usize, h: usize, grid: &[u8], grid2: &[u8], c: u8, tc: u8) -> bool {
    let mut x1 = 0;
    for x2 in 0..w {
        let mut usedcol = false;
        let mut y1 = h;
        for y2 in (0..h).rev() {
            let t = grid2[y2 * w + x2];
            if t == tc {
                if (y2 + 1 < h && grid2[(y2 + 1) * w + x2] == c)
                    || (y2 > 0 && grid2[(y2 - 1) * w + x2] == c)
                    || (x2 + 1 < w && grid2[y2 * w + x2 + 1] == c)
                    || (x2 > 0 && grid2[y2 * w + x2 - 1] == c)
                {
                    return false;
                }
                continue;
            }
            if t == 0 {
                break;
            }
            usedcol = true;
            if y1 == 0 || x1 >= w || t != grid[(y1 - 1) * w + x1] {
                return false;
            }
            y1 -= 1;
        }
        if usedcol {
            // The rest of the column in `grid` must be empty as well.
            if (0..y1).any(|y| grid[y * w + x1] != 0) {
                return false;
            }
            x1 += 1;
        }
    }
    true
}

/// The older generator, which promises nothing except at least two
/// squares of every colour.
fn gen_grid_random(nc: i32, grid: &mut [u8], rs: &mut RandomState) {
    let n = grid.len();
    grid.fill(0);

    for c in 1..=nc {
        for _ in 0..2 {
            let i = loop {
                let i = rs.upto(n as _) as usize;
                if grid[i] == 0 {
                    break i;
                }
            };
            grid[i] = c as u8;
        }
    }

    for t in grid.iter_mut() {
        if *t == 0 {
            *t = rs.upto(nc as _) as u8 + 1;
        }
    }
}

/// Selects the whole region of one colour that contains (tx, ty), unless
/// that is a single square.
fn sel_expand(ui: &mut Ui, state: &State, tx: i32, ty: i32) {
    let (w, h) = (state.params.w as usize, state.params.h as usize);
    let start = ty as usize * w + tx as usize;
    let c = state.tiles[start];

    ui.selected[start] = true;
    let mut todo = vec![start];
    let mut ns = 1;
    while let Some(i) = todo.pop() {
        let (x, y) = (i % w, i / w);
        let mut visit = |ok: bool, j: usize| {
            if ok && !ui.selected[j] && state.tiles[j] == c {
                ui.selected[j] = true;
                ns += 1;
                todo.push(j);
            }
        };
        visit(x > 0, i.wrapping_sub(1));
        visit(x + 1 < w, i + 1);
        visit(y > 0, i.wrapping_sub(w));
        visit(y + 1 < h, i + w);
    }

    if ns > 1 {
        ui.nselected = ns;
    } else {
        ui.sel_clear();
    }
}

/// The move that removes the selected squares; the selection is cleared.
fn sel_movedesc(ui: &mut Ui) -> String {
    let mut ret = String::from("M");
    let mut sep = "";
    for (i, sel) in ui.selected.iter_mut().enumerate() {
        if *sel {
            let _ = write!(ret, "{sep}{i}");
            sep = ",";
            *sel = false;
        }
    }
    ui.nselected = 0;
    ret
}

/// Lets every unsupported square fall, then closes up empty columns to
/// the left.
fn sg_snuggle(state: &mut State) {
    let (w, h) = (state.params.w as usize, state.params.h as usize);
    let tiles = &mut state.tiles;

    for x in 0..w {
        let mut dst = h;
        for y in (0..h).rev() {
            let t = tiles[y * w + x];
            if t != 0 {
                dst -= 1;
                if dst != y {
                    tiles[dst * w + x] = t;
                    tiles[y * w + x] = 0;
                }
            }
        }
    }

    // A column is now empty exactly when its bottom square is.
    let mut dst = 0;
    for x in 0..w {
        if tiles[(h - 1) * w + x] != 0 {
            if dst != x {
                for y in 0..h {
                    tiles[y * w + dst] = tiles[y * w + x];
                    tiles[y * w + x] = 0;
                }
            }
            dst += 1;
        }
    }
}

/// Works out whether the grid is clear, or stuck.
fn sg_check(state: &mut State) {
    let (w, h) = (state.params.w, state.params.h);
    let (mut complete, mut impossible) = (true, true);

    for x in 0..w {
        for y in 0..h {
            let c = state.col(x, y);
            if c == 0 {
                continue;
            }
            complete = false;
            if x + 1 < w && c == state.col(x + 1, y) {
                impossible = false;
            }
            if y + 1 < h && c == state.col(x, y + 1) {
                impossible = false;
            }
        }
    }
    state.complete = complete;
    state.impossible = impossible;
}

/// Draws the square at (x, y) and the gaps to its right and below it.
/// The gaps are filled in where the neighbour there has the same colour,
/// and the tiny square at the corner if all four around it do.
#[allow(clippy::too_many_arguments)]
fn tile_redraw(
    dr: &mut Drawing,
    ds: &DrawState,
    x: i32,
    y: i32,
    dright: bool,
    dbelow: bool,
    tile: i32,
    bgcolour: i32,
) {
    let (tile_inner, tile_gap, tile_size) = (ds.tileinner, ds.tilegap, ds.tile_size());
    let col = tile & TILE_COLMASK;
    let (mut outer, mut inner) = (bgcolour, bgcolour);

    if col != 0 {
        if tile & TILE_IMPOSSIBLE != 0 {
            outer = col;
            inner = COL_IMPOSSIBLE as i32;
        } else if tile & TILE_SELECTED != 0 {
            outer = COL_SEL as i32;
            inner = col;
        } else {
            outer = col;
            inner = col;
        }
    }
    let tile_w = if dright { tile_size } else { tile_inner };
    let tile_h = if dbelow { tile_size } else { tile_inner };
    let outer_w = if tile & TILE_JOINRIGHT != 0 { tile_w } else { tile_inner };
    let outer_h = if tile & TILE_JOINDOWN != 0 { tile_h } else { tile_inner };
    let (cx, cy) = (ds.coord(x), ds.coord(y));

    // The background, if any of it will show.
    if outer_w != tile_w || outer_h != tile_h || outer == bgcolour {
        dr.rect(cx, cy, tile_w, tile_h, bgcolour);
    }
    // The piece.
    if outer != bgcolour {
        dr.rect(cx, cy, outer_w, outer_h, outer);
    }
    if inner != outer {
        dr.rect(cx + tile_inner / 4, cy + tile_inner / 4, tile_inner / 2, tile_inner / 2, inner);
    }
    // The bottom right corner, if the square diagonally below differs.
    if tile & (TILE_JOINRIGHT | TILE_JOINDOWN | TILE_JOINDIAG) == (TILE_JOINRIGHT | TILE_JOINDOWN)
        && outer != bgcolour
        && tile_gap != 0
    {
        dr.rect(cx + tile_inner, cy + tile_inner, tile_gap, tile_gap, bgcolour);
    }

    if tile & TILE_HASSEL != 0 {
        let (sx, sy, ssz) = (cx + 2, cy + 2, tile_inner - 5);
        let scol = if outer == COL_SEL as i32 { COL_LOWLIGHT } else { COL_HIGHLIGHT } as i32;
        dr.line(sx, sy, sx + ssz, sy, scol);
        dr.line(sx + ssz, sy, sx + ssz, sy + ssz, scol);
        dr.line(sx + ssz, sy + ssz, sx, sy + ssz, scol);
        dr.line(sx, sy + ssz, sx, sy, scol);
    }

    dr.update(cx, cy, tile_size, tile_size);
}

pub struct SameGame;

impl Game for SameGame {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Same Game";
    const WINHELP_TOPIC: &'static CStr = c"games.samegame";
    const HTMLHELP_TOPIC: &'static CStr = c"samegame";
    const CAN_SOLVE: bool = false;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const HAS_KEY_LABELS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        PRESETS[0].clone()
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let params = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{}x{}, {} colours", params.w, params.h, params.ncols), params.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut p = string;
        let number = |p: &mut &[u8]| {
            let n = atoi(p);
            *p = &p[digits(p)..];
            n
        };

        params.w = number(&mut p);
        if let Some(rest) = p.strip_prefix(b"x") {
            p = rest;
            params.h = number(&mut p);
        } else {
            params.h = params.w;
        }
        if let Some(rest) = p.strip_prefix(b"c") {
            p = rest;
            params.ncols = number(&mut p);
        } else {
            params.ncols = 3;
        }
        if let Some(rest) = p.strip_prefix(b"s") {
            p = rest;
            params.scoresub = number(&mut p);
        } else {
            params.scoresub = 2;
        }
        if p.starts_with(b"r") {
            params.soluble = false;
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        format!(
            "{}x{}c{}s{}{}",
            params.w,
            params.h,
            params.ncols,
            params.scoresub,
            if full && !params.soluble { "r" } else { "" }
        )
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        let item = |name, value: i32| ConfigItem::String { name, kw: None, value: format!("{value}") };
        vec![
            item(c"Width", params.w),
            item(c"Height", params.h),
            item(c"No. of colours", params.ncols),
            ConfigItem::Choices {
                name: c"Scoring system",
                kw: None,
                names: c":(n-1)^2:(n-2)^2",
                kws: None,
                selected: params.scoresub - 1,
            },
            ConfigItem::Boolean { name: c"Ensure solubility", kw: None, value: params.soluble },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            w: atoi(cfg.string(0)),
            h: atoi(cfg.string(1)),
            ncols: atoi(cfg.string(2)),
            scoresub: cfg.choice(3) + 1,
            soluble: cfg.boolean(4),
        }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w < 1 || params.h < 1 {
            return Some(c"Width and height must both be positive");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        if params.ncols > 9 {
            return Some(c"Maximum of 9 colours");
        }
        if params.soluble {
            if params.ncols < 3 {
                return Some(c"Number of colours must be at least three");
            }
            if params.w * params.h <= 1 {
                return Some(c"Grid area must be greater than one");
            }
        } else {
            if params.ncols < 2 {
                // (Two, in fact; the message is upstream's.)
                return Some(c"Number of colours must be at least three");
            }
            // There must be room for two squares of each colour, so that
            // the grid can at least in theory be cleared.
            if params.w * params.h < params.ncols * 2 {
                return Some(c"Too many colours makes given grid size impossible");
            }
        }
        if params.scoresub < 1 || params.scoresub > 2 {
            return Some(c"Scoring system not recognised");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h) = (params.w as usize, params.h as usize);
        let mut tiles = vec![0u8; w * h];

        if params.soluble {
            gen_grid(w, h, params.ncols, &mut tiles, rs);
        } else {
            gen_grid_random(params.ncols, &mut tiles, rs);
        }

        let mut desc = String::with_capacity(2 * tiles.len());
        for (i, t) in tiles.iter().enumerate() {
            if i > 0 {
                desc.push(',');
            }
            desc.push((b'0' + t) as char);
        }
        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let area = params.w * params.h;
        let mut p = desc;

        for i in 0..area {
            let n = digits(p);
            if n == 0 {
                return Some(c"Not enough numbers in string");
            }
            let value = atoi(p);
            p = &p[n..];

            if i < area - 1 && p.first() != Some(&b',') {
                return Some(c"Expected comma after number");
            } else if i == area - 1 && !p.is_empty() {
                return Some(c"Excess junk at end of string");
            }

            if value < 0 || value > params.ncols {
                return Some(c"Colour out of range");
            }

            if !p.is_empty() {
                p = &p[1..]; // the comma
            }
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let n = (params.w * params.h) as usize;
        let mut tiles = Vec::with_capacity(n);
        let mut p = desc;

        for _ in 0..n {
            assert!(!p.is_empty());
            tiles.push(atoi(p) as u8);
            let end = p.iter().position(|&c| c == b',').map_or(p.len(), |i| i + 1);
            p = &p[end..];
        }

        State { params: params.clone(), tiles, score: 0, complete: false, impossible: false }
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.params.w as usize, state.params.h as usize);
        let mut ret = String::with_capacity(h * (w + 1));
        for row in state.tiles.chunks(w.max(1)).take(h) {
            for &t in row {
                ret.push(match t {
                    0 => ' ',
                    1..=9 => (b'0' + t) as char,
                    _ => (b'a' + (t - 10)) as char,
                });
            }
            ret.push('\n');
        }
        ret
    }

    fn new_ui(state: Option<&State>) -> Ui {
        Ui {
            w: state.map_or(0, |s| s.params.w),
            selected: vec![false; state.map_or(0, |s| s.tiles.len())],
            nselected: 0,
            xsel: 0,
            ysel: 0,
            displaysel: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
            extras: false,
            slide: None,
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.displaysel = visible;
    }

    fn changed_state(ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        ui.sel_clear();
        new.complete && old.is_some_and(|old| !old.complete)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            let (x, y) = (ui.xsel, ui.ysel);
            let c = state.col(x, y);
            if c == 0 {
                return c"";
            }
            if ui.is_sel(x, y) {
                return if button == ffi::CURSOR_SELECT2 { c"Unselect" } else { c"Remove" };
            }
            if (x > 0 && state.col(x - 1, y) == c)
                || (x + 1 < state.params.w && state.col(x + 1, y) == c)
                || (y > 0 && state.col(x, y - 1) == c)
                || (y + 1 < state.params.h && state.col(x, y + 1) == c)
            {
                return c"Select";
            }
            // A lone square cannot be selected.
            if ui.nselected != 0 {
                return c"Unselect";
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
        // The app asks for moves to be shown happening, which nothing
        // else sends: everywhere else they are drawn at once, as in the C.
        if button == ffi::APP_EXTRAS_ON || button == ffi::APP_EXTRAS_OFF {
            let extras = button == ffi::APP_EXTRAS_ON;
            if ui.extras == extras {
                return Move::NoEffect;
            }
            ui.extras = extras;
            ui.slide = None;
            return Move::UiUpdate;
        }

        let (tx, ty) = match button {
            ffi::LEFT_BUTTON | ffi::RIGHT_BUTTON => {
                ui.displaysel = false;
                match ds {
                    Some(ds) if ds.tile_size() > 0 => (ds.square_at(x), ds.square_at(y)),
                    _ => return Move::Unused,
                }
            }
            ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT => {
                return move_cursor(
                    button,
                    &mut ui.xsel,
                    &mut ui.ysel,
                    state.params.w,
                    state.params.h,
                    true,
                    Some(&mut ui.displaysel),
                );
            }
            ffi::CURSOR_SELECT | ffi::CURSOR_SELECT2 => {
                ui.displaysel = true;
                (ui.xsel, ui.ysel)
            }
            _ => return Move::Unused,
        };

        if tx < 0 || tx >= state.params.w || ty < 0 || ty >= state.params.h {
            return Move::Unused;
        }
        if state.col(tx, ty) == 0 {
            return Move::NoEffect;
        }

        if ui.is_sel(tx, ty) {
            if button == ffi::RIGHT_BUTTON || button == ffi::CURSOR_SELECT2 {
                ui.sel_clear();
            } else {
                return Move::Make(sel_movedesc(ui));
            }
        } else {
            ui.sel_clear();
            sel_expand(ui, state, tx, ty);
        }
        Move::UiUpdate
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        let mut p = mv.strip_prefix(b"M")?;
        let mut ret = from.clone();
        let mut n = 0i32;

        while !p.is_empty() {
            if !p[0].is_ascii_digit() {
                return None;
            }
            let i = atoi(p);
            if i < 0 || i as usize >= ret.tiles.len() {
                return None;
            }
            n = n.wrapping_add(1);
            ret.tiles[i as usize] = 0;

            p = &p[digits(p)..];
            if p.first() == Some(&b',') {
                p = &p[1..];
            }
        }

        ret.score = ret.score.wrapping_add(npoints(&ret.params, n));
        sg_snuggle(&mut ret);
        sg_check(&mut ret);
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let tilegap = (tilesize + 8) / 16;
        let border = tilesize / 2;
        (tilesize * params.w + 2 * border - tilegap, tilesize * params.h + 2 * border - tilegap)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilegap = (tilesize + 8) / 16;
        ds.tileinner = tilesize - ds.tilegap;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        fe.mkhighlight(&mut ret, COL_BACKGROUND, COL_HIGHLIGHT, COL_LOWLIGHT);

        const TILE_COLOURS: [[f32; 3]; 9] = [
            [0.0, 0.0, 1.0],
            [0.0, 0.5, 0.0],
            [1.0, 0.0, 0.0],
            [0.7, 0.7, 0.0],
            [1.0, 0.0, 1.0],
            [0.0, 0.8, 0.8],
            [0.5, 0.5, 1.0],
            [0.2, 0.8, 0.2],
            [1.0, 0.5, 0.5],
        ];
        for (i, rgb) in TILE_COLOURS.iter().enumerate() {
            ret[3 * (COL_1 + i)..3 * (COL_1 + i) + 3].copy_from_slice(rgb);
        }
        ret[3 * COL_IMPOSSIBLE..3 * COL_IMPOSSIBLE + 3].copy_from_slice(&[0.0, 0.0, 0.0]);
        ret[3 * COL_SEL..3 * COL_SEL + 3].copy_from_slice(&[1.0, 1.0, 1.0]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            started: false,
            bgcolour: -1,
            // Not decided yet.
            tileinner: 0,
            tilegap: 0,
            tiles: vec![-1; state.tiles.len()],
        }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        old: Option<&State>,
        state: &State,
        _dir: i32,
        ui: &Ui,
        anim_time: f32,
        flash_time: f32,
    ) {
        let (w, h) = (state.params.w, state.params.h);
        // A move on its way, for the app.
        let slide = ui
            .slide
            .as_ref()
            .filter(|s| old.is_some() && ui.extras && (s.w, s.h) == (w, h) && anim_time < s.total());

        if !ds.started {
            // The recessed area that holds the whole puzzle.
            let (tile_size, tile_gap) = (ds.tile_size(), ds.tilegap);
            let mut coords = [0; 10];
            coords[0] = ds.coord(w) + HIGHLIGHT_WIDTH - 1 - tile_gap;
            coords[1] = ds.coord(h) + HIGHLIGHT_WIDTH - 1 - tile_gap;
            coords[2] = ds.coord(w) + HIGHLIGHT_WIDTH - 1 - tile_gap;
            coords[3] = ds.coord(0) - HIGHLIGHT_WIDTH;
            coords[4] = coords[2] - tile_size;
            coords[5] = coords[3] + tile_size;
            coords[8] = ds.coord(0) - HIGHLIGHT_WIDTH;
            coords[9] = ds.coord(h) + HIGHLIGHT_WIDTH - 1 - tile_gap;
            coords[6] = coords[8] + tile_size;
            coords[7] = coords[9] - tile_size;
            if dr.modern() {
                // The app's look: a rounded outline in place of the recess.
                let at = ds.coord(0) - HIGHLIGHT_WIDTH;
                dr.frame(
                    at,
                    at,
                    coords[0] - at + 1,
                    coords[1] - at + 1,
                    HIGHLIGHT_WIDTH,
                    COL_LOWLIGHT as i32,
                );
            } else {
                dr.polygon(&coords, COL_HIGHLIGHT as i32, COL_HIGHLIGHT as i32);

                coords[1] = ds.coord(0) - HIGHLIGHT_WIDTH;
                coords[0] = ds.coord(0) - HIGHLIGHT_WIDTH;
                dr.polygon(&coords, COL_LOWLIGHT as i32, COL_LOWLIGHT as i32);
            }

            ds.started = true;
        }

        let bgcolour = if flash_time > 0.0 {
            let frame = (flash_time / FLASH_FRAME) as i32;
            if frame % 2 != 0 {
                COL_LOWLIGHT
            } else {
                COL_HIGHLIGHT
            }
        } else {
            COL_BACKGROUND
        } as i32;

        if let Some(slide) = slide {
            let t = if slide.backwards { slide.total() - anim_time } else { anim_time };
            slide.draw(dr, ds, t, bgcolour);
            // Whatever comes next starts from nothing here.
            let (left, top, right, bottom) = slide.area;
            for y in top..=bottom {
                for x in left..=right {
                    ds.tiles[(w * y + x) as usize] = -1;
                }
            }
        }

        let columns = if slide.is_some() { 0 } else { w };
        for x in 0..columns {
            for y in 0..h {
                let i = (w * y + x) as usize;
                let col = state.col(x, y);
                let mut tile = col as i32;
                let dright = x + 1 < w;
                let dbelow = y + 1 < h;

                if ui.is_sel(x, y) {
                    tile |= TILE_SELECTED;
                }
                if state.impossible {
                    tile |= TILE_IMPOSSIBLE;
                }
                if dright && state.col(x + 1, y) == col {
                    tile |= TILE_JOINRIGHT;
                }
                if dbelow && state.col(x, y + 1) == col {
                    tile |= TILE_JOINDOWN;
                }
                if tile & TILE_JOINRIGHT != 0 && tile & TILE_JOINDOWN != 0 && state.col(x + 1, y + 1) == col {
                    tile |= TILE_JOINDIAG;
                }
                // No cursor once the game cannot be played any further.
                if ui.displaysel && ui.xsel == x && ui.ysel == y && !(state.complete || state.impossible) {
                    tile |= TILE_HASSEL;
                }

                if old.is_some_and(|old| old.col(x, y) != col)
                    || ds.bgcolour != bgcolour
                    || tile != ds.tiles[i]
                {
                    tile_redraw(dr, ds, x, y, dright, dbelow, tile, bgcolour);
                    ds.tiles[i] = tile;
                }
            }
        }
        ds.bgcolour = bgcolour;

        let score = state.score;
        let status = if state.complete {
            format!("COMPLETED! Score: {score}")
        } else if state.impossible {
            format!("Cannot move! Score: {score}")
        } else if ui.nselected != 0 {
            format!("Score: {score}  Selected: {} ({})", ui.nselected, npoints(&state.params, ui.nselected))
        } else {
            format!("Score: {score}")
        };
        dr.status_bar(&status);
    }

    fn anim_length(old: &State, new: &State, dir: i32, ui: &mut Ui) -> f32 {
        ui.slide = None;
        if !ui.extras {
            return 0.0;
        }
        // An undo is the move it takes back, run the other way.
        let (before, after) = if dir < 0 { (new, old) } else { (old, new) };
        ui.slide = Slide::find(before, after).map(|s| Slide { backwards: dir < 0, ..s });
        ui.slide.as_ref().map_or(0.0, Slide::total)
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if (!old.complete && new.complete) || (!old.impossible && new.impossible) {
            2.0 * FLASH_FRAME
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
        ui.displaysel.then(|| (ds.coord(ui.xsel), ds.coord(ui.ysel), ds.tile_size(), ds.tile_size()))
    }

    fn status(state: &State) -> i32 {
        // A dead end can be undone, so it does not count as lost.
        state.complete as i32
    }
}

crate::export_game!(samegame, SameGame);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): with the board
// cleared there is room for a party. Confetti comes down over all of it
// and a few fireworks go up.

use crate::celebrate as party;

fn scene_length(_state: &State) -> f32 {
    3.2
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let tile = ds.tile_size() as f32;
    if tile < 4.0 {
        return;
    }
    let (w, h) = (state.params.w as f32 * tile, state.params.h as f32 * tile);
    let (x0, y0) = (ds.border() as f32, ds.border() as f32);
    let reach = w.min(h) * 0.3;
    for k in 0..5u32 {
        let start = 0.15 + 0.45 * k as f32;
        let cx = x0 + w * (0.15 + 0.7 * party::chance(k, 1));
        let cy = y0 + h * (0.15 + 0.45 * party::chance(k, 2));
        // The rocket goes up from the foot of the board, then bursts.
        let rise = party::phase(t, start - 0.3, start);
        if rise > 0.0 && rise < 1.0 {
            let y = y0 + h + (cy - y0 - h) * party::ease_out(rise);
            dr.thick_line((tile / 12.0).max(1.0), cx, y, cx, y + tile * 0.5, party::GOLD);
        }
        let colour = party::BRIGHT[(k as usize * 3 + 1) % 8];
        party::burst(dr, cx, cy, reach, party::phase(t, start, start + 1.0), 18, k + 20, colour);
        party::burst(dr, cx, cy, reach * 0.6, party::phase(t, start, start + 1.0), 10, k + 40, party::WHITE);
    }
    let pieces = ((state.params.w * state.params.h) as u32 * 2).clamp(40, 400);
    party::confetti(dr, x0, y0, w, h, t, 1.6, 1.6, pieces, 11);
    let (sw, sh) = (
        state.params.w * ds.tile_size() + 2 * ds.border(),
        state.params.h * ds.tile_size() + 2 * ds.border(),
    );
    dr.update(0, 0, sw, sh);
}

pub static SCENE: party::Scene = crate::scene!(c"Same Game", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{compare, Session};
    use std::collections::HashSet;

    extern "C" {
        /// The original C implementation.
        static cref_samegame: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_samegame) }
    }

    fn params(text: &str) -> Params {
        let mut p = SameGame::default_params();
        SameGame::decode_params(&mut p, text.as_bytes());
        p
    }

    /// A game from rows of digits, with spaces for empty squares.
    fn game(rows: &[&str]) -> State {
        let p =
            Params { w: rows[0].len() as i32, h: rows.len() as i32, ncols: 9, scoresub: 2, soluble: true };
        let cells: Vec<String> = rows
            .iter()
            .flat_map(|r| r.chars())
            .map(|ch| if ch == ' ' { "0".to_string() } else { ch.to_string() })
            .collect();
        let desc = cells.join(",");
        assert_eq!(SameGame::validate_desc(&p, desc.as_bytes()), None);
        SameGame::new_game(&p, desc.as_bytes())
    }

    fn play(state: &State, mv: &str) -> State {
        SameGame::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn drawstate(state: &State) -> DrawState {
        DrawState {
            started: false,
            bgcolour: -1,
            tileinner: 30,
            tilegap: 2,
            tiles: vec![-1; state.tiles.len()],
        }
    }

    /// Clicks in the middle of square (x, y).
    fn click(state: &State, ui: &mut Ui, x: i32, y: i32, button: i32) -> Move {
        let ds = drawstate(state);
        SameGame::interpret_move(state, ui, Some(&ds), ds.coord(x) + 15, ds.coord(y) + 15, button)
    }

    #[test]
    fn matches_c_on_presets() {
        for text in [None, Some("10x5c3s2"), Some("15x10c3s2"), Some("15x10c4s2"), Some("20x15c4s2")] {
            for seed in 0..6 {
                compare(c(), &samegame, text, &format!("seed{seed}"), seed, 160, "");
            }
        }
    }

    #[test]
    fn matches_c_on_other_sizes_and_rules() {
        for text in [
            "5x5c3s1", "8x8c9s2r", "6x6c2s2r", "1x2c3s2", "2x1c3s2", "1x3c3s2", "3x1c3s2", "1x9c3s2",
            "9x1c4s1", "7x7c9s2", "4x4c8s2r", "3x3c9s1", "2x2c2s1r", "11x3c5s2", "3x11c5s2",
        ] {
            for seed in 0..5 {
                compare(c(), &samegame, Some(text), &format!("odd{seed}"), seed, 120, "");
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (text, seeds) in [("30x30c5s2", 2), ("60x40c4s2", 1), ("50x50c3s1r", 2)] {
            for seed in 0..seeds {
                compare(c(), &samegame, Some(text), &format!("big{seed}"), seed, 40, "");
            }
        }
    }

    #[test]
    fn matches_c_through_whole_games_on_the_keyboard() {
        // Random clicks rarely land on a selected region, so play with
        // the cursor instead: move a little, then press select twice.
        for (text, seed) in [("5x5c3s2", "a"), ("10x5c3s2", "b"), ("15x10c4s1", "c"), ("8x8c3s2r", "d")] {
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(text), seed);
                let mut lcg = 12345u32;
                for _ in 0..150 {
                    lcg = lcg.wrapping_mul(1103515245).wrapping_add(12345);
                    for step in 0..(lcg >> 16) % 4 {
                        let arrows = [ffi::CURSOR_RIGHT, ffi::CURSOR_DOWN, ffi::CURSOR_LEFT, ffi::CURSOR_UP];
                        s.key(0, 0, arrows[((lcg >> 20) + step) as usize % 4]);
                    }
                    s.key(0, 0, ffi::CURSOR_SELECT);
                    if (lcg >> 24).is_multiple_of(5) {
                        s.key(0, 0, ffi::CURSOR_SELECT2);
                    }
                    s.key(0, 0, ffi::CURSOR_SELECT);
                }
                s.transcript()
            };
            let (c_log, r_log) = (run(c()), run(&samegame));
            assert!(c_log == r_log, "{text}: transcripts differ");
            // The scripts do make moves.
            assert!(r_log.contains("undo=1"), "{text}");
        }
    }

    #[test]
    fn params_round_trip() {
        for (text, full, short) in [
            ("5x5c3s2", "5x5c3s2", "5x5c3s2"),
            ("7", "7x7c3s2", "7x7c3s2"),
            ("7x4", "7x4c3s2", "7x4c3s2"),
            ("12x9c6s1r", "12x9c6s1r", "12x9c6s1"),
            ("4x4s1", "4x4c3s1", "4x4c3s1"),
            ("4x4r", "4x4c3s2r", "4x4c3s2"),
        ] {
            let p = params(text);
            assert_eq!(SameGame::encode_params(&p, true), full);
            assert_eq!(SameGame::encode_params(&p, false), short);
        }
        // Nothing turns solubility back on, as in the C.
        let mut p = params("4x4r");
        SameGame::decode_params(&mut p, b"5x5c3s2");
        assert!(!p.soluble);
    }

    #[test]
    fn presets_are_named_by_size_and_colours() {
        let (name, p) = SameGame::fetch_preset(4).unwrap();
        assert_eq!(name, "20x15, 4 colours");
        assert_eq!(p, params("20x15c4s2"));
        assert!(SameGame::fetch_preset(5).is_none());
        assert!(SameGame::fetch_preset(-1).is_none());
    }

    #[test]
    fn validate_params_reports_each_kind_of_error() {
        let check = |text: &str| SameGame::validate_params(&params(text), true).map(|e| e.to_str().unwrap());
        assert_eq!(check("5x5c3s2"), None);
        assert_eq!(check("0x5c3s2"), Some("Width and height must both be positive"));
        assert_eq!(check("5x0c3s2"), Some("Width and height must both be positive"));
        assert_eq!(check("70000x70000c3s2"), Some("Width times height must not be unreasonably large"));
        assert_eq!(check("5x5c10s2"), Some("Maximum of 9 colours"));
        assert_eq!(check("5x5c2s2"), Some("Number of colours must be at least three"));
        assert_eq!(check("1x1c3s2"), Some("Grid area must be greater than one"));
        assert_eq!(check("5x5c1s2r"), Some("Number of colours must be at least three"));
        assert_eq!(check("5x5c2s2r"), None);
        assert_eq!(check("3x3c5s2r"), Some("Too many colours makes given grid size impossible"));
        assert_eq!(check("5x2c5s2r"), None);
        assert_eq!(check("5x5c3s0"), Some("Scoring system not recognised"));
        assert_eq!(check("5x5c3s3"), Some("Scoring system not recognised"));
        assert_eq!(check("1x2c3s1"), None);
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let p = params("2x2c3s2");
        let check = |desc: &str| SameGame::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("1,2,3,0"), None);
        assert_eq!(check("1,2,3"), Some("Expected comma after number"));
        assert_eq!(check("1,2,3,"), Some("Not enough numbers in string"));
        assert_eq!(check("1,2,x,1"), Some("Not enough numbers in string"));
        assert_eq!(check("1,2;3,1"), Some("Expected comma after number"));
        assert_eq!(check("1,2,3,1,"), Some("Excess junk at end of string"));
        assert_eq!(check("1,2,3,1,2"), Some("Excess junk at end of string"));
        assert_eq!(check("1,2,3,4"), Some("Colour out of range"));
    }

    /// Whether the grid can be cleared completely, by exhaustive search.
    fn can_be_cleared(state: &State, seen: &mut HashSet<Vec<u8>>) -> bool {
        if state.complete {
            return true;
        }
        if state.impossible || !seen.insert(state.tiles.clone()) {
            return false;
        }
        let mut ui = SameGame::new_ui(Some(state));
        let mut tried = vec![false; state.tiles.len()];
        for i in 0..state.tiles.len() {
            if state.tiles[i] == 0 || tried[i] {
                continue;
            }
            ui.sel_clear();
            sel_expand(&mut ui, state, i as i32 % state.params.w, i as i32 / state.params.w);
            if ui.nselected == 0 {
                continue;
            }
            for (t, sel) in tried.iter_mut().zip(&ui.selected) {
                *t |= *sel;
            }
            let mv = sel_movedesc(&mut ui);
            if can_be_cleared(&play(state, &mv), seen) {
                return true;
            }
        }
        false
    }

    #[test]
    fn soluble_grids_are_full_and_can_be_cleared() {
        for text in ["4x4c3s2", "5x4c4s2", "3x5c3s2", "5x5c3s2", "1x7c3s2", "6x1c3s2", "5x3c9s2"] {
            let p = params(text);
            for seed in 0..12 {
                let mut rs = RandomState::new(format!("{text}{seed}").as_bytes());
                let desc = SameGame::new_desc(&p, &mut rs, false).desc;
                assert_eq!(SameGame::validate_desc(&p, desc.as_bytes()), None, "{desc}");
                let state = SameGame::new_game(&p, desc.as_bytes());
                assert!(state.tiles.iter().all(|&t| (1..=p.ncols as u8).contains(&t)), "{desc}");
                assert!(can_be_cleared(&state, &mut HashSet::new()), "{text} {desc} cannot be cleared");
            }
        }
    }

    #[test]
    fn random_grids_have_two_of_every_colour() {
        for text in ["4x4c8s2r", "5x5c2s2r", "9x2c9s2r", "20x20c9s1r"] {
            let p = params(text);
            for seed in 0..10 {
                let mut rs = RandomState::new(format!("{text}{seed}").as_bytes());
                let desc = SameGame::new_desc(&p, &mut rs, false).desc;
                let state = SameGame::new_game(&p, desc.as_bytes());
                for colour in 1..=p.ncols as u8 {
                    assert!(state.tiles.iter().filter(|&&t| t == colour).count() >= 2, "{desc}");
                }
                assert!(state.tiles.iter().all(|&t| (1..=p.ncols as u8).contains(&t)), "{desc}");
            }
        }
    }

    /// The way the C settles the grid: swap by swap until nothing moves.
    fn snuggle_like_c(state: &mut State) {
        let (w, h) = (state.params.w as usize, state.params.h as usize);
        let t = &mut state.tiles;
        loop {
            let mut ndone = 0;
            for x in 0..w {
                for y in (1..h).rev() {
                    if t[y * w + x] == 0 && t[(y - 1) * w + x] != 0 {
                        t.swap(y * w + x, (y - 1) * w + x);
                        ndone += 1;
                    }
                }
            }
            if ndone == 0 {
                break;
            }
        }
        loop {
            let mut ndone = 0;
            for x in 0..w.saturating_sub(1) {
                let empty = |t: &[u8], x: usize| (0..h).all(|y| t[y * w + x] == 0);
                if empty(t, x) && !empty(t, x + 1) {
                    ndone += 1;
                    for y in 0..h {
                        t.swap(y * w + x, y * w + x + 1);
                    }
                }
            }
            if ndone == 0 {
                break;
            }
        }
    }

    #[test]
    fn squares_settle_exactly_as_in_c() {
        let mut rs = RandomState::new(b"snuggle");
        for (w, h) in [(1, 1), (1, 6), (6, 1), (4, 4), (7, 5), (5, 9), (12, 12)] {
            for density in [1, 2, 4, 10] {
                for _ in 0..20 {
                    // Any arrangement at all, including floating squares.
                    let tiles: Vec<u8> = (0..w * h)
                        .map(|_| if rs.upto(density) == 0 { 0 } else { 1 + rs.upto(4) as u8 })
                        .collect();
                    let p = Params { w, h, ncols: 4, scoresub: 2, soluble: true };
                    let mut a = State { params: p, tiles, score: 0, complete: false, impossible: false };
                    let mut b = a.clone();
                    sg_snuggle(&mut a);
                    snuggle_like_c(&mut b);
                    assert_eq!(a.tiles, b.tiles);
                }
            }
        }
    }

    #[test]
    fn removing_squares_makes_the_rest_fall_and_close_up() {
        let state = game(&["123", "113", "223"]);
        // The three 1s: the 2 above them falls... there is none; column 0
        // keeps its 2, column 1 keeps the 2 from the top and bottom rows.
        let next = play(&state, "M0,3,4");
        assert_eq!(SameGame::text_format(&next), "  3\n 23\n223\n");
        assert_eq!(next.score, 1);
        assert!(!next.complete && !next.impossible);

        // The column of 3s goes, and nothing needs to move.
        let next = play(&next, "M2,5,8");
        assert_eq!(SameGame::text_format(&next), "   \n 2 \n22 \n");
        assert_eq!(next.score, 2);

        let next = play(&next, "M4,6,7");
        assert_eq!(SameGame::text_format(&next), "   \n   \n   \n");
        assert!(next.complete);
        assert_eq!(SameGame::status(&next), 1);
        assert_eq!(next.score, 3);

        // An emptied column in the middle closes up to the left.
        let state = game(&["121", "121"]);
        let next = play(&state, "M1,4");
        assert_eq!(SameGame::text_format(&next), "11 \n11 \n");
    }

    #[test]
    fn scores_follow_the_chosen_system() {
        let rows = ["1111", "1111", "2345"];
        let mut state = game(&rows);
        assert_eq!(play(&state, "M0,1,2,3,4,5,6,7").score, 36);
        assert_eq!(play(&state, "M0,1").score, 0);
        assert_eq!(play(&state, "M0").score, 0);
        state.params.scoresub = 1;
        assert_eq!(play(&state, "M0,1,2,3,4,5,6,7").score, 49);
        assert_eq!(play(&state, "M0,1").score, 1);
        assert_eq!(play(&state, "M0").score, 0);
        assert_eq!(play(&state, "M").score, 0);
    }

    #[test]
    fn a_grid_with_no_pairs_is_stuck_but_not_lost() {
        let state = game(&["12", "11"]);
        let next = play(&state, "M0,2,3");
        assert_eq!(SameGame::text_format(&next), "  \n2 \n");
        assert!(next.impossible && !next.complete);
        assert_eq!(SameGame::status(&next), 0);
        let mut ui = SameGame::new_ui(Some(&next));
        assert_eq!(SameGame::flash_length(&state, &next, 1, &mut ui), 2.0 * FLASH_FRAME);
        assert_eq!(SameGame::flash_length(&next, &next, 1, &mut ui), 0.0);
    }

    #[test]
    fn bad_moves_are_refused() {
        let state = game(&["12", "11"]);
        for mv in ["", "S", "m0", "M4", "M-1", "M0,x", "M0;1", "M 0", "M0,,1"] {
            assert!(SameGame::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // A trailing comma is tolerated, as in the C.
        assert!(SameGame::execute_move(&state, b"M0,2,").is_some());
    }

    #[test]
    fn clicking_selects_a_region_and_clicking_again_removes_it() {
        let state = game(&["1221", "1321", "3331"]);
        let mut ui = SameGame::new_ui(Some(&state));

        assert_eq!(click(&state, &mut ui, 1, 0, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(ui.nselected, 3);
        assert!(ui.is_sel(1, 0) && ui.is_sel(2, 0) && ui.is_sel(2, 1));
        assert!(!ui.is_sel(0, 0) && !ui.is_sel(3, 0));

        // Another region replaces the selection.
        assert_eq!(click(&state, &mut ui, 0, 2, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(ui.nselected, 4);
        assert!(ui.is_sel(1, 1) && !ui.is_sel(1, 0));

        // The right button drops it.
        assert_eq!(click(&state, &mut ui, 1, 2, ffi::RIGHT_BUTTON), Move::UiUpdate);
        assert_eq!(ui.nselected, 0);
        assert!(ui.selected.iter().all(|s| !s));

        // The right button selects too, and the left one then removes.
        assert_eq!(click(&state, &mut ui, 3, 2, ffi::RIGHT_BUTTON), Move::UiUpdate);
        assert_eq!(ui.nselected, 3);
        assert_eq!(click(&state, &mut ui, 3, 0, ffi::LEFT_BUTTON), Move::Make("M3,7,11".into()));
        assert_eq!(ui.nselected, 0);
        assert!(ui.selected.iter().all(|s| !s));
    }

    #[test]
    fn lone_and_empty_squares_cannot_be_selected() {
        let state = game(&["  2", "122", "311"]);
        let mut ui = SameGame::new_ui(Some(&state));

        assert_eq!(click(&state, &mut ui, 2, 0, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(ui.nselected, 3);
        // A lone square clears the selection and selects nothing.
        assert_eq!(click(&state, &mut ui, 0, 2, ffi::LEFT_BUTTON), Move::UiUpdate);
        assert_eq!(ui.nselected, 0);
        assert!(ui.selected.iter().all(|s| !s));

        // An empty square does nothing at all, not even to the selection.
        click(&state, &mut ui, 2, 0, ffi::LEFT_BUTTON);
        assert_eq!(click(&state, &mut ui, 0, 0, ffi::LEFT_BUTTON), Move::NoEffect);
        assert_eq!(ui.nselected, 3);

        // Outside the grid.
        let ds = drawstate(&state);
        for (x, y) in [(0, 40), (ds.coord(3) + 1, 40), (40, 0), (40, ds.coord(3) + 1)] {
            assert_eq!(
                SameGame::interpret_move(&state, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON),
                Move::Unused
            );
        }
        assert_eq!(
            SameGame::interpret_move(&state, &mut ui, Some(&ds), 40, 40, ffi::LEFT_DRAG),
            Move::Unused
        );
        assert_eq!(SameGame::interpret_move(&state, &mut ui, Some(&ds), 40, 40, b'x' as i32), Move::Unused);
    }

    #[test]
    fn the_cursor_wraps_and_the_buttons_say_what_they_do() {
        let state = game(&["12 ", "113"]);
        let mut ui = SameGame::new_ui(Some(&state));
        let label = |ui: &Ui, b| SameGame::current_key_label(ui, &state, b).to_str().unwrap();
        let key = |ui: &mut Ui, b| SameGame::interpret_move(&state, ui, None, 0, 0, b);

        // The first arrow only shows the cursor.
        assert!(!ui.displaysel);
        assert_eq!(key(&mut ui, ffi::CURSOR_LEFT), Move::UiUpdate);
        assert!(ui.displaysel);
        assert_eq!((ui.xsel, ui.ysel), (2, 0));
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "");
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), Move::NoEffect);

        assert_eq!(key(&mut ui, ffi::CURSOR_UP), Move::UiUpdate);
        assert_eq!((ui.xsel, ui.ysel), (2, 1));
        // A lone square: nothing to select, and nothing selected to drop.
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "");

        assert_eq!(key(&mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
        assert_eq!((ui.xsel, ui.ysel), (0, 1));
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "Select");
        assert_eq!(label(&ui, ffi::CURSOR_SELECT2), "Select");
        assert_eq!(label(&ui, b'x' as i32), "");
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT2), Move::UiUpdate);
        assert_eq!(ui.nselected, 3);
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "Remove");
        assert_eq!(label(&ui, ffi::CURSOR_SELECT2), "Unselect");

        // On a lone square, select would drop the selection.
        ui.xsel = 2;
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "Unselect");
        ui.xsel = 0;

        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT2), Move::UiUpdate);
        assert_eq!(ui.nselected, 0);
        key(&mut ui, ffi::CURSOR_SELECT);
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), Move::Make("M0,3,4".into()));

        // The mouse hides the cursor again; with no drawing yet it does
        // nothing else.
        assert_eq!(key(&mut ui, ffi::LEFT_BUTTON), Move::Unused);
        assert!(!ui.displaysel);
    }

    #[test]
    fn a_new_state_drops_the_selection() {
        let state = game(&["11", "22"]);
        let mut ui = SameGame::new_ui(Some(&state));
        click(&state, &mut ui, 0, 0, ffi::LEFT_BUTTON);
        assert_eq!(ui.nselected, 2);
        let next = play(&state, "M2,3");
        assert!(!SameGame::changed_state(&mut ui, Some(&state), &next));
        assert_eq!(ui.nselected, 0);
        assert!(ui.selected.iter().all(|s| !s));

        let done = play(&next, "M2,3");
        assert!(done.complete);
        assert!(SameGame::changed_state(&mut ui, Some(&next), &done));
        assert!(!SameGame::changed_state(&mut ui, Some(&done), &done));
        assert!(!SameGame::changed_state(&mut ui, None, &done));
    }

    #[test]
    fn selecting_a_huge_region_is_quick() {
        // One colour over a large grid: the C sweeps the whole grid once
        // for every step the selection spreads.
        let (w, h) = (200, 200);
        let p = Params { w, h, ncols: 3, scoresub: 2, soluble: true };
        let state = State {
            params: p,
            tiles: vec![1; (w * h) as usize],
            score: 0,
            complete: false,
            impossible: false,
        };
        let mut ui = SameGame::new_ui(Some(&state));
        sel_expand(&mut ui, &state, 100, 100);
        assert_eq!(ui.nselected, w * h);
        let mv = sel_movedesc(&mut ui);
        let next = play(&state, &mv);
        assert!(next.complete);
        assert_eq!(next.score, (w * h - 2) * (w * h - 2));
    }

    #[test]
    fn sizes_follow_the_tile_size() {
        let p = params("5x5c3s2");
        assert_eq!(SameGame::compute_size(&p, 32, None), (5 * 32 + 32 - 2, 5 * 32 + 32 - 2));
        assert_eq!(SameGame::compute_size(&params("20x15c4s2"), 7, None), (20 * 7 + 6, 15 * 7 + 6));
        assert_eq!(SameGame::compute_size(&p, 8, None), (5 * 8 + 8 - 1, 5 * 8 + 8 - 1));
    }

    #[test]
    fn a_move_is_shown_happening_only_for_the_app() {
        // The app's own; the original has nothing like it.
        let state = game(&["1231", "1131", "2231"]);
        let next = play(&state, "M0,4,5");
        assert_eq!(SameGame::text_format(&next), "  31\n 231\n2231\n");
        let mut ui = SameGame::new_ui(Some(&state));
        assert_eq!(SameGame::anim_length(&state, &next, 1, &mut ui), 0.0);
        assert!(ui.slide.is_none());

        assert!(matches!(
            SameGame::interpret_move(&state, &mut ui, None, -1, -1, ffi::APP_EXTRAS_ON),
            Move::UiUpdate
        ));
        assert!(matches!(
            SameGame::interpret_move(&state, &mut ui, None, -1, -1, ffi::APP_EXTRAS_ON),
            Move::NoEffect
        ));
        let time = SameGame::anim_length(&state, &next, 1, &mut ui);
        let slide = ui.slide.as_ref().unwrap();
        // The three 1s on the left go, and not the column of them on the right.
        let mut removed = slide.removed.clone();
        removed.sort();
        assert_eq!(removed, [(0, 0, 1), (0, 1, 1), (1, 1, 1)]);
        // Only the 2 at the top falls, and no column empties.
        let moved: Vec<_> = slide
            .kept
            .iter()
            .filter(|k| (k.x, k.y) != (k.x1, k.y1))
            .map(|k| (k.x, k.y, k.x1, k.y1))
            .collect();
        assert_eq!(moved, [(1, 0, 1, 1)]);
        assert_eq!(slide.area, (0, 0, 1, 1));
        assert!(slide.fall > 0.0 && slide.close == 0.0 && !slide.backwards);
        assert_eq!(time, slide.total());

        // Undone, the same thing runs the other way.
        assert_eq!(SameGame::anim_length(&next, &state, -1, &mut ui), time);
        assert!(ui.slide.as_ref().unwrap().backwards);

        // An emptied column makes the ones to its right close up.
        let state = game(&["121", "121"]);
        let next = play(&state, "M1,4");
        SameGame::anim_length(&state, &next, 1, &mut ui);
        let slide = ui.slide.as_ref().unwrap();
        assert!(slide.fall == 0.0 && slide.close > 0.0);
        assert_eq!(slide.area, (1, 0, 2, 1));
        assert!(slide.kept.iter().all(|k| k.x1 == k.x.min(1) && k.y1 == k.y));

        // Two positions that no one move lies between are not shown at all.
        assert_eq!(SameGame::anim_length(&next, &next, 1, &mut ui), 0.0);
        assert!(ui.slide.is_none());
    }

    #[test]
    fn moves_shown_happening_play_the_same_game() {
        let mut plain = Session::new(&samegame, Some("8x6c3s2"), "slide");
        let mut shown = Session::new(&samegame, Some("8x6c3s2"), "slide");
        shown.key(-1, -1, ffi::APP_EXTRAS_ON);
        for s in [&mut plain, &mut shown] {
            let (ts, _, _) = s.fit(300, 300, false, 1.0);
            // Every square twice: once to select its group and once to
            // remove it. Then one move is undone.
            for i in 0..12 {
                let (x, y) = (i * 5 % 8, i * 7 % 6);
                for _ in 0..2 {
                    s.key(ts / 2 + ts * x + ts / 2, ts / 2 + ts * y + ts / 2, ffi::LEFT_BUTTON);
                    s.key(ts / 2 + ts * x + ts / 2, ts / 2 + ts * y + ts / 2, ffi::LEFT_RELEASE);
                }
            }
            s.key(0, 0, 'u' as i32);
        }
        assert_eq!(plain.save(), shown.save());
        assert!(shown.transcript().contains("timer on"));
        // Nothing is drawn outside the puzzle while squares are moving.
        let log = shown.transcript();
        assert!(log.contains("clip "));
    }
}
