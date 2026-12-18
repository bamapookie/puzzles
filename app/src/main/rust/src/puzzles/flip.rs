//! Flip: light up all the squares on a grid, where each click toggles an
//! overlapping set of lights.
//!
//! Ported from `flip.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::random::RandomState;
use crate::tree234::{Rel, Tree234};
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::ffi::CStr;

const COL_BACKGROUND: i32 = 0;
const COL_WRONG: i32 = 1;
const COL_RIGHT: i32 = 2;
const COL_GRID: i32 = 3;
const COL_DIAG: i32 = 4;
const COL_HINT: i32 = 5;
const COL_CURSOR: i32 = 6;
const NCOLOURS: usize = 7;

const PREFERRED_TILE_SIZE: i32 = 48;
const ANIM_TIME: f32 = 0.25;
const FLASH_FRAME: f32 = 0.07;

// Possible ways to decide which lights are toggled by each click.
// Essentially, each of these describes a means of inventing a matrix over
// GF(2).
const CROSSES: i32 = 0;
const RANDOM: i32 = 1;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub w: i32,
    pub h: i32,
    pub matrix_type: i32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    w: i32,
    h: i32,
    moves: i32,
    completed: bool,
    cheated: bool,
    hints_active: bool,
    /// One byte per square: bit 0 is set while the square still needs to
    /// change, bit 1 marks it as part of the solver's hint.
    grid: Vec<u8>,
    /// `w*h` by `w*h`: row `i` says which squares a click on square `i`
    /// toggles. Shared by every state of one game.
    matrix: Rc<Vec<u8>>,
}

pub struct Ui {
    cx: i32,
    cy: i32,
    cdraw: bool,
}

pub struct DrawState {
    w: i32,
    h: i32,
    started: bool,
    tiles: Vec<u8>,
    tilesize: i32,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize / 2
    }
    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }
    fn tile_at(&self, x: i32) -> i32 {
        (x - self.border() + self.tilesize) / self.tilesize - 1
    }
}

const PRESETS: [Params; 6] = [
    Params { w: 3, h: 3, matrix_type: CROSSES },
    Params { w: 4, h: 4, matrix_type: CROSSES },
    Params { w: 5, h: 5, matrix_type: CROSSES },
    Params { w: 3, h: 3, matrix_type: RANDOM },
    Params { w: 4, h: 4, matrix_type: RANDOM },
    Params { w: 5, h: 5, matrix_type: RANDOM },
];

const HEX_DIGITS: &[u8] = b"0123456789abcdefABCDEF";

/// Writes an array of flags as hex digits, four flags to a digit.
fn encode_bitmap(bmp: &[u8], out: &mut String) {
    for chunk in bmp.chunks(4) {
        let mut v = 0;
        for (j, &b) in chunk.iter().enumerate() {
            if b != 0 {
                v |= 8 >> j;
            }
        }
        out.push(b"0123456789abcdef"[v] as char);
    }
}

/// Reads `len` flags from hex digits. Anything that is not a hex digit
/// counts as zero, as does running off the end.
fn decode_bitmap(len: usize, hex: &[u8]) -> Vec<u8> {
    let mut bmp = vec![0u8; len];
    for (i, chunk) in bmp.chunks_mut(4).enumerate() {
        let v = match hex.get(i).copied().unwrap_or(0) {
            c @ b'0'..=b'9' => c - b'0',
            c @ b'A'..=b'F' => c - b'A' + 10,
            c @ b'a'..=b'f' => c - b'a' + 10,
            _ => 0,
        };
        for (j, b) in chunk.iter_mut().enumerate() {
            *b = (v & (8 >> j) != 0) as u8;
        }
    }
    bmp
}

/// A candidate addition to a random matrix: making a click on (cx, cy)
/// also toggle (x, y).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Sq {
    /// The click square.
    cx: i32,
    cy: i32,
    /// The output square.
    x: i32,
    y: i32,
    /// Number of click squares which currently affect this output square.
    coverage: i32,
    /// Number of output squares currently affected by this click square.
    ominosize: i32,
}

/// Order for choosing the next square to add: by coverage, then by omino
/// size, then everything else.
fn sqcmp_pick(a: &Sq, b: &Sq) -> Ordering {
    (a.coverage, a.ominosize, a.cy, a.cx, a.y, a.x).cmp(&(b.coverage, b.ominosize, b.cy, b.cx, b.y, b.x))
}

/// Order for adjusting the coverage figures after a change: by coverage
/// and output square, then everything else.
fn sqcmp_cov(a: &Sq, b: &Sq) -> Ordering {
    (a.coverage, a.y, a.x, a.ominosize, a.cy, a.cx).cmp(&(b.coverage, b.y, b.x, b.ominosize, b.cy, b.cx))
}

/// Order for adjusting the omino sizes after a change: by omino size and
/// click square, then everything else.
fn sqcmp_osize(a: &Sq, b: &Sq) -> Ordering {
    (a.ominosize, a.cy, a.cx, a.coverage, a.y, a.x).cmp(&(b.ominosize, b.cy, b.cx, b.coverage, b.y, b.x))
}

/// The candidate squares, indexed three ways. The three always hold the
/// same elements.
struct Candidates {
    pick: Tree234<Sq>,
    cov: Tree234<Sq>,
    osize: Tree234<Sq>,
}

impl Candidates {
    fn new() -> Self {
        Candidates {
            pick: Tree234::new(sqcmp_pick),
            cov: Tree234::new(sqcmp_cov),
            osize: Tree234::new(sqcmp_osize),
        }
    }

    fn add(&mut self, sq: Sq) {
        if self.pick.add(sq).is_ok() {
            let _ = self.cov.add(sq);
            let _ = self.osize.add(sq);
        }
    }

    fn del(&mut self, sq: &Sq) {
        self.pick.del(sq);
        self.cov.del(sq);
        self.osize.del(sq);
    }

    /// Considers (x, y) as a new output square for a click on (cx, cy).
    fn add_sq(&mut self, w: i32, h: i32, cx: i32, cy: i32, x: i32, y: i32, matrix: &[u8]) {
        let wh = (w * h) as usize;
        if x < 0 || x >= w || y < 0 || y >= h {
            return;
        }
        if (x - cx).abs() > 1 || (y - cy).abs() > 1 {
            return;
        }
        let click = (cy * w + cx) as usize;
        let out = (y * w + x) as usize;
        if matrix[click * wh + out] != 0 {
            return;
        }

        let coverage = (0..wh).filter(|i| matrix[i * wh + out] != 0).count() as i32;
        let ominosize = matrix[click * wh..(click + 1) * wh].iter().filter(|&&m| m != 0).count() as i32;
        self.add(Sq { cx, cy, x, y, coverage, ominosize });
    }

    fn add_neighbours(&mut self, w: i32, h: i32, cx: i32, cy: i32, x: i32, y: i32, matrix: &[u8]) {
        self.add_sq(w, h, cx, cy, x - 1, y, matrix);
        self.add_sq(w, h, cx, cy, x + 1, y, matrix);
        self.add_sq(w, h, cx, cy, x, y - 1, matrix);
        self.add_sq(w, h, cx, cy, x, y + 1, matrix);
    }
}

/// Invents a random matrix in which each click toggles a connected group
/// of squares round the one clicked.
fn random_matrix(w: i32, h: i32, rs: &mut RandomState) -> Vec<u8> {
    let wh = (w * h) as usize;
    let mut matrix = vec![0u8; wh * wh];

    loop {
        let mut t = Candidates::new();

        matrix.fill(0);
        for i in 0..wh {
            matrix[i * wh + i] = 1;
        }

        for i in 0..w * h {
            let (ix, iy) = (i % w, i / w);
            t.add_neighbours(w, h, ix, iy, ix, iy, &matrix);
        }

        // Repeatedly choose a square to add to the matrix, until we have
        // enough: arbitrarily, the same as the total number of set bits
        // in the crosses matrix. (The centre squares are already there.)
        let limit = 4 * w * h - 2 * (w + h);

        for _ in 0..limit {
            // Find the lowest element in the pick order, then the highest
            // with the same coverage and omino size, by setting all the
            // other fields to more than any real value.
            let mut bound = *t.pick.index(0).expect("a square is left to add");
            bound.cx = w * h;
            bound.cy = w * h;
            bound.x = w * h;
            bound.y = w * h;
            let (k, _) = t.pick.find_rel(&bound, Rel::Lt).expect("the lowest square is below the bound");

            // Pick at random from all elements up to that one.
            let k = rs.upto((k + 1) as _) as usize;
            let sq = *t.pick.index(k).expect("index is in range");
            t.del(&sq);

            // Add this square to the matrix.
            matrix[(sq.cy * w + sq.cx) as usize * wh + (sq.y * w + sq.x) as usize] = 1;

            // Correct the coverage of every candidate which points at
            // this output square.
            let mut probe = sq;
            probe.cx = -1;
            probe.cy = -1;
            probe.ominosize = -1;
            while let Some((_, &sq2)) = t.cov.find_rel(&probe, Rel::Gt) {
                if !(sq2.coverage == sq.coverage && sq2.x == sq.x && sq2.y == sq.y) {
                    break;
                }
                t.del(&sq2);
                t.add(Sq { coverage: sq2.coverage + 1, ..sq2 });
            }

            // Correct the omino size of every candidate which points at
            // this click square.
            let mut probe = sq;
            probe.x = -1;
            probe.y = -1;
            probe.coverage = -1;
            while let Some((_, &sq2)) = t.osize.find_rel(&probe, Rel::Gt) {
                if !(sq2.ominosize == sq.ominosize && sq2.cx == sq.cx && sq2.cy == sq.cy) {
                    break;
                }
                t.del(&sq2);
                t.add(Sq { ominosize: sq2.ominosize + 1, ..sq2 });
            }

            // The square we picked is finished with, but its neighbours
            // now need to appear.
            t.add_neighbours(w, h, sq.cx, sq.cy, sq.x, sq.y, &matrix);
        }

        // Finally, check whether any two matrix rows are exactly
        // identical. If so, this is not an acceptable matrix, and we give
        // up and go round again. (Most of what happens in these matrices
        // is local, so the chance of some neighbourhood having two
        // identical regions increases with the grid area. The C compared
        // every pair of rows; sorting them finds the same thing faster.)
        let row = |i: usize| &matrix[i * wh..(i + 1) * wh];
        let mut order: Vec<usize> = (0..wh).collect();
        order.sort_unstable_by(|&a, &b| row(a).cmp(row(b)));
        if order.windows(2).all(|pair| row(pair[0]) != row(pair[1])) {
            return matrix;
        }
    }
}

fn draw_tile(
    dr: &mut Drawing,
    ds: &DrawState,
    state: &State,
    x: i32,
    y: i32,
    tile: i32,
    anim: bool,
    animtime: f32,
) {
    let (w, h) = (ds.w, ds.h);
    let wh = (w * h) as usize;
    let ts = ds.tilesize;
    let (bx, by) = (ds.coord(x), ds.coord(y));
    let dcol = if tile & 4 != 0 { COL_CURSOR } else { COL_DIAG };

    dr.clip(bx + 1, by + 1, ts - 1, ts - 1);

    let face = if tile & 1 != 0 { COL_WRONG } else { COL_RIGHT };
    dr.rect(bx + 1, by + 1, ts - 1, ts - 1, if anim { COL_BACKGROUND } else { face });
    if anim {
        // Draw a polygon indicating that the square is diagonally
        // flipping over.
        let t = (ts as f32 * animtime) as i32;
        let coords = [bx + ts, by, bx + t, by + t, bx, by + ts, bx + ts - t, by + ts - t];

        let colour = if animtime < 0.5 { COL_WRONG + COL_RIGHT - face } else { face };
        dr.polygon(&coords, colour, COL_GRID);
    }

    // Draw a little diagram in the tile which indicates which surrounding
    // tiles flip when this one is clicked.
    let row = &state.matrix[(y * w + x) as usize * wh..];
    for i in 0..h {
        for j in 0..w {
            if row[(i * w + j) as usize] != 0 {
                let (ox, oy) = (j - x, i - y);
                let td = if ts / 16 != 0 { ts / 16 } else { 1 };
                let cx = (bx + ts / 2) + (2 * ox - 1) * td;
                let cy = (by + ts / 2) + (2 * oy - 1) * td;
                if ox == 0 && oy == 0 {
                    dr.rect(cx, cy, 2 * td + 1, 2 * td + 1, dcol);
                } else {
                    dr.line(cx, cy, cx + 2 * td, cy, dcol);
                    dr.line(cx, cy + 2 * td, cx + 2 * td, cy + 2 * td, dcol);
                    dr.line(cx, cy, cx, cy + 2 * td, dcol);
                    dr.line(cx + 2 * td, cy, cx + 2 * td, cy + 2 * td, dcol);
                }
            }
        }
    }

    // Draw a hint rectangle if required.
    if tile & 2 != 0 {
        let (mut x1, mut x2) = (bx + ts / 20, bx + ts - ts / 20);
        let (mut y1, mut y2) = (by + ts / 20, by + ts - ts / 20);
        for _ in 0..3 {
            dr.line(x1, y1, x2, y1, COL_HINT);
            dr.line(x1, y2, x2, y2, COL_HINT);
            dr.line(x1, y1, x1, y2, COL_HINT);
            dr.line(x2, y1, x2, y2, COL_HINT);
            x1 += 1;
            y1 += 1;
            x2 -= 1;
            y2 -= 1;
        }
    }

    dr.unclip();

    dr.update(bx + 1, by + 1, ts - 1, ts - 1);
}

pub struct Flip;

impl Game for Flip {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Flip";
    const WINHELP_TOPIC: &'static CStr = c"games.flip";
    const HTMLHELP_TOPIC: &'static CStr = c"flip";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        Params { w: 5, h: 5, matrix_type: CROSSES }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        let kind = if p.matrix_type == CROSSES { "Crosses" } else { "Random" };
        Some((format!("{}x{} {}", p.w, p.h, kind), p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string);
        params.h = params.w;
        let mut rest = &string[digits(string)..];
        if let Some(height) = rest.strip_prefix(b"x") {
            params.h = atoi(height);
            rest = &height[digits(height)..];
        }
        match rest.first() {
            Some(b'r') => params.matrix_type = RANDOM,
            Some(b'c') => params.matrix_type = CROSSES,
            _ => {}
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let kind = match (full, params.matrix_type == CROSSES) {
            (false, _) => "",
            (true, true) => "c",
            (true, false) => "r",
        };
        format!("{}x{}{}", params.w, params.h, kind)
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::Choices {
                name: c"Shape type",
                kw: None,
                names: c":Crosses:Random",
                kws: None,
                selected: params.matrix_type,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), matrix_type: cfg.choice(2) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w <= 0 || params.h <= 0 {
            return Some(c"Width and height must both be greater than zero");
        }
        if params.w > (i32::MAX - 3) / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        let wh = params.w * params.h;
        if wh > (i32::MAX - 3) / wh {
            return Some(c"Width times height is too large");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h) = (params.w, params.h);
        let wh = (w * h) as usize;

        // First set up the matrix.
        let matrix = if params.matrix_type == RANDOM {
            random_matrix(w, h, rs)
        } else {
            let mut matrix = vec![0u8; wh * wh];
            for i in 0..w * h {
                let (ix, iy) = (i % w, i / w);
                for j in 0..w * h {
                    let (jx, jy) = (j % w, j / w);
                    matrix[i as usize * wh + j as usize] = ((jx - ix).abs() + (jy - iy).abs() <= 1) as u8;
                }
            }
            matrix
        };

        // Now invent a random initial set of lights.
        //
        // At first glance it looks as if it might be quite difficult to
        // choose equiprobably from all soluble light sets. After all,
        // soluble light sets are those in the image space of the
        // transformation matrix; so first we'd have to identify that
        // space and its dimension, then pick a random coordinate for each
        // basis vector and recombine.
        //
        // However, vector spaces are nicely orthogonal and relieve us of
        // all that difficulty. For every point in the image space, there
        // are precisely as many points in the input space that map to it
        // as there are elements in the kernel of the matrix; and these
        // cosets are all disjoint and cover the whole space. So we can
        // simply choose equiprobably from the _input_ space and filter
        // the result through the matrix, and thereby choose equiprobably
        // from all the output points.
        let mut grid = vec![0u8; wh];
        loop {
            grid.fill(0);
            for i in 0..wh {
                if rs.upto(2) != 0 {
                    for j in 0..wh {
                        grid[j] ^= matrix[i * wh + j];
                    }
                }
            }
            // Ensure we don't have the solved state already.
            if grid.iter().any(|&g| g != 0) {
                break;
            }
        }

        // The description is the matrix and the starting grid as two
        // great big hex bitmaps.
        let mut desc = String::with_capacity((wh * wh + wh) / 4 + 3);
        encode_bitmap(&matrix, &mut desc);
        desc.push(',');
        encode_bitmap(&grid, &mut desc);
        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let wh = (params.w * params.h) as usize;
        let (mlen, glen) = ((wh * wh).div_ceil(4), wh.div_ceil(4));
        let span = |s: &[u8]| s.iter().take_while(|c| HEX_DIGITS.contains(c)).count();

        if span(desc) != mlen {
            return Some(c"Matrix description is wrong length");
        }
        if desc.get(mlen) != Some(&b',') {
            return Some(c"Expected comma after matrix description");
        }
        let grid = &desc[mlen + 1..];
        if span(grid) != glen {
            return Some(c"Grid description is wrong length");
        }
        if grid.len() > glen {
            return Some(c"Unexpected data after grid description");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let wh = (params.w * params.h) as usize;
        let mlen = (wh * wh).div_ceil(4);
        State {
            w: params.w,
            h: params.h,
            moves: 0,
            completed: false,
            cheated: false,
            hints_active: false,
            grid: decode_bitmap(wh, desc.get(mlen + 1..).unwrap_or(b"")),
            matrix: Rc::new(decode_bitmap(wh * wh, desc)),
        }
    }

    fn solve(_orig: &State, currstate: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let wh = (currstate.w * currstate.h) as usize;
        let width = wh + 1;

        // Set up a list of simultaneous equations. Each one is of length
        // wh+1 and has wh coefficients followed by a value.
        let mut equations = vec![0u8; width * wh];
        for i in 0..wh {
            for j in 0..wh {
                equations[i * width + j] = currstate.matrix[j * wh + i];
            }
            equations[i * width + wh] = currstate.grid[i] & 1;
        }

        // Perform Gaussian elimination over GF(2).
        let mut rowsdone = 0;
        let mut colsdone = 0;
        // Columns that no equation controls.
        let mut und: Vec<usize> = Vec::new();
        while rowsdone < wh {
            // Find the leftmost column which has a 1 in it somewhere
            // outside the first `rowsdone' rows.
            let mut found = None;
            for i in colsdone..wh {
                if let Some(j) = (rowsdone..wh).find(|&j| equations[j * width + i] != 0) {
                    found = Some((i, j));
                    break;
                }
                und.push(i);
            }

            // If there wasn't one, then we've finished: all remaining
            // equations are of the form 0 = constant. If any of them
            // wants 0 to be equal to 1, the problem is insoluble
            // (therefore hopefully one typed in by a user).
            let Some((i, j)) = found else {
                if (rowsdone..wh).any(|j| equations[j * width + wh] != 0) {
                    return Err(c"No solution exists for this position");
                }
                break;
            };

            // We've found a 1 in column i, and the topmost one is in row
            // j. Do a row-XOR to move it up to the topmost row if it
            // isn't already there.
            let (top, below) = equations.split_at_mut((rowsdone + 1) * width);
            let top = &mut top[rowsdone * width..];
            if j > rowsdone {
                let source = &below[(j - rowsdone - 1) * width..][..width];
                top.iter_mut().zip(source).for_each(|(a, b)| *a ^= b);
            }

            // Do row-XORs to eliminate that 1 from all rows below.
            for row in below.chunks_exact_mut(width) {
                if row[i] != 0 {
                    row.iter_mut().zip(top.iter()).for_each(|(a, b)| *a ^= b);
                }
            }

            // Mark this row and column as done.
            rowsdone += 1;
            colsdone = i + 1;
        }

        // If we reach here, we have the ability to produce a solution. So
        // we go through _all_ possible solutions (each corresponding to a
        // set of arbitrary choices of those components not directly
        // determined by an equation), and pick one requiring the smallest
        // number of flips.
        let mut solution = vec![0u8; wh];
        let mut shortest = vec![0u8; wh];
        let mut bestlen = wh + 1;
        loop {
            // Find a solution based on the current values of the
            // undetermined variables.
            for j in (0..rowsdone).rev() {
                let eq = &equations[j * width..(j + 1) * width];
                // Find the leftmost set bit in this equation, and compute
                // that variable using the rest.
                let i = eq[..wh].iter().position(|&e| e != 0).expect("every finished row has a 1");
                let mut v = eq[wh];
                for k in i + 1..wh {
                    if eq[k] != 0 {
                        v ^= solution[k];
                    }
                }
                solution[i] = v;
            }

            // Keep this solution if it is shorter than the best so far.
            let len = solution.iter().filter(|&&s| s != 0).count();
            if len < bestlen {
                bestlen = len;
                shortest.copy_from_slice(&solution);
            }

            // Now increment the binary number given by the undetermined
            // variables: turn all 1s into 0s until we see a 0, at which
            // point we turn it into a 1. If we never see one, we have
            // wrapped round and enumerated all solutions.
            let mut wrapped = true;
            for &u in &und {
                solution[u] ^= 1;
                if solution[u] != 0 {
                    wrapped = false;
                    break;
                }
            }
            if wrapped {
                break;
            }
        }

        // Produce a move string encoding the solution.
        let mut ret = String::with_capacity(wh + 1);
        ret.push('S');
        ret.extend(shortest.iter().map(|&s| if s != 0 { '1' } else { '0' }));
        Ok(ret)
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.w as isize, state.h as isize);
        let wh = (w * h) as usize;
        let (cw, ch) = (4isize, 4isize);
        let (gw, gh) = (w * cw + 2, h * ch + 1);
        let len = (gw * gh) as usize;
        let mut board = vec![b' '; len];
        let (right, down) = (1isize, gw);

        for r in 0..h {
            for c in 0..w {
                let cell = r * ch * gw + c * cw;
                let center = cell + (ch / 2) * down + cw / 2 * right;
                let sq = (r * w + c) as usize;
                let mark = if state.grid[sq] & 1 != 0 { b'#' } else { b'.' };
                // Mark each neighbour this square toggles.
                for dy in -1 + (r == 0) as isize..=1 - (r == h - 1) as isize {
                    for dx in -1 + (c == 0) as isize..=1 - (c == w - 1) as isize {
                        if state.matrix[sq * wh + ((r + dy) * w + c + dx) as usize] != 0 {
                            board[(center + dy * down + dx * right) as usize] = mark;
                        }
                    }
                }
                board[cell as usize] = b'+';
                for dx in 1..cw {
                    board[(cell + dx * right) as usize] = b'-';
                }
                for dy in 1..ch {
                    board[(cell + dy * down) as usize] = b'|';
                }
            }
            let edge = r * ch * gw + gw - 2;
            board[edge as usize] = b'+';
            board[edge as usize + 1] = b'\n';
            for dy in 1..ch {
                board[(edge + dy * down) as usize] = b'|';
                board[(edge + 1 + dy * down) as usize] = b'\n';
            }
        }
        let last = len - gw as usize;
        board[last..len - 2].fill(b'-');
        for c in 0..=w {
            board[last + (cw * c) as usize] = b'+';
        }
        board[len - 1] = b'\n';
        String::from_utf8(board).expect("the board is ASCII")
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        let visible = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0;
        Ui { cx: 0, cy: 0, cdraw: visible }
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        (Vec::new(), ffi::ANDROID_ARROWS_LEFT)
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cdraw = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed && !new.cheated && old.is_some_and(|old| !old.completed)
    }

    fn current_key_label(_ui: &Ui, _state: &State, button: i32) -> &'static CStr {
        if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            c"Flip"
        } else {
            c""
        }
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
        let wh = (w * h) as usize;

        if button == ffi::LEFT_BUTTON || button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            let (tx, ty);
            if button == ffi::LEFT_BUTTON {
                let Some(ds) = ds else { return Move::Unused };
                tx = ds.tile_at(x);
                ty = ds.tile_at(y);
                ui.cdraw = false;
            } else {
                tx = ui.cx;
                ty = ui.cy;
                ui.cdraw = true;
            }

            if tx >= 0 && tx < w && ty >= 0 && ty < h {
                // It's just possible that a manually entered game ID will
                // have at least one square do nothing whatsoever. If so,
                // we avoid encoding a move at all.
                let i = (ty * w + tx) as usize;
                if state.matrix[i * wh..(i + 1) * wh].iter().any(|&m| m != 0) {
                    Move::Make(format!("M{tx},{ty}"))
                } else {
                    Move::NoEffect
                }
            } else {
                Move::UiUpdate
            }
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            move_cursor(button, &mut ui.cx, &mut ui.cy, w, h, false, Some(&mut ui.cdraw))
        } else {
            Move::Unused
        }
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        let (w, h) = (from.w, from.h);
        let wh = (w * h) as usize;

        if mv.first() == Some(&b'S') && mv.len() == wh + 1 {
            // The solver's answer: mark the squares it says to click.
            let mut ret = from.clone();
            ret.hints_active = true;
            ret.cheated = true;
            for (g, &m) in ret.grid.iter_mut().zip(&mv[1..]) {
                *g &= !2;
                if m != b'0' {
                    *g |= 2;
                }
            }
            return Some(ret);
        }

        let (x, rest) = scan_int(mv.strip_prefix(b"M")?)?;
        let (y, _) = scan_int(rest.strip_prefix(b",")?)?;
        if !(x >= 0 && x < w && y >= 0 && y < h) {
            return None;
        }

        let mut ret = from.clone();
        if !ret.completed {
            ret.moves += 1;
        }

        let i = (y * w + x) as usize;
        let mut done = true;
        for (g, &m) in ret.grid.iter_mut().zip(&from.matrix[i * wh..(i + 1) * wh]) {
            *g ^= m;
            if *g & 1 != 0 {
                done = false;
            }
        }
        ret.grid[i] ^= 2; // toggle hint
        if done {
            ret.completed = true;
            ret.hints_active = false;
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
        let background = fe.default_colour();
        for i in 0..3 {
            ret[COL_BACKGROUND as usize * 3 + i] = background[i];
            ret[COL_WRONG as usize * 3 + i] = background[i] / 3.0;
            ret[COL_RIGHT as usize * 3 + i] = 1.0;
            ret[COL_GRID as usize * 3 + i] = background[i] / 1.5;
            ret[COL_DIAG as usize * 3 + i] = ret[COL_GRID as usize * 3 + i];
        }
        ret[COL_HINT as usize * 3] = 1.0;
        ret[COL_CURSOR as usize * 3] = 0.8;
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            w: state.w,
            h: state.h,
            started: false,
            tiles: vec![255; (state.w * state.h) as usize],
            tilesize: 0, // not decided yet
        }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        oldstate: Option<&State>,
        state: &State,
        _dir: i32,
        ui: &Ui,
        animtime: f32,
        flashtime: f32,
    ) {
        let (w, h) = (ds.w, ds.h);
        let ts = ds.tilesize;
        let border = ds.border();

        if !ds.started {
            // Draw the grid lines.
            for i in 0..=w {
                dr.line(i * ts + border, border, i * ts + border, h * ts + border, COL_GRID);
            }
            for i in 0..=h {
                dr.line(border, i * ts + border, w * ts + border, i * ts + border, COL_GRID);
            }
            dr.update(0, 0, ts * w + 2 * border, ts * h + 2 * border);
            ds.started = true;
        }

        let flashframe = if flashtime != 0.0 { (flashtime / FLASH_FRAME) as i32 } else { -1 };

        // Scale the animation time so that it goes from 0 to 1.
        let animtime = animtime / ANIM_TIME;

        for i in 0..w * h {
            let iu = i as usize;
            let (x, y) = (i % w, i / w);
            let mut v = state.grid[iu] as i32;

            // The completion flash is a ring spreading from the centre.
            if flashframe >= 0 {
                let fx = (w + 1) / 2 - (x + 1).min(w - x);
                let fy = (h + 1) / 2 - (y + 1).min(h - y);
                let fd = fx.max(fy);
                if fd == flashframe {
                    v |= 1;
                } else if fd == flashframe - 1 {
                    v &= !1;
                }
            }

            if !state.hints_active {
                v &= !2;
            }
            if ui.cdraw && ui.cx == x && ui.cy == y {
                v |= 4;
            }

            // 255 means `animated'.
            let animated = oldstate.is_some_and(|old| (state.grid[iu] ^ old.grid[iu]) & !2 != 0);
            let vv = if animated { 255 } else { v };

            if ds.tiles[iu] == 255 || vv == 255 || ds.tiles[iu] as i32 != vv {
                draw_tile(dr, ds, state, x, y, v, vv == 255, animtime);
                ds.tiles[iu] = vv as u8;
            }
        }

        let prefix = match (state.completed, state.cheated) {
            (true, true) => "Auto-solved. ",
            (true, false) => "COMPLETED! ",
            (false, true) => "Auto-solver used. ",
            (false, false) => "",
        };
        dr.status_bar(&format!("{}Moves: {}", prefix, state.moves));
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        ANIM_TIME
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.completed && new.completed {
            FLASH_FRAME * (((new.w + 1) / 2).max((new.h + 1) / 2) + 1) as f32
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
        ui.cdraw.then(|| (ds.coord(ui.cx), ds.coord(ui.cy), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        state.completed as i32
    }
}

crate::export_game!(flip, Flip);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the lights are all out.
// A ripple runs over the board from the top left corner, marking every
// square in the victory colour, with sparkles.

use crate::celebrate as party;

const SCENE_SWEEP: f32 = 2.2;

fn scene_length(_state: &State) -> f32 {
    SCENE_SWEEP + 0.8
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize;
    let far = (state.w + state.h).max(1) as f32;
    for y in 0..state.h {
        for x in 0..state.w {
            let since = t - SCENE_SWEEP * (x + y) as f32 / far;
            party::mark(dr, ds.coord(x), ds.coord(y), ts, since, (x * 5 + y * 3) % 4 == 0);
        }
    }
    dr.update(0, 0, state.w * ds.tilesize + 2 * ds.border(), state.h * ds.tilesize + 2 * ds.border());
}

pub static SCENE: party::Scene = crate::scene!(c"Flip", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_flip: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_flip) }
    }

    #[test]
    fn matches_c_on_presets() {
        for params in [None, Some("3x3c"), Some("4x4c"), Some("3x3r"), Some("4x4r"), Some("5x5r")] {
            for seed in 0..10 {
                compare(c(), &flip, params, &format!("seed{seed}"), seed, 120, "");
            }
        }
    }

    #[test]
    fn matches_c_on_odd_shapes() {
        // 1x2 with a random matrix is left out: the generator never
        // finishes for it, in the C as well as here.
        for params in ["1x1c", "1x1r", "1x2c", "2x1c", "1x7r", "7x1c", "2x2r", "6x3r", "3x8c", "7"] {
            for seed in 0..8 {
                compare(c(), &flip, Some(params), &format!("odd{seed}"), seed, 100, "");
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (params, steps) in [("12x12c", 40), ("10x10r", 40), ("16x14r", 16), ("20x20c", 10)] {
            for seed in 0..2 {
                compare(c(), &flip, Some(params), &format!("big{seed}"), seed, steps, "");
            }
        }
    }

    #[test]
    fn matches_c_when_playing_the_solution() {
        // Ask for the solution, then click every square it marks. This
        // covers the hint display, completion and the flash.
        for params in ["3x3c", "5x5c", "4x4r", "5x5r", "6x4r", "2x7c"] {
            for seed in 0..5 {
                let seed = format!("solve{seed}");
                let run = |game: &'static GameTable| {
                    let mut s = Session::new(game, Some(params), &seed);
                    s.run(7, 6, "");
                    // Tile size 48 and border 24: click the centre of
                    // every square, which toggles each marked square once
                    // and each unmarked square twice.
                    let p = {
                        let mut p = Flip::default_params();
                        Flip::decode_params(&mut p, params.as_bytes());
                        p
                    };
                    for round in 0..2 {
                        for y in 0..p.h {
                            for x in 0..p.w {
                                if round == 0 || (x + y) % 2 == 0 {
                                    s.key(24 + 48 * x + 20, 24 + 48 * y + 20, ffi::LEFT_BUTTON);
                                }
                            }
                        }
                    }
                    s.transcript()
                };
                assert_same(&format!("{params} {seed}"), &run(c()), &run(&flip));
            }
        }
    }

    #[test]
    fn rejects_bad_params_like_c() {
        for params in ["0x0", "0", "x", "-3x4", "70000x70000", "300x300c", "4x", "abc", "4x4z"] {
            let a = Session::new(c(), Some(params), "s");
            let b = Session::new(&flip, Some(params), "s");
            assert_same(params, &a.transcript(), &b.transcript());
        }
    }

    fn apply(state: &State, solution: &str) -> State {
        let mut s = state.clone();
        for (i, c) in solution.bytes().skip(1).enumerate() {
            if c == b'1' {
                let (x, y) = (i as i32 % state.w, i as i32 / state.w);
                s = Flip::execute_move(&s, format!("M{x},{y}").as_bytes()).unwrap();
            }
        }
        s
    }

    #[test]
    fn generated_games_are_valid_unsolved_and_solvable() {
        let mut rs = RandomState::new(b"generate");
        for (w, h) in [(1, 1), (1, 4), (3, 3), (5, 4), (7, 7)] {
            for matrix_type in [CROSSES, RANDOM] {
                let params = Params { w, h, matrix_type };
                for _ in 0..10 {
                    let desc = Flip::new_desc(&params, &mut rs, false).desc;
                    assert_eq!(Flip::validate_desc(&params, desc.as_bytes()), None, "{desc}");
                    let state = Flip::new_game(&params, desc.as_bytes());
                    assert!(state.grid.iter().any(|&g| g != 0), "{desc}");
                    assert!(!state.completed);

                    // Every click toggles its own square.
                    let wh = (w * h) as usize;
                    assert!((0..wh).all(|i| state.matrix[i * wh + i] == 1));

                    // The solver's answer really does solve it.
                    let solution = Flip::solve(&state, &state, None).unwrap();
                    let solved = apply(&state, &solution);
                    assert!(solved.completed, "{desc} {solution}");
                    assert_eq!(Flip::status(&solved), 1);
                }
            }
        }
    }

    #[test]
    fn random_matrices_have_the_same_weight_as_crosses_and_distinct_rows() {
        let mut rs = RandomState::new(b"matrix");
        for (w, h) in [(2, 2), (3, 5), (6, 6)] {
            let wh = (w * h) as usize;
            for _ in 0..10 {
                let m = random_matrix(w, h, &mut rs);
                assert_eq!(m.iter().filter(|&&b| b != 0).count() as i32, 5 * w * h - 2 * (w + h));
                for i in 0..wh {
                    for j in i + 1..wh {
                        assert_ne!(m[i * wh..(i + 1) * wh], m[j * wh..(j + 1) * wh]);
                    }
                }
            }
        }
    }

    #[test]
    fn solver_reports_an_impossible_position() {
        // A 1x2 board where both clicks toggle only the first square: the
        // second square can never change.
        let params = Params { w: 1, h: 2, matrix_type: CROSSES };
        let desc = b"a,4";
        assert_eq!(Flip::validate_desc(&params, desc), None);
        let state = Flip::new_game(&params, desc);
        assert_eq!(state.matrix.as_slice(), [1, 0, 1, 0]);
        assert_eq!(state.grid, [0, 1]);
        assert_eq!(Flip::solve(&state, &state, None), Err(c"No solution exists for this position"));
    }

    #[test]
    fn solver_prefers_the_shortest_solution() {
        // On a 1x2 board where either click toggles both squares, one
        // click is enough even though the equations leave one click free.
        let params = Params { w: 1, h: 2, matrix_type: CROSSES };
        let state = Flip::new_game(&params, b"f,c");
        let solution = Flip::solve(&state, &state, None).unwrap();
        assert_eq!(solution.bytes().filter(|&c| c == b'1').count(), 1);
        assert!(apply(&state, &solution).completed);
    }

    #[test]
    fn bitmaps_round_trip() {
        for bits in [vec![], vec![1], vec![0, 1, 1, 0, 1], vec![1; 8], vec![0, 0, 0, 1, 0, 0, 1, 0, 1]] {
            let mut hex = String::new();
            encode_bitmap(&bits, &mut hex);
            assert_eq!(hex.len(), bits.len().div_ceil(4));
            assert_eq!(decode_bitmap(bits.len(), hex.as_bytes()), bits);
            assert_eq!(decode_bitmap(bits.len(), hex.to_uppercase().as_bytes()), bits);
        }
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let p = Params { w: 2, h: 2, matrix_type: CROSSES };
        let check = |desc: &str| Flip::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("e8d4,f"), None);
        assert_eq!(check("e8d,f"), Some("Matrix description is wrong length"));
        assert_eq!(check("e8d4f"), Some("Matrix description is wrong length"));
        assert_eq!(check("e8d4;f"), Some("Expected comma after matrix description"));
        assert_eq!(check("e8d4,"), Some("Grid description is wrong length"));
        assert_eq!(check("e8d4,ff"), Some("Grid description is wrong length"));
        assert_eq!(check("e8d4,f!"), Some("Unexpected data after grid description"));
    }

    #[test]
    fn text_format_shows_lit_and_unlit_squares() {
        let params = Params { w: 2, h: 1, matrix_type: CROSSES };
        // Each click toggles both squares; the first is lit.
        let state = Flip::new_game(&params, b"f,8");
        assert_eq!(Flip::text_format(&state), "+---+---+\n|   |   |\n| ##|.. |\n|   |   |\n+---+---+\n");
    }

    #[test]
    fn params_round_trip() {
        for (text, w, h, kind, full) in
            [("5x5c", 5, 5, CROSSES, "5x5c"), ("7r", 7, 7, RANDOM, "7x7r"), ("3x9", 3, 9, CROSSES, "3x9c")]
        {
            let mut p = Flip::default_params();
            Flip::decode_params(&mut p, text.as_bytes());
            assert_eq!(p, Params { w, h, matrix_type: kind });
            assert_eq!(Flip::encode_params(&p, true), full);
            assert_eq!(Flip::encode_params(&p, false), format!("{w}x{h}"));
        }
    }
}
