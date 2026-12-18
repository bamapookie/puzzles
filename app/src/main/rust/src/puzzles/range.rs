//! Range (Kurodoko / Kuromasu): blacken squares so that each number counts
//! the white squares visible from it along its row and column (itself
//! included), no two black squares are adjacent, and the white squares
//! stay connected.
//!
//! Ported from `range.c` (by Jonas Kölker) in Simon Tatham's Portable
//! Puzzle Collection.

use crate::dsf::Dsf;
use crate::ffi;
use crate::game::{ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

/// Cell contents. Anything above zero is a clue. `WHITE` is the player's
/// dot ("this is not black"); `EMPTY` is undecided.
const BLACK: i8 = -2;
const WHITE: i8 = -1;
const EMPTY: i8 = 0;

const DR: [i32; 4] = [1, 0, -1, 0];
const DC: [i32; 4] = [0, 1, 0, -1];
/// Must match `DR` and `DC`.
const CURSORS: [i32; 4] = [ffi::CURSOR_DOWN, ffi::CURSOR_RIGHT, ffi::CURSOR_UP, ffi::CURSOR_LEFT];

const PREFERRED_TILE_SIZE: i32 = 32;
const FLASH_TIME: f32 = 0.7;

const COL_BACKGROUND: i32 = 0;
const COL_GRID: i32 = 1;
const COL_BLACK: i32 = COL_GRID;
const COL_USER: i32 = COL_GRID;
const COL_ERROR: i32 = 2;
const COL_LOWLIGHT: i32 = 3;
const NCOLOURS: usize = 4;

/// The size of the grid. As in the C, each is a signed byte: clues can be
/// as large as `w + h - 1` and are stored in one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub w: i8,
    pub h: i8,
}

const PRESETS: [Params; 4] =
    [Params { w: 9, h: 6 }, Params { w: 12, h: 8 }, Params { w: 13, h: 9 }, Params { w: 16, h: 11 }];

#[derive(Clone, Debug)]
pub struct State {
    w: i32,
    h: i32,
    has_cheated: bool,
    was_solved: bool,
    grid: Vec<i8>,
}

pub struct Ui {
    /// Cursor position.
    r: i32,
    c: i32,
    cursor_show: bool,
    swap_buttons: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct DrawCell {
    value: i32,
    error: bool,
    cursor: bool,
    flash: bool,
}

pub struct DrawState {
    tilesize: i32,
    grid: Vec<DrawCell>,
}

fn out_of_bounds(r: i32, c: i32, w: i32, h: i32) -> bool {
    r < 0 || r >= h || c < 0 || c >= w
}

/// `atoi` on a number that may be too long: the C library sticks at the
/// largest `long` and the conversion to `int` then keeps the low bits.
fn atoi_long(s: &[u8]) -> i32 {
    let mut value: i64 = 0;
    for &c in &s[..digits(s)] {
        value = value.saturating_mul(10).saturating_add((c - b'0') as i64);
    }
    value as i32
}

// ----------------------------------------------------------------------
// Solver

/// Which kinds of cell a run may pass through.
const MASK_BLACK: i32 = 1;
const MASK_WHITE: i32 = 2;
const MASK_EMPTY: i32 = 4;

fn mask(cell: i8) -> i32 {
    1 << (cell as i32 + 2)
}

/// The length of the run of cells from `(r, c)` in direction `(dr, dc)`
/// that are all of kinds in `colourmask`. Clues count as a kind of their
/// own, included by any mask with a bit beyond the three colours.
fn runlength(mut r: i32, mut c: i32, dr: i32, dc: i32, grid: &[i8], w: i32, h: i32, colourmask: i32) -> i32 {
    let mut sz = 0;
    loop {
        if out_of_bounds(r, c, w, h) {
            break;
        }
        let cell = grid[(r * w + c) as usize];
        if cell > 0 {
            if colourmask & !(MASK_BLACK | MASK_WHITE | MASK_EMPTY) == 0 {
                break;
            }
        } else if mask(cell) & colourmask == 0 {
            break;
        }
        sz += 1;
        r += dr;
        c += dc;
    }
    sz
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SolverMove {
    r: i32,
    c: i32,
    white: bool,
}

/// The solver: a working grid and the deductions made so far.
///
/// It repeats three kinds of reasoning until none makes progress:
///
/// * "not too big": a clue that already sees enough white squares gets
///   black squares at the ends of its runs, a square that would join
///   too many squares to a clue is black, and squares a clue cannot do
///   without are white;
/// * adjacency: the neighbours of a black square are white;
/// * connectedness: an undecided square whose blackening would cut the
///   white area in two is white.
///
/// The C has a fourth kind for its hardest level, used by Solve and by
/// hints: for each undecided square it tries both colours in a copy of
/// the grid and solves that copy completely, recursively. But its own
/// reasonings never report a contradiction, so the one branch that would
/// have recorded a deduction is never taken: the search can only ever
/// return without having changed anything. It is left out here, which
/// changes no result and saves the time (without limit, on a puzzle the
/// other three cannot finish) that the C spends in it.
///
/// The C also applies every reasoning to the whole board on every round.
/// Here each is skipped where it provably has nothing new to say, which
/// leaves the deductions and their order exactly as they were:
///
/// * a clue is looked at again only if a square it can see along its row
///   or column (up to the nearest black square each way) has changed
///   since it was last looked at, since nothing else enters into its
///   reasoning;
/// * only black squares found since the last round have their neighbours
///   whitened, in the same order as a sweep of the board would reach
///   them, since the neighbours of older ones are already decided;
/// * the connectedness search is run again only when a square has turned
///   black, since the squares it whitens depend on the black ones alone,
///   and then only if one of the new black squares is at the edge or
///   diagonally next to another black square (see the search for why).
struct Solver {
    w: i32,
    h: i32,
    grid: Vec<i8>,
    clues: Vec<(i32, i32)>,
    moves: Vec<SolverMove>,
    /// For each clue's square, whether anything it can see has changed
    /// since it was last looked at.
    dirty: Vec<bool>,
    /// Black squares whose neighbours have not been whitened yet.
    new_blacks: Vec<usize>,
    /// Whether the connectedness search has been run at all, and the
    /// squares that have turned black since it last was.
    searched: bool,
    unsearched_blacks: Vec<usize>,
    /// Working space for the connectedness search, kept between runs.
    dfs_parent: Vec<u32>,
    dfs_depth: Vec<i32>,
    dfs_stack: Vec<Frame>,
}

/// A square the connectedness search is in the middle of.
struct Frame {
    cell: u32,
    col: u32,
    /// The next neighbour to look at.
    next: u8,
    lowpoint: i32,
    nchildren: u32,
}

/// How far the solver may go.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Difficulty {
    #[cfg_attr(not(test), allow(dead_code))]
    NotTooBig,
    #[cfg_attr(not(test), allow(dead_code))]
    Adjacency,
    Connectedness,
}

impl Solver {
    fn new(w: i32, h: i32, grid: &[i8]) -> Solver {
        let clues: Vec<(i32, i32)> =
            (0..w * h).filter(|&i| grid[i as usize] > 0).map(|i| (i / w, i % w)).collect();
        Solver {
            w,
            h,
            grid: grid.to_vec(),
            dirty: grid.iter().map(|&cell| cell > 0).collect(),
            clues,
            moves: Vec::new(),
            new_blacks: (0..grid.len()).filter(|&i| grid[i] == BLACK).collect(),
            searched: false,
            unsearched_blacks: Vec::new(),
            dfs_parent: Vec::new(),
            dfs_depth: Vec::new(),
            dfs_stack: Vec::new(),
        }
    }

    fn solve(mut self, difficulty: Difficulty) -> Vec<SolverMove> {
        loop {
            let before = self.moves.len();
            self.reasoning_not_too_big();
            if difficulty >= Difficulty::Adjacency {
                self.reasoning_adjacency();
            }
            if difficulty >= Difficulty::Connectedness {
                self.reasoning_connectedness();
            }
            if self.moves.len() == before {
                return self.moves;
            }
        }
    }

    /// Colours a square, if it is on the board and undecided.
    fn makemove(&mut self, r: i32, c: i32, white: bool) {
        if out_of_bounds(r, c, self.w, self.h) {
            return;
        }
        let cell = (r * self.w + c) as usize;
        if self.grid[cell] != EMPTY {
            return;
        }
        self.moves.push(SolverMove { r, c, white });
        self.grid[cell] = if white { WHITE } else { BLACK };
        // Every clue with a clear view of this square needs another look.
        for j in 0..4 {
            let (mut rr, mut cc) = (r + DR[j], c + DC[j]);
            while !out_of_bounds(rr, cc, self.w, self.h) {
                let seen = (rr * self.w + cc) as usize;
                if self.grid[seen] == BLACK {
                    break;
                }
                if self.grid[seen] > 0 {
                    self.dirty[seen] = true;
                }
                rr += DR[j];
                cc += DC[j];
            }
        }
        if !white {
            self.new_blacks.push(cell);
            self.unsearched_blacks.push(cell);
        }
    }

    fn reasoning_adjacency(&mut self) {
        // In the order a sweep of the board meets them.
        let mut blacks = core::mem::take(&mut self.new_blacks);
        blacks.sort_unstable();
        for &cell in &blacks {
            let (r, c) = (cell as i32 / self.w, cell as i32 % self.w);
            for i in 0..4 {
                self.makemove(r + DR[i], c + DC[i], true);
            }
        }
        // Whitening adds no black squares, so the list can be reused.
        blacks.clear();
        self.new_blacks = blacks;
    }

    fn reasoning_connectedness(&mut self) {
        // A square that has turned black with all eight squares around
        // it on the board and not black cannot have made anything new an
        // articulation point: any path that used to pass through it can
        // go round it either way instead, and no single square blocks
        // both ways. So if every black square since the last search is
        // like that, the search would find only squares it has already
        // whitened.
        let unsearched = core::mem::take(&mut self.unsearched_blacks);
        let clear = |&cell: &usize| {
            let (r, c) = (cell as i32 / self.w, cell as i32 % self.w);
            r > 0 && r < self.h - 1 && c > 0 && c < self.w - 1 && {
                let (w, at) = (self.w as usize, |i: usize| self.grid[i] != BLACK);
                at(cell - w - 1)
                    && at(cell - w)
                    && at(cell - w + 1)
                    && at(cell - 1)
                    && at(cell + 1)
                    && at(cell + w - 1)
                    && at(cell + w)
                    && at(cell + w + 1)
            }
        };
        let skip = self.searched && unsearched.iter().all(clear);
        self.unsearched_blacks = unsearched;
        self.unsearched_blacks.clear();
        if skip {
            return;
        }
        self.searched = true;
        let n = (self.w * self.h) as usize;
        // Start anywhere that is not black. (Upstream reads and writes
        // one past the end of its arrays if every square is black, which
        // a player can arrange before asking for a hint.)
        let Some(root) = self.grid.iter().position(|&cell| cell != BLACK) else {
            return;
        };
        // A depth-first search for the articulation points of the
        // non-black area: any that are undecided must be white. It is the
        // C's recursive search with the recursion written out, visiting
        // neighbours and making its deductions in the same order.
        const NOT_VISITED: u32 = u32::MAX;
        let w = self.w;
        let mut parent = core::mem::take(&mut self.dfs_parent);
        let mut depth = core::mem::take(&mut self.dfs_depth);
        let mut stack = core::mem::take(&mut self.dfs_stack);
        parent.clear();
        parent.resize(n, NOT_VISITED);
        depth.clear();
        depth.resize(n, 0);
        stack.clear();

        parent[root] = root as u32; // the root is its own parent
        let wu = w as usize;
        let mut cur =
            Frame { cell: root as u32, col: (root % wu) as u32, next: 0, lowpoint: 0, nchildren: 0 };
        loop {
            let i = cur.cell as usize;
            let mydepth = depth[i];
            let mut descended = false;
            while cur.next < 4 {
                let j = cur.next;
                cur.next += 1;
                // Down, right, up, left: the order of DR and DC.
                let (on_board, cell, col) = match j {
                    0 => (i + wu < n, i + wu, cur.col),
                    1 => (cur.col + 1 < w as u32, i + 1, cur.col + 1),
                    2 => (i >= wu, i.wrapping_sub(wu), cur.col),
                    _ => (cur.col > 0, i.wrapping_sub(1), cur.col.wrapping_sub(1)),
                };
                if !on_board || self.grid[cell] == BLACK {
                    continue;
                }
                if parent[cell] == NOT_VISITED {
                    parent[cell] = i as u32;
                    depth[cell] = mydepth + 1;
                    stack.push(cur);
                    cur = Frame { cell: cell as u32, col, next: 0, lowpoint: mydepth + 1, nchildren: 0 };
                    descended = true;
                    break;
                } else if cell as u32 != parent[i] {
                    cur.lowpoint = cur.lowpoint.min(depth[cell]);
                }
            }
            if descended {
                continue;
            }

            // All four neighbours done: report back to the parent.
            if mydepth == 0 && cur.nchildren >= 2 {
                self.makemove(i as i32 / w, i as i32 % w, true);
            }
            let Some(mut above) = stack.pop() else {
                break;
            };
            let p = above.cell as i32;
            let pdepth = depth[p as usize];
            if cur.lowpoint >= pdepth && pdepth > 0 {
                self.makemove(p / w, p % w, true);
            }
            above.lowpoint = above.lowpoint.min(cur.lowpoint);
            above.nchildren += 1;
            cur = above;
        }

        self.dfs_parent = parent;
        self.dfs_depth = depth;
        self.dfs_stack = stack;
    }

    fn reasoning_not_too_big(&mut self) {
        let (w, h) = (self.w, self.h);
        const RUN_WHITE: usize = 0;
        const RUN_EMPTY: usize = 1;
        const RUN_BEYOND: usize = 2;
        const RUN_SPACE: usize = 3;

        for i in 0..self.clues.len() {
            let (row, col) = self.clues[i];
            if !core::mem::take(&mut self.dirty[(row * w + col) as usize]) {
                continue;
            }
            let clue = self.grid[(row * w + col) as usize] as i32;
            let mut runlengths = [[0i32; 4]; 4];

            // In each direction: the white squares already joined to the
            // clue, the undecided ones after them, the white ones after
            // those, and everything up to the next black square.
            let base = (row * w + col) as isize;
            for j in 0..4 {
                let step = [w, 1, -w, -1][j] as isize;
                let limit = [h - 1 - row, w - 1 - col, row, col][j];
                let grid = &self.grid;
                let mut at = base + step;
                let mut t = 0;
                let joined = |cell: i8| cell > 0 || cell == WHITE;
                while t < limit && joined(grid[at as usize]) {
                    t += 1;
                    at += step;
                }
                let white = t;
                while t < limit && grid[at as usize] == EMPTY {
                    t += 1;
                    at += step;
                }
                let empty = t - white;
                while t < limit && joined(grid[at as usize]) {
                    t += 1;
                    at += step;
                }
                let beyond = t - white - empty;
                while t < limit && grid[at as usize] != BLACK {
                    t += 1;
                    at += step;
                }
                runlengths[RUN_WHITE][j] = white;
                runlengths[RUN_EMPTY][j] = empty;
                runlengths[RUN_BEYOND][j] = beyond;
                runlengths[RUN_SPACE][j] = t;
            }

            let whites = 1 + runlengths[RUN_WHITE].iter().sum::<i32>();

            for j in 0..4 {
                let delta = 1 + runlengths[RUN_WHITE][j];
                let (r, c) = (row + delta * DR[j], col + delta * DC[j]);

                if whites == clue {
                    self.makemove(r, c, false);
                    continue;
                }

                let joined = whites + runlengths[RUN_EMPTY][j] + runlengths[RUN_BEYOND][j];
                if runlengths[RUN_EMPTY][j] == 1 && joined > clue {
                    self.makemove(r, c, false);
                    continue;
                }

                if joined > clue {
                    runlengths[RUN_SPACE][j] = runlengths[RUN_WHITE][j] + runlengths[RUN_EMPTY][j] - 1;
                    if runlengths[RUN_EMPTY][j] == 1 {
                        self.makemove(r, c, false);
                    }
                }
            }

            let space = 1 + runlengths[RUN_SPACE].iter().sum::<i32>();
            for j in 0..4 {
                let (mut r, mut c) = (row + DR[j], col + DC[j]);
                let mut k = space - runlengths[RUN_SPACE][j];
                while k < clue {
                    self.makemove(r, c, true);
                    k += 1;
                    r += DR[j];
                    c += DC[j];
                }
            }
        }
    }
}

fn solve_internal(state: &State, difficulty: Difficulty) -> Vec<SolverMove> {
    Solver::new(state.w, state.h, &state.grid).solve(difficulty)
}

// ----------------------------------------------------------------------
// Generator

/// How many squares of the white area containing `cell` there are.
fn count_white(grid: &mut [i8], w: i32, h: i32, cell: usize, stack: &mut Vec<usize>) -> i32 {
    let mut count = 0;
    stack.clear();
    if grid[cell] == WHITE {
        grid[cell] = EMPTY;
        stack.push(cell);
    }
    while let Some(at) = stack.pop() {
        count += 1;
        let (r, c) = (at as i32 / w, at as i32 % w);
        for j in 0..4 {
            let (rr, cc) = (r + DR[j], c + DC[j]);
            if out_of_bounds(rr, cc, w, h) {
                continue;
            }
            let next = (rr * w + cc) as usize;
            if grid[next] == WHITE {
                grid[next] = EMPTY;
                stack.push(next);
            }
        }
    }
    for cell in grid.iter_mut() {
        if *cell == EMPTY {
            *cell = WHITE;
        }
    }
    count
}

/// Blackens squares in the given order, a third of the board at most,
/// skipping any that would touch another black square or cut the white
/// area in two.
fn choose_black_squares(grid: &mut [i8], w: i32, h: i32, order: &[i32]) {
    let n = (w * h) as usize;
    grid.fill(WHITE);
    let any_white_cell = order[n - 1] as usize;
    let mut n_black_cells = 0;
    let mut stack = Vec::new();

    // I like the puzzles that result from n / 3, but maybe this could be
    // made a parameter?
    for &i in &order[..n / 3] {
        let (r, c) = (i / w, i % w);
        let has_black_neighbour = (0..4).any(|j| {
            let (rr, cc) = (r + DR[j], c + DC[j]);
            !out_of_bounds(rr, cc, w, h) && grid[(rr * w + cc) as usize] == BLACK
        });
        if has_black_neighbour {
            continue; // I have a black neighbour: I'm white
        }
        grid[i as usize] = BLACK;
        n_black_cells += 1;
        let whites = count_white(grid, w, h, any_white_cell, &mut stack);
        if whites + n_black_cells < n as i32 {
            grid[i as usize] = WHITE;
            n_black_cells -= 1;
        }
    }
}

/// Gives every white square its clue: the lengths of its row and column
/// runs.
fn compute_clues(grid: &mut [i8], w: i32, h: i32) {
    for r in 0..h {
        let mut run_size = 0;
        for c in 0..=w {
            if c == w || grid[(r * w + c) as usize] == BLACK {
                for cc in c - run_size..c {
                    grid[(r * w + cc) as usize] += run_size as i8;
                }
                run_size = 0;
            } else {
                run_size += 1;
            }
        }
    }
    for c in 0..w {
        let mut run_size = 0;
        for r in 0..=h {
            if r == h || grid[(r * w + c) as usize] == BLACK {
                for rr in r - run_size..r {
                    grid[(rr * w + c) as usize] += run_size as i8;
                }
                run_size = 0;
            } else {
                run_size += 1;
            }
        }
    }
}

/// Removes the black squares and then as many clues as it can, in
/// rotationally symmetric pairs in the given order, while the solver can
/// still finish the puzzle. Returns the number of squares emptied, or
/// `None` if the solver could not even restore the black squares.
fn strip_clues(grid: &mut [i8], w: i32, h: i32, order: &mut [i32]) -> Option<i32> {
    let n = (w * h) as usize;
    let rotate = |x: i32| (n as i32 - 1 - x) as usize;
    let solved_squares = |grid: &[i8]| Solver::new(w, h, grid).solve(Difficulty::Connectedness).len() as i32;

    // Partition the order into three groups: squares whose opposite
    // number is black, squares that can be considered for removal, and
    // black squares.
    let (mut k, mut left, mut right) = (0, 0, n);
    loop {
        while k < right && grid[order[k] as usize] == BLACK {
            right -= 1;
            order.swap(right, k);
        }
        if k >= right {
            break;
        }
        if grid[rotate(order[k])] == BLACK {
            order.swap(k, left);
            left += 1;
        }
        k += 1;
    }

    for &i in order[..left].iter().chain(&order[right..]) {
        grid[i as usize] = EMPTY;
    }

    let mut clues_removed = (left + (n - right)) as i32;
    if solved_squares(grid) < clues_removed {
        return None;
    }

    for k in left..right {
        let i = order[k] as usize;
        let j = rotate(order[k]);
        let (clue, clue_rot) = (grid[i], grid[j]);
        if clue == EMPTY && clue_rot == EMPTY {
            // This pair has already gone, when its other half came up.
            // The C tries again all the same: its count of removed clues
            // then cannot match, so it puts back the two empty squares
            // it found, and nothing changes.
            continue;
        }
        grid[i] = EMPTY;
        grid[j] = EMPTY;
        // If i is the centre square, removing i and j removes only one.
        let pair = 2 - (i == j) as i32;
        clues_removed += pair;
        if solved_squares(grid) == clues_removed {
            continue;
        }
        // If the solver is sound, refilling all removed clues means we
        // have filled all squares, i.e. solved the puzzle.
        grid[i] = clue;
        grid[j] = clue_rot;
        clues_removed -= pair;
    }

    Some(clues_removed)
}

/// Clues as numbers, runs of empty squares as letters, and `_` between
/// two adjacent numbers.
fn encode_desc(grid: &[i8]) -> String {
    let mut desc = String::new();
    let mut run = 0;
    for i in 0..=grid.len() {
        let n = if i < grid.len() { grid[i] as i32 } else { -1 };
        if n == 0 {
            run += 1;
            continue;
        }
        if run > 0 {
            while run > 0 {
                let len = run.min(26);
                desc.push((b'a' - 1 + len as u8) as char);
                run -= len;
            }
        } else if !desc.is_empty() && n > 0 {
            desc.push('_');
        }
        if n > 0 {
            let _ = write!(desc, "{n}");
        }
        run = 0;
    }
    desc
}

// ----------------------------------------------------------------------
// Rules

impl State {
    fn at(&self, r: i32, c: i32) -> i8 {
        self.grid[(r * self.w + c) as usize]
    }

    /// Looks for broken rules. With no `report`, says whether the grid
    /// is anything short of solved (undecided squares counting as
    /// white). With one, marks the squares to show as errors instead:
    /// black squares next to another, clues that cannot see enough or
    /// already see too much, and white areas cut off from the largest.
    fn find_errors(&self, mut report: Option<&mut [bool]>) -> bool {
        let (w, h) = (self.w, self.h);
        let n = (w * h) as usize;
        let mut nblack = 0;
        let mut any_white_cell = None;
        let run = |r: i32, c: i32, colourmask: i32| {
            1 + (0..4)
                .map(|j| runlength(r + DR[j], c + DC[j], DR[j], DC[j], &self.grid, w, h, colourmask))
                .sum::<i32>()
        };

        for r in 0..h {
            for c in 0..w {
                let i = (r * w + c) as usize;
                let cell = self.grid[i];
                if cell == BLACK {
                    nblack += 1;
                    let touching = (0..4).any(|j| {
                        let (rr, cc) = (r + DR[j], c + DC[j]);
                        !out_of_bounds(rr, cc, w, h) && self.at(rr, cc) == BLACK
                    });
                    if touching {
                        match report.as_deref_mut() {
                            None => return true,
                            Some(report) => report[i] = true,
                        }
                    }
                    continue;
                }
                if cell > 0 {
                    let runs = run(r, c, !MASK_BLACK);
                    match report.as_deref_mut() {
                        None => {
                            if runs != cell as i32 {
                                return true;
                            }
                        }
                        Some(report) => {
                            if runs < cell as i32 || run(r, c, !(MASK_BLACK | MASK_EMPTY)) > cell as i32 {
                                report[i] = true;
                            }
                        }
                    }
                }
                any_white_cell = Some(i);
            }
        }

        // Check that all the white cells form a single connected
        // component.
        let mut dsf = Dsf::new(n);
        for r in 0..h - 1 {
            for c in 0..w {
                if self.at(r, c) != BLACK && self.at(r + 1, c) != BLACK {
                    dsf.merge((r * w + c) as usize, ((r + 1) * w + c) as usize);
                }
            }
        }
        for r in 0..h {
            for c in 0..w - 1 {
                if self.at(r, c) != BLACK && self.at(r, c + 1) != BLACK {
                    dsf.merge((r * w + c) as usize, (r * w + c + 1) as usize);
                }
            }
        }
        if let Some(white) = any_white_cell {
            if nblack + dsf.size(white) < n {
                let Some(report) = report else {
                    return true;
                };
                let mut canonical = None;
                let mut biggest = 0;
                for i in 0..n {
                    if self.grid[i] != BLACK {
                        let size = dsf.size(i);
                        if size > biggest {
                            biggest = size;
                            canonical = Some(dsf.canonify(i));
                        }
                    }
                }
                for i in 0..n {
                    if self.grid[i] != BLACK && Some(dsf.canonify(i)) != canonical {
                        report[i] = true;
                    }
                }
            }
        }
        false
    }
}

fn cell_move(what: char, r: i32, c: i32) -> Move {
    Move::Make(format!("{what},{r},{c}"))
}

pub struct Range;

impl Game for Range {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Range";
    const WINHELP_TOPIC: &'static CStr = c"games.range";
    const HTMLHELP_TOPIC: &'static CStr = c"range";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = false;
    const FLAGS: i32 = 0;
    const HAS_PREFS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        PRESETS[0]
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = *PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{} x {}", p.w, p.h), p))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string) as i8;
        params.h = params.w;
        let rest = &string[digits(string)..];
        if let Some(rest) = rest.strip_prefix(b"x") {
            params.h = atoi(rest) as i8;
        }
    }

    fn encode_params(params: &Params, _full: bool) -> String {
        format!("{}x{}", params.w, params.h)
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)) as i8, h: atoi(cfg.string(1)) as i8 }
    }

    fn validate_params(params: &Params, full: bool) -> Option<&'static CStr> {
        let (w, h) = (params.w as i32, params.h as i32);
        if w < 1 {
            return Some(c"Error: width is less than 1");
        }
        if h < 1 {
            return Some(c"Error: height is less than 1");
        }
        // Clues must fit in a signed byte.
        if w > i8::MAX as i32 - (h - 1) {
            return Some(c"Error: w + h is too big");
        }
        if w * h < 1 {
            return Some(c"Error: size is less than 1");
        }
        if full && (w < 3 || h < 3) {
            return Some(c"Width and height must both be at least 3");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h) = (params.w as i32, params.h as i32);
        let n = (w * h) as usize;
        let mut grid = vec![EMPTY; n];
        let mut order: Vec<i32> = (0..n as i32).collect();

        loop {
            rs.shuffle(&mut order);
            choose_black_squares(&mut grid, w, h, &order);
            compute_clues(&mut grid, w, h);
            rs.shuffle(&mut order);
            if strip_clues(&mut grid, w, h, &mut order).is_some() {
                break;
            }
        }

        NewDesc { desc: encode_desc(&grid), aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let n = params.w as i32 * params.h as i32;
        let mut squares = 0;
        let max_clue = params.w as i32 + params.h as i32 - 1;
        let mut i = 0;
        while i < desc.len() && desc[i] != b',' {
            let c = desc[i];
            i += 1;
            if c.is_ascii_lowercase() {
                squares += (c - b'a') as i32 + 1;
            } else if c == b'_' {
                // do nothing
            } else if c > b'0' && c <= b'9' {
                let val = atoi_long(&desc[i - 1..]);
                if val < 1 || val > max_clue {
                    return Some(c"Number out of range in game description");
                }
                squares += 1;
                i += digits(&desc[i..]);
            } else {
                return Some(c"Invalid character in game description");
            }
        }
        if squares < n {
            return Some(c"Not enough data to fill grid");
        }
        if squares > n {
            return Some(c"Too much data to fit in grid");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let (w, h) = (params.w as i32, params.h as i32);
        let n = (w * h) as usize;
        let mut grid = Vec::with_capacity(n);
        let mut i = 0;
        while grid.len() < n && i < desc.len() {
            let c = desc[i];
            i += 1;
            if c.is_ascii_lowercase() {
                let squares = (c - b'a') as usize + 1;
                assert!(grid.len() + squares <= n);
                grid.resize(grid.len() + squares, EMPTY);
            } else if c > b'0' && c <= b'9' {
                let val = atoi_long(&desc[i - 1..]);
                assert!(val >= 1 && val <= w + h - 1);
                grid.push(val as i8);
                i += digits(&desc[i..]);
            }
        }
        assert!(grid.len() == n);
        State { w, h, has_cheated: false, was_solved: false, grid }
    }

    fn solve(orig: &State, _curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let mut ret = String::from("S");
        for mv in solve_internal(orig, Difficulty::Connectedness) {
            let _ = write!(ret, "{},{},{}", if mv.white { 'W' } else { 'B' }, mv.r, mv.c);
        }
        Ok(ret)
    }

    fn text_format(state: &State) -> String {
        let (w, h) = (state.w, state.h);
        let mut cellsize = 0;
        for &cell in &state.grid {
            let mut k = cell as i32;
            let mut d = 0;
            while k != 0 {
                k /= 10;
                d += 1;
            }
            cellsize = cellsize.max(d);
        }
        cellsize += 1;

        let mut gridline = String::new();
        for _ in 0..w {
            gridline.push('+');
            for _ in 1..cellsize {
                gridline.push('-');
            }
        }
        gridline.push_str("+\n");

        let mut ret = String::with_capacity(gridline.len() * (2 * h as usize + 1));
        for r in 0..h {
            ret.push_str(&gridline);
            for c in 0..w {
                let ch = match state.at(r, c) {
                    BLACK => '#',
                    WHITE => '.',
                    EMPTY => ' ',
                    clue => {
                        let _ = write!(ret, "|{:>1$}", clue, cellsize - 1);
                        continue;
                    }
                };
                ret.push('|');
                for _ in 1..cellsize {
                    ret.push(ch);
                }
            }
            ret.push_str("|\n");
        }
        ret.push_str(&gridline);
        ret
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui { r: 0, c: 0, cursor_show: false, swap_buttons: false }
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![ConfigItem::Choices {
            name: c"Mouse button order",
            kw: Some(c"left-mouse-button"),
            names: c":Left to fill, right to dot:Left to dot, right to fill",
            kws: Some(c":fill:dot"),
            selected: ui.swap_buttons as i32,
        }]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.swap_buttons = cfg.choice(0) != 0;
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cursor_show = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.was_solved && !new.has_cheated && old.is_some_and(|old| !old.was_solved)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if button != ffi::CURSOR_SELECT && button != ffi::CURSOR_SELECT2 {
            return c"";
        }
        let cell = state.at(ui.r, ui.c);
        if !ui.cursor_show || cell > 0 {
            return c"";
        }
        let select = button == ffi::CURSOR_SELECT;
        match cell {
            EMPTY if select => c"Fill",
            EMPTY => c"Dot",
            WHITE if select => c"Empty",
            WHITE => c"Fill",
            BLACK if select => c"Dot",
            BLACK => c"Empty",
            _ => c"",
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
        #[derive(PartialEq)]
        enum Action {
            None,
            Forwards,
            Backwards,
            Hint,
        }
        let (w, h) = (state.w, state.h);
        let (mut r, mut c) = (ui.r, ui.c);
        let shift = button & ffi::MOD_SHFT != 0;
        let mut button = button & !ffi::MOD_SHFT;
        let is_select = button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2;

        if is_select && !ui.cursor_show {
            return Move::Unused;
        }

        if matches!(button, ffi::LEFT_BUTTON | ffi::MIDDLE_BUTTON | ffi::RIGHT_BUTTON) {
            let Some(ds) = ds else { return Move::Unused };
            let ts = ds.tilesize;
            let border = ts / 2;
            // Touches up to a tile outside the grid's top and left are
            // worked out as if inside, so that the division rounds the
            // right way; then they are rejected.
            r = (y + ts - border) / ts - 1;
            c = (x + ts - border) / ts - 1;
            if out_of_bounds(r, c, w, h) {
                return Move::Unused;
            }
            ui.r = r;
            ui.c = c;
            ui.cursor_show = false;
        }

        if ui.swap_buttons {
            if button == ffi::LEFT_BUTTON {
                button = ffi::RIGHT_BUTTON;
            } else if button == ffi::RIGHT_BUTTON {
                button = ffi::LEFT_BUTTON;
            }
        }

        let mut action = Action::None;
        match button {
            ffi::CURSOR_SELECT | ffi::LEFT_BUTTON => action = Action::Backwards,
            ffi::CURSOR_SELECT2 | ffi::RIGHT_BUTTON => action = Action::Forwards,
            ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT => {
                if !ui.cursor_show {
                    ui.cursor_show = true;
                    return Move::UiUpdate;
                }
                let i = CURSORS.iter().position(|&b| b == button).expect("an arrow key");
                let blocked = out_of_bounds(ui.r + DR[i], ui.c + DC[i], w, h);
                if shift {
                    // Moving with Shift held dots the undecided squares
                    // at both ends of the step.
                    let (pre_r, pre_c) = (r, c);
                    let do_pre = state.at(r, c) == EMPTY;
                    if blocked {
                        return if do_pre { cell_move('W', pre_r, pre_c) } else { Move::Unused };
                    }
                    ui.r += DR[i];
                    ui.c += DC[i];
                    let do_post = state.at(ui.r, ui.c) == EMPTY;
                    return match (do_pre, do_post) {
                        (true, true) => Move::Make(format!("W,{pre_r},{pre_c}W,{},{}", ui.r, ui.c)),
                        (true, false) => cell_move('W', pre_r, pre_c),
                        (false, true) => cell_move('W', ui.r, ui.c),
                        (false, false) => Move::UiUpdate,
                    };
                }
                if !blocked {
                    ui.r += DR[i];
                    ui.c += DC[i];
                }
                return Move::UiUpdate;
            }
            _ if button == b'h' as i32 || button == b'H' as i32 => action = Action::Hint,
            _ => {}
        }

        if action == Action::Hint {
            return match solve_internal(state, Difficulty::Connectedness).first() {
                Some(mv) => cell_move(if mv.white { 'W' } else { 'B' }, mv.r, mv.c),
                None => Move::Unused,
            };
        }

        let cell = state.at(r, c);
        if cell > 0 {
            return Move::Unused;
        }
        match (action, cell) {
            (Action::Forwards, EMPTY) => cell_move('W', r, c),
            (Action::Forwards, WHITE) => cell_move('B', r, c),
            (Action::Forwards, BLACK) => cell_move('E', r, c),
            (Action::Backwards, BLACK) => cell_move('W', r, c),
            (Action::Backwards, WHITE) => cell_move('E', r, c),
            (Action::Backwards, EMPTY) => cell_move('B', r, c),
            _ => Move::Unused,
        }
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let mut ret = state.clone();
        let mut mv = mv;
        if let Some(rest) = mv.strip_prefix(b"S") {
            mv = rest;
            ret.has_cheated = true;
            ret.was_solved = true;
        }
        while let Some((&what_to_do, rest)) = mv.split_first() {
            let (r, rest) = scan_int(rest.strip_prefix(b",")?)?;
            let (c, rest) = scan_int(rest.strip_prefix(b",")?)?;
            let value = match what_to_do {
                b'W' => WHITE,
                b'E' => EMPTY,
                b'B' => BLACK,
                _ => return None,
            };
            if out_of_bounds(r, c, ret.w, ret.h) {
                return None;
            }
            ret.grid[(r * ret.w + c) as usize] = value;
            mv = rest;
        }
        if !ret.was_solved {
            ret.was_solved = !ret.find_errors(None);
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        ((1 + params.w as i32) * tilesize, (1 + params.h as i32) * tilesize)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        fe.mkhighlight_raw(&mut ret, COL_BACKGROUND, -1, COL_LOWLIGHT);
        ret[COL_GRID as usize * 3..COL_GRID as usize * 3 + 3].copy_from_slice(&[0.0, 0.0, 0.0]);
        ret[COL_ERROR as usize * 3..COL_ERROR as usize * 3 + 3].copy_from_slice(&[1.0, 0.0, 0.0]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        // A value no cell can have, so that everything is drawn the
        // first time. (The C stores it in a signed byte like any cell.)
        let never = (state.w + state.h) as i8 as i32;
        let blank = DrawCell { value: never, error: false, cursor: false, flash: false };
        DrawState { tilesize: 0, grid: vec![blank; (state.w * state.h) as usize] }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        oldstate: Option<&State>,
        state: &State,
        _dir: i32,
        ui: &Ui,
        _animtime: f32,
        flashtime: f32,
    ) {
        let (w, h) = (state.w, state.h);
        let flash = (flashtime * 5.0 / FLASH_TIME) as i32 % 2 != 0;
        let mut errors = vec![false; (w * h) as usize];
        state.find_errors(Some(&mut errors));

        debug_assert!(oldstate.is_none()); // only happens if animating moves

        for r in 0..h {
            for c in 0..w {
                let i = (r * w + c) as usize;
                let cell = DrawCell {
                    value: state.grid[i] as i32,
                    error: errors[i],
                    cursor: r == ui.r && c == ui.c && ui.cursor_show,
                    flash,
                };
                if cell != ds.grid[i] {
                    draw_cell(dr, ds.tilesize, r, c, cell);
                    ds.grid[i] = cell;
                }
            }
        }
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(from: &State, to: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !from.was_solved && to.was_solved && !to.has_cheated {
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
        let ts = ds.tilesize;
        ui.cursor_show.then(|| (ts / 2 + ts * ui.c, ts / 2 + ts * ui.r, ts, ts))
    }

    fn status(state: &State) -> i32 {
        state.was_solved as i32
    }
}

fn draw_cell(dr: &mut Drawing, ts: i32, r: i32, c: i32, cell: DrawCell) {
    let border = ts / 2;
    let (y, x) = (border + ts * r, border + ts * c);
    let (tx, ty) = (x + ts / 2, y + ts / 2);
    let dotsz = (ts + 9) / 10;

    let colour = if cell.value == BLACK as i32 {
        if cell.error {
            COL_ERROR
        } else {
            COL_BLACK
        }
    } else if cell.flash || cell.cursor {
        COL_LOWLIGHT
    } else {
        COL_BACKGROUND
    };

    dr.rect_outline(x, y, ts + 1, ts + 1, COL_GRID);
    dr.rect(x + 1, y + 1, ts - 1, ts - 1, colour);
    if cell.error {
        dr.rect_outline(x + 1, y + 1, ts - 1, ts - 1, COL_ERROR);
    }

    if cell.value == WHITE as i32 {
        dr.rect(tx - dotsz / 2, ty - dotsz / 2, dotsz, dotsz, if cell.error { COL_ERROR } else { COL_USER });
    } else if cell.value > 0 {
        dr.text(
            tx,
            ty,
            ffi::FONT_VARIABLE,
            ts * 3 / 5,
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
            if cell.error { COL_ERROR } else { COL_GRID },
            &format!("{}", cell.value),
        );
    }

    dr.update(x, y, ts + 1, ts + 1);
}

crate::export_game!(range, Range);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): every number counts
// itself. Each starts at 0, a little after the one before, and goes up
// by one as each square it can see is coloured: one arm at a time (up,
// right, down, left), each from its far end inwards, and its own square
// last, so that the count ends on the number it began as. A square seen
// by several numbers counts for each of them.

use crate::celebrate as party;

/// The longest the starts are spread over, and the longest one number
/// takes to count.
const SCENE_STARTS: f32 = 5.0;
const SCENE_COUNT: f32 = 1.6;

/// The numbered squares, in reading order.
fn scene_clues(state: &State) -> Vec<(i32, i32)> {
    let w = state.w;
    (0..state.w * state.h).filter(|&i| state.grid[i as usize] > 0).map(|i| (i % w, i / w)).collect()
}

/// The squares a number counts, in the order it counts them.
fn scene_seen(state: &State, x: i32, y: i32) -> Vec<(i32, i32)> {
    let (w, h) = (state.w, state.h);
    let mut seen = Vec::new();
    for (dx, dy) in [(0, -1), (1, 0), (0, 1), (-1, 0)] {
        let from = seen.len();
        let (mut sx, mut sy) = (x + dx, y + dy);
        while sx >= 0 && sx < w && sy >= 0 && sy < h && state.grid[(sy * w + sx) as usize] != BLACK {
            seen.push((sx, sy));
            sx += dx;
            sy += dy;
        }
        seen[from..].reverse();
    }
    seen.push((x, y));
    seen
}

/// The gap between one number starting to count and the next.
fn scene_gap(clues: usize) -> f32 {
    if clues < 2 {
        0.0
    } else {
        0.5f32.min(SCENE_STARTS / (clues - 1) as f32)
    }
}

/// How long a number takes over each square.
fn scene_step(squares: usize) -> f32 {
    0.16f32.min(SCENE_COUNT / squares.max(1) as f32)
}

fn scene_length(state: &State) -> f32 {
    let clues = scene_clues(state);
    let gap = scene_gap(clues.len());
    let end = clues
        .iter()
        .enumerate()
        .map(|(i, &(x, y))| {
            let n = scene_seen(state, x, y).len();
            gap * i as f32 + scene_step(n) * n as f32
        })
        .fold(0.0f32, f32::max);
    end + 1.2
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize;
    let (w, h) = (state.w, state.h);
    if ts < 6 {
        return;
    }
    let clues = scene_clues(state);
    let gap = scene_gap(clues.len());
    let corner = |x: i32, y: i32| (ts / 2 + x * ts, ts / 2 + y * ts);
    // How far each number has counted, and how long ago each square was
    // first coloured.
    let mut counts: Vec<Option<(usize, usize, f32)>> = Vec::new();
    let mut coloured = vec![f32::MAX; (w * h) as usize];
    for (i, &(x, y)) in clues.iter().enumerate() {
        let since = t - gap * i as f32;
        if since < 0.0 {
            counts.push(None);
            continue;
        }
        let seen = scene_seen(state, x, y);
        let step = scene_step(seen.len());
        let count = ((since / step) as usize).min(seen.len());
        for (k, &(sx, sy)) in seen[..count].iter().enumerate() {
            let at = &mut coloured[(sy * w + sx) as usize];
            *at = at.min(gap * i as f32 + step * (k + 1) as f32);
        }
        counts.push(Some((count, seen.len(), since - step * seen.len() as f32)));
    }
    for y in 0..h {
        for x in 0..w {
            let at = coloured[(y * w + x) as usize];
            if at <= t {
                let (left, top) = corner(x, y);
                let grown = party::ease_out(party::phase(t, at, at + 0.12));
                let side = ((ts - 2) as f32 * (0.5 + 0.5 * grown)) as i32;
                dr.round_rect(
                    left + (ts - side + 1) / 2,
                    top + (ts - side + 1) / 2,
                    side,
                    side,
                    ts / 8,
                    party::TINT,
                );
            }
        }
    }
    for (&(x, y), counted) in clues.iter().zip(&counts) {
        let (left, top) = corner(x, y);
        let own = coloured[(y * w + x) as usize] <= t;
        let number = state.grid[(y * w + x) as usize] as usize;
        let shown = match counted {
            // Not yet started: the number itself, as on the board.
            None if !own => continue,
            None => number,
            Some((count, _, _)) => *count,
        };
        if !own {
            dr.rect(left + 2, top + 2, ts - 3, ts - 3, party::GROUND);
        }
        dr.text(
            left + ts / 2,
            top + ts / 2,
            ffi::FONT_VARIABLE,
            ts * 3 / 5,
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
            party::INK,
            &format!("{shown}"),
        );
        // Once it has counted them all it is ringed as met.
        if let Some((_, _, done)) = counted {
            party::mark(dr, left, top, ts, *done, true);
        }
    }
    dr.update(0, 0, (w + 1) * ts, (h + 1) * ts);
}

pub static SCENE: party::Scene = crate::scene!(c"Range", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_range: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_range) }
    }

    fn params(w: i8, h: i8) -> Params {
        Params { w, h }
    }

    fn game(w: i8, h: i8, desc: &str) -> State {
        let p = params(w, h);
        assert_eq!(Range::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Range::new_game(&p, desc.as_bytes())
    }

    /// A state from rows of `#` (black), `.` (dot), space (undecided)
    /// and single-digit clues.
    fn picture(rows: &[&str]) -> State {
        let (w, h) = (rows[0].len() as i32, rows.len() as i32);
        let grid = rows
            .iter()
            .flat_map(|row| row.bytes())
            .map(|ch| match ch {
                b'#' => BLACK,
                b'.' => WHITE,
                b' ' => EMPTY,
                digit => (digit - b'0') as i8,
            })
            .collect();
        State { w, h, has_cheated: false, was_solved: false, grid }
    }

    fn play(state: &State, mv: &str) -> State {
        Range::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn made(mv: Move) -> String {
        match mv {
            Move::Make(s) => s,
            _ => panic!("expected a move"),
        }
    }

    fn generate(w: i8, h: i8, seed: &str) -> (Params, String) {
        let p = params(w, h);
        assert_eq!(Range::validate_params(&p, true), None);
        let mut rs = RandomState::new(seed.as_bytes());
        let desc = Range::new_desc(&p, &mut rs, false).desc;
        assert_eq!(Range::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        (p, desc)
    }

    fn drawstate(state: &State) -> DrawState {
        let blank = DrawCell { value: -100, error: false, cursor: false, flash: false };
        DrawState { tilesize: 32, grid: vec![blank; state.grid.len()] }
    }

    /// The middle of a square in the 32 pixel layout.
    fn px(square: i32) -> i32 {
        16 + 32 * square + 16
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

    // ---- Comparison with the C ----

    #[test]
    fn matches_c_on_presets() {
        for (p, seeds) in [(None, 8), (Some("12x8"), 4), (Some("13x9"), 4), (Some("16x11"), 4)] {
            for seed in 0..seeds {
                compare(c(), &range, p, &format!("seed{seed}"), seed, 250, "");
            }
        }
    }

    #[test]
    fn matches_c_on_odd_shapes() {
        for p in ["3x3", "3", "3x9", "9x3", "4x4", "5x5", "7x4", "4x11", "3x30", "30x3"] {
            for seed in 0..5 {
                compare(c(), &range, Some(p), &format!("odd{seed}"), seed, 150, "");
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (p, steps) in [("20x20", 60), ("28x18", 40), ("60x6", 30), ("5x90", 30), ("32x32", 12)] {
            compare(c(), &range, Some(p), "big", 1, steps, "");
        }
    }

    #[test]
    fn matches_c_with_hints_among_random_play() {
        // Hints asked for in whatever muddle random play has made. Kept
        // to small boards: when the deductions run out, the C goes on to
        // a search that finds nothing but can take a very long time.
        for p in ["3x3", "4x3", "4x4", "5x4"] {
            for seed in 0..6 {
                compare(c(), &range, Some(p), &format!("hint{seed}"), seed, 120, "hhH");
            }
        }
    }

    #[test]
    fn matches_c_when_following_hints_to_the_end() {
        for (p, seeds) in [("9x6", 5), ("12x8", 3), ("16x11", 2), ("3x3", 4), ("20x15", 1)] {
            for seed in 0..seeds {
                let seed = format!("follow{seed}");
                let run = |game: &'static GameTable| {
                    let mut s = Session::new(game, Some(p), &seed);
                    let mut hints = 0;
                    while s.status() == 0 && hints < 1000 {
                        s.key(0, 0, b'h' as i32);
                        hints += 1;
                    }
                    // Hints after the end do nothing.
                    s.key(0, 0, b'H' as i32);
                    s.key(0, 0, b'u' as i32);
                    s.key(0, 0, b'h' as i32);
                    (s.status(), hints, s.transcript())
                };
                let (c_run, r_run) = (run(c()), run(&range));
                assert_same(&format!("{p} {seed}"), &c_run.2, &r_run.2);
                assert_eq!((c_run.0, c_run.1), (r_run.0, r_run.1));
                assert_eq!(r_run.0, 1, "hints alone finish a generated puzzle");
            }
        }
    }

    #[test]
    fn matches_c_with_the_keyboard() {
        // Arrows with and without Shift (which dots squares in passing),
        // both select keys, and a touch now and then, which hides the
        // cursor again.
        for (p, seed) in [("9x6", 0u64), ("9x6", 1), ("3x3", 2), ("12x8", 3), ("5x14", 4), ("16x11", 5)] {
            let name = format!("keys{seed}");
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(p), &name);
                let mut next = stream(seed + 3);
                const ARROWS: [i32; 4] =
                    [ffi::CURSOR_UP, ffi::CURSOR_DOWN, ffi::CURSOR_LEFT, ffi::CURSOR_RIGHT];
                for _ in 0..400 {
                    match next(20) {
                        0..=7 => s.key(0, 0, ARROWS[next(4) as usize]),
                        8..=11 => s.key(0, 0, ARROWS[next(4) as usize] | ffi::MOD_SHFT),
                        12..=14 => s.key(0, 0, ffi::CURSOR_SELECT),
                        15 | 16 => s.key(0, 0, ffi::CURSOR_SELECT2),
                        17 => s.key(0, 0, b'u' as i32),
                        18 => {
                            let button =
                                [ffi::LEFT_BUTTON, ffi::RIGHT_BUTTON, ffi::MIDDLE_BUTTON][next(3) as usize];
                            s.key(next(400) as i32 - 20, next(300) as i32 - 20, button);
                        }
                        _ => s.key(0, 0, ffi::CURSOR_SELECT | ffi::MOD_SHFT),
                    }
                }
                s.transcript()
            };
            assert_same(&format!("{p} {name}"), &run(c()), &run(&range));
        }
    }

    #[test]
    fn matches_c_through_solve_undo_and_saved_games() {
        for (p, seed) in [("9x6", "a"), ("13x9", "b"), ("3x3", "c"), ("24x24", "d"), ("40x7", "e")] {
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(p), seed);
                s.key(px(1), px(1), ffi::LEFT_BUTTON);
                s.key(px(2), px(1), ffi::RIGHT_BUTTON);
                s.key(px(1), px(2), ffi::LEFT_BUTTON);
                s.solve();
                let status = s.status();
                let save = s.save();
                s.key(0, 0, b'u' as i32);
                s.key(px(0), px(0), ffi::RIGHT_BUTTON);
                s.solve();
                s.load(&save).unwrap();
                s.key(px(2), px(2), ffi::LEFT_BUTTON);
                (status, s.transcript())
            };
            let (c_run, r_run) = (run(c()), run(&range));
            assert_same(&format!("{p} {seed}"), &c_run.1, &r_run.1);
            assert_eq!(c_run.0, r_run.0);
            assert_eq!(r_run.0, 1, "Solve finishes a generated puzzle");
        }
    }

    // ---- The solver, against the C's way of doing it ----

    /// The solver as the C has it: every reasoning applied to the whole
    /// board on every round, with none of the shortcuts.
    struct Plain {
        w: i32,
        h: i32,
        grid: Vec<i8>,
        moves: Vec<SolverMove>,
    }

    impl Plain {
        fn solve(w: i32, h: i32, grid: &[i8], difficulty: Difficulty) -> Vec<SolverMove> {
            let mut s = Plain { w, h, grid: grid.to_vec(), moves: Vec::new() };
            let clues: Vec<(i32, i32)> =
                (0..w * h).filter(|&i| grid[i as usize] > 0).map(|i| (i / w, i % w)).collect();
            loop {
                let before = s.moves.len();
                s.not_too_big(&clues);
                if difficulty >= Difficulty::Adjacency {
                    s.adjacency();
                }
                if difficulty >= Difficulty::Connectedness {
                    s.connectedness();
                }
                if s.moves.len() == before {
                    return s.moves;
                }
            }
        }

        fn makemove(&mut self, r: i32, c: i32, white: bool) {
            if out_of_bounds(r, c, self.w, self.h) || self.grid[(r * self.w + c) as usize] != EMPTY {
                return;
            }
            self.moves.push(SolverMove { r, c, white });
            self.grid[(r * self.w + c) as usize] = if white { WHITE } else { BLACK };
        }

        fn adjacency(&mut self) {
            for r in 0..self.h {
                for c in 0..self.w {
                    if self.grid[(r * self.w + c) as usize] == BLACK {
                        for i in 0..4 {
                            self.makemove(r + DR[i], c + DC[i], true);
                        }
                    }
                }
            }
        }

        fn connectedness(&mut self) {
            let n = (self.w * self.h) as usize;
            let Some(root) = self.grid.iter().position(|&cell| cell != BLACK) else {
                return;
            };
            let mut parent = vec![(-1, 0); n];
            let mut depth = vec![-(n as i32); n];
            let (r, c) = (root as i32 / self.w, root as i32 % self.w);
            parent[root] = (r, c);
            depth[root] = 0;
            self.visit(r, c, &mut parent, &mut depth);
        }

        fn visit(&mut self, r: i32, c: i32, parent: &mut [(i32, i32)], depth: &mut [i32]) -> i32 {
            let (w, h) = (self.w, self.h);
            let i = (r * w + c) as usize;
            let mydepth = depth[i];
            let mut lowpoint = mydepth;
            let mut nchildren = 0;
            for j in 0..4 {
                let (rr, cc) = (r + DR[j], c + DC[j]);
                if out_of_bounds(rr, cc, w, h) {
                    continue;
                }
                let cell = (rr * w + cc) as usize;
                if self.grid[cell] == BLACK {
                    continue;
                }
                if parent[cell].0 == -1 {
                    parent[cell] = (r, c);
                    depth[cell] = mydepth + 1;
                    let child_lowpoint = self.visit(rr, cc, parent, depth);
                    if child_lowpoint >= mydepth && mydepth > 0 {
                        self.makemove(r, c, true);
                    }
                    lowpoint = lowpoint.min(child_lowpoint);
                    nchildren += 1;
                } else if (rr, cc) != parent[i] {
                    lowpoint = lowpoint.min(depth[cell]);
                }
            }
            if mydepth == 0 && nchildren >= 2 {
                self.makemove(r, c, true);
            }
            lowpoint
        }

        fn not_too_big(&mut self, clues: &[(i32, i32)]) {
            let (w, h) = (self.w, self.h);
            let runmasks = [!(MASK_BLACK | MASK_EMPTY), MASK_EMPTY, !(MASK_BLACK | MASK_EMPTY), !MASK_BLACK];
            for &(row, col) in clues {
                let clue = self.grid[(row * w + col) as usize] as i32;
                let mut runs = [[0i32; 4]; 4];
                for j in 0..4 {
                    let (mut r, mut c) = (row + DR[j], col + DC[j]);
                    for k in 0..4 {
                        let l = runlength(r, c, DR[j], DC[j], &self.grid, w, h, runmasks[k]);
                        if k < 3 {
                            runs[k][j] = l;
                            r += DR[j] * l;
                            c += DC[j] * l;
                        }
                        runs[3][j] += l;
                    }
                }
                let whites = 1 + runs[0].iter().sum::<i32>();
                for j in 0..4 {
                    let delta = 1 + runs[0][j];
                    let (r, c) = (row + delta * DR[j], col + delta * DC[j]);
                    if whites == clue {
                        self.makemove(r, c, false);
                        continue;
                    }
                    if runs[1][j] == 1 && whites + runs[1][j] + runs[2][j] > clue {
                        self.makemove(r, c, false);
                        continue;
                    }
                    if whites + runs[1][j] + runs[2][j] > clue {
                        runs[3][j] = runs[0][j] + runs[1][j] - 1;
                    }
                }
                let space = 1 + runs[3].iter().sum::<i32>();
                for j in 0..4 {
                    let (mut r, mut c) = (row + DR[j], col + DC[j]);
                    let mut k = space - runs[3][j];
                    while k < clue {
                        self.makemove(r, c, true);
                        k += 1;
                        r += DR[j];
                        c += DC[j];
                    }
                }
            }
        }
    }

    const LEVELS: [Difficulty; 3] = [Difficulty::NotTooBig, Difficulty::Adjacency, Difficulty::Connectedness];

    fn assert_solvers_agree(w: i32, h: i32, grid: &[i8], what: &str) {
        for level in LEVELS {
            let quick = Solver::new(w, h, grid).solve(level);
            let plain = Plain::solve(w, h, grid, level);
            assert_eq!(quick, plain, "{what}: {w}x{h} {grid:?}");
        }
    }

    /// A finished grid as the generator makes them: black squares and a
    /// clue everywhere else.
    fn full_grid(w: i32, h: i32, seed: &str) -> Vec<i8> {
        let mut rs = RandomState::new(seed.as_bytes());
        let mut order: Vec<i32> = (0..w * h).collect();
        rs.shuffle(&mut order);
        let mut grid = vec![EMPTY; (w * h) as usize];
        choose_black_squares(&mut grid, w, h, &order);
        compute_clues(&mut grid, w, h);
        grid
    }

    #[test]
    fn the_shortcuts_change_no_deduction_on_puzzles_with_clues_missing() {
        // Proper puzzles with a random share of their clues taken away,
        // from all of them present to nearly none: easy, hard and
        // insoluble.
        let mut next = stream(11);
        for (w, h) in [(3, 3), (4, 5), (6, 6), (9, 6), (1, 9), (9, 1), (2, 7), (12, 12), (17, 9), (25, 25)] {
            for round in 0..12 {
                let mut grid = full_grid(w, h, &format!("s{w}x{h}r{round}"));
                let keep = [100, 70, 50, 35, 25, 15][round % 6];
                for cell in grid.iter_mut() {
                    if *cell == BLACK || next(100) >= keep {
                        *cell = EMPTY;
                    }
                }
                assert_solvers_agree(w, h, &grid, "stripped");
            }
        }
    }

    #[test]
    fn the_shortcuts_change_no_deduction_on_boards_in_a_muddle() {
        // What a hint may be asked of: a player's marks, right or wrong,
        // touching black squares, cut-off corners, impossible clues.
        let mut next = stream(12);
        for (w, h) in [(3, 3), (4, 4), (5, 3), (1, 6), (7, 1), (2, 2), (6, 6), (8, 5), (11, 11), (20, 14)] {
            for round in 0..40 {
                let mut grid = full_grid(w, h, &format!("m{w}x{h}r{round}"));
                let (clues, blacks, whites) =
                    [(60, 10, 10), (30, 25, 10), (20, 5, 30), (40, 40, 0), (10, 10, 10)][round % 5];
                for cell in grid.iter_mut() {
                    let was_black = *cell == BLACK;
                    let roll = next(100);
                    *cell = if !was_black && roll < clues {
                        // Sometimes the wrong number.
                        if next(8) == 0 {
                            1 + next((w + h - 1) as u64) as i8
                        } else {
                            *cell
                        }
                    } else if roll < clues + blacks {
                        BLACK
                    } else if roll < clues + blacks + whites {
                        WHITE
                    } else {
                        EMPTY
                    };
                }
                assert_solvers_agree(w, h, &grid, "muddle");
            }
        }
    }

    #[test]
    fn the_solver_copes_with_boards_that_are_all_one_thing() {
        for (w, h) in [(1, 1), (3, 3), (5, 2)] {
            for fill in [BLACK, WHITE, EMPTY, 1, 2] {
                let grid = vec![fill; (w * h) as usize];
                assert_solvers_agree(w, h, &grid, "uniform");
            }
            // Nothing to deduce from an all-black or an empty board.
            assert!(Solver::new(w, h, &vec![BLACK; (w * h) as usize])
                .solve(Difficulty::Connectedness)
                .is_empty());
            assert!(Solver::new(w, h, &vec![EMPTY; (w * h) as usize])
                .solve(Difficulty::Connectedness)
                .is_empty());
        }
    }

    #[test]
    fn each_reasoning_makes_its_own_deductions() {
        let solve = |rows: &[&str], level| {
            let s = picture(rows);
            let mut grid = s.grid.clone();
            for mv in Solver::new(s.w, s.h, &s.grid).solve(level) {
                grid[(mv.r * s.w + mv.c) as usize] = if mv.white { WHITE } else { BLACK };
            }
            Range::text_format(&State { grid, ..s })
        };
        // A 1 sees only itself: black all round. A clue that needs every
        // square it could reach: white all the way.
        assert_eq!(
            solve(&["   ", " 1 ", "   "], Difficulty::NotTooBig),
            "+-+-+-+\n| |#| |\n+-+-+-+\n|#|1|#|\n+-+-+-+\n| |#| |\n+-+-+-+\n"
        );
        assert_eq!(
            solve(&["5  ", "   ", "   "], Difficulty::NotTooBig),
            "+-+-+-+\n|5|.|.|\n+-+-+-+\n|.| | |\n+-+-+-+\n|.| | |\n+-+-+-+\n"
        );
        // A 2 in a corner of a wide board cannot tell which way to look.
        assert_eq!(
            solve(&["2   ", "    "], Difficulty::Connectedness),
            "+-+-+-+-+\n|2| | | |\n+-+-+-+-+\n| | | | |\n+-+-+-+-+\n"
        );
        // Adjacency: the neighbours of a black square are white.
        assert_eq!(
            solve(&["   ", " # ", "   "], Difficulty::NotTooBig),
            "+-+-+-+\n| | | |\n+-+-+-+\n| |#| |\n+-+-+-+\n| | | |\n+-+-+-+\n"
        );
        assert_eq!(
            solve(&["   ", " # ", "   "], Difficulty::Adjacency),
            "+-+-+-+\n| |.| |\n+-+-+-+\n|.|#|.|\n+-+-+-+\n| |.| |\n+-+-+-+\n"
        );
        // Connectedness: the square that joins the corner to the rest.
        assert_eq!(
            solve(&[" #  ", "    ", "    "], Difficulty::Adjacency),
            "+-+-+-+-+\n|.|#|.| |\n+-+-+-+-+\n| |.| | |\n+-+-+-+-+\n| | | | |\n+-+-+-+-+\n"
        );
        assert_eq!(
            solve(&[" #  ", "    ", "    "], Difficulty::Connectedness),
            "+-+-+-+-+\n|.|#|.| |\n+-+-+-+-+\n|.|.| | |\n+-+-+-+-+\n| | | | |\n+-+-+-+-+\n"
        );
    }

    // ---- The generator ----

    #[test]
    fn generated_puzzles_are_solved_by_deduction_and_obey_the_rules() {
        for (w, h, seeds) in
            [(3, 3, 8), (4, 4, 6), (9, 6, 6), (5, 12, 4), (13, 9, 3), (16, 11, 2), (22, 22, 1)]
        {
            for seed in 0..seeds {
                let (p, desc) = generate(w, h, &format!("gen{seed}"));
                let start = Range::new_game(&p, desc.as_bytes());
                let n = start.grid.len();
                assert!(start.grid.iter().all(|&cell| cell >= 0), "only clues and blanks");
                assert!(start.grid.iter().any(|&cell| cell > 0));

                // The solver decides every blank square.
                let moves = solve_internal(&start, Difficulty::Connectedness);
                assert_eq!(moves.len(), start.grid.iter().filter(|&&cell| cell == EMPTY).count(), "{desc}");

                // And what it decides is a solution.
                let solved = play(&start, &Range::solve(&start, &start, None).unwrap());
                assert!(solved.was_solved && solved.has_cheated);
                assert!(!solved.find_errors(None), "{desc}");
                let mut errors = vec![false; n];
                solved.find_errors(Some(&mut errors));
                assert!(errors.iter().all(|&e| !e), "{desc}");
                assert!(solved.grid.iter().all(|&cell| cell != EMPTY));

                // Clues come in pairs opposite each other, except where
                // the opposite square is black.
                for i in 0..n {
                    if start.grid[i] > 0 {
                        let opposite = n - 1 - i;
                        assert!(
                            start.grid[opposite] > 0 || solved.grid[opposite] == BLACK,
                            "{desc} square {i}"
                        );
                    }
                }

                // No more than a third of the squares are black.
                assert!(solved.grid.iter().filter(|&&cell| cell == BLACK).count() <= n / 3);
            }
        }
    }

    #[test]
    fn the_same_seed_gives_the_same_puzzle() {
        assert_eq!(generate(9, 6, "again").1, generate(9, 6, "again").1);
        assert_ne!(generate(9, 6, "again").1, generate(9, 6, "another").1);
    }

    #[test]
    fn black_squares_are_chosen_apart_and_leave_the_rest_in_one_piece() {
        for (w, h) in [(3, 3), (9, 6), (1, 12), (20, 20)] {
            for seed in 0..5 {
                let grid = full_grid(w, h, &format!("b{seed}"));
                let state = State { w, h, has_cheated: false, was_solved: false, grid };
                // With a clue on every white square the rules can be
                // checked directly: no error means blacks apart, whites
                // joined, and every clue right.
                assert!(!state.find_errors(None));
                for (i, &cell) in state.grid.iter().enumerate() {
                    assert!(cell == BLACK || (1..w + h).contains(&(cell as i32)), "square {i}");
                }
            }
        }
    }

    // ---- Parameters and descriptions ----

    #[test]
    fn params_round_trip_and_are_checked() {
        let mut p = Range::default_params();
        assert_eq!(p, params(9, 6));
        Range::decode_params(&mut p, b"13x9");
        assert_eq!(p, params(13, 9));
        assert_eq!(Range::encode_params(&p, true), "13x9");
        Range::decode_params(&mut p, b"7");
        assert_eq!(p, params(7, 7));
        // Sizes live in a signed byte, as in the C.
        Range::decode_params(&mut p, b"200x300");
        assert_eq!(p, params(-56, 44));
        let names: Vec<String> = (0..).map_while(Range::fetch_preset).map(|(name, _)| name).collect();
        assert_eq!(names, ["9 x 6", "12 x 8", "13 x 9", "16 x 11"]);
        assert_eq!(Range::fetch_preset(-1), None);

        let check = |w, h, full| Range::validate_params(&params(w, h), full).map(|m| m.to_str().unwrap());
        assert_eq!(check(9, 6, true), None);
        assert_eq!(check(0, 6, false), Some("Error: width is less than 1"));
        assert_eq!(check(-56, 6, false), Some("Error: width is less than 1"));
        assert_eq!(check(6, 0, false), Some("Error: height is less than 1"));
        assert_eq!(check(64, 64, true), None);
        assert_eq!(check(100, 28, true), None);
        assert_eq!(check(100, 29, true), Some("Error: w + h is too big"));
        assert_eq!(check(127, 1, false), None);
        assert_eq!(check(127, 2, false), Some("Error: w + h is too big"));
        // Small boards can be played from a description but not made.
        assert_eq!(check(2, 5, false), None);
        assert_eq!(check(2, 5, true), Some("Width and height must both be at least 3"));
        assert_eq!(check(5, 1, true), Some("Width and height must both be at least 3"));
    }

    #[test]
    fn descriptions_are_checked() {
        let check =
            |desc: &str| Range::validate_desc(&params(3, 2), desc.as_bytes()).map(|m| m.to_str().unwrap());
        assert_eq!(check("f"), None);
        assert_eq!(check("a2b3a"), None);
        assert_eq!(check("1_2_3_4_3_2"), None);
        assert_eq!(check("e"), Some("Not enough data to fill grid"));
        assert_eq!(check(""), Some("Not enough data to fill grid"));
        assert_eq!(check("g"), Some("Too much data to fit in grid"));
        assert_eq!(check("a5d"), Some("Number out of range in game description"));
        assert_eq!(check("a4d"), None);
        assert_eq!(check("a99999999999999999999d"), Some("Number out of range in game description"));
        assert_eq!(check("a0d"), Some("Invalid character in game description"));
        assert_eq!(check("aBd"), Some("Invalid character in game description"));
        assert_eq!(check("a-1d"), Some("Invalid character in game description"));
        // Anything after a comma is not looked at.
        assert_eq!(check("f,junk!"), None);
        // Numbers of two digits.
        assert_eq!(Range::validate_desc(&params(8, 8), b"z15z10j"), None);
        assert_eq!(
            Range::validate_desc(&params(8, 8), b"z16z10j").map(|m| m.to_str().unwrap()),
            Some("Number out of range in game description")
        );
    }

    #[test]
    fn descriptions_round_trip() {
        let s = game(3, 2, "a2b3a");
        assert_eq!(s.grid, [0, 2, 0, 0, 3, 0]);
        assert_eq!(encode_desc(&s.grid), "a2b3a");
        // Neighbouring numbers are kept apart by an underscore.
        assert_eq!(encode_desc(&[1, 2, 0, 0, 4, 3]), "1_2b4_3");
        assert_eq!(game(3, 2, "1_2b4_3").grid, [1, 2, 0, 0, 4, 3]);
        assert_eq!(encode_desc(&[12, 3, 0, 10]), "12_3a10");
        // Runs longer than the alphabet take several letters.
        let mut long = vec![0i8; 60];
        long[57] = 7;
        assert_eq!(encode_desc(&long), "zze7b");
        assert_eq!(game(10, 6, "zze7b").grid, long);
        assert_eq!(encode_desc(&[0; 52]), "zz");
        assert_eq!(encode_desc(&[0; 53]), "zza");
        // Generated descriptions read back as written.
        for seed in 0..5 {
            let (p, desc) = generate(13, 9, &format!("rt{seed}"));
            assert_eq!(encode_desc(&Range::new_game(&p, desc.as_bytes()).grid), desc);
        }
    }

    #[test]
    fn the_text_format_draws_the_grid() {
        let s = picture(&["3# ", " .2"]);
        assert_eq!(Range::text_format(&s), "+-+-+-+\n|3|#| |\n+-+-+-+\n| |.|2|\n+-+-+-+\n");
        // Wider cells when a clue has two digits.
        let mut s = picture(&["3# ", " .2"]);
        s.grid[0] = 12;
        assert_eq!(Range::text_format(&s), "+--+--+--+\n|12|##|  |\n+--+--+--+\n|  |..| 2|\n+--+--+--+\n");
        assert!(Range::can_format_as_text_now(&params(9, 6)));
    }

    // ---- Rules ----

    #[test]
    fn a_board_is_solved_when_the_black_squares_are_right() {
        // 2 . #
        // # . 3    (the 2 sees itself and one to the right; the 3 sees
        // . . .     itself, one left and one down... and so on)
        let start = picture(&["2  ", "  3", "   "]);
        assert!(start.find_errors(None), "nothing placed yet");
        let almost = play(&start, "B,0,2");
        assert!(!almost.was_solved);
        // Undecided squares count as white: the dots need not be filled
        // in.
        let done = play(&almost, "B,1,0");
        assert!(done.was_solved && !done.has_cheated);
        assert_eq!(Range::status(&done), 1);
        assert_eq!(Range::status(&almost), 0);
        // It stays solved if the player then spoils it.
        let spoiled = play(&done, "B,2,2");
        assert!(spoiled.was_solved);

        let mut ui = Range::new_ui(Some(&start));
        assert!(Range::changed_state(&mut ui, Some(&almost), &done));
        assert!(!Range::changed_state(&mut ui, Some(&done), &spoiled));
        assert!(!Range::changed_state(&mut ui, None, &done));
        assert_eq!(Range::flash_length(&almost, &done, 1, &mut ui), FLASH_TIME);
        assert_eq!(Range::flash_length(&done, &spoiled, 1, &mut ui), 0.0);
        assert_eq!(Range::anim_length(&almost, &done, 1, &mut ui), 0.0);

        // Solve marks the game as cheated: no flash, no celebration.
        let cheat = play(&start, "SB,0,2B,1,0");
        assert!(cheat.was_solved && cheat.has_cheated);
        assert_eq!(Range::flash_length(&start, &cheat, 1, &mut ui), 0.0);
        assert!(!Range::changed_state(&mut ui, Some(&start), &cheat));
        // Even a Solve that solves nothing counts as solved, as upstream.
        assert!(play(&start, "S").was_solved);
    }

    fn errors(rows: &[&str]) -> Vec<usize> {
        let s = picture(rows);
        let mut report = vec![false; s.grid.len()];
        assert!(!s.find_errors(Some(&mut report)), "the answer is not used when reporting");
        (0..report.len()).filter(|&i| report[i]).collect()
    }

    #[test]
    fn errors_are_shown_on_the_squares_at_fault() {
        assert_eq!(errors(&["   ", "   ", "   "]), []);
        // Black squares side by side, either way.
        assert_eq!(errors(&["## ", "   ", "   "]), [0, 1]);
        assert_eq!(errors(&["#  ", "#  ", "   "]), [0, 3]);
        assert_eq!(errors(&["#  ", " # ", "   "]), [], "diagonals are fine");
        // A clue that can no longer see enough squares.
        assert_eq!(errors(&["4# ", "   ", "#  "]), [0]);
        assert_eq!(errors(&["3# ", "   ", "#  "]), [0], "it sees two at most");
        assert_eq!(errors(&["2# ", "   ", "#  "]), []);
        // A clue that already sees too many: only white squares count,
        // not undecided ones.
        assert_eq!(errors(&["2  ", "   ", "   "]), []);
        assert_eq!(errors(&["2. ", ".  ", "   "]), [0]);
        assert_eq!(errors(&["2. ", "   ", "   "]), []);
        // Other clues count as white.
        assert_eq!(errors(&["23 ", ".  ", "   "]), [0]);
        // White squares cut off from the largest area.
        assert_eq!(errors(&[" # ", "#  ", "   "]), [0]);
        assert_eq!(errors(&["  # ", " #  ", "#   "]), [0, 1, 4], "the smaller side is at fault");
        assert_eq!(errors(&[" #", "# "]), [3], "equal sides: the first is taken as the main one");
        assert_eq!(errors(&["####"]), [0, 1, 2, 3]);
    }

    #[test]
    fn solved_needs_every_rule_kept() {
        let wrong = |rows: &[&str]| picture(rows).find_errors(None);
        assert!(!wrong(&["2 #", "# 3", "   "]));
        assert!(wrong(&["2 #", "  3", "   "]), "a clue sees too many");
        assert!(wrong(&["2##", "# 3", "   "]), "black squares touch");
        assert!(wrong(&["1# ", "#  ", "   "]), "the corner is cut off");
        assert!(!wrong(&["   ", "   "]), "no clues, no black squares: nothing wrong");
        assert!(!wrong(&["#"]), "a lone black square has no white area to cut");
    }

    // ---- Moves ----

    #[test]
    fn moves_are_parsed_strictly() {
        let s = picture(&["2  ", "  3", "   "]);
        assert_eq!(play(&s, "B,0,1").grid[1], BLACK);
        assert_eq!(play(&s, "W,2,0").grid[6], WHITE);
        assert_eq!(play(&play(&s, "W,2,0"), "E,2,0").grid[6], EMPTY);
        // Several at once, as a Shift-arrow or Solve makes them.
        let after = play(&s, "W,0,1W,0,2");
        assert_eq!(&after.grid[..3], [2, WHITE, WHITE]);
        // Nothing stops a move from overwriting a clue, as upstream.
        assert_eq!(play(&s, "B,0,0").grid[0], BLACK);
        // An empty move is allowed.
        assert_eq!(play(&s, "").grid, s.grid);
        // Numbers are read as sscanf reads them.
        assert_eq!(play(&s, "B, 1,+2").grid[5], BLACK);

        for bad in [
            "X,0,0",
            "B,3,0",
            "B,0,3",
            "B,-1,0",
            "B,0",
            "B0,0",
            "B,0,0,",
            "B,0,0 ",
            "B",
            "b,0,0",
            "B,a,0",
            "W,0,1;W,0,2",
        ] {
            assert!(Range::execute_move(&s, bad.as_bytes()).is_none(), "{bad}");
        }
    }

    #[test]
    fn touches_cycle_a_square_through_its_three_states() {
        let s = picture(&["2  ", "  3", "   "]);
        let ds = drawstate(&s);
        let mut ui = Range::new_ui(Some(&s));
        ui.cursor_show = true;
        let touch = |state: &State, ui: &mut Ui, r: i32, c: i32, button: i32| {
            Range::interpret_move(state, ui, Some(&ds), px(c), px(r), button)
        };

        // Left: black, dot, blank. Right: the other way round.
        assert_eq!(made(touch(&s, &mut ui, 0, 1, ffi::LEFT_BUTTON)), "B,0,1");
        assert!(!ui.cursor_show, "a touch hides the keyboard cursor");
        assert_eq!((ui.r, ui.c), (0, 1), "and moves it");
        let black = play(&s, "B,0,1");
        assert_eq!(made(touch(&black, &mut ui, 0, 1, ffi::LEFT_BUTTON)), "W,0,1");
        let white = play(&s, "W,0,1");
        assert_eq!(made(touch(&white, &mut ui, 0, 1, ffi::LEFT_BUTTON)), "E,0,1");
        assert_eq!(made(touch(&s, &mut ui, 0, 1, ffi::RIGHT_BUTTON)), "W,0,1");
        assert_eq!(made(touch(&white, &mut ui, 0, 1, ffi::RIGHT_BUTTON)), "B,0,1");
        assert_eq!(made(touch(&black, &mut ui, 0, 1, ffi::RIGHT_BUTTON)), "E,0,1");

        // The preference swaps the two buttons.
        ui.swap_buttons = true;
        assert_eq!(made(touch(&s, &mut ui, 0, 1, ffi::LEFT_BUTTON)), "W,0,1");
        assert_eq!(made(touch(&s, &mut ui, 0, 1, ffi::RIGHT_BUTTON)), "B,0,1");
        ui.swap_buttons = false;

        // Clues cannot be changed; the middle button does nothing.
        assert!(matches!(touch(&s, &mut ui, 0, 0, ffi::LEFT_BUTTON), Move::Unused));
        assert!(matches!(touch(&s, &mut ui, 1, 2, ffi::RIGHT_BUTTON), Move::Unused));
        assert!(matches!(touch(&s, &mut ui, 2, 2, ffi::MIDDLE_BUTTON), Move::Unused));
        assert_eq!((ui.r, ui.c), (2, 2));
    }

    #[test]
    fn touches_outside_the_grid_are_ignored() {
        let s = picture(&["2  ", "  3", "   "]);
        let ds = drawstate(&s);
        let mut ui = Range::new_ui(Some(&s));
        // The grid runs from 16 to 111 across and down.
        for (x, y, hit) in [
            (15, 50, None),
            (16, 50, Some("B,1,0")),
            (111, 50, None), // the 3
            (112, 50, None),
            (50, 15, None),
            (50, 16, Some("B,0,1")),
            (50, 111, Some("B,2,1")),
            (50, 112, None),
            (-1, 50, None),
            (-40, -40, None),
            (50, -100, None),
            (1000, 50, None),
        ] {
            let mv = Range::interpret_move(&s, &mut ui, Some(&ds), x, y, ffi::LEFT_BUTTON);
            match hit {
                Some(expected) => assert_eq!(made(mv), expected, "{x},{y}"),
                None => assert!(matches!(mv, Move::Unused), "{x},{y}"),
            }
        }
    }

    #[test]
    fn the_keyboard_moves_a_cursor_and_marks_squares() {
        let s = picture(&["2  ", "  3", "   "]);
        let ds = drawstate(&s);
        let mut ui = Range::new_ui(Some(&s));
        let press = |state: &State, ui: &mut Ui, button: i32| {
            Range::interpret_move(state, ui, Some(&ds), 0, 0, button)
        };

        // The select keys do nothing until the cursor is showing; the
        // first arrow only shows it.
        assert!(matches!(press(&s, &mut ui, ffi::CURSOR_SELECT), Move::Unused));
        assert!(matches!(press(&s, &mut ui, ffi::CURSOR_SELECT2), Move::Unused));
        assert!(matches!(press(&s, &mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate));
        assert!(ui.cursor_show);
        assert_eq!((ui.r, ui.c), (0, 0));
        press(&s, &mut ui, ffi::CURSOR_RIGHT);
        press(&s, &mut ui, ffi::CURSOR_DOWN);
        assert_eq!((ui.r, ui.c), (1, 1));
        // The cursor stops at the edges.
        for _ in 0..5 {
            assert!(matches!(press(&s, &mut ui, ffi::CURSOR_LEFT), Move::UiUpdate));
            press(&s, &mut ui, ffi::CURSOR_UP);
        }
        assert_eq!((ui.r, ui.c), (0, 0));

        // Select works like a left touch, select2 like a right one.
        assert!(matches!(press(&s, &mut ui, ffi::CURSOR_SELECT), Move::Unused), "on a clue");
        press(&s, &mut ui, ffi::CURSOR_RIGHT);
        assert_eq!(made(press(&s, &mut ui, ffi::CURSOR_SELECT)), "B,0,1");
        assert_eq!(made(press(&s, &mut ui, ffi::CURSOR_SELECT2)), "W,0,1");
        assert_eq!(made(press(&play(&s, "W,0,1"), &mut ui, ffi::CURSOR_SELECT2)), "B,0,1");
        assert!(ui.cursor_show, "keys leave the cursor showing");
        // Other keys are not ours.
        assert!(matches!(press(&s, &mut ui, b'x' as i32), Move::Unused));
    }

    #[test]
    fn shift_and_an_arrow_dots_squares_in_passing() {
        let s = picture(&["2  ", "  3", "   "]);
        let ds = drawstate(&s);
        let mut ui = Range::new_ui(Some(&s));
        ui.cursor_show = true;
        let press = |state: &State, ui: &mut Ui, button: i32| {
            Range::interpret_move(state, ui, Some(&ds), 0, 0, button | ffi::MOD_SHFT)
        };

        // From a clue onto a blank: only the blank is dotted.
        assert_eq!(made(press(&s, &mut ui, ffi::CURSOR_RIGHT)), "W,0,1");
        assert_eq!((ui.r, ui.c), (0, 1));
        // From a blank to a blank: both.
        assert_eq!(made(press(&s, &mut ui, ffi::CURSOR_RIGHT)), "W,0,1W,0,2");
        // Into the edge: the square under the cursor, and no movement.
        assert_eq!(made(press(&s, &mut ui, ffi::CURSOR_RIGHT)), "W,0,2");
        assert_eq!((ui.r, ui.c), (0, 2));
        // From a blank onto a clue: only the blank left behind.
        assert_eq!(made(press(&s, &mut ui, ffi::CURSOR_DOWN)), "W,0,2");
        assert_eq!((ui.r, ui.c), (1, 2));
        // Between squares already decided: the cursor just moves.
        let marked = play(&s, "W,2,2B,2,1");
        assert!(matches!(press(&marked, &mut ui, ffi::CURSOR_DOWN), Move::UiUpdate));
        assert!(matches!(press(&marked, &mut ui, ffi::CURSOR_LEFT), Move::UiUpdate));
        assert_eq!((ui.r, ui.c), (2, 1));
        // Into the edge from a decided square: nothing at all.
        assert!(matches!(press(&marked, &mut ui, ffi::CURSOR_DOWN), Move::Unused));
        // With the cursor hidden, Shift-arrow only shows it.
        ui.cursor_show = false;
        assert!(matches!(press(&s, &mut ui, ffi::CURSOR_LEFT), Move::UiUpdate));
        assert!(ui.cursor_show);
        assert_eq!((ui.r, ui.c), (2, 1));
    }

    #[test]
    fn a_hint_is_the_solvers_first_deduction() {
        let (p, desc) = generate(5, 4, "hint");
        let s = Range::new_game(&p, desc.as_bytes());
        let blanks = s.grid.iter().filter(|&&cell| cell == EMPTY).count();
        let mut ui = Range::new_ui(Some(&s));
        let first = solve_internal(&s, Difficulty::Connectedness)[0];
        let expected = format!("{},{},{}", if first.white { 'W' } else { 'B' }, first.r, first.c);
        assert_eq!(made(Range::interpret_move(&s, &mut ui, None, 0, 0, b'h' as i32)), expected);
        assert_eq!(made(Range::interpret_move(&s, &mut ui, None, 0, 0, b'H' as i32)), expected);
        // Following hints fills the board in and solves it.
        let mut state = s.clone();
        let mut hints = 0;
        while let Move::Make(mv) = Range::interpret_move(&state, &mut ui, None, 0, 0, b'h' as i32) {
            state = play(&state, &mv);
            hints += 1;
        }
        assert_eq!(hints, blanks);
        assert!(state.was_solved && !state.has_cheated);
        assert!(state.grid.iter().all(|&cell| cell != EMPTY));
        // With nothing to deduce there is no hint: here a 2 in a corner
        // that could look either way.
        let stuck = picture(&["2  ", "  3", "   "]);
        assert!(matches!(Range::interpret_move(&stuck, &mut ui, None, 0, 0, b'h' as i32), Move::Unused));
    }

    #[test]
    fn solve_lists_every_deduction() {
        let (p, desc) = generate(5, 4, "solve");
        let s = Range::new_game(&p, desc.as_bytes());
        let blanks = s.grid.iter().filter(|&&cell| cell == EMPTY).count();
        let mv = Range::solve(&s, &s, None).unwrap();
        assert!(mv.starts_with('S'));
        assert_eq!(mv.matches(',').count(), 2 * blanks, "{mv}");
        // It works from the start position, whatever has been played.
        let muddled = play(&s, "B,3,4B,3,3W,0,0");
        assert_eq!(Range::solve(&s, &muddled, None).unwrap(), mv);
        // A puzzle it cannot finish gets as far as it can.
        let stuck = picture(&["2  ", "  3", "   "]);
        assert_eq!(Range::solve(&stuck, &stuck, None).unwrap(), "S");
    }

    // ---- Front end details ----

    #[test]
    fn key_labels_describe_what_select_would_do() {
        let s = play(&picture(&["2  ", "  3", "   "]), "B,0,1W,0,2");
        let mut ui = Range::new_ui(Some(&s));
        let label = |ui: &Ui, button| Range::current_key_label(ui, &s, button).to_str().unwrap();
        ui.cursor_show = true;
        ui.c = 1;
        assert_eq!((label(&ui, ffi::CURSOR_SELECT), label(&ui, ffi::CURSOR_SELECT2)), ("Dot", "Empty"));
        ui.c = 2;
        assert_eq!((label(&ui, ffi::CURSOR_SELECT), label(&ui, ffi::CURSOR_SELECT2)), ("Empty", "Fill"));
        ui.r = 2;
        assert_eq!((label(&ui, ffi::CURSOR_SELECT), label(&ui, ffi::CURSOR_SELECT2)), ("Fill", "Dot"));
        assert_eq!(label(&ui, ffi::CURSOR_UP), "");
        ui.r = 1;
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "", "nothing to do on a clue");
        ui.r = 2;
        ui.cursor_show = false;
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "");
    }

    #[test]
    fn the_cursor_location_is_reported_only_when_showing() {
        let s = picture(&["2  ", "  3", "   "]);
        let ds = drawstate(&s);
        let p = params(3, 3);
        let mut ui = Range::new_ui(Some(&s));
        ui.r = 2;
        ui.c = 1;
        assert_eq!(Range::cursor_location(&ui, &ds, &s, &p), None);
        Range::set_cursor_visibility(&mut ui, true);
        assert_eq!(Range::cursor_location(&ui, &ds, &s, &p), Some((48, 80, 32, 32)));
        Range::set_cursor_visibility(&mut ui, false);
        assert_eq!(Range::cursor_location(&ui, &ds, &s, &p), None);
    }

    #[test]
    fn the_board_has_half_a_tile_of_border() {
        assert_eq!(Range::compute_size(&params(9, 6), 32, None), (320, 224));
        assert_eq!(Range::compute_size(&params(64, 64), 10, None), (650, 650));
    }

    #[test]
    fn the_button_order_is_a_preference() {
        let ui = Range::new_ui(None);
        let prefs = Range::get_prefs(&ui);
        assert_eq!(prefs.len(), 1);
        assert!(
            matches!(&prefs[0], ConfigItem::Choices { kw: Some(kw), selected: 0, .. } if *kw == c"left-mouse-button")
        );
        let swapped = Ui { swap_buttons: true, ..ui };
        assert!(matches!(&Range::get_prefs(&swapped)[0], ConfigItem::Choices { selected: 1, .. }));
    }
}
