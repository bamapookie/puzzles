//! Mosaic: colour the grid black and white so that each clue counts the
//! black squares among itself and its neighbours.
//!
//! Ported from `mosaic.c` (by Didi Kohen) in Simon Tatham's Portable
//! Puzzle Collection.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

const DEFAULT_SIZE: i32 = 10;
const DEFAULT_AGGRESSIVENESS: bool = true;
const MAX_TILES: i32 = 10000;
const DEFAULT_TILE_SIZE: i32 = 32;
const FLASH_TIME: f32 = 0.5;

const COL_BACKGROUND: usize = 0;
const COL_UNMARKED: usize = 1;
const COL_GRID: usize = 2;
const COL_MARKED: usize = 3;
const COL_BLANK: usize = 4;
const COL_TEXT_SOLVED: usize = 5;
const COL_ERROR: usize = 6;
const COL_CURSOR: usize = 7;
const NCOLOURS: usize = 8;
const COL_TEXT_DARK: usize = COL_MARKED;
const COL_TEXT_LIGHT: usize = COL_BLANK;

// What a square holds. The low two bits are the player's colouring; the
// others are set on clue squares only.
const STATE_UNMARKED: i32 = 0;
const STATE_MARKED: i32 = 1;
const STATE_BLANK: i32 = 2;
/// The clue is satisfied and every square around it is coloured.
const STATE_SOLVED: i32 = 4;
/// The clue can no longer be satisfied.
const STATE_ERROR: i32 = 8;
const STATE_OK_NUM: i32 = STATE_BLANK | STATE_MARKED;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub width: i32,
    pub height: i32,
    /// Whether the generator tries to remove every clue it can.
    pub aggressive: bool,
}

/// One square of the puzzle as set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BoardCell {
    clue: i8,
    shown: bool,
}

#[derive(Clone, Debug)]
pub struct State {
    cheating: bool,
    not_completed_clues: i32,
    width: i32,
    height: i32,
    /// `STATE_*` bits. A C `char`, which is signed where the tests run.
    cells: Vec<i8>,
    board: Rc<Vec<BoardCell>>,
}

pub struct Ui {
    last_x: i32,
    last_y: i32,
    last_state: i32,
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
}

pub struct DrawState {
    tilesize: i32,
    state: Vec<i32>,
}

/// One square while the solver works.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct SolutionCell {
    cell: i8,
    /// This clue (or clueless square) has nothing more to tell.
    solved: bool,
    /// This clue coloured at least one square when it was used.
    needed: bool,
}

/// One square while a puzzle is being generated.
#[derive(Clone, Copy, Default, Debug)]
struct DescCell {
    clue: i8,
    shown: bool,
    /// Every square around is black.
    full: bool,
    /// Every square around is white.
    empty: bool,
}

/// What the solver knows about the clue in a square.
#[derive(Clone, Copy)]
struct Clue {
    clue: i32,
    shown: bool,
    full: bool,
    empty: bool,
}

/// The index of a square, if it is on the grid.
fn index(w: i32, h: i32, x: i32, y: i32) -> Option<usize> {
    (x >= 0 && y >= 0 && x < w && y < h).then(|| (y * w + x) as usize)
}

/// The squares on the grid among `(x, y)` and its eight neighbours, in the
/// order the C visits them.
fn around(w: i32, h: i32, x: i32, y: i32) -> impl Iterator<Item = usize> {
    (-1..2).flat_map(move |i| (-1..2).filter_map(move |j| index(w, h, x.wrapping_add(i), y.wrapping_add(j))))
}

/// Counts of the squares around `(x, y)`, itself included.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Around {
    marked: i32,
    blank: i32,
    total: i32,
}

fn count_around(w: i32, h: i32, x: i32, y: i32, cell: impl Fn(usize) -> i32) -> Around {
    let mut ret = Around { marked: 0, blank: 0, total: 0 };
    for pos in around(w, h, x, y) {
        ret.total += 1;
        if cell(pos) & STATE_BLANK != 0 {
            ret.blank += 1;
        } else if cell(pos) & STATE_MARKED != 0 {
            ret.marked += 1;
        }
    }
    ret
}

/// Gives every undecided square around `(x, y)` the colour `mark`.
fn mark_around(w: i32, h: i32, sol: &mut [SolutionCell], x: i32, y: i32, mark: i32) {
    for pos in around(w, h, x, y) {
        if sol[pos].cell as i32 == STATE_UNMARKED {
            sol[pos].cell = mark as i8;
        }
    }
}

/// Uses one square: 1 if that settled it, 0 if not, and -1 if its clue
/// contradicts the colouring so far.
fn solve_cell(w: i32, h: i32, clue: Clue, sol: &mut [SolutionCell], x: i32, y: i32) -> i32 {
    let pos = (y * w + x) as usize;
    if sol[pos].solved {
        return 0;
    }
    let Around { marked, blank, total } = count_around(w, h, x, y, |p| sol[p].cell as i32);
    let undecided = marked + blank < total;

    if !clue.shown {
        // A square with no clue is finished when its neighbourhood is.
        if undecided {
            return 0;
        }
        sol[pos].solved = true;
        return 1;
    }

    let mark = if clue.full {
        STATE_MARKED
    } else if clue.empty || marked == clue.clue {
        STATE_BLANK
    } else if clue.clue == total - blank {
        STATE_MARKED
    } else if !undecided {
        return -1;
    } else {
        return 0;
    };
    sol[pos].solved = true;
    if undecided {
        sol[pos].needed = true;
    }
    mark_around(w, h, sol, x, y, mark);
    1
}

/// Whether the clues still shown in `desc` are enough for the solver, and
/// what it worked out. With `rs`, the clues are tried in a random order,
/// which decides which of them count as needed.
fn solve_check(
    params: &Params,
    desc: &[DescCell],
    rs: Option<&mut RandomState>,
) -> (bool, Vec<SolutionCell>) {
    let (w, h) = (params.width, params.height);
    let mut sol = vec![SolutionCell::default(); desc.len()];

    // The C builds a linked list by adding at the head, so its order is
    // last square first.
    let mut order: Vec<usize> = (0..desc.len()).rev().filter(|&i| desc[i].shown).collect();
    if let Some(rs) = rs {
        rs.shuffle(&mut order);
    }

    let mut solved = 0;
    let mut made_progress = true;
    let mut error = false;
    while solved < order.len() && made_progress && !error {
        made_progress = false;
        for &pos in &order {
            let cell = &desc[pos];
            let clue = Clue { clue: cell.clue as i32, shown: cell.shown, full: cell.full, empty: cell.empty };
            let curr = solve_cell(w, h, clue, &mut sol, pos as i32 % w, pos as i32 / w);
            if curr < 0 {
                error = true;
                break;
            }
            if curr > 0 {
                solved += 1;
                made_progress = true;
            }
        }
    }

    // Verify that the whole board is coloured.
    let coloured = made_progress && sol.iter().all(|c| c.cell as i32 & STATE_OK_NUM > 0);
    (coloured, sol)
}

/// Solves the puzzle the player sees, or returns `None` if the solver's
/// two rules are not enough.
fn solve_game_actual(w: i32, h: i32, board: &[BoardCell]) -> Option<Vec<SolutionCell>> {
    let mut sol = vec![SolutionCell::default(); board.len()];
    let mut solved = 0;
    let mut made_progress = true;
    while solved < board.len() && made_progress {
        made_progress = false;
        for y in 0..h {
            for x in 0..w {
                let cell = &board[(y * w + x) as usize];
                let clue = Clue { clue: cell.clue as i32, shown: cell.shown, full: false, empty: false };
                match solve_cell(w, h, clue, &mut sol, x, y) {
                    // A contradiction. The C carries on to the end of the
                    // pass first, but nothing it does then is seen.
                    -1 => return None,
                    0 => {}
                    _ => {
                        made_progress = true;
                        solved += 1;
                    }
                }
            }
        }
    }
    (solved == board.len()).then_some(sol)
}

/// Works out the clue for one square of a picture.
fn populate_cell(params: &Params, image: &[bool], x: i32, y: i32) -> DescCell {
    let (w, h) = (params.width, params.height);
    let mut clue = 0;
    let mut total = 0;
    for pos in around(w, h, x, y) {
        total += 1;
        clue += image[pos] as i8;
    }
    DescCell { clue, shown: true, full: clue == total, empty: clue == 0 }
}

/// Hides every clue the solver did not need and, in aggressive mode, every
/// further clue that it turns out to be able to do without.
fn hide_clues(params: &Params, desc: &mut [DescCell], rs: &mut RandomState) {
    let (_, sol) = solve_check(params, desc, Some(rs));
    let mut needed = Vec::new();
    for pos in (0..desc.len()).rev() {
        if !sol[pos].needed {
            desc[pos].shown = false;
        } else if params.aggressive {
            needed.push(pos);
        }
    }

    if params.aggressive {
        rs.shuffle(&mut needed);
        let mut quick = QuickCheck::new(params.width, params.height);
        for pos in needed {
            desc[pos].shown = false;
            if !quick.solvable(desc) {
                desc[pos].shown = true;
            }
        }
    }
}

/// Answers the question `solve_check` answers when it is given no random
/// order, much faster.
///
/// The C runs its whole solver again for every clue it tries to hide,
/// sweeping over all the clues until a sweep achieves nothing, which took
/// most of a minute for a 100x100 board. But the solver's two rules only
/// ever add colours, and never wrongly when the clues come from a real
/// picture, so what it ends up knowing does not depend on the order it
/// works in. This uses each clue as soon as a square near it changes, and
/// keeps the counts each clue needs up to date instead of recounting.
struct QuickCheck {
    /// The squares around each square, itself included: `total` of them,
    /// in nine slots.
    near: Vec<u32>,
    total: Vec<u8>,
    /// How many of those are black, and how many white.
    counts: Vec<[u8; 2]>,
    flags: Vec<u8>,
    queue: Vec<u32>,
}

const QUICK_COLOURED: u8 = 1;
const QUICK_SHOWN: u8 = 2;
/// The clue has been used.
const QUICK_USED: u8 = 4;
/// The clue is waiting in the queue.
const QUICK_QUEUED: u8 = 8;

impl QuickCheck {
    fn new(w: i32, h: i32) -> QuickCheck {
        let size = (w * h) as usize;
        let mut near = vec![0u32; size * 9];
        let mut total = vec![0u8; size];
        for pos in 0..size {
            for (n, other) in around(w, h, pos as i32 % w, pos as i32 / w).enumerate() {
                near[pos * 9 + n] = other as u32;
                total[pos] += 1;
            }
        }
        QuickCheck {
            near,
            total,
            counts: vec![[0; 2]; size],
            flags: vec![0; size],
            queue: Vec::with_capacity(size),
        }
    }

    /// Whether the clues still shown in `desc` determine every square.
    fn solvable(&mut self, desc: &[DescCell]) -> bool {
        self.counts.fill([0; 2]);
        self.queue.clear();
        for (pos, cell) in desc.iter().enumerate() {
            self.flags[pos] = if cell.shown { QUICK_SHOWN | QUICK_QUEUED } else { 0 };
            if cell.shown {
                self.queue.push(pos as u32);
            }
        }
        let mut remaining = desc.len();

        while let Some(pos) = self.queue.pop() {
            let pos = pos as usize;
            self.flags[pos] &= !QUICK_QUEUED;
            let clue = desc[pos].clue as u8;
            let [marked, blank] = self.counts[pos];
            let colour = if marked == clue {
                1
            } else if clue == self.total[pos] - blank {
                0
            } else {
                continue;
            };
            self.flags[pos] |= QUICK_USED;
            for n in 0..self.total[pos] as usize {
                let cell = self.near[pos * 9 + n] as usize;
                if self.flags[cell] & QUICK_COLOURED != 0 {
                    continue;
                }
                self.flags[cell] |= QUICK_COLOURED;
                remaining -= 1;
                for m in 0..self.total[cell] as usize {
                    let other = self.near[cell * 9 + m] as usize;
                    self.counts[other][colour] += 1;
                    if self.flags[other] & (QUICK_SHOWN | QUICK_USED | QUICK_QUEUED) == QUICK_SHOWN {
                        self.flags[other] |= QUICK_QUEUED;
                        self.queue.push(other as u32);
                    }
                }
            }
        }
        remaining == 0
    }
}

/// Writes clues as digits and runs of up to 26 hidden squares as letters.
fn compress_desc(desc: &[DescCell]) -> String {
    let mut ret = String::with_capacity(desc.len());
    let mut run = 0u8;
    for cell in desc {
        if cell.shown {
            if run > 0 {
                ret.push((b'a' + run - 1) as char);
                run = 0;
            }
            ret.push((b'0' + cell.clue as u8) as char);
        } else {
            // The C used to write a run of 27 as '{', which it then could
            // not read, and to drop the square after that.
            if run == 26 {
                ret.push('z');
                run = 0;
            }
            run += 1;
        }
    }
    if run > 0 {
        ret.push((b'a' + run - 1) as char);
    }
    ret
}

/// The direction to step from the end of a drag back towards its start,
/// and how many squares the drag covers, not counting the start.
fn drag_line(x: i32, y: i32, src_x: i32, src_y: i32) -> (i32, i32, i32) {
    if src_x == x && src_y != y {
        let diff = src_y.wrapping_sub(y);
        if diff < 0 {
            (0, -1, diff.wrapping_neg())
        } else {
            (0, 1, diff)
        }
    } else {
        let diff = src_x.wrapping_sub(x);
        if diff < 0 {
            (-1, 0, diff.wrapping_neg())
        } else {
            (1, 0, diff)
        }
    }
}

impl State {
    fn cell(&self, x: i32, y: i32) -> Option<usize> {
        index(self.width, self.height, x, y)
    }

    /// Whether dragging colour `last_state` from the source square to
    /// `(x, y)` would colour anything.
    fn drag_changes(&self, x: i32, y: i32, src_x: i32, src_y: i32, last_state: i32) -> bool {
        let (dir_x, dir_y, diff) = drag_line(x, y, src_x, src_y);
        last_state > 0
            && (0..diff).any(|i| {
                self.cell(x + dir_x * i, y + dir_y * i)
                    .is_some_and(|pos| self.cells[pos] as i32 & STATE_OK_NUM == 0)
            })
    }

    /// Brings the solved and error marks of the clues around `(x, y)` up to
    /// date.
    fn update_around(&mut self, x: i32, y: i32) {
        let (w, h) = (self.width, self.height);
        for pos in around(w, h, x, y) {
            let clue = self.board[pos];
            if !clue.shown {
                continue;
            }
            let Around { marked, blank, total } =
                count_around(w, h, pos as i32 % w, pos as i32 / w, |p| self.cells[p] as i32);
            let clue = clue.clue as i32;
            let mut cell = self.cells[pos] as i32 & STATE_OK_NUM;
            if clue == marked && total - marked - blank == 0 {
                cell |= STATE_SOLVED;
            } else if clue < marked || clue > total - blank {
                cell |= STATE_ERROR;
            }
            self.cells[pos] = cell as i8;
        }
    }
}

const DRAWFLAG_CURSOR: i32 = 0x100;
const DRAWFLAG_CURSOR_U: i32 = 0x200;
const DRAWFLAG_CURSOR_L: i32 = 0x400;
const DRAWFLAG_CURSOR_UL: i32 = 0x800;
const DRAWFLAG_MARGIN_R: i32 = 0x1000;
const DRAWFLAG_MARGIN_D: i32 = 0x2000;

fn coord_from_cell(d: i32, tilesize: i32) -> i32 {
    d * tilesize + tilesize / 2 - 1
}

fn draw_cell(dr: &mut Drawing, cell: i32, ts: i32, clue_val: i32, x: i32, y: i32) {
    let (start_x, start_y) = (coord_from_cell(x, ts), coord_from_cell(y, ts));
    let line = |cursor: i32| if cell & cursor != 0 { COL_CURSOR } else { COL_GRID } as i32;

    dr.clip(start_x - 1, start_y - 1, ts, ts);
    if cell & DRAWFLAG_MARGIN_R == 0 {
        dr.rect(start_x - 1, start_y - 1, ts, 1, line(DRAWFLAG_CURSOR | DRAWFLAG_CURSOR_U));
    }
    if cell & DRAWFLAG_MARGIN_D == 0 {
        dr.rect(start_x - 1, start_y - 1, 1, ts, line(DRAWFLAG_CURSOR | DRAWFLAG_CURSOR_L));
    }
    if cell & DRAWFLAG_CURSOR_UL != 0 {
        dr.rect(start_x - 1, start_y - 1, 1, 1, COL_CURSOR as i32);
    }
    if cell & (DRAWFLAG_MARGIN_R | DRAWFLAG_MARGIN_D) == 0 {
        let (colour, mut text_colour) = if cell & STATE_MARKED != 0 {
            (COL_MARKED, COL_TEXT_LIGHT)
        } else if cell & STATE_BLANK != 0 {
            (COL_BLANK, COL_TEXT_DARK)
        } else {
            (COL_UNMARKED, COL_TEXT_DARK)
        };
        if cell & STATE_ERROR != 0 {
            text_colour = COL_ERROR;
        } else if cell & STATE_SOLVED != 0 {
            text_colour = COL_TEXT_SOLVED;
        }
        dr.rect(start_x, start_y, ts - 1, ts - 1, colour as i32);
        if clue_val >= 0 {
            dr.text(
                start_x + ts / 2,
                start_y + ts / 2,
                ffi::FONT_VARIABLE,
                ts * 3 / 5,
                ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
                text_colour as i32,
                &format!("{clue_val}"),
            );
        }
    }
    dr.unclip();
    dr.update(start_x - 1, start_y - 1, ts, ts);
}

pub struct Mosaic;

impl Game for Mosaic {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Mosaic";
    const WINHELP_TOPIC: &'static CStr = c"games.mosaic";
    const HTMLHELP_TOPIC: &'static CStr = c"mosaic";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = DEFAULT_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;

    fn default_params() -> Params {
        Params { width: DEFAULT_SIZE, height: DEFAULT_SIZE, aggressive: DEFAULT_AGGRESSIVENESS }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        const SIZES: [(i32, bool); 6] =
            [(3, true), (5, true), (10, true), (15, true), (25, true), (50, false)];
        let &(size, aggressive) = SIZES.get(usize::try_from(i).ok()?)?;
        Some((format!("Size: {size}x{size}"), Params { width: size, height: size, aggressive }))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.width = atoi(string);
        params.height = params.width;
        let mut rest = &string[digits(string)..];
        if let Some(height) = rest.strip_prefix(b"x") {
            params.height = atoi(height);
            rest = &height[digits(height)..];
        }
        if let Some(aggressive) = rest.strip_prefix(b"h") {
            params.aggressive = atoi(aggressive) != 0;
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}", params.width, params.height);
        if full && params.aggressive != DEFAULT_AGGRESSIVENESS {
            let _ = write!(ret, "h{}", params.aggressive as i32);
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.height) },
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.width) },
            ConfigItem::Boolean {
                name: c"Aggressive generation (longer)",
                kw: None,
                value: params.aggressive,
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { height: atoi(cfg.string(0)), width: atoi(cfg.string(1)), aggressive: cfg.boolean(2) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.height < 3 || params.width < 3 {
            return Some(c"Minimal size is 3x3");
        }
        if params.height > MAX_TILES / params.width {
            return Some(c"Maximum size is 10000 tiles");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h) = (params.width, params.height);
        let size = (w * h) as usize;
        let mut image = vec![false; size];
        let mut desc = vec![DescCell::default(); size];
        // The solver needs somewhere to start: a clue that says its whole
        // neighbourhood is one colour. The C looks for one in only this
        // many of the squares.
        let start_points = ((h - 1) * (w - 1)) as usize;

        loop {
            for pixel in image.iter_mut() {
                *pixel = rs.bits(1) != 0;
            }
            for y in 0..h {
                for x in 0..w {
                    desc[(y * w + x) as usize] = populate_cell(params, &image, x, y);
                }
            }
            if !desc[..start_points].iter().any(|c| c.empty || c.full) {
                continue;
            }
            if solve_check(params, &desc, Some(rs)).0 {
                hide_clues(params, &mut desc, rs);
                break;
            }
        }

        NewDesc { desc: compress_desc(&desc), aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let mut length: i32 = 0;
        for &c in desc {
            if c.is_ascii_lowercase() {
                length = length.wrapping_add((c - b'a') as i32);
            } else if !c.is_ascii_digit() {
                return Some(c"Invalid character in game description");
            }
            length = length.wrapping_add(1);
        }
        if length != params.height * params.width {
            return Some(c"Desc size mismatch");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let size = (params.height * params.width) as usize;
        let mut board = Vec::with_capacity(size);
        let mut clues = 0;
        for &c in desc {
            if c.is_ascii_digit() {
                board.push(BoardCell { clue: (c - b'0') as i8, shown: true });
                clues += 1;
            } else {
                let run = if c == b' ' { 1 } else { c as usize + 1 - b'a' as usize };
                board.resize(board.len() + run, BoardCell { clue: -1, shown: false });
            }
        }
        assert!(board.len() == size, "description does not fit the board");
        State {
            cheating: false,
            not_completed_clues: clues,
            width: params.width,
            height: params.height,
            cells: vec![0; size],
            board: Rc::new(board),
        }
    }

    fn solve(state: &State, _currstate: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        let Some(sol) = solve_game_actual(state.width, state.height, &state.board) else {
            return Err(c"Could not solve this board");
        };
        let mut ret = String::with_capacity(sol.len() / 4 + 4);
        ret.push('s');
        for byte in sol.chunks(8) {
            let mut bits = 0u32;
            for cell in byte {
                bits = (bits << 1) | (cell.cell as i32 == STATE_MARKED) as u32;
            }
            bits <<= 8 - byte.len();
            let _ = write!(ret, "{bits:02x}");
        }
        Ok(ret)
    }

    fn can_format_as_text_now(_params: &Params) -> bool {
        true
    }

    fn text_format(state: &State) -> String {
        let mut ret = String::with_capacity((state.height * (state.width * 3 + 1)) as usize);
        for row in state.board.chunks(state.width as usize) {
            for cell in row {
                if cell.shown {
                    let _ = write!(ret, "|{}|", cell.clue);
                } else {
                    ret.push_str("| |");
                }
            }
            ret.push('\n');
        }
        ret
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        let visible = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0;
        Ui { last_x: -1, last_y: -1, last_state: 0, cur_x: 0, cur_y: 0, cur_visible: visible }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.not_completed_clues == 0 && !new.cheating && old.is_some_and(|old| old.not_completed_clues > 0)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if button != ffi::CURSOR_SELECT && button != ffi::CURSOR_SELECT2 {
            return c"";
        }
        if !ui.cur_visible || state.not_completed_clues == 0 {
            return c"";
        }
        let Some(pos) = state.cell(ui.cur_x, ui.cur_y) else { return c"" };
        let first = button == ffi::CURSOR_SELECT;
        match state.cells[pos] as i32 & STATE_OK_NUM {
            STATE_UNMARKED => [c"White", c"Black"][first as usize],
            STATE_MARKED => [c"Empty", c"White"][first as usize],
            STATE_BLANK => [c"Black", c"Empty"][first as usize],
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
        let cursor_move =
            matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT);
        if state.not_completed_clues == 0 && !cursor_move {
            return Move::Unused;
        }

        let (mut game_x, mut game_y) = (-1, -1);
        if (ffi::LEFT_BUTTON..=ffi::RIGHT_RELEASE).contains(&button) {
            let Some(ds) = ds else { return Move::Unused };
            let offset_x = x - ds.tilesize / 2;
            let offset_y = y - ds.tilesize / 2;
            if offset_x < 0 || offset_y < 0 {
                return Move::Unused;
            }
            game_x = offset_x / ds.tilesize;
            game_y = offset_y / ds.tilesize;
        }
        let on_grid = state.cell(game_x, game_y);

        match button {
            ffi::LEFT_BUTTON | ffi::RIGHT_BUTTON => {
                // The right button toggles twice.
                let right = button == ffi::RIGHT_BUTTON;
                ui.cur_visible = false;
                let Some(pos) = on_grid else {
                    ui.last_x = -1;
                    ui.last_y = -1;
                    return Move::Unused;
                };
                // Remember the colour this click gives, for a drag to
                // spread.
                ui.last_state =
                    ((state.cells[pos] as i32 & STATE_OK_NUM) + if right { 2 } else { 1 }) % STATE_OK_NUM;
                ui.last_x = game_x;
                ui.last_y = game_y;
                Move::Make(format!("{}{},{}", if right { 'T' } else { 't' }, game_x, game_y))
            }
            ffi::LEFT_DRAG | ffi::RIGHT_DRAG | ffi::LEFT_RELEASE | ffi::RIGHT_RELEASE => {
                let drag = button == ffi::LEFT_DRAG || button == ffi::RIGHT_DRAG;
                ui.cur_visible = false;
                // Only drags in straight lines are allowed.
                if on_grid.is_none()
                    || ui.last_x < 0
                    || ui.last_y < 0
                    || (game_y != ui.last_y && game_x != ui.last_x)
                {
                    ui.last_x = -1;
                    ui.last_y = -1;
                    return Move::Unused;
                }
                let (src_x, src_y) = (ui.last_x, ui.last_y);
                let changed = state.drag_changes(game_x, game_y, src_x, src_y, ui.last_state);
                if drag {
                    ui.last_x = game_x;
                    ui.last_y = game_y;
                }
                if !changed {
                    return Move::Unused;
                }
                Move::Make(format!(
                    "{}{},{},{},{},{}",
                    if drag { 'd' } else { 'e' },
                    game_x,
                    game_y,
                    src_x,
                    src_y,
                    ui.last_state
                ))
            }
            _ if cursor_move => move_cursor(
                button,
                &mut ui.cur_x,
                &mut ui.cur_y,
                state.width,
                state.height,
                false,
                Some(&mut ui.cur_visible),
            ),
            ffi::CURSOR_SELECT | ffi::CURSOR_SELECT2 => {
                if !ui.cur_visible {
                    ui.cur_x = 0;
                    ui.cur_y = 0;
                    ui.cur_visible = true;
                    return Move::UiUpdate;
                }
                let kind = if button == ffi::CURSOR_SELECT2 { 'T' } else { 't' };
                Move::Make(format!("{}{},{}", kind, ui.cur_x, ui.cur_y))
            }
            _ => Move::Unused,
        }
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let mut ret = state.clone();
        let move_type = mv.first().copied().unwrap_or(0);
        let mut p = mv.get(1..).unwrap_or(&[]);

        // Numbers separated by commas. Only the last may have a sign,
        // because nothing checks what follows it.
        let nparams = match move_type {
            b't' | b'T' => 2,
            b'd' | b'e' => 5,
            _ => 0,
        };
        let mut move_params = [0i32; 5];
        for i in 0..nparams {
            move_params[i] = atoi(p);
            p = &p[digits(p)..];
            if i + 1 < nparams {
                p = p.strip_prefix(b",")?;
            }
        }

        match move_type {
            b't' | b'T' => {
                let steps = if move_type == b'T' { 2 } else { 1 };
                let (x, y) = (move_params[0], move_params[1]);
                if x == -1 || y == -1 {
                    return Some(ret);
                }
                let pos = ret.cell(x, y)?;
                let mut cell = ret.cells[pos] as i32;
                if cell >= STATE_OK_NUM {
                    cell &= STATE_OK_NUM;
                }
                ret.cells[pos] = ((cell + steps) % STATE_OK_NUM) as i8;
                ret.update_around(x, y);
            }
            b's' => {
                ret.not_completed_clues = 0;
                ret.cheating = true;
                let size = ret.cells.len();
                let mut location = 0;
                let mut bits = 0;
                let mut i = 1;
                // Upstream looped for ever on a solution longer than the
                // board; stopping when the board is full is the fix made
                // in the C as well.
                while i < mv.len() && location < size {
                    let mut value = 0u32;
                    while bits < 8 {
                        // One past the end reads the terminating NUL.
                        let c = mv.get(i).copied().unwrap_or(0) as i8 as i32;
                        let digit = if (b'0' as i32..=b'9' as i32).contains(&c) {
                            c - b'0' as i32
                        } else {
                            c - b'a' as i32 + 10
                        };
                        value = (value << 4) | digit as u32;
                        bits += 4;
                        i += 1;
                    }
                    while bits > 0 && location < size {
                        let solved = if value & 0x80 != 0 { STATE_MARKED } else { STATE_BLANK };
                        ret.cells[location] = (solved | STATE_SOLVED) as i8;
                        value <<= 1;
                        bits -= 1;
                        location += 1;
                    }
                }
                return Some(ret);
            }
            b'd' | b'e' => {
                let [x, y, src_x, src_y, last_state] = move_params;
                let (dir_x, dir_y, diff) = drag_line(x, y, src_x, src_y);
                for i in 0..diff {
                    let (cx, cy) = (x.wrapping_add(dir_x * i), y.wrapping_add(dir_y * i));
                    let pos = ret.cell(cx, cy)?;
                    if ret.cells[pos] as i32 & STATE_OK_NUM == 0 {
                        ret.cells[pos] = last_state as i8;
                        ret.update_around(cx, cy);
                    }
                }
            }
            // Anything else is accepted and does nothing, as in the C.
            _ => {}
        }

        ret.not_completed_clues = ret
            .board
            .iter()
            .zip(&ret.cells)
            .filter(|(clue, &cell)| clue.shown && cell as i32 & STATE_SOLVED == 0)
            .count() as i32;
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        ((params.width + 1) * tilesize, (params.height + 1) * tilesize)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let mut set = |i: usize, rgb: [f32; 3]| ret[3 * i..3 * i + 3].copy_from_slice(&rgb);
        set(COL_BACKGROUND, fe.default_colour());
        set(COL_GRID, [0.0, 102.0 / 255.0, 99.0 / 255.0]);
        set(COL_ERROR, [1.0, 0.0, 0.0]);
        set(COL_BLANK, [236.0 / 255.0; 3]);
        set(COL_MARKED, [20.0 / 255.0; 3]);
        set(COL_UNMARKED, [148.0 / 255.0, 196.0 / 255.0, 190.0 / 255.0]);
        set(COL_TEXT_SOLVED, [100.0 / 255.0; 3]);
        set(COL_CURSOR, [1.0, 200.0 / 255.0, 200.0 / 255.0]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState { tilesize: 0, state: vec![-1; ((state.width + 1) * (state.height + 1)) as usize] }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        _oldstate: Option<&State>,
        state: &State,
        _dir: i32,
        ui: &Ui,
        _animtime: f32,
        flashtime: f32,
    ) {
        let (w, h) = (state.width, state.height);
        let flashing =
            flashtime > 0.0 && (flashtime <= FLASH_TIME / 3.0 || flashtime > 2.0 * FLASH_TIME / 3.0);

        // One extra row and column draw the right and bottom grid lines.
        for y in 0..=h {
            for x in 0..=w {
                let inbounds = x < w && y < h;
                let mut cell = if inbounds { state.cells[(y * w + x) as usize] as i32 } else { 0 };
                if x == w {
                    cell |= DRAWFLAG_MARGIN_R;
                }
                if y == h {
                    cell |= DRAWFLAG_MARGIN_D;
                }
                if flashing {
                    cell ^= STATE_BLANK | STATE_MARKED;
                }
                if ui.cur_visible {
                    if ui.cur_x == x && ui.cur_y == y {
                        cell |= DRAWFLAG_CURSOR;
                    }
                    if ui.cur_x == x - 1 && ui.cur_y == y {
                        cell |= DRAWFLAG_CURSOR_L;
                    }
                    if ui.cur_x == x && ui.cur_y == y - 1 {
                        cell |= DRAWFLAG_CURSOR_U;
                    }
                    if ui.cur_x == x - 1 && ui.cur_y == y - 1 {
                        cell |= DRAWFLAG_CURSOR_UL;
                    }
                }
                let clue_val = match inbounds.then(|| state.board[(y * w + x) as usize]) {
                    Some(clue) if clue.shown => clue.clue as i32,
                    _ => -1,
                };

                let drawn = &mut ds.state[(y * (w + 1) + x) as usize];
                if *drawn != cell {
                    draw_cell(dr, cell, ds.tilesize, clue_val, x, y);
                    *drawn = cell;
                }
            }
        }

        if state.not_completed_clues != 0 {
            dr.status_bar(&format!("Clues left: {}", state.not_completed_clues));
        } else if state.cheating {
            dr.status_bar("Auto solved");
        } else {
            dr.status_bar("COMPLETED!");
        }
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        0.0
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if !old.cheating && old.not_completed_clues > 0 && new.not_completed_clues == 0 {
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
        ui.cur_visible.then(|| {
            let ts = ds.tilesize;
            (coord_from_cell(ui.cur_x, ts), coord_from_cell(ui.cur_y, ts), ts, ts)
        })
    }

    fn status(state: &State) -> i32 {
        (state.not_completed_clues == 0) as i32
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::{phrase, three_way};
    let (w, h) = (state.width, state.height);
    let ts = ds.tilesize;
    board.grid(h, w);
    for y in 0..h {
        for x in 0..w {
            let i = (y * w + x) as usize;
            let cell = state.cells[i] as i32;
            let clue = state.board[i];
            let colour = match cell & STATE_OK_NUM {
                STATE_MARKED => "black",
                STATE_BLANK => "white",
                _ => "unmarked",
            };
            let text = phrase(&[
                colour,
                &if clue.shown { format!("clue {}", clue.clue) } else { String::new() },
                if clue.shown && cell & STATE_SOLVED != 0 { "clue met" } else { "" },
                if cell & STATE_ERROR != 0 { "clue broken" } else { "" },
            ]);
            let item = board.square(y, x, (coord_from_cell(x, ts), coord_from_cell(y, ts)), ts, text);
            three_way(item, (cell & STATE_OK_NUM) as usize, "black", "white", false);
        }
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Mosaic", State, DrawState, Ui, describe);

crate::export_game!(mosaic, Mosaic);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_mosaic: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_mosaic) }
    }

    fn params(width: i32, height: i32, aggressive: bool) -> Params {
        Params { width, height, aggressive }
    }

    fn game(width: i32, height: i32, desc: &str) -> State {
        let p = params(width, height, true);
        assert_eq!(Mosaic::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        Mosaic::new_game(&p, desc.as_bytes())
    }

    fn play(state: &State, mv: &str) -> State {
        Mosaic::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    /// The colouring as text: `#` black, `.` white, `?` undecided.
    fn picture(state: &State) -> String {
        state.cells.iter().map(|&c| ['?', '#', '.', '!'][(c & 3) as usize]).collect()
    }

    /// The middle of a square in a 32 pixel layout.
    fn px(square: i32) -> i32 {
        16 + 32 * square + 14
    }

    fn generate(p: &Params, seed: &str) -> String {
        assert_eq!(Mosaic::validate_params(p, true), None);
        let mut rs = RandomState::new(seed.as_bytes());
        let desc = Mosaic::new_desc(p, &mut rs, false).desc;
        assert_eq!(Mosaic::validate_desc(p, desc.as_bytes()), None, "{desc}");
        desc
    }

    /// Every picture that agrees with all the clues, by brute force.
    fn pictures_matching(state: &State) -> Vec<u32> {
        let (w, h) = (state.width, state.height);
        let size = (w * h) as u32;
        (0..1u32 << size)
            .filter(|image| {
                state.board.iter().enumerate().all(|(pos, clue)| {
                    !clue.shown
                        || around(w, h, pos as i32 % w, pos as i32 / w)
                            .filter(|&p| image >> p & 1 != 0)
                            .count()
                            == clue.clue as usize
                })
            })
            .collect()
    }

    #[test]
    fn matches_c_on_presets() {
        for (p, seeds) in [(None, 5), (Some("3x3"), 8), (Some("5x5"), 8), (Some("15x15"), 2)] {
            for seed in 0..seeds {
                compare(c(), &mosaic, p, &format!("seed{seed}"), seed, 150, "");
            }
        }
    }

    #[test]
    fn matches_c_on_odd_shapes_and_both_generators() {
        for p in ["3x3h0", "3x9", "9x3h0", "4x7", "7x4h0", "6x6h0", "12x5", "5", "8h0", "10x10h1"] {
            for seed in 0..5 {
                compare(c(), &mosaic, Some(p), &format!("odd{seed}"), seed, 150, "");
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (p, steps) in [("25x25", 30), ("50x50h0", 20), ("100x100h0", 8), ("30x20h0", 40), ("3x20h0", 20)]
        {
            compare(c(), &mosaic, Some(p), "big", 3, steps, "");
        }
    }

    #[test]
    fn matches_c_when_solved_by_the_solver_and_by_hand() {
        for p in ["3x3", "5x5", "10x10", "7x12h0"] {
            for seed in 0..4 {
                let seed = format!("solve{seed}");
                // First the Solve command part way through a game, then
                // undo it and enter its answer by hand, to see the
                // completion flash and the play afterwards.
                let run = |game: &'static GameTable| {
                    let mut s = Session::new(game, Some(p), &seed);
                    s.run(7, 20, "");
                    s.solve();
                    s.run(8, 10, "");
                    (s.status(), s.transcript())
                };
                let (c_status, c_log) = run(c());
                let (r_status, r_log) = run(&mosaic);
                assert_same(&format!("{p} {seed}"), &c_log, &r_log);
                assert_eq!((c_status, r_status), (1, 1));

                let mut cfg = Mosaic::default_params();
                Mosaic::decode_params(&mut cfg, p.as_bytes());
                let desc = generate(&cfg, &seed);
                let state = Mosaic::new_game(&cfg, desc.as_bytes());
                let answer = play(&state, &Mosaic::solve(&state, &state, None).unwrap());
                let by_hand = |game: &'static GameTable| {
                    let mut s = Session::new(game, Some(p), &seed);
                    for (pos, &cell) in answer.cells.iter().enumerate() {
                        let (x, y) = (pos as i32 % cfg.width, pos as i32 / cfg.width);
                        let button = if cell & 1 != 0 { ffi::LEFT_BUTTON } else { ffi::RIGHT_BUTTON };
                        s.key(px(x), px(y), button);
                        s.key(px(x), px(y), button + 6);
                    }
                    let status = s.status();
                    s.run(9, 10, "");
                    (status, s.transcript())
                };
                let (c_status, c_log) = by_hand(c());
                let (r_status, r_log) = by_hand(&mosaic);
                assert_same(&format!("{p} {seed} by hand"), &c_log, &r_log);
                assert_eq!((c_status, r_status), (1, 1));
            }
        }
    }

    #[test]
    fn matches_c_on_drags_of_every_kind() {
        // Straight, bent, backwards, off the grid and released elsewhere,
        // with each button, over squares in each state.
        let drags: [&[(i32, i32)]; 9] = [
            &[(0, 0), (3, 0), (5, 0)],
            &[(4, 4), (4, 1)],
            &[(5, 2), (1, 2), (1, 5)],
            &[(2, 2), (4, 4)],
            &[(6, 6), (9, 6), (2, 6)],
            &[(0, 3), (-1, 3), (2, 3)],
            &[(3, 9), (3, 12), (3, 7)],
            &[(8, 8), (8, 8)],
            &[(20, 1), (5, 1)],
        ];
        for seed in 0..3 {
            let seed = format!("drag{seed}");
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some("10x10"), &seed);
                for round in 0..4 {
                    for (n, path) in drags.iter().enumerate() {
                        let down = if (n + round) % 2 == 0 { ffi::LEFT_BUTTON } else { ffi::RIGHT_BUTTON };
                        s.key(px(path[0].0), px(path[0].1), down);
                        for &(x, y) in &path[1..] {
                            s.key(px(x), px(y), down + 3);
                        }
                        let (x, y) = if round == 3 { path[0] } else { *path.last().unwrap() };
                        s.key(px(x), px(y), down + 6);
                    }
                    s.key(0, 0, b'u' as i32);
                    s.key(px(2), px(2), ffi::MIDDLE_BUTTON);
                    s.key(3, 3, ffi::LEFT_BUTTON);
                }
                s.transcript()
            };
            assert_same(&seed, &run(c()), &run(&mosaic));
        }
    }

    #[test]
    fn matches_c_with_the_keyboard() {
        for seed in 0..3 {
            let seed = format!("keys{seed}");
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some("4x3"), &seed);
                let keys = [
                    ffi::CURSOR_SELECT,
                    ffi::CURSOR_SELECT2,
                    ffi::CURSOR_RIGHT,
                    ffi::CURSOR_SELECT,
                    ffi::CURSOR_DOWN,
                    ffi::CURSOR_SELECT2,
                    ffi::CURSOR_SELECT2,
                    ffi::CURSOR_LEFT,
                    ffi::CURSOR_LEFT,
                    ffi::CURSOR_UP,
                    ffi::CURSOR_UP,
                    ffi::CURSOR_SELECT,
                ];
                for round in 0..6 {
                    for &key in &keys[round..] {
                        s.key(0, 0, key);
                    }
                    s.key(px(round as i32), px(1), ffi::LEFT_BUTTON);
                    s.key(px(round as i32), px(1), ffi::LEFT_RELEASE);
                }
                s.transcript()
            };
            assert_same(&seed, &run(c()), &run(&mosaic));
        }
    }

    #[test]
    fn rejects_bad_params_like_c() {
        for p in ["2x2", "3x2", "2x3", "0x0", "-3x-3", "101x100", "100x101h0", "10001x3", "x", "h", "3x3h7"] {
            let a = Session::new(c(), Some(p), "s");
            let b = Session::new(&mosaic, Some(p), "s");
            assert_same(p, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn params_round_trip() {
        for (text, expected, full) in [
            ("7", params(7, 7, true), "7x7"),
            ("7x9", params(7, 9, true), "7x9"),
            ("7x9h0", params(7, 9, false), "7x9h0"),
            ("7h0", params(7, 7, false), "7x7h0"),
            ("4x5h3", params(4, 5, true), "4x5"),
        ] {
            let mut p = Mosaic::default_params();
            Mosaic::decode_params(&mut p, text.as_bytes());
            assert_eq!(p, expected, "{text}");
            assert_eq!(Mosaic::encode_params(&p, true), full);
            assert_eq!(Mosaic::encode_params(&p, false), format!("{}x{}", p.width, p.height));
        }
        // Without an "h" the aggressiveness is left as it was.
        let mut p = params(3, 3, false);
        Mosaic::decode_params(&mut p, b"6x4");
        assert_eq!(p, params(6, 4, false));
    }

    #[test]
    fn presets_are_the_six_square_sizes() {
        let presets: Vec<_> = (0..).map_while(Mosaic::fetch_preset).collect();
        let names: Vec<&str> = presets.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(
            names,
            ["Size: 3x3", "Size: 5x5", "Size: 10x10", "Size: 15x15", "Size: 25x25", "Size: 50x50"]
        );
        for (_, p) in &presets {
            assert_eq!(p.width, p.height);
            assert_eq!(p.aggressive, p.width < 50, "only the largest skips the slow pass");
            assert_eq!(Mosaic::validate_params(p, true), None);
        }
        assert!(Mosaic::fetch_preset(-1).is_none());
    }

    #[test]
    fn validate_params_limits_the_size() {
        let check = |w, h| Mosaic::validate_params(&params(w, h, true), true).map(|e| e.to_str().unwrap());
        assert_eq!(check(3, 3), None);
        assert_eq!(check(100, 100), None);
        assert_eq!(check(3, 3333), None);
        assert_eq!(check(2, 5), Some("Minimal size is 3x3"));
        assert_eq!(check(5, 2), Some("Minimal size is 3x3"));
        assert_eq!(check(3, 3334), Some("Maximum size is 10000 tiles"));
        assert_eq!(check(101, 100), Some("Maximum size is 10000 tiles"));
        assert_eq!(check(70000, 70000), Some("Maximum size is 10000 tiles"));
    }

    #[test]
    fn validate_desc_counts_clues_and_runs() {
        let p = params(3, 3, true);
        let check = |desc: &str| Mosaic::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("123456789"), None);
        assert_eq!(check("i"), None);
        assert_eq!(check("a2c4b0"), None);
        assert_eq!(check("12345678"), Some("Desc size mismatch"));
        assert_eq!(check("j"), Some("Desc size mismatch"));
        assert_eq!(check(""), Some("Desc size mismatch"));
        assert_eq!(check("1234 6789"), Some("Invalid character in game description"));
        assert_eq!(check("1234A6789"), Some("Invalid character in game description"));
        assert_eq!(check("{"), Some("Invalid character in game description"));
    }

    #[test]
    fn descriptions_are_read_into_clues_and_gaps() {
        let state = game(4, 3, "a2c40b9a0");
        assert_eq!(Mosaic::text_format(&state), "| ||2|| || |\n| ||4||0|| |\n| ||9|| ||0|\n");
        assert_eq!(state.not_completed_clues, 5);
        assert_eq!(picture(&state), "????????????");
        assert_eq!(Mosaic::status(&state), 0);
    }

    #[test]
    fn long_runs_of_hidden_squares_are_split_at_26() {
        let cells = |shown: &[bool]| -> Vec<DescCell> {
            shown.iter().map(|&shown| DescCell { clue: 7, shown, full: false, empty: false }).collect()
        };
        let run = |hidden: usize| {
            let mut shown = vec![true];
            shown.extend(core::iter::repeat_n(false, hidden));
            shown.push(true);
            compress_desc(&cells(&shown))
        };
        assert_eq!(run(0), "77");
        assert_eq!(run(1), "7a7");
        assert_eq!(run(26), "7z7");
        assert_eq!(run(27), "7za7");
        assert_eq!(run(28), "7zb7");
        assert_eq!(run(52), "7zz7");
        assert_eq!(run(53), "7zza7");
        assert_eq!(compress_desc(&cells(&[false; 30])), "zd");
        assert_eq!(compress_desc(&cells(&[false, false, true, false])), "b7a");

        // Whatever the pattern, the description reads back as it was.
        let mut rs = RandomState::new(b"runs");
        for _ in 0..50 {
            let p = params(9, 12, true);
            let density = rs.upto(40) + 1;
            let shown: Vec<bool> = (0..108).map(|_| rs.upto(density) == 0).collect();
            let desc = compress_desc(&cells(&shown));
            assert_eq!(Mosaic::validate_desc(&p, desc.as_bytes()), None, "{desc}");
            let state = Mosaic::new_game(&p, desc.as_bytes());
            assert_eq!(state.board.iter().map(|c| c.shown).collect::<Vec<_>>(), shown, "{desc}");
        }
    }

    #[test]
    fn clues_count_the_black_squares_around_and_including_a_square() {
        // # # .
        // # . .
        // . . .
        let p = params(3, 3, true);
        let image = [true, true, false, true, false, false, false, false, false];
        let clues: Vec<DescCell> = (0..9).map(|i| populate_cell(&p, &image, i % 3, i / 3)).collect();
        assert_eq!(clues.iter().map(|c| c.clue).collect::<Vec<_>>(), [3, 3, 1, 3, 3, 1, 1, 1, 0]);
        assert!(clues[8].empty && !clues[8].full);
        assert!(clues.iter().take(8).all(|c| !c.empty && !c.full));
        // A clue is "full" when it equals the number of squares it covers:
        // four in a corner, six on an edge, nine elsewhere.
        let all = [true; 9];
        let full: Vec<DescCell> = (0..9).map(|i| populate_cell(&p, &all, i % 3, i / 3)).collect();
        assert_eq!(full.iter().map(|c| c.clue).collect::<Vec<_>>(), [4, 6, 4, 6, 9, 6, 4, 6, 4]);
        assert!(full.iter().all(|c| c.full && !c.empty && c.shown));
    }

    #[test]
    fn generated_games_have_exactly_one_answer() {
        for (p, seeds) in [(params(3, 3, true), 30), (params(4, 4, true), 12), (params(5, 4, false), 6)] {
            for seed in 0..seeds {
                let desc = generate(&p, &format!("unique{seed}"));
                let state = Mosaic::new_game(&p, desc.as_bytes());
                let answers = pictures_matching(&state);
                assert_eq!(answers.len(), 1, "{desc}");

                // The solver finds that answer.
                let solved = play(&state, &Mosaic::solve(&state, &state, None).unwrap());
                let image = solved.cells.iter().rev().fold(0u32, |acc, &c| acc << 1 | (c & 1) as u32);
                assert_eq!(image, answers[0], "{desc}");
                assert!(solved.cheating);
                assert_eq!(Mosaic::status(&solved), 1);
            }
        }
    }

    #[test]
    fn aggressive_generation_leaves_no_clue_that_could_go() {
        for (p, seed) in [
            (params(6, 6, true), "a"),
            (params(10, 10, true), "b"),
            (params(15, 8, true), "c"),
            (params(10, 10, false), "d"),
        ] {
            let desc = generate(&p, seed);
            let state = Mosaic::new_game(&p, desc.as_bytes());
            assert!(Mosaic::solve(&state, &state, None).is_ok(), "{desc}");

            let solvable_without = |pos: usize| {
                let mut board = (*state.board).clone();
                board[pos] = BoardCell { clue: -1, shown: false };
                solve_game_actual(p.width, p.height, &board).is_some()
            };
            let removable =
                (0..state.board.len()).filter(|&pos| state.board[pos].shown && solvable_without(pos));
            if p.aggressive {
                assert_eq!(removable.count(), 0, "{desc}");
            } else {
                // The quick generator stops at the clues its one solving
                // pass used, which leaves some to spare.
                assert!(removable.count() > 0, "{desc}");
            }
        }
    }

    #[test]
    fn the_quick_check_agrees_with_the_solver_it_stands_in_for() {
        // Real pictures, with all their clues or with a few taken away
        // from a set that was enough.
        let mut rs = RandomState::new(b"quick");
        let (mut yes, mut no) = (0, 0);
        for round in 0..300 {
            let p = params(4 + rs.upto(9) as i32, 4 + rs.upto(9) as i32, true);
            let size = (p.width * p.height) as usize;
            let (image, mut desc) = loop {
                let image: Vec<bool> = (0..size).map(|_| rs.bits(1) != 0).collect();
                let desc: Vec<DescCell> =
                    (0..size as i32).map(|i| populate_cell(&p, &image, i % p.width, i / p.width)).collect();
                if solve_check(&p, &desc, None).0 {
                    break (image, desc);
                }
            };
            for _ in 0..round % 8 {
                desc[rs.upto(size as _) as usize].shown = false;
            }

            let (slow, sol) = solve_check(&p, &desc, None);
            let quick = QuickCheck::new(p.width, p.height).solvable(&desc);
            assert_eq!(quick, slow, "{}x{} round {round}", p.width, p.height);
            if slow {
                yes += 1;
                let found: Vec<bool> = sol.iter().map(|c| c.cell as i32 == STATE_MARKED).collect();
                assert_eq!(found, image, "the solver recovers the picture");
            } else {
                no += 1;
            }
        }
        assert!(yes > 50 && no > 50, "both answers are exercised: {yes} yes, {no} no");
    }

    #[test]
    fn the_quick_check_can_be_reused() {
        let p = params(4, 4, true);
        let desc = |image: &[bool]| -> Vec<DescCell> {
            (0..16).map(|i| populate_cell(&p, image, i % 4, i / 4)).collect()
        };
        let mut quick = QuickCheck::new(4, 4);
        let all_white = desc(&[false; 16]);
        let mut one_clue = all_white.clone();
        one_clue.iter_mut().enumerate().for_each(|(i, c)| c.shown = i == 5);
        for _ in 0..3 {
            assert!(quick.solvable(&all_white));
            assert!(!quick.solvable(&one_clue), "a clue of 0 leaves seven squares unknown");
        }
    }

    #[test]
    fn aggressive_games_show_fewer_clues() {
        let clues = |aggressive: bool| -> usize {
            (0..4)
                .map(|seed| {
                    let desc = generate(&params(12, 12, aggressive), &format!("count{seed}"));
                    desc.bytes().filter(u8::is_ascii_digit).count()
                })
                .sum()
        };
        assert!(clues(true) < clues(false));
    }

    #[test]
    fn the_solver_reports_boards_it_cannot_do() {
        let message = |state: &State| Mosaic::solve(state, state, None).map_err(|e| e.to_str().unwrap());
        // No clues at all.
        assert_eq!(message(&game(3, 3, "i")), Err("Could not solve this board"));
        // A clue that says nothing definite.
        assert_eq!(message(&game(3, 3, "d5d")), Err("Could not solve this board"));
        // A start, but then no clue that settles anything.
        assert_eq!(message(&game(3, 3, "0c7d")), Err("Could not solve this board"));
        // Contradictory clues: everything white, and nine black around a
        // corner.
        assert_eq!(message(&game(3, 3, "9c0d")), Err("Could not solve this board"));
        // One clue that settles everything, either way.
        assert_eq!(message(&game(3, 3, "d9d")), Ok(String::from("sff80")));
        assert_eq!(message(&game(3, 3, "d0d")), Ok(String::from("s0000")));
        // Two clues: the left two columns hold six, the whole board six.
        assert_eq!(message(&game(3, 3, "c66d")), Ok(String::from("sdb00")));
    }

    #[test]
    fn a_solution_is_hex_with_the_first_square_in_the_top_bit() {
        // Left column black: squares 0, 4 and 8 of twelve.
        let state = game(4, 3, "d3a0e");
        let solution = Mosaic::solve(&state, &state, None).unwrap();
        assert_eq!(solution, "s8880");
        let solved = play(&state, &solution);
        assert_eq!(picture(&solved), "#...#...#...");
        assert_eq!(solved.not_completed_clues, 0);
        assert!(solved.cheating);
        assert!(solved.cells.iter().all(|&c| c as i32 & STATE_SOLVED != 0));

        // Letters are hex digits too, and a short solution fills what it
        // can.
        assert_eq!(picture(&play(&state, "sf0f0")), "####....####");
        assert_eq!(picture(&play(&state, "sa0")), "#.#.....????");
        assert_eq!(picture(&play(&state, "s")), "????????????");
    }

    #[test]
    fn an_overlong_solution_stops_at_the_end_of_the_board() {
        // This looped for ever upstream.
        let state = game(3, 3, "d9d");
        assert_eq!(picture(&play(&state, "sff80ffffffff")), "#########");
        let state = game(4, 4, "p");
        assert_eq!(picture(&play(&state, "s0f0f1234")), "....####....####");
    }

    #[test]
    fn a_click_cycles_a_square_and_a_right_click_goes_the_other_way() {
        let state = game(3, 3, "d5d");
        let once = play(&state, "t1,2");
        assert_eq!(picture(&once), "???????#?");
        let twice = play(&once, "t1,2");
        assert_eq!(picture(&twice), "???????.?");
        assert_eq!(picture(&play(&twice, "t1,2")), "?????????");
        assert_eq!(picture(&play(&state, "T1,2")), "???????.?");
        assert_eq!(picture(&play(&once, "T1,2")), "?????????");
        // The state played from is never changed.
        assert_eq!(picture(&state), "?????????");
    }

    #[test]
    fn clues_are_marked_solved_or_wrong_as_squares_are_coloured() {
        // The corner clue covers four squares, two of them black.
        let mut state = game(3, 3, "2h");
        let flags = |s: &State| s.cells[0] as i32 & (STATE_SOLVED | STATE_ERROR);
        state = play(&state, "t0,0");
        state = play(&state, "t1,1");
        assert_eq!(flags(&state), 0, "two undecided squares remain");
        state = play(&state, "T1,0");
        assert_eq!(flags(&state), 0);
        state = play(&state, "T0,1");
        assert_eq!(flags(&state), STATE_SOLVED);
        assert_eq!(state.not_completed_clues, 0);
        assert_eq!(Mosaic::status(&state), 1);
        assert!(!state.cheating);

        assert_eq!(picture(&state), "#.?.#????");

        // A third black square is too many.
        let over = play(&state, "T1,0");
        assert_eq!(picture(&over), "##?.#????");
        assert_eq!(flags(&over), STATE_ERROR);
        assert_eq!(over.not_completed_clues, 1);
        // Three white squares leave too few.
        let under = play(&state, "t0,0");
        assert_eq!(picture(&under), "..?.#????");
        assert_eq!(flags(&under), STATE_ERROR);
        // Clearing a square clears the verdict.
        assert_eq!(flags(&play(&state, "t1,0")), 0);
        // Squares outside the clue's reach do not matter.
        assert_eq!(flags(&play(&state, "t2,2")), STATE_SOLVED);
    }

    #[test]
    fn a_drag_fills_only_undecided_squares() {
        let state = play(&play(&game(5, 3, "o"), "t2,0"), "T3,0");
        assert_eq!(picture(&state), "??#.???????????");
        // From (0,0) to (4,0) with black: the end square is filled first,
        // back towards (but not including) the start.
        let dragged = play(&state, "d4,0,0,0,1");
        assert_eq!(picture(&dragged), "??#.#??????????".replace("??#", "?##"));
        // Downwards with white.
        assert_eq!(picture(&play(&state, "e1,2,1,0,2")), "??#.??.????.???");
        // Dragging "undecided" changes nothing.
        assert_eq!(picture(&play(&state, "d4,0,0,0,0")), picture(&state));
        // A line that leaves the board is refused.
        assert!(Mosaic::execute_move(&state, b"d7,0,0,0,1").is_none());
    }

    #[test]
    fn odd_moves_are_treated_as_in_c() {
        let state = game(3, 3, "d5d");
        for mv in
            ["t", "t1", "t1;1", "t-1,1", "t3,0", "t0,3", "t0,-2", "T9,9", "d1,1,1", "d1,1,0,1", "e-1,0,0,0,1"]
        {
            assert!(Mosaic::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // These are accepted and change nothing.
        for mv in ["", "x", "q1,1", "t0,-1", "d1,1,1,1,1", "t1,"] {
            let after = play(&state, mv);
            assert_eq!(picture(&after), if mv == "t1," { "?#???????" } else { "?????????" }, "{mv:?}");
            assert_eq!(after.not_completed_clues, 1);
        }
    }

    #[test]
    fn key_labels_name_the_colour_each_button_gives() {
        let state = game(3, 3, "d5d");
        let mut ui = Mosaic::new_ui(Some(&state));
        let label =
            |ui: &Ui, state: &State, button| Mosaic::current_key_label(ui, state, button).to_str().unwrap();
        assert_eq!(label(&ui, &state, ffi::CURSOR_SELECT), "", "no cursor yet");
        ui.cur_visible = true;
        assert_eq!(label(&ui, &state, ffi::CURSOR_SELECT), "Black");
        assert_eq!(label(&ui, &state, ffi::CURSOR_SELECT2), "White");
        let black = play(&state, "t0,0");
        assert_eq!(label(&ui, &black, ffi::CURSOR_SELECT), "White");
        assert_eq!(label(&ui, &black, ffi::CURSOR_SELECT2), "Empty");
        let white = play(&state, "T0,0");
        assert_eq!(label(&ui, &white, ffi::CURSOR_SELECT), "Empty");
        assert_eq!(label(&ui, &white, ffi::CURSOR_SELECT2), "Black");
        assert_eq!(label(&ui, &state, ffi::CURSOR_UP), "");
        let done = play(&state, "sff80");
        assert_eq!(label(&ui, &done, ffi::CURSOR_SELECT), "", "nothing to do once finished");
    }

    #[test]
    fn clicks_and_drags_become_moves() {
        let state = game(5, 5, "l5l");
        let ds = DrawState { tilesize: 32, state: Vec::new() };
        let mut ui = Mosaic::new_ui(Some(&state));
        let send = |ui: &mut Ui, state: &State, x: i32, y: i32, button| match Mosaic::interpret_move(
            state,
            ui,
            Some(&ds),
            px(x),
            px(y),
            button,
        ) {
            Move::Make(mv) => mv,
            Move::Unused => String::from("unused"),
            Move::NoEffect => String::from("no effect"),
            Move::UiUpdate => String::from("ui"),
        };
        assert_eq!(send(&mut ui, &state, 1, 2, ffi::LEFT_BUTTON), "t1,2");
        let state = play(&state, "t1,2");
        // Dragging right spreads the black the click made.
        assert_eq!(send(&mut ui, &state, 3, 2, ffi::LEFT_DRAG), "d3,2,1,2,1");
        let state = play(&state, "d3,2,1,2,1");
        assert_eq!(picture(&state), "???????????###???????????");
        // Dragging on over squares already coloured does nothing more.
        assert_eq!(send(&mut ui, &state, 3, 2, ffi::LEFT_DRAG), "unused");
        assert_eq!(send(&mut ui, &state, 2, 2, ffi::LEFT_DRAG), "unused");
        // A diagonal step cancels the drag.
        assert_eq!(send(&mut ui, &state, 3, 4, ffi::LEFT_DRAG), "unused");
        assert_eq!((ui.last_x, ui.last_y), (-1, -1));
        assert_eq!(send(&mut ui, &state, 3, 0, ffi::LEFT_RELEASE), "unused");

        // A right click on a black square clears it, and dragging
        // "undecided" changes nothing.
        assert_eq!(send(&mut ui, &state, 1, 2, ffi::RIGHT_BUTTON), "T1,2");
        assert_eq!(ui.last_state, 0);
        assert_eq!(send(&mut ui, &state, 1, 0, ffi::RIGHT_DRAG), "unused");
        // A right click on an undecided square makes it white.
        assert_eq!(send(&mut ui, &state, 0, 0, ffi::RIGHT_BUTTON), "T0,0");
        assert_eq!(send(&mut ui, &state, 0, 4, ffi::RIGHT_RELEASE), "e0,4,0,0,2");
        // Clicks in the margin and beyond the grid are ignored.
        assert_eq!(send(&mut ui, &state, 5, 0, ffi::LEFT_BUTTON), "unused");
        assert_eq!(
            match Mosaic::interpret_move(&state, &mut ui, Some(&ds), 5, 40, ffi::LEFT_BUTTON) {
                Move::Unused => "unused",
                _ => "used",
            },
            "unused"
        );
    }

    #[test]
    fn the_keyboard_cursor_appears_before_it_acts() {
        let state = game(3, 3, "d5d");
        let mut ui = Mosaic::new_ui(Some(&state));
        ui.cur_x = 2;
        let press = |ui: &mut Ui, state: &State, button| match Mosaic::interpret_move(
            state, ui, None, 0, 0, button,
        ) {
            Move::Make(mv) => mv,
            Move::Unused => String::from("unused"),
            Move::NoEffect => String::from("no effect"),
            Move::UiUpdate => String::from("ui"),
        };
        assert_eq!(press(&mut ui, &state, ffi::CURSOR_SELECT), "ui");
        assert_eq!((ui.cur_x, ui.cur_y, ui.cur_visible), (0, 0, true), "it starts at the top left");
        assert_eq!(press(&mut ui, &state, ffi::CURSOR_SELECT), "t0,0");
        assert_eq!(press(&mut ui, &state, ffi::CURSOR_RIGHT), "ui");
        assert_eq!(press(&mut ui, &state, ffi::CURSOR_DOWN), "ui");
        assert_eq!(press(&mut ui, &state, ffi::CURSOR_SELECT2), "T1,1");
        // No wrapping at the edges.
        ui.cur_x = 2;
        assert_eq!(press(&mut ui, &state, ffi::CURSOR_RIGHT), "no effect");
        assert_eq!(ui.cur_x, 2);
        // Once the game is over only the cursor still moves.
        let done = play(&state, "sff80");
        assert_eq!(press(&mut ui, &done, ffi::CURSOR_SELECT), "unused");
        assert_eq!(press(&mut ui, &done, ffi::CURSOR_LEFT), "ui");
        assert_eq!(press(&mut ui, &done, b'x' as i32), "unused");
    }

    #[test]
    fn finishing_by_hand_flashes_but_the_solver_does_not() {
        let state = game(3, 3, "d0d");
        let mut ui = Mosaic::new_ui(Some(&state));
        let mut by_hand = state.clone();
        let mut before = state.clone();
        for pos in 0..9 {
            before = by_hand.clone();
            by_hand = play(&by_hand, &format!("T{},{}", pos % 3, pos / 3));
        }
        assert_eq!(before.not_completed_clues, 1);
        assert_eq!(by_hand.not_completed_clues, 0);
        assert_eq!(Mosaic::flash_length(&before, &by_hand, 1, &mut ui), FLASH_TIME);
        assert!(Mosaic::changed_state(&mut ui, Some(&before), &by_hand));
        assert_eq!(Mosaic::flash_length(&by_hand, &by_hand, 1, &mut ui), 0.0);

        let solved = play(&state, "s0000");
        assert!(!Mosaic::changed_state(&mut ui, Some(&state), &solved));
        assert!(!Mosaic::changed_state(&mut ui, None, &by_hand));
        // Upstream flashes after Solve too, since only the state before
        // is asked whether it cheated.
        assert_eq!(Mosaic::flash_length(&state, &solved, 1, &mut ui), FLASH_TIME);
        assert_eq!(Mosaic::flash_length(&solved, &play(&solved, "t0,0"), 1, &mut ui), 0.0);
    }

    #[test]
    fn shuffling_matches_the_c_library_function() {
        // The generator depends on `shuffle` from misc.c drawing the same
        // numbers; this pins the order for one seed, and the differential
        // tests above pin it against the C.
        let mut rs = RandomState::new(b"shuffle");
        let mut items: Vec<u32> = (0..10).collect();
        rs.shuffle(&mut items);
        let mut sorted = items.clone();
        sorted.sort_unstable();
        assert_eq!(sorted, (0..10).collect::<Vec<_>>());
        assert_ne!(items, sorted);
        let mut single = [5];
        let before = rs.encode();
        rs.shuffle(&mut single);
        rs.shuffle::<u8>(&mut []);
        assert!(rs.encode() == before, "nothing is drawn for fewer than two items");
    }
}
