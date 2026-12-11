//! Flood: make the whole grid one colour by repeatedly flood-filling from
//! the top left corner, in as few moves as possible.
//!
//! Ported from `flood.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

const COL_BACKGROUND: usize = 0;
const COL_SEPARATOR: usize = 1;
const COL_1: usize = 2;
const COL_HIGHLIGHT: usize = 12;
const COL_LOWLIGHT: usize = 13;
const NCOLOURS: usize = 14;

/// The square the flood fill starts from.
const FILLX: i32 = 0;
const FILLY: i32 = 0;

/// Upper limit on the number of colours, from the number of RGB values in
/// the palette.
const MAXCOLOURS: i32 = 10;

/// How many moves ahead the solver looks. Upstream found three noticeably
/// better than two, and four only negligibly better than three.
const RECURSION_DEPTH: usize = 3;

const PREFERRED_TILE_SIZE: i32 = 32;
const VICTORY_FLASH_FRAME: f32 = 0.03;
const DEFEAT_FLASH_FRAME: f32 = 0.10;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub w: i32,
    pub h: i32,
    pub colours: i32,
    /// Extra moves allowed beyond what the solver needed.
    pub leniency: i32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    w: i32,
    h: i32,
    colours: i32,
    moves: i32,
    movelimit: i32,
    complete: bool,
    grid: Vec<u8>,
    cheated: bool,
    /// The solver's remaining path, while the player is still on it.
    soln: Option<Rc<Vec<u8>>>,
    solnpos: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Flash {
    Victory,
    Defeat,
}

pub struct Ui {
    cursor_visible: bool,
    cx: i32,
    cy: i32,
    flash_type: Flash,
    /// Whether a fill is shown spreading from the corner: only when the
    /// app has asked (`APP_EXTRAS_ON`).
    extras: bool,
}

pub struct DrawState {
    started: bool,
    tilesize: i32,
    grid: Vec<i32>,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize / 2
    }
    fn sep_width(&self) -> i32 {
        self.tilesize / 32
    }
    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }
    fn tile_at(&self, x: i32) -> i32 {
        (x - self.border() + self.tilesize) / self.tilesize - 1
    }
}

const PRESETS: [(Params, &str); 7] = [
    // Default 12x12 size, three difficulty levels.
    (Params { w: 12, h: 12, colours: 6, leniency: 5 }, "12x12 Easy"),
    (Params { w: 12, h: 12, colours: 6, leniency: 2 }, "12x12 Medium"),
    (Params { w: 12, h: 12, colours: 6, leniency: 0 }, "12x12 Hard"),
    // Larger puzzles, leaving off Easy.
    (Params { w: 16, h: 16, colours: 6, leniency: 2 }, "16x16 Medium"),
    (Params { w: 16, h: 16, colours: 6, leniency: 0 }, "16x16 Hard"),
    // A couple of different colour counts.
    (Params { w: 12, h: 12, colours: 3, leniency: 0 }, "12x12, 3 colours"),
    (Params { w: 12, h: 12, colours: 4, leniency: 0 }, "12x12, 4 colours"),
];

/// Working space for the breadth-first searches.
struct Scratch {
    queue: [Vec<i32>; 2],
    dist: Vec<i32>,
}

impl Scratch {
    fn new(wh: usize) -> Scratch {
        Scratch { queue: [vec![0; wh], vec![0; wh]], dist: vec![0; wh] }
    }
}

/// The four neighbours of `pos` that are on the grid.
fn neighbours(w: i32, h: i32, pos: i32) -> impl Iterator<Item = usize> {
    let (x, y) = (pos % w, pos / w);
    [(1, 0), (0, 1), (-1, 0), (0, -1)].into_iter().filter_map(move |(dx, dy)| {
        let (x1, y1) = (x + dx, y + dy);
        (0 <= x1 && x1 < w && 0 <= y1 && y1 < h).then_some((y1 * w + x1) as usize)
    })
}

/// What `search` found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Reach {
    /// One more than the number of fills needed to reach the most distant
    /// squares.
    dist: i32,
    /// How many squares are that far away.
    number: i32,
    /// How many squares are in the controlled region already.
    control: i32,
}

/// Searches a grid for the most distant squares from the fill point.
fn search(w: i32, h: i32, grid: &[u8], x0: i32, y0: i32, scratch: &mut Scratch) -> Reach {
    let wh = (w * h) as usize;
    let start = y0 * w + x0;

    scratch.dist[..wh].fill(-1);
    scratch.queue[0][0] = start;
    scratch.queue[1][0] = start;
    scratch.dist[start as usize] = 0;
    let mut currdist = 0;
    let mut qcurr = 0;
    let mut qtail = 0;
    let mut qhead = 1;
    let mut qnext = 1;
    let mut remaining = wh - 1;
    let mut control = 0;

    loop {
        if qtail == qhead {
            // Switch queues.
            if currdist == 0 {
                control = qhead;
            }
            currdist += 1;
            qcurr ^= 1;
            qhead = qnext;
            qtail = 0;
            qnext = 0;
        } else if remaining == 0 && qnext == 0 {
            break;
        } else {
            let pos = scratch.queue[qcurr][qtail];
            qtail += 1;
            for pos1 in neighbours(w, h, pos) {
                let here = scratch.dist[pos as usize];
                let same = grid[pos1] == grid[pos as usize];
                if scratch.dist[pos1] == -1 && ((same && here == currdist) || (!same && here == currdist - 1))
                {
                    scratch.queue[qcurr][qhead] = pos1 as i32;
                    qhead += 1;
                    scratch.queue[qcurr ^ 1][qnext] = pos1 as i32;
                    qnext += 1;
                    scratch.dist[pos1] = currdist;
                    remaining -= 1;
                }
            }
        }
    }

    if currdist == 0 {
        control = qhead;
    }
    Reach { dist: currdist, number: qhead as i32, control: control as i32 }
}

/// Enacts a flood-fill move on a grid.
fn fill(w: i32, h: i32, grid: &mut [u8], x0: i32, y0: i32, newcolour: u8, queue: &mut [i32]) {
    let start = y0 * w + x0;
    let oldcolour = grid[start as usize];
    assert!(oldcolour != newcolour);
    grid[start as usize] = newcolour;
    queue[0] = start;
    let mut qtail = 0;
    let mut qhead = 1;

    while qtail < qhead {
        let pos = queue[qtail];
        qtail += 1;
        for pos1 in neighbours(w, h, pos) {
            if grid[pos1] == oldcolour {
                grid[pos1] = newcolour;
                queue[qhead] = pos1 as i32;
                qhead += 1;
            }
        }
    }
}

/// Whether the grid is all one colour.
/// The longest a fill takes to spread, however far it goes.
const SPREAD_TIME: f32 = 0.4;
/// What each step outward takes, when that comes to less.
const SPREAD_STEP: f32 = 0.035;

/// How a fill spreads between two positions: for each square that differs,
/// how many steps it is from the corner through the others that differ
/// (-1 for those that stay as they are), and the most steps of any.
fn spread(old: &State, new: &State) -> (Vec<i32>, i32) {
    let (w, h) = (new.w, new.h);
    let mut dist = vec![-1i32; new.grid.len()];
    let start = (FILLY * w + FILLX) as usize;
    if old.grid.len() != new.grid.len() || old.grid[start] == new.grid[start] {
        return (dist, -1);
    }
    let mut queue = Vec::with_capacity(dist.len());
    dist[start] = 0;
    queue.push(start);
    let mut head = 0;
    let mut furthest = 0;
    while head < queue.len() {
        let pos = queue[head];
        head += 1;
        furthest = dist[pos];
        for next in neighbours(w, h, pos as i32) {
            if dist[next] < 0 && old.grid[next] != new.grid[next] {
                dist[next] = dist[pos] + 1;
                queue.push(next);
            }
        }
    }
    (dist, furthest)
}

/// How long the fill between two positions takes to spread.
fn spread_time(furthest: i32) -> f32 {
    if furthest < 0 {
        0.0
    } else {
        (SPREAD_STEP * (furthest + 1) as f32).min(SPREAD_TIME)
    }
}

fn completed(grid: &[u8]) -> bool {
    grid.iter().all(|&c| c == grid[0])
}

/// Tries every possible move on a grid, looking `rgrids.len() / wh` moves
/// ahead, and chooses whichever leaves the best result from `search`.
/// Returns the move, or -1 if there was none to try.
fn choosemove_recurse(
    w: i32,
    h: i32,
    grid: &[u8],
    x0: i32,
    y0: i32,
    maxmove: i32,
    scratch: &mut Scratch,
    rgrids: &mut [u8],
    depth: usize,
) -> (i32, Reach) {
    let wh = (w * h) as usize;
    let (tmpgrid, deeper) = rgrids.split_at_mut(wh);

    let mut best = Reach { dist: wh as i32 + 1, number: 0, control: 0 };
    let mut bestmove = -1;

    for mv in 0..maxmove {
        if grid[(y0 * w + x0) as usize] as i32 == mv {
            continue;
        }
        tmpgrid.copy_from_slice(&grid[..wh]);
        fill(w, h, tmpgrid, x0, y0, mv as u8, &mut scratch.queue[0]);
        if completed(tmpgrid) {
            // A move that wins is immediately the best, so stop searching.
            // Record what depth of recursion that happened at, so that
            // higher levels will choose a move that gets to a winning
            // position sooner.
            return (mv, Reach { dist: -1, number: depth as i32, control: wh as i32 });
        }
        let reach = if deeper.is_empty() {
            search(w, h, tmpgrid, x0, y0, scratch)
        } else {
            choosemove_recurse(w, h, tmpgrid, x0, y0, maxmove, scratch, deeper, depth + 1).1
        };
        if reach.dist < best.dist
            || (reach.dist == best.dist
                && (reach.number < best.number
                    || (reach.number == best.number && reach.control > best.control)))
        {
            best = reach;
            bestmove = mv;
        }
    }

    (bestmove, best)
}

/// The solver: plays its chosen moves from `grid` until the grid is one
/// colour, and returns them.
fn solve_grid(w: i32, h: i32, grid: &[u8], colours: i32) -> Vec<u8> {
    let wh = (w * h) as usize;
    let mut scratch = Scratch::new(wh);
    let mut rgrids = vec![0u8; wh * RECURSION_DEPTH];
    let mut grid = grid.to_vec();
    let mut moves = Vec::new();
    while !completed(&grid) {
        let (mv, _) = choosemove_recurse(w, h, &grid, FILLX, FILLY, colours, &mut scratch, &mut rgrids, 0);
        fill(w, h, &mut grid, FILLX, FILLY, mv as u8, &mut scratch.queue[0]);
        moves.push(mv as u8);
    }
    moves
}

/// The character that stands for a colour in descriptions and text.
fn colour_char(colour: u8) -> u8 {
    // Colours above 9 never occur, because MAXCOLOURS is 10; the offset
    // from 'A' is what the C does, wrong as it would be.
    (if colour > 9 { b'A' } else { b'0' }).wrapping_add(colour)
}

/// The colour a description character stands for.
fn char_colour(c: u8) -> Option<i32> {
    match c {
        b'0'..=b'9' => Some((c - b'0') as i32),
        b'A'..=b'Z' => Some(10 + (c - b'A') as i32),
        _ => None,
    }
}

fn game_status(state: &State) -> i32 {
    if state.complete && state.moves <= state.movelimit {
        1
    } else if state.moves >= state.movelimit {
        -1
    } else {
        0
    }
}

const BORDER_L: i32 = 0x001;
const BORDER_R: i32 = 0x002;
const BORDER_U: i32 = 0x004;
const BORDER_D: i32 = 0x008;
const CORNER_UL: i32 = 0x010;
const CORNER_UR: i32 = 0x020;
const CORNER_DL: i32 = 0x040;
const CORNER_DR: i32 = 0x080;
const CURSOR: i32 = 0x100;
const BADFLASH: i32 = 0x200;
const SOLNNEXT: i32 = 0x400;
const COLOUR_SHIFT: i32 = 11;

fn draw_tile(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, tile: i32) {
    let ts = ds.tilesize;
    let sep = ds.sep_width();
    let separator = COL_SEPARATOR as i32;
    let (tx, ty) = (ds.coord(x), ds.coord(y));

    let colour = if tile & BADFLASH != 0 { separator } else { (tile >> COLOUR_SHIFT) + COL_1 as i32 };
    dr.rect(tx, ty, ts, ts, colour);

    if sep > 0 {
        if tile & BORDER_L != 0 {
            dr.rect(tx, ty, sep, ts, separator);
        }
        if tile & BORDER_R != 0 {
            dr.rect(tx + ts - sep, ty, sep, ts, separator);
        }
        if tile & BORDER_U != 0 {
            dr.rect(tx, ty, ts, sep, separator);
        }
        if tile & BORDER_D != 0 {
            dr.rect(tx, ty + ts - sep, ts, sep, separator);
        }

        if tile & CORNER_UL != 0 {
            dr.rect(tx, ty, sep, sep, separator);
        }
        if tile & CORNER_UR != 0 {
            dr.rect(tx + ts - sep, ty, sep, sep, separator);
        }
        if tile & CORNER_DL != 0 {
            dr.rect(tx, ty + ts - sep, sep, sep, separator);
        }
        if tile & CORNER_DR != 0 {
            dr.rect(tx + ts - sep, ty + ts - sep, sep, sep, separator);
        }
    }

    if tile & CURSOR != 0 {
        let inset = ts / 8;
        dr.rect_outline(tx + inset, ty + inset, ts - 1 - inset * 2, ts - 1 - inset * 2, separator);
    }

    if tile & SOLNNEXT != 0 {
        dr.circle(tx + ts / 2, ty + ts / 2, ts / 6, separator, separator);
    }

    dr.update(tx, ty, ts, ts);
}

pub struct Flood;

impl Game for Flood {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Flood";
    const WINHELP_TOPIC: &'static CStr = c"games.flood";
    const HTMLHELP_TOPIC: &'static CStr = c"flood";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        Params { w: 12, h: 12, colours: 6, leniency: 5 }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let (params, name) = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((String::from(*name), params.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string);
        params.h = params.w;
        let mut rest = &string[digits(string)..];
        if let Some(height) = rest.strip_prefix(b"x") {
            params.h = atoi(height);
            rest = &height[digits(height)..];
        }
        while let Some((&c, tail)) = rest.split_first() {
            rest = tail;
            if c == b'c' {
                params.colours = atoi(rest);
                rest = &rest[digits(rest)..];
            } else if c == b'm' {
                params.leniency = atoi(rest);
                rest = &rest[digits(rest)..];
            }
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}", params.w, params.h);
        if full {
            let _ = write!(ret, "c{}m{}", params.colours, params.leniency);
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        let item = |name, value: i32| ConfigItem::String { name, kw: None, value: format!("{value}") };
        vec![
            item(c"Width", params.w),
            item(c"Height", params.h),
            item(c"Colours", params.colours),
            item(c"Extra moves permitted", params.leniency),
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            w: atoi(cfg.string(0)),
            h: atoi(cfg.string(1)),
            colours: atoi(cfg.string(2)),
            leniency: atoi(cfg.string(3)),
        }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w.wrapping_mul(params.h) < 2 {
            return Some(c"Grid must contain at least two squares");
        }
        if params.w < 1 || params.h < 1 {
            return Some(c"Width and height must be at least one");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        if params.colours < 3 || params.colours > MAXCOLOURS {
            return Some(c"Must have between 3 and 10 colours");
        }
        if params.leniency < 0 {
            return Some(c"Leniency must be non-negative");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h) = (params.w, params.h);
        let wh = (w * h) as usize;

        // Invent a random grid.
        let mut grid = vec![0u8; wh];
        loop {
            for square in grid.iter_mut() {
                *square = rs.upto(params.colours as _) as u8;
            }
            if !completed(&grid) {
                break;
            }
        }

        // Run the solver, count how many moves it uses, and adjust for
        // difficulty.
        let moves = solve_grid(w, h, &grid, params.colours).len() as i32 + params.leniency;

        let mut desc = String::with_capacity(wh + 12);
        desc.extend(grid.iter().map(|&c| colour_char(c) as char));
        let _ = write!(desc, ",{moves}");
        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let wh = (params.w * params.h) as usize;
        for i in 0..wh {
            let Some(&c) = desc.get(i) else {
                return Some(c"Not enough data in grid description");
            };
            let Some(colour) = char_colour(c) else {
                return Some(c"Bad character in grid description");
            };
            if colour >= MAXCOLOURS {
                return Some(c"Colour out of range in grid description");
            }
        }
        if desc.get(wh) != Some(&b',') {
            return Some(c"Expected ',' after grid description");
        }
        let limit = &desc[wh + 1..];
        if digits(limit) != limit.len() {
            return Some(c"Badly formatted move limit after grid description");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let (w, h) = (params.w, params.h);
        let wh = (w * h) as usize;
        let grid: Vec<u8> = desc[..wh]
            .iter()
            .map(|&c| {
                let colour = char_colour(c).expect("bad colour");
                assert!(colour < MAXCOLOURS);
                colour as u8
            })
            .collect();
        assert!(desc[wh] == b',');
        State {
            w,
            h,
            colours: grid.iter().map(|&c| c as i32 + 1).max().unwrap_or(0),
            moves: 0,
            movelimit: atoi(&desc[wh + 1..]),
            complete: false,
            grid,
            cheated: false,
            soln: None,
            solnpos: 0,
        }
    }

    fn solve(_orig: &State, currstate: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        if currstate.complete {
            return Err(c"Puzzle is already solved");
        }

        // Find the best solution our solver can give, and encode it as a
        // move string.
        let moves = solve_grid(currstate.w, currstate.h, &currstate.grid, currstate.colours);
        let mut ret = String::new();
        for (i, mv) in moves.iter().enumerate() {
            let _ = write!(ret, "{}{}", if i == 0 { 'S' } else { ',' }, mv);
        }
        Ok(ret)
    }

    fn can_format_as_text_now(_params: &Params) -> bool {
        true
    }

    fn text_format(state: &State) -> String {
        let mut ret = String::with_capacity((state.h * (state.w + 1)) as usize);
        for row in state.grid.chunks(state.w as usize) {
            ret.extend(row.iter().map(|&c| colour_char(c) as char));
            ret.push('\n');
        }
        ret
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        let visible = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0;
        Ui { cursor_visible: visible, cx: FILLX, cy: FILLY, flash_type: Flash::Victory, extras: false }
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        (Vec::new(), ffi::ANDROID_ARROWS_LEFT)
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cursor_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.complete && !new.cheated && old.is_some_and(|old| !old.complete)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if button == ffi::CURSOR_SELECT && state.grid[0] != state.grid[(ui.cy * state.w + ui.cx) as usize] {
            return c"Fill";
        }
        if button == ffi::CURSOR_SELECT2 && state.soln.as_ref().is_some_and(|s| state.solnpos < s.len()) {
            return c"Advance";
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
        let (mut tx, mut ty, mut mv) = (-1, -1, -1);

        // The app asks for fills to be shown spreading, which nothing else
        // sends: everywhere else a fill is drawn at once, as in the C.
        if button == ffi::APP_EXTRAS_ON || button == ffi::APP_EXTRAS_OFF {
            let extras = button == ffi::APP_EXTRAS_ON;
            if ui.extras == extras {
                return Move::NoEffect;
            }
            ui.extras = extras;
            return Move::UiUpdate;
        }
        let mut nullret = Move::NoEffect;

        if button == ffi::LEFT_BUTTON {
            let Some(ds) = ds else { return Move::Unused };
            tx = ds.tile_at(x);
            ty = ds.tile_at(y);
            if ui.cursor_visible {
                ui.cursor_visible = false;
                nullret = Move::UiUpdate;
            }
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            return move_cursor(button, &mut ui.cx, &mut ui.cy, w, h, false, Some(&mut ui.cursor_visible));
        } else if button == ffi::CURSOR_SELECT {
            tx = ui.cx;
            ty = ui.cy;
        } else if button == ffi::CURSOR_SELECT2 {
            if let Some(next) = state.soln.as_ref().and_then(|s| s.get(state.solnpos)) {
                mv = *next as i32;
            }
        } else {
            return Move::Unused;
        }

        if tx >= 0 && tx < w && ty >= 0 && ty < h && state.grid[0] != state.grid[(ty * w + tx) as usize] {
            mv = state.grid[(ty * w + tx) as usize] as i32;
        }

        if mv >= 0 && !state.complete {
            return Move::Make(format!("M{mv}"));
        }

        nullret
    }

    fn execute_move(state: &State, mv: &[u8]) -> Option<State> {
        let fillpos = (FILLY * state.w + FILLX) as usize;

        if let Some(c) = mv.strip_prefix(b"M").and_then(scan_int).map(|(c, _)| c) {
            if c >= 0 && c < state.colours && c != state.grid[fillpos] as i32 && !state.complete {
                let mut queue = vec![0i32; (state.w * state.h) as usize];
                let mut ret = state.clone();
                fill(ret.w, ret.h, &mut ret.grid, FILLX, FILLY, c as u8, &mut queue);
                ret.moves += 1;
                ret.complete = completed(&ret.grid);

                if let Some(soln) = &ret.soln {
                    // If this move is the correct next one in the stored
                    // solution path, advance along it. Otherwise the user
                    // has strayed from the path or the path has come to an
                    // end; either way, it is no longer valid.
                    if c == soln[ret.solnpos] as i32 && ret.solnpos + 1 < soln.len() {
                        ret.solnpos += 1;
                    } else {
                        ret.soln = None;
                        ret.solnpos = 0;
                    }
                }
                return Some(ret);
            }
        }

        if let Some(list) = mv.strip_prefix(b"S") {
            // A solve move does not change the grid, but sets up a stored
            // solution path.
            let nmoves = 1 + list.iter().filter(|&&c| c == b',').count();
            let mut moves: Vec<u8> = Vec::with_capacity(nmoves);
            let mut p = list;
            for i in 0..nmoves {
                if p.is_empty() {
                    return None;
                }
                // The C stores the number in a char, so it wraps.
                let colour = atoi(p) as u8;
                let previous = if i == 0 { state.grid[fillpos] } else { moves[i - 1] };
                if colour as i32 >= state.colours || colour >= 128 || colour == previous {
                    // A fill with an invalid colour or the current colour.
                    return None;
                }
                moves.push(colour);
                p = &p[digits(p)..];
                if let Some((&c, tail)) = p.split_first() {
                    if c != b',' {
                        return None;
                    }
                    p = tail;
                }
            }

            let mut ret = state.clone();
            ret.cheated = true;
            ret.soln = Some(Rc::new(moves));
            ret.solnpos = 0;
            return Some(ret);
        }

        None
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        let border = tilesize / 2;
        (border * 2 + tilesize * params.w, border * 2 + tilesize * params.h)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        fe.mkhighlight(&mut ret, COL_BACKGROUND, COL_HIGHLIGHT, COL_LOWLIGHT);

        const TILE_COLOURS: [[f32; 3]; 10] = [
            [1.0, 0.0, 0.0], // red
            [1.0, 1.0, 0.0], // yellow
            [0.0, 1.0, 0.0], // green
            [0.2, 0.3, 1.0], // blue
            [1.0, 0.5, 0.0], // orange
            [0.5, 0.0, 0.7], // purple
            [0.5, 0.3, 0.3], // brown
            [0.4, 0.8, 1.0], // light blue
            [0.7, 1.0, 0.7], // light green
            [1.0, 0.6, 1.0], // pink
        ];
        ret[COL_SEPARATOR * 3..COL_SEPARATOR * 3 + 3].fill(0.0);
        for (i, rgb) in TILE_COLOURS.iter().enumerate() {
            ret[(COL_1 + i) * 3..(COL_1 + i) * 3 + 3].copy_from_slice(rgb);
        }
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState { started: false, tilesize: 0, grid: vec![-1; (state.w * state.h) as usize] }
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
        let (w, h) = (state.w, state.h);
        let wh = (w * h) as usize;
        let ts = ds.tilesize;

        if !ds.started {
            // Recessed area containing the whole puzzle.
            let hw = ts / 10;
            let sep = ds.sep_width();
            let mut coords = [0i32; 10];
            coords[0] = ds.coord(w) + hw - 1;
            coords[1] = ds.coord(h) + hw - 1;
            coords[2] = ds.coord(w) + hw - 1;
            coords[3] = ds.coord(0) - hw;
            coords[4] = coords[2] - ts;
            coords[5] = coords[3] + ts;
            coords[8] = ds.coord(0) - hw;
            coords[9] = ds.coord(h) + hw - 1;
            coords[6] = coords[8] + ts;
            coords[7] = coords[9] - ts;
            if dr.modern() {
                // The app's look: a rounded outline in place of the recess.
                let at = ds.coord(0) - hw;
                dr.frame(at, at, w * ts + 2 * hw, h * ts + 2 * hw, hw, COL_LOWLIGHT as i32);
            } else {
                dr.polygon(&coords, COL_HIGHLIGHT as i32, COL_HIGHLIGHT as i32);

                coords[1] = ds.coord(0) - hw;
                coords[0] = ds.coord(0) - hw;
                dr.polygon(&coords, COL_LOWLIGHT as i32, COL_LOWLIGHT as i32);
            }

            dr.rect(
                ds.coord(0) - sep,
                ds.coord(0) - sep,
                ts * w + 2 * sep,
                ts * h + 2 * sep,
                COL_SEPARATOR as i32,
            );

            ds.started = true;
        }

        let flashframe = if flashtime > 0.0 {
            let frame =
                if ui.flash_type == Flash::Victory { VICTORY_FLASH_FRAME } else { DEFEAT_FLASH_FRAME };
            (flashtime / frame) as i32
        } else {
            -1
        };

        let mut grid = state.grid.clone();
        let marker = state.colours as u8;
        let mut solnmove = 0;

        if let Some(&next) = state.soln.as_ref().and_then(|s| s.get(state.solnpos)) {
            // Highlight as 'next auto-solver move' every square of the
            // target colour which is adjacent to the currently controlled
            // region. We do this by first enacting the actual move, then
            // flood-filling again in a nonexistent colour, and finally
            // reverting to the original grid anything in the new colour
            // that was part of the original controlled region.
            solnmove = next as i32;
            let mut queue = vec![0i32; wh];
            fill(w, h, &mut grid, FILLX, FILLY, next, &mut queue);
            fill(w, h, &mut grid, FILLX, FILLY, marker, &mut queue);
            for (shown, &real) in grid.iter_mut().zip(&state.grid) {
                if *shown == marker && real != next {
                    *shown = real;
                }
            }
        }

        if let Some(old) = oldstate.filter(|_| ui.extras) {
            // A fill on its way: the squares it has not reached yet are
            // still as they were.
            let (dist, furthest) = spread(old, state);
            let total = spread_time(furthest);
            if total > 0.0 && animtime < total {
                let reached = animtime / total * (furthest + 1) as f32;
                for (pos, &d) in dist.iter().enumerate() {
                    if d >= 0 && d as f32 > reached {
                        grid[pos] = old.grid[pos];
                    }
                }
            }
        }

        if flashframe >= 0 && ui.flash_type == Flash::Victory {
            // Superimpose the rainbow flash on the display grid.
            for x in 0..w {
                for y in 0..h {
                    let flashpos = flashframe - ((x - FILLX).abs() + (y - FILLY).abs());
                    if flashpos >= 0 && flashpos < state.colours {
                        grid[(y * w + x) as usize] = flashpos as u8;
                    }
                }
            }
        }

        let ww = w as usize;
        for x in 0..w {
            for y in 0..h {
                let pos = (y * w + x) as usize;
                let here = grid[pos];
                let mut tile = if here == marker {
                    (solnmove << COLOUR_SHIFT) | SOLNNEXT
                } else {
                    (here as i32) << COLOUR_SHIFT
                };

                let (left, right, top, bottom) = (x == 0, x == w - 1, y == 0, y == h - 1);
                if left || grid[pos - 1] != here {
                    tile |= BORDER_L;
                }
                if right || grid[pos + 1] != here {
                    tile |= BORDER_R;
                }
                if top || grid[pos - ww] != here {
                    tile |= BORDER_U;
                }
                if bottom || grid[pos + ww] != here {
                    tile |= BORDER_D;
                }
                if left || top || grid[pos - ww - 1] != here {
                    tile |= CORNER_UL;
                }
                if right || top || grid[pos - ww + 1] != here {
                    tile |= CORNER_UR;
                }
                if left || bottom || grid[pos + ww - 1] != here {
                    tile |= CORNER_DL;
                }
                if right || bottom || grid[pos + ww + 1] != here {
                    tile |= CORNER_DR;
                }
                if ui.cursor_visible && ui.cx == x && ui.cy == y {
                    tile |= CURSOR;
                }

                if flashframe >= 0 && ui.flash_type == Flash::Defeat && flashframe != 1 {
                    tile |= BADFLASH;
                }

                if ds.grid[pos] != tile {
                    draw_tile(dr, ds, x, y, tile);
                    ds.grid[pos] = tile;
                }
            }
        }

        let prefix = if state.complete && state.moves <= state.movelimit {
            if state.cheated {
                "Auto-solved. "
            } else {
                "COMPLETED! "
            }
        } else if state.moves >= state.movelimit {
            "FAILED! "
        } else if state.cheated {
            "Auto-solver used. "
        } else {
            ""
        };
        dr.status_bar(&format!("{}{} / {} moves", prefix, state.moves, state.movelimit));
    }

    fn anim_length(old: &State, new: &State, _dir: i32, ui: &mut Ui) -> f32 {
        if !ui.extras {
            return 0.0;
        }
        spread_time(spread(old, new).1)
    }

    fn flash_length(old: &State, new: &State, dir: i32, ui: &mut Ui) -> f32 {
        if dir == 1 {
            let old_status = game_status(old);
            let new_status = game_status(new);
            if old_status != new_status {
                assert!(old_status == 0);

                if new_status == 1 {
                    let frames = new.w + new.h + new.colours - 2;
                    ui.flash_type = Flash::Victory;
                    return VICTORY_FLASH_FRAME * frames as f32;
                } else {
                    ui.flash_type = Flash::Defeat;
                    return DEFEAT_FLASH_FRAME * 3.0;
                }
            }
        }
        0.0
    }

    fn cursor_location(
        ui: &Ui,
        ds: &DrawState,
        _state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        ui.cursor_visible.then(|| (ds.coord(ui.cx), ds.coord(ui.cy), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        game_status(state)
    }
}

crate::export_game!(flood, Flood);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the board is all
// water now. Waves roll across it, and a paper boat sails over from one
// side to the other, bobbing.

use crate::celebrate as party;

fn scene_length(_state: &State) -> f32 {
    3.6
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize as f32;
    if ts < 4.0 {
        return;
    }
    let (x0, y0) = (ds.coord(0) as f32, ds.coord(0) as f32);
    let (w, h) = (state.w as f32 * ts, state.h as f32 * ts);
    let size = w.min(h);
    dr.clip(x0 as i32, y0 as i32, w as i32, h as i32);

    // Rows of wave crests, each row drifting its own way.
    let rows = 5;
    let swell = party::phase(t, 0.0, 0.5) * party::phase(3.6 - t, 0.0, 0.5);
    let crest = |row: i32, x: f32| {
        let dir = if row % 2 == 0 { 1.0 } else { -1.0 };
        let level = y0 + h * (row as f32 + 0.7) / rows as f32;
        level
            + size
                * 0.035
                * swell
                * party::sin(party::TURN * (x / (size * 0.3) + dir * t * 0.8 + row as f32 * 0.3))
    };
    let thick = (size / 90.0).max(1.0);
    let steps = 36;
    for row in 0..rows {
        for i in 0..steps {
            // Dashes, so the water shows between them.
            if (i + row) % 3 == 2 {
                continue;
            }
            let (xa, xb) = (x0 + w * i as f32 / steps as f32, x0 + w * (i + 1) as f32 / steps as f32);
            dr.thick_line(thick, xa, crest(row, xa), xb, crest(row, xb), party::WHITE);
        }
    }

    // The boat rides the middle row, tipping with the slope under it.
    let p = party::phase(t, 0.2, 3.4);
    let bx = x0 - size * 0.15 + (w + size * 0.3) * p;
    let by = crest(2, bx);
    let tip = (crest(2, bx + size * 0.05) - crest(2, bx - size * 0.05)) / (size * 0.1);
    let big = size * 0.22;
    let hull = [(-0.5, -0.2), (0.5, -0.2), (0.28, 0.08), (-0.28, 0.08)];
    let sail = [(0.0, -0.75), (0.22, -0.2), (-0.22, -0.2)];
    party::shape(dr, bx, by, big, tip, &sail, party::WHITE, party::GREY);
    party::shape(dr, bx, by, big, tip, &hull, party::WHITE, party::GREY);
    // Its wake.
    for k in 1..4 {
        let x = bx - big * (0.45 + 0.2 * k as f32);
        dr.circle(
            x as i32,
            (crest(2, x) + big * 0.05) as i32,
            (big * 0.05 / k as f32).max(1.0) as i32,
            party::WHITE,
            party::WHITE,
        );
    }
    dr.unclip();
    dr.update(0, 0, state.w * ds.tilesize + 2 * ds.border(), state.h * ds.tilesize + 2 * ds.border());
}

pub static SCENE: party::Scene = crate::scene!(c"Flood", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_flood: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_flood) }
    }

    fn game(w: i32, h: i32, desc: &str) -> State {
        let params = Params { w, h, colours: 6, leniency: 0 };
        assert_eq!(Flood::validate_desc(&params, desc.as_bytes()), None);
        Flood::new_game(&params, desc.as_bytes())
    }

    fn play(state: &State, mv: &str) -> State {
        Flood::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    #[test]
    fn matches_c_on_presets() {
        for params in [None, Some("12x12c6m2"), Some("12x12c6m0"), Some("16x16c6m0"), Some("12x12c3m0")] {
            for seed in 0..6 {
                compare(c(), &flood, params, &format!("seed{seed}"), seed, 100, "");
            }
        }
    }

    #[test]
    fn matches_c_on_odd_shapes_and_colour_counts() {
        for params in ["1x2c3m0", "2x1c10m0", "1x9c4m3", "9x1c5m1", "2x2c3m0", "3x7c10m4", "7x4c8m0", "5c7"] {
            for seed in 0..8 {
                compare(c(), &flood, Some(params), &format!("odd{seed}"), seed, 100, "");
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (params, steps) in [("30x30c6m5", 12), ("20x20c10m0", 12), ("25x60c4m2", 12)] {
            for seed in 0..2 {
                compare(c(), &flood, Some(params), &format!("big{seed}"), seed, steps, "");
            }
        }
    }

    #[test]
    fn matches_c_when_following_the_solver_to_the_end() {
        // Solve, then keep pressing the "advance" key. This covers the
        // highlighted next move, the last step and the victory flash.
        for params in ["12x12c6m5", "8x8c3m0", "10x6c10m2", "1x12c4m0"] {
            for seed in 0..4 {
                let seed = format!("advance{seed}");
                let run = |game: &'static GameTable| {
                    let mut s = Session::new(game, Some(params), &seed);
                    s.run(3, 4, "");
                    s.solve();
                    for _ in 0..60 {
                        s.key(0, 0, ffi::CURSOR_SELECT2);
                    }
                    (s.status(), s.transcript())
                };
                let (c_status, c_log) = run(c());
                let (r_status, r_log) = run(&flood);
                assert_same(&format!("{params} {seed}"), &c_log, &r_log);
                assert_eq!(c_status, r_status);
            }
        }
    }

    #[test]
    fn matches_c_when_running_out_of_moves() {
        // Alternate between two corners' colours until the limit is hit:
        // covers the defeat flash and play continuing after it.
        for seed in 0..4 {
            let seed = format!("lose{seed}");
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some("12x12c6m0"), &seed);
                for i in 0..50 {
                    let (x, y) = [(11, 11), (11, 0), (0, 11), (6, 6)][i % 4];
                    s.key(16 + 32 * x + 5, 16 + 32 * y + 5, ffi::LEFT_BUTTON);
                }
                s.transcript()
            };
            assert_same(&seed, &run(c()), &run(&flood));
        }
    }

    #[test]
    fn rejects_bad_params_like_c() {
        for params in ["1x1", "0x5", "5x0", "-2x-2", "70000x70000", "5x5c2", "5x5c11", "5x5c6m-1", "x", "c"] {
            let a = Session::new(c(), Some(params), "s");
            let b = Session::new(&flood, Some(params), "s");
            assert_same(params, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn params_round_trip() {
        for (text, expected) in [
            ("7", Params { w: 7, h: 7, colours: 6, leniency: 5 }),
            ("7x9", Params { w: 7, h: 9, colours: 6, leniency: 5 }),
            ("7x9c4", Params { w: 7, h: 9, colours: 4, leniency: 5 }),
            ("7x9m0c8", Params { w: 7, h: 9, colours: 8, leniency: 0 }),
            ("3x4?c9!m12", Params { w: 3, h: 4, colours: 9, leniency: 12 }),
        ] {
            let mut p = Flood::default_params();
            Flood::decode_params(&mut p, text.as_bytes());
            assert_eq!(p, expected, "{text}");
            let mut q = Flood::default_params();
            Flood::decode_params(&mut q, Flood::encode_params(&p, true).as_bytes());
            assert_eq!(q, p, "{text} re-encoded");
        }
        let p = Params { w: 3, h: 4, colours: 9, leniency: 1 };
        assert_eq!(Flood::encode_params(&p, false), "3x4");
        assert_eq!(Flood::encode_params(&p, true), "3x4c9m1");
    }

    #[test]
    fn validate_params_reports_each_kind_of_error() {
        let check = |w, h, colours, leniency| {
            Flood::validate_params(&Params { w, h, colours, leniency }, true).map(|e| e.to_str().unwrap())
        };
        assert_eq!(check(1, 2, 3, 0), None);
        assert_eq!(check(1, 1, 3, 0), Some("Grid must contain at least two squares"));
        assert_eq!(check(-2, -2, 3, 0), Some("Width and height must be at least one"));
        assert_eq!(check(100000, 100000, 3, 0), Some("Width times height must not be unreasonably large"));
        assert_eq!(check(5, 5, 2, 0), Some("Must have between 3 and 10 colours"));
        assert_eq!(check(5, 5, 11, 0), Some("Must have between 3 and 10 colours"));
        assert_eq!(check(5, 5, 10, -1), Some("Leniency must be non-negative"));
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let p = Params { w: 2, h: 2, colours: 6, leniency: 0 };
        let check = |desc: &str| Flood::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("0123,4"), None);
        assert_eq!(check("0123,"), None);
        assert_eq!(check("012"), Some("Not enough data in grid description"));
        assert_eq!(check("01a3,4"), Some("Bad character in grid description"));
        assert_eq!(check("01A3,4"), Some("Colour out of range in grid description"));
        assert_eq!(check("0123"), Some("Expected ',' after grid description"));
        assert_eq!(check("01234,4"), Some("Expected ',' after grid description"));
        assert_eq!(check("0123,4x"), Some("Badly formatted move limit after grid description"));
        assert_eq!(check("0123,-4"), Some("Badly formatted move limit after grid description"));
    }

    #[test]
    fn a_fill_spreads_through_the_connected_region_only() {
        // 0 0 1
        // 1 0 2
        // 0 1 0
        let state = game(3, 3, "001102010,9");
        let after = play(&state, "M1");
        assert_eq!(Flood::text_format(&after), "111\n112\n010\n");
        assert_eq!(after.moves, 1);
        assert!(!after.complete);
        // The original state is untouched.
        assert_eq!(Flood::text_format(&state), "001\n102\n010\n");
    }

    #[test]
    fn moves_that_do_nothing_are_refused() {
        let state = game(2, 2, "0102,5");
        for mv in ["M0", "M3", "M-1", "M", "Mx", "X1", ""] {
            assert!(Flood::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // Colour 2 is in the grid, so it is allowed even though it does
        // not touch the corner.
        assert!(Flood::execute_move(&state, b"M2").is_some());
        let done = play(&play(&play(&state, "M1"), "M0"), "M2");
        assert!(done.complete);
        assert!(Flood::execute_move(&done, b"M1").is_none(), "no moves after completion");
    }

    #[test]
    fn status_follows_the_move_limit() {
        let state = game(2, 2, "0102,3");
        assert_eq!(Flood::status(&state), 0);
        let won = play(&play(&play(&state, "M1"), "M0"), "M2");
        assert_eq!(Flood::status(&won), 1);
        // With one move fewer allowed, the limit runs out a fill short.
        let state = game(2, 2, "0102,2");
        let lost = play(&play(&state, "M1"), "M0");
        assert!(!lost.complete);
        assert_eq!(Flood::status(&lost), -1);
        // Finishing late is still a loss.
        let late = play(&lost, "M2");
        assert!(late.complete);
        assert_eq!(Flood::status(&late), -1);
    }

    #[test]
    fn generated_games_can_be_solved_in_exactly_the_limit() {
        for (seed, params) in [
            ("a", Params { w: 12, h: 12, colours: 6, leniency: 0 }),
            ("b", Params { w: 5, h: 9, colours: 3, leniency: 4 }),
            ("c", Params { w: 1, h: 2, colours: 10, leniency: 0 }),
            ("d", Params { w: 20, h: 15, colours: 10, leniency: 1 }),
        ] {
            assert_eq!(Flood::validate_params(&params, true), None);
            let mut rs = RandomState::new(seed.as_bytes());
            let desc = Flood::new_desc(&params, &mut rs, false).desc;
            assert_eq!(Flood::validate_desc(&params, desc.as_bytes()), None, "{desc}");
            let mut state = Flood::new_game(&params, desc.as_bytes());
            assert!(!completed(&state.grid));

            let solution = Flood::solve(&state, &state, None).unwrap();
            state = play(&state, &solution);
            assert!(state.cheated);
            let steps = solution.split(',').count() as i32;
            assert_eq!(steps + params.leniency, state.movelimit, "{desc}");
            for step in solution[1..].split(',') {
                assert!(state.soln.is_some(), "still on the path");
                state = play(&state, &format!("M{step}"));
            }
            assert!(state.complete);
            assert!(state.soln.is_none(), "the path ends with the game");
            assert_eq!(Flood::status(&state), 1);
        }
    }

    #[test]
    fn solver_takes_a_winning_move_when_one_exists() {
        // Everything but the corner is colour 2.
        let state = game(3, 2, "022222,9");
        assert_eq!(Flood::solve(&state, &state, None).unwrap(), "S2");
        // Two moves needed: 1 then 2.
        let state = game(3, 1, "012,9");
        assert_eq!(Flood::solve(&state, &state, None).unwrap(), "S1,2");
        let done = play(&play(&state, "M1"), "M2");
        assert_eq!(
            Flood::solve(&done, &done, None).unwrap_err().to_str().unwrap(),
            "Puzzle is already solved"
        );
    }

    #[test]
    fn leaving_the_solution_path_forgets_it() {
        let state = game(4, 1, "0123,9");
        let solved = play(&state, "S1,2,3");
        assert_eq!(solved.grid, state.grid, "solving does not change the grid");
        assert_eq!(solved.moves, 0);
        let on_path = play(&solved, "M1");
        assert_eq!(on_path.solnpos, 1);
        assert!(on_path.soln.is_some());
        let off_path = play(&on_path, "M3");
        assert!(off_path.soln.is_none());
        assert_eq!(off_path.solnpos, 0);
        assert!(off_path.cheated, "having used the solver is remembered");
    }

    #[test]
    fn malformed_solutions_are_refused() {
        let state = game(4, 1, "0123,9");
        for mv in ["S", "S0", "S1,1", "S1,", "S4", "S1;2", "S1 2", "S-1", "S200", "S1,2,x"] {
            assert!(Flood::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // An empty entry reads as colour 0, as it does in the C.
        for mv in ["S1", "S3,0,1", "S1,2,3,2,1", "S1,,2"] {
            assert!(Flood::execute_move(&state, mv.as_bytes()).is_some(), "{mv:?}");
        }
    }

    #[test]
    fn search_measures_distance_in_fills() {
        // 0 1 2
        // 0 1 2
        let grid = [0, 1, 2, 0, 1, 2];
        let mut scratch = Scratch::new(6);
        assert_eq!(search(3, 2, &grid, 0, 0, &mut scratch), Reach { dist: 3, number: 2, control: 2 });
        // A finished grid is entirely under control.
        assert_eq!(search(3, 2, &[4; 6], 0, 0, &mut scratch), Reach { dist: 1, number: 6, control: 6 });
    }

    #[test]
    fn a_fill_is_shown_spreading_only_for_the_app() {
        // The app's own; the original has nothing like it.
        // 0 0 1
        // 1 0 2
        // 0 1 0
        let state = game(3, 3, "001102010,9");
        let after = play(&state, "M1");
        let mut ui = Flood::new_ui(Some(&state));
        assert_eq!(Flood::anim_length(&state, &after, 1, &mut ui), 0.0);

        assert!(matches!(
            Flood::interpret_move(&state, &mut ui, None, -1, -1, ffi::APP_EXTRAS_ON),
            Move::UiUpdate
        ));
        assert!(matches!(
            Flood::interpret_move(&state, &mut ui, None, -1, -1, ffi::APP_EXTRAS_ON),
            Move::NoEffect
        ));
        // Outward from the corner through the squares that change.
        let (dist, furthest) = spread(&state, &after);
        assert_eq!(dist, [0, 1, -1, -1, 2, -1, -1, -1, -1]);
        assert_eq!(furthest, 2);
        let time = Flood::anim_length(&state, &after, 1, &mut ui);
        assert!(time > 0.0 && time <= SPREAD_TIME);
        // An undo spreads the old colour back the same way.
        assert_eq!(Flood::anim_length(&after, &state, -1, &mut ui), time);
        // Asking for a solution changes no square.
        let solved = play(&state, &Flood::solve(&state, &state, None).unwrap());
        assert_eq!(Flood::anim_length(&state, &solved, 1, &mut ui), 0.0);

        assert!(matches!(
            Flood::interpret_move(&state, &mut ui, None, -1, -1, ffi::APP_EXTRAS_OFF),
            Move::UiUpdate
        ));
        assert_eq!(Flood::anim_length(&state, &after, 1, &mut ui), 0.0);
    }

    #[test]
    fn spreading_fills_play_the_same_game() {
        let mut plain = Session::new(&flood, Some("8x8c4m5"), "spread");
        let mut shown = Session::new(&flood, Some("8x8c4m5"), "spread");
        shown.key(-1, -1, ffi::APP_EXTRAS_ON);
        for s in [&mut plain, &mut shown] {
            let (ts, _, _) = s.fit(300, 300, false, 1.0);
            for (x, y) in [(7, 7), (3, 4), (1, 0), (0, 1), (5, 2)] {
                s.key(ts / 2 + ts * x + ts / 2, ts / 2 + ts * y + ts / 2, ffi::LEFT_BUTTON);
                s.key(ts / 2 + ts * x + ts / 2, ts / 2 + ts * y + ts / 2, ffi::LEFT_RELEASE);
            }
        }
        assert_eq!(plain.save(), shown.save());
        assert!(!plain.transcript().contains("timer on"));
        assert!(shown.transcript().contains("timer on"));
    }
}
