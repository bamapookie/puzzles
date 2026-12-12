//! Sixteen: a sliding-tile puzzle in which whole rows and columns rotate,
//! wrapping round at the edges.
//!
//! Ported from `sixteen.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::util::{atoi, digits, permutation_is_odd, scan_int};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::CStr;
use core::fmt::Write;

const PREFERRED_TILE_SIZE: i32 = 48;
const ANIM_TIME: f32 = 0.13;
const FLASH_FRAME: f32 = 0.13;

const COL_BACKGROUND: i32 = 0;
const COL_TEXT: i32 = 1;
const COL_HIGHLIGHT: i32 = 2;
const COL_LOWLIGHT: i32 = 3;
const NCOLOURS: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub w: i32,
    pub h: i32,
    /// If non-zero, shuffle by making this many moves instead of at random.
    pub movetarget: i32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    w: i32,
    h: i32,
    n: i32,
    /// The tile at each position, row by row, numbered from 1.
    tiles: Vec<i32>,
    /// Move count at the time of completion, or 0 if not yet completed.
    completed: i32,
    /// Suppresses the completion flash.
    used_solve: bool,
    movecount: i32,
    movetarget: i32,
    /// The direction (+1 or -1) of the move that led to this state.
    last_movement_sense: i32,
}

impl State {
    fn x(&self, i: i32) -> i32 {
        i % self.w
    }
    fn y(&self, i: i32) -> i32 {
        i / self.w
    }
    /// Whether tile position `i` is at (x, y), which may be off the grid.
    fn tile_cursor(&self, i: i32, x: i32, y: i32) -> bool {
        i == y * self.w + x && 0 <= x && x < self.w && 0 <= y && y < self.h
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CursorMode {
    Unlocked,
    /// Moving the cursor slides the row or column, and the cursor goes
    /// with the tile under it.
    LockTile,
    /// Moving the cursor slides the row or column under a cursor that
    /// stays put.
    LockPosition,
}

pub struct Ui {
    /// The cursor is on the grid, or one step outside it on an arrow.
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
    cur_mode: CursorMode,
}

pub struct DrawState {
    started: bool,
    w: i32,
    h: i32,
    bgcolour: i32,
    tiles: Vec<i32>,
    tilesize: i32,
    cur_x: i32,
    cur_y: i32,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize
    }
    fn highlight_width(&self) -> i32 {
        self.tilesize / 20
    }
    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }
    fn tile_at(&self, x: i32) -> i32 {
        (x - self.border() + 2 * self.tilesize) / self.tilesize - 2
    }
}

fn draw_tile(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, tile: i32, flash_colour: i32) {
    let ts = ds.tilesize;
    if tile == 0 {
        dr.rect(x, y, ts, ts, flash_colour);
    } else {
        if dr.modern() {
            // The app's look: a flat tile, lighter than the board.
            let face = if flash_colour == COL_BACKGROUND { COL_HIGHLIGHT } else { COL_BACKGROUND };
            dr.tile(x, y, ts, ts, face, COL_LOWLIGHT, COL_BACKGROUND);
        } else {
            let mut coords = [x + ts - 1, y + ts - 1, x + ts - 1, y, x, y + ts - 1];
            dr.polygon(&coords, COL_LOWLIGHT, COL_LOWLIGHT);

            coords[0] = x;
            coords[1] = y;
            dr.polygon(&coords, COL_HIGHLIGHT, COL_HIGHLIGHT);

            let hw = ds.highlight_width();
            dr.rect(x + hw, y + hw, ts - 2 * hw, ts - 2 * hw, flash_colour);
        }

        dr.text(
            x + ts / 2,
            y + ts / 2,
            ffi::FONT_VARIABLE,
            ts / 3,
            ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
            COL_TEXT,
            &format!("{tile}"),
        );
    }
    dr.update(x, y, ts, ts);
}

/// Draws one of the arrows round the edge. (xdx, xdy) is the direction of
/// the arrow's own x axis on screen.
fn draw_arrow(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, xdx: i32, xdy: i32, cur: bool) {
    let ts = ds.tilesize;
    let (ydy, ydx) = (-xdx, xdy);
    let point = |xx: i32, yy: i32| [x + xx * xdx + yy * ydx, y + xx * xdy + yy * ydy];
    let points = [
        point(ts / 2, 3 * ts / 4), // top of arrow
        point(3 * ts / 4, ts / 2), // right corner
        point(5 * ts / 8, ts / 2), // right concave
        point(5 * ts / 8, ts / 4), // bottom right
        point(3 * ts / 8, ts / 4), // bottom left
        point(3 * ts / 8, ts / 2), // left concave
        point(ts / 4, ts / 2),     // left corner
    ];
    dr.polygon(points.as_flattened(), if cur { COL_HIGHLIGHT } else { COL_LOWLIGHT }, COL_TEXT);
}

fn draw_arrow_for_cursor(dr: &mut Drawing, ds: &DrawState, cur_x: i32, cur_y: i32, cur: bool) {
    if cur_x == -1 && cur_y == -1 {
        return; // no cursor here
    } else if cur_x == -1 {
        // Left-hand column.
        draw_arrow(dr, ds, ds.coord(0), ds.coord(cur_y + 1), 0, -1, cur);
    } else if cur_x == ds.w {
        // Right-hand column.
        draw_arrow(dr, ds, ds.coord(ds.w), ds.coord(cur_y), 0, 1, cur);
    } else if cur_y == -1 {
        // Top row.
        draw_arrow(dr, ds, ds.coord(cur_x), ds.coord(0), 1, 0, cur);
    } else if cur_y == ds.h {
        // Bottom row.
        draw_arrow(dr, ds, ds.coord(cur_x + 1), ds.coord(ds.h), -1, 0, cur);
    } else {
        return;
    }
    dr.update(ds.coord(cur_x), ds.coord(cur_y), ds.tilesize, ds.tilesize);
}

pub struct Sixteen;

impl Game for Sixteen {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Sixteen";
    const WINHELP_TOPIC: &'static CStr = c"games.sixteen";
    const HTMLHELP_TOPIC: &'static CStr = c"sixteen";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        Params { w: 4, h: 4, movetarget: 0 }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let (w, h) = match i {
            0 => (3, 3),
            1 => (4, 3),
            2 => (4, 4),
            3 => (5, 4),
            4 => (5, 5),
            _ => return None,
        };
        Some((format!("{w}x{h}"), Params { w, h, movetarget: 0 }))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string);
        params.h = params.w;
        params.movetarget = 0;
        let mut rest = &string[digits(string)..];
        if let Some(height) = rest.strip_prefix(b"x") {
            params.h = atoi(height);
            rest = &height[digits(height)..];
        }
        if let Some(target) = rest.strip_prefix(b"m") {
            params.movetarget = atoi(target);
        }
    }

    fn encode_params(params: &Params, _full: bool) -> String {
        // The shuffle limit is always included, because it also gives the
        // target move count.
        if params.movetarget != 0 {
            format!("{}x{}m{}", params.w, params.h, params.movetarget)
        } else {
            format!("{}x{}", params.w, params.h)
        }
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::String {
                name: c"Number of shuffling moves",
                kw: None,
                value: format!("{}", params.movetarget),
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)), movetarget: atoi(cfg.string(2)) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w < 2 || params.h < 2 {
            return Some(c"Width and height must both be at least two");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        if params.movetarget < 0 {
            return Some(c"Number of shuffling moves may not be negative");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let n = (params.w * params.h) as usize;
        let mut tiles: Vec<i32>;

        if params.movetarget != 0 {
            // Shuffle the old-fashioned way, by making a series of single
            // moves on the grid.
            let mut prevoffset = -1;
            let max = params.w.max(params.h) as usize;
            let mut prevmoves = vec![0i32; max];
            tiles = (0..n as i32).collect();

            for _ in 0..params.movetarget {
                // Choose a move to make, from any row or any column.
                let (mut start, mut offset, len, direction);
                loop {
                    let j = rs.upto((params.w + params.h) as _) as i32;
                    let (index, s, o, l) = if j < params.w {
                        // Column.
                        (j, j, params.w, params.h)
                    } else {
                        // Row.
                        let index = j - params.w;
                        (index, index * params.w, 1, params.w)
                    };
                    let d = -1 + 2 * rs.upto(2) as i32;

                    // To at least try to avoid boring cases, check that
                    // this move doesn't directly undo a previous one, or
                    // repeat it so many times as to turn it into fewer
                    // moves in the opposite direction. (For example, in a
                    // row of length 4, we're allowed to move it the same
                    // way twice, but not three times.)
                    //
                    // We track this for each individual row or column,
                    // and clear all the counters as soon as a
                    // perpendicular move is made. This can't be perfect
                    // (beyond some move count a shorter solution than the
                    // one that built the position will always exist) but
                    // it sorts out the obvious cases.
                    let index = index as usize;
                    if o == prevoffset {
                        let tmp = prevmoves[index] + d;
                        if (2 * tmp).abs() > l || tmp.abs() < prevmoves[index].abs() {
                            continue;
                        }
                    }

                    // We've found an acceptable move.
                    if o != prevoffset {
                        prevmoves.fill(0);
                        prevoffset = o;
                    }
                    prevmoves[index] += d;
                    (start, offset, len, direction) = (s, o, l, d);
                    break;
                }

                // Make the move.
                if direction < 0 {
                    start += (len - 1) * offset;
                    offset = -offset;
                }
                let tmp = tiles[start as usize];
                for j in 0..len - 1 {
                    tiles[(start + j * offset) as usize] = tiles[(start + (j + 1) * offset) as usize];
                }
                tiles[(start + (len - 1) * offset) as usize] = tmp;
            }
        } else {
            tiles = vec![-1; n];
            let mut used = vec![false; n];

            // If both dimensions are odd, there is a parity constraint.
            let stop = if params.w & params.h & 1 != 0 { 2 } else { 0 };

            // Place everything except (possibly) the last two tiles.
            let mut x = 0;
            let mut i = n;
            while i > stop {
                let mut k = if i > 1 { rs.upto(i as _) as i64 } else { 0 };
                let mut j = 0;
                while j < n {
                    if !used[j] {
                        if k == 0 {
                            break;
                        }
                        k -= 1;
                    }
                    j += 1;
                }
                assert!(j < n && !used[j]);
                used[j] = true;

                while tiles[x] >= 0 {
                    x += 1;
                }
                tiles[x] = j as i32;
                i -= 1;
            }

            if stop != 0 {
                // Find the last two locations, and the last two pieces.
                while tiles[x] >= 0 {
                    x += 1;
                }
                let x1 = x;
                x += 1;
                while tiles[x] >= 0 {
                    x += 1;
                }
                let x2 = x;

                let p1 = (0..n).find(|&i| !used[i]).expect("two pieces are left");
                let p2 = (p1 + 1..n).find(|&i| !used[i]).expect("two pieces are left");

                // Try the last two tiles one way round. If that gives an
                // unsolvable arrangement, swap them.
                tiles[x1] = p1 as i32;
                tiles[x2] = p2 as i32;
                if permutation_is_odd(&tiles) {
                    tiles[x1] = p2 as i32;
                    tiles[x2] = p1 as i32;
                    debug_assert!(!permutation_is_odd(&tiles));
                }
            }
        }

        // The description is the tile array as comma-separated integers.
        let mut desc = String::new();
        for (i, t) in tiles.iter().enumerate() {
            if i > 0 {
                desc.push(',');
            }
            let _ = write!(desc, "{}", t + 1);
        }
        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let area = params.w * params.h;
        let mut used = vec![false; area as usize];
        let mut p = desc;

        for i in 0..area {
            let len = digits(p);
            if len == 0 {
                return Some(c"Not enough numbers in string");
            }
            let (number, rest) = p.split_at(len);
            if i < area - 1 && rest.first() != Some(&b',') {
                return Some(c"Expected comma after number");
            } else if i == area - 1 && !rest.is_empty() {
                return Some(c"Excess junk at end of string");
            }
            let n = atoi(number);
            if n < 1 || n > area {
                return Some(c"Number out of range");
            }
            if used[n as usize - 1] {
                return Some(c"Number used twice");
            }
            used[n as usize - 1] = true;

            p = rest.strip_prefix(b",").unwrap_or(rest);
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let n = params.w * params.h;
        let mut tiles = Vec::with_capacity(n as usize);
        let mut p = desc;
        for _ in 0..n {
            assert!(!p.is_empty());
            tiles.push(atoi(p));
            let len = p.iter().take_while(|&&c| c != b',').count();
            p = &p[len..];
            p = p.strip_prefix(b",").unwrap_or(p);
        }
        assert!(p.is_empty());

        State {
            w: params.w,
            h: params.h,
            n,
            tiles,
            completed: 0,
            used_solve: false,
            movecount: 0,
            movetarget: params.movetarget,
            last_movement_sense: 0,
        }
    }

    fn solve(_orig: &State, _curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        Ok(String::from("S"))
    }

    fn text_format(state: &State) -> String {
        // Every number is padded to the width of the largest.
        let col = format!("{}", state.n).len();
        let mut ret = String::with_capacity((state.h * state.w) as usize * (col + 1));
        for y in 0..state.h {
            for x in 0..state.w {
                let v = state.tiles[(state.w * y + x) as usize];
                let _ = write!(ret, "{v:col$}");
                ret.push(if x + 1 == state.w { '\n' } else { ' ' });
            }
        }
        ret
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        let visible = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0;
        Ui { cur_x: 0, cur_y: 0, cur_visible: visible, cur_mode: CursorMode::Unlocked }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed != 0 && !new.used_solve && old.is_some_and(|old| old.completed == 0)
    }

    fn current_key_label(ui: &Ui, state: &State, button: i32) -> &'static CStr {
        if (button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2) && ui.cur_visible {
            if ui.cur_x == -1 || ui.cur_x == state.w || ui.cur_y == -1 || ui.cur_y == state.h {
                return if button == ffi::CURSOR_SELECT2 { c"Back" } else { c"Slide" };
            }
            if button == ffi::CURSOR_SELECT {
                return if ui.cur_mode == CursorMode::LockTile { c"Unlock" } else { c"Lock tile" };
            }
            return if ui.cur_mode == CursorMode::LockPosition { c"Unlock" } else { c"Lock pos" };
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
        let control = button & ffi::MOD_CTRL != 0;
        let pad = button & ffi::MOD_NUM_KEYPAD;
        let button = button & !ffi::MOD_MASK;
        let (cx, cy);

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT)
            || pad != 0
        {
            if !ui.cur_visible {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }

            if control || shift || ui.cur_mode != CursorMode::Unlocked {
                // Slide the row or column the cursor is in.
                let (mut x, mut y) = (ui.cur_x, ui.cur_y);
                let (mut xwrap, mut ywrap) = (x, y);
                if x < 0 || x >= state.w || y < 0 || y >= state.h {
                    return Move::Unused;
                }
                move_cursor(button | pad, &mut x, &mut y, state.w, state.h, false, None);
                move_cursor(button | pad, &mut xwrap, &mut ywrap, state.w, state.h, true, None);

                let mv = if x != xwrap {
                    format!("R{},{}1", y, if x != 0 { '+' } else { '-' })
                } else if y != ywrap {
                    format!("C{},{}1", x, if y != 0 { '+' } else { '-' })
                } else if x == ui.cur_x {
                    format!("C{},{}", x, y - ui.cur_y)
                } else {
                    format!("R{},{}", y, x - ui.cur_x)
                };

                if control || (!shift && ui.cur_mode == CursorMode::LockTile) {
                    ui.cur_x = xwrap;
                    ui.cur_y = ywrap;
                }
                return Move::Make(mv);
            } else {
                // Move the cursor, over the grid and the ring of arrows
                // round it. Stepping onto a corner of that ring, where
                // there is no arrow, goes round the corner instead.
                let (mut x, mut y) = (ui.cur_x + 1, ui.cur_y + 1);
                move_cursor(button | pad, &mut x, &mut y, state.w + 2, state.h + 2, false, None);

                if x == 0 && y == 0 {
                    core::mem::swap(&mut ui.cur_x, &mut ui.cur_y);
                } else if x == 0 && y == state.h + 1 {
                    let t = ui.cur_x;
                    ui.cur_x = (state.h - 1) - ui.cur_y;
                    ui.cur_y = (state.h - 1) - t;
                } else if x == state.w + 1 && y == 0 {
                    let t = ui.cur_x;
                    ui.cur_x = (state.w - 1) - ui.cur_y;
                    ui.cur_y = (state.w - 1) - t;
                } else if x == state.w + 1 && y == state.h + 1 {
                    let t = ui.cur_x;
                    ui.cur_x = state.w - state.h + ui.cur_y;
                    ui.cur_y = state.h - state.w + t;
                } else {
                    ui.cur_x = x - 1;
                    ui.cur_y = y - 1;
                }

                ui.cur_visible = true;
                return Move::UiUpdate;
            }
        }

        if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            let Some(ds) = ds else { return Move::Unused };
            cx = ds.tile_at(x);
            cy = ds.tile_at(y);
            ui.cur_visible = false;
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if ui.cur_visible {
                if ui.cur_x == -1 || ui.cur_x == state.w || ui.cur_y == -1 || ui.cur_y == state.h {
                    cx = ui.cur_x;
                    cy = ui.cur_y;
                } else {
                    let m = if button == ffi::CURSOR_SELECT2 {
                        CursorMode::LockPosition
                    } else {
                        CursorMode::LockTile
                    };
                    ui.cur_mode = if ui.cur_mode == m { CursorMode::Unlocked } else { m };
                    return Move::UiUpdate;
                }
            } else {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
        } else {
            return Move::Unused;
        }

        let (mut dx, mut dy);
        if cx == -1 && cy >= 0 && cy < state.h {
            (dx, dy) = (-1, 0);
        } else if cx == state.w && cy >= 0 && cy < state.h {
            (dx, dy) = (1, 0);
        } else if cy == -1 && cx >= 0 && cx < state.w {
            (dx, dy) = (0, -1);
        } else if cy == state.h && cx >= 0 && cx < state.w {
            (dx, dy) = (0, 1);
        } else {
            return Move::UiUpdate; // invalid click location
        }

        // The right-hand button goes the other way.
        if button == ffi::RIGHT_BUTTON || button == ffi::CURSOR_SELECT2 {
            dx = -dx;
            dy = -dy;
        }

        Move::Make(if dx != 0 { format!("R{cy},{dx}") } else { format!("C{cx},{dy}") })
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        if mv == b"S" {
            // Simply replace the grid with a solved one. This doesn't show
            // the player what they should have done, but it does give a
            // clean state from which to practise manoeuvres.
            let mut ret = from.clone();
            for (i, t) in ret.tiles.iter_mut().enumerate() {
                *t = i as i32 + 1;
            }
            ret.used_solve = true;
            ret.completed = 1;
            ret.movecount = 1;
            return Some(ret);
        }

        let parse = |rest: &[u8]| -> Option<(i32, i32)> {
            let (a, rest) = scan_int(rest)?;
            let (b, _) = scan_int(rest.strip_prefix(b",")?)?;
            Some((a, b))
        };
        let (mut cx, mut cy, dx, dy, mut n);
        // The lower bound on a row move uses the height, as the C does.
        match (mv.first(), parse(mv.get(1..).unwrap_or(b""))) {
            (Some(b'R'), Some((row, d))) if row >= 0 && row < from.h && -from.h <= d && d <= from.w => {
                (cx, cy, dx, dy, n) = (0, row, d, 0, from.w);
            }
            (Some(b'C'), Some((col, d))) if col >= 0 && col < from.w && -from.h <= d && d <= from.h => {
                (cx, cy, dx, dy, n) = (col, 0, 0, d, from.h);
            }
            _ => return None,
        }

        let mut ret = from.clone();
        loop {
            let tx = (cx - dx + from.w) % from.w;
            let ty = (cy - dy + from.h) % from.h;
            ret.tiles[(cy * from.w + cx) as usize] = from.tiles[(ty * from.w + tx) as usize];
            cx = tx;
            cy = ty;
            n -= 1;
            if n <= 0 {
                break;
            }
        }

        ret.movecount += 1;
        ret.last_movement_sense = dx + dy;

        if ret.completed == 0 && ret.tiles.iter().enumerate().all(|(i, &t)| t == i as i32 + 1) {
            ret.completed = ret.movecount;
        }
        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        (tilesize * params.w + 2 * tilesize, tilesize * params.h + 2 * tilesize)
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0; 3 * NCOLOURS];
        fe.mkhighlight(&mut ret, COL_BACKGROUND as usize, COL_HIGHLIGHT as usize, COL_LOWLIGHT as usize);
        for i in 0..3 {
            ret[COL_TEXT as usize * 3 + i] = 0.0;
        }
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            started: false,
            w: state.w,
            h: state.h,
            bgcolour: COL_BACKGROUND,
            tiles: vec![-1; (state.w * state.h) as usize],
            tilesize: 0, // not decided yet
            cur_x: -1,
            cur_y: -1,
        }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        oldstate: Option<&State>,
        state: &State,
        dir: i32,
        ui: &Ui,
        animtime: f32,
        flashtime: f32,
    ) {
        let bgcolour = if flashtime > 0.0 {
            let frame = (flashtime / FLASH_FRAME) as i32;
            if frame % 2 != 0 {
                COL_LOWLIGHT
            } else {
                COL_HIGHLIGHT
            }
        } else {
            COL_BACKGROUND
        };
        let ts = ds.tilesize;
        let hw = ds.highlight_width();

        if !ds.started {
            // Recessed area containing the whole puzzle.
            let mut coords = [0; 10];
            coords[0] = ds.coord(state.w) + hw - 1;
            coords[1] = ds.coord(state.h) + hw - 1;
            coords[2] = ds.coord(state.w) + hw - 1;
            coords[3] = ds.coord(0) - hw;
            coords[4] = coords[2] - ts;
            coords[5] = coords[3] + ts;
            coords[8] = ds.coord(0) - hw;
            coords[9] = ds.coord(state.h) + hw - 1;
            coords[6] = coords[8] + ts;
            coords[7] = coords[9] - ts;
            if dr.modern() {
                // The app's look: a rounded outline in place of the recess.
                let at = ds.coord(0) - hw;
                dr.frame(at, at, state.w * ts + 2 * hw, state.h * ts + 2 * hw, hw, COL_LOWLIGHT);
            } else {
                dr.polygon(&coords, COL_HIGHLIGHT, COL_HIGHLIGHT);

                coords[1] = ds.coord(0) - hw;
                coords[0] = ds.coord(0) - hw;
                dr.polygon(&coords, COL_LOWLIGHT, COL_LOWLIGHT);
            }

            // Arrows for making moves.
            for i in 0..state.w {
                draw_arrow(dr, ds, ds.coord(i), ds.coord(0), 1, 0, false);
                draw_arrow(dr, ds, ds.coord(i + 1), ds.coord(state.h), -1, 0, false);
            }
            for i in 0..state.h {
                draw_arrow(dr, ds, ds.coord(state.w), ds.coord(i), 0, 1, false);
                draw_arrow(dr, ds, ds.coord(0), ds.coord(i + 1), 0, -1, false);
            }

            ds.started = true;
        }

        // Cursor (highlighted arrow around the edge).
        let (cur_x, cur_y) = if ui.cur_visible { (ui.cur_x, ui.cur_y) } else { (-1, -1) };
        let cursor_moved = cur_x != ds.cur_x || cur_y != ds.cur_y;
        if cursor_moved {
            // Redraw two arrows: the current one and the previous one.
            draw_arrow_for_cursor(dr, ds, cur_x, cur_y, true);
            draw_arrow_for_cursor(dr, ds, ds.cur_x, ds.cur_y, false);
        }

        // Now draw each tile.
        dr.clip(ds.coord(0), ds.coord(0), ts * state.w, ts * state.h);

        for i in 0..state.n {
            let iu = i as usize;
            // What should be displayed here: a tile, or -1 for a
            // transition between two tiles, which is always drawn.
            let mut t = match oldstate {
                Some(old) if old.tiles[iu] != state.tiles[iu] => -1,
                _ => state.tiles[iu],
            };
            let t0 = t;

            if ds.bgcolour != bgcolour
                || ds.tiles[iu] != t
                || ds.tiles[iu] == -1
                || t == -1
                || (cursor_moved
                    && (state.tile_cursor(i, ds.cur_x, ds.cur_y) || state.tile_cursor(i, cur_x, cur_y)))
            {
                let (x, y, x2, y2);
                if t == -1 {
                    let old = oldstate.expect("a transition has an old state");
                    let sense = if dir < 0 { -old.last_movement_sense } else { state.last_movement_sense };

                    t = state.tiles[iu];

                    // Where this tile is in the old and new states.
                    let x1 = ds.coord(state.x(i));
                    let y1 = ds.coord(state.y(i));
                    let j =
                        old.tiles.iter().position(|&o| o == t).expect("tile exists in the old state") as i32;
                    let x0 = ds.coord(state.x(j));
                    let y0 = ds.coord(state.y(j));

                    // A tile that wrapped round the edge moves one step
                    // the other way, and is drawn at both ends.
                    let mut dx = x1 - x0;
                    if dx != 0 && dx != ts * sense {
                        dx = if dx < 0 { dx + ts * state.w } else { dx - ts * state.w };
                    }
                    let mut dy = y1 - y0;
                    if dy != 0 && dy != ts * sense {
                        dy = if dy < 0 { dy + ts * state.h } else { dy - ts * state.h };
                    }

                    let c = (animtime / ANIM_TIME).clamp(0.0, 1.0);
                    x = x0 + (c * dx as f32) as i32;
                    y = y0 + (c * dy as f32) as i32;
                    x2 = x1 - dx + (c * dx as f32) as i32;
                    y2 = y1 - dy + (c * dy as f32) as i32;
                } else {
                    x = ds.coord(state.x(i));
                    y = ds.coord(state.y(i));
                    x2 = -1;
                    y2 = -1;
                }

                let colour =
                    if x2 == -1 && state.tile_cursor(i, cur_x, cur_y) { COL_LOWLIGHT } else { bgcolour };
                draw_tile(dr, ds, x, y, t, colour);

                if x2 != -1 || y2 != -1 {
                    draw_tile(dr, ds, x2, y2, t, bgcolour);
                }
            }
            ds.tiles[iu] = t0;
        }

        ds.cur_x = cur_x;
        ds.cur_y = cur_y;

        dr.unclip();

        ds.bgcolour = bgcolour;

        // Don't show the new status until the new state is showing too,
        // after the animation has finished.
        let shown = oldstate.unwrap_or(state);
        let status = if shown.used_solve {
            format!("Moves since auto-solve: {}", shown.movecount - shown.completed)
        } else {
            let mut s = if shown.completed != 0 {
                format!("COMPLETED!Moves: {}", shown.completed)
            } else {
                format!("Moves: {}", shown.movecount)
            };
            if shown.movetarget != 0 {
                let _ = write!(s, " (target {})", shown.movetarget);
            }
            s
        };
        dr.status_bar(&status);
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        ANIM_TIME
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        if old.completed == 0 && new.completed != 0 && !old.used_solve && !new.used_solve {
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
        ui.cur_visible.then(|| (ds.coord(ui.cur_x), ds.coord(ui.cur_y), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        (state.completed != 0) as i32
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    let (w, h) = (state.w, state.h);
    let ts = ds.tilesize;
    board.grid(h, w);
    for i in 0..state.n {
        let (x, y) = (i % w, i / w);
        // A touch on a tile does nothing: the arrows round the edge slide
        // a whole row or column, which goes round at the ends.
        board.square(y, x, (ds.coord(x), ds.coord(y)), ts, format!("tile {}", state.tiles[i as usize]));
    }
    let mut arrow = |id: i32, x: i32, y: i32, text: String| {
        board.thing(w * h + id, (ds.coord(x), ds.coord(y), ts, ts), text);
    };
    for y in 0..h {
        arrow(y, -1, y, format!("slide row {} left", y + 1));
        arrow(h + y, w, y, format!("slide row {} right", y + 1));
    }
    for x in 0..w {
        arrow(2 * h + x, x, -1, format!("slide column {} up", x + 1));
        arrow(2 * h + w + x, x, h, format!("slide column {} down", x + 1));
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Sixteen", State, DrawState, Ui, describe);

crate::export_game!(sixteen, Sixteen);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_sixteen: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_sixteen) }
    }

    #[test]
    fn matches_c_on_presets_and_odd_sizes() {
        let sizes = [
            None,
            Some("3x3"),
            Some("4x3"),
            Some("5x4"),
            Some("5x5"),
            Some("2x2"),
            Some("2x7"),
            Some("9x3"),
            Some("6"),
        ];
        for params in sizes {
            for seed in 0..12 {
                compare(c(), &sixteen, params, &format!("seed{seed}"), seed, 120, "");
            }
        }
    }

    #[test]
    fn matches_c_with_a_move_target() {
        for params in ["4x4m1", "4x4m2", "3x3m10", "5x4m40", "2x2m7", "7x7m300", "3x5m1000"] {
            for seed in 0..8 {
                compare(c(), &sixteen, Some(params), &format!("target{seed}"), seed, 100, "");
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (params, steps) in [("31x29", 60), ("64x48", 40), ("101x99", 12), ("100x100m5000", 12)] {
            for seed in 0..2 {
                compare(c(), &sixteen, Some(params), &format!("big{seed}"), seed, steps, "");
            }
        }
    }

    #[test]
    fn rejects_bad_params_like_c() {
        for params in ["1x1", "1x5", "0", "x", "-3x4", "70000x70000", "4x", "4x4m-2", "4x4m", "abc"] {
            let a = Session::new(c(), Some(params), "s");
            let b = Session::new(&sixteen, Some(params), "s");
            assert_same(params, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn generated_games_are_valid_and_solvable() {
        let mut rs = RandomState::new(b"generate");
        for (w, h, movetarget) in
            [(2, 2, 0), (3, 3, 0), (5, 3, 0), (4, 5, 0), (7, 7, 0), (4, 4, 9), (5, 5, 30)]
        {
            let params = Params { w, h, movetarget };
            for _ in 0..25 {
                let desc = Sixteen::new_desc(&params, &mut rs, false).desc;
                assert_eq!(Sixteen::validate_desc(&params, desc.as_bytes()), None, "{desc}");
                let state = Sixteen::new_game(&params, desc.as_bytes());
                // Rotating a line of odd length is an even permutation,
                // so with both dimensions odd only even ones are solvable.
                if w % 2 == 1 && h % 2 == 1 {
                    let zero_based: Vec<i32> = state.tiles.iter().map(|t| t - 1).collect();
                    assert!(!permutation_is_odd(&zero_based), "{desc}");
                }
            }
        }
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let p = Params { w: 2, h: 2, movetarget: 0 };
        let check = |desc: &str| Sixteen::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("1,2,3,4"), None);
        assert_eq!(check("1,2,3,"), Some("Not enough numbers in string"));
        assert_eq!(check("1,2;3,4"), Some("Expected comma after number"));
        assert_eq!(check("1,2,3,4,"), Some("Excess junk at end of string"));
        assert_eq!(check("1,2,3,0"), Some("Number out of range"));
        assert_eq!(check("1,2,3,5"), Some("Number out of range"));
        assert_eq!(check("1,2,2,4"), Some("Number used twice"));
    }

    #[test]
    fn rows_and_columns_rotate_with_wraparound() {
        let p = Params { w: 3, h: 2, movetarget: 0 };
        let state = Sixteen::new_game(&p, b"1,2,3,4,5,6");
        let right = Sixteen::execute_move(&state, b"R0,1").unwrap();
        assert_eq!(right.tiles, [3, 1, 2, 4, 5, 6]);
        let left = Sixteen::execute_move(&right, b"R0,-1").unwrap();
        assert_eq!(left.tiles, state.tiles);
        assert_eq!(left.movecount, 2);
        assert_eq!(left.completed, 2);
        let down = Sixteen::execute_move(&state, b"C2,+1").unwrap();
        assert_eq!(down.tiles, [1, 2, 6, 4, 5, 3]);
        assert_eq!(down.completed, 0);

        for bad in ["R2,1", "C3,1", "R-1,1", "R0", "X0,1", "", "R,1", "C0,9"] {
            assert!(Sixteen::execute_move(&state, bad.as_bytes()).is_none(), "{bad}");
        }
    }

    #[test]
    fn solve_gives_the_finished_board() {
        let p = Params { w: 4, h: 3, movetarget: 0 };
        let state = Sixteen::new_game(&p, b"5,1,2,3,12,6,7,4,9,10,11,8");
        let solved = Sixteen::execute_move(&state, b"S").unwrap();
        assert_eq!(Sixteen::status(&solved), 1);
        assert!(solved.used_solve);
        assert_eq!(Sixteen::text_format(&solved), " 1  2  3  4\n 5  6  7  8\n 9 10 11 12\n");
    }

    #[test]
    fn params_round_trip() {
        for (text, w, h, m, encoded) in [
            ("4x4", 4, 4, 0, "4x4"),
            ("7", 7, 7, 0, "7x7"),
            ("12x3m9", 12, 3, 9, "12x3m9"),
            ("5m3", 5, 5, 3, "5x5m3"),
        ] {
            let mut p = Sixteen::default_params();
            Sixteen::decode_params(&mut p, text.as_bytes());
            assert_eq!(p, Params { w, h, movetarget: m });
            assert_eq!(Sixteen::encode_params(&p, true), encoded);
        }
    }
}
