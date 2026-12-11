//! Fifteen: the classic sliding-tile puzzle.
//!
//! Ported from `fifteen.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{ConfigItem, ConfigValues, Drawing, Frontend, Game, KeyLabel, Move, NewDesc};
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

const PREF_ARROW_SEMANTICS: usize = 0;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub w: i32,
    pub h: i32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    w: i32,
    h: i32,
    n: i32,
    /// The tile at each position, row by row; 0 is the gap.
    tiles: Vec<i32>,
    gap_pos: i32,
    /// Move count at the time of completion, or 0 if not yet completed.
    completed: i32,
    /// Suppresses the completion flash.
    used_solve: bool,
    movecount: i32,
}

impl State {
    fn x(&self, i: i32) -> i32 {
        i % self.w
    }
    fn y(&self, i: i32) -> i32 {
        i / self.w
    }
}

pub struct Ui {
    /// User preference: the arrow keys say which way the _gap_ moves,
    /// instead of which way a tile moves into it.
    invert_cursor: bool,
}

pub struct DrawState {
    started: bool,
    bgcolour: i32,
    tiles: Vec<i32>,
    tilesize: i32,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize / 2
    }
    fn highlight_width(&self) -> i32 {
        self.tilesize / 20
    }
    fn coord(&self, x: i32) -> i32 {
        x * self.tilesize + self.border()
    }
    fn tile_at(&self, x: i32) -> i32 {
        (x - self.border() + self.tilesize) / self.tilesize - 1
    }
}

const PRESETS: [Params; 3] = [Params { w: 4, h: 4 }, Params { w: 5, h: 5 }, Params { w: 6, h: 6 }];

/// The parity a solvable arrangement must have when the gap is at `gap`:
/// the chessboard parity of the gap square (bottom right counts as even),
/// combined with the parity of the number of squares.
fn required_parity(w: i32, h: i32, gap: i32) -> bool {
    (((gap % w - (w - 1)) ^ (gap / w - (h - 1)) ^ (w * h + 1)) & 1) != 0
}

fn is_completed(tiles: &[i32]) -> bool {
    let n = tiles.len();
    tiles.iter().enumerate().all(|(p, &t)| t == if p < n - 1 { p as i32 + 1 } else { 0 })
}

fn flip_cursor(button: i32) -> i32 {
    match button {
        ffi::CURSOR_UP => ffi::CURSOR_DOWN,
        ffi::CURSOR_DOWN => ffi::CURSOR_UP,
        ffi::CURSOR_LEFT => ffi::CURSOR_RIGHT,
        ffi::CURSOR_RIGHT => ffi::CURSOR_LEFT,
        _ => 0,
    }
}

/// When w = 3 and h = 2, the tile going in the top left corner is at
/// (ax, ay), the tile going in the bottom left corner is at (bx, by) and
/// the gap is at (gx, gy): which way to move. Returns (dx, dy).
fn next_move_3x2(ax: i32, ay: i32, bx: i32, by: i32, gx: i32, gy: i32) -> (i32, i32) {
    // Hard-coded shortest solutions.
    #[rustfmt::skip]
    const MOVE: [u8; 120] = [
        1,2,0,1,2,2,
        2,0,0,2,0,0,
        0,0,2,0,2,0,
        0,0,0,2,0,2,
        2,0,0,0,2,0,

        0,3,0,1,1,1,
        3,0,3,2,1,2,
        2,1,1,0,1,0,
        2,1,2,1,0,1,
        1,2,0,2,1,2,

        0,1,3,1,3,0,
        1,3,1,3,0,3,
        0,0,3,3,0,0,
        0,0,0,1,2,1,
        3,0,0,1,1,1,

        3,1,1,1,3,0,
        1,1,1,1,1,1,
        1,3,1,1,3,0,
        1,1,3,3,1,3,
        1,3,0,0,0,0,
    ];
    const D: [(i32, i32); 4] = [(1, 0), (-1, 0), (0, 1), (0, -1)];

    let ea = 3 * ay + ax;
    let mut eb = 3 * by + bx;
    let mut eg = 3 * gy + gx;
    if eb > ea {
        eb -= 1;
    }
    if eg > ea {
        eg -= 1;
    }
    if eg > eb {
        eg -= 1;
    }
    D[MOVE[(ea + eb * 6 + eg * 5 * 6) as usize] as usize]
}

/// One step of the greedy solver. The next tile to place is at (nx, ny)
/// and belongs at (tx, ty); the one after it is at (ox, oy); the gap is at
/// (gx, gy); the board is `w` wide. Returns the direction (dx, dy) in which
/// to move the gap.
fn next_move(nx: i32, ny: i32, ox: i32, oy: i32, gx: i32, gy: i32, tx: i32, ty: i32, w: i32) -> (i32, i32) {
    let to_tile_x = if gx < nx { 1 } else { -1 };
    let to_goal_x = if gx < tx { 1 } else { -1 };
    let gap_x_on_goal_side = (nx - tx) * (nx - gx) > 0;

    assert!(nx != tx || ny != ty); // not already in place
    assert!(nx != gx || ny != gy); // not placing the gap
    assert!(ty <= ny); // because we're greedy (and flipping)
    assert!(ty <= gy); // because we're greedy (and flipping)

    // Handles the end of a row, when the last two tiles are in the top
    // right 2x3 box.
    if tx == w - 2
        && ny <= ty + 2
        && (nx == tx || nx == tx + 1)
        && oy <= ty + 2
        && (ox == tx || ox == tx + 1)
        && gy <= ty + 2
        && (gx == tx || gx == tx + 1)
    {
        let (dy, dx) = next_move_3x2(oy - ty, tx + 1 - ox, ny - ty, tx + 1 - nx, gy - ty, tx + 1 - gx);
        return (-dx, dy);
    }

    if tx == w - 1 {
        return if ny <= ty + 2 && (nx == tx || nx == tx - 1) && gy <= ty + 2 && (gx == tx || gx == tx - 1) {
            let (dy, dx) = next_move_3x2(ny - ty, tx - nx, 0, 1, gy - ty, tx - gx);
            (-dx, dy)
        } else if gy == ty {
            (0, 1)
        } else if nx != tx || ny != ty + 1 {
            let (dx, dy) = next_move((w - 1) - nx, ny, -1, -1, (w - 1) - gx, gy, 0, ty + 1, -1);
            (-dx, dy)
        } else if gx == nx {
            (0, -1)
        } else {
            (1, 0)
        };
    }

    // Note that moving up is unsafe when gy = ty + 1 and gx < tx.
    if gy < ny {
        if nx == gx || (gy == ty && gx == tx) {
            (0, 1)
        } else if !gap_x_on_goal_side {
            (to_tile_x, 0)
        } else if ny - ty > (nx - tx).abs() {
            (to_tile_x, 0)
        } else {
            (0, 1)
        }
    } else if gy == ny {
        if nx == tx {
            // then we know ny > ty
            if gx > nx || ny > ty + 1 {
                (0, -1) // ... so this is safe
            } else {
                (0, 1)
            }
        } else if gap_x_on_goal_side {
            (to_tile_x, 0)
        } else if gy == ty || (gy == ty + 1 && gx < tx) {
            (0, 1)
        } else {
            (0, -1)
        }
    } else if nx == tx {
        // gy > ny
        if gx > nx {
            (0, -1)
        } else {
            (1, 0)
        }
    } else if gx == nx {
        (to_goal_x, 0)
    } else if gap_x_on_goal_side {
        if gy == ty + 1 && gx < tx {
            (to_tile_x, 0)
        } else {
            (0, -1)
        }
    } else if ny - ty > (nx - tx).abs() {
        (0, -1)
    } else {
        (to_tile_x, 0)
    }
}

/// Where to move the gap next to make progress towards the solution, or
/// `None` if every tile is already in place.
///
/// The overall process: find the next piece to be put in its place; move
/// it diagonally towards its place; then horizontally or vertically (with
/// special handling of the last two tiles of each row or column).
fn compute_hint(state: &State) -> Option<(i32, i32)> {
    let gx = state.x(state.gap_pos);
    let gy = state.y(state.gap_pos);
    let (w, h) = (state.w, state.h);
    let n = w * h;

    // Find the next piece: if there are no more unfinished columns than
    // rows, fill the top-most row, left to right; otherwise fill the
    // left-most column, top to bottom.
    let (mut next_piece, mut next_piece_2) = (0, 0);
    let (mut solr, mut solc) = (0, 0);
    let (mut unsolved_rows, mut unsolved_cols) = (h, w);

    'search: while solr < h && solc < w {
        let start = solr * w + solc;
        let (step, stop) =
            if unsolved_cols <= unsolved_rows { (1, unsolved_cols) } else { (w, unsolved_rows) };
        for i in 0..stop {
            let j = start + i * step;
            if state.tiles[j as usize] != j + 1 {
                next_piece = j + 1;
                next_piece_2 = next_piece + step;
                break 'search;
            }
        }
        if unsolved_cols <= unsolved_rows {
            solr += 1;
            unsolved_rows -= 1;
        } else {
            solc += 1;
            unsolved_cols -= 1;
        }
    }

    if next_piece == n {
        return None;
    }

    // Move the next piece towards its place.
    let find = |piece: i32| -> i32 { state.tiles.iter().position(|&t| t == piece).map_or(n, |i| i as i32) };
    let tx = state.x(next_piece - 1); // where we're going
    let ty = state.y(next_piece - 1);
    let i = find(next_piece);
    let (nx, ny) = (state.x(i), state.y(i)); // where we're at
    let i = find(next_piece_2);
    let (ox, oy) = (state.x(i), state.y(i));

    let (dx, dy) = if unsolved_cols <= unsolved_rows {
        next_move(nx, ny, ox, oy, gx, gy, tx, ty, w)
    } else {
        let (dy, dx) = next_move(ny, nx, oy, ox, gy, gx, ty, tx, h);
        (dx, dy)
    };

    assert!(dx != 0 || dy != 0);
    Some((gx + dx, gy + dy))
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

pub struct Fifteen;

impl Game for Fifteen {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Fifteen";
    const WINHELP_TOPIC: &'static CStr = c"games.fifteen";
    const HTMLHELP_TOPIC: &'static CStr = c"fifteen";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const HAS_PREFS: bool = true;

    fn default_params() -> Params {
        Params { w: 4, h: 4 }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let p = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((format!("{}x{}", p.w, p.h), p.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string);
        params.h = params.w;
        let rest = &string[digits(string)..];
        if let Some(height) = rest.strip_prefix(b"x") {
            params.h = atoi(height);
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
        Params { w: atoi(cfg.string(0)), h: atoi(cfg.string(1)) }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.w < 2 || params.h < 2 {
            return Some(c"Width and height must both be at least two");
        }
        if params.w > i32::MAX / params.h {
            return Some(c"Width times height must not be unreasonably large");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let n = (params.w * params.h) as usize;
        let mut tiles = vec![-1i32; n];
        let mut used = vec![false; n];

        loop {
            tiles.fill(-1);
            used.fill(false);

            let gap = rs.upto(n as _) as usize;
            tiles[gap] = 0;
            used[0] = true;

            // Place everything else except the last two tiles.
            let mut x = 0;
            let mut i = n - 1;
            while i > 2 {
                let mut k = rs.upto(i as _) as i64;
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
            let parity = required_parity(params.w, params.h, gap as i32);
            tiles[x1] = p1 as i32;
            tiles[x2] = p2 as i32;
            if permutation_is_odd(&tiles) != parity {
                tiles[x1] = p2 as i32;
                tiles[x2] = p1 as i32;
                debug_assert!(permutation_is_odd(&tiles) == parity);
            }

            if !is_completed(&tiles) {
                break;
            }
        }

        // The description is the tile array as comma-separated integers.
        let mut desc = String::new();
        for (i, t) in tiles.iter().enumerate() {
            if i > 0 {
                desc.push(',');
            }
            let _ = write!(desc, "{t}");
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
            if n < 0 || n >= area {
                return Some(c"Number out of range");
            }
            if used[n as usize] {
                return Some(c"Number used twice");
            }
            used[n as usize] = true;

            p = rest.strip_prefix(b",").unwrap_or(rest);
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let n = params.w * params.h;
        let mut tiles = Vec::with_capacity(n as usize);
        let mut gap_pos = 0;
        let mut p = desc;
        for i in 0..n {
            assert!(!p.is_empty());
            let t = atoi(p);
            if t == 0 {
                gap_pos = i;
            }
            tiles.push(t);
            let len = p.iter().take_while(|&&c| c != b',').count();
            p = &p[len..];
            p = p.strip_prefix(b",").unwrap_or(p);
        }
        assert!(p.is_empty());
        assert!(tiles[gap_pos as usize] == 0);

        State { w: params.w, h: params.h, n, tiles, gap_pos, completed: 0, used_solve: false, movecount: 0 }
    }

    fn solve(_orig: &State, _curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        Ok(String::from("S"))
    }

    fn text_format(state: &State) -> String {
        // Every number is padded to the width of the largest.
        let col = format!("{}", state.n - 1).len();
        let mut ret = String::with_capacity((state.h * state.w) as usize * (col + 1));
        for y in 0..state.h {
            for x in 0..state.w {
                let v = state.tiles[(state.w * y + x) as usize];
                if v == 0 {
                    let _ = write!(ret, "{:col$}", "");
                } else {
                    let _ = write!(ret, "{v:col$}");
                }
                ret.push(if x + 1 == state.w { '\n' } else { ' ' });
            }
        }
        ret
    }

    fn get_prefs(ui: &Ui) -> Vec<ConfigItem> {
        vec![ConfigItem::Choices {
            name: c"Sense of arrow keys",
            kw: Some(c"arrow-semantics"),
            names: c":Move the tile:Move the gap",
            kws: Some(c":tile:gap"),
            selected: ui.invert_cursor as i32,
        }]
    }

    fn set_prefs(ui: &mut Ui, cfg: &ConfigValues) {
        ui.invert_cursor = cfg.choice(PREF_ARROW_SEMANTICS) != 0;
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        let mut ui = Ui { invert_cursor: false };
        // The environment variable older versions used for this setting.
        let legacy = unsafe { ffi::getenv_bool(c"FIFTEEN_INVERT_CURSOR".as_ptr(), -1) };
        if legacy != -1 {
            ui.invert_cursor = legacy != 0;
        }
        ui
    }

    fn request_keys(_params: &Params) -> (Vec<KeyLabel>, i32) {
        (Vec::new(), ffi::ANDROID_ARROWS_ONLY)
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed != 0 && !new.used_solve && old.is_some_and(|old| old.completed == 0)
    }

    fn interpret_move(
        state: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        x: i32,
        y: i32,
        button: i32,
    ) -> Move {
        let cx = state.x(state.gap_pos);
        let cy = state.y(state.gap_pos);
        let (mut nx, mut ny) = (cx, cy);

        let button = button & !ffi::MOD_MASK;

        if button == ffi::LEFT_BUTTON {
            let Some(ds) = ds else { return Move::Unused };
            nx = ds.tile_at(x);
            ny = ds.tile_at(y);
            if nx < 0 || nx >= state.w || ny < 0 || ny >= state.h {
                return Move::Unused; // out of bounds
            }
        } else if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            // By default the arrow says which way a tile moves, which is
            // the opposite of the way the gap moves.
            let mut button = flip_cursor(button);
            if ui.invert_cursor {
                button = flip_cursor(button);
            }
            crate::game::move_cursor(button, &mut nx, &mut ny, state.w, state.h, false, None);
        } else if (button == 'h' as i32 || button == 'H' as i32) && state.completed == 0 {
            match compute_hint(state) {
                Some((hx, hy)) => {
                    nx = hx;
                    ny = hy;
                }
                None => return Move::NoEffect,
            }
        } else {
            return Move::Unused;
        }

        // Any click location should be equal to the gap location in
        // precisely one coordinate.
        if (cx == nx) ^ (cy == ny) {
            Move::Make(format!("M{nx},{ny}"))
        } else {
            Move::NoEffect
        }
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        if mv == b"S" {
            // Simply replace the grid with a solved one. This doesn't show
            // the player what they should have done, but it does give a
            // clean state from which to practise manoeuvres.
            let mut ret = from.clone();
            for (i, t) in ret.tiles.iter_mut().enumerate() {
                *t = (i as i32 + 1) % from.n;
            }
            ret.gap_pos = ret.n - 1;
            ret.used_solve = true;
            ret.completed = 1;
            ret.movecount = 1;
            return Some(ret);
        }

        let gx = from.x(from.gap_pos);
        let gy = from.y(from.gap_pos);

        let (dx, rest) = scan_int(mv.strip_prefix(b"M")?)?;
        let (dy, _) = scan_int(rest.strip_prefix(b",")?)?;
        if (dx == gx && dy == gy)
            || (dx != gx && dy != gy)
            || dx < 0
            || dx >= from.w
            || dy < 0
            || dy >= from.h
        {
            return None;
        }

        // The unit displacement from the original gap position towards
        // the new one.
        let ux = (dx - gx).signum();
        let uy = (dy - gy).signum();
        let up = uy * from.w + ux;

        let mut ret = from.clone();
        ret.gap_pos = dy * from.w + dx;
        ret.tiles[ret.gap_pos as usize] = 0;

        let mut p = from.gap_pos;
        while p != ret.gap_pos {
            ret.tiles[p as usize] = from.tiles[(p + up) as usize];
            ret.movecount += 1;
            p += up;
        }

        if ret.completed == 0 && is_completed(&ret.tiles) {
            ret.completed = ret.movecount;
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
            bgcolour: COL_BACKGROUND,
            tiles: vec![-1; (state.w * state.h) as usize],
            tilesize: 0, // not decided yet
        }
    }

    fn redraw(
        dr: &mut Drawing,
        ds: &mut DrawState,
        oldstate: Option<&State>,
        state: &State,
        _dir: i32,
        _ui: &Ui,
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

        if !ds.started && dr.modern() {
            // The app's look: a rounded outline in place of the recess.
            let (x, y) = (ds.coord(0) - hw, ds.coord(0) - hw);
            dr.frame(x, y, state.w * ts + 2 * hw, state.h * ts + 2 * hw, hw, COL_LOWLIGHT);
            ds.started = true;
        }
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
            dr.polygon(&coords, COL_HIGHLIGHT, COL_HIGHLIGHT);

            coords[1] = ds.coord(0) - hw;
            coords[0] = ds.coord(0) - hw;
            dr.polygon(&coords, COL_LOWLIGHT, COL_LOWLIGHT);

            ds.started = true;
        }

        // Draw each tile, in two passes to make animation easy: first
        // blank everything that moves, then draw the moving tiles on top.
        for pass in 0..2 {
            for i in 0..state.n {
                let iu = i as usize;
                // What should be displayed here: a tile, or -1 for a
                // transition between two tiles, which is always drawn.
                let mut t = match oldstate {
                    Some(old) if old.tiles[iu] != state.tiles[iu] => -1,
                    _ => state.tiles[iu],
                };
                let t0 = t;

                if ds.bgcolour != bgcolour || ds.tiles[iu] != t || ds.tiles[iu] == -1 || t == -1 {
                    let (x, y);
                    if t == -1 {
                        if pass == 0 {
                            // On the first pass, just blank the square.
                            x = ds.coord(state.x(i));
                            y = ds.coord(state.y(i));
                            t = 0;
                        } else {
                            t = state.tiles[iu];
                            // Don't bother moving the gap; just don't
                            // draw it.
                            if t == 0 {
                                continue;
                            }
                            // Where this tile is in the old and new
                            // states.
                            let old = oldstate.expect("a transition has an old state");
                            let x1 = ds.coord(state.x(i));
                            let y1 = ds.coord(state.y(i));
                            let j =
                                old.tiles.iter().position(|&o| o == t).expect("tile exists in the old state")
                                    as i32;
                            let x0 = ds.coord(state.x(j));
                            let y0 = ds.coord(state.y(j));

                            let c = (animtime / ANIM_TIME).clamp(0.0, 1.0);
                            x = x0 + (c * (x1 - x0) as f32) as i32;
                            y = y0 + (c * (y1 - y0) as f32) as i32;
                        }
                    } else {
                        if pass == 0 {
                            continue;
                        }
                        x = ds.coord(state.x(i));
                        y = ds.coord(state.y(i));
                    }
                    draw_tile(dr, ds, x, y, t, bgcolour);
                }
                ds.tiles[iu] = t0;
            }
        }
        ds.bgcolour = bgcolour;

        // Don't show the new status until the new state is showing too,
        // after the animation has finished.
        let shown = oldstate.unwrap_or(state);
        let status = if shown.used_solve {
            format!("Moves since auto-solve: {}", shown.movecount - shown.completed)
        } else if shown.completed != 0 {
            format!("COMPLETED! Moves: {}", shown.completed)
        } else {
            format!("Moves: {}", shown.movecount)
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
        _ui: &Ui,
        ds: &DrawState,
        state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        Some((ds.coord(state.x(state.gap_pos)), ds.coord(state.y(state.gap_pos)), ds.tilesize, ds.tilesize))
    }

    fn status(state: &State) -> i32 {
        (state.completed != 0) as i32
    }
}

crate::export_game!(fifteen, Fifteen);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the tiles are counted
// off. Each is marked in the victory colour in order, from 1 to the
// last, with a sparkle.

use crate::celebrate as party;

const SCENE_SWEEP: f32 = 2.2;

fn scene_length(_state: &State) -> f32 {
    SCENE_SWEEP + 0.8
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize;
    let n = state.n.max(1) as f32;
    for (i, &tile) in state.tiles.iter().enumerate() {
        if tile == 0 {
            continue;
        }
        let (x, y) = (i as i32 % state.w, i as i32 / state.w);
        let since = t - SCENE_SWEEP * (tile - 1) as f32 / n;
        party::mark(dr, ds.coord(x), ds.coord(y), ts, since, true);
    }
    dr.update(0, 0, state.w * ds.tilesize + 2 * ds.border(), state.h * ds.tilesize + 2 * ds.border());
}

pub static SCENE: party::Scene = crate::scene!(c"Fifteen", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_fifteen: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_fifteen) }
    }

    #[test]
    fn matches_c_on_presets_and_odd_sizes() {
        for params in [
            None,
            Some("4x4"),
            Some("5x5"),
            Some("6x6"),
            Some("2x2"),
            Some("3x2"),
            Some("2x3"),
            Some("7x3"),
            Some("3x9"),
            Some("10"),
        ] {
            for seed in 0..12 {
                compare(c(), &fifteen, params, &format!("seed{seed}"), seed, 120, "hH");
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (params, steps) in [("30x30", 60), ("64x48", 40), ("100x100", 16)] {
            for seed in 0..2 {
                compare(c(), &fifteen, Some(params), &format!("big{seed}"), seed, steps, "h");
            }
        }
    }

    #[test]
    fn matches_c_when_following_hints_to_the_end() {
        for params in ["2x2", "3x3", "4x4", "5x3", "3x5", "6x6", "9x7"] {
            for seed in 0..6 {
                let seed = format!("hint{seed}");
                let mut a = Session::new(c(), Some(params), &seed);
                let mut b = Session::new(&fifteen, Some(params), &seed);
                let mut moves = 0;
                while b.status() == 0 {
                    a.key(0, 0, 'h' as i32);
                    b.key(0, 0, 'h' as i32);
                    moves += 1;
                    assert!(moves < 20_000, "{params} {seed}: hints do not finish the puzzle");
                }
                assert_eq!(a.status(), 1);
                crate::harness::assert_same(&format!("{params} {seed}"), &a.transcript(), &b.transcript());
            }
        }
    }

    #[test]
    fn rejects_bad_params_like_c() {
        for params in ["1x1", "1x5", "0", "x", "-3x4", "70000x70000", "4x", "abc"] {
            let a = Session::new(c(), Some(params), "s");
            let b = Session::new(&fifteen, Some(params), "s");
            crate::harness::assert_same(params, &a.transcript(), &b.transcript());
        }
    }

    #[test]
    fn generated_games_are_valid_solvable_and_unsolved() {
        let mut rs = RandomState::new(b"generate");
        for (w, h) in [(2, 2), (3, 2), (2, 5), (4, 4), (7, 6), (25, 31)] {
            let params = Params { w, h };
            for _ in 0..25 {
                let desc = Fifteen::new_desc(&params, &mut rs, false).desc;
                assert_eq!(Fifteen::validate_desc(&params, desc.as_bytes()), None, "{desc}");
                let state = Fifteen::new_game(&params, desc.as_bytes());
                assert_eq!(state.completed, 0);
                assert!(!is_completed(&state.tiles));
                assert_eq!(permutation_is_odd(&state.tiles), required_parity(w, h, state.gap_pos), "{desc}");
            }
        }
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let p = Params { w: 2, h: 2 };
        let check = |desc: &str| Fifteen::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("1,2,3,0"), None);
        assert_eq!(check("1,2,3"), Some("Expected comma after number"));
        assert_eq!(check("1,2,3,"), Some("Not enough numbers in string"));
        assert_eq!(check("1,2;3,0"), Some("Expected comma after number"));
        assert_eq!(check("1,2,3,0,"), Some("Excess junk at end of string"));
        assert_eq!(check("1,2,3,4"), Some("Number out of range"));
        assert_eq!(check("1,2,2,0"), Some("Number used twice"));
        assert_eq!(check(""), Some("Not enough numbers in string"));
    }

    #[test]
    fn moves_slide_whole_rows_and_count_each_tile() {
        let p = Params { w: 3, h: 3 };
        let state = Fifteen::new_game(&p, b"1,2,3,4,5,6,0,7,8");
        let moved = Fifteen::execute_move(&state, b"M2,2").unwrap();
        assert_eq!(moved.tiles, [1, 2, 3, 4, 5, 6, 7, 8, 0]);
        assert_eq!(moved.movecount, 2);
        assert_eq!(moved.completed, 2);
        assert_eq!(Fifteen::status(&moved), 1);

        // Not in line with the gap, the gap itself, off the board, junk.
        for bad in ["M1,1", "M0,2", "M3,2", "M-1,2", "M0", "X0,0", "", "M,"] {
            assert!(Fifteen::execute_move(&state, bad.as_bytes()).is_none(), "{bad}");
        }
    }

    #[test]
    fn solve_gives_the_finished_board() {
        let p = Params { w: 4, h: 3 };
        let state = Fifteen::new_game(&p, b"5,1,2,3,0,6,7,4,9,10,11,8");
        let solved = Fifteen::execute_move(&state, b"S").unwrap();
        assert!(is_completed(&solved.tiles));
        assert!(solved.used_solve);
        assert_eq!(Fifteen::text_format(&solved), " 1  2  3  4\n 5  6  7  8\n 9 10 11   \n");
    }

    #[test]
    fn params_round_trip() {
        for (text, w, h) in [("4x4", 4, 4), ("7", 7, 7), ("12x3", 12, 3)] {
            let mut p = Fifteen::default_params();
            Fifteen::decode_params(&mut p, text.as_bytes());
            assert_eq!(p, Params { w, h });
            assert_eq!(Fifteen::encode_params(&p, true), format!("{w}x{h}"));
        }
    }
}
