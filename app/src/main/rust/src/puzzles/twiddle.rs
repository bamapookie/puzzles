//! Twiddle: rearrange a grid of numbered squares by rotating square blocks
//! of them.
//!
//! Ported from `twiddle.c` in Simon Tatham's Portable Puzzle Collection,
//! which adapted and generalised a door-unlocking puzzle in Metroid Prime 2.

use crate::ffi;
use crate::game::{move_cursor, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::sys;
use crate::util::{atoi, digits, scan_int};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::f32::consts::PI;
use core::ffi::CStr;
use core::fmt::Write;

const PREFERRED_TILE_SIZE: i32 = 48;
const ANIM_PER_BLKSIZE_UNIT: f32 = 0.13;
const FLASH_FRAME: f32 = 0.13;

const COL_BACKGROUND: i32 = 0;
const COL_TEXT: i32 = 1;
const COL_HIGHLIGHT: i32 = 2;
const COL_HIGHLIGHT_GENTLE: i32 = 3;
const COL_LOWLIGHT: i32 = 4;
const COL_LOWLIGHT_GENTLE: i32 = 5;
const COL_HIGHCURSOR: i32 = 6;
const COL_LOWCURSOR: i32 = 7;
const NCOLOURS: usize = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    pub w: i32,
    pub h: i32,
    /// Side of the blocks that rotate.
    pub n: i32,
    /// Every square in a row has the same number.
    pub rowsonly: bool,
    /// Squares must also end up the right way up.
    pub orientable: bool,
    /// If non-zero, the number of shuffling moves.
    pub movetarget: i32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    w: i32,
    h: i32,
    n: i32,
    orientable: bool,
    /// Four times the number on each square, plus its orientation (0-3).
    grid: Vec<i32>,
    /// Move count at the time of completion, or 0 if not yet completed.
    completed: i32,
    /// Suppresses the completion flash.
    used_solve: bool,
    movecount: i32,
    movetarget: i32,
    /// Top left corner and direction of the last rotation.
    lastx: i32,
    lasty: i32,
    lastr: i32,
}

pub struct Ui {
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
}

pub struct DrawState {
    started: bool,
    bgcolour: i32,
    grid: Vec<i32>,
    tilesize: i32,
    cur_x: i32,
    cur_y: i32,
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

const fn preset(w: i32, h: i32, n: i32, rowsonly: bool, orientable: bool) -> Params {
    Params { w, h, n, rowsonly, orientable, movetarget: 0 }
}

const PRESETS: [(&str, Params); 8] = [
    ("3x3 rows only", preset(3, 3, 2, true, false)),
    ("3x3 normal", preset(3, 3, 2, false, false)),
    ("3x3 orientable", preset(3, 3, 2, false, true)),
    ("4x4 normal", preset(4, 4, 2, false, false)),
    ("4x4 orientable", preset(4, 4, 2, false, true)),
    ("4x4, rotating 3x3 blocks", preset(4, 4, 3, false, false)),
    ("5x5, rotating 3x3 blocks", preset(5, 5, 3, false, false)),
    ("6x6, rotating 4x4 blocks", preset(6, 6, 4, false, false)),
];

/// Turns the orientation in the low two bits of `v` by `dir` quarter turns.
fn turn(v: i32, dir: i32) -> i32 {
    v ^ (((v + dir) ^ v) & 3)
}

/// Rotates the `n` by `n` block whose top left corner is at (x, y) by
/// `dir` quarter turns anticlockwise. (Using the centre would have
/// involved half-integers. Clicking in the centre is good for a user
/// interface, but too inconvenient to use internally.)
fn do_rotate(grid: &mut [i32], w: i32, h: i32, n: i32, orientable: bool, x: i32, y: i32, dir: i32) {
    assert!(x >= 0 && x + n <= w);
    assert!(y >= 0 && y + n <= h);
    let dir = dir & 3;
    if dir == 0 {
        return; // nothing to do
    }

    // The block's own top corner.
    let base = y * w + x;

    // To rotate in place, loop over about one quarter of the block and
    // permute each element within that quarter with the three it turns
    // into. The quarter is (n+1)/2 by n/2, which is exact for even n and
    // for odd n leaves out only the central square, which never moves.
    for i in 0..(n + 1) / 2 {
        for j in 0..n / 2 {
            let p = [j * w + i, i * w + (n - j - 1), (n - j - 1) * w + (n - i - 1), (n - i - 1) * w + j]
                .map(|offset| (base + offset) as usize);
            let g = p.map(|at| grid[at]);
            for k in 0..4 {
                let v = g[(k + dir as usize) & 3];
                grid[p[k]] = if orientable { turn(v, dir) } else { v };
            }
        }
    }

    // Don't forget the orientation of the centre square, if n is odd.
    if orientable && n & 1 != 0 {
        let centre = (base + n / 2 * (w + 1)) as usize;
        grid[centre] = turn(grid[centre], dir);
    }
}

/// Whether the numbers are in order and, if it matters, all upright.
fn grid_complete(grid: &[i32], orientable: bool) -> bool {
    grid.windows(2).all(|pair| pair[1] >= pair[0]) && !(orientable && grid.iter().any(|v| v & 3 != 0))
}

/// The geometry and shading of a block in mid-rotation.
struct Rotation {
    // Clip region.
    cx: i32,
    cy: i32,
    cw: i32,
    ch: i32,
    // Rotation origin.
    ox: i32,
    oy: i32,
    // Cosine and sine of the rotation angle.
    c: f32,
    s: f32,
    // Colours of the tile edges.
    lc: i32,
    rc: i32,
    tc: i32,
    bc: i32,
}

fn rotate(xy: &mut [i32], rot: Option<&Rotation>) {
    if let Some(rot) = rot {
        let xf = xy[0] as f32 - rot.ox as f32;
        let yf = xy[1] as f32 - rot.oy as f32;

        let xf2 = rot.c * xf + rot.s * yf;
        let yf2 = -rot.s * xf + rot.c * yf;

        // Round to nearest.
        xy[0] = (xf2 + rot.ox as f32 + 0.5) as i32;
        xy[1] = (yf2 + rot.oy as f32 + 0.5) as i32;
    }
}

const CUR_TOP: u32 = 1;
const CUR_RIGHT: u32 = 2;
const CUR_BOTTOM: u32 = 4;
const CUR_LEFT: u32 = 8;

fn draw_tile(
    dr: &mut Drawing,
    ds: &DrawState,
    state: &State,
    x: i32,
    y: i32,
    tile: i32,
    flash_colour: i32,
    rot: Option<&Rotation>,
    cedges: u32,
) {
    let ts = ds.tilesize;
    let hw = ds.highlight_width();
    let mut coords = [0; 8];

    // If we've been passed a rotation region but we're drawing a tile
    // which is outside it, we must draw it normally. This can occur if
    // we're cleaning up after a completion flash while a new move is also
    // being made.
    let rot = rot.filter(|r| !(x < r.cx || y < r.cy || x >= r.cx + r.cw || y >= r.cy + r.ch));

    if let Some(r) = rot {
        dr.clip(r.cx, r.cy, r.cw, r.ch);
    }

    // Each side of the tile's highlight is drawn separately, because
    // during rotation they all need different colours.
    let edge = |rotating: fn(&Rotation) -> i32, flag: u32, cursor: i32, normal: i32| match rot {
        Some(r) => rotating(r),
        None if cedges & flag != 0 => cursor,
        None => normal,
    };

    if dr.modern() {
        // The app's look: a flat tile, lighter than the board, with no
        // lit and shaded sides to keep track of as it turns.
        let face = if flash_colour == COL_BACKGROUND { COL_HIGHLIGHT } else { COL_BACKGROUND };
        if rot.is_some() {
            let gap = (ts * 7 / 200).max(1);
            for (k, (dx, dy)) in
                [(gap, gap), (gap, ts - 1 - gap), (ts - 1 - gap, ts - 1 - gap), (ts - 1 - gap, gap)]
                    .into_iter()
                    .enumerate()
            {
                coords[2 * k] = x + dx;
                coords[2 * k + 1] = y + dy;
                rotate(&mut coords[2 * k..], rot);
            }
            dr.polygon(&coords, face, COL_LOWLIGHT);
        } else {
            dr.tile(x, y, ts, ts, face, COL_LOWLIGHT, COL_BACKGROUND);
            // The sides of the block the cursor is on.
            // Kept inside the tile, so that drawing the tile again
            // takes them away.
            let t = (hw as f32 * 0.6).max(1.0);
            let inset = (t / 2.0) as i32 + 1;
            let (l, r) = ((x + inset) as f32, (x + ts - 2 - inset) as f32);
            let (tp, bt) = ((y + inset) as f32, (y + ts - 2 - inset) as f32);
            for (flag, x1, y1, x2, y2) in [
                (CUR_TOP, l, tp, r, tp),
                (CUR_BOTTOM, l, bt, r, bt),
                (CUR_LEFT, l, tp, l, bt),
                (CUR_RIGHT, r, tp, r, bt),
            ] {
                if cedges & flag != 0 {
                    dr.thick_line(t, x1, y1, x2, y2, COL_LOWCURSOR);
                }
            }
        }
    } else {
        // The centre point is common to all sides.
        coords[4] = x + ts / 2;
        coords[5] = y + ts / 2;
        rotate(&mut coords[4..], rot);

        // Right side.
        coords[0] = x + ts - 1;
        coords[1] = y + ts - 1;
        rotate(&mut coords[0..], rot);
        coords[2] = x + ts - 1;
        coords[3] = y;
        rotate(&mut coords[2..], rot);
        let colour = edge(|r| r.rc, CUR_RIGHT, COL_LOWCURSOR, COL_LOWLIGHT);
        dr.polygon(&coords[..6], colour, colour);

        // Bottom side.
        coords[2] = x;
        coords[3] = y + ts - 1;
        rotate(&mut coords[2..], rot);
        let colour = edge(|r| r.bc, CUR_BOTTOM, COL_LOWCURSOR, COL_LOWLIGHT);
        dr.polygon(&coords[..6], colour, colour);

        // Left side.
        coords[0] = x;
        coords[1] = y;
        rotate(&mut coords[0..], rot);
        let colour = edge(|r| r.lc, CUR_LEFT, COL_HIGHCURSOR, COL_HIGHLIGHT);
        dr.polygon(&coords[..6], colour, colour);

        // Top side.
        coords[2] = x + ts - 1;
        coords[3] = y;
        rotate(&mut coords[2..], rot);
        let colour = edge(|r| r.tc, CUR_TOP, COL_HIGHCURSOR, COL_HIGHLIGHT);
        dr.polygon(&coords[..6], colour, colour);

        // Now the main blank area in the centre of the tile.
        if rot.is_some() {
            coords[0] = x + hw;
            coords[1] = y + hw;
            rotate(&mut coords[0..], rot);
            coords[2] = x + hw;
            coords[3] = y + ts - 1 - hw;
            rotate(&mut coords[2..], rot);
            coords[4] = x + ts - 1 - hw;
            coords[5] = y + ts - 1 - hw;
            rotate(&mut coords[4..], rot);
            coords[6] = x + ts - 1 - hw;
            coords[7] = y + hw;
            rotate(&mut coords[6..], rot);
            dr.polygon(&coords, flash_colour, flash_colour);
        } else {
            dr.rect(x + hw, y + hw, ts - 2 * hw, ts - 2 * hw, flash_colour);
        }
    }

    // Next, the triangle that shows the orientation.
    if state.orientable {
        let (xdx, xdy, ydx, ydy) = match tile & 3 {
            0 => (1, 0, 0, 1),
            1 => (0, -1, 1, 0),
            2 => (-1, 0, 0, -1),
            _ => (0, 1, -1, 0),
        };

        let cx = x + ts / 2;
        let cy = y + ts / 2;
        let displ = ts / 2 - hw - 2;
        let displ2 = ts / 3 - hw;

        coords[0] = cx - displ * xdx + displ2 * ydx;
        coords[1] = cy - displ * xdy + displ2 * ydy;
        rotate(&mut coords[0..], rot);
        coords[2] = cx + displ * xdx + displ2 * ydx;
        coords[3] = cy + displ * xdy + displ2 * ydy;
        rotate(&mut coords[2..], rot);
        coords[4] = cx - displ * ydx;
        coords[5] = cy - displ * ydy;
        rotate(&mut coords[4..], rot);
        dr.polygon(&coords[..6], COL_LOWLIGHT_GENTLE, COL_LOWLIGHT_GENTLE);
    }

    coords[0] = x + ts / 2;
    coords[1] = y + ts / 2;
    rotate(&mut coords[0..], rot);
    dr.text(
        coords[0],
        coords[1],
        ffi::FONT_VARIABLE,
        ts / 3,
        ffi::ALIGN_VCENTRE | ffi::ALIGN_HCENTRE,
        COL_TEXT,
        &format!("{}", tile / 4),
    );

    if rot.is_some() {
        dr.unclip();
    }

    dr.update(x, y, ts, ts);
}

/// The shade of a tile edge that faces in direction `angle`, as lit from
/// the top left.
fn highlight_colour(angle: f32) -> i32 {
    #[rustfmt::skip]
    const COLOURS: [i32; 32] = [
        COL_LOWLIGHT,
        COL_LOWLIGHT_GENTLE, COL_LOWLIGHT_GENTLE, COL_LOWLIGHT_GENTLE,
        COL_HIGHLIGHT_GENTLE, COL_HIGHLIGHT_GENTLE, COL_HIGHLIGHT_GENTLE,
        COL_HIGHLIGHT, COL_HIGHLIGHT, COL_HIGHLIGHT, COL_HIGHLIGHT, COL_HIGHLIGHT,
        COL_HIGHLIGHT, COL_HIGHLIGHT, COL_HIGHLIGHT, COL_HIGHLIGHT, COL_HIGHLIGHT,
        COL_HIGHLIGHT_GENTLE, COL_HIGHLIGHT_GENTLE, COL_HIGHLIGHT_GENTLE,
        COL_LOWLIGHT_GENTLE, COL_LOWLIGHT_GENTLE, COL_LOWLIGHT_GENTLE,
        COL_LOWLIGHT, COL_LOWLIGHT, COL_LOWLIGHT, COL_LOWLIGHT, COL_LOWLIGHT,
        COL_LOWLIGHT, COL_LOWLIGHT, COL_LOWLIGHT, COL_LOWLIGHT,
    ];
    COLOURS[(((angle + 2.0 * PI) / (PI / 16.0)) as i32 & 31) as usize]
}

/// How long a rotation takes to animate: longer for bigger blocks.
fn anim_length(state: &State) -> f32 {
    (ANIM_PER_BLKSIZE_UNIT as f64 * unsafe { sys::sqrt((state.n - 1) as f64) }) as f32
}

pub struct Twiddle;

impl Game for Twiddle {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Twiddle";
    const WINHELP_TOPIC: &'static CStr = c"games.twiddle";
    const HTMLHELP_TOPIC: &'static CStr = c"twiddle";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = true;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;
    const HAS_KEY_LABELS: bool = true;

    fn default_params() -> Params {
        preset(3, 3, 2, false, false)
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let (title, params) = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((String::from(*title), params.clone()))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        params.w = atoi(string);
        params.h = params.w;
        params.n = 2;
        params.rowsonly = false;
        params.orientable = false;
        params.movetarget = 0;
        let mut rest = &string[digits(string)..];
        if let Some(height) = rest.strip_prefix(b"x") {
            params.h = atoi(height);
            rest = &height[digits(height)..];
        }
        if let Some(block) = rest.strip_prefix(b"n") {
            params.n = atoi(block);
            rest = &block[digits(block)..];
        }
        while let Some((&c, tail)) = rest.split_first() {
            rest = tail;
            match c {
                b'r' => params.rowsonly = true,
                b'o' => params.orientable = true,
                b'm' => {
                    params.movetarget = atoi(rest);
                    rest = &rest[digits(rest)..];
                }
                _ => {}
            }
        }
    }

    fn encode_params(params: &Params, _full: bool) -> String {
        let mut buf = format!(
            "{}x{}n{}{}{}",
            params.w,
            params.h,
            params.n,
            if params.rowsonly { "r" } else { "" },
            if params.orientable { "o" } else { "" }
        );
        // The shuffle limit is always included, because it also gives the
        // target move count.
        if params.movetarget != 0 {
            let _ = write!(buf, "m{}", params.movetarget);
        }
        buf
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        vec![
            ConfigItem::String { name: c"Width", kw: None, value: format!("{}", params.w) },
            ConfigItem::String { name: c"Height", kw: None, value: format!("{}", params.h) },
            ConfigItem::String { name: c"Rotating block size", kw: None, value: format!("{}", params.n) },
            ConfigItem::Boolean { name: c"One number per row", kw: None, value: params.rowsonly },
            ConfigItem::Boolean { name: c"Orientation matters", kw: None, value: params.orientable },
            ConfigItem::String {
                name: c"Number of shuffling moves",
                kw: None,
                value: format!("{}", params.movetarget),
            },
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            w: atoi(cfg.string(0)),
            h: atoi(cfg.string(1)),
            n: atoi(cfg.string(2)),
            rowsonly: cfg.boolean(3),
            orientable: cfg.boolean(4),
            movetarget: atoi(cfg.string(5)),
        }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.n < 2 {
            return Some(c"Rotating block size must be at least two");
        }
        if params.w < params.n {
            return Some(c"Width must be at least the rotating block size");
        }
        if params.h < params.n {
            return Some(c"Height must be at least the rotating block size");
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
        let (w, h, n) = (params.w, params.h, params.n);
        let wh = w * h;

        // Set up a solved grid.
        let mut grid: Vec<i32> =
            (0..wh).map(|i| ((if params.rowsonly { i / w } else { i }) + 1) * 4).collect();

        // Shuffle it. This game is complex enough that its full symmetry
        // properties are hard to analyse (particularly at n=4 and above),
        // so do it the pedestrian way: make a long sequence of randomly
        // chosen moves.
        let mut total_moves = params.movetarget;
        if total_moves == 0 {
            // Add a random move to avoid parity issues.
            total_moves = w * h * n * n * 2 + rs.upto(2) as i32;
        }

        // Width and height of the space of rotation centres.
        let rw = w - n + 1;
        let rh = h - n + 1;
        loop {
            let mut prevmoves = vec![0i32; (rw * rh) as usize];

            for _ in 0..total_moves {
                let (mut x, mut y, mut r);
                loop {
                    x = rs.upto(rw as _) as i32;
                    y = rs.upto(rh as _) as i32;
                    r = 2 * rs.upto(2) as i32 - 1;

                    // See if any previous rotation has happened at this
                    // point which nothing has overlapped since. If so,
                    // ensure we haven't either undone a previous move or
                    // repeated one so many times that it turns into fewer
                    // moves in the inverse direction (i.e. three
                    // identical rotations).
                    let oldtotal = prevmoves[(y * rw + x) as usize];
                    let newtotal = oldtotal + r;

                    // When w == h == n there is no way to avoid moves
                    // repeating or undoing previous ones.
                    if !((w != n || h != n) && (newtotal.abs() < oldtotal.abs() || newtotal.abs() > 2)) {
                        break;
                    }
                }

                do_rotate(&mut grid, w, h, n, params.orientable, x, y, r);

                // Log the rotation, for inversion detection in the next
                // move. Also zero a section of the array, because any
                // rotation area which overlaps this one is now entirely
                // safe to perform further moves in. Two rotation areas
                // overlap if their top left coordinates differ by
                // strictly less than n in both directions.
                prevmoves[(y * rw + x) as usize] += r;
                for dy in -n + 1..=n - 1 {
                    if y + dy < 0 || y + dy >= rh {
                        continue;
                    }
                    for dx in -n + 1..=n - 1 {
                        if x + dx < 0 || x + dx >= rw {
                            continue;
                        }
                        if dx == 0 && dy == 0 {
                            continue;
                        }
                        prevmoves[((y + dy) * rw + (x + dx)) as usize] = 0;
                    }
                }
            }

            if !grid_complete(&grid, params.orientable) {
                break;
            }
        }

        // The description is the grid as a sequence of integers,
        // separated by commas, or if the puzzle is orientable followed by
        // the orientation letters `u', `d', `l' and `r'.
        let mut desc = String::new();
        for (i, v) in grid.iter().enumerate() {
            if params.orientable {
                let _ = write!(desc, "{}{}", v / 4, b"uldr"[(v & 3) as usize] as char);
            } else {
                if i > 0 {
                    desc.push(',');
                }
                let _ = write!(desc, "{}", v / 4);
            }
        }
        NewDesc { desc, aux: None }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let wh = params.w * params.h;
        let mut p = desc;

        for i in 0..wh {
            let len = digits(p);
            if len == 0 {
                return Some(c"Not enough numbers in string");
            }
            p = &p[len..];
            let next = p.first().copied();
            if !params.orientable && i < wh - 1 {
                if next != Some(b',') {
                    return Some(c"Expected comma after number");
                }
            } else if params.orientable {
                if !matches!(next, Some(b'l' | b'r' | b'u' | b'd')) {
                    return Some(c"Expected orientation letter after number");
                }
            } else if i == wh - 1 && next.is_some() {
                return Some(c"Excess junk at end of string");
            }

            if next.is_some() {
                p = &p[1..]; // eat the separator
            }
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        let wh = (params.w * params.h) as usize;
        let mut grid = Vec::with_capacity(wh);
        let mut p = desc;

        for _ in 0..wh {
            let mut v = 4 * atoi(p);
            p = &p[digits(p)..];
            if let Some((&c, rest)) = p.split_first() {
                if params.orientable {
                    v |= match c {
                        b'l' => 1,
                        b'd' => 2,
                        b'r' => 3,
                        _ => 0,
                    };
                }
                p = rest;
            }
            grid.push(v);
        }

        State {
            w: params.w,
            h: params.h,
            n: params.n,
            orientable: params.orientable,
            grid,
            completed: 0,
            used_solve: false,
            movecount: 0,
            movetarget: params.movetarget,
            lastx: -1,
            lasty: -1,
            lastr: -1,
        }
    }

    fn solve(_orig: &State, _curr: &State, _aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        Ok(String::from("S"))
    }

    fn text_format(state: &State) -> String {
        // Every number is padded to the width of the widest in the grid.
        let col = state.grid.iter().map(|v| format!("{}", v / 4).len()).max().unwrap_or(0);
        let mut ret = String::new();
        for y in 0..state.h {
            for x in 0..state.w {
                let v = state.grid[(state.w * y + x) as usize];
                let _ = write!(ret, "{:col$}", v / 4);
                if state.orientable {
                    ret.push(b"^<v>"[(v & 3) as usize] as char);
                }
                ret.push(if x + 1 == state.w { '\n' } else { ' ' });
            }
        }
        ret
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        let visible = unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0;
        Ui { cur_x: 0, cur_y: 0, cur_visible: visible }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed != 0 && !new.used_solve && old.is_some_and(|old| old.completed == 0)
    }

    fn current_key_label(ui: &Ui, _state: &State, button: i32) -> &'static CStr {
        if !ui.cur_visible {
            return c"";
        }
        match button {
            ffi::CURSOR_SELECT => c"Turn left",
            ffi::CURSOR_SELECT2 => c"Turn right",
            _ => c"",
        }
    }

    fn interpret_move(
        state: &State,
        ui: &mut Ui,
        ds: Option<&DrawState>,
        px: i32,
        py: i32,
        button: i32,
    ) -> Move {
        let (w, h, n) = (state.w, state.h, state.n);
        let button = button & (!ffi::MOD_MASK | ffi::MOD_NUM_KEYPAD);
        const PAD: i32 = ffi::MOD_NUM_KEYPAD;
        let key = |c: u8| c as i32;
        let pad = |c: u8| PAD + c as i32;

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            return move_cursor(
                button,
                &mut ui.cur_x,
                &mut ui.cur_y,
                w - n + 1,
                h - n + 1,
                false,
                Some(&mut ui.cur_visible),
            );
        }

        let (x, y, dir);
        if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            // Determine the coordinates of the click. We offset by n-1
            // half-blocks so that the user must click at the centre of a
            // rotation region rather than at the corner.
            let Some(ds) = ds else { return Move::Unused };
            x = ds.tile_at(px - (n - 1) * ds.tilesize / 2);
            y = ds.tile_at(py - (n - 1) * ds.tilesize / 2);
            dir = if button == ffi::LEFT_BUTTON { 1 } else { -1 };
            if x < 0 || x > w - n || y < 0 || y > h - n {
                return Move::Unused;
            }
            ui.cur_visible = false;
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if ui.cur_visible {
                x = ui.cur_x;
                y = ui.cur_y;
                dir = if button == ffi::CURSOR_SELECT2 { -1 } else { 1 };
            } else {
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
        } else if button == key(b'a') || button == key(b'A') || button == pad(b'7') {
            (x, y) = (0, 0);
            dir = if button == key(b'A') { -1 } else { 1 };
        } else if button == key(b'b') || button == key(b'B') || button == pad(b'9') {
            (x, y) = (w - n, 0);
            dir = if button == key(b'B') { -1 } else { 1 };
        } else if button == key(b'c') || button == key(b'C') || button == pad(b'1') {
            (x, y) = (0, h - n);
            dir = if button == key(b'C') { -1 } else { 1 };
        } else if button == key(b'd') || button == key(b'D') || button == pad(b'3') {
            (x, y) = (w - n, h - n);
            dir = if button == key(b'D') { -1 } else { 1 };
        } else if button == pad(b'8') && (w - n) % 2 == 0 {
            (x, y, dir) = ((w - n) / 2, 0, 1);
        } else if button == pad(b'2') && (w - n) % 2 == 0 {
            (x, y, dir) = ((w - n) / 2, h - n, 1);
        } else if button == pad(b'4') && (h - n) % 2 == 0 {
            (x, y, dir) = (0, (h - n) / 2, 1);
        } else if button == pad(b'6') && (h - n) % 2 == 0 {
            (x, y, dir) = (w - n, (h - n) / 2, 1);
        } else if button == pad(b'5') && (w - n) % 2 == 0 && (h - n) % 2 == 0 {
            (x, y, dir) = ((w - n) / 2, (h - n) / 2, 1);
        } else {
            return Move::Unused; // no move to be made
        }

        Move::Make(format!("M{x},{y},{dir}"))
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        let n = from.n;

        if mv == b"S" {
            // Simply replace the grid with a solved one. This doesn't show
            // the player what they should have done, but it does give a
            // clean state from which to practise manoeuvres.
            let mut ret = from.clone();
            ret.grid.sort_unstable();
            for v in ret.grid.iter_mut() {
                *v &= !3;
            }
            ret.used_solve = true;
            ret.completed = 1;
            ret.movecount = 1;
            return Some(ret);
        }

        let (x, rest) = scan_int(mv.strip_prefix(b"M")?)?;
        let (y, rest) = scan_int(rest.strip_prefix(b",")?)?;
        let (dir, _) = scan_int(rest.strip_prefix(b",")?)?;
        if x < 0 || y < 0 || x > from.w - n || y > from.h - n {
            return None;
        }

        let mut ret = from.clone();
        ret.movecount += 1;
        do_rotate(&mut ret.grid, from.w, from.h, n, ret.orientable, x, y, dir);
        ret.lastx = x;
        ret.lasty = y;
        ret.lastr = dir;

        if ret.completed == 0 && grid_complete(&ret.grid, ret.orientable) {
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
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let at = |colour: i32, i: usize| colour as usize * 3 + i;
        fe.mkhighlight(&mut ret, COL_BACKGROUND as usize, COL_HIGHLIGHT as usize, COL_LOWLIGHT as usize);

        // The cursor is the light background with a red tinge.
        ret[at(COL_HIGHCURSOR, 0)] = ret[at(COL_BACKGROUND, 0)] * 1.0;
        ret[at(COL_HIGHCURSOR, 1)] = ret[at(COL_BACKGROUND, 1)] * 0.5;
        ret[at(COL_HIGHCURSOR, 2)] = ret[at(COL_BACKGROUND, 2)] * 0.5;

        for i in 0..3 {
            ret[at(COL_HIGHLIGHT_GENTLE, i)] = ret[at(COL_BACKGROUND, i)] * 1.1;
            ret[at(COL_LOWLIGHT_GENTLE, i)] = ret[at(COL_BACKGROUND, i)] * 0.9;
            ret[at(COL_TEXT, i)] = 0.0;
            ret[at(COL_LOWCURSOR, i)] = ret[at(COL_HIGHCURSOR, i)] * 0.6;
        }
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            started: false,
            bgcolour: COL_BACKGROUND,
            grid: vec![-1; (state.w * state.h) as usize],
            tilesize: 0, // not decided yet
            cur_x: -state.n,
            cur_y: -state.n,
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
        let n = state.n;
        let ts = ds.tilesize;
        let hw = ds.highlight_width();

        let (cx, cy) = if ui.cur_visible { (ui.cur_x, ui.cur_y) } else { (-n, -n) };
        let cmoved = cx != ds.cur_x || cy != ds.cur_y;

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

            ds.started = true;
        }

        // If we're drawing any rotated tiles, sort out the rotation
        // parameters, and also zap the rotation region to the background
        // colour before doing anything else.
        let (mut lastx, mut lasty) = (-1, -1);
        let rot = oldstate.map(|old| {
            let anim_max = anim_length(state);
            let lastr;
            if dir > 0 {
                (lastx, lasty, lastr) = (state.lastx, state.lasty, state.lastr);
            } else {
                (lastx, lasty, lastr) = (old.lastx, old.lasty, -old.lastr);
            }

            let (rcx, rcy) = (ds.coord(lastx), ds.coord(lasty));
            let size = ts * n;
            let angle = (-PI / 2.0 * lastr as f32) * (1.0 - animtime / anim_max);
            Rotation {
                cx: rcx,
                cy: rcy,
                cw: size,
                ch: size,
                ox: rcx + size / 2,
                oy: rcy + size / 2,
                c: unsafe { sys::cosf(angle) },
                s: unsafe { sys::sinf(angle) },
                // The colours of the various sides of the tile.
                lc: highlight_colour(PI + angle),
                rc: highlight_colour(angle),
                tc: highlight_colour(PI / 2.0 + angle),
                bc: highlight_colour(-PI / 2.0 + angle),
            }
        });
        if let Some(r) = &rot {
            dr.rect(r.cx, r.cy, r.cw, r.ch, bgcolour);
        }

        // Now draw each tile.
        for i in 0..state.w * state.h {
            let iu = i as usize;
            let (tx, ty) = (i % state.w, i / state.w);

            // What should be displayed here: usually the square itself,
            // or -1 (always draw) while a rotation that includes this
            // square is being animated.
            let rotating = oldstate.is_some()
                && lastx >= 0
                && lasty >= 0
                && tx >= lastx
                && tx < lastx + n
                && ty >= lasty
                && ty < lasty + n;
            let t = if rotating { -1 } else { state.grid[iu] };

            // If the cursor has moved or changed visibility, redraw the
            // squares on its new outline and on its old one.
            let cc = cmoved
                && (tx == cx
                    || tx == cx + n - 1
                    || ty == cy
                    || ty == cy + n - 1
                    || tx == ds.cur_x
                    || tx == ds.cur_x + n - 1
                    || ty == ds.cur_y
                    || ty == ds.cur_y + n - 1);

            if ds.bgcolour != bgcolour || ds.grid[iu] != t || ds.grid[iu] == -1 || t == -1 || cc {
                let (x, y) = (ds.coord(tx), ds.coord(ty));
                let mut cedges = 0;
                if tx == cx && ty >= cy && ty <= cy + n - 1 {
                    cedges |= CUR_LEFT;
                }
                if ty == cy && tx >= cx && tx <= cx + n - 1 {
                    cedges |= CUR_TOP;
                }
                if tx == cx + n - 1 && ty >= cy && ty <= cy + n - 1 {
                    cedges |= CUR_RIGHT;
                }
                if ty == cy + n - 1 && tx >= cx && tx <= cx + n - 1 {
                    cedges |= CUR_BOTTOM;
                }

                draw_tile(dr, ds, state, x, y, state.grid[iu], bgcolour, rot.as_ref(), cedges);
                ds.grid[iu] = t;
            }
        }
        ds.bgcolour = bgcolour;
        ds.cur_x = cx;
        ds.cur_y = cy;

        // Don't show the new status until the new state is showing too,
        // after the animation has finished.
        let shown = oldstate.unwrap_or(state);
        let status = if shown.used_solve {
            format!("Moves since auto-solve: {}", shown.movecount - shown.completed)
        } else {
            let mut s = if shown.completed != 0 {
                format!("COMPLETED! Moves: {}", shown.completed)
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

    fn anim_length(_old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        anim_length(new)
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
        state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        let size = state.n * ds.tilesize;
        ui.cur_visible.then(|| (ds.coord(ui.cur_x), ds.coord(ui.cur_y), size, size))
    }

    fn status(state: &State) -> i32 {
        (state.completed != 0) as i32
    }
}

// ----------------------------------------------------------------------
// The board for a screen reader (the app's own; see `describe`).

fn describe(state: &State, _ui: &Ui, ds: &DrawState, board: &mut crate::describe::Board) {
    use crate::describe::{click, phrase};
    let (w, h, n) = (state.w, state.h, state.n);
    let ts = ds.tilesize;
    board.grid(h, w);
    for y in 0..h {
        for x in 0..w {
            let v = state.grid[(y * w + x) as usize];
            let turned = match (state.orientable, v & 3) {
                (false, _) | (_, 0) => "",
                (_, 1) => "turned a quarter left",
                (_, 2) => "upside down",
                _ => "turned a quarter right",
            };
            let text = phrase(&[&format!("tile {}", v / 4), turned]);
            let item = board.square(y, x, (ds.coord(x), ds.coord(y)), ts, text);
            // The block of n by n tiles with this one at its top left
            // turns about its middle: the left button anticlockwise.
            if x <= w - n && y <= h - n {
                let middle = (ds.coord(x) + n * ts / 2, ds.coord(y) + n * ts / 2);
                item.action(
                    format!("Turn the {n} by {n} block from here anticlockwise"),
                    click(middle, ffi::LEFT_BUTTON).to_vec(),
                );
                item.action(
                    format!("Turn the {n} by {n} block from here clockwise"),
                    click(middle, ffi::RIGHT_BUTTON).to_vec(),
                );
            }
        }
    }
}

pub static DESCRIBER: crate::describe::Describer =
    crate::describer!(c"Twiddle", State, DrawState, Ui, describe);

crate::export_game!(twiddle, Twiddle);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{assert_same, compare, Session};

    extern "C" {
        /// The original C implementation.
        static cref_twiddle: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_twiddle) }
    }

    const KEYS: &str = "aAbBcCdD";

    #[test]
    fn matches_c_on_presets() {
        let presets = [
            None,
            Some("3x3n2r"),
            Some("3x3n2o"),
            Some("4x4n2"),
            Some("4x4n2o"),
            Some("4x4n3"),
            Some("5x5n3"),
            Some("6x6n4"),
        ];
        for params in presets {
            for seed in 0..10 {
                compare(c(), &twiddle, params, &format!("seed{seed}"), seed, 120, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_odd_shapes_and_move_targets() {
        for params in [
            "2x2n2",
            "2x2n2o",
            "3x3n3o",
            "5x2n2ro",
            "2x6n2",
            "7x5n4o",
            "4x4n2m1",
            "4x4n2om2",
            "3x3n2rm20",
            "6x6n5m300",
        ] {
            for seed in 0..8 {
                compare(c(), &twiddle, Some(params), &format!("odd{seed}"), seed, 100, KEYS);
            }
        }
    }

    #[test]
    fn matches_c_on_large_boards() {
        for (params, steps) in [("20x20n2", 40), ("30x24n7o", 30), ("40x40n3r", 16), ("60x60n2om2000", 8)] {
            for seed in 0..2 {
                compare(c(), &twiddle, Some(params), &format!("big{seed}"), seed, steps, KEYS);
            }
        }
    }

    #[test]
    fn rejects_bad_params_like_c() {
        for params in [
            "1x1",
            "3x3n1",
            "3x3n4",
            "5x2n3",
            "0",
            "x",
            "70000x70000n2",
            "4x4n2m-2",
            "4xn",
            "abc",
            "3x3n2zzrqo",
        ] {
            let a = Session::new(c(), Some(params), "s");
            let b = Session::new(&twiddle, Some(params), "s");
            assert_same(params, &a.transcript(), &b.transcript());
        }
    }

    fn params(w: i32, h: i32, n: i32, rowsonly: bool, orientable: bool) -> Params {
        preset(w, h, n, rowsonly, orientable)
    }

    #[test]
    fn four_quarter_turns_restore_the_grid() {
        for n in 2..=5 {
            for orientable in [false, true] {
                let (w, h) = (n + 2, n + 1);
                let original: Vec<i32> =
                    (0..w * h).map(|i| (i + 1) * 4 + if orientable { i & 3 } else { 0 }).collect();
                for dir in [1, -1] {
                    let mut grid = original.clone();
                    for turn in 1..=4 {
                        do_rotate(&mut grid, w, h, n, orientable, 1, 0, dir);
                        assert_eq!(grid == original, turn == 4, "n={n} dir={dir} turn={turn}");
                    }
                }
                // A turn one way is undone by a turn the other way, and
                // two turns are the same in either direction.
                let mut grid = original.clone();
                do_rotate(&mut grid, w, h, n, orientable, 2, 1, 1);
                do_rotate(&mut grid, w, h, n, orientable, 2, 1, -1);
                assert_eq!(grid, original);
                let (mut a, mut b) = (original.clone(), original.clone());
                do_rotate(&mut a, w, h, n, orientable, 0, 0, 2);
                do_rotate(&mut b, w, h, n, orientable, 0, 0, -2);
                assert_eq!(a, b);
            }
        }
    }

    #[test]
    fn a_left_turn_moves_the_top_right_square_to_the_top_left() {
        let mut grid = vec![4, 8, 12, 16];
        do_rotate(&mut grid, 2, 2, 2, false, 0, 0, 1);
        assert_eq!(grid, [8, 16, 4, 12]);
        let mut grid = vec![4, 8, 12, 16];
        do_rotate(&mut grid, 2, 2, 2, true, 0, 0, 1);
        assert_eq!(grid, [9, 17, 5, 13]);
    }

    #[test]
    fn generated_games_are_valid_and_unsolved() {
        let mut rs = RandomState::new(b"generate");
        for p in [
            params(3, 3, 2, false, false),
            params(3, 3, 2, true, false),
            params(4, 4, 3, false, true),
            params(6, 5, 4, true, true),
        ] {
            for _ in 0..20 {
                let desc = Twiddle::new_desc(&p, &mut rs, false).desc;
                assert_eq!(Twiddle::validate_desc(&p, desc.as_bytes()), None, "{desc}");
                let state = Twiddle::new_game(&p, desc.as_bytes());
                assert!(!grid_complete(&state.grid, p.orientable), "{desc}");
                // The squares are the solved set, rearranged.
                let mut numbers: Vec<i32> = state.grid.iter().map(|v| v / 4).collect();
                numbers.sort_unstable();
                let expected: Vec<i32> =
                    (0..p.w * p.h).map(|i| if p.rowsonly { i / p.w } else { i } + 1).collect();
                assert_eq!(numbers, expected);
            }
        }
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let plain = params(2, 2, 2, false, false);
        let check = |desc: &str| Twiddle::validate_desc(&plain, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("1,2,3,4"), None);
        assert_eq!(check("1,2,3,"), Some("Not enough numbers in string"));
        assert_eq!(check("1,2;3,4"), Some("Expected comma after number"));
        assert_eq!(check("1,2,3,4,"), Some("Excess junk at end of string"));

        let oriented = params(2, 2, 2, false, true);
        let check =
            |desc: &str| Twiddle::validate_desc(&oriented, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("1u2l3d4r"), None);
        assert_eq!(check("1u2l3d4"), Some("Expected orientation letter after number"));
        assert_eq!(check("1u2,3d4r"), Some("Expected orientation letter after number"));
        assert_eq!(check("1u2l3d"), Some("Not enough numbers in string"));
    }

    #[test]
    fn solving_by_hand_completes_the_game() {
        let p = params(2, 2, 2, false, true);
        // The solved grid turned once to the right; a left turn solves it.
        let state = Twiddle::new_game(&p, b"3r1r4r2r");
        let solved = Twiddle::execute_move(&state, b"M0,0,1").unwrap();
        assert_eq!(solved.grid, [4, 8, 12, 16]);
        assert_eq!(solved.completed, 1);
        assert_eq!(Twiddle::text_format(&solved), "1^ 2^\n3^ 4^\n");
        assert_eq!(Twiddle::text_format(&state), "3> 1>\n4> 2>\n");

        for bad in ["M1,0,1", "M0,1,1", "M-1,0,1", "M0,0", "X0,0,1", "", "M0,0,"] {
            assert!(Twiddle::execute_move(&state, bad.as_bytes()).is_none(), "{bad}");
        }
    }

    #[test]
    fn solve_sorts_the_grid_and_clears_orientations() {
        let p = params(3, 2, 2, true, true);
        let state = Twiddle::new_game(&p, b"2l1r2d1u1l2r");
        let solved = Twiddle::execute_move(&state, b"S").unwrap();
        assert_eq!(solved.grid, [4, 4, 4, 8, 8, 8]);
        assert!(solved.used_solve);
        assert_eq!(Twiddle::status(&solved), 1);
    }

    #[test]
    fn params_round_trip() {
        for (text, expected, encoded) in [
            ("3x3n2", params(3, 3, 2, false, false), "3x3n2"),
            ("5", params(5, 5, 2, false, false), "5x5n2"),
            ("6x4n3ro", params(6, 4, 3, true, true), "6x4n3ro"),
            ("4x4n2orm7", Params { movetarget: 7, ..params(4, 4, 2, true, true) }, "4x4n2rom7"),
        ] {
            let mut p = Twiddle::default_params();
            Twiddle::decode_params(&mut p, text.as_bytes());
            assert_eq!(p, expected);
            assert_eq!(Twiddle::encode_params(&p, true), encoded);
        }
    }
}
