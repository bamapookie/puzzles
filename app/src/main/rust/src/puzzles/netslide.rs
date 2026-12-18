//! Netslide: slide rows and columns of a network until every tile is
//! connected to the centre.
//!
//! Ported from `netslide.c` in Simon Tatham's Portable Puzzle Collection.

use crate::ffi;
use crate::game::{c2diff, c2pos, pos2c, ConfigItem, ConfigValues, Drawing, Frontend, Game, Move, NewDesc};
use crate::random::RandomState;
use crate::tree234::Tree234;
use crate::util::{atoi, digits, format_g, scan_int, strtod};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::ffi::CStr;
use core::fmt::Write;

// Directions a tile's wires lead in, and the same for barriers.
const R: u8 = 0x01;
const U: u8 = 0x02;
const L: u8 = 0x04;
const D: u8 = 0x08;
// Further flags on a tile when it is drawn.
const FLASHING: u8 = 0x10;
const ACTIVE: u8 = 0x20;
// Corner flags in the barriers array.
const RU: u8 = 0x10;
const UL: u8 = 0x20;
const LD: u8 = 0x40;
const DR: u8 = 0x80;

const DIRECTIONS: [u8; 4] = [R, U, L, D];

/// A direction turned a quarter turn anticlockwise.
fn turn_left(x: u8) -> u8 {
    ((x & 0x07) << 1) | ((x & 0x08) >> 3)
}

/// Clockwise.
fn turn_right(x: u8) -> u8 {
    ((x & 0x0E) >> 1) | ((x & 0x01) << 3)
}

/// Reversed.
fn reverse(x: u8) -> u8 {
    ((x & 0x0C) >> 2) | ((x & 0x03) << 2)
}

/// The x and y displacements of a direction.
fn dx(dir: u8) -> i32 {
    match dir {
        R => 1,
        L => -1,
        _ => 0,
    }
}

fn dy(dir: u8) -> i32 {
    match dir {
        D => 1,
        U => -1,
        _ => 0,
    }
}

/// How many wires a tile has.
fn count(x: u8) -> u32 {
    (x & 0x0F).count_ones()
}

const PREFERRED_TILE_SIZE: i32 = 48;
const TILE_BORDER: i32 = 1;
const ANIM_TIME: f32 = 0.13;
const FLASH_FRAME: f32 = 0.07;

const COL_BACKGROUND: usize = 0;
const COL_FLASHING: usize = 1;
const COL_BORDER: usize = 2;
const COL_WIRE: usize = 3;
const COL_ENDPOINT: usize = 4;
const COL_POWERED: usize = 5;
const COL_BARRIER: usize = 6;
const COL_LOWLIGHT: usize = 7;
const COL_TEXT: usize = 8;
const NCOLOURS: usize = 9;

#[derive(Clone, Debug, PartialEq)]
pub struct Params {
    width: i32,
    height: i32,
    wrapping: bool,
    barrier_probability: f32,
    movetarget: i32,
}

#[derive(Clone)]
pub struct State {
    width: i32,
    height: i32,
    /// The centre, which is the source of power and never moves.
    cx: i32,
    cy: i32,
    /// The move count at completion; 0 until then.
    completed: i32,
    used_solve: bool,
    move_count: i32,
    movetarget: i32,
    /// The row or column of the last move (the other is -1), and which
    /// way it went.
    last_move_row: i32,
    last_move_col: i32,
    last_move_dir: i32,
    tiles: Vec<u8>,
    /// These never change, so every state of a game shares them.
    barriers: Rc<Vec<u8>>,
}

impl State {
    fn at(&self, x: i32, y: i32) -> usize {
        (y * self.width + x) as usize
    }

    fn tile(&self, x: i32, y: i32) -> u8 {
        self.tiles[self.at(x, y)]
    }

    fn barrier(&self, x: i32, y: i32) -> u8 {
        self.barriers[self.at(x, y)]
    }
}

/// The square next to (x, y) in direction `dir`, wrapping round.
fn offset(w: i32, h: i32, x: i32, y: i32, dir: u8) -> (i32, i32) {
    ((x + w + dx(dir)) % w, (y + h + dy(dir)) % h)
}

/// A square and a direction out of it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Xyd {
    x: i32,
    y: i32,
    direction: u8,
}

fn xyd_cmp(a: &Xyd, b: &Xyd) -> Ordering {
    a.cmp(b)
}

/// Moves the tiles of row `row` along by one, round the ends: to the left
/// if `dir` is positive.
fn slide_row_int(w: i32, tiles: &mut [u8], dir: i32, row: i32) {
    let mut x = if dir > 0 { -1 } else { w };
    let mut tx = x + dir;
    let mut n = w - 1;

    assert!(0 <= tx && tx < w);
    let endtile = tiles[(row * w + tx) as usize];
    loop {
        x = tx;
        tx = (x + dir + w) % w;
        tiles[(row * w + x) as usize] = tiles[(row * w + tx) as usize];
        n -= 1;
        if n <= 0 {
            break;
        }
    }
    tiles[(row * w + tx) as usize] = endtile;
}

/// Moves the tiles of column `col` along by one, round the ends: upwards
/// if `dir` is positive.
fn slide_col_int(w: i32, h: i32, tiles: &mut [u8], dir: i32, col: i32) {
    let mut y = if dir > 0 { -1 } else { h };
    let mut ty = y + dir;
    let mut n = h - 1;

    assert!(0 <= ty && ty < h);
    let endtile = tiles[(ty * w + col) as usize];
    loop {
        y = ty;
        ty = (y + dir + h) % h;
        tiles[(y * w + col) as usize] = tiles[(ty * w + col) as usize];
        n -= 1;
        if n <= 0 {
            break;
        }
    }
    tiles[(ty * w + col) as usize] = endtile;
}

/// Which tiles are connected to the centre: `ACTIVE` for those, 0 for the
/// rest. A row or column that is sliding connects to nothing.
fn compute_active(state: &State, moving_row: i32, moving_col: i32) -> Vec<u8> {
    let (w, h) = (state.width, state.height);
    let mut active = vec![0u8; (w * h) as usize];

    active[state.at(state.cx, state.cy)] = ACTIVE;
    let mut todo = vec![(state.cx, state.cy)];

    while let Some((x1, y1)) = todo.pop() {
        for d1 in DIRECTIONS {
            let (x2, y2) = offset(w, h, x1, y1, d1);
            let d2 = reverse(d1);

            if (x2 != moving_col && y2 != moving_row)
                && state.tile(x1, y1) & d1 != 0
                && state.tile(x2, y2) & d2 != 0
                && state.barrier(x1, y1) & d1 == 0
                && active[state.at(x2, y2)] == 0
            {
                active[state.at(x2, y2)] = ACTIVE;
                todo.push((x2, y2));
            }
        }
    }

    active
}

pub struct Ui {
    /// On the ring of arrows round the grid: -1 or the size for a side.
    cur_x: i32,
    cur_y: i32,
    cur_visible: bool,
}

pub struct DrawState {
    started: bool,
    width: i32,
    height: i32,
    tilesize: i32,
    /// Each tile as last drawn; 0xFF for one that must be drawn again.
    visible: Vec<u8>,
    cur_x: i32,
    cur_y: i32,
}

impl DrawState {
    fn border(&self) -> i32 {
        self.tilesize
    }
}

/// A line with a wire-coloured outline.
fn draw_filled_line(dr: &mut Drawing, x1: i32, y1: i32, x2: i32, y2: i32, colour: i32) {
    let wire = COL_WIRE as i32;
    dr.line(x1 - 1, y1, x2 - 1, y2, wire);
    dr.line(x1 + 1, y1, x2 + 1, y2, wire);
    dr.line(x1, y1 - 1, x2, y2 - 1, wire);
    dr.line(x1, y1 + 1, x2, y2 + 1, wire);
    dr.line(x1, y1, x2, y2, colour);
}

/// A rectangle from two opposite corners, both included.
fn draw_rect_coords(dr: &mut Drawing, x1: i32, y1: i32, x2: i32, y2: i32, colour: i32) {
    let mx = x1.min(x2);
    let my = y1.min(y2);
    let w = x2 + x1 - 2 * mx + 1;
    let h = y2 + y1 - 2 * my + 1;
    dr.rect(mx, my, w, h, colour);
}

fn draw_barrier_corner(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, dir: u8, phase: i32) {
    let ts = ds.tilesize;
    let bx = ds.border() + ts * x;
    let by = ds.border() + ts * y;

    let dir = dir >> 4;
    let dir2 = turn_left(dir);
    let ddx = dx(dir) + dx(dir2);
    let ddy = dy(dir) + dy(dir2);
    let x1 = if ddx > 0 { ts + TILE_BORDER - 1 } else { 0 };
    let y1 = if ddy > 0 { ts + TILE_BORDER - 1 } else { 0 };

    if phase == 0 {
        draw_rect_coords(
            dr,
            bx + x1,
            by + y1,
            bx + x1 - TILE_BORDER * ddx,
            by + y1 - (TILE_BORDER - 1) * ddy,
            COL_WIRE as i32,
        );
        draw_rect_coords(
            dr,
            bx + x1,
            by + y1,
            bx + x1 - (TILE_BORDER - 1) * ddx,
            by + y1 - TILE_BORDER * ddy,
            COL_WIRE as i32,
        );
    } else {
        draw_rect_coords(
            dr,
            bx + x1,
            by + y1,
            bx + x1 - (TILE_BORDER - 1) * ddx,
            by + y1 - (TILE_BORDER - 1) * ddy,
            COL_BARRIER as i32,
        );
    }
}

fn draw_barrier(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, dir: u8, phase: i32) {
    let ts = ds.tilesize;
    let bx = ds.border() + ts * x;
    let by = ds.border() + ts * y;
    let (xd, yd) = (dx(dir), dy(dir));

    let along = |d: i32| match d.cmp(&0) {
        Ordering::Greater => ts,
        Ordering::Equal => TILE_BORDER,
        Ordering::Less => 0,
    };
    let (x1, y1) = (along(xd), along(yd));
    let w = if xd != 0 { TILE_BORDER } else { ts - TILE_BORDER };
    let h = if yd != 0 { TILE_BORDER } else { ts - TILE_BORDER };

    if phase == 0 {
        dr.rect(bx + x1 - xd, by + y1 - yd, w, h, COL_WIRE as i32);
    } else {
        dr.rect(bx + x1, by + y1, w, h, COL_BARRIER as i32);
    }
}

/// Draws a tile, possibly part of the way through a slide.
#[allow(clippy::too_many_arguments)]
fn draw_tile(
    dr: &mut Drawing,
    ds: &DrawState,
    state: &State,
    x: i32,
    y: i32,
    tile: u8,
    xshift: f32,
    yshift: f32,
) {
    let ts = ds.tilesize;
    let tsf = ts as f32;
    let bx = ds.border() + ts * x + (xshift * tsf) as i32;
    let by = ds.border() + ts * y + (yshift * tsf) as i32;

    dr.rect(bx, by, ts + TILE_BORDER, ts + TILE_BORDER, COL_BORDER as i32);
    dr.rect(
        bx + TILE_BORDER,
        by + TILE_BORDER,
        ts - TILE_BORDER,
        ts - TILE_BORDER,
        if tile & FLASHING != 0 { COL_FLASHING } else { COL_BACKGROUND } as i32,
    );

    // The wires: outlines first, so that they join up.
    let centre = TILE_BORDER as f32 + (ts - TILE_BORDER) as f32 / 2.0 - 0.5;
    let (cx, cy) = (centre, centre);
    let reach = ((ts - TILE_BORDER) as f32 - 1.0) / 2.0;
    let col = if tile & ACTIVE != 0 { COL_POWERED } else { COL_WIRE } as i32;
    for dir in DIRECTIONS {
        if tile & dir != 0 {
            let ex = reach * dx(dir) as f32;
            let ey = reach * dy(dir) as f32;
            draw_filled_line(
                dr,
                bx + cx as i32,
                by + cy as i32,
                bx + (cx + ex) as i32,
                by + (cy + ey) as i32,
                COL_WIRE as i32,
            );
        }
    }
    for dir in DIRECTIONS {
        if tile & dir != 0 {
            let ex = reach * dx(dir) as f32;
            let ey = reach * dy(dir) as f32;
            dr.line(bx + cx as i32, by + cy as i32, bx + (cx + ex) as i32, by + (cy + ey) as i32, col);
        }
    }

    // The box in the middle: the source at the centre of the grid, and an
    // endpoint on a tile with a single wire.
    let col = if x == state.cx && y == state.cy {
        Some(COL_WIRE)
    } else if count(tile) == 1 {
        Some(if tile & ACTIVE != 0 { COL_POWERED } else { COL_ENDPOINT })
    } else {
        None
    };
    if let Some(col) = col {
        let mut points = [1, 1, 1, -1, -1, -1, -1, 1];
        for i in (0..8).step_by(2) {
            let ex = (tsf * 0.24) * points[i] as f32;
            let ey = (tsf * 0.24) * points[i + 1] as f32;
            points[i] = bx + (cx + ex) as i32;
            points[i + 1] = by + (cy + ey) as i32;
        }
        dr.polygon(&points, col as i32, COL_WIRE as i32);
    }

    // Where the neighbouring tile has a wire towards this one, its end
    // shows in this tile's border.
    for dir in DIRECTIONS {
        let (ddx, ddy) = (dx(dir), dy(dir));
        let (ox, oy) = (x + ddx, y + ddy);

        if ox < 0 || ox >= state.width || oy < 0 || oy >= state.height {
            continue;
        }
        if state.tile(ox, oy) & reverse(dir) == 0 {
            continue;
        }

        let edge = |d: i32, c: f32| match d.cmp(&0) {
            Ordering::Greater => ts + TILE_BORDER - 1,
            Ordering::Less => 0,
            Ordering::Equal => c as i32,
        };
        let px = bx + edge(ddx, cx);
        let py = by + edge(ddy, cy);
        let lx = ddx * (TILE_BORDER - 1);
        let ly = ddy * (TILE_BORDER - 1);
        let vx = (ddy != 0) as i32;
        let vy = (ddx != 0) as i32;

        if xshift == 0.0 && yshift == 0.0 && tile & dir != 0 {
            draw_rect_coords(dr, px - vx, py - vy, px + lx + vx, py + ly + vy, COL_WIRE as i32);
            draw_rect_coords(
                dr,
                px,
                py,
                px + lx,
                py + ly,
                if tile & ACTIVE != 0 { COL_POWERED } else { COL_WIRE } as i32,
            );
        } else {
            draw_rect_coords(dr, px, py, px, py, COL_WIRE as i32);
        }
    }

    dr.update(bx, by, ts + TILE_BORDER, ts + TILE_BORDER);
}

fn draw_tile_barriers(dr: &mut Drawing, ds: &DrawState, state: &State, x: i32, y: i32) {
    let ts = ds.tilesize;
    let bx = ds.border() + ts * x;
    let by = ds.border() + ts * y;
    let barrier = state.barrier(x, y);

    // Corners and then barriers, outlines before the red.
    for phase in 0..2 {
        for dir in DIRECTIONS {
            if barrier & (dir << 4) != 0 {
                draw_barrier_corner(dr, ds, x, y, dir << 4, phase);
            }
        }
        for dir in DIRECTIONS {
            if barrier & dir != 0 {
                draw_barrier(dr, ds, x, y, dir, phase);
            }
        }
    }

    dr.update(bx, by, ts + TILE_BORDER, ts + TILE_BORDER);
}

/// An arrow for sliding a row or column, drawn from (x, y) in tile
/// coordinates with (xdx, xdy) as its own x axis.
fn draw_arrow(dr: &mut Drawing, ds: &DrawState, x: i32, y: i32, xdx: i32, xdy: i32, cur: bool) {
    let ts = ds.tilesize;
    let (ydy, ydx) = (-xdx, xdy);
    let x = x * ts + ds.border();
    let y = y * ts + ds.border();

    let outline = [
        (ts / 2, 3 * ts / 4), // the point
        (3 * ts / 4, ts / 2), // right corner
        (5 * ts / 8, ts / 2), // right concave
        (5 * ts / 8, ts / 4), // bottom right
        (3 * ts / 8, ts / 4), // bottom left
        (3 * ts / 8, ts / 2), // left concave
        (ts / 4, ts / 2),     // left corner
    ];
    let mut coords = [0; 14];
    for (n, (xx, yy)) in outline.into_iter().enumerate() {
        coords[2 * n] = x + xx * xdx + yy * ydx;
        coords[2 * n + 1] = y + xx * xdy + yy * ydy;
    }
    dr.polygon(&coords, if cur { COL_POWERED } else { COL_LOWLIGHT } as i32, COL_TEXT as i32);
}

fn draw_arrow_for_cursor(dr: &mut Drawing, ds: &DrawState, cur_x: i32, cur_y: i32, cur: bool) {
    if cur_x == -1 && cur_y == -1 {
        return; // no cursor here
    } else if cur_x == -1 {
        draw_arrow(dr, ds, 0, cur_y + 1, 0, -1, cur); // left column
    } else if cur_x == ds.width {
        draw_arrow(dr, ds, ds.width, cur_y, 0, 1, cur); // right column
    } else if cur_y == -1 {
        draw_arrow(dr, ds, cur_x, 0, 1, 0, cur); // top row
    } else if cur_y == ds.height {
        draw_arrow(dr, ds, cur_x + 1, ds.height, -1, 0, cur); // bottom row
    } else {
        panic!("Invalid cursor position");
    }

    let ts = ds.tilesize;
    dr.update(cur_x * ts + ds.border(), cur_y * ts + ds.border(), ts, ts);
}

const PRESETS: [(i32, bool, f32, &str); 9] = [
    (3, false, 1.0, "Easy"),
    (3, false, 0.0, "Medium"),
    (3, true, 0.0, "Hard"),
    (4, false, 1.0, "Easy"),
    (4, false, 0.0, "Medium"),
    (4, true, 0.0, "Hard"),
    (5, false, 1.0, "Easy"),
    (5, false, 0.0, "Medium"),
    (5, true, 0.0, "Hard"),
];

fn hex_value(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

const HEX: &[u8; 16] = b"0123456789abcdef";

pub struct Netslide;

impl Game for Netslide {
    type Params = Params;
    type State = State;
    type Ui = Ui;
    type DrawState = DrawState;

    const NAME: &'static CStr = c"Netslide";
    const WINHELP_TOPIC: &'static CStr = c"games.netslide";
    const HTMLHELP_TOPIC: &'static CStr = c"netslide";
    const CAN_SOLVE: bool = true;
    const CAN_FORMAT_AS_TEXT_EVER: bool = false;
    const PREFERRED_TILESIZE: i32 = PREFERRED_TILE_SIZE;
    const WANTS_STATUSBAR: bool = true;
    const HAS_KEY_LABELS: bool = true;
    const HAS_REQUEST_KEYS: bool = false;
    const HAS_CURSOR_VISIBILITY: bool = true;

    fn default_params() -> Params {
        Params { width: 3, height: 3, wrapping: false, barrier_probability: 1.0, movetarget: 0 }
    }

    fn fetch_preset(i: i32) -> Option<(String, Params)> {
        let &(size, wrapping, barrier_probability, name) = PRESETS.get(usize::try_from(i).ok()?)?;
        Some((
            format!("{size}x{size} {name}"),
            Params { width: size, height: size, wrapping, barrier_probability, movetarget: 0 },
        ))
    }

    fn decode_params(params: &mut Params, string: &[u8]) {
        let mut p = string;

        params.wrapping = false;
        params.barrier_probability = 0.0;
        params.movetarget = 0;

        params.width = atoi(p);
        p = &p[digits(p)..];
        if let Some(rest) = p.strip_prefix(b"x") {
            p = rest;
            params.height = atoi(p);
            p = &p[digits(p)..];
            if let Some(rest) = p.strip_prefix(b"w") {
                params.wrapping = true;
                p = rest;
            }
            if let Some(rest) = p.strip_prefix(b"b") {
                p = rest;
                params.barrier_probability = strtod(p) as f32;
                let n = p.iter().take_while(|&&c| c.is_ascii_digit() || c == b'.').count();
                p = &p[n..];
            }
            if let Some(rest) = p.strip_prefix(b"m") {
                params.movetarget = atoi(rest);
            }
        } else {
            params.height = params.width;
        }
    }

    fn encode_params(params: &Params, full: bool) -> String {
        let mut ret = format!("{}x{}", params.width, params.height);
        if params.wrapping {
            ret.push('w');
        }
        if full && params.barrier_probability != 0.0 {
            ret.push('b');
            ret.push_str(&format_g(params.barrier_probability as f64));
        }
        // The number of shuffling moves is the target to beat, so it is
        // part of the parameters even in the short form.
        if params.movetarget != 0 {
            let _ = write!(ret, "m{}", params.movetarget);
        }
        ret
    }

    fn configure(params: &Params) -> Vec<ConfigItem> {
        let item = |name, value: String| ConfigItem::String { name, kw: None, value };
        vec![
            item(c"Width", format!("{}", params.width)),
            item(c"Height", format!("{}", params.height)),
            ConfigItem::Boolean { name: c"Walls wrap around", kw: None, value: params.wrapping },
            item(c"Barrier probability", format_g(params.barrier_probability as f64)),
            item(c"Number of shuffling moves", format!("{}", params.movetarget)),
        ]
    }

    fn custom_params(cfg: &ConfigValues) -> Params {
        Params {
            width: atoi(cfg.string(0)),
            height: atoi(cfg.string(1)),
            wrapping: cfg.boolean(2),
            barrier_probability: strtod(cfg.string(3)) as f32,
            movetarget: atoi(cfg.string(4)),
        }
    }

    fn validate_params(params: &Params, _full: bool) -> Option<&'static CStr> {
        if params.width <= 1 || params.height <= 1 {
            return Some(c"Width and height must both be greater than one");
        }
        if params.width > i32::MAX / params.height {
            return Some(c"Width times height must not be unreasonably large");
        }
        if params.barrier_probability < 0.0 {
            return Some(c"Barrier probability may not be negative");
        }
        if params.barrier_probability > 1.0 {
            return Some(c"Barrier probability may not be greater than 1");
        }
        if params.movetarget < 0 {
            return Some(c"Number of shuffling moves may not be negative");
        }
        None
    }

    fn new_desc(params: &Params, rs: &mut RandomState, _interactive: bool) -> NewDesc {
        let (w, h) = (params.width, params.height);
        let at = |x: i32, y: i32| (y * w + x) as usize;
        let mut tiles = vec![0u8; (w * h) as usize];
        let mut barriers = vec![0u8; (w * h) as usize];
        let (cx, cy) = (w / 2, h / 2);

        // Build a random spanning tree outwards from the centre. Each
        // possibility is a square already in the tree and a direction to a
        // square not yet in it. No tile may get four wires, since a cross
        // looks the same whichever way it is, and no loops may form.
        let mut possibilities = Tree234::new(xyd_cmp);
        let xyd = |x, y, direction| Xyd { x, y, direction };

        if cx + 1 < w {
            let _ = possibilities.add(xyd(cx, cy, R));
        }
        if cy > 0 {
            let _ = possibilities.add(xyd(cx, cy, U));
        }
        if cx > 0 {
            let _ = possibilities.add(xyd(cx, cy, L));
        }
        if cy + 1 < h {
            let _ = possibilities.add(xyd(cx, cy, D));
        }

        while !possibilities.is_empty() {
            let i = rs.upto(possibilities.len() as _) as usize;
            let Xyd { x: x1, y: y1, direction: d1 } = possibilities.del_pos(i).unwrap();

            let (x2, y2) = offset(w, h, x1, y1, d1);
            let d2 = reverse(d1);

            // Join the two squares.
            tiles[at(x1, y1)] |= d1;
            assert!(tiles[at(x2, y2)] == 0);
            tiles[at(x2, y2)] |= d2;

            // A tile with three wires must not get a fourth.
            if count(tiles[at(x1, y1)]) == 3 {
                possibilities.del(&xyd(x1, y1, 0x0F ^ tiles[at(x1, y1)]));
            }

            // Nothing else may now lead to the new square.
            for d in DIRECTIONS {
                let (x3, y3) = offset(w, h, x2, y2, d);
                possibilities.del(&xyd(x3, y3, reverse(d)));
            }

            // And the new square can lead on to its empty neighbours.
            for d in DIRECTIONS {
                if d == d2 {
                    continue; // where it came from
                }
                if !params.wrapping
                    && ((d == U && y2 == 0)
                        || (d == D && y2 == h - 1)
                        || (d == L && x2 == 0)
                        || (d == R && x2 == w - 1))
                {
                    continue;
                }

                let (x3, y3) = offset(w, h, x2, y2, d);
                if tiles[at(x3, y3)] != 0 {
                    continue; // this would make a loop
                }
                let _ = possibilities.add(xyd(x2, y2, d));
            }
        }

        // Where barriers could go: between squares that are not joined.
        let mut barriertree = Tree234::new(xyd_cmp);
        for y in 0..h {
            for x in 0..w {
                if tiles[at(x, y)] & R == 0 && (params.wrapping || x < w - 1) {
                    let _ = barriertree.add(xyd(x, y, R));
                }
                if tiles[at(x, y)] & D == 0 && (params.wrapping || y < h - 1) {
                    let _ = barriertree.add(xyd(x, y, D));
                }
            }
        }

        // The solved grid is the solution.
        let mut aux = String::with_capacity(tiles.len() + 1);
        aux.push('S');
        aux.extend(tiles.iter().map(|&t| HEX[(t & 0xF) as usize] as char));

        // Shuffle by making moves, so that the puzzle can be undone in as
        // many. Rows and columns through the centre cannot move. A move
        // that undoes the one before is not made, nor one that repeats it
        // so often that going the other way would have been shorter.
        {
            let (cols, rows) = (w - 1, h - 1);
            let mut moves = params.movetarget;
            let (mut prevdir, mut prevrowcol, mut nrepeats) = (-1, -1, 0);

            if moves == 0 {
                moves = cols * rows * 2;
            }
            let mut i = 0;
            while i < moves {
                // 0, 1, 2, 3 are up, right, down, left.
                let dir = rs.upto(4) as i32;
                let rowcol = if dir % 2 == 0 {
                    let mut col = rs.upto(cols as _) as i32;
                    if col >= cx {
                        col += 1; // avoid the centre
                    }
                    if col == prevrowcol && (dir == 2 - prevdir || (dir == prevdir && (nrepeats + 1) * 2 > h))
                    {
                        continue;
                    }
                    slide_col_int(w, h, &mut tiles, 1 - dir, col);
                    col
                } else {
                    let mut row = rs.upto(rows as _) as i32;
                    if row >= cy {
                        row += 1; // avoid the centre
                    }
                    if row == prevrowcol && (dir == 4 - prevdir || (dir == prevdir && (nrepeats + 1) * 2 > w))
                    {
                        continue;
                    }
                    slide_row_int(w, &mut tiles, 2 - dir, row);
                    row
                };

                if dir == prevdir && rowcol == prevrowcol {
                    nrepeats += 1;
                } else {
                    nrepeats = 1;
                }
                prevdir = dir;
                prevrowcol = rowcol;
                i += 1;
            }
        }

        // Put in as many of the possible barriers as were asked for.
        let mut nbarriers = (params.barrier_probability * barriertree.len() as f32) as i32;
        assert!(nbarriers >= 0 && nbarriers as usize <= barriertree.len());

        while nbarriers > 0 {
            let i = rs.upto(barriertree.len() as _) as usize;
            let Xyd { x: x1, y: y1, direction: d1 } = barriertree.del_pos(i).unwrap();

            let (x2, y2) = offset(w, h, x1, y1, d1);
            barriers[at(x1, y1)] |= d1;
            barriers[at(x2, y2)] |= reverse(d1);

            nbarriers -= 1;
        }

        // A hex digit for each tile, then `v` for a barrier on its right
        // and `h` for one below it.
        let mut desc = String::with_capacity(tiles.len() * 3);
        for y in 0..h {
            for x in 0..w {
                desc.push(HEX[tiles[at(x, y)] as usize] as char);
                if (params.wrapping || x < w - 1) && barriers[at(x, y)] & R != 0 {
                    desc.push('v');
                }
                if (params.wrapping || y < h - 1) && barriers[at(x, y)] & D != 0 {
                    desc.push('h');
                }
            }
        }

        NewDesc { desc, aux: Some(aux) }
    }

    fn validate_desc(params: &Params, desc: &[u8]) -> Option<&'static CStr> {
        let mut p = desc;

        for _ in 0..params.width * params.height {
            match p.first() {
                None => return Some(c"Game description shorter than expected"),
                Some(&ch) if hex_value(ch).is_some() => {}
                Some(_) => return Some(c"Invalid character in game description"),
            }
            p = &p[1..];
            while matches!(p.first(), Some(b'h' | b'v')) {
                p = &p[1..];
            }
        }
        if !p.is_empty() {
            return Some(c"Game description longer than expected");
        }
        None
    }

    fn new_game(params: &Params, desc: &[u8]) -> State {
        assert!(params.width > 0 && params.height > 0);
        assert!(params.width > 1 || params.height > 1);

        let (w, h) = (params.width, params.height);
        let at = |x: i32, y: i32| (y * w + x) as usize;
        let inside = |x: i32, y: i32| x >= 0 && x < w && y >= 0 && y < h;
        let mut tiles = vec![0u8; (w * h) as usize];
        let mut barriers = vec![0u8; (w * h) as usize];

        let mut p = desc;
        for y in 0..h {
            for x in 0..w {
                if let Some(&ch) = p.first() {
                    if let Some(v) = hex_value(ch) {
                        tiles[at(x, y)] = v;
                    }
                    p = &p[1..];
                }
                while let Some(&ch @ (b'h' | b'v')) = p.first() {
                    let d1 = if ch == b'v' { R } else { D };
                    let (x2, y2) = offset(w, h, x, y, d1);
                    barriers[at(x, y)] |= d1;
                    barriers[at(x2, y2)] |= reverse(d1);
                    p = &p[1..];
                }
            }
        }

        // Without wrapping, the edge of the grid is a barrier.
        if !params.wrapping {
            for x in 0..w {
                barriers[at(x, 0)] |= U;
                barriers[at(x, h - 1)] |= D;
            }
            for y in 0..h {
                barriers[at(0, y)] |= L;
                barriers[at(w - 1, y)] |= R;
            }
        }

        // Mark the corners where two barriers meet, in all four squares
        // round the corner, so that they are drawn joined up.
        for y in 0..h {
            for x in 0..w {
                for dir in DIRECTIONS {
                    let dir2 = turn_left(dir);
                    let mut corner = false;

                    if barriers[at(x, y)] & dir == 0 {
                        continue;
                    }
                    if barriers[at(x, y)] & dir2 != 0 {
                        corner = true;
                    }

                    let (x1, y1) = (x + dx(dir), y + dy(dir));
                    if inside(x1, y1) && barriers[at(x1, y1)] & dir2 != 0 {
                        corner = true;
                    }

                    let (x2, y2) = (x + dx(dir2), y + dy(dir2));
                    if inside(x2, y2) && barriers[at(x2, y2)] & dir != 0 {
                        corner = true;
                    }

                    if corner {
                        barriers[at(x, y)] |= dir << 4;
                        if inside(x1, y1) {
                            barriers[at(x1, y1)] |= turn_left(dir) << 4;
                        }
                        if inside(x2, y2) {
                            barriers[at(x2, y2)] |= turn_right(dir) << 4;
                        }
                        let (x3, y3) = (x + dx(dir) + dx(dir2), y + dy(dir) + dy(dir2));
                        if inside(x3, y3) {
                            barriers[at(x3, y3)] |= reverse(dir) << 4;
                        }
                    }
                }
            }
        }

        State {
            width: w,
            height: h,
            cx: w / 2,
            cy: h / 2,
            completed: 0,
            used_solve: false,
            move_count: 0,
            movetarget: params.movetarget,
            last_move_row: -1,
            last_move_col: -1,
            last_move_dir: 0,
            tiles,
            barriers: Rc::new(barriers),
        }
    }

    fn solve(_orig: &State, _curr: &State, aux: Option<&[u8]>) -> Result<String, &'static CStr> {
        match aux {
            Some(aux) => Ok(String::from_utf8_lossy(aux).into_owned()),
            None => Err(c"Solution not known for this puzzle"),
        }
    }

    fn new_ui(_state: Option<&State>) -> Ui {
        Ui {
            cur_x: 0,
            cur_y: -1,
            cur_visible: unsafe { ffi::getenv_bool(c"PUZZLES_SHOW_CURSOR".as_ptr(), 0) } != 0,
        }
    }

    fn set_cursor_visibility(ui: &mut Ui, visible: bool) {
        ui.cur_visible = visible;
    }

    fn changed_state(_ui: &mut Ui, old: Option<&State>, new: &State) -> bool {
        new.completed != 0 && !new.used_solve && old.is_some_and(|old| old.completed == 0)
    }

    fn current_key_label(ui: &Ui, _state: &State, button: i32) -> &'static CStr {
        if (button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2) && ui.cur_visible {
            c"Slide"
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
        let button = button & !ffi::MOD_MASK;
        let (w, h) = (state.width, state.height);
        let (cx, cy);

        if matches!(button, ffi::CURSOR_UP | ffi::CURSOR_DOWN | ffi::CURSOR_LEFT | ffi::CURSOR_RIGHT) {
            let mut cpos = c2pos(w, h, ui.cur_x, ui.cur_y);
            let diff = c2diff(w, h, ui.cur_x, ui.cur_y, button);

            if diff != 0 {
                // Possibly more than once, to skip the places where the
                // centre row and column have no arrows.
                loop {
                    cpos += diff;
                    (ui.cur_x, ui.cur_y) = pos2c(w, h, cpos);
                    if !(ui.cur_x == state.cx || ui.cur_y == state.cy) {
                        break;
                    }
                }
            }

            ui.cur_visible = true;
            return Move::UiUpdate;
        }

        if button == ffi::LEFT_BUTTON || button == ffi::RIGHT_BUTTON {
            let Some(ds) = ds.filter(|ds| ds.tilesize > 0) else { return Move::Unused };
            let ts = ds.tilesize;
            cx = (x - (ds.border() + TILE_BORDER) + 2 * ts) / ts - 2;
            cy = (y - (ds.border() + TILE_BORDER) + 2 * ts) / ts - 2;
            ui.cur_visible = false;
        } else if button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2 {
            if ui.cur_visible {
                cx = ui.cur_x;
                cy = ui.cur_y;
            } else {
                // The first press only shows the cursor.
                ui.cur_visible = true;
                return Move::UiUpdate;
            }
        } else {
            return Move::Unused;
        }

        // An arrow at either end of a row or column, but not of those
        // through the centre.
        let (mut ddx, mut ddy);
        if cy >= 0 && cy < h && cy != state.cy {
            ddx = match cx {
                -1 => 1,
                _ if cx == w => -1,
                _ => return Move::Unused,
            };
            ddy = 0;
        } else if cx >= 0 && cx < w && cx != state.cx {
            ddy = match cy {
                -1 => 1,
                _ if cy == h => -1,
                _ => return Move::Unused,
            };
            ddx = 0;
        } else {
            return Move::Unused;
        }

        // The right button slides the other way.
        if button == ffi::RIGHT_BUTTON || button == ffi::CURSOR_SELECT2 {
            ddx = -ddx;
            ddy = -ddy;
        }

        Move::Make(if ddx == 0 { format!("C{cx},{ddy}") } else { format!("R{cy},{ddx}") })
    }

    fn execute_move(from: &State, mv: &[u8]) -> Option<State> {
        let (w, h) = (from.width, from.height);
        let kind = *mv.first()?;

        // `C` or `R`, the column or row, and how far to slide it.
        let slide = (kind == b'C' || kind == b'R')
            .then(|| {
                let (c, rest) = scan_int(&mv[1..])?;
                let (d, _) = scan_int(rest.strip_prefix(b",")?)?;
                let (lines, length) = if kind == b'C' { (w, h) } else { (h, w) };
                (c >= 0 && c < lines && d <= length && d >= -length && d != 0).then_some((c, d))
            })
            .flatten();

        let Some((c, d)) = slide else {
            // Or `S` and the whole solved grid.
            if kind == b'S' && mv.len() == (w * h + 1) as usize {
                let mut ret = from.clone();
                ret.used_solve = true;
                ret.completed = 1;
                ret.move_count = 1;
                for (tile, &ch) in ret.tiles.iter_mut().zip(&mv[1..]) {
                    *tile = hex_value(ch)?;
                }
                return Some(ret);
            }
            return None;
        };
        let col = kind == b'C';

        let mut ret = from.clone();
        if col {
            slide_col_int(w, h, &mut ret.tiles, d, c);
        } else {
            slide_row_int(w, &mut ret.tiles, d, c);
        }

        ret.move_count += 1;
        ret.last_move_row = if col { -1 } else { c };
        ret.last_move_col = if col { c } else { -1 };
        ret.last_move_dir = d;

        if ret.completed == 0 && compute_active(&ret, -1, -1).iter().all(|&a| a != 0) {
            ret.completed = ret.move_count;
        }

        Some(ret)
    }

    fn compute_size(params: &Params, tilesize: i32, _ui: Option<&Ui>) -> (i32, i32) {
        (
            tilesize * 2 + tilesize * params.width + TILE_BORDER,
            tilesize * 2 + tilesize * params.height + TILE_BORDER,
        )
    }

    fn set_size(_dr: &mut Drawing, ds: &mut DrawState, _params: &Params, tilesize: i32) {
        ds.tilesize = tilesize;
    }

    fn colours(fe: &Frontend) -> Vec<f32> {
        let mut ret = vec![0.0f32; 3 * NCOLOURS];
        let background = fe.default_colour();
        let mut set = |colour: usize, rgb: [f32; 3]| ret[3 * colour..3 * colour + 3].copy_from_slice(&rgb);

        set(COL_BACKGROUND, background);
        set(COL_WIRE, [0.0, 0.0, 0.0]);
        // Powered wires and endpoints are cyan, barriers red, and
        // unpowered endpoints blue.
        set(COL_POWERED, [0.0, 1.0, 1.0]);
        set(COL_BARRIER, [1.0, 0.0, 0.0]);
        set(COL_ENDPOINT, [0.0, 0.0, 1.0]);
        // Tile borders are a darker grey than the background, and a
        // flashing tile is in between.
        set(COL_BORDER, background.map(|c| 0.5 * c));
        set(COL_FLASHING, background.map(|c| 0.75 * c));
        set(COL_LOWLIGHT, background.map(|c| c * 0.8));
        set(COL_TEXT, [0.0, 0.0, 0.0]);
        ret
    }

    fn new_drawstate(_dr: &mut Drawing, state: &State) -> DrawState {
        DrawState {
            started: false,
            width: state.width,
            height: state.height,
            tilesize: 0, // not decided yet
            visible: vec![0xFF; state.tiles.len()],
            cur_x: -1,
            cur_y: -1,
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
        let (mut old, mut state, mut t) = (old, state, anim_time);
        let ts = ds.tilesize;

        // The barriers round the outside and the arrows, the first time.
        if !ds.started {
            ds.started = true;

            for phase in 0..2 {
                for x in 0..ds.width {
                    let top = state.barrier(x, 0);
                    if top & UL != 0 {
                        draw_barrier_corner(dr, ds, x, -1, LD, phase);
                    }
                    if top & RU != 0 {
                        draw_barrier_corner(dr, ds, x, -1, DR, phase);
                    }
                    if top & U != 0 {
                        draw_barrier(dr, ds, x, -1, D, phase);
                    }
                    let bottom = state.barrier(x, ds.height - 1);
                    if bottom & DR != 0 {
                        draw_barrier_corner(dr, ds, x, ds.height, RU, phase);
                    }
                    if bottom & LD != 0 {
                        draw_barrier_corner(dr, ds, x, ds.height, UL, phase);
                    }
                    if bottom & D != 0 {
                        draw_barrier(dr, ds, x, ds.height, U, phase);
                    }
                }

                for y in 0..ds.height {
                    let left = state.barrier(0, y);
                    if left & UL != 0 {
                        draw_barrier_corner(dr, ds, -1, y, RU, phase);
                    }
                    if left & LD != 0 {
                        draw_barrier_corner(dr, ds, -1, y, DR, phase);
                    }
                    if left & L != 0 {
                        draw_barrier(dr, ds, -1, y, R, phase);
                    }
                    let right = state.barrier(ds.width - 1, y);
                    if right & RU != 0 {
                        draw_barrier_corner(dr, ds, ds.width, y, UL, phase);
                    }
                    if right & DR != 0 {
                        draw_barrier_corner(dr, ds, ds.width, y, LD, phase);
                    }
                    if right & R != 0 {
                        draw_barrier(dr, ds, ds.width, y, L, phase);
                    }
                }
            }

            for x in 0..ds.width {
                if x == state.cx {
                    continue;
                }
                draw_arrow(dr, ds, x, 0, 1, 0, false);
                draw_arrow(dr, ds, x + 1, ds.height, -1, 0, false);
            }
            for y in 0..ds.height {
                if y == state.cy {
                    continue;
                }
                draw_arrow(dr, ds, ds.width, y, 0, 1, false);
                draw_arrow(dr, ds, 0, y + 1, 0, -1, false);
            }
        }

        let (cur_x, cur_y) = if ui.cur_visible { (ui.cur_x, ui.cur_y) } else { (-1, -1) };
        if cur_x != ds.cur_x || cur_y != ds.cur_y {
            // The cursor has moved: redraw the arrow it is on now and the
            // one it was on.
            assert!(cur_x != state.cx && cur_y != state.cy);

            draw_arrow_for_cursor(dr, ds, cur_x, cur_y, true);
            draw_arrow_for_cursor(dr, ds, ds.cur_x, ds.cur_y, false);
            ds.cur_x = cur_x;
            ds.cur_y = cur_y;
        }

        // For an undo, run the animation backwards.
        if let Some(o) = old {
            if o.move_count > state.move_count {
                old = Some(state);
                state = o;
                t = ANIM_TIME - t;
            }
        }

        let (mut xshift, mut yshift) = (0.0f32, 0.0f32);
        if old.is_some() && t < ANIM_TIME {
            let remaining = (1.0 - t / ANIM_TIME) * state.last_move_dir as f32;
            if state.last_move_row != -1 {
                xshift = remaining;
            }
            if state.last_move_col != -1 {
                yshift = remaining;
            }
        }

        let frame = if flash_time > 0.0 { (flash_time / FLASH_FRAME) as i32 } else { -1 };

        // Draw every tile that differs from how it was last drawn.
        let active = if xshift != 0.0 || yshift != 0.0 {
            compute_active(state, state.last_move_row, state.last_move_col)
        } else {
            compute_active(state, -1, -1)
        };

        dr.clip(ds.border(), ds.border(), ts * state.width + TILE_BORDER, ts * state.height + TILE_BORDER);

        for x in 0..ds.width {
            for y in 0..ds.height {
                let i = state.at(x, y);
                let mut c = state.tiles[i] | active[i];

                if frame >= 0 {
                    // The flash spreads outwards from the centre.
                    let dist = (x - state.cx).abs().max((y - state.cy).abs());
                    if frame >= dist && frame < dist + 4 {
                        let flash = if (frame - dist) & 1 != 0 { FLASHING } else { 0 };
                        c = (c & !FLASHING) | flash;
                    }
                }

                let moving = x == state.last_move_col || y == state.last_move_row;
                if ds.visible[i] != c || ds.visible[i] == 0xFF || moving {
                    let xs = if y == state.last_move_row { xshift } else { 0.0 };
                    let ys = if x == state.last_move_col { yshift } else { 0.0 };

                    draw_tile(dr, ds, state, x, y, c, xs, ys);
                    // The tile sliding off one side comes in at the other.
                    if xs < 0.0 && x == 0 {
                        draw_tile(dr, ds, state, state.width, y, c, xs, ys);
                    } else if xs > 0.0 && x == state.width - 1 {
                        draw_tile(dr, ds, state, -1, y, c, xs, ys);
                    } else if ys < 0.0 && y == 0 {
                        draw_tile(dr, ds, state, x, state.height, c, xs, ys);
                    } else if ys > 0.0 && y == state.height - 1 {
                        draw_tile(dr, ds, state, x, -1, c, xs, ys);
                    }

                    ds.visible[i] = if moving { 0xFF } else { c };
                }
            }
        }

        for x in 0..ds.width {
            for y in 0..ds.height {
                draw_tile_barriers(dr, ds, state, x, y);
            }
        }

        dr.unclip();

        let n = state.tiles.len();
        let nactive = active.iter().filter(|&&a| a != 0).count();
        let mut status = String::new();
        if state.used_solve {
            let _ = write!(status, "Moves since auto-solve: {}", state.move_count - state.completed);
        } else {
            if state.completed != 0 {
                status.push_str("COMPLETED! ");
            }
            let moves = if state.completed != 0 { state.completed } else { state.move_count };
            let _ = write!(status, "Moves: {moves}");
        }
        if state.movetarget != 0 {
            let _ = write!(status, " (target {})", state.movetarget);
        }
        let _ = write!(status, " Active: {nactive}/{n}");
        dr.status_bar(&status);
    }

    fn anim_length(_old: &State, _new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        ANIM_TIME
    }

    fn flash_length(old: &State, new: &State, _dir: i32, _ui: &mut Ui) -> f32 {
        // Long enough to reach the corner furthest from the centre.
        if old.completed == 0 && new.completed != 0 && !old.used_solve && !new.used_solve {
            let size = (new.cx + 1).max(new.cy + 1).max(new.width - new.cx).max(new.height - new.cy).max(0);
            return FLASH_FRAME * (size + 4) as f32;
        }
        0.0
    }

    fn cursor_location(
        ui: &Ui,
        ds: &DrawState,
        _state: &State,
        _params: &Params,
    ) -> Option<(i32, i32, i32, i32)> {
        let ts = ds.tilesize;
        ui.cur_visible.then(|| (ds.border() + ts * ui.cur_x, ds.border() + ts * ui.cur_y, ts, ts))
    }

    fn status(state: &State) -> i32 {
        (state.completed != 0) as i32
    }
}

crate::export_game!(netslide, Netslide);

// ----------------------------------------------------------------------
// The celebration (the app's own; see `celebrate`): the power comes on.
// The wires turn the victory colour from the source outwards, along
// every path at once, and each terminal sparkles as it is reached.

use crate::celebrate as party;

/// How far each tile is from the source along the wires, or -1.
fn scene_distances(state: &State) -> Vec<i32> {
    let (w, h) = (state.width, state.height);
    let mut dist = vec![-1; state.tiles.len()];
    dist[state.at(state.cx, state.cy)] = 0;
    let mut todo = alloc::collections::VecDeque::from([(state.cx, state.cy)]);
    while let Some((x1, y1)) = todo.pop_front() {
        for d1 in DIRECTIONS {
            let (x2, y2) = offset(w, h, x1, y1, d1);
            if state.tile(x1, y1) & d1 != 0
                && state.tile(x2, y2) & reverse(d1) != 0
                && state.barrier(x1, y1) & d1 == 0
                && dist[state.at(x2, y2)] < 0
            {
                dist[state.at(x2, y2)] = dist[state.at(x1, y1)] + 1;
                todo.push_back((x2, y2));
            }
        }
    }
    dist
}

/// When the last terminal has been reached.
const SCENE_LIT: f32 = 2.4;

fn scene_length(_state: &State) -> f32 {
    SCENE_LIT + 0.9
}

fn scene_draw(dr: &mut Drawing, ds: &DrawState, state: &State, _ui: &Ui, t: f32) {
    let ts = ds.tilesize;
    let tsf = ts as f32;
    let (w, h) = (state.width, state.height);
    if ts < 6 {
        return;
    }
    // The middle of a tile, as its wires are drawn.
    let middle = (TILE_BORDER as f32 + (ts - TILE_BORDER) as f32 / 2.0 - 0.5) as i32;
    let centre = |x: i32, y: i32| (ds.border() + ts * x + middle, ds.border() + ts * y + middle);

    // The front goes out from the source a tile at a time. In each tile
    // the wire it comes in by fills from the edge to the middle, then
    // the others from the middle to their edges.
    let dist = scene_distances(state);
    let far = dist.iter().copied().max().unwrap_or(0).max(1) as f32;
    let front = (far + 1.0) * party::phase(t, 0.1, SCENE_LIT) - 0.5;
    let per_tile = (SCENE_LIT - 0.1) / (far + 1.0);
    let half = (ts / 20).max(1);
    let reach = (ts + 1) / 2;
    for y in 0..h {
        for x in 0..w {
            let d = dist[state.at(x, y)];
            if d < 0 || front <= d as f32 - 0.5 {
                continue;
            }
            let (cx, cy) = centre(x, y);
            let mut inward = 0u8;
            for dir in DIRECTIONS {
                if state.tile(x, y) & dir == 0 {
                    continue;
                }
                let (nx, ny) = offset(w, h, x, y, dir);
                let joined = state.tile(nx, ny) & reverse(dir) != 0 && state.barrier(x, y) & dir == 0;
                let comes_in = inward == 0 && d > 0 && joined && dist[state.at(nx, ny)] == d - 1;
                if comes_in {
                    inward = dir;
                }
                let (from, to) = if comes_in {
                    let p = party::phase(front, d as f32 - 0.5, d as f32);
                    (reach - (reach as f32 * p) as i32, reach)
                } else {
                    (0, (reach as f32 * party::phase(front, d as f32, d as f32 + 0.5)) as i32)
                };
                if to <= from {
                    continue;
                }
                let (ax, ay) = (cx + dx(dir) * from, cy + dy(dir) * from);
                let (bx, by) = (cx + dx(dir) * to, cy + dy(dir) * to);
                let (left, top) = (ax.min(bx) - half * dy(dir).abs(), ay.min(by) - half * dx(dir).abs());
                let wide = (ax - bx).abs() + 2 * half * dy(dir).abs() + 1;
                let tall = (ay - by).abs() + 2 * half * dx(dir).abs() + 1;
                dr.rect(left, top, wide, tall, party::VICTORY);
            }
            if front < d as f32 {
                continue;
            }
            // The middle of the tile: the joint, or the box of a
            // terminal, which sparkles as it lights. The source keeps
            // its own box.
            let terminal = count(state.tile(x, y)) == 1;
            let source = x == state.cx && y == state.cy;
            if terminal || source {
                let r = (tsf * 0.24) as i32;
                let fill = if source { party::BLACK } else { party::VICTORY };
                dr.rect(cx - r, cy - r, 2 * r + 1, 2 * r + 1, party::BLACK);
                dr.rect(cx - r + 1, cy - r + 1, 2 * r - 1, 2 * r - 1, fill);
            } else {
                dr.rect(cx - half, cy - half, 2 * half + 1, 2 * half + 1, party::VICTORY);
            }
            if terminal && !source {
                let since = (front - d as f32) * per_tile + (t - SCENE_LIT).max(0.0);
                let seed = (x * 31 + y) as u32;
                party::glint(dr, cx as f32, cy as f32, tsf * 0.8, since / 0.6, party::WHITE);
                party::burst(dr, cx as f32, cy as f32, tsf * 0.7, since / 0.7, 8, seed, party::GOLD);
            }
        }
    }
    dr.update(0, 0, (w + 2) * ts + TILE_BORDER, (h + 2) * ts + TILE_BORDER);
}

pub static SCENE: party::Scene = crate::scene!(c"Netslide", State, DrawState, Ui, scene_length, scene_draw);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::game::GameTable;
    use crate::harness::{compare, Session};
    use std::collections::{HashSet, VecDeque};

    extern "C" {
        /// The original C implementation.
        static cref_netslide: GameTable;
    }

    fn c() -> &'static GameTable {
        unsafe { &*core::ptr::addr_of!(cref_netslide) }
    }

    fn params(text: &str) -> Params {
        let mut p = Netslide::default_params();
        Netslide::decode_params(&mut p, text.as_bytes());
        p
    }

    /// A generated puzzle and its solution.
    fn generate(text: &str, seed: &str) -> (Params, State, String) {
        let p = params(text);
        assert_eq!(Netslide::validate_params(&p, true), None, "{text}");
        let mut rs = RandomState::new(seed.as_bytes());
        let NewDesc { desc, aux } = Netslide::new_desc(&p, &mut rs, false);
        assert_eq!(Netslide::validate_desc(&p, desc.as_bytes()), None, "{desc}");
        let state = Netslide::new_game(&p, desc.as_bytes());
        (p, state, aux.unwrap())
    }

    fn play(state: &State, mv: &str) -> State {
        Netslide::execute_move(state, mv.as_bytes()).unwrap_or_else(|| panic!("move {mv} refused"))
    }

    fn drawstate(state: &State) -> DrawState {
        DrawState {
            started: false,
            width: state.width,
            height: state.height,
            tilesize: 48,
            visible: vec![0xFF; state.tiles.len()],
            cur_x: -1,
            cur_y: -1,
        }
    }

    /// Clicks in the middle of the tile-sized cell at (x, y), where -1 and
    /// the width or height are the arrows round the grid.
    fn click(state: &State, ui: &mut Ui, x: i32, y: i32, button: i32) -> Move {
        let ds = drawstate(state);
        Netslide::interpret_move(state, ui, Some(&ds), 48 + 48 * x + 24, 48 + 48 * y + 24, button)
    }

    fn make(mv: &str) -> Move {
        Move::Make(mv.into())
    }

    #[test]
    fn matches_c_on_presets() {
        let presets: Vec<String> =
            (0..9).map(|i| Netslide::encode_params(&Netslide::fetch_preset(i).unwrap().1, true)).collect();
        for text in &presets {
            for seed in 0..5 {
                compare(c(), &netslide, Some(text), &format!("seed{seed}"), seed, 150, "");
            }
        }
        compare(c(), &netslide, None, "default", 7, 150, "");
    }

    #[test]
    fn matches_c_on_other_sizes_and_rules() {
        for text in [
            "2x2",
            "2x2w",
            "2x7",
            "7x2w",
            "6x4wb0.5",
            "5x5b0.3m10",
            "4x4wm3",
            "9x9b1",
            "8x3w",
            "3x3m1",
            "12x12b0.2",
            "5x8wb1",
            "6x6b0.75m40",
            "3x4b.5",
        ] {
            for seed in 0..4 {
                compare(c(), &netslide, Some(text), &format!("odd{seed}"), seed, 120, "");
            }
        }
    }

    #[test]
    fn matches_c_on_large_grids() {
        for text in ["30x30b0.1", "40x25w", "25x40wb0.6m30"] {
            compare(c(), &netslide, Some(text), "big", 3, 40, "");
        }
    }

    #[test]
    fn matches_c_round_the_ring_of_arrows() {
        // Walk the cursor round the arrows, sliding as it goes, with an
        // undo now and then; and then Solve and carry on.
        for (text, seed) in [("3x3", "a"), ("4x4w", "b"), ("5x3b0.5", "c"), ("2x6wm5", "d"), ("7x7b1", "e")] {
            let run = |game: &'static GameTable| {
                let mut s = Session::new(game, Some(text), seed);
                let mut lcg = 99u32;
                let arrows = [ffi::CURSOR_RIGHT, ffi::CURSOR_DOWN, ffi::CURSOR_LEFT, ffi::CURSOR_UP];
                for step in 0..300 {
                    lcg = lcg.wrapping_mul(1103515245).wrapping_add(12345);
                    let r = (lcg >> 16) as usize;
                    match r % 7 {
                        0 | 1 => s.key(0, 0, ffi::CURSOR_SELECT),
                        2 => s.key(0, 0, ffi::CURSOR_SELECT2),
                        3 if step % 3 == 0 => s.key(0, 0, b'u' as i32),
                        _ => s.key(0, 0, arrows[(r / 7) % 4] | if r & 64 != 0 { ffi::MOD_SHFT } else { 0 }),
                    }
                    if step == 200 {
                        s.solve();
                    }
                }
                (s.status(), s.transcript())
            };
            let (c_run, r_run) = (run(c()), run(&netslide));
            assert!(c_run == r_run, "{text}: transcripts differ");
        }
    }

    #[test]
    fn params_round_trip() {
        for (text, full, short) in [
            ("3x3", "3x3", "3x3"),
            ("5", "5x5", "5x5"),
            ("4x6w", "4x6w", "4x6w"),
            ("4x6b1", "4x6b1", "4x6"),
            ("4x6wb0.5", "4x6wb0.5", "4x6w"),
            ("7x7b0.125m12", "7x7b0.125m12", "7x7m12"),
            ("7x7m12", "7x7m12", "7x7m12"),
            ("3x3b.3", "3x3b0.3", "3x3"),
        ] {
            let p = params(text);
            assert_eq!(Netslide::encode_params(&p, true), full);
            assert_eq!(Netslide::encode_params(&p, false), short);
        }
        // Without a height, nothing else is read.
        assert_eq!(
            params("5wb1m3"),
            Params { width: 5, height: 5, wrapping: false, barrier_probability: 0.0, movetarget: 0 }
        );
        // Decoding starts again from no wrapping, barriers or target.
        let mut p = params("4x4wb1m9");
        Netslide::decode_params(&mut p, b"3x3");
        assert_eq!(Netslide::encode_params(&p, true), "3x3");
    }

    #[test]
    fn presets_come_in_three_difficulties() {
        let names: Vec<String> = (0..9).map(|i| Netslide::fetch_preset(i).unwrap().0).collect();
        assert_eq!(names[..4], ["3x3 Easy", "3x3 Medium", "3x3 Hard", "4x4 Easy"]);
        assert_eq!(names[8], "5x5 Hard");
        assert!(Netslide::fetch_preset(9).is_none());
        assert!(Netslide::fetch_preset(-1).is_none());
        assert_eq!(Netslide::fetch_preset(0).unwrap().1, Netslide::default_params());
        assert_eq!(Netslide::encode_params(&Netslide::fetch_preset(5).unwrap().1, true), "4x4w");
    }

    #[test]
    fn validate_params_reports_each_kind_of_error() {
        let check = |p: &Params| Netslide::validate_params(p, true).map(|e| e.to_str().unwrap());
        let ok = params("3x3b0.5m4");
        assert_eq!(check(&ok), None);
        assert_eq!(check(&params("1x5")), Some("Width and height must both be greater than one"));
        assert_eq!(check(&params("5x1")), Some("Width and height must both be greater than one"));
        assert_eq!(check(&params("0x0")), Some("Width and height must both be greater than one"));
        assert_eq!(check(&params("70000x70000")), Some("Width times height must not be unreasonably large"));
        assert_eq!(
            check(&Params { barrier_probability: -0.1, ..ok.clone() }),
            Some("Barrier probability may not be negative")
        );
        assert_eq!(check(&params("3x3b1.5")), Some("Barrier probability may not be greater than 1"));
        assert_eq!(
            check(&Params { movetarget: -1, ..ok.clone() }),
            Some("Number of shuffling moves may not be negative")
        );
        assert_eq!(check(&params("2x2wb1")), None);
    }

    #[test]
    fn validate_desc_reports_each_kind_of_error() {
        let p = params("2x2");
        let check = |desc: &str| Netslide::validate_desc(&p, desc.as_bytes()).map(|e| e.to_str().unwrap());
        assert_eq!(check("1234"), None);
        assert_eq!(check("aBcF"), None);
        assert_eq!(check("1v2h3vh4"), None);
        assert_eq!(check("123"), Some("Game description shorter than expected"));
        assert_eq!(check("12v"), Some("Game description shorter than expected"));
        assert_eq!(check("12g4"), Some("Invalid character in game description"));
        assert_eq!(check("v1234"), Some("Invalid character in game description"));
        assert_eq!(check("12345"), Some("Game description longer than expected"));
        assert_eq!(check("1234x"), Some("Game description longer than expected"));
    }

    /// The solved grid as tiles.
    fn solution_tiles(aux: &str) -> Vec<u8> {
        aux.bytes().skip(1).map(|ch| hex_value(ch).unwrap()).collect()
    }

    #[test]
    fn solutions_are_spanning_trees_without_crosses() {
        for text in ["3x3", "4x4w", "5x5b1", "2x2", "2x9w", "9x2", "12x7wb0.3", "15x15"] {
            for seed in 0..6 {
                let (p, state, aux) = generate(text, &format!("tree{seed}"));
                let (w, h) = (p.width, p.height);
                let tiles = solution_tiles(&aux);
                assert_eq!(tiles.len(), (w * h) as usize);

                let mut wires = 0;
                for y in 0..h {
                    for x in 0..w {
                        let t = tiles[(y * w + x) as usize];
                        assert!(count(t) >= 1 && count(t) <= 3, "{text}: tile {t:x}");
                        for d in DIRECTIONS {
                            if t & d != 0 {
                                // Every wire is met by one coming back, and
                                // none leaves a grid that does not wrap.
                                let (x2, y2) = offset(w, h, x, y, d);
                                assert!(tiles[(y2 * w + x2) as usize] & reverse(d) != 0);
                                if !p.wrapping {
                                    assert_eq!((x2, y2), (x + dx(d), y + dy(d)));
                                }
                                wires += 1;
                            }
                        }
                    }
                }
                // Connected with one link fewer than there are tiles: a tree.
                assert_eq!(wires, 2 * (w * h - 1));
                let solved = play(&state, &aux);
                assert!(compute_active(&solved, -1, -1).iter().all(|&a| a == ACTIVE), "{text}");

                // The puzzle is the same tiles moved about; the centre
                // never moves.
                let mut a = state.tiles.clone();
                let mut b = tiles.clone();
                a.sort_unstable();
                b.sort_unstable();
                assert_eq!(a, b);
                assert_eq!(state.tile(state.cx, state.cy), tiles[state.at(state.cx, state.cy)]);
            }
        }
    }

    #[test]
    fn barriers_never_cut_the_solution() {
        for (text, all) in [("5x5b1", true), ("6x4wb1", true), ("7x7b0.5", false), ("4x4", false)] {
            let (p, state, aux) = generate(text, "barriers");
            let (w, h) = (p.width, p.height);
            let tiles = solution_tiles(&aux);
            let (mut walls, mut gaps) = (0, 0);
            for y in 0..h {
                for x in 0..w {
                    for d in [R, D] {
                        let (x2, y2) = offset(w, h, x, y, d);
                        let edge = !p.wrapping && (x2, y2) != (x + dx(d), y + dy(d));
                        let barrier = state.barrier(x, y) & d != 0;
                        // Both sides agree.
                        assert_eq!(barrier, state.barrier(x2, y2) & reverse(d) != 0);
                        if edge {
                            assert!(barrier, "the edge of the grid is a barrier");
                        } else if tiles[(y * w + x) as usize] & d != 0 {
                            assert!(!barrier, "{text}: a barrier across a wire of the solution");
                        } else if barrier {
                            walls += 1;
                        } else {
                            gaps += 1;
                        }
                    }
                }
            }
            if all {
                assert_eq!(gaps, 0, "{text}");
            } else if p.barrier_probability == 0.0 {
                assert_eq!(walls, 0, "{text}");
            } else {
                assert_eq!(walls, ((walls + gaps) as f32 * p.barrier_probability) as i32, "{text}");
            }
        }
    }

    #[test]
    fn barrier_corners_are_marked_all_round() {
        // Where two or more pieces of barrier meet at a point, all four
        // tiles round that point carry the flag for their corner there.
        for (text, seed) in
            [("6x6b0.5", "a"), ("8x5b0.3", "b"), ("5x5b1", "c"), ("7x7b0.1", "d"), ("4x4", "e")]
        {
            let (p, state, _) = generate(text, seed);
            let mut flagged = 0;
            for y in 0..p.height - 1 {
                for x in 0..p.width - 1 {
                    // The point at the bottom right of (x, y).
                    let pieces = [
                        state.barrier(x, y) & R,
                        state.barrier(x, y + 1) & R,
                        state.barrier(x, y) & D,
                        state.barrier(x + 1, y) & D,
                    ];
                    let corner = pieces.iter().filter(|&&b| b != 0).count() >= 2;
                    assert_eq!(state.barrier(x, y) & DR != 0, corner, "{text} ({x}, {y})");
                    assert_eq!(state.barrier(x + 1, y) & LD != 0, corner, "{text} ({x}, {y})");
                    assert_eq!(state.barrier(x, y + 1) & RU != 0, corner, "{text} ({x}, {y})");
                    assert_eq!(state.barrier(x + 1, y + 1) & UL != 0, corner, "{text} ({x}, {y})");
                    flagged += corner as i32;
                }
            }
            assert_eq!(flagged > 0, p.barrier_probability >= 0.3, "{text}");
        }

        // The edge of the grid is a barrier with corners of its own.
        let state = Netslide::new_game(&params("3x3"), b"123456789");
        assert_eq!(state.barrier(0, 0) & 0x0F, U | L);
        assert_eq!(state.barrier(2, 0) & 0x0F, U | R);
        assert_eq!(state.barrier(0, 2) & 0x0F, D | L);
        assert_eq!(state.barrier(2, 2) & 0x0F, D | R);
        assert_eq!(state.barrier(1, 0) & 0x0F, U);
        assert_eq!(state.barrier(1, 1), 0);
        assert!(state.barrier(0, 0) & UL != 0 && state.barrier(2, 2) & DR != 0);

        // `v` is a barrier on the right of a tile and `h` one below it,
        // each seen from both sides.
        let state = Netslide::new_game(&params("3x3"), b"1vh23456789");
        assert_eq!(state.barrier(0, 0) & 0x0F, U | L | R | D);
        assert_eq!(state.barrier(1, 0) & 0x0F, U | L);
        assert_eq!(state.barrier(0, 1) & 0x0F, L | U);

        // With wrapping there is no edge, and a barrier on the last
        // column is also on the first.
        let state = Netslide::new_game(&params("3x3w"), b"123456789");
        assert!(state.barriers.iter().all(|&b| b == 0));
        let state = Netslide::new_game(&params("3x3w"), b"123v456789");
        assert_eq!(state.barrier(2, 0), R);
        assert_eq!(state.barrier(0, 0), L);
    }

    #[test]
    fn sliding_moves_one_line_and_wraps() {
        let state = Netslide::new_game(&params("3x4w"), b"123456789abc");
        // A positive distance moves the tiles towards the start of the
        // line, and the first one round to the end.
        let right = play(&state, "R0,1");
        assert_eq!(right.tiles, [2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12]);
        assert_eq!((right.last_move_row, right.last_move_col, right.last_move_dir), (0, -1, 1));
        assert_eq!(play(&right, "R0,-1").tiles, state.tiles);
        let down = play(&state, "C2,1");
        assert_eq!(down.tiles, [1, 2, 6, 4, 5, 9, 7, 8, 12, 10, 11, 3]);
        assert_eq!((down.last_move_row, down.last_move_col, down.last_move_dir), (-1, 2, 1));
        assert_eq!(play(&down, "C2,-1").tiles, state.tiles);
        assert_eq!(down.move_count, 1);

        // Once round brings everything back.
        let mut s = state.clone();
        for _ in 0..3 {
            s = play(&s, "R3,-1");
        }
        assert_eq!(s.tiles, state.tiles);
        for _ in 0..4 {
            s = play(&s, "C0,1");
        }
        assert_eq!(s.tiles, state.tiles);
        assert_eq!(s.move_count, 7);
    }

    #[test]
    fn bad_moves_are_refused() {
        let state = Netslide::new_game(&params("3x4"), b"123456789abc");
        for mv in [
            "",
            "X0,1",
            "C",
            "C0",
            "C0,",
            "C0;1",
            "C3,1",
            "C-1,1",
            "C0,0",
            "C0,5",
            "C0,-5",
            "R4,1",
            "R0,4",
            "R0,-4",
            "R,1",
            "S123",
            "S123456789abcd",
            "S123456789abg",
        ] {
            assert!(Netslide::execute_move(&state, mv.as_bytes()).is_none(), "{mv:?}");
        }
        // The furthest a line can be asked to go is its own length.
        assert!(Netslide::execute_move(&state, b"C0,4").is_some());
        assert!(Netslide::execute_move(&state, b"R0,-3").is_some());
        assert!(Netslide::execute_move(&state, b"C2, -1").is_some(), "as sscanf reads it");
    }

    #[test]
    fn completing_the_network_is_noticed_and_remembered() {
        for text in ["3x3", "4x4w", "5x4b1"] {
            let (p, _, aux) = generate(text, "complete");
            // The solved grid as a puzzle of its own.
            let solved = Netslide::new_game(&p, &aux.as_bytes()[1..]);
            assert_eq!(solved.completed, 0, "nothing is checked until a move is made");

            let away = play(&solved, "C0,1");
            let mut ui = Netslide::new_ui(Some(&solved));
            assert_eq!(away.completed, 0, "{text}");
            assert!(compute_active(&away, -1, -1).contains(&0));
            assert!(!Netslide::changed_state(&mut ui, Some(&solved), &away));

            let back = play(&away, "C0,-1");
            assert_eq!(back.completed, 2);
            assert_eq!(Netslide::status(&back), 1);
            assert!(Netslide::changed_state(&mut ui, Some(&away), &back));
            assert!(Netslide::flash_length(&away, &back, 1, &mut ui) > 0.0);

            // Further moves do not change the count at completion.
            let on = play(&back, "R0,1");
            assert_eq!((on.completed, on.move_count), (2, 3));
            assert!(!Netslide::changed_state(&mut ui, Some(&back), &on));
            assert_eq!(Netslide::flash_length(&back, &on, 1, &mut ui), 0.0);
        }
    }

    #[test]
    fn solve_needs_the_solution_and_is_not_a_win() {
        let (_, state, aux) = generate("4x4b0.5", "solve");
        assert_eq!(
            Netslide::solve(&state, &state, None).unwrap_err().to_str().unwrap(),
            "Solution not known for this puzzle"
        );
        let mv = Netslide::solve(&state, &state, Some(aux.as_bytes())).unwrap();
        assert_eq!(mv, aux);

        let solved = play(&state, &mv);
        let mut ui = Netslide::new_ui(Some(&state));
        assert!(solved.used_solve);
        assert_eq!((solved.completed, solved.move_count), (1, 1));
        assert_eq!(solved.tiles, solution_tiles(&aux));
        assert!(!Netslide::changed_state(&mut ui, Some(&state), &solved));
        assert_eq!(Netslide::flash_length(&state, &solved, 1, &mut ui), 0.0);
        assert_eq!(Netslide::status(&solved), 1);
    }

    /// The fewest moves that complete the network, up to `limit`.
    fn shortest_solution(start: &State, limit: usize) -> Option<usize> {
        let mut moves = Vec::new();
        for x in (0..start.width).filter(|&x| x != start.cx) {
            moves.push(format!("C{x},1"));
            moves.push(format!("C{x},-1"));
        }
        for y in (0..start.height).filter(|&y| y != start.cy) {
            moves.push(format!("R{y},1"));
            moves.push(format!("R{y},-1"));
        }
        let mut seen = HashSet::from([start.tiles.clone()]);
        let mut queue = VecDeque::from([(start.clone(), 0)]);
        while let Some((state, depth)) = queue.pop_front() {
            if depth == limit {
                continue;
            }
            for mv in &moves {
                let next = play(&state, mv);
                if next.completed != 0 {
                    return Some(depth + 1);
                }
                if seen.insert(next.tiles.clone()) {
                    queue.push_back((next, depth + 1));
                }
            }
        }
        None
    }

    #[test]
    fn puzzles_can_be_solved_within_the_shuffling_moves() {
        for (text, target) in [("3x3m3", 3), ("3x3wm4", 4), ("4x3b1m4", 4), ("3x3", 8), ("2x3m5", 5)] {
            for seed in 0..5 {
                let (_, state, _) = generate(text, &format!("bfs{seed}"));
                let best = shortest_solution(&state, target);
                assert!(best.is_some(), "{text} seed {seed}: no solution in {target} moves");
            }
        }
    }

    #[test]
    fn clicking_an_arrow_slides_its_line() {
        let state = Netslide::new_game(&params("5x4"), b"12345123451234512345");
        let mut ui = Netslide::new_ui(Some(&state));
        assert_eq!((state.cx, state.cy), (2, 2));

        // An arrow pulls its line towards itself; the right button
        // pushes instead.
        assert_eq!(click(&state, &mut ui, 0, -1, ffi::LEFT_BUTTON), make("C0,1"));
        assert_eq!(click(&state, &mut ui, 4, 4, ffi::LEFT_BUTTON), make("C4,-1"));
        assert_eq!(click(&state, &mut ui, 4, 4, ffi::RIGHT_BUTTON), make("C4,1"));
        assert_eq!(click(&state, &mut ui, -1, 0, ffi::LEFT_BUTTON), make("R0,1"));
        assert_eq!(click(&state, &mut ui, 5, 3, ffi::LEFT_BUTTON), make("R3,-1"));
        assert_eq!(click(&state, &mut ui, -1, 3, ffi::RIGHT_BUTTON), make("R3,-1"));

        // Not the lines through the centre, the corners, the grid itself
        // or anything further out.
        for (x, y) in [
            (2, -1),
            (2, 4),
            (-1, 2),
            (5, 2),
            (-1, -1),
            (5, 4),
            (5, -1),
            (-1, 4),
            (1, 1),
            (0, 0),
            (0, -2),
            (6, 1),
        ] {
            assert_eq!(click(&state, &mut ui, x, y, ffi::LEFT_BUTTON), Move::Unused, "({x}, {y})");
        }
        assert_eq!(Netslide::interpret_move(&state, &mut ui, None, 70, 20, ffi::LEFT_BUTTON), Move::Unused);
        assert_eq!(Netslide::interpret_move(&state, &mut ui, None, 0, 0, b'x' as i32), Move::Unused);
    }

    #[test]
    fn the_cursor_goes_round_the_arrows_and_skips_the_centre() {
        let state = Netslide::new_game(&params("3x3"), b"123456789");
        let mut ui = Netslide::new_ui(Some(&state));
        let label = |ui: &Ui, b| Netslide::current_key_label(ui, &state, b).to_str().unwrap();
        let key = |ui: &mut Ui, b| Netslide::interpret_move(&state, ui, None, 0, 0, b);

        // Select first only shows the cursor, above the first column.
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "");
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), Move::UiUpdate);
        assert!(ui.cur_visible);
        assert_eq!((ui.cur_x, ui.cur_y), (0, -1));
        assert_eq!(label(&ui, ffi::CURSOR_SELECT), "Slide");
        assert_eq!(label(&ui, ffi::CURSOR_SELECT2), "Slide");
        assert_eq!(label(&ui, b'x' as i32), "");
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), make("C0,1"));
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT2), make("C0,-1"));

        // Right skips the middle column, then turns the corner.
        let mut seen = Vec::new();
        for _ in 0..8 {
            assert_eq!(key(&mut ui, ffi::CURSOR_RIGHT), Move::UiUpdate);
            seen.push((ui.cur_x, ui.cur_y));
        }
        assert_eq!(seen[..3], [(2, -1), (3, 0), (3, 0)]);
        // Down the right side, skipping the middle row.
        assert_eq!(key(&mut ui, ffi::CURSOR_DOWN), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (3, 2));
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), make("R2,-1"));
        assert_eq!(key(&mut ui, ffi::CURSOR_DOWN), Move::UiUpdate);
        assert_eq!((ui.cur_x, ui.cur_y), (2, 3));
        assert_eq!(key(&mut ui, ffi::CURSOR_SELECT), make("C2,-1"));
        // All the way round never lands on the centre lines.
        for _ in 0..20 {
            key(&mut ui, ffi::CURSOR_LEFT | ffi::MOD_SHFT);
            key(&mut ui, ffi::CURSOR_UP);
            assert!(ui.cur_x != 1 && ui.cur_y != 1);
        }
    }

    #[test]
    fn a_sliding_line_is_cut_off_from_the_power() {
        let (p, _, aux) = generate("5x5", "moving");
        let solved = Netslide::new_game(&p, &aux.as_bytes()[1..]);
        assert!(compute_active(&solved, -1, -1).iter().all(|&a| a == ACTIVE));
        let active = compute_active(&solved, 0, -1);
        for x in 0..5 {
            assert_eq!(active[solved.at(x, 0)], 0);
        }
        assert_eq!(active[solved.at(solved.cx, solved.cy)], ACTIVE);
        let active = compute_active(&solved, -1, 4);
        for y in 0..5 {
            assert_eq!(active[solved.at(4, y)], 0);
        }
    }

    #[test]
    fn sizes_follow_the_tile_size() {
        assert_eq!(Netslide::compute_size(&params("3x3"), 48, None), (5 * 48 + 1, 5 * 48 + 1));
        assert_eq!(Netslide::compute_size(&params("7x2"), 10, None), (91, 41));
    }
}
