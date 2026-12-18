//! The app's front end: what sits between the mid-end and the host (the
//! JNI bridge in `jni`, the generator process in `generator`, or a test).
//!
//! Instead of calling back into the host for every drawing primitive, it
//! records drawing operations into a compact array of 32-bit words which
//! the host replays in one go. Operations that fall entirely outside the
//! current viewport are dropped, so a very large puzzle that is zoomed in
//! only pays for the part of the board that is on screen.
//!
//! This was `frontend/pfe.c`, with the parts of `jni_bridge.c` that put
//! presets, configuration boxes and keys into text for the app.

use crate::drawing::{Blit, Host};
use crate::ffi::game;
use crate::list::{gamelist, gamenames};
use crate::midend::{self, Fresh, Kind, Play, Value};
use crate::sys;
use alloc::boxed::Box;
use alloc::string::ToString;
use alloc::vec::Vec;
use core::ffi::{c_char, c_int, c_void, CStr};

// The commands in the draw buffer. Each starts with its code, followed
// by the fields listed. Floats are stored by their bits. Coordinates are
// in puzzle pixels, not relative to the viewport: the host applies the
// viewport's translation.
/// `x y w h colour`
pub const OP_RECT: i32 = 1;
/// `colour thickness(f) x1(f) y1(f) x2(f) y2(f)`
pub const OP_LINE: i32 = 2;
/// `fill outline thickness(f) npoints coords[2n]`
pub const OP_POLY: i32 = 3;
/// `fill outline thickness(f) cx(f) cy(f) r(f)`
pub const OP_CIRCLE: i32 = 4;
/// `x y fonttype size align colour nbytes bytes...` (padded to a word)
pub const OP_TEXT: i32 = 5;
/// `x y w h`
pub const OP_CLIP: i32 = 6;
/// (nothing)
pub const OP_UNCLIP: i32 = 7;
/// `id w h x y`
pub const OP_BLIT_SAVE: i32 = 8;
/// `id x y`
pub const OP_BLIT_LOAD: i32 = 9;
/// `id`
pub const OP_BLIT_FREE: i32 = 10;

// What `take_events` reports, as bits.
pub const EV_TIMER_ON: c_int = 1;
pub const EV_TIMER_OFF: c_int = 2;
pub const EV_COMPLETED: c_int = 4;
pub const EV_STATE_CHANGED: c_int = 8;
pub const EV_STATUS_CHANGED: c_int = 16;
pub const EV_PURGED: c_int = 32;
pub const EV_INERTIA_UNSOLVED: c_int = 64;
pub const EV_INERTIA_SOLVED: c_int = 128;
pub const EV_DRAWN: c_int = 256;

// The kinds of configuration box, as the mid-end numbers them.
pub const CFG_SETTINGS: c_int = 0;
pub const CFG_SEED: c_int = 1;
pub const CFG_DESC: c_int = 2;
pub const CFG_PREFS: c_int = 3;

// What a game ID with no separator is taken to be.
pub const DEF_PARAMS: c_int = 0;
pub const DEF_SEED: c_int = 1;
pub const DEF_DESC: c_int = 2;

/// Between the fields of a record in the text handed to the app.
const US: u8 = 0x1f;
/// Between records.
const RS: u8 = 0x1e;

/// A draw buffer that grew past this many words for one big redraw is
/// not kept around afterwards.
const BUFFER_KEPT: usize = 1 << 22;

/// A message from the mid-end or a puzzle saying why something was
/// refused.
pub type Refusal = &'static CStr;

/// One game's front end: the viewport, what has been drawn and what has
/// happened since the app last asked.
pub struct Frontend {
    /// The viewport in puzzle pixels. It may reach beyond the puzzle
    /// (a negative origin when the puzzle is centred, say).
    vx: c_int,
    vy: c_int,
    vw: c_int,
    vh: c_int,
    cull: bool,
    /// Between a clip that is entirely off screen and its unclip.
    clipped_out: bool,

    /// The default background colour handed to the puzzles.
    pub bg: [f32; 3],

    pub buf: Vec<i32>,

    events: c_int,
    pub timer_active: bool,
    last_time: f64,
    status: Option<Vec<u8>>,
    pub flash_allowed: bool,
    next_blitter_id: c_int,
}

/// The monotonic clock, in seconds.
pub fn now() -> f64 {
    let mut ts = sys::Timespec { tv_sec: 0, tv_nsec: 0 };
    unsafe { sys::clock_gettime(sys::CLOCK_MONOTONIC, &mut ts) };
    ts.tv_sec as f64 + ts.tv_nsec as f64 * 1e-9
}

/// Something for the mid-end to make its random numbers from: the time.
/// (The tests' own front end has the name there, and gives a count.)
///
/// # Safety
/// `randseed` and `randseedsize` must be writable.
pub unsafe extern "C" fn get_random_seed(randseed: *mut *mut c_void, randseedsize: *mut c_int) {
    unsafe {
        let size = core::mem::size_of::<sys::Timespec>();
        let ts = sys::c_alloc(size) as *mut sys::Timespec;
        ts.write(sys::Timespec { tv_sec: 0, tv_nsec: 0 });
        sys::clock_gettime(sys::CLOCK_REALTIME, ts);
        *randseed = ts as *mut c_void;
        *randseedsize = size as c_int;
    }
}

// ----------------------------------------------------------------------
// The draw buffer.

impl Default for Frontend {
    fn default() -> Frontend {
        Frontend::new()
    }
}

impl Frontend {
    /// A front end with nothing drawn and the whole plane in view.
    pub fn new() -> Frontend {
        Frontend {
            vx: 0,
            vy: 0,
            vw: 1 << 30,
            vh: 1 << 30,
            cull: false,
            clipped_out: false,
            bg: [0.85; 3],
            buf: Vec::new(),
            events: 0,
            timer_active: false,
            last_time: 0.0,
            status: None,
            flash_allowed: true,
            next_blitter_id: 0,
        }
    }

    fn put(&mut self, v: i32) {
        self.buf.push(v);
    }

    fn putf(&mut self, f: f32) {
        self.buf.push(f.to_bits() as i32);
    }

    /// Whether the box from (`x0`, `y0`) to (`x1`, `y1`) misses the
    /// viewport.
    fn culled(&self, x0: f32, y0: f32, x1: f32, y1: f32) -> bool {
        if self.clipped_out {
            return true;
        }
        if !self.cull {
            return false;
        }
        x1 < self.vx as f32
            || y1 < self.vy as f32
            || x0 > self.vx.wrapping_add(self.vw) as f32
            || y0 > self.vy.wrapping_add(self.vh) as f32
    }

    /// Empties the draw buffer.
    pub fn clear_buffer(&mut self) {
        self.buf.clear();
        // Don't keep a huge buffer around forever after a one-off big redraw.
        if self.buf.capacity() > BUFFER_KEPT {
            self.buf = Vec::new();
        }
    }

    /// Says which rectangle of the puzzle is on screen, and whether
    /// drawing outside it is to be dropped.
    pub fn set_viewport(&mut self, x: c_int, y: c_int, w: c_int, h: c_int, cull: bool) {
        self.vx = x;
        self.vy = y;
        self.vw = w;
        self.vh = h;
        self.cull = cull;
    }

    /// What has happened since this was last asked, as `EV_` bits.
    pub fn take_events(&mut self) -> c_int {
        core::mem::take(&mut self.events)
    }

    /// The status bar's text.
    pub fn status(&self) -> &[u8] {
        self.status.as_deref().unwrap_or(b"")
    }

    /// Starts measuring the time between timer ticks from now.
    pub fn reset_timer_baseline(&mut self) {
        self.last_time = now();
    }
}

impl Host for Frontend {
    fn default_colour(&mut self) -> [f32; 3] {
        self.bg
    }

    fn activate_timer(&mut self) {
        if self.timer_active {
            return;
        }
        self.timer_active = true;
        self.last_time = now();
        self.events |= EV_TIMER_ON;
        self.events &= !EV_TIMER_OFF;
    }

    fn deactivate_timer(&mut self) {
        if !self.timer_active {
            return;
        }
        self.timer_active = false;
        self.events |= EV_TIMER_OFF;
        self.events &= !EV_TIMER_ON;
    }

    fn completed(&mut self) {
        self.events |= EV_COMPLETED;
    }

    fn allow_flash(&mut self) -> bool {
        self.flash_allowed
    }

    fn draw_text(
        &mut self,
        x: c_int,
        y: c_int,
        fonttype: c_int,
        fontsize: c_int,
        align: c_int,
        colour: c_int,
        text: &CStr,
    ) {
        let text = text.to_bytes();
        let n = text.len();
        // A generous box: text is at most about its font size per glyph wide.
        let half = fontsize as f32 * (n + 1) as f32;
        let (xf, yf) = (x as f32, y as f32);
        if self.culled(xf - half, yf - fontsize as f32 * 2.0, xf + half, yf + fontsize as f32 * 2.0) {
            return;
        }
        self.buf.reserve(8 + n.div_ceil(4));
        self.put(OP_TEXT);
        self.put(x);
        self.put(y);
        self.put(fonttype);
        self.put(fontsize);
        self.put(align);
        self.put(colour);
        self.put(n as i32);
        for chunk in text.chunks(4) {
            let mut word = [0u8; 4];
            word[..chunk.len()].copy_from_slice(chunk);
            self.put(i32::from_ne_bytes(word));
        }
    }

    fn draw_rect(&mut self, x: c_int, y: c_int, w: c_int, h: c_int, colour: c_int) {
        if self.culled(x as f32, y as f32, x.wrapping_add(w) as f32, y.wrapping_add(h) as f32) {
            return;
        }
        self.buf.reserve(6);
        self.put(OP_RECT);
        self.put(x);
        self.put(y);
        self.put(w);
        self.put(h);
        self.put(colour);
    }

    fn draw_thick_line(&mut self, thickness: f32, x1: f32, y1: f32, x2: f32, y2: f32, colour: c_int) -> bool {
        let t = thickness + 1.0;
        if self.culled(x1.min(x2) - t, y1.min(y2) - t, x1.max(x2) + t, y1.max(y2) + t) {
            return true;
        }
        self.buf.reserve(7);
        self.put(OP_LINE);
        self.put(colour);
        self.putf(thickness);
        self.putf(x1);
        self.putf(y1);
        self.putf(x2);
        self.putf(y2);
        true
    }

    fn draw_line(&mut self, x1: c_int, y1: c_int, x2: c_int, y2: c_int, colour: c_int) {
        self.draw_thick_line(1.0, x1 as f32, y1 as f32, x2 as f32, y2 as f32, colour);
    }

    fn draw_thick_polygon(
        &mut self,
        thickness: f32,
        coords: &[c_int],
        fillcolour: c_int,
        outlinecolour: c_int,
    ) {
        if coords.len() < 2 {
            return;
        }
        let (mut minx, mut maxx, mut miny, mut maxy) = (coords[0], coords[0], coords[1], coords[1]);
        for p in coords.chunks_exact(2) {
            minx = minx.min(p[0]);
            maxx = maxx.max(p[0]);
            miny = miny.min(p[1]);
            maxy = maxy.max(p[1]);
        }
        let t = thickness + 1.0;
        if self.culled(minx as f32 - t, miny as f32 - t, maxx as f32 + t, maxy as f32 + t) {
            return;
        }
        self.buf.reserve(5 + coords.len());
        self.put(OP_POLY);
        self.put(fillcolour);
        self.put(outlinecolour);
        self.putf(thickness);
        self.put((coords.len() / 2) as c_int);
        self.buf.extend_from_slice(coords);
    }

    fn draw_polygon(&mut self, coords: &[c_int], fillcolour: c_int, outlinecolour: c_int) {
        self.draw_thick_polygon(1.0, coords, fillcolour, outlinecolour);
    }

    fn draw_thick_circle(
        &mut self,
        thickness: f32,
        cx: f32,
        cy: f32,
        radius: f32,
        fillcolour: c_int,
        outlinecolour: c_int,
    ) {
        let r = radius + thickness + 1.0;
        if self.culled(cx - r, cy - r, cx + r, cy + r) {
            return;
        }
        self.buf.reserve(7);
        self.put(OP_CIRCLE);
        self.put(fillcolour);
        self.put(outlinecolour);
        self.putf(thickness);
        self.putf(cx);
        self.putf(cy);
        self.putf(radius);
    }

    fn draw_circle(&mut self, cx: c_int, cy: c_int, radius: c_int, fillcolour: c_int, outlinecolour: c_int) {
        self.draw_thick_circle(1.0, cx as f32, cy as f32, radius as f32, fillcolour, outlinecolour);
    }

    fn clip(&mut self, x: c_int, y: c_int, w: c_int, h: c_int) {
        // Clip regions don't nest in the puzzles' drawing: a new clip
        // replaces the old one. If the rectangle is entirely off screen,
        // everything until the next unclip can be dropped.
        self.clipped_out = false;
        if self.cull
            && (x.wrapping_add(w) < self.vx
                || y.wrapping_add(h) < self.vy
                || x > self.vx.wrapping_add(self.vw)
                || y > self.vy.wrapping_add(self.vh))
        {
            self.clipped_out = true;
            return;
        }
        self.buf.reserve(5);
        self.put(OP_CLIP);
        self.put(x);
        self.put(y);
        self.put(w);
        self.put(h);
    }

    fn unclip(&mut self) {
        if self.clipped_out {
            self.clipped_out = false;
            return;
        }
        self.put(OP_UNCLIP);
    }

    fn start_draw(&mut self) {}

    fn end_draw(&mut self) {
        self.clipped_out = false;
        self.events |= EV_DRAWN;
    }

    fn status_bar(&mut self, text: &CStr) {
        let text = text.to_bytes();
        if self.status.as_deref() == Some(text) {
            return;
        }
        self.status = Some(text.to_vec());
        self.events |= EV_STATUS_CHANGED;
    }

    // A saved piece of the picture: the pixels are the app's business,
    // and this is only the number it knows them by.
    fn blitter_new(&mut self, _w: c_int, _h: c_int) -> c_int {
        self.next_blitter_id += 1;
        self.next_blitter_id
    }

    fn blitter_free(&mut self, blit: Blit) {
        self.put(OP_BLIT_FREE);
        self.put(blit.id);
    }

    fn blitter_save(&mut self, blit: Blit, x: c_int, y: c_int) {
        self.buf.reserve(6);
        self.put(OP_BLIT_SAVE);
        self.put(blit.id);
        self.put(blit.w);
        self.put(blit.h);
        self.put(x);
        self.put(y);
    }

    fn blitter_load(&mut self, blit: Blit, x: c_int, y: c_int) {
        self.buf.reserve(4);
        self.put(OP_BLIT_LOAD);
        self.put(blit.id);
        self.put(x);
        self.put(y);
    }

    fn text_fallback(&mut self, options: &[&CStr]) -> Option<Vec<u8>> {
        // Android's text rendering copes with any UTF-8 the puzzles ask for.
        options.first().map(|first| first.to_bytes().to_vec())
    }

    fn changed_state(&mut self, _can_undo: c_int, _can_redo: c_int) {
        self.events |= EV_STATE_CHANGED;
    }

    fn purging_states(&mut self) {
        self.events |= EV_PURGED;
    }

    fn inertia_follow(&mut self, is_solved: bool) {
        self.events &= !(EV_INERTIA_SOLVED | EV_INERTIA_UNSOLVED);
        self.events |= if is_solved { EV_INERTIA_SOLVED } else { EV_INERTIA_UNSOLVED };
    }
}

// ----------------------------------------------------------------------
// Finding a puzzle.

/// The puzzle the app knows by `name`.
pub fn game_by_name(name: &[u8]) -> Option<&'static game> {
    // SAFETY: the lists are of the puzzles and their names, which are
    // there for good.
    let at = gamenames.iter().position(|n| unsafe { CStr::from_ptr(n.0) }.to_bytes() == name)?;
    Some(unsafe { &*gamelist[at].0 })
}

/// The name the app knows a puzzle by.
pub fn internal_name(g: &game) -> &'static CStr {
    match gamelist.iter().position(|x| core::ptr::eq(x.0, g)) {
        // SAFETY: as in `game_by_name`.
        Some(at) => unsafe { CStr::from_ptr(gamenames[at].0) },
        None => c"",
    }
}

/// A copy of `bytes` with the NUL the puzzles want after it.
fn terminated(bytes: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(bytes.len() + 1);
    v.extend_from_slice(bytes);
    v.push(0);
    v
}

/// Checks the text of parameters for the puzzle called `name` without
/// starting a game, and gives them back in full, as the puzzle writes
/// them.
pub fn validate(name: &[u8], params: Option<&[u8]>) -> Result<Vec<u8>, Refusal> {
    let g = game_by_name(name).ok_or(c"Unknown puzzle")?;
    // SAFETY: the puzzle's functions are called as `puzzles.h` says;
    // the parameters and their text are freed as the puzzle made them.
    unsafe {
        let p = (g.default_params.unwrap())();
        if let Some(text) = params.filter(|p| !p.is_empty()) {
            (g.decode_params.unwrap())(p, terminated(text).as_ptr() as *const c_char);
        }
        let refusal = (g.validate_params.unwrap())(p, true);
        let ret = if refusal.is_null() {
            let enc = (g.encode_params.unwrap())(p, true);
            let ret = CStr::from_ptr(enc).to_bytes().to_vec();
            sys::free(enc as *mut c_void);
            Ok(ret)
        } else {
            Err(CStr::from_ptr(refusal))
        };
        (g.free_params.unwrap())(p);
        ret
    }
}

/// Which puzzle a saved game is of.
pub fn identify(save: &[u8]) -> Result<&'static game, Refusal> {
    let name = midend::identify(save)?;
    // SAFETY: as in `game_by_name`; a puzzle's name is a C string.
    let found = gamelist.iter().find(|g| unsafe { CStr::from_ptr((*g.0).name) }.to_bytes() == name);
    found.map(|g| unsafe { &*g.0 }).ok_or(c"Saved game is for a puzzle this app doesn't have")
}

/// The app's name for the puzzle a saved game is of.
pub fn identified(save: &[u8]) -> Result<&'static CStr, Refusal> {
    identify(save).map(internal_name)
}

// ----------------------------------------------------------------------
// Presets, configuration boxes and keys, as text for the app: fields
// separated by the ASCII unit separator and records by the record
// separator.

/// The mid-end of a game in the app.
type Mid = Play<Frontend>;

fn add_int(out: &mut Vec<u8>, v: c_int) {
    out.extend_from_slice(v.to_string().as_bytes());
}

/// The menu of presets: records of depth, title and encoded parameters
/// (none for a submenu, whose entries follow it one level deeper).
fn presets_text(me: &mut Mid) -> Vec<u8> {
    let mut out = Vec::new();
    for preset in me.presets() {
        add_int(&mut out, preset.depth);
        out.push(US);
        out.extend_from_slice(&preset.title);
        out.push(US);
        out.extend_from_slice(preset.params.as_deref().unwrap_or(b""));
        out.push(RS);
    }
    out
}

/// A configuration box. The first record is its title; then records of
/// type (`s`, `c` or `b`), name, keyword, value and choices. For a
/// choice the value is the number of the one selected, and the choices
/// are the puzzle's own list, which begins with its delimiter.
fn config_text(me: &mut Mid, which: c_int) -> Vec<u8> {
    let mut out = Vec::new();
    let Some(config) = me.config(which) else {
        out.push(RS);
        return out;
    };
    out.extend_from_slice(config.title());
    out.push(RS);
    for i in 0..config.len() {
        let item = config.entry(i).unwrap();
        let kind = match item.value {
            Value::Text(_) => Some(b's'),
            Value::Choice { .. } => Some(b'c'),
            Value::Flag(_) => Some(b'b'),
            Value::Other => None,
        };
        if let Some(kind) = kind {
            out.push(kind);
            out.push(US);
            out.extend_from_slice(item.name);
            out.push(US);
            out.extend_from_slice(item.keyword);
            out.push(US);
            match item.value {
                Value::Text(text) => {
                    out.extend_from_slice(text);
                    out.push(US);
                }
                Value::Choice { selected, names } => {
                    add_int(&mut out, selected);
                    out.push(US);
                    out.extend_from_slice(names);
                }
                Value::Flag(on) => {
                    out.push(if on { b'1' } else { b'0' });
                    out.push(US);
                }
                Value::Other => {}
            }
        }
        out.push(RS);
    }
    out
}

/// The whole number a string starts with, as C's `atoi` reads it.
fn leading_int(text: &[u8]) -> c_int {
    let mut rest = text;
    while let [b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r', tail @ ..] = rest {
        rest = tail;
    }
    let negative = match rest {
        [b'-', tail @ ..] => {
            rest = tail;
            true
        }
        [b'+', tail @ ..] => {
            rest = tail;
            false
        }
        _ => false,
    };
    let mut v: c_int = 0;
    for &c in rest.iter().take_while(|c| c.is_ascii_digit()) {
        v = v.wrapping_mul(10).wrapping_add((c - b'0') as c_int);
    }
    if negative {
        v.wrapping_neg()
    } else {
        v
    }
}

/// Puts `values` (one for each item of the box, in order; `None` leaves
/// an item as it is) into configuration box `which`. Returns:
///  - for `CFG_SETTINGS`, the encoded parameters, to give the generator;
///  - for `CFG_SEED` and `CFG_DESC`, the whole game ID, to give the
///    generator;
///  - for `CFG_PREFS`, nothing: the preferences take effect in this game.
fn set_config(me: &mut Mid, which: c_int, values: &[Option<Vec<u8>>]) -> Result<Option<Vec<u8>>, Refusal> {
    let mut config = me.config(which).ok_or(c"No such settings")?;
    for (i, v) in values.iter().enumerate() {
        let (Some(kind), Some(v)) = (config.kind(i), v) else {
            continue;
        };
        match kind {
            Kind::Text => config.set_text(i, v),
            Kind::Choice => config.set_choice(i, leading_int(v)),
            Kind::Flag => config.set_flag(i, v.first() == Some(&b'1')),
            Kind::Other => false,
        };
    }

    if which == CFG_SETTINGS {
        me.encoded_params(&config).map(Some)
    } else if which == CFG_SEED || which == CFG_DESC {
        // Make an ID that says everything (the parameters too), so that
        // the generator process uses the right parameters.
        let sep = if which == CFG_SEED { b'#' } else { b':' };
        let entered = match config.entry(0).map(|item| item.value) {
            Some(Value::Text(text)) => text,
            _ => b"",
        };
        let mut full = Vec::new();
        if !entered.contains(&sep) {
            full.extend_from_slice(&me.params(which == CFG_SEED));
            full.push(sep);
        }
        full.extend_from_slice(entered);
        me.check_id(&full, which == CFG_DESC)?;
        Ok(Some(full))
    } else {
        me.set_config(&config).map(|()| None)
    }
}

/// The keys the game wants on screen. The first record is the arrow
/// mode (0 none, 1 arrows only, 2 arrows and select, 3 arrows and both
/// selects, 4 with diagonals); then records of button code, label and
/// whether the key needs the arrows.
fn keys_text(me: &mut Mid) -> Vec<u8> {
    let (arrow_mode, keys) = me.keys();
    let mut out = Vec::new();
    add_int(&mut out, arrow_mode);
    out.push(RS);
    for k in keys {
        add_int(&mut out, k.button);
        out.push(US);
        out.extend_from_slice(&k.label);
        out.push(US);
        out.push(if k.needs_arrows { b'1' } else { b'0' });
        out.push(RS);
    }
    out
}

// ----------------------------------------------------------------------
// A game.

/// What a game is to be made from, apart from the puzzle's name.
pub enum Recipe<'a> {
    /// Parameters, or the puzzle's own if there are none.
    Params(Option<&'a [u8]>),
    /// A random seed, with or without parameters before it.
    Seed(&'a [u8]),
    /// A description, likewise.
    Desc(&'a [u8]),
}

/// One game in the app, or one being generated: a mid-end and the front
/// end it draws into, which are released when this is dropped.
pub struct Game(Mid);

impl Game {
    /// A mid-end for the puzzle called `name` with the player's
    /// preferences as saved, if they can be read.
    fn fresh(g: &'static game, prefs: Option<&[u8]>) -> Fresh<Frontend> {
        let mut fresh = Fresh::new(Frontend::new(), g);
        if let Some(prefs) = prefs.filter(|p| !p.is_empty()) {
            // Preferences that cannot be read are done without.
            let _ = fresh.load_prefs(prefs);
        }
        fresh
    }

    /// A new game of the puzzle called `name`: from a game ID
    /// (parameters, with or without a seed or a description) if there is
    /// one, and with the player's preferences as saved.
    pub fn new(name: &[u8], id: Option<&[u8]>, prefs: Option<&[u8]>) -> Result<Game, Refusal> {
        let mut fresh = Game::fresh(game_by_name(name).ok_or(c"Unknown puzzle")?, prefs);
        if let Some(id) = id.filter(|id| !id.is_empty()) {
            fresh.game_id(id)?;
        }
        Ok(Game(fresh.start()).in_the_apps_look())
    }

    /// Everything the app shows is drawn in its own look: the game on
    /// the screen, the pictures in the chooser and the minimap alike.
    fn in_the_apps_look(mut self) -> Game {
        self.0.key(-1, -1, crate::ffi::APP_LOOK);
        self
    }

    /// A saved game taken up again.
    pub fn load(save: &[u8], prefs: Option<&[u8]>) -> Result<Game, Refusal> {
        Ok(Game(Game::fresh(identify(save)?, prefs).load(save)?).in_the_apps_look())
    }

    /// A new game for the generator, which will never draw it.
    pub fn generate(name: &[u8], recipe: Recipe) -> Result<Game, Refusal> {
        let mut fresh = Game::fresh(game_by_name(name).ok_or(c"Puzzle name not recognised")?, None);
        match recipe {
            Recipe::Params(text) => fresh.set_params(text.filter(|t| !t.is_empty()))?,
            Recipe::Seed(text) => fresh.seed(text)?,
            Recipe::Desc(text) => fresh.desc(text)?,
        }
        Ok(Game(fresh.start()))
    }

    /// A number that stands for the game, for a caller that cannot hold
    /// the game itself (the JVM). The game lives until the number comes
    /// back as a `Handle` and is destroyed.
    pub fn into_handle(self) -> i64 {
        Box::into_raw(Box::new(self)) as isize as i64
    }

    /// The name the app knows the puzzle by.
    pub fn name(&self) -> &'static CStr {
        internal_name(self.0.game())
    }

    /// Sets the background the puzzle works its colours out from, as
    /// 0xRRGGBB.
    pub fn set_background(&mut self, rgb: i32) {
        let part = |shift: u32| ((rgb >> shift) & 0xff) as f32 / 255.0;
        self.0.host_mut().bg = [part(16), part(8), part(0)];
    }

    pub fn set_flash_allowed(&mut self, allowed: bool) {
        self.0.host_mut().flash_allowed = allowed;
    }

    /// The puzzle's colours, three numbers from 0 to 1 for each.
    pub fn colours(&mut self) -> Vec<f32> {
        self.0.colours()
    }

    /// Fits the puzzle into `maxw` by `maxh`: its width, height and tile
    /// size then.
    pub fn size(&mut self, maxw: c_int, maxh: c_int) -> [c_int; 3] {
        let (w, h) = self.0.size(maxw, maxh);
        [w, h, self.0.tilesize()]
    }

    /// See `Frontend::set_viewport`.
    pub fn set_viewport(&mut self, x: c_int, y: c_int, w: c_int, h: c_int, cull: bool) {
        self.0.host_mut().set_viewport(x, y, w, h, cull);
    }

    /// A key, a click or a touch. What the mid-end made of it.
    pub fn key(&mut self, x: c_int, y: c_int, button: c_int) -> c_int {
        self.0.key(x, y, button)
    }

    /// Draws what has changed, or everything.
    pub fn redraw(&mut self, everything: bool) {
        if everything {
            self.0.force_redraw();
        } else {
            self.0.redraw();
        }
    }

    /// Moves the game's animations and clock on by the time since the
    /// last tick.
    pub fn timer_tick(&mut self) {
        if !self.0.host().timer_active {
            return;
        }
        let t = now();
        let elapsed = (t - self.0.host().last_time) as f32;
        self.0.host_mut().last_time = t;
        self.0.timer(elapsed);
    }

    pub fn reset_timer_baseline(&mut self) {
        self.0.host_mut().reset_timer_baseline();
    }

    /// Hands what has been drawn since the last time to `take`, and
    /// forgets it. `None`, without calling `take`, if nothing has been.
    pub fn take_draw<R>(&mut self, take: impl FnOnce(&[i32]) -> R) -> Option<R> {
        let fe = self.0.host_mut();
        if fe.buf.is_empty() {
            return None;
        }
        let ret = take(&fe.buf);
        fe.clear_buffer();
        Some(ret)
    }

    pub fn take_events(&mut self) -> c_int {
        self.0.host_mut().take_events()
    }

    /// The status bar's text.
    pub fn status(&self) -> &[u8] {
        self.0.host().status()
    }

    /// What the game in play can do, as bits: 1 undo, 2 redo, 4 custom
    /// parameters, 8 solve, 16 a status bar, 32 a text form, 64 the
    /// timer is running.
    pub fn flags(&mut self) -> c_int {
        let g = self.0.game();
        (self.0.can_undo() as c_int)
            | (self.0.can_redo() as c_int) << 1
            | (g.can_configure as c_int) << 2
            | (g.can_solve as c_int) << 3
            | (self.0.wants_statusbar() as c_int) << 4
            | (g.can_format_as_text_ever as c_int) << 5
            | (self.0.host().timer_active as c_int) << 6
    }

    /// Whether the game is won (above zero), lost (below) or in play.
    pub fn completed(&mut self) -> c_int {
        self.0.status()
    }

    /// Solves the game, or says why not.
    pub fn solve(&mut self) -> Result<(), Refusal> {
        self.0.solve()
    }

    pub fn restart(&mut self) {
        self.0.restart()
    }

    /// The game as a save file.
    pub fn serialise(&mut self) -> Vec<u8> {
        self.0.serialise()
    }

    /// The player's preferences as text to save.
    pub fn save_prefs(&mut self) -> Vec<u8> {
        self.0.prefs()
    }

    /// See `presets_text`.
    pub fn presets(&mut self) -> Vec<u8> {
        presets_text(&mut self.0)
    }

    /// The parameters in play as text, in full or only what shapes the
    /// puzzle.
    pub fn params(&mut self, full: bool) -> Vec<u8> {
        self.0.params(full)
    }

    pub fn game_id(&mut self) -> Option<Vec<u8>> {
        self.0.game_id()
    }

    pub fn seed(&mut self) -> Option<Vec<u8>> {
        self.0.random_seed()
    }

    /// See `config_text`.
    pub fn config(&mut self, which: c_int) -> Vec<u8> {
        config_text(&mut self.0, which)
    }

    /// See `set_config`.
    pub fn set_config(
        &mut self,
        which: c_int,
        values: &[Option<Vec<u8>>],
    ) -> Result<Option<Vec<u8>>, Refusal> {
        set_config(&mut self.0, which, values)
    }

    /// See `keys_text`.
    pub fn keys(&mut self) -> Vec<u8> {
        keys_text(&mut self.0)
    }

    /// What one of the two select keys would do now, in a word or two.
    pub fn key_label(&mut self, button: c_int) -> Option<&'static CStr> {
        if button != crate::ffi::CURSOR_SELECT && button != crate::ffi::CURSOR_SELECT2 {
            return None;
        }
        Some(self.0.key_label(button))
    }

    /// Where the keyboard cursor is: x, y, width and height. `None` if
    /// the puzzle has none showing.
    pub fn cursor(&mut self) -> Option<[c_int; 4]> {
        self.0.cursor()
    }

    pub fn set_cursor_visible(&mut self, visible: bool) {
        self.0.set_cursor_visible(visible)
    }

    /// The board as a screen reader is told of it (see `describe::encode`
    /// for the form), leaving out what is wholly outside the rectangle
    /// given. `None` if the puzzle does not describe its board.
    pub fn describe(&mut self, x: c_int, y: c_int, w: c_int, h: c_int) -> Option<Vec<u8>> {
        let board = self.0.describe()?;
        Some(crate::describe::encode(&board, (w > 0 && h > 0).then_some([x, y, w, h])))
    }

    /// The game written out as text, if this puzzle can do that now.
    pub fn text(&mut self) -> Option<Vec<u8>> {
        self.0.text()
    }
}

/// A number from `Game::into_handle`, come back from the JVM.
///
/// Nothing in Rust makes one: it is the type of an argument of a native
/// method, and it is the JVM that fills it in. That the number is one
/// `into_handle` gave, of a game not yet destroyed, and that no two
/// calls about one game run at once, is what the app's side promises
/// (`NativeBridge`, and the one place the natives are registered).
/// Granted that, everything here is safe: a handle is used up by what
/// is done with it, and the game is lent out only for as long as that
/// takes.
#[repr(transparent)]
pub struct Handle(i64);

impl Handle {
    fn game(&self) -> *mut Game {
        self.0 as isize as *mut Game
    }

    /// Does `what` with the game.
    pub fn with<R>(self, what: impl FnOnce(&mut Game) -> R) -> R {
        // SAFETY: see `Handle`: the number is the address of a game in a
        // box, which nothing else is using.
        what(unsafe { &mut *self.game() })
    }

    /// Releases the game. Its number means nothing afterwards.
    pub fn destroy(self) {
        // SAFETY: as in `with`.
        drop(unsafe { Box::from_raw(self.game()) });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ffi;
    use std::collections::HashSet;

    /// Walks a draw buffer, checking that it parses and that every
    /// colour is one the puzzle has. Returns the number of commands.
    fn check_buffer(buf: &[i32], ncolours: i32, who: &str) -> usize {
        let colour = |c: i32, what: &str| assert!((0..ncolours).contains(&c), "{who}: {what} colour {c}");
        let (mut i, mut ops) = (0, 0);
        while i < buf.len() {
            ops += 1;
            i += match buf[i] {
                OP_RECT => {
                    colour(buf[i + 5], "rect");
                    6
                }
                OP_LINE => {
                    colour(buf[i + 1], "line");
                    7
                }
                OP_POLY => {
                    let n = buf[i + 4];
                    assert!(n > 0 && n < 100000, "{who}: polygon of {n} points");
                    colour(buf[i + 2], "polygon outline");
                    5 + 2 * n as usize
                }
                OP_CIRCLE => {
                    colour(buf[i + 2], "circle outline");
                    7
                }
                OP_TEXT => {
                    let n = buf[i + 7];
                    assert!((0..4096).contains(&n), "{who}: text of {n} bytes");
                    colour(buf[i + 6], "text");
                    8 + (n as usize).div_ceil(4)
                }
                OP_CLIP => 5,
                OP_UNCLIP => 1,
                OP_BLIT_SAVE => 6,
                OP_BLIT_LOAD => 4,
                OP_BLIT_FREE => 2,
                op => panic!("{who}: bad opcode {op} at {i}"),
            };
        }
        assert_eq!(i, buf.len(), "{who}: the last command runs past the end");
        ops
    }

    struct Rng(u64);
    impl Rng {
        fn upto(&mut self, n: i32) -> i32 {
            self.0 = self.0.wrapping_mul(1103515245).wrapping_add(12345);
            ((self.0 >> 16) % n as u64) as i32
        }
    }

    fn names() -> Vec<&'static [u8]> {
        gamenames.iter().map(|n| unsafe { CStr::from_ptr(n.0) }.to_bytes()).collect()
    }

    fn text(p: Refusal) -> String {
        p.to_string_lossy().into_owned()
    }

    /// A game of the puzzle called `name`, sized to 1000 by 1400: the
    /// game, how many colours it has, and its width and height.
    fn started(name: &[u8], id: Option<&[u8]>) -> (Game, i32, i32, i32) {
        let who = String::from_utf8_lossy(name).into_owned();
        let mut game = match Game::new(name, id, None) {
            Ok(game) => game,
            Err(e) => panic!("{who}: {}", text(e)),
        };
        let ncolours = game.colours().len() as i32 / 3;
        assert!(ncolours > 0, "{who}: no colours");
        let [w, h, _] = game.size(1000, 1400);
        assert!(w > 0 && h > 0 && w <= 1000 && h <= 1400, "{who}: size {w}x{h}");
        (game, ncolours, w, h)
    }

    /// What `hosttest.c` did with the C front end: every puzzle is
    /// generated, drawn whole and through a small viewport, played at
    /// random, saved and loaded, solved, and asked for its presets, keys
    /// and preferences.
    #[test]
    fn every_puzzle_plays_through_the_front_end() {
        for name in names() {
            let who = String::from_utf8_lossy(name).into_owned();
            let (mut game, ncolours, w, h) = started(name, None);
            let g = game.0.game();
            game.set_viewport(0, 0, w, h, false);
            game.redraw(true);
            assert!(game.take_events() & EV_DRAWN != 0, "{who}: a forced redraw drew nothing");
            let (full_ops, full_len) =
                game.take_draw(|buf| (check_buffer(buf, ncolours, &who), buf.len())).unwrap();
            assert!(full_ops > 0, "{who}: nothing drawn");

            // Through a viewport on the top left sixteenth, no more
            // is drawn than for the whole board.
            game.set_viewport(0, 0, w / 4, h / 4, true);
            game.redraw(true);
            game.take_events();
            let len = game.take_draw(|buf| {
                check_buffer(buf, ncolours, &who);
                buf.len()
            });
            assert!(len.unwrap_or(0) <= full_len, "{who}: more drawn through a small viewport");
            game.set_viewport(0, 0, w, h, false);

            let mut rng = Rng(12345);
            let buttons = [ffi::LEFT_BUTTON, ffi::RIGHT_BUTTON, ffi::MIDDLE_BUTTON];
            let keys = [
                ffi::CURSOR_UP,
                ffi::CURSOR_DOWN,
                ffi::CURSOR_LEFT,
                ffi::CURSOR_RIGHT,
                ffi::CURSOR_SELECT,
                ffi::CURSOR_SELECT2,
                b'1' as c_int,
                b'2' as c_int,
                b'3' as c_int,
                b' ' as c_int,
                8,
            ];
            for _ in 0..300 {
                let r = rng.upto(10);
                if r < 6 {
                    let (x, y) = (rng.upto(w), rng.upto(h));
                    let b = buttons[rng.upto(3) as usize];
                    game.key(x, y, b);
                    if rng.upto(2) != 0 {
                        let (dx, dy) = (rng.upto(w), rng.upto(h));
                        game.key(dx, dy, b + (ffi::LEFT_DRAG - ffi::LEFT_BUTTON));
                    }
                    game.key(x, y, b + (ffi::LEFT_RELEASE - ffi::LEFT_BUTTON));
                } else if r < 8 {
                    game.key(0, 0, keys[rng.upto(11) as usize]);
                } else {
                    // The mid-end's own undo and redo keys.
                    let undo = ffi::CURSOR_SELECT2 + 5;
                    game.key(0, 0, if r < 9 { undo } else { undo + 1 });
                }
                for _ in 0..3 {
                    if game.0.host().timer_active {
                        game.0.timer(0.05);
                    }
                }
                game.take_draw(|buf| check_buffer(buf, ncolours, &who));
                game.take_events();
            }

            let save = game.serialise();
            assert!(!save.is_empty(), "{who}: empty save");
            let mut again = match Game::load(&save, None) {
                Ok(again) => again,
                Err(e) => panic!("{who}: reload: {}", text(e)),
            };
            assert!(save == again.serialise(), "{who}: a save read back is written differently");
            assert!(core::ptr::eq(identify(&save).unwrap(), g), "{who}: its save is not known for its own");
            drop(again);

            if g.can_solve {
                let _ = game.solve();
                for _ in 0..100 {
                    if game.0.host().timer_active {
                        game.0.timer(0.1);
                    }
                }
                game.take_draw(|buf| check_buffer(buf, ncolours, &who));
            }

            let presets = game.presets();
            let with_params = presets
                .split(|&c| c == RS)
                .filter(|r| r.split(|&c| c == US).nth(2).is_some_and(|p| !p.is_empty()));
            assert!(with_params.count() > 0 || !g.can_configure, "{who}: no presets");

            let keys = game.keys();
            assert!(keys.first().is_some_and(|c| (b'0'..=b'4').contains(c)), "{who}: keys {keys:?}");

            let prefs = game.save_prefs();
            assert!(game.0.set_prefs(&prefs).is_ok(), "{who}: its preferences are not read back");
            assert!(game.flags() & !127 == 0);
        }
    }

    /// Words drawn for a whole board, and through a phone-sized window
    /// on the middle of it.
    /// A board as `describe` writes it: the grid's rows and columns,
    /// and each thing as (id, rectangle, row, column, heading, words,
    /// moves), a move being its name and events.
    type Described = (i32, i32, Vec<Thing>);
    struct Thing {
        id: i32,
        rect: [i32; 4],
        row: i32,
        col: i32,
        heading: bool,
        words: String,
        moves: Vec<(String, Vec<[i32; 3]>)>,
    }

    fn described(game: &mut Game) -> Option<Described> {
        let text = String::from_utf8(game.describe(0, 0, 0, 0)?).unwrap();
        let mut records = text.split('\u{1e}');
        let head: Vec<i32> = records.next().unwrap().split('\u{1f}').map(|f| f.parse().unwrap()).collect();
        let things = records
            .map(|record| {
                let f: Vec<&str> = record.split('\u{1f}').collect();
                let n = |i: usize| f[i].parse::<i32>().unwrap();
                let moves = f[9..]
                    .iter()
                    .map(|m| {
                        let (name, events) = m.split_once('\u{1d}').unwrap();
                        let events = events
                            .split(';')
                            .map(|e| {
                                let v: Vec<i32> = e.split(',').map(|v| v.parse().unwrap()).collect();
                                [v[0], v[1], v[2]]
                            })
                            .collect();
                        (name.to_string(), events)
                    })
                    .collect();
                Thing {
                    id: n(0),
                    rect: [n(1), n(2), n(3), n(4)],
                    row: n(5),
                    col: n(6),
                    heading: n(7) != 0,
                    words: f[8].to_string(),
                    moves,
                }
            })
            .collect();
        Some((head[0], head[1], things))
    }

    /// Every puzzle that describes its board for a screen reader does so
    /// soundly, in whatever state play leaves it: each thing has its own
    /// id, lies on the board and has words; a square is where its row
    /// and column say; and a move does what its name says ("Enter 4"
    /// leaves the square reading 4, "Clear" leaves it empty, "Note 4"
    /// adds or removes that note, "Mark as black" leaves it saying
    /// black, "Unmark" leaves it saying something else).
    #[test]
    fn boards_are_described_soundly_and_their_moves_do_what_they_say() {
        let mut any = 0;
        for name in names() {
            let who = String::from_utf8_lossy(name).into_owned();
            let (mut game, _, w, h) = started(name, None);
            game.redraw(true);
            if described(&mut game).is_none() {
                continue;
            }
            any += 1;
            let mut rng = Rng(777);
            for round in 0..400 {
                let (rows, cols, things) = described(&mut game).unwrap();
                assert!(!things.is_empty(), "{who}: nothing described");
                let mut ids: Vec<i32> = things.iter().map(|t| t.id).collect();
                ids.sort_unstable();
                ids.dedup();
                assert_eq!(ids.len(), things.len(), "{who}: an id is used twice");
                for t in &things {
                    let [x, y, tw, th] = t.rect;
                    assert!(t.id >= 0 && !t.words.is_empty(), "{who}: thing {} says nothing", t.id);
                    assert!(
                        tw > 0 && th > 0 && x >= 0 && y >= 0 && x + tw <= w && y + th <= h,
                        "{who}: thing {} at {:?} is off the {w} by {h} board",
                        t.id,
                        t.rect
                    );
                    assert!(!(t.heading && t.row >= 0), "{who}: heading {} is in a square", t.id);
                    if t.row >= 0 {
                        assert!(
                            t.row < rows && t.col >= 0 && t.col < cols,
                            "{who}: thing {} off the grid",
                            t.id
                        );
                    }
                }
                // Now and then something else is done first, so that
                // moves are made from every state of the selection.
                if rng.upto(3) == 0 {
                    let t = &things[rng.upto(things.len() as i32) as usize];
                    let button = [ffi::LEFT_BUTTON, ffi::RIGHT_BUTTON][rng.upto(2) as usize];
                    let (x, y) = (t.rect[0] + t.rect[2] / 2, t.rect[1] + t.rect[3] / 2);
                    game.key(x, y, button);
                    game.key(x, y, button + ffi::LEFT_RELEASE - ffi::LEFT_BUTTON);
                    game.redraw(false);
                    continue;
                }
                let movable: Vec<&Thing> = things.iter().filter(|t| !t.moves.is_empty()).collect();
                if movable.is_empty() {
                    break;
                }
                let t = movable[rng.upto(movable.len() as i32) as usize];
                let (label, events) = &t.moves[rng.upto(t.moves.len() as i32) as usize];
                for &[x, y, button] in events {
                    game.key(x, y, button);
                }
                game.redraw(false);
                let (_, _, after) = described(&mut game).unwrap();
                let now = after
                    .iter()
                    .find(|a| a.id == t.id)
                    .unwrap_or_else(|| panic!("{who}: thing {} went", t.id));
                let first = |words: &str| words.split(", ").next().unwrap().to_string();
                // Moves that must leave their thing saying something else.
                const CHANGES: &[&str] = &[
                    "Add a bridge ",
                    "Remove the bridges ",
                    "Lock",
                    "Unlock",
                    "Take up the track",
                    "Lay track ",
                    "Draw a line ",
                    "Erase the line ",
                    "Draw the ",
                    "Rule out the ",
                    "Open the ",
                    "Link to ",
                    "Cut the link ",
                    "Move ",
                    "Roll ",
                    "Go ",
                    "Try this guess",
                ];
                let notes = |words: &str| -> Vec<String> {
                    let Some(at) = words.find("notes ") else { return Vec::new() };
                    let mut out = Vec::new();
                    for (i, part) in words[at + 6..].split(", ").enumerate() {
                        // The notes end at the first part that is not one.
                        if i > 0 && part.contains(' ') {
                            break;
                        }
                        out.push(part.split(' ').next().unwrap().to_string());
                    }
                    out
                };
                let why =
                    format!("{who}, round {round}: \"{label}\" on \"{}\" left \"{}\"", t.words, now.words);
                if let Some(value) = label.strip_prefix("Enter ") {
                    assert_eq!(first(&now.words), value, "{why}");
                } else if label == "Clear" {
                    assert_eq!(first(&now.words), "empty", "{why}");
                    assert!(notes(&now.words).is_empty(), "{why}");
                } else if let Some(value) = label.strip_prefix("Mark as ") {
                    assert!(now.words.split(", ").any(|part| part == value), "{why}");
                } else if let Some(side) = label.strip_prefix("Draw a wall ") {
                    // The walls are a part of their own, "walls above, left".
                    let walls = |words: &str| -> Vec<String> {
                        let Some(at) = words.find("walls ") else { return Vec::new() };
                        let rest = &words[at + 6..];
                        rest.split(", ").take_while(|p| !p.contains(' ')).map(String::from).collect()
                    };
                    assert!(walls(&now.words).iter().any(|w| w == side), "{why}");
                } else if let Some(side) = label.strip_prefix("Remove the wall ") {
                    let rest = now.words.find("walls ").map_or("", |at| &now.words[at + 6..]);
                    assert!(!rest.split(", ").take_while(|p| !p.contains(' ')).any(|w| w == side), "{why}");
                } else if label.starts_with("Turn ") && label.ends_with("clockwise") {
                    let same_turned = t.words.starts_with("cross") || t.words.starts_with("blank");
                    assert!(same_turned || now.words != t.words, "{why}");
                } else if label.starts_with("Colour ") {
                    assert!(first(&now.words).eq_ignore_ascii_case(label), "{why}");
                } else if label.starts_with("Jump ") {
                    assert_eq!(now.words, "hole", "{why}");
                } else if label == "Unmark" || CHANGES.iter().any(|c| label.starts_with(c)) {
                    assert!(now.words != t.words, "{why}");
                } else if let Some(value) = label.strip_prefix("Note ") {
                    let had = notes(&t.words).iter().any(|n| n == value);
                    let has = notes(&now.words).iter().any(|n| n == value);
                    assert!(had != has, "{why}");
                }
            }
        }
        // Each is found by its puzzle's name: a name that is not quite
        // right would leave a puzzle out without a word.
        assert_eq!(any, crate::describe::count(), "a describer is not its puzzle's");
    }

    #[test]
    fn a_viewport_saves_most_of_the_drawing_of_a_large_board() {
        let mut game = Game::new(b"net", Some(b"40x40w#viewport"), None).unwrap();
        let [w, h, _] = game.size(6000, 6000);
        game.set_viewport(0, 0, w, h, false);
        game.redraw(true);
        let full = game.take_draw(|buf| buf.len()).unwrap();
        game.set_viewport(w / 3, h / 3, 1080, 1920, true);
        game.redraw(true);
        let seen = game.take_draw(|buf| buf.len()).unwrap();
        assert!(seen > 0 && seen * 4 < full, "{seen} of {full} words");
    }

    #[test]
    fn text_is_packed_into_words_and_dropped_off_screen() {
        let mut fe = Frontend::new();
        fe.draw_text(10, 20, 1, 12, 0x101, 3, c"Hello");
        let mut want = vec![OP_TEXT, 10, 20, 1, 12, 0x101, 3, 5];
        want.push(i32::from_ne_bytes(*b"Hell"));
        want.push(i32::from_ne_bytes([b'o', 0, 0, 0]));
        assert_eq!(fe.buf, want);
        fe.draw_text(0, 0, 1, 12, 0, 3, c"");
        assert_eq!(fe.buf.len(), want.len() + 8);
        fe.clear_buffer();

        fe.set_viewport(1000, 1000, 100, 100, true);
        fe.draw_text(10, 20, 1, 12, 0x101, 3, c"Hello");
        fe.draw_rect(0, 0, 999, 999, 1);
        fe.draw_thick_circle(2.0, 500.0, 500.0, 100.0, 1, 2);
        // A clip that is off screen takes what is drawn in it away
        // too, wherever that is, and its unclip.
        fe.clip(0, 0, 10, 10);
        fe.draw_rect(1050, 1050, 5, 5, 1);
        fe.unclip();
        assert!(fe.buf.is_empty(), "{:?}", fe.buf);
        fe.draw_rect(1050, 1050, 5, 5, 1);
        assert!(fe.draw_thick_line(1.5, 0.0, 0.0, 2000.0, 2000.0, 2));
        assert_eq!(fe.buf[..6], [OP_RECT, 1050, 1050, 5, 5, 1]);
        assert_eq!(fe.buf[6..9], [OP_LINE, 2, 1.5f32.to_bits() as i32]);
        assert_eq!(fe.buf.len(), 13);
        // A polygon with no corners is nothing.
        fe.clear_buffer();
        fe.draw_polygon(&[], 1, 1);
        assert!(fe.buf.is_empty());
    }

    #[test]
    fn events_are_reported_once() {
        let (mut game, _, _, _) = started(b"mines", Some(b"9x9n10#events"));
        game.redraw(true);
        let ev = game.take_events();
        assert!(ev & EV_DRAWN != 0 && ev & EV_STATUS_CHANGED != 0, "{ev}");
        assert_eq!(game.take_events(), 0);
        assert!(!game.status().is_empty());
        // The first click starts the clock.
        game.key(100, 100, ffi::LEFT_BUTTON);
        game.key(100, 100, ffi::LEFT_RELEASE);
        let ev = game.take_events();
        assert!(ev & EV_TIMER_ON != 0 && ev & EV_STATE_CHANGED != 0, "{ev}");
        assert!(game.flags() & 64 != 0 && game.flags() & 1 != 0);
        game.timer_tick();
    }

    #[test]
    fn the_background_and_the_flash_are_the_apps_to_choose() {
        let (mut game, _, _, _) = started(b"fifteen", Some(b"4x4#bg"));
        game.0.host_mut().bg = [0.25, 0.5, 0.75];
        assert_eq!(game.colours()[..3], [0.25, 0.5, 0.75]);
        game.set_background(0xff0080);
        assert_eq!(game.colours()[..3], [1.0, 0.0, 128.0 / 255.0]);
        // A puzzle with no front end to ask is given a light grey.
        let mut out = [0f32; 3];
        unsafe { crate::drawing::frontend_default_colour(core::ptr::null_mut(), out.as_mut_ptr()) };
        assert_eq!(out, [0.8; 3]);
        assert!(game.0.host_mut().allow_flash());
        game.set_flash_allowed(false);
        assert!(!game.0.host_mut().allow_flash());
    }

    #[test]
    fn presets_boxes_and_keys_are_written_as_records() {
        let (mut game, _, _, _) = started(b"solo", Some(b"3x3#records"));
        let presets = String::from_utf8(game.presets()).unwrap();
        let first = presets.split('\x1e').next().unwrap();
        let fields: Vec<&str> = first.split('\x1f').collect();
        assert_eq!(fields.len(), 3, "{first:?}");
        assert_eq!(fields[0], "0");
        assert!(presets.ends_with('\x1e'));
        let depths: HashSet<&str> = presets
            .split('\x1e')
            .filter(|r| !r.is_empty())
            .map(|r| r.split('\x1f').next().unwrap())
            .collect();
        assert!(depths.iter().all(|d| d.parse::<u32>().is_ok()), "{depths:?}");

        let settings = String::from_utf8(game.config(CFG_SETTINGS)).unwrap();
        let records: Vec<&str> = settings.split('\x1e').collect();
        assert!(records[0].contains("Solo"), "{:?}", records[0]);
        assert_eq!(records.last(), Some(&""));
        let mut values = Vec::new();
        for r in &records[1..records.len() - 1] {
            let f: Vec<&str> = r.split('\x1f').collect();
            assert_eq!(f.len(), 5, "{r:?}");
            assert!(["s", "c", "b"].contains(&f[0]));
            assert_eq!(f[2], "", "only preferences have keywords");
            if f[0] == "c" {
                assert!(f[3].parse::<usize>().unwrap() < f[4].matches(&f[4][..1]).count());
            }
            values.push(Some(f[3].as_bytes().to_vec()));
        }
        // Handed back untouched, the box gives the game's own parameters.
        assert_eq!(game.set_config(CFG_SETTINGS, &values).unwrap().unwrap(), game.params(true));
        values[0] = Some(b"1".to_vec());
        let refused = game.set_config(CFG_SETTINGS, &values).unwrap_err();
        assert!(!text(refused).is_empty());

        // A seed alone is completed with the parameters; a whole ID is kept.
        let id = game.set_config(CFG_SEED, &[Some(b"abc".to_vec())]).unwrap().unwrap();
        assert!(id.ends_with(b"#abc") && id.len() > 4, "{}", String::from_utf8_lossy(&id));
        let id = game.set_config(CFG_SEED, &[Some(b"2x2#abc".to_vec())]).unwrap().unwrap();
        assert_eq!(id, b"2x2#abc");
        assert!(game.set_config(CFG_DESC, &[Some(b"nonsense".to_vec())]).is_err());
        assert!(game.set_config(17, &[]).is_err());
        assert_eq!(game.config(17), [RS]);

        let prefs = String::from_utf8(game.config(CFG_PREFS)).unwrap();
        let pref = prefs.split('\x1e').nth(1).unwrap();
        assert!(!pref.split('\x1f').nth(2).unwrap().is_empty(), "{pref:?}");
        assert_eq!(game.set_config(CFG_PREFS, &[None]), Ok(None));

        let keys = String::from_utf8(game.keys()).unwrap();
        let mut records = keys.split('\x1e');
        assert!(records.next().unwrap().parse::<u32>().unwrap() <= 4);
        let key: Vec<&str> = records.next().unwrap().split('\x1f').collect();
        assert_eq!(key.len(), 3, "{key:?}");
        assert!(key[0].parse::<i32>().is_ok() && ["0", "1"].contains(&key[2]));

        assert_eq!(validate(b"net", Some(b"7x7w")).unwrap(), b"7x7w");
        assert!(validate(b"net", Some(b"")).is_ok());
        assert!(validate(b"net", Some(b"1x1")).is_err());
        assert_eq!(text(validate(b"nosuch", None).unwrap_err()), "Unknown puzzle");
        assert_eq!(leading_int(b" -12x"), -12);
        assert_eq!(leading_int(b"+7"), 7);
        assert_eq!(leading_int(b"x"), 0);
    }

    #[test]
    fn what_cannot_be_started_is_refused() {
        assert!(identify(b"not a save").is_err());
        assert!(identified(b"not a save").is_err());
        assert!(Game::load(b"not a save", None).is_err());
        assert_eq!(Game::new(b"nosuch", None, None).err(), Some(c"Unknown puzzle"));
        assert!(Game::new(b"net", Some(b"0x0"), None).is_err());
        assert_eq!(
            Game::generate(b"nosuch", Recipe::Params(None)).err(),
            Some(c"Puzzle name not recognised")
        );
        assert!(Game::generate(b"net", Recipe::Params(Some(b"0x0"))).is_err());
    }

    /// A game by way of the number the JVM holds for it, and the
    /// generator's three ways of making one.
    #[test]
    fn a_game_goes_through_its_handle() {
        let mut game = Game::new(b"net", Some(b"5x5#game"), None).unwrap();
        assert_eq!(game.name(), c"net");
        assert_eq!(game.params(false), b"5x5");
        assert_eq!(validate(b"net", Some(b"5x5")).unwrap(), game.params(true));
        assert_eq!(game.completed(), 0);
        assert_eq!(game.key_label(0), None);
        assert!(game.key_label(ffi::CURSOR_SELECT).is_some());

        // A save comes back as the same game.
        let save = game.serialise();
        assert_eq!(identified(&save), Ok(c"net"));
        let id = game.game_id();
        assert_eq!(Game::load(&save, None).unwrap().game_id(), id);

        let number = game.into_handle();
        assert_eq!(Handle(number).with(|game| game.game_id()), id);
        Handle(number).with(|game| {
            assert!(game.solve().is_ok());
            game.redraw(false);
            assert!(game.completed() > 0);
        });
        Handle(number).destroy();

        let mut made = Game::generate(b"net", Recipe::Params(Some(b"3x3"))).unwrap();
        assert_eq!(made.params(false), b"3x3");
        let mut seeded = Game::generate(b"net", Recipe::Seed(b"3x3#abc")).unwrap();
        assert_eq!(seeded.seed().as_deref(), Some(&b"3x3#abc"[..]));
        let desc = seeded.game_id().unwrap();
        let mut described = Game::generate(b"net", Recipe::Desc(&desc)).unwrap();
        assert_eq!(described.game_id(), Some(desc));
    }

    /// A configuration box goes back only to the puzzle it came from,
    /// and as the kind of box it is.
    #[test]
    fn a_box_is_only_its_own_puzzles() {
        let (mut net, _, _, _) = started(b"net", Some(b"5x5#box"));
        let (mut solo, _, _, _) = started(b"solo", Some(b"3x3#box"));
        let (net, solo) = (&mut net.0, &mut solo.0);
        let mut settings = net.config(CFG_SETTINGS).unwrap();
        assert!(net.config(17).is_none());
        assert!(!settings.is_empty() && settings.entry(settings.len()).is_none());
        assert!(net.encoded_params(&settings).is_ok());
        assert!(solo.encoded_params(&settings).is_err());
        assert!(solo.set_config(&settings).is_err());
        let prefs = net.config(CFG_PREFS).unwrap();
        assert!(net.encoded_params(&prefs).is_err());
        assert!(net.set_config(&prefs).is_ok());
        // An item takes only its own kind of value.
        let text = (0..settings.len()).find(|&i| settings.kind(i) == Some(Kind::Text)).unwrap();
        assert!(!settings.set_flag(text, true) && !settings.set_choice(text, 1));
        assert!(settings.set_text(text, b"7"));
        assert!(matches!(settings.entry(text).unwrap().value, Value::Text(b"7")));
    }
}
