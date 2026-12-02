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

use crate::drawing::DrawingApi;
use crate::ffi::{self, blitter, drawing, frontend, game, game_params};
use crate::list::{gamelist, gamenames};
use crate::midend::{self, Midend, PresetMenu};
use crate::{misc, sys};
use alloc::boxed::Box;
use alloc::string::ToString;
use alloc::vec::Vec;
use core::ffi::{c_char, c_int, c_void, CStr};
use core::ptr::null_mut;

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
/// refused: text that is never freed.
pub type Refusal = *const c_char;

/// What every `Frontend` begins with. The tests' own front end (see
/// `cref/harness.c`) is asked the same questions by the mid-end, under
/// the same names, and tells by this which of the two it was meant for.
#[cfg_attr(test, export_name = "pfe_marker")]
pub static MARKER: u8 = 0;

/// One game in the app, or one being generated.
#[repr(C)]
pub struct Frontend {
    marker: *const u8,
    pub me: *mut Midend,
    pub game: *const game,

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

/// A saved piece of the picture. The pixels are the host's business;
/// this is only the number it knows them by.
struct Blitter {
    id: c_int,
    w: c_int,
    h: c_int,
}

/// The monotonic clock, in seconds.
pub fn now() -> f64 {
    let mut ts = sys::Timespec { tv_sec: 0, tv_nsec: 0 };
    unsafe { sys::clock_gettime(sys::CLOCK_MONOTONIC, &mut ts) };
    ts.tv_sec as f64 + ts.tv_nsec as f64 * 1e-9
}

// ----------------------------------------------------------------------
// What the mid-end and the puzzles ask of a front end. In the tests these
// are reached through the tests' front end, which has the names.

unsafe fn ours<'a>(fe: *mut frontend) -> Option<&'a mut Frontend> {
    (fe as *mut Frontend).as_mut()
}

/// # Safety
/// `randseed` and `randseedsize` must be writable.
pub unsafe extern "C" fn get_random_seed(randseed: *mut *mut c_void, randseedsize: *mut c_int) {
    let size = core::mem::size_of::<sys::Timespec>();
    let ts = sys::c_alloc(size) as *mut sys::Timespec;
    ts.write(sys::Timespec { tv_sec: 0, tv_nsec: 0 });
    sys::clock_gettime(sys::CLOCK_REALTIME, ts);
    *randseed = ts as *mut c_void;
    *randseedsize = size as c_int;
}

/// # Safety
/// `fe` must be null or a `Frontend`, and `output` room for three floats.
#[cfg_attr(test, export_name = "pfe_frontend_default_colour")]
pub unsafe extern "C" fn frontend_default_colour(fe: *mut frontend, output: *mut f32) {
    let bg = ours(fe).map_or([0.8; 3], |fe| fe.bg);
    core::ptr::copy_nonoverlapping(bg.as_ptr(), output, 3);
}

/// # Safety
/// `fe` must be null or a `Frontend`.
#[cfg_attr(test, export_name = "pfe_activate_timer")]
pub unsafe extern "C" fn activate_timer(fe: *mut frontend) {
    let Some(fe) = ours(fe) else { return };
    if fe.timer_active {
        return;
    }
    fe.timer_active = true;
    fe.last_time = now();
    fe.events |= EV_TIMER_ON;
    fe.events &= !EV_TIMER_OFF;
}

/// # Safety
/// `fe` must be null or a `Frontend`.
#[cfg_attr(test, export_name = "pfe_deactivate_timer")]
pub unsafe extern "C" fn deactivate_timer(fe: *mut frontend) {
    let Some(fe) = ours(fe) else { return };
    if !fe.timer_active {
        return;
    }
    fe.timer_active = false;
    fe.events |= EV_TIMER_OFF;
    fe.events &= !EV_TIMER_ON;
}

/// # Safety
/// `fe` must be null or a `Frontend`.
#[cfg_attr(test, export_name = "pfe_android_completed")]
pub unsafe extern "C" fn android_completed(fe: *mut frontend) {
    if let Some(fe) = ours(fe) {
        fe.events |= EV_COMPLETED;
    }
}

/// # Safety
/// `fe` must be null or a `Frontend`.
#[cfg_attr(test, export_name = "pfe_allow_flash")]
pub unsafe extern "C" fn allow_flash(fe: *mut frontend) -> c_int {
    ours(fe).map_or(1, |fe| fe.flash_allowed as c_int)
}

// ----------------------------------------------------------------------
// The draw buffer.

impl Frontend {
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
}

unsafe fn fe_of<'a>(dr: *mut drawing) -> &'a mut Frontend {
    &mut *((*dr).handle as *mut Frontend)
}

unsafe extern "C" fn draw_text(
    dr: *mut drawing,
    x: c_int,
    y: c_int,
    fonttype: c_int,
    fontsize: c_int,
    align: c_int,
    colour: c_int,
    text: *const c_char,
) {
    let fe = fe_of(dr);
    let text = CStr::from_ptr(text).to_bytes();
    let n = text.len();
    // A generous box: text is at most about its font size per glyph wide.
    let half = fontsize as f32 * (n + 1) as f32;
    let (xf, yf) = (x as f32, y as f32);
    if fe.culled(xf - half, yf - fontsize as f32 * 2.0, xf + half, yf + fontsize as f32 * 2.0) {
        return;
    }
    fe.buf.reserve(8 + n.div_ceil(4));
    fe.put(OP_TEXT);
    fe.put(x);
    fe.put(y);
    fe.put(fonttype);
    fe.put(fontsize);
    fe.put(align);
    fe.put(colour);
    fe.put(n as i32);
    for chunk in text.chunks(4) {
        let mut word = [0u8; 4];
        word[..chunk.len()].copy_from_slice(chunk);
        fe.put(i32::from_ne_bytes(word));
    }
}

unsafe extern "C" fn draw_rect(dr: *mut drawing, x: c_int, y: c_int, w: c_int, h: c_int, colour: c_int) {
    let fe = fe_of(dr);
    if fe.culled(x as f32, y as f32, x.wrapping_add(w) as f32, y.wrapping_add(h) as f32) {
        return;
    }
    fe.buf.reserve(6);
    fe.put(OP_RECT);
    fe.put(x);
    fe.put(y);
    fe.put(w);
    fe.put(h);
    fe.put(colour);
}

unsafe extern "C" fn draw_thick_line(
    dr: *mut drawing,
    thickness: f32,
    x1: f32,
    y1: f32,
    x2: f32,
    y2: f32,
    colour: c_int,
) {
    let fe = fe_of(dr);
    let t = thickness + 1.0;
    if fe.culled(x1.min(x2) - t, y1.min(y2) - t, x1.max(x2) + t, y1.max(y2) + t) {
        return;
    }
    fe.buf.reserve(7);
    fe.put(OP_LINE);
    fe.put(colour);
    fe.putf(thickness);
    fe.putf(x1);
    fe.putf(y1);
    fe.putf(x2);
    fe.putf(y2);
}

unsafe extern "C" fn draw_line(dr: *mut drawing, x1: c_int, y1: c_int, x2: c_int, y2: c_int, colour: c_int) {
    draw_thick_line(dr, 1.0, x1 as f32, y1 as f32, x2 as f32, y2 as f32, colour);
}

unsafe extern "C" fn draw_thick_polygon(
    dr: *mut drawing,
    thickness: f32,
    coords: *const c_int,
    npoints: c_int,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    let fe = fe_of(dr);
    if npoints <= 0 {
        return;
    }
    let coords = core::slice::from_raw_parts(coords, 2 * npoints as usize);
    let (mut minx, mut maxx, mut miny, mut maxy) = (coords[0], coords[0], coords[1], coords[1]);
    for p in coords.chunks_exact(2) {
        minx = minx.min(p[0]);
        maxx = maxx.max(p[0]);
        miny = miny.min(p[1]);
        maxy = maxy.max(p[1]);
    }
    let t = thickness + 1.0;
    if fe.culled(minx as f32 - t, miny as f32 - t, maxx as f32 + t, maxy as f32 + t) {
        return;
    }
    fe.buf.reserve(5 + coords.len());
    fe.put(OP_POLY);
    fe.put(fillcolour);
    fe.put(outlinecolour);
    fe.putf(thickness);
    fe.put(npoints);
    fe.buf.extend_from_slice(coords);
}

unsafe extern "C" fn draw_polygon(
    dr: *mut drawing,
    coords: *const c_int,
    npoints: c_int,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    draw_thick_polygon(dr, 1.0, coords, npoints, fillcolour, outlinecolour);
}

unsafe extern "C" fn draw_thick_circle(
    dr: *mut drawing,
    thickness: f32,
    cx: f32,
    cy: f32,
    radius: f32,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    let fe = fe_of(dr);
    let r = radius + thickness + 1.0;
    if fe.culled(cx - r, cy - r, cx + r, cy + r) {
        return;
    }
    fe.buf.reserve(7);
    fe.put(OP_CIRCLE);
    fe.put(fillcolour);
    fe.put(outlinecolour);
    fe.putf(thickness);
    fe.putf(cx);
    fe.putf(cy);
    fe.putf(radius);
}

unsafe extern "C" fn draw_circle(
    dr: *mut drawing,
    cx: c_int,
    cy: c_int,
    radius: c_int,
    fillcolour: c_int,
    outlinecolour: c_int,
) {
    draw_thick_circle(dr, 1.0, cx as f32, cy as f32, radius as f32, fillcolour, outlinecolour);
}

unsafe extern "C" fn clip(dr: *mut drawing, x: c_int, y: c_int, w: c_int, h: c_int) {
    let fe = fe_of(dr);
    // Clip regions don't nest in the puzzles' drawing: a new clip
    // replaces the old one. If the rectangle is entirely off screen,
    // everything until the next unclip can be dropped.
    fe.clipped_out = false;
    if fe.cull
        && (x.wrapping_add(w) < fe.vx
            || y.wrapping_add(h) < fe.vy
            || x > fe.vx.wrapping_add(fe.vw)
            || y > fe.vy.wrapping_add(fe.vh))
    {
        fe.clipped_out = true;
        return;
    }
    fe.buf.reserve(5);
    fe.put(OP_CLIP);
    fe.put(x);
    fe.put(y);
    fe.put(w);
    fe.put(h);
}

unsafe extern "C" fn unclip(dr: *mut drawing) {
    let fe = fe_of(dr);
    if fe.clipped_out {
        fe.clipped_out = false;
        return;
    }
    fe.put(OP_UNCLIP);
}

unsafe extern "C" fn start_draw(_dr: *mut drawing) {}

unsafe extern "C" fn end_draw(dr: *mut drawing) {
    let fe = fe_of(dr);
    fe.clipped_out = false;
    fe.events |= EV_DRAWN;
}

unsafe extern "C" fn status_bar(dr: *mut drawing, text: *const c_char) {
    let fe = fe_of(dr);
    let text = CStr::from_ptr(text).to_bytes();
    if fe.status.as_deref() == Some(text) {
        return;
    }
    fe.status = Some(text.to_vec());
    fe.events |= EV_STATUS_CHANGED;
}

unsafe extern "C" fn blitter_new(dr: *mut drawing, w: c_int, h: c_int) -> *mut blitter {
    let fe = fe_of(dr);
    fe.next_blitter_id += 1;
    Box::into_raw(Box::new(Blitter { id: fe.next_blitter_id, w, h })) as *mut blitter
}

unsafe extern "C" fn blitter_free(dr: *mut drawing, bl: *mut blitter) {
    let fe = fe_of(dr);
    let bl = Box::from_raw(bl as *mut Blitter);
    fe.put(OP_BLIT_FREE);
    fe.put(bl.id);
}

unsafe extern "C" fn blitter_save(dr: *mut drawing, bl: *mut blitter, x: c_int, y: c_int) {
    let fe = fe_of(dr);
    let bl = &*(bl as *mut Blitter);
    fe.buf.reserve(6);
    fe.put(OP_BLIT_SAVE);
    fe.put(bl.id);
    fe.put(bl.w);
    fe.put(bl.h);
    fe.put(x);
    fe.put(y);
}

unsafe extern "C" fn blitter_load(dr: *mut drawing, bl: *mut blitter, x: c_int, y: c_int) {
    let fe = fe_of(dr);
    let bl = &*(bl as *mut Blitter);
    fe.buf.reserve(4);
    fe.put(OP_BLIT_LOAD);
    fe.put(bl.id);
    fe.put(x);
    fe.put(y);
}

unsafe extern "C" fn text_fallback(
    _dr: *mut drawing,
    strings: *const *const c_char,
    _nstrings: c_int,
) -> *mut c_char {
    // Android's text rendering copes with any UTF-8 the puzzles ask for.
    misc::dupstr(*strings)
}

unsafe extern "C" fn changed_state(dr: *mut drawing, _can_undo: c_int, _can_redo: c_int) {
    fe_of(dr).events |= EV_STATE_CHANGED;
}

unsafe extern "C" fn purging_states(dr: *mut drawing) {
    fe_of(dr).events |= EV_PURGED;
}

unsafe extern "C" fn inertia_follow(dr: *mut drawing, is_solved: bool) {
    let fe = fe_of(dr);
    fe.events &= !(EV_INERTIA_SOLVED | EV_INERTIA_UNSOLVED);
    fe.events |= if is_solved { EV_INERTIA_SOLVED } else { EV_INERTIA_UNSOLVED };
}

/// Drawing into the buffer.
pub static DRAWING: DrawingApi = DrawingApi {
    version: 1,
    draw_text: Some(draw_text),
    draw_rect: Some(draw_rect),
    draw_line: Some(draw_line),
    draw_polygon: Some(draw_polygon),
    draw_thick_polygon: Some(draw_thick_polygon),
    draw_circle: Some(draw_circle),
    draw_thick_circle: Some(draw_thick_circle),
    draw_update: None,
    clip: Some(clip),
    unclip: Some(unclip),
    start_draw: Some(start_draw),
    end_draw: Some(end_draw),
    status_bar: Some(status_bar),
    blitter_new: Some(blitter_new),
    blitter_free: Some(blitter_free),
    blitter_save: Some(blitter_save),
    blitter_load: Some(blitter_load),
    printing: [None; 8],
    text_fallback: Some(text_fallback),
    changed_state: Some(changed_state),
    purging_states: Some(purging_states),
    draw_thick_line: Some(draw_thick_line),
    inertia_follow: Some(inertia_follow),
};

/// No drawing at all, for the generator process.
pub static NULL_DRAWING: DrawingApi = DrawingApi {
    version: 1,
    draw_text: None,
    draw_rect: None,
    draw_line: None,
    draw_polygon: None,
    draw_thick_polygon: None,
    draw_circle: None,
    draw_thick_circle: None,
    draw_update: None,
    clip: None,
    unclip: None,
    start_draw: None,
    end_draw: None,
    status_bar: None,
    blitter_new: None,
    blitter_free: None,
    blitter_save: None,
    blitter_load: None,
    printing: [None; 8],
    text_fallback: None,
    changed_state: None,
    purging_states: None,
    draw_thick_line: None,
    inertia_follow: None,
};

// ----------------------------------------------------------------------
// Finding a puzzle.

/// The puzzle the app knows by `name`.
pub fn game_by_name(name: &[u8]) -> Option<*const game> {
    let at = gamenames.iter().position(|n| unsafe { CStr::from_ptr(n.0) }.to_bytes() == name)?;
    Some(gamelist[at].0)
}

/// The name the app knows a puzzle by.
pub fn internal_name(g: *const game) -> &'static CStr {
    match gamelist.iter().position(|x| core::ptr::eq(x.0, g)) {
        Some(at) => unsafe { CStr::from_ptr(gamenames[at].0) },
        None => c"",
    }
}

/// A copy of `bytes` with the NUL the C interfaces want after it.
fn terminated(bytes: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(bytes.len() + 1);
    v.extend_from_slice(bytes);
    v.push(0);
    v
}

/// A puzzle's parameters from their text (its defaults if there is
/// none), for the caller to free, unless the puzzle will not have them.
///
/// # Safety
/// `g` must be a puzzle.
pub unsafe fn params_from_str(g: *const game, params: Option<&[u8]>) -> Result<*mut game_params, Refusal> {
    let p = ((*g).default_params.unwrap())();
    if let Some(text) = params {
        let text = terminated(text);
        ((*g).decode_params.unwrap())(p, text.as_ptr() as *const c_char);
    }
    let refusal = ((*g).validate_params.unwrap())(p, true);
    if !refusal.is_null() {
        ((*g).free_params.unwrap())(p);
        return Err(refusal);
    }
    Ok(p)
}

/// Checks the text of parameters for the puzzle called `name` without
/// starting a game, and gives them back in full, as the puzzle writes
/// them.
pub fn validate(name: &[u8], params: Option<&[u8]>) -> Result<Vec<u8>, Refusal> {
    let g = game_by_name(name).ok_or(c"Unknown puzzle".as_ptr())?;
    unsafe {
        let p = params_from_str(g, params.filter(|p| !p.is_empty()))?;
        let enc = ((*g).encode_params.unwrap())(p, true);
        let ret = CStr::from_ptr(enc).to_bytes().to_vec();
        sys::free(enc as *mut c_void);
        ((*g).free_params.unwrap())(p);
        Ok(ret)
    }
}

// ----------------------------------------------------------------------
// Reading and writing through the mid-end.

struct Reader {
    p: *const u8,
    len: usize,
}

unsafe extern "C" fn read_from(ctx: *mut c_void, buf: *mut c_void, len: c_int) -> bool {
    let rc = &mut *(ctx as *mut Reader);
    if len < 0 || len as usize > rc.len {
        return false;
    }
    core::ptr::copy_nonoverlapping(rc.p, buf as *mut u8, len as usize);
    rc.p = rc.p.add(len as usize);
    rc.len -= len as usize;
    true
}

unsafe extern "C" fn write_to(ctx: *mut c_void, buf: *const c_void, len: c_int) {
    let out = &mut *(ctx as *mut Vec<u8>);
    out.extend_from_slice(core::slice::from_raw_parts(buf as *const u8, len.max(0) as usize));
}

/// Which puzzle a saved game is of.
pub fn identify(save: &[u8]) -> Result<*const game, Refusal> {
    unsafe {
        let mut name: *mut c_char = null_mut();
        let mut rc = Reader { p: save.as_ptr(), len: save.len() };
        let refusal = midend::identify_game(&mut name, read_from, &mut rc as *mut Reader as *mut c_void);
        if !refusal.is_null() {
            return Err(refusal);
        }
        let found = gamelist.iter().find(|g| CStr::from_ptr((*g.0).name) == CStr::from_ptr(name));
        sys::free(name as *mut c_void);
        found.map(|g| g.0).ok_or(c"Saved game is for a puzzle this app doesn't have".as_ptr())
    }
}

// ----------------------------------------------------------------------
// A game's life. These take the front end by pointer, as the mid-end
// does when it calls back in the middle of them.

impl Frontend {
    /// A front end with no game yet, to be given one by `start_from_id`
    /// or `start_from_save` and released with `free`.
    pub fn create() -> *mut Frontend {
        Box::into_raw(Box::new(Frontend {
            marker: &MARKER,
            me: null_mut(),
            game: core::ptr::null(),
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
        }))
    }
}

/// Gives the front end a mid-end for puzzle `g`, drawing through `api`.
///
/// # Safety
/// `fe` must have come from `Frontend::create` and have no game yet.
pub unsafe fn attach(fe: *mut Frontend, g: *const game, api: &'static DrawingApi) {
    (*fe).game = g;
    (*fe).me = midend::midend_new(fe as *mut frontend, g, api, fe as *mut c_void);
}

/// Starts a new game of the puzzle called `name`: from a game ID
/// (parameters, with or without a seed or a description) if there is
/// one, and with the player's preferences as saved.
///
/// # Safety
/// `fe` must have come from `Frontend::create` and have no game yet.
pub unsafe fn start_from_id(
    fe: *mut Frontend,
    name: &[u8],
    id: Option<&[u8]>,
    prefs: Option<&[u8]>,
) -> Result<(), Refusal> {
    let g = game_by_name(name).ok_or(c"Unknown puzzle".as_ptr())?;
    attach(fe, g, &DRAWING);
    if let Some(prefs) = prefs {
        load_prefs(fe, prefs);
    }
    if let Some(id) = id.filter(|id| !id.is_empty()) {
        let id = terminated(id);
        let refusal = midend::midend_game_id((*fe).me, id.as_ptr() as *const c_char);
        if !refusal.is_null() {
            return Err(refusal);
        }
    }
    midend::midend_new_game((*fe).me);
    Ok(())
}

/// Takes up a saved game.
///
/// # Safety
/// `fe` must have come from `Frontend::create` and have no game yet.
pub unsafe fn start_from_save(fe: *mut Frontend, save: &[u8], prefs: Option<&[u8]>) -> Result<(), Refusal> {
    let g = identify(save)?;
    attach(fe, g, &DRAWING);
    if let Some(prefs) = prefs {
        load_prefs(fe, prefs);
    }
    let mut rc = Reader { p: save.as_ptr(), len: save.len() };
    let refusal = midend::midend_deserialise((*fe).me, read_from, &mut rc as *mut Reader as *mut c_void);
    if refusal.is_null() {
        Ok(())
    } else {
        Err(refusal)
    }
}

/// # Safety
/// `fe` must be null or have come from `Frontend::create`, and is not to
/// be used again.
pub unsafe fn free(fe: *mut Frontend) {
    if fe.is_null() {
        return;
    }
    if !(*fe).me.is_null() {
        midend::midend_free((*fe).me);
    }
    drop(Box::from_raw(fe));
}

/// Takes the player's preferences from their saved text. Returns what
/// is wrong with them, if anything.
///
/// # Safety
/// `fe` must have a game.
pub unsafe fn load_prefs(fe: *mut Frontend, prefs: &[u8]) -> Refusal {
    if prefs.is_empty() {
        return core::ptr::null();
    }
    let mut rc = Reader { p: prefs.as_ptr(), len: prefs.len() };
    midend::midend_load_prefs((*fe).me, read_from, &mut rc as *mut Reader as *mut c_void)
}

/// The player's preferences as text to save.
///
/// # Safety
/// `fe` must have a game.
pub unsafe fn save_prefs(fe: *mut Frontend) -> Vec<u8> {
    let mut out = Vec::new();
    midend::midend_save_prefs((*fe).me, write_to, &mut out as *mut Vec<u8> as *mut c_void);
    out
}

/// The game as a save file.
///
/// # Safety
/// `fe` must have a game.
pub unsafe fn serialise(fe: *mut Frontend) -> Vec<u8> {
    let mut out = Vec::new();
    midend::midend_serialise((*fe).me, write_to, &mut out as *mut Vec<u8> as *mut c_void);
    out
}

/// Asks the mid-end for the largest tile size at which the puzzle fits
/// into `maxw` by `maxh`, and returns the size the puzzle then is.
///
/// # Safety
/// `fe` must have a game.
pub unsafe fn size(fe: *mut Frontend, maxw: c_int, maxh: c_int) -> (c_int, c_int) {
    let (mut w, mut h) = (maxw, maxh);
    midend::midend_size((*fe).me, &mut w, &mut h, true, 1.0);
    (w, h)
}

impl Frontend {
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

/// Moves the game's animations and clock on by the time since the last
/// tick.
///
/// # Safety
/// `fe` must have a game.
pub unsafe fn timer_tick(fe: *mut Frontend) {
    if !(*fe).timer_active {
        return;
    }
    let t = now();
    let elapsed = (t - (*fe).last_time) as f32;
    (*fe).last_time = t;
    midend::midend_timer((*fe).me, elapsed);
}

/// What the game in play can do, as bits: 1 undo, 2 redo, 4 custom
/// parameters, 8 solve, 16 a status bar, 32 a text form, 64 the timer
/// is running.
///
/// # Safety
/// `fe` must have a game.
pub unsafe fn flags(fe: *mut Frontend) -> c_int {
    let (me, g) = ((*fe).me, &*(*fe).game);
    (midend::midend_can_undo(me) as c_int)
        | (midend::midend_can_redo(me) as c_int) << 1
        | (g.can_configure as c_int) << 2
        | (g.can_solve as c_int) << 3
        | (midend::midend_wants_statusbar(me) as c_int) << 4
        | (g.can_format_as_text_ever as c_int) << 5
        | ((*fe).timer_active as c_int) << 6
}

// ----------------------------------------------------------------------
// Presets, configuration boxes and keys, as text for the app: fields
// separated by the ASCII unit separator and records by the record
// separator.

unsafe fn add(out: &mut Vec<u8>, text: *const c_char) {
    if !text.is_null() {
        out.extend_from_slice(CStr::from_ptr(text).to_bytes());
    }
}

fn add_int(out: &mut Vec<u8>, v: c_int) {
    out.extend_from_slice(v.to_string().as_bytes());
}

unsafe fn add_presets(me: *mut Midend, out: &mut Vec<u8>, menu: *mut PresetMenu, depth: c_int) {
    for i in 0..(*menu).n_entries as usize {
        let e = &*(*menu).entries.add(i);
        add_int(out, depth);
        out.push(US);
        add(out, e.title);
        out.push(US);
        if !e.submenu.is_null() {
            out.push(RS);
            add_presets(me, out, e.submenu, depth + 1);
        } else {
            add(out, midend::midend_android_preset_menu_get_encoded_params(me, e.id));
            out.push(RS);
        }
    }
}

/// The menu of presets: records of depth, title and encoded parameters
/// (none for a submenu, whose entries follow it one level deeper).
///
/// # Safety
/// `fe` must have a game.
pub unsafe fn presets_text(fe: *mut Frontend) -> Vec<u8> {
    let mut out = Vec::new();
    let me = (*fe).me;
    add_presets(me, &mut out, midend::midend_get_presets(me, null_mut()), 0);
    out
}

/// A configuration box. The first record is its title; then records of
/// type (`s`, `c` or `b`), name, keyword, value and choices. For a
/// choice the value is the number of the one selected, and the choices
/// are the puzzle's own list, which begins with its delimiter.
///
/// # Safety
/// `fe` must have a game.
pub unsafe fn config_text(fe: *mut Frontend, which: c_int) -> Vec<u8> {
    let mut title: *mut c_char = null_mut();
    let cfg = midend::midend_get_config((*fe).me, which, &mut title);
    let mut out = Vec::new();
    add(&mut out, title);
    out.push(RS);
    sys::free(title as *mut c_void);
    let mut i = cfg;
    while (*i).type_ != ffi::C_END {
        let item = &*i;
        let (kind, typed) = match item.type_ {
            ffi::C_STRING => (b's', true),
            ffi::C_CHOICES => (b'c', true),
            ffi::C_BOOLEAN => (b'b', true),
            _ => (0, false),
        };
        if typed {
            out.push(kind);
            out.push(US);
            add(&mut out, item.name);
            out.push(US);
            // Only preferences have keywords. The puzzles leave the
            // field unset in every other kind of box.
            if which == CFG_PREFS {
                add(&mut out, item.kw);
            }
            out.push(US);
            match item.type_ {
                ffi::C_STRING => {
                    add(&mut out, item.u.string.sval);
                    out.push(US);
                }
                ffi::C_CHOICES => {
                    add_int(&mut out, item.u.choices.selected);
                    out.push(US);
                    add(&mut out, item.u.choices.choicenames);
                }
                _ => {
                    out.push(if item.u.boolean.bval { b'1' } else { b'0' });
                    out.push(US);
                }
            }
        }
        out.push(RS);
        i = i.add(1);
    }
    misc::free_cfg(cfg);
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
///
/// # Safety
/// `fe` must have a game.
pub unsafe fn set_config(
    fe: *mut Frontend,
    which: c_int,
    values: &[Option<Vec<u8>>],
) -> Result<Option<Vec<u8>>, Refusal> {
    let me = (*fe).me;
    let mut title: *mut c_char = null_mut();
    let cfg = midend::midend_get_config(me, which, &mut title);
    sys::free(title as *mut c_void);
    let mut i = cfg;
    for v in values {
        let item = &mut *i;
        if item.type_ == ffi::C_END {
            break;
        }
        if let Some(v) = v {
            match item.type_ {
                ffi::C_STRING => {
                    sys::free(item.u.string.sval as *mut c_void);
                    item.u.string.sval = sys::c_string(v);
                }
                ffi::C_CHOICES => item.u.choices.selected = leading_int(v),
                ffi::C_BOOLEAN => item.u.boolean.bval = v.first() == Some(&b'1'),
                _ => {}
            }
        }
        i = i.add(1);
    }

    let mut ret = None;
    let refusal;
    if which == CFG_SETTINGS {
        let mut encoded: *mut c_char = null_mut();
        refusal = midend::midend_config_to_encoded_params(me, cfg, &mut encoded);
        if refusal.is_null() {
            ret = Some(CStr::from_ptr(encoded).to_bytes().to_vec());
        }
        sys::free(encoded as *mut c_void);
    } else if which == CFG_SEED || which == CFG_DESC {
        // Make an ID that says everything (the parameters too), so that
        // the generator process uses the right parameters.
        let sep = if which == CFG_SEED { b'#' } else { b':' };
        let sval = (*cfg).u.string.sval;
        let entered: &[u8] = if sval.is_null() { b"" } else { CStr::from_ptr(sval).to_bytes() };
        let mut full = Vec::new();
        if !entered.contains(&sep) {
            let params = midend::midend_get_current_params(me, (which == CFG_SEED) as c_int);
            add(&mut full, params);
            sys::free(params as *mut c_void);
            full.push(sep);
        }
        full.extend_from_slice(entered);
        let id = terminated(&full);
        let defmode = if which == CFG_SEED { DEF_SEED } else { DEF_DESC };
        refusal = midend::midend_game_id_int(me, id.as_ptr() as *const c_char, defmode, 1);
        if refusal.is_null() {
            ret = Some(full);
        }
    } else {
        refusal = midend::midend_set_config(me, which, cfg);
    }
    misc::free_cfg(cfg);
    if refusal.is_null() {
        Ok(ret)
    } else {
        Err(refusal)
    }
}

/// The keys the game wants on screen. The first record is the arrow
/// mode (0 none, 1 arrows only, 2 arrows and select, 3 arrows and both
/// selects, 4 with diagonals); then records of button code, label and
/// whether the key needs the arrows.
///
/// # Safety
/// `fe` must have a game.
pub unsafe fn keys_text(fe: *mut Frontend) -> Vec<u8> {
    let (mut nkeys, mut arrow_mode) = (0, 0);
    let keys = midend::midend_request_keys((*fe).me, &mut nkeys, &mut arrow_mode);
    let mut out = Vec::new();
    add_int(&mut out, arrow_mode);
    out.push(RS);
    if !keys.is_null() {
        for k in core::slice::from_raw_parts(keys, nkeys.max(0) as usize) {
            add_int(&mut out, k.button);
            out.push(US);
            add(&mut out, k.label);
            out.push(US);
            out.push(if k.needs_arrows != 0 { b'1' } else { b'0' });
            out.push(RS);
        }
        misc::free_keys(keys, nkeys);
    }
    out
}

// ----------------------------------------------------------------------
// A game, owned.

/// What a refusal says. Refusals are text that is never freed.
fn said(why: Refusal) -> &'static CStr {
    if why.is_null() {
        c"error"
    } else {
        // SAFETY: see `Refusal`.
        unsafe { CStr::from_ptr(why) }
    }
}

/// Text the mid-end made for its caller to free, copied and freed.
///
/// # Safety
/// `text` must be null or a string from the engine's heap that nothing
/// else will use.
unsafe fn taken(text: *mut c_char) -> Option<Vec<u8>> {
    if text.is_null() {
        return None;
    }
    let ret = CStr::from_ptr(text).to_bytes().to_vec();
    sys::free(text as *mut c_void);
    Some(ret)
}

/// What a game is to be made from, apart from the puzzle's name.
pub enum Recipe<'a> {
    /// Parameters, or the puzzle's own if there are none.
    Params(Option<&'a [u8]>),
    /// A random seed, with or without parameters before it.
    Seed(&'a [u8]),
    /// A description, likewise.
    Desc(&'a [u8]),
}

/// One game with its front end and mid-end, which are released when it
/// is dropped. This is the safe face of everything above: it alone holds
/// the pointer to the front end, and never lends it out, so that the
/// pointer is good for as long as the `Game` is.
///
/// The functions above take the front end by pointer and not by
/// reference because the mid-end calls back into it in the middle of
/// them; a `Game` keeps to that inside, and what it hands out is copied.
pub struct Game(core::ptr::NonNull<Frontend>);

impl Drop for Game {
    fn drop(&mut self) {
        // SAFETY: the front end is this game's alone.
        unsafe { free(self.0.as_ptr()) }
    }
}

impl Game {
    fn fe(&self) -> *mut Frontend {
        self.0.as_ptr()
    }

    fn me(&self) -> *mut Midend {
        // SAFETY: the pointer is good (see `Game`).
        unsafe { (*self.fe()).me }
    }

    /// A front end with nothing in it yet, owned from the start so that
    /// it is released if starting a game in it fails.
    fn empty() -> Game {
        // `Box::into_raw` never gives null.
        Game(core::ptr::NonNull::new(Frontend::create()).unwrap())
    }

    /// A new game of the puzzle called `name` for the app: see
    /// `start_from_id`.
    pub fn new(name: &[u8], id: Option<&[u8]>, prefs: Option<&[u8]>) -> Result<Game, &'static CStr> {
        let game = Game::empty();
        // SAFETY: the front end is new and has no game.
        unsafe { start_from_id(game.fe(), name, id, prefs) }.map_err(said)?;
        Ok(game)
    }

    /// A saved game taken up again.
    pub fn load(save: &[u8], prefs: Option<&[u8]>) -> Result<Game, &'static CStr> {
        let game = Game::empty();
        // SAFETY: as in `new`.
        unsafe { start_from_save(game.fe(), save, prefs) }.map_err(said)?;
        Ok(game)
    }

    /// A new game that will never be drawn, for the generator.
    pub fn generate(name: &[u8], recipe: Recipe) -> Result<Game, &'static CStr> {
        let g = game_by_name(name).ok_or(c"Puzzle name not recognised")?;
        let game = Game::empty();
        // SAFETY: the front end is new; `g` is one of the puzzles; the
        // texts are NUL-terminated copies that outlive the calls.
        unsafe {
            attach(game.fe(), g, &NULL_DRAWING);
            let me = game.me();
            let refusal = match recipe {
                Recipe::Params(text) => match params_from_str(g, text.filter(|t| !t.is_empty())) {
                    Ok(params) => {
                        midend::midend_set_params(me, params);
                        ((*g).free_params.unwrap())(params);
                        core::ptr::null()
                    }
                    Err(why) => why,
                },
                Recipe::Seed(text) => {
                    midend::midend_game_id_int(me, terminated(text).as_ptr() as *const c_char, DEF_SEED, 0)
                }
                Recipe::Desc(text) => {
                    midend::midend_game_id_int(me, terminated(text).as_ptr() as *const c_char, DEF_DESC, 0)
                }
            };
            if !refusal.is_null() {
                return Err(said(refusal));
            }
            midend::midend_new_game(me);
        }
        Ok(game)
    }

    /// A number that stands for the game, for a caller that cannot hold
    /// the game itself (the JVM). The game lives until the number comes
    /// back as a `Handle` and is destroyed.
    pub fn into_handle(self) -> i64 {
        core::mem::ManuallyDrop::new(self).fe() as isize as i64
    }

    /// The name the app knows the puzzle by.
    pub fn name(&self) -> &'static CStr {
        // SAFETY: the pointer is good.
        internal_name(unsafe { (*self.fe()).game })
    }

    /// Sets the background the puzzle works its colours out from, as
    /// 0xRRGGBB.
    pub fn set_background(&mut self, rgb: i32) {
        let part = |shift: u32| ((rgb >> shift) & 0xff) as f32 / 255.0;
        // SAFETY: the pointer is good, and nothing else is using it.
        unsafe { (*self.fe()).bg = [part(16), part(8), part(0)] }
    }

    pub fn set_flash_allowed(&mut self, allowed: bool) {
        // SAFETY: as above.
        unsafe { (*self.fe()).flash_allowed = allowed }
    }

    /// The puzzle's colours, three numbers from 0 to 1 for each.
    pub fn colours(&mut self) -> Vec<f32> {
        // SAFETY: the mid-end gives `3 * n` numbers for the caller to free.
        unsafe {
            let mut n: c_int = 0;
            let colours = midend::midend_colours(self.me(), &mut n);
            let ret = core::slice::from_raw_parts(colours, 3 * n.max(0) as usize).to_vec();
            sys::free(colours as *mut c_void);
            ret
        }
    }

    /// Fits the puzzle into `maxw` by `maxh`: its width, height and tile
    /// size then.
    pub fn size(&mut self, maxw: c_int, maxh: c_int) -> [c_int; 3] {
        // SAFETY: the game has started.
        unsafe {
            let (w, h) = size(self.fe(), maxw, maxh);
            [w, h, midend::midend_tilesize(self.me())]
        }
    }

    pub fn set_viewport(&mut self, x: c_int, y: c_int, w: c_int, h: c_int, cull: bool) {
        // SAFETY: nothing else is using the front end.
        unsafe { (*self.fe()).set_viewport(x, y, w, h, cull) }
    }

    /// A key, a click or a touch. What the mid-end made of it.
    pub fn key(&mut self, x: c_int, y: c_int, button: c_int) -> c_int {
        // SAFETY: the game has started.
        unsafe { midend::midend_process_key(self.me(), x, y, button) }
    }

    /// Draws what has changed, or everything.
    pub fn redraw(&mut self, everything: bool) {
        // SAFETY: the game has started.
        unsafe {
            if everything {
                midend::midend_force_redraw(self.me());
            } else {
                midend::midend_redraw(self.me());
            }
        }
    }

    pub fn timer_tick(&mut self) {
        // SAFETY: the game has started.
        unsafe { timer_tick(self.fe()) }
    }

    pub fn reset_timer_baseline(&mut self) {
        // SAFETY: nothing else is using the front end.
        unsafe { (*self.fe()).reset_timer_baseline() }
    }

    /// Hands what has been drawn since the last time to `take`, and
    /// forgets it. `None`, without calling `take`, if nothing has been.
    pub fn take_draw<R>(&mut self, take: impl FnOnce(&[i32]) -> R) -> Option<R> {
        // SAFETY: nothing draws while `take` runs: drawing happens only
        // inside calls on this game, which is borrowed until it returns.
        unsafe {
            let fe = self.fe();
            if (*fe).buf.is_empty() {
                return None;
            }
            let ret = take(&(*fe).buf);
            (*fe).clear_buffer();
            Some(ret)
        }
    }

    pub fn take_events(&mut self) -> c_int {
        // SAFETY: nothing else is using the front end.
        unsafe { (*self.fe()).take_events() }
    }

    /// The status bar's text.
    pub fn status(&self) -> Vec<u8> {
        // SAFETY: nothing else is using the front end.
        unsafe { (*self.fe()).status().to_vec() }
    }

    /// See `flags`.
    pub fn flags(&self) -> c_int {
        // SAFETY: the game has started.
        unsafe { flags(self.fe()) }
    }

    /// Whether the game is won (above zero), lost (below) or in play.
    pub fn completed(&self) -> c_int {
        // SAFETY: the game has started.
        unsafe { midend::midend_status(self.me()) }
    }

    /// Solves the game, or says why not.
    pub fn solve(&mut self) -> Result<(), &'static CStr> {
        // SAFETY: the game has started.
        let refusal = unsafe { midend::midend_solve(self.me()) };
        if refusal.is_null() {
            Ok(())
        } else {
            Err(said(refusal))
        }
    }

    pub fn restart(&mut self) {
        // SAFETY: the game has started.
        unsafe { midend::midend_restart_game(self.me()) }
    }

    /// The game as a save file.
    pub fn serialise(&self) -> Vec<u8> {
        // SAFETY: the game has started.
        unsafe { serialise(self.fe()) }
    }

    pub fn save_prefs(&self) -> Vec<u8> {
        // SAFETY: the game has started.
        unsafe { save_prefs(self.fe()) }
    }

    /// See `presets_text`.
    pub fn presets(&self) -> Vec<u8> {
        // SAFETY: the game has started.
        unsafe { presets_text(self.fe()) }
    }

    /// The parameters in play as text, in full or only what shapes the
    /// puzzle.
    pub fn params(&self, full: bool) -> Vec<u8> {
        // SAFETY: the game has started; the text is ours to free.
        unsafe { taken(midend::midend_get_current_params(self.me(), full as c_int)) }.unwrap_or_default()
    }

    pub fn game_id(&self) -> Option<Vec<u8>> {
        // SAFETY: as in `params`.
        unsafe { taken(midend::midend_get_game_id(self.me())) }
    }

    pub fn seed(&self) -> Option<Vec<u8>> {
        // SAFETY: as in `params`.
        unsafe { taken(midend::midend_get_random_seed(self.me())) }
    }

    /// See `config_text`.
    pub fn config(&mut self, which: c_int) -> Vec<u8> {
        // SAFETY: the game has started.
        unsafe { config_text(self.fe(), which) }
    }

    /// See `set_config`.
    pub fn set_config(
        &mut self,
        which: c_int,
        values: &[Option<Vec<u8>>],
    ) -> Result<Option<Vec<u8>>, &'static CStr> {
        // SAFETY: the game has started.
        unsafe { set_config(self.fe(), which, values) }.map_err(said)
    }

    /// See `keys_text`.
    pub fn keys(&self) -> Vec<u8> {
        // SAFETY: the game has started.
        unsafe { keys_text(self.fe()) }
    }

    /// What one of the two select keys would do now, in a word or two.
    pub fn key_label(&self, button: c_int) -> Option<&'static CStr> {
        if button != crate::ffi::CURSOR_SELECT && button != crate::ffi::CURSOR_SELECT2 {
            return None;
        }
        // SAFETY: the game has started; labels are text that is never
        // freed.
        unsafe {
            let label = midend::midend_current_key_label(self.me(), button);
            Some(if label.is_null() { c"" } else { CStr::from_ptr(label) })
        }
    }

    /// Where the keyboard cursor is: x, y, width and height. `None` if
    /// the puzzle has none showing.
    pub fn cursor(&self) -> Option<[c_int; 4]> {
        let mut out = [0; 4];
        let [x, y, w, h] = &mut out;
        // SAFETY: the game has started.
        unsafe { midend::midend_get_cursor_location(self.me(), x, y, w, h) }.then_some(out)
    }

    pub fn set_cursor_visible(&mut self, visible: bool) {
        // SAFETY: the game has started.
        unsafe { midend::midend_android_cursor_visibility(self.me(), visible as c_int) }
    }

    /// The game written out as text, if this puzzle can do that now.
    pub fn text(&self) -> Option<Vec<u8>> {
        // SAFETY: the game has started; the text is ours to free.
        unsafe {
            if !midend::midend_can_format_as_text_now(self.me()) {
                return None;
            }
            taken(midend::midend_text_format(self.me()))
        }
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
/// is done with it, so one call has one game.
#[repr(transparent)]
pub struct Handle(i64);

/// A game on loan from the JVM for one call: it is not released at the
/// end of it.
pub struct Lent(core::mem::ManuallyDrop<Game>);

impl core::ops::Deref for Lent {
    type Target = Game;
    fn deref(&self) -> &Game {
        &self.0
    }
}

impl core::ops::DerefMut for Lent {
    fn deref_mut(&mut self) -> &mut Game {
        &mut self.0
    }
}

impl Handle {
    fn owned(self) -> Game {
        // SAFETY: see `Handle`: the number is a front end's address.
        Game(unsafe { core::ptr::NonNull::new_unchecked(self.0 as isize as *mut Frontend) })
    }

    /// The game, for this call.
    pub fn game(self) -> Lent {
        Lent(core::mem::ManuallyDrop::new(self.owned()))
    }

    /// Releases the game. Its number means nothing afterwards.
    pub fn destroy(self) {
        drop(self.owned());
    }
}

/// `validate`, with the refusal as text.
pub fn validated(name: &[u8], params: Option<&[u8]>) -> Result<Vec<u8>, &'static CStr> {
    validate(name, params).map_err(said)
}

/// The app's name for the puzzle a saved game is of.
pub fn identified(save: &[u8]) -> Result<&'static CStr, &'static CStr> {
    identify(save).map(internal_name).map_err(said)
}

#[cfg(test)]
mod tests {
    use super::*;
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
        unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned()
    }

    /// A game of the puzzle called `name`, drawn once at 1000 by 1400.
    unsafe fn started(name: &[u8], id: Option<&[u8]>) -> (*mut Frontend, i32, i32, i32) {
        let who = String::from_utf8_lossy(name).into_owned();
        let fe = Frontend::create();
        if let Err(e) = start_from_id(fe, name, id, None) {
            panic!("{who}: {}", text(e));
        }
        let mut ncolours = 0;
        let colours = midend::midend_colours((*fe).me, &mut ncolours);
        assert!(ncolours > 0, "{who}: no colours");
        sys::free(colours as *mut c_void);
        let (w, h) = size(fe, 1000, 1400);
        assert!(w > 0 && h > 0 && w <= 1000 && h <= 1400, "{who}: size {w}x{h}");
        (fe, ncolours, w, h)
    }

    /// What `hosttest.c` did with the C front end: every puzzle is
    /// generated, drawn whole and through a small viewport, played at
    /// random, saved and loaded, solved, and asked for its presets, keys
    /// and preferences.
    #[test]
    fn every_puzzle_plays_through_the_front_end() {
        for name in names() {
            let who = String::from_utf8_lossy(name).into_owned();
            unsafe {
                let (fe, ncolours, w, h) = started(name, None);
                let me = (*fe).me;
                let g = (*fe).game;
                (*fe).set_viewport(0, 0, w, h, false);
                midend::midend_force_redraw(me);
                assert!((*fe).take_events() & EV_DRAWN != 0, "{who}: a forced redraw drew nothing");
                let full_ops = check_buffer(&(*fe).buf, ncolours, &who);
                let full_len = (*fe).buf.len();
                assert!(full_ops > 0, "{who}: nothing drawn");
                (*fe).clear_buffer();

                // Through a viewport on the top left sixteenth, no more
                // is drawn than for the whole board.
                (*fe).set_viewport(0, 0, w / 4, h / 4, true);
                midend::midend_force_redraw(me);
                (*fe).take_events();
                check_buffer(&(*fe).buf, ncolours, &who);
                assert!((*fe).buf.len() <= full_len, "{who}: more drawn through a small viewport");
                (*fe).clear_buffer();
                (*fe).set_viewport(0, 0, w, h, false);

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
                        midend::midend_process_key(me, x, y, b);
                        if rng.upto(2) != 0 {
                            let (dx, dy) = (rng.upto(w), rng.upto(h));
                            midend::midend_process_key(me, dx, dy, b + (ffi::LEFT_DRAG - ffi::LEFT_BUTTON));
                        }
                        midend::midend_process_key(me, x, y, b + (ffi::LEFT_RELEASE - ffi::LEFT_BUTTON));
                    } else if r < 8 {
                        midend::midend_process_key(me, 0, 0, keys[rng.upto(11) as usize]);
                    } else {
                        // The mid-end's own undo and redo keys.
                        let undo = ffi::CURSOR_SELECT2 + 5;
                        midend::midend_process_key(me, 0, 0, if r < 9 { undo } else { undo + 1 });
                    }
                    for _ in 0..3 {
                        if (*fe).timer_active {
                            midend::midend_timer(me, 0.05);
                        }
                    }
                    check_buffer(&(*fe).buf, ncolours, &who);
                    (*fe).clear_buffer();
                    (*fe).take_events();
                }

                let save = serialise(fe);
                assert!(!save.is_empty(), "{who}: empty save");
                let again = Frontend::create();
                if let Err(e) = start_from_save(again, &save, None) {
                    panic!("{who}: reload: {}", text(e));
                }
                assert!(save == serialise(again), "{who}: a save read back is written differently");
                assert!(identify(&save) == Ok(g), "{who}: its save is not known for its own");
                free(again);

                if (*g).can_solve {
                    midend::midend_solve(me);
                    for _ in 0..100 {
                        if (*fe).timer_active {
                            midend::midend_timer(me, 0.1);
                        }
                    }
                    check_buffer(&(*fe).buf, ncolours, &who);
                    (*fe).clear_buffer();
                }

                let presets = presets_text(fe);
                let with_params = presets
                    .split(|&c| c == RS)
                    .filter(|r| r.split(|&c| c == US).nth(2).is_some_and(|p| !p.is_empty()));
                assert!(with_params.count() > 0 || !(*g).can_configure, "{who}: no presets");

                let keys = keys_text(fe);
                assert!(keys.first().is_some_and(|c| (b'0'..=b'4').contains(c)), "{who}: keys {keys:?}");

                let prefs = save_prefs(fe);
                assert!(load_prefs(fe, &prefs).is_null(), "{who}: its preferences are not read back");
                assert!(flags(fe) & !127 == 0);
                free(fe);
            }
        }
    }

    /// Words drawn for a whole board, and through a phone-sized window
    /// on the middle of it.
    #[test]
    fn a_viewport_saves_most_of_the_drawing_of_a_large_board() {
        unsafe {
            let fe = Frontend::create();
            start_from_id(fe, b"net", Some(b"40x40w#viewport"), None).unwrap();
            let (w, h) = size(fe, 6000, 6000);
            (*fe).set_viewport(0, 0, w, h, false);
            midend::midend_force_redraw((*fe).me);
            let full = (*fe).buf.len();
            (*fe).clear_buffer();
            (*fe).set_viewport(w / 3, h / 3, 1080, 1920, true);
            midend::midend_force_redraw((*fe).me);
            let seen = (*fe).buf.len();
            assert!(seen > 0 && seen * 4 < full, "{seen} of {full} words");
            free(fe);
        }
    }

    #[test]
    fn text_is_packed_into_words_and_dropped_off_screen() {
        unsafe {
            let fe = Frontend::create();
            let mut dr = drawing { api: core::ptr::null(), handle: fe as *mut c_void };
            draw_text(&mut dr, 10, 20, 1, 12, 0x101, 3, c"Hello".as_ptr());
            let mut want = vec![OP_TEXT, 10, 20, 1, 12, 0x101, 3, 5];
            want.push(i32::from_ne_bytes(*b"Hell"));
            want.push(i32::from_ne_bytes([b'o', 0, 0, 0]));
            assert_eq!((*fe).buf, want);
            draw_text(&mut dr, 0, 0, 1, 12, 0, 3, c"".as_ptr());
            assert_eq!((*fe).buf.len(), want.len() + 8);
            (*fe).clear_buffer();

            (*fe).set_viewport(1000, 1000, 100, 100, true);
            draw_text(&mut dr, 10, 20, 1, 12, 0x101, 3, c"Hello".as_ptr());
            draw_rect(&mut dr, 0, 0, 999, 999, 1);
            draw_thick_circle(&mut dr, 2.0, 500.0, 500.0, 100.0, 1, 2);
            // A clip that is off screen takes what is drawn in it away
            // too, wherever that is, and its unclip.
            clip(&mut dr, 0, 0, 10, 10);
            draw_rect(&mut dr, 1050, 1050, 5, 5, 1);
            unclip(&mut dr);
            assert!((*fe).buf.is_empty(), "{:?}", (*fe).buf);
            draw_rect(&mut dr, 1050, 1050, 5, 5, 1);
            draw_thick_line(&mut dr, 1.5, 0.0, 0.0, 2000.0, 2000.0, 2);
            assert_eq!((&(*fe).buf)[..6], [OP_RECT, 1050, 1050, 5, 5, 1]);
            assert_eq!((&(*fe).buf)[6..9], [OP_LINE, 2, 1.5f32.to_bits() as i32]);
            assert_eq!((*fe).buf.len(), 13);
            free(fe);
        }
    }

    #[test]
    fn events_are_reported_once() {
        unsafe {
            let (fe, _, _, _) = started(b"mines", Some(b"9x9n10#events"));
            let me = (*fe).me;
            midend::midend_force_redraw(me);
            let ev = (*fe).take_events();
            assert!(ev & EV_DRAWN != 0 && ev & EV_STATUS_CHANGED != 0, "{ev}");
            assert_eq!((*fe).take_events(), 0);
            assert!(!(*fe).status().is_empty());
            // The first click starts the clock.
            midend::midend_process_key(me, 100, 100, ffi::LEFT_BUTTON);
            midend::midend_process_key(me, 100, 100, ffi::LEFT_RELEASE);
            let ev = (*fe).take_events();
            assert!(ev & EV_TIMER_ON != 0 && ev & EV_STATE_CHANGED != 0, "{ev}");
            assert!(flags(fe) & 64 != 0 && flags(fe) & 1 != 0);
            timer_tick(fe);
            free(fe);
        }
    }

    #[test]
    fn the_background_and_the_flash_are_the_apps_to_choose() {
        unsafe {
            let (fe, _, _, _) = started(b"fifteen", Some(b"4x4#bg"));
            (*fe).bg = [0.25, 0.5, 0.75];
            let mut n = 0;
            let colours = midend::midend_colours((*fe).me, &mut n);
            assert_eq!(core::slice::from_raw_parts(colours, 3), [0.25, 0.5, 0.75]);
            sys::free(colours as *mut c_void);
            let mut out = [0f32; 3];
            frontend_default_colour(null_mut(), out.as_mut_ptr());
            assert_eq!(out, [0.8; 3]);
            assert_eq!(allow_flash(fe as *mut frontend), 1);
            (*fe).flash_allowed = false;
            assert_eq!(allow_flash(fe as *mut frontend), 0);
            free(fe);
        }
    }

    #[test]
    fn presets_boxes_and_keys_are_written_as_records() {
        unsafe {
            let (fe, _, _, _) = started(b"solo", Some(b"3x3#records"));
            let presets = String::from_utf8(presets_text(fe)).unwrap();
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

            let settings = String::from_utf8(config_text(fe, CFG_SETTINGS)).unwrap();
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
            let full = midend::midend_get_current_params((*fe).me, 1);
            assert_eq!(
                set_config(fe, CFG_SETTINGS, &values).unwrap().unwrap(),
                CStr::from_ptr(full).to_bytes()
            );
            sys::free(full as *mut c_void);
            values[0] = Some(b"1".to_vec());
            let refused = set_config(fe, CFG_SETTINGS, &values).unwrap_err();
            assert!(!text(refused).is_empty());

            // A seed alone is completed with the parameters; a whole ID is kept.
            let id = set_config(fe, CFG_SEED, &[Some(b"abc".to_vec())]).unwrap().unwrap();
            assert!(id.ends_with(b"#abc") && id.len() > 4, "{}", String::from_utf8_lossy(&id));
            let id = set_config(fe, CFG_SEED, &[Some(b"2x2#abc".to_vec())]).unwrap().unwrap();
            assert_eq!(id, b"2x2#abc");
            assert!(set_config(fe, CFG_DESC, &[Some(b"nonsense".to_vec())]).is_err());

            let prefs = String::from_utf8(config_text(fe, CFG_PREFS)).unwrap();
            let pref = prefs.split('\x1e').nth(1).unwrap();
            assert!(!pref.split('\x1f').nth(2).unwrap().is_empty(), "{pref:?}");
            assert_eq!(set_config(fe, CFG_PREFS, &[None]), Ok(None));

            let keys = String::from_utf8(keys_text(fe)).unwrap();
            let mut records = keys.split('\x1e');
            assert!(records.next().unwrap().parse::<u32>().unwrap() <= 4);
            let key: Vec<&str> = records.next().unwrap().split('\x1f').collect();
            assert_eq!(key.len(), 3, "{key:?}");
            assert!(key[0].parse::<i32>().is_ok() && ["0", "1"].contains(&key[2]));
            free(fe);
        }

        assert_eq!(validate(b"net", Some(b"7x7w")).unwrap(), b"7x7w");
        assert!(validate(b"net", Some(b"")).is_ok());
        assert!(validate(b"net", Some(b"1x1")).is_err());
        assert_eq!(text(validate(b"nosuch", None).unwrap_err()), "Unknown puzzle");
        assert_eq!(leading_int(b" -12x"), -12);
        assert_eq!(leading_int(b"+7"), 7);
        assert_eq!(leading_int(b"x"), 0);
    }

    #[test]
    fn a_save_of_no_known_puzzle_is_refused() {
        assert!(identify(b"not a save").is_err());
        unsafe {
            let fe = Frontend::create();
            assert!(start_from_save(fe, b"not a save", None).is_err());
            free(fe);
            let fe = Frontend::create();
            assert_eq!(text(start_from_id(fe, b"nosuch", None, None).unwrap_err()), "Unknown puzzle");
            free(fe);
            let fe = Frontend::create();
            assert!(start_from_id(fe, b"net", Some(b"0x0"), None).is_err());
            free(fe);
        }
    }

    /// The owned `Game` is what the bridge and the generator use: it
    /// must do what the functions it wraps do.
    #[test]
    fn a_game_does_what_its_front_end_does() {
        assert_eq!(Game::new(b"nosuch", None, None).err(), Some(c"Unknown puzzle"));
        assert!(Game::new(b"net", Some(b"0x0"), None).is_err());
        assert!(Game::load(b"not a save", None).is_err());
        assert!(identified(b"not a save").is_err());
        assert_eq!(validated(b"nosuch", None), Err(c"Unknown puzzle"));

        let mut game = Game::new(b"net", Some(b"5x5#game"), None).unwrap();
        assert_eq!(game.name(), c"net");
        assert_eq!(game.params(false), b"5x5");
        assert_eq!(validated(b"net", Some(b"5x5")).unwrap(), game.params(true));
        game.set_background(0x808080);
        let ncolours = game.colours().len() / 3;
        assert!(ncolours > 0);
        let [w, h, tile] = game.size(600, 600);
        assert!(w > 0 && w <= 600 && h > 0 && h <= 600 && tile > 0);
        game.redraw(true);
        let ops = game.take_draw(|buf| check_buffer(buf, ncolours as i32, "net")).unwrap();
        assert!(ops > 0);
        assert!(game.take_draw(|_| ()).is_none(), "the drawing is taken once");
        assert_eq!(game.completed(), 0);
        assert!(!game.keys().is_empty() || game.key_label(crate::ffi::CURSOR_SELECT).is_some());
        assert_eq!(game.key_label(0), None);

        // A save comes back as the same game, by way of the number the
        // JVM would hold.
        let save = game.serialise();
        assert_eq!(identified(&save), Ok(c"net"));
        let id = game.game_id();
        let again = Handle(Game::load(&save, None).unwrap().into_handle());
        assert_eq!(again.game().game_id(), id);
        let again = Handle(game.into_handle());
        let mut lent = again.game();
        assert_eq!(lent.game_id(), id);
        assert!(lent.solve().is_ok());
        lent.redraw(false);
        assert!(lent.completed() > 0);
        let Lent(game) = lent;
        Handle(core::mem::ManuallyDrop::into_inner(game).into_handle()).destroy();

        // The generator's three ways in.
        let made = Game::generate(b"net", Recipe::Params(Some(b"3x3"))).unwrap();
        assert_eq!(made.params(false), b"3x3");
        let seeded = Game::generate(b"net", Recipe::Seed(b"3x3#abc")).unwrap();
        assert_eq!(seeded.seed().as_deref(), Some(&b"3x3#abc"[..]));
        let desc = seeded.game_id().unwrap();
        let described = Game::generate(b"net", Recipe::Desc(&desc)).unwrap();
        assert_eq!(described.game_id(), Some(desc));
        assert_eq!(
            Game::generate(b"nosuch", Recipe::Params(None)).err(),
            Some(c"Puzzle name not recognised")
        );
        assert!(Game::generate(b"net", Recipe::Params(Some(b"0x0"))).is_err());
    }
}
