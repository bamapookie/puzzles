//! `midend.c`: what sits between a front end and a puzzle. It keeps the
//! list of positions a game has been through, so that moves can be
//! undone and redone; turns keys and clicks into moves; times the
//! animations and flashes; reads and writes game IDs, saved games and
//! preferences; and works out how large to draw.
//!
//! This follows the C function for function, and is called by the same
//! names, so the front end (still C) needs no change. A puzzle is used
//! through its table of functions (`ffi::game`), exactly as the C used
//! it: the mid-end holds its parameters, states and so on as the opaque
//! pointers those functions deal in, and frees them through the table.
//!
//! A puzzle calls back in here while the mid-end is in the middle of
//! calling it (the status bar during a redraw, Mines replacing the
//! description at the first click). So the mid-end is always reached
//! through a raw pointer, and no reference to the whole of it is ever
//! held across a call out.

// This module is still in C's shape: nearly every function is an `unsafe
// fn` over raw pointers, whose whole body would sit in one `unsafe`
// block and say no more for it.
#![allow(unsafe_op_in_unsafe_fn)]
// A borrow of part of the mid-end through the raw pointer is written out
// wherever one is made, so that each can be seen to end before the next
// call out.
#![allow(clippy::needless_borrow)]

use crate::drawing::{self, Host, HostCell};
use crate::ffi::{self, config_item, drawing as Drawing, frontend, game, game_drawstate, game_params};
use crate::ffi::{game_state, game_ui, key_label};
use crate::misc;
use crate::random::RandomState;
use crate::sys;
use crate::util;
use alloc::boxed::Box;
use alloc::format;
use alloc::vec;
use alloc::vec::Vec;
use core::ffi::{c_char, c_int, c_void, CStr};
use core::ptr::{null, null_mut};

/// What made a state: the start of a game, a move, Solve, or Restart.
const NEWGAME: c_int = 0;
const MOVE: c_int = 1;
const SOLVE: c_int = 2;
const RESTART: c_int = 3;

/// A state that was not reached by an ordinary move.
fn special(movetype: c_int) -> bool {
    movetype != MOVE
}

// What `midend_process_key` answers, least first.
const PKR_QUIT: c_int = 0;
const PKR_SOME_EFFECT: c_int = 1;
const PKR_NO_EFFECT: c_int = 2;
const PKR_UNUSED: c_int = 3;

// Keys that are not keys: what a front end sends for its menu items.
const UI_LOWER_BOUND: c_int = ffi::CURSOR_SELECT2 + 1;
const UI_QUIT: c_int = UI_LOWER_BOUND + 1;
const UI_NEWGAME: c_int = UI_LOWER_BOUND + 2;
const UI_SOLVE: c_int = UI_LOWER_BOUND + 3;
const UI_UNDO: c_int = UI_LOWER_BOUND + 4;
const UI_REDO: c_int = UI_LOWER_BOUND + 5;
const UI_UPPER_BOUND: c_int = UI_LOWER_BOUND + 6;

/// The least time the flash at the end of a game takes when the app has
/// asked for endings that can be seen: a shorter one is slowed down to
/// this, never repeated, so nothing blinks faster than it did.
const SHORTEST_ENDING: f32 = 1.0;

// The kinds of configuration `midend_get_config` gives.
const CFG_SETTINGS: c_int = 0;
const CFG_SEED: c_int = 1;
const CFG_DESC: c_int = 2;
const CFG_PREFS: c_int = 3;

// What `midend_game_id_int` takes a string with no separator to be.
const DEF_PARAMS: c_int = 0;
const DEF_SEED: c_int = 1;
const DEF_DESC: c_int = 2;

fn is_mouse_down(m: c_int) -> bool {
    (ffi::LEFT_BUTTON..=ffi::RIGHT_BUTTON).contains(&m)
}

fn is_mouse_drag(m: c_int) -> bool {
    (ffi::LEFT_DRAG..=ffi::RIGHT_DRAG).contains(&m)
}

fn is_mouse_release(m: c_int) -> bool {
    (ffi::LEFT_RELEASE..=ffi::RIGHT_RELEASE).contains(&m)
}

/// The key without Ctrl, Shift or the keypad mark, as an unsigned
/// number the way the C compares it.
fn strip_modifiers(m: c_int) -> u32 {
    m as u32 & !(ffi::MOD_MASK as u32)
}

const SERIALISE_MAGIC: &[u8] = b"Simon Tatham's Portable Puzzle Collection";
const SERIALISE_VERSION: &[u8] = b"1";

/// One position of the game, with the move that led to it.
struct StateEntry {
    state: *mut game_state,
    /// The move as text, from the C heap; null for the first state.
    movestr: *mut c_char,
    movetype: c_int,
}

/// What the next new game is to be made from.
#[derive(Clone, Copy, PartialEq, Eq)]
enum GenMode {
    Seed,
    Desc,
    Nothing,
}

/// An entry of the menu of presets, as the front end reads it.
#[repr(C)]
pub struct PresetMenuEntry {
    pub title: *mut c_char,
    /// The preset, or null if this entry is a submenu.
    pub params: *mut game_params,
    pub submenu: *mut PresetMenu,
    /// A number the mid-end gives every entry, submenus included.
    pub id: c_int,
}

/// A menu of presets, as the front end reads it.
#[repr(C)]
pub struct PresetMenu {
    pub n_entries: c_int,
    pub entries_size: c_int,
    pub entries: *mut PresetMenuEntry,
}

type WriteFn = unsafe extern "C" fn(*mut c_void, *const c_void, c_int);
type ReadFn = unsafe extern "C" fn(*mut c_void, *mut c_void, c_int) -> bool;

/// The mid-end of one game in play.
pub struct Midend {
    /// The front end. The puzzles are handed the address of this field
    /// as their `frontend *` (see `drawing::frontend_default_colour`).
    host: HostCell,
    /// Whether the host is the mid-end's to free.
    host_owned: bool,
    random: RandomState,
    ourgame: *const game,

    preset_menu: *mut PresetMenu,
    /// The parameters of each preset as text, by the entry's number;
    /// null for a submenu.
    encoded_presets: Vec<*mut c_char>,

    /// The description shown to the player, and, if not null, another
    /// to rebuild the first state from when a saved game is loaded.
    /// Only Mines has the second: after the first click its public
    /// description shows squares already open, which is not how the
    /// game began.
    desc: *mut c_char,
    privdesc: *mut c_char,
    seedstr: *mut c_char,
    aux_info: *mut c_char,
    genmode: GenMode,

    states: Vec<StateEntry>,
    /// How many of the states are in the past or present: the current
    /// one is `states[statepos - 1]`.
    statepos: c_int,

    /// The game before the last New Game, and the one an undo of that
    /// came back from, each as a save file; empty when there is none.
    newgame_undo: Vec<u8>,
    newgame_redo: Vec<u8>,
    newgame_can_store_undo: bool,

    /// The parameters for the next game, and those of this one.
    params: *mut game_params,
    curparams: *mut game_params,
    drawstate: *mut game_drawstate,
    first_draw: bool,
    ui: *mut game_ui,

    /// The state being animated away from, while a move is shown.
    oldstate: *mut game_state,
    anim_time: f32,
    anim_pos: f32,
    flash_time: f32,
    flash_pos: f32,
    /// How many times slower than the puzzle meant the present flash is
    /// being played (see `long_endings`).
    flash_slow: f32,
    /// Whether a flash shorter than `SHORTEST_ENDING` is slowed down to
    /// last that long, so that it is not missed. Only the app asks for it
    /// (`ffi::APP_EXTRAS_ON`); the original plays every flash as it comes.
    long_endings: bool,
    /// Whether the app has asked for its own look (`ffi::APP_LOOK`).
    look: bool,
    /// The celebration being shown over the finished board, if any (see
    /// `celebrate`), how long it runs and how far through it is. Once
    /// through, its last frame stays until a key or a touch.
    party: Option<&'static crate::celebrate::Scene>,
    party_time: f32,
    party_pos: f32,
    /// Whether the board still has a celebration drawn on it that is
    /// over, and so must be drawn again from nothing.
    party_left: bool,
    dir: c_int,

    timing: bool,
    elapsed: f32,
    laststatus: *mut c_char,

    drawing: *mut Drawing,

    pressed_mouse_button: c_int,

    /// The puzzle's preferences as a preferences file, to give to each
    /// new `game_ui`.
    be_prefs: Vec<u8>,

    preferred_tilesize: c_int,
    /// The device pixel ratio the preferred tile size was chosen at.
    /// (The C keeps this in an `int`, which is wrong for any ratio that
    /// is not a whole number, and divides by zero for one below 1; see
    /// `docs/UPSTREAM_BUGS.md`.)
    preferred_tilesize_dpr: f64,
    tilesize: c_int,
    winwidth: c_int,
    winheight: c_int,

    game_id_change_notify_function: Option<unsafe extern "C" fn(*mut c_void)>,
    game_id_change_notify_ctx: *mut c_void,

    one_key_shortcuts: bool,
}

// ----------------------------------------------------------------------
// Small things.

/// The bytes of a C string.
unsafe fn cbytes<'a>(p: *const c_char) -> &'a [u8] {
    CStr::from_ptr(p).to_bytes()
}

/// Frees what a string slot holds and puts `new` there.
unsafe fn replace(slot: *mut *mut c_char, new: *mut c_char) {
    let old = *slot;
    *slot = new;
    sys::free(old as *mut c_void);
}

/// Bytes with a zero after them, for a puzzle to read as a C string.
fn terminated(bytes: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(bytes.len() + 1);
    v.extend_from_slice(bytes);
    v.push(0);
    v
}

fn message(text: Option<&'static CStr>) -> *const c_char {
    text.map_or(null(), |t| t.as_ptr())
}

unsafe fn g<'a>(me: *mut Midend) -> &'a game {
    &*(*me).ourgame
}

unsafe fn nstates(me: *mut Midend) -> c_int {
    (&(*me).states).len() as c_int
}

unsafe fn state_at(me: *mut Midend, i: c_int) -> *mut game_state {
    (&(*me).states)[i as usize].state
}

unsafe fn movetype_at(me: *mut Midend, i: c_int) -> c_int {
    (&(*me).states)[i as usize].movetype
}

/// The state the game is in now.
unsafe fn current(me: *mut Midend) -> *mut game_state {
    state_at(me, (*me).statepos - 1)
}

unsafe fn notify_id_change(me: *mut Midend) {
    if let Some(f) = (*me).game_id_change_notify_function {
        f((*me).game_id_change_notify_ctx);
    }
}

/// The value of the environment variable named after the game, in
/// capitals and without spaces, with `suffix` after it.
unsafe fn game_env<'a>(me: *mut Midend, suffix: &str) -> Option<&'a [u8]> {
    let mut name: Vec<u8> = cbytes(g(me).name).to_vec();
    name.extend_from_slice(suffix.as_bytes());
    name.retain(|c| !matches!(c, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r'));
    name.make_ascii_uppercase();
    name.push(0);
    let e = sys::getenv(name.as_ptr() as *const c_char);
    if e.is_null() {
        None
    } else {
        Some(cbytes(e))
    }
}

/// The parameters as text, which must be printable ASCII without the
/// two characters that end them in a game ID.
unsafe fn encode_params(me: *mut Midend, params: *const game_params, full: bool) -> *mut c_char {
    let encoded = (g(me).encode_params.unwrap())(params, full);
    for &c in cbytes(encoded) {
        assert!((32..127).contains(&c) && c != b'#' && c != b':');
    }
    encoded
}

/// Text on its way into a save file must be printable ASCII.
fn assert_printable_ascii(s: &[u8]) {
    for &c in s {
        assert!((32..127).contains(&c));
    }
}

// ----------------------------------------------------------------------
// Making and freeing.

/// Goes back to the puzzle's own tile size, or the one the environment
/// gives (`NET_TILESIZE=15`).
///
/// # Safety
/// `me` must be a live mid-end, here and in every function below.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_reset_tilesize(me: *mut Midend) {
    (*me).preferred_tilesize = g(me).preferred_tilesize;
    (*me).preferred_tilesize_dpr = 1.0;
    if let Some(e) = game_env(me, "_TILESIZE") {
        if let Some((ts, _)) = util::scan_int(e) {
            if ts > 0 {
                (*me).preferred_tilesize = ts;
            }
        }
    }
}

/// A mid-end for a front end written in C, as `midend_new` in
/// `puzzles.h`: for the tests.
///
/// # Safety
/// `ourgame` and `drapi` must outlive the mid-end. `drapi` may be null,
/// for a mid-end that only makes games and never draws them.
#[cfg(test)]
#[no_mangle]
pub unsafe extern "C" fn midend_new(
    fe: *mut frontend,
    ourgame: *const game,
    drapi: *const crate::chost::DrawingApi,
    drhandle: *mut c_void,
) -> *mut Midend {
    let host: Box<dyn Host> = Box::new(crate::chost::CHost::new(fe, drapi, drhandle));
    let me = midend_create(Box::into_raw(host), ourgame, !drapi.is_null());
    (*me).host_owned = true;
    me
}

/// A mid-end for puzzle `ourgame`, shown by `host`. Without `draws` it
/// has no drawing, and can only make games.
///
/// # Safety
/// `ourgame` and `host` must outlive the mid-end, and `host` must not be
/// in use by anything else while a call on the mid-end runs.
pub unsafe fn midend_create(host: HostCell, ourgame: *const game, draws: bool) -> *mut Midend {
    let mut randseed: *mut c_void = null_mut();
    let mut randseedsize: c_int = 0;
    ffi::get_random_seed(&mut randseed, &mut randseedsize);
    let random = RandomState::new(core::slice::from_raw_parts(randseed as *const u8, randseedsize as usize));

    let me = Box::into_raw(Box::new(Midend {
        host,
        host_owned: false,
        random,
        ourgame,
        preset_menu: null_mut(),
        encoded_presets: Vec::new(),
        desc: null_mut(),
        privdesc: null_mut(),
        seedstr: null_mut(),
        aux_info: null_mut(),
        genmode: GenMode::Nothing,
        states: Vec::new(),
        statepos: 0,
        newgame_undo: Vec::new(),
        newgame_redo: Vec::new(),
        newgame_can_store_undo: false,
        params: ((*ourgame).default_params.unwrap())(),
        curparams: null_mut(),
        drawstate: null_mut(),
        first_draw: true,
        ui: null_mut(),
        oldstate: null_mut(),
        anim_time: 0.0,
        anim_pos: 0.0,
        flash_time: 0.0,
        flash_pos: 0.0,
        flash_slow: 1.0,
        long_endings: false,
        look: false,
        party: None,
        party_time: 0.0,
        party_pos: 0.0,
        party_left: false,
        dir: 0,
        timing: false,
        elapsed: 0.0,
        laststatus: null_mut(),
        drawing: null_mut(),
        pressed_mouse_button: 0,
        be_prefs: Vec::new(),
        preferred_tilesize: 0,
        preferred_tilesize_dpr: 1.0,
        tilesize: 0,
        winwidth: 0,
        winheight: 0,
        game_id_change_notify_function: None,
        game_id_change_notify_ctx: null_mut(),
        one_key_shortcuts: true,
    }));

    // The environment may change the default settings: `NET_DEFAULT=25x25w`.
    if let Some(e) = game_env(me, "_DEFAULT") {
        (g(me).decode_params.unwrap())((*me).params, e.as_ptr() as *const c_char);
    }
    if draws {
        (*me).drawing = drawing::drawing_new(host, me);
    }
    midend_reset_tilesize(me);
    sys::free(randseed);
    me
}

#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_which_game(me: *mut Midend) -> *const game {
    (*me).ourgame
}

/// Forgets the moves that had been undone.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_purge_states(me: *mut Midend) {
    while nstates(me) > (*me).statepos {
        let entry = (&mut (*me).states).pop().unwrap();
        (g(me).free_game.unwrap())(entry.state);
        sys::free(entry.movestr as *mut c_void);
    }
    (&mut (*me).newgame_redo).clear();
    drawing::purging_states((*me).drawing);
}

unsafe fn midend_free_game(me: *mut Midend) {
    while let Some(entry) = (&mut (*me).states).pop() {
        (g(me).free_game.unwrap())(entry.state);
        sys::free(entry.movestr as *mut c_void);
    }
    if !(*me).drawstate.is_null() {
        (g(me).free_drawstate.unwrap())((*me).drawing, (*me).drawstate);
        (*me).drawstate = null_mut();
    }
}

unsafe fn midend_free_preset_menu(me: *mut Midend, menu: *mut PresetMenu) {
    if menu.is_null() {
        return;
    }
    for i in 0..(*menu).n_entries as usize {
        let entry = (*menu).entries.add(i);
        sys::free((*entry).title as *mut c_void);
        if !(*entry).params.is_null() {
            (g(me).free_params.unwrap())((*entry).params);
        }
        midend_free_preset_menu(me, (*entry).submenu);
    }
    sys::free((*menu).entries as *mut c_void);
    sys::free(menu as *mut c_void);
}

/// # Safety
/// `me` must be a live mid-end, and is not to be used again.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_free(me: *mut Midend) {
    midend_free_game(me);
    for &p in &(*me).encoded_presets {
        sys::free(p as *mut c_void);
    }
    if !(*me).drawing.is_null() {
        drawing::drawing_free((*me).drawing);
    }
    sys::free((*me).desc as *mut c_void);
    sys::free((*me).privdesc as *mut c_void);
    sys::free((*me).seedstr as *mut c_void);
    sys::free((*me).aux_info as *mut c_void);
    (g(me).free_params.unwrap())((*me).params);
    midend_free_preset_menu(me, (*me).preset_menu);
    if !(*me).ui.is_null() {
        (g(me).free_ui.unwrap())((*me).ui);
    }
    if !(*me).curparams.is_null() {
        (g(me).free_params.unwrap())((*me).curparams);
    }
    if !(*me).oldstate.is_null() {
        (g(me).free_game.unwrap())((*me).oldstate);
    }
    sys::free((*me).laststatus as *mut c_void);
    let me = Box::from_raw(me);
    if me.host_owned {
        drop(Box::from_raw(me.host));
    }
}

// ----------------------------------------------------------------------
// Sizes.

/// Puzzles whose plain lines stay a pixel wide in the app's look: a
/// heavier line would reach into the squares next to the one being
/// drawn, and be cut off when those are drawn again.
const PLAIN_LINES: &[&str] = &["Flip", "Netslide", "Tents"];

/// A plain line in the app's look is the tile size divided by this, and
/// never under a pixel.
const LINE_WEIGHT: f32 = 16.0;

/// Tells the drawing whether the app's look is wanted (`ffi::APP_LOOK`)
/// and how heavy lines are at the present tile size. Returns whether the look changed.
unsafe fn midend_apply_look(me: *mut Midend) -> bool {
    if (*me).drawing.is_null() {
        return false;
    }
    let name = CStr::from_ptr(g(me).name).to_bytes();
    let hair = if PLAIN_LINES.iter().any(|n| n.as_bytes() == name) {
        1.0
    } else {
        (*me).tilesize as f32 / LINE_WEIGHT
    };
    drawing::drawing_set_look((*me).drawing, (*me).look, hair)
}

unsafe fn midend_size_new_drawstate(me: *mut Midend) {
    // Nothing to do until a tile size has been worked out.
    if (*me).tilesize > 0 {
        midend_apply_look(me);
        (g(me).compute_size.unwrap())(
            (*me).params,
            (*me).tilesize,
            (*me).ui,
            &mut (*me).winwidth,
            &mut (*me).winheight,
        );
        (g(me).set_size.unwrap())((*me).drawing, (*me).drawstate, (*me).params, (*me).tilesize);
    }
}

/// The largest tile size at which a game of `params` is no more than
/// `x` by `y`, looked for between `min` (which must fit) and `max`
/// (which must not).
unsafe fn largest_fitting(
    me: *mut Midend,
    params: *const game_params,
    x: c_int,
    y: c_int,
    mut min: c_int,
    mut max: c_int,
) -> c_int {
    let (mut rx, mut ry) = (0, 0);
    while max - min > 1 {
        let mid = (max + min) / 2;
        (g(me).compute_size.unwrap())(params, mid, (*me).ui, &mut rx, &mut ry);
        if rx <= x && ry <= y {
            min = mid;
        } else {
            max = mid;
        }
    }
    min
}

/// A power of two too large a tile size for `params` to fit `x` by `y`.
unsafe fn too_large(me: *mut Midend, params: *const game_params, x: c_int, y: c_int) -> c_int {
    let (mut rx, mut ry) = (0, 0);
    let mut max: c_int = 1;
    loop {
        max = max.wrapping_mul(2);
        (g(me).compute_size.unwrap())(params, max, (*me).ui, &mut rx, &mut ry);
        if !(rx <= x && ry <= y) {
            return max;
        }
    }
}

/// The tile size that looks the same at another device pixel ratio.
/// There is no one right answer, since a puzzle's size is not simply
/// in proportion to its tile size; this is the mid-end's: the tile size
/// at which the default game, scaled by the change in ratio, still fits.
unsafe fn convert_tilesize(me: *mut Midend, old_tilesize: c_int, old_dpr: f64, new_dpr: f64) -> c_int {
    if new_dpr == old_dpr {
        return old_tilesize;
    }
    let defaults = (g(me).default_params.unwrap())();
    let (mut x, mut y) = (0, 0);
    (g(me).compute_size.unwrap())(defaults, old_tilesize, (*me).ui, &mut x, &mut y);
    x = (x as f64 * (new_dpr / old_dpr)) as c_int;
    y = (y as f64 * (new_dpr / old_dpr)) as c_int;
    let max = too_large(me, defaults, x, y);
    let min = largest_fitting(me, defaults, x, y, 1, max);
    (g(me).free_params.unwrap())(defaults);
    min
}

/// Fits the game into `*x` by `*y` and says what size it then is. With
/// `user_size` the largest tile size that fits is used, and remembered;
/// otherwise the tile size is at most the preferred one.
///
/// # Safety
/// `x` and `y` must point to the space available.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_size(
    me: *mut Midend,
    x: *mut c_int,
    y: *mut c_int,
    user_size: bool,
    device_pixel_ratio: f64,
) {
    // A drawstate cannot be given a size twice: make a new one.
    if !(*me).drawstate.is_null() && (*me).tilesize > 0 {
        (g(me).free_drawstate.unwrap())((*me).drawing, (*me).drawstate);
        (*me).drawstate = (g(me).new_drawstate.unwrap())((*me).drawing, state_at(me, 0));
        (*me).first_draw = true;
    }

    let max = if user_size {
        too_large(me, (*me).params, *x, *y)
    } else {
        convert_tilesize(me, (*me).preferred_tilesize, (*me).preferred_tilesize_dpr, device_pixel_ratio) + 1
    };
    (*me).tilesize = largest_fitting(me, (*me).params, *x, *y, 1, max);
    if user_size {
        // What the user asked for is what they prefer from now on.
        (*me).preferred_tilesize = (*me).tilesize;
        (*me).preferred_tilesize_dpr = device_pixel_ratio;
    }
    midend_size_new_drawstate(me);
    *x = (*me).winwidth;
    *y = (*me).winheight;
}

#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_tilesize(me: *mut Midend) -> c_int {
    (*me).tilesize
}

/// # Safety
/// `params` must be parameters of this mid-end's puzzle; they are copied.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_set_params(me: *mut Midend, params: *mut game_params) {
    (g(me).free_params.unwrap())((*me).params);
    (*me).params = (g(me).dup_params.unwrap())(params);
}

/// A copy of the parameters for the next game, for the caller to free.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_get_params(me: *mut Midend) -> *mut game_params {
    (g(me).dup_params.unwrap())((*me).params)
}

unsafe fn midend_set_timer(me: *mut Midend) {
    (*me).timing = g(me).is_timed && (g(me).timing_state.unwrap())(current(me), (*me).ui);
    let party = (*me).party.is_some() && (*me).party_pos < (*me).party_time;
    if (*me).timing || (*me).flash_time != 0.0 || (*me).anim_time != 0.0 || party {
        (*(*me).host).activate_timer();
    } else {
        (*(*me).host).deactivate_timer();
    }
}

/// Draws everything again from nothing.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_force_redraw(me: *mut Midend) {
    if !(*me).drawstate.is_null() {
        (g(me).free_drawstate.unwrap())((*me).drawing, (*me).drawstate);
    }
    (*me).drawstate = (g(me).new_drawstate.unwrap())((*me).drawing, state_at(me, 0));
    (*me).first_draw = true;
    midend_size_new_drawstate(me);
    midend_redraw(me);
}

// ----------------------------------------------------------------------
// New games, undo and redo.

/// The whole game as a save file.
unsafe fn serialised(me: *mut Midend) -> Vec<u8> {
    let mut buf = Vec::new();
    serialise(me, &mut |bytes| buf.extend_from_slice(bytes));
    buf
}

/// Starts a new game: from the description or seed a game ID has just
/// given, or else from a seed made up here.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_new_game(me: *mut Midend) {
    (&mut (*me).newgame_undo).clear();
    if (*me).newgame_can_store_undo {
        // Keep the game about to be left, so that New Game can be
        // undone. Not when there is no game yet, nor when a game ID or
        // new settings have already begun to replace it.
        midend_purge_states(me);
        (*me).newgame_undo = serialised(me);
    }

    midend_stop_anim(me);
    midend_free_game(me);
    assert!(nstates(me) == 0);

    if (*me).genmode == GenMode::Desc {
        (*me).genmode = GenMode::Nothing;
    } else {
        if (*me).genmode == GenMode::Seed {
            (*me).genmode = GenMode::Nothing;
        } else {
            // A new seed: fifteen digits, about 48 bits, and no zero
            // in front in case anyone takes it for a number.
            let mut newseed = [0u8; 15];
            newseed[0] = b'1' + (&mut (*me).random).upto(9) as u8;
            for digit in &mut newseed[1..] {
                *digit = b'0' + (&mut (*me).random).upto(10) as u8;
            }
            replace(&mut (*me).seedstr, sys::c_string(&newseed));

            if !(*me).curparams.is_null() {
                (g(me).free_params.unwrap())((*me).curparams);
            }
            (*me).curparams = (g(me).dup_params.unwrap())((*me).params);
        }

        replace(&mut (*me).desc, null_mut());
        replace(&mut (*me).privdesc, null_mut());
        replace(&mut (*me).aux_info, null_mut());

        let mut rs = RandomState::new(cbytes((*me).seedstr));
        // With no drawing, this mid-end is making games in bulk, and
        // the puzzle is told that nobody is waiting.
        let mut aux: *mut c_char = null_mut();
        let desc = (g(me).new_desc.unwrap())((*me).curparams, &mut rs, &mut aux, !(*me).drawing.is_null());
        (*me).aux_info = aux;
        (*me).desc = desc;
        assert_printable_ascii(cbytes(desc));
    }

    // The first state is made with `params`, not `curparams`, though
    // the second is the one that belongs to this game. The two may
    // differ only in what stops mattering once a game is generated,
    // and using the vaguer set shows up a puzzle that left something
    // which matters in play out of its short parameter string.
    let first = (g(me).new_game.unwrap())(me, (*me).params, (*me).desc);
    (&mut (*me).states).push(StateEntry { state: first, movestr: null_mut(), movetype: NEWGAME });

    // Try the solution that came with the game, to catch a generator
    // that has gone wrong.
    if g(me).can_solve && !(*me).aux_info.is_null() {
        let mut msg: *const c_char = null();
        let movestr = (g(me).solve.unwrap())(first, first, (*me).aux_info, &mut msg);
        assert!(!movestr.is_null() && msg.is_null());
        let s = (g(me).execute_move.unwrap())(first, movestr);
        assert!(!s.is_null());
        (g(me).free_game.unwrap())(s);
        sys::free(movestr as *mut c_void);
    }

    (*me).statepos = 1;
    (*me).drawstate = (g(me).new_drawstate.unwrap())((*me).drawing, state_at(me, 0));
    (*me).first_draw = true;
    midend_size_new_drawstate(me);
    (*me).elapsed = 0.0;
    (*me).flash_pos = 0.0;
    (*me).flash_time = 0.0;
    (*me).anim_pos = 0.0;
    (*me).anim_time = 0.0;
    if !(*me).ui.is_null() {
        (g(me).free_ui.unwrap())((*me).ui);
    }
    (*me).ui = (g(me).new_ui.unwrap())(state_at(me, 0));
    midend_apply_prefs(me, (*me).ui);
    midend_set_timer(me);
    (*me).pressed_mouse_button = 0;

    notify_id_change(me);

    (*me).newgame_can_store_undo = true;
    drawing::changed_state((*me).drawing, 0, 0);
}

/// Reads preferences from a file. (The Android port reads them into the
/// game in play, so that a change made in Settings takes effect.)
///
/// # Safety
/// `read` must fill the buffer it is given, or return false at the end.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_load_prefs(
    me: *mut Midend,
    read: ReadFn,
    rctx: *mut c_void,
) -> *const c_char {
    let ui = (*me).ui;
    message(midend_deserialise_prefs(me, ui, &mut |buf| {
        read(rctx, buf.as_mut_ptr() as *mut c_void, buf.len() as c_int)
    }))
}

/// Writes the preferences as a file.
///
/// # Safety
/// `write` must take the bytes it is given.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_save_prefs(me: *mut Midend, write: WriteFn, wctx: *mut c_void) {
    midend_serialise_prefs(me, null_mut(), &mut |bytes| {
        write(wctx, bytes.as_ptr() as *const c_void, bytes.len() as c_int)
    });
}

#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_can_undo(me: *mut Midend) -> bool {
    (*me).statepos > 1 || !(&(*me).newgame_undo).is_empty()
}

#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_can_redo(me: *mut Midend) -> bool {
    (*me).statepos < nstates(me) || !(&(*me).newgame_redo).is_empty()
}

/// Goes to the game before (or after) a New Game, kept as a save file
/// in `newgame_undo` (or `newgame_redo`), and keeps the game left
/// behind in the other, so that the step can be taken back.
///
/// Only if the parameters are the same in both games. The point is to
/// recover from pressing `n` by mistake, and a front end is not ready
/// for an undo key to change its menus or the size of its window.
unsafe fn cross_newgame(me: *mut Midend, undo: bool) -> bool {
    // The game being left, to come back to.
    let leaving = serialised(me);

    let saved = if undo { (*me).newgame_undo.clone() } else { (*me).newgame_redo.clone() };
    let mut pos = 0;
    let mut refused = false;
    let error = midend_deserialise_internal(
        me,
        &mut |buf| {
            if buf.len() > saved.len() - pos {
                return false;
            }
            buf.copy_from_slice(&saved[pos..pos + buf.len()]);
            pos += buf.len();
            true
        },
        Some(&mut |me, data| {
            for (ours, theirs) in [((*me).params, data.params), ((*me).curparams, data.cparams)] {
                let old = encode_params(me, ours, true);
                let new = encode_params(me, theirs, true);
                let same = cbytes(old) == cbytes(new);
                sys::free(old as *mut c_void);
                sys::free(new as *mut c_void);
                if !same {
                    refused = true;
                    return Some(c"Undoing this new-game operation would change params");
                }
            }
            None
        }),
    );
    if refused {
        return false;
    }
    // Nothing else can be wrong with a save file that never left here.
    assert!(error.is_none());

    // Loading has emptied both; the game just left goes in the other
    // one, so as not to arrive here again by going the same way.
    if undo {
        (*me).newgame_redo = leaving;
    } else {
        (*me).newgame_undo = leaving;
    }
    true
}

unsafe fn midend_undo(me: *mut Midend) -> bool {
    if (*me).statepos > 1 {
        let completed = (g(me).changed_state.unwrap())(
            (*me).ui,
            state_at(me, (*me).statepos - 1),
            state_at(me, (*me).statepos - 2),
        );
        if completed {
            (*(*me).host).completed();
        }
        (*me).statepos -= 1;
        (*me).dir = -1;
        let (undo, redo) = ((*me).statepos > 1, (*me).statepos < nstates(me));
        drawing::changed_state((*me).drawing, undo as c_int, redo as c_int);
        true
    } else if !(&(*me).newgame_undo).is_empty() {
        cross_newgame(me, true)
    } else {
        false
    }
}

unsafe fn midend_redo(me: *mut Midend) -> bool {
    if (*me).statepos < nstates(me) {
        let completed = (g(me).changed_state.unwrap())(
            (*me).ui,
            state_at(me, (*me).statepos - 1),
            state_at(me, (*me).statepos),
        );
        if completed {
            (*(*me).host).completed();
        }
        (*me).statepos += 1;
        (*me).dir = 1;
        let (undo, redo) = ((*me).statepos > 1, (*me).statepos < nstates(me));
        drawing::changed_state((*me).drawing, undo as c_int, redo as c_int);
        true
    } else if !(&(*me).newgame_redo).is_empty() {
        cross_newgame(me, false)
    } else {
        false
    }
}

/// Starts the celebration of the present game, if its puzzle has one.
unsafe fn midend_start_party(me: *mut Midend) -> bool {
    let Some(scene) = crate::celebrate::scene_for(CStr::from_ptr(g(me).name)) else { return false };
    if (*me).drawing.is_null() || (*me).drawstate.is_null() || (*me).tilesize == 0 {
        return false;
    }
    (*me).party = Some(scene);
    (*me).party_time = ((scene.length)(current(me))).max(0.1);
    (*me).party_pos = 0.0;
    true
}

/// Takes a celebration away, if one is showing: the board is drawn
/// afresh the next time it is drawn at all.
unsafe fn midend_end_party(me: *mut Midend) {
    if (*me).party.take().is_some() {
        (*me).party_left = true;
    }
}

/// Ends the animation of a move, and starts the flash that follows it
/// if the puzzle wants one. There is none when the later of the two
/// states is special: a Solve going forward, a Restart being undone.
unsafe fn midend_finish_move(me: *mut Midend) {
    let statepos = (*me).statepos;
    if (!(*me).oldstate.is_null() || statepos > 1)
        && (((*me).dir > 0 && !special(movetype_at(me, statepos - 1)))
            || ((*me).dir < 0 && statepos < nstates(me) && !special(movetype_at(me, statepos))))
        && (*(*me).host).allow_flash()
    {
        let (from, dir) = if (*me).oldstate.is_null() {
            (state_at(me, statepos - 2), 1)
        } else {
            ((*me).oldstate, (*me).dir)
        };
        let flashtime = (g(me).flash_length.unwrap())(from, state_at(me, statepos - 1), dir, (*me).ui);
        if flashtime > 0.0 {
            (*me).flash_pos = 0.0;
            (*me).flash_slow = if (*me).long_endings && flashtime < SHORTEST_ENDING {
                SHORTEST_ENDING / flashtime
            } else {
                1.0
            };
            (*me).flash_time = flashtime * (*me).flash_slow;
        }
        // The app's own: a game just finished by play is celebrated.
        let status = g(me).status.unwrap();
        let now = state_at(me, statepos - 1);
        let scene = crate::celebrate::scene_for(CStr::from_ptr(g(me).name));
        let also = scene.and_then(|s| s.also).is_some_and(|also| !also(from) && also(now));
        if (*me).long_endings && dir > 0 && ((status(from) <= 0 && status(now) > 0) || also) {
            midend_start_party(me);
        }
    }

    if !(*me).oldstate.is_null() {
        (g(me).free_game.unwrap())((*me).oldstate);
    }
    (*me).oldstate = null_mut();
    (*me).anim_pos = 0.0;
    (*me).anim_time = 0.0;
    (*me).dir = 0;

    midend_set_timer(me);
}

/// Cuts short any animation in progress.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_stop_anim(me: *mut Midend) {
    midend_end_party(me);
    if !(*me).oldstate.is_null() || (*me).anim_time != 0.0 {
        midend_finish_move(me);
        midend_redraw(me);
    }
}

/// Starts the game again, as one more move that can be undone.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_restart_game(me: *mut Midend) {
    assert!((*me).statepos >= 1);
    if (*me).statepos == 1 {
        return; // at the start already
    }

    // The game is made again from its public description, not copied
    // from the first state: in Mines that is the position after the
    // first click, so the player need not remember where it was. The
    // description belongs to this game, so it is read with this game's
    // parameters (`curparams`), not with those the next will have.
    let s = (g(me).new_game.unwrap())(me, (*me).curparams, (*me).desc);

    midend_stop_anim(me);
    midend_purge_states(me);
    let movestr = sys::c_string(cbytes((*me).desc));
    (&mut (*me).states).push(StateEntry { state: s, movestr, movetype: RESTART });
    (*me).statepos = nstates(me);
    let completed = (g(me).changed_state.unwrap())(
        (*me).ui,
        state_at(me, (*me).statepos - 2),
        state_at(me, (*me).statepos - 1),
    );
    if completed {
        (*(*me).host).completed();
    }
    let (undo, redo) = ((*me).statepos > 1, (*me).statepos < nstates(me));
    drawing::changed_state((*me).drawing, undo as c_int, redo as c_int);
    (*me).flash_pos = 0.0;
    (*me).flash_time = 0.0;
    midend_finish_move(me);
    midend_redraw(me);
    midend_set_timer(me);
}

// ----------------------------------------------------------------------
// Keys and clicks.

/// What a key the puzzle did not want means to the mid-end.
enum Shortcut {
    NewGame,
    Undo,
    Redo,
    Solve,
    Quit,
    None,
}

unsafe fn shortcut(me: *mut Midend, button: c_int) -> Shortcut {
    let letter = |lower: u8| {
        (*me).one_key_shortcuts && (button == lower as c_int || button == lower.to_ascii_uppercase() as c_int)
    };
    if letter(b'n') || button == 0x0E || button == UI_NEWGAME {
        Shortcut::NewGame
    } else if letter(b'u') || button == '*' as c_int || button == 0x1A || button == 0x1F || button == UI_UNDO
    {
        Shortcut::Undo
    } else if letter(b'r') || button == '#' as c_int || button == 0x12 || button == 0x19 || button == UI_REDO
    {
        Shortcut::Redo
    } else if (button == 0x13 || button == UI_SOLVE) && g(me).can_solve {
        Shortcut::Solve
    } else if letter(b'q') || button == 0x11 || button == UI_QUIT {
        Shortcut::Quit
    } else {
        Shortcut::None
    }
}

unsafe fn midend_really_process_key(me: *mut Midend, x: c_int, y: c_int, button: c_int) -> c_int {
    let oldstate = (g(me).dup_game.unwrap())(current(me));
    let (ret, animate, movetype) = key_effect(me, x, y, button);

    if !animate {
        (g(me).free_game.unwrap())(oldstate);
        return ret;
    }

    // Does the move want an animation? Not a Restart or an undone New
    // Game, and a Solve only if the puzzle says so.
    let movetype = movetype.unwrap_or_else(|| movetype_at(me, (*me).statepos - 1));
    let anim_time = if special(movetype) && !(movetype == SOLVE && g(me).flags & ffi::SOLVE_ANIMATES != 0) {
        0.0
    } else {
        (g(me).anim_length.unwrap())(oldstate, current(me), (*me).dir, (*me).ui)
    };

    (*me).oldstate = oldstate;
    if anim_time > 0.0 {
        (*me).anim_time = anim_time;
    } else {
        (*me).anim_time = 0.0;
        midend_finish_move(me);
    }
    (*me).anim_pos = 0.0;

    midend_redraw(me);
    midend_set_timer(me);
    ret
}

/// Gives a key to the puzzle, or failing that acts on it as a shortcut.
/// Returns what `midend_process_key` is to answer, whether the game has
/// moved to another state (which may want animating), and, for an
/// undo, the kind of move that was undone.
unsafe fn key_effect(me: *mut Midend, x: c_int, y: c_int, button: c_int) -> (c_int, bool, Option<c_int>) {
    let ui_update = core::ptr::addr_of_mut!(misc::MOVE_UI_UPDATE) as *mut c_char;
    let no_effect = core::ptr::addr_of_mut!(misc::MOVE_NO_EFFECT) as *mut c_char;
    let unused = core::ptr::addr_of_mut!(misc::MOVE_UNUSED) as *mut c_char;

    let mut movestr: *mut c_char = null_mut();
    if !(button > UI_LOWER_BOUND && button < UI_UPPER_BOUND) {
        // The app's own: it also means that endings should last.
        if button == ffi::APP_EXTRAS_ON || button == ffi::APP_EXTRAS_OFF {
            (*me).long_endings = button == ffi::APP_EXTRAS_ON;
        }
        // A puzzle that has no size yet is not shown any of the app's own
        // events: the original never gets an event that early, and a
        // puzzle may divide by its tile size before it looks at what the
        // event is (Loopy does).
        if (ffi::TAP..ffi::TAP + 16).contains(&button) && (*me).tilesize == 0 {
            return (PKR_UNUSED, false, None);
        }
        movestr = (g(me).interpret_move.unwrap())(current(me), (*me).ui, (*me).drawstate, x, y, button);
    }

    if movestr.is_null() || movestr == unused {
        match shortcut(me, button) {
            Shortcut::NewGame => {
                midend_new_game(me);
                midend_redraw(me);
                (PKR_SOME_EFFECT, false, None) // never animated
            }
            Shortcut::Undo => {
                midend_stop_anim(me);
                let movetype = movetype_at(me, (*me).statepos - 1);
                if !midend_undo(me) {
                    return (PKR_NO_EFFECT, false, None);
                }
                (PKR_SOME_EFFECT, true, Some(movetype))
            }
            Shortcut::Redo => {
                midend_stop_anim(me);
                if !midend_redo(me) {
                    return (PKR_NO_EFFECT, false, None);
                }
                (PKR_SOME_EFFECT, true, None)
            }
            Shortcut::Solve => {
                if !midend_solve(me).is_null() {
                    return (PKR_SOME_EFFECT, false, None);
                }
                (PKR_SOME_EFFECT, true, None)
            }
            Shortcut::Quit => (PKR_QUIT, false, None),
            Shortcut::None => (PKR_UNUSED, false, None),
        }
    } else if movestr == no_effect {
        (PKR_NO_EFFECT, false, None)
    } else if movestr == ui_update {
        // Only the `game_ui` changed: draw it.
        midend_redraw(me);
        midend_set_timer(me);
        (PKR_SOME_EFFECT, false, None)
    } else {
        assert_printable_ascii(cbytes(movestr));
        let s = (g(me).execute_move.unwrap())(current(me), movestr);
        assert!(!s.is_null());
        midend_stop_anim(me);
        midend_purge_states(me);
        (&mut (*me).states).push(StateEntry { state: s, movestr, movetype: MOVE });
        (*me).statepos = nstates(me);
        (*me).dir = 1;
        let completed = (g(me).changed_state.unwrap())(
            (*me).ui,
            state_at(me, (*me).statepos - 2),
            state_at(me, (*me).statepos - 1),
        );
        if completed {
            (*(*me).host).completed();
        }
        let (undo, redo) = ((*me).statepos > 1, (*me).statepos < nstates(me));
        drawing::changed_state((*me).drawing, undo as c_int, redo as c_int);
        (PKR_SOME_EFFECT, true, None)
    }
}

/// Takes a key or mouse event from the front end, and answers whether
/// it did anything.
///
/// Front ends are not all careful about mouse buttons, so events are
/// tidied here, once, into what every puzzle may rely on: a press, then
/// drags and a release of that same button, whatever button the later
/// events claim to be about. A press while another button is down first
/// gets a release made up for the other one, unless the puzzle says the
/// button already down takes priority, in which case the press is
/// dropped. Drags and releases with nothing down are dropped.
///
/// Keys are tidied too: Ctrl with a letter becomes the control
/// character, Ctrl+Shift+Z is redo, Ctrl and Shift are taken off
/// everything but the cursor keys and Tab, the keypad mark off
/// everything but digits, Return and space become the two select keys,
/// and Delete becomes backspace.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_process_key(me: *mut Midend, x: c_int, y: c_int, mut button: c_int) -> c_int {
    let mut ret = PKR_UNUSED;

    // The app's own, and not for the puzzle: what to draw in place of
    // text. Everything is drawn again if that has changed.
    if (ffi::APP_GLYPHS..ffi::APP_GLYPHS + 4).contains(&button) {
        if (*me).drawing.is_null()
            || !crate::drawing::drawing_set_glyphs((*me).drawing, button - ffi::APP_GLYPHS)
        {
            return PKR_NO_EFFECT;
        }
        if !(*me).drawstate.is_null() {
            midend_force_redraw(me);
        }
        return PKR_SOME_EFFECT;
    }

    // Likewise a celebration asked for.
    if button == ffi::APP_PARTY {
        // (Whether the game is finished is for the app to see to: a
        // scene draws what it can of any board, and Solve, after which
        // a scene may well be wanted, leaves some puzzles unfinished
        // in their own eyes.)
        if (*me).statepos == 0 || !midend_start_party(me) {
            return PKR_NO_EFFECT;
        }
        midend_redraw(me);
        midend_set_timer(me);
        return PKR_SOME_EFFECT;
    }

    // Likewise how things are to look.
    if button == ffi::APP_LOOK || button == ffi::APP_LOOK + 1 {
        (*me).look = button == ffi::APP_LOOK;
        if !midend_apply_look(me) {
            return PKR_NO_EFFECT;
        }
        if !(*me).drawstate.is_null() && (*me).tilesize > 0 {
            midend_force_redraw(me);
        }
        return PKR_SOME_EFFECT;
    }

    // Likewise which value is held ready, whose squares are ringed.
    if (ffi::APP_HOLD..ffi::APP_HOLD + 0x100).contains(&button) {
        if (*me).drawing.is_null()
            || !crate::drawing::drawing_set_held((*me).drawing, (button - ffi::APP_HOLD) as u8)
        {
            return PKR_NO_EFFECT;
        }
        if !(*me).drawstate.is_null() {
            midend_force_redraw(me);
        }
        return PKR_SOME_EFFECT;
    }

    // Any key or touch takes a celebration away; the app's own events,
    // which no finger sends, leave it.
    if (*me).party.is_some() && !(ffi::TAP + 1..ffi::TAP + 16).contains(&button) {
        midend_end_party(me);
        if !(*me).drawstate.is_null() {
            midend_redraw(me);
        }
        midend_set_timer(me);
    }

    if is_mouse_drag(button) || is_mouse_release(button) {
        if (*me).pressed_mouse_button != 0 {
            if is_mouse_drag(button) {
                button = (*me).pressed_mouse_button + (ffi::LEFT_DRAG - ffi::LEFT_BUTTON);
            } else {
                button = (*me).pressed_mouse_button + (ffi::LEFT_RELEASE - ffi::LEFT_BUTTON);
            }
        } else {
            return ret;
        }
    } else if is_mouse_down(button) && (*me).pressed_mouse_button != 0 {
        let beats = ((*me).pressed_mouse_button - ffi::LEFT_BUTTON) * 3 + button - ffi::LEFT_BUTTON;
        if g(me).flags & (1 << beats) != 0 {
            return ret;
        }
        let release = (*me).pressed_mouse_button + (ffi::LEFT_RELEASE - ffi::LEFT_BUTTON);
        ret = ret.min(midend_really_process_key(me, x, y, release));
    }

    // Ctrl with a letter or the like becomes a control character.
    if button & ffi::MOD_CTRL != 0 && (0x40..0x80).contains(&strip_modifiers(button)) {
        button &= 0x1f | (ffi::MOD_MASK & !ffi::MOD_CTRL);
    }
    // Ctrl+Shift+Z is redo.
    if button & (!ffi::MOD_MASK | ffi::MOD_SHFT) == (ffi::MOD_SHFT | 0x1A) {
        button = UI_REDO;
    }
    // A puzzle expects Ctrl and Shift only on the cursor keys and Tab.
    let stripped = strip_modifiers(button);
    let cursor_move = [ffi::CURSOR_UP, ffi::CURSOR_DOWN, ffi::CURSOR_RIGHT, ffi::CURSOR_LEFT]
        .iter()
        .any(|&k| k as u32 == stripped);
    if !cursor_move {
        if button & ffi::MOD_CTRL != 0 && stripped >= 0x20 {
            return PKR_UNUSED;
        }
        if stripped != b'\t' as u32 {
            button &= !(ffi::MOD_CTRL | ffi::MOD_SHFT);
        }
    }
    // And the keypad mark only on digits.
    let stripped = strip_modifiers(button);
    if stripped < b'0' as u32 || stripped > b'9' as u32 {
        button &= !ffi::MOD_NUM_KEYPAD;
    }
    if button == b'\n' as c_int || button == b'\r' as c_int {
        button = ffi::CURSOR_SELECT;
    }
    if button == b' ' as c_int {
        button = ffi::CURSOR_SELECT2;
    }
    if button == 0x7F {
        button = 8;
    }

    ret = ret.min(midend_really_process_key(me, x, y, button));

    if is_mouse_release(button) {
        (*me).pressed_mouse_button = 0;
    } else if is_mouse_down(button) {
        (*me).pressed_mouse_button = button;
    }
    ret
}

/// The keys the puzzle would like the front end to offer.
///
/// # Safety
/// `n` and `arrow_mode` may be null; the keys are freed with `free_keys`.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_request_keys(
    me: *mut Midend,
    n: *mut c_int,
    arrow_mode: *mut c_int,
) -> *mut key_label {
    midend_request_keys_by_game(n, (*me).ourgame, (*me).params, arrow_mode, false)
}

/// As [`midend_request_keys`], for a puzzle and parameters with no
/// mid-end. A key the puzzle has not named gets the usual name for it.
///
/// # Safety
/// `ourgame` and `params` must belong together.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_request_keys_by_game(
    n: *mut c_int,
    ourgame: *const game,
    params: *const game_params,
    arrow_mode: *mut c_int,
    palisade_full_cursor: bool,
) -> *mut key_label {
    let mut keys: *mut key_label = null_mut();
    let mut nkeys: c_int = 0;
    let mut arrows =
        if palisade_full_cursor { ffi::ANDROID_ARROWS_ONLY } else { ffi::ANDROID_ARROWS_LEFT_RIGHT };

    if let Some(request_keys) = (*ourgame).request_keys {
        keys = request_keys(params, &mut nkeys, &mut arrows);
        for i in 0..nkeys.max(0) as usize {
            let key = keys.add(i);
            if (*key).label.is_null() {
                (*key).label = sys::c_string(misc::button_label((*key).button));
            }
        }
    }
    if !n.is_null() {
        *n = nkeys;
    }
    if !arrow_mode.is_null() {
        *arrow_mode = arrows;
    }
    keys
}

/// What one of the two select keys would do just now, for its label.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_current_key_label(me: *mut Midend, button: c_int) -> *const c_char {
    assert!(button == ffi::CURSOR_SELECT || button == ffi::CURSOR_SELECT2);
    match g(me).current_key_label {
        None => c"".as_ptr(),
        Some(f) => f((*me).ui, current(me), button),
    }
}

// ----------------------------------------------------------------------
// Drawing and time.

#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_redraw(me: *mut Midend) {
    assert!(!(*me).drawing.is_null());

    if (*me).statepos > 0 && !(*me).drawstate.is_null() {
        // A celebration is drawn over the board, so while one shows,
        // and once after, the board is drawn from nothing.
        if ((*me).party.is_some() || (*me).party_left) && (*me).tilesize > 0 {
            (g(me).free_drawstate.unwrap())((*me).drawing, (*me).drawstate);
            (*me).drawstate = (g(me).new_drawstate.unwrap())((*me).drawing, state_at(me, 0));
            (*me).first_draw = true;
            midend_size_new_drawstate(me);
            (*me).party_left = false;
        }
        let first_draw = (*me).first_draw;
        (*me).first_draw = false;

        drawing::start_draw((*me).drawing);

        if first_draw {
            // The window may hold anything at first, and no puzzle
            // should have to clear it: fill it with colour 0, the
            // background.
            drawing::draw_rect((*me).drawing, 0, 0, (*me).winwidth, (*me).winheight, 0);
        }

        if !(*me).oldstate.is_null() && (*me).anim_time > 0.0 && (*me).anim_pos < (*me).anim_time {
            assert!((*me).dir != 0);
            (g(me).redraw.unwrap())(
                (*me).drawing,
                (*me).drawstate,
                (*me).oldstate,
                current(me),
                (*me).dir,
                (*me).ui,
                (*me).anim_pos,
                (*me).flash_pos / (*me).flash_slow,
            );
        } else {
            (g(me).redraw.unwrap())(
                (*me).drawing,
                (*me).drawstate,
                null(),
                current(me),
                1,
                (*me).ui,
                0.0,
                (*me).flash_pos / (*me).flash_slow,
            );
        }

        if let Some(scene) = (*me).party {
            (scene.draw)((*me).drawing, (*me).drawstate, current(me), (*me).ui, (*me).party_pos);
        }

        if first_draw {
            // In case the puzzle did not say what it drew on.
            drawing::draw_update((*me).drawing, 0, 0, (*me).winwidth, (*me).winheight);
        }

        drawing::end_draw((*me).drawing);
    }
}

/// Stops an animation part of the way through, for a picture of it.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_freeze_timer(me: *mut Midend, tprop: f32) {
    (*me).anim_pos = (*me).anim_time * tprop;
    midend_redraw(me);
    (*(*me).host).deactivate_timer();
}

/// Moves time on by `tplus` seconds: animations, flashes and the clock
/// of a timed game.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_timer(me: *mut Midend, tplus: f32) {
    let partying = (*me).party.is_some() && (*me).party_pos < (*me).party_time;
    let need_redraw = (*me).anim_time > 0.0 || (*me).flash_time > 0.0 || partying;
    if partying {
        (*me).party_pos = ((*me).party_pos + tplus).min((*me).party_time);
    }

    (*me).anim_pos += tplus;
    if (*me).anim_pos >= (*me).anim_time || (*me).anim_time == 0.0 || (*me).oldstate.is_null() {
        if (*me).anim_time > 0.0 {
            midend_finish_move(me);
        }
    }

    (*me).flash_pos += tplus;
    if (*me).flash_pos >= (*me).flash_time || (*me).flash_time == 0.0 {
        (*me).flash_pos = 0.0;
        (*me).flash_time = 0.0;
    }

    if need_redraw {
        midend_redraw(me);
    }

    if (*me).timing {
        let oldelapsed = (*me).elapsed;
        (*me).elapsed += tplus;
        if oldelapsed as c_int != (*me).elapsed as c_int {
            let text =
                if (*me).laststatus.is_null() { c"".as_ptr() } else { (*me).laststatus as *const c_char };
            drawing::status_bar((*me).drawing, text);
        }
    }

    midend_set_timer(me);
}

/// Up to two hex digits after any white space, as `sscanf("%2x")`.
fn scan_hex2(s: &[u8]) -> Option<(u32, &[u8])> {
    let skip = s.iter().take_while(|c| matches!(c, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')).count();
    let s = &s[skip..];
    let n = s.iter().take(2).take_while(|c| c.is_ascii_hexdigit()).count();
    if n == 0 {
        return None;
    }
    let value = s[..n].iter().fold(0, |v, &c| v * 16 + (c as char).to_digit(16).unwrap());
    Some((value, &s[n..]))
}

/// The puzzle's colours, three numbers each, for the caller to free.
/// The environment may replace any of them: `NET_COLOUR_4=6000c0`.
///
/// # Safety
/// `ncolours` must point to somewhere to put the count.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_colours(me: *mut Midend, ncolours: *mut c_int) -> *mut f32 {
    let ret = (g(me).colours.unwrap())(core::ptr::addr_of_mut!((*me).host) as *mut frontend, ncolours);
    assert!(*ncolours >= 1);

    for i in 0..*ncolours as usize {
        if let Some(e) = game_env(me, &format!("_COLOUR_{i}")) {
            let rgb = scan_hex2(e)
                .and_then(|(r, rest)| scan_hex2(rest).map(|(g, rest)| (r, g, rest)))
                .and_then(|(r, g, rest)| scan_hex2(rest).map(|(b, _)| [r, g, b]));
            if let Some(rgb) = rgb {
                for (j, v) in rgb.into_iter().enumerate() {
                    *ret.add(i * 3 + j) = v as f32 / 255.0;
                }
            }
        }
        for j in 0..3 {
            let v = *ret.add(i * 3 + j);
            assert!((0.0..=1.0).contains(&v));
        }
    }
    ret
}

// ----------------------------------------------------------------------
// Presets.

#[cfg_attr(test, no_mangle)]
pub extern "C" fn preset_menu_new() -> *mut PresetMenu {
    unsafe {
        let menu = sys::c_alloc(core::mem::size_of::<PresetMenu>()) as *mut PresetMenu;
        menu.write(PresetMenu { n_entries: 0, entries_size: 0, entries: null_mut() });
        menu
    }
}

unsafe fn preset_menu_add(menu: *mut PresetMenu, title: *mut c_char) -> *mut PresetMenuEntry {
    if (*menu).n_entries >= (*menu).entries_size {
        (*menu).entries_size = (*menu).n_entries * 5 / 4 + 10;
        (*menu).entries = misc::srealloc(
            (*menu).entries as *mut c_void,
            (*menu).entries_size as usize * core::mem::size_of::<PresetMenuEntry>(),
        ) as *mut PresetMenuEntry;
    }
    let entry = (*menu).entries.add((*menu).n_entries as usize);
    (*menu).n_entries += 1;
    entry.write(PresetMenuEntry { title, params: null_mut(), submenu: null_mut(), id: 0 });
    entry
}

/// # Safety
/// `parent` must be a menu; `title` becomes the menu's to free.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn preset_menu_add_submenu(
    parent: *mut PresetMenu,
    title: *mut c_char,
) -> *mut PresetMenu {
    let entry = preset_menu_add(parent, title);
    (*entry).submenu = preset_menu_new();
    (*entry).submenu
}

/// # Safety
/// `parent` must be a menu; `title` and `params` become the menu's.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn preset_menu_add_preset(
    parent: *mut PresetMenu,
    title: *mut c_char,
    params: *mut game_params,
) {
    let entry = preset_menu_add(parent, title);
    (*entry).params = params;
}

/// The parameters of the entry numbered `id`, or null.
///
/// # Safety
/// `menu` must be a menu.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn preset_menu_lookup_by_id(menu: *mut PresetMenu, id: c_int) -> *mut game_params {
    for i in 0..(*menu).n_entries as usize {
        let entry = (*menu).entries.add(i);
        if id == (*entry).id {
            return (*entry).params;
        }
        if !(*entry).submenu.is_null() {
            let found = preset_menu_lookup_by_id((*entry).submenu, id);
            if !found.is_null() {
                return found;
            }
        }
    }
    null_mut()
}

/// Adds the presets an environment variable lists: names and parameter
/// strings by turns, with colons between. Parameters of `#` after a
/// name open a submenu of that name, and after no name close one.
/// Returns how far it read.
unsafe fn preset_menu_add_from_user_env(
    me: *mut Midend,
    menu: *mut PresetMenu,
    text: &[u8],
    mut p: usize,
    top_level: bool,
) -> usize {
    let field = |p: &mut usize| -> &[u8] {
        let start = *p;
        while *p < text.len() && text[*p] != b':' {
            *p += 1;
        }
        let end = *p;
        if *p < text.len() {
            *p += 1;
        }
        &text[start..end]
    };
    while p < text.len() {
        let name = field(&mut p);
        let val = field(&mut p);

        if val == b"#" {
            if !name.is_empty() {
                let submenu = preset_menu_add_submenu(menu, sys::c_string(name));
                p = preset_menu_add_from_user_env(me, submenu, text, p, false);
            } else if !top_level {
                return p;
            }
            continue;
        }

        let preset = (g(me).default_params.unwrap())();
        (g(me).decode_params.unwrap())(preset, terminated(val).as_ptr() as *const c_char);
        if !(g(me).validate_params.unwrap())(preset, true).is_null() {
            (g(me).free_params.unwrap())(preset);
            continue;
        }
        preset_menu_add_preset(menu, sys::c_string(name), preset);
    }
    p
}

/// Numbers the entries of a menu, a level at a time.
unsafe fn preset_menu_alloc_ids(menu: *mut PresetMenu, next: &mut c_int) {
    for i in 0..(*menu).n_entries as usize {
        (*(*menu).entries.add(i)).id = *next;
        *next += 1;
    }
    for i in 0..(*menu).n_entries as usize {
        let submenu = (*(*menu).entries.add(i)).submenu;
        if !submenu.is_null() {
            preset_menu_alloc_ids(submenu, next);
        }
    }
}

unsafe fn preset_menu_encode_params(me: *mut Midend, menu: *mut PresetMenu) {
    for i in 0..(*menu).n_entries as usize {
        let entry = (*menu).entries.add(i);
        if !(*entry).params.is_null() {
            let encoded = encode_params(me, (*entry).params, true);
            (&mut (*me).encoded_presets)[(*entry).id as usize] = encoded;
        } else {
            preset_menu_encode_params(me, (*entry).submenu);
        }
    }
}

/// The menu of presets: the puzzle's own, then any the environment
/// adds (`SOLO_PRESETS=2x3 Advanced:2x3da`). It stays the mid-end's.
/// `*id_limit` is given one more than the largest entry number, the
/// first time only.
///
/// # Safety
/// `id_limit` may be null.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_get_presets(me: *mut Midend, id_limit: *mut c_int) -> *mut PresetMenu {
    if !(*me).preset_menu.is_null() {
        return (*me).preset_menu;
    }

    if let Some(fetch_preset) = g(me).fetch_preset {
        assert!(g(me).preset_menu.is_none());
        (*me).preset_menu = preset_menu_new();
        let mut i = 0;
        loop {
            let mut name: *mut c_char = null_mut();
            let mut preset: *mut game_params = null_mut();
            if !fetch_preset(i, &mut name, &mut preset) {
                break;
            }
            preset_menu_add_preset((*me).preset_menu, name, preset);
            i += 1;
        }
    } else {
        (*me).preset_menu = (g(me).preset_menu.unwrap())();
    }

    if let Some(e) = game_env(me, "_PRESETS") {
        preset_menu_add_from_user_env(me, (*me).preset_menu, e, 0, true);
    }

    let mut n = 0;
    preset_menu_alloc_ids((*me).preset_menu, &mut n);
    (*me).encoded_presets = vec![null_mut(); n as usize];
    preset_menu_encode_params(me, (*me).preset_menu);

    if !id_limit.is_null() {
        *id_limit = n;
    }
    (*me).preset_menu
}

/// The number of the preset the parameters for the next game are, or -1.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_which_preset(me: *mut Midend) -> c_int {
    let encoding = encode_params(me, (*me).params, true);
    let found = (&(*me).encoded_presets).iter().position(|&p| !p.is_null() && cbytes(p) == cbytes(encoding));
    sys::free(encoding as *mut c_void);
    found.map_or(-1, |i| i as c_int)
}

#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_wants_statusbar(me: *mut Midend) -> bool {
    g(me).wants_statusbar
}

/// Asks to be told whenever the game ID changes.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_request_id_changes(
    me: *mut Midend,
    notify: Option<unsafe extern "C" fn(*mut c_void)>,
    ctx: *mut c_void,
) {
    (*me).game_id_change_notify_function = notify;
    (*me).game_id_change_notify_ctx = ctx;
}

/// Where the keyboard cursor is drawn, if the puzzle has one showing.
///
/// # Safety
/// Each of the four may be null.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_get_cursor_location(
    me: *mut Midend,
    x_out: *mut c_int,
    y_out: *mut c_int,
    w_out: *mut c_int,
    h_out: *mut c_int,
) -> bool {
    let (mut x, mut y, mut w, mut h) = (-1, -1, 1, 1);
    if let Some(f) = g(me).get_cursor_location {
        f((*me).ui, (*me).drawstate, current(me), (*me).params, &mut x, &mut y, &mut w, &mut h);
    }
    if x == -1 && y == -1 {
        return false;
    }
    for (out, v) in [(x_out, x), (y_out, y), (w_out, w), (h_out, h)] {
        if !out.is_null() {
            *out = v;
        }
    }
    true
}

/// Replaces the game's description, and the one a saved game is rebuilt
/// from, from inside the puzzle: Mines, at the first click.
///
/// # Safety
/// `desc` must be a C string, and `privdesc` one or null.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_supersede_game_desc(
    me: *mut Midend,
    desc: *const c_char,
    privdesc: *const c_char,
) {
    assert_printable_ascii(cbytes(desc));
    let new_desc = sys::c_string(cbytes(desc));
    let new_priv = if privdesc.is_null() {
        null_mut()
    } else {
        assert_printable_ascii(cbytes(privdesc));
        sys::c_string(cbytes(privdesc))
    };
    replace(&mut (*me).desc, new_desc);
    replace(&mut (*me).privdesc, new_priv);
    notify_id_change(me);
}

// ----------------------------------------------------------------------
// Configuration and game IDs.

/// A list of `n` configuration items and the end marker, all zero.
unsafe fn new_config(n: usize) -> *mut config_item {
    let size = (n + 1) * core::mem::size_of::<config_item>();
    let cfg = sys::c_alloc(size) as *mut config_item;
    core::ptr::write_bytes(cfg as *mut u8, 0, size);
    (*cfg.add(n)).type_ = ffi::C_END;
    cfg
}

/// The items of one of the configuration boxes, for the caller to free
/// with `free_cfg`, and a title for the box: the puzzle's settings, the
/// seed or the game ID as a single string, or the preferences. Null,
/// and no title, if a seed or ID is asked for before there is a game.
///
/// # Safety
/// `wintitle` must point to somewhere to put the title.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_get_config(
    me: *mut Midend,
    which: c_int,
    wintitle: *mut *mut c_char,
) -> *mut config_item {
    assert!(!wintitle.is_null());
    let name = alloc::string::String::from_utf8_lossy(cbytes(g(me).name)).into_owned();
    let title = |suffix: &str| sys::c_string(format!("{name} {suffix}").as_bytes());

    match which {
        CFG_SETTINGS => {
            *wintitle = title("configuration");
            (g(me).configure.unwrap())((*me).params)
        }
        CFG_SEED | CFG_DESC => {
            if (*me).curparams.is_null() {
                return null_mut();
            }
            *wintitle = title(if which == CFG_SEED { "random selection" } else { "game selection" });

            // A game ID in full: for the seed, all the parameters, a
            // hash and the seed; for the description, the parameters
            // that still matter, a colon and the description.
            let parstr = encode_params(me, (*me).curparams, which == CFG_SEED);
            let (rest, sep) = if which == CFG_DESC { ((*me).desc, b':') } else { ((*me).seedstr, b'#') };
            let mut text = cbytes(parstr).to_vec();
            text.push(sep);
            if !rest.is_null() {
                text.extend_from_slice(cbytes(rest));
            }
            sys::free(parstr as *mut c_void);

            let ret = new_config(1);
            (*ret).type_ = ffi::C_STRING;
            (*ret).name = if which == CFG_SEED { c"Seed".as_ptr() } else { c"Game ID".as_ptr() };
            (*ret).u.string.sval = sys::c_string(&text);
            ret
        }
        CFG_PREFS => {
            *wintitle = title("preferences");
            midend_get_prefs(me, null_mut())
        }
        _ => panic!("We shouldn't be here"),
    }
}

/// Takes a game ID: parameters, then `:` and a description or `#` and a
/// seed; or just one of the three, which `defmode` says how to read.
/// Nothing changes unless all of it is acceptable. With
/// `validate_only`, nothing changes at all. Returns what is wrong with
/// it, or null.
///
/// # Safety
/// `id` must be a C string.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_game_id_int(
    me: *mut Midend,
    id: *const c_char,
    defmode: c_int,
    validate_only: c_int,
) -> *const c_char {
    let text = cbytes(id);
    let hash = text.iter().position(|&c| c == b'#');
    let colon = text.iter().position(|&c| c == b':');

    // The parameters (copied), and where the description or the seed
    // starts in `id`.
    let (par, desc, seed): (Option<Vec<u8>>, Option<usize>, Option<usize>) = match (colon, hash) {
        (Some(c), h) if h.is_none_or(|h| c < h) => (Some(terminated(&text[..c])), Some(c + 1), None),
        (_, Some(h)) => (Some(terminated(&text[..h])), None, Some(h + 1)),
        _ => match defmode {
            DEF_SEED => (None, None, Some(0)),
            DEF_DESC => (None, Some(0), None),
            _ => (Some(terminated(text)), None, None),
        },
    };
    let desc: *const c_char = desc.map_or(null(), |i| id.add(i));
    let seed: *const c_char = seed.map_or(null(), |i| id.add(i));

    let newcurparams;
    let newparams;
    let mut oldparams1 = null_mut();
    let mut oldparams2 = null_mut();
    let free_params;

    if let Some(par) = par {
        // The string may not say everything, so it is read on top of a
        // full set of parameters. With a description, that set is the
        // one in use: a description often leaves out what no longer
        // matters, the difficulty for one, and the player's present
        // choice is the best guess for the next new game. With a seed,
        // or with parameters alone, it is the puzzle's own defaults,
        // so that a seed means the same game to everyone.
        newcurparams = if !desc.is_null() {
            (g(me).dup_params.unwrap())((*me).params)
        } else {
            (g(me).default_params.unwrap())()
        };
        (g(me).decode_params.unwrap())(newcurparams, par.as_ptr() as *const c_char);
        let error = (g(me).validate_params.unwrap())(newcurparams, desc.is_null());
        if !error.is_null() {
            (g(me).free_params.unwrap())(newcurparams);
            return error;
        }
        oldparams1 = (*me).curparams;

        // Only what lasts beyond this game goes into the long-term
        // parameters, unless parameters are all that was given.
        oldparams2 = (*me).params;
        if !seed.is_null() || !desc.is_null() {
            newparams = (g(me).dup_params.unwrap())((*me).params);
            let tmpstr = encode_params(me, newcurparams, false);
            (g(me).decode_params.unwrap())(newparams, tmpstr);
            sys::free(tmpstr as *mut c_void);
        } else {
            newparams = (g(me).dup_params.unwrap())(newcurparams);
        }
        free_params = true;
    } else {
        newcurparams = (*me).curparams;
        newparams = (*me).params;
        free_params = false;
    }

    let discard = || {
        if free_params {
            if !newcurparams.is_null() {
                (g(me).free_params.unwrap())(newcurparams);
            }
            if !newparams.is_null() {
                (g(me).free_params.unwrap())(newparams);
            }
        }
    };

    if !desc.is_null() {
        let error = (g(me).validate_desc.unwrap())(newparams, desc);
        if !error.is_null() {
            discard();
            return error;
        }
    }

    if validate_only != 0 {
        discard();
        return null();
    }

    // Nothing can go wrong from here on.
    (*me).params = newparams;
    (*me).curparams = newcurparams;
    if !oldparams1.is_null() {
        (g(me).free_params.unwrap())(oldparams1);
    }
    if !oldparams2.is_null() {
        (g(me).free_params.unwrap())(oldparams2);
    }

    // Copied before the old ones are freed, in case `id` is one of them.
    let new_desc = if desc.is_null() { null_mut() } else { sys::c_string(cbytes(desc)) };
    let new_seed = if seed.is_null() { null_mut() } else { sys::c_string(cbytes(seed)) };
    replace(&mut (*me).desc, new_desc);
    replace(&mut (*me).privdesc, null_mut());
    replace(&mut (*me).seedstr, new_seed);

    if !desc.is_null() {
        (*me).genmode = GenMode::Desc;
        replace(&mut (*me).aux_info, null_mut());
    }
    if !seed.is_null() {
        (*me).genmode = GenMode::Seed;
    }

    (*me).newgame_can_store_undo = false;
    null()
}

/// # Safety
/// `id` must be a C string.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_game_id(me: *mut Midend, id: *const c_char) -> *const c_char {
    midend_game_id_int(me, id, DEF_PARAMS, 0)
}

/// Two strings from the C heap with a separator between, as a third;
/// frees the first.
unsafe fn joined(parstr: *mut c_char, sep: u8, rest: *const c_char) -> *mut c_char {
    let mut text = cbytes(parstr).to_vec();
    text.push(sep);
    text.extend_from_slice(cbytes(rest));
    sys::free(parstr as *mut c_void);
    sys::c_string(&text)
}

/// The game ID with the description in it, for the caller to free.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_get_game_id(me: *mut Midend) -> *mut c_char {
    assert!(!(*me).desc.is_null());
    joined(encode_params(me, (*me).curparams, false), b':', (*me).desc)
}

/// This game's parameters as text, for the caller to free.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_get_current_params(me: *mut Midend, full: c_int) -> *mut c_char {
    (g(me).encode_params.unwrap())((*me).curparams, full != 0)
}

/// The game ID with the seed in it, for the caller to free, or null if
/// the game did not come from a seed.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_get_random_seed(me: *mut Midend) -> *mut c_char {
    if (*me).seedstr.is_null() {
        return null_mut();
    }
    joined(encode_params(me, (*me).curparams, true), b'#', (*me).seedstr)
}

/// The parameter string for a filled-in settings box, or what is wrong
/// with the settings.
///
/// # Safety
/// `cfg` must be a settings box of this puzzle; `encoded` somewhere to
/// put the answer, which is the caller's to free.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_config_to_encoded_params(
    me: *mut Midend,
    cfg: *mut config_item,
    encoded: *mut *mut c_char,
) -> *const c_char {
    let params = (g(me).custom_params.unwrap())(cfg);
    let error = (g(me).validate_params.unwrap())(params, true);
    if !error.is_null() {
        (g(me).free_params.unwrap())(params);
        return error;
    }
    *encoded = (g(me).encode_params.unwrap())(params, true);
    (g(me).free_params.unwrap())(params);
    null()
}

/// Takes back a configuration box from [`midend_get_config`], filled
/// in. Returns what is wrong with it, or null.
///
/// # Safety
/// `cfg` must be a box of the kind `which` says.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_set_config(
    me: *mut Midend,
    which: c_int,
    cfg: *mut config_item,
) -> *const c_char {
    match which {
        CFG_SETTINGS => {
            let params = (g(me).custom_params.unwrap())(cfg);
            let error = (g(me).validate_params.unwrap())(params, true);
            if !error.is_null() {
                (g(me).free_params.unwrap())(params);
                return error;
            }
            (g(me).free_params.unwrap())((*me).params);
            (*me).params = params;
        }
        CFG_SEED | CFG_DESC => {
            let defmode = if which == CFG_SEED { DEF_SEED } else { DEF_DESC };
            let error = midend_game_id_int(me, (*cfg).u.string.sval, defmode, 0);
            if !error.is_null() {
                return error;
            }
        }
        CFG_PREFS => midend_set_prefs(me, (*me).ui, cfg),
        _ => {}
    }
    null()
}

#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_can_format_as_text_now(me: *mut Midend) -> bool {
    g(me).can_format_as_text_ever && (g(me).can_format_as_text_now.unwrap())((*me).params)
}

/// The position as text, for the caller to free, or null.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_text_format(me: *mut Midend) -> *mut c_char {
    if g(me).can_format_as_text_ever
        && (*me).statepos > 0
        && (g(me).can_format_as_text_now.unwrap())((*me).params)
    {
        (g(me).text_format.unwrap())(current(me))
    } else {
        null_mut()
    }
}

/// Solves the game, as one more move. Returns why not, or null.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_solve(me: *mut Midend) -> *const c_char {
    if !g(me).can_solve {
        return c"This game does not support the Solve operation".as_ptr();
    }
    if (*me).statepos < 1 {
        return c"No game set up to solve".as_ptr();
    }

    let mut msg: *const c_char = null();
    let movestr = (g(me).solve.unwrap())(state_at(me, 0), current(me), (*me).aux_info, &mut msg);
    assert!(movestr != core::ptr::addr_of_mut!(misc::MOVE_UI_UPDATE) as *mut c_char);
    if movestr.is_null() {
        if msg.is_null() {
            msg = c"Solve operation failed".as_ptr();
        }
        return msg;
    }
    assert_printable_ascii(cbytes(movestr));
    let s = (g(me).execute_move.unwrap())(current(me), movestr);
    if s.is_null() {
        // Guess does this once the game is over.
        sys::free(movestr as *mut c_void);
        return c"Solve unavailable (already solved?)".as_ptr();
    }

    midend_stop_anim(me);
    midend_purge_states(me);
    (&mut (*me).states).push(StateEntry { state: s, movestr, movetype: SOLVE });
    (*me).statepos = nstates(me);
    (g(me).changed_state.unwrap())(
        (*me).ui,
        state_at(me, (*me).statepos - 2),
        state_at(me, (*me).statepos - 1),
    );
    let (undo, redo) = ((*me).statepos > 1, (*me).statepos < nstates(me));
    drawing::changed_state((*me).drawing, undo as c_int, redo as c_int);
    (*me).dir = 1;
    if g(me).flags & ffi::SOLVE_ANIMATES != 0 {
        if !(*me).oldstate.is_null() {
            (g(me).free_game.unwrap())((*me).oldstate);
        }
        (*me).oldstate = (g(me).dup_game.unwrap())(state_at(me, (*me).statepos - 2));
        (*me).anim_time = (g(me).anim_length.unwrap())(
            state_at(me, (*me).statepos - 2),
            state_at(me, (*me).statepos - 1),
            1,
            (*me).ui,
        );
        (*me).anim_pos = 0.0;
    } else {
        (*me).anim_time = 0.0;
        midend_finish_move(me);
    }
    if !(*me).drawing.is_null() {
        midend_redraw(me);
    }
    midend_set_timer(me);
    null()
}

/// +1 if the game is solved, -1 if it is lost, 0 otherwise. A mid-end
/// with no game at all counts as solved.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_status(me: *mut Midend) -> c_int {
    if (*me).statepos == 0 {
        return 1;
    }
    (g(me).status.unwrap())(current(me))
}

/// The text to show in the status bar for what the puzzle asked to be
/// shown: the same, with the time in front if the game is timed. The
/// answer is the caller's to free.
///
/// # Safety
/// `text` must be a C string.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_rewrite_statusbar(me: *mut Midend, text: *const c_char) -> *mut c_char {
    // The clock calls this with the text kept here, to bring the time
    // up to date.
    if !core::ptr::eq((*me).laststatus, text) {
        let copy = sys::c_string(cbytes(text));
        replace(&mut (*me).laststatus, copy);
    }

    if g(me).is_timed {
        let sec = (*me).elapsed as c_int;
        let mut ret = format!("[{}:{:02}] ", sec / 60, sec % 60).into_bytes();
        ret.extend_from_slice(cbytes((*me).laststatus));
        sys::c_string(&ret)
    } else {
        sys::c_string(cbytes((*me).laststatus))
    }
}

// ----------------------------------------------------------------------
// Saved games.

/// Writes the game as a save file. Each line is a word of up to eight
/// letters padded to eight, a colon, the length of what follows in
/// decimal, a colon, and that many bytes.
unsafe fn serialise(me: *mut Midend, out: &mut dyn FnMut(&[u8])) {
    let mut wr = |header: &str, text: &[u8]| {
        assert!(header.len() <= 8);
        let hbuf = format!("{header:<8}:{}:", text.len());
        assert_printable_ascii(hbuf.as_bytes());
        out(hbuf.as_bytes());
        assert_printable_ascii(text);
        out(text);
        out(b"\n");
    };

    wr("SAVEFILE", SERIALISE_MAGIC);
    wr("VERSION", SERIALISE_VERSION);
    wr("GAME", cbytes(g(me).name));

    // Both sets of parameters, in full.
    for (header, params) in [("PARAMS", (*me).params), ("CPARAMS", (*me).curparams)] {
        if !params.is_null() {
            let s = encode_params(me, params, true);
            wr(header, cbytes(s));
            sys::free(s as *mut c_void);
        }
    }

    // A seed need not be printable; one that is not goes in hex.
    if !(*me).seedstr.is_null() {
        let seed = cbytes((*me).seedstr);
        if seed.iter().any(|&c| !(32..127).contains(&c)) {
            wr("HEXSEED", util::bin2hex(seed).as_bytes());
        } else {
            wr("SEED", seed);
        }
    }
    if !(*me).desc.is_null() {
        wr("DESC", cbytes((*me).desc));
    }
    if !(*me).privdesc.is_null() {
        wr("PRIVDESC", cbytes((*me).privdesc));
    }

    // The solution, scrambled so that a glance at the file does not
    // spoil the game.
    if !(*me).aux_info.is_null() {
        let mut aux = cbytes((*me).aux_info).to_vec();
        let bits = aux.len() * 8;
        misc::obfuscate(&mut aux, bits, false);
        wr("AUXINFO", util::bin2hex(&aux).as_bytes());
    }

    if !(*me).ui.is_null() {
        if let Some(encode_ui) = g(me).encode_ui {
            let s = encode_ui((*me).ui);
            if !s.is_null() {
                wr("UI", cbytes(s));
                sys::free(s as *mut c_void);
            }
        }
    }

    if g(me).is_timed {
        wr("TIME", util::format_g((*me).elapsed as f64).as_bytes());
    }

    wr("NSTATES", format!("{}", nstates(me)).as_bytes());
    assert!((*me).statepos >= 1 && (*me).statepos <= nstates(me));
    wr("STATEPOS", format!("{}", (*me).statepos).as_bytes());

    // Each state after the first, as the move that makes it from the
    // one before.
    for entry in (&(*me).states).iter().skip(1) {
        let header = match entry.movetype {
            MOVE => "MOVE",
            SOLVE => "SOLVE",
            RESTART => "RESTART",
            _ => panic!("only the first state starts a game"),
        };
        wr(header, cbytes(entry.movestr));
    }
}

/// # Safety
/// `write` must take the bytes it is given.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_serialise(me: *mut Midend, write: WriteFn, wctx: *mut c_void) {
    serialise(me, &mut |bytes| write(wctx, bytes.as_ptr() as *const c_void, bytes.len() as c_int));
}

/// Everything read from a save file, held here until all of it has been
/// found good; only then does any of it replace what the mid-end has.
struct DeserialiseData {
    seed: *mut c_char,
    parstr: *mut c_char,
    desc: *mut c_char,
    privdesc: *mut c_char,
    auxinfo: *mut c_char,
    uistr: *mut c_char,
    cparstr: *mut c_char,
    elapsed: f32,
    params: *mut game_params,
    cparams: *mut game_params,
    ui: *mut game_ui,
    /// None until the number of states is known. The states are added
    /// as their moves are read, not all set out at once as in the C,
    /// so that a file claiming billions of them asks for no memory.
    states: Option<Vec<StateEntry>>,
    nstates: c_int,
    statepos: c_int,
}

const NOT_A_SAVE: &CStr = c"Data does not appear to be a saved game file";
const BADLY_FORMATTED: &CStr = c"Data was incorrectly formatted for a saved game file";
const ENDED_EARLY: &CStr = c"Saved data ended unexpectedly";
const WRONG_VERSION: &CStr = c"Cannot handle this version of the saved game file format";

/// One line of a save file: its word and its text, which is cut at any
/// zero byte, as the C's string functions would see it.
enum Line {
    Pair(Vec<u8>, Vec<u8>),
    /// The file ended, or the line was not in the form of one; the
    /// second is told apart only once the file is known to be a save.
    End,
    Malformed,
}

fn read_line(read: &mut dyn FnMut(&mut [u8]) -> bool) -> Line {
    let mut key = [0u8; 9];
    loop {
        if !read(&mut key[..1]) {
            return Line::End;
        }
        if key[0] != b'\r' && key[0] != b'\n' {
            break;
        }
    }
    if !read(&mut key[1..]) {
        return Line::End;
    }
    if key[8] != b':' {
        return Line::Malformed;
    }
    let keylen = key.iter().position(|&c| c == b':' || c == b' ' || c == 0).unwrap();

    let mut len: c_int = 0;
    loop {
        let mut c = [0u8; 1];
        if !read(&mut c) {
            return Line::End;
        }
        if c[0] == b':' {
            break;
        } else if c[0].is_ascii_digit() && len < (c_int::MAX - 10) / 10 {
            len = len * 10 + (c[0] - b'0') as c_int;
        } else {
            return Line::Malformed;
        }
    }

    let mut val = vec![0u8; len as usize];
    if !read(&mut val) {
        return Line::End;
    }
    if let Some(zero) = val.iter().position(|&c| c == 0) {
        val.truncate(zero);
    }
    Line::Pair(key[..keylen].to_vec(), val)
}

type Check<'a> = &'a mut dyn FnMut(*mut Midend, &DeserialiseData) -> Option<&'static CStr>;

/// Loads a save file into the mid-end, or says what is wrong with it
/// and changes nothing. `check`, if given, has a last say once the file
/// has been read and found good.
unsafe fn midend_deserialise_internal(
    me: *mut Midend,
    read: &mut dyn FnMut(&mut [u8]) -> bool,
    check: Option<Check>,
) -> Option<&'static CStr> {
    let mut data = DeserialiseData {
        seed: null_mut(),
        parstr: null_mut(),
        desc: null_mut(),
        privdesc: null_mut(),
        auxinfo: null_mut(),
        uistr: null_mut(),
        cparstr: null_mut(),
        elapsed: 0.0,
        params: null_mut(),
        cparams: null_mut(),
        ui: null_mut(),
        states: None,
        nstates: 0,
        statepos: -1,
    };
    let ret = deserialise_into(me, &mut data, read, check);

    // On success `data` holds what the mid-end had before, and on
    // failure what was read; either way it goes.
    for p in [data.seed, data.parstr, data.cparstr, data.desc, data.privdesc, data.auxinfo, data.uistr] {
        sys::free(p as *mut c_void);
    }
    if !data.params.is_null() {
        (g(me).free_params.unwrap())(data.params);
    }
    if !data.cparams.is_null() {
        (g(me).free_params.unwrap())(data.cparams);
    }
    if !data.ui.is_null() {
        (g(me).free_ui.unwrap())(data.ui);
    }
    for entry in data.states.into_iter().flatten() {
        if !entry.state.is_null() {
            (g(me).free_game.unwrap())(entry.state);
        }
        sys::free(entry.movestr as *mut c_void);
    }
    ret
}

unsafe fn deserialise_into(
    me: *mut Midend,
    data: &mut DeserialiseData,
    read: &mut dyn FnMut(&mut [u8]) -> bool,
    check: Option<Check>,
) -> Option<&'static CStr> {
    let mut gotstates = 0;
    let mut started = false;

    // One line at a time, until every state has its move.
    while data.nstates <= 0 || data.statepos < 0 || gotstates < data.nstates - 1 {
        let (key, val) = match read_line(read) {
            Line::Pair(key, val) => (key, val),
            Line::End => return Some(if started { ENDED_EARLY } else { NOT_A_SAVE }),
            Line::Malformed => return Some(if started { BADLY_FORMATTED } else { NOT_A_SAVE }),
        };
        // Only a seed may hold anything but printable ASCII.
        if key != b"SEED" && val.iter().any(|&c| !(32..127).contains(&c)) {
            return Some(c"Forbidden characters in saved game file");
        }

        if !started {
            if key != b"SAVEFILE" || val != SERIALISE_MAGIC {
                return Some(NOT_A_SAVE);
            }
            started = true;
            continue;
        }
        match &key[..] {
            b"VERSION" => {
                if val != SERIALISE_VERSION {
                    return Some(WRONG_VERSION);
                }
            }
            b"GAME" => {
                if val != cbytes(g(me).name) {
                    return Some(c"Save file is from a different game");
                }
            }
            b"PARAMS" => replace(&mut data.parstr, sys::c_string(&val)),
            b"CPARAMS" => replace(&mut data.cparstr, sys::c_string(&val)),
            b"HEXSEED" => {
                let seed = util::hex2bin(&val, val.len() / 2);
                replace(&mut data.seed, sys::c_string(&seed));
            }
            b"SEED" => replace(&mut data.seed, sys::c_string(&val)),
            b"DESC" => replace(&mut data.desc, sys::c_string(&val)),
            b"PRIVDESC" => replace(&mut data.privdesc, sys::c_string(&val)),
            b"AUXINFO" => {
                let mut aux = util::hex2bin(&val, val.len() / 2);
                let bits = aux.len() * 8;
                misc::obfuscate(&mut aux, bits, true);
                replace(&mut data.auxinfo, sys::c_string(&aux));
            }
            b"UI" => replace(&mut data.uistr, sys::c_string(&val)),
            b"TIME" => data.elapsed = util::strtod(&val) as f32,
            b"NSTATES" => {
                if data.states.is_some() {
                    return Some(c"Two state counts provided in save file");
                }
                data.nstates = util::atoi(&val);
                if data.nstates <= 0 {
                    return Some(c"Number of states in save file was negative");
                }
                data.states =
                    Some(vec![StateEntry { state: null_mut(), movestr: null_mut(), movetype: NEWGAME }]);
            }
            b"STATEPOS" => data.statepos = util::atoi(&val),
            b"MOVE" | b"SOLVE" | b"RESTART" => {
                let Some(states) = data.states.as_mut() else {
                    return Some(c"No state count provided in save file");
                };
                if data.statepos < 0 {
                    return Some(c"No game position provided in save file");
                }
                gotstates += 1;
                assert!(gotstates < data.nstates);
                let movetype = match &key[..] {
                    b"MOVE" => MOVE,
                    b"SOLVE" => SOLVE,
                    _ => RESTART,
                };
                states.push(StateEntry { state: null_mut(), movestr: sys::c_string(&val), movetype });
            }
            _ => {}
        }
    }

    data.params = (g(me).default_params.unwrap())();
    if data.parstr.is_null() {
        return Some(c"Long-term parameters in save file are missing");
    }
    (g(me).decode_params.unwrap())(data.params, data.parstr);
    if !(g(me).validate_params.unwrap())(data.params, true).is_null() {
        return Some(c"Long-term parameters in save file are invalid");
    }
    data.cparams = (g(me).default_params.unwrap())();
    if data.cparstr.is_null() {
        return Some(c"Short-term parameters in save file are missing");
    }
    (g(me).decode_params.unwrap())(data.cparams, data.cparstr);
    if !(g(me).validate_params.unwrap())(data.cparams, false).is_null() {
        return Some(c"Short-term parameters in save file are invalid");
    }
    if !data.seed.is_null() && !(g(me).validate_params.unwrap())(data.cparams, true).is_null() {
        // The seed is no use to this version of the puzzle, but the
        // rest of the file is.
        replace(&mut data.seed, null_mut());
    }
    if data.desc.is_null() {
        return Some(c"Game description in save file is missing");
    } else if !(g(me).validate_desc.unwrap())(data.cparams, data.desc).is_null() {
        return Some(c"Game description in save file is invalid");
    }
    if !data.privdesc.is_null() && !(g(me).validate_desc.unwrap())(data.cparams, data.privdesc).is_null() {
        return Some(c"Game private description in save file is invalid");
    }
    if data.statepos < 1 || data.statepos > data.nstates {
        return Some(c"Game position in save file is out of range");
    }
    let Some(states) = data.states.as_mut() else {
        return Some(c"No state count provided in save file");
    };

    // Play the game through again.
    if !data.privdesc.is_null() {
        states[0].state = (g(me).new_game.unwrap())(me, data.cparams, data.privdesc);
        if let Some(set_public_desc) = g(me).set_public_desc {
            set_public_desc(states[0].state, data.desc);
        }
    } else {
        states[0].state = (g(me).new_game.unwrap())(me, data.cparams, data.desc);
    }
    for i in 1..states.len() {
        match states[i].movetype {
            MOVE | SOLVE => {
                states[i].state = (g(me).execute_move.unwrap())(states[i - 1].state, states[i].movestr);
                if states[i].state.is_null() {
                    return Some(c"Save file contained an invalid move");
                }
            }
            _ => {
                if !(g(me).validate_desc.unwrap())(data.cparams, states[i].movestr).is_null() {
                    return Some(c"Save file contained an invalid restart move");
                }
                states[i].state = (g(me).new_game.unwrap())(me, data.cparams, states[i].movestr);
            }
        }
    }

    data.ui = (g(me).new_ui.unwrap())(states[0].state);
    midend_apply_prefs(me, data.ui);
    if !data.uistr.is_null() {
        if let Some(decode_ui) = g(me).decode_ui {
            decode_ui(data.ui, data.uistr, states[data.statepos as usize - 1].state);
        }
    }

    if let Some(check) = check {
        if let Some(error) = check(me, data) {
            return Some(error);
        }
    }

    // Nothing can go wrong now. What the mid-end had is exchanged for
    // what was read, and freed by the caller in its place.
    core::mem::swap(&mut (*me).desc, &mut data.desc);
    core::mem::swap(&mut (*me).privdesc, &mut data.privdesc);
    core::mem::swap(&mut (*me).seedstr, &mut data.seed);
    core::mem::swap(&mut (*me).aux_info, &mut data.auxinfo);

    (*me).genmode = GenMode::Nothing;

    core::mem::swap(&mut (*me).states, data.states.as_mut().unwrap());
    (*me).statepos = data.statepos;

    // The game before a New Game is not kept in a save file, so a
    // loaded game has none to go back to.
    (&mut (*me).newgame_undo).clear();
    (&mut (*me).newgame_redo).clear();

    core::mem::swap(&mut (*me).params, &mut data.params);
    core::mem::swap(&mut (*me).curparams, &mut data.cparams);

    if !(*me).oldstate.is_null() {
        (g(me).free_game.unwrap())((*me).oldstate);
    }
    (*me).oldstate = null_mut();
    (*me).anim_time = 0.0;
    (*me).anim_pos = 0.0;
    (*me).flash_time = 0.0;
    (*me).flash_pos = 0.0;
    (*me).dir = 0;

    core::mem::swap(&mut (*me).ui, &mut data.ui);

    (*me).elapsed = data.elapsed;
    (*me).pressed_mouse_button = 0;

    midend_set_timer(me);

    if !(*me).drawstate.is_null() {
        (g(me).free_drawstate.unwrap())((*me).drawing, (*me).drawstate);
    }
    (*me).drawstate = (g(me).new_drawstate.unwrap())((*me).drawing, current(me));
    (*me).first_draw = true;
    midend_size_new_drawstate(me);
    notify_id_change(me);

    None
}

/// Loads a save file. Returns what is wrong with it, or null.
///
/// # Safety
/// `read` must fill the buffer it is given, or return false at the end.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn midend_deserialise(
    me: *mut Midend,
    read: ReadFn,
    rctx: *mut c_void,
) -> *const c_char {
    message(midend_deserialise_internal(
        me,
        &mut |buf| read(rctx, buf.as_mut_ptr() as *mut c_void, buf.len() as c_int),
        None,
    ))
}

/// Reads enough of a save file to say which puzzle it is of: its name,
/// for the caller to free, in `*name`. Returns what is wrong with the
/// file, or null.
///
/// # Safety
/// `name` must point to somewhere to put the answer; `read` as above.
#[cfg_attr(test, no_mangle)]
pub unsafe extern "C" fn identify_game(
    name: *mut *mut c_char,
    read: ReadFn,
    rctx: *mut c_void,
) -> *const c_char {
    let mut read = |buf: &mut [u8]| read(rctx, buf.as_mut_ptr() as *mut c_void, buf.len() as c_int);
    let mut started = false;
    *name = null_mut();

    // A file with no name in it ends before this loop does.
    loop {
        let (key, val) = match read_line(&mut read) {
            Line::Pair(key, val) => (key, val),
            Line::End => return if started { ENDED_EARLY } else { NOT_A_SAVE }.as_ptr(),
            Line::Malformed => return if started { BADLY_FORMATTED } else { NOT_A_SAVE }.as_ptr(),
        };
        if !started {
            if key != b"SAVEFILE" || val != SERIALISE_MAGIC {
                return NOT_A_SAVE.as_ptr();
            }
            started = true;
        } else if key == b"VERSION" {
            if val != SERIALISE_VERSION {
                return WRONG_VERSION.as_ptr();
            }
        } else if key == b"GAME" {
            *name = sys::c_string(&val);
            return null();
        }
    }
}

/// The parameters of the preset numbered `id` as text; the mid-end's.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_android_preset_menu_get_encoded_params(
    me: *mut Midend,
    id: c_int,
) -> *const c_char {
    assert!(id >= 0 && (id as usize) < (&(*me).encoded_presets).len());
    (&(*me).encoded_presets)[id as usize]
}

/// Shows or hides the keyboard cursor, in puzzles that can.
#[cfg_attr(test, no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn midend_android_cursor_visibility(me: *mut Midend, visible: c_int) {
    if let Some(f) = g(me).android_cursor_visibility {
        f((*me).ui, visible);
    }
}

// ----------------------------------------------------------------------
// Preferences.

/// Gives a `game_ui` the preferences the mid-end is keeping.
unsafe fn midend_apply_prefs(me: *mut Midend, ui: *mut game_ui) {
    let saved = (*me).be_prefs.clone();
    let mut pos = 0;
    let err = midend_deserialise_prefs(me, ui, &mut |buf| {
        if buf.len() > saved.len() - pos {
            return false;
        }
        buf.copy_from_slice(&saved[pos..pos + buf.len()]);
        pos += buf.len();
        true
    });
    // It was written here, so it cannot be wrong.
    assert!(err.is_none(), "Bad internal serialisation of preferences");
}

/// The preferences as a configuration box: the mid-end's one, then the
/// puzzle's, read from `ui`, or the game's own, or a fresh one.
unsafe fn midend_get_prefs(me: *mut Midend, ui: *mut game_ui) -> *mut config_item {
    let mut be_prefs: *mut config_item = null_mut();
    let mut n_be_prefs = 0;
    if let Some(get_prefs) = g(me).get_prefs {
        if !ui.is_null() {
            be_prefs = get_prefs(ui);
        } else if !(*me).ui.is_null() {
            be_prefs = get_prefs((*me).ui);
        } else {
            let tmp_ui = (g(me).new_ui.unwrap())(null());
            be_prefs = get_prefs(tmp_ui);
            (g(me).free_ui.unwrap())(tmp_ui);
        }
        while (*be_prefs.add(n_be_prefs)).type_ != ffi::C_END {
            n_be_prefs += 1;
        }
    }

    let all_prefs = new_config(1 + n_be_prefs);
    (*all_prefs).name = c"Keyboard shortcuts without Ctrl".as_ptr();
    (*all_prefs).kw = c"one-key-shortcuts".as_ptr();
    (*all_prefs).type_ = ffi::C_BOOLEAN;
    (*all_prefs).u.boolean.bval = (*me).one_key_shortcuts;
    if !be_prefs.is_null() {
        // The items move to the new list, strings and all.
        core::ptr::copy_nonoverlapping(be_prefs, all_prefs.add(1), n_be_prefs);
        sys::free(be_prefs as *mut c_void);
    }
    all_prefs
}

/// Takes the preferences from a filled-in box, and keeps the puzzle's
/// as a preferences file for the `game_ui`s to come.
unsafe fn midend_set_prefs(me: *mut Midend, mut ui: *mut game_ui, all_prefs: *mut config_item) {
    let mut tmpui: *mut game_ui = null_mut();

    (*me).one_key_shortcuts = (*all_prefs).u.boolean.bval;

    if g(me).get_prefs.is_some() {
        if ui.is_null() {
            tmpui = (g(me).new_ui.unwrap())(null());
            ui = tmpui;
        }
        (g(me).set_prefs.unwrap())(ui, all_prefs.add(1));
    }

    let mut buf = Vec::new();
    midend_serialise_prefs(me, ui, &mut |bytes| buf.extend_from_slice(bytes));
    (*me).be_prefs = buf;

    if !tmpui.is_null() {
        (g(me).free_ui.unwrap())(tmpui);
    }
}

/// Writes the preferences as a file: a line for each, its keyword, an
/// equals sign and its value. A new line inside a value is followed by
/// a space, to show that the value goes on.
unsafe fn midend_serialise_prefs(me: *mut Midend, ui: *mut game_ui, out: &mut dyn FnMut(&[u8])) {
    let cfg = midend_get_prefs(me, ui);
    assert!(!cfg.is_null());

    let mut it = cfg;
    while (*it).type_ != ffi::C_END {
        let kw = cbytes((*it).kw);
        assert!(kw.iter().all(|&c| c.is_ascii_lowercase() || c == b'-'));
        out(kw);
        out(b"=");

        match (*it).type_ {
            ffi::C_BOOLEAN => out(if (*it).u.boolean.bval { b"true" } else { b"false" }),
            ffi::C_STRING => {
                for &c in cbytes((*it).u.string.sval) {
                    out(&[c]);
                    if c == b'\n' {
                        out(b" ");
                    }
                }
            }
            ffi::C_CHOICES => {
                // The keywords come with their separator in front of
                // each: ":easy:hard".
                let kws = cbytes((*it).u.choices.choicekws);
                let choice = kws[1..].split(|&c| c == kws[0]).nth((*it).u.choices.selected as usize);
                out(choice.expect("Value out of range in C_CHOICES"));
            }
            _ => {}
        }
        out(b"\n");
        it = it.add(1);
    }
    misc::free_cfg(cfg);
}

/// Reads a preferences file and takes the preferences in it. Lines
/// starting with `#` and empty lines are passed over, and so are
/// keywords this version does not know. Returns what is wrong with the
/// file, having changed nothing, or None.
unsafe fn midend_deserialise_prefs(
    me: *mut Midend,
    ui: *mut game_ui,
    read: &mut dyn FnMut(&mut [u8]) -> bool,
) -> Option<&'static CStr> {
    let cfg = midend_get_prefs(me, ui);
    let errmsg = read_prefs(cfg, read);
    if errmsg.is_none() {
        midend_set_prefs(me, ui, cfg);
    }
    misc::free_cfg(cfg);
    errmsg
}

/// The text being read from a preferences file. As in the C, starting
/// again only sets the length: the old text stays until something is
/// added, so a value of nothing at all reads as the text before it,
/// which is its own keyword (see `docs/UPSTREAM_BUGS.md`).
struct PrefsText {
    /// What a C string function would see.
    data: Vec<u8>,
    len: usize,
}

impl PrefsText {
    fn append(&mut self, c: u8) {
        self.data.truncate(self.len);
        self.data.push(c);
        self.len += 1;
    }

    /// The text as a C string: up to the first zero byte.
    fn text(&self) -> &[u8] {
        let end = self.data.iter().position(|&c| c == 0).unwrap_or(self.data.len());
        &self.data[..end]
    }
}

unsafe fn read_prefs(
    cfg: *mut config_item,
    read: &mut dyn FnMut(&mut [u8]) -> bool,
) -> Option<&'static CStr> {
    let mut buf = PrefsText { data: Vec::new(), len: 0 };
    let mut c = [0u8; 1];
    let mut ungot: Option<u8> = None;
    let mut eof = false;

    while !eof {
        // The end of the file at the start of a line is the proper end.
        if let Some(u) = ungot.take() {
            c[0] = u;
        } else if !read(&mut c) {
            return None;
        }

        if c[0] == b'#' || c[0] == b'\n' {
            while c[0] != b'\n' {
                if !read(&mut c) {
                    return None;
                }
            }
            continue;
        }

        buf.len = 0;
        loop {
            buf.append(c[0]);
            if !read(&mut c) {
                return Some(c"Partial line at end of preferences file");
            }
            if c[0] == b'\n' {
                return Some(c"Expected '=' after keyword");
            }
            if c[0] == b'=' {
                break;
            }
        }

        // The last item with this keyword, if any.
        let mut it: *mut config_item = null_mut();
        let mut i = cfg;
        while (*i).type_ != ffi::C_END {
            if buf.text() == cbytes((*i).kw) {
                it = i;
            }
            i = i.add(1);
        }

        buf.len = 0;
        loop {
            if !read(&mut c) {
                // No new line at the end of the file is forgiven.
                eof = true;
                break;
            } else if c[0] == b'\n' {
                // The end of the value, unless a space follows.
                if read(&mut c) {
                    if c[0] == b' ' {
                        buf.append(b'\n');
                        continue;
                    }
                    ungot = Some(c[0]);
                } else {
                    eof = true;
                }
                break;
            } else {
                buf.append(c[0]);
            }
        }

        if it.is_null() {
            continue;
        }
        match (*it).type_ {
            ffi::C_BOOLEAN => {
                (*it).u.boolean.bval = match buf.text() {
                    b"true" => true,
                    b"false" => false,
                    _ => return Some(c"Value for boolean was not 'true' or 'false'"),
                };
            }
            ffi::C_STRING => {
                sys::free((*it).u.string.sval as *mut c_void);
                (*it).u.string.sval = sys::c_string(buf.text());
                buf.data.clear();
                buf.len = 0;
            }
            ffi::C_CHOICES => {
                let kws = cbytes((*it).u.choices.choicekws);
                let value = &buf.data[..buf.len];
                match kws[1..].split(|&c| c == kws[0]).position(|kw| kw == value) {
                    Some(n) => (*it).u.choices.selected = n as c_int,
                    None => return Some(c"Invalid value for enumeration"),
                }
            }
            _ => {}
        }
    }
    None
}

// ----------------------------------------------------------------------
// The mid-end as a front end written in Rust holds it: owned, and with
// nothing of C in what goes in or comes out.

/// What a refusal says. Refusals are text that is never freed.
fn refusal(why: *const c_char) -> Result<(), &'static CStr> {
    if why.is_null() {
        Ok(())
    } else {
        // SAFETY: the mid-end and the puzzles refuse with literals.
        Err(unsafe { CStr::from_ptr(why) })
    }
}

/// Text made for the caller to free, copied and freed.
///
/// # Safety
/// `text` must be null or a string from the engine's heap that nothing
/// else will use.
unsafe fn taken(text: *mut c_char) -> Option<Vec<u8>> {
    if text.is_null() {
        return None;
    }
    let ret = cbytes(text).to_vec();
    sys::free(text as *mut c_void);
    Some(ret)
}

/// The bytes of a C string, or none for null.
///
/// # Safety
/// `text` must be null or a string that lives for `'a`.
unsafe fn lent<'a>(text: *const c_char) -> &'a [u8] {
    if text.is_null() {
        b""
    } else {
        cbytes(text)
    }
}

/// What is left of something being read.
struct Reader<'a>(&'a [u8]);

unsafe extern "C" fn read_slice(ctx: *mut c_void, buf: *mut c_void, len: c_int) -> bool {
    let rest = &mut *(ctx as *mut Reader);
    if len < 0 || len as usize > rest.0.len() {
        return false;
    }
    let (now, later) = rest.0.split_at(len as usize);
    core::ptr::copy_nonoverlapping(now.as_ptr(), buf as *mut u8, now.len());
    rest.0 = later;
    true
}

unsafe extern "C" fn write_vec(ctx: *mut c_void, buf: *const c_void, len: c_int) {
    let out = &mut *(ctx as *mut Vec<u8>);
    out.extend_from_slice(core::slice::from_raw_parts(buf as *const u8, len.max(0) as usize));
}

/// The name of the puzzle a saved game is of, as the save has it.
pub fn identify(save: &[u8]) -> Result<Vec<u8>, &'static CStr> {
    let mut name: *mut c_char = null_mut();
    let mut rest = Reader(save);
    // SAFETY: the reader is what `read_slice` takes; a name that comes
    // back is ours to free.
    unsafe {
        refusal(identify_game(&mut name, read_slice, &mut rest as *mut Reader as *mut c_void))?;
        Ok(taken(name).unwrap_or_default())
    }
}

/// An entry of the menu of presets.
pub struct Preset {
    /// How many submenus deep it is.
    pub depth: c_int,
    pub title: Vec<u8>,
    /// The preset's parameters as text. `None` for a submenu, whose
    /// entries follow it one level deeper.
    pub params: Option<Vec<u8>>,
}

/// A key the game wants on screen.
pub struct Key {
    pub button: c_int,
    pub label: Vec<u8>,
    pub needs_arrows: bool,
}

/// What kind of thing an item of a configuration box holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Text,
    Choice,
    Flag,
    /// Nothing the player can change.
    Other,
}

/// What an item of a configuration box holds.
pub enum Value<'a> {
    Text(&'a [u8]),
    /// The number of the choice selected, and the puzzle's list of
    /// them, which begins with its delimiter.
    Choice {
        selected: c_int,
        names: &'a [u8],
    },
    Flag(bool),
    Other,
}

/// An item of a configuration box.
pub struct Entry<'a> {
    pub name: &'a [u8],
    /// The item's keyword. Only preferences have one.
    pub keyword: &'a [u8],
    pub value: Value<'a>,
}

/// A configuration box from `Play::config`: a title and items, which
/// may be changed and then handed back to the game that gave it.
pub struct Config {
    which: c_int,
    game: *const game,
    title: Vec<u8>,
    items: *mut config_item,
    len: usize,
}

impl Drop for Config {
    fn drop(&mut self) {
        // SAFETY: the items are this box's alone.
        unsafe { misc::free_cfg(self.items) }
    }
}

impl Config {
    pub fn title(&self) -> &[u8] {
        &self.title
    }

    /// How many items there are.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn item(&self, i: usize) -> Option<*mut config_item> {
        // SAFETY: there are `len` items before the one that ends them.
        (i < self.len).then(|| unsafe { self.items.add(i) })
    }

    /// The kind of item `i`; `None` if there are not that many.
    pub fn kind(&self, i: usize) -> Option<Kind> {
        // SAFETY: the item is one of the box's.
        Some(match unsafe { (*self.item(i)?).type_ } {
            ffi::C_STRING => Kind::Text,
            ffi::C_CHOICES => Kind::Choice,
            ffi::C_BOOLEAN => Kind::Flag,
            _ => Kind::Other,
        })
    }

    /// Item `i`; `None` if there are not that many.
    pub fn entry(&self, i: usize) -> Option<Entry<'_>> {
        let kind = self.kind(i)?;
        // SAFETY: the item is one of the box's; the part of the union
        // read is the one its type says; its strings live while the box
        // is not changed, which the borrow sees to.
        unsafe {
            let item = &*self.item(i)?;
            Some(Entry {
                name: lent(item.name),
                // The puzzles leave the field unset in every other kind
                // of box.
                keyword: if self.which == CFG_PREFS { lent(item.kw) } else { b"" },
                value: match kind {
                    Kind::Text => Value::Text(lent(item.u.string.sval)),
                    Kind::Choice => Value::Choice {
                        selected: item.u.choices.selected,
                        names: lent(item.u.choices.choicenames),
                    },
                    Kind::Flag => Value::Flag(item.u.boolean.bval),
                    Kind::Other => Value::Other,
                },
            })
        }
    }

    /// Puts `text` into item `i` if it holds text. Says whether it did.
    pub fn set_text(&mut self, i: usize, text: &[u8]) -> bool {
        if self.kind(i) != Some(Kind::Text) {
            return false;
        }
        // SAFETY: the item holds a string from the engine's heap, or null.
        unsafe {
            let item = &mut *self.item(i).unwrap();
            sys::free(item.u.string.sval as *mut c_void);
            item.u.string.sval = sys::c_string(text.split(|&c| c == 0).next().unwrap_or(b""));
        }
        true
    }

    /// Selects a choice in item `i` if it is one. Says whether it did.
    pub fn set_choice(&mut self, i: usize, selected: c_int) -> bool {
        if self.kind(i) != Some(Kind::Choice) {
            return false;
        }
        // SAFETY: the item is a choice.
        unsafe { (*self.item(i).unwrap()).u.choices.selected = selected }
        true
    }

    /// Sets item `i` if it is a flag. Says whether it did.
    pub fn set_flag(&mut self, i: usize, on: bool) -> bool {
        if self.kind(i) != Some(Kind::Flag) {
            return false;
        }
        // SAFETY: the item is a flag.
        unsafe { (*self.item(i).unwrap()).u.boolean.bval = on }
        true
    }
}

/// A mid-end that has no game yet: what can be done to it before one is
/// made or loaded.
pub struct Fresh<H: Host + 'static>(Play<H>);

impl<H: Host + 'static> Fresh<H> {
    /// A mid-end for puzzle `g`, shown by `host`, which it keeps.
    pub fn new(host: H, g: &'static game) -> Fresh<H> {
        // `Box::into_raw` never gives null.
        let host = core::ptr::NonNull::new(Box::into_raw(Box::new(host))).unwrap();
        // SAFETY: the host is in a box of its own, which is freed after
        // the mid-end (see `Play`), and is reached from outside only by
        // `Play::host` and `Play::host_mut`, never while a call on the
        // mid-end runs. The puzzle is there for good.
        let me = unsafe { midend_create(host.as_ptr(), g, true) };
        Fresh(Play { me: core::ptr::NonNull::new(me).unwrap(), host })
    }

    /// The front end.
    pub fn host_mut(&mut self) -> &mut H {
        self.0.host_mut()
    }

    /// Takes the player's preferences from their saved text.
    pub fn load_prefs(&mut self, prefs: &[u8]) -> Result<(), &'static CStr> {
        self.0.load_prefs(prefs)
    }

    /// Sets the parameters of the game to be made from their text, or
    /// leaves the puzzle's own if there is none.
    pub fn set_params(&mut self, text: Option<&[u8]>) -> Result<(), &'static CStr> {
        let me = self.0.me();
        // SAFETY: the mid-end is live; the parameters are freed as the
        // puzzle made them.
        unsafe {
            let g = g(me);
            let params = (g.default_params.unwrap())();
            if let Some(text) = text {
                (g.decode_params.unwrap())(params, terminated(text).as_ptr() as *const c_char);
            }
            let refused = refusal((g.validate_params.unwrap())(params, true));
            if refused.is_ok() {
                midend_set_params(me, params);
            }
            (g.free_params.unwrap())(params);
            refused
        }
    }

    /// Sets what the game is to be made from: parameters, with or
    /// without a seed or a description after them.
    pub fn game_id(&mut self, id: &[u8]) -> Result<(), &'static CStr> {
        // SAFETY: the mid-end is live and the text ends with its NUL.
        unsafe { refusal(midend_game_id(self.0.me(), terminated(id).as_ptr() as *const c_char)) }
    }

    /// Likewise, where a text with no separator in it is a seed.
    pub fn seed(&mut self, id: &[u8]) -> Result<(), &'static CStr> {
        self.0.game_id_as(id, DEF_SEED, false)
    }

    /// Likewise, where it is a description.
    pub fn desc(&mut self, id: &[u8]) -> Result<(), &'static CStr> {
        self.0.game_id_as(id, DEF_DESC, false)
    }

    /// Makes the game.
    pub fn start(mut self) -> Play<H> {
        self.0.new_game();
        self.0
    }

    /// Takes up a saved game.
    pub fn load(mut self, save: &[u8]) -> Result<Play<H>, &'static CStr> {
        self.0.load(save)?;
        Ok(self.0)
    }
}

/// A mid-end with a game in play, which is released when this is
/// dropped.
///
/// It keeps its front end, the host, which it calls while a call here
/// is running; between calls the host can be looked at and changed
/// through `host` and `host_mut`. So that the two never meet, every
/// call that reaches the mid-end takes `&mut self`.
pub struct Play<H: Host + 'static> {
    me: core::ptr::NonNull<Midend>,
    host: core::ptr::NonNull<H>,
}

impl<H: Host + 'static> Drop for Play<H> {
    fn drop(&mut self) {
        // SAFETY: both are this one's alone. The mid-end goes first: it
        // calls the host as it goes.
        unsafe {
            midend_free(self.me.as_ptr());
            drop(Box::from_raw(self.host.as_ptr()));
        }
    }
}

// SAFETY, for every block below that says no more: the pointer is to a
// live mid-end (see `Fresh::new`), which has a game (see `Fresh`), and
// what the mid-end is given or gives back is as its functions say.
impl<H: Host + 'static> Play<H> {
    fn me(&self) -> *mut Midend {
        self.me.as_ptr()
    }

    /// The front end.
    pub fn host(&self) -> &H {
        // SAFETY: the mid-end uses the host only inside calls on this
        // `Play`, which need it whole (`&mut self`).
        unsafe { self.host.as_ref() }
    }

    pub fn host_mut(&mut self) -> &mut H {
        // SAFETY: as in `host`.
        unsafe { self.host.as_mut() }
    }

    /// The puzzle.
    pub fn game(&self) -> &'static game {
        // SAFETY: the mid-end is live, and was made with a puzzle that
        // is there for good.
        unsafe { &*(*self.me()).ourgame }
    }

    /// The mid-end as the `midend_*` functions take it, for the tests.
    #[cfg(test)]
    pub fn as_ptr(&self) -> *mut Midend {
        self.me()
    }

    fn load_prefs(&mut self, prefs: &[u8]) -> Result<(), &'static CStr> {
        let mut rest = Reader(prefs);
        unsafe { refusal(midend_load_prefs(self.me(), read_slice, &mut rest as *mut Reader as *mut c_void)) }
    }

    fn load(&mut self, save: &[u8]) -> Result<(), &'static CStr> {
        let mut rest = Reader(save);
        unsafe { refusal(midend_deserialise(self.me(), read_slice, &mut rest as *mut Reader as *mut c_void)) }
    }

    fn game_id_as(&mut self, id: &[u8], defmode: c_int, validate_only: bool) -> Result<(), &'static CStr> {
        let id = terminated(id);
        unsafe {
            refusal(midend_game_id_int(
                self.me(),
                id.as_ptr() as *const c_char,
                defmode,
                validate_only as c_int,
            ))
        }
    }

    /// Whether a game could be made from `id`, where a text with no
    /// separator in it is a seed (or, if `desc`, a description).
    /// Nothing is changed.
    pub fn check_id(&mut self, id: &[u8], desc: bool) -> Result<(), &'static CStr> {
        self.game_id_as(id, if desc { DEF_DESC } else { DEF_SEED }, true)
    }

    /// Takes the player's preferences from their saved text.
    pub fn set_prefs(&mut self, prefs: &[u8]) -> Result<(), &'static CStr> {
        self.load_prefs(prefs)
    }

    /// The player's preferences as text to save.
    pub fn prefs(&mut self) -> Vec<u8> {
        let mut out = Vec::new();
        unsafe { midend_save_prefs(self.me(), write_vec, &mut out as *mut Vec<u8> as *mut c_void) };
        out
    }

    /// The game as a save file.
    pub fn serialise(&mut self) -> Vec<u8> {
        let mut out = Vec::new();
        unsafe { midend_serialise(self.me(), write_vec, &mut out as *mut Vec<u8> as *mut c_void) };
        out
    }

    /// Makes another game.
    pub fn new_game(&mut self) {
        unsafe { midend_new_game(self.me()) }
    }

    pub fn restart(&mut self) {
        unsafe { midend_restart_game(self.me()) }
    }

    /// Solves the game, or says why not.
    pub fn solve(&mut self) -> Result<(), &'static CStr> {
        unsafe { refusal(midend_solve(self.me())) }
    }

    /// Picks the largest tile size at which the puzzle fits into `maxw`
    /// by `maxh`, and returns the size the puzzle then is.
    pub fn size(&mut self, maxw: c_int, maxh: c_int) -> (c_int, c_int) {
        let (mut w, mut h) = (maxw, maxh);
        unsafe { midend_size(self.me(), &mut w, &mut h, true, 1.0) };
        (w, h)
    }

    pub fn tilesize(&mut self) -> c_int {
        unsafe { midend_tilesize(self.me()) }
    }

    /// The puzzle's colours, three numbers from 0 to 1 for each.
    pub fn colours(&mut self) -> Vec<f32> {
        unsafe {
            let mut n: c_int = 0;
            let colours = midend_colours(self.me(), &mut n);
            let ret = core::slice::from_raw_parts(colours, 3 * n.max(0) as usize).to_vec();
            sys::free(colours as *mut c_void);
            ret
        }
    }

    /// A key, a click or a touch. What the mid-end made of it.
    pub fn key(&mut self, x: c_int, y: c_int, button: c_int) -> c_int {
        unsafe { midend_process_key(self.me(), x, y, button) }
    }

    /// Draws what has changed.
    pub fn redraw(&mut self) {
        unsafe { midend_redraw(self.me()) }
    }

    /// Draws everything.
    pub fn force_redraw(&mut self) {
        unsafe { midend_force_redraw(self.me()) }
    }

    /// Moves animations and the clock on by `seconds`.
    pub fn timer(&mut self, seconds: f32) {
        unsafe { midend_timer(self.me(), seconds) }
    }

    pub fn can_undo(&mut self) -> bool {
        unsafe { midend_can_undo(self.me()) }
    }

    pub fn can_redo(&mut self) -> bool {
        unsafe { midend_can_redo(self.me()) }
    }

    pub fn wants_statusbar(&mut self) -> bool {
        unsafe { midend_wants_statusbar(self.me()) }
    }

    /// Whether the game is won (above zero), lost (below) or in play.
    pub fn status(&mut self) -> c_int {
        unsafe { midend_status(self.me()) }
    }

    /// The parameters in play as text, in full or only what shapes the
    /// puzzle.
    pub fn params(&mut self, full: bool) -> Vec<u8> {
        unsafe { taken(midend_get_current_params(self.me(), full as c_int)) }.unwrap_or_default()
    }

    pub fn game_id(&mut self) -> Option<Vec<u8>> {
        unsafe { taken(midend_get_game_id(self.me())) }
    }

    pub fn random_seed(&mut self) -> Option<Vec<u8>> {
        unsafe { taken(midend_get_random_seed(self.me())) }
    }

    /// What a select key would do now, in a word or two.
    pub fn key_label(&mut self, button: c_int) -> &'static CStr {
        // Labels are literals of the puzzles'.
        unsafe {
            let label = midend_current_key_label(self.me(), button);
            if label.is_null() {
                c""
            } else {
                CStr::from_ptr(label)
            }
        }
    }

    /// Where the keyboard cursor is: x, y, width and height. `None` if
    /// the puzzle has none showing.
    pub fn cursor(&mut self) -> Option<[c_int; 4]> {
        let mut out = [0; 4];
        let [x, y, w, h] = &mut out;
        unsafe { midend_get_cursor_location(self.me(), x, y, w, h) }.then_some(out)
    }

    pub fn set_cursor_visible(&mut self, visible: bool) {
        unsafe { midend_android_cursor_visibility(self.me(), visible as c_int) }
    }

    /// The game written out as text, if this puzzle can do that now.
    pub fn text(&mut self) -> Option<Vec<u8>> {
        unsafe {
            if !midend_can_format_as_text_now(self.me()) {
                return None;
            }
            taken(midend_text_format(self.me()))
        }
    }

    /// The menu of presets, submenus before their entries.
    pub fn presets(&mut self) -> Vec<Preset> {
        unsafe fn walk(me: *mut Midend, menu: *mut PresetMenu, depth: c_int, out: &mut Vec<Preset>) {
            for i in 0..(*menu).n_entries.max(0) as usize {
                let e = &*(*menu).entries.add(i);
                let title = lent(e.title).to_vec();
                if e.submenu.is_null() {
                    let params = lent(midend_android_preset_menu_get_encoded_params(me, e.id)).to_vec();
                    out.push(Preset { depth, title, params: Some(params) });
                } else {
                    out.push(Preset { depth, title, params: None });
                    walk(me, e.submenu, depth + 1, out);
                }
            }
        }
        let mut out = Vec::new();
        // The menu is the mid-end's own, and stays whole meanwhile.
        unsafe { walk(self.me(), midend_get_presets(self.me(), null_mut()), 0, &mut out) };
        out
    }

    /// The keys the game wants on screen, after the arrow mode (0 none,
    /// 1 arrows only, 2 arrows and select, 3 arrows and both selects, 4
    /// with diagonals).
    pub fn keys(&mut self) -> (c_int, Vec<Key>) {
        let (mut n, mut arrow_mode) = (0, 0);
        let mut out = Vec::new();
        // The keys are ours to free.
        unsafe {
            let keys = midend_request_keys(self.me(), &mut n, &mut arrow_mode);
            if !keys.is_null() {
                for k in core::slice::from_raw_parts(keys, n.max(0) as usize) {
                    out.push(Key {
                        button: k.button,
                        label: lent(k.label).to_vec(),
                        needs_arrows: k.needs_arrows != 0,
                    });
                }
                misc::free_keys(keys, n);
            }
        }
        (arrow_mode, out)
    }

    /// Configuration box `which`: the puzzle's settings, a seed, a
    /// description or the player's preferences (`CFG_SETTINGS` and so
    /// on). `None` for any other number.
    pub fn config(&mut self, which: c_int) -> Option<Config> {
        if !(CFG_SETTINGS..=CFG_PREFS).contains(&which) {
            return None;
        }
        // The title and the items are ours to free.
        unsafe {
            let mut title: *mut c_char = null_mut();
            let items = midend_get_config(self.me(), which, &mut title);
            let title = taken(title).unwrap_or_default();
            if items.is_null() {
                return None;
            }
            let mut len = 0;
            while (*items.add(len)).type_ != ffi::C_END {
                len += 1;
            }
            Some(Config { which, game: (*self.me()).ourgame, title, items, len })
        }
    }

    /// Whether `config` is box `which` of this game's puzzle: a box of
    /// another kind, or another puzzle's, would be read as what it is
    /// not.
    fn owns(&self, config: &Config, which: c_int) -> bool {
        // SAFETY: the mid-end is live.
        config.which == which && core::ptr::eq(config.game, unsafe { (*self.me()).ourgame })
    }

    /// The parameters a settings box of this game's stands for, as text,
    /// unless the puzzle will not have them.
    pub fn encoded_params(&mut self, config: &Config) -> Result<Vec<u8>, &'static CStr> {
        if !self.owns(config, CFG_SETTINGS) {
            return Err(c"Not this puzzle's settings");
        }
        unsafe {
            let mut encoded: *mut c_char = null_mut();
            let refused = refusal(midend_config_to_encoded_params(self.me(), config.items, &mut encoded));
            let encoded = taken(encoded);
            refused.map(|()| encoded.unwrap_or_default())
        }
    }

    /// Puts a box of this game's into effect: settings and a seed or a
    /// description are for the next game, preferences for this one.
    pub fn set_config(&mut self, config: &Config) -> Result<(), &'static CStr> {
        if !self.owns(config, config.which) {
            return Err(c"Not this puzzle's settings");
        }
        unsafe { refusal(midend_set_config(self.me(), config.which, config.items)) }
    }
}

#[cfg(test)]
mod tests {
    use crate::game::GameTable;
    use crate::harness::{assert_same, Session};
    use crate::list::gamelist;

    macro_rules! c_games {
        ($($name:ident)*) => {
            extern "C" {
                $(static $name: GameTable;)*
            }

            const C_NAMES: &[&str] = &[$(stringify!($name)),*];

            /// The C puzzles, in the order of `gamelist`.
            fn c_games() -> Vec<&'static GameTable> {
                vec![$(unsafe { &*core::ptr::addr_of!($name) }),*]
            }
        };
    }

    c_games! {
        cref_blackbox cref_bridges cref_cube cref_dominosa cref_fifteen cref_filling cref_flip cref_flood
        cref_galaxies cref_guess cref_inertia cref_keen cref_lightup cref_loopy cref_magnets cref_map
        cref_mines cref_mosaic cref_net cref_netslide cref_palisade cref_pattern cref_pearl cref_pegs
        cref_range cref_rect cref_samegame cref_signpost cref_singles cref_sixteen cref_slant cref_solo
        cref_tents cref_towers cref_tracks cref_twiddle cref_undead cref_unequal cref_unruly cref_untangle
    }

    use core::ffi::CStr;

    fn rust_games() -> Vec<&'static GameTable> {
        gamelist.iter().map(|g| unsafe { &*(g.0 as *const GameTable) }).collect()
    }

    /// Plays one puzzle in C on the C mid-end and in Rust on this one,
    /// through ordinary play and through everything the mid-end does
    /// for itself, and requires the two never to differ.
    fn compare(c: &'static GameTable, rust: &'static GameTable, seed: u32) {
        let name = unsafe { CStr::from_ptr(rust.0.name) }.to_string_lossy();
        let what = format!("{name} seed {seed}");
        let game_seed = format!("midend{seed}");
        let mut a = Session::new(c, None, &game_seed);
        let mut b = Session::new(rust, None, &game_seed);
        assert!(!a.on_rust_stack() && b.on_rust_stack());
        for round in 0..4 {
            a.midend(seed * 16 + round, 12);
            b.midend(seed * 16 + round, 12);
            assert_same(&what, &a.transcript(), &b.transcript());
            a.run(seed * 16 + round, 6, "");
            b.run(seed * 16 + round, 6, "");
            assert_same(&what, &a.transcript(), &b.transcript());
        }
    }

    /// A tool, not a test: writes down what each puzzle draws, for
    /// `tools/preview.py` to make pictures from. It does nothing unless
    /// `PUZZLES_PREVIEW_DIR` names a folder to write to;
    /// `PUZZLES_PREVIEW_PLAY` is how many random moves to make first
    /// (30 unless given).
    #[test]
    #[ignore = "a tool: writes the files tools/preview.py draws from"]
    fn write_previews() {
        let Some(dir) = std::env::var_os("PUZZLES_PREVIEW_DIR") else { return };
        let dir = std::path::PathBuf::from(dir);
        let play = std::env::var("PUZZLES_PREVIEW_PLAY").ok().and_then(|v| v.parse().ok()).unwrap_or(30);
        for (name, game) in C_NAMES.iter().zip(rust_games()) {
            // `PUZZLES_PREVIEW_ONLY` names one puzzle to write, and
            // `PUZZLES_PREVIEW_PARAMS` then gives its settings.
            let only = std::env::var("PUZZLES_PREVIEW_ONLY").ok();
            if only.as_deref().is_some_and(|only| only != name.trim_start_matches("cref_")) {
                continue;
            }
            let params = only.and_then(|_| std::env::var("PUZZLES_PREVIEW_PARAMS").ok());
            let mut s = Session::new(game, params.as_deref(), "preview");
            let name = name.trim_start_matches("cref_");
            let side = std::env::var("PUZZLES_PREVIEW_SIZE").ok().and_then(|v| v.parse::<i32>().ok());
            let extras = std::env::var_os("PUZZLES_PREVIEW_EXTRAS").is_some();
            if std::env::var_os("PUZZLES_PREVIEW_LOOK").is_some() {
                // The app's look (see `ffi::APP_LOOK`).
                s.key(-1, -1, crate::ffi::APP_LOOK);
            }
            // `PUZZLES_PREVIEW_INCR` also writes `<name>.incr.txt`: the
            // same game given its size first and played afterwards, so
            // that its picture is built up a move at a time as on a
            // screen. Anything that differs from the picture drawn in
            // one go is a move leaving something behind.
            let incr = std::env::var_os("PUZZLES_PREVIEW_INCR").is_some();
            if incr {
                s.fit(side.unwrap_or(500), side.unwrap_or(500), true, 1.0);
            }
            s.run(7, play, "");
            if incr {
                // The script above changes the size now and then, which
                // draws everything afresh: so settle on one size, and
                // then touch squares and press keys all over.
                let (_, w, h) = s.fit(side.unwrap_or(500), side.unwrap_or(500), true, 1.0);
                let mut seed = 12345u32;
                let mut next = |limit: i32| {
                    seed = seed.wrapping_mul(1103515245).wrapping_add(12345);
                    ((seed >> 16) % limit as u32) as i32
                };
                for _ in 0..4 * play {
                    let (x, y) = (next(w.max(1)), next(h.max(1)));
                    match next(6) {
                        0 | 1 => {
                            s.key(x, y, crate::ffi::LEFT_BUTTON);
                            s.key(x, y, crate::ffi::LEFT_RELEASE);
                        }
                        2 => {
                            s.key(x, y, crate::ffi::RIGHT_BUTTON);
                            s.key(x, y, crate::ffi::RIGHT_RELEASE);
                        }
                        3 => {
                            let (x2, y2) = (next(w.max(1)), next(h.max(1)));
                            s.key(x, y, crate::ffi::LEFT_BUTTON);
                            s.key(x2, y2, crate::ffi::LEFT_DRAG);
                            s.key(x2, y2, crate::ffi::LEFT_RELEASE);
                        }
                        4 => s.key(-1, -1, crate::ffi::CURSOR_UP + next(4)),
                        _ => {
                            s.key(-1, -1, if next(2) == 0 { crate::ffi::CURSOR_SELECT } else { b'u' as i32 })
                        }
                    }
                }
                std::fs::write(dir.join(format!("{name}.incr.txt")), s.transcript()).unwrap();
            }
            if extras {
                // What only the app asks for (see `ffi::APP_EXTRAS_ON`).
                s.key(-1, -1, crate::ffi::APP_EXTRAS_ON);
            }
            if let Some(glyphs) =
                std::env::var("PUZZLES_PREVIEW_GLYPHS").ok().and_then(|v| v.parse::<i32>().ok())
            {
                // Dots for numbers (1), icons for labels (2) or both (3).
                s.key(-1, -1, crate::ffi::APP_GLYPHS + glyphs);
            }
            if let Some(held) = std::env::var("PUZZLES_PREVIEW_HOLD").ok().and_then(|v| v.bytes().next()) {
                // The value held ready, whose squares are ringed.
                s.key(-1, -1, crate::ffi::APP_HOLD + held as i32);
            }
            // A new size makes the puzzle draw everything again: its own
            // choice of size, or the largest that fits a square of
            // `PUZZLES_PREVIEW_SIZE` pixels, as on a screen that wide.
            // In step with `.incr.txt`, that is the size it was last given.
            let last = s.transcript().lines().rev().find_map(|l| {
                let mut words = l[l.find("size ")?..].split(' ').skip(1).map(|v| v.parse::<i32>().ok());
                Some((words.next()??, words.next()??))
            });
            match (side, last.filter(|_| incr)) {
                (_, Some((w, h))) => s.fit(w, h, true, 1.0),
                (Some(side), _) => s.fit(side, side, true, 1.0),
                (None, _) => s.fit(i32::MAX, i32::MAX, false, 1.0),
            };
            std::fs::write(dir.join(format!("{name}.txt")), s.transcript()).unwrap();
        }
    }

    /// A tool, not a test: plays each puzzle's celebration (see
    /// `celebrate`) over a solved game and writes down every frame, for
    /// `tools/celebration.py` to make a moving picture from. It does
    /// nothing unless `PUZZLES_PARTY_DIR` names a folder to write to.
    /// `PUZZLES_PREVIEW_ONLY`, `_PARAMS` and `_SIZE` are as for
    /// `write_previews`.
    #[test]
    #[ignore = "a tool: writes the files tools/celebration.py draws from"]
    fn write_celebrations() {
        let Some(dir) = std::env::var_os("PUZZLES_PARTY_DIR") else { return };
        let dir = std::path::PathBuf::from(dir);
        let only = std::env::var("PUZZLES_PREVIEW_ONLY").ok();
        let side =
            std::env::var("PUZZLES_PREVIEW_SIZE").ok().and_then(|v| v.parse::<i32>().ok()).unwrap_or(500);
        for (name, game) in C_NAMES.iter().zip(rust_games()) {
            let name = name.trim_start_matches("cref_");
            if only.as_deref().is_some_and(|only| only != name) {
                continue;
            }
            if crate::celebrate::scene_for(unsafe { CStr::from_ptr(game.0.name) }).is_none() {
                continue;
            }
            let params = only.as_ref().and_then(|_| std::env::var("PUZZLES_PREVIEW_PARAMS").ok());
            let mut s = Session::new(game, params.as_deref(), "party");
            s.key(-1, -1, crate::ffi::APP_LOOK);
            s.fit(side, side, true, 1.0);
            if name == "mines" {
                // Mines has no mines until a square is opened.
                s.key(side / 2, side / 2, crate::ffi::LEFT_BUTTON);
                s.key(side / 2, side / 2, crate::ffi::LEFT_RELEASE);
            }
            if name == "guess" {
                // Solve only shows the answer, so it is found by trying
                // every row in games of the same seed, and then won by
                // play after two guesses that miss.
                let row = |code: i32| [216, 36, 6, 1].map(|place| b'1' as i32 + code / place % 6);
                let guess = |s: &mut Session, code: i32| {
                    for digit in row(code) {
                        s.key(-1, -1, digit);
                    }
                    s.key(-1, -1, crate::ffi::CURSOR_SELECT);
                };
                let answer = (0..1296)
                    .find(|&code| {
                        let mut trial = Session::new(game, None, "party");
                        trial.fit(side, side, true, 1.0);
                        guess(&mut trial, code);
                        trial.status() > 0
                    })
                    .expect("one row is the answer");
                guess(&mut s, (answer + 1) % 1296);
                guess(&mut s, (answer + 216) % 1296);
                guess(&mut s, answer);
            } else {
                s.solve();
            }
            if name == "inertia" {
                // Solve only shows the way: follow it to the last gem.
                for _ in 0..2000 {
                    if s.status() > 0 {
                        break;
                    }
                    s.key(-1, -1, crate::ffi::CURSOR_SELECT);
                }
            }
            s.key(-1, -1, crate::ffi::APP_PARTY);
            // Each key the harness is sent lets time run on for a while:
            // send some that do nothing, until the scene must be over.
            for _ in 0..4 {
                s.key(-1, -1, crate::ffi::APP_LOOK);
            }
            std::fs::write(dir.join(format!("{name}.txt")), s.transcript()).unwrap();

            if name == "mines" {
                // The other ending: some flags put down at a guess, then
                // squares opened until a mine goes off.
                let mut s = Session::new(game, Some("9x9n30"), "party");
                s.key(-1, -1, crate::ffi::APP_LOOK);
                s.fit(side, side, true, 1.0);
                let ts = (side - 16) / 9;
                let at = |i: i32| 8 + i * ts + ts / 2;
                let mut click = |x: i32, y: i32, button: i32| {
                    s.key(at(x), at(y), button);
                    s.key(at(x), at(y), button + 6);
                };
                click(4, 4, crate::ffi::LEFT_BUTTON);
                for k in 0..14 {
                    click((k * 5 + 1) % 9, (k * 2 + k / 3) % 9, crate::ffi::RIGHT_BUTTON);
                }
                for k in 0..81 {
                    click(k % 9, k / 9, crate::ffi::LEFT_BUTTON);
                }
                s.key(-1, -1, crate::ffi::APP_PARTY);
                for _ in 0..4 {
                    s.key(-1, -1, crate::ffi::APP_LOOK);
                }
                std::fs::write(dir.join("mines-loss.txt"), s.transcript()).unwrap();
            }
        }
    }

    macro_rules! per_game {
        ($($test:ident $index:expr),* $(,)?) => {$(
            #[test]
            fn $test() {
                let (c, rust) = (c_games(), rust_games());
                for seed in 0..12 {
                    compare(c[$index], rust[$index], seed);
                }
            }
        )*};
    }

    per_game! {
        blackbox_matches_c 0, bridges_matches_c 1, cube_matches_c 2, dominosa_matches_c 3,
        fifteen_matches_c 4, filling_matches_c 5, flip_matches_c 6, flood_matches_c 7,
        galaxies_matches_c 8, guess_matches_c 9, inertia_matches_c 10, keen_matches_c 11,
        lightup_matches_c 12, loopy_matches_c 13, magnets_matches_c 14, map_matches_c 15,
        mines_matches_c 16, mosaic_matches_c 17, net_matches_c 18, netslide_matches_c 19,
        palisade_matches_c 20, pattern_matches_c 21, pearl_matches_c 22, pegs_matches_c 23,
        range_matches_c 24, rect_matches_c 25, samegame_matches_c 26, signpost_matches_c 27,
        singles_matches_c 28, sixteen_matches_c 29, slant_matches_c 30, solo_matches_c 31,
        tents_matches_c 32, towers_matches_c 33, tracks_matches_c 34, twiddle_matches_c 35,
        undead_matches_c 36, unequal_matches_c 37, unruly_matches_c 38, untangle_matches_c 39,
    }

    /// The C keeps the pixel ratio a size was chosen at as a whole
    /// number, so this is not compared with it: a size the user chose
    /// is the size they get when the window is fitted again at the same
    /// ratio, whatever the ratio, and a ratio below 1 is no trouble.
    #[test]
    fn every_puzzle_takes_the_apps_own_events_calmly() {
        // The app sends these to every puzzle, whether or not it has
        // anything to show for them, before it is first drawn and after,
        // and while a game is going on.
        for game in rust_games() {
            let name = unsafe { CStr::from_ptr(game.0.name) }.to_string_lossy();
            let mut s = Session::new(game, None, "calm");
            let events = [
                crate::ffi::APP_EXTRAS_OFF,
                crate::ffi::APP_EXTRAS_ON,
                crate::ffi::TAP,
                crate::ffi::APP_GLYPHS + 3,
                crate::ffi::APP_GLYPHS,
                crate::ffi::APP_HOLD + b'3' as i32,
                crate::ffi::APP_HOLD,
                crate::ffi::APP_LOOK,
                crate::ffi::APP_LOOK + 1,
                crate::ffi::APP_PARTY,
            ];
            for &event in &events {
                s.key(-1, -1, event);
            }
            s.fit(300, 300, false, 1.0);
            for round in 0..3 {
                for &event in &events {
                    s.key(-1, -1, event);
                }
                s.fit(300 + round, 300, false, 1.0);
                s.run(round as u32, 20, "");
                s.key(-1, -1, crate::ffi::APP_EXTRAS_ON);
                s.run(round as u32 + 7, 20, "");
            }
            // The clock of a timed game runs on meanwhile.
            let moves = |s: &Session| -> Vec<String> {
                let save = s.save();
                let text = String::from_utf8_lossy(&save);
                text.lines().filter(|l| !l.starts_with("TIME")).map(str::to_string).collect()
            };
            let before = moves(&s);
            for &event in &events {
                s.key(-1, -1, event);
            }
            assert_eq!(moves(&s), before, "{name}: the app's events are not moves");
        }
    }

    #[test]
    fn the_app_can_have_dots_and_icons_in_place_of_text() {
        // The app's own; the original has nothing like it.
        let game = |name: &CStr| {
            rust_games().into_iter().find(|g| unsafe { CStr::from_ptr(g.0.name) } == name).unwrap()
        };
        // What is written, after the app has asked for `glyphs`.
        let written = |name: &CStr, glyphs: i32| -> Vec<String> {
            let mut s = Session::new(game(name), None, "glyphs");
            s.fit(400, 400, false, 1.0);
            let before = s.transcript().len();
            s.key(-1, -1, crate::ffi::APP_GLYPHS + glyphs);
            s.transcript()[before..]
                .lines()
                .filter(|l| l.starts_with("text "))
                .map(|l| l.rsplit(' ').next().unwrap().to_string())
                .collect()
        };
        let has_digit = |texts: &[String]| texts.iter().any(|t| t.bytes().any(|b| b.is_ascii_digit()));

        // Asking for what is already so draws nothing.
        assert!(written(c"Towers", 0).is_empty());
        // Towers counts: dots take the place of every digit, icons of none.
        assert!(!has_digit(&written(c"Towers", 1)));
        assert!(has_digit(&written(c"Towers", 2)));
        // Solo's digits are only symbols: icons take their place, dots do not.
        assert!(has_digit(&written(c"Solo", 1)));
        assert!(!has_digit(&written(c"Solo", 2)));
        // A killer Solo adds its digits up, so there they are numbers.
        let killer = |glyphs: i32| {
            let mut s = Session::new(game(c"Solo"), Some("3x3kdu"), "glyphs");
            s.fit(400, 400, false, 1.0);
            let before = s.transcript().len();
            s.key(-1, -1, crate::ffi::APP_GLYPHS + glyphs);
            s.transcript()[before..]
                .lines()
                .any(|l| l.starts_with("text ") && l.bytes().rev().take(1).all(|b| b.is_ascii_digit()))
        };
        assert!(killer(2));
        assert!(!killer(1));
    }

    #[test]
    fn the_app_can_have_its_own_look() {
        // The app's own; the original has nothing like it.
        let game = |name: &CStr| {
            rust_games().into_iter().find(|g| unsafe { CStr::from_ptr(g.0.name) } == name).unwrap()
        };
        // What is drawn when the look is asked for (`APP_LOOK`) or given
        // up (the code after it).
        let drawn = |name: &CStr, code: i32| {
            let mut s = Session::new(game(name), None, "look");
            s.fit(400, 400, false, 1.0);
            if code != crate::ffi::APP_LOOK {
                s.key(-1, -1, crate::ffi::APP_LOOK);
            }
            let before = s.transcript().len();
            s.key(-1, -1, code);
            s.transcript()[before..].to_string()
        };
        let count = |text: &str, op: &str| text.lines().filter(|l| l.starts_with(op)).count();

        // Fifteen's tiles and its border are bevels made of polygons in
        // the original, and have none in the app's look, where the tiles
        // have round corners instead.
        let (app, original) =
            (drawn(c"Fifteen", crate::ffi::APP_LOOK), drawn(c"Fifteen", crate::ffi::APP_LOOK + 1));
        assert_eq!(count(&app, "poly "), 0);
        assert!(count(&app, "circle ") >= 15 * 8);
        assert!(count(&original, "poly ") >= 15 * 2 + 2);
        assert_eq!(count(&original, "circle "), 0);

        // Asking for what is already so draws nothing.
        let mut s = Session::new(game(c"Fifteen"), None, "look");
        s.fit(400, 400, false, 1.0);
        let before = s.transcript().len();
        s.key(-1, -1, crate::ffi::APP_LOOK + 1);
        assert_eq!(count(&s.transcript()[before..], "rect "), 0);

        // Plain lines grow with the squares in the look, and are a pixel
        // wide without it; a puzzle named in `PLAIN_LINES` keeps them so.
        let solo = drawn(c"Solo", crate::ffi::APP_LOOK);
        assert_eq!(count(&solo, "line "), 0);
        for name in super::PLAIN_LINES {
            let name = std::ffi::CString::new(*name).unwrap();
            let (app, original) =
                (drawn(&name, crate::ffi::APP_LOOK), drawn(&name, crate::ffi::APP_LOOK + 1));
            assert_eq!(count(&app, "line "), count(&original, "line "), "{name:?}");
        }
    }

    #[test]
    fn the_app_gets_a_celebration_when_a_game_is_finished_by_play() {
        // The app's own; the original has nothing like it.
        let net = rust_games().into_iter().find(|g| unsafe { CStr::from_ptr(g.0.name) } == c"Net").unwrap();
        // Whether anything in `text` is drawn in a colour kept for
        // celebrations: the last number of a line that draws a shape.
        let party = |text: &str| {
            text.lines().any(|l| {
                ["circle ", "poly ", "rect ", "thickline "].iter().any(|op| l.starts_with(op))
                    && l.split(' ').filter_map(|v| v.parse::<i32>().ok()).any(|v| {
                        (crate::celebrate::PARTY..crate::celebrate::PARTY + crate::celebrate::PARTY_COLOURS)
                            .contains(&v)
                    })
            })
        };
        // A game one move from its end: Solve's move, saved as a move of
        // the player's own and not yet made.
        let nearly = |extras: bool| {
            let mut s = Session::new(net, Some("3x3"), "celebrate");
            s.fit(300, 300, true, 1.0);
            s.solve();
            let save = String::from_utf8(s.save()).unwrap();
            assert!(save.contains("\nSOLVE   :") && save.contains("\nSTATEPOS:1:2\n"), "{save}");
            let save =
                save.replace("\nSOLVE   :", "\nMOVE    :").replace("\nSTATEPOS:1:2\n", "\nSTATEPOS:1:1\n");
            let mut s = Session::new(net, Some("3x3"), "celebrate");
            s.fit(300, 300, true, 1.0);
            s.load(save.as_bytes()).unwrap();
            if extras {
                s.key(-1, -1, crate::ffi::APP_EXTRAS_ON);
            }
            assert_eq!(s.status(), 0);
            s
        };
        const REDO: i32 = 0x12;

        // Without the app's say-so nothing is celebrated.
        let mut s = nearly(false);
        let before = s.transcript().len();
        s.key(-1, -1, REDO);
        assert_eq!(s.status(), 1);
        assert!(!party(&s.transcript()[before..]));

        // With it, the last move brings the scene on, which runs its
        // time and then stays.
        let mut s = nearly(true);
        let before = s.transcript().len();
        s.key(-1, -1, REDO);
        assert_eq!(s.status(), 1);
        assert!(party(&s.transcript()[before..]));
        for _ in 0..3 {
            s.key(-1, -1, crate::ffi::APP_EXTRAS_ON);
        }
        // An event of the app's own leaves it; a key takes it away, and
        // the board is drawn clean.
        let before = s.transcript().len();
        s.key(-1, -1, crate::ffi::CURSOR_UP);
        let after = &s.transcript()[before..];
        assert!(after.contains("start_draw") && !party(after), "{after}");

        // Undoing the move and making it again celebrates again; Solve
        // itself does not.
        s.key(-1, -1, b'u' as i32);
        let before = s.transcript().len();
        s.key(-1, -1, REDO);
        assert!(party(&s.transcript()[before..]));
        let mut s = nearly(true);
        let before = s.transcript().len();
        s.solve();
        assert!(!party(&s.transcript()[before..]));

        // Asked for outright, it plays over any game.
        let mut s = nearly(true);
        let before = s.transcript().len();
        s.key(-1, -1, crate::ffi::APP_PARTY);
        assert!(party(&s.transcript()[before..]));

        // Mines has an ending for a game that is lost, too: it plays
        // when a mine goes off, though the game is not finished.
        let mines =
            rust_games().into_iter().find(|g| unsafe { CStr::from_ptr(g.0.name) } == c"Mines").unwrap();
        let mut s = Session::new(mines, Some("9x9n30"), "celebrate");
        s.key(-1, -1, crate::ffi::APP_EXTRAS_ON);
        s.fit(300, 300, true, 1.0);
        let ts = (300 - 16) / 9;
        let mut went_off = false;
        for k in [40].into_iter().chain(0..81) {
            let (x, y) = (8 + (k % 9) * ts + ts / 2, 8 + (k / 9) * ts + ts / 2);
            let before = s.transcript().len();
            s.key(x, y, crate::ffi::LEFT_BUTTON);
            s.key(x, y, crate::ffi::LEFT_RELEASE);
            if party(&s.transcript()[before..]) {
                went_off = true;
                break;
            }
        }
        assert!(went_off);
        assert_eq!(s.status(), 0);
    }

    #[test]
    fn the_app_can_have_the_held_value_ringed() {
        // The app's own; the original has nothing like it.
        for (name, value) in [
            (c"Towers", b'1'),
            (c"Keen", b'1'),
            (c"Unequal", b'1'),
            (c"Solo", b'1'),
            (c"Filling", b'8'),
            (c"Undead", b'G'),
        ] {
            let game =
                rust_games().into_iter().find(|g| unsafe { CStr::from_ptr(g.0.name) } == name).unwrap();
            let mut s = Session::new(game, None, "held");
            s.fit(400, 400, false, 1.0);
            s.solve();
            // The circles drawn when the app says `held` is held ready.
            let mut circles = |held: u8| {
                let before = s.transcript().len();
                s.key(-1, -1, crate::ffi::APP_HOLD + held as i32);
                s.transcript()[before..].lines().filter(|l| l.starts_with("circle ")).count()
            };
            // What the board draws of circles anyway (Undead's monsters).
            let plain = circles(8);
            // A solved board has the value somewhere, and it gets a ring.
            assert!(circles(value) > plain, "{name:?}");
            // Saying the same again draws nothing again.
            assert_eq!(circles(value), 0, "{name:?}");
            // Letting go takes the rings off again.
            assert_eq!(circles(0), plain, "{name:?}");
        }
    }

    #[test]
    fn the_app_can_have_short_endings_slowed_down() {
        // The app's own; the original has nothing like it. A 4x4 Flood
        // in three colours flashes for 0.27 seconds when it is won.
        let game =
            rust_games().into_iter().find(|g| unsafe { CStr::from_ptr(g.0.name) } == c"Flood").unwrap();
        let frames = |long: bool| {
            let mut s = Session::new(game, Some("4x4c3m0"), "ending");
            if long {
                s.key(-1, -1, crate::ffi::APP_EXTRAS_ON);
            }
            s.solve();
            let mut last = 0;
            for _ in 0..40 {
                if s.status() != 0 {
                    break;
                }
                last = s.transcript().len();
                s.key(0, 0, crate::ffi::CURSOR_SELECT2);
            }
            assert_eq!(s.status(), 1);
            s.transcript()[last..].matches("start_draw").count()
        };
        let (short, long) = (frames(false), frames(true));
        // The harness moves time on 0.04 seconds at a go. The slowed one
        // also has the last fill spreading before it, in at most 0.4 s,
        // and the celebration after it, for as long as the harness lets
        // time run on.
        assert!((7..=9).contains(&short), "{short}");
        assert!(long >= 26, "{long}");
    }

    #[test]
    fn a_chosen_size_is_kept_at_any_pixel_ratio() {
        for game in rust_games() {
            for dpr in [0.75, 1.0, 1.5, 2.625, 3.0] {
                let mut s = Session::new(game, None, "ratio");
                let (chosen, w, h) = s.fit(700, 900, true, dpr);
                assert!(chosen >= 1);
                assert_eq!(s.fit(i32::MAX, i32::MAX, false, dpr), (chosen, w, h), "at {dpr}");
                // At twice the ratio it is drawn larger, never smaller.
                assert!(s.fit(i32::MAX, i32::MAX, false, dpr * 2.0).0 >= chosen, "at {dpr}");
            }
        }
    }

    #[test]
    fn the_lists_of_games_agree() {
        let (c, rust) = (c_games(), rust_games());
        assert_eq!(c.len(), rust.len());
        assert_eq!(crate::list::gamecount as usize, rust.len());
        for (((c, rust), name), c_name) in c.iter().zip(&rust).zip(&crate::list::gamenames).zip(C_NAMES) {
            let title = |g: &GameTable| unsafe { core::ffi::CStr::from_ptr(g.0.name) }.to_bytes().to_vec();
            assert_eq!(title(c), title(rust));
            assert_eq!(
                format!("cref_{}", unsafe { core::ffi::CStr::from_ptr(name.0) }.to_str().unwrap()),
                *c_name
            );
        }
    }
}
