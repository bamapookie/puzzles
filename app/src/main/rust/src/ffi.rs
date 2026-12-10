//! The C interface of the puzzle collection (`puzzles.h`), as seen from
//! Rust. Layouts here must match the C exactly: they are built with
//! `ANDROID`, `COMBINED` and `NO_PRINTING` defined.

#![allow(non_camel_case_types, non_upper_case_globals, dead_code)]

use core::ffi::{c_char, c_int, c_void};

pub use crate::random::RandomState as random_state;

macro_rules! opaque {
    ($($name:ident),*) => {$(
        #[repr(C)]
        pub struct $name {
            _private: [u8; 0],
        }
    )*};
}
opaque!(frontend, game_params, game_state, game_ui, game_drawstate, blitter);

pub use crate::drawing::{
    blitter_free, blitter_load, blitter_new, blitter_save, clip, draw_circle, draw_line, draw_polygon,
    draw_rect, draw_text, draw_thick_circle, draw_thick_line, draw_thick_polygon, draw_update,
    inertia_follow, status_bar, text_fallback, unclip,
};
pub use crate::midend::{
    midend_supersede_game_desc, preset_menu_add_preset, preset_menu_add_submenu, preset_menu_new,
    Midend as midend, PresetMenu as preset_menu,
};
pub use crate::misc::{
    game_mkhighlight, game_mkhighlight_specific, getenv_bool, obfuscate_bitmap, MOVE_NO_EFFECT,
    MOVE_UI_UPDATE, MOVE_UNUSED,
};

pub const LEFT_BUTTON: c_int = 0x0200;
pub const MIDDLE_BUTTON: c_int = 0x0201;
pub const RIGHT_BUTTON: c_int = 0x0202;
pub const LEFT_DRAG: c_int = 0x0203;
pub const MIDDLE_DRAG: c_int = 0x0204;
pub const RIGHT_DRAG: c_int = 0x0205;
pub const LEFT_RELEASE: c_int = 0x0206;
pub const MIDDLE_RELEASE: c_int = 0x0207;
pub const RIGHT_RELEASE: c_int = 0x0208;
pub const CURSOR_UP: c_int = 0x0209;
pub const CURSOR_DOWN: c_int = 0x020a;
pub const CURSOR_LEFT: c_int = 0x020b;
pub const CURSOR_RIGHT: c_int = 0x020c;
pub const CURSOR_SELECT: c_int = 0x020d;
pub const CURSOR_SELECT2: c_int = 0x020e;
/// A touch that was put down and lifted in one place, with nothing held
/// in between. This is the app's own: the original has no such event,
/// and nothing but the app sends it. A puzzle that answers it gets it
/// instead of the press and release of the left button.
pub const TAP: c_int = 0x0220;
/// The app saying that it can show what only it knows how to (the rows a
/// wrapping Net shows again past its edges, in colours only the app
/// supplies; a Flood fill spreading; Same Game squares falling), and saying that it no longer can. Like `TAP` these are the
/// app's own, and without them nothing differs from the original.
pub const APP_EXTRAS_ON: c_int = 0x0221;
pub const APP_EXTRAS_OFF: c_int = 0x0222;
/// The app saying what it wants drawn in place of text, for the mid-end
/// and not for the puzzle: this and the three codes after it, for none,
/// dots for numbers (`glyphs::DOTS`), icons for labels (`glyphs::ICONS`)
/// and both.
pub const APP_GLYPHS: c_int = 0x0224;
/// The app saying how things are to look, for the mid-end and not for
/// the puzzle: this code for its own look (softer shapes in place of
/// bevels: flat rounded tiles, a rounded outline for a sunken border,
/// plain lines that grow heavier with the squares) and the next for the
/// original's. Without it everything is drawn as the original draws it.
pub const APP_LOOK: c_int = 0x0228;
/// The app asking for the celebration of a finished game to be played
/// (again, or for the first time if the game was not finished by play),
/// for the mid-end and not for the puzzle. Nothing happens unless the
/// puzzle has a scene (see `celebrate`); the app sends it only for a
/// game that is finished.
pub const APP_PARTY: c_int = 0x022A;
/// The app saying which value is held ready to be put down by touching
/// squares, for the mid-end and not for the puzzle: this code plus the
/// key that enters the value (a character under 0x100), or this code
/// alone for none. Squares that hold the value are ringed.
pub const APP_HOLD: c_int = 0x0300;
pub const MOD_CTRL: c_int = 0x1000;
pub const MOD_SHFT: c_int = 0x2000;
pub const MOD_NUM_KEYPAD: c_int = 0x4000;
pub const MOD_MASK: c_int = 0x7000;

pub const SOLVE_ANIMATES: c_int = 1 << 9;
pub const REQUIRE_RBUTTON: c_int = 1 << 10;
pub const REQUIRE_NUMPAD: c_int = 1 << 11;

pub const ALIGN_VNORMAL: c_int = 0x000;
pub const ALIGN_VCENTRE: c_int = 0x100;
pub const ALIGN_HLEFT: c_int = 0x000;
pub const ALIGN_HCENTRE: c_int = 0x001;
pub const ALIGN_HRIGHT: c_int = 0x002;
pub const FONT_FIXED: c_int = 0;
pub const FONT_VARIABLE: c_int = 1;

pub const C_STRING: c_int = 0;
pub const C_CHOICES: c_int = 1;
pub const C_BOOLEAN: c_int = 2;
pub const C_END: c_int = 3;

pub const ANDROID_NO_ARROWS: c_int = 0;
pub const ANDROID_ARROWS_ONLY: c_int = 1;
pub const ANDROID_ARROWS_LEFT: c_int = 2;
pub const ANDROID_ARROWS_LEFT_RIGHT: c_int = 3;
pub const ANDROID_ARROWS_DIAGONALS: c_int = 4;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct config_string {
    pub sval: *mut c_char,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct config_choices {
    pub choicenames: *const c_char,
    pub choicekws: *const c_char,
    pub selected: c_int,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct config_boolean {
    pub bval: bool,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub union config_value {
    pub string: config_string,
    pub choices: config_choices,
    pub boolean: config_boolean,
}

#[repr(C)]
pub struct config_item {
    pub name: *const c_char,
    pub kw: *const c_char,
    pub type_: c_int,
    pub u: config_value,
}

#[repr(C)]
pub struct key_label {
    pub label: *mut c_char,
    pub button: c_int,
    pub needs_arrows: c_int,
}

#[repr(C)]
pub struct drawing {
    pub api: *const c_void,
    pub handle: *mut c_void,
}

/// `struct game`: the table of functions that defines one puzzle.
#[repr(C)]
pub struct game {
    pub name: *const c_char,
    pub winhelp_topic: *const c_char,
    pub htmlhelp_topic: *const c_char,
    pub default_params: Option<unsafe extern "C" fn() -> *mut game_params>,
    pub fetch_preset: Option<unsafe extern "C" fn(c_int, *mut *mut c_char, *mut *mut game_params) -> bool>,
    pub preset_menu: Option<unsafe extern "C" fn() -> *mut preset_menu>,
    pub decode_params: Option<unsafe extern "C" fn(*mut game_params, *const c_char)>,
    pub encode_params: Option<unsafe extern "C" fn(*const game_params, bool) -> *mut c_char>,
    pub free_params: Option<unsafe extern "C" fn(*mut game_params)>,
    pub dup_params: Option<unsafe extern "C" fn(*const game_params) -> *mut game_params>,
    pub can_configure: bool,
    pub configure: Option<unsafe extern "C" fn(*const game_params) -> *mut config_item>,
    pub custom_params: Option<unsafe extern "C" fn(*const config_item) -> *mut game_params>,
    pub validate_params: Option<unsafe extern "C" fn(*const game_params, bool) -> *const c_char>,
    pub new_desc: Option<
        unsafe extern "C" fn(*const game_params, *mut random_state, *mut *mut c_char, bool) -> *mut c_char,
    >,
    pub validate_desc: Option<unsafe extern "C" fn(*const game_params, *const c_char) -> *const c_char>,
    pub new_game:
        Option<unsafe extern "C" fn(*mut midend, *const game_params, *const c_char) -> *mut game_state>,
    pub set_public_desc: Option<unsafe extern "C" fn(*mut game_state, *const c_char)>,
    pub dup_game: Option<unsafe extern "C" fn(*const game_state) -> *mut game_state>,
    pub free_game: Option<unsafe extern "C" fn(*mut game_state)>,
    pub can_solve: bool,
    pub solve: Option<
        unsafe extern "C" fn(
            *const game_state,
            *const game_state,
            *const c_char,
            *mut *const c_char,
        ) -> *mut c_char,
    >,
    pub can_format_as_text_ever: bool,
    pub can_format_as_text_now: Option<unsafe extern "C" fn(*const game_params) -> bool>,
    pub text_format: Option<unsafe extern "C" fn(*const game_state) -> *mut c_char>,
    pub get_prefs: Option<unsafe extern "C" fn(*mut game_ui) -> *mut config_item>,
    pub set_prefs: Option<unsafe extern "C" fn(*mut game_ui, *const config_item)>,
    pub new_ui: Option<unsafe extern "C" fn(*const game_state) -> *mut game_ui>,
    pub free_ui: Option<unsafe extern "C" fn(*mut game_ui)>,
    pub encode_ui: Option<unsafe extern "C" fn(*const game_ui) -> *mut c_char>,
    pub decode_ui: Option<unsafe extern "C" fn(*mut game_ui, *const c_char, *const game_state)>,
    pub request_keys:
        Option<unsafe extern "C" fn(*const game_params, *mut c_int, *mut c_int) -> *mut key_label>,
    pub android_cursor_visibility: Option<unsafe extern "C" fn(*mut game_ui, c_int)>,
    pub changed_state:
        Option<unsafe extern "C" fn(*mut game_ui, *const game_state, *const game_state) -> bool>,
    pub current_key_label:
        Option<unsafe extern "C" fn(*const game_ui, *const game_state, c_int) -> *const c_char>,
    pub interpret_move: Option<
        unsafe extern "C" fn(
            *const game_state,
            *mut game_ui,
            *const game_drawstate,
            c_int,
            c_int,
            c_int,
        ) -> *mut c_char,
    >,
    pub execute_move: Option<unsafe extern "C" fn(*const game_state, *const c_char) -> *mut game_state>,
    pub preferred_tilesize: c_int,
    pub compute_size:
        Option<unsafe extern "C" fn(*const game_params, c_int, *const game_ui, *mut c_int, *mut c_int)>,
    pub set_size: Option<unsafe extern "C" fn(*mut drawing, *mut game_drawstate, *const game_params, c_int)>,
    pub colours: Option<unsafe extern "C" fn(*mut frontend, *mut c_int) -> *mut f32>,
    pub new_drawstate: Option<unsafe extern "C" fn(*mut drawing, *const game_state) -> *mut game_drawstate>,
    pub free_drawstate: Option<unsafe extern "C" fn(*mut drawing, *mut game_drawstate)>,
    pub redraw: Option<
        unsafe extern "C" fn(
            *mut drawing,
            *mut game_drawstate,
            *const game_state,
            *const game_state,
            c_int,
            *const game_ui,
            f32,
            f32,
        ),
    >,
    pub anim_length:
        Option<unsafe extern "C" fn(*const game_state, *const game_state, c_int, *mut game_ui) -> f32>,
    pub flash_length:
        Option<unsafe extern "C" fn(*const game_state, *const game_state, c_int, *mut game_ui) -> f32>,
    pub get_cursor_location: Option<
        unsafe extern "C" fn(
            *const game_ui,
            *const game_drawstate,
            *const game_state,
            *const game_params,
            *mut c_int,
            *mut c_int,
            *mut c_int,
            *mut c_int,
        ),
    >,
    pub status: Option<unsafe extern "C" fn(*const game_state) -> c_int>,
    pub wants_statusbar: bool,
    pub is_timed: bool,
    pub timing_state: Option<unsafe extern "C" fn(*const game_state, *mut game_ui) -> bool>,
    pub flags: c_int,
}

extern "C" {
    pub fn free(p: *mut c_void);
}

// The front end's side. Where the random seed comes from has no front
// end to ask: it is the app's clock, or in the tests their own front
// end's count (`cref/harness.c`).
pub use crate::drawing::frontend_default_colour;
#[cfg(not(test))]
pub use crate::frontend::get_random_seed;
#[cfg(test)]
extern "C" {
    pub fn get_random_seed(randseed: *mut *mut c_void, randseedsize: *mut c_int);
}

// The C versions of helpers that have Rust versions in `game`, for the
// tests that compare the two.
#[cfg(test)]
extern "C" {
    #[link_name = "cref_move_cursor"]
    pub fn move_cursor(
        button: c_int,
        x: *mut c_int,
        y: *mut c_int,
        maxw: c_int,
        maxh: c_int,
        wrap: bool,
        visible: *mut bool,
    ) -> *mut c_char;
    #[link_name = "cref_c2pos"]
    pub fn c2pos(w: c_int, h: c_int, cx: c_int, cy: c_int) -> c_int;
    #[link_name = "cref_c2diff"]
    pub fn c2diff(w: c_int, h: c_int, cx: c_int, cy: c_int, button: c_int) -> c_int;
    #[link_name = "cref_pos2c"]
    pub fn pos2c(w: c_int, h: c_int, pos: c_int, cx: *mut c_int, cy: *mut c_int);
    #[link_name = "cref_MOVE_UI_UPDATE"]
    pub static mut CREF_MOVE_UI_UPDATE: [c_char; 0];
    #[link_name = "cref_MOVE_NO_EFFECT"]
    pub static mut CREF_MOVE_NO_EFFECT: [c_char; 0];
    #[link_name = "cref_MOVE_UNUSED"]
    pub static mut CREF_MOVE_UNUSED: [c_char; 0];
}
