//! The entry points of `dev.binaryinfinity.puzzles.engine.NativeBridge`.
//!
//! The bridge is deliberately flat: the Kotlin side holds a number that
//! stands for a game and calls static functions with it. Nothing here
//! calls back into the JVM; drawing is collected in a buffer (see
//! `frontend`) and fetched with `takeDraw`, and what has changed is
//! reported through `takeEvents`.
//!
//! Presets, configuration boxes and keys are passed as text, with the
//! ASCII unit separator between fields and the record separator between
//! records.
//!
//! This was `frontend/jni_bridge.c`. The natives are ordinary safe
//! functions: what they are given by the JVM comes as types that only
//! the JVM can fill in (`jvm` for its own things, `frontend::Handle` for
//! a game), and the one `unsafe` here is handing them over in
//! `JNI_OnLoad`.

use crate::frontend::{self, Game, Handle};
use crate::jvm::{self, Class, Env, Jboolean, Jint, Jlong, Method, Object, Str, StrArray};
use core::ffi::{c_void, CStr};

/// The number that stands for a game that started, or an exception and
/// nothing for one that did not.
fn handle(env: Env, started: Result<Game, &'static CStr>) -> Jlong {
    match started {
        Ok(game) => game.into_handle(),
        Err(why) => {
            env.throw(why);
            0
        }
    }
}

/// A string of `text`, or an exception and null.
fn string_or_throw(env: Env, text: Result<alloc::vec::Vec<u8>, &'static CStr>) -> Object {
    match text {
        Ok(text) => env.string(text),
        Err(why) => {
            env.throw(why);
            Object::NULL
        }
    }
}

// ----------------------------------------------------------------------

extern "C" fn create(env: Env, _cls: Class, name: Str, id: Str, prefs: Str) -> Jlong {
    let (name, id, prefs) = (env.bytes(&name), env.bytes(&id), env.bytes(&prefs));
    handle(env, Game::new(name.as_deref().unwrap_or(b""), id.as_deref(), prefs.as_deref()))
}

extern "C" fn load(env: Env, _cls: Class, save: Str, prefs: Str) -> Jlong {
    let (save, prefs) = (env.bytes(&save), env.bytes(&prefs));
    handle(env, Game::load(save.as_deref().unwrap_or(b""), prefs.as_deref()))
}

extern "C" fn identify(env: Env, _cls: Class, save: Str) -> Object {
    let save = env.bytes(&save);
    match frontend::identified(save.as_deref().unwrap_or(b"")) {
        Ok(name) => env.string_c(name),
        Err(why) => {
            env.throw(why);
            Object::NULL
        }
    }
}

extern "C" fn destroy(_env: Env, _cls: Class, h: Handle) {
    h.destroy();
}

extern "C" fn name(env: Env, _cls: Class, h: Handle) -> Object {
    env.string_c(h.with(|game| game.name()))
}

extern "C" fn set_background(_env: Env, _cls: Class, h: Handle, rgb: Jint) {
    h.with(|game| game.set_background(rgb));
}

extern "C" fn set_flash_allowed(_env: Env, _cls: Class, h: Handle, allowed: Jboolean) {
    h.with(|game| game.set_flash_allowed(allowed != 0));
}

extern "C" fn colours(env: Env, _cls: Class, h: Handle) -> Object {
    env.float_array(&h.with(|game| game.colours()))
}

extern "C" fn size(env: Env, _cls: Class, h: Handle, maxw: Jint, maxh: Jint) -> Object {
    env.int_array(&h.with(|game| game.size(maxw, maxh)))
}

extern "C" fn set_viewport(
    _env: Env,
    _cls: Class,
    h: Handle,
    x: Jint,
    y: Jint,
    w: Jint,
    hh: Jint,
    cull: Jboolean,
) {
    h.with(|game| game.set_viewport(x, y, w, hh, cull != 0));
}

extern "C" fn key(_env: Env, _cls: Class, h: Handle, x: Jint, y: Jint, button: Jint) -> Jint {
    h.with(|game| game.key(x, y, button))
}

extern "C" fn redraw(_env: Env, _cls: Class, h: Handle, force: Jboolean) {
    h.with(|game| game.redraw(force != 0));
}

extern "C" fn timer_tick(_env: Env, _cls: Class, h: Handle) {
    h.with(|game| game.timer_tick());
}

extern "C" fn reset_timer_baseline(_env: Env, _cls: Class, h: Handle) {
    h.with(|game| game.reset_timer_baseline());
}

extern "C" fn take_draw(env: Env, _cls: Class, h: Handle) -> Object {
    h.with(|game| game.take_draw(|drawn| env.int_array(drawn))).unwrap_or(Object::NULL)
}

extern "C" fn take_events(_env: Env, _cls: Class, h: Handle) -> Jint {
    h.with(|game| game.take_events())
}

extern "C" fn status(env: Env, _cls: Class, h: Handle) -> Object {
    h.with(|game| env.string(game.status().to_vec()))
}

extern "C" fn flags(_env: Env, _cls: Class, h: Handle) -> Jint {
    h.with(|game| game.flags())
}

extern "C" fn completed(_env: Env, _cls: Class, h: Handle) -> Jint {
    h.with(|game| game.completed())
}

/// Null if the game was solved, and why not otherwise.
extern "C" fn solve(env: Env, _cls: Class, h: Handle) -> Object {
    match h.with(|game| game.solve()) {
        Ok(()) => Object::NULL,
        Err(why) => env.string_c(why),
    }
}

extern "C" fn restart(_env: Env, _cls: Class, h: Handle) {
    h.with(|game| game.restart());
}

extern "C" fn serialise(env: Env, _cls: Class, h: Handle) -> Object {
    env.string(h.with(|game| game.serialise()))
}

extern "C" fn save_prefs(env: Env, _cls: Class, h: Handle) -> Object {
    env.string(h.with(|game| game.save_prefs()))
}

extern "C" fn presets(env: Env, _cls: Class, h: Handle) -> Object {
    env.string(h.with(|game| game.presets()))
}

extern "C" fn params(env: Env, _cls: Class, h: Handle, full: Jboolean) -> Object {
    env.string(h.with(|game| game.params(full != 0)))
}

extern "C" fn game_id(env: Env, _cls: Class, h: Handle) -> Object {
    h.with(|game| game.game_id()).map_or(Object::NULL, |id| env.string(id))
}

extern "C" fn seed(env: Env, _cls: Class, h: Handle) -> Object {
    h.with(|game| game.seed()).map_or(Object::NULL, |seed| env.string(seed))
}

extern "C" fn get_config(env: Env, _cls: Class, h: Handle, which: Jint) -> Object {
    env.string(h.with(|game| game.config(which)))
}

/// Throws `IllegalArgumentException` with the game's message if the
/// values are refused. See `frontend::set_config` for what comes back.
extern "C" fn set_config(env: Env, _cls: Class, h: Handle, which: Jint, values: StrArray) -> Object {
    match h.with(|game| game.set_config(which, &env.strings(&values))) {
        Ok(Some(text)) => env.string(text),
        Ok(None) => Object::NULL,
        Err(why) => {
            env.throw(why);
            Object::NULL
        }
    }
}

extern "C" fn keys(env: Env, _cls: Class, h: Handle) -> Object {
    env.string(h.with(|game| game.keys()))
}

extern "C" fn key_label(env: Env, _cls: Class, h: Handle, button: Jint) -> Object {
    h.with(|game| game.key_label(button)).map_or(Object::NULL, |label| env.string_c(label))
}

extern "C" fn cursor(env: Env, _cls: Class, h: Handle) -> Object {
    h.with(|game| game.cursor()).map_or(Object::NULL, |at| env.int_array(&at))
}

extern "C" fn set_cursor_visible(_env: Env, _cls: Class, h: Handle, visible: Jboolean) {
    h.with(|game| game.set_cursor_visible(visible != 0));
}

extern "C" fn text(env: Env, _cls: Class, h: Handle) -> Object {
    h.with(|game| game.text()).map_or(Object::NULL, |text| env.string(text))
}

extern "C" fn describe(env: Env, _cls: Class, h: Handle, x: Jint, y: Jint, w: Jint, hh: Jint) -> Object {
    h.with(|game| game.describe(x, y, w, hh)).map_or(Object::NULL, |text| env.string(text))
}

/// Checks encoded parameters for a named puzzle without starting it.
/// Returns them in full as the puzzle writes them, or throws.
extern "C" fn validate(env: Env, _cls: Class, name: Str, params: Str) -> Object {
    let (name, params) = (env.bytes(&name), env.bytes(&params));
    string_or_throw(env, frontend::validate(name.as_deref().unwrap_or(b""), params.as_deref()))
}

/// Called by the JVM when the app loads the library: gives the bridge
/// class its native methods.
///
/// # Safety
/// For the JVM to call.
#[no_mangle]
pub unsafe extern "C" fn JNI_OnLoad(vm: *mut c_void, _reserved: *mut c_void) -> Jint {
    macro_rules! methods {
        ($($name:literal $signature:literal $function:ident)*) => {
            [$(Method::new($name, $signature, $function as *mut c_void)),*]
        };
    }
    let methods = methods! {
        c"create" c"(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;)J" create
        c"load" c"(Ljava/lang/String;Ljava/lang/String;)J" load
        c"identify" c"(Ljava/lang/String;)Ljava/lang/String;" identify
        c"destroy" c"(J)V" destroy
        c"name" c"(J)Ljava/lang/String;" name
        c"setBackground" c"(JI)V" set_background
        c"setFlashAllowed" c"(JZ)V" set_flash_allowed
        c"colours" c"(J)[F" colours
        c"size" c"(JII)[I" size
        c"setViewport" c"(JIIIIZ)V" set_viewport
        c"key" c"(JIII)I" key
        c"redraw" c"(JZ)V" redraw
        c"timerTick" c"(J)V" timer_tick
        c"resetTimerBaseline" c"(J)V" reset_timer_baseline
        c"takeDraw" c"(J)[I" take_draw
        c"takeEvents" c"(J)I" take_events
        c"status" c"(J)Ljava/lang/String;" status
        c"flags" c"(J)I" flags
        c"completed" c"(J)I" completed
        c"solve" c"(J)Ljava/lang/String;" solve
        c"restart" c"(J)V" restart
        c"serialise" c"(J)Ljava/lang/String;" serialise
        c"savePrefs" c"(J)Ljava/lang/String;" save_prefs
        c"presets" c"(J)Ljava/lang/String;" presets
        c"params" c"(JZ)Ljava/lang/String;" params
        c"gameId" c"(J)Ljava/lang/String;" game_id
        c"seed" c"(J)Ljava/lang/String;" seed
        c"getConfig" c"(JI)Ljava/lang/String;" get_config
        c"setConfig" c"(JI[Ljava/lang/String;)Ljava/lang/String;" set_config
        c"keys" c"(J)Ljava/lang/String;" keys
        c"keyLabel" c"(JI)Ljava/lang/String;" key_label
        c"cursor" c"(J)[I" cursor
        c"setCursorVisible" c"(JZ)V" set_cursor_visible
        c"text" c"(J)Ljava/lang/String;" text
        c"describe" c"(JIIII)Ljava/lang/String;" describe
        c"validate" c"(Ljava/lang/String;Ljava/lang/String;)Ljava/lang/String;" validate
    };
    // SAFETY: `vm` is the JVM's. Each signature above is its function's,
    // argument for argument: `J` first where there is a `Handle`. The
    // Kotlin `NativeBridge` keeps each game's number to the one `Game`
    // object that made it, which calls with it from one thread at a time
    // and not after `destroy`.
    unsafe { jvm::load(vm, c"dev/binaryinfinity/puzzles/engine/NativeBridge", &methods) }
}
