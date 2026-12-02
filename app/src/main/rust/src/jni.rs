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
//! This was `frontend/jni_bridge.c`. The few JNI functions it needs are
//! called through the JVM's table by their fixed places in it, which is
//! all that `jni.h` would have said.

use crate::frontend::{self, Frontend, Refusal};
use crate::{midend, sys};
use alloc::vec::Vec;
use core::ffi::{c_char, c_int, c_void, CStr};
use core::ptr::null_mut;
use core::sync::atomic::{AtomicPtr, Ordering};

type Jint = i32;
type Jlong = i64;
type Jboolean = u8;
type Jobject = *mut c_void;

/// `JNIEnv *`: a pointer to a pointer to the table of functions.
type Env = *mut *const *const c_void;
/// `JavaVM *`, likewise.
type Vm = *mut *const *const c_void;

const JNI_VERSION_1_6: Jint = 0x0001_0006;
const JNI_ERR: Jint = -1;

// Places in the table of `JNIEnv` (`struct JNINativeInterface`).
const FIND_CLASS: usize = 6;
const THROW_NEW: usize = 14;
const NEW_GLOBAL_REF: usize = 21;
const DELETE_LOCAL_REF: usize = 23;
const NEW_STRING_UTF: usize = 167;
const GET_STRING_UTF_CHARS: usize = 169;
const RELEASE_STRING_UTF_CHARS: usize = 170;
const GET_ARRAY_LENGTH: usize = 171;
const GET_OBJECT_ARRAY_ELEMENT: usize = 173;
const NEW_INT_ARRAY: usize = 179;
const NEW_FLOAT_ARRAY: usize = 181;
const SET_INT_ARRAY_REGION: usize = 211;
const SET_FLOAT_ARRAY_REGION: usize = 213;
const REGISTER_NATIVES: usize = 215;
// And in that of `JavaVM` (`struct JNIInvokeInterface`).
const GET_ENV: usize = 6;

/// The function at a place in a table, as the type the caller says it is.
macro_rules! entry {
    ($table:expr, $at:expr, fn($($arg:ty),*) $(-> $ret:ty)?) => {
        core::mem::transmute::<*const c_void, unsafe extern "C" fn($($arg),*) $(-> $ret)?>(
            *(*$table).add($at),
        )
    };
}

#[repr(C)]
struct NativeMethod {
    name: *const c_char,
    signature: *const c_char,
    function: *mut c_void,
}

static ILLEGAL_ARGUMENT: AtomicPtr<c_void> = AtomicPtr::new(null_mut());

unsafe fn throw(env: Env, why: Refusal) {
    let why = if why.is_null() { c"error".as_ptr() } else { why };
    let class = ILLEGAL_ARGUMENT.load(Ordering::Relaxed);
    entry!(env, THROW_NEW, fn(Env, Jobject, *const c_char) -> Jint)(env, class, why);
}

/// A Java string of `text`, which must end with its NUL.
unsafe fn string_of(env: Env, text: *const c_char) -> Jobject {
    entry!(env, NEW_STRING_UTF, fn(Env, *const c_char) -> Jobject)(env, text)
}

unsafe fn string(env: Env, mut text: Vec<u8>) -> Jobject {
    text.push(0);
    string_of(env, text.as_ptr() as *const c_char)
}

/// A Java string of text from the C heap, which is freed; null for none.
unsafe fn string_freeing(env: Env, text: *mut c_char) -> Jobject {
    if text.is_null() {
        return null_mut();
    }
    let ret = string_of(env, text);
    sys::free(text as *mut c_void);
    ret
}

/// The bytes of a Java string; `None` for null.
unsafe fn bytes(env: Env, js: Jobject) -> Option<Vec<u8>> {
    if js.is_null() {
        return None;
    }
    let get = entry!(env, GET_STRING_UTF_CHARS, fn(Env, Jobject, *mut Jboolean) -> *const c_char);
    let c = get(env, js, null_mut());
    if c.is_null() {
        return None;
    }
    let ret = CStr::from_ptr(c).to_bytes().to_vec();
    entry!(env, RELEASE_STRING_UTF_CHARS, fn(Env, Jobject, *const c_char))(env, js, c);
    Some(ret)
}

unsafe fn int_array(env: Env, values: &[i32]) -> Jobject {
    let ret = entry!(env, NEW_INT_ARRAY, fn(Env, Jint) -> Jobject)(env, values.len() as Jint);
    if !ret.is_null() {
        let set = entry!(env, SET_INT_ARRAY_REGION, fn(Env, Jobject, Jint, Jint, *const i32));
        set(env, ret, 0, values.len() as Jint, values.as_ptr());
    }
    ret
}

unsafe fn fe(h: Jlong) -> *mut Frontend {
    h as isize as *mut Frontend
}

unsafe fn me(h: Jlong) -> *mut midend::Midend {
    (*fe(h)).me
}

/// The number that stands for a game that started, or an exception and
/// nothing for one that did not.
unsafe fn handle(env: Env, fe: *mut Frontend, started: Result<(), Refusal>) -> Jlong {
    match started {
        Ok(()) => fe as isize as Jlong,
        Err(why) => {
            throw(env, why);
            frontend::free(fe);
            0
        }
    }
}

// ----------------------------------------------------------------------

unsafe extern "C" fn create(env: Env, _cls: Jobject, name: Jobject, id: Jobject, prefs: Jobject) -> Jlong {
    let (name, id, prefs) = (bytes(env, name), bytes(env, id), bytes(env, prefs));
    let fe = Frontend::create();
    let started =
        frontend::start_from_id(fe, name.as_deref().unwrap_or(b""), id.as_deref(), prefs.as_deref());
    handle(env, fe, started)
}

unsafe extern "C" fn load(env: Env, _cls: Jobject, save: Jobject, prefs: Jobject) -> Jlong {
    let (save, prefs) = (bytes(env, save), bytes(env, prefs));
    let fe = Frontend::create();
    let started = frontend::start_from_save(fe, save.as_deref().unwrap_or(b""), prefs.as_deref());
    handle(env, fe, started)
}

unsafe extern "C" fn identify(env: Env, _cls: Jobject, save: Jobject) -> Jobject {
    let save = bytes(env, save);
    match frontend::identify(save.as_deref().unwrap_or(b"")) {
        Ok(g) => string_of(env, frontend::internal_name(g).as_ptr()),
        Err(why) => {
            throw(env, why);
            null_mut()
        }
    }
}

unsafe extern "C" fn destroy(_env: Env, _cls: Jobject, h: Jlong) {
    frontend::free(fe(h));
}

unsafe extern "C" fn name(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    string_of(env, frontend::internal_name((*fe(h)).game).as_ptr())
}

unsafe extern "C" fn set_background(_env: Env, _cls: Jobject, h: Jlong, rgb: Jint) {
    let part = |shift: u32| ((rgb >> shift) & 0xff) as f32 / 255.0;
    (*fe(h)).bg = [part(16), part(8), part(0)];
}

unsafe extern "C" fn set_flash_allowed(_env: Env, _cls: Jobject, h: Jlong, allowed: Jboolean) {
    (*fe(h)).flash_allowed = allowed != 0;
}

unsafe extern "C" fn colours(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    let mut n: c_int = 0;
    let colours = midend::midend_colours(me(h), &mut n);
    let ret = entry!(env, NEW_FLOAT_ARRAY, fn(Env, Jint) -> Jobject)(env, n * 3);
    if !ret.is_null() {
        let set = entry!(env, SET_FLOAT_ARRAY_REGION, fn(Env, Jobject, Jint, Jint, *const f32));
        set(env, ret, 0, n * 3, colours);
    }
    sys::free(colours as *mut c_void);
    ret
}

unsafe extern "C" fn size(env: Env, _cls: Jobject, h: Jlong, maxw: Jint, maxh: Jint) -> Jobject {
    let (w, hh) = frontend::size(fe(h), maxw, maxh);
    int_array(env, &[w, hh, midend::midend_tilesize(me(h))])
}

unsafe extern "C" fn set_viewport(
    _env: Env,
    _cls: Jobject,
    h: Jlong,
    x: Jint,
    y: Jint,
    w: Jint,
    hh: Jint,
    cull: Jboolean,
) {
    (*fe(h)).set_viewport(x, y, w, hh, cull != 0);
}

unsafe extern "C" fn key(_env: Env, _cls: Jobject, h: Jlong, x: Jint, y: Jint, button: Jint) -> Jint {
    midend::midend_process_key(me(h), x, y, button)
}

unsafe extern "C" fn redraw(_env: Env, _cls: Jobject, h: Jlong, force: Jboolean) {
    if force != 0 {
        midend::midend_force_redraw(me(h));
    } else {
        midend::midend_redraw(me(h));
    }
}

unsafe extern "C" fn timer_tick(_env: Env, _cls: Jobject, h: Jlong) {
    frontend::timer_tick(fe(h));
}

unsafe extern "C" fn reset_timer_baseline(_env: Env, _cls: Jobject, h: Jlong) {
    (*fe(h)).reset_timer_baseline();
}

unsafe extern "C" fn take_draw(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    let fe = fe(h);
    if (*fe).buf.is_empty() {
        return null_mut();
    }
    let ret = int_array(env, &(*fe).buf);
    (*fe).clear_buffer();
    ret
}

unsafe extern "C" fn take_events(_env: Env, _cls: Jobject, h: Jlong) -> Jint {
    (*fe(h)).take_events()
}

unsafe extern "C" fn status(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    string(env, (*fe(h)).status().to_vec())
}

unsafe extern "C" fn flags(_env: Env, _cls: Jobject, h: Jlong) -> Jint {
    frontend::flags(fe(h))
}

unsafe extern "C" fn completed(_env: Env, _cls: Jobject, h: Jlong) -> Jint {
    midend::midend_status(me(h))
}

unsafe extern "C" fn solve(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    let msg = midend::midend_solve(me(h));
    if msg.is_null() {
        null_mut()
    } else {
        string_of(env, msg)
    }
}

unsafe extern "C" fn restart(_env: Env, _cls: Jobject, h: Jlong) {
    midend::midend_restart_game(me(h));
}

unsafe extern "C" fn serialise(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    string(env, frontend::serialise(fe(h)))
}

unsafe extern "C" fn save_prefs(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    string(env, frontend::save_prefs(fe(h)))
}

unsafe extern "C" fn presets(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    string(env, frontend::presets_text(fe(h)))
}

unsafe extern "C" fn params(env: Env, _cls: Jobject, h: Jlong, full: Jboolean) -> Jobject {
    string_freeing(env, midend::midend_get_current_params(me(h), (full != 0) as c_int))
}

unsafe extern "C" fn game_id(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    string_freeing(env, midend::midend_get_game_id(me(h)))
}

unsafe extern "C" fn seed(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    string_freeing(env, midend::midend_get_random_seed(me(h)))
}

unsafe extern "C" fn get_config(env: Env, _cls: Jobject, h: Jlong, which: Jint) -> Jobject {
    string(env, frontend::config_text(fe(h), which))
}

/// Throws `IllegalArgumentException` with the game's message if the
/// values are refused. See `frontend::set_config` for what comes back.
unsafe extern "C" fn set_config(env: Env, _cls: Jobject, h: Jlong, which: Jint, values: Jobject) -> Jobject {
    let n = entry!(env, GET_ARRAY_LENGTH, fn(Env, Jobject) -> Jint)(env, values);
    let element = entry!(env, GET_OBJECT_ARRAY_ELEMENT, fn(Env, Jobject, Jint) -> Jobject);
    let delete = entry!(env, DELETE_LOCAL_REF, fn(Env, Jobject));
    let mut given = Vec::with_capacity(n.max(0) as usize);
    for i in 0..n {
        let js = element(env, values, i);
        given.push(bytes(env, js));
        if !js.is_null() {
            delete(env, js);
        }
    }
    match frontend::set_config(fe(h), which, &given) {
        Ok(Some(text)) => string(env, text),
        Ok(None) => null_mut(),
        Err(why) => {
            throw(env, why);
            null_mut()
        }
    }
}

unsafe extern "C" fn keys(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    string(env, frontend::keys_text(fe(h)))
}

unsafe extern "C" fn key_label(env: Env, _cls: Jobject, h: Jlong, button: Jint) -> Jobject {
    if button != crate::ffi::CURSOR_SELECT && button != crate::ffi::CURSOR_SELECT2 {
        return null_mut();
    }
    let label = midend::midend_current_key_label(me(h), button);
    string_of(env, if label.is_null() { c"".as_ptr() } else { label })
}

unsafe extern "C" fn cursor(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    let mut out = [0; 4];
    let [x, y, w, hh] = &mut out;
    if !midend::midend_get_cursor_location(me(h), x, y, w, hh) {
        return null_mut();
    }
    int_array(env, &out)
}

unsafe extern "C" fn set_cursor_visible(_env: Env, _cls: Jobject, h: Jlong, visible: Jboolean) {
    midend::midend_android_cursor_visibility(me(h), (visible != 0) as c_int);
}

unsafe extern "C" fn text(env: Env, _cls: Jobject, h: Jlong) -> Jobject {
    if !midend::midend_can_format_as_text_now(me(h)) {
        return null_mut();
    }
    string_freeing(env, midend::midend_text_format(me(h)))
}

/// Checks encoded parameters for a named puzzle without starting it.
/// Returns them in full as the puzzle writes them, or throws.
unsafe extern "C" fn validate(env: Env, _cls: Jobject, name: Jobject, params: Jobject) -> Jobject {
    let (name, params) = (bytes(env, name), bytes(env, params));
    match frontend::validate(name.as_deref().unwrap_or(b""), params.as_deref()) {
        Ok(full) => string(env, full),
        Err(why) => {
            throw(env, why);
            null_mut()
        }
    }
}

/// Called by the JVM when the app loads the library: gives the bridge
/// class its native methods.
///
/// # Safety
/// For the JVM to call.
#[no_mangle]
pub unsafe extern "C" fn JNI_OnLoad(vm: Vm, _reserved: *mut c_void) -> Jint {
    let mut env: Env = null_mut();
    let get_env = entry!(vm, GET_ENV, fn(Vm, *mut Env, Jint) -> Jint);
    if get_env(vm, &mut env, JNI_VERSION_1_6) != 0 {
        return JNI_ERR;
    }
    let find_class = entry!(env, FIND_CLASS, fn(Env, *const c_char) -> Jobject);
    let iae = find_class(env, c"java/lang/IllegalArgumentException".as_ptr());
    if iae.is_null() {
        return JNI_ERR;
    }
    let global = entry!(env, NEW_GLOBAL_REF, fn(Env, Jobject) -> Jobject)(env, iae);
    ILLEGAL_ARGUMENT.store(global, Ordering::Relaxed);
    let bridge = find_class(env, c"dev/binaryinfinity/puzzles/engine/NativeBridge".as_ptr());
    if bridge.is_null() {
        return JNI_ERR;
    }

    macro_rules! methods {
        ($($name:literal $signature:literal $function:ident)*) => {
            [$(NativeMethod {
                name: $name.as_ptr(),
                signature: $signature.as_ptr(),
                function: $function as *mut c_void,
            }),*]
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
        c"validate" c"(Ljava/lang/String;Ljava/lang/String;)Ljava/lang/String;" validate
    };
    let register = entry!(env, REGISTER_NATIVES, fn(Env, Jobject, *const NativeMethod, Jint) -> Jint);
    if register(env, bridge, methods.as_ptr(), methods.len() as Jint) != 0 {
        return JNI_ERR;
    }
    JNI_VERSION_1_6
}
