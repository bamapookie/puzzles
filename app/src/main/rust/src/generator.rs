//! The generator process: makes a new game apart from the app.
//!
//! Generating a very large or very hard puzzle can take a long time, and
//! a generator cannot be interrupted, so the app runs it in a child
//! process which it can kill if the player gives up waiting.
//!
//! Usage: `puzzlesgen <name> [<params> | --seed <seed> | --desc <desc>]`.
//! Writes a whole saved game (which has the solution in it) to standard
//! output.
//!
//! This was `frontend/gen_main.c`.

use crate::frontend::{self, Frontend, DEF_DESC, DEF_PARAMS, DEF_SEED, NULL_DRAWING};
use crate::{midend, sys};
use core::ffi::{c_char, c_int, c_void, CStr};

const USAGE: &[u8] = b"Usage: puzzlesgen <name> [<params> | --seed <seed> | --desc <desc>]\n";

unsafe extern "C" fn write_out(_ctx: *mut c_void, buf: *const c_void, len: c_int) {
    if !sys::write_all(1, core::slice::from_raw_parts(buf as *const u8, len.max(0) as usize)) {
        sys::exit(2);
    }
}

fn refuse(why: &[u8]) -> c_int {
    sys::write_all(2, why);
    1
}

/// The generator's `main`: the build gives it that name in the generator
/// alone, so that the library the app loads has no `main` in it.
///
/// # Safety
/// For the C runtime to call when the generator starts.
#[no_mangle]
pub unsafe extern "C" fn puzzlesgen_main(argc: c_int, argv: *const *const c_char) -> c_int {
    if !(2..=4).contains(&argc) {
        return refuse(USAGE);
    }
    let arg = |i: usize| CStr::from_ptr(*argv.add(i)).to_bytes();
    let mut defmode = DEF_PARAMS;
    if argc == 4 {
        defmode = match arg(2) {
            b"--seed" => DEF_SEED,
            b"--desc" => DEF_DESC,
            _ => return refuse(USAGE),
        };
    }

    let Some(g) = frontend::game_by_name(arg(1)) else {
        return refuse(b"Puzzle name not recognised\n");
    };
    let fe = Frontend::create();
    frontend::attach(fe, g, &NULL_DRAWING);
    let me = (*fe).me;

    let refusal = if defmode == DEF_PARAMS {
        let text = if argc >= 3 { Some(arg(2)) } else { None };
        match frontend::params_from_str(g, text.filter(|t| !t.is_empty())) {
            Ok(params) => {
                midend::midend_set_params(me, params);
                ((*g).free_params.unwrap())(params);
                core::ptr::null()
            }
            Err(why) => why,
        }
    } else {
        midend::midend_game_id_int(me, *argv.add(3), defmode, 0)
    };
    if !refusal.is_null() {
        sys::write_all(2, CStr::from_ptr(refusal).to_bytes());
        return refuse(b"\n");
    }
    midend::midend_new_game(me);
    // A whole save and not just a description: it holds the solution,
    // which makes Solve instant later.
    midend::midend_serialise(me, write_out, core::ptr::null_mut());
    0
}
