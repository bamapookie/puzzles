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

use crate::frontend::{Game, Recipe};
use crate::sys;
use core::ffi::{c_char, c_int, CStr};

const USAGE: &[u8] = b"Usage: puzzlesgen <name> [<params> | --seed <seed> | --desc <desc>]\n";

fn refuse(why: &[u8]) -> c_int {
    sys::write_all(2, why);
    1
}

/// What the generator does with its arguments (after its own name), and
/// what it exits with.
fn run(args: &[&[u8]]) -> c_int {
    let (name, recipe) = match *args {
        [name] => (name, Recipe::Params(None)),
        [name, params] => (name, Recipe::Params(Some(params))),
        [name, b"--seed", seed] => (name, Recipe::Seed(seed)),
        [name, b"--desc", desc] => (name, Recipe::Desc(desc)),
        _ => return refuse(USAGE),
    };
    let mut game = match Game::generate(name, recipe) {
        Ok(game) => game,
        Err(why) => {
            sys::write_all(2, why.to_bytes());
            return refuse(b"\n");
        }
    };
    // A whole save and not just a description: it holds the solution,
    // which makes Solve instant later.
    if !sys::write_all(1, &game.serialise()) {
        return 2;
    }
    0
}

/// The generator's `main`: the build gives it that name in the generator
/// alone, so that the library the app loads has no `main` in it.
///
/// # Safety
/// For the C runtime to call when the generator starts.
#[no_mangle]
pub unsafe extern "C" fn puzzlesgen_main(argc: c_int, argv: *const *const c_char) -> c_int {
    let mut args = [&[][..]; 3];
    if !(2..=4).contains(&argc) {
        return refuse(USAGE);
    }
    let n = argc as usize - 1;
    for (i, arg) in args.iter_mut().enumerate().take(n) {
        // SAFETY: the C runtime gives `argc` strings.
        *arg = unsafe { CStr::from_ptr(*argv.add(i + 1)) }.to_bytes();
    }
    run(&args[..n])
}
