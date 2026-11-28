//! Test support: plays the original C puzzle and its Rust port through the
//! same script (see `cref/harness.c`) and compares everything observable.

use crate::ffi;
use crate::game::GameTable;
use core::ffi::{c_char, c_int, c_uint, c_void, CStr};
use std::ffi::CString;

#[repr(C)]
struct RawSession {
    _private: [u8; 0],
}

extern "C" {
    fn harness_new(g: *const ffi::game, params: *const c_char, seed: *const c_char) -> *mut RawSession;
    fn harness_run(s: *mut RawSession, script_seed: c_uint, steps: c_int, extra_keys: *const c_char);
    fn harness_key(s: *mut RawSession, x: c_int, y: c_int, button: c_int);
    fn harness_solve(s: *mut RawSession);
    fn harness_transcript(s: *mut RawSession, len: *mut usize) -> *const c_char;
    fn harness_save(s: *mut RawSession, len: *mut usize) -> *mut c_char;
    fn harness_load(s: *mut RawSession, data: *const c_char, len: usize) -> *const c_char;
    fn harness_status(s: *mut RawSession) -> c_int;
    fn harness_free(s: *mut RawSession);
    fn free(p: *mut c_void);
}

/// A game in progress in the test front end.
pub struct Session(*mut RawSession);

impl Session {
    /// Starts a game with the given parameters (or the defaults) and
    /// random seed.
    pub fn new(game: &'static GameTable, params: Option<&str>, seed: &str) -> Session {
        let params = params.map(|p| CString::new(p).unwrap());
        let seed = CString::new(seed).unwrap();
        Session(unsafe {
            harness_new(&game.0, params.as_ref().map_or(core::ptr::null(), |p| p.as_ptr()), seed.as_ptr())
        })
    }

    /// Plays `steps` pseudo-random events.
    pub fn run(&mut self, script_seed: u32, steps: i32, extra_keys: &str) {
        let extra = CString::new(extra_keys).unwrap();
        unsafe { harness_run(self.0, script_seed, steps, extra.as_ptr()) }
    }

    /// Sends one key or mouse event.
    pub fn key(&mut self, x: i32, y: i32, button: i32) {
        unsafe { harness_key(self.0, x, y, button) }
    }

    /// Uses the puzzle's Solve command.
    pub fn solve(&mut self) {
        unsafe { harness_solve(self.0) }
    }

    /// Everything observed so far.
    pub fn transcript(&self) -> String {
        let mut len = 0;
        let p = unsafe { harness_transcript(self.0, &mut len) };
        let bytes = unsafe { core::slice::from_raw_parts(p as *const u8, len) };
        String::from_utf8_lossy(bytes).into_owned()
    }

    /// The game as a save file.
    pub fn save(&self) -> Vec<u8> {
        let mut len = 0;
        let p = unsafe { harness_save(self.0, &mut len) };
        let bytes = unsafe { core::slice::from_raw_parts(p as *const u8, len) }.to_vec();
        unsafe { free(p as *mut c_void) };
        bytes
    }

    /// Loads a save file.
    pub fn load(&mut self, save: &[u8]) -> Result<(), String> {
        let err = unsafe { harness_load(self.0, save.as_ptr() as *const c_char, save.len()) };
        if err.is_null() {
            Ok(())
        } else {
            Err(unsafe { CStr::from_ptr(err) }.to_string_lossy().into_owned())
        }
    }

    /// +1 when solved, -1 when lost, 0 otherwise.
    pub fn status(&self) -> i32 {
        unsafe { harness_status(self.0) }
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        unsafe { harness_free(self.0) }
    }
}

/// Panics, showing where they part, unless two transcripts are identical.
#[track_caller]
pub fn assert_same(what: &str, c: &str, rust: &str) {
    if c == rust {
        return;
    }
    let (cl, rl): (Vec<&str>, Vec<&str>) = (c.lines().collect(), rust.lines().collect());
    let at = cl.iter().zip(&rl).position(|(a, b)| a != b).unwrap_or(cl.len().min(rl.len()));
    let from = at.saturating_sub(12);
    let mut msg = format!("{what}: C and Rust differ at transcript line {}\n", at + 1);
    for line in &cl[from..at] {
        msg += &format!("    {line}\n");
    }
    msg += &format!("  C:    {}\n", cl.get(at).unwrap_or(&"(end)"));
    msg += &format!("  Rust: {}\n", rl.get(at).unwrap_or(&"(end)"));
    panic!("{msg}");
}

/// Plays the same script on the C original and on the Rust port and
/// requires identical transcripts. Half way through, each side's save is
/// loaded into the other, so the two must also read each other's files.
#[track_caller]
pub fn compare(
    c: &'static GameTable,
    rust: &'static GameTable,
    params: Option<&str>,
    seed: &str,
    script_seed: u32,
    steps: i32,
    extra_keys: &str,
) {
    let what = format!("params {params:?} seed {seed:?} script {script_seed}");
    let mut a = Session::new(c, params, seed);
    let mut b = Session::new(rust, params, seed);
    assert_same(&what, &a.transcript(), &b.transcript());

    a.run(script_seed, steps / 2, extra_keys);
    b.run(script_seed, steps / 2, extra_keys);
    assert_same(&what, &a.transcript(), &b.transcript());

    let (save_a, save_b) = (a.save(), b.save());
    assert_eq!(String::from_utf8_lossy(&save_a), String::from_utf8_lossy(&save_b), "{what}: saves differ");
    a.load(&save_b).unwrap_or_else(|e| panic!("{what}: C cannot load the Rust save: {e}"));
    b.load(&save_a).unwrap_or_else(|e| panic!("{what}: Rust cannot load the C save: {e}"));

    a.run(script_seed.wrapping_add(1), steps - steps / 2, extra_keys);
    b.run(script_seed.wrapping_add(1), steps - steps / 2, extra_keys);
    assert_same(&what, &a.transcript(), &b.transcript());
}
