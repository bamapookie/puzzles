//! `list.c`: every puzzle in the collection, for a front end that offers
//! them all, in the order the app has always listed them.

use crate::ffi::game;
use crate::game::GameTable;
use core::ffi::{c_char, c_int};

macro_rules! games {
    ($($name:ident)*) => {
        extern "C" {
            $(static $name: GameTable;)*
        }

        /// A pointer that never changes, to something that never does.
        #[repr(transparent)]
        pub struct Fixed<T>(pub *const T);
        unsafe impl<T> Sync for Fixed<T> {}

        const COUNT: usize = [$(stringify!($name)),*].len();

        /// The puzzles' tables of functions.
        #[allow(non_upper_case_globals)]
        pub static gamelist: [Fixed<game>; COUNT] =
            [$(Fixed(core::ptr::addr_of!($name) as *const game)),*];

        #[allow(non_upper_case_globals)]
        pub static gamecount: c_int = COUNT as c_int;

        /// The names the app knows the puzzles by, in the same order.
        #[allow(non_upper_case_globals)]
        pub static gamenames: [Fixed<c_char>; COUNT] =
            [$(Fixed(concat!(stringify!($name), "\0").as_ptr() as *const c_char)),*];
    };
}

games! {
    blackbox bridges cube dominosa fifteen filling flip flood galaxies guess
    inertia keen lightup loopy magnets map mines mosaic net netslide palisade
    pattern pearl pegs range rect samegame signpost singles sixteen slant solo
    tents towers tracks twiddle undead unequal unruly untangle
}
