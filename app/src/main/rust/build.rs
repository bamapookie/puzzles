//! With the `c-reference` feature, compiles the original C puzzle
//! collection for the tests: the modules that have been ported get their
//! public symbols renamed to `cref_*`, so that tests can run the C and the
//! Rust side by side; the rest is the supporting code both need.

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    #[cfg(feature = "c-reference")]
    reference::build();
}

#[cfg(feature = "c-reference")]
mod reference {
    use std::path::Path;

    /// C files that have a Rust replacement, with the public symbols each
    /// defines, which are renamed to `cref_<name>`: those of the first
    /// (the random numbers) everywhere, the rest in their own file.
    const PORTED: &[(&str, &[&str])] = &[
        (
            "random.c",
            &[
                "SHA_Init",
                "SHA_Bytes",
                "SHA_Final",
                "SHA_Simple",
                "random_new",
                "random_copy",
                "random_bits",
                "random_upto",
                "random_free",
                "random_state_encode",
                "random_state_decode",
            ],
        ),
        ("fifteen.c", &["fifteen"]),
        ("sixteen.c", &["sixteen"]),
        ("twiddle.c", &["twiddle"]),
        ("flip.c", &["flip"]),
        ("flood.c", &["flood"]),
        ("pegs.c", &["pegs"]),
        ("blackbox.c", &["blackbox"]),
        ("guess.c", &["guess"]),
        ("samegame.c", &["samegame"]),
        ("cube.c", &["cube"]),
        ("netslide.c", &["netslide"]),
        ("mosaic.c", &["mosaic"]),
        ("inertia.c", &["inertia"]),
        ("untangle.c", &["untangle"]),
        ("range.c", &["range"]),
        ("dominosa.c", &["dominosa"]),
        ("mines.c", &["mines"]),
        ("net.c", &["net"]),
        ("palisade.c", &["palisade"]),
        ("unruly.c", &["unruly"]),
        ("singles.c", &["singles"]),
        ("towers.c", &["towers"]),
        ("unequal.c", &["unequal"]),
        ("keen.c", &["keen"]),
        ("filling.c", &["filling"]),
        ("pattern.c", &["pattern"]),
        ("slant.c", &["slant"]),
        ("lightup.c", &["lightup"]),
        ("signpost.c", &["signpost"]),
        ("magnets.c", &["magnets"]),
        ("tents.c", &["tents"]),
        ("undead.c", &["undead"]),
        ("rect.c", &["rect"]),
        ("tracks.c", &["tracks"]),
        ("pearl.c", &["pearl"]),
        ("bridges.c", &["bridges"]),
        ("galaxies.c", &["galaxies"]),
        ("map.c", &["map"]),
        ("loopy.c", &["loopy"]),
        ("solo.c", &["solo"]),
    ];

    /// C files with no Rust replacement yet that the tests need.
    const SUPPORT: &[&str] = &[
        "malloc.c",
        "misc.c",
        "midend.c",
        "drawing.c",
        "version.c",
        "tree234.c",
        "divvy.c",
        "dsf.c",
        "findloop.c",
        "latin.c",
        "laydomino.c",
        "matching.c",
        "sort.c",
        "combi.c",
        "loopgen.c",
        "grid.c",
        "tdq.c",
        "penrose.c",
        "penrose-legacy.c",
        "hat.c",
        "spectre.c",
    ];

    pub fn build() {
        let puzzles = Path::new("../cpp/puzzles");
        let base = || {
            let mut b = cc::Build::new();
            b.include(puzzles)
                .include("cref")
                .define("ANDROID", None)
                .define("COMBINED", None)
                .define("NO_PRINTING", None)
                .define("SMALL_SCREEN", None)
                .define("STYLUS_BASED", None)
                .define("VIVID_COLOURS", None)
                .define("HAVE_STDINT_H", "1")
                .warnings(false);
            b
        };

        // The puzzles, each with its game structure renamed out of the
        // way of the Rust one, and all of them using the C random
        // numbers under their new names. The renaming is done a file at
        // a time: one puzzle's name can mean something else in another
        // (Towers uses the `cube` of `latin.h`, which is not Cube).
        let random: Vec<&str> = PORTED[0].1.to_vec();
        let mut all = base();
        all.file("cref/harness.c");
        for s in &random {
            all.define(s, Some(format!("cref_{s}").as_str()));
        }
        println!("cargo:rerun-if-changed=cref/harness.c");
        println!("cargo:rerun-if-changed=../cpp/puzzles/puzzles.h");
        for (i, (file, symbols)) in PORTED.iter().enumerate() {
            println!("cargo:rerun-if-changed=../cpp/puzzles/{file}");
            let mut b = base();
            b.file(puzzles.join(file));
            let own = if i == 0 { &[][..] } else { *symbols };
            for s in random.iter().chain(own) {
                b.define(s, Some(format!("cref_{s}").as_str()));
            }
            all.objects(b.compile_intermediates());
        }
        all.compile("puzzles_cref");

        // The code they share, without the renaming: some of those names
        // (`cube`, for one) mean other things in it.
        let mut b = base();
        for file in SUPPORT {
            b.file(puzzles.join(file));
            println!("cargo:rerun-if-changed=../cpp/puzzles/{file}");
        }
        b.compile("puzzles_cref_support");
        println!("cargo:rustc-link-lib=m");
    }
}
