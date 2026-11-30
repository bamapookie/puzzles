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

    /// The C that the puzzles share. Most of it has a Rust version too,
    /// which the tests compare with this by calling both.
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

    /// What the C mid-end, drawing layer, `misc.c` and `malloc.c` define,
    /// and what the test front end (`cref/harness.c`) defines for them.
    /// The Rust library defines the same names, so everywhere in the C
    /// these become `cref_<name>`: the C puzzles then play on the C
    /// mid-end, and the Rust puzzles on the Rust one, side by side.
    const STACK: &[&str] = &[
        // midend.c
        "identify_game",
        "midend_android_cursor_visibility",
        "midend_android_preset_menu_get_encoded_params",
        "midend_can_format_as_text_now",
        "midend_can_redo",
        "midend_can_undo",
        "midend_colours",
        "midend_config_to_encoded_params",
        "midend_current_key_label",
        "midend_deserialise",
        "midend_force_redraw",
        "midend_free",
        "midend_freeze_timer",
        "midend_game_id",
        "midend_game_id_int",
        "midend_get_config",
        "midend_get_current_params",
        "midend_get_cursor_location",
        "midend_get_game_id",
        "midend_get_params",
        "midend_get_presets",
        "midend_get_random_seed",
        "midend_load_prefs",
        "midend_new",
        "midend_new_game",
        "midend_process_key",
        "midend_purge_states",
        "midend_redraw",
        "midend_request_id_changes",
        "midend_request_keys",
        "midend_request_keys_by_game",
        "midend_reset_tilesize",
        "midend_restart_game",
        "midend_rewrite_statusbar",
        "midend_save_prefs",
        "midend_serialise",
        "midend_set_config",
        "midend_set_params",
        "midend_size",
        "midend_solve",
        "midend_status",
        "midend_stop_anim",
        "midend_supersede_game_desc",
        "midend_text_format",
        "midend_tilesize",
        "midend_timer",
        "midend_wants_statusbar",
        "midend_which_game",
        "midend_which_preset",
        "preset_menu_add_preset",
        "preset_menu_add_submenu",
        "preset_menu_lookup_by_id",
        "preset_menu_new",
        // drawing.c
        "blitter_free",
        "blitter_load",
        "blitter_new",
        "blitter_save",
        "changed_state",
        "clip",
        "draw_circle",
        "draw_line",
        "draw_polygon",
        "draw_rect",
        "draw_text",
        "draw_thick_circle",
        "draw_thick_line",
        "draw_thick_polygon",
        "draw_update",
        "drawing_free",
        "drawing_new",
        "end_draw",
        "inertia_follow",
        "purging_states",
        "start_draw",
        "status_bar",
        "text_fallback",
        "unclip",
        // misc.c
        "MOVE_NO_EFFECT",
        "MOVE_UI_UPDATE",
        "MOVE_UNUSED",
        "bin2hex",
        "button2label",
        "c2diff",
        "c2pos",
        "colour_mix",
        "compare_integers",
        "copy_left_justified",
        "draw_rect_corners",
        "draw_rect_outline",
        "draw_text_outline",
        "fgetline",
        "free_cfg",
        "free_keys",
        "game_mkhighlight",
        "game_mkhighlight_specific",
        "getenv_bool",
        "hex2bin",
        "make_prefs_path",
        "move_cursor",
        "n_times_root_k",
        "obfuscate_bitmap",
        "pos2c",
        "shuffle",
        "swap_regions",
        // malloc.c
        "dupstr",
        "sfree",
        "smalloc",
        "srealloc",
        // harness.c
        "fatal",
        "get_random_seed",
        "frontend_default_colour",
        "activate_timer",
        "deactivate_timer",
        "android_completed",
        "allow_flash",
        "harness_new",
        "harness_run",
        "harness_key",
        "harness_solve",
        "harness_midend",
        "harness_fit",
        "harness_transcript",
        "harness_save",
        "harness_load",
        "harness_status",
        "harness_free",
    ];

    pub fn build() {
        let puzzles = Path::new("../cpp/puzzles");
        let plain = || {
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

        // The names that are renamed in every C file: the random numbers
        // and the mid-end's side of things.
        let everywhere: Vec<&str> = PORTED[0].1.iter().chain(STACK).copied().collect();
        let base = || {
            let mut b = plain();
            for s in &everywhere {
                b.define(s, Some(format!("cref_{s}").as_str()));
            }
            b
        };

        // The puzzles, each with its game structure renamed out of the
        // way of the Rust one. That renaming is done a file at a time:
        // one puzzle's name can mean something else in another (Towers
        // uses the `cube` of `latin.h`, which is not Cube).
        let mut all = base();
        all.file("cref/harness.c");
        println!("cargo:rerun-if-changed=cref/harness.c");
        println!("cargo:rerun-if-changed=../cpp/puzzles/puzzles.h");
        for (i, (file, symbols)) in PORTED.iter().enumerate() {
            println!("cargo:rerun-if-changed=../cpp/puzzles/{file}");
            let mut b = base();
            b.file(puzzles.join(file));
            let own = if i == 0 { &[][..] } else { *symbols };
            for s in own {
                b.define(s, Some(format!("cref_{s}").as_str()));
            }
            all.objects(b.compile_intermediates());
        }
        all.compile("puzzles_cref");

        // The code they share.
        let mut b = base();
        for file in SUPPORT {
            b.file(puzzles.join(file));
            println!("cargo:rerun-if-changed=../cpp/puzzles/{file}");
        }
        b.compile("puzzles_cref_support");

        // The test front end once more, with nothing renamed, to play
        // the Rust puzzles on the Rust mid-end.
        let mut b = plain();
        b.file("cref/harness.c");
        b.compile("puzzles_harness");
        println!("cargo:rustc-link-lib=m");
    }
}
