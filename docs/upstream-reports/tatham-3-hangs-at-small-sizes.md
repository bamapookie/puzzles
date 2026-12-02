# Draft report to Simon Tatham, part 3: hangs at small sizes, and small faults

**Draft for review. Not sent.**

Checked against `8291b01` (2026-11-28) of https://git.tartarus.org/simon/puzzles.git; line numbers
are at that commit. Found while porting the collection to Rust and playing the port and the C side
by side on the same input, mostly under AddressSanitizer. Each item was confirmed present by reading
the code at that commit; the ways to reproduce were run against the copy this project started from
(Chris Boyle's Android port at `6b32b3fa`, which merged `790f585`), not against `8291b01` itself.

17 items. The first 10 are settings that `validate_params` accepts, at sizes
anyone might ask for, on which a generator or a hint never comes back or takes unreasonably long.
The remaining 7 are small faults that fit none of the other parts. Slowness that only shows on
very large boards is in [part 4](tatham-4-limits-at-large-sizes.md).

## Hangs at small sizes

### 16. `net.c`: On a wrapping grid two squares across, a tile can be joined to the same neighbour on both sides

- **Where:** net.c:1953-1954 (same neighbour twice), generator at :1473; findloop.c
- **What happens:** On a wrapping grid two squares across, a tile can be joined to the same neighbour on both sides. The loop finder is then given that neighbour twice and never returns. The generator looks for loops as if every grid wrapped, so a board two squares wide or high can hang during generation, wrapping or not.
- **To reproduce:** Ask for `2x3`: it hangs within a few tries. Or on `2x3w`, turn two such tiles to face each other.
- **Proposed fix:** in [patches/net.c.patch](patches/net.c.patch) (the file's whole diff; pick out the hunk).
- **Note:** Findloop.c rewritten in 3dbd97b (2024-09) and still hangs on a repeated neighbour.

### 17. `flip.c`: `1x2` with a random matrix never finishes generating

- **Where:** flip.c:413-537 (a 1x2 random matrix always has identical rows; retries for ever)
- **What happens:** `1x2` with a random matrix never finishes generating.
- **To reproduce:** Ask for `1x2r`.
- **Fix:** none offered. In this repository: kept.

### 19. `blackbox.c`: A maximum ball count above the number of squares can hang the generator

- **Where:** blackbox.c:205 (only minballs checked), placement loop :242
- **What happens:** A maximum ball count above the number of squares can hang the generator.
- **To reproduce:** Ask for `2x2` with more than four balls as the maximum.
- **Fix:** none offered. In this repository: kept.

### 22. `range.c`: Asking for a hint on a board where the solver has stalled can take unreasonably long above about 5x4

- **Where:** range.c:605-633 (recursive solver; hint at :1423)
- **What happens:** Asking for a hint on a board where the solver has stalled can take unreasonably long above about 5x4.
- **To reproduce:** Fill in a large board partly so that no simple deduction is left, then press `h`.
- **Fix:** none offered. In this repository: kept.

### 23. `keen.c`: Asking for a kind of puzzle that hardly exists keeps the generator looking indefinitely

- **Where:** keen.c:948-1241 (retries without limit; 4dum passes validate_params)
- **What happens:** Asking for a kind of puzzle that hardly exists keeps the generator looking indefinitely.
- **To reproduce:** Ask for `4dum` (4x4, Unreasonable, multiplication only).
- **Fix:** none offered. In this repository: kept.

### 28. `lightup.c`: At 3x3 with four-way symmetry (mirror or rotation) and difficulty Tricky, the generator does not finish

- **Where:** lightup.c:1558-1612 (generation loop; difficulty-1 reject ~1595)
- **What happens:** At 3x3 with four-way symmetry (mirror or rotation) and difficulty Tricky, the generator does not finish: it makes grids until one is a Tricky puzzle that is not also an Easy one, adding black squares as it goes, and at that size and symmetry there seems to be none. `validate_params` accepts the settings. (Small sizes at Tricky or Hard with other symmetries can take a long time for the same reason.)
- **To reproduce:** Ask for `3x3b30s4d1` or `3x3b30s3d1`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).
- **Note:** Validate_params (:355-376) still allows 3x3 with symmetry 3/4 at Tricky.

### 67. `bridges.c`: With one bridge at most between islands and loops allowed, nothing can be generated at Medium on a board of 4x4 or more

- **Where:** bridges.c:1990-1996 (too-easy retry; MIN_SENSIBLE_ISLANDS=3 at :1846); validate_params :811-826 allows it
- **What happens:** With one bridge at most between islands and loops allowed, nothing can be generated at Medium on a board of 4x4 or more: the generator never returns. It turns down every layout that the level below can solve, and there what Medium adds to Easy is nothing. Medium's rule gives an island a bridge in a direction when it cannot reach its number without one; with single bridges that is when its number is as many as the directions it has, which is Easy's rule exactly. (Without loops Medium also has its test for a bridge that would close a loop, so that combination is fine.) Only a layout of three islands or fewer escapes the test, which a 3x3 gives and larger boards do not.
- **To reproduce:** Choose Custom, one bridge per direction, loops allowed, Medium, any size from 4x4: `7x7m1d1`.
- **Fix:** none offered. In this repository: kept in the C (the port makes the puzzle at Easy, unless "Original generators" is on).
- **Note:** Code identical; the Medium=Easy argument not re-derived.

### 69. `galaxies.c`: A 3x3 board at Unreasonable is never generated

- **Where:** galaxies.c:1456-1516 (makes layouts until the difficulty matches); validate_params :327-343 accepts 3x3
- **What happens:** A 3x3 board at Unreasonable is never generated: the generator makes layouts until one needs a guess and still has a single answer, and with nine squares there is none. `validate_params` accepts the settings. (3x4 and 4x3 are fine.)
- **To reproduce:** Ask for `3x3du`.
- **Fix:** none offered. In this repository: kept in the C (the port makes the puzzle at Normal, unless "Original generators" is on).

### 73. `map.c`: The generator makes maps until one cannot be solved a level below the one asked for

- **Where:** map.c:1589-1591 (`tries = 50` at :1441, used only when n<9 or n>2*wh/3)
- **What happens:** The generator makes maps until one cannot be solved a level below the one asked for. It gives that up after 50 tries (a local `tries`) only when there are fewer than nine regions or more than two for every three squares; outside that, small or narrow maps that never need Hard's or Unreasonable's reasoning are tried for ever. `validate_params` accepts them.
- **To reproduce:** Ask for `4x4n10dh`, `4x4n9du`, `2x8n9dh` or `3x5n10du`.
- **Fix:** none offered. In this repository: kept in the C (the port takes a puzzle of any level after about a second of maps, unless "Original generators" is on).

### 93. `solo.c`: The generator makes grids until one comes out at exactly the level asked for, and for some settings none does, or hardly ever, so it does not come back

- **Where:** solo.c:3693 (while(1) until the level matches exactly, :3863-3866)
- **What happens:** The generator makes grids until one comes out at exactly the level asked for, and for some settings none does, or hardly ever, so it does not come back: a 3x2 with eight-way symmetry at Unreasonable, and a 3x3 Killer with the Killer level a preset that was not Killer leaves (`DIFF_KMINMAX`). That level is not part of a parameter string (see number 84), so a Killer puzzle asked for by a typed ID after a preset that was not Killer has it. Neither was made in most of a minute on a desktop.
- **To reproduce:** Type `3x2m8du` as a random seed ID; or choose "3x3 Trivial" and then type `3x3k#1`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).

## Small faults

### 37. `tents.c`: `ds->started` is tested before the lines of the grid are drawn and never set, so they are drawn again on every redraw

- **Where:** tents.c:2438 (`!ds->started`, never set true; false at :1966)
- **What happens:** `ds->started` is tested before the lines of the grid are drawn and never set, so they are drawn again on every redraw. Each square paints over them, so nothing shows.
- **To reproduce:** Read `int_redraw`.
- **Fix:** none offered. In this repository: kept (harmless).

### 98. `hat.c`: The table `starting_hats`, from which the first hat of a new patch is drawn so that every hat of the tiling is about as likely as any other, gives the one hat of a T metatile the weight `PROB_P` where the comment above it and every other row call for the metatile's own, `PROB_T`

- **Where:** hat.c:374 (`{ TT_T, 0, PROB_P }`)
- **What happens:** The table `starting_hats`, from which the first hat of a new patch is drawn so that every hat of the tiling is about as likely as any other, gives the one hat of a T metatile the weight `PROB_P` where the comment above it and every other row call for the metatile's own, `PROB_T`: 7082039 for 1458980. A patch starts in a T metatile more than four times as often as it should (about one time in twelve instead of one in fifty-four). No patch is wrong, only less evenly drawn.
- **To reproduce:** Read the table; or count the hat (second) coordinate's metatile over many `hat_tiling_randomise` results.
- **Fix:** none offered. In this repository: kept (it decides which descriptions are generated).

### 99. `spectre.c`: `spectre_valid_hex_letter` is `strchr(letters, letter) != NULL`, and `strchr` finds the terminating zero of any string

- **Where:** spectre.c:30-33
- **What happens:** `spectre_valid_hex_letter` is `strchr(letters, letter) != NULL`, and `strchr` finds the terminating zero of any string: a letter of zero is called valid. `hex_from_letter` then gives it the number 9, one past the last kind of hexagon, and `spectre_tiling_params_invalid` reads past the end of its tables. `grid.c` never passes a zero, since it takes the last character of a description of two or more.
- **To reproduce:** Call `spectre_valid_hex_letter('\0')`: true.
- **Fix:** none offered. In this repository: kept in the C (cannot be reached from a game ID; the port's check says no).

### 100. `midend.c`: `midend_size` takes the device pixel ratio as a `double` and stores it, with a size the user chose, in `preferred_tilesize_dpr`, which is declared `int` beside `preferred_tilesize`

- **Where:** midend.c:99 (`int preferred_tilesize_dpr`), :440; convert_tilesize :344-363
- **What happens:** `midend_size` takes the device pixel ratio as a `double` and stores it, with a size the user chose, in `preferred_tilesize_dpr`, which is declared `int` beside `preferred_tilesize`. A ratio of 1.5 is remembered as 1, so the size comes back half as large again on the next call; a ratio below 1 is remembered as 0, and `convert_tilesize` then divides by zero and turns an infinite `double` into an `int`, which is undefined, before a loop that counts up to it. Built as the tests build it, that loop never ends.
- **To reproduce:** Call `midend_size` with `user_size` true and a ratio of 0.75, then again with `user_size` false.
- **Fix:** none offered. In this repository: kept in the C; the port keeps the ratio as a `double`.

### 101. `midend.c`: `midend_deserialise_prefs` collects the keyword and then the value in the same buffer, setting its length back to zero in between

- **Where:** midend.c:3135 (len set to 0 without writing a terminator; buffer_append :3069-3081)
- **What happens:** `midend_deserialise_prefs` collects the keyword and then the value in the same buffer, setting its length back to zero in between. The buffer's terminator is only written when a character is added, so a line with nothing after the `=` leaves the keyword in it, and the keyword is taken for the value: a string preference is set to its own keyword, and a choice or a boolean is refused or misread instead of being told the value is missing.
- **To reproduce:** A preferences file with a line such as `show-labels=` and nothing after the equals sign.
- **Fix:** none offered. In this repository: kept (the port reads the same).

### 102. `misc.c`: `getenv_bool` tests `strchr("yYtT", env[0])`, and `strchr` finds the terminating zero

- **Where:** misc.c:212 (`strchr("yYtT", env[0])`)
- **What happens:** `getenv_bool` tests `strchr("yYtT", env[0])`, and `strchr` finds the terminating zero: a variable that is set but empty counts as yes.
- **To reproduce:** Run with `PUZZLES_SHOW_CURSOR=` (set, empty): the cursor is shown.
- **Fix:** none offered. In this repository: kept (the port reads the same).

### 104. `midend.c`: Small leaks

- **Where:** (a) N/A, his midend.c:2086 asserts rather than leaking; (b) fixed in 9440e67 (2026-11-15, "Fix memory leaks in `newgame_undo_deserialise_check` in `midend.c`"), after the copy here was taken; (c) N/A; (d) present midend.c:293-321, the animation's oldstate is never freed
- **What happens:** Small leaks. `midend_solve` loses the move the puzzle's solver returned when `execute_move` then refuses it ("Solve unavailable"). `newgame_undo_deserialise_check` encodes four sets of parameters to compare them and frees none, on every undo or redo of a New Game. Boyle's `midend_config_to_encoded_params` never frees the parameters it built when they are valid. And `midend_free` does not free the state kept for an animation in progress.
- **To reproduce:** Run under a leak checker: Guess, Solve twice; any game, New Game then Undo; any custom size dialog; close a game during an animation.
- **Fix:** none offered. In this repository: kept in the C; freed in the port.
- **Note:** Parts (a) and (c) are the Android port's own; (b) and (d) are shared.
