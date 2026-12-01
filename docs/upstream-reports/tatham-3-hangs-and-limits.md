# Draft report to Simon Tatham, part 3: generators and solvers that do not come back, and sizes that are out of reach

**Draft for review. Not sent.**

Checked against `8291b01` (2026-11-28) of https://git.tartarus.org/simon/puzzles.git; line numbers
are at that commit. Found while porting the collection to Rust and playing the port and the C side
by side on the same input, mostly under AddressSanitizer. Each item was confirmed present by reading
the code at that commit; the ways to reproduce were run against the copy this project started from
(Chris Boyle's Android port at `6b32b3fa`, which merged `790f585`), not against `8291b01` itself.

34 items.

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

### 20. `guess.c`: The hint search does not come back in reasonable time on the largest settings

- **Where:** guess.c:770 (brute-force compute_hint)
- **What happens:** The hint search does not come back in reasonable time on the largest settings.
- **To reproduce:** With 10 colours and 10 pegs, press `h`.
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

### 26. `pattern.c`: The generator makes random pictures until the solver can do one from the clues alone

- **Where:** pattern.c:685-718 (generate_soluble loop; rejects one-colour rows)
- **What happens:** The generator makes random pictures until the solver can do one from the clues alone. That takes a few tries at 30x30, a couple of hundred at 40x40, tens of thousands at 50x50, and beyond that it does not end. Long thin grids are slow as well, because a picture with any row or column all of one colour is passed over. More a limitation than a bug, but the game accepts any size. The Rust port gives up after about a million squares' worth of pictures and gives the player some squares of the last one instead, unless "Original generators" is switched on.
- **To reproduce:** Ask for `60x60`, or `3x20`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).
- **Note:** Validate_params (:182) has no upper size limit.

### 28. `lightup.c`: At 3x3 with four-way symmetry (mirror or rotation) and difficulty Tricky, the generator does not finish

- **Where:** lightup.c:1558-1612 (generation loop; difficulty-1 reject ~1595)
- **What happens:** At 3x3 with four-way symmetry (mirror or rotation) and difficulty Tricky, the generator does not finish: it makes grids until one is a Tricky puzzle that is not also an Easy one, adding black squares as it goes, and at that size and symmetry there seems to be none. `validate_params` accepts the settings. (Small sizes at Tricky or Hard with other symmetries can take a long time for the same reason.)
- **To reproduce:** Ask for `3x3b30s4d1` or `3x3b30s3d1`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).
- **Note:** Validate_params (:355-376) still allows 3x3 with symmetry 3/4 at Tricky.

### 31. `signpost.c`: The generator fills the grid with one chain grown from both ends at random and starts again whenever an end has nowhere to go

- **Where:** signpost.c:619-680 (new_game_fill), restart loop :826-837
- **What happens:** The generator fills the grid with one chain grown from both ends at random and starts again whenever an end has nowhere to go. The number of tries grows about tenfold for each five squares on the side: about 15 at 10x10, 1,600 at 20x20, 15,000 at 25x25 (3 to 14 seconds), and 30x30 takes minutes. More a limitation than a bug, but the game accepts any size. The Rust port stops after a number of tries and makes the chain another way, unless "Original generators" is switched on.
- **To reproduce:** Ask for `30x30` or `40x40c`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).
- **Note:** No upper size limit (:430).

### 34. `magnets.c`: The generator fills grids at random until its solver can do one, and the chance falls quickly with size

- **Where:** magnets.c:1716-1719 (generate until check_difficulty passes)
- **What happens:** The generator fills grids at random until its solver can do one, and the chance falls quickly with size: one grid in 25 at 10x9, one in 5,000 at 14x14, one in 40,000 at 17x17, none in 25,000 tried at 20x20. More a limitation than a bug, but the game accepts any size. The Rust port stops after a number of tries and fills the grid another way, unless "Original generators" is switched on.
- **To reproduce:** Ask for `20x20`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).
- **Note:** No upper size limit (:236).

### 35. `tents.c`: The solver's rule for the numbers round the edge goes through every way of choosing which blank squares of a row or column hold the tents still wanted

- **Where:** tents.c:761-830 (enumerates every k-of-n combination per line)
- **What happens:** The solver's rule for the numbers round the edge goes through every way of choosing which blank squares of a row or column hold the tents still wanted. With 40 blank squares and 8 tents that is 77 million ways for one look at one row, and it grows from there, so Solve on a large board entered by hand (or any use of the solver at such a size) does not come back.
- **To reproduce:** Ask for `40x40` and wait; or enter a 60x60 description and choose Solve.
- **Fix:** none offered. In this repository: kept in the C (the port gets the same answers by counting).
- **Note:** Validate_params (:408) has only a minimum of 4 and an overflow check.

### 36. `tents.c`: The generator makes a random solution and keeps it if the puzzle has no other, and the chance falls quickly with size

- **Where:** tents.c:981-1145 (while(1); retries :1036, :1097/:1108, :1143)
- **What happens:** The generator makes a random solution and keeps it if the puzzle has no other, and the chance falls quickly with size: about one in 30 at 20x20, one in 1,300 at 25x25, one in 60,000 at 30x30. Past about 50x50 it cannot even place the tents: tried in a random order, about 187 fit on each thousand squares, and it wants 200. A grid with a side of 4 to 8 and the other long hardly ever passes either, since some row is nearly always empty. More a limitation than a bug, but the game accepts any size. The Rust port stops after a number of tries and makes the puzzle another way, unless "Original generators" is switched on.
- **To reproduce:** Ask for `35x35`, or `4x100`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).

### 37. `tents.c`: `ds->started` is tested before the lines of the grid are drawn and never set, so they are drawn again on every redraw

- **Where:** tents.c:2438 (`!ds->started`, never set true; false at :1966)
- **What happens:** `ds->started` is tested before the lines of the grid are drawn and never set, so they are drawn again on every redraw. Each square paints over them, so nothing shows.
- **To reproduce:** Read `int_redraw`.
- **Fix:** none offered. In this repository: kept (harmless).

### 43. `undead.c`: The solver goes through every combination of monsters along a line of sight (three to the power of the number of monsters), and when the lines one at a time are not enough, through every combination on the whole board

- **Where:** undead.c:858 (solve_iterative), :931 (solve_bruteforce), :552; 54-square cap at :218 still allows 18x3
- **What happens:** The solver goes through every combination of monsters along a line of sight (three to the power of the number of monsters), and when the lines one at a time are not enough, through every combination on the whole board. The generator avoids long lines by its limits on them, but Solve on a description from elsewhere does not: a row of 18 squares with no mirror is 387 million combinations for each pass over that row. The limit of 54 squares on the size of a grid presumably exists because of this.
- **To reproduce:** Enter an `18x3` game with no mirrors (the grid part of the description is `zzb`, and the clues are whatever some filling of it gives) and press Solve.
- **Fix:** none offered. In this repository: kept in the C (the port gets the same answers by counting).

### 59. `tracks.c`: The generator lays its path by a random walk from the way in that starts again whenever it is stuck, and again until the path happens to pass through every row and column (and, by default, until no two neighbouring clues are 1)

- **Where:** lay_path tracks.c:442, add_clues :607, new_game_desc :724; validate_params :196-207 has only a minimum and an INT_MAX check
- **What happens:** The generator lays its path by a random walk from the way in that starts again whenever it is stuck, and again until the path happens to pass through every row and column (and, by default, until no two neighbouring clues are 1). The number of walks grows very quickly with the board: a few hundred at 20x20, about a hundred thousand at 40x40. Hard also turns down every board whose first solve uses no Hard rule, about 300 of them for each one kept at 20x20. And each clue is tried by solving the whole puzzle again. More a limitation than a bug, but the game accepts any size. The Rust port lays the path and chooses the clues another way above 900 squares (400 for Hard), unless "Original generators" is switched on.
- **To reproduce:** Ask for `40x40dt`, or `25x25dh`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).
- **Note:** A limitation; algorithm unchanged.

### 64. `pearl.c`: The generator makes a random loop, gives it every clue it allows, and starts again unless the solver can do the puzzle from those

- **Where:** pearl.c:1238 on (new_clues makes new loops in while(1)); no upper size limit (:286-297)
- **What happens:** The generator makes a random loop, gives it every clue it allows, and starts again unless the solver can do the puzzle from those. The chance falls quickly with size: about one loop in 20 at 8x8, one in 100 at 10x10, fewer than one in 300 at 12x12, and each loop is slower to make and to solve. Just above 100 squares it takes from a tenth of a second to several seconds on a desktop, by luck, 29x5 took 20 seconds, and at 15x15 it had not finished after a minute and a half. More a limitation than a bug, but the game accepts any size. The Rust port mends a loop that cannot be solved instead of making another, above 100 squares, unless "Original generators" is switched on.
- **To reproduce:** Ask for `15x15de`, or `29x5de`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).
- **Note:** 6d4b20c (2023) only reuses the grid structure.

### 67. `bridges.c`: With one bridge at most between islands and loops allowed, nothing can be generated at Medium on a board of 4x4 or more

- **Where:** bridges.c:1990-1996 (too-easy retry; MIN_SENSIBLE_ISLANDS=3 at :1846); validate_params :811-826 allows it
- **What happens:** With one bridge at most between islands and loops allowed, nothing can be generated at Medium on a board of 4x4 or more: the generator never returns. It turns down every layout that the level below can solve, and there what Medium adds to Easy is nothing. Medium's rule gives an island a bridge in a direction when it cannot reach its number without one; with single bridges that is when its number is as many as the directions it has, which is Easy's rule exactly. (Without loops Medium also has its test for a bridge that would close a loop, so that combination is fine.) Only a layout of three islands or fewer escapes the test, which a 3x3 gives and larger boards do not.
- **To reproduce:** Choose Custom, one bridge per direction, loops allowed, Medium, any size from 4x4: `7x7m1d1`.
- **Fix:** none offered. In this repository: kept in the C (the port makes the puzzle at Easy, unless "Original generators" is on).
- **Note:** Code identical; the Medium=Easy argument not re-derived.

### 68. `bridges.c`: The generator lays islands out at random and starts again unless the solver finishes the layout at the level asked for and not at the one below

- **Where:** bridges.c:1850-2002 (makes layouts until one is solvable)
- **What happens:** The generator lays islands out at random and starts again unless the solver finishes the layout at the level asked for and not at the one below. The fuller a large board the less likely the solver finishes it, so what gets through on a large board is what happens to have few islands, after many tries: islands take about a quarter of the squares at 7x7, a tenth at 30x30 and a twentieth at 45x45, and a 60x60 takes ten seconds or more and can come out with as few as fourteen islands in its 3600 squares. With more than two bridges allowed it is slower sooner (several seconds at 40x40). Some combinations are slow at any size: `9x9i25e100m1Ld2` had not finished after a minute. The solver adds to the cost, since for every bridge it tries it works out again what is possible on every square, copies its record of joined islands and asks of every island whether it can be finished. More a limitation than a bug, but the game accepts any size. The Rust port mends a layout that cannot be solved instead of making another, above 40x40 (30x30 with more than two bridges), unless "Original generators" is switched on.
- **To reproduce:** Ask for `60x60i30e10m2d2`, and count the islands.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).
- **Note:** A limitation; no size cap beyond INT_MAX.

### 69. `galaxies.c`: A 3x3 board at Unreasonable is never generated

- **Where:** galaxies.c:1456-1516 (makes layouts until the difficulty matches); validate_params :327-343 accepts 3x3
- **What happens:** A 3x3 board at Unreasonable is never generated: the generator makes layouts until one needs a guess and still has a single answer, and with nine squares there is none. `validate_params` accepts the settings. (3x4 and 4x3 are fine.)
- **To reproduce:** Ask for `3x3du`.
- **Fix:** none offered. In this repository: kept in the C (the port makes the puzzle at Normal, unless "Original generators" is on).

### 70. `galaxies.c`: The generator makes a whole layout at random and starts again unless the solver rates it at exactly the level asked for, and the chance falls quickly with size

- **Where:** galaxies.c:1445-1516
- **What happens:** The generator makes a whole layout at random and starts again unless the solver rates it at exactly the level asked for, and the chance falls quickly with size: at Normal two layouts in ten pass at 15x15 and none in ten at 25x25. On a desktop a Normal board takes under a tenth of a second at 20x20, about half a second at 25x25, up to four seconds at 30x30, and a 40x40 had not finished after 25 seconds; Unreasonable takes up to three seconds at 25x25 and thirteen at 30x30. The solver adds to the cost: for every dot, `solver_expand_fromdot` first clears its mark from every square of the board. More a limitation than a bug, but the game accepts any size. The Rust port mends the regions the solver is stuck on instead of starting again, above 625 squares (400 at Unreasonable), unless "Original generators" is switched on.
- **To reproduce:** Ask for `40x40dn`, or `30x30du`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).
- **Note:** 47de8f4 (2023) removed maxtries; it still starts again whenever the difficulty does not match.

### 72. `map.c`: `fourcolour` colours the generated map by plain backtracking

- **Where:** map.c:693-815 (fourcolour_recurse, plain backtracking)
- **What happens:** `fourcolour` colours the generated map by plain backtracking: the region with the fewest colours left is given one at random, and when a region is left with none the search steps back one region at a time. It either finishes almost at once or goes wrong early and is at it for seconds, minutes or for ever. Measured over random seeds, that is about one map in a hundred at the largest preset (30x25, 75 regions), one in three at 300 regions and every map at 1250, so the game sometimes hangs on "New game" at its own presets and cannot make a large custom map at all.
- **To reproduce:** Ask for `100x100n1250dn`; or make new 30x25 games of 75 regions until one does not come.
- **Fix:** none offered. In this repository: kept in the C (the port colours the map another way once the search has gone on too long, unless "Original generators" is on).

### 73. `map.c`: The generator makes maps until one cannot be solved a level below the one asked for

- **Where:** map.c:1589-1591 (`tries = 50` at :1441, used only when n<9 or n>2*wh/3)
- **What happens:** The generator makes maps until one cannot be solved a level below the one asked for. It gives that up after 50 tries (a local `tries`) only when there are fewer than nine regions or more than two for every three squares; outside that, small or narrow maps that never need Hard's or Unreasonable's reasoning are tried for ever. `validate_params` accepts them.
- **To reproduce:** Ask for `4x4n10dh`, `4x4n9du`, `2x8n9dh` or `3x5n10du`.
- **Fix:** none offered. In this repository: kept in the C (the port takes a puzzle of any level after about a second of maps, unless "Original generators" is on).

### 75. `map.c`: Three parts of the generator are slower than they need be on large maps

- **Where:** map.c:456 (extend_options loops over all regions; there is a FIXME saying so); map_solver :951
- **What happens:** Three parts of the generator are slower than they need be on large maps. `extend_options` looks at every region for each square it considers, where only the four beside the square matter. The solver clears its search marks for every region on every search. And at Unreasonable each clue is tested by solving the whole map again with full recursion, which now and then takes more guesses than can be waited for. More limitations than bugs, but the game accepts any size.
- **To reproduce:** Time `100x100n1250du`, once the colouring of bug 72 is out of the way.
- **Fix:** none offered. In this repository: kept (same puzzles; the port does the same work more cheaply, and bounds it at Unreasonable unless "Original generators" is on).
- **Note:** Solver and Unreasonable parts unchanged, not re-timed.

### 81. `loopy.c`: The generator takes numbers away one at a time and solves the whole grid from nothing after each, and every pass of the solver goes over every face, dot and edge

- **Where:** loopy.c:1478-1511 (remove_clues solves again after each removal), :1544-1546 (endless add_full_clues loop); validate_params :699-721 adds only overflow limits
- **What happens:** The generator takes numbers away one at a time and solves the whole grid from nothing after each, and every pass of the solver goes over every face, dot and edge. The time grows with the square of the grid: about 3.5 seconds for a 30x30 grid of squares at Hard on a desktop and, by that rule, minutes at 100x100 (not timed to the end), and `validate_params` allows any size. The port visits only what has changed since it was last looked at and does not solve again for a number that played no part the last time; it makes the same puzzles five or six times sooner (30x30 Hard in 0.6 seconds, 100x100 Easy in about half a minute). More a limitation than a bug. Separately, on a very small grid no loop may have numbers the solver can finish from, and the generator then makes loops for ever.
- **To reproduce:** Time `30x30t0dh` and `100x100t0de`.
- **Fix:** none offered. In this repository: kept (same puzzles; the port does the same work more cheaply).

### 91. `solo.c`: `solver_set`, behind the Advanced and Extreme levels, tries every subset of the squares of a row, column or block that are not yet settled

- **Where:** solo.c:997 on (subset enumeration :1077-1079); validate_params limits only c*r<=31
- **What happens:** `solver_set`, behind the Advanced and Extreme levels, tries every subset of the squares of a row, column or block that are not yet settled: the time doubles with each such square. At 3x3 that is nothing; a 4x4 at Advanced takes a third of a second on a desktop, a 5x5 at Advanced a minute, and anything larger is out of reach. And each call of the solver starts again from the top after every deduction, with every row checked against every block for every digit in between. The port rules out in one go what all those subsets would between them (it pairs the squares with digits and looks for the digits a square cannot be given in any pairing), and passes over the row and block pairs that have nothing to give; the solver comes to rest in the same place, so the puzzles are the same: a 5x5 at Advanced takes a second or two.
- **To reproduce:** Ask for a 5x5 at Advanced.
- **Fix:** none offered. In this repository: kept in the C (same puzzles; the port finds the same sets another way).

### 92. `solo.c`: For a jigsaw the generator draws random blocks and then fills the grid by backtracking that takes the square with the fewest digits left and looks no further ahead; after as many steps as the square of the number of squares it gives up and draws new blocks

- **Where:** solo.c:3716 (gridgen step limit area*area), divvy_rectangle :3698; no new size limit
- **What happens:** For a jigsaw the generator draws random blocks and then fills the grid by backtracking that takes the square with the fewest digits left and looks no further ahead; after as many steps as the square of the number of squares it gives up and draws new blocks. Among crooked blocks that search mostly fails, and the larger the grid the fewer sets of blocks can be filled at all: a jigsaw of 12 takes a few hundred sets of blocks and about a second on a desktop, one of 14 up to a quarter of a minute, one of 16 was not made in a minute. Above 12 the port fills the grid with a search that works out after each digit what every row, column and block can still hold, and gives up on a set of blocks as soon as it has taken more steps than a grid that can be filled needs: 16 takes a second or so, 18 a few seconds, 20 the better part of a minute, and the largest sizes are still out of reach (it is the blocks, not the search, that are wanting).
- **To reproduce:** Ask for a jigsaw of 16 (`16j`).
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated; the port fills large jigsaws another way, unless "Original generators" is on).

### 93. `solo.c`: The generator makes grids until one comes out at exactly the level asked for, and for some settings none does, or hardly ever, so it does not come back

- **Where:** solo.c:3693 (while(1) until the level matches exactly, :3863-3866)
- **What happens:** The generator makes grids until one comes out at exactly the level asked for, and for some settings none does, or hardly ever, so it does not come back: a 3x2 with eight-way symmetry at Unreasonable, and a 3x3 Killer with the Killer level a preset that was not Killer leaves (`DIFF_KMINMAX`). That level is not part of a parameter string (see number 84), so a Killer puzzle asked for by a typed ID after a preset that was not Killer has it. Neither was made in most of a minute on a desktop.
- **To reproduce:** Type `3x2m8du` as a random seed ID; or choose "3x3 Trivial" and then type `3x3k#1`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).

### 97. `grid.c`: `grid_trim_vigorously` allocates and fills a table with an `int` for every ordered pair of dots in the untrimmed patch, and then looks through whole rows of it for every dot

- **Where:** grid.c:389-414 (num_dots^2 pair table)
- **What happens:** `grid_trim_vigorously` allocates and fills a table with an `int` for every ordered pair of dots in the untrimmed patch, and then looks through whole rows of it for every dot: memory and time go as the square of the number of dots. A 40x40 grid of hats or spectres has 7,000 dots and takes half a second on a desktop where everything else about the grid takes a few milliseconds; 80x80 hats have 28,500 dots and want a table of 3 gigabytes.
- **To reproduce:** Loopy, Hats, 80x80.
- **Fix:** none offered. In this repository: kept in the C (the port does the same trimming from lists of neighbours).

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
