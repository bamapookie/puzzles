# Draft report to Simon Tatham, part 4: sizes that are out of reach

**Draft for review. Not sent.**

Checked against `8291b01` (2026-11-28) of https://git.tartarus.org/simon/puzzles.git; line numbers
are at that commit. Found while porting the collection to Rust and playing the port and the C side
by side on the same input, mostly under AddressSanitizer. Each item was confirmed present by reading
the code at that commit; the ways to reproduce were run against the copy this project started from
(Chris Boyle's Android port at `6b32b3fa`, which merged `790f585`), not against `8291b01` itself.

17 items. None of these is a fault at the sizes the collection offers. Each is a generator or
solver whose time grows so fast with size that boards the game accepts cannot be made or solved in
reasonable time. They may well be considered working as designed; they are written down because a
port that offers very large boards has to do something about each. Hangs at small sizes are in
[part 3](tatham-3-hangs-at-small-sizes.md).

### 20. `guess.c`: The hint search does not come back in reasonable time on the largest settings

- **Where:** guess.c:770 (brute-force compute_hint)
- **What happens:** The hint search does not come back in reasonable time on the largest settings.
- **To reproduce:** With 10 colours and 10 pegs, press `h`.
- **Fix:** none offered. In this repository: kept.

### 26. `pattern.c`: The generator makes random pictures until the solver can do one from the clues alone

- **Where:** pattern.c:685-718 (generate_soluble loop; rejects one-colour rows)
- **What happens:** The generator makes random pictures until the solver can do one from the clues alone. That takes a few tries at 30x30, a couple of hundred at 40x40, tens of thousands at 50x50, and beyond that it does not end. Long thin grids are slow as well, because a picture with any row or column all of one colour is passed over. More a limitation than a bug, but the game accepts any size. The Rust port gives up after about a million squares' worth of pictures and gives the player some squares of the last one instead, unless "Original generators" is switched on.
- **To reproduce:** Ask for `60x60`, or `3x20`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).
- **Note:** Validate_params (:182) has no upper size limit.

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

### 68. `bridges.c`: The generator lays islands out at random and starts again unless the solver finishes the layout at the level asked for and not at the one below

- **Where:** bridges.c:1850-2002 (makes layouts until one is solvable)
- **What happens:** The generator lays islands out at random and starts again unless the solver finishes the layout at the level asked for and not at the one below. The fuller a large board the less likely the solver finishes it, so what gets through on a large board is what happens to have few islands, after many tries: islands take about a quarter of the squares at 7x7, a tenth at 30x30 and a twentieth at 45x45, and a 60x60 takes ten seconds or more and can come out with as few as fourteen islands in its 3600 squares. With more than two bridges allowed it is slower sooner (several seconds at 40x40). Some combinations are slow at any size: `9x9i25e100m1Ld2` had not finished after a minute. The solver adds to the cost, since for every bridge it tries it works out again what is possible on every square, copies its record of joined islands and asks of every island whether it can be finished. More a limitation than a bug, but the game accepts any size. The Rust port mends a layout that cannot be solved instead of making another, above 40x40 (30x30 with more than two bridges), unless "Original generators" is switched on.
- **To reproduce:** Ask for `60x60i30e10m2d2`, and count the islands.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).
- **Note:** A limitation; no size cap beyond INT_MAX.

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

### 97. `grid.c`: `grid_trim_vigorously` allocates and fills a table with an `int` for every ordered pair of dots in the untrimmed patch, and then looks through whole rows of it for every dot

- **Where:** grid.c:389-414 (num_dots^2 pair table)
- **What happens:** `grid_trim_vigorously` allocates and fills a table with an `int` for every ordered pair of dots in the untrimmed patch, and then looks through whole rows of it for every dot: memory and time go as the square of the number of dots. A 40x40 grid of hats or spectres has 7,000 dots and takes half a second on a desktop where everything else about the grid takes a few milliseconds; 80x80 hats have 28,500 dots and want a table of 3 gigabytes.
- **To reproduce:** Loopy, Hats, 80x80.
- **Fix:** none offered. In this repository: kept in the C (the port does the same trimming from lists of neighbours).
