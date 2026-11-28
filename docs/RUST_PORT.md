# Moving the puzzle engines to Rust

The puzzle collection is being moved from C to Rust gradually: one module at a time, with the app
shippable after every step. This document describes how a port is done and what it has to pass.

## Status

| Module | Rust | Notes |
| --- | --- | --- |
| `random.c` (SHA-1 and the random number generator) | `src/random.rs` | Bit for bit identical. |
| `fifteen.c` | `src/puzzles/fifteen.rs` | Solvability check is now linear instead of quadratic. |
| `sixteen.c` | `src/puzzles/sixteen.rs` | Same faster solvability check. |
| `twiddle.c` | `src/puzzles/twiddle.rs` | |
| `flip.c` | `src/puzzles/flip.rs` | 1x2 with a random matrix never finishes generating, as in the C |
| `flood.c` | `src/puzzles/flood.rs` | |
| `pegs.c` | `src/puzzles/pegs.rs` | Long thin random boards (15x50, say) take the generator a very long time, as in the C. |
| `blackbox.c` | `src/puzzles/blackbox.rs` | A maximum ball count above the number of squares can still hang the generator, as in the C. |
| `guess.c` | `src/puzzles/guess.rs` | Two upstream cursor bugs on the submit position are fixed in the kept C as well (see `NOTICE.md`). |
| `samegame.c` | `src/puzzles/samegame.rs` | Selecting a region and settling the grid after a move are linear in the board size instead of repeated sweeps; results are identical. |
| `cube.c` | `src/puzzles/cube.rs` | Single precision arithmetic in the same order as the C, with the C library for `cosf`, `sinf` and `acosf`. |
| `netslide.c` | `src/puzzles/netslide.rs` | `%g` and `strtod` for the barrier probability go through the C library (`util::format_g`, `util::strtod`). The ring cursor helpers `c2pos`, `c2diff` and `pos2c` from `misc.c` are in `game.rs`. |
| `mosaic.c` | `src/puzzles/mosaic.rs` | `shuffle` from `misc.c` is `RandomState::shuffle`. The aggressive generator's "can this clue go?" test is a new worklist solver (`QuickCheck`) that gives the same answers as the C's repeated full solves: a 100x100 board takes about 3 seconds instead of 50, and makes the same puzzle. Two upstream bugs are fixed in the C as well (see `NOTICE.md`). Long thin boards (3x40 and up) are slow to generate, as upstream, because whole random pictures are thrown away until one is solvable; tests avoid them. `solve_cell` returns -1 in a plain `char`, which only works where `char` is signed; the Rust uses a signed value everywhere. |
| `inertia.c` | `src/puzzles/inertia.rs` | The route finder gives the same routes as the C but searches far less: distances to and from the growing tour are corrected incrementally, the searches around each gem stop at a depth that is doubled until the best splice is certain, and only touched entries are cleared. A hint on a 100x100 board takes about 0.08 seconds instead of 1.7, which matters because a new route is found every time the player leaves the old one. `State::clone` clears `dead`, as `dup_game` does, because the midend's copies rely on it. The Android-only `inertia_follow` drawing call is `Drawing::inertia_follow`. Long thin boards (3x150) take very long to generate, as upstream. |
| `untangle.c` | `src/puzzles/untangle.rs` | Coordinates are `i64` (C `long`). The generator skips vertices already found unable to take another edge, which gives the same graphs far sooner (1000 points: 14s in C, 0.3s here). The build now defines `HAVE_STDINT_H` so the kept C uses real 64-bit arithmetic in its crossing test, and a wrong comparison for collinear edges with different denominators is fixed in both. Every move still re-tests all pairs of edges, as upstream; that is quick enough up to a few thousand points. |
| `range.c` | `src/puzzles/range.rs` | The solver makes the same deductions in the same order but skips work that cannot produce any (clues whose view has not changed, black squares already dealt with, the connectedness search when no new black square could matter), so generation is several times quicker (64x64: 66s in C, 9s here). The C's recursive search, which can never record a deduction, is left out; see the comment on `Solver`. Sizes are signed bytes as in the C, so `w + h` is at most 128. |
| `dominosa.c` | `src/puzzles/dominosa.rs` | The solver's lists of remaining placements keep the C's order (removal moves the last entry into the gap), since the deductions depend on it; pointers have become indices. Set analysis looks up each subset's dominoes in a table built from smaller subsets instead of recomputing them, which makes Hard and Extreme generation about six times quicker (order 9 Extreme: about 10s a board in C, under 2s here). Generation above the presets is still limited by the method itself, which makes random boards until one has the wanted difficulty: Basic at order 20 takes a fraction of a second but at order 30 did not finish in a minute, and Hard at order 12 takes about 3s; Ambiguous is quick at any size. |
| `mines.c` | `src/puzzles/mines.rs` | Layouts are identical to the C's but made much faster, most of all dense ones (16x16 with 99 mines about 6 times, 100x100 with 3500 mines 87s in C and under 4s here). When the generator has to move mines to get its solver unstuck, the C gives every square a random number and sorts them all to pick a handful; the random stream is a hash of a counter, so here only the squares on the edge of known space get their numbers worked out (the same numbers) and the stream is moved on past the rest (`RandomState::lookahead`, `skip_bytes`). The solver keeps a list of that edge and running counts instead of rescanning the grid, and its sets hang off the grid square of their corner instead of living in a tree. Opening a blank area uses a list of squares to visit rather than repeated sweeps of the grid. The game needs the midend it belongs to (to hand back the description once the first click has made the layout), which is `Game::new_game_in_midend`, and `Game::set_public_desc`. A very dense board still takes a hundred failed attempts before the generator allows itself larger changes, as upstream: 200x200 with 12000 mines takes about 13s. |
| `net.c` | `src/puzzles/net.rs` | With the Android port's dragging: a tile follows the finger round, a tap turns it and a long press locks it. Puzzles are identical to the C's. The lists the generator draws from at random (where the tree can grow next, where a barrier can go) are a counting tree over a fixed numbering in place of the C's sorted tree, which makes boards with barriers, or without the promise of one solution, two to three times quicker to make; with that promise nearly all the time goes on the solver, run afresh after every adjustment, and is about the same as the C (100x100 well under a second, 200x200 about ten). A work list for the solver that follows every dependency, so that it need not go round all the squares again, gave the same answers but was no quicker and was dropped. Fixes a hang upstream, in play and in making boards two squares across (see NOTICE.md). |
| `palisade.c` | `src/puzzles/palisade.rs` | Puzzles are identical to the C's. The solver is run afresh for every clue the generator tries taking away, and the C's goes over the whole grid with every rule until a round finds nothing; this one notes which squares have changed and each rule passes over the rest, which makes the same deductions in the same order about three times quicker on a large board (30x30 in regions of 15: about two seconds against six and a half). The Android port's keys for the sides of the square under the cursor are asked for only with the whole-square cursor, which needed `request_keys_given` in the `Game` trait. |
| `unruly.c` | `src/puzzles/unruly.rs` | Puzzles are identical to the C's. The generator fills a grid at random a square at a time, running the solver after each, and starts again whenever the result is not a valid grid, which on a large board is nearly always (thousands of tries at 30x30, tens of thousands at 40x40); so the cost of one run of the solver is what matters. The C's goes over the whole grid with every rule, from the top after every find. This one keeps note of the squares and lines that have changed and looks only there, in the same order, so that even on a grid that has gone wrong it fills the same squares. That is about three times quicker at 20x20 and nine at 30x30 (one second against ten); the number of tries is the C's, as it must be for the same puzzle, and grows too fast for boards much past 40x40. The tests keep a plain copy of the C's method to check the quick one against. |
| `singles.c` | `src/puzzles/singles.rs` | Puzzles are identical to the C's. To find the squares that would cut the white region in two if blackened, the C blackens each candidate in turn and floods the grid, which the generator does after every square it places; here one depth-first walk of the region finds them all (they are its cut vertices), with the same answers in the same order. A 50x50 Tricky grid takes 0.06s against 7.4s, and 61x61 0.12s against 28s. Easy grids get rare as the size grows, in both languages: 30x30 takes a second or two here. The C accepted a size of 62, for which it has no character; the limit is 61 in both now. |
| `towers.c` | `src/puzzles/towers.rs` | Puzzles are identical to the C's. The slow part of the solver is the exhaustive analysis of a clue's line: every arrangement of heights the candidates allow. The generator takes away one tower or clue at a time and solves again, so the same lines come up in the same state over and over; here the result for a line (the clue and the candidates in each square) is remembered for the length of a generator run. The deductions are the same in the same order. A 9x9 takes 0.15 to 0.25s at Hard or Extreme against 0.8 to 1.7s, and 0.5 to 0.8s at Unreasonable against 3 to 4.4s. |
| `unequal.c` | `src/puzzles/unequal.rs` | Unequal and Adjacent. Puzzles are identical to the C's. Nearly all the time goes in the shared Latin square solver, so the gains are those described under `latin.c`: a 12x12 Tricky takes 0.09s against 1.5s, a 14x14 Extreme 0.3s against 12s and a 15x15 Tricky 0.3s against 22s. Past that the C cannot be waited for: here 20x20 takes 1s at Easy and 3.5s at Tricky or Extreme, 25x25 4s and 14s, and 32x32 18s and about 80s (Adjacent 1.5s and 19s). |
| `keen.c` | `src/puzzles/keen.rs` | Puzzles are identical to the C's. A quotient clue of 0, which only a description written by hand can have, made the C read outside the solver's table; here it simply cannot be met. In a description, `z` was written for 25 joined squares in a row with more to follow but read back as 26 and a boundary; it is read as written in both now. As in the C, asking for a kind of puzzle that hardly exists (4x4 Unreasonable with multiplication only) keeps the generator looking indefinitely. |
| `filling.c` | `src/puzzles/filling.rs` | Puzzles are identical to the C's. The solver's floods keep a list of the squares they reach where the C marks the board and then goes over all of it to take the marks off, and the search for squares a group cannot do without looks only near the group; the deductions are the same in the same order (tested against plain copies of the C's methods). That part is about three times quicker, but it is not what limits the size: the generator throws the whole board away and starts again whenever one square cannot be placed, and the number of tries grows very fast with the grid (20x20 0.4s here and 0.6s in C, 25x25 6s and 7s, 30x30 minutes in both). So grids of more than 400 squares are made another way here, which breaks up the one region at a dead end and carries on: a 100x100 board is filled in a few hundredths of a second. Those puzzles are not the C's; "Original generators" in the app's settings goes back to the C's way at any size (see below). Taking clues away, which solves the board afresh for each one, is then what takes the time; on those grids each try solves only a window of the board round the clue, with the whole board solved every 128 tries to be sure (and the few at fault put back when it cannot be). That leaves as few clues as the long way to within a hundredth, and the puzzle is always one the solver can do. In all: 40x40 0.9s, 60x60 3s, 100x100 14s. Solve fills in whatever can be worked out and never reports failure, as in the C (whose error message the midend never gets to show). Three faults in the C were put right: see `docs/UPSTREAM_BUGS.md`. |
| `pattern.c` | `src/puzzles/pattern.rs` | Puzzles are identical to the C's wherever the C's generator gets there (see below). The line solver keeps the C's search and its shortcut exactly (a span of starting positions tried for each run, and a span that worked, which stand in for positions never tried: the answers depend on it, and so on which pictures count as soluble), but checks each placing in constant time from tables and adds what it learns to the result as ranges, where the C fills in a trial row square by square and ORs all of it in at every arrangement; tested against a plain copy of the C's. A try at 30x30 takes a fifth of a millisecond. What limits the size is the generator: it makes random pictures until the solver can do one, which takes a few tries at 30x30, a couple of hundred at 40x40, tens of thousands at 50x50 and does not end beyond that, nor soon on long thin grids (3x20), where few pictures have no line all of one colour. So after about a million squares' worth of pictures tried, the last is kept and squares of it are given to the player (the description's clue-squares section, which the C reads but only its separate picture tool writes) until the solver can do it: at each point where the solver is stuck, the one of the next sixteen unknown squares in reading order from which it gets furthest. About one square in seventy is given at 100x100. Up to 40x40 that practically never comes into it; in all 40x40 0.1s, 60x60 to 100x100 0.3s, 200x200 1.7s, 300x300 7s. "Original generators" in the app's settings makes pictures without limit as the C does. Two faults in the C were found (one put right): see `docs/UPSTREAM_BUGS.md`. |
| `slant.c` | `src/puzzles/slant.rs` | Puzzles are identical to the C's, at every size and both levels. The C's solver makes pass after pass over the whole grid until a pass finds nothing: over a hundred passes on a 60x60 grid, for each of the thousands of times the generator runs it. Here each pass visits only the places where something has changed since they were last looked at (a square filled in beside a clue, two sets of points joined, a set left with one way out, a v shape ruled out), in the same order as the C's pass, so that it does exactly what the C does, four times faster at 60x60; tested against a plain copy of the C's passes, contradictions and stuck grids included. Hard cannot be had quicker than that without risking a different puzzle, because what its solver finds depends on the order it looks in (when it learns from v shapes that two sets of squares slant alike, it may drop which way one of them slants). Easy can: its solver has two rules, and with the lines known each can be written down once (round a clue, the squares that point at it follow from the others and the others from them; a square follows from the squares on the way round between the ends of the line it does not have), and what they reach does not depend on order. So the generator keeps one reason for each square, and when it takes a clue away it looks only at the squares whose reasons rested on it, and at whether the remaining rules reach them again: the same answer as solving the whole grid without the clue, which is what the tests compare it with. Easy: 60x60 0.04s (the C's way 2s), 100x100 0.2s, 200x200 3s. Hard: 40x40 1.4s, 60x60 6s (the C's way 24s), 100x100 about 50s. One fault in the C was found and put right: see `docs/UPSTREAM_BUGS.md`. |
| `lightup.c` | `src/puzzles/lightup.rs` | Puzzles are identical to the C's, at every size and all three levels. Most of the C's time goes on its solver, which tries every rule at every square on each pass over the board, and which the generator runs from nothing for every grid it tries (over a hundred grids for a 100x100 puzzle, most of them not puzzles at all), then for every number it tries to take away, and at Hard twice more for every guess. Two things are done about it. First, the solver used for generation does what the C's does in the same order, but tries a rule only at a square where something that rule looks at has changed since it last had nothing to say there (a square that could light it has been lit or ruled out, a light has gone in beside a number, a number has come down to one light to place); what it does, guesses and all, is tested to be the same as the plain port's, down to which numbers it marks as used. Second, when it takes a number away it does not solve the board again. It keeps, for each light and each ruled-out square, the facts that was worked out from, withdraws whatever rested on the number, and tries the rules again only where they could bring something back. That gives the same answer because what the rules reach from the numbers of a puzzle that has a solution does not depend on the order they are applied in (from a position with no solution it can, which is why guesses are followed in the C's order); each answer is tested against solving afresh. Counting the lights that shine on one another as they go, where the C looks over the whole grid after each one, takes most of the rest. Easy: 60x60 0.2s (the C 1s), 100x100 0.7s (the C 8s), 200x200 3s. Tricky: 60x60 0.5s (the C 9 to 16s), 100x100 1.5s, 200x200 6.5s. Hard: 40x40 0.5s (the C 4.5s), 60x60 1.2s (the C 20 to 35s), 100x100 4.5s. The Solve command still uses the plain port of the C's solver. One hang in the C was found and kept: see `docs/UPSTREAM_BUGS.md`. |
| `signpost.c` | `src/puzzles/signpost.rs` | Puzzles are identical to the C's wherever the C can make them in reasonable time, which is up to about 20x20. Two parts of the C's generator are slow. It fills the grid with a chain grown from both ends, a square at a time picked at random, and starts again whenever an end has nowhere to go, which is nearly always: about 15 tries at 10x10, 1,600 at 20x20, 15,000 at 25x25, and ten times as many for each five squares more on the side. No port that makes the same boards can avoid those tries, so this is the third puzzle under the exception below: the C's way is tried a limited number of times (5,000 at 20x20, fewer on larger grids, where they would be wasted), and then the chain is made another way that always works, unless "Original generators" is on. That way starts from a chain that goes along each row in turn and changes one link at a time, ten times as many times as there are squares: an end of the chain is linked to a square in line with it, picked at random, and the link that square had on that side is dropped, which leaves a chain with a new end. The second slow part is choosing the numbers to give. The C gives numbers at random until its solver can do the grid, then tries taking each back, and solves from nothing every time, about once per square. Here the same numbers are chosen with far less solving (tested against the plain port of the C's loop, and against the C). A second solver makes the links the C's makes but keeps going from where it was when a number is given, looking again only at squares for which something changed; that the two end with the same links is argued in the source and tested. And numbers are taken back by halves: if the solver finishes with none of a group given, none of the group is needed, and the solving done for a group is shared by everything inside it. Should the quick way ever disagree with the C's solver about the finished puzzle, the C's loop is run instead. 20x20 0.2 to 0.5s (the C 1s), 25x25 0.4 to 0.7s (the C 3 to 14s), 40x40 1s, 60x60 4.5s, 100x100 about 40s; on large boards most numbers have to be given (seven in ten at 40x40), because the solver only links a square that has one place to go. Two faults in the C were found and fixed: see `docs/UPSTREAM_BUGS.md`. |
| `tree234.c` (as used by Flip and Pegs) | `src/tree234.rs` | sorted set with the same operations; the C stays for puzzles not yet ported |
| `dsf.c` (as used by Range and Dominosa) | `src/dsf.rs` | Disjoint set forests, including the flip and minimum variants, with the same choice of root and path compression as the C. The C file stays for the puzzles not yet ported. |
| `sort.c` | `src/sort.rs` | `arraysort`, the same heapsort, so that elements comparing equal end up in the same order as in C. |
| `findloop.c` | `src/findloop.rs` | Bridge finding in a graph, with the same answers to the same queries. The C file stays for the puzzles not yet ported. |
| `laydomino.c` | `src/laydomino.rs` | Random domino tilings of a rectangle, drawing the same random numbers. The C file stays for Magnets. |
| `divvy.c` | `src/divvy.rs` | Random division of a rectangle into connected pieces of equal size, drawing the same random numbers to the same result. The C works out again for every square, each time a piece grows, what could be added to or taken from what, and looks through every square for one to add; here only the surroundings of the squares that changed hands are worked out again and only the squares beside the piece are looked at, which is from six times quicker (16x10 in fours) to over fifty (60x60 in twelves). The C file stays for the puzzles not yet ported. |
| `matching.c` | `src/matching.rs` | Bipartite matching (Hopcroft-Karp), drawing the same random numbers to the same matching. The C file stays for the puzzles not yet ported. |
| `latin.c` | `src/latin.rs` | Random Latin squares and rectangles, the same as the C's, and the solver that Towers, Unequal and Keen build on, with the same answers and the same grading. Three things make it quicker on large grids. The count of candidates left in each square, and of places left for each digit in each row and column, is kept up to date as candidates are ruled out, with a list of the counts that have come down to one, so looking for the next forced digit does not go through the whole grid. Set elimination uses a word of bits for each row in place of a loop over its squares. And where a line has ten or more unsettled squares, set elimination is done by finding a perfect matching of squares to digits and ruling out every candidate that no perfect matching uses, in place of trying every subset (2^n of them): the rules only ever rule candidates out, so what is left when no rule applies is the same whichever order they are applied in, and with it the grade and the answer. The tests compare the two on thousands of grids. |

Everything else is still the C in `app/src/main/cpp/puzzles/`.

## How the two languages fit together

The Rust code is the crate in `app/src/main/rust`. Cargo builds it as a static library, and CMake
links that into the same `libpuzzles.so` (and generator executable) as the C. The library is
`no_std`: it allocates from the C heap and reports a panic through the same `fatal()` the C uses,
so it adds little more to the app than the ported code itself.

A ported module exports exactly the C symbols of the file it replaces, and CMake stops compiling
that file. Nothing else can tell the difference:

- A helper module such as `random.rs` exports its functions (`random_upto` and so on) with
  `#[no_mangle] extern "C"`.
- A puzzle implements the `Game` trait in `src/game.rs` with ordinary Rust types, and
  `export_game!(fifteen, Fifteen)` publishes the `struct game` table the mid-end looks up. The
  adapters in `game.rs` own the conversion between C pointers and Rust values, so a puzzle contains
  no `unsafe` code of its own beyond calls into C helpers that have not been ported yet.

The mid-end, the drawing layer and the Android front end stay in C until the puzzles above them
have moved.

## The rule: the C is the specification

A port must behave exactly like the C it replaces. The same random seed must give the same puzzle,
the same input must give the same moves, saved games must load in both directions, and every
drawing call must be the same. That is what keeps game ids, saved games and muscle memory valid.

The original C file is not deleted when a module is ported. It stays in `app/src/main/cpp/puzzles/`
and the Rust tests compile it (with its symbols renamed to `cref_*`) to compare against:

```sh
cd app/src/main/rust
cargo test --features c-reference
```

For a puzzle, `cref/harness.c` plays a script of pseudo-random input through the real mid-end:
clicks, drags, keys, undo and redo, solve, restart, new games, resizes, and saving and reloading.
After every step it writes down everything observable: the game id, the saved game, the text
format, status bar, cursor position, key labels and every drawing call. `harness::compare` runs the
same script on the C puzzle and the Rust puzzle and requires identical transcripts, and half way
through it swaps their saved games so that each has to load the other's.

Each puzzle is compared this way across its presets, awkward small sizes and large custom sizes,
with many seeds each. On top of that each port has ordinary unit tests for its own logic (that
generated puzzles are valid and solvable, that bad input is rejected, and so on).

Drawing that goes through floating point (rotation animations, for example) is identical on the
platform the tests run on. On other processors the C compiler was free to fuse a multiply and an
add into one instruction, which Rust never does, so a frame of an animation may round a coordinate
a pixel differently there. Game logic uses integers and is not affected.

A deliberate improvement over the C, such as a faster algorithm, is allowed only where the results
stay identical, and it needs a test that shows they do.

### The one exception: generators that cannot do large boards

Some of the C's generators work by trying again from the start until something comes out right,
and the number of tries grows so fast with the size of the board that large boards take minutes or
are never made (Filling above 20x20, Signpost above about 25x25, Pattern above about 40x40). No port that makes the same boards
can be quicker than the tries it has to make. For those sizes only, a port may make its boards
another way, on these terms:

- Wherever the C's way is practical, it is used, and the board is the C's.
- The C's way stays in the port at every size, and is what the tests compare with the C.
- "Original generators" in the app's settings (Settings, New games) switches every such puzzle back
  to it. The app passes the setting to the engine as the environment variable
  `PUZZLES_ORIGINAL_GENERATORS` (`y` or `n`), which `util::original_generators` reads when a board
  is made; the helper process that makes boards inherits it.
- The setting is not part of a game's parameters, so a game ID with a random seed (`50x50#12345`)
  for one of those sizes gives the same board only in this app with the setting as it was. A game ID
  with a description (`50x50:...`) is good anywhere, as always.

The setting began as a switch on Filling's own custom size screen and moved to the app's settings
when Pattern needed it too: one switch for all, rather than one in each puzzle.

## Porting a module

1. Write `src/<module>.rs` or `src/puzzles/<name>.rs`, following the C closely enough that the two
   can be read side by side. Keep the C's comments where they explain the logic.
2. Add the file and its public symbols to `PORTED` in `build.rs`, so that the tests build the
   original under `cref_*` names.
3. Add comparison tests and unit tests.
4. Add the puzzle to `RUST_PUZZLES` in `app/src/main/cpp/CMakeLists.txt` (or remove a helper's C
   file from `CORE_SOURCES`) so the app uses the Rust version.
5. Run `cargo test --features c-reference`, `cargo clippy` and the host tests
   (`puzzles-hosttest`), which exercise the Rust code through the app's own front end under
   AddressSanitizer.
6. Update the table above.

## Toolchain

`rust-toolchain.toml` at the top of the repository pins the Rust version and lists the four Android
targets; [rustup](https://rustup.rs) installs them the first time Cargo runs. Only a static library
is built for Android, so Rust needs no NDK linker configuration.
