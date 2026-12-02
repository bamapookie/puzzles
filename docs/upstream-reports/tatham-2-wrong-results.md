# Draft report to Simon Tatham, part 2: wrong results: solvers, descriptions and small leaks

**Draft for review. Not sent.**

Checked against `8291b01` (2026-11-28) of https://git.tartarus.org/simon/puzzles.git; line numbers
are at that commit. Found while porting the collection to Rust and playing the port and the C side
by side on the same input, mostly under AddressSanitizer. Each item was confirmed present by reading
the code at that commit; the ways to reproduce were run against the copy this project started from
(Chris Boyle's Android port at `6b32b3fa`, which merged `790f585`), not against `8291b01` itself.

38 items.

### 10. `mosaic.c`: A generated game with more than 26 hidden squares in a row gets a description the game then refuses

- **Where:** (a) fixed ecb576f (2025-12-19, "Mosaic: don't emit invalid '}' in game descriptions."); (b) present mosaic.c:1311-1335
- **What happens:** A generated game with more than 26 hidden squares in a row gets a description the game then refuses. Separately, a Solve move longer than the board (from an edited save file) loops for ever.
- **To reproduce:** Generate large boards until one has a run of 27 or more blank squares (wide boards at low clue density do it quickly).
- **Proposed fix:** in [patches/mosaic.c.patch](patches/mosaic.c.patch) (the file's whole diff; pick out the hunk).
- **Note:** Only (b) still needs reporting to Tatham; his fix for (a) writes runs differently from ours.

### 11. `singles.c`: A grid 62 squares wide or tall is accepted, but there is no character for the number 62, so the description generated is one `validate_desc` refuses

- **Where:** singles.c:267 (10+26+26 characters)
- **What happens:** A grid 62 squares wide or tall is accepted, but there is no character for the number 62, so the description generated is one `validate_desc` refuses.
- **To reproduce:** Ask for a `62x62` game.
- **Proposed fix:** in [patches/singles.c.patch](patches/singles.c.patch) (the file's whole diff; pick out the hunk).

### 12. `keen.c`: In the block structure of a description, `z` is *written* for "25 joined squares in a row, more to follow" but *read* as "26 and then a boundary"

- **Where:** keen.c:845-856 (`adv = (c != 25)`), encoder :797-798
- **What happens:** In the block structure of a description, `z` is *written* for "25 joined squares in a row, more to follow" but *read* as "26 and then a boundary". A description with so long a run cannot be read back. The generator never makes one (blocks have at most six squares), so it takes a hand-made grid.
- **To reproduce:** Encode a 6x6 grid that is all one block: the encoder gives `zzj`, and `6:zzj,a126` is refused with "Too much data in block structure specification".
- **Proposed fix:** in [patches/keen.c.patch](patches/keen.c.patch) (the file's whole diff; pick out the hunk).
- **Note:** Keen and solo readers disagree (see 85).

### 13. `filling.c`: `validate_desc` takes the greatest digit allowed as `'0' + max(w, h, 3)` in a `char`

- **Where:** filling.c:1284
- **What happens:** `validate_desc` takes the greatest digit allowed as `'0' + max(w, h, 3)` in a `char`. Above 9 that admits `:`, `;`, `<` and so on as numbers 10 and up, which nothing else in the game can enter or draw sensibly, and whose bit in the solver's masks is out of range from 32. From 80 it overflows a signed `char`, so that on such platforms every digit is refused, including those in descriptions the game has just generated.
- **To reproduce:** `13x9` with a description containing `:` is accepted. On x86, ask for `80x2` and paste the generated game ID back in.
- **Proposed fix:** in [patches/filling.c.patch](patches/filling.c.patch) (the file's whole diff; pick out the hunk).

### 14. `filling.c`: In `learn_critical_square` the search for a square of the group within reach of the empty square starts at square `i` and treats arriving back at `i` as "none found"

- **Where:** filling.c:801-807
- **What happens:** In `learn_critical_square` the search for a square of the group within reach of the empty square starts at square `i` and treats arriving back at `i` as "none found". If `i` itself is the one within reach, the loop stops there at once and the empty square is passed over as out of range, so the deduction is only ever tried for squares that are out of reach of the group's first square but in reach of another.
- **To reproduce:** Read the loop `do { ... if (...) break; k = s->connected[k]; } while (i != k); if (i == k) continue;`. A fix would make the solver stronger and so change the puzzles made from a given seed.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).

### 14a. `filling.c`: `solve_game` sets the error "Sorry, I couldn't find a solution" when the solver cannot finish, but returns the move as well; the midend looks at the error only when no move comes back

- **Where:** filling.c:1378-1380
- **What happens:** `solve_game` sets the error "Sorry, I couldn't find a solution" when the solver cannot finish, but returns the move as well; the midend looks at the error only when no move comes back. So the message is never shown: Solve fills in whatever could be worked out and marks the game as solved by the computer.
- **To reproduce:** Load `3x3:i` (an empty grid) and press Solve: no message, and the undo chain gains a move.
- **Fix:** none offered. In this repository: kept.

### 14b. `filling.c`: `make_board` starts the whole board again whenever one square in conflict has no region it may join, and a tenth of the candidate regions are passed over at random, so that happens often

- **Where:** filling.c:385 (make_board; no size limit)
- **What happens:** `make_board` starts the whole board again whenever one square in conflict has no region it may join, and a tenth of the candidate regions are passed over at random, so that happens often. The number of tries grows very fast with the size of the grid: generation takes a fraction of a second at 20x20, several seconds at 25x25 and minutes at 30x30. More a limitation than a bug, but the game accepts any size. The Rust port keeps this method up to 400 squares and, above that, only when "Original generators" is switched on in the app's settings.
- **To reproduce:** Ask for `30x30`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).

### 15. `untangle.c`: Without `HAVE_STDINT_H` the crossing test uses fallback 64-bit arithmetic that assumes a 32-bit `long`, and gives wrong answers on graphs of about a hundred points and more where `long` is 64 bits

- **Where:** (a) untangle.c:241-321 (fallback arithmetic), (b) :398
- **What happens:** Without `HAVE_STDINT_H` the crossing test uses fallback 64-bit arithmetic that assumes a 32-bit `long`, and gives wrong answers on graphs of about a hundred points and more where `long` is 64 bits. Separately, two edges lying along the same line but apart could be judged as crossing when their points have different denominators (a snapped point and one placed by Solve, say).
- **To reproduce:** Build without `HAVE_STDINT_H` on a 64-bit platform and generate a 100-point game: edges are marked as crossing that are not.
- **Proposed fix:** partial. [patches/untangle.c.patch](patches/untangle.c.patch) corrects only the second fault (b), and only in the `HAVE_STDINT_H` branch; it leaves the fallback arithmetic (a) as it is, so applied to a CMake build as it stands it changes nothing. No patch is offered for (a). The simplest cure is for the build to define `HAVE_STDINT_H` where `<stdint.h>` exists (cmake/setup.cmake already tests for the header to set `NO_STDINT_H`), which is how this project builds the file; the fallback would then want the same common-denominator comparison, or removing.
- **Note:** Not a matter of this project's build: cmake/setup.cmake:52-54 only ever defines NO_STDINT_H; nothing defines HAVE_STDINT_H, so every CMake build, Tatham's included, uses the faulty fallback.

### 24. `pattern.c`: Solve takes no notice of white squares given in a description

- **Where:** pattern.c:534 (`matrix[i] = state->grid[i]`; GRID_EMPTY=0 vs UNKNOWN=0/DOT=2 at :367-369)
- **What happens:** Solve takes no notice of white squares given in a description. `solve_puzzle` copies each given square from the grid into the solver's matrix as it is, but the two are numbered differently: an empty square is `GRID_EMPTY` (0) in the grid, and 0 in the matrix is `UNKNOWN` (`DOT` is 2). Black ones happen to agree (`GRID_FULL` and `BLOCK` are both 1). So a puzzle that needs a white square it was given is reported as one the solver cannot complete. Descriptions with squares given come from the standalone picture generator in the same file, where the same call decides which squares to keep, so that tool can never choose to give a white one.
- **To reproduce:** Load `2x2:1/1/1/1,ad` (the top left square given as white) and press Solve: "Solving algorithm cannot complete this puzzle". With `2x2:1/1/1/1,Ad` it solves.
- **Proposed fix:** in [patches/pattern.c.patch](patches/pattern.c.patch) (the file's whole diff; pick out the hunk).

### 25. `pattern.c`: The line solver keeps the positions it has tried for each run (`minpos_done`, `maxpos_done`, `minpos_ok`, `maxpos_ok`) in `unsigned char`, so on a line of more than 256 squares they wrap round and its shortcut answers for the wrong positions

- **Where:** pattern.c:378-379 (minpos_done/maxpos_done/minpos_ok/maxpos_ok are unsigned char)
- **What happens:** The line solver keeps the positions it has tried for each run (`minpos_done`, `maxpos_done`, `minpos_ok`, `maxpos_ok`) in `unsigned char`, so on a line of more than 256 squares they wrap round and its shortcut answers for the wrong positions. Read from the code, not seen to fail: no grid that size can be generated (see 26), so it needs a description from elsewhere.
- **To reproduce:** Load a description for a grid more than 256 squares wide and press Solve.
- **Fix:** none offered. In this repository: kept in C, right in Rust.

### 27. `slant.c`: In `fill_square` the two tests for a line that cannot go in (the square already holds the other line; the line would close a loop) have their `return false` inside `#ifdef SOLVER_DIAGNOSTICS`, next to the message, so in an ordinary build the function carries on and always returns true

- **Where:** slant.c:415, :435 (`return false` inside #ifdef SOLVER_DIAGNOSTICS)
- **What happens:** In `fill_square` the two tests for a line that cannot go in (the square already holds the other line; the line would close a loop) have their `return false` inside `#ifdef SOLVER_DIAGNOSTICS`, next to the message, so in an ordinary build the function carries on and always returns true. The callers that check its result (`return 0; /* impossible */`) therefore never see a failure, and clues that force a loop are "solved" with the loop in place. The generator is not affected: it only ever solves subsets of the clues of a real grid, where neither case arises.
- **To reproduce:** Load `2x2:d0d` (a 0 in the middle, which makes all four lines avoid it and so form a diamond) and press Solve: the loop is filled in and marked as an error. With the fix: "This puzzle is not self-consistent".
- **Proposed fix:** in [patches/slant.c.patch](patches/slant.c.patch) (the file's whole diff; pick out the hunk).

### 32. `magnets.c`: Any size is accepted, but a description has one character for each number round the edge and there are characters only up to 61 (`n2c`

- **Where:** magnets.c:236-252 (no upper limit), n2c/c2n :396-415
- **What happens:** Any size is accepted, but a description has one character for each number round the edge and there are characters only up to 61 (`n2c`: digits, `a` to `z`, `A` to `Z`). A row or column over 122 squares can hold 62 ends of one sign, the generator then writes a character `c2n` does not read, and the description it has just made is refused.
- **To reproduce:** Ask for `130x130`.
- **Proposed fix:** in [patches/magnets.c.patch](patches/magnets.c.patch) (the file's whole diff; pick out the hunk).

### 33. `magnets.c`: `solve_countdominoes_nonneutral` counts the dominoes in a row or column that could hold a positive end, then those that could hold a negative one, without setting `ndom` back to 0 in between

- **Where:** magnets.c:1350 (ndom=0 set once), count loop :1355-1358
- **What happens:** `solve_countdominoes_nonneutral` counts the dominoes in a row or column that could hold a positive end, then those that could hold a negative one, without setting `ndom` back to 0 in between. For the negative sign the count is too high whenever a positive number is given, so the rule (if as many are wanted as there are dominoes that could hold one, each holds one) hardly ever fires for negatives. Nothing wrong is deduced; the Tricky solver is only weaker for one sign than for the other.
- **To reproduce:** Read the function; or give it a row where the rule applies for negative ends only and see that nothing is set.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).

### 41. `undead.c`: The lines of sight are sorted by how many monsters they hold with the C library's `qsort` and a comparison that calls many of them equal

- **Where:** undead.c:1109-1110 (qsort with path_cmp :987-991; also :1471)
- **What happens:** The lines of sight are sorted by how many monsters they hold with the C library's `qsort` and a comparison that calls many of them equal. `qsort` may leave equal elements in any order, and libraries differ (the GNU one keeps them as they were, the BSD-derived one on Android need not). The generator takes the lines in that order and draws random numbers for each, so the same random seed can give different puzzles on different systems; the order also decides which line the solver narrows first. The rest of the collection uses its own `arraysort` for this reason. Read from the code; only the GNU library was run.
- **To reproduce:** Generate `7x7dn#1` in builds for two C libraries and compare the descriptions.
- **Fix:** none offered. In this repository: kept (the port keeps the order of the GNU C library).

### 42. `undead.c`: A Solve move sets `cheated` but not `solved`, so after Solve the game's status is still "in progress"; the next move of any kind, even ticking off a clue, then finds everything right and sets `solved`

- **Where:** undead.c:2294-2295 (`if (solver) cheated`, solved only when !solver)
- **What happens:** A Solve move sets `cheated` but not `solved`, so after Solve the game's status is still "in progress"; the next move of any kind, even ticking off a clue, then finds everything right and sets `solved`.
- **To reproduce:** Press Solve and ask for the status (`game_status`), then click a clue and ask again.
- **Fix:** none offered. In this repository: kept.

### 48. `rect.c`: `coord_round` finds the middle of the square under a click as `floor(x) + 0.5` and then, for a click near enough to it, returns `1 + 2 * (int)xs`

- **Where:** rect.c:2283-2284 (`1 + 2 * (int)xs`)
- **What happens:** `coord_round` finds the middle of the square under a click as `floor(x) + 0.5` and then, for a click near enough to it, returns `1 + 2 * (int)xs`. The cast rounds towards zero, so the middle of where a square would be just left of the grid (-0.5) gives 1, the middle of the first column, and the same above the grid. A press there starts a rectangle at the first square instead of being ignored. (The cases for edges use `floor` and are right.)
- **To reproduce:** With a margin as wide as a square (the desktop builds), press about half a square's width to the left of the grid, level with the middle of a row, and drag: the rectangle starts in the first column.
- **Fix:** none offered. In this repository: kept.

### 49. `rect.c`: Where `rect_solver` finds a contradiction it sets its result to 0 and jumps to `cleanup`, whose first line sets it to 1

- **Where:** rect.c:870-871 (`cleanup: ret = 1;`)
- **What happens:** Where `rect_solver` finds a contradiction it sets its result to 0 and jumps to `cleanup`, whose first line sets it to 1. The loop that follows gives the result by whichever rectangle it looks at last that is not placed, so an impossible puzzle may come back as 2 (unsure). Nothing uses the difference: the generator only asks whether it is 1, and `solve_game` ignores it, so Solve on a puzzle with no solution draws the rectangles it did place and reports no error.
- **To reproduce:** Read the end of `rect_solver`. Game ID `2x2:3c`, Solve: no error, no rectangles.
- **Fix:** none offered. In this repository: kept (harmless).

### 50. `rect.c`: A Solve move returns from `execute_move` before the test for completion, so after Solve the game's status is still "in progress" although every square is shaded as correct; the next move of any kind sets `completed`

- **Where:** rect.c:2550-2571 (Solve returns before the completion check at :2606)
- **What happens:** A Solve move returns from `execute_move` before the test for completion, so after Solve the game's status is still "in progress" although every square is shaded as correct; the next move of any kind sets `completed`.
- **To reproduce:** Press Solve and ask for the status (`game_status`), then click an edge twice and ask again.
- **Fix:** none offered. In this repository: kept.

### 54. `tracks.c`: `solve_check_single_sub`, one of the Tricky rules, looks for a row or column with one track square still to find and exactly one loose end to put it by, and counts the loose ends as the squares with at most one track edge (`<= 1`), which takes in every empty square

- **Where:** tracks.c:1093 (`<= 1` in solve_check_single_sub)
- **What happens:** `solve_check_single_sub`, one of the Tricky rules, looks for a row or column with one track square still to find and exactly one loose end to put it by, and counts the loose ends as the squares with at most one track edge (`<= 1`), which takes in every empty square. The count is 1 only when every other square of the line already has both its edges, and then there is nothing left to rule out, so the rule never does anything. `== 1` seems to be what was meant. Puzzles graded Tricky are therefore never ones that need this rule, and with it corrected the same seeds would give other puzzles.
- **To reproduce:** Read the loop at the top of `solve_check_single_sub`; or count how often it returns a non-zero value over any number of generated puzzles: never.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).

### 55. `tracks.c`: The flash on completion is meant to run along the track from the way in to the way out

- **Where:** tracks.c:1850 (integer 255/(ntrack-1))
- **What happens:** The flash on completion is meant to run along the track from the way in to the way out: each square is given a position `n * (255 / (ntrack - 1))`. The division is of whole numbers, so for a track of more than 128 squares the positions stop short of the end (the flash runs faster and finishes early), and for one of more than 256 the step is zero and the whole track flashes at once.
- **To reproduce:** Complete a 30x30 or larger puzzle and watch the flash.
- **Fix:** none offered. In this repository: kept.

### 56. `tracks.c`: A drag along a row or column that changes nothing (over squares already as the drag would make them, or over clues) returns an empty string as its move rather than no move

- **Where:** tracks.c:2293-2301 (move_string_diff :1616 can return ""; midend.c:1056-1076 pushes it)
- **What happens:** A drag along a row or column that changes nothing (over squares already as the drag would make them, or over clues) returns an empty string as its move rather than no move. The midend plays it, so it goes on the undo chain: the next Undo appears to do nothing.
- **To reproduce:** Drag from the clue at the way in to the square next to it, then press Undo: nothing changes, and a second Undo is needed to take back the move before.
- **Fix:** none offered. In this repository: kept.

### 57. `tracks.c`: The text format writes each clue as one character, a digit or `'A' + n - 10`

- **Where:** tracks.c:1708-1710, :1744-1746
- **What happens:** The text format writes each clue as one character, a digit or `'A' + n - 10`. Past 35 that runs out of letters, and from 72 it is DEL and then bytes that are not characters at all, which a board with a side of 72 or more can have. Clues of 72 and over are written as `?` now.
- **To reproduce:** Game ID `4x4:5nA,72,36,200,S4,S4,71,999,1`, then copy the board as text.
- **Proposed fix:** in [patches/tracks.c.patch](patches/tracks.c.patch) (the file's whole diff; pick out the hunk).

### 58. `tracks.c`: `set_flash_data` follows the finished track from the way in by taking, at each square, the direction it did not come from

- **Where:** tracks.c:1839-1855 (d = dirs & ~F(d) can keep two bits)
- **What happens:** `set_flash_data` follows the finished track from the way in by taking, at each square, the direction it did not come from. If the way in is in the middle of a straight piece of track (which the completion check allows: it only asks that the way in and the way out are joined and the counts are right) there are two such directions, the step worked out from them is no step at all, and the loop stays on that square with its counter rising. The position it writes then no longer fits its eight bits and runs into the bits above, which are the square's track and no-track edges, until the square has gained an edge that leads the loop away and off the grid. The finished board is left with tracks nobody laid. The generator makes no such puzzle, but `validate_desc` accepts one. The port stops numbering at that square.
- **To reproduce:** Game ID `4x4:AkAc,S4,0,0,0,1,S1,1,1` (a track straight down the first column, with the way in at its second square), then click the edge between the second and third squares of that column: the game is complete, and a track appears along the second row.
- **Fix:** none offered. In this repository: kept in C, harmless in Rust.

### 61. `pearl.c`: Once it has a loop that can be solved, `new_clues` takes clues away one at a time for as long as the puzzle can still be solved, and means to take the more numerous kind first, since white clues outnumber black

- **Where:** pearl.c:1352-1386 (both fill loops test STRAIGHT, :1355 and :1360; every read is from straights[])
- **What happens:** Once it has a loop that can be solved, `new_clues` takes clues away one at a time for as long as the puzzle can still be solved, and means to take the more numerous kind first, since white clues outnumber black. But the list of black clues is filled by a second copy of the loop that fills the list of white ones (`if (clues[i] == STRAIGHT)` both times), and all four reads take from `straights[]`, two of them with the black clues' counter. So the white clues are tried, then the same white clues are tried again, and no black clue is ever taken away: every puzzle has every black clue its loop allows. (The two lists share an array of one entry for each square, so a loop with white clues on more than half the squares would also run off its end; no loop the generator makes comes near.) The Rust port does the same, large boards included, so that puzzles keep the look they have.
- **To reproduce:** Generate any puzzle and solve it: every corner of the loop with a straight on both sides has a black clue.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).

### 62. `pearl.c`: The solver answers 0 for no solution, 1 for solved and 2 for stuck, and `solve_game` treats only 0 as failure

- **Where:** pearl.c:1827-1844 (only ret<1 is failure; result written only for ret==1 :884)
- **What happens:** The solver answers 0 for no solution, 1 for solved and 2 for stuck, and `solve_game` treats only 0 as failure. For a puzzle it cannot finish (one typed in with too few clues) it then builds the Solve move from a grid it never wrote to, which is a copy of the board as it was at the start: so Solve rubs out everything the player has drawn, marks the game as solved by the computer, and reports no error.
- **To reproduce:** Enter the game ID `5x5:y` (no clues), draw a line or two, and choose Solve.
- **Fix:** none offered. In this repository: kept.

### 63. `pearl.c`: Two things that do nothing

- **Where:** (a) pearl.c:1831-1838 repeated solve; (b) :1232-1233, dead because of validate_params :294
- **What happens:** Two things that do nothing. `solve_game` runs the solver, and if that fails runs it again "from the original state"; but the solver is given only the clues, which are the same both times, so the second run always gives what the first did. And `new_clues` makes 5x5 Tricky as Easy because it cannot be generated, but `validate_params` refuses 5x5 Tricky before that can be reached.
- **To reproduce:** Read `solve_game` and `new_clues`.
- **Fix:** none offered. In this repository: kept (harmless).

### 65. `bridges.c`: `execute_move` takes a bridge (`L`) or a mark for none (`N`) between any two islands in the same row or column

- **Where:** bridges.c:2612-2639 (execute_move L/N)
- **What happens:** `execute_move` takes a bridge (`L`) or a mark for none (`N`) between any two islands in the same row or column. It does not ask that they be neighbours with nothing between, so a move from a save file can run a bridge over other islands and across other bridges; the squares of the islands in the way are given the bridge's flags. The game's own interface never makes such a move.
- **To reproduce:** On a board with islands at 0,0, 2,0 and 4,0 load a save file containing the move `L0,0,4,0,1`.
- **Fix:** none offered. In this repository: kept.
- **Note:** Bf9abb2 (2023-02-10, "Forbid impossible moves in Bridges") added only a same-row/column check at :2618/:2631, not adjacency or crossing.

### 66. `bridges.c`: The text format writes an island's number as `'0' + count`

- **Where:** bridges.c:241 (`'0' + is->count`)
- **What happens:** The text format writes an island's number as `'0' + count`. A description may give numbers up to 16 (as `A` to `G`), which come out as the characters after `9` (`:` for 10, `;` for 11, and so on up to `@`).
- **To reproduce:** Enter the game ID `5x5m4:b4g4aAa4g4b` and copy the board as text: the middle island reads `:`.
- **Fix:** none offered. In this repository: kept.

### 71. `galaxies.c`: The generator makes ten layouts and keeps the one with the most inward corners, so that regions are not all rectangles

- **Where:** galaxies.c:1429 (memset sz bytes), :1433 (`y+2 < state->sy`)
- **What happens:** The generator makes ten layouts and keeps the one with the most inward corners, so that regions are not all rectangles. `measure_wiggliness` counts them from every square except those of the bottom row: its test `y+2 < state->sy` reads like a bounds check, but `is_wiggle` already checks its own bounds, so the corners seen from the bottom row are simply left out and layouts are ranked a little wrongly. The same function clears `sz` bytes of an array of `sz` ints that it then never uses.
- **To reproduce:** Read `measure_wiggliness`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).

### 78. `loopy.c`: `face_setall_identical`, one of the Hard deductions (two unknown edges of a face known to be the same, when only one more line or one more blank is wanted there), sets the edges but returns its `retval`, which is never set to true

- **Where:** loopy.c:2029, :2056 (retval never set in face_setall_identical)
- **What happens:** `face_setall_identical`, one of the Hard deductions (two unknown edges of a face known to be the same, when only one more line or one more blank is wanted there), sets the edges but returns its `retval`, which is never set to true. The caller therefore does not count it as progress. If nothing else in that pass made progress the solver goes on to its last resort or stops, although lines were just filled in that the cheaper deductions could have used, so now and then a puzzle is judged harder than Hard can do, or not soluble, that is.
- **To reproduce:** Read from the code; the port copies it, and its descriptions match the C's only with it.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).

### 79. `loopy.c`: `validate_desc` and `new_game` take any character `>= 'a'` as a run of faces without numbers, so the four characters after `z` (`{`, `\|`, `}`, `~`) and DEL stand for runs of 27 to 31, which the game never writes

- **Where:** loopy.c:807-808 (validate_desc), :1623 (new_game)
- **What happens:** `validate_desc` and `new_game` take any character `>= 'a'` as a run of faces without numbers, so the four characters after `z` (`{`, `\|`, `}`, `~`) and DEL stand for runs of 27 to 31, which the game never writes. And `*desc` is a plain `char`: where that is signed (x86) bytes of 128 and over are refused as unknown characters, and where it is unsigned (ARM, so Android) they are runs of 32 to 159 faces.
- **To reproduce:** The game ID `5x5t0de:{` is accepted (27 is two more faces than a 5x5 grid has, so it reports the description as too long rather than the character as unknown); `6x5t0de:{c` starts a game.
- **Fix:** none offered. In this repository: kept, except bytes of 128 and over, which the port always refuses.

### 85. `solo.c`: A jigsaw's blocks (and a Killer's cages) are written as runs of places with no line between two squares, and `z` is written for 25 such places with more to follow; `spec_to_dsf` reads `z` as 26 of them

- **Where:** solo.c:3941 (reads 'z' as 26) vs writer :3312-3313 (writes 'z' for 25)
- **What happens:** A jigsaw's blocks (and a Killer's cages) are written as runs of places with no line between two squares, and `z` is written for 25 such places with more to follow; `spec_to_dsf` reads `z` as 26 of them. A description the game wrote itself for blocks with a run of 26 or more is then refused when it is read back ("Too much data" or "Not enough data in block structure specification"), or read as other blocks. Runs that long need blocks that keep to a row for a long way, which the generator seldom draws below about 14 squares a side. It is now read as it is written. (The same mistake as number 12, in `keen.c`.)
- **To reproduce:** Game ID `9j:zzzc,zzv________________________________________________________________________` (nine blocks, the rows, as the game would write them: 72 underscores) is refused.
- **Proposed fix:** in [patches/solo.c.patch](patches/solo.c.patch) (the file's whole diff; pick out the hunk).

### 86. `solo.c`: `merge_some_cages` is meant to join two Killer cages that touch and share no digit, so that the generator can go on joining cages for as long as the puzzle stays at the level asked for

- **Where:** solo.c:3488-3490 (pairs filled, npairs never incremented; loop at :3500 never entered)
- **What happens:** `merge_some_cages` is meant to join two Killer cages that touch and share no digit, so that the generator can go on joining cages for as long as the puzzle stays at the level asked for. It lists the pairs of cages that could be joined but never adds one to the count of pairs (`npairs` stays 0), so it always reports that nothing can be joined, draws no random number, and the loop in `new_game_desc` that calls it ends the first time round. A Killer puzzle's cages are exactly the ones `gen_killer_cages` first drew, and the puzzle is kept only if those happen to be at the level asked for.
- **To reproduce:** Read `merge_some_cages`: nothing increments `npairs`.
- **Fix:** none offered. In this repository: kept (it decides which puzzles are generated).

### 87. `solo.c`: When the solver works out the cage left over in a row, column or block and finds its sum is zero or less (the given sums cannot all be right), it sets `dlev->diff = DIFF_IMPOSSIBLE` and jumps to `got_result`, which then overwrites `dlev->diff` with the local `diff` it had not changed

- **Where:** solo.c:1948-1949, overwritten at :2632 (`dlev->diff = diff`); midend.c:2086 `assert(s)`
- **What happens:** When the solver works out the cage left over in a row, column or block and finds its sum is zero or less (the given sums cannot all be right), it sets `dlev->diff = DIFF_IMPOSSIBLE` and jumps to `got_result`, which then overwrites `dlev->diff` with the local `diff` it had not changed. The caller is told the puzzle was solved at whatever level had been reached, with a grid that is not finished. Solve then hands back a move with empty squares in it, which `execute_move` refuses: upstream `midend_solve` asserts that it is not refused and the program stops, and in Boyle's the message is "Solve unavailable (already solved?)". (Two assertions further on, that a leftover cage's sum is positive and that a cage whose sum has come down to nothing has no squares left, guard the same ground.)
- **To reproduce:** Game ID `2x2k:p,a_____aaaa_aa_aa,10a3_7_6_9e6_5c` (a generated puzzle with its first sum raised from 4 to 10), then Solve.
- **Fix:** none offered. In this repository: kept in generation (it decides which puzzles are generated); Solve in the port says there is no solution.

### 88. `solo.c`: `solver_killer_sums` goes through the ways a cage's sum can be made of 2, 3 or 4 digits from a table for the digits 1 to 9, and throws out a way only if it needs a digit, among 1 to `cr`, that no square of the cage can take

- **Where:** solo.c:1567 (`n <= cr`)
- **What happens:** `solver_killer_sums` goes through the ways a cage's sum can be made of 2, 3 or 4 digits from a table for the digits 1 to 9, and throws out a way only if it needs a digit, among 1 to `cr`, that no square of the cage can take. On a grid smaller than 9 the digits above `cr` are never looked at, so a way that needs a 7, 8 or 9 on a 6x6 grid counts as possible.
- **To reproduce:** Read `solver_killer_sums`: the loop over `n` stops at `cr`.
- **Fix:** none offered. In this repository: kept (it only weakens a deduction).

### 89. `solo.c`: A Killer cage's sum may be anything up to `cr` times the number of squares in the grid as far as `validate_desc` is concerned, but it is stored in a byte

- **Where:** solo.c:4129 (range cr*area), :3902 (stored in `digit`, an unsigned char), :4205
- **What happens:** A Killer cage's sum may be anything up to `cr` times the number of squares in the grid as far as `validate_desc` is concerned, but it is stored in a byte: a sum of 256 or more is cut down to its low eight bits. (No cage of distinct digits up to 9 can add up to more than 45, so only a description written by hand has one.)
- **To reproduce:** Read `new_game`: `spec_to_grid` writes the sums into an array of `digit` (a byte), and `validate_desc` allows them up to `cr` times the area (729 at 3x3).
- **Fix:** none offered. In this repository: kept.

### 90. `solo.c`: `execute_move` reads each number of a Solve move with `atoi` straight into a byte and only then checks that it is between 1 and `cr`, so 257 passes as 1

- **Where:** (a) solo.c:4803-4805; (b) :2806-2809 duplicated line; (c) sq2region :1779-1791, only freed at :2644
- **What happens:** `execute_move` reads each number of a Solve move with `atoi` straight into a byte and only then checks that it is between 1 and `cr`, so 257 passes as 1. Such a move is only ever written by hand into a save file. And `gridgen_real` sets one bit of its cage bookkeeping twice on consecutive lines, and `solver` builds a table `sq2region` that nothing reads.
- **To reproduce:** Read the code.
- **Fix:** none offered. In this repository: kept (harmless).

### 96. `grid.c`, `loopy.c`: A patch of a Penrose, hat or spectre tiling is trimmed to the faces round its largest group of dots that have faces on every side (`grid_trim_vigorously`)

- **Where:** grid.c:421 dsf_new(num_dots) (dsf.c:61 asserts size>0); trim called unguarded at :3527/:3721/:3871; Penrose minimum 3 (loopy.c:288-289)
- **What happens:** A patch of a Penrose, hat or spectre tiling is trimmed to the faces round its largest group of dots that have faces on every side (`grid_trim_vigorously`). A small patch has no such dot, and nothing is kept; or the tiling hands over no tile at all, and then `dsf_new(0)` fails its assertion. Only the old `G` Penrose descriptions are checked for this. Loopy allows Penrose grids down to 3x3: with kites and darts a grid three wide never has anything in it, whatever its height (200 of 200 tried at each of 3x3, 3x4, 3x6 and 3x12), and three in five at 4x3 have nothing; with rhombs three quarters of 3x3 grids and two fifths of 4x4 are empty.
- **To reproduce:** Loopy, Penrose (kite/dart), 3x3, new game; or enter the game ID `3x3t11:21U_0` for the assertion.
- **Fix:** none offered. In this repository: kept in the C; avoided in the port (see `docs/RUST_PORT.md`).
