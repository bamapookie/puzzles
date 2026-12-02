# Draft report to Simon Tatham, part 1: memory safety: out-of-bounds reads and writes, failed assertions, uninitialised memory

**Draft for review. Not sent.**

Checked against `8291b01` (2026-11-28) of https://git.tartarus.org/simon/puzzles.git; line numbers
are at that commit. Found while porting the collection to Rust and playing the port and the C side
by side on the same input, mostly under AddressSanitizer. Each item was confirmed present by reading
the code at that commit; the ways to reproduce were run against the copy this project started from
(Chris Boyle's Android port at `6b32b3fa`, which merged `790f585`), not against `8291b01` itself.

27 items.

### 1. `midend.c`: `midend_restart_game` builds the restarted state from the current description but with the parameters set for the *next* new game

- **Where:** midend.c:961 (`new_game(me, me->params, me->desc)` in midend_restart_game)
- **What happens:** `midend_restart_game` builds the restarted state from the current description but with the parameters set for the *next* new game. If those are for another size of grid, the board is built wrongly and drawing it writes past the end of memory sized for the game in play.
- **To reproduce:** In any puzzle whose description depends on size: start a game, choose a different size from the Type menu without starting a new game (or load a save file whose `PARAMS` and `CPARAMS` differ), then choose Restart. Run under AddressSanitizer to see the write.
- **Proposed fix:** in [patches/midend.c.patch](patches/midend.c.patch) (the file's whole diff; pick out the hunk).

### 2. `guess.c`: Deleting a peg with the cursor on the submit position reads and writes one past the end of the row

- **Where:** (a) guess.c:951 (Backspace indexes pegs[peg_cur] with peg_cur==npegs); (b) guess.c:932-935 (select submits without checking the row is markable; midend.c:1058 assert fires)
- **What happens:** Deleting a peg with the cursor on the submit position reads and writes one past the end of the row. Separately, dragging a peg out of a complete row while the cursor is on the submit position and then pressing select fails an assertion.
- **To reproduce:** Fill a row so the submit marker shows, move the keyboard cursor onto the marker, press Backspace. For the second: with the cursor on the marker, drag one peg off the row with the mouse, then press Enter.
- **Proposed fix:** in [patches/guess.c.patch](patches/guess.c.patch) (the file's whole diff; pick out the hunk).

### 3. `range.c`: Asking for a hint when every square is black reads and writes one element past the end of two arrays

- **Where:** range.c:465-471
- **What happens:** Asking for a hint when every square is black reads and writes one element past the end of two arrays.
- **To reproduce:** Blacken every square of a small grid, then press `h`. Run under AddressSanitizer.
- **Proposed fix:** in [patches/range.c.patch](patches/range.c.patch) (the file's whole diff; pick out the hunk).

### 4. `dominosa.c`: (a) A description in which the highest-numbered dominoes cannot be placed anywhere fails an assertion once the solver reaches its forcing-chain step

- **Where:** (a) dominosa.c:1545, (b) :2868, (c) :2738 reads oldstate before checking it
- **What happens:** (a) A description in which the highest-numbered dominoes cannot be placed anywhere fails an assertion once the solver reaches its forcing-chain step. (b) The check for unknown key codes calls `isdigit` on values outside `unsigned char` range. (c) The cursor-hiding code reads the previous state before checking that there is one.
- **To reproduce:** (a) Load a hand-written description where no two adjacent squares hold the highest pair, and press Solve. (b) Send a key code above 255 that is not otherwise handled. (c) Seen under AddressSanitizer on the first redraw.
- **Proposed fix:** in [patches/dominosa.c.patch](patches/dominosa.c.patch) (the file's whole diff; pick out the hunk).
- **Note:** (c) unsure: neither midend ever passes a NULL oldstate, so probably reachable only from the port's own test harness.

### 5. `keen.c`: A division clue of 0 makes the solver index its candidate table at `-1`

- **Where:** keen.c:383 (j = 0, then indexes cube[..+j-1])
- **What happens:** A division clue of 0 makes the solver index its candidate table at `-1`. Only a hand-written description can contain one.
- **To reproduce:** Load `3:a_5ab_,a3s2m6d0a2` and press Solve under AddressSanitizer.
- **Fix:** none offered. In this repository: kept in C, harmless in Rust.
- **Note:** Clue constants reworked (06e37f1), but d0 still parses and gets here.

### 6. `filling.c`: `current_key_label` reads `ui->sel[...]` when there is no selection (`ui->sel` is `NULL`)

- **Where:** filling.c:1437
- **What happens:** `current_key_label` reads `ui->sel[...]` when there is no selection (`ui->sel` is `NULL`).
- **To reproduce:** Show the keyboard cursor on an empty square with nothing selected and ask for the label of the secondary select key (the midend does this whenever it refreshes key labels).
- **Proposed fix:** in [patches/filling.c.patch](patches/filling.c.patch) (the file's whole diff; pick out the hunk).

### 6a. `filling.c`: Solve on a description with two 1s given side by side fails `assert(s->board[i] != 1)` in `learn_critical_square`

- **Where:** filling.c:796 (validate_desc :1281-1300 accepts it)
- **What happens:** Solve on a description with two 1s given side by side fails `assert(s->board[i] != 1)` in `learn_critical_square`: the two make one group of size 2 holding the number 1. `validate_desc` accepts such a description.
- **To reproduce:** Load `3x3:11g` and press Solve.
- **Proposed fix:** in [patches/filling.c.patch](patches/filling.c.patch) (the file's whole diff; pick out the hunk).

### 8. `tracks.c`: A drag that begins outside the grid reads out of bounds

- **Where:** tracks.c:2079-2096 (update_ui_drag), with drag_sx/sy = -1 set at :2264-2265
- **What happens:** A drag that begins outside the grid reads out of bounds.
- **To reproduce:** Press in the border outside the grid and drag onto it.
- **Proposed fix:** not in any file under patches/ (the copy this project started from already had it), so here it is. At the top of `update_ui_drag`, after the declarations:

  ```c
      if (ui->drag_sx < 0 || ui->drag_sy < 0) {
          /* The drag started off the grid, so there is nothing to drag. */
          ui->dragging = false;
          return;
      }
  ```
- **Note:** The code is identical in both trees.

### 9. `unequal.c`: `encode_params` indexes its table of difficulty letters with a difficulty that `decode_params` has set out of range (`DIFFCOUNT + 1`, for an unknown letter)

- **Where:** unequal.c:223 (decode_params :204)
- **What happens:** `encode_params` indexes its table of difficulty letters with a difficulty that `decode_params` has set out of range (`DIFFCOUNT + 1`, for an unknown letter).
- **To reproduce:** Decode the parameter string `4dz` and encode it again in full.
- **Fix:** none offered. In this repository: kept in C, harmless in Rust.

### 29. `signpost.c`: `game_text_format` sizes its buffer for `w` columns but loops over `h` of them in each row (`for (x = 0; x < state->h; x++)`, twice)

- **Where:** signpost.c:226, :234 (`for (x = 0; x < state->h; x++)`)
- **What happens:** `game_text_format` sizes its buffer for `w` columns but loops over `h` of them in each row (`for (x = 0; x < state->h; x++)`, twice). On a grid taller than it is wide it writes past the end of the buffer and reads numbers from beyond the row (and, in the last rows, beyond the grid); on a grid wider than tall the text is missing its right-hand columns.
- **To reproduce:** Start a `2x5` game and ask for the text format (copy to clipboard in the desktop versions).
- **Proposed fix:** in [patches/signpost.c.patch](patches/signpost.c.patch) (the file's whole diff; pick out the hunk).

### 38. `undead.c`: `game_text_format` sizes its buffer for two characters a clue (`50 + 6*(w+2) + 6*(h+2) + 3*w*h` in all), but `validate_desc` puts no limit on the clues or on the three numbers of monsters, and each is printed with `%2d` or `%d` at whatever length it has

- **Where:** undead.c:1625-1627 (buffer size), :1637 (`%2d`); validate_desc ~:2190 does not bound the clues
- **What happens:** `game_text_format` sizes its buffer for two characters a clue (`50 + 6*(w+2) + 6*(h+2) + 3*w*h` in all), but `validate_desc` puts no limit on the clues or on the three numbers of monsters, and each is printed with `%2d` or `%d` at whatever length it has. On a 3x3 grid the buffer is 137 bytes and twelve ten-digit clues need 168. Read from the code, not run.
- **To reproduce:** Enter the game ID `3x3:1,1,1,aLLaLLaLL,1000000000,1000000000,1000000000,1000000000,1000000000,1000000000,1000000000,1000000000,1000000000,1000000000,1000000000,1000000000` and copy the game as text, under AddressSanitizer.
- **Fix:** none offered. In this repository: kept in C, harmless in Rust.

### 39. `undead.c`: `solve_iterative` sets up each monster of a line with a `switch` on what the square may still hold, with cases for 1 to 7 only

- **Where:** undead.c:884-892 (switch has cases 1-7 only)
- **What happens:** `solve_iterative` sets up each monster of a line with a `switch` on what the square may still hold, with cases for 1 to 7 only. A square an earlier line has left with nothing possible (0) gets no starting value, and the loop over combinations then reads `loop.guess[i]` as `malloc` left it. Whatever is there, the square stays impossible and Solve reports "Puzzle is inconsistent", so nothing shows.
- **To reproduce:** Press Solve on a description whose clues contradict each other where two lines cross, under MemorySanitizer or Valgrind.
- **Fix:** none offered. In this repository: kept in C, harmless in Rust.

### 45. `rect.c`: A mouse button let go fails `assert(!ui->cur_dragging)` if a rectangle was begun with the keyboard while the button was down

- **Where:** rect.c:2414 (assert on release), select guard :2425
- **What happens:** A mouse button let go fails `assert(!ui->cur_dragging)` if a rectangle was begun with the keyboard while the button was down. A press inside the grid makes the keyboard ignore Enter, but a press outside it starts no drag and so does not. The port gives the rectangle up instead. Read from the code, not run.
- **To reproduce:** Press and hold the mouse button in the margin outside the grid, press Enter twice (once to show the cursor, once to start a rectangle), and let the button go.
- **Fix:** none offered. In this repository: kept in C, harmless in Rust.

### 46. `rect.c`: The generator makes a smaller grid first when an expansion factor is given, and holds each side of it to at least 2 only when the side asked for is at least 2

- **Where:** rect.c:1165-1168 (`if (params2->w < 2 && params->w >= 2)`)
- **What happens:** The generator makes a smaller grid first when an expansion factor is given, and holds each side of it to at least 2 only when the side asked for is at least 2. A side of 1 with any factor above zero comes out as 0, and the expansion then asks for an array of -1 entries: the program stops with "allocation too large". A side of 1 now stays 1.
- **To reproduce:** Ask for a new game with parameters `1x6e0.5` (Custom: width 1, height 6, expansion factor 0.5).
- **Proposed fix:** in [patches/rect.c.patch](patches/rect.c.patch) (the file's whole diff; pick out the hunk).

### 47. `rect.c`: `rect_solver` tells whether a square is settled from the first rectangle's row of its `overlaps` array (`overlaps[y * w + x] < 0`)

- **Where:** rect.c:719 (`overlaps[y * w + x] < 0`; allocated nrects*w*h at :452)
- **What happens:** `rect_solver` tells whether a square is settled from the first rectangle's row of its `overlaps` array (`overlaps[y * w + x] < 0`). `validate_desc` accepts a description with no numbers at all, there are then no rectangles, the array has no entries, and Solve reads `w * h` integers past the end of it. Read from the code, not run.
- **To reproduce:** Game ID `3x2:f`, then Solve.
- **Fix:** none offered. In this repository: kept in C, harmless in Rust.
- **Note:** Traced, not run.

### 51. `tracks.c`: The size of a square is rounded down to a multiple of six pixels, so a square under six pixels has a `TILE_SIZE` of zero, and `FROMCOORD`, which turns the position of a click into a square, divides by it

- **Where:** tracks.c:2044 (TILE_SIZE = sz6*6), division in FROMCOORD :2055
- **What happens:** The size of a square is rounded down to a multiple of six pixels, so a square under six pixels has a `TILE_SIZE` of zero, and `FROMCOORD`, which turns the position of a click into a square, divides by it. A large board in a small window gets there: 100x100 in 500 pixels. Nothing is on the grid now when the squares are that small.
- **To reproduce:** Make the window small enough that the squares are under six pixels (or ask for a board large enough), and click.
- **Proposed fix:** in [patches/tracks.c.patch](patches/tracks.c.patch) (the file's whole diff; pick out the hunk).

### 52. `tracks.c`: `new_ui` does not set `clickx` and `clicky`, which a button press on the grid sets and a release reads

- **Where:** tracks.c:2017-2030 (new_ui never sets clickx/clicky), read :2318-2324
- **What happens:** `new_ui` does not set `clickx` and `clicky`, which a button press on the grid sets and a release reads. A press outside the grid returns before setting them, so a release that follows it over the grid reads them unset. They start off the grid now. Read from the code, not run.
- **To reproduce:** As the first thing in a new game, press the mouse button in the margin, move over the grid and let go, under Valgrind or MemorySanitizer.
- **Proposed fix:** in [patches/tracks.c.patch](patches/tracks.c.patch) (the file's whole diff; pick out the hunk).
- **Note:** 111db07 (2023-02-10) sets drag_sx/sy on an off-grid press but still leaves clickx/clicky unset.

### 53. `tracks.c`: When the puzzle is completed `set_flash_data` spaces the squares of the track out over the flash by `S_FLASH_MASK / (ntrack - 1)`, which divides by zero for a track of one square

- **Where:** tracks.c:1850 (S_FLASH_MASK / (ntrack - 1))
- **What happens:** When the puzzle is completed `set_flash_data` spaces the squares of the track out over the flash by `S_FLASH_MASK / (ntrack - 1)`, which divides by zero for a track of one square. The generator makes no such puzzle, but `validate_desc` accepts one. The port leaves such a track unnumbered.
- **To reproduce:** Game ID `4x4:lCc,S1,0,0,0,0,0,0,S1` (in at the bottom left and straight out again), then any move, for example a right click on a square.
- **Fix:** none offered. In this repository: kept in C, harmless in Rust.

### 60. `pearl.c`: The squares of a drag are kept in `dragcoords`, an array with one entry for each square of the board

- **Where:** pearl.c:1939 (dragcoords sized sz), overruns at :2123, :2162
- **What happens:** The squares of a drag are kept in `dragcoords`, an array with one entry for each square of the board. A drag back to a square it has been through is cut back to there, so the path was presumably thought never to repeat a square; but a move of several squares along a row or column (the pointer moving fast, or a finger) adds every square on the way without that check, so the path can cross itself and grow longer than the board, and `update_ui_drag` writes past the end. A loop through every square and back to its start does the same by one or two entries, since coming back to the start is allowed and is tried out by writing one more. The array is two longer now and a drag stops adding squares when it is full.
- **To reproduce:** On a 6x6 board press on the top left square and drag through the middles of these squares in order (column, row from 0): 5,0 5,2 0,2 0,4 5,4 5,5 4,5 4,3 4,1 3,1 3,3 3,5 2,5 2,3 2,1 1,1 1,3. The last two moves write three entries past the end of an array of 36; AddressSanitizer reports it. The test `a_drag_stops_when_its_list_is_full` plays it.
- **Proposed fix:** in [patches/pearl.c.patch](patches/pearl.c.patch) (the file's whole diff; pick out the hunk).

### 74. `map.c`: The generator and `new_game` both allocate a table of `n*n` ints for the borders between regions, where a map has about six borders a region

- **Where:** map.c:1426, :1867 (snewn(n*n)); recursion :764
- **What happens:** The generator and `new_game` both allocate a table of `n*n` ints for the borders between regions, where a map has about six borders a region. `validate_params` only asks that the regions fit in the grid, so a 200x200 map of 5000 regions asks for 100 MB twice over, and from 46341 regions `n*n` overflows an `int` before it reaches the allocator. `fourcolour_recurse` also calls itself once for every region, so the stack grows with the map. Read from the code; not run.
- **To reproduce:** Read `new_game_desc`, `new_game` and `fourcolour_recurse`; `216x216n46341` is the smallest square map that overflows.
- **Fix:** none offered. In this repository: kept in the C (the port keeps each region's neighbours in a list).
- **Note:** E2d390a (2023-02-26) caps w*h at INT_MAX/2, but n up to w*h still overflows n*n.

### 76. `grid.c`: `grid_desc_to_spectre_params` returns "empty grid description" before it has set `sp->coords`, and its caller `grid_validate_desc_spectres` then frees that uninitialised pointer

- **Where:** grid.c:3783-3786 (returns before coords is set; strlen-2 wraps), free at :3823
- **What happens:** `grid_desc_to_spectre_params` returns "empty grid description" before it has set `sp->coords`, and its caller `grid_validate_desc_spectres` then frees that uninitialised pointer. For a description of one character it takes the number of coordinates as `strlen(desc) - 2`, which wraps to the largest `size_t`, and asks for that much memory. Both are reached from Loopy's `validate_desc`, so by typing a game ID. Now the pointer is set first and one character is refused.
- **To reproduce:** Enter the Loopy game ID `6x6t17de:_a` (crashes in `free`) or `6x6t17de:H_a` (out of memory).
- **Proposed fix:** in [patches/grid.c.patch](patches/grid.c.patch) (the file's whole diff; pick out the hunk).

### 77. `loopy.c`: At Hard the solver records pairs of edges as "the same" or "opposite" in a flip dsf

- **Where:** loopy.c:1318 (merge_lines) reaching the assertion at dsf.c:265
- **What happens:** At Hard the solver records pairs of edges as "the same" or "opposite" in a flip dsf. Numbers that cannot all be right can lead it to record both for one pair, and `dsf_merge_flip` then fails its assertion "Inconsistency in dsf_merge_flip" and stops the program, where the other contradictions the solver meets set `SOLVER_MISTAKE`. `validate_desc` accepts any numbers, so a typed game ID gets there. The port sets the solver's status to a mistake and Solve shows what had been worked out, as it does for the other contradictions.
- **To reproduce:** Enter the game ID `3x3t14dn:2b3a04c20c2b1b2222` (Kagome) and choose Solve.
- **Fix:** none offered. In this repository: kept in the C; a mistake like any other in Rust.
- **Note:** Not checked whether Boyle's release build sets NDEBUG.

### 82. `solo.c`: `validate_params` checks the first dimension and the product of the two but not the second on its own

- **Where:** solo.c:514-527 (only c<2 checked; r=0 or negative passes)
- **What happens:** `validate_params` checks the first dimension and the product of the two but not the second on its own. With a second dimension of 0 the grid has no squares, and `encode_solve_move` and the description writer fail assertions or write outside an empty buffer; with a negative one the sizes handed to `snewn` are negative. Both are refused now with the message the first dimension gets.
- **To reproduce:** Type the game ID `3x0` (or `3x-1`) as a random seed ID.
- **Proposed fix:** in [patches/solo.c.patch](patches/solo.c.patch) (the file's whole diff; pick out the hunk).

### 83. `solo.c`: `validate_desc` checks a Killer description's cages and its grid of sums separately, and never that each cage has a sum

- **Where:** solo.c:1749-1755 (kclues not cleared; assert >0); validate_desc :4119-4131 never checks one sum per cage
- **What happens:** `validate_desc` checks a Killer description's cages and its grid of sums separately, and never that each cage has a sum. The solver copies each cage's sum out of the grid into an array it has not cleared and asserts that it is positive, so a cage with no sum reads an uninitialised byte and usually stops the program; `check_killer_cage_sum` asserts the same when such a cage is filled in, and that a cage has no second sum. A description must now give every cage exactly one sum.
- **To reproduce:** Game ID `2x2k:p,l____________,p` (four cages, the rows, and no sums): fill in a row, or use Solve.
- **Proposed fix:** in [patches/solo.c.patch](patches/solo.c.patch) (the file's whole diff; pick out the hunk).

### 84. `solo.c`: With the Killer levels below the hardest (`kdiff` under `DIFF_KINTERSECT`) the solver never works out its "extra cages", but still loops over them, and the count it loops to was set to `cr*cr` when the structure was allocated

- **Where:** solo.c:1731-1732 (count = cr*cr), read at :2024, :2067; reset to 0 only at :1931
- **What happens:** With the Killer levels below the hardest (`kdiff` under `DIFF_KINTERSECT`) the solver never works out its "extra cages", but still loops over them, and the count it loops to was set to `cr*cr` when the structure was allocated: it reads `cr*cr` cages whose lists and sizes were never written. `kdiff` is not part of a parameter string, so it is whatever the last preset left: a Killer puzzle asked for by a typed ID after a preset that was not Killer has `kdiff` at the level that preset left (`DIFF_KMINMAX`, which is under `DIFF_KINTERSECT`). The count starts at none now.
- **To reproduce:** Choose the preset "3x3 Trivial", then type the game ID `3x3k#1`; run under a memory checker.
- **Proposed fix:** in [patches/solo.c.patch](patches/solo.c.patch) (the file's whole diff; pick out the hunk).
- **Note:** Non-Killer presets leave kdiff at DIFF_KMINMAX (solo.c:314-330).

### 94. `grid.c`: `grid_validate_desc_penrose` frees `params.coords` whatever `grid_desc_to_penrose_params` returned, and for an empty description that function returns before it has set the pointer

- **Where:** grid.c:3424-3425 (returns before coords is set), freed at :3472
- **What happens:** `grid_validate_desc_penrose` frees `params.coords` whatever `grid_desc_to_penrose_params` returned, and for an empty description that function returns before it has set the pointer: an uninitialised pointer is freed. Loopy passes whatever comes before the underscore in a description.
- **To reproduce:** Enter the Loopy game ID `5x5t11:_0` (glibc stops with "free(): invalid pointer").
- **Fix:** none offered. In this repository: kept in the C (the port refuses the description without it).

### 95. `grid.c`: `grid_desc_to_penrose_params` takes the number of letters to be the length of the description less two, in a `size_t`, and allocates that many bytes before it has looked at the second character

- **Where:** grid.c:3427-3428 (size_t ncoords)
- **What happens:** `grid_desc_to_penrose_params` takes the number of letters to be the length of the description less two, in a `size_t`, and allocates that many bytes before it has looked at the second character: for a description one character long that is the whole address space, and the program stops with "out of memory".
- **To reproduce:** Enter the Loopy game ID `5x5t11:1_0`.
- **Fix:** none offered. In this repository: kept in the C (the port refuses the description without it).
