# Draft bug reports for the upstream projects

**Nothing here has been sent.** These are drafts for the repository owner to review, edit and send.

They are made from [../UPSTREAM_BUGS.md](../UPSTREAM_BUGS.md), after every entry was checked on
2026-12-01 against the current source of both projects (Simon Tatham's `8291b01`, Chris Boyle's
`d1e10eb`).

| Draft | For | Items |
|---|---|---|
| [tatham-1-memory-safety.md](tatham-1-memory-safety.md) | Simon Tatham | 27 |
| [tatham-2-wrong-results.md](tatham-2-wrong-results.md) | Simon Tatham | 38 |
| [tatham-3-hangs-at-small-sizes.md](tatham-3-hangs-at-small-sizes.md) | Simon Tatham | 17 |
| [tatham-4-limits-at-large-sizes.md](tatham-4-limits-at-large-sizes.md) | Simon Tatham | 17 |
| [boyle-issues.md](boyle-issues.md) | Chris Boyle | 7 |

## Before sending

- **Simon Tatham** takes reports by email, with patches where there are any; his puzzles page says
  how. Memory safety first. Part 3 holds the hangs at small sizes and
  some small faults, which are likely to be taken. Part 4 holds the limits that only show on very
  large boards, which he may well consider working as designed: it could be sent later, cut down,
  or not at all.
- **Chris Boyle's port** takes issues on GitHub. One issue for each item is suggested.
- The patches in [patches/](patches/) are each vendored file's whole diff from the copy this project
  started from (Chris Boyle's `6b32b3fa`, which merged Simon Tatham's `790f585`) to this
  repository's `main`, with paths as in Simon Tatham's tree. A file's diff holds every fix made to
  that file, so each needs splitting by item, and applying to his current head (50 commits later)
  has not been tried. `filling.c` and `tracks.c` already had the fixes for 7 and 8 when they were
  first committed here, so those two fixes are in no patch: the items give them in full instead.
  The Untangle patch (item 15) is partial, as its item says.
- The ways to reproduce were run against the copy here, not against either current head. For the
  hangs and limits, "present" means the same algorithm with no new limit on size.
- Already fixed by Simon Tatham, so left out: part (a) of 10 (`ecb576f`) and the leak in
  `newgame_undo_deserialise_check` of 104 (`9440e67`). The items still say so where it matters.
- Part (c) of 4 can probably only be reached from this project's own tests, and may be better left
  out.

## Held back

Not in any draft, because the way to reproduce them is refused by both current trees and a new one
has not been found:

- **18** (`pegs.c`): Long thin boards can keep the generator looking indefinitely.
- **21** (`mosaic.c`, `inertia.c`): Long thin boards can keep the generator looking indefinitely.
