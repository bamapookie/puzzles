# Changelog

What changed in each release of the app, newest first. The form is that of
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow
[Semantic Versioning](https://semver.org/): the first number for changes that break saved games or
settings, the second for new features, the third for fixes.

To make a release, move what is under "Unreleased" to a new heading `## [1.2.3] - YYYY-MM-DD`, commit,
and push the tag `v1.2.3` (see `docs/PUBLISHING.md`).

## [Unreleased]

### Added

- All forty puzzles, the mid-end and the front end rewritten in Rust and checked against the original
  C; the app contains no C.
- Colour themes (light, dark, Material You, colour-blind, custom), floating controls, edge-to-edge
  boards, a minimap for large boards, and rows that wrap round in Net.
- Select a value and then tap the squares it goes in (Solo, Keen, Towers, Unequal, Undead, Filling,
  Guess).
- Accessibility settings: dots for numbers and icons for labels.
- Longer endings, a spreading fill in Flood and falling squares in Same Game.
- Celebrations when a game is finished by play, themed after the puzzle. Where the answer is a
  line, it turns the victory colour as something travels it: the power spreads down Net's wires
  from the source and each terminal sparkles, a steam train runs Tracks, a racing car laps Loopy, a
  gleam goes round Pearl's necklace, and a traveller hops Signpost's route. Netslide's wires, Bridges'
  bridges, Slant's lines, Palisade's fences and Dominosa's dominoes turn it in a wave; Galaxies fill outwards from
  their centres, each half the mirror of the other; each number in Range counts up from 0 as the
  squares it sees are coloured; Singles, Unruly, Filling, Flip and Mosaic have every right square marked in it,
  and Fifteen, Sixteen and Twiddle have their tiles marked in order; Map shows each colour alone with the rest
  dimmed, so that none is seen to touch itself; Pegs' empty holes pop, and Cube gets fireworks and confetti. Elsewhere: the sun
  rises on Undead's monsters, Same Game rains confetti, Tents lights a fire by every tent under a
  rising moon, Light Up's bulbs flare, rockets go up from Towers' tallest roofs, a paper boat sails
  Flood, Keen's cages are ticked and starred, Solo is checked and gets a firework per digit, and
  Rectangles are tied up as parcels. Black Box rings each ball's reach and fires every laser that makes the puzzle, bouncing off the rings, Guess's
  winning row is matched to the answer peg by peg, Inertia's untouched mines are ticked off as
  harmless, Magnets snap shut with a spark, Pattern's picture is painted the victory colour,
  Unequal's numbers are marked in rising order, and Untangle's lines turn it one after another.
  Every puzzle now has one.
- Mines: winning shows each mine made safe. Treading on a mine shows it going off, then a green
  tick on every flag that had a mine under it and a red cross on every one that did not.
- Light Up: a new light is shown spreading along its row and column.
- A refreshed look: softer colours in the light and dark themes, flat rounded tiles in place of
  bevels (Fifteen, Sixteen, Twiddle, Mines, Inertia, Pegs), rounded borders, and lines that grow
  heavier as the squares grow.
- Faster generation of large boards in many puzzles, with the original methods behind the "Original
  generators" setting.

