// The names, summaries and control hints began as Chris Boyle's, from his
// Android port (https://github.com/chrisboyle/sgtpuzzles).
package dev.binaryinfinity.puzzles.catalog

/** Static facts about one puzzle in the collection. */
data class PuzzleInfo(
    /** Internal name, as used by the native code and in file names. */
    val id: String,
    val displayName: String,
    /** One-line summary shown in the chooser. */
    val description: String,
    /** Optional hint about touch controls, shown when a game starts. */
    val controlsHint: String?,
)

object PuzzleCatalog {
    val all: List<PuzzleInfo> = listOf(
        PuzzleInfo(
            "blackbox", "Black Box",
            "Locate the balls inside the box by firing lasers and observing how they are deflected or absorbed.",
            null,
        ),
        PuzzleInfo(
            "bridges", "Bridges",
            "Connect the islands with the given bridge counts so no bridges are crossing.",
            null,
        ),
        PuzzleInfo(
            "cube", "Cube",
            "Roll the cube to collect all the paint.",
            null,
        ),
        PuzzleInfo(
            "dominosa", "Dominosa",
            "Pair the numbers to form a complete and distinct set of dominoes.",
            "Long press to mark a divider",
        ),
        PuzzleInfo(
            "fifteen", "Fifteen",
            "Slide tiles around to form a grid in numerical order.",
            null,
        ),
        PuzzleInfo(
            "filling", "Filling",
            "Number the squares to form regions with the same number, which is also the size of the region.",
            null,
        ),
        PuzzleInfo(
            "flip", "Flip",
            "Turn over squares until all are light side up, but flipping one flips its neighbours.",
            null,
        ),
        PuzzleInfo(
            "flood", "Flood",
            "Try to get the whole grid to be the same colour within the given number of moves, by repeatedly flood-filling the top left corner in different colours.",
            "Tap a colour to flood fill from the top left",
        ),
        PuzzleInfo(
            "galaxies", "Galaxies",
            "Divide the grid into 180-degree rotationally symmetric regions each centred on a dot.",
            "Long press and drag to place an arrow marker",
        ),
        PuzzleInfo(
            "guess", "Guess",
            "Guess the hidden colour sequence: black is correct, white is the correct colour in the wrong place.",
            "Tap a colour, then the holes it goes in (or drag it there); tap the smaller pegs when done",
        ),
        PuzzleInfo(
            "inertia", "Inertia",
            "Move the ball around to collect all the gems without hitting a mine.",
            null,
        ),
        PuzzleInfo(
            "keen", "Keen",
            "Enter digits so every row and column contains exactly one of each digit and the arithmetic clues are satisfied.",
            "Long press to make a pencil mark",
        ),
        PuzzleInfo(
            "lightup", "Light Up",
            "Place lamps so all squares are lit, no lamp lights another and numbered squares have the given number of adjacent lamps.",
            null,
        ),
        PuzzleInfo(
            "loopy", "Loopy",
            "Draw a single unbroken and uncrossing line such that numbered squares have the given number of edges filled.",
            null,
        ),
        PuzzleInfo(
            "magnets", "Magnets",
            "Place magnets and blanks to satisfy the +/- counts and avoid magnets repelling.",
            "Long press to place a blank",
        ),
        PuzzleInfo(
            "map", "Map",
            "Copy the 4 colours to colour the map with no regions of the same colour touching.",
            "Long press and drag to make a pencil mark",
        ),
        PuzzleInfo(
            "mines", "Mines",
            "Uncover all squares except the mines using the given counts of adjacent mines. N.B. Game is generated after first move; you may see “not responding” warnings.",
            "Long press to place a flag",
        ),
        PuzzleInfo(
            "mosaic", "Mosaic",
            "Colour squares black or white. Clues give the number of black squares in the 3x3 region around (and including) the clue square itself.",
            null,
        ),
        PuzzleInfo(
            "net", "Net",
            "Rotate tiles to connect all tiles (not just endpoints) to the centre tile.",
            "Long press to lock a square",
        ),
        PuzzleInfo(
            "netslide", "Netslide",
            "Slide rows and columns to connect all tiles (not just endpoints) to the centre tile.",
            null,
        ),
        PuzzleInfo(
            "palisade", "Palisade",
            "Draw lines along the grid edges, in such a way that the grid is divided into connected regions, all of the size shown in the status line. Also, each square containing a number should have that many of its edges drawn in.",
            null,
        ),
        PuzzleInfo(
            "pattern", "Pattern",
            "Fill the grid so that the numbers are the length of each stretch of black tiles in order.",
            "Long press to mark white squares",
        ),
        PuzzleInfo(
            "pearl", "Pearl",
            "Draw a single loop with corners on black, before/after white, and not vice versa.",
            "Long press to mark a cross",
        ),
        PuzzleInfo(
            "pegs", "Pegs",
            "Remove pegs by jumping others over them, until only one is left.",
            null,
        ),
        PuzzleInfo(
            "range", "Range",
            "Place black squares to limit the visible distance from each numbered cell.",
            null,
        ),
        PuzzleInfo(
            "rect", "Rectangles",
            "Divide the grid into rectangles containing only one number, which is also the area of the rectangle.",
            null,
        ),
        PuzzleInfo(
            "samegame", "Same Game",
            "Remove groups (2 or more) of the same colour to clear the grid, scoring more for larger groups.",
            null,
        ),
        PuzzleInfo(
            "signpost", "Signpost",
            "Connect the squares into a path following the arrows.",
            "Long press and drag to connect inbound rather than outbound",
        ),
        PuzzleInfo(
            "singles", "Singles",
            "Remove numbers so no number appears twice in any row/column, no two black squares are adjacent and the white squares are all connected.",
            "Long press to circle a number",
        ),
        PuzzleInfo(
            "sixteen", "Sixteen",
            "Slide rows and columns around to form a grid in numerical order.",
            null,
        ),
        PuzzleInfo(
            "slant", "Slant",
            "Draw diagonal lines in every square such that circles have the given numbers of lines meeting at them and there are no loops.",
            "Long press to place /",
        ),
        PuzzleInfo(
            "solo", "Solo",
            "Fill the grid so each block, row and column contains exactly one of each digit.",
            "Long press to make a pencil mark",
        ),
        PuzzleInfo(
            "tents", "Tents",
            "Place tents so each tree has a separate adjacent tent (not diagonally), no tents are next to each other (even diagonally) and the row and column counts are correct.",
            "Long press to mark a blank square",
        ),
        PuzzleInfo(
            "towers", "Towers",
            "Place towers so each row/column contains one of each height and each clue matches the number of towers visible looking into the grid from that point.",
            "Long press to make a pencil mark",
        ),
        PuzzleInfo(
            "tracks", "Train Tracks",
            "Complete the track from A to B so that the rows and columns contain the numbers of track segments indicated. The track may not cross itself.",
            "Tap two edges of a square to place track",
        ),
        PuzzleInfo(
            "twiddle", "Twiddle",
            "Rotate groups of 4 to form a grid in numerical order.",
            null,
        ),
        PuzzleInfo(
            "undead", "Undead",
            "Fill the grid with monsters so the correct numbers of them can be seen from each point, taking mirrors into account.",
            "Long press to make a pencil mark",
        ),
        PuzzleInfo(
            "unequal", "Unequal",
            "Enter digits so every row and column contains exactly one of each digit and the greater-than signs are satisfied.",
            "Long press to make a pencil mark",
        ),
        PuzzleInfo(
            "unruly", "Unruly",
            "Colour every square either black or white such that no three consecutive squares, horizontally or vertically, are the same colour, and each row and column contains the same number of black and white squares.",
            "Long press to mark a white square",
        ),
        PuzzleInfo(
            "untangle", "Untangle",
            "Move points around until no lines cross.",
            null,
        ),
    )

    private val byId = all.associateBy { it.id }

    operator fun get(id: String): PuzzleInfo? = byId[id]
}
