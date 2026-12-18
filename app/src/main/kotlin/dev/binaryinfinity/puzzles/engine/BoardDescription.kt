package dev.binaryinfinity.puzzles.engine

/**
 * A move that a thing on the board offers to a screen reader, other than
 * a touch on it: its name ("Enter 4") and the events that carry it out,
 * three numbers each (x, y and the button or key).
 */
class BoardAction(val name: String, val events: IntArray)

/**
 * A thing on the board as a screen reader is told of it: a square, a
 * clue beside the grid, an island, a point.
 *
 * @property id the same for the same thing in every position of a game.
 * @property x left of its rectangle, in the puzzle's own pixels (as [GameEngine.key] takes them).
 * @property row its row from 0 on a board that is a grid, or -1.
 * @property heading a clue or label, which a touch does nothing to.
 * @property text what is read.
 */
class BoardItem(
    val id: Int,
    val x: Int,
    val y: Int,
    val width: Int,
    val height: Int,
    val row: Int,
    val column: Int,
    val heading: Boolean,
    val text: String,
    val actions: List<BoardAction>,
) {
    val centreX get() = x + width / 2
    val centreY get() = y + height / 2
}

/** A board described (see `describe.rs` in the engine): [rows] and [columns] are 0 if it is not a grid. */
class BoardDescription(val rows: Int, val columns: Int, val items: List<BoardItem>) {
    val isGrid get() = rows > 0 && columns > 0

    companion object {
        private const val UNIT = '\u001f'
        private const val RECORD = '\u001e'
        private const val GROUP = '\u001d'

        /** Reads what the engine wrote. Anything it cannot read is left out. */
        fun parse(text: String): BoardDescription {
            val records = text.split(RECORD)
            val head = records.firstOrNull()?.split(UNIT).orEmpty()
            val items = records.drop(1).mapNotNull { record ->
                val f = record.split(UNIT)
                if (f.size < 9) return@mapNotNull null
                val n = f.take(8).map { it.toIntOrNull() ?: return@mapNotNull null }
                val actions = f.drop(9).mapNotNull { field ->
                    val at = field.indexOf(GROUP)
                    if (at < 0) return@mapNotNull null
                    val numbers = field.substring(at + 1).split(';', ',').mapNotNull { it.toIntOrNull() }
                    if (numbers.isEmpty() || numbers.size % 3 != 0) return@mapNotNull null
                    BoardAction(field.substring(0, at), numbers.toIntArray())
                }
                BoardItem(n[0], n[1], n[2], n[3], n[4], n[5], n[6], n[7] != 0, f[8], actions)
            }
            return BoardDescription(
                head.getOrNull(0)?.toIntOrNull() ?: 0,
                head.getOrNull(1)?.toIntOrNull() ?: 0,
                items,
            )
        }
    }
}
