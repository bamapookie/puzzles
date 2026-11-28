package dev.binaryinfinity.puzzles.ui.game

import dev.binaryinfinity.puzzles.catalog.PuzzleCatalog
import dev.binaryinfinity.puzzles.engine.GameEngine

/** Colours used to draw a puzzle, resolved for the light or dark theme. */
object Palette {
    /** Light theme: a soft neutral that the games derive bevels from. */
    private const val LIGHT_BACKGROUND = 0xFFE9E7E2.toInt()

    /**
     * Dark theme: games compute highlights as fractions of the background,
     * so they are still given a light grey to derive from, and the
     * resulting palette is then overridden colour by colour.
     */
    private const val DARK_DERIVATION_BACKGROUND = 0xFFCCCCCC.toInt()
    const val DARK_BACKGROUND = 0xFF101114.toInt()

    /** Tells [engine] which background to derive from, then reads its palette. */
    fun resolve(engine: GameEngine, dark: Boolean): IntArray {
        engine.setBackground(if (dark) DARK_DERIVATION_BACKGROUND else LIGHT_BACKGROUND)
        val colours = engine.colours()
        if (!dark || colours.isEmpty()) return colours
        colours[0] = DARK_BACKGROUND
        val night = PuzzleCatalog[engine.puzzleId]?.nightColours.orEmpty()
        for (i in 1 until colours.size) {
            night.getOrNull(i - 1)?.let { colours[i] = it }
        }
        return colours
    }
}
