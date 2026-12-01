package dev.binaryinfinity.puzzles.ui.game

import dev.binaryinfinity.puzzles.engine.GameEngine
import dev.binaryinfinity.puzzles.ui.theme.BasePalette
import dev.binaryinfinity.puzzles.ui.theme.Themes

object Palette {
    /**
     * What the games are told the background is. They work bevels and
     * the like out from it as fractions, which only suits a light one,
     * so they are always given this and the theme then replaces what
     * they made of it.
     */
    private const val DERIVATION_BACKGROUND = 0xFFE9E7E2.toInt()

    /** Shown before there is a puzzle to ask. */
    const val DARK_BACKGROUND = 0xFF101114.toInt()

    /** The colours of [engine]'s puzzle in the theme [base]. */
    fun resolve(engine: GameEngine, base: BasePalette): IntArray {
        engine.setBackground(DERIVATION_BACKGROUND)
        val colours = engine.colours()
        if (colours.isEmpty()) return colours
        return Themes.apply(base, engine.puzzleId, colours)
    }
}
