package dev.binaryinfinity.puzzles.ui.theme

import android.content.Context
import androidx.compose.material3.ColorScheme
import androidx.compose.ui.graphics.toArgb
import dev.binaryinfinity.puzzles.data.PuzzleColours
import org.json.JSONObject

/**
 * The base colours of a theme: the few colours every puzzle's own are
 * worked out from. [colours] holds one opaque ARGB value for each of
 * [BasePalette.NAMES], in that order.
 */
class BasePalette(val colours: IntArray) {
    init {
        require(colours.size == NAMES.size)
    }

    val background get() = colours[BG]

    /** Whether the background is a dark one, which some colours depend on. */
    val dark: Boolean
        get() {
            val c = background
            return 299 * (c shr 16 and 0xFF) + 587 * (c shr 8 and 0xFF) + 114 * (c and 0xFF) < 128 * 1000
        }

    fun replacing(index: Int, colour: Int) =
        BasePalette(colours.copyOf().also { it[index] = colour or 0xFF000000.toInt() })

    /** As kept in the settings: the colours as hex, in order. */
    fun encode(): String = colours.joinToString(",") { "%06X".format(it and 0xFFFFFF) }

    override fun equals(other: Any?) = other is BasePalette && colours.contentEquals(other.colours)
    override fun hashCode() = colours.contentHashCode()

    companion object {
        /** The names the themes' files know the base colours by. */
        val NAMES = listOf(
            "BG", "INK", "GRID", "SEL", "CUR", "ENTRY", "PENCIL", "ERR", "GOOD", "FILL", "BLANK",
            "A1", "A2", "A3", "A4", "A5", "A6", "A7", "A8", "A9", "A10",
        )

        /** What each is, for someone choosing colours. */
        val LABELS = listOf(
            "Background", "Lines and text", "Grid", "Selected square", "Cursor", "Your entries",
            "Pencil marks", "Mistakes", "Done and correct", "Dark squares", "Light squares",
            "Colour 1", "Colour 2", "Colour 3", "Colour 4", "Colour 5",
            "Colour 6", "Colour 7", "Colour 8", "Colour 9", "Colour 10",
        )
        const val BG = 0
        const val INK = 1
        const val GRID = 2
        const val SEL = 3
        const val CUR = 4
        const val ENTRY = 5
        const val PENCIL = 6
        const val ERR = 7
        const val GOOD = 8

        fun decode(text: String?): BasePalette? {
            val parts = text?.split(",") ?: return null
            if (parts.size != NAMES.size) return null
            val colours = IntArray(parts.size)
            for ((i, part) in parts.withIndex()) {
                colours[i] = (part.toIntOrNull(16) ?: return null) or 0xFF000000.toInt()
            }
            return BasePalette(colours)
        }
    }
}

/**
 * The themes the app comes with (`assets/palettes.json`) and what each
 * puzzle uses the base colours for (`assets/palette_roles.json`).
 * `tools/preview.py` reads the same two files by the same rules, to show
 * every puzzle in every theme on a desktop.
 */
object Themes {
    private var palettes: Map<String, BasePalette> = emptyMap()
    private var roles: Map<String, List<String>> = emptyMap()

    /** Reads the files, once. Until then every puzzle keeps its own colours. */
    fun load(context: Context) {
        if (palettes.isNotEmpty()) return
        val assets = context.applicationContext.assets
        fun read(name: String) = JSONObject(assets.open(name).bufferedReader().use { it.readText() })
        val p = read("palettes.json")
        palettes = p.keys().asSequence().filter { !it.startsWith("_") }.associateWith { name ->
            val o = p.getJSONObject(name)
            BasePalette(IntArray(BasePalette.NAMES.size) { parse(o.getString(BasePalette.NAMES[it])) })
        }
        val file = read("palette_roles.json")
        // The colours for celebrations, which follow every puzzle's own
        // at the same place (the engine's celebrate.rs has the number).
        val party = file.optJSONArray("party")?.let { a -> List(a.length()) { a.getString(it) } }.orEmpty()
        val r = file.getJSONObject("roles")
        roles = r.keys().asSequence().associateWith { id ->
            val a = r.getJSONArray(id)
            val own = List(a.length()) { a.getString(it) }
            if (party.isEmpty() || own.size > PARTY) own else own + List(PARTY - own.size) { "" } + party
        }
    }

    /** Where the colours for celebrations start in every puzzle's list. */
    private const val PARTY = 200

    private val FALLBACK = BasePalette(
        intArrayOf(
            0xF3F1EC, 0x20242A, 0xB4B0A8, 0xCFD8E6, 0xE0563F, 0x1E7F4F, 0x6B63C8, 0xE5484D, 0x2FA65A, 0x2B2F36,
            0xFFFFFF, 0xE5484D, 0xF2C230, 0x45B36B, 0x3D7BEA, 0xF08A3C, 0x8B5BD6, 0x9A6B5B, 0x6CC3EE, 0xBFE8C6,
            0xF0A3D6,
        ).map { it or 0xFF000000.toInt() }.toIntArray(),
    )

    /** One of the themes in the file, by name. */
    fun builtIn(name: String): BasePalette = palettes[name] ?: FALLBACK

    /**
     * The base colours for a choice in the settings. [scheme] is the
     * app's own colours, which "Material You" takes the puzzles' from.
     */
    fun resolve(choice: PuzzleColours, dark: Boolean, scheme: ColorScheme, custom: BasePalette?): BasePalette {
        val side = if (dark) "dark" else "light"
        return when (choice) {
            PuzzleColours.Standard -> builtIn(side)
            PuzzleColours.ColourBlind -> builtIn("colourblind-$side")
            PuzzleColours.HighContrast -> builtIn("contrast-$side")
            PuzzleColours.Custom -> custom ?: builtIn(side)
            PuzzleColours.MaterialYou -> {
                val c = builtIn(side).colours.copyOf()
                c[BasePalette.BG] = scheme.surface.toArgb()
                c[BasePalette.INK] = scheme.onSurface.toArgb()
                c[BasePalette.GRID] = scheme.outlineVariant.toArgb()
                c[BasePalette.SEL] = scheme.secondaryContainer.toArgb()
                c[BasePalette.CUR] = scheme.tertiary.toArgb()
                c[BasePalette.ENTRY] = scheme.primary.toArgb()
                c[BasePalette.PENCIL] = scheme.secondary.toArgb()
                c[BasePalette.ERR] = scheme.error.toArgb()
                c[BasePalette.GOOD] = scheme.primary.toArgb()
                BasePalette(c.map { it or 0xFF000000.toInt() }.toIntArray())
            }
        }
    }

    /**
     * A puzzle's colours in a theme. [own] are the colours the puzzle
     * asked for itself, which are kept where the file gives no role.
     */
    fun apply(base: BasePalette, puzzleId: String, own: IntArray): IntArray {
        val list = roles[puzzleId] ?: return own
        val dark = base.dark
        val bg = base.background
        val hi = mix(bg, WHITE, if (dark) 35 else 85)
        val lo = if (dark) mix(bg, WHITE, 12) else mix(bg, BLACK, 20)
        val beyond = outside(base)

        fun one(role: String): Int = when {
            role.startsWith("#") -> parse(role)
            role == "HI" -> hi
            role == "LO" -> lo
            role == "OUT" -> beyond
            else -> BasePalette.NAMES.indexOf(role).let { if (it < 0) bg else base.colours[it] }
        }

        // The list may go on past the puzzle's own colours, with ones
        // that only the app has the puzzle use.
        val out = own.copyOf(maxOf(own.size, list.size))
        for (i in own.size until out.size) out[i] = bg
        for (i in list.indices) {
            var role = list[i]
            val bar = role.indexOf('|')
            if (bar >= 0) role = if (dark) role.substring(bar + 1) else role.substring(0, bar)
            if (role.isEmpty()) continue
            val tilde = role.indexOf('~')
            out[i] = if (role.startsWith("@")) {
                // An earlier colour of the list, seen faintly over OUT.
                val colon = role.indexOf(':')
                mix(beyond, out[role.substring(1, colon).toInt()], role.substring(colon + 1).toInt())
            } else if (tilde < 0) {
                one(role)
            } else {
                val colon = role.lastIndexOf(':')
                mix(one(role.substring(0, tilde)), one(role.substring(tilde + 1, colon)), role.substring(colon + 1).toInt())
            }
        }
        return out
    }

    /**
     * What lies beyond the playing surface, where a puzzle shows that (a
     * wrapping Net does, behind the rows it shows again): black in a dark
     * theme, and the background darkened in a light one. `OUT` in the
     * roles file.
     */
    fun outside(base: BasePalette): Int = if (base.dark) BLACK else mix(base.background, BLACK, 35)

    private const val WHITE = 0xFFFFFFFF.toInt()
    private const val BLACK = 0xFF000000.toInt()

    private fun parse(hex: String): Int = hex.removePrefix("#").toInt(16) or 0xFF000000.toInt()

    /** [percent] of [b] mixed into [a], each channel rounded to nearest. */
    private fun mix(a: Int, b: Int, percent: Int): Int {
        fun channel(shift: Int) =
            ((a shr shift and 0xFF) * (100 - percent) + (b shr shift and 0xFF) * percent + 50) / 100
        return BLACK or (channel(16) shl 16) or (channel(8) shl 8) or channel(0)
    }
}
