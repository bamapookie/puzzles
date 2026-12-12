package dev.binaryinfinity.puzzles.engine

/** Key and button codes understood by the puzzle mid-end (see puzzles.h). */
object Keys {
    const val LEFT_BUTTON = 0x0200
    const val MIDDLE_BUTTON = 0x0201
    const val RIGHT_BUTTON = 0x0202
    const val LEFT_DRAG = 0x0203
    const val MIDDLE_DRAG = 0x0204
    const val RIGHT_DRAG = 0x0205
    const val LEFT_RELEASE = 0x0206
    const val MIDDLE_RELEASE = 0x0207
    const val RIGHT_RELEASE = 0x0208
    const val CURSOR_UP = 0x0209
    const val CURSOR_DOWN = 0x020A
    const val CURSOR_LEFT = 0x020B
    const val CURSOR_RIGHT = 0x020C
    const val CURSOR_SELECT = 0x020D
    const val CURSOR_SELECT2 = 0x020E
    const val UI_UNDO = 0x0213
    const val UI_REDO = 0x0214
    const val MOD_CTRL = 0x1000
    const val MOD_SHFT = 0x2000
    const val MOD_NUM_KEYPAD = 0x4000
    const val BACKSPACE = 0x08

    /**
     * A touch put down and lifted in one place. The app's own (see `TAP` in
     * the engine's `ffi.rs`): a puzzle that answers it gets it instead of
     * the press and release of a button.
     */
    const val TAP = 0x0220

    /**
     * Tell a puzzle that it may show what only the app can (the rows a
     * wrapping Net shows again past its edges, a Flood fill spreading, Same
     * Game squares falling), and that it may not. The app's own, like
     * [TAP]. The puzzle's size may change with them.
     */
    const val APP_EXTRAS_ON = 0x0221
    const val APP_EXTRAS_OFF = 0x0222

    /**
     * Tell the engine what to draw in place of text: this code plus 1
     * for dots in place of numbers, plus 2 for icons in place of symbols
     * that are only labels, plus 3 for both, and by itself for neither.
     * The engine's mid-end takes it, for every puzzle alike.
     */
    const val APP_GLYPHS = 0x0224
    const val GLYPH_DOTS = 1
    const val GLYPH_ICONS = 2

    /**
     * Tell the engine which value is held ready to be put down: this code
     * plus the key that enters the value, or by itself for none. The
     * engine rings every square that holds that value.
     */
    const val APP_HOLD = 0x0300

    /** What [GameEngine.key] answers when the key changed something. */
    const val RESULT_SOME_EFFECT = 1

    /** Offset from a `*_BUTTON` code to the matching `*_DRAG` code. */
    const val DRAG_OFFSET = LEFT_DRAG - LEFT_BUTTON

    /** Offset from a `*_BUTTON` code to the matching `*_RELEASE` code. */
    const val RELEASE_OFFSET = LEFT_RELEASE - LEFT_BUTTON
}

/** Event bits returned by [GameEngine.takeEvents]. */
object EngineEvents {
    const val TIMER_ON = 1
    const val TIMER_OFF = 2
    const val COMPLETED = 4
    const val STATE_CHANGED = 8
    const val STATUS_CHANGED = 16
    const val PURGED = 32
    const val DRAWN = 256
}

/** Which configuration dialog to fetch or apply. */
enum class ConfigKind(val code: Int) {
    /** Custom game parameters ("Type > Custom"). */
    Settings(0),

    /** Enter a random seed. */
    Seed(1),

    /** Enter a specific game description. */
    Description(2),

    /** Per-puzzle user preferences. */
    Preferences(3),
}

sealed interface ConfigItem {
    val name: String
    val keyword: String

    data class Text(override val name: String, override val keyword: String, val value: String) : ConfigItem
    data class Choice(
        override val name: String,
        override val keyword: String,
        val selected: Int,
        val choices: List<String>,
    ) : ConfigItem

    data class Toggle(override val name: String, override val keyword: String, val value: Boolean) : ConfigItem
}

data class ConfigDialog(val title: String, val items: List<ConfigItem>)

/** A node of the preset ("Type") menu: either a preset or a submenu. */
data class Preset(val title: String, val params: String?, val children: List<Preset> = emptyList()) {
    val isSubmenu get() = params == null
}

data class GameKey(val button: Int, val label: String, val needsArrows: Boolean)

data class KeyLayout(val arrowMode: Int, val keys: List<GameKey>) {
    val hasArrows get() = arrowMode != 0
    val hasDiagonals get() = arrowMode == 4
}

/**
 * A running puzzle. Owns a native mid-end; call [close] when done.
 *
 * Not thread-safe: use from a single thread (the main thread in the app).
 */
class GameEngine private constructor(private var handle: Long) : AutoCloseable {
    /** Internal puzzle name, e.g. "net". */
    val puzzleId: String = NativeBridge.name(handle)

    private val h: Long
        get() {
            check(handle != 0L) { "GameEngine used after close" }
            return handle
        }

    val isClosed get() = handle == 0L

    override fun close() {
        if (handle != 0L) {
            NativeBridge.destroy(handle)
            handle = 0
        }
    }

    fun setBackground(rgb: Int) = NativeBridge.setBackground(h, rgb)
    fun setFlashAllowed(allowed: Boolean) = NativeBridge.setFlashAllowed(h, allowed)

    /** Palette as ARGB ints, straight from the game. */
    fun colours(): IntArray {
        val f = NativeBridge.colours(h)
        return IntArray(f.size / 3) { i ->
            fun c(v: Float) = (v * 255f + 0.5f).toInt().coerceIn(0, 255)
            (0xFF shl 24) or (c(f[i * 3]) shl 16) or (c(f[i * 3 + 1]) shl 8) or c(f[i * 3 + 2])
        }
    }

    /**
     * Sizes the puzzle to the largest tile size that fits the given box.
     * @return width, height and tile size in pixels.
     */
    fun size(maxWidth: Int, maxHeight: Int): IntArray = NativeBridge.size(h, maxWidth.coerceAtLeast(1), maxHeight.coerceAtLeast(1))

    fun setViewport(x: Int, y: Int, w: Int, hh: Int, cull: Boolean) = NativeBridge.setViewport(h, x, y, w, hh, cull)

    /**
     * True once the game has been given input, or its clock has run, since
     * [markSaved]. A save file holds more than the moves: a row of Guess
     * being filled in, the cursor, the time on Mines. Those change without
     * a `STATE_CHANGED` event, so this is what says there is something to
     * save.
     */
    var unsaved = false
        private set

    /** To be called when the game has been written out with [serialise]. */
    fun markSaved() {
        unsaved = false
    }

    /** @return true if the key had some effect or was at least understood. */
    fun key(x: Int, y: Int, button: Int): Int {
        unsaved = true
        return NativeBridge.key(h, x, y, button)
    }

    fun redraw(force: Boolean) = NativeBridge.redraw(h, force)
    fun timerTick() {
        unsaved = true
        NativeBridge.timerTick(h)
    }
    fun resetTimerBaseline() = NativeBridge.resetTimerBaseline(h)
    fun takeDraw(): IntArray? = NativeBridge.takeDraw(h)
    fun takeEvents(): Int = NativeBridge.takeEvents(h)
    fun status(): String = NativeBridge.status(h)

    private val flags get() = NativeBridge.flags(h)
    val canUndo get() = flags and 1 != 0
    val canRedo get() = flags and 2 != 0
    val canConfigure get() = flags and 4 != 0
    val canSolve get() = flags and 8 != 0
    val wantsStatusBar get() = flags and 16 != 0
    val canFormatAsText get() = flags and 32 != 0
    val timerActive get() = flags and 64 != 0

    /** +1 if the game has been won, -1 if lost, 0 if still in play. */
    fun completion(): Int = NativeBridge.completed(h)

    /** @return an error message if the puzzle can't be solved from here. */
    fun solve(): String? = NativeBridge.solve(h)
    fun restart() = NativeBridge.restart(h)
    fun serialise(): String = NativeBridge.serialise(h)
    fun savePrefs(): String = NativeBridge.savePrefs(h)
    fun params(full: Boolean = true): String = NativeBridge.params(h, full)
    fun gameId(): String? = NativeBridge.gameId(h)
    fun seed(): String? = NativeBridge.seed(h)
    fun text(): String? = NativeBridge.text(h)
    fun cursor(): IntArray? = NativeBridge.cursor(h)

    /**
     * The board as a screen reader is told of it, or null if this puzzle
     * does not describe its board. Things wholly outside the rectangle
     * given (in the puzzle's pixels) are left out; a width or height of 0
     * asks for everything.
     */
    fun describe(x: Int = 0, y: Int = 0, width: Int = 0, height: Int = 0): BoardDescription? =
        NativeBridge.describe(h, x, y, width, height)?.let(BoardDescription::parse)
    fun setCursorVisible(visible: Boolean) = NativeBridge.setCursorVisible(h, visible)
    fun keyLabel(button: Int): String? = NativeBridge.keyLabel(h, button)

    fun presets(): List<Preset> {
        data class Row(val depth: Int, val title: String, val params: String)

        val rows = NativeBridge.presets(h).split(RS).filter { it.isNotEmpty() }.map {
            val f = it.split(US)
            Row(f[0].toInt(), f.getOrElse(1) { "" }, f.getOrElse(2) { "" })
        }
        var pos = 0
        fun parse(depth: Int): List<Preset> {
            val out = ArrayList<Preset>()
            while (pos < rows.size && rows[pos].depth == depth) {
                val row = rows[pos++]
                if (pos < rows.size && rows[pos].depth > depth) {
                    out += Preset(row.title, null, parse(depth + 1))
                } else if (row.params.isEmpty()) {
                    out += Preset(row.title, null, emptyList())
                } else {
                    out += Preset(row.title, row.params)
                }
            }
            return out
        }
        return parse(0)
    }

    fun config(kind: ConfigKind): ConfigDialog {
        val records = NativeBridge.getConfig(h, kind.code).split(RS)
        val items = records.drop(1).filter { it.isNotEmpty() }.mapNotNull { rec ->
            val f = rec.split(US)
            val name = f.getOrElse(1) { "" }
            val kw = f.getOrElse(2) { "" }
            val value = f.getOrElse(3) { "" }
            when (f[0]) {
                "s" -> ConfigItem.Text(name, kw, value)
                "b" -> ConfigItem.Toggle(name, kw, value == "1")
                "c" -> {
                    // The choice list starts with its own delimiter character.
                    val raw = f.getOrElse(4) { "" }
                    val choices = if (raw.isEmpty()) emptyList() else raw.substring(1).split(raw[0])
                    ConfigItem.Choice(name, kw, value.toIntOrNull() ?: 0, choices)
                }
                else -> null
            }
        }
        return ConfigDialog(records.firstOrNull().orEmpty(), items)
    }

    /**
     * Applies edited values for [kind].
     *
     * For [ConfigKind.Settings] returns encoded parameters, and for
     * [ConfigKind.Seed] / [ConfigKind.Description] a full game ID, to be
     * handed to the [Generator]. For [ConfigKind.Preferences] the
     * preferences are applied in place and null is returned.
     *
     * @throws IllegalArgumentException with the game's own message if the
     * values are not acceptable.
     */
    fun applyConfig(kind: ConfigKind, items: List<ConfigItem>): String? {
        val values = Array(items.size) { i ->
            when (val item = items[i]) {
                is ConfigItem.Text -> item.value
                is ConfigItem.Choice -> item.selected.toString()
                is ConfigItem.Toggle -> if (item.value) "1" else "0"
            }
        }
        return NativeBridge.setConfig(h, kind.code, values)
    }

    fun keys(): KeyLayout {
        val records = NativeBridge.keys(h).split(RS)
        val keys = records.drop(1).filter { it.isNotEmpty() }.map {
            val f = it.split(US)
            GameKey(f[0].toInt(), f.getOrElse(1) { "" }, f.getOrElse(2) { "0" } == "1")
        }
        return KeyLayout(records.firstOrNull()?.toIntOrNull() ?: 0, keys)
    }

    companion object {
        private const val US = "\u001f"
        private const val RS = "\u001e"

        /** Starts a puzzle in-process. Prefer [Generator] for anything that might be slow. */
        fun create(puzzleId: String, gameId: String? = null, prefs: String? = null): GameEngine =
            GameEngine(NativeBridge.create(puzzleId, gameId, prefs))

        /** Restores a saved game. */
        fun load(save: String, prefs: String? = null): GameEngine = GameEngine(NativeBridge.load(save, prefs))

        /** @return the puzzle id a saved game belongs to. */
        fun identify(save: String): String = NativeBridge.identify(save)

        /** Canonicalises encoded parameters, or throws [IllegalArgumentException] if invalid. */
        fun validate(puzzleId: String, params: String?): String = NativeBridge.validate(puzzleId, params)
    }
}
