package dev.binaryinfinity.puzzles.engine

/**
 * Raw JNI entry points (see `app/src/main/rust/src/jni.rs`).
 *
 * All calls for a given handle must be made from one thread at a time.
 * Use [GameEngine] rather than calling these directly.
 */
internal object NativeBridge {
    init {
        System.loadLibrary("puzzles")
    }

    @JvmStatic external fun create(name: String, gameId: String?, prefs: String?): Long
    @JvmStatic external fun load(save: String, prefs: String?): Long
    @JvmStatic external fun identify(save: String): String
    @JvmStatic external fun destroy(handle: Long)
    @JvmStatic external fun name(handle: Long): String
    @JvmStatic external fun setBackground(handle: Long, rgb: Int)
    @JvmStatic external fun setFlashAllowed(handle: Long, allowed: Boolean)
    @JvmStatic external fun colours(handle: Long): FloatArray
    @JvmStatic external fun size(handle: Long, maxWidth: Int, maxHeight: Int): IntArray
    @JvmStatic external fun setViewport(handle: Long, x: Int, y: Int, w: Int, h: Int, cull: Boolean)
    @JvmStatic external fun key(handle: Long, x: Int, y: Int, button: Int): Int
    @JvmStatic external fun redraw(handle: Long, force: Boolean)
    @JvmStatic external fun timerTick(handle: Long)
    @JvmStatic external fun resetTimerBaseline(handle: Long)
    @JvmStatic external fun takeDraw(handle: Long): IntArray?
    @JvmStatic external fun takeEvents(handle: Long): Int
    @JvmStatic external fun status(handle: Long): String
    @JvmStatic external fun flags(handle: Long): Int
    @JvmStatic external fun completed(handle: Long): Int
    @JvmStatic external fun solve(handle: Long): String?
    @JvmStatic external fun restart(handle: Long)
    @JvmStatic external fun serialise(handle: Long): String
    @JvmStatic external fun savePrefs(handle: Long): String
    @JvmStatic external fun presets(handle: Long): String
    @JvmStatic external fun params(handle: Long, full: Boolean): String
    @JvmStatic external fun gameId(handle: Long): String?
    @JvmStatic external fun seed(handle: Long): String?
    @JvmStatic external fun getConfig(handle: Long, which: Int): String
    @JvmStatic external fun setConfig(handle: Long, which: Int, values: Array<String>): String?
    @JvmStatic external fun keys(handle: Long): String
    @JvmStatic external fun keyLabel(handle: Long, button: Int): String?
    @JvmStatic external fun cursor(handle: Long): IntArray?
    @JvmStatic external fun setCursorVisible(handle: Long, visible: Boolean)
    @JvmStatic external fun text(handle: Long): String?
    @JvmStatic external fun describe(handle: Long, x: Int, y: Int, w: Int, h: Int): String?
    @JvmStatic external fun validate(name: String, params: String?): String
}
