package dev.binaryinfinity.puzzles.ui.chooser

import android.graphics.Bitmap
import android.util.LruCache
import dev.binaryinfinity.puzzles.data.SaveStore
import dev.binaryinfinity.puzzles.engine.GameEngine
import dev.binaryinfinity.puzzles.ui.game.DrawReplayer
import dev.binaryinfinity.puzzles.ui.game.Palette
import dev.binaryinfinity.puzzles.ui.theme.BasePalette

/**
 * Renders small pictures of puzzles for the chooser by actually drawing
 * a game: the one in progress if there is one, otherwise the example
 * game shipped with the app. This keeps the pictures in step with the
 * current theme and with what the puzzle really looks like.
 */
object Thumbnails {
    /**
     * The pictures kept, counted in kilobytes rather than in pictures: on
     * a tablet one picture is several megabytes, and forty puzzles in two
     * themes would otherwise be most of the app's memory. An eighth of
     * the heap, and never more than [MAX_CACHE_KB], holds a screenful
     * or two; the rest are drawn again when scrolled back to.
     */
    private val cache = object : LruCache<String, Bitmap>(
        (Runtime.getRuntime().maxMemory() / 1024 / 8).coerceAtMost(MAX_CACHE_KB).toInt(),
    ) {
        override fun sizeOf(key: String, value: Bitmap): Int = value.allocationByteCount / 1024 + 1
    }

    private const val MAX_CACHE_KB = 48L * 1024

    /**
     * Forgets every picture, for when the app has left the screen. They
     * are not recycled: the chooser may still be showing some of them.
     */
    fun trim() = cache.evictAll()

    /** Must be called on the main thread. */
    fun render(store: SaveStore, puzzleId: String, sizePx: Int, theme: BasePalette): Bitmap? {
        val stamp = store.lastModified(puzzleId)
        val key = "$puzzleId|$sizePx|${theme.encode()}|$stamp"
        cache.get(key)?.let { return it }
        val bitmap = store.readSave(puzzleId)?.let { draw(it, sizePx, theme) }
            ?: store.readExample(puzzleId)?.let { draw(it, sizePx, theme) }
            ?: return null
        cache.put(key, bitmap)
        return bitmap
    }

    /**
     * The example game of a puzzle in colours that are being chosen:
     * drawn afresh each time, since they change with every touch.
     */
    fun sample(store: SaveStore, puzzleId: String, sizePx: Int, theme: BasePalette): Bitmap? =
        store.readExample(puzzleId)?.let { draw(it, sizePx, theme) }

    private fun draw(save: String, sizePx: Int, theme: BasePalette): Bitmap? {
        val engine = try {
            GameEngine.load(save)
        } catch (e: IllegalArgumentException) {
            return null
        }
        try {
            val replayer = DrawReplayer()
            replayer.palette = Palette.resolve(engine, theme)
            val size = engine.size(sizePx, sizePx)
            replayer.resize(sizePx, sizePx)
            replayer.originX = (sizePx - size[0]) / 2
            replayer.originY = (sizePx - size[1]) / 2
            replayer.clear(replayer.palette.firstOrNull() ?: Palette.DARK_BACKGROUND)
            engine.setViewport(0, 0, size[0], size[1], false)
            engine.takeDraw()
            engine.redraw(true)
            engine.takeDraw()?.let { replayer.replay(it) }
            return replayer.bitmap
        } finally {
            engine.close()
        }
    }
}
