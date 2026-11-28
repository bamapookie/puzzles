package dev.binaryinfinity.puzzles.ui.game

import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Paint
import android.graphics.Path
import android.graphics.Typeface
import kotlin.math.max

/**
 * Replays the native drawing command buffer (see `pfe.h`) onto a bitmap.
 *
 * Puzzle coordinates are translated by ([originX], [originY]) so that a
 * zoomed-in puzzle can be drawn into a bitmap the size of the view.
 */
class DrawReplayer {
    var bitmap: Bitmap? = null
        private set
    private var canvas: Canvas? = null

    /** ARGB colour for each palette index. */
    var palette: IntArray = IntArray(0)

    /** Where puzzle pixel (0,0) lands in the bitmap. */
    var originX = 0
    var originY = 0

    private val fill = Paint().apply { style = Paint.Style.FILL; isAntiAlias = false }
    private val shape = Paint(Paint.ANTI_ALIAS_FLAG)
    private val text = Paint(Paint.ANTI_ALIAS_FLAG or Paint.SUBPIXEL_TEXT_FLAG)
    private val blit = Paint()
    private val path = Path()
    private val variableFont: Typeface = Typeface.create("sans-serif-medium", Typeface.NORMAL)
    private val fixedFont: Typeface = Typeface.MONOSPACE

    private class Blitter(val bitmap: Bitmap, var srcX: Int, var srcY: Int)

    private val blitters = HashMap<Int, Blitter>()

    fun resize(width: Int, height: Int) {
        val current = bitmap
        if (current != null && current.width == width && current.height == height) return
        current?.recycle()
        blitters.values.forEach { it.bitmap.recycle() }
        blitters.clear()
        val b = Bitmap.createBitmap(max(1, width), max(1, height), Bitmap.Config.ARGB_8888)
        bitmap = b
        canvas = Canvas(b)
    }

    fun clear(colour: Int) {
        bitmap?.eraseColor(colour)
    }

    fun release() {
        bitmap?.recycle()
        bitmap = null
        canvas = null
        blitters.values.forEach { it.bitmap.recycle() }
        blitters.clear()
    }

    private fun colour(index: Int): Int = if (index >= 0 && index < palette.size) palette[index] else 0xFFFF00FF.toInt()

    /** Draws all commands in [ops]. */
    fun replay(ops: IntArray) {
        val c = canvas ?: return
        val bmp = bitmap ?: return
        val base = c.save()
        c.translate(originX.toFloat(), originY.toFloat())
        var clipSave = -1
        var i = 0
        val n = ops.size
        while (i < n) {
            when (ops[i]) {
                OP_RECT -> {
                    val x = ops[i + 1].toFloat()
                    val y = ops[i + 2].toFloat()
                    fill.color = colour(ops[i + 5])
                    c.drawRect(x, y, x + ops[i + 3], y + ops[i + 4], fill)
                    i += 6
                }
                OP_LINE -> {
                    shape.color = colour(ops[i + 1])
                    shape.style = Paint.Style.STROKE
                    shape.strokeWidth = max(1f, f(ops[i + 2]))
                    shape.strokeCap = Paint.Cap.ROUND
                    c.drawLine(f(ops[i + 3]) + 0.5f, f(ops[i + 4]) + 0.5f, f(ops[i + 5]) + 0.5f, f(ops[i + 6]) + 0.5f, shape)
                    i += 7
                }
                OP_POLY -> {
                    val fillColour = ops[i + 1]
                    val outline = ops[i + 2]
                    val thickness = f(ops[i + 3])
                    val count = ops[i + 4]
                    path.rewind()
                    var p = i + 5
                    path.moveTo(ops[p] + 0.5f, ops[p + 1] + 0.5f)
                    for (k in 1 until count) {
                        p += 2
                        path.lineTo(ops[p] + 0.5f, ops[p + 1] + 0.5f)
                    }
                    path.close()
                    if (fillColour >= 0) {
                        shape.style = Paint.Style.FILL
                        shape.color = colour(fillColour)
                        c.drawPath(path, shape)
                    }
                    shape.style = Paint.Style.STROKE
                    shape.strokeWidth = max(1f, thickness)
                    shape.strokeJoin = Paint.Join.ROUND
                    shape.color = colour(outline)
                    c.drawPath(path, shape)
                    i += 5 + 2 * count
                }
                OP_CIRCLE -> {
                    val fillColour = ops[i + 1]
                    val outline = ops[i + 2]
                    val thickness = f(ops[i + 3])
                    val cx = f(ops[i + 4]) + 0.5f
                    val cy = f(ops[i + 5]) + 0.5f
                    val r = f(ops[i + 6])
                    if (fillColour >= 0) {
                        shape.style = Paint.Style.FILL
                        shape.color = colour(fillColour)
                        c.drawCircle(cx, cy, r, shape)
                    }
                    shape.style = Paint.Style.STROKE
                    shape.strokeWidth = max(1f, thickness)
                    shape.color = colour(outline)
                    c.drawCircle(cx, cy, r, shape)
                    i += 7
                }
                OP_TEXT -> {
                    val x = ops[i + 1].toFloat()
                    var y = ops[i + 2].toFloat()
                    val fontType = ops[i + 3]
                    val size = ops[i + 4]
                    val align = ops[i + 5]
                    val len = ops[i + 7]
                    val bytes = ByteArray(len)
                    for (k in 0 until len) {
                        bytes[k] = (ops[i + 8 + (k shr 2)] ushr ((k and 3) * 8)).toByte()
                    }
                    val s = String(bytes, Charsets.UTF_8)
                    text.color = colour(ops[i + 6])
                    text.textSize = size.toFloat()
                    text.typeface = if (fontType == FONT_FIXED) fixedFont else variableFont
                    text.textAlign = when {
                        align and ALIGN_HCENTRE != 0 -> Paint.Align.CENTER
                        align and ALIGN_HRIGHT != 0 -> Paint.Align.RIGHT
                        else -> Paint.Align.LEFT
                    }
                    if (align and ALIGN_VCENTRE != 0) {
                        val fm = text.fontMetrics
                        y -= (fm.ascent + fm.descent) / 2f
                    }
                    c.drawText(s, x, y, text)
                    i += 8 + (len + 3) / 4
                }
                OP_CLIP -> {
                    if (clipSave >= 0) c.restoreToCount(clipSave)
                    clipSave = c.save()
                    val x = ops[i + 1].toFloat()
                    val y = ops[i + 2].toFloat()
                    c.clipRect(x, y, x + ops[i + 3], y + ops[i + 4])
                    i += 5
                }
                OP_UNCLIP -> {
                    if (clipSave >= 0) c.restoreToCount(clipSave)
                    clipSave = -1
                    i += 1
                }
                OP_BLIT_SAVE -> {
                    val id = ops[i + 1]
                    saveBlitter(bmp, id, ops[i + 2], ops[i + 3], ops[i + 4] + originX, ops[i + 5] + originY)
                    i += 6
                }
                OP_BLIT_LOAD -> {
                    blitters[ops[i + 1]]?.let { b ->
                        // Drawn in bitmap space, ignoring the puzzle translation.
                        c.save()
                        c.translate(-originX.toFloat(), -originY.toFloat())
                        c.drawBitmap(b.bitmap, b.srcX.toFloat(), b.srcY.toFloat(), blit)
                        c.restore()
                    }
                    i += 4
                }
                OP_BLIT_FREE -> {
                    blitters.remove(ops[i + 1])?.bitmap?.recycle()
                    i += 2
                }
                else -> {
                    // Unknown opcode: the stream can't be parsed any further.
                    i = n
                }
            }
        }
        c.restoreToCount(base)
    }

    private fun saveBlitter(bmp: Bitmap, id: Int, w: Int, h: Int, x: Int, y: Int) {
        blitters.remove(id)?.bitmap?.recycle()
        val left = x.coerceIn(0, bmp.width)
        val top = y.coerceIn(0, bmp.height)
        val right = (x + w).coerceIn(0, bmp.width)
        val bottom = (y + h).coerceIn(0, bmp.height)
        if (right <= left || bottom <= top) return
        blitters[id] = Blitter(Bitmap.createBitmap(bmp, left, top, right - left, bottom - top), left, top)
    }

    private fun f(bits: Int): Float = Float.fromBits(bits)

    private companion object {
        const val OP_RECT = 1
        const val OP_LINE = 2
        const val OP_POLY = 3
        const val OP_CIRCLE = 4
        const val OP_TEXT = 5
        const val OP_CLIP = 6
        const val OP_UNCLIP = 7
        const val OP_BLIT_SAVE = 8
        const val OP_BLIT_LOAD = 9
        const val OP_BLIT_FREE = 10

        const val FONT_FIXED = 0
        const val ALIGN_VCENTRE = 0x100
        const val ALIGN_HCENTRE = 0x001
        const val ALIGN_HRIGHT = 0x002
    }
}
