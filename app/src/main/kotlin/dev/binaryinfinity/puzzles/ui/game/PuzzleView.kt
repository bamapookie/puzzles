package dev.binaryinfinity.puzzles.ui.game

import android.annotation.SuppressLint
import android.content.ComponentCallbacks2
import android.content.Context
import android.content.res.Configuration
import android.graphics.Bitmap
import android.graphics.Canvas
import android.graphics.Paint
import android.graphics.Rect
import android.graphics.RectF
import android.os.Handler
import android.os.Looper
import android.os.SystemClock
import android.view.Choreographer
import android.view.HapticFeedbackConstants
import android.view.KeyEvent
import android.view.MotionEvent
import android.view.ScaleGestureDetector
import android.view.View
import android.view.ViewConfiguration
import android.view.accessibility.AccessibilityManager
import androidx.core.view.ViewCompat
import dev.binaryinfinity.puzzles.data.MinimapMode
import dev.binaryinfinity.puzzles.engine.BoardDescription
import dev.binaryinfinity.puzzles.engine.BoardItem
import dev.binaryinfinity.puzzles.engine.EngineEvents
import dev.binaryinfinity.puzzles.engine.GameEngine
import dev.binaryinfinity.puzzles.engine.Keys
import dev.binaryinfinity.puzzles.ui.theme.BasePalette
import dev.binaryinfinity.puzzles.ui.theme.Themes
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.min
import kotlin.math.roundToInt

/**
 * Displays a puzzle and turns touches into puzzle input.
 *
 * The puzzle is laid out at `fit size x zoom`, and only the part inside
 * the view is drawn, into a view-sized bitmap. One finger plays; two
 * fingers pan and pinch-zoom.
 *
 * The view fills the screen, behind the buttons and the system bars. The
 * part of it that nothing covers is the clear area ([setClearInsets]): the
 * puzzle is fitted to and centred in that, and when it is zoomed beyond it,
 * an edge of the board can be dragged no further into the clear area than
 * one row.
 */
@SuppressLint("ViewConstructor")
class PuzzleView(context: Context) : View(context) {

    interface Listener {
        /** Something about the game changed: undo state, status text, completion. */
        fun onEngineEvents(events: Int)
        fun onZoomChanged(zoom: Float, canZoom: Boolean) {}
    }

    var listener: Listener? = null

    /** When true a plain tap sends the secondary (right) button and a long press the primary. */
    var swapButtons = false

    var longPressMillis: Long = ViewConfiguration.getLongPressTimeout().toLong()

    /**
     * A value held ready (the key that enters it), or 0. While there is one,
     * a touch on the board selects the square and enters the value: a tap
     * as the value itself, a long press as a pencil mark, whatever
     * [swapButtons] says.
     */
    var armedKey = 0
        set(value) {
            if (field != value) {
                field = value
                val e = liveEngine() ?: return
                if (puzzleW > 0 && e.key(-1, -1, holdEvent()) == Keys.RESULT_SOME_EFFECT) {
                    flush()
                    minimapChanged()
                }
            }
        }

    /** What tells the engine of [armedKey], so that it rings the squares that hold the value. */
    private fun holdEvent() = Keys.APP_HOLD + (if (armedKey in 1..0xFF) armedKey else 0)

    /**
     * When true the puzzle answers [Keys.TAP] (Guess: a tap holds a colour
     * ready or puts the one held into a hole), and a plain tap is sent as
     * that instead of a button's press and release.
     */
    var sendsTaps = false
        set(value) {
            if (field != value) {
                field = value
                if (announceTaps()) flush()
            }
        }

    /**
     * When true every puzzle is sent [Keys.APP_EXTRAS_ON], which asks for
     * what only the app shows: endings slowed down enough to be seen (the
     * engine's mid-end does that for all of them), moves shown happening
     * (Flood, Same Game), and more drawn round the board than the board
     * itself (Net: the rows of a wrapping grid again, faded). The board
     * is still what is fitted to the screen and what dragging stops at;
     * the rest shows wherever there is room.
     */
    var showsExtras = true
        set(value) {
            if (field != value) {
                field = value
                relayout(resetPan = false)
            }
        }

    /** How far what the puzzle draws reaches beyond the board on every side, in pixels. */
    private var overdraw = 0

    /**
     * Sizes the puzzle so that its board fits [wantW] by [wantH], and
     * returns the board's width, height and tile size. With extras the
     * puzzle draws on a larger area, [overdraw] more on each side: it is
     * asked its size without them, then with, to learn how many tiles
     * they add, and then given room for those at the board's tile size.
     */
    private fun sizeBoard(e: GameEngine, wantW: Int, wantH: Int): IntArray {
        overdraw = 0
        if (!showsExtras) return e.size(wantW, wantH)
        e.key(-1, -1, Keys.APP_EXTRAS_OFF)
        val board = e.size(wantW, wantH)
        if (e.key(-1, -1, Keys.APP_EXTRAS_ON) != Keys.RESULT_SOME_EFFECT) return board
        val all = e.size(wantW, wantH)
        // What it adds may take no room at all, as a move shown happening.
        if (all.contentEquals(board)) return board
        val tile = board[2]
        val rows = if (tile > 0 && all[2] > 0) {
            ((all[0].toFloat() / all[2] - board[0].toFloat() / tile) / 2).roundToInt()
        } else {
            0
        }
        if (rows > 0) {
            val grown = e.size(board[0] + 2 * rows * tile, board[1] + 2 * rows * tile)
            if (grown[2] == tile) {
                overdraw = (grown[0] - board[0]) / 2
                return board
            }
        }
        // It did not come out as expected: do without.
        e.key(-1, -1, Keys.APP_EXTRAS_OFF)
        return e.size(wantW, wantH)
    }

    /**
     * Tells the puzzle that taps are coming, so that it shows what only
     * they can use. It forgets with each new game, and is told again; a
     * tap off the board does nothing else. Returns whether it drew.
     */
    private fun announceTaps(): Boolean {
        val e = liveEngine() ?: return false
        if (!sendsTaps || puzzleW <= 0) return false
        e.key(-1, -1, Keys.TAP)
        return true
    }

    /**
     * What the engine draws in place of text: [Keys.GLYPH_DOTS],
     * [Keys.GLYPH_ICONS], both or neither (see [Keys.APP_GLYPHS]).
     */
    var glyphs = 0
        set(value) {
            if (field != value) {
                field = value
                val e = liveEngine() ?: return
                if (puzzleW > 0 && e.key(-1, -1, Keys.APP_GLYPHS + value) == Keys.RESULT_SOME_EFFECT) {
                    flush()
                    minimapChanged()
                }
            }
        }

    /** When the minimap is shown, for a board zoomed beyond the screen. */
    var minimapMode = MinimapMode.WhileMoving
        set(value) {
            if (field != value) {
                field = value
                minimapChanged()
            }
        }

    /** The colour of the frame the minimap draws round the part on screen. */
    var minimapAccent = 0xFF3F51B5.toInt()

    /**
     * Where the minimap has been dragged to: its centre, as fractions of
     * the view's width and height. Negative until it has been dragged,
     * and it is then in the top corner.
     */
    var minimapPlaceX = -1f
    var minimapPlaceY = -1f

    /** Told where the minimap was left when a drag of it ends. */
    var onMinimapPlaced: ((Float, Float) -> Unit)? = null
    var hapticsEnabled = true

    private var engine: GameEngine? = null
    private var theme: BasePalette? = null
    private val replayer = DrawReplayer()
    private var background = Palette.DARK_BACKGROUND

    /**
     * What shows round the puzzle. Where the puzzle draws past its board
     * (a wrapping Net's rows again) that is the theme's colour for beyond
     * the playing surface, which those rows are faded towards.
     */
    private fun surround(): Int = theme?.takeIf { overdraw > 0 }?.let { Themes.outside(it) } ?: background

    // Layout state, all in pixels.
    private var puzzleW = 0
    private var puzzleH = 0
    private var tileSize = 0
    private var fitTileSize = 0
    private var originX = 0
    private var originY = 0
    var zoom = 1f
        private set
    private var maxZoom = 1f
    private val padding = (8 * resources.displayMetrics.density).roundToInt()
    private val maxTilePx = 72 * resources.displayMetrics.density

    // How far the buttons and system bars reach in from each edge.
    private var clearLeft = 0
    private var clearTop = 0
    private var clearRight = 0
    private var clearBottom = 0
    private val clearW get() = max(1, width - clearLeft - clearRight)
    private val clearH get() = max(1, height - clearTop - clearBottom)

    /** Says how much of each edge of the view is covered by buttons or system bars. */
    fun setClearInsets(left: Int, top: Int, right: Int, bottom: Int) {
        if (left == clearLeft && top == clearTop && right == clearRight && bottom == clearBottom) return
        clearLeft = left
        clearTop = top
        clearRight = right
        clearBottom = bottom
        relayout(resetPan = zoom == 1f, focusX = clearLeft + clearW / 2f, focusY = clearTop + clearH / 2f)
    }

    private val handler = Handler(Looper.getMainLooper())
    private val touchSlop = ViewConfiguration.get(context).scaledTouchSlop

    // --- Screen readers --------------------------------------------------

    /** The puzzle's name, for a screen reader. */
    var boardName = "Puzzle"
        set(value) {
            field = value
            contentDescription = value
        }

    /** The status line, which the one node of a puzzle that does not describe its board reads too. */
    var statusText = ""

    private val accessibilityManager =
        context.getSystemService(Context.ACCESSIBILITY_SERVICE) as AccessibilityManager

    /** Whether the board as the screen reader has it is out of date. */
    private var boardStale = true
    private var boardRefreshQueued = false

    /** The game has been finished and the reader has not been told. */
    private var solvedUnsaid = false

    private val boardAccess = BoardAccessibility(
        this,
        object : BoardAccessibility.Host {
            override fun describeBoard(): BoardDescription? {
                boardStale = false
                val e = liveEngine() ?: return null
                if (puzzleW <= 0 || width <= 0 || height <= 0) return null
                return e.describe(puzzleX(0f), puzzleY(0f), width, height)
            }

            override fun boardIsStale() = boardStale

            override fun toView(x: Int, y: Int, width: Int, height: Int): Rect {
                val left = x + originX - overdraw
                val top = y + originY - overdraw
                return Rect(left, top, left + width, top + height)
            }

            override fun toPuzzleX(x: Float) = puzzleX(x)
            override fun toPuzzleY(y: Float) = puzzleY(y)

            override fun boardBounds(): Rect {
                val r = Rect(originX, originY, originX + puzzleW, originY + puzzleH)
                if (!r.intersect(0, 0, width, height)) r.set(0, 0, max(1, width), max(1, height))
                return r
            }

            override fun touch(item: BoardItem, long: Boolean) {
                val e = liveEngine() ?: return
                val x = item.centreX
                val y = item.centreY
                if (!long && sendsTaps) {
                    e.key(x, y, Keys.TAP)
                } else {
                    // As a finger's tap and long press are sent.
                    val swapped = swapButtons && armedKey == 0
                    val button = if (long != swapped) Keys.RIGHT_BUTTON else Keys.LEFT_BUTTON
                    clearSelection(e)
                    e.key(x, y, button)
                    e.key(x, y, button + Keys.RELEASE_OFFSET)
                    if (armedKey != 0) e.key(0, 0, armedKey)
                }
                flush()
                boardChanged()
            }

            override fun perform(item: BoardItem, events: IntArray) {
                val e = liveEngine() ?: return
                for (i in 0 until events.size / 3) e.key(events[3 * i], events[3 * i + 1], events[3 * i + 2])
                flush()
                boardChanged()
            }

            override fun reveal(item: BoardItem) {
                // Not from inside the reader's own call.
                handler.post { this@PuzzleView.reveal(item.x, item.y, item.width, item.height) }
            }

            override fun wholeBoardText(): String =
                if (statusText.isEmpty()) "$boardName board" else "$boardName board. $statusText"

            override fun boardAsText(): String? = liveEngine()?.takeIf { it.canFormatAsText }?.text()
        },
    )

    init {
        ViewCompat.setAccessibilityDelegate(this, boardAccess)
    }

    private val refreshBoard = Runnable {
        boardRefreshQueued = false
        if (accessibilityManager.isEnabled && liveEngine() != null) {
            boardAccess.refresh()
            val changed = boardAccess.takeChanges()
            val said = ArrayList<String>()
            when {
                changed.isEmpty() -> {}
                changed.size <= MOST_READ_OUT -> changed.mapTo(said) { it.text }
                else -> said += "${changed.size} squares changed"
            }
            if (solvedUnsaid) said += "Solved"
            solvedUnsaid = false
            if (said.isNotEmpty()) announceForAccessibility(said.joinToString(". "))
        }
    }

    /**
     * What the board shows may have changed, or where it is on the screen:
     * the screen reader is given it afresh, shortly, and told what is
     * different. Nothing is done if no accessibility service is running.
     */
    private fun boardChanged() {
        boardStale = true
        if (boardRefreshQueued || !accessibilityManager.isEnabled) return
        boardRefreshQueued = true
        handler.postDelayed(refreshBoard, BOARD_REFRESH_MS)
    }

    override fun dispatchHoverEvent(event: MotionEvent): Boolean {
        return boardAccess.dispatchHoverEvent(event) || super.dispatchHoverEvent(event)
    }

    // --- Engine binding -------------------------------------------------

    fun bind(newEngine: GameEngine?, newTheme: BasePalette) {
        val changed = newEngine !== engine || newTheme != theme
        engine = newEngine
        theme = newTheme
        if (!changed) return
        cancelTouch()
        boardAccess.clear()
        boardStale = true
        solvedUnsaid = false
        zoom = 1f
        minimap?.recycle()
        minimap = null
        minimapStale = true
        if (newEngine != null && !newEngine.isClosed) {
            replayer.palette = Palette.resolve(newEngine, newTheme)
            background = replayer.palette.firstOrNull() ?: Palette.DARK_BACKGROUND
        }
        relayout(resetPan = true)
    }

    /** Re-reads colours and redraws, e.g. after preferences changed. */
    fun refresh() {
        val e = liveEngine() ?: return
        replayer.palette = Palette.resolve(e, theme ?: return)
        background = replayer.palette.firstOrNull() ?: background
        relayout(resetPan = false)
    }

    private fun liveEngine(): GameEngine? = engine?.takeIf { !it.isClosed }

    // --- Layout / zoom --------------------------------------------------

    override fun onSizeChanged(w: Int, h: Int, oldw: Int, oldh: Int) {
        super.onSizeChanged(w, h, oldw, oldh)
        relayout(resetPan = true)
    }

    private fun relayout(
        resetPan: Boolean,
        focusX: Float = clearLeft + clearW / 2f,
        focusY: Float = clearTop + clearH / 2f,
    ) {
        val e = liveEngine()
        if (width <= 0 || height <= 0) return
        replayer.resize(width, height)
        if (e == null) {
            replayer.clear(surround())
            invalidate()
            return
        }
        val availW = max(1, clearW - 2 * padding)
        val availH = max(1, clearH - 2 * padding)

        // Keep the point under the focus fixed while the size changes.
        val relX = if (puzzleW > 0) (focusX - originX) / puzzleW else 0.5f
        val relY = if (puzzleH > 0) (focusY - originY) / puzzleH else 0.5f

        // Before anything is drawn; nothing happens if it is so already.
        e.key(-1, -1, Keys.APP_GLYPHS + glyphs)
        e.key(-1, -1, holdEvent())
        val s = sizeBoard(e, (availW * zoom).roundToInt(), (availH * zoom).roundToInt())
        puzzleW = s[0]
        puzzleH = s[1]
        tileSize = s[2]
        if (zoom == 1f) {
            fitTileSize = max(1, tileSize)
            maxZoom = max(1f, min(MAX_ZOOM, maxTilePx / fitTileSize))
        }
        if (resetPan) {
            originX = clearLeft + (clearW - puzzleW) / 2
            originY = clearTop + (clearH - puzzleH) / 2
        } else {
            originX = (focusX - relX * puzzleW).roundToInt()
            originY = (focusY - relY * puzzleH).roundToInt()
        }
        clampOrigin()
        announceTaps()
        redrawAll()
        moved()
        listener?.onZoomChanged(zoom, maxZoom > 1.01f)
    }

    /**
     * A board that fits in the clear area sits in the middle of it. A larger
     * one can be dragged until an edge is one row inside the clear area, so
     * that the edge can be seen to be the edge, and no further.
     */
    private fun clampOrigin() {
        val border = max(padding, tileSize)
        originX = if (puzzleW + 2 * padding <= clearW) {
            clearLeft + (clearW - puzzleW) / 2
        } else {
            originX.coerceIn(width - clearRight - puzzleW - border, clearLeft + border)
        }
        originY = if (puzzleH + 2 * padding <= clearH) {
            clearTop + (clearH - puzzleH) / 2
        } else {
            originY.coerceIn(height - clearBottom - puzzleH - border, clearTop + border)
        }
    }

    private fun redrawAll() {
        val e = liveEngine() ?: return
        replayer.originX = originX - overdraw
        replayer.originY = originY - overdraw
        e.setViewport(overdraw - originX, overdraw - originY, width, height, true)
        // Anything queued was for the old viewport. It is about to be
        // painted over, but replay it so blitter bookkeeping stays right.
        e.takeDraw()?.let { replayer.replay(it) }
        replayer.clear(surround())
        e.redraw(true)
        flush()
    }

    private fun panBy(dx: Int, dy: Int) {
        val ox = originX
        val oy = originY
        originX += dx
        originY += dy
        clampOrigin()
        if (ox != originX || oy != originY) {
            redrawAll()
            moved()
        }
    }

    fun resetZoom() {
        if (zoom != 1f) {
            zoom = 1f
            relayout(resetPan = true)
        }
    }

    fun zoomBy(
        factor: Float,
        focusX: Float = clearLeft + clearW / 2f,
        focusY: Float = clearTop + clearH / 2f,
    ) {
        val target = (zoom * factor).coerceIn(1f, maxZoom)
        if (abs(target - zoom) < 0.001f) return
        zoom = target
        relayout(resetPan = zoom == 1f, focusX = focusX, focusY = focusY)
    }

    /** Scrolls so the keyboard cursor stays on screen when zoomed in. */
    private fun followCursor() {
        if (zoom <= 1f) return
        val c = liveEngine()?.cursor() ?: return
        reveal(c[0], c[1], c[2], c[3])
    }

    /** Pans so that a rectangle of the puzzle is in the clear area, a row in from its edges. */
    private fun reveal(x: Int, y: Int, w: Int, h: Int) {
        if (zoom <= 1f) return
        val left = x + originX - overdraw
        val top = y + originY - overdraw
        val right = left + w
        val bottom = top + h
        val margin = tileSize
        var dx = 0
        var dy = 0
        val minX = clearLeft + margin
        val maxX = width - clearRight - margin
        val minY = clearTop + margin
        val maxY = height - clearBottom - margin
        if (left < minX) dx = minX - left else if (right > maxX) dx = maxX - right
        if (top < minY) dy = minY - top else if (bottom > maxY) dy = maxY - bottom
        if (dx != 0 || dy != 0) panBy(dx, dy)
    }

    // --- Drawing --------------------------------------------------------

    /** Applies pending native drawing and reports pending events. */
    fun flush() {
        val e = liveEngine() ?: return
        e.takeDraw()?.let {
            replayer.replay(it)
            invalidate()
            boardChanged()
        }
        val events = e.takeEvents()
        if (events and EngineEvents.COMPLETED != 0 && e.completion() > 0) solvedUnsaid = true
        if (events and EngineEvents.TIMER_ON != 0) startTimer()
        if (events and EngineEvents.TIMER_OFF != 0) stopTimer()
        if (events and EngineEvents.STATE_CHANGED != 0) {
            minimapChanged()
            // A new game has forgotten about the extras, and is the size
            // it is without them.
            if (showsExtras && e.key(-1, -1, Keys.APP_EXTRAS_ON) == Keys.RESULT_SOME_EFFECT) {
                relayout(resetPan = false)
            }
            // And about taps.
            if (announceTaps()) {
                e.takeDraw()?.let {
                    replayer.replay(it)
                    invalidate()
                }
            }
        }
        if (events and (EngineEvents.DRAWN.inv()) != 0) listener?.onEngineEvents(events)
    }

    override fun onDraw(canvas: Canvas) {
        val b = replayer.bitmap
        if (b == null || b.isRecycled) {
            canvas.drawColor(surround())
        } else {
            canvas.drawBitmap(b, 0f, 0f, null)
        }
        drawMinimap(canvas)
    }

    // --- Minimap --------------------------------------------------------

    private var minimap: Bitmap? = null
    private var minimapStale = true
    private var minimapPending = false
    private var lastMoved = 0L
    private val minimapPaint = Paint(Paint.ANTI_ALIAS_FLAG or Paint.FILTER_BITMAP_FLAG)
    private val minimapMaxPx = 112 * resources.displayMetrics.density
    private val minimapRect = RectF()

    /** Whether the board reaches beyond the clear area, so that a map of it is of any use. */
    private val boardOverflows get() = puzzleW + 2 * padding > clearW || puzzleH + 2 * padding > clearH

    private fun minimapShowing(): Boolean {
        if (!boardOverflows || liveEngine() == null) return false
        return when (minimapMode) {
            MinimapMode.Always -> true
            MinimapMode.Never -> false
            MinimapMode.WhileMoving ->
                touchMode == TouchMode.Gesture || touchMode == TouchMode.Map ||
                    SystemClock.uptimeMillis() - lastMoved < MINIMAP_LINGER_MS
        }
    }

    // Put away by a touch on it: for a while (one tap), or until the
    // board next moves (two).
    private var minimapAwayUntil = 0L
    private var minimapAwayTillMoved = false

    /** Whether the minimap should be on screen now; it slides to and from there. */
    private fun minimapWanted() =
        minimapShowing() && !minimapAwayTillMoved && SystemClock.uptimeMillis() >= minimapAwayUntil

    /** How far the minimap has slid in: 0 is off the screen, 1 is in place. */
    private var minimapShown = 0f
    private var minimapSlidAt = 0L

    private val hideMinimap = Runnable { invalidate() }

    // One tap on the minimap, once it is clear that no second is coming.
    private var minimapTapWaiting = false
    private val minimapTapped = Runnable {
        minimapTapWaiting = false
        minimapAwayUntil = SystemClock.uptimeMillis() + MINIMAP_AWAY_MS
        handler.postDelayed(hideMinimap, MINIMAP_AWAY_MS + 20)
        invalidate()
    }

    /** A finger has come up from the minimap without having dragged it. */
    private fun minimapTouched() {
        if (minimapMode == MinimapMode.Always && !minimapTapWaiting) {
            minimapTapWaiting = true
            handler.postDelayed(minimapTapped, ViewConfiguration.getDoubleTapTimeout().toLong())
        } else {
            // The second of two taps (or any tap on a map that is only
            // passing): away until the board moves again.
            handler.removeCallbacks(minimapTapped)
            minimapTapWaiting = false
            minimapAwayTillMoved = true
            invalidate()
        }
    }

    /** Where the minimap is drawn when it is in place. */
    private fun placeMinimap(picture: Bitmap) {
        val margin = padding.toFloat()
        val w = picture.width.toFloat()
        val h = picture.height.toFloat()
        val minLeft = clearLeft + margin
        val minTop = clearTop + margin
        val maxLeft = max(minLeft, width - clearRight - margin - w)
        val maxTop = max(minTop, height - clearBottom - margin - h)
        val left: Float
        val top: Float
        if (minimapPlaceX < 0f || minimapPlaceY < 0f) {
            left = maxLeft
            top = minTop
        } else {
            left = (minimapPlaceX * width - w / 2).coerceIn(minLeft, maxLeft)
            top = (minimapPlaceY * height - h / 2).coerceIn(minTop, maxTop)
        }
        minimapRect.set(left, top, left + w, top + h)
    }

    /** Whether a touch at this point is on the minimap, there to be touched. */
    private fun onMinimap(x: Float, y: Float): Boolean {
        val picture = minimap ?: return false
        if (minimapShown < 1f || !minimapWanted() || picture.isRecycled) return false
        placeMinimap(picture)
        return minimapRect.contains(x, y)
    }

    /** The board has been dragged or zoomed. */
    private fun moved() {
        lastMoved = SystemClock.uptimeMillis()
        minimapAwayTillMoved = false
        minimapAwayUntil = 0L
        if (minimapMode == MinimapMode.WhileMoving) {
            handler.removeCallbacks(hideMinimap)
            handler.postDelayed(hideMinimap, MINIMAP_LINGER_MS + 20)
        }
        if (minimapShowing() && (minimap == null || minimapStale)) scheduleMinimap()
        boardChanged()
        invalidate()
    }

    /**
     * A drag or pinch of the board, or a touch on the minimap, has ended:
     * the minimap lingers from now, however long the fingers were still.
     */
    private fun gestureEnded() {
        if (minimapMode != MinimapMode.WhileMoving) return
        lastMoved = SystemClock.uptimeMillis()
        handler.removeCallbacks(hideMinimap)
        handler.postDelayed(hideMinimap, MINIMAP_LINGER_MS + 20)
        invalidate()
    }

    /** The picture in the minimap is out of date. */
    private fun minimapChanged() {
        minimapStale = true
        if (minimapShowing()) scheduleMinimap()
        invalidate()
    }

    private val renderMinimap = Runnable {
        minimapPending = false
        val e = liveEngine()
        if (e != null && minimapStale && minimapShowing() && puzzleW > 0 && puzzleH > 0) {
            // A copy of the game draws the whole board small, so the game in
            // play is left alone, at its own size and in mid-animation.
            val scale = minimapMaxPx / max(puzzleW, puzzleH)
            val w = max(1, (puzzleW * scale).roundToInt())
            val h = max(1, (puzzleH * scale).roundToInt())
            val picture = runCatching {
                GameEngine.load(e.serialise(), e.savePrefs()).use { copy ->
                    val small = DrawReplayer()
                    small.palette = replayer.palette
                    val size = copy.size(w, h)
                    small.resize(w, h)
                    small.originX = (w - size[0]) / 2
                    small.originY = (h - size[1]) / 2
                    small.clear(background)
                    copy.setViewport(0, 0, size[0], size[1], false)
                    if (sendsTaps) copy.key(-1, -1, Keys.TAP)
                    if (glyphs != 0) copy.key(-1, -1, Keys.APP_GLYPHS + glyphs)
                    copy.takeDraw()
                    copy.redraw(true)
                    copy.takeDraw()?.let { small.replay(it) }
                    small.bitmap
                }
            }.getOrNull()
            if (picture != null) {
                minimap?.recycle()
                minimap = picture
                minimapStale = false
                invalidate()
            }
        }
    }

    private fun scheduleMinimap() {
        if (minimapPending) return
        minimapPending = true
        handler.postDelayed(renderMinimap, MINIMAP_REFRESH_MS)
    }

    /**
     * The whole board, small, with a frame round the part of it that is
     * on screen: in the top corner of the clear area, or wherever it has
     * been dragged to. It comes and goes by sliding over the nearest
     * edge of the screen (a side, when a side is as near as any).
     */
    private fun drawMinimap(canvas: Canvas) {
        val wanted = minimapWanted()
        val picture = minimap
        if (picture == null || picture.isRecycled) {
            if (wanted) scheduleMinimap()
            minimapShown = 0f
            return
        }
        val now = SystemClock.uptimeMillis()
        val step = (now - minimapSlidAt).coerceIn(0L, 32L).toFloat() / MINIMAP_SLIDE_MS
        minimapSlidAt = now
        minimapShown = if (wanted) min(1f, minimapShown + step) else max(0f, minimapShown - step)
        if (minimapShown != (if (wanted) 1f else 0f)) postInvalidateOnAnimation()
        if (minimapShown <= 0f) return

        placeMinimap(picture)
        val r = minimapRect
        val away = (1f - minimapShown) * (1f - minimapShown)
        if (away > 0f) {
            val toLeft = r.left
            val toRight = width - r.right
            val toTop = r.top
            val toBottom = height - r.bottom
            val nearest = min(min(toLeft, toRight), min(toTop, toBottom))
            when (nearest) {
                toLeft -> r.offset(-away * r.right, 0f)
                toRight -> r.offset(away * (width - r.left), 0f)
                toTop -> r.offset(0f, -away * r.bottom)
                else -> r.offset(0f, away * (height - r.top))
            }
        }
        val line = max(1f, resources.displayMetrics.density)

        minimapPaint.style = Paint.Style.FILL
        minimapPaint.alpha = 215
        canvas.drawBitmap(picture, r.left, r.top, minimapPaint)
        minimapPaint.alpha = 255

        minimapPaint.style = Paint.Style.STROKE
        minimapPaint.strokeWidth = line
        minimapPaint.color = if (theme?.dark == true) 0x99FFFFFF.toInt() else 0x99000000.toInt()
        canvas.drawRect(r, minimapPaint)

        // The part of the board inside the clear area.
        val sx = picture.width.toFloat() / puzzleW
        val sy = picture.height.toFloat() / puzzleH
        val vl = ((clearLeft - originX) * sx).coerceIn(0f, picture.width.toFloat())
        val vt = ((clearTop - originY) * sy).coerceIn(0f, picture.height.toFloat())
        val vr = ((width - clearRight - originX) * sx).coerceIn(0f, picture.width.toFloat())
        val vb = ((height - clearBottom - originY) * sy).coerceIn(0f, picture.height.toFloat())
        minimapPaint.strokeWidth = 2 * line
        minimapPaint.color = minimapAccent
        canvas.drawRect(r.left + vl, r.top + vt, r.left + vr, r.top + vb, minimapPaint)
    }

    // --- Animation timer ------------------------------------------------

    private var timerRunning = false
    private val frameCallback = object : Choreographer.FrameCallback {
        override fun doFrame(frameTimeNanos: Long) {
            if (!timerRunning) return
            val e = liveEngine()
            if (e == null) {
                timerRunning = false
                return
            }
            e.timerTick()
            flush()
            if (timerRunning) Choreographer.getInstance().postFrameCallback(this)
        }
    }

    private fun startTimer() {
        if (timerRunning || !isAttachedToWindow) return
        timerRunning = true
        Choreographer.getInstance().postFrameCallback(frameCallback)
    }

    private fun stopTimer() {
        timerRunning = false
        Choreographer.getInstance().removeFrameCallback(frameCallback)
    }

    /**
     * Lets go of the minimap's picture when the app leaves the screen.
     * The board's own picture stays: the puzzle only draws what changed,
     * and the app should come back exactly as it was left.
     */
    private val memoryCallbacks = object : ComponentCallbacks2 {
        override fun onTrimMemory(level: Int) {
            if (level < ComponentCallbacks2.TRIM_MEMORY_UI_HIDDEN) return
            minimap?.recycle()
            minimap = null
            minimapStale = true
        }

        override fun onConfigurationChanged(newConfig: Configuration) = Unit

        @Deprecated("Deprecated in Java")
        override fun onLowMemory() = Unit
    }

    override fun onAttachedToWindow() {
        super.onAttachedToWindow()
        context.registerComponentCallbacks(memoryCallbacks)
        resumeTimer()
    }

    override fun onWindowVisibilityChanged(visibility: Int) {
        super.onWindowVisibilityChanged(visibility)
        // The picture may have been let go while the app was away.
        if (visibility == VISIBLE && minimap == null && minimapShowing()) scheduleMinimap()
    }

    override fun onDetachedFromWindow() {
        context.unregisterComponentCallbacks(memoryCallbacks)
        stopTimer()
        cancelTouch()
        super.onDetachedFromWindow()
    }

    /** Stops animation callbacks while the app is in the background. */
    fun pauseTimer() = stopTimer()

    fun resumeTimer() {
        val e = liveEngine() ?: return
        if (e.timerActive) {
            e.resetTimerBaseline()
            startTimer()
        }
    }

    // --- Input ----------------------------------------------------------

    /** Sends a key (from the on-screen controls or a keyboard) to the game. */
    fun sendKey(button: Int) {
        val e = liveEngine() ?: return
        e.key(0, 0, button)
        flush()
        if (button in Keys.CURSOR_UP..Keys.CURSOR_SELECT2 || button and Keys.MOD_NUM_KEYPAD != 0) followCursor()
    }

    /** [Map] is a finger on the minimap: a tap puts it away, a drag moves it. */
    private enum class TouchMode { Idle, Pending, Dragging, Gesture, Map }

    private var minimapDragged = false
    private var minimapGrabX = 0f
    private var minimapGrabY = 0f

    private var touchMode = TouchMode.Idle
    private var downX = 0f
    private var downY = 0f
    private var activeButton = 0
    private var lastFocusX = 0f
    private var lastFocusY = 0f

    private val longPress = Runnable {
        if (touchMode == TouchMode.Pending) {
            if (hapticsEnabled) performHapticFeedback(HapticFeedbackConstants.LONG_PRESS)
            beginDrag(if (swapButtons && armedKey == 0) Keys.LEFT_BUTTON else Keys.RIGHT_BUTTON)
        }
    }

    private val scaleDetector = ScaleGestureDetector(
        context,
        object : ScaleGestureDetector.SimpleOnScaleGestureListener() {
            override fun onScale(detector: ScaleGestureDetector): Boolean {
                if (touchMode != TouchMode.Gesture) return false
                val factor = detector.scaleFactor
                // Ignore jitter so that a two-finger pan doesn't wobble the zoom.
                if (abs(factor - 1f) < 0.01f) return false
                zoomBy(factor, detector.focusX, detector.focusY)
                return true
            }
        },
    ).apply { isQuickScaleEnabled = false }

    private fun puzzleX(x: Float) = x.roundToInt() - originX + overdraw
    private fun puzzleY(y: Float) = y.roundToInt() - originY + overdraw

    /**
     * Before a touch that is to put the held value down: lets go of whatever
     * square was selected, with a click far off the board. A click on the
     * board means different things by what is selected already (a second
     * one on a square turns it to pencil marks, or lets it go), and the
     * touch must mean the same every time.
     */
    private fun clearSelection(e: GameEngine) {
        if (armedKey == 0) return
        e.key(OFF_BOARD, OFF_BOARD, Keys.LEFT_BUTTON)
        e.key(OFF_BOARD, OFF_BOARD, Keys.LEFT_BUTTON + Keys.RELEASE_OFFSET)
    }

    private fun beginDrag(button: Int) {
        val e = liveEngine() ?: return
        activeButton = button
        touchMode = TouchMode.Dragging
        clearSelection(e)
        e.key(puzzleX(downX), puzzleY(downY), button)
        flush()
    }

    private fun cancelTouch() {
        handler.removeCallbacks(longPress)
        if (touchMode == TouchMode.Dragging) {
            // Release where the press started so that most games treat it as harmless.
            liveEngine()?.let {
                it.key(puzzleX(downX), puzzleY(downY), activeButton + Keys.RELEASE_OFFSET)
                flush()
            }
        }
        val wasMoving = touchMode == TouchMode.Gesture || touchMode == TouchMode.Map
        touchMode = TouchMode.Idle
        if (wasMoving) gestureEnded()
    }

    @SuppressLint("ClickableViewAccessibility")
    override fun onTouchEvent(event: MotionEvent): Boolean {
        val e = liveEngine() ?: return false
        scaleDetector.onTouchEvent(event)
        when (event.actionMasked) {
            MotionEvent.ACTION_DOWN -> {
                handler.removeCallbacks(longPress)
                downX = event.x
                downY = event.y
                val secondaryMouse = event.buttonState and MotionEvent.BUTTON_SECONDARY != 0
                val middleMouse = event.buttonState and MotionEvent.BUTTON_TERTIARY != 0
                when {
                    onMinimap(event.x, event.y) -> {
                        touchMode = TouchMode.Map
                        minimapDragged = false
                        minimapGrabX = event.x - minimapRect.centerX()
                        minimapGrabY = event.y - minimapRect.centerY()
                    }

                    middleMouse -> beginDrag(Keys.MIDDLE_BUTTON)
                    secondaryMouse -> beginDrag(Keys.RIGHT_BUTTON)
                    else -> {
                        touchMode = TouchMode.Pending
                        handler.postDelayed(longPress, longPressMillis)
                    }
                }
            }

            MotionEvent.ACTION_POINTER_DOWN -> {
                if (touchMode == TouchMode.Pending || touchMode == TouchMode.Idle) {
                    // A second finger before anything was sent: pan and zoom instead.
                    handler.removeCallbacks(longPress)
                    touchMode = TouchMode.Gesture
                    lastFocusX = focusX(event)
                    lastFocusY = focusY(event)
                }
            }

            MotionEvent.ACTION_MOVE -> when (touchMode) {
                TouchMode.Pending -> {
                    if (abs(event.x - downX) > touchSlop || abs(event.y - downY) > touchSlop) {
                        handler.removeCallbacks(longPress)
                        beginDrag(if (swapButtons && armedKey == 0) Keys.RIGHT_BUTTON else Keys.LEFT_BUTTON)
                        e.key(puzzleX(event.x), puzzleY(event.y), activeButton + Keys.DRAG_OFFSET)
                        flush()
                    }
                }

                TouchMode.Dragging -> {
                    e.key(puzzleX(event.x), puzzleY(event.y), activeButton + Keys.DRAG_OFFSET)
                    flush()
                }

                TouchMode.Gesture -> {
                    if (event.pointerCount >= 2) {
                        val fx = focusX(event)
                        val fy = focusY(event)
                        val dx = (fx - lastFocusX).roundToInt()
                        val dy = (fy - lastFocusY).roundToInt()
                        if (dx != 0 || dy != 0) {
                            panBy(dx, dy)
                            lastFocusX += dx
                            lastFocusY += dy
                        }
                    }
                }

                TouchMode.Map -> {
                    if (!minimapDragged &&
                        (abs(event.x - downX) > touchSlop || abs(event.y - downY) > touchSlop)
                    ) {
                        minimapDragged = true
                        handler.removeCallbacks(minimapTapped)
                        minimapTapWaiting = false
                    }
                    if (minimapDragged && width > 0 && height > 0) {
                        minimapPlaceX = ((event.x - minimapGrabX) / width).coerceIn(0f, 1f)
                        minimapPlaceY = ((event.y - minimapGrabY) / height).coerceIn(0f, 1f)
                        invalidate()
                    }
                }

                TouchMode.Idle -> {}
            }

            MotionEvent.ACTION_POINTER_UP -> {
                if (touchMode == TouchMode.Gesture) {
                    // Recompute the focus without the finger that is leaving.
                    lastFocusX = focusX(event, event.actionIndex)
                    lastFocusY = focusY(event, event.actionIndex)
                }
            }

            MotionEvent.ACTION_UP -> {
                handler.removeCallbacks(longPress)
                when (touchMode) {
                    TouchMode.Pending -> {
                        // A simple tap: press and release in the same place.
                        if (sendsTaps) {
                            e.key(puzzleX(downX), puzzleY(downY), Keys.TAP)
                        } else {
                            val button =
                                if (swapButtons && armedKey == 0) Keys.RIGHT_BUTTON else Keys.LEFT_BUTTON
                            clearSelection(e)
                            e.key(puzzleX(downX), puzzleY(downY), button)
                            e.key(puzzleX(downX), puzzleY(downY), button + Keys.RELEASE_OFFSET)
                            if (armedKey != 0) e.key(0, 0, armedKey)
                        }
                        flush()
                    }

                    TouchMode.Dragging -> {
                        e.key(puzzleX(event.x), puzzleY(event.y), activeButton + Keys.RELEASE_OFFSET)
                        if (armedKey != 0 && activeButton != Keys.MIDDLE_BUTTON) e.key(0, 0, armedKey)
                        flush()
                    }

                    TouchMode.Map -> {
                        if (minimapDragged) {
                            // Keep it where it came to rest, edges allowed for.
                            minimapPlaceX = minimapRect.centerX() / width
                            minimapPlaceY = minimapRect.centerY() / height
                            onMinimapPlaced?.invoke(minimapPlaceX, minimapPlaceY)
                        } else {
                            minimapTouched()
                        }
                    }

                    else -> {}
                }
                val wasMoving = touchMode == TouchMode.Gesture || touchMode == TouchMode.Map
                touchMode = TouchMode.Idle
                if (wasMoving) gestureEnded()
            }

            MotionEvent.ACTION_CANCEL -> cancelTouch()
        }
        return true
    }

    private fun focusX(event: MotionEvent, skipIndex: Int = -1): Float {
        var sum = 0f
        var count = 0
        for (i in 0 until event.pointerCount) {
            if (i == skipIndex) continue
            sum += event.getX(i)
            count++
        }
        return if (count > 0) sum / count else event.x
    }

    private fun focusY(event: MotionEvent, skipIndex: Int = -1): Float {
        var sum = 0f
        var count = 0
        for (i in 0 until event.pointerCount) {
            if (i == skipIndex) continue
            sum += event.getY(i)
            count++
        }
        return if (count > 0) sum / count else event.y
    }

    override fun onGenericMotionEvent(event: MotionEvent): Boolean {
        if (event.action == MotionEvent.ACTION_SCROLL) {
            val v = event.getAxisValue(MotionEvent.AXIS_VSCROLL)
            if (event.metaState and KeyEvent.META_CTRL_ON != 0) {
                zoomBy(if (v > 0) 1.15f else 1f / 1.15f, event.x, event.y)
            } else {
                val h = event.getAxisValue(MotionEvent.AXIS_HSCROLL)
                panBy((-h * tileSize).roundToInt(), (v * tileSize).roundToInt())
            }
            return true
        }
        return super.onGenericMotionEvent(event)
    }

    /** Maps a hardware key to a puzzle key, or 0 if it isn't one. */
    fun translateKey(event: KeyEvent): Int {
        val shift = if (event.isShiftPressed) Keys.MOD_SHFT else 0
        val ctrl = if (event.isCtrlPressed) Keys.MOD_CTRL else 0
        return when (event.keyCode) {
            KeyEvent.KEYCODE_DPAD_UP -> Keys.CURSOR_UP or shift or ctrl
            KeyEvent.KEYCODE_DPAD_DOWN -> Keys.CURSOR_DOWN or shift or ctrl
            KeyEvent.KEYCODE_DPAD_LEFT -> Keys.CURSOR_LEFT or shift or ctrl
            KeyEvent.KEYCODE_DPAD_RIGHT -> Keys.CURSOR_RIGHT or shift or ctrl
            KeyEvent.KEYCODE_ENTER, KeyEvent.KEYCODE_NUMPAD_ENTER, KeyEvent.KEYCODE_DPAD_CENTER -> Keys.CURSOR_SELECT
            KeyEvent.KEYCODE_SPACE -> Keys.CURSOR_SELECT2
            KeyEvent.KEYCODE_DEL, KeyEvent.KEYCODE_FORWARD_DEL -> Keys.BACKSPACE
            KeyEvent.KEYCODE_ESCAPE -> 27
            else -> {
                if (ctrl != 0 && event.keyCode == KeyEvent.KEYCODE_Z) {
                    if (shift != 0) Keys.UI_REDO else Keys.UI_UNDO
                } else if (ctrl != 0 && event.keyCode == KeyEvent.KEYCODE_Y) {
                    Keys.UI_REDO
                } else {
                    val c = event.getUnicodeChar(event.metaState and (KeyEvent.META_CTRL_MASK.inv()))
                    if (c in 0x20..0x7e) c else 0
                }
            }
        }
    }

    fun release() {
        stopTimer()
        cancelTouch()
        handler.removeCallbacks(renderMinimap)
        handler.removeCallbacks(hideMinimap)
        handler.removeCallbacks(minimapTapped)
        handler.removeCallbacks(refreshBoard)
        boardRefreshQueued = false
        minimap?.recycle()
        minimap = null
        minimapStale = true
        engine = null
        replayer.release()
    }

    private companion object {
        const val MAX_ZOOM = 12f

        /** How soon after a change the screen reader is given the board again. */
        const val BOARD_REFRESH_MS = 120L

        /** How many changed squares are read out in full; more are only counted. */
        const val MOST_READ_OUT = 3

        /** A place no board reaches, in puzzle pixels. */
        const val OFF_BOARD = -1_000_000

        /** How long the minimap stays after the board stops moving. */
        const val MINIMAP_LINGER_MS = 1500L

        /** How long one tap on the minimap puts it away for. */
        const val MINIMAP_AWAY_MS = 5000L

        /** How long the minimap takes to slide on or off the screen. */
        const val MINIMAP_SLIDE_MS = 220f

        /** How soon after a move the minimap's picture is drawn again. */
        const val MINIMAP_REFRESH_MS = 200L
    }
}
