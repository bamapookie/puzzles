package dev.binaryinfinity.puzzles.ui.game

import android.graphics.Rect
import android.os.Bundle
import android.view.accessibility.AccessibilityEvent
import androidx.core.view.accessibility.AccessibilityNodeInfoCompat
import androidx.core.view.accessibility.AccessibilityNodeInfoCompat.AccessibilityActionCompat
import androidx.core.view.accessibility.AccessibilityNodeInfoCompat.CollectionInfoCompat
import androidx.core.view.accessibility.AccessibilityNodeInfoCompat.CollectionItemInfoCompat
import androidx.customview.widget.ExploreByTouchHelper
import dev.binaryinfinity.puzzles.engine.BoardDescription
import dev.binaryinfinity.puzzles.engine.BoardItem

/**
 * The board for a screen reader (TalkBack).
 *
 * The engine describes the board as a list of things ([BoardDescription]):
 * squares, clues, islands, points. Each becomes a virtual node here, with
 * its rectangle on the screen, its words, and its moves: a double tap is a
 * touch on it, a double tap and hold is a long press, and every other move
 * is an action with a name in the screen reader's menu. A board that is a
 * grid is marked up as a table, so that the reader gives rows and columns
 * itself.
 *
 * A puzzle that does not describe its board is one node, which reads the
 * puzzle's name and status and offers to read the board out as text.
 *
 * This class knows nothing about any one puzzle, and nothing of the engine:
 * it asks [Host] for the board and tells it what was done.
 */
internal class BoardAccessibility(private val view: PuzzleView, private val host: Host) :
    ExploreByTouchHelper(view) {

    interface Host {
        /** The board as it is now, clipped to what is on the screen; null if the puzzle has none. */
        fun describeBoard(): BoardDescription?

        /** Whether the board has changed since [describeBoard] was last called. */
        fun boardIsStale(): Boolean

        /** Where a rectangle of the puzzle is in the view. */
        fun toView(x: Int, y: Int, width: Int, height: Int): Rect

        /** The puzzle's point under a point of the view. */
        fun toPuzzleX(x: Float): Int
        fun toPuzzleY(y: Float): Int

        /** The board's own rectangle in the view. */
        fun boardBounds(): Rect

        /** A touch on a thing, or a long press. */
        fun touch(item: BoardItem, long: Boolean)

        /** A named move of a thing. */
        fun perform(item: BoardItem, events: IntArray)

        /** Brings a thing that has the reader's focus wholly on to the screen. */
        fun reveal(item: BoardItem)

        /** What the one node of a puzzle with no description says. */
        fun wholeBoardText(): String

        /** The board read out as text, or null if the puzzle cannot. */
        fun boardAsText(): String?
    }

    private var board: BoardDescription? = null
    private var byId: Map<Int, BoardItem> = emptyMap()
    private var order: List<Int> = emptyList()

    /** The thing the reader's focus is on, or [NONE]. */
    var focused = NONE
        private set

    /** What each thing said when the reader was last told of changes. */
    private var spoken: Map<Int, String> = emptyMap()

    /** Takes the board as it is now, and with [notify] tells the reader that it has changed. */
    fun refresh(notify: Boolean = true) {
        val now = host.describeBoard()
        board = now
        val items = now?.items.orEmpty()
        byId = items.associateBy { it.id }
        // Squares in reading order, then the clues and the rest as given.
        order = items.filter { it.row >= 0 }.sortedWith(compareBy({ it.row }, { it.column })).map { it.id } +
            items.filter { it.row < 0 }.map { it.id }
        if (notify) invalidateRoot()
    }

    /**
     * The things whose words have changed since this was last asked (not
     * those that have only now come on to the screen), the one in focus
     * first.
     */
    fun takeChanges(): List<BoardItem> {
        val before = spoken
        spoken = byId.mapValues { it.value.text }
        return byId.values
            .filter { item -> before[item.id]?.let { it != item.text } == true }
            .sortedBy { if (it.id == focused) 0 else 1 }
    }

    /** Before the reader is answered: the board is taken afresh if it is out of date. */
    private fun freshen() {
        if (host.boardIsStale()) refresh(notify = false)
    }

    /** Forgets the board: a new game, or no game. */
    fun clear() {
        board = null
        byId = emptyMap()
        order = emptyList()
        spoken = emptyMap()
        focused = NONE
        invalidateRoot()
    }

    override fun getVirtualViewAt(x: Float, y: Float): Int {
        freshen()
        if (board == null) {
            return if (host.boardBounds().contains(x.toInt(), y.toInt())) WHOLE else HOST_ID
        }
        val px = host.toPuzzleX(x)
        val py = host.toPuzzleY(y)
        // The last one listed is the one drawn on top.
        val hit = byId.values.lastOrNull {
            px >= it.x && px < it.x + it.width && py >= it.y && py < it.y + it.height
        }
        return hit?.id ?: HOST_ID
    }

    override fun getVisibleVirtualViews(ids: MutableList<Int>) {
        freshen()
        if (board == null) ids.add(WHOLE) else ids.addAll(order)
    }

    override fun onPopulateNodeForHost(node: AccessibilityNodeInfoCompat) {
        val b = board
        if (b != null && b.isGrid) {
            node.setCollectionInfo(CollectionInfoCompat.obtain(b.rows, b.columns, false))
        }
    }

    override fun onPopulateNodeForVirtualView(id: Int, node: AccessibilityNodeInfoCompat) {
        if (id == WHOLE) {
            node.contentDescription = host.wholeBoardText()
            node.setBoundsInParent(host.boardBounds().nonEmpty())
            if (host.boardAsText() != null) {
                node.addAction(AccessibilityActionCompat(READ_BOARD, "Read board"))
            }
            return
        }
        val item = byId[id]
        if (item == null) {
            // Gone since the reader last asked: something must be said, and it must have a place.
            node.contentDescription = ""
            node.setBoundsInParent(Rect(0, 0, 1, 1))
            return
        }
        node.contentDescription = item.text
        node.setBoundsInParent(host.toView(item.x, item.y, item.width, item.height).nonEmpty())
        if (item.heading) {
            node.isHeading = true
        } else {
            node.isClickable = true
            node.isLongClickable = true
            node.addAction(AccessibilityActionCompat.ACTION_CLICK)
            node.addAction(AccessibilityActionCompat.ACTION_LONG_CLICK)
        }
        item.actions.forEachIndexed { i, action ->
            node.addAction(AccessibilityActionCompat(FIRST_MOVE + i, action.name))
        }
        val b = board
        if (b != null && b.isGrid && item.row >= 0 && item.column >= 0) {
            node.setCollectionItemInfo(
                CollectionItemInfoCompat.obtain(item.row, 1, item.column, 1, item.heading, false),
            )
        }
    }

    override fun onPerformActionForVirtualView(id: Int, action: Int, arguments: Bundle?): Boolean {
        if (id == WHOLE) {
            if (action != READ_BOARD) return false
            val text = host.boardAsText() ?: return false
            view.announceForAccessibility(text)
            return true
        }
        val item = byId[id] ?: return false
        when {
            action == AccessibilityNodeInfoCompat.ACTION_CLICK && !item.heading -> host.touch(item, long = false)
            action == AccessibilityNodeInfoCompat.ACTION_LONG_CLICK && !item.heading -> host.touch(item, long = true)
            action >= FIRST_MOVE && action - FIRST_MOVE < item.actions.size ->
                host.perform(item, item.actions[action - FIRST_MOVE].events)

            else -> return false
        }
        return true
    }

    override fun onPopulateEventForVirtualView(id: Int, event: AccessibilityEvent) {
        // The helper asks for words for every event; an event with none is an error to it.
        event.contentDescription = if (id == WHOLE) host.wholeBoardText() else byId[id]?.text.orEmpty().ifEmpty { " " }
        when (event.eventType) {
            AccessibilityEvent.TYPE_VIEW_ACCESSIBILITY_FOCUSED -> {
                focused = id
                byId[id]?.let(host::reveal)
            }

            AccessibilityEvent.TYPE_VIEW_ACCESSIBILITY_FOCUS_CLEARED -> if (focused == id) focused = NONE
        }
    }

    private fun Rect.nonEmpty(): Rect = if (isEmpty) Rect(left, top, left + 1, top + 1) else this

    companion object {
        const val NONE = Int.MIN_VALUE

        /** The one node of a puzzle that does not describe its board. */
        private const val WHOLE = 0x3fff_fff0

        // Actions of our own must not look like the standard ones, which
        // are single bits below this.
        private const val READ_BOARD = 0x1000_0000
        private const val FIRST_MOVE = 0x1000_0100
    }
}
