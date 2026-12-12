package dev.binaryinfinity.puzzles

import android.graphics.Rect
import android.os.SystemClock
import android.view.accessibility.AccessibilityNodeInfo
import androidx.compose.ui.test.junit4.createAndroidComposeRule
import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.platform.app.InstrumentationRegistry
import org.junit.Assert.assertEquals
import org.junit.Assert.assertNotNull
import org.junit.Assert.assertTrue
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith

/**
 * The board as a screen reader finds it: read through the same
 * accessibility tree that TalkBack reads.
 */
@RunWith(AndroidJUnit4::class)
class AccessibilityTest {
    @get:Rule
    val rule = createAndroidComposeRule<MainActivity>()

    private val automation = InstrumentationRegistry.getInstrumentation().uiAutomation

    private fun open(id: String, params: String? = null) {
        rule.runOnUiThread {
            rule.activity.openPuzzle(id)
            if (params != null) rule.activity.session.newGameWithParams(params)
        }
        rule.waitUntil(timeoutMillis = 120_000) {
            !rule.activity.session.generating && rule.activity.session.hasGame
        }
        rule.waitForIdle()
    }

    /** Every node of the window whose description satisfies [wanted]. */
    private fun nodes(wanted: (String) -> Boolean): List<AccessibilityNodeInfo> {
        val out = ArrayList<AccessibilityNodeInfo>()
        fun walk(node: AccessibilityNodeInfo?, depth: Int) {
            if (node == null || depth > 40) return
            node.contentDescription?.toString()?.let { if (wanted(it)) out += node }
            for (i in 0 until node.childCount) walk(node.getChild(i), depth + 1)
        }
        walk(automation.rootInActiveWindow, 0)
        return out
    }

    /** Waits until the window has nodes that satisfy [wanted], and gives them. */
    private fun await(what: String, wanted: (String) -> Boolean): List<AccessibilityNodeInfo> {
        val until = SystemClock.uptimeMillis() + 30_000
        while (SystemClock.uptimeMillis() < until) {
            val found = nodes(wanted)
            if (found.isNotEmpty()) return found
            Thread.sleep(250)
        }
        throw AssertionError("no node for: $what")
    }

    private fun bounds(node: AccessibilityNodeInfo) = Rect().also(node::getBoundsInScreen)

    @Test
    fun aGridIsReadSquareBySquareAndMovesAreActions() {
        open("solo")
        val squares = await("the squares of Solo") { it.startsWith("empty") || it.startsWith("given ") }
        assertEquals("a square for each of the 81", 81, squares.size)
        val given = squares.first { it.contentDescription.toString().startsWith("given ") }
        assertNotNull("a square says where it is in the table", given.collectionItemInfo)

        val empty = squares.first { it.contentDescription.toString().startsWith("empty") }
        val where = bounds(empty)
        assertTrue("a square has a place on the screen", where.width() > 0 && where.height() > 0)
        val enter = empty.actionList.firstOrNull { it.label?.toString() == "Enter 4" }
        assertNotNull("an empty square offers its numbers by name", enter)
        assertTrue(empty.performAction(enter!!.id))

        val filled = await("the square reading 4") { it.startsWith("4") }
        assertTrue("the same square now reads 4", filled.any { bounds(it) == where })

        // And a double tap is a touch: it selects the square.
        val other = nodes { it.startsWith("empty") }.first()
        val place = bounds(other)
        assertTrue(other.performAction(AccessibilityNodeInfo.ACTION_CLICK))
        val selected = await("a selected square") { it.startsWith("empty") && it.contains("selected") }
        assertTrue(selected.any { bounds(it) == place })
    }

    @Test
    fun aBoardThatIsNotAGridIsReadThingByThing() {
        open("untangle")
        val points = await("the points of Untangle") { it.startsWith("point ") }
        assertTrue("a node for each point", points.size > 3)
        assertTrue("no point claims a place in a table", points.all { it.collectionItemInfo == null })
        fun AccessibilityNodeInfo.move() =
            actionList.firstOrNull { it.label?.toString()?.startsWith("Move ") == true }
        val movable = points.firstOrNull { it.move() != null }
        assertNotNull("a point offers its moves by name", movable)
        val before = movable!!.contentDescription.toString()
        val name = before.substringBefore(",")
        assertTrue(movable.performAction(movable.move()!!.id))
        await("the point somewhere else") { it.startsWith("$name,") && it != before }
    }
}
