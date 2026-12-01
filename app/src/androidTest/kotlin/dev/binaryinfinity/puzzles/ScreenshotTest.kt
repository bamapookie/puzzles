package dev.binaryinfinity.puzzles

import android.graphics.Bitmap
import androidx.compose.ui.test.junit4.createAndroidComposeRule
import androidx.compose.ui.test.onNodeWithText
import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.platform.app.InstrumentationRegistry
import dev.binaryinfinity.puzzles.data.PuzzleColours
import dev.binaryinfinity.puzzles.data.ThemeMode
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import java.io.File

/**
 * Walks through the app and saves screenshots to the app's external
 * files directory (`screenshots/`), which CI pulls off the emulator.
 */
@RunWith(AndroidJUnit4::class)
class ScreenshotTest {
    @get:Rule
    val rule = createAndroidComposeRule<MainActivity>()

    private fun shot(name: String) {
        rule.waitForIdle()
        Thread.sleep(700)
        val instrumentation = InstrumentationRegistry.getInstrumentation()
        val bitmap = instrumentation.uiAutomation.takeScreenshot() ?: return
        val dir = File(instrumentation.targetContext.getExternalFilesDir(null), "screenshots").apply { mkdirs() }
        File(dir, "$name.png").outputStream().use { bitmap.compress(Bitmap.CompressFormat.PNG, 100, it) }
    }

    private fun open(id: String, params: String? = null) {
        rule.runOnUiThread {
            rule.activity.openPuzzle(id)
            if (params != null) rule.activity.session.newGameWithParams(params)
        }
        rule.waitUntil(timeoutMillis = 120_000) {
            !rule.activity.session.generating && rule.activity.session.hasGame
        }
    }

    private fun back() {
        rule.runOnUiThread { rule.activity.onBackPressedDispatcher.onBackPressed() }
        rule.waitForIdle()
    }

    @Test
    fun walkThrough() {
        rule.onNodeWithText("Puzzles").assertExists()
        shot("01-chooser")

        for ((i, id) in listOf("net", "solo", "loopy", "mines", "untangle", "keen", "bridges", "galaxies").withIndex()) {
            open(id)
            shot("1$i-$id")
            back()
        }

        open("solo", "4x4")
        shot("20-solo-16x16")
        back()

        open("net", "30x40")
        shot("21-net-30x40")
        back()

        open("mines", "40x60n400")
        shot("22-mines-40x60")
        back()

        shot("30-chooser-with-saves")

        rule.runOnUiThread { rule.activity.settings.updateThemeMode(ThemeMode.Dark) }
        shot("40-chooser-dark")
        for (id in listOf("net", "solo", "loopy", "towers")) {
            open(id)
            shot("41-dark-$id")
            back()
        }
        rule.runOnUiThread { rule.activity.settings.updatePuzzleColours(PuzzleColours.ColourBlind) }
        shot("42-chooser-colourblind-dark")
        rule.runOnUiThread {
            rule.activity.settings.updateThemeMode(ThemeMode.Light)
            rule.activity.settings.updatePuzzleColours(PuzzleColours.HighContrast)
        }
        shot("43-chooser-contrast-light")
        rule.runOnUiThread {
            rule.activity.settings.updatePuzzleColours(PuzzleColours.Standard)
            rule.activity.settings.updateThemeMode(ThemeMode.System)
        }
    }
}
