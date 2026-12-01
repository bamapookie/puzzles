package dev.binaryinfinity.puzzles

import androidx.test.ext.junit.runners.AndroidJUnit4
import androidx.test.platform.app.InstrumentationRegistry
import dev.binaryinfinity.puzzles.catalog.PuzzleCatalog
import dev.binaryinfinity.puzzles.data.SaveStore
import dev.binaryinfinity.puzzles.engine.ConfigKind
import dev.binaryinfinity.puzzles.engine.GameEngine
import dev.binaryinfinity.puzzles.engine.GenerationRequest
import dev.binaryinfinity.puzzles.engine.Generator
import dev.binaryinfinity.puzzles.ui.chooser.Thumbnails
import dev.binaryinfinity.puzzles.ui.theme.Themes
import kotlinx.coroutines.runBlocking
import org.junit.Assert.assertEquals
import org.junit.Assert.assertFalse
import org.junit.Assert.assertNotEquals
import org.junit.Assert.assertNotNull
import org.junit.Assert.assertTrue
import org.junit.Test
import org.junit.runner.RunWith

/** Exercises the native bridge and the generator process for every puzzle, on a device. */
@RunWith(AndroidJUnit4::class)
class EngineTest {
    private val context = InstrumentationRegistry.getInstrumentation().targetContext

    @Test
    fun everyPuzzleGeneratesLoadsAndDraws() {
        for (info in PuzzleCatalog.all) {
            val save = runBlocking { Generator.generate(context, info.id, GenerationRequest.Params(null)) }
            assertEquals(info.id, GameEngine.identify(save))
            GameEngine.load(save).use { engine ->
                assertEquals(info.id, engine.puzzleId)
                val size = engine.size(1080, 1600)
                assertTrue("${info.id} size", size[0] in 1..1080 && size[1] in 1..1600 && size[2] > 0)
                engine.setViewport(0, 0, size[0], size[1], true)
                engine.redraw(true)
                assertNotNull("${info.id} draws", engine.takeDraw())
                assertTrue("${info.id} palette", engine.colours().isNotEmpty())
                assertTrue("${info.id} presets", engine.presets().isNotEmpty() || !engine.canConfigure)
                engine.keys()
                engine.config(ConfigKind.Preferences)
                if (engine.canConfigure) assertTrue(engine.config(ConfigKind.Settings).items.isNotEmpty())
                // Round trip.
                GameEngine.load(engine.serialise()).close()
            }
        }
    }

    /**
     * A row of Guess being filled in is part of the save file but not a
     * move, so input alone has to count as something to save.
     */
    @Test
    fun inputMarksTheGameAsUnsaved() {
        val save = runBlocking { Generator.generate(context, "guess", GenerationRequest.Params(null)) }
        GameEngine.load(save).use { engine ->
            // Guess takes no input until it has been given a size.
            val size = engine.size(1080, 1600)
            engine.setViewport(0, 0, size[0], size[1], true)
            engine.redraw(true)
            assertFalse(engine.unsaved)
            val before = engine.serialise()
            // The first colour, into the first hole.
            engine.key(0, 0, '1'.code)
            assertTrue(engine.unsaved)
            assertNotEquals(before, engine.serialise())
            assertFalse(engine.canUndo)
            engine.markSaved()
            assertFalse(engine.unsaved)
        }
    }

    @Test
    fun everyPuzzleHasAThumbnail() {
        val store = SaveStore(context)
        InstrumentationRegistry.getInstrumentation().runOnMainSync {
            Themes.load(context)
            for (info in PuzzleCatalog.all) {
                for (theme in listOf("light", "dark", "colourblind-light", "contrast-dark")) {
                    assertNotNull(
                        "${info.id} thumbnail, $theme",
                        Thumbnails.render(store, info.id, 256, Themes.builtIn(theme)),
                    )
                }
            }
        }
    }

    @Test
    fun customParametersBeyondThePresetsWork() {
        assertTrue(GameEngine.validate("net", "30x25").startsWith("30x25"))
        val save = runBlocking { Generator.generate(context, "net", GenerationRequest.Params("30x25")) }
        GameEngine.load(save).use { engine ->
            assertTrue(engine.params().startsWith("30x25"))
        }
    }

    @Test
    fun invalidParametersAreReported() {
        val result = runCatching {
            runBlocking { Generator.generate(context, "net", GenerationRequest.Params("1x1")) }
        }
        assertTrue(result.isFailure)
    }
}
