package dev.binaryinfinity.puzzles.ui.game

import android.content.Context
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import dev.binaryinfinity.puzzles.catalog.PuzzleCatalog
import dev.binaryinfinity.puzzles.catalog.PuzzleInfo
import dev.binaryinfinity.puzzles.data.CustomPreset
import dev.binaryinfinity.puzzles.data.SaveStore
import dev.binaryinfinity.puzzles.data.Settings
import dev.binaryinfinity.puzzles.engine.ConfigDialog
import dev.binaryinfinity.puzzles.engine.ConfigItem
import dev.binaryinfinity.puzzles.engine.ConfigKind
import dev.binaryinfinity.puzzles.engine.EngineEvents
import dev.binaryinfinity.puzzles.engine.GameEngine
import dev.binaryinfinity.puzzles.engine.GenerationException
import dev.binaryinfinity.puzzles.engine.GenerationRequest
import dev.binaryinfinity.puzzles.engine.Generator
import dev.binaryinfinity.puzzles.engine.KeyLayout
import dev.binaryinfinity.puzzles.engine.Preset
import kotlinx.coroutines.CancellationException
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Job
import kotlinx.coroutines.launch

/**
 * Holds the puzzle currently being played and everything the game
 * screen needs to show about it. Lives for as long as the activity.
 */
class GameSession(
    private val context: Context,
    val settings: Settings,
    val store: SaveStore,
    private val scope: CoroutineScope,
) {
    var puzzle: PuzzleInfo? by mutableStateOf(null)
        private set
    var engine: GameEngine? by mutableStateOf(null)
        private set

    /** True while a new game is being generated in the helper process. */
    var generating by mutableStateOf(false)
        private set
    var error: String? by mutableStateOf(null)
    var status by mutableStateOf("")
        private set
    var canUndo by mutableStateOf(false)
        private set
    var canRedo by mutableStateOf(false)
        private set

    /** +1 solved, -1 lost, 0 in play. */
    var completion by mutableIntStateOf(0)
        private set
    var showCompletedBanner by mutableStateOf(false)
    var keyLayout: KeyLayout? by mutableStateOf(null)
        private set
    var presets: List<Preset> by mutableStateOf(emptyList())
        private set
    var customPresets: List<CustomPreset> by mutableStateOf(emptyList())
        private set
    var currentParams by mutableStateOf("")
        private set
    var swapButtons by mutableStateOf(false)
        private set

    /** Bumped when the view should re-read colours and redraw (e.g. preferences changed). */
    var refreshTick by mutableIntStateOf(0)
        private set

    /** Bumped when the engine was driven from outside the view and has drawing to show. */
    var flushTick by mutableIntStateOf(0)
        private set

    private var job: Job? = null
    private var dirty = false

    val hasGame get() = engine != null

    /** Name of the current game type, if it matches a preset. */
    val currentTypeName: String?
        get() {
            fun find(list: List<Preset>): String? {
                for (p in list) {
                    if (p.params == currentParams) return p.title
                    find(p.children)?.let { return it }
                }
                return null
            }
            return customPresets.firstOrNull { it.params == currentParams }?.name ?: find(presets)
        }

    /** Opens a puzzle, resuming its saved game if there is one. */
    fun open(puzzleId: String) {
        if (puzzle?.id == puzzleId && (engine != null || generating)) return
        close()
        val info = PuzzleCatalog[puzzleId] ?: return
        puzzle = info
        settings.updateLastPlayed(puzzleId)
        swapButtons = settings.swapButtons(puzzleId)
        customPresets = settings.customPresets(puzzleId)
        val save = store.readSave(puzzleId)
        if (save != null) {
            try {
                install(GameEngine.load(save, store.readPrefs(puzzleId)))
                return
            } catch (e: IllegalArgumentException) {
                // A save we can't read any more: start afresh.
                store.deleteSave(puzzleId)
            }
        }
        newGame()
    }

    /** Opens a game from saved-game text, e.g. a file shared from elsewhere. */
    fun openSave(save: String): Boolean {
        return try {
            val id = GameEngine.identify(save)
            val info = PuzzleCatalog[id] ?: return false
            val loaded = GameEngine.load(save, store.readPrefs(id))
            close()
            puzzle = info
            settings.updateLastPlayed(id)
            swapButtons = settings.swapButtons(id)
            customPresets = settings.customPresets(id)
            install(loaded)
            dirty = true
            true
        } catch (e: IllegalArgumentException) {
            error = e.message ?: "That isn't a saved game this app can read."
            false
        }
    }

    /** Saves and releases the current puzzle. */
    fun close() {
        cancelGeneration()
        save()
        engine?.close()
        engine = null
        puzzle = null
        keyLayout = null
        presets = emptyList()
        status = ""
        completion = 0
        showCompletedBanner = false
        error = null
    }

    private fun install(newEngine: GameEngine) {
        val old = engine
        newEngine.setFlashAllowed(settings.victoryFlash)
        engine = newEngine
        old?.close()
        keyLayout = newEngine.keys()
        presets = newEngine.presets()
        currentParams = newEngine.params(true)
        status = newEngine.status()
        canUndo = newEngine.canUndo
        canRedo = newEngine.canRedo
        completion = newEngine.completion()
        showCompletedBanner = false
    }

    /** Starts a new game with the last-used parameters for this puzzle. */
    fun newGame() {
        val id = puzzle?.id ?: return
        generate(GenerationRequest.Params(settings.lastParams(id)))
    }

    /** Forgets the remembered type (in case it is what failed) and tries again. */
    fun retryWithDefaults() {
        val id = puzzle?.id ?: return
        settings.setLastParams(id, null)
        generate(GenerationRequest.Params(null))
    }

    /** Starts a new game of a different type, and remembers the type. */
    fun newGameWithParams(params: String) {
        val id = puzzle?.id ?: return
        settings.setLastParams(id, params)
        generate(GenerationRequest.Params(params))
    }

    private fun generate(request: GenerationRequest) {
        val id = puzzle?.id ?: return
        job?.cancel()
        generating = true
        error = null
        job = scope.launch {
            try {
                val save = Generator.generate(context, id, request)
                if (puzzle?.id != id) return@launch
                install(GameEngine.load(save, store.readPrefs(id)))
                dirty = true
                save()
            } catch (e: CancellationException) {
                throw e
            } catch (e: GenerationException) {
                error = e.message
            } catch (e: IllegalArgumentException) {
                error = e.message
            } finally {
                if (puzzle?.id == id) generating = false
            }
        }
    }

    fun cancelGeneration() {
        job?.cancel()
        job = null
        generating = false
    }

    /** Writes the game in progress to disk if it has changed. */
    fun save() {
        val e = engine ?: return
        val id = puzzle?.id ?: return
        if (e.isClosed || !(dirty || e.unsaved)) return
        runCatching { store.writeSave(id, e.serialise()) }
        e.markSaved()
        dirty = false
    }

    fun onEngineEvents(events: Int) {
        val e = engine ?: return
        if (events and EngineEvents.STATE_CHANGED != 0) {
            canUndo = e.canUndo
            canRedo = e.canRedo
            dirty = true
            val now = e.completion()
            if (now == 0) showCompletedBanner = false
            completion = now
        }
        if (events and EngineEvents.STATUS_CHANGED != 0) status = e.status()
        if (events and EngineEvents.COMPLETED != 0) {
            completion = e.completion()
            showCompletedBanner = true
            dirty = true
        }
    }

    fun restart() {
        engine?.restart()
        dirty = true
        flushTick++
    }

    /** @return an error message, or null if the solution was applied. */
    fun solve(): String? {
        val msg = engine?.solve()
        dirty = true
        flushTick++
        return msg
    }

    fun updateSwapButtons(swap: Boolean) {
        swapButtons = swap
        puzzle?.let { settings.setSwapButtons(it.id, swap) }
    }

    fun config(kind: ConfigKind): ConfigDialog? = engine?.config(kind)

    /**
     * Applies an edited configuration dialog.
     * @return an error message to show in the dialog, or null on success.
     */
    fun applyConfig(kind: ConfigKind, items: List<ConfigItem>): String? {
        val e = engine ?: return null
        val id = puzzle?.id ?: return null
        return try {
            val result = e.applyConfig(kind, items)
            when (kind) {
                ConfigKind.Settings -> newGameWithParams(result!!)
                ConfigKind.Seed -> generate(GenerationRequest.Seed(result!!))
                ConfigKind.Description -> generate(GenerationRequest.Description(result!!))
                ConfigKind.Preferences -> {
                    store.writePrefs(id, e.savePrefs())
                    keyLayout = e.keys()
                    refreshTick++
                }
            }
            null
        } catch (ex: IllegalArgumentException) {
            ex.message ?: "Those settings aren't valid."
        }
    }

    fun saveCurrentAsPreset(name: String) {
        val id = puzzle?.id ?: return
        val updated = customPresets.filterNot { it.params == currentParams } + CustomPreset(name, currentParams)
        customPresets = updated
        settings.setCustomPresets(id, updated)
    }

    fun deletePreset(preset: CustomPreset) {
        val id = puzzle?.id ?: return
        customPresets = customPresets - preset
        settings.setCustomPresets(id, customPresets)
    }
}
