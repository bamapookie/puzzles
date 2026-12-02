package dev.binaryinfinity.puzzles

import android.content.ComponentCallbacks2
import android.content.Intent
import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.activity.compose.setContent
import androidx.activity.enableEdgeToEdge
import androidx.compose.material3.MaterialTheme
import androidx.compose.runtime.mutableStateListOf
import androidx.compose.runtime.remember
import androidx.lifecycle.lifecycleScope
import dev.binaryinfinity.puzzles.data.SaveStore
import dev.binaryinfinity.puzzles.data.Settings
import dev.binaryinfinity.puzzles.ui.about.AboutScreen
import dev.binaryinfinity.puzzles.ui.chooser.ChooserScreen
import dev.binaryinfinity.puzzles.ui.chooser.Thumbnails
import dev.binaryinfinity.puzzles.ui.game.GameScreen
import dev.binaryinfinity.puzzles.ui.game.GameSession
import dev.binaryinfinity.puzzles.ui.help.HelpScreen
import dev.binaryinfinity.puzzles.ui.settings.CustomColoursScreen
import dev.binaryinfinity.puzzles.ui.settings.SettingsScreen
import dev.binaryinfinity.puzzles.ui.theme.BasePalette
import dev.binaryinfinity.puzzles.ui.theme.PuzzlesTheme
import dev.binaryinfinity.puzzles.ui.theme.Themes
import dev.binaryinfinity.puzzles.ui.theme.isDarkTheme

private sealed interface Screen {
    data object Chooser : Screen
    data object Game : Screen
    data object Settings : Screen
    data object CustomColours : Screen
    data object About : Screen
    data class Help(val topic: String) : Screen
}

/**
 * The app's only activity. Screens are a small in-memory back stack;
 * configuration changes are handled in place (see the manifest) so a
 * running puzzle is never torn down by a rotation.
 */
class MainActivity : ComponentActivity() {
    internal lateinit var settings: Settings
        private set
    private lateinit var store: SaveStore
    internal lateinit var session: GameSession
        private set
    private val stack = mutableStateListOf<Screen>(Screen.Chooser)

    override fun onCreate(savedInstanceState: Bundle?) {
        enableEdgeToEdge()
        super.onCreate(savedInstanceState)
        settings = Settings(applicationContext)
        Themes.load(applicationContext)
        store = SaveStore(applicationContext)
        session = GameSession(applicationContext, settings, store, lifecycleScope)

        if (savedInstanceState?.getBoolean(STATE_IN_GAME) == true) {
            settings.lastPlayed?.let { openPuzzle(it) }
        }
        // A file the app was opened with is read once. When the activity
        // is being put back (after the process was killed, or from the
        // recent apps list) its intent is still the one it was started
        // with, and the game from that file has been played on and saved
        // since: reading the file again would put the old game over it.
        val launchedFromHistory = intent.flags and Intent.FLAG_ACTIVITY_LAUNCHED_FROM_HISTORY != 0
        if (savedInstanceState == null && !launchedFromHistory) handleIntent(intent)

        setContent {
            PuzzlesTheme(settings.themeMode, settings.dynamicColour) {
                val dark = isDarkTheme(settings.themeMode)
                val scheme = MaterialTheme.colorScheme
                val custom = settings.customColours
                val theme = remember(settings.puzzleColours, dark, scheme, custom) {
                    Themes.resolve(settings.puzzleColours, dark, scheme, BasePalette.decode(custom))
                }
                when (val screen = stack.last()) {
                    Screen.Chooser -> ChooserScreen(
                        settings = settings,
                        store = store,
                        theme = theme,
                        onOpen = ::openPuzzle,
                        onSettings = { stack.add(Screen.Settings) },
                        onHelp = { stack.add(Screen.Help("index")) },
                        onAbout = { stack.add(Screen.About) },
                    )

                    Screen.Game -> GameScreen(
                        session = session,
                        theme = theme,
                        onBack = ::leaveGame,
                        onHelp = { stack.add(Screen.Help(it)) },
                        onSettings = { stack.add(Screen.Settings) },
                    )

                    Screen.Settings -> SettingsScreen(
                        settings,
                        onCustomColours = { stack.add(Screen.CustomColours) },
                        onBack = ::pop,
                    )

                    Screen.CustomColours -> CustomColoursScreen(settings, store, dark, onBack = ::pop)
                    Screen.About -> AboutScreen(onBack = ::pop)
                    is Screen.Help -> HelpScreen(screen.topic, dark, onBack = ::pop)
                }
            }
        }
    }

    override fun onNewIntent(intent: Intent) {
        super.onNewIntent(intent)
        handleIntent(intent)
    }

    /** Opens a saved game shared with or opened in the app. */
    private fun handleIntent(intent: Intent?) {
        val uri = intent?.takeIf { it.action == Intent.ACTION_VIEW }?.data ?: return
        val text = runCatching {
            contentResolver.openInputStream(uri)?.bufferedReader()?.use { it.readText() }
        }.getOrNull() ?: return
        if (session.openSave(text)) {
            stack.clear()
            stack.add(Screen.Chooser)
            stack.add(Screen.Game)
        }
    }

    internal fun openPuzzle(id: String) {
        session.open(id)
        if (stack.last() != Screen.Game) stack.add(Screen.Game)
    }

    private fun leaveGame() {
        session.close()
        pop()
    }

    private fun pop() {
        if (stack.size > 1) stack.removeAt(stack.lastIndex)
    }

    override fun onSaveInstanceState(outState: Bundle) {
        super.onSaveInstanceState(outState)
        outState.putBoolean(STATE_IN_GAME, stack.contains(Screen.Game))
    }

    override fun onStop() {
        super.onStop()
        session.save()
        // Leaving the screen is the moment to change the app's icon.
        if (!isChangingConfigurations) {
            LauncherIcon.show(applicationContext, settings.lastPlayed.takeIf { settings.iconFollowsGame })
        }
    }

    /**
     * The app has left the screen: what can be drawn again is let go, so
     * that the process is small while it waits and less likely to be the
     * one the system ends.
     */
    override fun onTrimMemory(level: Int) {
        super.onTrimMemory(level)
        if (level >= ComponentCallbacks2.TRIM_MEMORY_UI_HIDDEN) Thumbnails.trim()
    }

    override fun onDestroy() {
        session.close()
        super.onDestroy()
    }

    private companion object {
        const val STATE_IN_GAME = "in_game"
    }
}
