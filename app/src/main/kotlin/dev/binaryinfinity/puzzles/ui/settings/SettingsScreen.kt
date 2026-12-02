package dev.binaryinfinity.puzzles.ui.settings

import androidx.activity.compose.BackHandler
import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.selection.selectable
import androidx.compose.foundation.verticalScroll
import androidx.compose.material.icons.Icons
import androidx.compose.material.icons.automirrored.filled.ArrowBack
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.RadioButton
import androidx.compose.material3.Scaffold
import androidx.compose.material3.SegmentedButton
import androidx.compose.material3.SegmentedButtonDefaults
import androidx.compose.material3.SingleChoiceSegmentedButtonRow
import androidx.compose.material3.Slider
import androidx.compose.material3.Switch
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.TopAppBar
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.unit.dp
import dev.binaryinfinity.puzzles.data.MinimapMode
import dev.binaryinfinity.puzzles.data.PuzzleColours
import dev.binaryinfinity.puzzles.data.Settings
import dev.binaryinfinity.puzzles.data.ThemeMode
import kotlin.math.roundToInt

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun SettingsScreen(settings: Settings, onCustomColours: () -> Unit, onBack: () -> Unit) {
    BackHandler(onBack = onBack)
    Scaffold(
        topBar = {
            TopAppBar(
                title = { Text("Settings") },
                navigationIcon = {
                    IconButton(onClick = onBack) { Icon(Icons.AutoMirrored.Filled.ArrowBack, contentDescription = "Back") }
                },
            )
        },
    ) { inner ->
        Column(Modifier.padding(inner).fillMaxSize().verticalScroll(rememberScrollState())) {
            Header("Appearance")
            Column(Modifier.padding(horizontal = 16.dp, vertical = 8.dp)) {
                Text("Theme", style = MaterialTheme.typography.bodyLarge)
                SingleChoiceSegmentedButtonRow(Modifier.fillMaxWidth().padding(top = 8.dp)) {
                    val modes = ThemeMode.entries
                    modes.forEachIndexed { i, mode ->
                        SegmentedButton(
                            selected = settings.themeMode == mode,
                            onClick = { settings.updateThemeMode(mode) },
                            shape = SegmentedButtonDefaults.itemShape(index = i, count = modes.size),
                        ) { Text(if (mode == ThemeMode.System) "Follow system" else mode.name) }
                    }
                }
            }
            Column(Modifier.padding(top = 8.dp)) {
                Text(
                    "Puzzle colours",
                    style = MaterialTheme.typography.bodyLarge,
                    modifier = Modifier.padding(horizontal = 16.dp),
                )
                PuzzleColours.entries.forEach { choice ->
                    val (title, summary) = when (choice) {
                        PuzzleColours.Standard -> "Standard" to null
                        PuzzleColours.MaterialYou -> "Material You" to "Taken from the app's own colours"
                        PuzzleColours.ColourBlind -> "Colour-blind friendly" to
                            "Colours that stay apart for the common kinds of colour blindness"
                        PuzzleColours.HighContrast -> "High contrast" to null
                        PuzzleColours.Custom -> "Custom" to "Your own choice of every colour"
                    }
                    Row(
                        modifier = Modifier
                            .fillMaxWidth()
                            .selectable(
                                selected = settings.puzzleColours == choice,
                                role = Role.RadioButton,
                                onClick = { settings.updatePuzzleColours(choice) },
                            )
                            .padding(horizontal = 16.dp, vertical = 6.dp),
                        verticalAlignment = Alignment.CenterVertically,
                    ) {
                        RadioButton(selected = settings.puzzleColours == choice, onClick = null)
                        Column(Modifier.weight(1f).padding(start = 16.dp)) {
                            Text(title, style = MaterialTheme.typography.bodyLarge)
                            if (summary != null) {
                                Text(
                                    summary,
                                    style = MaterialTheme.typography.bodyMedium,
                                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                                )
                            }
                        }
                        if (choice == PuzzleColours.Custom) {
                            TextButton(
                                onClick = {
                                    settings.updatePuzzleColours(PuzzleColours.Custom)
                                    onCustomColours()
                                },
                            ) { Text("Edit") }
                        }
                    }
                }
            }
            SwitchRow(
                "Use wallpaper colours",
                "Match the app's buttons and bars to your device colours (Android 12 and later)",
                settings.dynamicColour,
                settings::updateDynamicColour,
            )
            SwitchRow(
                "Victory flash",
                "Flash the board when a puzzle is completed",
                settings.victoryFlash,
                settings::updateVictoryFlash,
            )

            Header("Controls")
            SwitchRow(
                "Arrow keys",
                "Show on-screen arrow keys for puzzles that support a keyboard cursor",
                settings.showArrowKeys,
                settings::updateShowArrowKeys,
            )
            SwitchRow(
                "Vibrate on long press",
                null,
                settings.haptics,
                settings::updateHaptics,
            )
            SwitchRow(
                "Control hints",
                "Show a reminder of a puzzle's touch controls when it opens",
                settings.showControlHints,
                settings::updateShowControlHints,
            )
            Column(Modifier.padding(horizontal = 16.dp, vertical = 8.dp)) {
                val ms = settings.longPressMillis
                Text("Long-press delay", style = MaterialTheme.typography.bodyLarge)
                Text(
                    if (ms <= 0) "System default" else "$ms ms",
                    style = MaterialTheme.typography.bodyMedium,
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                )
                Slider(
                    value = if (ms <= 0) 150f else ms.toFloat(),
                    onValueChange = { v ->
                        val rounded = (v / 50f).roundToInt() * 50
                        settings.updateLongPressMillis(if (rounded <= 150) 0 else rounded)
                    },
                    valueRange = 150f..1000f,
                    steps = 16,
                )
            }

            Header("New games")
            SwitchRow(
                "Original generators",
                "Make every board the way other versions of the collection do, so that a random seed " +
                    "gives the same board there and here. Large boards can then take minutes to make, " +
                    "or never finish: Undead above 54 squares, Magnets above about 15x15, Filling above " +
                    "20x20, Pearl above 100 squares, Tents above about 22x22, Signpost above about 25x25, " +
                    "Galaxies above 25x25 (20x20 at Unreasonable), Map above about 300 regions, " +
                    "Tracks above 30x30 (20x20 at Hard), " +
                    "Solo jigsaws above 12, " +
                    "Pattern above about 40x40. Bridges above 40x40 comes out nearly empty.",
                settings.originalGenerators,
                settings::updateOriginalGenerators,
            )

            Header("Display")
            Column(Modifier.padding(horizontal = 16.dp, vertical = 8.dp)) {
                Text("Minimap", style = MaterialTheme.typography.bodyLarge)
                Text(
                    "A small map of the whole board, with the part on screen marked, when the board is " +
                        "zoomed in beyond the screen. Drag it to move it. Tap it to put it away for a few " +
                        "seconds, or twice to put it away until the board next moves.",
                    style = MaterialTheme.typography.bodyMedium,
                    color = MaterialTheme.colorScheme.onSurfaceVariant,
                )
                SingleChoiceSegmentedButtonRow(Modifier.fillMaxWidth().padding(top = 8.dp)) {
                    val modes = MinimapMode.entries
                    modes.forEachIndexed { i, mode ->
                        SegmentedButton(
                            selected = settings.minimapMode == mode,
                            onClick = { settings.updateMinimapMode(mode) },
                            shape = SegmentedButtonDefaults.itemShape(index = i, count = modes.size),
                        ) {
                            Text(
                                when (mode) {
                                    MinimapMode.Always -> "Always"
                                    MinimapMode.WhileMoving -> "While moving"
                                    MinimapMode.Never -> "Never"
                                },
                            )
                        }
                    }
                }
            }
            SwitchRow(
                "Keep screen on",
                "Stop the screen dimming while a puzzle is open",
                settings.keepScreenOn,
                settings::updateKeepScreenOn,
            )
            SwitchRow(
                "App icon shows the last puzzle",
                "Change the app's icon on the home screen to the puzzle you played last. " +
                    "It changes when you leave the app, and the launcher may take a moment to show it",
                settings.iconFollowsGame,
                settings::updateIconFollowsGame,
            )

            Header("Accessibility")
            SwitchRow(
                "Dots for numbers",
                "Draw the numbers on the board as dots, like the faces of dice, one group for each digit",
                settings.dotsForNumbers,
                settings::updateDotsForNumbers,
            )
            SwitchRow(
                "Icons for labels",
                "Where digits or letters are only symbols that have to differ, as in Solo, draw each as a shape",
                settings.iconsForLabels,
                settings::updateIconsForLabels,
            )
        }
    }
}

@Composable
private fun Header(text: String) {
    Text(
        text,
        style = MaterialTheme.typography.titleSmall,
        color = MaterialTheme.colorScheme.primary,
        modifier = Modifier.padding(start = 16.dp, end = 16.dp, top = 20.dp, bottom = 4.dp),
    )
}

@Composable
private fun SwitchRow(title: String, summary: String?, checked: Boolean, onChange: (Boolean) -> Unit) {
    Row(
        modifier = Modifier.fillMaxWidth().clickable { onChange(!checked) }.padding(horizontal = 16.dp, vertical = 10.dp),
        verticalAlignment = Alignment.CenterVertically,
    ) {
        Column(Modifier.weight(1f).padding(end = 16.dp)) {
            Text(title, style = MaterialTheme.typography.bodyLarge)
            if (summary != null) {
                Text(summary, style = MaterialTheme.typography.bodyMedium, color = MaterialTheme.colorScheme.onSurfaceVariant)
            }
        }
        Switch(checked = checked, onCheckedChange = onChange)
    }
}
