package dev.binaryinfinity.puzzles.ui.settings

import androidx.activity.compose.BackHandler
import androidx.compose.foundation.Image
import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxWithConstraints
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.foundation.verticalScroll
import androidx.compose.material.icons.Icons
import androidx.compose.material.icons.automirrored.filled.ArrowBack
import androidx.compose.material3.AlertDialog
import androidx.compose.material3.DropdownMenu
import androidx.compose.material3.DropdownMenuItem
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.OutlinedButton
import androidx.compose.material3.OutlinedTextField
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Slider
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.material3.TopAppBar
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableFloatStateOf
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.asImageBitmap
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.unit.dp
import dev.binaryinfinity.puzzles.catalog.PuzzleCatalog
import dev.binaryinfinity.puzzles.data.SaveStore
import dev.binaryinfinity.puzzles.data.Settings
import dev.binaryinfinity.puzzles.ui.chooser.Thumbnails
import dev.binaryinfinity.puzzles.ui.theme.BasePalette
import dev.binaryinfinity.puzzles.ui.theme.Themes

/** The themes a custom one can be started from: what they are called, and their names in the file. */
private val STARTS = listOf(
    "Standard, light" to "light",
    "Standard, dark" to "dark",
    "Colour-blind friendly, light" to "colourblind-light",
    "Colour-blind friendly, dark" to "colourblind-dark",
    "High contrast, light" to "contrast-light",
    "High contrast, dark" to "contrast-dark",
)

/**
 * Where every base colour of the custom theme is chosen, with a puzzle
 * of the user's choice drawn in the colours as they stand.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun CustomColoursScreen(settings: Settings, store: SaveStore, dark: Boolean, onBack: () -> Unit) {
    BackHandler(onBack = onBack)
    var palette by remember {
        mutableStateOf(BasePalette.decode(settings.customColours) ?: Themes.builtIn(if (dark) "dark" else "light"))
    }
    var puzzleId by remember { mutableStateOf(settings.lastPlayed ?: "solo") }
    var editing by remember { mutableIntStateOf(-1) }
    var startMenu by remember { mutableStateOf(false) }
    var puzzleMenu by remember { mutableStateOf(false) }

    fun change(next: BasePalette) {
        palette = next
        settings.updateCustomColours(next.encode())
    }

    Scaffold(
        topBar = {
            TopAppBar(
                title = { Text("Custom colours") },
                navigationIcon = {
                    IconButton(onClick = onBack) { Icon(Icons.AutoMirrored.Filled.ArrowBack, contentDescription = "Back") }
                },
                actions = {
                    Box {
                        TextButton(onClick = { startMenu = true }) { Text("Start from") }
                        DropdownMenu(expanded = startMenu, onDismissRequest = { startMenu = false }) {
                            STARTS.forEach { (title, name) ->
                                DropdownMenuItem(
                                    text = { Text(title) },
                                    onClick = {
                                        startMenu = false
                                        change(Themes.builtIn(name))
                                    },
                                )
                            }
                        }
                    }
                },
            )
        },
    ) { inner ->
        BoxWithConstraints(Modifier.padding(inner).fillMaxSize()) {
            // The sample stays put while the colours scroll under it, where there is room for both.
            // In a short window (a phone on its side, split screen) the sample scrolls away with them.
            val pinned = maxHeight >= 480.dp
            val pageScroll = rememberScrollState()
            val listScroll = rememberScrollState()
            Column(if (pinned) Modifier.fillMaxSize() else Modifier.fillMaxSize().verticalScroll(pageScroll)) {
                Column(
                    Modifier.fillMaxWidth().padding(horizontal = 16.dp, vertical = 8.dp),
                    horizontalAlignment = Alignment.CenterHorizontally,
                ) {
                    Box {
                        OutlinedButton(onClick = { puzzleMenu = true }) {
                            Text("Sample: " + (PuzzleCatalog[puzzleId]?.displayName ?: puzzleId))
                        }
                        DropdownMenu(expanded = puzzleMenu, onDismissRequest = { puzzleMenu = false }) {
                            PuzzleCatalog.all.forEach { info ->
                                DropdownMenuItem(
                                    text = { Text(info.displayName) },
                                    onClick = {
                                        puzzleMenu = false
                                        puzzleId = info.id
                                    },
                                )
                            }
                        }
                    }
                    val sizePx = with(LocalDensity.current) { 200.dp.roundToPx() }
                    val sample = remember(palette, puzzleId, sizePx) {
                        Thumbnails.sample(store, puzzleId, sizePx, palette)?.asImageBitmap()
                    }
                    Box(
                        Modifier
                            .padding(top = 8.dp)
                            .size(200.dp)
                            .background(Color(palette.background), RoundedCornerShape(12.dp))
                            .border(1.dp, MaterialTheme.colorScheme.outlineVariant, RoundedCornerShape(12.dp)),
                        contentAlignment = Alignment.Center,
                    ) {
                        if (sample != null) {
                            Image(sample, contentDescription = "The puzzle in these colours", Modifier.size(192.dp))
                        }
                    }
                }
                Column(if (pinned) Modifier.weight(1f).verticalScroll(listScroll) else Modifier) {
                    BasePalette.LABELS.forEachIndexed { i, label ->
                        Row(
                            modifier = Modifier
                                .fillMaxWidth()
                                .clickable(role = Role.Button) { editing = i }
                                .padding(horizontal = 16.dp, vertical = 8.dp),
                            verticalAlignment = Alignment.CenterVertically,
                        ) {
                            Swatch(palette.colours[i], Modifier.size(36.dp))
                            Text(label, Modifier.weight(1f).padding(start = 16.dp), style = MaterialTheme.typography.bodyLarge)
                            Text(
                                hex(palette.colours[i]),
                                style = MaterialTheme.typography.bodyMedium,
                                color = MaterialTheme.colorScheme.onSurfaceVariant,
                            )
                        }
                    }
                }
            }
        }
    }

    if (editing >= 0) {
        val index = editing
        ColourDialog(
            title = BasePalette.LABELS[index],
            initial = palette.colours[index],
            onDismiss = { editing = -1 },
            onChosen = {
                editing = -1
                change(palette.replacing(index, it))
            },
        )
    }
}

private fun hex(colour: Int) = "#%06X".format(colour and 0xFFFFFF)

@Composable
private fun Swatch(colour: Int, modifier: Modifier = Modifier) {
    Box(
        modifier
            .background(Color(colour), RoundedCornerShape(8.dp))
            .border(1.dp, MaterialTheme.colorScheme.outline, RoundedCornerShape(8.dp)),
    )
}

/** Chooses one colour, by hue, saturation and brightness or by its hex code. */
@Composable
private fun ColourDialog(title: String, initial: Int, onDismiss: () -> Unit, onChosen: (Int) -> Unit) {
    val start = remember(initial) { FloatArray(3).also { android.graphics.Color.colorToHSV(initial, it) } }
    var hue by remember { mutableFloatStateOf(start[0]) }
    var saturation by remember { mutableFloatStateOf(start[1]) }
    var value by remember { mutableFloatStateOf(start[2]) }
    var text by remember { mutableStateOf(hex(initial)) }

    fun current() = android.graphics.Color.HSVToColor(floatArrayOf(hue, saturation, value))

    AlertDialog(
        onDismissRequest = onDismiss,
        title = { Text(title) },
        text = {
            Column {
                Swatch(current(), Modifier.fillMaxWidth().height(48.dp))
                Channel("Hue", hue, 0f..360f) {
                    hue = it
                    text = hex(current())
                }
                Channel("Saturation", saturation, 0f..1f) {
                    saturation = it
                    text = hex(current())
                }
                Channel("Brightness", value, 0f..1f) {
                    value = it
                    text = hex(current())
                }
                OutlinedTextField(
                    value = text,
                    onValueChange = { typed ->
                        text = typed.take(7)
                        val digits = typed.removePrefix("#")
                        if (digits.length == 6) {
                            digits.toIntOrNull(16)?.let { rgb ->
                                val hsv = FloatArray(3)
                                android.graphics.Color.colorToHSV(rgb or 0xFF000000.toInt(), hsv)
                                hue = hsv[0]
                                saturation = hsv[1]
                                value = hsv[2]
                            }
                        }
                    },
                    label = { Text("Hex code") },
                    singleLine = true,
                    modifier = Modifier.padding(top = 8.dp),
                )
            }
        },
        confirmButton = { TextButton(onClick = { onChosen(current()) }) { Text("OK") } },
        dismissButton = { TextButton(onClick = onDismiss) { Text("Cancel") } },
    )
}

@Composable
private fun Channel(label: String, value: Float, range: ClosedFloatingPointRange<Float>, onChange: (Float) -> Unit) {
    Text(label, style = MaterialTheme.typography.labelLarge, modifier = Modifier.padding(top = 8.dp))
    Slider(value = value, onValueChange = onChange, valueRange = range)
}
