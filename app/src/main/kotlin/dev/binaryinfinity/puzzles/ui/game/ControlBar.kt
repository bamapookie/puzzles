package dev.binaryinfinity.puzzles.ui.game

import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.shape.CircleShape
import androidx.compose.material.icons.Icons
import androidx.compose.material.icons.automirrored.filled.Backspace
import androidx.compose.material.icons.automirrored.filled.Redo
import androidx.compose.material.icons.automirrored.filled.Undo
import androidx.compose.material.icons.filled.KeyboardArrowDown
import androidx.compose.material.icons.filled.KeyboardArrowUp
import androidx.compose.material.icons.automirrored.filled.KeyboardArrowLeft
import androidx.compose.material.icons.automirrored.filled.KeyboardArrowRight
import androidx.compose.material.icons.filled.NorthEast
import androidx.compose.material.icons.filled.NorthWest
import androidx.compose.material.icons.filled.SouthEast
import androidx.compose.material.icons.filled.SouthWest
import androidx.compose.material.icons.filled.ZoomOutMap
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.SegmentedButton
import androidx.compose.material3.SegmentedButtonDefaults
import androidx.compose.material3.SingleChoiceSegmentedButtonRow
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.vector.ImageVector
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import dev.binaryinfinity.puzzles.engine.GameKey
import dev.binaryinfinity.puzzles.engine.KeyLayout
import dev.binaryinfinity.puzzles.engine.Keys

/**
 * The controls at the foot of the screen: the puzzle's own keys (digits,
 * "Mark", and so on), optional arrow keys, undo/redo and the tap-mode
 * switch. They float over the board, each button on its own, with nothing
 * behind them.
 */
@OptIn(ExperimentalLayoutApi::class)
@Composable
fun ControlBar(
    layout: KeyLayout?,
    showArrows: Boolean,
    canUndo: Boolean,
    canRedo: Boolean,
    swapButtons: Boolean,
    zoomed: Boolean,
    onKey: (Int) -> Unit,
    onSwapButtons: (Boolean) -> Unit,
    onResetZoom: () -> Unit,
    modifier: Modifier = Modifier,
) {
    val arrows = showArrows && layout != null && layout.hasArrows
    val keys = layout?.keys.orEmpty().filter { arrows || !it.needsArrows }
    Column(
        modifier = modifier.fillMaxWidth().padding(horizontal = 8.dp, vertical = 6.dp),
        verticalArrangement = Arrangement.spacedBy(6.dp),
    ) {
        if (keys.isNotEmpty()) {
            FlowRow(
                modifier = Modifier.fillMaxWidth(),
                horizontalArrangement = Arrangement.spacedBy(6.dp, Alignment.CenterHorizontally),
                verticalArrangement = Arrangement.spacedBy(6.dp),
            ) {
                keys.forEach { key -> GameKeyButton(key, onKey) }
            }
        }
        Row(
            modifier = Modifier.fillMaxWidth(),
            verticalAlignment = Alignment.CenterVertically,
        ) {
            FloatingKey(onClick = { onKey(Keys.UI_UNDO) }, enabled = canUndo) {
                Icon(Icons.AutoMirrored.Filled.Undo, contentDescription = "Undo")
            }
            Spacer(Modifier.width(6.dp))
            FloatingKey(onClick = { onKey(Keys.UI_REDO) }, enabled = canRedo) {
                Icon(Icons.AutoMirrored.Filled.Redo, contentDescription = "Redo")
            }
            if (zoomed) {
                Spacer(Modifier.width(6.dp))
                FloatingKey(onClick = onResetZoom) {
                    Icon(Icons.Filled.ZoomOutMap, contentDescription = "Fit puzzle to screen")
                }
            }
            Spacer(Modifier.weight(1f))
            Surface(shape = CircleShape, shadowElevation = FloatingKeyElevation) {
                SingleChoiceSegmentedButtonRow {
                    SegmentedButton(
                        selected = !swapButtons,
                        onClick = { onSwapButtons(false) },
                        shape = SegmentedButtonDefaults.itemShape(index = 0, count = 2),
                        icon = {},
                    ) { Text("Primary") }
                    SegmentedButton(
                        selected = swapButtons,
                        onClick = { onSwapButtons(true) },
                        shape = SegmentedButtonDefaults.itemShape(index = 1, count = 2),
                        icon = {},
                    ) { Text("Secondary") }
                }
            }
        }
        if (arrows && layout != null) {
            ArrowPad(layout, onKey, Modifier.align(Alignment.CenterHorizontally))
        }
    }
}

@Composable
private fun GameKeyButton(key: GameKey, onKey: (Int) -> Unit) {
    if (key.button == Keys.BACKSPACE) {
        FloatingKey(onClick = { onKey(key.button) }) {
            Icon(Icons.AutoMirrored.Filled.Backspace, contentDescription = "Clear", modifier = Modifier.size(20.dp))
        }
    } else {
        val single = key.label.length <= 1
        FloatingKey(onClick = { onKey(key.button) }, horizontalPadding = if (single) 0.dp else 12.dp) {
            Text(
                key.label,
                fontSize = if (single) 20.sp else 14.sp,
                fontWeight = FontWeight.SemiBold,
                maxLines = 1,
            )
        }
    }
}

@Composable
private fun ArrowPad(layout: KeyLayout, onKey: (Int) -> Unit, modifier: Modifier = Modifier) {
    val diag = layout.hasDiagonals
    fun pad(c: Char) = Keys.MOD_NUM_KEYPAD or c.code
    Column(modifier, verticalArrangement = Arrangement.spacedBy(6.dp), horizontalAlignment = Alignment.CenterHorizontally) {
        Row(horizontalArrangement = Arrangement.spacedBy(6.dp)) {
            if (diag) ArrowButton(Icons.Filled.NorthWest, "Up-left") { onKey(pad('7')) }
            else if (layout.arrowMode >= 3) TextPadButton("B") { onKey(Keys.CURSOR_SELECT2) }
            else PadSpacer()
            ArrowButton(Icons.Filled.KeyboardArrowUp, "Up") { onKey(if (diag) pad('8') else Keys.CURSOR_UP) }
            if (diag) ArrowButton(Icons.Filled.NorthEast, "Up-right") { onKey(pad('9')) }
            else if (layout.arrowMode >= 2) TextPadButton("A") { onKey(Keys.CURSOR_SELECT) }
            else PadSpacer()
        }
        Row(horizontalArrangement = Arrangement.spacedBy(6.dp)) {
            ArrowButton(Icons.AutoMirrored.Filled.KeyboardArrowLeft, "Left") { onKey(if (diag) pad('4') else Keys.CURSOR_LEFT) }
            ArrowButton(Icons.Filled.KeyboardArrowDown, "Down") { onKey(if (diag) pad('2') else Keys.CURSOR_DOWN) }
            ArrowButton(Icons.AutoMirrored.Filled.KeyboardArrowRight, "Right") { onKey(if (diag) pad('6') else Keys.CURSOR_RIGHT) }
        }
        if (diag) {
            Row(horizontalArrangement = Arrangement.spacedBy(6.dp)) {
                ArrowButton(Icons.Filled.SouthWest, "Down-left") { onKey(pad('1')) }
                PadSpacer()
                ArrowButton(Icons.Filled.SouthEast, "Down-right") { onKey(pad('3')) }
            }
        }
    }
}

@Composable
private fun PadSpacer() = Box(Modifier.size(width = 56.dp, height = 44.dp))

@Composable
private fun ArrowButton(icon: ImageVector, description: String, onClick: () -> Unit) {
    FloatingKey(onClick = onClick, modifier = Modifier.width(56.dp)) { Icon(icon, contentDescription = description) }
}

@Composable
private fun TextPadButton(label: String, onClick: () -> Unit) {
    FloatingKey(onClick = onClick, modifier = Modifier.width(56.dp)) {
        Text(label, style = MaterialTheme.typography.titleMedium)
    }
}
