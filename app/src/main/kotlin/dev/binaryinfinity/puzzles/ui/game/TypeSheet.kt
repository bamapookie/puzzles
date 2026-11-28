package dev.binaryinfinity.puzzles.ui.game

import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.navigationBarsPadding
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.verticalScroll
import androidx.compose.material.icons.Icons
import androidx.compose.material.icons.filled.BookmarkAdd
import androidx.compose.material.icons.filled.Check
import androidx.compose.material.icons.filled.Delete
import androidx.compose.material.icons.filled.Tune
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.HorizontalDivider
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.ListItem
import androidx.compose.material3.ListItemDefaults
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.ui.Modifier
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.unit.dp
import dev.binaryinfinity.puzzles.data.CustomPreset
import dev.binaryinfinity.puzzles.engine.Preset

/**
 * Bottom sheet for choosing the game type: the puzzle's presets, the
 * user's saved types, and a way into fully custom parameters.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun TypeSheet(
    presets: List<Preset>,
    customPresets: List<CustomPreset>,
    currentParams: String,
    canConfigure: Boolean,
    onSelect: (String) -> Unit,
    onCustom: () -> Unit,
    onSaveCurrent: () -> Unit,
    onDeletePreset: (CustomPreset) -> Unit,
    onDismiss: () -> Unit,
) {
    val known = customPresets.any { it.params == currentParams } || containsParams(presets, currentParams)
    ModalBottomSheet(onDismissRequest = onDismiss) {
        Column(Modifier.verticalScroll(rememberScrollState()).navigationBarsPadding()) {
            Text(
                "Game type",
                style = MaterialTheme.typography.titleLarge,
                modifier = Modifier.padding(horizontal = 24.dp, vertical = 8.dp),
            )
            if (canConfigure) {
                SheetItem(
                    title = "Custom…",
                    supporting = "Choose any size and difficulty",
                    leading = { Icon(Icons.Filled.Tune, contentDescription = null) },
                    onClick = onCustom,
                )
            }
            if (!known) {
                SheetItem(
                    title = "Save current type",
                    supporting = currentParams,
                    leading = { Icon(Icons.Filled.BookmarkAdd, contentDescription = null) },
                    onClick = onSaveCurrent,
                )
            }
            if (customPresets.isNotEmpty()) {
                SectionHeader("Your types")
                customPresets.forEach { preset ->
                    SheetItem(
                        title = preset.name,
                        supporting = preset.params,
                        selected = preset.params == currentParams,
                        trailing = {
                            IconButton(onClick = { onDeletePreset(preset) }) {
                                Icon(Icons.Filled.Delete, contentDescription = "Delete ${preset.name}")
                            }
                        },
                        onClick = { onSelect(preset.params) },
                    )
                }
            }
            SectionHeader("Presets")
            PresetList(presets, currentParams, onSelect)
            Spacer(Modifier.height(16.dp))
        }
    }
}

private fun containsParams(presets: List<Preset>, params: String): Boolean =
    presets.any { it.params == params || containsParams(it.children, params) }

@Composable
private fun PresetList(presets: List<Preset>, currentParams: String, onSelect: (String) -> Unit) {
    presets.forEach { preset ->
        val params = preset.params
        if (params == null) {
            SectionHeader(preset.title)
            PresetList(preset.children, currentParams, onSelect)
        } else {
            SheetItem(title = preset.title, selected = params == currentParams, onClick = { onSelect(params) })
        }
    }
}

@Composable
private fun SectionHeader(text: String) {
    HorizontalDivider(Modifier.padding(top = 8.dp))
    Text(
        text,
        style = MaterialTheme.typography.labelLarge,
        color = MaterialTheme.colorScheme.primary,
        modifier = Modifier.padding(start = 24.dp, end = 24.dp, top = 12.dp, bottom = 4.dp),
    )
}

@Composable
private fun SheetItem(
    title: String,
    onClick: () -> Unit,
    supporting: String? = null,
    selected: Boolean = false,
    leading: (@Composable () -> Unit)? = null,
    trailing: (@Composable () -> Unit)? = null,
) {
    val supportingContent: (@Composable () -> Unit)? =
        if (supporting != null) ({ Text(supporting, maxLines = 1) }) else null
    val leadingContent: (@Composable () -> Unit)? = when {
        leading != null -> leading
        selected -> ({ Icon(Icons.Filled.Check, contentDescription = "Current type") })
        else -> null
    }
    ListItem(
        headlineContent = { Text(title) },
        supportingContent = supportingContent,
        leadingContent = leadingContent,
        trailingContent = trailing,
        colors = ListItemDefaults.colors(containerColor = Color.Transparent),
        modifier = Modifier.fillMaxWidth().clickable(onClick = onClick).padding(horizontal = 8.dp),
    )
}
