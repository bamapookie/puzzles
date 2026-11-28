package dev.binaryinfinity.puzzles.ui.game

import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.text.KeyboardOptions
import androidx.compose.foundation.verticalScroll
import androidx.compose.material.icons.Icons
import androidx.compose.material.icons.filled.ArrowDropDown
import androidx.compose.material3.AlertDialog
import androidx.compose.material3.DropdownMenu
import androidx.compose.material3.DropdownMenuItem
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.OutlinedTextField
import androidx.compose.material3.Switch
import androidx.compose.material3.Text
import androidx.compose.material3.TextButton
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateListOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.text.input.KeyboardType
import androidx.compose.ui.unit.dp
import dev.binaryinfinity.puzzles.engine.ConfigDialog
import dev.binaryinfinity.puzzles.engine.ConfigItem

/**
 * A dialog built from a puzzle's own description of its options: used
 * for custom game types, per-puzzle preferences and entering a game ID
 * or seed.
 *
 * [onConfirm] returns an error message to display, or null to close.
 */
@Composable
fun PuzzleConfigDialog(
    dialog: ConfigDialog,
    confirmLabel: String,
    onConfirm: (List<ConfigItem>) -> String?,
    onDismiss: () -> Unit,
    footer: String? = null,
) {
    val items = remember(dialog) { mutableStateListOf<ConfigItem>().apply { addAll(dialog.items) } }
    var error by remember(dialog) { mutableStateOf<String?>(null) }
    AlertDialog(
        onDismissRequest = onDismiss,
        title = { Text(dialog.title.ifBlank { "Options" }) },
        text = {
            Column(
                modifier = Modifier.verticalScroll(rememberScrollState()),
                verticalArrangement = Arrangement.spacedBy(12.dp),
            ) {
                items.forEachIndexed { index, item ->
                    when (item) {
                        is ConfigItem.Text -> OutlinedTextField(
                            value = item.value,
                            onValueChange = { items[index] = item.copy(value = it) },
                            label = { Text(item.name) },
                            singleLine = true,
                            keyboardOptions = KeyboardOptions(
                                keyboardType = if (dialog.items.size > 1 && item.value.all { it.isDigit() }) {
                                    KeyboardType.Number
                                } else {
                                    KeyboardType.Ascii
                                },
                            ),
                            modifier = Modifier.fillMaxWidth(),
                        )

                        is ConfigItem.Choice -> ChoiceField(item) { items[index] = item.copy(selected = it) }

                        is ConfigItem.Toggle -> Row(
                            modifier = Modifier.fillMaxWidth()
                                .clickable { items[index] = item.copy(value = !item.value) },
                            verticalAlignment = Alignment.CenterVertically,
                        ) {
                            Text(item.name, modifier = Modifier.weight(1f).padding(end = 12.dp))
                            Switch(checked = item.value, onCheckedChange = { items[index] = item.copy(value = it) })
                        }
                    }
                }
                footer?.let {
                    Text(it, style = MaterialTheme.typography.bodySmall, color = MaterialTheme.colorScheme.onSurfaceVariant)
                }
                error?.let {
                    Text(it, color = MaterialTheme.colorScheme.error, style = MaterialTheme.typography.bodyMedium)
                }
            }
        },
        confirmButton = {
            TextButton(onClick = {
                val result = onConfirm(items.toList())
                if (result == null) onDismiss() else error = result
            }) { Text(confirmLabel) }
        },
        dismissButton = { TextButton(onClick = onDismiss) { Text("Cancel") } },
    )
}

@Composable
private fun ChoiceField(item: ConfigItem.Choice, onSelect: (Int) -> Unit) {
    var expanded by remember { mutableStateOf(false) }
    Box {
        OutlinedTextField(
            value = item.choices.getOrElse(item.selected) { "" },
            onValueChange = {},
            readOnly = true,
            enabled = false,
            label = { Text(item.name) },
            trailingIcon = { Icon(Icons.Filled.ArrowDropDown, contentDescription = null) },
            colors = androidx.compose.material3.OutlinedTextFieldDefaults.colors(
                disabledTextColor = MaterialTheme.colorScheme.onSurface,
                disabledBorderColor = MaterialTheme.colorScheme.outline,
                disabledLabelColor = MaterialTheme.colorScheme.onSurfaceVariant,
                disabledTrailingIconColor = MaterialTheme.colorScheme.onSurfaceVariant,
            ),
            modifier = Modifier.fillMaxWidth().clickable { expanded = true },
        )
        DropdownMenu(expanded = expanded, onDismissRequest = { expanded = false }) {
            item.choices.forEachIndexed { i, choice ->
                DropdownMenuItem(
                    text = { Text(choice) },
                    onClick = {
                        onSelect(i)
                        expanded = false
                    },
                )
            }
        }
    }
}

/** Asks for a short name, e.g. for a saved game type. */
@Composable
fun NameDialog(title: String, initial: String, onConfirm: (String) -> Unit, onDismiss: () -> Unit) {
    var name by remember { mutableStateOf(initial) }
    AlertDialog(
        onDismissRequest = onDismiss,
        title = { Text(title) },
        text = {
            OutlinedTextField(value = name, onValueChange = { name = it }, singleLine = true, label = { Text("Name") })
        },
        confirmButton = {
            TextButton(onClick = { onConfirm(name.trim()) }, enabled = name.isNotBlank()) { Text("Save") }
        },
        dismissButton = { TextButton(onClick = onDismiss) { Text("Cancel") } },
    )
}
