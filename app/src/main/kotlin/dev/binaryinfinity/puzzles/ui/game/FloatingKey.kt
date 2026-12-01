package dev.binaryinfinity.puzzles.ui.game

import androidx.compose.foundation.ExperimentalFoundationApi
import androidx.compose.foundation.combinedClickable
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.defaultMinSize
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Surface
import androidx.compose.material3.minimumInteractiveComponentSize
import androidx.compose.runtime.Composable
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.dp

/** How far the game's buttons stand off the board. */
internal val FloatingKeyElevation = 4.dp

internal val FloatingKeyShape = RoundedCornerShape(14.dp)

/**
 * One of the game screen's buttons: a small floating action button that
 * sits over the board on its own, with a shadow to lift it off whatever the
 * puzzle has drawn underneath.
 *
 * Material's own floating action button cannot be disabled, which undo and
 * redo need, and is larger than a row of sixteen digits has room for, so
 * this is built on [Surface] in the same shape and colours.
 */
@OptIn(ExperimentalFoundationApi::class)
@Composable
internal fun FloatingKey(
    onClick: () -> Unit,
    modifier: Modifier = Modifier,
    enabled: Boolean = true,
    emphasised: Boolean = false,
    horizontalPadding: Dp = 0.dp,
    onLongClick: (() -> Unit)? = null,
    content: @Composable () -> Unit,
) {
    val scheme = MaterialTheme.colorScheme
    val container = when {
        !enabled -> scheme.surfaceVariant.copy(alpha = 0.7f)
        emphasised -> scheme.primary
        else -> scheme.primaryContainer
    }
    val onContainer = when {
        !enabled -> scheme.onSurface.copy(alpha = 0.38f)
        emphasised -> scheme.onPrimary
        else -> scheme.onPrimaryContainer
    }
    Surface(
        modifier = modifier.minimumInteractiveComponentSize().defaultMinSize(minWidth = 44.dp).height(44.dp),
        shape = FloatingKeyShape,
        color = container,
        contentColor = onContainer,
        shadowElevation = if (enabled) FloatingKeyElevation else 0.dp,
    ) {
        Box(
            Modifier
                .combinedClickable(enabled = enabled, role = Role.Button, onLongClick = onLongClick, onClick = onClick)
                .padding(horizontal = horizontalPadding),
            contentAlignment = Alignment.Center,
        ) { content() }
    }
}
