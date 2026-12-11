package dev.binaryinfinity.puzzles.ui.game

import android.content.ClipData
import android.content.ClipboardManager
import android.content.Context
import android.view.ViewConfiguration
import androidx.activity.compose.BackHandler
import androidx.compose.foundation.background
import androidx.compose.foundation.focusable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxWithConstraints
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.WindowInsets
import androidx.compose.foundation.layout.WindowInsetsSides
import androidx.compose.foundation.layout.asPaddingValues
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.navigationBars
import androidx.compose.foundation.layout.only
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.safeDrawing
import androidx.compose.foundation.layout.statusBars
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.layout.windowInsetsPadding
import androidx.compose.material.icons.Icons
import androidx.compose.material.icons.automirrored.filled.ArrowBack
import androidx.compose.material.icons.filled.MoreVert
import androidx.compose.material.icons.filled.Refresh
import androidx.compose.material.icons.filled.Tune
import androidx.compose.material3.Button
import androidx.compose.material3.Card
import androidx.compose.material3.CardDefaults
import androidx.compose.material3.Checkbox
import androidx.compose.material3.CircularProgressIndicator
import androidx.compose.material3.DropdownMenu
import androidx.compose.material3.DropdownMenuItem
import androidx.compose.material3.HorizontalDivider
import androidx.compose.material3.Icon
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.OutlinedButton
import androidx.compose.material3.SnackbarHost
import androidx.compose.material3.SnackbarHostState
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.DisposableEffect
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableFloatStateOf
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.focus.FocusRequester
import androidx.compose.ui.focus.focusRequester
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.toArgb
import androidx.compose.ui.input.key.KeyEventType
import androidx.compose.ui.input.key.onKeyEvent
import androidx.compose.ui.input.key.type
import androidx.compose.ui.layout.onSizeChanged
import androidx.compose.ui.platform.LocalContext
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.platform.LocalLayoutDirection
import androidx.compose.ui.semantics.LiveRegionMode
import androidx.compose.ui.semantics.liveRegion
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.dp
import androidx.compose.ui.viewinterop.AndroidView
import androidx.lifecycle.Lifecycle
import androidx.lifecycle.LifecycleEventObserver
import androidx.lifecycle.compose.LocalLifecycleOwner
import dev.binaryinfinity.puzzles.engine.ConfigKind
import dev.binaryinfinity.puzzles.engine.Keys
import dev.binaryinfinity.puzzles.ui.theme.BasePalette
import kotlinx.coroutines.launch

@Composable
fun GameScreen(
    session: GameSession,
    theme: BasePalette,
    onBack: () -> Unit,
    onHelp: (String) -> Unit,
    onSettings: () -> Unit,
) {
    val context = LocalContext.current
    val settings = session.settings
    val puzzle = session.puzzle
    val engine = session.engine
    val scope = rememberCoroutineScope()
    val snackbar = remember { SnackbarHostState() }
    var view by remember { mutableStateOf<PuzzleView?>(null) }
    var currentZoom by remember { mutableFloatStateOf(1f) }
    var menuOpen by remember { mutableStateOf(false) }
    var typeSheetOpen by remember { mutableStateOf(false) }
    var configKind by remember { mutableStateOf<ConfigKind?>(null) }
    var namingPreset by remember { mutableStateOf(false) }
    // The value held ready to be put down by touching squares, or 0.
    var armedKey by remember(puzzle?.id) { mutableIntStateOf(0) }
    val canArm = puzzle?.id in VALUE_PUZZLES
    val focusRequester = remember { FocusRequester() }

    BackHandler(onBack = onBack)

    // Pause animations in the background, and save whenever we leave.
    val lifecycleOwner = LocalLifecycleOwner.current
    DisposableEffect(lifecycleOwner, view) {
        val observer = LifecycleEventObserver { _, event ->
            when (event) {
                Lifecycle.Event.ON_PAUSE -> {
                    view?.pauseTimer()
                    session.save()
                }
                Lifecycle.Event.ON_RESUME -> view?.resumeTimer()
                else -> {}
            }
        }
        lifecycleOwner.lifecycle.addObserver(observer)
        onDispose { lifecycleOwner.lifecycle.removeObserver(observer) }
    }

    LaunchedEffect(session.refreshTick) { if (session.refreshTick > 0) view?.refresh() }
    LaunchedEffect(session.flushTick) { if (session.flushTick > 0) view?.flush() }

    // Errors while a game is on screen are shown briefly; with no game they take over the screen.
    LaunchedEffect(session.error, session.hasGame) {
        val message = session.error
        if (message != null && session.hasGame) {
            session.error = null
            snackbar.showSnackbar(message)
        }
    }

    LaunchedEffect(puzzle?.id, session.hasGame) {
        val hint = puzzle?.controlsHint
        if (hint != null && session.hasGame && settings.showControlHints) snackbar.showSnackbar(hint)
    }

    LaunchedEffect(engine) { runCatching { focusRequester.requestFocus() } }

    val density = LocalDensity.current
    // How far the buttons reach over the board, which is drawn behind them.
    var topPx by remember { mutableIntStateOf(0) }
    var bottomPx by remember { mutableIntStateOf(0) }
    var sidePx by remember { mutableIntStateOf(0) }

    BoxWithConstraints(Modifier.fillMaxSize().background(MaterialTheme.colorScheme.background)) {
        val landscape = maxWidth > maxHeight && maxWidth > 600.dp
        // The sides of the board that are covered: by a cutout or the system's
        // buttons, and on a wide screen by the game's buttons, which are at the
        // end of the line, the left when the language reads right to left.
        val direction = LocalLayoutDirection.current
        val safe = WindowInsets.safeDrawing.asPaddingValues()
        val safeLeft = with(density) { safe.calculateLeftPadding(direction).roundToPx() }
        val safeRight = with(density) { safe.calculateRightPadding(direction).roundToPx() }
        val side = if (landscape) sidePx else 0
        val clearLeft = if (direction == LayoutDirection.Rtl) maxOf(safeLeft, side) else safeLeft
        val clearRight = if (direction == LayoutDirection.Rtl) safeRight else maxOf(safeRight, side)

        val keyModifier = Modifier
            .focusRequester(focusRequester)
            .focusable()
            .onKeyEvent { ev ->
                val v = view
                if (v == null || ev.type != KeyEventType.KeyDown) {
                    false
                } else {
                    val key = v.translateKey(ev.nativeKeyEvent)
                    if (key != 0) {
                        v.sendKey(key)
                        true
                    } else {
                        false
                    }
                }
            }

        val accent = MaterialTheme.colorScheme.primary.toArgb()

        // The board has the whole screen, under the buttons and the system bars.
        AndroidView(
            factory = { ctx ->
                PuzzleView(ctx).also { v ->
                    v.listener = object : PuzzleView.Listener {
                        override fun onEngineEvents(events: Int) = session.onEngineEvents(events)
                        override fun onZoomChanged(zoom: Float, canZoom: Boolean) {
                            currentZoom = zoom
                        }
                    }
                    v.minimapPlaceX = settings.minimapPlaceX
                    v.minimapPlaceY = settings.minimapPlaceY
                    v.onMinimapPlaced = settings::updateMinimapPlace
                    view = v
                }
            },
            update = { v ->
                v.swapButtons = session.swapButtons
                v.hapticsEnabled = settings.haptics
                v.glyphs = (if (settings.dotsForNumbers) Keys.GLYPH_DOTS else 0) or
                    (if (settings.iconsForLabels) Keys.GLYPH_ICONS else 0)
                v.keepScreenOn = settings.keepScreenOn
                v.minimapMode = settings.minimapMode
                v.armedKey = if (canArm) armedKey else 0
                v.sendsTaps = puzzle?.id in TAP_PUZZLES
                v.boardName = puzzle?.displayName ?: "Puzzle"
                v.statusText = session.status
                v.minimapAccent = accent
                v.longPressMillis = if (settings.longPressMillis > 0) {
                    settings.longPressMillis.toLong()
                } else {
                    ViewConfiguration.getLongPressTimeout().toLong()
                }
                session.engine?.setFlashAllowed(settings.victoryFlash)
                v.setClearInsets(clearLeft, topPx, clearRight, bottomPx)
                v.bind(session.engine, theme)
            },
            onRelease = { it.release() },
            modifier = Modifier.fillMaxSize().then(keyModifier),
        )

        if (!session.generating && !session.hasGame && session.error != null) {
            Surface(Modifier.fillMaxSize()) {
                ErrorPanel(message = session.error ?: "", onRetry = { session.retryWithDefaults() }, onBack = onBack)
            }
        }

        // The system bars are shaded where they show something, and only then:
        // a hidden bar has no height.
        val barShade = MaterialTheme.colorScheme.scrim.copy(alpha = 0.16f)
        val statusBarHeight = WindowInsets.statusBars.asPaddingValues().calculateTopPadding()
        if (statusBarHeight > 0.dp) {
            Box(Modifier.align(Alignment.TopCenter).fillMaxWidth().height(statusBarHeight).background(barShade))
        }
        val navigationBarHeight = WindowInsets.navigationBars.asPaddingValues().calculateBottomPadding()
        if (navigationBarHeight > 0.dp) {
            Box(Modifier.align(Alignment.BottomCenter).fillMaxWidth().height(navigationBarHeight).background(barShade))
        }

        // The top row of buttons.
        Row(
            modifier = Modifier
                .align(Alignment.TopCenter)
                .fillMaxWidth()
                .onSizeChanged { topPx = it.height }
                .windowInsetsPadding(WindowInsets.safeDrawing.only(WindowInsetsSides.Top + WindowInsetsSides.Horizontal))
                .padding(horizontal = 8.dp, vertical = 6.dp),
            verticalAlignment = Alignment.CenterVertically,
            horizontalArrangement = Arrangement.spacedBy(6.dp),
        ) {
            FloatingKey(onClick = onBack) {
                Icon(Icons.AutoMirrored.Filled.ArrowBack, contentDescription = "Back to all puzzles")
            }
            Box(Modifier.weight(1f)) {
                Surface(
                    shape = FloatingKeyShape,
                    color = MaterialTheme.colorScheme.surfaceVariant,
                    contentColor = MaterialTheme.colorScheme.onSurfaceVariant,
                    shadowElevation = FloatingKeyElevation,
                ) {
                    Column(Modifier.padding(horizontal = 12.dp, vertical = 4.dp)) {
                        Text(
                            puzzle?.displayName ?: "Puzzle",
                            style = MaterialTheme.typography.titleMedium,
                            maxLines = 1,
                            overflow = TextOverflow.Ellipsis,
                        )
                        val type = session.currentTypeName ?: session.currentParams.takeIf { it.isNotEmpty() }
                        // The end of a game is said here, where nothing can be pressed by
                        // accident, rather than on anything laid over the board.
                        val outcome = when {
                            session.generating -> null
                            session.completion > 0 -> "Solved"
                            session.completion < 0 -> "Game over"
                            else -> null
                        }
                        val subtitle = listOfNotNull(outcome, type).joinToString(" · ")
                        if (subtitle.isNotEmpty() && engine != null) {
                            Text(
                                subtitle,
                                style = MaterialTheme.typography.labelMedium,
                                maxLines = 1,
                                overflow = TextOverflow.Ellipsis,
                            )
                        }
                    }
                }
            }
            FloatingKey(onClick = { typeSheetOpen = true }, enabled = engine != null) {
                Icon(Icons.Filled.Tune, contentDescription = "Game type")
            }
            // New Game is the only thing that changes when a game ends: it takes
            // the primary colour, so the next game is one press away.
            FloatingKey(
                onClick = { session.newGame() },
                enabled = puzzle != null && !session.generating,
                emphasised = session.completion != 0,
            ) {
                Icon(Icons.Filled.Refresh, contentDescription = "New game")
            }
            Box {
                FloatingKey(onClick = { menuOpen = true }) {
                    Icon(Icons.Filled.MoreVert, contentDescription = "More")
                }
                        DropdownMenu(expanded = menuOpen, onDismissRequest = { menuOpen = false }) {
                            DropdownMenuItem(
                                text = { Text("Restart") },
                                enabled = engine != null,
                                onClick = { menuOpen = false; session.restart() },
                            )
                            if (engine?.canSolve == true) {
                                DropdownMenuItem(
                                    text = { Text("Solve") },
                                    onClick = {
                                        menuOpen = false
                                        session.solve()?.let { msg -> scope.launch { snackbar.showSnackbar(msg) } }
                                    },
                                )
                            }
                            HorizontalDivider()
                            DropdownMenuItem(
                                text = { Text("Enter game ID…") },
                                enabled = engine != null,
                                onClick = { menuOpen = false; configKind = ConfigKind.Description },
                            )
                            DropdownMenuItem(
                                text = { Text("Enter random seed…") },
                                enabled = engine != null,
                                onClick = { menuOpen = false; configKind = ConfigKind.Seed },
                            )
                            DropdownMenuItem(
                                text = { Text("Copy game ID") },
                                enabled = engine != null,
                                onClick = {
                                    menuOpen = false
                                    engine?.gameId()?.let { id ->
                                        val cm = context.getSystemService(Context.CLIPBOARD_SERVICE) as ClipboardManager
                                        cm.setPrimaryClip(ClipData.newPlainText("Game ID", id))
                                    }
                                },
                            )
                            HorizontalDivider()
                            DropdownMenuItem(
                                text = { Text("Puzzle preferences…") },
                                enabled = engine != null,
                                onClick = { menuOpen = false; configKind = ConfigKind.Preferences },
                            )
                            if (session.keyLayout?.hasArrows == true) {
                                DropdownMenuItem(
                                    text = { Text("Arrow keys") },
                                    trailingIcon = { Checkbox(checked = settings.showArrowKeys, onCheckedChange = null) },
                                    onClick = {
                                        menuOpen = false
                                        settings.updateShowArrowKeys(!settings.showArrowKeys)
                                    },
                                )
                            }
                            DropdownMenuItem(
                                text = { Text("How to play") },
                                enabled = puzzle != null,
                                onClick = { menuOpen = false; puzzle?.let { onHelp(it.id) } },
                            )
                            DropdownMenuItem(text = { Text("Settings") }, onClick = { menuOpen = false; onSettings() })
                        }
            }
        }

        val status: @Composable () -> Unit = {
            if (engine?.wantsStatusBar == true && session.status.isNotEmpty()) {
                Surface(
                    shape = FloatingKeyShape,
                    color = MaterialTheme.colorScheme.surfaceVariant,
                    contentColor = MaterialTheme.colorScheme.onSurfaceVariant,
                    shadowElevation = FloatingKeyElevation,
                    modifier = Modifier.padding(horizontal = 8.dp, vertical = 4.dp),
                ) {
                    Text(
                        session.status,
                        style = MaterialTheme.typography.bodyMedium,
                        maxLines = 1,
                        overflow = TextOverflow.Ellipsis,
                        // A screen reader says it whenever it changes.
                        modifier = Modifier
                            .padding(horizontal = 12.dp, vertical = 6.dp)
                            .semantics { liveRegion = LiveRegionMode.Polite },
                    )
                }
            }
        }

        val controls: @Composable (Modifier) -> Unit = { modifier ->
            ControlBar(
                layout = session.keyLayout,
                showArrows = settings.showArrowKeys,
                canUndo = session.canUndo,
                canRedo = session.canRedo,
                swapButtons = session.swapButtons,
                zoomed = currentZoom > 1.01f,
                armedKey = if (canArm) armedKey else 0,
                canArm = canArm,
                onArm = { key ->
                    armedKey = key
                    if (key != 0 && !settings.armHintShown) {
                        settings.markArmHintShown()
                        scope.launch {
                            snackbar.showSnackbar("Touch squares to put it in. Hold a square for a pencil mark.")
                        }
                    }
                },
                onKey = { view?.sendKey(it) },
                onSwapButtons = { session.updateSwapButtons(it) },
                onResetZoom = { view?.resetZoom() },
                modifier = modifier,
            )
        }

        // The game's own buttons: along the bottom, or down the right-hand side
        // of a wide screen, where the status line keeps the bottom to itself.
        if (landscape) {
            Box(
                Modifier
                    .align(Alignment.BottomStart)
                    .onSizeChanged { bottomPx = it.height }
                    .windowInsetsPadding(
                        WindowInsets.safeDrawing.only(WindowInsetsSides.Bottom + WindowInsetsSides.Start),
                    ),
            ) { status() }
            Box(
                Modifier
                    .align(Alignment.BottomEnd)
                    .onSizeChanged { sidePx = it.width }
                    .windowInsetsPadding(WindowInsets.safeDrawing.only(WindowInsetsSides.Bottom + WindowInsetsSides.End))
                    .width(320.dp),
            ) { controls(Modifier) }
        } else {
            Column(
                Modifier
                    .align(Alignment.BottomCenter)
                    .fillMaxWidth()
                    .onSizeChanged { bottomPx = it.height }
                    .windowInsetsPadding(
                        WindowInsets.safeDrawing.only(WindowInsetsSides.Bottom + WindowInsetsSides.Horizontal),
                    ),
            ) {
                status()
                controls(Modifier)
            }
        }

        SnackbarHost(
            snackbar,
            Modifier.align(Alignment.BottomCenter).padding(bottom = with(density) { bottomPx.toDp() }),
        )

        if (session.generating) {
            GeneratingOverlay(
                onCancel = {
                    session.cancelGeneration()
                    if (!session.hasGame) onBack()
                },
            )
        }
    }

    if (typeSheetOpen && engine != null) {
        TypeSheet(
            presets = session.presets,
            customPresets = session.customPresets,
            currentParams = session.currentParams,
            canConfigure = engine.canConfigure,
            onSelect = { typeSheetOpen = false; session.newGameWithParams(it) },
            onCustom = { typeSheetOpen = false; configKind = ConfigKind.Settings },
            onSaveCurrent = { typeSheetOpen = false; namingPreset = true },
            onDeletePreset = { session.deletePreset(it) },
            onDismiss = { typeSheetOpen = false },
        )
    }

    configKind?.let { kind ->
        val dialog = remember(kind, engine) { session.config(kind) }
        if (dialog == null) {
            configKind = null
        } else {
            PuzzleConfigDialog(
                dialog = dialog,
                confirmLabel = if (kind == ConfigKind.Preferences) "Apply" else "Play",
                onConfirm = { items -> session.applyConfig(kind, items) },
                onDismiss = { configKind = null },
                footer = if (kind == ConfigKind.Settings) {
                    "There are no size limits here. Very large or very hard puzzles can take a while to generate; you can cancel at any time."
                } else {
                    null
                },
            )
        }
    }

    if (namingPreset) {
        NameDialog(
            title = "Save game type",
            initial = session.currentParams,
            onConfirm = { session.saveCurrentAsPreset(it); namingPreset = false },
            onDismiss = { namingPreset = false },
        )
    }
}

/**
 * The puzzles where a value is put in a square: there a value can be held
 * ready (by a long press on its button) and put down with a touch.
 */
private val VALUE_PUZZLES = setOf("solo", "keen", "towers", "unequal", "undead", "filling")

/** Puzzles that answer a tap themselves (see `Keys.TAP`). */
private val TAP_PUZZLES = setOf("guess")


@Composable
private fun GeneratingOverlay(onCancel: () -> Unit) {
    Box(
        Modifier.fillMaxSize().background(Color.Black.copy(alpha = 0.35f)),
        contentAlignment = Alignment.Center,
    ) {
        Card(elevation = CardDefaults.cardElevation(defaultElevation = 8.dp)) {
            Column(
                Modifier.padding(24.dp),
                horizontalAlignment = Alignment.CenterHorizontally,
                verticalArrangement = Arrangement.spacedBy(16.dp),
            ) {
                CircularProgressIndicator()
                Text("Generating puzzle…", style = MaterialTheme.typography.titleMedium)
                OutlinedButton(onClick = onCancel) { Text("Cancel") }
            }
        }
    }
}

@Composable
private fun ErrorPanel(message: String, onRetry: () -> Unit, onBack: () -> Unit) {
    Column(
        Modifier.fillMaxSize().padding(32.dp),
        horizontalAlignment = Alignment.CenterHorizontally,
        verticalArrangement = Arrangement.Center,
    ) {
        Text("Couldn't start the puzzle", style = MaterialTheme.typography.titleLarge)
        Spacer(Modifier.height(8.dp))
        Text(message, style = MaterialTheme.typography.bodyMedium)
        Spacer(Modifier.height(24.dp))
        Row(horizontalArrangement = Arrangement.spacedBy(12.dp)) {
            OutlinedButton(onClick = onBack) { Text("Back") }
            Button(onClick = onRetry) { Text("Try again") }
        }
    }
}
