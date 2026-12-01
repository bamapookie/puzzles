package dev.binaryinfinity.puzzles.ui.chooser

import androidx.compose.foundation.Image
import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.PaddingValues
import androidx.compose.foundation.layout.aspectRatio
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.lazy.grid.GridCells
import androidx.compose.foundation.lazy.grid.GridItemSpan
import androidx.compose.foundation.lazy.grid.LazyVerticalGrid
import androidx.compose.foundation.lazy.grid.items
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material.icons.Icons
import androidx.compose.material.icons.filled.Close
import androidx.compose.material.icons.filled.MoreVert
import androidx.compose.material.icons.filled.PlayArrow
import androidx.compose.material.icons.filled.Search
import androidx.compose.material.icons.filled.Star
import androidx.compose.material.icons.filled.StarBorder
import androidx.compose.material3.Card
import androidx.compose.material3.CardDefaults
import androidx.compose.material3.DropdownMenu
import androidx.compose.material3.DropdownMenuItem
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.ExtendedFloatingActionButton
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Surface
import androidx.compose.material3.Text
import androidx.compose.material3.TextField
import androidx.compose.material3.TextFieldDefaults
import androidx.compose.material3.TopAppBar
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.produceState
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.ImageBitmap
import androidx.compose.ui.graphics.asImageBitmap
import androidx.compose.ui.layout.ContentScale
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.text.style.TextOverflow
import androidx.compose.ui.unit.dp
import dev.binaryinfinity.puzzles.catalog.PuzzleCatalog
import dev.binaryinfinity.puzzles.catalog.PuzzleInfo
import dev.binaryinfinity.puzzles.data.SaveStore
import dev.binaryinfinity.puzzles.data.Settings
import dev.binaryinfinity.puzzles.ui.theme.BasePalette

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun ChooserScreen(
    settings: Settings,
    store: SaveStore,
    theme: BasePalette,
    onOpen: (String) -> Unit,
    onSettings: () -> Unit,
    onHelp: () -> Unit,
    onAbout: () -> Unit,
) {
    var searching by remember { mutableStateOf(false) }
    var query by remember { mutableStateOf("") }
    var menuOpen by remember { mutableStateOf(false) }

    val matching = remember(query) {
        val q = query.trim()
        if (q.isEmpty()) {
            PuzzleCatalog.all
        } else {
            PuzzleCatalog.all.filter {
                it.displayName.contains(q, ignoreCase = true) || it.description.contains(q, ignoreCase = true)
            }
        }
    }
    val favourites = matching.filter { it.id in settings.favourites }
    val others = matching.filter { it.id !in settings.favourites }
    val lastPlayed = settings.lastPlayed?.let { PuzzleCatalog[it] }?.takeIf { store.hasSave(it.id) }

    Scaffold(
        topBar = {
            TopAppBar(
                title = {
                    if (searching) {
                        TextField(
                            value = query,
                            onValueChange = { query = it },
                            placeholder = { Text("Search puzzles") },
                            singleLine = true,
                            colors = TextFieldDefaults.colors(
                                focusedContainerColor = Color.Transparent,
                                unfocusedContainerColor = Color.Transparent,
                                focusedIndicatorColor = Color.Transparent,
                                unfocusedIndicatorColor = Color.Transparent,
                            ),
                            modifier = Modifier.fillMaxWidth(),
                        )
                    } else {
                        Text("Puzzles")
                    }
                },
                actions = {
                    if (searching) {
                        IconButton(onClick = { searching = false; query = "" }) {
                            Icon(Icons.Filled.Close, contentDescription = "Close search")
                        }
                    } else {
                        IconButton(onClick = { searching = true }) {
                            Icon(Icons.Filled.Search, contentDescription = "Search")
                        }
                    }
                    Box {
                        IconButton(onClick = { menuOpen = true }) {
                            Icon(Icons.Filled.MoreVert, contentDescription = "More")
                        }
                        DropdownMenu(expanded = menuOpen, onDismissRequest = { menuOpen = false }) {
                            DropdownMenuItem(text = { Text("Settings") }, onClick = { menuOpen = false; onSettings() })
                            DropdownMenuItem(text = { Text("Help") }, onClick = { menuOpen = false; onHelp() })
                            DropdownMenuItem(text = { Text("About") }, onClick = { menuOpen = false; onAbout() })
                        }
                    }
                },
            )
        },
        floatingActionButton = {
            if (lastPlayed != null && !searching) {
                ExtendedFloatingActionButton(
                    onClick = { onOpen(lastPlayed.id) },
                    icon = { Icon(Icons.Filled.PlayArrow, contentDescription = null) },
                    text = { Text("Continue ${lastPlayed.displayName}") },
                )
            }
        },
    ) { inner ->
        LazyVerticalGrid(
            columns = GridCells.Adaptive(minSize = 156.dp),
            contentPadding = PaddingValues(start = 12.dp, end = 12.dp, top = 8.dp, bottom = 96.dp),
            horizontalArrangement = Arrangement.spacedBy(12.dp),
            verticalArrangement = Arrangement.spacedBy(12.dp),
            modifier = Modifier.padding(inner).fillMaxSize(),
        ) {
            if (favourites.isNotEmpty()) {
                item(span = { GridItemSpan(maxLineSpan) }, key = "h-fav") { SectionTitle("Favourites") }
                items(favourites, key = { "f-" + it.id }) { info ->
                    PuzzleCard(info, settings, store, theme, onOpen)
                }
                item(span = { GridItemSpan(maxLineSpan) }, key = "h-all") { SectionTitle("All puzzles") }
            }
            items(others, key = { it.id }) { info ->
                PuzzleCard(info, settings, store, theme, onOpen)
            }
            if (matching.isEmpty()) {
                item(span = { GridItemSpan(maxLineSpan) }) {
                    Text(
                        "No puzzles match “$query”.",
                        modifier = Modifier.padding(24.dp),
                        color = MaterialTheme.colorScheme.onSurfaceVariant,
                    )
                }
            }
        }
    }
}

@Composable
private fun SectionTitle(text: String) {
    Text(
        text,
        style = MaterialTheme.typography.titleSmall,
        color = MaterialTheme.colorScheme.primary,
        modifier = Modifier.padding(start = 4.dp, top = 8.dp),
    )
}

@Composable
private fun PuzzleCard(
    info: PuzzleInfo,
    settings: Settings,
    store: SaveStore,
    theme: BasePalette,
    onOpen: (String) -> Unit,
) {
    val sizePx = with(LocalDensity.current) { 160.dp.roundToPx() }
    val stamp = store.lastModified(info.id)
    val image by produceState<ImageBitmap?>(initialValue = null, info.id, theme, stamp, sizePx) {
        value = Thumbnails.render(store, info.id, sizePx, theme)?.asImageBitmap()
    }
    val favourite = info.id in settings.favourites
    Card(
        onClick = { onOpen(info.id) },
        colors = CardDefaults.cardColors(containerColor = MaterialTheme.colorScheme.surfaceContainer),
    ) {
        Column {
            Box(Modifier.fillMaxWidth().aspectRatio(1f).padding(8.dp)) {
                val shape = RoundedCornerShape(12.dp)
                val bitmap = image
                if (bitmap != null) {
                    Image(
                        bitmap = bitmap,
                        contentDescription = null,
                        contentScale = ContentScale.Crop,
                        modifier = Modifier.fillMaxSize().clip(shape),
                    )
                } else {
                    Box(Modifier.fillMaxSize().clip(shape).background(MaterialTheme.colorScheme.surfaceVariant))
                }
                if (stamp > 0) {
                    Surface(
                        color = MaterialTheme.colorScheme.primary,
                        shape = RoundedCornerShape(8.dp),
                        modifier = Modifier.align(Alignment.BottomStart).padding(6.dp),
                    ) {
                        Text(
                            "In progress",
                            style = MaterialTheme.typography.labelSmall,
                            color = MaterialTheme.colorScheme.onPrimary,
                            modifier = Modifier.padding(horizontal = 6.dp, vertical = 2.dp),
                        )
                    }
                }
                IconButton(
                    onClick = { settings.toggleFavourite(info.id) },
                    modifier = Modifier.align(Alignment.TopEnd).size(40.dp),
                ) {
                    Icon(
                        if (favourite) Icons.Filled.Star else Icons.Filled.StarBorder,
                        contentDescription = if (favourite) "Remove from favourites" else "Add to favourites",
                        tint = if (favourite) MaterialTheme.colorScheme.tertiary else MaterialTheme.colorScheme.outline,
                    )
                }
            }
            Text(
                info.displayName,
                style = MaterialTheme.typography.titleMedium,
                maxLines = 1,
                overflow = TextOverflow.Ellipsis,
                modifier = Modifier.padding(horizontal = 12.dp),
            )
            Text(
                info.description,
                style = MaterialTheme.typography.bodySmall,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
                maxLines = 3,
                overflow = TextOverflow.Ellipsis,
                modifier = Modifier.padding(start = 12.dp, end = 12.dp, top = 2.dp, bottom = 12.dp),
            )
        }
    }
}
