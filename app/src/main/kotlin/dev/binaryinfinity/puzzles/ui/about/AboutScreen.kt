package dev.binaryinfinity.puzzles.ui.about

import androidx.activity.compose.BackHandler
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.rememberScrollState
import androidx.compose.foundation.verticalScroll
import androidx.compose.material.icons.Icons
import androidx.compose.material.icons.automirrored.filled.ArrowBack
import androidx.compose.material.icons.automirrored.filled.OpenInNew
import androidx.compose.material3.Card
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.ListItem
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Text
import androidx.compose.material3.TopAppBar
import androidx.compose.runtime.Composable
import androidx.compose.runtime.remember
import androidx.compose.ui.Modifier
import androidx.compose.ui.platform.LocalContext
import androidx.compose.ui.platform.LocalUriHandler
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.unit.dp
import dev.binaryinfinity.puzzles.BuildConfig

private const val TATHAM_URL = "https://www.chiark.greenend.org.uk/~sgtatham/puzzles/"
private const val BOYLE_URL = "https://github.com/chrisboyle/sgtpuzzles"
private const val BOYLE_PLAY_URL = "https://play.google.com/store/apps/details?id=name.boyle.chris.sgtpuzzles"
private const val SOURCE_URL = "https://github.com/bamapookie/puzzles"

/** Credits, links to the projects this app is built on, and the licence. */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun AboutScreen(onBack: () -> Unit) {
    BackHandler(onBack = onBack)
    val context = LocalContext.current
    val licence = remember {
        runCatching { context.assets.open("LICENCE.txt").bufferedReader().use { it.readText() } }.getOrDefault("")
    }
    Scaffold(
        topBar = {
            TopAppBar(
                title = { Text("About") },
                navigationIcon = {
                    IconButton(onClick = onBack) { Icon(Icons.AutoMirrored.Filled.ArrowBack, contentDescription = "Back") }
                },
            )
        },
    ) { inner ->
        Column(
            Modifier.padding(inner).fillMaxSize().verticalScroll(rememberScrollState()).padding(16.dp),
            verticalArrangement = Arrangement.spacedBy(12.dp),
        ) {
            Text("Puzzles", style = MaterialTheme.typography.headlineMedium)
            Text(
                "Version ${BuildConfig.VERSION_NAME}",
                style = MaterialTheme.typography.bodyMedium,
                color = MaterialTheme.colorScheme.onSurfaceVariant,
            )
            Text(
                "A modern Android interface for Simon Tatham's Portable Puzzle Collection. " +
                    "The puzzles themselves, and all of their logic, are Simon Tatham's and his " +
                    "contributors' work. This app builds on Chris Boyle's long-standing Android " +
                    "port, including his touch-friendly changes to the puzzles.",
                style = MaterialTheme.typography.bodyLarge,
            )
            Card(Modifier.fillMaxWidth()) {
                LinkItem("Simon Tatham's Portable Puzzle Collection", "The original puzzles, for many platforms", TATHAM_URL)
                LinkItem("Chris Boyle's Android port", "The app this one is based on (source code)", BOYLE_URL)
                LinkItem("Chris Boyle's port on Google Play", "name.boyle.chris.sgtpuzzles", BOYLE_PLAY_URL)
                LinkItem("This app's source code", "github.com/bamapookie/puzzles", SOURCE_URL)
            }
            Text("Licence", style = MaterialTheme.typography.titleMedium)
            Text(
                "This app is free software under the MIT licence, the same licence as the " +
                    "puzzle collection and Chris Boyle's port.",
                style = MaterialTheme.typography.bodyMedium,
            )
            Text(licence, style = MaterialTheme.typography.bodySmall, fontFamily = FontFamily.Monospace)
        }
    }
}

@Composable
private fun LinkItem(title: String, subtitle: String, url: String) {
    val uriHandler = LocalUriHandler.current
    ListItem(
        headlineContent = { Text(title) },
        supportingContent = { Text(subtitle) },
        trailingContent = {
            IconButton(onClick = { runCatching { uriHandler.openUri(url) } }) {
                Icon(Icons.AutoMirrored.Filled.OpenInNew, contentDescription = "Open $title")
            }
        },
    )
}
