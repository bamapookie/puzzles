package dev.binaryinfinity.puzzles.ui.help

import android.content.Intent
import android.net.Uri
import android.webkit.WebResourceRequest
import android.webkit.WebView
import android.webkit.WebViewClient
import androidx.activity.compose.BackHandler
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.padding
import androidx.compose.material.icons.Icons
import androidx.compose.material.icons.automirrored.filled.ArrowBack
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.Icon
import androidx.compose.material3.IconButton
import androidx.compose.material3.Scaffold
import androidx.compose.material3.Text
import androidx.compose.material3.TopAppBar
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.ui.Modifier
import androidx.compose.ui.viewinterop.AndroidView

private const val BASE = "file:///android_asset/help/"

/**
 * Shows the manual that ships with the puzzle collection (Simon Tatham's
 * documentation, with Chris Boyle's Android notes), entirely offline.
 */
@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun HelpScreen(topic: String, dark: Boolean, onBack: () -> Unit) {
    var webView by remember { mutableStateOf<WebView?>(null) }
    var title by remember { mutableStateOf("Help") }
    val goBack = {
        val w = webView
        if (w != null && w.canGoBack()) w.goBack() else onBack()
    }
    BackHandler(onBack = goBack)
    Scaffold(
        topBar = {
            TopAppBar(
                title = { Text(title, maxLines = 1) },
                navigationIcon = {
                    IconButton(onClick = onBack) { Icon(Icons.AutoMirrored.Filled.ArrowBack, contentDescription = "Close help") }
                },
            )
        },
    ) { inner ->
        AndroidView(
            modifier = Modifier.padding(inner).fillMaxSize(),
            factory = { context ->
                WebView(context).apply {
                    settings.javaScriptEnabled = true
                    settings.allowFileAccess = true
                    setBackgroundColor(if (dark) 0xFF000000.toInt() else 0xFFFFFFFF.toInt())
                    webViewClient = object : WebViewClient() {
                        override fun shouldOverrideUrlLoading(view: WebView, request: WebResourceRequest): Boolean {
                            val url = request.url.toString()
                            if (url.startsWith(BASE)) return false
                            runCatching { context.startActivity(Intent(Intent.ACTION_VIEW, Uri.parse(url))) }
                            return true
                        }

                        override fun onPageFinished(view: WebView, url: String) {
                            // The bundled pages carry a "night" style for dark mode.
                            view.evaluateJavascript(
                                "document.body.className = '${if (dark) "night" else ""}';" +
                                    "document.body.style.padding = '0 12px 24px 12px';",
                                null,
                            )
                            title = view.title?.takeIf { it.isNotBlank() } ?: "Help"
                        }
                    }
                    loadUrl("$BASE$topic.html")
                    webView = this
                }
            },
            onRelease = { it.destroy() },
        )
    }
}
