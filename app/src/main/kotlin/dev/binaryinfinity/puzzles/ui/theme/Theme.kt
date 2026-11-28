package dev.binaryinfinity.puzzles.ui.theme

import android.os.Build
import androidx.compose.foundation.isSystemInDarkTheme
import androidx.compose.material3.MaterialTheme
import androidx.compose.material3.darkColorScheme
import androidx.compose.material3.dynamicDarkColorScheme
import androidx.compose.material3.dynamicLightColorScheme
import androidx.compose.material3.lightColorScheme
import androidx.compose.runtime.Composable
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.platform.LocalContext
import dev.binaryinfinity.puzzles.data.ThemeMode

private val LightColours = lightColorScheme(
    primary = Color(0xFF2F6A4F),
    onPrimary = Color.White,
    primaryContainer = Color(0xFFB3F1CE),
    onPrimaryContainer = Color(0xFF002114),
    secondary = Color(0xFF4D6357),
    secondaryContainer = Color(0xFFCFE9D8),
    tertiary = Color(0xFF3D6373),
    tertiaryContainer = Color(0xFFC1E8FB),
    background = Color(0xFFF7FAF5),
    surface = Color(0xFFF7FAF5),
)

private val DarkColours = darkColorScheme(
    primary = Color(0xFF98D4B3),
    onPrimary = Color(0xFF003824),
    primaryContainer = Color(0xFF145138),
    onPrimaryContainer = Color(0xFFB3F1CE),
    secondary = Color(0xFFB4CCBC),
    secondaryContainer = Color(0xFF364B40),
    tertiary = Color(0xFFA5CCDE),
    tertiaryContainer = Color(0xFF244C5A),
    background = Color(0xFF101411),
    surface = Color(0xFF101411),
)

@Composable
fun isDarkTheme(mode: ThemeMode): Boolean = when (mode) {
    ThemeMode.System -> isSystemInDarkTheme()
    ThemeMode.Light -> false
    ThemeMode.Dark -> true
}

@Composable
fun PuzzlesTheme(mode: ThemeMode, dynamicColour: Boolean, content: @Composable () -> Unit) {
    val dark = isDarkTheme(mode)
    val colours = when {
        dynamicColour && Build.VERSION.SDK_INT >= Build.VERSION_CODES.S -> {
            val context = LocalContext.current
            if (dark) dynamicDarkColorScheme(context) else dynamicLightColorScheme(context)
        }
        dark -> DarkColours
        else -> LightColours
    }
    MaterialTheme(colorScheme = colours, content = content)
}
