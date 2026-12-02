package dev.binaryinfinity.puzzles

import android.content.ComponentName
import android.content.Context
import android.content.pm.PackageManager
import dev.binaryinfinity.puzzles.catalog.PuzzleCatalog

/**
 * The app's icon on the home screen, which can be that of the puzzle last
 * played. Android has no way to change an icon as such: the manifest has
 * one launcher entry (an alias of the activity) for each icon, and
 * exactly one of them is enabled at a time.
 *
 * Launchers take a moment to notice, and some put the icon back in the
 * app list's order or briefly drop it from a folder, so this is only
 * done when the app is leaving the screen and only when the icon is
 * actually to change.
 */
object LauncherIcon {
    private const val PREFS = "launcher_icon"
    private const val KEY = "shown"

    /** The entry with the app's own icon. */
    private const val APP = "app"

    /** Shows the icon of [puzzleId], or the app's own for null or a puzzle there is no icon for. */
    fun show(context: Context, puzzleId: String?) {
        val wanted = puzzleId?.takeIf { PuzzleCatalog[it] != null } ?: APP
        val prefs = context.getSharedPreferences(PREFS, Context.MODE_PRIVATE)
        val shown = prefs.getString(KEY, APP) ?: APP
        if (wanted == shown) return
        val pm = context.packageManager
        // The new one on before the old one off, so that there is never none.
        setEnabled(context, pm, wanted, true)
        setEnabled(context, pm, shown, false)
        prefs.edit().putString(KEY, wanted).apply()
    }

    private fun setEnabled(context: Context, pm: PackageManager, entry: String, enabled: Boolean) {
        pm.setComponentEnabledSetting(
            // The aliases are named in the app's namespace, which a debug
            // build's package name differs from.
            ComponentName(context.packageName, "dev.binaryinfinity.puzzles.icon.$entry"),
            if (enabled) PackageManager.COMPONENT_ENABLED_STATE_ENABLED else PackageManager.COMPONENT_ENABLED_STATE_DISABLED,
            PackageManager.DONT_KILL_APP,
        )
    }
}
