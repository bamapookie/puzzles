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
 *
 * Which entry is enabled is asked of Android each time, not remembered
 * by the app: what the app remembers is carried to a new phone by a
 * backup, and which entries are enabled is not.
 */
object LauncherIcon {
    /** The entry with the app's own icon, the one the manifest enables. */
    private const val APP = "app"

    /** Shows the icon of [puzzleId], or the app's own for null or a puzzle there is no icon for. */
    fun show(context: Context, puzzleId: String?) {
        val wanted = puzzleId?.takeIf { PuzzleCatalog[it] != null } ?: APP
        val pm = context.packageManager
        val shown = (listOf(APP) + PuzzleCatalog.all.map { it.id }).filter { isEnabled(context, pm, it) }
        if (shown == listOf(wanted)) return
        // The new one on before the others off, so that there is never none.
        if (wanted !in shown) setEnabled(context, pm, wanted, true)
        for (entry in shown) if (entry != wanted) setEnabled(context, pm, entry, false)
    }

    private fun isEnabled(context: Context, pm: PackageManager, entry: String): Boolean =
        when (pm.getComponentEnabledSetting(component(context, entry))) {
            PackageManager.COMPONENT_ENABLED_STATE_ENABLED -> true
            // Never set: as the manifest has it.
            PackageManager.COMPONENT_ENABLED_STATE_DEFAULT -> entry == APP
            else -> false
        }

    // The aliases are named in the app's namespace, which a debug build's
    // package name differs from.
    private fun component(context: Context, entry: String) =
        ComponentName(context.packageName, "dev.binaryinfinity.puzzles.icon.$entry")

    private fun setEnabled(context: Context, pm: PackageManager, entry: String, enabled: Boolean) {
        pm.setComponentEnabledSetting(
            component(context, entry),
            if (enabled) PackageManager.COMPONENT_ENABLED_STATE_ENABLED else PackageManager.COMPONENT_ENABLED_STATE_DISABLED,
            PackageManager.DONT_KILL_APP,
        )
    }
}
