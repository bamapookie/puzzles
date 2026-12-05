package dev.binaryinfinity.puzzles.data

import android.content.Context
import android.content.SharedPreferences
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.setValue
import dev.binaryinfinity.puzzles.engine.Generator
import org.json.JSONArray
import org.json.JSONObject

enum class ThemeMode { System, Light, Dark }

/**
 * Where the puzzles' colours come from. All but [Custom] have a light
 * and a dark form, chosen by [ThemeMode].
 */
enum class PuzzleColours { Standard, MaterialYou, ColourBlind, HighContrast, Custom }

/** When the small map of a board too large for the screen is shown. */
enum class MinimapMode { Always, WhileMoving, Never }

/** A user-saved game type, e.g. a favourite large custom size. */
data class CustomPreset(val name: String, val params: String)

/**
 * App-wide settings backed by SharedPreferences and exposed as Compose
 * state, so screens recompose when a setting changes.
 */
class Settings(context: Context) {
    private val prefs: SharedPreferences = context.getSharedPreferences("settings", Context.MODE_PRIVATE)

    var themeMode by mutableStateOf(enumPref("theme", ThemeMode.System))
        private set
    var dynamicColour by mutableStateOf(prefs.getBoolean("dynamic_colour", true))
        private set
    var puzzleColours by mutableStateOf(enumPref("puzzle_colours", PuzzleColours.Standard))
        private set

    /** The colours chosen for [PuzzleColours.Custom], as `BasePalette` encodes them, or null. */
    var customColours by mutableStateOf(prefs.getString("custom_colours", null))
        private set
    var showArrowKeys by mutableStateOf(prefs.getBoolean("arrow_keys", false))
        private set
    var keepScreenOn by mutableStateOf(prefs.getBoolean("keep_screen_on", true))
        private set
    var victoryFlash by mutableStateOf(prefs.getBoolean("victory_flash", true))
        private set
    var haptics by mutableStateOf(prefs.getBoolean("haptics", true))
        private set

    /** Accessibility: numbers on the board drawn as dots, as on dice. */
    var dotsForNumbers by mutableStateOf(prefs.getBoolean("dots_for_numbers", false))
        private set

    /** Accessibility: symbols that are only labels drawn as icons. */
    var iconsForLabels by mutableStateOf(prefs.getBoolean("icons_for_labels", false))
        private set

    /** Whether the app's icon on the home screen is that of the puzzle last played. */
    var iconFollowsGame by mutableStateOf(prefs.getBoolean("icon_follows_game", true))
        private set
    var longPressMillis by mutableStateOf(prefs.getInt("long_press_ms", 0))
        private set
    var minimapMode by mutableStateOf(enumPref("minimap", MinimapMode.WhileMoving))
        private set

    /** Where the minimap was dragged to (see `PuzzleView.minimapPlaceX`), negative if nowhere. */
    var minimapPlaceX = prefs.getFloat("minimap_x", -1f)
        private set
    var minimapPlaceY = prefs.getFloat("minimap_y", -1f)
        private set
    var armHintShown by mutableStateOf(prefs.getBoolean("arm_hint_shown", false))
        private set
    var showControlHints by mutableStateOf(prefs.getBoolean("control_hints", true))
        private set
    var originalGenerators by mutableStateOf(prefs.getBoolean("original_generators", false))
        private set
    var favourites by mutableStateOf(prefs.getStringSet("favourites", emptySet())!!.toSet())
        private set
    var lastPlayed by mutableStateOf(prefs.getString("last_played", null))
        private set

    init {
        Generator.originalGenerators = originalGenerators
    }

    fun updateThemeMode(v: ThemeMode) { themeMode = v; prefs.edit().putString("theme", v.name).apply() }
    fun updateDynamicColour(v: Boolean) { dynamicColour = v; prefs.edit().putBoolean("dynamic_colour", v).apply() }
    fun updatePuzzleColours(v: PuzzleColours) {
        puzzleColours = v
        prefs.edit().putString("puzzle_colours", v.name).apply()
    }
    fun updateCustomColours(v: String?) { customColours = v; prefs.edit().putString("custom_colours", v).apply() }
    fun updateShowArrowKeys(v: Boolean) { showArrowKeys = v; prefs.edit().putBoolean("arrow_keys", v).apply() }
    fun updateKeepScreenOn(v: Boolean) { keepScreenOn = v; prefs.edit().putBoolean("keep_screen_on", v).apply() }
    fun updateVictoryFlash(v: Boolean) { victoryFlash = v; prefs.edit().putBoolean("victory_flash", v).apply() }
    fun updateHaptics(v: Boolean) { haptics = v; prefs.edit().putBoolean("haptics", v).apply() }
    fun updateDotsForNumbers(v: Boolean) {
        dotsForNumbers = v
        prefs.edit().putBoolean("dots_for_numbers", v).apply()
    }
    fun updateIconsForLabels(v: Boolean) {
        iconsForLabels = v
        prefs.edit().putBoolean("icons_for_labels", v).apply()
    }
    fun updateIconFollowsGame(v: Boolean) {
        iconFollowsGame = v
        prefs.edit().putBoolean("icon_follows_game", v).apply()
    }
    fun updateLongPressMillis(v: Int) { longPressMillis = v; prefs.edit().putInt("long_press_ms", v).apply() }
    fun updateShowControlHints(v: Boolean) { showControlHints = v; prefs.edit().putBoolean("control_hints", v).apply() }
    fun updateMinimapPlace(x: Float, y: Float) {
        minimapPlaceX = x
        minimapPlaceY = y
        prefs.edit().putFloat("minimap_x", x).putFloat("minimap_y", y).apply()
    }
    fun updateMinimapMode(v: MinimapMode) { minimapMode = v; prefs.edit().putString("minimap", v.name).apply() }
    fun markArmHintShown() { armHintShown = true; prefs.edit().putBoolean("arm_hint_shown", true).apply() }
    fun updateOriginalGenerators(v: Boolean) {
        originalGenerators = v
        Generator.originalGenerators = v
        prefs.edit().putBoolean("original_generators", v).apply()
    }
    fun updateLastPlayed(v: String?) { lastPlayed = v; prefs.edit().putString("last_played", v).apply() }

    fun toggleFavourite(puzzleId: String) {
        favourites = if (puzzleId in favourites) favourites - puzzleId else favourites + puzzleId
        prefs.edit().putStringSet("favourites", favourites).apply()
    }

    // --- Per-puzzle state -------------------------------------------------

    /** Parameters the user last chose for a puzzle; null means defaults. */
    fun lastParams(puzzleId: String): String? = prefs.getString("params_$puzzleId", null)

    fun setLastParams(puzzleId: String, params: String?) {
        prefs.edit().putString("params_$puzzleId", params).apply()
    }

    /** Whether a plain tap sends the secondary button in this puzzle. */
    fun swapButtons(puzzleId: String): Boolean = prefs.getBoolean("swap_$puzzleId", false)

    fun setSwapButtons(puzzleId: String, swap: Boolean) {
        prefs.edit().putBoolean("swap_$puzzleId", swap).apply()
    }

    fun customPresets(puzzleId: String): List<CustomPreset> {
        val raw = prefs.getString("presets_$puzzleId", null) ?: return emptyList()
        return try {
            val arr = JSONArray(raw)
            List(arr.length()) { i ->
                val o = arr.getJSONObject(i)
                CustomPreset(o.getString("name"), o.getString("params"))
            }
        } catch (e: Exception) {
            emptyList()
        }
    }

    fun setCustomPresets(puzzleId: String, presets: List<CustomPreset>) {
        val arr = JSONArray()
        presets.forEach { arr.put(JSONObject().put("name", it.name).put("params", it.params)) }
        prefs.edit().putString("presets_$puzzleId", arr.toString()).apply()
    }

    private inline fun <reified T : Enum<T>> enumPref(key: String, default: T): T =
        prefs.getString(key, null)?.let { name -> enumValues<T>().firstOrNull { it.name == name } } ?: default
}
