package dev.binaryinfinity.puzzles.data

import android.content.Context
import java.io.File

/**
 * Stores the game in progress and the puzzle-specific preferences for
 * each puzzle, as the plain-text formats the puzzle code itself reads
 * and writes (so saves stay interchangeable with other platforms).
 */
class SaveStore(private val context: Context) {
    private val saveDir get() = File(context.filesDir, "saves").apply { mkdirs() }
    private val prefsDir get() = File(context.filesDir, "prefs").apply { mkdirs() }

    private fun saveFile(puzzleId: String) = File(saveDir, "$puzzleId.sav")
    private fun prefsFile(puzzleId: String) = File(prefsDir, "$puzzleId.conf")

    fun hasSave(puzzleId: String): Boolean = saveFile(puzzleId).isFile

    fun readSave(puzzleId: String): String? = saveFile(puzzleId).takeIf { it.isFile }?.let { f ->
        runCatching { f.readText() }.getOrNull()
    }

    fun lastModified(puzzleId: String): Long = saveFile(puzzleId).lastModified()

    fun writeSave(puzzleId: String, save: String) {
        writeAtomically(saveFile(puzzleId), save)
    }

    fun deleteSave(puzzleId: String) {
        saveFile(puzzleId).delete()
    }

    fun readPrefs(puzzleId: String): String? = prefsFile(puzzleId).takeIf { it.isFile }?.let { f ->
        runCatching { f.readText() }.getOrNull()
    }

    fun writePrefs(puzzleId: String, prefs: String) {
        writeAtomically(prefsFile(puzzleId), prefs)
    }

    /** The example game shipped for a puzzle, used for chooser thumbnails. */
    fun readExample(puzzleId: String): String? = runCatching {
        context.assets.open("icons/$puzzleId.sav").bufferedReader().use { it.readText() }
    }.getOrNull()

    private fun writeAtomically(target: File, content: String) {
        val tmp = File(target.parentFile, target.name + ".tmp")
        tmp.writeText(content)
        if (!tmp.renameTo(target)) {
            target.delete()
            tmp.renameTo(target)
        }
    }
}
