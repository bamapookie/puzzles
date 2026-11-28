package dev.binaryinfinity.puzzles.engine

import android.content.Context
import android.system.Os
import kotlinx.coroutines.suspendCancellableCoroutine
import java.io.File
import kotlin.concurrent.thread
import kotlin.coroutines.resume
import kotlin.coroutines.resumeWithException

class GenerationException(message: String) : Exception(message)

/** What to generate: fresh parameters, a random seed or an exact description. */
sealed interface GenerationRequest {
    /** A new random game. Null [params] means the puzzle's defaults. */
    data class Params(val params: String?) : GenerationRequest

    /** A full `params#seed` identifier. */
    data class Seed(val fullSeed: String) : GenerationRequest

    /** A full `params:description` identifier. */
    data class Description(val fullId: String) : GenerationRequest
}

/**
 * Generates new games in a separate process.
 *
 * Large or hard puzzles can take a long time to generate and the
 * generators cannot be interrupted, so the work is done by a small
 * helper executable which is simply killed if the caller is cancelled.
 */
object Generator {
    private const val ORIGINAL_GENERATORS = "PUZZLES_ORIGINAL_GENERATORS"

    /**
     * Whether every board is made the way the original C code makes it,
     * whatever its size. Otherwise a few puzzles use a quicker method of
     * their own on sizes where the original takes minutes or never ends.
     * The engine reads this from the environment, both in the helper
     * process and in this one.
     */
    @Volatile
    var originalGenerators = false
        set(value) {
            field = value
            runCatching { Os.setenv(ORIGINAL_GENERATORS, if (value) "y" else "n", true) }
        }

    /** @return a complete saved game, ready for [GameEngine.load]. */
    suspend fun generate(context: Context, puzzleId: String, request: GenerationRequest): String {
        val exe = File(context.applicationInfo.nativeLibraryDir, "libpuzzlesgen.so")
        val args = buildList {
            add(exe.absolutePath)
            add(puzzleId)
            when (request) {
                is GenerationRequest.Params -> request.params?.let { add(it) }
                is GenerationRequest.Seed -> { add("--seed"); add(request.fullSeed) }
                is GenerationRequest.Description -> { add("--desc"); add(request.fullId) }
            }
        }
        return suspendCancellableCoroutine { cont ->
            val process = try {
                ProcessBuilder(args)
                    .apply { environment()[ORIGINAL_GENERATORS] = if (originalGenerators) "y" else "n" }
                    .start()
            } catch (e: Exception) {
                cont.resumeWithException(GenerationException("Couldn't start the puzzle generator: ${e.message}"))
                return@suspendCancellableCoroutine
            }
            cont.invokeOnCancellation { process.destroyForcibly() }
            thread(name = "puzzlesgen-reader", isDaemon = true) {
                try {
                    var errText = ""
                    val errReader = thread(isDaemon = true) {
                        errText = runCatching { process.errorStream.bufferedReader().readText() }.getOrDefault("")
                    }
                    val out = process.inputStream.bufferedReader().readText()
                    val code = process.waitFor()
                    errReader.join(1000)
                    if (!cont.isActive) return@thread
                    if (code == 0 && out.isNotEmpty()) {
                        cont.resume(out)
                    } else {
                        val msg = errText.trim().lines().lastOrNull { it.isNotBlank() }
                        cont.resumeWithException(GenerationException(msg ?: "The puzzle generator failed (exit code $code)"))
                    }
                } catch (e: Exception) {
                    if (cont.isActive) cont.resumeWithException(GenerationException(e.message ?: "Generation failed"))
                }
            }
        }
    }
}
