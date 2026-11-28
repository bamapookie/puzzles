package dev.binaryinfinity.puzzles.engine

import android.content.Context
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
                ProcessBuilder(args).start()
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
