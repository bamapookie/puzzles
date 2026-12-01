# Puzzles

A modern Android app for [Simon Tatham's Portable Puzzle Collection](https://www.chiark.greenend.org.uk/~sgtatham/puzzles/):
40 single-player logic puzzles, playable offline, with no ads and no tracking.

This is a rewrite of the Android interface, built on the work of two other projects:

- **The puzzles** are Simon Tatham's, with contributions from many others. Every rule, generator and
  solver here is their code, unchanged in behaviour.
  <https://www.chiark.greenend.org.uk/~sgtatham/puzzles/>
- **The Android port this improves on** is Chris Boyle's, which has been the way to play these puzzles
  on Android for more than a decade. This app reuses his touch-friendly changes to the puzzle engines,
  his night-mode colours and his Android edition of the manual.
  [Source](https://github.com/chrisboyle/sgtpuzzles) ·
  [Google Play](https://play.google.com/store/apps/details?id=name.boyle.chris.sgtpuzzles)

Everything is under the [MIT licence](LICENSE), as the originals are. See [NOTICE.md](NOTICE.md) for
exactly what came from where.

## What is different from the existing port

- **Built for big boards.** Custom sizes have no limits beyond the puzzles' own. Pinch to zoom and
  drag with two fingers to pan; only the visible part of the board is drawn, so a 60x60 Mines grid
  scrolls as smoothly as a 9x9. New games are generated in a separate process, with a Cancel button,
  so a slow generator never freezes the app.
- **Your own presets.** Save any custom type under a name and it appears alongside the built-in ones.
- **Cleaner controls.** One control bar under the board: the puzzle's own keys, undo and redo within
  thumb reach, and a Primary/Secondary switch so that you never have to rely on a long press. Arrow
  keys are available for puzzles that support a cursor, and stay out of the way otherwise.
- **Updated look.** Material 3, light and dark themes, colour-blind friendly, high contrast and
  custom puzzle colours, optional wallpaper colours, and a chooser whose
  pictures are live renderings of each puzzle (your game in progress, if there is one).
- **Same playability.** Tap, long press and drag behave as in Chris Boyle's port. Saved games use the
  collection's standard format, so they can be exchanged with other platforms.

## Building

Requirements: JDK 17, the Android SDK (the build downloads the NDK and CMake it needs) and Rust,
installed with [rustup](https://rustup.rs) (the build downloads the pinned toolchain).

```sh
./gradlew assembleDebug          # APK in app/build/outputs/apk/debug/
./gradlew installDebug           # install on a connected device
```

The puzzle engines and the app's drawing layer can also be built and tested on a desktop, with no
Android tools at all:

```sh
cmake -S app/src/main/cpp -B build-host && cmake --build build-host -j
./build-host/puzzles-hosttest          # every puzzle: generate, draw, play, save, load
./build-host/puzzles-hosttest --big    # also time large custom sizes

cd app/src/main/rust
cargo test --features c-reference      # Rust code, checked against the original C
```

Every pull request is built by GitHub Actions, which also runs the app on an emulator and attaches
the APK and screenshots to the run.

## Documentation

- [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md): how the app is put together and why.
- [docs/RUST_PORT.md](docs/RUST_PORT.md): the gradual move of the puzzle engines from C to Rust.
- [docs/PUBLISHING.md](docs/PUBLISHING.md): getting a Google Play developer account and releasing.
- In the app: **Help** is the collection's full manual, available offline.

## Licence

MIT. See [LICENSE](LICENSE), which includes the copyright notice of the puzzle collection and of
Chris Boyle's port.
