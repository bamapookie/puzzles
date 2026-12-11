#!/usr/bin/env python3
"""Makes moving pictures of the puzzles' celebrations on a desktop.

The engine's tests can write down every frame of each celebration:

    cd app/src/main/rust
    PUZZLES_PARTY_DIR=/tmp/party cargo test --features c-reference \\
        write_celebrations -- --ignored

This reads those files and paints the frames with the same painter as
tools/preview.py, into one GIF for each puzzle:

    tools/celebration.py /tmp/party --theme light

and with --strip also a row of stills from each, to look at all at once.
"""

import argparse
import json
import os
import sys

from PIL import Image

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import preview  # noqa: E402

# The key that starts a celebration (the engine's ffi::APP_PARTY), as the
# test front end writes it down.
STARTED = "key -1 -1 554 "
# The test front end moves time on by this much between frames.
FRAME = 0.04


def frames(path, scale, palette):
    """Every picture drawn from the key that starts the celebration on."""
    p = preview.Painter(scale)
    out, wanted, started = [], 0, False
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.rstrip("\n")
            if wanted:
                r, g, b = (round(float(v) * 255) for v in line.split())
                p.colours.append((r, g, b))
                wanted -= 1
                if not wanted and palette:
                    p.colours = preview.themed(palette[0], palette[1], p.colours, 100, palette[2])
                continue
            if line.startswith(STARTED):
                started = True
            words = line.split()
            if not words:
                continue
            if words[0] == "fit" and "size" in words:
                words = words[words.index("size") :]
            if words[0] == "colours:":
                wanted = int(words[1])
                continue
            try:
                p.op(words, line)
            except (ValueError, IndexError):
                pass
            if started and words[0] == "end_draw" and p.image is not None:
                out.append(p.image.copy())
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir", help="folder of the files the engine's write_celebrations test wrote")
    ap.add_argument("--out", help="folder for the pictures (the same folder unless given)")
    ap.add_argument("--scale", type=int, default=1, help="pixels per puzzle pixel")
    ap.add_argument("--theme", default="light", help="one of the themes in the app's palettes.json")
    ap.add_argument("--strip", type=int, default=0, help="also write a row of this many stills from each")
    args = ap.parse_args()

    base = json.load(open(os.path.join(preview.ASSETS, "palettes.json")))[args.theme]
    roles_file = json.load(open(os.path.join(preview.ASSETS, "palette_roles.json")))
    out = args.out or args.dir
    os.makedirs(out, exist_ok=True)
    for name in sorted(os.listdir(args.dir)):
        if not name.endswith(".txt"):
            continue
        puzzle = name[:-4]
        palette = (base, roles_file["roles"].get(puzzle, []), roles_file.get("party"))
        shots = frames(os.path.join(args.dir, name), args.scale, palette)
        if not shots:
            print(f"{puzzle}: no celebration", file=sys.stderr)
            continue
        # The last frame is held, as it is on the screen.
        durations = [int(FRAME * 1000)] * (len(shots) - 1) + [1500]
        shots[0].save(
            os.path.join(out, puzzle + ".gif"), save_all=True, append_images=shots[1:], duration=durations, loop=0
        )
        print(f"{puzzle}: {len(shots)} frames, {len(shots) * FRAME:.1f} s")
        if args.strip:
            picks = [shots[round(i * (len(shots) - 1) / (args.strip - 1))] for i in range(args.strip)]
            w, h = picks[0].size
            strip = Image.new("RGB", (w * len(picks) + 8 * (len(picks) - 1), h), (38, 40, 46))
            for i, shot in enumerate(picks):
                strip.paste(shot, (i * (w + 8), 0))
            strip.save(os.path.join(out, puzzle + "-strip.png"))


if __name__ == "__main__":
    main()
