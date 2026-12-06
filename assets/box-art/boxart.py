#!/usr/bin/env python3
"""Builds the chooser's box-art cards from generated paintings.

Everything that can be tuned (the prompt, the generation settings, the
frame's place and the card's layout) is in box-art.json beside this file.

    boxart.py prompt net               the prompt to paste into Ideogram
    boxart.py prompt --all             every puzzle's prompt
    boxart.py normalise in.png out.png place the painting so its frame is where every frame is
    boxart.py card net in.png out.png  one finished card
    boxart.py sheet candidates/ out.png  a sheet of cards from files named <puzzle>-<n>.png

Needs Python 3 with Pillow and numpy.
"""

import argparse
import colorsys
import json
import re
import sys
from pathlib import Path

import numpy as np
from PIL import Image, ImageDraw, ImageFilter, ImageFont

HERE = Path(__file__).resolve().parent
CONFIG = json.loads((HERE / "box-art.json").read_text(encoding="utf-8"))


# --- Prompts ---------------------------------------------------------------


def prompt(puzzle: str) -> str:
    entry = CONFIG["puzzles"][puzzle]
    template = CONFIG["prompt"][entry["variant"]]
    return template.format(subject=entry["subject"], **CONFIG["prompt"]["parts"])


# --- From a generated image to a normalised painting -------------------------


def key_out(image: Image.Image) -> Image.Image:
    """Makes a flat backdrop transparent: whatever is close to the colour
    of the top left corner and joined to the image's edge."""
    tolerance = CONFIG["normalise"]["key_tolerance"]
    image = image.convert("RGB")
    pixels = np.asarray(image).astype(int)
    near = np.abs(pixels - pixels[4, 4]).sum(2) < tolerance
    mask = Image.new("L", image.size)
    mask.putdata(list((near * 255).astype(np.uint8).ravel()))
    height, width = near.shape
    seeds = [(x, y) for x in range(0, width, 16) for y in (0, height - 1)]
    seeds += [(x, y) for y in range(0, height, 16) for x in (0, width - 1)]
    for seed in seeds:
        if mask.getpixel(seed) == 255:
            ImageDraw.floodfill(mask, seed, 128)
    alpha = Image.fromarray(np.where(np.asarray(mask) == 128, 0, 255).astype(np.uint8))
    alpha = alpha.filter(ImageFilter.MinFilter(3)).filter(ImageFilter.GaussianBlur(0.7))
    out = image.convert("RGBA")
    out.putalpha(alpha)
    return out


def _longest_run(counts, threshold):
    best = (0, 0)
    start = None
    for i, count in enumerate(list(counts) + [0]):
        if count >= threshold:
            if start is None:
                start = i
        elif start is not None:
            if i - start > best[1] - best[0]:
                best = (start, i)
            start = None
    return best


def find_frame(image: Image.Image):
    """The frame's outer edge, found from what is opaque: the rows and
    columns that are opaque nearly all the way across. Returns the
    rectangle and how much of it is opaque."""
    opaque = np.asarray(image.getchannel("A")) > 128
    rows = opaque.sum(1)
    top, bottom = _longest_run(rows, 0.85 * np.percentile(rows, 90))
    columns = opaque[top:bottom].sum(0)
    left, right = _longest_run(columns, 0.85 * (bottom - top))
    rows = opaque[:, left:right].sum(1)
    top, bottom = _longest_run(rows, 0.85 * (right - left))
    fill = float(opaque[top:bottom, left:right].mean()) if right > left and bottom > top else 0.0
    return (left, top, right, bottom), fill


def normalise(image: Image.Image):
    """Scales and moves the image so that its frame's outer edge lands on
    the rectangle box-art.json names. Returns the picture, and why it
    should not be used if the frame was not found well enough."""
    rules = CONFIG["normalise"]
    image = image.convert("RGBA")
    if image.getchannel("A").getextrema()[0] == 255:
        image = key_out(image)
    (left, top, right, bottom), fill = find_frame(image)
    width, height = right - left, bottom - top
    problem = None
    if width <= 0 or height <= 0:
        return None, "no frame found"
    ratio = width / height
    low, high = rules["accept_ratio"]
    if fill < rules["min_fill"]:
        problem = f"the frame is not painted all over ({fill:.0%})"
    elif width < rules["min_frame_width_fraction"] * image.width:
        problem = "the frame is too small"
    elif not low < ratio < high:
        problem = f"the frame is {ratio:.2f}:1"
    fx0, fy0, fx1, fy1 = rules["frame"]
    sx, sy = (fx1 - fx0) / width, (fy1 - fy0) / height
    out = image.transform(
        tuple(rules["canvas"]),
        Image.AFFINE,
        (1 / sx, 0, left - fx0 / sx, 0, 1 / sy, top - fy0 / sy),
        Image.BICUBIC,
    )
    return out, problem


# --- The card ----------------------------------------------------------------


def _title_font(size: int) -> ImageFont.FreeTypeFont:
    title = CONFIG["card"]["title"]
    font = ImageFont.truetype(str(HERE / title["font"]), size)
    font.set_variation_by_axes([title["weight"], title["width"]])
    return font


def _hue(colour: str) -> float:
    r, g, b = (int(colour[i : i + 2], 16) / 255 for i in (1, 3, 5))
    return colorsys.rgb_to_hsv(r, g, b)[0]


def pick_colour(art: Image.Image) -> str:
    """The card colour furthest in hue from the painting's strong colours."""
    pixels = np.asarray(art.resize((120, 100))).reshape(-1, 4).astype(float)
    pixels = pixels[pixels[:, 3] > 128][::7, :3] / 255
    hsv = np.array([colorsys.rgb_to_hsv(*p) for p in pixels])
    weight = hsv[:, 1] * hsv[:, 2]

    def distance(colour):
        d = np.abs(hsv[:, 0] - _hue(colour))
        return float((weight * np.minimum(d, 1 - d)).sum())

    return max(CONFIG["card"]["colours"], key=distance)


def card(puzzle: str, art: Image.Image, colour: str | None = None) -> Image.Image:
    """The card as the app is meant to draw it: flat colour, title,
    stripes, and the normalised painting below."""
    layout = CONFIG["card"]
    entry = CONFIG["puzzles"][puzzle]
    width, height = layout["size"]
    margin = layout["margin"]
    colour = colour or entry.get("colour") or pick_colour(art)
    out = Image.new("RGBA", (width, height), colour)
    draw = ImageDraw.Draw(out)

    title = layout["title"]
    text = entry["title"].upper() if title["uppercase"] else entry["title"]
    size = title["size"]
    while _title_font(size).getlength(text) > width - 2 * margin:
        size -= 4
    draw.text((margin, title["top"]), text, fill=title["colour"], font=_title_font(size))

    rainbow = layout["rainbow"]
    y = rainbow["top"]
    for stripe in rainbow["colours"]:
        draw.rectangle([margin, y, width - margin - 1, y + rainbow["stripe_height"] - 1], fill=stripe)
        y += rainbow["stripe_height"]

    art = art.resize((width, width * art.height // art.width), Image.LANCZOS)
    out.alpha_composite(art, (0, layout["art_top"]))

    mask = Image.new("L", out.size, 0)
    ImageDraw.Draw(mask).rounded_rectangle([0, 0, width - 1, height - 1], layout["corner_radius"], fill=255)
    out.putalpha(mask)
    return out


def sheet(folder: Path, scale: float = 0.35) -> Image.Image:
    """Every <puzzle>-<n>.png in a folder as cards, one puzzle a row."""
    found: dict[str, list[tuple[int, Path]]] = {}
    for path in sorted(folder.iterdir()):
        match = re.fullmatch(r"([a-z]+)-(\d+)\.(png|webp|jpg|jpeg)", path.name)
        if match and match.group(1) in CONFIG["puzzles"]:
            found.setdefault(match.group(1), []).append((int(match.group(2)), path))
    if not found:
        sys.exit(f"no files named <puzzle>-<n>.png in {folder}")
    width, height = (round(v * scale) for v in CONFIG["card"]["size"])
    gap = 12
    columns = max(len(v) for v in found.values())
    out = Image.new("RGB", (columns * (width + gap) + gap, len(found) * (height + gap) + gap), "#1c1c1f")
    label = ImageFont.load_default(18)
    for row, (puzzle, files) in enumerate(sorted(found.items())):
        colour = None
        for column, (number, path) in enumerate(sorted(files)):
            art, problem = normalise(Image.open(path))
            if art is None:
                continue
            colour = colour or CONFIG["puzzles"][puzzle].get("colour") or pick_colour(art)
            small = card(puzzle, art, colour).resize((width, height), Image.LANCZOS)
            ImageDraw.Draw(small).text(
                (10, height - 26),
                f"{number}" + (f"  {problem}" if problem else ""),
                fill="white",
                font=label,
                stroke_width=2,
                stroke_fill="black",
            )
            out.paste(small, (gap + column * (width + gap), gap + row * (height + gap)), small)
    return out


# --- Command line ------------------------------------------------------------


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    commands = parser.add_subparsers(dest="command", required=True)

    p = commands.add_parser("prompt", help="print a puzzle's prompt")
    p.add_argument("puzzle", nargs="?")
    p.add_argument("--all", action="store_true")

    p = commands.add_parser("normalise", help="fit the painting's frame to the standard rectangle")
    p.add_argument("input", type=Path)
    p.add_argument("output", type=Path)

    p = commands.add_parser("card", help="make one card")
    p.add_argument("puzzle", choices=sorted(CONFIG["puzzles"]))
    p.add_argument("input", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--colour", help="the card's colour, as #rrggbb")

    p = commands.add_parser("sheet", help="make a sheet of cards from a folder of candidates")
    p.add_argument("folder", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--scale", type=float, default=0.35)

    args = parser.parse_args()
    if args.command == "prompt":
        if args.all:
            for puzzle in sorted(CONFIG["puzzles"]):
                print(f"## {puzzle}\n{prompt(puzzle)}\n")
        elif args.puzzle in CONFIG["puzzles"]:
            print(prompt(args.puzzle))
        else:
            sys.exit("name a puzzle, or --all: " + " ".join(sorted(CONFIG["puzzles"])))
    elif args.command == "normalise":
        art, problem = normalise(Image.open(args.input))
        if art is None:
            sys.exit(problem)
        art.save(args.output)
        if problem:
            print(f"warning: {problem}", file=sys.stderr)
    elif args.command == "card":
        art, problem = normalise(Image.open(args.input))
        if art is None:
            sys.exit(problem)
        card(args.puzzle, art, args.colour).save(args.output)
        if problem:
            print(f"warning: {problem}", file=sys.stderr)
    elif args.command == "sheet":
        sheet(args.folder, args.scale).save(args.output)


if __name__ == "__main__":
    main()
