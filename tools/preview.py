#!/usr/bin/env python3
"""Makes pictures of the puzzles on a desktop, without the app.

The engine's tests can write down everything a puzzle draws:

    cd app/src/main/rust
    PUZZLES_PREVIEW_DIR=/tmp/preview cargo test --features c-reference \\
        write_previews -- --ignored

This reads those files and paints them with Pillow:

    tools/preview.py /tmp/preview --sheet /tmp/preview/all.png

Each puzzle is painted in the colours it asked for itself, or with
`--theme NAME` in those of one of the app's themes: the base colours in
app/src/main/assets/palettes.json, put to use as palette_roles.json says
(the same two files the app reads, by the same rules as Themes.kt).
"""

import argparse
import json
import os
import sys

from PIL import Image, ImageDraw, ImageFont

ALIGN_VCENTRE, ALIGN_HCENTRE, ALIGN_HRIGHT = 0x100, 0x001, 0x002
# How much black goes into a light background to make OUT, in percent (Themes.kt has the same).
OUTSIDE_LIGHT = 35
# Where the colours for celebrations start (the engine's celebrate.rs has the same).
PARTY = 200

FONTS = [
    "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
    "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf",
]


def font(size):
    for path in FONTS:
        if os.path.exists(path):
            return ImageFont.truetype(path, max(1, size))
    return ImageFont.load_default()


class Painter:
    def __init__(self, scale):
        self.surround = None
        self.scale = scale
        self.colours = []
        self.image = None
        self.draw = None
        self.clip = None
        self.blits = {}
        self.sizes = {}
        # A trial of a look: how wide a plain line is, in puzzle pixels
        # (None for one, as now), or the tile size that makes it one more.
        self.weight = None
        self.hair = 1

    def col(self, index):
        index = int(index)
        return None if index < 0 or index >= len(self.colours) else self.colours[index]

    def resize(self, w, h):
        s = self.scale
        background = self.surround or (self.colours[0] if self.colours else (255, 255, 255))
        self.image = Image.new("RGB", (max(1, w * s), max(1, h * s)), background)
        self.draw = ImageDraw.Draw(self.image)
        self.clip = None

    def target(self):
        """Something to draw on: the picture, or a layer when clipped."""
        if self.clip is None:
            return self.image, self.draw
        layer = self.image.copy()
        return layer, ImageDraw.Draw(layer)

    def commit(self, layer):
        if self.clip is None:
            return
        x0, y0, x1, y1 = self.clip
        x0, y0 = max(0, x0), max(0, y0)
        x1, y1 = min(self.image.width, x1), min(self.image.height, y1)
        if x1 > x0 and y1 > y0:
            self.image.paste(layer.crop((x0, y0, x1, y1)), (x0, y0))

    def op(self, words, rest):
        s = self.scale
        name = words[0]
        if name == "blitter_new":
            self.sizes[words[1]] = (int(words[2]), int(words[3]))
        if self.image is None and name != "size":
            return
        if name == "size":
            self.resize(int(words[1]), int(words[2]))
            if self.weight and "tilesize" in words:
                tile = int(words[words.index("tilesize") + 1])
                self.hair = max(1.0, tile / self.weight)
        elif name == "clip":
            x, y, w, h = (int(v) * s for v in words[1:5])
            self.clip = (x, y, x + w, y + h)
        elif name == "unclip":
            self.clip = None
        elif name == "rect":
            x, y, w, h = (int(v) * s for v in words[1:5])
            fill = self.col(words[5])
            if fill and w > 0 and h > 0:
                layer, d = self.target()
                d.rectangle((x, y, x + w - 1, y + h - 1), fill=fill)
                self.commit(layer)
        elif name == "line":
            x1, y1, x2, y2 = (int(v) * s + s // 2 for v in words[1:5])
            fill = self.col(words[5])
            if fill:
                layer, d = self.target()
                width = max(1, round(s * self.hair))
                d.line((x1, y1, x2, y2), fill=fill, width=width)
                if width > s:
                    # Round ends, so that corners meet.
                    r = width / 2
                    for cx, cy in ((x1, y1), (x2, y2)):
                        d.ellipse((cx - r, cy - r, cx + r, cy + r), fill=fill)
                self.commit(layer)
        elif name == "thickline":
            t = float(words[1]) * s
            # Half a pixel on, and with round ends, as the app draws it.
            x1, y1, x2, y2 = (float(v) * s + s / 2 for v in words[2:6])
            fill = self.col(words[6])
            if fill:
                layer, d = self.target()
                width = max(1, round(t))
                d.line((x1, y1, x2, y2), fill=fill, width=width)
                if width > s:
                    r = width / 2
                    for cx, cy in ((x1, y1), (x2, y2)):
                        d.ellipse((cx - r, cy - r, cx + r, cy + r), fill=fill)
                self.commit(layer)
        elif name in ("poly", "thickpoly"):
            if name == "thickpoly":
                t = max(1, round(float(words[1]) * s))
                words = words[1:]
            else:
                t = s
            fill, outline = self.col(words[1]), self.col(words[2])
            pts = [int(v) * s + s // 2 for v in words[3:]]
            pts = list(zip(pts[0::2], pts[1::2]))
            if len(pts) >= 2:
                layer, d = self.target()
                if fill and len(pts) >= 3:
                    d.polygon(pts, fill=fill)
                if outline:
                    d.line(pts + [pts[0]], fill=outline, width=t)
                self.commit(layer)
        elif name in ("circle", "thickcircle"):
            if name == "thickcircle":
                t = max(1, round(float(words[1]) * s))
                words = words[1:]
            else:
                t = s
            cx, cy, r = (float(v) * s + (s / 2 if name == "circle" else 0) for v in words[1:4])
            fill, outline = self.col(words[4]), self.col(words[5])
            layer, d = self.target()
            d.ellipse((cx - r, cy - r, cx + r, cy + r), fill=fill, outline=outline, width=t)
            self.commit(layer)
        elif name == "text":
            x, y, _fonttype, size, align = (int(v) for v in words[1:6])
            fill = self.col(words[6])
            text = rest.split(" ", 7)[7] if len(words) > 7 else ""
            if fill and text:
                f = font(size * s)
                if align & ALIGN_HCENTRE:
                    h = "m"
                elif align & ALIGN_HRIGHT:
                    h = "r"
                else:
                    h = "l"
                v = "m" if align & ALIGN_VCENTRE else "s"
                layer, d = self.target()
                d.text((x * s, y * s), text, fill=fill, font=f, anchor=h + v)
                self.commit(layer)
        elif name == "blitter_save":
            x, y = int(words[2]) * s, int(words[3]) * s
            w, h = self.sizes.get(words[1], (0, 0))
            self.blits[words[1]] = self.image.crop((x, y, x + w * s, y + h * s))
        elif name == "blitter_load":
            if words[1] in self.blits:
                self.image.paste(self.blits[words[1]], (int(words[2]) * s, int(words[3]) * s))


ASSETS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "app", "src", "main", "assets")


def rgb(text):
    text = text.lstrip("#")
    return tuple(int(text[j : j + 2], 16) for j in (0, 2, 4))


def mix(a, b, percent):
    return tuple((x * (100 - percent) + y * percent + 50) // 100 for x, y in zip(a, b))


def is_dark(c):
    return 299 * c[0] + 587 * c[1] + 114 * c[2] < 128 * 1000


def outside(bg):
    """What lies beyond the playing surface where a puzzle shows that (OUT)."""
    return (0, 0, 0) if is_dark(bg) else mix(bg, (0, 0, 0), OUTSIDE_LIGHT)


def themed(base, roles, own, bevel=100, party=None):
    """The colours of one puzzle in a theme; `own` are the puzzle's.
    `bevel` is a trial of a look: how much of the raised and sunken edge
    colours is kept, as a percentage."""
    base = {k: rgb(v) for k, v in base.items() if not k.startswith("_")}
    bg = base["BG"]
    dark = is_dark(bg)
    white, black = (255, 255, 255), (0, 0, 0)
    base["HI"] = mix(bg, mix(bg, white, 35 if dark else 85), bevel)
    base["LO"] = mix(bg, mix(bg, white, 12) if dark else mix(bg, black, 20), bevel)
    base["OUT"] = outside(bg)

    def one(role):
        if role.startswith("#"):
            return rgb(role)
        return base[role]

    # The list may go on past the puzzle's own colours (see the file),
    # and the colours for celebrations follow at PARTY for every puzzle.
    out = list(own) + [bg] * max(0, len(roles) - len(own))
    if party:
        out += [bg] * (PARTY - len(out))
        roles = list(roles) + [""] * (PARTY - len(roles)) + list(party)
        out += [bg] * len(party)
    for i, role in enumerate(roles):
        if "|" in role:
            role = role.split("|")[1 if dark else 0]
        if not role:
            continue
        if role.startswith("@"):
            # An earlier colour of the list, seen faintly over OUT.
            index, percent = role[1:].split(":")
            out[i] = mix(base["OUT"], out[int(index)], int(percent))
        elif "~" in role:
            first, rest = role.split("~")
            second, percent = rest.split(":")
            out[i] = mix(one(first), one(second), int(percent))
        else:
            out[i] = one(role)
    return out


def paint(path, scale, palette, weight=None, bevel=100, smooth=1, surround=False):
    p = Painter(scale * smooth)
    p.weight = weight
    if surround and palette:
        p.surround = outside(rgb(palette[0]["BG"]))
    wanted = 0
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.rstrip("\n")
            if wanted:
                r, g, b = (round(float(v) * 255) for v in line.split())
                p.colours.append((r, g, b))
                wanted -= 1
                if not wanted and palette:
                    p.colours = themed(palette[0], palette[1], p.colours, bevel, palette[2] if len(palette) > 2 else None)
                continue
            words = line.split()
            if not words:
                continue
            if words[0] == "fit" and "size" in words:
                # "fit user=0 dpr=1: size W H tilesize T"
                words = words[words.index("size") :]
            if words[0] == "colours:":
                wanted = int(words[1])
                continue
            try:
                p.op(words, line)
            except (ValueError, IndexError):
                pass
    if smooth > 1 and p.image is not None:
        p.image = p.image.resize((p.image.width // smooth, p.image.height // smooth), Image.LANCZOS)
    return p.image


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir", help="folder of the files the engine's write_previews test wrote")
    ap.add_argument("--out", help="folder for the pictures (the same folder unless given)")
    ap.add_argument("--scale", type=int, default=2, help="pixels per puzzle pixel")
    ap.add_argument("--theme", help="one of the themes in the app's palettes.json")
    ap.add_argument("--sheet", help="also write one picture of them all, to this file")
    ap.add_argument("--only", nargs="*", help="just these puzzles")
    ap.add_argument(
        "--outside",
        action="store_true",
        help="clear to the theme's colour for beyond the playing surface, as the app does round a wrapping Net",
    )
    ap.add_argument("--smooth", type=int, default=1, help="draw this many times larger and scale down, as a screen's anti-aliasing would")
    ap.add_argument("--weight", type=float, help="trial look: plain lines are as wide as the tile size divided by this")
    ap.add_argument("--bevel", type=int, default=100, help="trial look: percentage of the raised and sunken edge colours kept")
    args = ap.parse_args()

    base = roles = None
    if args.theme:
        base = json.load(open(os.path.join(ASSETS, "palettes.json")))[args.theme]
        roles_file = json.load(open(os.path.join(ASSETS, "palette_roles.json")))
        roles, party = roles_file["roles"], roles_file.get("party")
    out = args.out or args.dir
    os.makedirs(out, exist_ok=True)
    pictures = []
    for name in sorted(os.listdir(args.dir)):
        if not name.endswith(".txt") or (args.only and name[:-4] not in args.only):
            continue
        image = paint(
            os.path.join(args.dir, name),
            args.scale,
            (base, roles.get(name[:-4], []), party) if base else None,
            args.weight,
            args.bevel,
            args.smooth,
            args.outside,
        )
        if image is None:
            print(f"{name}: nothing drawn", file=sys.stderr)
            continue
        image.save(os.path.join(out, name[:-4] + ".png"))
        pictures.append((name[:-4], image))

    if args.sheet and pictures:
        cell, cols = 300, 8
        rows = (len(pictures) + cols - 1) // cols
        sheet = Image.new("RGB", (cols * cell, rows * (cell + 20)), (90, 60, 110))
        d = ImageDraw.Draw(sheet)
        for i, (name, image) in enumerate(pictures):
            thumb = image.copy()
            thumb.thumbnail((cell - 8, cell - 8), Image.LANCZOS)
            x, y = (i % cols) * cell, (i // cols) * (cell + 20)
            sheet.paste(thumb, (x + (cell - thumb.width) // 2, y + 20 + (cell - thumb.height) // 2))
            d.text((x + 6, y + 3), name, fill=(230, 230, 230), font=font(13))
        sheet.save(args.sheet)


if __name__ == "__main__":
    main()
