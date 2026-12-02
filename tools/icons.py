#!/usr/bin/env python3
"""Makes the launcher icon of each puzzle (issue #51).

Every icon is drawn once, here, from a few plain shapes, and written out
three ways: the coloured foreground of an adaptive icon, the one-colour
layer Android tints for themed icons, and (with --sheet) a picture of
them all to look at. Run from the repository root:

    python3 tools/icons.py                 # writes app/src/main/res
    python3 tools/icons.py --sheet out.png # also draws the sheet (needs Pillow)

An adaptive icon is 108 units square, of which a launcher is sure to show
only the middle circle 66 across. The drawings keep to the middle 48,
given here as 0 to 48 each way.
"""

import argparse
import math
import os

RES = os.path.join(os.path.dirname(__file__), "..", "app", "src", "main", "res")

# Colours. Each icon sits on its own background colour (BACKGROUNDS).
BOARD = "#F4F1E8"
SOFT = "#C9C4B4"
INK = "#2B2B2B"
GREEN = "#2F8F6B"
AMBER = "#E0A126"
RED = "#D9483B"
BLUE = "#3B6FD9"
WHITE = "#FFFFFF"

OFFSET = 30  # the 48 units in the middle of 108


class Icon:
    """The shapes of one icon. `mono` says what a shape is in the one-colour
    layer: "fill" or "line" as drawn, "outline" for a filled shape that
    becomes its outline, None to leave it out."""

    def __init__(self):
        self.shapes = []

    def _add(self, points, closed, fill, stroke, width, mono):
        self.shapes.append(dict(points=points, closed=closed, fill=fill, stroke=stroke, width=width, mono=mono))

    def poly(self, points, fill=None, stroke=None, width=3, mono="fill"):
        self._add(list(points), True, fill, stroke, width, mono)
        return self

    def line(self, points, stroke=INK, width=3, mono="line"):
        self._add(list(points), False, None, stroke, width, mono)
        return self

    def rect(self, x, y, w, h, fill=None, stroke=None, width=3, r=0, mono="fill"):
        if r <= 0:
            pts = [(x, y), (x + w, y), (x + w, y + h), (x, y + h)]
        else:
            pts = []
            for cx, cy, a0 in ((x + w - r, y + r, -90), (x + w - r, y + h - r, 0), (x + r, y + h - r, 90), (x + r, y + r, 180)):
                pts += arc(cx, cy, r, a0, a0 + 90, 5)
        return self.poly(pts, fill, stroke, width, mono)

    def circle(self, cx, cy, r, fill=None, stroke=None, width=3, mono="fill"):
        return self.poly(arc(cx, cy, r, 0, 360, 28)[:-1], fill, stroke, width, mono)

    def board(self, fill=BOARD):
        """The square most puzzles are played on."""
        return self.rect(0, 0, 48, 48, fill=fill, r=4, mono="outline")

    def grid(self, n):
        for i in range(1, n):
            p = 48 * i / n
            self.line([(p, 0), (p, 48)], SOFT, 1.5, None)
            self.line([(0, p), (48, p)], SOFT, 1.5, None)
        return self

    def cell(self, n, col, row, fill, inset=2, mono="fill"):
        s = 48 / n
        return self.rect(col * s + inset, row * s + inset, s - 2 * inset, s - 2 * inset, fill=fill, r=1.5, mono=mono)


def arc(cx, cy, r, a0, a1, steps):
    """Points along an arc, angles in degrees clockwise from the right."""
    return [
        (cx + r * math.cos(math.radians(a0 + (a1 - a0) * i / steps)), cy + r * math.sin(math.radians(a0 + (a1 - a0) * i / steps)))
        for i in range(steps + 1)
    ]


def arrow(icon, x0, y0, x1, y1, stroke=INK, width=3, head=5):
    a = math.atan2(y1 - y0, x1 - x0)
    icon.line([(x0, y0), (x1, y1)], stroke, width)
    icon.line(
        [
            (x1 - head * math.cos(a - 0.6), y1 - head * math.sin(a - 0.6)),
            (x1, y1),
            (x1 - head * math.cos(a + 0.6), y1 - head * math.sin(a + 0.6)),
        ],
        stroke,
        width,
    )


def blackbox():
    i = Icon().board(INK)
    i.line([(-4, 34), (22, 34), (22, -4)], AMBER, 3)
    i.circle(32, 22, 6, fill=WHITE)
    return i


def bridges():
    i = Icon()
    i.line([(10, 8), (38, 8)], INK, 2.5).line([(10, 12), (38, 12)], INK, 2.5)
    i.line([(10, 10), (10, 38)], INK, 2.5).line([(38, 10), (38, 38)], INK, 2.5)
    for x, y in ((10, 10), (38, 10), (10, 38), (38, 38)):
        i.circle(x, y, 7, fill=BOARD, stroke=INK, width=2.5, mono="fill")
    return i


def cube():
    i = Icon()
    top = [(24, 4), (42, 14), (24, 24), (6, 14)]
    left = [(6, 14), (24, 24), (24, 44), (6, 34)]
    right = [(24, 24), (42, 14), (42, 34), (24, 44)]
    i.poly(top, fill=BLUE, stroke=INK, width=2.5, mono="fill")
    i.poly(left, fill=BOARD, stroke=INK, width=2.5, mono="outline")
    i.poly(right, fill=SOFT, stroke=INK, width=2.5, mono="outline")
    return i


def dominosa():
    i = Icon()
    i.rect(2, 6, 44, 16, fill=BOARD, stroke=INK, width=2.5, r=3, mono="outline").line([(24, 6), (24, 22)], INK, 2)
    i.rect(2, 26, 44, 16, fill=BOARD, stroke=INK, width=2.5, r=3, mono="outline").line([(24, 26), (24, 42)], INK, 2)
    for x, y in ((13, 14), (30, 10), (40, 18), (9, 30), (17, 38), (35, 34)):
        i.circle(x, y, 2.5, fill=INK)
    return i


def fifteen():
    i = Icon().board(SOFT)
    for c, r in ((0, 0), (1, 0), (0, 1)):
        i.cell(2, c, r, BOARD, 3)
    i.line([(30, 30), (42, 30), (42, 42), (30, 42), (30, 30)], BOARD, 1.5, None)
    return i


def filling():
    i = Icon().board().grid(3)
    for c, r in ((0, 0), (1, 0), (0, 1)):
        i.cell(3, c, r, GREEN, 1)
    for c, r in ((2, 1), (2, 2), (1, 2)):
        i.cell(3, c, r, AMBER, 1, None)
    return i


def flip():
    i = Icon().board().grid(3)
    for c, r in ((1, 0), (0, 1), (1, 1), (2, 1), (1, 2)):
        i.cell(3, c, r, INK, 1)
    return i


def flood():
    i = Icon().board(RED)
    for c, r in ((0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (0, 2)):
        i.cell(3, c, r, BLUE, 0)
    i.cell(3, 2, 2, AMBER, 0, None)
    return i


def galaxies():
    i = Icon().board()
    i.line([(0, 20), (20, 20), (20, 34), (34, 34), (34, 48)], INK, 3)
    i.line([(20, 20), (34, 20), (34, 0)], INK, 3)
    i.circle(11, 34, 4, fill=WHITE, stroke=INK, width=2.5)
    i.circle(27, 27, 4, fill=WHITE, stroke=INK, width=2.5)
    i.circle(41, 14, 4, fill=WHITE, stroke=INK, width=2.5)
    return i


def guess():
    i = Icon()
    for k, colour in enumerate((RED, AMBER, GREEN, BLUE)):
        i.circle(6 + 12 * k, 16, 5.5, fill=colour)
    i.circle(18, 36, 3.5, fill=INK).circle(30, 36, 3.5, fill=WHITE, stroke=INK, width=2, mono="outline")
    return i


def inertia():
    i = Icon().board()
    i.line([(6, 40), (26, 20)], SOFT, 3, "line")
    i.circle(30, 16, 8, fill=GREEN)
    i.poly([(12, 6), (18, 12), (12, 18), (6, 12)], fill=BLUE)
    i.poly([(38, 30), (44, 36), (38, 42), (32, 36)], fill=AMBER)
    return i


def keen():
    i = Icon().board()
    i.line([(24, 0), (24, 28), (48, 28)], INK, 3).line([(0, 28), (24, 28)], INK, 3)
    i.line([(7, 14), (17, 14)], INK, 2.5).line([(12, 9), (12, 19)], INK, 2.5)
    i.line([(32, 10), (40, 18)], INK, 2.5).line([(40, 10), (32, 18)], INK, 2.5)
    i.line([(19, 38), (29, 38)], INK, 2.5)
    return i


def lightup():
    i = Icon().board(INK)
    i.rect(0, 18, 48, 12, fill=AMBER, mono=None).rect(18, 0, 12, 48, fill=AMBER, mono=None)
    i.circle(24, 24, 7, fill=WHITE)
    for a in range(0, 360, 45):
        c, s = math.cos(math.radians(a)), math.sin(math.radians(a))
        i.line([(24 + 11 * c, 24 + 11 * s), (24 + 16 * c, 24 + 16 * s)], WHITE, 2.5)
    return i


def loopy():
    i = Icon()
    for x in (6, 18, 30, 42):
        for y in (6, 18, 30, 42):
            i.circle(x, y, 1.8, fill=SOFT, mono=None)
    i.line([(6, 6), (30, 6), (30, 18), (42, 18), (42, 42), (18, 42), (18, 30), (6, 30), (6, 6)], GREEN, 4)
    return i


def magnets():
    i = Icon()
    i.rect(4, 14, 20, 20, fill=RED, r=2).rect(24, 14, 20, 20, fill=BLUE, r=2, mono="outline")
    i.line([(9, 24), (19, 24)], WHITE, 2.5, None).line([(14, 19), (14, 29)], WHITE, 2.5, None)
    i.line([(29, 24), (39, 24)], WHITE, 2.5, "line")
    return i


def map_():
    i = Icon()
    i.poly([(0, 0), (26, 0), (20, 18), (0, 24)], fill=GREEN, stroke=INK, width=2.5)
    i.poly([(26, 0), (48, 0), (48, 20), (30, 26), (20, 18)], fill=AMBER, stroke=INK, width=2.5, mono="outline")
    i.poly([(0, 24), (20, 18), (30, 26), (22, 48), (0, 48)], fill=BLUE, stroke=INK, width=2.5, mono="outline")
    i.poly([(30, 26), (48, 20), (48, 48), (22, 48)], fill=RED, stroke=INK, width=2.5)
    return i


def mines():
    i = Icon().board()
    for a in range(0, 360, 45):
        c, s = math.cos(math.radians(a)), math.sin(math.radians(a))
        i.line([(24, 24), (24 + 19 * c, 24 + 19 * s)], INK, 3)
    i.circle(24, 24, 12, fill=INK)
    i.circle(20, 20, 3, fill=WHITE, mono=None)
    return i


def mosaic():
    i = Icon().board().grid(3)
    for c, r in ((0, 0), (2, 0), (1, 1), (0, 2), (1, 2)):
        i.cell(3, c, r, INK, 0.75)
    return i


def net():
    i = Icon().board()
    i.line([(24, 24), (24, 6)], GREEN, 4).line([(24, 24), (6, 24)], GREEN, 4).line([(24, 24), (42, 24), (42, 40)], GREEN, 4)
    i.rect(17, 17, 14, 14, fill=INK, r=1.5)
    for x, y in ((24, 6), (6, 24), (42, 40)):
        i.rect(x - 4, y - 4, 8, 8, fill=BLUE, r=1)
    return i


def netslide():
    i = Icon().board()
    i.line([(6, 14), (24, 14), (24, 34), (42, 34)], GREEN, 4)
    i.rect(18, 8, 12, 12, fill=INK, r=1.5)
    arrow(i, 6, 43, 22, 43, INK, 2.5, 4)
    arrow(i, 42, 5, 26, 5, INK, 2.5, 4)
    return i


def palisade():
    i = Icon().board().grid(3)
    i.line([(16, 0), (16, 32), (0, 32)], INK, 3.5)
    i.line([(16, 16), (48, 16)], INK, 3.5).line([(32, 16), (32, 48)], INK, 3.5)
    return i


def pattern():
    i = Icon()
    i.rect(12, 12, 36, 36, fill=BOARD, r=2, mono="outline")
    for c, r in ((0, 0), (1, 0), (1, 1), (2, 1), (0, 2), (2, 2)):
        i.rect(12 + 12 * c + 1, 12 + 12 * r + 1, 10, 10, fill=INK)
    for k in range(3):
        i.line([(18 + 12 * k, 2), (18 + 12 * k, 8)], INK, 2.5).line([(2, 18 + 12 * k), (8, 18 + 12 * k)], INK, 2.5)
    return i


def pearl():
    i = Icon()
    i.line([(8, 8), (40, 8), (40, 40), (8, 40), (8, 8)], GREEN, 4)
    i.circle(8, 8, 6.5, fill=INK)
    i.circle(40, 24, 6.5, fill=WHITE, stroke=INK, width=2.5, mono="outline")
    i.circle(24, 40, 6.5, fill=WHITE, stroke=INK, width=2.5, mono="outline")
    return i


def pegs():
    i = Icon()
    i.poly([(16, 0), (32, 0), (32, 16), (48, 16), (48, 32), (32, 32), (32, 48), (16, 48), (16, 32), (0, 32), (0, 16), (16, 16)], fill=BOARD, mono="outline")
    for x, y in ((24, 8), (8, 24), (40, 24), (24, 40)):
        i.circle(x, y, 4.5, fill=AMBER)
    i.circle(24, 24, 4.5, stroke=INK, width=2, mono="outline")
    return i


def range_():
    i = Icon().board().grid(3)
    i.cell(3, 1, 0, INK, 0.75).cell(3, 2, 2, INK, 0.75)
    i.circle(24, 24, 6, stroke=INK, width=2.5, mono="outline")
    arrow(i, 16, 24, 3, 24, BLUE, 2.5, 4)
    arrow(i, 32, 24, 45, 24, BLUE, 2.5, 4)
    arrow(i, 24, 32, 24, 45, BLUE, 2.5, 4)
    return i


def rect():
    i = Icon().board().grid(3)
    i.rect(2, 2, 28, 12, fill=GREEN, r=1.5).rect(34, 2, 12, 28, fill=AMBER, r=1.5, mono="outline")
    i.rect(2, 18, 28, 28, fill=BLUE, r=1.5, mono="outline").rect(34, 34, 12, 12, fill=RED, r=1.5)
    return i


def samegame():
    i = Icon()
    colours = ((RED, BLUE, BLUE), (RED, RED, GREEN), (AMBER, GREEN, GREEN))
    for r, row in enumerate(colours):
        for c, colour in enumerate(row):
            i.circle(8 + 16 * c, 8 + 16 * r, 6.5, fill=colour, mono="fill" if colour == RED else "outline")
    return i


def signpost():
    i = Icon()
    i.rect(0, 0, 20, 20, fill=BOARD, stroke=INK, width=2.5, r=2, mono="outline")
    i.rect(28, 28, 20, 20, fill=GREEN, stroke=INK, width=2.5, r=2)
    arrow(i, 14, 14, 33, 33, INK, 3.5, 7)
    return i


def singles():
    i = Icon().board().grid(3)
    i.cell(3, 0, 0, INK, 0.75).cell(3, 2, 1, INK, 0.75).cell(3, 1, 2, INK, 0.75)
    i.circle(24, 24, 6, stroke=GREEN, width=3, mono="outline")
    return i


def sixteen():
    i = Icon().board(SOFT)
    for c, r in ((0, 0), (1, 0), (0, 1), (1, 1)):
        i.cell(2, c, r, BOARD, 3)
    arrow(i, 8, 12, 40, 12, INK, 3, 6)
    return i


def slant():
    i = Icon().board().grid(2)
    i.line([(0, 24), (24, 0)], INK, 3).line([(24, 0), (48, 24)], INK, 3)
    i.line([(0, 24), (24, 48)], INK, 3).line([(24, 48), (48, 24)], INK, 3, None)
    i.line([(48, 24), (24, 48)], INK, 3)
    i.circle(24, 24, 5.5, fill=WHITE, stroke=INK, width=2.5, mono="fill")
    return i


def solo():
    i = Icon().board().grid(3)
    i.rect(0, 0, 48, 48, stroke=INK, width=3, r=4, mono=None)
    i.cell(3, 1, 1, BLUE, 1.5)
    for c, r in ((0, 0), (2, 0), (0, 2), (2, 2)):
        i.circle(8 + 16 * c, 8 + 16 * r, 2.5, fill=INK)
    return i


def tents():
    i = Icon()
    i.poly([(4, 42), (18, 14), (32, 42)], fill=RED)
    i.poly([(14, 42), (18, 30), (22, 42)], fill=BOARD, mono=None)
    i.line([(38, 44), (38, 30)], INK, 3)
    i.circle(38, 20, 9, fill=GREEN)
    return i


def towers():
    i = Icon()
    for k, h in enumerate((14, 26, 40)):
        i.rect(3 + 15 * k, 46 - h, 12, h, fill=(SOFT, AMBER, BLUE)[k], stroke=INK, width=2.5, r=1, mono="outline" if k < 2 else "fill")
    return i


def tracks():
    i = Icon()
    outer = arc(46, 46, 40, 180, 270, 12)
    inner = arc(46, 46, 26, 180, 270, 12)
    for a in range(186, 270, 14):
        c, s = math.cos(math.radians(a)), math.sin(math.radians(a))
        i.line([(46 + 22 * c, 46 + 22 * s), (46 + 44 * c, 46 + 44 * s)], AMBER, 3)
    i.line(outer, INK, 3).line(inner, INK, 3)
    return i


def twiddle():
    i = Icon().board(SOFT)
    for c, r in ((0, 0), (1, 0), (0, 1), (1, 1)):
        i.cell(2, c, r, BOARD, 3)
    ring = arc(24, 24, 11, -60, 210, 16)
    i.line(ring, INK, 3)
    x, y = ring[-1]
    i.line([(x - 6, y - 1), (x, y), (x + 1, y + 6)], INK, 3)
    return i


def undead():
    i = Icon()
    body = arc(24, 20, 16, 180, 360, 14) + [(40, 44), (34.7, 38), (29.3, 44), (24, 38), (18.7, 44), (13.3, 38), (8, 44)]
    i.poly(body, fill=WHITE, stroke=INK, width=2.5, mono="fill")
    i.circle(18, 20, 3, fill=INK, mono=None).circle(30, 20, 3, fill=INK, mono=None)
    return i


def unequal():
    i = Icon()
    i.rect(0, 14, 18, 20, fill=BOARD, stroke=INK, width=2.5, r=2, mono="outline")
    i.rect(30, 14, 18, 20, fill=BOARD, stroke=INK, width=2.5, r=2, mono="outline")
    i.line([(21, 18), (27, 24), (21, 30)], RED, 3.5)
    return i


def unruly():
    i = Icon().board().grid(3)
    for c, r in ((0, 0), (1, 0), (2, 1), (0, 2), (2, 2)):
        i.cell(3, c, r, INK, 0.75)
    i.cell(3, 1, 1, BLUE, 0.75, "outline")
    return i


def untangle():
    i = Icon()
    pts = ((6, 8), (42, 12), (38, 42), (10, 38))
    i.line([pts[0], pts[2]], RED, 2.5).line([pts[1], pts[3]], RED, 2.5)
    i.line([pts[0], pts[1], pts[2], pts[3], pts[0]], INK, 2.5)
    for x, y in pts:
        i.circle(x, y, 5, fill=BLUE)
    return i


ICONS = {
    "blackbox": blackbox, "bridges": bridges, "cube": cube, "dominosa": dominosa, "fifteen": fifteen,
    "filling": filling, "flip": flip, "flood": flood, "galaxies": galaxies, "guess": guess,
    "inertia": inertia, "keen": keen, "lightup": lightup, "loopy": loopy, "magnets": magnets,
    "map": map_, "mines": mines, "mosaic": mosaic, "net": net, "netslide": netslide,
    "palisade": palisade, "pattern": pattern, "pearl": pearl, "pegs": pegs, "range": range_,
    "rect": rect, "samegame": samegame, "signpost": signpost, "singles": singles, "sixteen": sixteen,
    "slant": slant, "solo": solo, "tents": tents, "towers": towers, "tracks": tracks,
    "twiddle": twiddle, "undead": undead, "unequal": unequal, "unruly": unruly, "untangle": untangle,
}

# The colour behind each icon: a muted tone, so that the forty can be
# told apart on a home screen and none shouts.
BACKGROUNDS = ["#35506B", "#5B4A6B", "#3F6B5A", "#6B5A3F", "#6B4747", "#3F5F6B", "#4F6B3F", "#5A5A66"]


def background(name):
    return BACKGROUNDS[sorted(ICONS).index(name) % len(BACKGROUNDS)]


def path_data(points, closed):
    d = "M" + " L".join(f"{round(x + OFFSET, 2):g},{round(y + OFFSET, 2):g}" for x, y in points)
    return d + ("Z" if closed else "")


def vector(icon, mono):
    out = [
        '<?xml version="1.0" encoding="utf-8"?>',
        "<!-- Made by tools/icons.py: change the drawing there, not here. -->",
        '<vector xmlns:android="http://schemas.android.com/apk/res/android"',
        '    android:width="108dp"',
        '    android:height="108dp"',
        '    android:viewportWidth="108"',
        '    android:viewportHeight="108">',
    ]
    for s in icon.shapes:
        fill, stroke, width = s["fill"], s["stroke"], s["width"]
        if mono:
            if s["mono"] is None:
                continue
            if s["mono"] == "outline" or (s["mono"] == "line" and fill is None):
                fill, stroke, width = None, WHITE, max(width, 2.5)
            elif s["mono"] == "fill" and fill is None:
                stroke = WHITE
            else:
                fill, stroke = WHITE, None
        attrs = []
        if fill:
            attrs.append(f'android:fillColor="{fill}"')
        if stroke:
            attrs.append(f'android:strokeColor="{stroke}" android:strokeWidth="{width:g}"')
            attrs.append('android:strokeLineCap="round" android:strokeLineJoin="round"')
        attrs.append(f'android:pathData="{path_data(s["points"], s["closed"])}"')
        out.append("    <path " + "\n        ".join(attrs) + " />")
    out.append("</vector>")
    return "\n".join(out) + "\n"


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def write_resources():
    colours = ['<?xml version="1.0" encoding="utf-8"?>', "<!-- Made by tools/icons.py. -->", "<resources>"]
    for name, make in sorted(ICONS.items()):
        icon = make()
        write(os.path.join(RES, "drawable", f"ic_game_{name}_foreground.xml"), vector(icon, False))
        write(os.path.join(RES, "drawable", f"ic_game_{name}_monochrome.xml"), vector(icon, True))
        write(
            os.path.join(RES, "mipmap-anydpi-v26", f"ic_game_{name}.xml"),
            '<?xml version="1.0" encoding="utf-8"?>\n'
            "<!-- Made by tools/icons.py. -->\n"
            '<adaptive-icon xmlns:android="http://schemas.android.com/apk/res/android">\n'
            f'    <background android:drawable="@color/ic_game_{name}_background" />\n'
            f'    <foreground android:drawable="@drawable/ic_game_{name}_foreground" />\n'
            f'    <monochrome android:drawable="@drawable/ic_game_{name}_monochrome" />\n'
            "</adaptive-icon>\n",
        )
        colours.append(f'    <color name="ic_game_{name}_background">{background(name)}</color>')
    colours.append("</resources>")
    write(os.path.join(RES, "values", "game_icon_colours.xml"), "\n".join(colours) + "\n")


def alias(name, icon, enabled):
    return f"""        <activity-alias
            android:name=".icon.{name}"
            android:enabled="{enabled}"
            android:exported="true"
            android:icon="@mipmap/{icon}"
            android:roundIcon="@mipmap/{icon}"
            android:targetActivity=".MainActivity">
            <intent-filter>
                <action android:name="android.intent.action.MAIN" />
                <category android:name="android.intent.category.LAUNCHER" />
            </intent-filter>
        </activity-alias>"""


def write_manifest():
    """The launcher entries, between the two marks in the manifest: the
    app's own icon, enabled, and one for each puzzle, not (see
    LauncherIcon.kt, which turns them on and off)."""
    path = os.path.join(RES, "..", "AndroidManifest.xml")
    with open(path, encoding="utf-8") as f:
        text = f.read()
    begin = text.index("        <!-- icons:begin")
    end = text.index("        <!-- icons:end -->")
    first_line_end = text.index("\n", begin) + 1
    entries = [alias("app", "ic_launcher", "true")] + [alias(n, f"ic_game_{n}", "false") for n in sorted(ICONS)]
    write(path, text[:first_line_end] + "\n".join(entries) + "\n" + text[end:])


def draw_sheet(path, scale=3):
    from PIL import Image, ImageDraw  # only needed for the sheet

    size, pad, label = 108 * scale, 6 * scale, 14 * scale
    cols = 8
    names = sorted(ICONS)
    rows = (len(names) + cols - 1) // cols
    sheet = Image.new("RGB", (cols * (size + pad) + pad, 2 * rows * (size + pad + label) + pad), "#1E1E22")
    d = ImageDraw.Draw(sheet)

    def render(icon, mono, bg):
        k = 4  # drawn larger and scaled down, for smooth edges
        im = Image.new("RGB", (size * k, size * k), bg)
        dd = ImageDraw.Draw(im)
        f = scale * k
        for s in icon.shapes:
            fill, stroke, width = s["fill"], s["stroke"], s["width"]
            if mono:
                if s["mono"] is None:
                    continue
                if s["mono"] == "outline" or (s["mono"] == "line" and fill is None):
                    fill, stroke, width = None, "#DDE6F5", max(width, 2.5)
                elif s["mono"] == "fill" and fill is None:
                    stroke = "#DDE6F5"
                else:
                    fill, stroke = "#DDE6F5", None
            pts = [((x + OFFSET) * f, (y + OFFSET) * f) for x, y in s["points"]]
            if fill and s["closed"]:
                dd.polygon(pts, fill=fill)
            if stroke:
                w = max(1, round(width * f))
                line = pts + [pts[0]] if s["closed"] else pts
                dd.line(line, fill=stroke, width=w, joint="curve")
                for x, y in line:
                    dd.ellipse((x - w / 2, y - w / 2, x + w / 2, y + w / 2), fill=stroke)
        # What a round launcher shows: the middle 72 of the 108.
        mask = Image.new("L", im.size, 0)
        ImageDraw.Draw(mask).ellipse((18 * f, 18 * f, 90 * f, 90 * f), fill=255)
        out = Image.new("RGB", im.size, "#1E1E22")
        out.paste(im, (0, 0), mask)
        return out.resize((size, size), Image.LANCZOS)

    for half, mono in enumerate((False, True)):
        for n, name in enumerate(names):
            x = pad + (n % cols) * (size + pad)
            y = pad + (half * rows + n // cols) * (size + pad + label)
            sheet.paste(render(ICONS[name](), mono, "#3A4660" if mono else background(name)), (x, y))
            d.text((x + 4, y + size + 2), name + (" (themed)" if mono else ""), fill="#DDDDDD")
    sheet.save(path)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--sheet", help="also draw every icon, in colour and themed, to this PNG")
    ap.add_argument("--no-write", action="store_true", help="leave the app's resources alone")
    args = ap.parse_args()
    if not args.no_write:
        write_resources()
        write_manifest()
    if args.sheet:
        draw_sheet(args.sheet)
