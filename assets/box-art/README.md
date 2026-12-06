# Box art for the chooser

The chooser's optional "cartridge" cards (issue #49): a flat colour, the puzzle's name, a band of
stripes, and a painting in a white frame that its main figure breaks out of. The paintings are
generated with Ideogram; everything else is drawn around them. This folder holds what is needed
to make them again or to make them differently:

| File | What it is |
| --- | --- |
| `box-art.json` | The prompt (in parts), each puzzle's subject, the generation settings, where the frame goes, and the card's layout. **Edit this to try things.** |
| `boxart.py` | Prints prompts, fits a generated painting to the standard frame, and draws cards and review sheets. Needs Python 3 with Pillow and numpy. |
| `fonts/` | Fredoka (SIL Open Font License, see `fonts/OFL.txt`), used at Bold for the titles. |
| `examples/` | Two generated images as they came from Ideogram, and a sheet of finished cards. |

No artwork has been chosen yet and none is in the app. The candidates made so far are in the
Ideogram account that generated them.

## Making a painting

```sh
./boxart.py prompt net          # the prompt for one puzzle
./boxart.py prompt --all        # all forty
```

Paste the prompt into Ideogram with these settings (`ideogram` in `box-art.json`):

| Setting | Value | Why |
| --- | --- | --- |
| Model | Ideogram 4.6 | Version 3 gave a generic retro look; 4.6 keeps the frame and the break-out. |
| Size | 2048 x 2048 (1:1) | Square leaves room on every side of the frame for what breaks out of it. |
| Background | Transparent | Only the frame and what crosses it should remain. See "When the inside comes back empty". |
| Magic prompt | Off | The prompt is already complete; rewriting loses the frame. |
| Images | 4 | About one in four comes back unusable. |

Save the results as `<puzzle>-<n>.png` (for example `net-1.png`) in a folder of their own.

### How the prompt is put together

`prompt.transparent` in `box-art.json` is a template over these parts, in this order:

1. **opening**: what kind of picture it is.
2. **frame**: the 3:2 rectangle with a thin white border and a black keyline, centred, about three
   quarters of the image wide.
3. **breach**: the largest figure extends past the frame's top or side; the border is otherwise
   unbroken.
4. **medium**: gouache and acrylic, loose brushwork, pulp paperback figures, montage, sparkles,
   faded print.
5. **subject**: the puzzle's own sentence, from `puzzles.<name>.subject`.
6. **closing**: no text or logos.

Change a part and every puzzle's prompt changes with it. A subject that says which part of the
figure crosses which edge ("his raised arm and cape extend beyond the top and right edges of the
frame") gets a better break-out than one that leaves it to the model; Undead, Net, Palisade and
Singles are written that way, the other thirty-six are not yet.

The style is described in words only. Photographs of real boxes are not used as style
references, and the prompt asks for no names, logos or lettering, so that the result is original
work in the manner of the period rather than a copy of anyone's.

### When the inside comes back empty

With a transparent background Ideogram sometimes removes the scene inside the frame as well,
leaving a figure in an empty outline. It happened to every candidate for Palisade and Singles.
Those two have `"variant": "keyed"`: the prompt asks for a flat magenta backdrop instead, the
background setting is **Opaque**, and `boxart.py` removes the magenta itself (whatever is close
to the corner's colour and joined to the image's edge). Any puzzle can be switched to this.

## From a painting to a card

```sh
./boxart.py normalise net-1.png net.png     # the painting, with its frame where every frame is
./boxart.py card net net-1.png card.png     # one card
./boxart.py sheet candidates/ sheet.png     # every <puzzle>-<n>.png in a folder, a puzzle per row
```

Ideogram draws the frame at a different size and shape each time (between about 1.3:1 and
1.75:1, and from half to nearly all of the image's width). `normalise` finds it and maps it onto
one rectangle, so that the frame's outer edge is the same on every card:

| | Pixels | |
| --- | --- | --- |
| Generated image | 2048 x 2048 | 1:1, transparent outside the frame |
| Normalised painting | 1200 x 1000 | 6:5 (`normalise.canvas`) |
| Frame's outer edge | 900 x 600 at (150, 325) | 3:2 (`normalise.frame`: left, top, right, bottom) |
| Room for what breaks out | 325 above, 150 each side, 75 below | |
| Frame's border | about 8 white + 2 black | drawn by Ideogram, so it varies a little; not redrawn |

The frame is found from transparency alone: the rows and columns that are opaque nearly all the
way across. The image is then stretched to fit, by different amounts across and down when the
generated frame is not 3:2; up to about 15% does not show in a painting. A candidate is reported
as unusable when the frame is under 97% opaque inside (the empty-inside failure), narrower than
half the image, or outside 1.2:1 to 1.9:1 (`normalise` in `box-art.json`).

The card (`card` in `box-art.json`), in the same units:

| | |
| --- | --- |
| Card | 1200 x 1240, corners rounded by 64 |
| Margin | 60 left and right, for the title and the stripes |
| Title | Fredoka Bold, capitals, white, 160 high at 28 from the top; made smaller until it fits the width |
| Stripes | five of 14 (70 in all) from 232 down: red, orange, yellow, green, blue |
| Painting | the 1200 x 1000 picture from 240 down, so the frame is at 565 to 1165 and 150 in from each side |
| Colour | `puzzles.<name>.colour` if set; otherwise the one of `card.colours` furthest in hue from the painting |

In the app the card is shown between 140 and 295 dp wide, which is up to about 885 px on the
densest screens; a normalised painting scaled to 768 x 640 as WebP is enough, at roughly 100 KB
a puzzle. The colour, title and stripes are meant to be drawn by the app, not baked into the
picture, so that they stay sharp and can follow the app's language and settings.
