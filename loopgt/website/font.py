"""The font of the pictures of the method, cut to what they draw.

Their words are in Virgil (``static/virgil.woff2``), and they use some sixty
of its five hundred characters. The site publishes those alone, as
``layout.FONT``, a sixth of the size and under a name of its own, since the
license of Virgil reserves its name. ``tests/website/font_test.py`` fails
when a picture draws a character that the cut lacks. Then run

    python -m loopgt.website.font

which needs fontTools and brotli (``pip install fonttools brotli``), as
nothing else here does, and write the README's pictures again, which hold
the font too (``readme.write``). The cut is WOFF and not WOFF2: it is 1 KB
larger, and the standard library can read it, so the test needs no more.
"""

import pathlib
import xml.etree.ElementTree

from loopgt.website import layout
from loopgt.website import loop_figure
from loopgt.website import roles_figure

_STATIC = pathlib.Path(__file__).resolve().parent / 'static'
_WHOLE = 'virgil.woff2'
# The name of the cut, and the records of a font that hold a name.
NAME = 'Method Sketch'
_NAME_RECORDS = (1, 3, 4, 6)


def characters() -> str:
    """Returns every character that the pictures draw, once, in order."""
    found = set()
    for picture in (loop_figure.svg(), roles_figure.svg()):
        for words in xml.etree.ElementTree.fromstring(picture).iter('text'):
            found.update(''.join(words.itertext()))
    return ''.join(sorted(found))


def cut() -> None:
    """Writes the font of the site again, from the whole one."""
    # Only who cuts the font needs fontTools.
    # pylint: disable-next=import-error,import-outside-toplevel
    from fontTools import subset, ttLib

    # With the dates of the whole font, so that the same characters give the
    # same file.
    font = ttLib.TTFont(_STATIC / _WHOLE, recalcTimestamp=False)
    cutter = subset.Subsetter()
    cutter.populate(text=characters())
    cutter.subset(font)
    short = NAME.replace(' ', '')
    for record in font['name'].names:
        if record.nameID in _NAME_RECORDS:
            record.string = short if record.nameID == 6 else NAME
    drawn = font['CFF '].cff
    drawn.fontNames = [short]
    drawn.topDictIndex[0].FullName = NAME
    drawn.topDictIndex[0].FamilyName = NAME
    font.flavor = 'woff'
    font.save(_STATIC / layout.FONT)


if __name__ == '__main__':
    cut()
