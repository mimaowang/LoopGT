"""Tests for the font of the pictures: what it holds and what it is called."""

import pathlib
import re
import struct
import unittest
import xml.etree.ElementTree
import zlib

from loopgt.website import figure_wording
from loopgt.website import font
from loopgt.website import layout
from loopgt.website import loop_figure

_STATIC = (pathlib.Path(__file__).resolve().parents[2] / 'loopgt' / 'website' /
           'static')
_NUMBER = re.compile(r'-?\d*\.?\d+')


def _read(table: bytes, at: int) -> int:
    """Returns the number of two bytes at a place of a table."""
    return struct.unpack_from('>H', table, at)[0]


def _tables() -> dict[str, bytes]:
    """Returns the tables of the font, which WOFF compresses one by one."""
    data = (_STATIC / layout.FONT).read_bytes()
    found = {}
    for i in range(_read(data, 12)):
        tag, start, packed, whole = struct.unpack_from('>4sLLL', data,
                                                       44 + 20 * i)
        table = data[start:start + packed]
        found[tag.decode()] = table if packed == whole else zlib.decompress(
            table)
    return found


def _glyphs(cmap: bytes) -> dict[str, int]:
    """Returns the glyph of each character, from the table's format 4."""
    tables = [
        struct.unpack_from('>HHL', cmap, 4 + 8 * i)[2]
        for i in range(_read(cmap, 2))
    ]
    at = next(at for at in tables if _read(cmap, at) == 4)
    size = _read(cmap, at + 6)
    found = {}
    for end in range(at + 14, at + 14 + size, 2):
        # Each run of characters: its end, its start, and how to get from a
        # character to its glyph.
        start = end + size + 2
        delta, place = start + size, start + 2 * size
        first, offset = _read(cmap, start), _read(cmap, place)
        for code in range(first, min(_read(cmap, end), 0xFFFE) + 1):
            glyph = code
            if offset:
                glyph = _read(cmap, place + offset + 2 * (code - first))
            if glyph:
                found[chr(code)] = (glyph + _read(cmap, delta)) % 0x10000
    return found


def _names(table: bytes) -> dict[int, set[str]]:
    """Returns the names that the font goes by, by their number."""
    number, start = struct.unpack_from('>HH', table, 2)
    found = {}
    for i in range(number):
        platform, _, _, name, length, offset = struct.unpack_from(
            '>6H', table, 6 + 12 * i)
        raw = table[start + offset:start + offset + length]
        found.setdefault(name, set()).add(
            raw.decode('latin-1' if platform == 1 else 'utf-16-be'))
    return found


def _width(words: str, size: float) -> float:
    """Returns how wide words are in the font, at a size."""
    tables = _tables()
    glyphs = _glyphs(tables['cmap'])
    last = _read(tables['hhea'], 34) - 1
    units = sum(
        _read(tables['hmtx'], 4 * min(glyphs[char], last)) for char in words)
    return units * size / _read(tables['head'], 18)


def _sides(path: str) -> tuple[float, float]:
    """Returns the left and the right end of a path of ``sketch.smooth``."""
    numbers = [float(number) for number in _NUMBER.findall(path)]
    x = numbers[0]
    seen = [x]
    for step in numbers[6::6]:
        x += step
        seen.append(x)
    return min(seen), max(seen)


class FontTest(unittest.TestCase):
    """The font holds what the pictures draw, under a name of its own."""

    def test_it_holds_every_character_of_the_pictures(self):
        missing = set(font.characters()) - set(_glyphs(_tables()['cmap']))
        self.assertEqual(
            missing, set(), 'the font lacks them: run '
            '"python -m loopgt.website.font", then readme.write')

    def test_it_does_not_take_the_name_that_the_license_reserves(self):
        names = _names(_tables()['name'])
        for number in (1, 3, 4, 6):
            with self.subTest(number=number):
                for name in names[number]:
                    self.assertNotIn('virgil', name.lower())
        self.assertEqual(names[1], {font.NAME})
        css = (_STATIC / layout.STYLE).read_text(encoding='utf-8')
        self.assertIn(f'@font-face {{\n  font-family: "{font.NAME}";', css)
        self.assertNotIn('"Virgil"', css)

    def test_the_words_on_the_way_of_the_people_fit_in_their_pill(self):
        picture = xml.etree.ElementTree.fromstring(loop_figure.svg())
        words = next(text for text in picture.iter('text')
                     if text.text == figure_wording.LOOP_PEOPLE)
        pill = next(path for path in picture.iter('path')
                    if path.get('class') == 'pill-people')
        css = (_STATIC / layout.STYLE).read_text(encoding='utf-8')
        size = float(
            re.search(r'\.loop \.label \{\s*font-size: ([\d.]+)px',
                      css).group(1))
        half = _width(words.text, size) / 2
        middle = float(words.get('x'))
        left, right = _sides(pill.get('d'))
        for margin in (middle - half - left, right - middle - half):
            self.assertGreater(margin, 8)
            self.assertLess(margin, 40)


if __name__ == '__main__':
    unittest.main()
