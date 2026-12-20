"""Plain text, the name of a person and the title of a source, for TeX."""

import re
import unicodedata

_TEX_SPECIAL = {
    '\\': r'\textbackslash{}',
    '&': r'\&',
    '%': r'\%',
    '$': r'\$',
    '#': r'\#',
    '_': r'\_',
    '{': r'\{',
    '}': r'\}',
    '~': r'\textasciitilde{}',
    '^': r'\textasciicircum{}',
}
# The command of an accent, by its combining mark, and of a letter that is
# no letter with an accent (``name``).
_ACCENTS = {
    '\u0300': r'\`',
    '\u0301': r"\'",
    '\u0302': r'\^',
    '\u0303': r'\~',
    '\u0304': r'\=',
    '\u0306': r'\u',
    '\u0307': r'\.',
    '\u0308': r'\"',
    '\u030a': r'\r',
    '\u030b': r'\H',
    '\u030c': r'\v',
    '\u0327': r'\c',
    '\u0328': r'\k',
}
_LETTERS = {
    'ø': r'{\o}',
    'Ø': r'{\O}',
    'ł': r'{\l}',
    'Ł': r'{\L}',
    'ß': r'{\ss}',
    'æ': r'{\ae}',
    'Æ': r'{\AE}',
    'œ': r'{\oe}',
    'Œ': r'{\OE}',
}
# A symbol in the title of a source, as $Q$: TeX sets it as one.
_SYMBOL = re.compile(r'(\$[A-Za-z0-9]+\$)')


def escaped(text: str) -> str:
    """Returns a text with what TeX reads as a command escaped."""
    return ''.join(_TEX_SPECIAL.get(char, char) for char in text)


def name(author: str) -> str:
    """Returns an author's name for ``references.bib``.

    BibTeX knows a letter with an accent only as a command in braces. It
    skips the bytes of any other, so it reads the first name "Álvaro" as
    "lvaro": a word in lower case, which it takes for the "von" of a
    surname and sorts by.
    """
    letters: list[str] = []
    for char in unicodedata.normalize('NFC', author):
        plain, *marks = unicodedata.normalize('NFD', char)
        if len(marks) == 1 and marks[0] in _ACCENTS and plain.isascii():
            letters.append('{' + _ACCENTS[marks[0]] + '{' + plain + '}}')
        else:
            letters.append(_LETTERS.get(char) or escaped(char))
    return ''.join(letters)


def heading(title: str) -> str:
    """Returns the title of a source for ``references.bib``."""
    return ''.join(part if _SYMBOL.fullmatch(part) else escaped(part)
                   for part in _SYMBOL.split(title))
