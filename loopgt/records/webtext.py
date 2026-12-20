"""The web text of a paper: the same text as its PDF, as HTML.

A paper's folder (``loopgt.records.writeups``) may hold ``html/``, which
``loopgt.pipelines.writeup_web`` makes from the paper's source:

*   ``paper.html``: the text, a part of a page and no page of its own: the
    abstract (``ABSTRACT``), the body, the references and the footnotes. The
    site puts it on the page of the paper.
*   ``figure-1.svg`` and so on: its figures.

The source was written by an agent. So this module says what a text may
hold, element by element and attribute by attribute (``problems``), and
nothing else of what TeX wrote reaches the site: no script, no style and no
address but that of a web page. An element of mathematics is one of MathML.
"""

from collections.abc import Mapping
import html.parser
import re

DIR = 'html'
TEXT_NAME = 'paper.html'
FIGURE_NAME = re.compile(r'figure-[1-9][0-9]?\.svg')
# The id of the section that holds the abstract.
ABSTRACT = 'abstract'

# The elements that have no content.
VOID = frozenset({'br', 'img', 'mspace'})
# What an element may say of itself, and the classes that it may have.
_ANY = frozenset({'id', 'class'})
_PLAIN = ('section', 'div', 'h2', 'h3', 'h4', 'p', 'span', 'em', 'strong',
          'code', 'br', 'ul', 'li', 'dl', 'dt', 'dd', 'figure', 'figcaption',
          'table', 'tr', 'td')
ELEMENTS: Mapping[str, frozenset[str]] = {
    **dict.fromkeys(_PLAIN, _ANY),
    'a':
        _ANY | {'href'},
    'img':
        _ANY | {'src', 'alt', 'width', 'height'},
    'math':
        frozenset({'display'}),
    'mrow':
        frozenset(),
    'mi':
        frozenset({'mathvariant'}),
    'mn':
        frozenset(),
    'mo':
        frozenset({
            'lspace', 'rspace', 'stretchy', 'fence', 'form', 'mathsize',
            'movablelimits', 'accent'
        }),
    'mtext':
        frozenset(),
    'mspace':
        frozenset({'width'}),
    'mstyle':
        frozenset({'displaystyle', 'scriptlevel'}),
    'mfrac':
        frozenset({'linethickness'}),
    'msqrt':
        frozenset(),
    'mroot':
        frozenset(),
    'msub':
        frozenset(),
    'msup':
        frozenset(),
    'msubsup':
        frozenset(),
    'munder':
        frozenset({'accentunder'}),
    'mover':
        frozenset({'accent'}),
    'munderover':
        frozenset({'accent', 'accentunder'}),
    'mtable':
        frozenset({'class', 'displaystyle'}),
    'mtr':
        frozenset({'class'}),
    'mtd':
        frozenset({'class'}),
}
CLASSES = frozenset({
    # Parts of the text.
    'abstract', 'statement', 'proof', 'equation', 'counter', 'figure', 'table',
    'references', 'reference', 'footnotes', 'label', 'scroll',
    # Columns: left, centred and right, a rule before one, above a row and
    # below it; and an array whose columns are those of an alignment.
    'l', 'c', 'r', 'bar', 'above', 'below', 'aligned', 'numbered',
})  # yapf: disable
_ID = re.compile(r'[a-z][a-z0-9.-]*')
_LENGTH = re.compile(r'-?[0-9]+(?:\.[0-9]+)?(?:em|ex|%)?')
_WORD = re.compile(r'[a-z0-9-]+')


class _Reader(html.parser.HTMLParser):
    """Reads a text and notes what it may not hold."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.wrong: list[str] = []
        self.open: list[str] = []
        self.ids: list[str] = []
        self.targets: list[str] = []
        self.images: list[str] = []

    def handle_starttag(self, tag: str, attrs: list) -> None:
        allowed = ELEMENTS.get(tag)
        if allowed is None:
            self.wrong.append(f'the element {tag}')
            return
        if tag not in VOID:
            self.open.append(tag)
        for key, value in attrs:
            if key not in allowed:
                self.wrong.append(f'the attribute {key} of {tag}')
            else:
                self._value(tag, key, value or '')

    def _value(self, tag: str, key: str, value: str) -> None:
        """Notes a value that is not in its form."""
        if key == 'class':
            fits = set(value.split()) <= CLASSES
        elif key == 'id':
            fits = bool(_ID.fullmatch(value))
            self.ids.append(value)
        elif key == 'href':
            inside = value.startswith('#')
            fits = inside or value.startswith(('https://', 'http://'))
            if inside:
                self.targets.append(value[1:])
        elif key == 'src':
            fits = bool(FIGURE_NAME.fullmatch(value))
            self.images.append(value)
        elif key == 'alt':
            fits = True
        else:
            fits = bool(_LENGTH.fullmatch(value) or _WORD.fullmatch(value))
        if not fits:
            self.wrong.append(f'{key}="{value}" of {tag}')

    def handle_endtag(self, tag: str) -> None:
        if tag in VOID:
            return
        if not self.open or self.open.pop() != tag:
            self.wrong.append(f'an end of {tag} without its start')

    def handle_comment(self, data: str) -> None:
        self.wrong.append('a comment')

    def handle_decl(self, decl: str) -> None:
        self.wrong.append('a declaration')

    def handle_pi(self, data: str) -> None:
        self.wrong.append('an instruction')

    def unknown_decl(self, data: str) -> None:
        self.wrong.append('a declaration')


def problems(text: str, figures: frozenset[str] = frozenset()) -> list[str]:
    """Checks the web text of a paper (module docstring).

    Args:
        text: The content of ``paper.html``.
        figures: The names of the figures beside it.

    Returns:
        One message for each thing that the text may not hold, for an id
        that stands twice, for a link inside the text that leads nowhere,
        and for a figure that is missing or that the text does not show.
    """
    reader = _Reader()
    reader.feed(text)
    reader.close()
    wrong = list(dict.fromkeys(reader.wrong))
    if reader.open:
        wrong.append(f'{reader.open[-1]} has no end')
    ids = set(reader.ids)
    if len(ids) != len(reader.ids):
        wrong.append('an id stands twice')
    wrong += sorted({
        f'a link to #{name}, which is not there' for name in reader.targets
        if name not in ids
    })
    if set(reader.images) != set(figures):
        wrong.append('its figures are not those beside it')
    if abstract(text) is None:
        wrong.append('it has no abstract')
    return wrong


_ABSTRACT = re.compile(
    rf'<section class="abstract" id="{ABSTRACT}">\n(.*?)\n</section>\n', re.S)


def abstract(text: str) -> str | None:
    """Returns the paragraphs of the abstract, or None if it has none."""
    found = _ABSTRACT.search(text)
    return found[1] if found else None


def body(text: str) -> str:
    """Returns the text without its abstract."""
    return _ABSTRACT.sub('', text, count=1)
