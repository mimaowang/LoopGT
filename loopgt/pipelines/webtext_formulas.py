"""Writes the formulas of a web text from those that tex4ht wrote.

tex4ht writes a formula as MathML with classes of its own. Two things of it a
browser shows in another way than TeX, and ``Formula`` sets them anew:

*   Letters in a font of their own, as a script A, are the characters that
    Unicode has for them: browsers know no other fonts in a formula.
*   Space around a sign is the one that TeX sets by the sign's class: none
    at a minus that begins a formula, and none in an index.
"""

from collections.abc import Mapping
import html
import re

from loopgt.pipelines import webtext_tree

_el = webtext_tree.el

# Where Unicode keeps the letters of a font: the first capital, the first
# small letter and the first digit, and the letters that stand elsewhere.
_FONTS: Mapping[str, tuple[int | None, int | None, int | None]] = {
    'script': (0x1d49c, 0x1d4b6, None),
    'bold': (0x1d400, 0x1d41a, 0x1d7ce),
    'bold-script': (0x1d4d0, 0x1d4ea, None),
    'fraktur': (0x1d504, 0x1d51e, None),
    'double-struck': (0x1d538, 0x1d552, 0x1d7d8),
    'sans-serif': (0x1d5a0, 0x1d5ba, 0x1d7e2),
    'monospace': (0x1d670, 0x1d68a, 0x1d7f6),
}
_ELSEWHERE = {
    'script': dict(zip('BEFHILMRego', 'ℬℰℱℋℐℒℳℛℯℊℴ')),
    'fraktur': dict(zip('CHIRZ', 'ℭℌℑℜℨ')),
    'double-struck': dict(zip('CHNPQRZ', 'ℂℍℕℙℚℝℤ')),
}


def _in_font(text: str, font: str) -> str:
    """Returns letters as the characters of a font.

    Raises:
        webtext_tree.TidyError: If a letter is not in it.
    """
    if font not in _FONTS:
        raise webtext_tree.TidyError(f'the font {font} in a formula')
    starts = _FONTS[font]
    found = []
    for char in text:
        for first, start in zip('Aa0', starts):
            place = ord(char) - ord(first)
            if 0 <= place < (10 if first == '0' else 26):
                if char in _ELSEWHERE.get(font, {}):
                    char = _ELSEWHERE[font][char]
                elif start is not None:
                    char = chr(start + place)
                break
        found.append(char)
    return ''.join(found)


# The classes of signs as tex4ht names them.
_SIGNS = {
    'MathClass-rel': 'rel',
    'MathClass-bin': 'bin',
    'MathClass-open': 'open',
    'MathClass-close': 'close',
    'MathClass-punc': 'punct',
    'MathClass-op': 'op',
    'MathClass-ord': 'ord',
}
# Signs that TeX sets as it sets a letter or a row of dots, and that tex4ht
# takes for an operation, a relation or a comma.
_OTHERS = {
    '/': 'ord',
    '.': 'ord',
    '|': 'ord',
    '\u2225': 'ord',
    '\u22ef': 'inner',
    '\u2026': 'inner',
}
# The slash of a fraction in a line: tex4ht writes the sign of a division.
_SLASH = '\u2215'
# The space that TeX sets between two parts of a formula by their classes, in
# em (Knuth, "The TeXbook", chapter 18); none where nothing stands here.
_THIN, _MEDIUM, _THICK = '0.167em', '0.222em', '0.278em'
_GAPS = {
    'ord': {
        'op': _THIN,
        'bin': _MEDIUM,
        'rel': _THICK,
        'inner': _THIN
    },
    'op': {
        'ord': _THIN,
        'op': _THIN,
        'rel': _THICK,
        'inner': _THIN
    },
    'bin':
        dict.fromkeys(('ord', 'op', 'open', 'inner'), _MEDIUM),
    'rel':
        dict.fromkeys(('ord', 'op', 'open', 'inner'), _THICK),
    'close': {
        'op': _THIN,
        'bin': _MEDIUM,
        'rel': _THICK,
        'inner': _THIN
    },
    'punct':
        dict.fromkeys(('ord', 'op', 'rel', 'open', 'close', 'punct', 'inner'),
                      _THIN),
    'inner': {
        **dict.fromkeys(('ord', 'op', 'open', 'punct', 'inner'), _THIN), 'bin':
            _MEDIUM,
        'rel':
            _THICK
    },
}
# In an index only the name of a function keeps its space.
_INDEX_GAPS = {
    kind: {
        'op': _THIN
    } for kind in ('ord', 'close', 'inner')
} | {
    'op': dict.fromkeys(('ord', 'op'), _THIN)
}
# A sign such as a minus has one side only, and no space, after one of these
# or at the start, and before one of the others or at the end.
_NOT_BEFORE_BIN = frozenset({'', 'rel', 'bin', 'open', 'punct', 'op'})
_NOT_AFTER_BIN = frozenset({'', 'rel', 'close', 'punct'})
_LARGE = frozenset('∑∏∐∫∬∭∮⋂⋃⋁⋀⨁⨂⨀⨄⨆')
_FUNCTION = '\u2061'
_INDEXED = frozenset(
    {'msub', 'msup', 'msubsup', 'munder', 'mover', 'munderover'})
# What tex4ht says of these parts of a formula, and MathML lays out.
_KEPT = {
    'mo': ('stretchy', 'fence', 'form', 'mathsize', 'accent'),
    'mover': ('accent',),
    'munder': ('accentunder',),
    'munderover': ('accent', 'accentunder'),
    'mfrac': ('linethickness',),
}
COLUMNS = {'left': 'l', 'center': 'c', 'right': 'r'}


def _kind(node: webtext_tree.Node) -> str:
    """Returns the class of a part of a formula, which says what space it
    has beside its neighbours."""
    if node.tag == 'mo':
        sign = node.text().strip().replace(_SLASH, '/')
        if sign in _LARGE:
            return 'op'
        kind = _SIGNS.get(node.class_, 'ord')
        return kind if kind in ('open', 'close') else _OTHERS.get(sign, kind)
    if node.tag == 'mi':
        return 'op' if node.class_ in ('qopname', 'loglike',
                                       'MathClass-op') else 'ord'
    if node.tag in _INDEXED and node.nodes:
        kind = _kind(node.nodes[0])
        return kind if kind in ('op', 'rel') else 'ord'
    if node.tag in ('mrow', 'mstyle') and node.nodes:
        inside = [
            child for child in node.nodes if child.text().strip() != _FUNCTION
        ]
        if len(inside) == 1:
            return _kind(inside[0])
        if inside:
            edges = _kind(inside[0]), _kind(inside[-1])
            # Brackets that grow with what they hold.
            return {
                ('op', 'op'): 'op',
                ('open', 'close'): 'inner'
            }.get(edges, 'ord')
    return 'ord'


def _edges(node: webtext_tree.Node) -> tuple[str, str]:
    """Returns the classes that a part shows to what stands before it and to
    what stands after it. They differ for brackets of a size that the author
    chose, as ``\\bigl(``, which tex4ht puts in one part with what they
    hold."""
    nodes = node.nodes
    if (node.tag == 'mrow' and len(nodes) > 1 and
            'mathsize' in nodes[0].attributes and
        (_kind(nodes[0]), _kind(nodes[-1])) == ('open', 'close')):
        return 'open', 'close'
    kind = '' if node.tag == 'mspace' else _kind(node)
    return kind, kind


def _whole_numbers(nodes: list[webtext_tree.Node]) -> list[webtext_tree.Node]:
    """Returns parts of a formula with the digits of a number, and its point,
    as one part: tex4ht has each digit by itself."""
    found: list[webtext_tree.Node] = []
    for place, node in enumerate(nodes):
        after = nodes[place + 1].tag if place + 1 < len(nodes) else ''
        point = node.tag == 'mo' and node.text().strip() == '.'
        if (found and found[-1].tag == 'mn' and (node.tag == 'mn' or
                                                 (point and after == 'mn'))):
            last = found[-1]
            found[-1] = webtext_tree.Node(
                'mn', last.attributes,
                [last.text().strip() + node.text().strip()])
        else:
            found.append(node)
    return found


def _kinds(nodes: list[webtext_tree.Node],
           before: str) -> list[tuple[str, str]]:
    """Returns the classes of parts that stand in a row (``_edges``), '' for
    a space. A sign of an operation that has only one side is a letter."""
    kinds = [_edges(node) for node in nodes]
    places = [place for place, kind in enumerate(kinds) if kind[0]]
    for number, place in enumerate(places):
        following = (kinds[places[number + 1]][0] if number +
                     1 < len(places) else '')
        if kinds[place][0] == 'bin' and (before in _NOT_BEFORE_BIN or
                                         following in _NOT_AFTER_BIN):
            kinds[place] = ('ord', 'ord')
        before = kinds[place][1]
    return kinds


class Formula:
    """Writes formulas."""

    def __init__(self):
        self.tags: list[str] = []

    def formula(self, node: webtext_tree.Node, display: bool) -> str:
        """Returns a formula. The tag that stands beside it, as (SBRD),
        goes to ``tags``."""
        self.tags = []
        return _el('math',
                   self._row(node.nodes, False, None),
                   display='block' if display else None)

    def _row(self,
             nodes: list[webtext_tree.Node],
             index: bool,
             font: str | None,
             before: str = '',
             after: str = '') -> str:
        """Returns parts that stand in a row, with the space between them.

        Args:
            nodes: The parts.
            index: Whether they stand in an index.
            font: The font of their letters, if it is one of its own.
            before: The class of what stands before them.
            after: The class of what stands after them.
        """
        gaps = _INDEX_GAPS if index else _GAPS
        shown = _whole_numbers([
            node for node in nodes
            if node.text().strip() != _FUNCTION and not self._is_mark(node)
        ])
        found = []

        def space(kind: str) -> None:
            gap = gaps.get(before, {}).get(kind)
            if gap:
                found.append(_el('mspace', width=gap))

        for node, (left, right) in zip(shown, _kinds(shown, before)):
            if left:
                space(left)
                before = right
            found.append(self._part(node, index, font))
        if shown:
            space(after)
        return ''.join(found)

    def _is_mark(self, node: webtext_tree.Node) -> bool:
        """Whether a part prints nothing in its place: the place of a label,
        or the tag of an equation, which is noted."""
        if node.tag != 'mstyle' or node.class_ not in ('label', 'maketag'):
            return False
        if node.class_ == 'maketag':
            self.tags.append(' '.join(node.text().split()))
        return True

    def _group(self, node: webtext_tree.Node, index: bool,
               font: str | None) -> str:
        """Returns one argument, as an index: a row if it has not exactly
        one part."""
        parts = [node] if node.tag != 'mrow' else node.nodes
        shown = [part for part in parts if part.text().strip() != _FUNCTION]
        while len(shown) == 1 and shown[0].tag == 'mrow':
            shown = [
                part for part in shown[0].nodes
                if part.text().strip() != _FUNCTION
            ]
        if len(shown) == 1 and not self._is_mark(shown[0]):
            return self._part(shown[0], index, font)
        return _el('mrow', self._row(shown, index, font))

    def _part(self, node: webtext_tree.Node, index: bool,
              font: str | None) -> str:
        """Returns a part of a formula.

        Args:
            node: The part.
            index: Whether it stands in an index, where signs have no space.
            font: The font of its letters, if it is one of its own.
        """
        tag = node.tag
        if tag in ('mi', 'mn', 'mtext', 'mo', 'mspace'):
            return self._token(node, index, font)
        if tag == 'mrow':
            return _el('mrow', self._row(node.nodes, index, font))
        if tag == 'mstyle':
            return self._style(node, index, font)
        if tag == 'mfrac':
            top, bottom = self._arguments(node, 2)
            return _el(
                'mfrac',
                self._group(top, index, font) +
                self._group(bottom, index, font), **self._kept(node))
        if tag == 'msqrt':
            return _el('msqrt', self._row(self._inside(node), index, font))
        if tag == 'mroot':
            inside, degree = self._arguments(node, 2)
            return _el(
                'mroot',
                self._group(inside, index, font) +
                self._group(degree, True, font))
        if tag in _INDEXED:
            return self._indexed(node, index, font)
        if tag == 'mtable':
            return self._table(node, font)
        raise webtext_tree.TidyError(f'{tag} in a formula')

    def _inside(self, node: webtext_tree.Node) -> list[webtext_tree.Node]:
        """Returns what a root holds, without the row around it."""
        nodes = node.nodes
        while len(nodes) == 1 and nodes[0].tag == 'mrow':
            nodes = nodes[0].nodes
        return nodes

    def _arguments(self, node: webtext_tree.Node,
                   number: int) -> list[webtext_tree.Node]:
        if len(node.nodes) != number:
            raise webtext_tree.TidyError(
                f'{node.tag} with {len(node.nodes)} parts')
        return node.nodes

    def _kept(self, node: webtext_tree.Node) -> dict[str, str]:
        return {
            key: node.attributes[key]
            for key in _KEPT.get(node.tag, ())
            if node.attributes.get(key)
        }

    def _style(self, node: webtext_tree.Node, index: bool,
               font: str | None) -> str:
        """Returns what a style holds: with its font, its text, or its size."""
        if set(node.attributes) - {
                'class', 'mathvariant', 'displaystyle', 'scriptlevel', 'id'
        }:
            raise webtext_tree.TidyError(
                f'mstyle with {sorted(node.attributes)}')
        font = node.attributes.get('mathvariant') or font
        content = self._row(node.nodes, index, font)
        size = {
            key: node.attributes[key]
            for key in ('displaystyle', 'scriptlevel')
            if node.attributes.get(key)
        }
        if size:
            return _el('mstyle', content, **size)
        return content if len(node.nodes) == 1 else _el('mrow', content)

    def _token(self, node: webtext_tree.Node, index: bool,
               font: str | None) -> str:
        """Returns a letter, a number, a word, a sign or a space."""
        if node.tag == 'mspace':
            width = node.attributes.get('width', '')
            if not re.fullmatch(r'-?[0-9.]+em', width):
                raise webtext_tree.TidyError(f'a space of {width} in a formula')
            return _el('mspace', width=width)
        if node.nodes:
            # tex4ht sets the name of a function in two signs.
            return self._row(node.nodes, index, font)
        text = node.text()
        if node.tag == 'mtext':
            # The space at the ends of a text is the author's.
            text = re.sub(r'\s+', ' ', text.replace('\xa0', ' '))
            return _el('mtext',
                       html.escape(re.sub(r'^ | $', '\xa0', text), False))
        text = ''.join(text.split()).replace('\xa0', '')
        if not text:
            return ''
        variant = node.attributes.get('mathvariant') or font
        if node.tag == 'mo':
            return self._sign(node, text)
        if variant and variant != 'normal':
            text = _in_font(text, variant)
        upright = variant == 'normal' and len(text) == 1 and node.tag == 'mi'
        return _el(node.tag,
                   html.escape(text, False),
                   mathvariant='normal' if upright else None)

    def _sign(self, node: webtext_tree.Node, text: str) -> str:
        """Returns a sign. It has no space of its own, which a browser would
        choose by the sign: the row that it stands in sets it."""
        kept = self._kept(node)
        if kept.get('accent') != 'true':
            kept = {'lspace': '0', 'rspace': '0', **kept}
        return _el('mo', html.escape(text.replace(_SLASH, '/'), False), **kept)

    def _indexed(self, node: webtext_tree.Node, index: bool,
                 font: str | None) -> str:
        """Returns a part with indices, or with a mark above or below."""
        base, *others = self._arguments(
            node, 3 if node.tag in ('msubsup', 'munderover') else 2)
        while base.tag == 'mrow' and len(base.nodes) == 1:
            base = base.nodes[0]
        shown = [
            part for part in base.nodes if part.text().strip() != _FUNCTION
        ] if base.tag == 'mrow' else [base]
        if len(shown) == 1:
            written = self._part(shown[0], index, font)
        else:
            written = _el('mrow', self._row(shown, index, font))
        return _el(node.tag, (written or _el('mrow')) +
                   ''.join(self._group(other, True, font) for other in others),
                   **self._kept(node))

    def _table(self, node: webtext_tree.Node, font: str | None) -> str:
        """Returns an array or an alignment: the place of each column as a
        class of its cells, which the style sheet of the site knows."""
        lines = node.attributes.get('columnlines', '').split()
        aligned = node.class_ in ('align', 'align-star', 'aligned',
                                  'gather-star', 'gather', 'split')
        rows: list[tuple[list[str], list[str]]] = []
        rule = False
        for row in node.nodes:
            if row.tag != 'mtr':
                raise webtext_tree.TidyError(f'{row.tag} in an array')
            if row.class_ == 'array-vspace':
                continue
            if row.class_ == 'array-hline':
                rule = True
                continue
            cells = []
            for number, cell in enumerate(row.nodes):
                cells.append(self._cell(cell, number, lines, font))
            if not any(cells):
                continue
            rows.append((['above'] if rule else [], cells))
            rule = False
        if rule and rows:
            rows[-1][0].append('below')
        return _el(
            'mtable',
            ''.join(
                _el('mtr', ''.join(cells).rstrip(), class_=' '.join(classes))
                for classes, cells in rows),
            class_='aligned' if aligned else None,
            displaystyle='true' if aligned else None)

    def _cell(self, cell: webtext_tree.Node, number: int, lines: list[str],
              font: str | None) -> str:
        """Returns a cell of an array; '' for one that prints nothing in an
        alignment, after its last column."""
        if cell.class_ == 'align-label':
            text = ' '.join(cell.text().split())
            if not text:
                return ''
            return _el('mtd',
                       _el('mtext', html.escape(text, False)),
                       class_='numbered')
        place = COLUMNS.get(cell.attributes.get('columnalign', ''), '')
        place = {'align-odd': 'r', 'align-even': 'l'}.get(cell.class_, place)
        # An empty letter stands where the two sides of an alignment meet,
        # as in ``={}&``, so that a sign there keeps its space.
        content = self._row(cell.nodes,
                            False,
                            font,
                            before='ord' if cell.class_ == 'align-even' else '',
                            after='ord' if cell.class_ == 'align-odd' else '')
        if not content and not cell.class_:
            return ''
        classes = [place] if place else []
        if 0 < number <= len(lines) and lines[number - 1] == 'solid':
            classes.append('bar')
        return _el('mtd', content, class_=' '.join(classes))
