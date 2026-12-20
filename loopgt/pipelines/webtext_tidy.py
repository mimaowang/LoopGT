"""Makes the web text of a paper from the HTML that tex4ht wrote.

tex4ht turns what TeX typeset into HTML with the marks of its fonts and of
its own classes. ``tidy`` reads that as a tree and writes a new text from
the parts that it knows (``loopgt.records.webtext``): an element or a class
that it does not know ends it with an error, and is never passed on. So a
text either is whole or is not there.

An anchor is called by what it is, ``theorem-2`` or ``equation-13``, with the
number that the paper prints, so a link to it lasts. ``webtext_formulas``
writes the formulas.
"""

from collections.abc import Callable, Iterable, Mapping, Sequence
import dataclasses
import html
import re

from loopgt.pipelines import webtext_formulas
from loopgt.pipelines import webtext_tree
from loopgt.records import webtext

_el = webtext_tree.el


def _slug(text: str) -> str:
    """Returns a number or a name as the end of an id."""
    return re.sub(r'[^a-z0-9.]+', '-', text.lower()).strip('-.')


# A font of the text by the name that tex4ht gives it, without its size.
_FONT_TAGS: Mapping[str, str | None] = {
    'lmr': None,
    'lmri': 'em',
    'lmro': 'em',
    'lmbx': 'strong',
    'lmb': 'strong',
    'lmbxi': 'strong',
    'lmtt': 'code',
    'lmcsc': None,
}
_FONT = re.compile(r'(?:ec|ts1|rm|t1)-([a-z]+)-?\d+(?:x-x-\d+)?')
# The space that TeX breaks lines at; the space of a \\quad stays.
_BLANK = ' \t\r\n'
# What the ids of the parts of a table begin with.
_TABLE = 'TBL'
# The rules of a table, which tex4ht has in its style sheet.
_RULE = re.compile(
    r'tr#(TBL-[0-9-]+)\s*\{border-(top|bottom):[0-9.]+em solid #000;?\}\s*')
_RULED = {'top': 'above', 'bottom': 'below'}
# The numbered parts of a text, by the word that begins them.
_STATEMENT = re.compile(
    r'([A-Z][a-z]+)\s+([A-Z0-9][A-Za-z0-9.]*?)\.?(?=\s|$|\()')
_ANCHOR = re.compile(
    r'\\newlabel\{([^}]+)\}\{\{\\rEfLiNK\{([^}]*)\}\{\\csname :autoref'
    r'\\endcsname\{([^}]*)\}(.*?)\}\}\{')


@dataclasses.dataclass(frozen=True)
class Label:
    """Where a label of the source stands.

    Attributes:
        anchor: The anchor that tex4ht gave it.
        kind: What it is in, as ``theorem``.
        number: What the text prints for it, as ``2`` or ``(SBRD)``.
    """
    anchor: str
    kind: str
    number: str


def _plain(tex: str) -> str:
    """Returns the number of a label without the commands around it."""
    return ''.join(re.sub(r'\\[A-Za-z]+\s*|[{}]', '', tex).split())


def labels(aux: str) -> dict[str, Label]:
    """Returns the labels of the source, by name, from the ``.aux`` file that
    TeX wrote with tex4ht."""
    return {
        name: Label(anchor, kind, _plain(number))
        for name, anchor, kind, number in _ANCHOR.findall(aux)
    }


_PRINTED = re.compile(r'\\newlabel\{([^}]+)\}\{\{(.*?)\}\{')


def printed(aux: str) -> dict[str, str]:
    """Returns the number of each label of the source, by name, from the
    ``.aux`` file of the PDF: without the commands around it."""
    return {name: _plain(number) for name, number in _PRINTED.findall(aux)}


def rules(styles: Iterable[str]) -> dict[str, set[str]]:
    """Returns the rules of the tables of a text: the classes of each row
    that has one, by the row's id.

    Args:
        styles: The lines of the style sheet that tex4ht wrote.

    Raises:
        webtext_tree.TidyError: If a line about a row of a table is of
            another form.
    """
    found: dict[str, set[str]] = {}
    for line in styles:
        if f'#{_TABLE}' not in line:
            continue
        rule = _RULE.fullmatch(line.strip())
        if rule is None:
            raise webtext_tree.TidyError(f'a style of a table: {line[:60]}')
        found.setdefault(rule[1], set()).add(_RULED[rule[2]])
    return found


class _Text:
    """Writes the text of a paper."""

    def __init__(self, found: Mapping[str, Label],
                 sizes: Sequence[tuple[int, int]], ruled: Mapping[str,
                                                                  set[str]]):
        self._sizes = sizes
        self._ruled = ruled
        self._formulas = webtext_formulas.Formula()
        # The id of each anchor of tex4ht.
        self._names: dict[str, str] = {}
        for label in found.values():
            kind = 'section' if label.kind.endswith('section') else label.kind
            self._names[label.anchor] = f'{_slug(kind)}-{_slug(label.number)}'
        self._given: set[str] = set()
        self._figures = 0

    # Anchors.

    def _take(self, node: webtext_tree.Node, name: str = '') -> str | None:
        """Returns the id of a part, and takes the anchors that stand in it
        out of the tree.

        Args:
            node: The part.
            name: The id by what the part says of itself. Without one it has
                the id of the first label that stands in it.
        """
        found = []
        for inside in node.walk():
            # The rows and the cells of a table have ids that are no anchors.
            anchor = inside.attributes.get('id', '')
            if anchor and not anchor.startswith(_TABLE):
                del inside.attributes['id']
                found.append(anchor)
        named = [
            self._names[anchor] for anchor in found if anchor in self._names
        ]
        name = name or (named[0] if named else '')
        if not name:
            return None
        for anchor in found:
            self._names[anchor] = name
        if name in self._given:
            return None
        self._given.add(name)
        return name

    def prepare(self, body: webtext_tree.Node) -> None:
        """Names every anchor, before a link to one of them is written."""
        for node in body.walk():
            mark = next((child for child in node.nodes
                         if child.class_ in ('titlemark', 'head')), None)
            if node.tag in ('h3', 'h4', 'h5') and mark is not None:
                name = f'section-{_slug(mark.text())}'
            elif node.class_ == 'newtheorem':
                head = node.nodes[0].nodes[0]
                said = _STATEMENT.match(' '.join(head.text().split()))
                name = f'{said[1].lower()}-{_slug(said[2])}' if said else ''
                node = head
            elif node.tag == 'p' and node.class_ == 'bibitem':
                name = f'reference-{_slug(node.nodes[0].text())}'
            else:
                continue
            if name:
                node.attributes['name'] = name
                for inside in node.walk():
                    if inside.attributes.get('id'):
                        self._names[inside.attributes['id']] = name

    # Text inside a block.

    def _inline(self, children: list[webtext_tree.Node | str]) -> str:
        """Returns text with its links, its fonts and its formulas."""
        found = ''.join(
            self._words(child) if isinstance(child, str) else self._span(child)
            for child in children)
        for tag in ('em', 'strong'):
            # A font ends at each word that TeX breaks a line after.
            found = re.sub(rf'</{tag}>(\s*)<{tag}>', r'\1', found)
        return re.sub(r'[ \n]+', ' ', found)

    def _words(self, text: str) -> str:
        return html.escape(re.sub(r'[ \t\r\n]+', ' ', text), quote=False)

    def _span(self, node: webtext_tree.Node) -> str:
        """Returns an element inside a block."""
        if node.tag == 'math':
            return self._formulas.formula(node, False)
        if node.tag == 'br':
            return '<br>'
        if node.tag == 'p':
            return self._inline(node.children)
        if node.tag == 'a':
            return self._link(node)
        if node.tag != 'span':
            raise webtext_tree.TidyError(
                f'{node.tag} of class "{node.class_}" in a line')
        content = self._inline(node.children)
        if node.class_ in ('cite', 'head', 'content', 'id', 'thank-mark',
                           'titlemark'):
            return content
        if node.class_ == 'paragraphHead':
            return content if '<strong>' in content else _el('strong', content)
        font = _FONT.fullmatch(node.class_)
        if font is None or font[1] not in _FONT_TAGS:
            raise webtext_tree.TidyError(f'a span of class "{node.class_}"')
        tag = _FONT_TAGS[font[1]]
        if tag is None or not content.strip():
            return content
        lead = ' ' if content.startswith(' ') else ''
        tail = ' ' if content.endswith(' ') else ''
        return f'{lead}{_el(tag, content.strip(" "))}{tail}'

    def _link(self, node: webtext_tree.Node) -> str:
        """Returns a link, or the place that links lead to."""
        content = self._inline(node.children)
        target = node.attributes.get('href', '')
        if target.startswith('#'):
            name = self._names.get(target[1:])
            if name is None:
                raise webtext_tree.TidyError(
                    f'a link to {target}, which has no name')
            return _el('a', content, href=f'#{name}')
        if target:
            return _el('a', re.sub(r'</?code>', '', content), href=target)
        name = self._names.get(node.attributes.get('id', ''))
        if name is None or name in self._given:
            return content
        self._given.add(name)
        return _el('span', content, id=name)

    # Blocks.

    def blocks(self, children: list[webtext_tree.Node | str]) -> list[str]:
        """Returns the blocks of a part of the text."""
        found = []
        for child in children:
            if isinstance(child, str):
                if child.strip():
                    raise webtext_tree.TidyError(
                        f'text outside a paragraph: {child[:40]!r}')
                continue
            found += self._block(child)
        return [block for block in found if block]

    def _block(self, node: webtext_tree.Node) -> list[str]:
        """Returns the blocks that an element stands for."""
        kinds: dict[str, Callable[[webtext_tree.Node], list[str]]] = {
            'newtheorem': self._statement,
            'proof': self._proof,
            'thebibliography': lambda node: self.blocks(node.children),
            'bibitem': self._reference,
            'footnotes': self._footnotes,
            'tabular': lambda node: [self._tabular(node)],
        }
        if node.class_ in kinds:
            return kinds[node.class_](node)
        if node.tag == 'p':
            return self._paragraph(node)
        if node.tag in ('h3', 'h4', 'h5'):
            return [self._heading(node)]
        if node.tag == 'math':
            return [self._equation(node, '', node)]
        if node.tag == 'table' and node.class_ in ('equation', 'equation-star'):
            return [self._numbered(node)]
        if node.tag in ('ul', 'dl'):
            return [self._list(node)]
        if node.tag == 'figure':
            return [self._figure(node)]
        if node.tag == 'div' and node.class_ in ('table', 'figure', 'center',
                                                 'flushleft'):
            return self.blocks(node.children)
        if node.tag == 'a' and not node.attributes.get('href'):
            return [self._link(node)]
        raise webtext_tree.TidyError(f'{node.tag} of class "{node.class_}"')

    def _paragraph(self, node: webtext_tree.Node) -> list[str]:
        content = self._inline(node.children).strip()
        return [_el('p', content)] if content else []

    def _heading(self, node: webtext_tree.Node) -> str:
        mark = next(
            (child for child in node.nodes if child.class_ == 'titlemark'),
            None)
        name = self._take(node, node.attributes.get('name', ''))
        number = ''
        if mark is not None:
            node.children.remove(mark)
            number = _el('span', mark.text().strip(), class_='counter') + ' '
        title = self._inline(node.children).strip()
        if mark is None:
            name = 'section-' + _slug(re.sub(r'<[^>]*>', '', title))
            self._given.add(name)
        # The title of the paper is the first heading of its page.
        tag = {'h3': 'h2', 'h4': 'h3', 'h5': 'h4'}[node.tag]
        return _el(tag, number + title, id=name)

    def _statement(self, node: webtext_tree.Node) -> list[str]:
        """Returns a theorem or a remark: a section with its own id."""
        head = node.nodes[0].nodes[0]
        name = self._take(head, head.attributes.get('name', ''))
        return [
            _el('section',
                '\n' + '\n'.join(self.blocks(node.children)) + '\n',
                class_='statement',
                id=name)
        ]

    def _proof(self, node: webtext_tree.Node) -> list[str]:
        return [
            _el('div',
                '\n' + '\n'.join(self.blocks(node.children)) + '\n',
                class_='proof')
        ]

    def _numbered(self, node: webtext_tree.Node) -> str:
        """Returns an equation that tex4ht set in a table, with its number in
        the second cell."""
        cells = [inside for inside in node.walk() if inside.tag == 'td']
        formulas = [
            inside for inside in cells[0].walk() if inside.tag == 'math'
        ]
        if len(formulas) != 1 or len(cells) > 2:
            raise webtext_tree.TidyError('an equation that is not one formula')
        number = ' '.join(cells[1].text().split()) if len(cells) == 2 else ''
        return self._equation(formulas[0], number, node)

    def _equation(self, formula: webtext_tree.Node, number: str,
                  around: webtext_tree.Node) -> str:
        written = self._formulas.formula(formula, True)
        number = number or ' '.join(self._formulas.tags)
        if number:
            name = self._take(around, f'equation-{_slug(number)}')
            written += _el('span', html.escape(number, False), class_='counter')
            return _el('div', written, class_='equation', id=name)
        # The lines of an alignment have numbers of their own.
        named = [
            self._names[inside.attributes['id']]
            for inside in around.walk()
            if inside.attributes.get('id') in self._names
        ]
        self._given.update(named)
        places = ''.join(_el('span', id=name) for name in named[1:])
        return _el('div',
                   places + written,
                   class_='equation',
                   id=named[0] if named else None)

    def _list(self, node: webtext_tree.Node) -> str:
        """Returns a list; one whose marks the author set keeps them."""
        items = []
        for child in node.nodes:
            if child.tag == 'dt':
                items.append(_el('dt', self._inline(child.children).strip()))
            elif child.tag in ('dd', 'li'):
                items.append(_el(child.tag, self._item(child)))
            else:
                raise webtext_tree.TidyError(f'{child.tag} in a list')
        return _el(node.tag, '\n' + '\n'.join(items) + '\n')

    def _item(self, node: webtext_tree.Node) -> str:
        """Returns what an item or a cell holds: its lines, then its blocks."""
        found: list[str] = []
        line: list[webtext_tree.Node | str] = []

        def end() -> None:
            content = self._inline(line).strip(_BLANK)
            line.clear()
            if content:
                found.append(_el('p', content))

        for child in node.children:
            if isinstance(child, str) or child.tag in ('span', 'a', 'br') or (
                    child.tag == 'math' and
                    child.attributes.get('display') != 'block'):
                line.append(child)
            else:
                end()
                found.extend(self._block(child))
        end()
        if len(found) == 1:
            return re.sub(r'^<p>(.*)</p>$', r'\1', found[0], flags=re.S)
        return '\n'.join(found)

    def _figure(self, node: webtext_tree.Node) -> str:
        """Returns a figure or a table with its caption. The numbers of the
        two count apart, and the caption says which it is."""
        caption = next(
            (inside for inside in node.walk() if inside.tag == 'figcaption'),
            None)
        if caption is None:
            raise webtext_tree.TidyError('a figure without a caption')
        said = next(part for part in caption.nodes if part.class_ == 'id')
        kind, number = said.text().replace(':', ' ').split()
        name = self._take(node, f'{kind.lower()}-{_slug(number)}')
        rest = next(part for part in caption.nodes if part.class_ == 'content')
        words = self._inline(rest.children).strip()
        parts = []
        for inside in node.walk():
            if inside.tag == 'img':
                if self._figures == len(self._sizes):
                    raise webtext_tree.TidyError('more figures than were drawn')
                width, height = self._sizes[self._figures]
                self._figures += 1
                parts.append(
                    _el('img',
                        src=f'figure-{self._figures}.svg',
                        alt=f'{kind} {number}',
                        width=str(width),
                        height=str(height)))
            elif inside.class_ == 'tabular' and inside.tag == 'div':
                parts.append(self._tabular(inside))
        if not parts:
            raise webtext_tree.TidyError(f'{kind} {number} shows nothing')
        label = _el('strong', f'{kind} {number}.')
        told = _el('figcaption', f'{label} {words}')
        parts = [told, *parts] if kind == 'Table' else [*parts, told]
        return _el('figure',
                   '\n' + '\n'.join(parts) + '\n',
                   class_=kind.lower(),
                   id=name)

    def _tabular(self, node: webtext_tree.Node) -> str:
        """Returns a table of the text."""
        table = next(inside for inside in node.nodes if inside.tag == 'table')
        rows: list[tuple[list[str], list[str]]] = []
        rule = False
        for row in table.nodes:
            if row.tag == 'colgroup':
                continue
            if row.tag != 'tr':
                raise webtext_tree.TidyError(f'{row.tag} in a table')
            cells = [cell for cell in row.nodes if cell.tag == 'td']
            if row.class_ in ('hline', 'cline') or not any(
                    cell.text().strip() or cell.nodes for cell in cells):
                rule = rule or row.class_ == 'hline'
                continue
            written = []
            for cell in cells:
                said = cell.attributes.get('style', '')
                place = re.search(r'text-align:(left|center|right)', said)
                written.append(
                    _el('td',
                        self._item(cell),
                        class_=webtext_formulas.COLUMNS[place[1]]
                        if place else None))
            classes = set(self._ruled.get(row.attributes.get('id', ''), ()))
            rows.append(
                (sorted(classes | ({'above'} if rule else set())), written))
            rule = False
        if rule and rows:
            rows[-1][0].append('below')
        return _el('div',
                   _el(
                       'table', '\n' + '\n'.join(
                           _el('tr', ''.join(cells), class_=' '.join(classes))
                           for classes, cells in rows) + '\n'),
                   class_='scroll')

    def _reference(self, node: webtext_tree.Node) -> list[str]:
        mark = node.nodes[0]
        name = self._take(node, node.attributes.get('name', ''))
        node.children.remove(mark)
        label = _el('span', ''.join(mark.text().split()), class_='label')
        return [
            _el('p',
                f'{label} {self._inline(node.children).strip()}',
                class_='reference',
                id=name)
        ]

    def _footnotes(self, node: webtext_tree.Node) -> list[str]:
        """Returns the footnotes; that of the title has no mark, since the
        page shows the title itself."""
        found = []
        for child in node.nodes:
            if child.tag == 'a':
                continue
            content = self._inline([
                inside for inside in child.children
                if isinstance(inside, str) or not any(
                    part.class_ == 'thank-mark' for part in inside.walk())
            ]).strip()
            if content:
                found.append(_el('p', content))
        return [
            _el('section', '\n' + '\n'.join(found) + '\n', class_='footnotes')
        ]


def tidy(
    page: str,
    aux: str,
    sizes: Sequence[tuple[int, int]] = (),
    styles: Iterable[str] = ()
) -> str:
    """Returns the web text of a paper (module docstring).

    Args:
        page: The HTML that tex4ht wrote.
        aux: The ``.aux`` file that TeX wrote with it.
        sizes: The width and the height of each figure in pixels, in order.
        styles: The lines of the style sheet that tex4ht wrote.

    Raises:
        webtext_tree.TidyError: If the HTML holds something that the text
            cannot.
    """
    body = webtext_tree.parse(page)
    text = _Text(labels(aux), sizes, rules(styles))
    text.prepare(body)
    found = []
    for node in body.nodes:
        if node.class_ == 'maketitle':
            continue
        if node.tag == 'section' and node.class_ == 'abstract':
            inside = [
                child for child in node.children
                if isinstance(child, str) or child.class_ != 'abstracttitle'
            ]
            found.append(
                _el('section',
                    '\n' + '\n'.join(text.blocks(inside)) + '\n',
                    class_='abstract',
                    id=webtext.ABSTRACT))
            continue
        found += text.blocks([node])
    return '\n'.join(found) + '\n'
