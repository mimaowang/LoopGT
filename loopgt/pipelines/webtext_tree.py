"""The HTML that tex4ht wrote, as a tree, and the HTML of a web text.

``webtext_tidy`` and ``webtext_formulas`` read the one and write the other.
"""

from collections.abc import Iterator
import dataclasses
import html
import html.parser

from loopgt.records import webtext


class TidyError(ValueError):
    """The HTML holds something that the web text of a paper cannot."""


@dataclasses.dataclass
class Node:
    """An element of what tex4ht wrote.

    Attributes:
        tag: Its name.
        attributes: What it says of itself.
        children: Its elements and its text, in order.
    """
    tag: str
    attributes: dict[str, str] = dataclasses.field(default_factory=dict)
    children: list['Node | str'] = dataclasses.field(default_factory=list)

    @property
    def class_(self) -> str:
        """Its class, or ''."""
        return self.attributes.get('class', '')

    @property
    def nodes(self) -> list['Node']:
        """Its elements, without its text."""
        return [child for child in self.children if isinstance(child, Node)]

    def walk(self) -> Iterator['Node']:
        """Yields the element, then all that it holds, in order."""
        yield self
        for child in self.nodes:
            yield from child.walk()

    def text(self) -> str:
        """Returns its text alone."""
        return ''.join(child if isinstance(child, str) else child.text()
                       for child in self.children)


class _Tree(html.parser.HTMLParser):
    """Reads HTML as a tree."""

    _EMPTY = frozenset({'br', 'img', 'meta', 'link', 'col', 'hr'})

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.top = Node('top')
        self._open = [self.top]

    def handle_starttag(self, tag: str, attrs: list) -> None:
        node = Node(tag, {key: value or '' for key, value in attrs})
        self._open[-1].children.append(node)
        if tag not in self._EMPTY:
            self._open.append(node)

    def handle_startendtag(self, tag: str, attrs: list) -> None:
        self.handle_starttag(tag, attrs)
        if tag not in self._EMPTY:
            self._open.pop()

    def handle_endtag(self, tag: str) -> None:
        if tag in self._EMPTY:
            return
        if self._open[-1].tag != tag:
            raise TidyError(f'line {self.getpos()[0]}: {tag} ends inside '
                            f'{self._open[-1].tag}')
        self._open.pop()

    def handle_data(self, data: str) -> None:
        self._open[-1].children.append(data)


def parse(text: str) -> Node:
    """Returns what the body of a page holds.

    Raises:
        TidyError: If an element ends where another one is open, or there is
            no body.
    """
    reader = _Tree()
    reader.feed(text)
    reader.close()
    for node in reader.top.walk():
        if node.tag == 'body':
            return node
    raise TidyError('there is no body')


def el(tag: str, content: str = '', **attributes: str | None) -> str:
    """Returns an element with content that is HTML already."""
    said = ''.join(f' {key.rstrip("_")}="{html.escape(value, quote=True)}"'
                   for key, value in attributes.items()
                   if value)
    if tag in webtext.VOID:
        return f'<{tag}{said}>' if tag != 'mspace' else f'<{tag}{said}/>'
    return f'<{tag}{said}>{content}</{tag}>'
