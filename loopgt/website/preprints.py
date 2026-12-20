"""The papers that the project wrote about its results, as the site shows them.

Each is a folder of ``loopgt_research_papers/`` (``loopgt.records.writeups``):
the PDF, its source and, where the build made one, the text for a web page
(``loopgt.records.webtext``).

A paper has a number, as on arXiv: the month in which it came to ``main`` and
its place in that month, ``2612.0001``. Both are read from the history of its
PDF along the first parents, where a pull request stands as one commit, and
that history only grows. So the number of a paper never changes, and no file
has to hold it.

The versions of a paper are those that its README lists
(``loopgt.records.writeups``, "The versions"). The site serves the PDF of each
at an address of its own, ``pdf/2612.0001v1.pdf``, and takes it from the commit
that brought it, which its sha256 finds.
"""

from collections.abc import Iterable, Mapping
import dataclasses
import hashlib
import pathlib
import re
import zlib

from loopgt.records import webtext
from loopgt.records import writeups
from loopgt.website import gitlog

# The PDF of every paper, now or before, as git finds them.
_PDFS = f':(glob){writeups.DIR}/*/{writeups.PDF_NAME}'


class PreprintError(ValueError):
    """A paper's folder cannot be shown."""


@dataclasses.dataclass(frozen=True)
class Version:
    """A version of a paper.

    Attributes:
        number: Its number, from 1.
        at: When it came to ``main``, or the day of its build if no commit
            holds it yet.
        commit: The commit that brought it, or '' if none did yet.
        changes: What is new in it.
        pdf: The PDF.
    """
    number: int
    at: str
    commit: str
    changes: str
    pdf: bytes


@dataclasses.dataclass(frozen=True)
class Preprint:
    """A paper.

    Attributes:
        number: Its number, ``2612.0001``.
        facts: What its README holds.
        versions: Its versions, the first one first.
        text: Its text for a web page, or '' without one.
        figures: The figures of that text, by their names.
    """
    number: str
    facts: writeups.Facts
    versions: tuple[Version, ...]
    text: str = ''
    figures: Mapping[str, bytes] = dataclasses.field(default_factory=dict)

    @property
    def title(self) -> str:
        """Its title."""
        return self.facts.title

    @property
    def submitted(self) -> str:
        """When its first version came to ``main``."""
        return self.versions[0].at

    @property
    def last(self) -> Version:
        """Its version now."""
        return self.versions[-1]

    @property
    def latex_path(self) -> str:
        """The path of its source in the repository."""
        return f'{writeups.folder(self.facts.name)}/{writeups.LATEX_DIR}'

    def count(self, class_: str) -> int:
        """Returns how many elements of a class its text has."""
        return len(re.findall(rf'<\w+ class="{class_}"', self.text))


_OBJECTS = re.compile(rb'/Type\s*/ObjStm\b.*?stream\r?\n', re.S)
_A_PAGE = re.compile(rb'/Type\s*/Page\b')


def pages(pdf: bytes) -> int:
    """Returns the number of pages of a PDF, or 0 if it does not show: each
    page is an object, and TeX packs the objects into streams."""
    found = len(_A_PAGE.findall(pdf))
    for start in _OBJECTS.finditer(pdf):
        try:
            found += len(
                _A_PAGE.findall(zlib.decompressobj().decompress(
                    pdf[start.end():])))
        except zlib.error:
            continue
    return found


def numbered(
    commits: Iterable[gitlog.Commit]
) -> dict[str, tuple[str, list[gitlog.Commit]]]:
    """Gives each paper its number.

    Args:
        commits: The commits along the first parents that change a PDF of a
            paper, the oldest first.

    Returns:
        The number of each paper and the commits that change its PDF, by the
        name of its folder, those of papers that are gone included: their
        numbers stay taken.
    """
    found: dict[str, tuple[str, list[gitlog.Commit]]] = {}
    in_month: dict[str, int] = {}
    for commit in commits:
        for path in sorted(commit.paths):
            name = path.split('/')[1]
            if name not in found:
                month = commit.when[2:4] + commit.when[5:7]
                in_month[month] = in_month.get(month, 0) + 1
                found[name] = (f'{month}.{in_month[month]:04d}', [])
            found[name][1].append(commit)
    return found


def _versions(root: pathlib.Path, repository: gitlog.Repository,
              facts: writeups.Facts,
              commits: Iterable[gitlog.Commit]) -> tuple[Version, ...]:
    """Finds the PDF of each version that a paper's README lists, in the
    history or, for one that no commit holds yet, in the work tree.

    Raises:
        PreprintError: If there is none.
    """
    path = f'{writeups.folder(facts.name)}/{writeups.PDF_NAME}'
    pdfs: dict[str, tuple[str, str, bytes]] = {}
    for commit in commits:
        pdf = repository.read(commit.hash, path)
        if pdf is not None:
            pdfs.setdefault(
                hashlib.sha256(pdf).hexdigest(),
                (commit.when, commit.hash, pdf))
    pdf = (root / path).read_bytes()
    here = hashlib.sha256(pdf).hexdigest()
    found = []
    for number, version in enumerate(facts.versions, 1):
        if version.sha256 not in pdfs and version.sha256 == here:
            pdfs[here] = (f'{version.date}T00:00:00Z', '', pdf)
        if version.sha256 not in pdfs:
            raise PreprintError(f'{path}: no commit of the history has the PDF '
                                f'of v{number}')
        at, commit, content = pdfs[version.sha256]
        found.append(Version(number, at, commit, version.changes, content))
    if not found:
        raise PreprintError(f'{path}: its README lists no version')
    return tuple(found)


def _read(root: pathlib.Path, repository: gitlog.Repository, name: str,
          number: str, commits: Iterable[gitlog.Commit]) -> Preprint:
    """Reads a paper's folder.

    Raises:
        PreprintError: If its README cannot be read, a version of it is
            nowhere, or its web text holds what it may not.
    """
    top = root / writeups.folder(name)
    try:
        facts = writeups.parse_readme(
            name, (top / writeups.README_NAME).read_text(encoding='utf-8'))
        figures = writeups.web_files(top)
        text = figures.pop(webtext.TEXT_NAME, b'').decode('utf-8')
    except (OSError, UnicodeDecodeError, writeups.WriteupError) as error:
        raise PreprintError(f'{writeups.folder(name)}: {error}') from error
    wrong = webtext.problems(text, frozenset(figures)) if text else []
    if wrong:
        raise PreprintError(f'{writeups.folder(name)}/{webtext.DIR}: ' +
                            '; '.join(wrong[:5]))
    return Preprint(number, facts, _versions(root, repository, facts, commits),
                    text, figures)


def load(root: pathlib.Path,
         repository: gitlog.Repository) -> tuple[Preprint, ...]:
    """Returns the papers, the newest first.

    A paper that no commit holds yet has no number and is left out.

    Raises:
        PreprintError: If a paper cannot be shown.
    """
    known = numbered(repository.commits([_PDFS], first_parent=True))
    found = [
        _read(root, repository, name, *known[name])
        for name in writeups.names(root)
        if name in known and (root / writeups.folder(name) /
                              writeups.PDF_NAME).is_file()
    ]
    return tuple(
        sorted(found, key=lambda preprint: preprint.number, reverse=True))
