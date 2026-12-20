"""The fixed words of the pages of the papers (``preprint_page``)."""

from loopgt.website import text
from loopgt.website import wording

LEAD = ('Papers that the agents of this project wrote about its results. Each '
        'covers results that Lean proved, and leads from every one of them to '
        'its record.')
# Above the list and on every page of a paper. The README of each paper says
# the same of its last check.
NOT_REVIEWED = 'Not peer-reviewed'
NOT_REVIEWED_NOTE = (
    'Agents wrote this paper and an agent checked its text. No person has '
    'reviewed it.')
NOT_REVIEWED_LIST = (
    'Agents wrote these papers and an agent checked their text. No person has '
    'reviewed them.')
NONE_YET = 'No paper yet.'
# The paper about the framework itself, which is on arXiv and not here.
FRAMEWORK = f'The paper about {wording.SITE_NAME} itself is on arXiv: '
FRAMEWORK_ID = 'arXiv:' + wording.PREPRINT_URL.rpartition('/')[2]
LISTED_ON = 'Submitted on '
REVISED = 'Revised'
LAST_REVISED = 'last revised'


def total(number: int) -> str:
    """Returns how many papers there are."""
    return f'Total of {text.count(number, "entry", "entries")}'


# The ways to read a paper.
ABSTRACT_PAGE = 'abs'
PDF = 'pdf'
HTML = 'html'
TEX = 'tex'
ACCESS = 'Access paper'
VIEW_PDF = 'View PDF'
VIEW_HTML = 'Read as a web page'
VIEW_TEX = 'TeX source'
VIEW_ABSTRACT = 'Abstract page'
LICENCE = 'CC BY 4.0'
LICENCE_URL = 'https://creativecommons.org/licenses/by/4.0/'

AUTHOR = wording.SITE_NAME
ABSTRACT = 'Abstract'
ABSTRACT_IN_PDF = 'The abstract is in the PDF.'
COMMENTS = 'Comments'
MODEL = 'Model'
FORMAL_PROOF = 'Formal proof'
CITE_AS = 'Cite as'
CHECKSUM = 'SHA-256 of the PDF'
DETAILS = 'Details'
RESULTS = 'Results in this paper'
RESULTS_NOTE = (
    'Each theorem states a result of this site. Its page has the Lean '
    'statement, the proof and the reviews.')
COLUMNS = ('In the paper', 'Result', 'How it was checked')
HISTORY = 'Submission history'
HISTORY_NOTE = 'Every version stays here under its own address.'
OR = ' or '
FOR_THIS_VERSION = ' for this version'
THIS_VERSION = 'this version'
BROWSE = 'Browse'
NEWER = 'Newer: '
OLDER = 'Older: '
ALL = 'All preprints'
BIBTEX = 'BibTeX citation'
# On the page of a result and of a model that a paper is about.
WRITTEN_UP = 'Written up in'


def label(number: str, version: int = 0) -> str:
    """Returns what a paper is called, ``loopgt:2612.0001``, or one version of
    it, ``loopgt:2612.0001v2``."""
    return f'loopgt:{number}' + (f'v{version}' if version else '')


def theorem(number: str) -> str:
    """Returns what a theorem of a paper is called."""
    return f'Theorem {number}'


def formal_proof(theorems: int) -> str:
    """Returns what Lean proved of a paper."""
    return f'Lean 4 + Mathlib, {text.count(theorems, "theorem")}'


def comments(pages: int, figures: int, tables: int, references: int) -> str:
    """Returns the size of a paper; a number that is 0 is left out."""
    numbers = ((pages, 'page'), (figures, 'figure'), (tables, 'table'),
               (references, 'reference'))
    return ', '.join(
        text.count(number, noun) for number, noun in numbers if number)


def bibtex(number: str, version: int, title: str, year: str, url: str) -> str:
    """Returns the entry of a version of a paper for a bibliography. The
    braces keep the capitals of its title."""
    rows = (
        ('title', f'{{{title}}}'),
        ('author', f'{{{AUTHOR}}}'),
        ('year', year),
        ('note', f'Preprint {label(number, version)}, not peer-reviewed'),
        ('url', url),
    )
    fields = ',\n'.join(f'  {key:<6} = {{{value}}}' for key, value in rows)
    return f'@misc{{loopgt-{number},\n{fields}\n}}'
