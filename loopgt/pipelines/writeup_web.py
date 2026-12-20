"""Makes the web text of a paper (``loopgt.records.webtext``) from its source.

TeX itself reads the source, as for the PDF: no other program guesses what
its commands mean, and the numbers are those that TeX gives.

1.  ``latex`` typesets the source with the package ``tex4ht``, which marks
    in the DVI file what each part is.
2.  ``tex4ht`` writes the DVI file as HTML, with MathML for the formulas.
3.  ``webtext_tidy`` makes the text from that, out of the parts that it
    knows.

The pictures are TikZ, which tex4ht cannot draw. A document of their own
(``writeup_frame.figures_tex``) has each on a page as large as the picture, and
``pdftocairo`` writes the page as SVG.

The source was written by an agent
==================================

The build is the boundary, as for the PDF (``writeup_build``):

*   ``latex`` and ``pdflatex`` run as ``tex_run`` says: no shell, no file
    outside the directory of the build, an environment of its own.
*   An instruction in a DVI file can have ``tex4ht`` read a file, write one
    or run a command. ``dvi_problems`` reads the file before ``tex4ht`` does
    and knows a few kinds of instructions, which do none of that; any other
    ends the build. The program ``t4ht``, which runs what ``tex4ht`` noted
    for it, never runs.
*   What the HTML holds is not passed on but written anew
    (``webtext_tidy``), and checked (``webtext.problems``). So is a picture:
    it holds shapes and no script (``svg_problems``).

The check
=========

Every label of the source has the number in the web text that it has in the
PDF. A source that does not pass, or that has something ``webtext_tidy``
does not know, has no web text, and its PDF stands alone.
"""

from collections.abc import Iterator, Mapping
import pathlib
import re
import shutil
import tempfile
from xml.etree import ElementTree

from loopgt.pipelines import tex_run
from loopgt.pipelines import webtext_tidy
from loopgt.pipelines import webtext_tree
from loopgt.records import webtext
from loopgt.records import writeup_frame
from loopgt.records import writeups

LATEX = 'latex'
PDFLATEX = 'pdflatex'
BIBTEX = 'bibtex'
TEX4HT = 'tex4ht'
PDFTOCAIRO = 'pdftocairo'
# What the web text needs beside the tools of the PDF.
TOOLS = (LATEX, TEX4HT, PDFTOCAIRO)
_BIBTEX_ERROR = 2
# What TeX reads first: it puts tex4ht into the frame, whose options are in
# ``_OPTIONS``, and then reads the frame of the web text as it is.
_WRAPPER = r"""\makeatletter
\g@addto@macro\@documentclasshook{\RequirePackage[web,charset=utf-8,html]{tex4ht}}
\makeatother
\input{main.tex}
"""
_WRAPPER_NAME = 'web.tex'
_OPTIONS = r"""\Preamble{xhtml,html5,mathml,fn-in}
\begin{document}
\EndPreamble
"""
_OPTIONS_NAME = 'web.cfg'
_FIGURES_NAME = 'figures.tex'
_PICTURE = re.compile(r'\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}', re.S)
_INPUT = re.compile(r'\\input\s*\{([^}]*)\}')
# A superscript after a prime, x'^i: tex4ht closes the two in the wrong
# order, so the prime goes into the superscript, where TeX puts it too.
_PRIME = re.compile(r"('+)\^(\{(?:[^{}]|\{[^{}]*\})*\}|\\[A-Za-z]+|[^\s{}\\])")
# A cell that begins with a space, which tex4ht drops; it keeps a tie.
_TABULAR = re.compile(r'\\begin\{tabular\}.*?\\end\{tabular\}', re.S)
_INDENT = re.compile(r'(\\\\|&)(\s*)\\quad(?![A-Za-z])\s*')
# How deep the writer's files read each other.
_DEEPEST = 5


def flat(texts: Mapping[str, str], name: str, depth: int = 0) -> str:
    """Returns a file of the writer with the files that it reads in place.

    Raises:
        tex_run.BuildError: If they read each other in a circle.
    """
    if depth > _DEEPEST:
        raise tex_run.BuildError(f'{name} reads files too deep')

    def read(match: re.Match) -> str:
        inside = match[1].strip().removesuffix('.tex') + '.tex'
        if inside not in texts:
            raise tex_run.BuildError(f'{inside} is not there')
        return flat(texts, inside, depth + 1)

    return _INPUT.sub(read, texts[name])


def prepared(body: str) -> tuple[str, list[str]]:
    """Returns the body of a paper as tex4ht can set it, and its pictures:
    each leaves its place marked."""
    pictures = _PICTURE.findall(body)
    body = _PICTURE.sub(lambda _: r'\HCode{<img />}', body)
    body = _PRIME.sub(
        lambda found: '^{' + r'\prime ' * len(found[1]) + found[2] + '}', body)
    body = _TABULAR.sub(lambda found: _INDENT.sub(r'\1\2~~~~', found[0]), body)
    return body, pictures


# --- The DVI file ---------------------------------------------------------

# The length of what follows an operation of a DVI file, by its code
# (Knuth, "The DVI file format"), but of those with a length of their own.
_ALONE = (*range(0, 128), 138, *range(140, 143), 147, 152, 161, 166,
          *range(171, 235))
_BY_SIZE = (128, 133, 143, 148, 153, 157, 162, 167, 235)
_OPERANDS = {
    **dict.fromkeys(_ALONE, 0),
    **{start + size - 1: size for start in _BY_SIZE for size in range(1, 5)},
    132: 8,
    137: 8,
    139: 44,
    247: None,
}  # yapf: disable
_SPECIALS = range(239, 243)
_FONTS = range(243, 247)
_PREAMBLE = 247
_POSTAMBLE = 248
# What an instruction to tex4ht begins with.
_MARK = 't4ht'
# A line of its style sheet.
_STYLE = f'{_MARK}+@Css: '
# The instructions to tex4ht that write text and marks: HTML as it is, the
# classes of signs and fonts, groups, and lines of its style sheet.
_HARMLESS = frozenset('=~@^;+"')
# The files that tex4ht itself opens, closes and names its output by.
_OWN_FILES = frozenset(
    {'>main.css', '<main.css', '>main.tmp', '<main.tmp', '.html'})


def instructions(dvi: bytes) -> Iterator[str]:
    """Yields the instructions of a DVI file to the programs that read it,
    its specials, and each name of a font as ``font <name>``.

    Raises:
        tex_run.BuildError: If the file is not in its form.
    """
    at = 0
    while at < len(dvi):
        code = dvi[at]
        at += 1
        if code == _POSTAMBLE:
            return
        if code == _PREAMBLE:
            at += 14 + dvi[at + 13]
        elif code in _SPECIALS:
            size = code - _SPECIALS.start + 1
            length = int.from_bytes(dvi[at:at + size], 'big')
            at += size
            yield dvi[at:at + length].decode('latin-1')
            at += length
        elif code in _FONTS:
            at += code - _FONTS.start + 1 + 12
            length = dvi[at] + dvi[at + 1]
            at += 2
            yield 'font ' + dvi[at:at + length].decode('latin-1')
            at += length
        elif code in _OPERANDS:
            at += _OPERANDS[code]
        else:
            raise tex_run.BuildError(f'the DVI file has the operation {code}')
    raise tex_run.BuildError('the DVI file has no end')


def dvi_problems(dvi: bytes) -> list[str]:
    """Returns what in a DVI file could have ``tex4ht`` read or write a file
    or run a command (module docstring)."""
    wrong = []
    for said in instructions(dvi):
        if said.startswith('font '):
            fits = re.fullmatch(r'font [A-Za-z0-9-]+', said)
        elif said.startswith(_MARK):
            rest = said.removeprefix(_MARK)
            fits = rest[:1] in _HARMLESS or rest in _OWN_FILES
        else:
            # It is for another program, if it does not only look so.
            fits = not said.lstrip().startswith(_MARK)
        if not fits:
            wrong.append(said[:60])
    return list(dict.fromkeys(wrong))


# --- The pictures ---------------------------------------------------------

_SVG = '{http://www.w3.org/2000/svg}'
_LINK = '{http://www.w3.org/1999/xlink}href'
_SHAPES = frozenset({
    'svg', 'g', 'defs', 'symbol', 'use', 'path', 'rect', 'clipPath', 'line',
    'circle', 'ellipse', 'polygon', 'polyline', 'mask', 'linearGradient',
    'radialGradient', 'stop', 'pattern'
})
# A point of TeX's is 1/72 of an inch in a PDF, and a pixel 1/96.
_PIXELS = 96 / 72


def _root(svg: bytes) -> ElementTree.Element:
    try:
        return ElementTree.fromstring(svg)
    except ElementTree.ParseError as error:
        raise tex_run.BuildError(f'a picture is no SVG: {error}') from error


def svg_problems(svg: bytes) -> list[str]:
    """Returns what a picture holds beside shapes: a script, text of another
    page or an address outside it."""
    wrong = []
    for node in _root(svg).iter():
        name = str(node.tag).removeprefix(_SVG)
        if name not in _SHAPES:
            wrong.append(f'the element {name}')
        for key, value in node.attrib.items():
            if key.lower().startswith('on') or (
                    key.endswith('href') and
                    not (key in (_LINK, 'href') and value.startswith('#'))):
                wrong.append(f'the attribute {key}')
            elif 'url(' in value and not re.fullmatch(r'url\(#[\w-]+\)', value):
                wrong.append(f'{key}="{value[:40]}"')
    return list(dict.fromkeys(wrong))


def svg_size(svg: bytes) -> tuple[int, int]:
    """Returns the width and the height of a picture in pixels."""
    root = _root(svg)
    sizes = []
    for key in ('width', 'height'):
        found = re.fullmatch(r'([0-9.]+)(?:pt)?', root.get(key, ''))
        if not found:
            raise tex_run.BuildError(f'a picture without a {key}')
        sizes.append(round(float(found[1]) * _PIXELS))
    return sizes[0], sizes[1]


def _draw(pictures: list[str], macros: str, runner: tex_run.Runner,
          environ: Mapping[str, str] | None) -> list[bytes]:
    """Returns the pictures of a paper as SVG (module docstring)."""
    if not pictures:
        return []
    drawn = []
    with tempfile.TemporaryDirectory(prefix='loopgt-writeup-') as top:
        scratch = tex_run.Scratch.make(top, runner, environ)
        (scratch.work / _FIGURES_NAME).write_text(writeup_frame.figures_tex(
            pictures, macros),
                                                  encoding='utf-8')
        scratch.run(PDFLATEX, *tex_run.TEX, _FIGURES_NAME)
        for number in range(1, len(pictures) + 1):
            name = f'figure-{number}.svg'
            scratch.run(PDFTOCAIRO, '-svg', '-f', str(number), '-l',
                        str(number), 'figures.pdf', name)
            path = scratch.work / name
            if not path.is_file():
                raise tex_run.BuildError(f'{PDFTOCAIRO} wrote no {name}')
            drawn.append(path.read_bytes())
            wrong = svg_problems(drawn[-1])
            if wrong:
                raise tex_run.BuildError(f'{name} holds {"; ".join(wrong[:5])}')
    return drawn


# --- The build ------------------------------------------------------------


def _marked(scratch: tex_run.Scratch, stem: str) -> tuple[str, str, list[str]]:
    """Has tex4ht write the DVI file of a build as HTML, once the file is
    known to ask it for nothing else. Returns what ``_typeset`` does."""
    path = scratch.work / f'{stem}.dvi'
    if not path.is_file():
        raise tex_run.BuildError(f'{LATEX} wrote no DVI file')
    dvi = path.read_bytes()
    wrong = dvi_problems(dvi)
    if wrong:
        raise tex_run.BuildError('the DVI file holds instructions that a '
                                 f'paper has no use for: {wrong[:5]}')
    scratch.run(TEX4HT, '-cmozhtf', '-utf8', stem)
    page = scratch.work / f'{stem}.html'
    if not page.is_file():
        raise tex_run.BuildError(f'{TEX4HT} wrote no HTML')
    styles = [
        said.removeprefix(_STYLE)
        for said in instructions(dvi)
        if said.startswith(_STYLE)
    ]
    aux = scratch.work / f'{stem}.aux'
    return (page.read_text(encoding='utf-8', errors='replace'),
            aux.read_text(encoding='utf-8', errors='replace'), styles)


def _typeset(latex: pathlib.Path, title: str, texts: Mapping[str, str],
             body: str, runner: tex_run.Runner,
             environ: Mapping[str, str] | None) -> tuple[str, str, list[str]]:
    """Typesets a paper for the web.

    Returns:
        The HTML that tex4ht wrote, the ``.aux`` file of TeX, and the lines
        of the style sheet that stand in the DVI file.
    """
    stem = pathlib.Path(writeups.MAIN_NAME).stem
    with tempfile.TemporaryDirectory(prefix='loopgt-writeup-') as top:
        scratch = tex_run.Scratch.make(top, runner, environ)
        shutil.copyfile(latex / writeups.BIB_NAME,
                        scratch.work / writeups.BIB_NAME)
        for name, text in ((writeups.MAIN_NAME, writeup_frame.plain_tex(title)),
                           ('macros.tex', flat(texts, 'macros.tex')),
                           ('abstract.tex', flat(texts, 'abstract.tex')),
                           ('body.tex', body), (_WRAPPER_NAME, _WRAPPER),
                           (_OPTIONS_NAME, _OPTIONS)):
            (scratch.work / name).write_text(text, encoding='utf-8')
        typeset = (LATEX, *tex_run.TEX, f'-jobname={stem}', _WRAPPER_NAME)
        scratch.run(*typeset)
        scratch.run(BIBTEX, stem, fails_from=_BIBTEX_ERROR)
        scratch.run(*typeset)
        scratch.run(*typeset)
        return _marked(scratch, stem)


def _number_problems(aux: str, printed: Mapping[str, str]) -> list[str]:
    """Compares the numbers of the web text with those of the PDF."""
    found = {
        name: label.number for name, label in webtext_tidy.labels(aux).items()
    }
    return [
        f'{name} is {found.get(name)} and in the PDF {number}'
        for name, number in printed.items()
        if found.get(name) != number
    ]


def build(latex: pathlib.Path,
          title: str,
          texts: Mapping[str, str],
          printed: Mapping[str, str],
          runner: tex_run.Runner = tex_run.run_subprocess,
          environ: Mapping[str, str] | None = None) -> dict[str, bytes]:
    """Makes the web text of a paper (module docstring).

    Args:
        latex: The paper's ``latex/``, with its bibliography.
        title: The paper's title.
        texts: The writer's files, by name (``writeups.writer_files``).
        printed: The number of each label in the PDF, by label.
        runner: Runs the tools; tests replace it.
        environ: The launcher's environment. Defaults to ``os.environ``.

    Returns:
        The files of ``html/``, by name.

    Raises:
        tex_run.BuildError: If the paper has no web text, with the reason.
    """
    body, pictures = prepared(flat(texts, 'body.tex'))
    page, aux, styles = _typeset(latex, title, texts, body, runner, environ)
    wrong = _number_problems(aux, printed)
    if wrong:
        raise tex_run.BuildError('other numbers than in the PDF: ' +
                                 '; '.join(wrong[:5]))
    files = {
        f'figure-{number}.svg': svg for number, svg in enumerate(
            _draw(pictures, flat(texts, 'macros.tex'), runner, environ), 1)
    }
    try:
        text = webtext_tidy.tidy(page, aux,
                                 [svg_size(svg) for svg in files.values()],
                                 styles)
    except webtext_tree.TidyError as error:
        raise tex_run.BuildError(f'the text holds {error}') from error
    wrong = webtext.problems(text, frozenset(files))
    if wrong:
        raise tex_run.BuildError('the text holds ' + '; '.join(wrong[:5]))
    return {webtext.TEXT_NAME: text.encode('utf-8'), **files}
