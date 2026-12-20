"""Tests for loopgt.pipelines.writeup_web: the web text of a paper.

``writeup_build_test`` builds one with the real tools.
"""

import os
import pathlib
import tempfile
import unittest

from loopgt.pipelines import tex_run
from loopgt.pipelines import writeup_build
from loopgt.pipelines import writeup_web
from loopgt.records import webtext
from loopgt.records import writeup_frame
from loopgt.records import writeups

_PICTURE = '\\begin{tikzpicture}\\draw (0,0)--(1,1);\\end{tikzpicture}'
_SVG = ('<svg xmlns="http://www.w3.org/2000/svg" width="30pt" height="60pt">'
        '{}</svg>')


def _dvi(*specials: str, font: str = 'cmr10') -> bytes:
    """A DVI file with a font and these instructions."""
    made = bytes([247, 2]) + bytes(12) + bytes([1]) + b'x'
    name = font.encode()
    made += bytes([243, 0]) + bytes(12) + bytes([0, len(name)]) + name
    for special in specials:
        made += bytes([239, len(special)]) + special.encode()
    return made + bytes([65, 132]) + bytes(8) + bytes([248])


class PreparedTest(unittest.TestCase):
    """The source as tex4ht gets it."""

    def test_the_files_of_the_writer_are_one(self):
        texts = {'body.tex': 'A \\input{more} C', 'more.tex': 'B'}
        self.assertEqual(writeup_web.flat(texts, 'body.tex'), 'A B C')
        with self.assertRaisesRegex(tex_run.BuildError, 'other.tex is not'):
            writeup_web.flat({'body.tex': '\\input{other}'}, 'body.tex')
        with self.assertRaisesRegex(tex_run.BuildError, 'too deep'):
            writeup_web.flat({'body.tex': '\\input{body}'}, 'body.tex')

    def test_a_picture_leaves_its_place(self):
        body, pictures = writeup_web.prepared(f'A {_PICTURE} B')
        self.assertEqual(body, r'A \HCode{<img />} B')
        self.assertEqual(pictures, [_PICTURE])

    def test_a_prime_goes_into_the_superscript(self):
        for given, found in (("x'^i", r'x^{\prime i}'),
                             ("x''^{ab}",
                              r'x^{\prime \prime {ab}}'), ("f'(x)", "f'(x)")):
            self.assertEqual(writeup_web.prepared(given)[0], found)


class DviTest(unittest.TestCase):
    """What a DVI file may ask of the programs that read it."""

    def test_marks_and_text(self):
        dvi = _dvi('t4ht=<p>', 't4ht@95@', 't4ht;8', 't4ht>main.css',
                   'color push gray 0')
        self.assertEqual(writeup_web.dvi_problems(dvi), [])
        self.assertIn('t4ht=<p>', list(writeup_web.instructions(dvi)))

    def test_a_file_or_a_command(self):
        for special in ('t4ht>secret.txt', 't4ht<../secret.txt',
                        't4ht*sh -c id', 't4ht.sh', 't4ht~', ' t4ht*sh',
                        't4ht!x', 't4ht'):
            with self.subTest(special=special):
                found = writeup_web.dvi_problems(_dvi(special))
                if special == 't4ht~':
                    self.assertEqual(found, [])
                else:
                    self.assertEqual(found, [special])
        self.assertEqual(writeup_web.dvi_problems(_dvi(font='../x|id')),
                         ['font ../x|id'])

    def test_a_file_that_is_none(self):
        for dvi in (b'', b'\xff', _dvi()[:-1]):
            with self.subTest(dvi=dvi):
                with self.assertRaisesRegex(tex_run.BuildError, 'the DVI file'):
                    list(writeup_web.instructions(dvi))


class SvgTest(unittest.TestCase):
    """What a picture may hold."""

    def test_shapes(self):
        svg = _SVG.format('<defs><clipPath id="a"><path d="M0 0"/></clipPath>'
                          '</defs><g clip-path="url(#a)"><use href="#a"/></g>')
        self.assertEqual(writeup_web.svg_problems(svg.encode()), [])
        self.assertEqual(writeup_web.svg_size(svg.encode()), (40, 80))

    def test_anything_else(self):
        for inside, said in (
            ('<script>x</script>', 'the element script'),
            ('<foreignObject/>', 'the element foreignObject'),
            ('<g onload="x()"/>', 'the attribute onload'),
            ('<use href="https://example.org/a"/>', 'the attribute href'),
            ('<path fill="url(https://example.org/a)"/>', 'fill="url('),
        ):
            with self.subTest(inside=inside):
                found = writeup_web.svg_problems(_SVG.format(inside).encode())
                self.assertEqual(len(found), 1, found)
                self.assertIn(said, found[0])
        with self.assertRaisesRegex(tex_run.BuildError, 'is no SVG'):
            writeup_web.svg_problems(b'<svg')


@unittest.skipIf(writeup_build.missing_tools(),
                 'TeX, tex4ht or the tools of Poppler are not installed')
class RealBuildTest(unittest.TestCase):
    """The web text with the machine's own TeX."""

    def build(self, body: str, printed=None) -> dict[str, bytes]:
        """Makes the web text of a paper with this body."""
        texts = {
            'macros.tex': '\\newcommand{\\N}{\\mathbb{N}}\n',
            'abstract.tex': 'We bound the ratio.\n',
            'body.tex': body
        }
        with tempfile.TemporaryDirectory() as top:
            latex = pathlib.Path(top)
            (latex /
             writeups.BIB_NAME).write_text('\n'.join(writeup_frame.PREPRINT) +
                                           '\n')
            return writeup_web.build(latex,
                                     'A bound',
                                     texts,
                                     printed or {},
                                     environ=os.environ)

    def test_a_text_with_a_figure_a_table_and_a_formula(self):
        files = self.build(
            '\\section{Introduction}\n'
            '\\begin{theorem}\\label{res:x}For $n\\in\\N$ it is '
            "$x'^i-1$.\\end{theorem}\n"
            '\\begin{equation}\\label{eq:y}a=b\\end{equation}\n'
            'See Theorem~\\ref{res:x} and \\eqref{eq:y}.\n'
            f'\\begin{{figure}}\\centering{_PICTURE}'
            '\\caption{A line.}\\end{figure}\n'
            '\\begin{table}\\caption{Cells.}\\begin{tabular}{lr}\\toprule\n'
            'a & 1\\\\\\midrule b & 2\\\\\\bottomrule\\end{tabular}'
            '\\end{table}\n', {
                'res:x': '1',
                'eq:y': '1'
            })
        self.assertEqual(sorted(files), ['figure-1.svg', 'paper.html'])
        text = files[webtext.TEXT_NAME].decode()
        self.assertEqual(webtext.problems(text, frozenset({'figure-1.svg'})),
                         [])
        for said in ('<a href="#theorem-1">1</a>', 'id="equation-1"',
                     '<figure class="figure" id="figure-1">',
                     '<figure class="table" id="table-1">',
                     '<tr class="above below">', 'ℕ'):
            self.assertIn(said, text)

    def test_another_number_than_in_the_pdf(self):
        with self.assertRaisesRegex(tex_run.BuildError,
                                    'res:x is 1 and in the PDF 2'):
            self.build('\\begin{theorem}\\label{res:x}A.\\end{theorem}\n',
                       {'res:x': '2'})

    def test_tex4ht_is_asked_for_no_file(self):
        for special in ('t4ht>stolen.txt', 't4ht*touch x'):
            with self.subTest(special=special):
                with self.assertRaisesRegex(tex_run.BuildError,
                                            'the DVI file holds instructions'):
                    self.build('A.\\special{' + special + '}\n')

    def test_html_of_the_writers_is_not_passed_on(self):
        for code in ('<script>alert(1)</script>', '<p onclick="x()">A</p>',
                     '<iframe src="https://example.org"></iframe>'):
            with self.subTest(code=code):
                try:
                    files = self.build('A.\\HCode{' + code + '}\n')
                except tex_run.BuildError:
                    continue
                text = files[webtext.TEXT_NAME].decode()
                self.assertEqual(webtext.problems(text), [])
                self.assertNotIn('onclick', text)


if __name__ == '__main__':
    unittest.main()
