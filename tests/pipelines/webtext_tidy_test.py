"""Tests for loopgt.pipelines.webtext_tidy and webtext_formulas: the web text
of a paper from pieces of what tex4ht writes."""

import re
import unittest

from loopgt.pipelines import webtext_formulas
from loopgt.pipelines import webtext_tidy
from loopgt.pipelines import webtext_tree
from loopgt.records import webtext

_ABSTRACT = ('<section class="abstract"><h3 class="abstracttitle">Abstract</h3>'
             '<p>We bound it.</p></section>')
_AUX = (r'\newlabel{res:x}{{\rEfLiNK{x1-2}{\csname :autoref\endcsname'
        r'{theorem}1}}{1}}')


def _tidy(body: str, aux: str = '', **given) -> str:
    """The web text of a page with this body after its abstract."""
    text = webtext_tidy.tidy(f'<html><body>{_ABSTRACT}{body}</body></html>',
                             aux, **given)
    return webtext.body(text).strip()


def _formula(inside: str) -> str:
    """A formula, without the marks of its signs."""
    node = webtext_tree.parse(f'<body><math>{inside}</math></body>').nodes[0]
    written = webtext_formulas.Formula().formula(node, False)
    return written.replace(' lspace="0" rspace="0"', '')


def _sign(sign: str, kind: str) -> str:
    return f'<mo class="MathClass-{kind}">{sign}</mo>'


class FormulaTest(unittest.TestCase):
    """A formula of the web text."""

    def test_the_space_beside_a_sign_is_tex_s(self):
        minus = _sign('-', 'bin')
        self.assertEqual(
            _formula(f'<mi>a</mi>{minus}<mi>b</mi>'),
            '<math><mi>a</mi><mspace width="0.222em"/><mo>-</mo>'
            '<mspace width="0.222em"/><mi>b</mi></math>')
        # A minus that begins a formula has one side only.
        self.assertEqual(_formula(f'{minus}<mi>b</mi>'),
                         '<math><mo>-</mo><mi>b</mi></math>')
        # And an index has no space beside it.
        self.assertNotIn(
            'mspace',
            _formula(f'<msub><mi>x</mi><mrow><mi>a</mi>{minus}<mn>1</mn>'
                     '</mrow></msub>'))
        self.assertIn('0.278em',
                      _formula(f'<mi>a</mi>{_sign("=", "rel")}<mi>b</mi>'))

    def test_a_number_is_one_part(self):
        self.assertEqual(
            _formula('<mn>1</mn><mo class="MathClass-punc">.</mo><mn>4</mn>'
                     '<mn>2</mn>'), '<math><mn>1.42</mn></math>')
        self.assertIn('<mn>1</mn>', _formula('<mn>1</mn>' + _sign(',', 'punc')))

    def test_letters_of_a_font_are_characters(self):
        for font, letter, found in (('script', 'A', '𝒜'), ('script', 'L', 'ℒ'),
                                    ('double-struck', 'N', 'ℕ'), ('bold', 'x',
                                                                  '𝐱')):
            with self.subTest(font=font):
                self.assertEqual(
                    _formula(f'<mi mathvariant="{font}">{letter}</mi>'),
                    f'<math><mi>{found}</mi></math>')
        with self.assertRaisesRegex(webtext_tree.TidyError, 'the font wavy'):
            _formula('<mi mathvariant="wavy">A</mi>')

    def test_a_part_that_it_does_not_know(self):
        with self.assertRaisesRegex(webtext_tree.TidyError,
                                    'maction in a formula'):
            _formula('<maction><mi>a</mi></maction>')

    def test_what_it_writes_passes_the_check(self):
        written = _formula(
            f'<mfrac><mi>a</mi><mn>2</mn></mfrac>{_sign("&lt;", "rel")}'
            f'<msqrt><mi>b</mi></msqrt>')
        self.assertIn('<mo>&lt;</mo>', written)
        text = (f'<section class="abstract" id="abstract">\n<p>{written}</p>\n'
                '</section>\n')
        self.assertEqual(webtext.problems(text), [])


class TextTest(unittest.TestCase):
    """The text."""

    def test_a_paragraph_with_its_fonts(self):
        self.assertEqual(
            _tidy('<p class="noindent">A <span class="ec-lmri-10">b</span> '
                  '<span class="ec-lmri-10">c</span> &lt; d.</p>'),
            '<p>A <em>b c</em> &lt; d.</p>')

    def test_a_statement_has_the_id_of_its_number(self):
        text = _tidy(
            '<div class="newtheorem"><p><span class="head"><a id="x1-2"></a>'
            '<span class="ec-lmbx-10">Theorem 1</span></span> It holds.</p>'
            '</div><p>By Theorem <a href="#x1-2">1</a>.</p>', _AUX)
        self.assertIn('<section class="statement" id="theorem-1">', text)
        self.assertIn('By Theorem <a href="#theorem-1">1</a>.', text)

    def test_what_it_does_not_know_ends_it(self):
        for body, said in (
            ('<p><script>x</script></p>', 'script of class ""'),
            ('<p><span class="colored">x</span></p>', 'a span of class'),
            ('<object></object>', 'object of class ""'),
            ('A line.', None),
            ('<p>A</p></div>', 'div ends inside'),
            ('<p><a href="#nowhere">1</a></p>', 'a link to #nowhere'),
            ('<figure><img src="x"></figure>', 'a figure without a caption'),
        ):
            with self.subTest(body=body):
                if said is None:
                    self.assertNotIn('A line', _tidy(body))
                    continue
                with self.assertRaisesRegex(webtext_tree.TidyError,
                                            re.escape(said)):
                    _tidy(body)

    def test_the_rules_of_a_table(self):
        self.assertEqual(
            webtext_tidy.rules([
                '.cmr-7{font-size:70%;}',
                'tr#TBL-1-1-{border-top:0.08em solid #000;}',
                'tr#TBL-1-3-{border-bottom:0.08em solid #000;}'
            ]), {
                'TBL-1-1-': {'above'},
                'TBL-1-3-': {'below'}
            })
        with self.assertRaisesRegex(webtext_tree.TidyError,
                                    'a style of a table'):
            webtext_tidy.rules(['tr#TBL-1-1-{background:url(x)}'])

    def test_the_numbers_of_the_labels(self):
        self.assertEqual(webtext_tidy.labels(_AUX)['res:x'].number, '1')
        self.assertEqual(
            webtext_tidy.printed(
                '\\newlabel{res:x}{{1}{3}{A}{theorem.1}{}}\n'
                '\\newlabel{eq:y}{{(\\text  {SBRD})}{3}{A}{equation.1}{}}\n')
            ['res:x'], '1')


if __name__ == '__main__':
    unittest.main()
