"""Tests for loopgt.website.notation: formulas of plain text."""

import unittest

from loopgt.website import notation


class SettingTest(unittest.TestCase):
    """Formulas are set, and words stay words."""

    def test_formulas(self):
        for text, expected in (
            ('for n <= 4', 'for <i>n</i>\xa0≤ 4'),
            ('tau_i = 0', '<i>τ</i><sub><i>i</i></sub>\xa0= 0'),
            ('ebar_i >= a', '<i>e\u0304</i><sub><i>i</i></sub>\xa0≥ <i>a</i>'),
            ('n^2/(2n-1)', '<i>n</i><sup>2</sup>/(2<i>n</i>−1)'),
            ('the l_p norm', 'the ℓ<sub><i>p</i></sub> norm'),
            ('l_2 or l_infinity', 'ℓ<sub>2</sub> or ℓ<sub>∞</sub>'),
                # A sum stays on its line.
            ('2 - 2/n + 1/n^2',
             '2\xa0−\xa02/<i>n</i>\xa0+\xa01/<i>n</i><sup>2</sup>'),
        ):
            with self.subTest(text=text):
                self.assertEqual(str(notation.setting(text)), expected)

    def test_words_stay(self):
        for text in ('In every valid game of the model', 'a lower bound',
                     'Theorem 1.1', 'the interior case with three players',
                     'Appendix A, B.1 (Lemma 6)', 'Proposition 3.2 (C1, C2)',
                     'Appendix B.2 and Appendix B', 'Proposition 2.2, p. 9',
                     'the sum of the costs'):
            with self.subTest(text=text):
                self.assertEqual(str(notation.setting(text)), text)

    def test_markup_is_escaped(self):
        self.assertNotIn('<script', str(notation.setting('<script>x</script>')))


if __name__ == '__main__':
    unittest.main()
