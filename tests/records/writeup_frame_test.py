"""Tests for loopgt.records.writeup_frame: the TeX around a paper's text.

``writeups_test`` has those of the frame itself.
"""

import unittest

from loopgt.records import writeup_frame
from loopgt.website import wording
from loopgt.website import wordmark

TITLE = 'A better bound for the toy model'


class FrameTest(unittest.TestCase):
    """What the frames of a paper share with the site and with the style."""

    def test_the_name_and_the_address_are_those_of_the_site(self):
        self.assertEqual(writeup_frame.WORDMARK, tuple(wordmark.letters()))
        self.assertEqual(writeup_frame.SITE_URL + '/', wording.pages_url())

    def test_the_web_text_has_the_frame_without_the_look(self):
        plain = writeup_frame.plain_tex(TITLE).splitlines()
        frame = writeup_frame.frame_tex(TITLE).splitlines()
        self.assertNotIn(r'\usepackage{loopgt}', plain)
        self.assertIn(r'\usepackage{loopgt}', frame)
        for start in (r'\newtheorem', r'\input', r'\title', r'\begin',
                      r'\bibliography'):
            with self.subTest(start=start):
                self.assertEqual(
                    [line for line in plain if line.startswith(start)],
                    [line for line in frame if line.startswith(start)])

    def test_the_figures_have_the_fonts_of_the_style(self):
        text = writeup_frame.figures_tex(
            ['\\begin{tikzpicture}\\end{tikzpicture}'], '\\newcommand{\\N}{N}')
        for package in ('fontenc', 'XCharter', 'newtxmath', 'zlmtt',
                        'sourcesanspro'):
            self.assertRegex(
                text,
                r'(?m)^\\RequirePackage(\[[^\]]*\])?\{' + package + r'\}$')
        for size in ('scriptsize', 'tiny'):
            self.assertIn(r'\renewcommand{' + '\\' + size + '}', text)
        # Nothing else of the style: a picture has no header.
        self.assertNotIn('fancyhdr', text)
        self.assertLess(text.index(r'\newcommand{\N}{N}'),
                        text.index(r'\begin{document}'))


if __name__ == '__main__':
    unittest.main()
