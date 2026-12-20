"""Tests for loopgt.records.webtext: what the web text of a paper may hold."""

import unittest

from loopgt.records import webtext

ABSTRACT = '''\
<section class="abstract" id="abstract">
<p>We bound the <em>ratio</em>.</p>
</section>
'''
BODY = '''\
<h2 id="section-1"><span class="counter">1</span> Introduction</h2>
<section class="statement" id="theorem-1">
<p><strong>Theorem 1.</strong> It is at most <math><mn>2</mn></math>, by \
<a href="https://example.org/a">this</a> and <a href="#section-1">1</a>.</p>
</section>
'''
FIGURE = '<figure><img src="figure-1.svg" alt="Figure 1"></figure>\n'


class ProblemsTest(unittest.TestCase):
    """The check of a text."""

    def test_a_text_in_its_form(self):
        self.assertEqual(webtext.problems(ABSTRACT + BODY), [])
        self.assertEqual(
            webtext.problems(ABSTRACT + BODY + FIGURE,
                             frozenset({'figure-1.svg'})), [])

    def test_what_a_text_may_not_hold(self):
        for added, said in (
            ('<script>alert(1)</script>', 'the element script'),
            ('<style>p{}</style>', 'the element style'),
            ('<iframe></iframe>', 'the element iframe'),
            ('<p onclick="x()">A</p>', 'the attribute onclick of p'),
            ('<p style="color:red">A</p>', 'the attribute style of p'),
            ('<a href="javascript:x()">A</a>', 'href="javascript:x()" of a'),
            ('<a href="//example.org">A</a>', 'href="//example.org" of a'),
            ('<a href="data:text/html,A">A</a>', 'href="data:'),
            ('<p class="warning">A</p>', 'class="warning" of p'),
            ('<p id="A b">A</p>', 'id="A b" of p'),
            ('<math><mo lspace="x y">+</mo></math>', 'lspace="x y" of mo'),
            ('<math><maction>A</maction></math>', 'the element maction'),
            ('<!-- A -->', 'a comment'),
            ('<!DOCTYPE html>', 'a declaration'),
            ('<?php A ?>', 'an instruction'),
            ('<p>A', 'p has no end'),
            ('<p>A</div>', 'an end of div without its start'),
            ('<p id="section-1">A</p>', 'an id stands twice'),
            ('<a href="#theorem-9">9</a>',
             'a link to #theorem-9, which is not there'),
            (FIGURE, 'its figures are not those beside it'),
            ('<img src="https://example.org/a.svg">',
             'src="https://example.org/a.svg" of img'),
        ):
            with self.subTest(added=added):
                found = webtext.problems(ABSTRACT + BODY + added)
                self.assertTrue(any(said in message for message in found),
                                found)

    def test_a_figure_that_the_text_does_not_show(self):
        self.assertEqual(
            webtext.problems(ABSTRACT + BODY, frozenset({'figure-1.svg'})),
            ['its figures are not those beside it'])

    def test_the_abstract(self):
        self.assertEqual(webtext.abstract(ABSTRACT + BODY),
                         '<p>We bound the <em>ratio</em>.</p>')
        self.assertEqual(webtext.body(ABSTRACT + BODY), BODY)
        self.assertIsNone(webtext.abstract(BODY))
        self.assertEqual(webtext.problems(BODY), ['it has no abstract'])


if __name__ == '__main__':
    unittest.main()
