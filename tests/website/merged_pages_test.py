"""Tests for the page of a model and the pages of the papers that it is from:
the first has what came of them, the others lead there, and old links still lead
to what they led to."""

import dataclasses
import json
import posixpath
import re
import unittest

from loopgt.website import build
from loopgt.website import layout
from loopgt.website import wording
from tests import website_fixture as fixture

_MODEL = 'models/toy.html'
_PAPER = 'papers/alpha-beta-the-toy-game.html'
_TREES = 'papers/gamma-the-ratio-of-trees.html'


def _text(page: str) -> str:
    """Returns the text of a page, without its markup."""
    page = page.replace('<wbr>', '')
    return ' '.join(re.sub(r'<[^>]*>', ' ', page).split())


class MergedPagesTest(fixture.SiteTestCase):
    """One entry for a model and its papers."""

    def test_model(self):
        page = build.files(self.corpus())[_MODEL]
        shown = _text(page)
        for words in ('Models / toy Alpha-Beta (2005): a toy game From The toy '
                      'game Ada Alpha, B. Beta',
                      'Model review: Agent Reproduced in Lean: 1 of 2',
                      f'{wording.COMPARED_BY}Agent',
                      'Statement Lean theorem Proof', 'Other targets 1',
                      'A game exists. familyNonempty Lean', 'The sign of a'):
            self.assertIn(words, shown)
        # A finding is folded, at an id of its own.
        self.assertIn('<details id="finding-the-sign-of-a">', page)

    def test_the_title_of_a_model_leaves_out_its_source(self):
        model = self.corpus().models[0]
        for title, short in (('A toy game (Alpha and Beta, JB 2005)',
                              'A toy game'), ('Alpha-Beta (2005): a toy game',
                                              'Alpha-Beta (2005): a toy game'),
                             ('A game (with three players)',
                              'A game (with three players)')):
            with self.subTest(title=title):
                self.assertEqual(
                    dataclasses.replace(model, title=title).short_title, short)

    def test_the_page_of_a_paper_leads_to_its_model(self):
        files = build.files(self.corpus())
        # What stood on the page of the paper is on the page of the model, and
        # its id leads there.
        for anchor, words in (('questions', 'Questions and results'),
                              ('reproduced', 'Reproduced in Lean: 1 of 2'),
                              ('around', 'Papers cited around it')):
            with self.subTest(anchor=anchor):
                self.assertIn(
                    f'<li id="{anchor}"><a href="../{_MODEL}#{anchor}">'
                    f'{words}</a>', files[_PAPER])
                self.assertIn(f'<section id="{anchor}"', files[_MODEL])
        self.assertNotIn('class="qlist"', files[_PAPER])
        # An old link to its new results leads to what has them now.
        self.assertIn(f'<p id="new">{wording.FIRST_SOURCE}<a', files[_PAPER])

    def test_the_numbers_lead_to_what_they_count(self):
        files = build.files(self.corpus())
        # The same on the page of the paper and on the page of its model: what
        # the model has, and what our results do with the paper.
        for path in (_PAPER, _MODEL):
            page = files[path]
            row = page[page.index(f'<nav aria-label="{wording.COUNTS}"'):]
            row = row[:row.index('</nav>')]
            self.assertEqual(
                _text(row[row.index('>') + 1:]),
                '1 reproduced 3 claims 1 construction reused 1 bound cited 3 '
                'findings 2 open questions 3 papers cited around it')
            targets = re.findall(r'href="([^"#]*)#([^"]+)"', row)
            self.assertEqual(len(targets), 7)
            for target, anchor in targets:
                with self.subTest(path=path, anchor=anchor):
                    other = (posixpath.normpath(
                        posixpath.join(posixpath.dirname(path), target))
                             if target else path)
                    self.assertEqual(files[other].count(f' id="{anchor}"'), 1)

    def test_another_paper_has_its_numbers_and_what_is_linked(self):
        files = build.files(self.corpus())
        shown = _text(files[_TREES])
        self.assertIn('1 bound advanced 1 question answered in part', shown)
        # The papers that the results which cite this one reach.
        self.assertIn(
            f'{wording.LINKED_PAPERS} Delta (2010) Épsilon (2010) Abstract '
            'only was read', shown)
        self.assertIn('class="graph"', files[_TREES])

    def test_a_second_source_leads_to_the_model_too(self):
        records = json.loads(
            fixture.model_files()['domains/toy/sources.json'])['sources']
        second = fixture.better_bound_sources()[1]
        self.commit({
            'domains/toy/sources.json': fixture.sources_json(*records, second)
        })
        files = build.files(self.corpus())
        self.assertIn(f'{wording.SECOND_SOURCE}Alpha-Beta (2005): a toy game',
                      _text(files[_TREES]))
        self.assertIn(f'<li id="questions"><a href="../{_MODEL}#questions">',
                      files[_TREES])
        # The model has one card, which names both.
        cards = files['models.html'].split('<details id="papers"', 1)[0]
        self.assertEqual(cards.count('class="card"'), 1)
        self.assertIn(
            'The toy game Ada Alpha, B. Beta · Journal of Bounds 1, 1-10, 2005 '
            'Also from Gamma (2026) , The ratio of trees Alpha-Beta (2005): a '
            'toy game', _text(cards))

    def test_the_old_address_of_the_papers_leads_to_the_models(self):
        files = build.files(self.corpus())
        page = files['papers.html']
        self.assertIn(
            '<meta http-equiv="refresh" content="0; url=models.html">', page)
        self.assertIn('<link rel="canonical" href="models.html">', page)
        self.assertIn('<a href="models.html">', page)
        # No page names it in its navigation; the search is on the new one.
        self.assertNotIn('"papers.html"', files['index.html'])
        self.assertIn('action="models.html"', files['index.html'])

    def test_the_papers_on_record_are_folded_below_the_models(self):
        files = build.files(self.corpus())
        fold = files['models.html'].split('<details id="papers"', 1)[1]
        shown = _text(fold)
        self.assertIn(
            'All 4 papers on record: 1 that the models are from, and '
            '3 that their open questions and claims cite', shown)
        self.assertIn(
            'Alpha and Beta (2005) · The toy game — a source of the '
            'model Alpha-Beta (2005): a toy game', shown)
        # The page of each leads back to that list.
        self.assertIn(
            '<a href="../models.html#papers">Papers on record</a> / Gamma',
            files[_TREES])

    def test_a_model_of_no_paper_is_listed_like_the_others(self):
        self.commit({'domains/toy/sources.json': fixture.sources_json()})
        files = build.files(self.corpus())
        page = files[_MODEL]
        self.assertIn('<section id="reproduced"', page)
        self.assertIn('<section id="questions"', page)
        self.assertNotIn('id="picture"', page)
        # Its numbers have what it has, and lead to no paper.
        self.assertIn(
            '1 reproduced 3 claims 3 findings 2 open questions 4 papers cited '
            'around it', _text(page))
        self.assertNotIn(wording.COMPARED_BY, page)
        self.assertIn(
            'Models / toy Alpha-Beta (2005): a toy game '
            f'{wording.MODEL_NO_SOURCE}', _text(page))
        self.assertIn(
            f'{wording.MODEL_NO_SOURCE} Alpha-Beta (2005): a toy game '
            'Reproduced 1 of 2 statements', _text(files['models.html']))

    def test_the_contents_lead_to_every_part_of_the_page(self):
        files = build.files(self.corpus())
        for path, expected in (
            (_MODEL, [
                'picture', 'questions', 'reproduced', 'about', 'findings',
                'around', 'targets'
            ]),
            (_PAPER, ['picture', 'model', 'places', 'record']),
        ):
            with self.subTest(path=path):
                page = files[path]
                contents = page[page.index('<nav aria-label="On this page"'):]
                contents = contents[:contents.index('</nav>')]
                anchors = re.findall(r'href="#([^"]+)"', contents)
                self.assertEqual(anchors, expected)
                for anchor in anchors:
                    self.assertEqual(page.count(f' id="{anchor}"'), 1, anchor)


class ContentsTest(unittest.TestCase):
    """The contents beside a page."""

    def test_a_part_without_a_name_is_not_listed(self):
        parts = [
            layout.part('One', anchor='one'),
            layout.Part('two', None, layout.section('Two')),
            layout.part('Three', anchor='three', name='3', number=4), None
        ]
        shown = str(layout.columns(parts))
        self.assertIn('href="#one"', shown)
        self.assertNotIn('href="#two"', shown)
        self.assertIn('<span>3</span><span class="count">4</span>', shown)
        self.assertIn('<h2>Three <span class="count">4</span></h2>', shown)

    def test_one_part_needs_no_contents(self):
        shown = str(layout.columns([layout.part('One', anchor='one')], 'aside'))
        self.assertNotIn('<nav', shown)
        self.assertIn('<aside class="aside">aside</aside>', shown)


if __name__ == '__main__':
    unittest.main()
