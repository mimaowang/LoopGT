"""Tests for the search of the site: its index, and what the script finds in
it."""

import json
import pathlib
import shutil
import subprocess
import unittest

from loopgt.website import search_index
from loopgt.website import wording
from tests import website_fixture as fixture

_SCRIPT = (pathlib.Path(__file__).resolve().parents[2] / 'loopgt' / 'website' /
           'static' / 'site.js')

_MODEL = 'models/toy.html'
_RESULT = 'results/better_bound.html'


class SearchTest(fixture.SiteTestCase):
    """The search index, and the search of the page."""

    def _index(self) -> dict:
        return json.loads(search_index.build(self.page()))

    def _paper(self, title: str) -> dict:
        return next(p for p in self._index()['papers'] if p['title'] == title)

    def _node(self, call: str, *arguments: str) -> object:
        """Calls a function of the page's script with the index; needs node.

        Args:
            call: The call, in which ``index`` is the index and ``argv`` the
                arguments.
            *arguments: The arguments.
        """
        node = shutil.which('node')
        if node is None:
            self.skipTest('node is not installed')
        index = self.root / 'index.json'
        index.write_text(search_index.build(self.page()), encoding='utf-8')
        code = ('const site = require(process.argv[1]);'
                'const index = JSON.parse(require("fs").readFileSync('
                'process.argv[2], "utf8"));'
                'const argv = process.argv.slice(3);'
                f'console.log(JSON.stringify({call}));')
        done = subprocess.run(
            [node, '-e', code,
             str(_SCRIPT),
             str(index), *arguments],
            check=True,
            capture_output=True,
            text=True,
            encoding='utf-8')
        return json.loads(done.stdout)

    def _search(self, query: str) -> dict:
        """Searches as the page does; needs node."""
        return self._node('site.search(index, argv[0])', query)

    def test_the_panel(self):
        found = self._node('site.panelGroups(index, argv[0])', 'tree')
        self.assertEqual(found['total'], 6)
        groups = {group['kind']: group for group in found['groups']}
        self.assertEqual(list(groups), ['papers', 'results', 'questions'])
        self.assertEqual(groups['papers']['count'], 4)
        own = groups['papers']['items'][0]
        self.assertEqual(own['title'], 'The ratio of trees')
        self.assertEqual(own['url'], 'papers/gamma-the-ratio-of-trees.html')
        self.assertIn('Carl Gamma', own['note'])
        through = groups['papers']['items'][1]
        self.assertEqual(through['note'], 'Through Trees: a better bound')
        self.assertEqual(groups['results']['items'][0]['url'], _RESULT)
        self.assertEqual(groups['questions']['items'][0]['note'],
                         'Open question Q1 on toy')
        self.assertEqual(
            self._node('site.panelGroups(index, argv[0])', 'nothing'), {
                'groups': [],
                'total': 0
            })

    def test_the_panel_shows_the_first_items_only(self):
        # Eight papers that match, of which the panel shows three.
        found = self._node(
            'site.panelGroups({...index, papers: Array(8).fill('
            'index.papers.find((p) => p.title === argv[0]))}, argv[0])',
            'The ratio of trees')
        papers = found['groups'][0]
        self.assertEqual(papers['count'], 8)
        self.assertEqual(len(papers['items']), 3)
        self.assertEqual(found['total'], 8)

    def test_the_keys_of_the_panel(self):
        moves = self._node(
            '[[-1, 3, "ArrowDown"], [0, 3, "ArrowDown"], [2, 3, "ArrowDown"],'
            ' [-1, 3, "ArrowUp"], [0, 3, "ArrowUp"], [2, 3, "ArrowUp"],'
            ' [-1, 0, "ArrowDown"]].map((m) => site.step(...m))')
        self.assertEqual(moves, [0, 1, 0, 2, 2, 1, -1])

    def test_own_words(self):
        own = self._paper('An older result')['own']
        self.assertEqual(own['title'], 'an older result')
        self.assertEqual(own['authors'], 'e epsilon')
        self.assertIn('journal of bounds', own['venue'])
        self.assertIn('2010', own['venue'].split())
        trees = self._paper('The ratio of trees')['own']
        self.assertIn('preprint', trees['venue'])
        self.assertIn('carl', trees['authors'])

    def test_links(self):
        links_of = self._paper('An older result')['links']
        self.assertEqual([link['id'] for link in links_of], ['better_bound'])
        self.assertIn('trees a better bound', links_of[0]['words'])
        self.assertIn('the claim better bound says', links_of[0]['words'])
        self.assertEqual(links_of[0]['in'], f'{wording.CONTAINS}: Example 5.4')
        self.assertEqual(links_of[0]['read'], 'Abstract only was read')
        source = self._paper('The toy game')['links']
        self.assertIn(('model', 'toy'),
                      [(link['kind'], link['id']) for link in source])
        self.assertNotIn('bad_claim', [link['id'] for link in source])

    def test_results_and_questions(self):
        index = self._index()
        self.assertEqual({r['id'] for r in index['results']},
                         {'better_bound', 'known_bound', 'new_claim'})
        self.assertEqual(
            [q['text'] for q in index['questions']],
            ['What is the ratio of a tree?', 'What is the ratio of a star?'])

    def test_a_match_in_the_own_record(self):
        for query, field in (('ratio trees', 'title'), ('GAMMA', 'authors'),
                             ('ada alpha', 'authors'), ('a alpha', 'authors'),
                             ('Épsilon', 'authors'), ('epsilon', 'authors'),
                             ('2026', 'venue')):
            with self.subTest(query=query):
                found = self._search(query)
                self.assertEqual(len(found['own']), 1, found['own'])
                self.assertIn(field, found['own'][0]['fields'])

    def test_a_match_through_a_result(self):
        found = self._search('trees better')
        self.assertEqual(found['own'], [])
        titles = {item['paper']['title'] for item in found['linked']}
        self.assertEqual(titles, {
            'The toy game', 'The ratio of trees', 'A question',
            'An older result'
        })
        for item in found['linked']:
            self.assertEqual(item['links'][0]['id'], 'better_bound')
        self.assertEqual([r['id'] for r in found['results']], ['better_bound'])

    def test_a_model_is_found_by_its_name_and_by_its_sources(self):
        for query in ('toy', 'Alpha-Beta toy', 'ada alpha', 'toy game 2005'):
            with self.subTest(query=query):
                self.assertEqual(
                    [m['url'] for m in self._search(query)['models']], [_MODEL])
        self.assertEqual(self._search('ratio of trees')['models'], [])
        # It comes before the papers.
        groups = self._node('site.panelGroups(index, argv[0])',
                            'ada alpha')['groups']
        self.assertEqual([group['kind'] for group in groups][:2],
                         ['models', 'papers'])
        self.assertEqual(groups[0]['items'], [{
            'title': 'Alpha-Beta (2005): a toy game',
            'url': _MODEL,
            'note': 'From Alpha and Beta (2005), The toy game',
        }])
        # What its card says, each fact with its badge.
        self.assertEqual(self._index()['models'][0]['facts'], [
            ['green', 'Reproduced', '1 of 2 statements'],
            ['blue', 'Results', '2 claims (1 incremental, 1 known)'],
            [
                'grey', 'Open questions',
                '2 open (2 with no solution yet), 1 superseded'
            ],
            ['grey', 'Literature', '3 cited by its claims'],
            ['grey', 'Findings', '3 findings about the paper'],
            ['amber', 'Model review: Agent', ''],
        ])

    def test_a_match_through_a_model(self):
        found = self._search('alpha-beta toy')
        self.assertEqual([item['paper']['title'] for item in found['own']],
                         ['The toy game'])

    def test_no_match(self):
        for query in ('nothing here', '', ' , ', 'rees'):
            found = self._search(query)
            self.assertEqual([found['own'], found['linked'], found['results']],
                             [[], [], []])


if __name__ == '__main__':
    unittest.main()
