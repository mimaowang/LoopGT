"""Tests for loopgt.website.chain: a model's questions with their results."""

import json
import re
import unittest

from loopgt.website import build
from loopgt.website import chain_wording
from loopgt.website import wording
from tests import website_fixture as fixture

# What the fixture's sources say that a paper already has of its claim.
_HELD = (f'Épsilon (2010) Abstract only was read {chain_wording.HELD.strip()}: '
         'Example 5.4')


def _text(page: str) -> str:
    """Returns the text of a page, without its markup."""
    page = page.replace('<wbr>', '')
    return ' '.join(re.sub(r'<[^>]*>', ' ', page).split())


class ChainTest(fixture.SiteTestCase):
    """The section of a model's page that leads from each question to the
    results on it."""

    def _section(self) -> str:
        page = build.files(self.corpus())['models/toy.html']
        start = page.index('<section id="questions"')
        return page[start:page.index('</section>', start)]

    def test_the_claims_on_no_question_come_before_the_questions(self):
        section = self._section()
        shown = _text(section)
        # Where the questions stand, as every list says it, and that nobody
        # has reviewed them; then the results by kind.
        self.assertIn(
            f'{chain_wording.TITLE} 3 questions: 2 open (2 with no solution '
            f'yet), 1 superseded {wording.NOT_REVIEWED} 2 results on this '
            'model: 2 claims. Not verified yet: 1 claim. '
            f'{chain_wording.UNLISTED} 3 {chain_wording.UNLISTED_NOTE} Trees: '
            'a better bound', shown)
        # The best grade first; each says how it was checked, how it was
        # judged and when, then what papers already have of it. A claim that
        # no check has passed yet does not show the level it aims at.
        self.assertRegex(
            shown, rf'Trees: a better bound Lean, L1 Incremental 2026-11-23 '
            rf'{re.escape(_HELD)} known_bound Lean, L1 Known 2026-11-24 '
            rf'new_claim {wording.NOT_VERIFIED} Not graded yet \S+ '
            rf'{wording.QUESTIONS} '
            rf'{re.escape(chain_wording.QUESTIONS_BY_AGENTS)} {wording.KEY} '
            rf'{re.escape(chain_wording.NOTE)} Q1 Tree games')
        # No question has a result, so no row has lines under it.
        self.assertNotIn('class="qresults"', section)
        # A rejected claim is no result.
        self.assertNotIn('bad_claim', section)

    def test_every_question_has_the_badges_of_where_it_stands(self):
        shown = _text(self._section())
        self.assertIn(
            f'Q1 Tree games {chain_wording.NOT_STATED} Open No solution yet '
            f'Q2 Star games {chain_wording.NOT_STATED} Open No solution yet '
            'Off the list: 1 superseded Q3 Old games Left the list Superseded',
            shown)

    def test_the_questions_that_left_the_list_are_folded(self):
        section = self._section()
        fold = section[section.index('<details data-fold'):]
        fold = fold[:fold.index('</details>')]
        self.assertIn('id="toy_old_games"', fold)
        self.assertNotIn('id="toy_tree_games"', fold)

    def test_a_claim_is_under_the_question_that_it_answered(self):
        register = json.loads(json.dumps(fixture.REGISTER))
        register['toy_tree_games'].update(status='answered',
                                          answered_by='better_bound')
        tree = fixture.FRONTIER.index('## Tree games')
        star = fixture.FRONTIER.index('## Star games')
        self.commit({
            'domains/toy/frontier.md':
                fixture.FRONTIER[:tree] + fixture.FRONTIER[star:],
            'domains/toy/questions.json':
                json.dumps(register),
        })
        section = self._section()
        row = section[section.index('id="toy_tree_games"'):section.
                      index('<li id="toy_old_games"')]
        self.assertIn('<ul class="qresults"><li><div class="row">', row)
        self.assertEqual(
            _text(row[row.index('>') + 1:]),
            'Q1 Tree games Left the list Answered Trees: a better bound Lean, '
            f'L1 Incremental 2026-11-23 {_HELD}')
        # It is counted once, and the group of the others no longer has it.
        shown = _text(section)
        self.assertIn(
            '2 results on this model: 2 claims. Not verified yet: 1 claim.',
            shown)
        self.assertIn('Off the list: 1 answered, 1 superseded', shown)
        self.assertIn(
            f'{chain_wording.UNLISTED} 2 {chain_wording.UNLISTED_NOTE} '
            'known_bound Lean, L1 Known', shown)
        # Among all results, where no question stands above it, it names the
        # one that it answered, with its title.
        page = build.files(self.corpus())['results.html']
        self.assertIn(
            f'{wording.ANSWERED_QUESTION}Q1 · Tree games · {wording.ON_MODEL}'
            f'Alpha and Beta (2005) · {_HELD}', _text(page))
        self.assertIn(
            '<a href="questions/toy_tree_games.html">Q1 · Tree games</a>', page)

    def test_a_long_text_on_what_papers_have_is_folded(self):
        records = fixture.better_bound_sources()
        said = 'a ratio of trees ' * 12
        records[1]['uses'].append(
            fixture.use('contains_result', 'Section 2', said.strip()))
        self.commit({
            'results/better_bound/sources.json': fixture.sources_json(*records)
        })
        section = self._section()
        fold = section[section.index('<details class="held">'):]
        fold = fold[:fold.index('</details>')]
        # The names of the papers stand in the line, and behind it each paper
        # with what it has and where.
        self.assertIn(
            '<summary>Parts of it already in Gamma (2026), Épsilon '
            '(2010)</summary>', fold)
        self.assertIn(
            f'Gamma (2026) : {said.strip()}, Section 2 Épsilon (2010) Abstract '
            'only was read : Example 5.4', _text(fold))
        self.assertNotIn(chain_wording.HELD, section)

    def test_a_stale_result_says_so_beside_its_level(self):
        lock = json.loads((self.root / 'sealed.lock').read_text())
        # Sealed on a Setup that changed after its seal.
        lock['units']['toy:better_bound']['imports'] = {
            fixture.SETUP_FILES[1]: '0' * 64
        }
        self.commit({'sealed.lock': json.dumps(lock)})
        shown = _text(self._section())
        self.assertIn(
            f'Trees: a better bound Lean, L1 {wording.STALE} Incremental',
            shown)
        self.assertIn('known_bound Lean, L1 Known', shown)


class ListsTest(fixture.SiteTestCase):
    """The lists of results, on their own page and on the overview."""

    def test_the_list_of_results_counts_what_is_verified(self):
        files = build.files(self.corpus())
        shown = _text(files['results.html'])
        self.assertIn(
            f'Results 2 results: 2 claims. Not verified yet: 1 claim. '
            f'{wording.RESULTS_NOTE} {wording.ON_THIS_PAGE} Incremental 1 '
            'Known 1 Not graded yet 1 Rejected 1 Incremental 1 Trees: a '
            'better bound', shown)
        # No solution: no part for them.
        self.assertNotIn(wording.SOLUTIONS, shown)
        self.assertNotIn('id="solutions"', files['results.html'])

    def test_the_list_of_results_has_them_by_grade(self):
        shown = _text(build.files(self.corpus())['results.html'])
        # The best grade first. Under each claim stand its model and what
        # papers already have of it.
        model = f'{wording.CLAIM_NEW}Alpha and Beta (2005)'
        self.assertRegex(
            shown, r'Incremental 1 Trees: a better bound Lean, L1 Incremental '
            rf'2026-11-23 {re.escape(model)} · {re.escape(_HELD)} '
            r'Known 1 known_bound Lean, L1 Known 2026-11-24 '
            rf'{re.escape(model)} Not graded yet 1 new_claim '
            rf'{wording.NOT_VERIFIED} Not graded yet \S+ {re.escape(model)} '
            r'Rejected 1 bad_claim')

    def test_the_source_of_the_model_is_named_once(self):
        found = fixture.better_bound_sources()
        found[0]['uses'].append(fixture.use('contains_result', 'Theorem 1'))
        self.commit(
            {'results/better_bound/sources.json': fixture.sources_json(*found)})
        self.assertIn(
            f'{wording.CLAIM_NEW}Alpha and Beta (2005) · {wording.THE_PAPER}'
            f'{chain_wording.HELD}: Theorem 1 · {_HELD}',
            _text(build.files(self.corpus())['results.html']))

    def test_the_overview_says_what_checked_the_results(self):
        shown = _text(build.files(self.corpus())['index.html'])
        self.assertIn(
            f'2 {wording.RESULTS_PROVED[1]} 2 claims (1 incremental, 1 known)',
            shown)
        # A result that a checker of certificates verified is not proved in
        # Lean.
        self.commit(
            fixture.claim('certified',
                          trust_level='L4',
                          status='verified',
                          review_verdict='APPROVE',
                          review_significance='INCREMENTAL'))
        shown = _text(build.files(self.corpus())['index.html'])
        self.assertIn(
            f'3 {wording.RESULTS_CHECKED[1]} 3 claims (2 incremental, 1 '
            'known)', shown)
        self.assertIn('certified Certificate, L4 Incremental', shown)


if __name__ == '__main__':
    unittest.main()
