"""Tests for the second review of a claim raised to approved, in
ci.gate.review_gate (rule 3)."""

import dataclasses
import json
import pathlib
import unittest

from loopgt.core import attestations
from loopgt.core import freeze
from loopgt.core import seal
from loopgt.launcher import backends
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.records import frontier
from ci.gate import review_gate
from tests import fake_repo
from tests.ci import lock_fixture

_RESULT = 'results/better_bound'
_REVIEW = f'{_RESULT}/review.md'
_RECORD = f'{_RESULT}/result.json'


def _record(**fields) -> str:
    record = {
        'id': 'better_bound',
        'domain': 'toy',
        'result_class': 'bound',
        'claim': 'A better bound.',
        'trust_level': 'L1',
        'status': 'candidate',
        'lean_theorem': 'LoopGT.Toy.betterBound',
        'review_verdict': None,
        'human_signoff': None,
    }
    record.update(fields)
    return json.dumps(record, indent=2) + '\n'


def _name_model(root: pathlib.Path, run_id: str, model: str) -> None:
    """Writes the model that a run of this machine reported into its
    record, as a backend that reports its model does."""
    path = root / 'runs' / run_id / 'run.json'
    record = json.loads(path.read_text())
    record['reported_model'] = model
    path.write_text(json.dumps(record))


def _second_review(root: pathlib.Path,
                   backend: str,
                   significance: str = 'SUBSTANTIVE',
                   verdict: str = 'APPROVE',
                   model: str | None = None,
                   answers: str = '') -> str:
    """Runs a stand-in second Reviewer on ``backend``, as a blind review
    does, publishes its run and keeps its review as seal-claim does.

    Returns:
        The run's id.
    """
    first = (root / _REVIEW).read_bytes()
    text = (f'Second.\n\n{answers}SIGNIFICANCE: {significance}\n'
            f'VERDICT: {verdict}\n')

    def executor(argv, cwd, env, stdin):
        del argv, env, stdin  # Unused.
        (cwd / _REVIEW).write_text(text)
        return 0

    record = runner.run(root,
                        'reviewer',
                        dataclasses.replace(fake_repo.BACKEND, name=backend),
                        backends.Settings(),
                        run_record.RunOptions(
                            review_unit='toy:better_bound',
                            review_kind=attestations.CONTENT_REVIEW),
                        executor=executor,
                        environ={})
    if model is not None:
        _name_model(root, record.run_id, model)
    fake_repo.publish_run(root, record.run_id)
    (root / _RESULT / 'review_second.md').write_text(text)
    (root / _REVIEW).write_bytes(first)
    return record.run_id


class SecondReviewTest(fake_repo.TestCase):
    """A claim raised to approved has a second review by another model."""

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        lock_fixture.publish_runs(self.root)
        fake_repo.init_git(self.root)
        self.base = self._commit('Base')
        fake_repo.write_claim(self.root)
        (self.root / _RECORD).parent.mkdir(parents=True, exist_ok=True)
        (self.root / _RECORD).write_text(_record())
        self._commit('Research')
        self.first = fake_repo.review(self.root, 'toy:better_bound').run_id
        (self.root / _RECORD).write_text(
            _record(status='approved',
                    review_verdict='APPROVE',
                    review_significance='SUBSTANTIVE',
                    review_run=self.first))

    def _commit(self, message: str) -> str:
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '--allow-empty', '-m', message)
        return fake_repo.git(self.root, 'rev-parse', 'HEAD')

    def _second(self, backend='other', **review) -> str:
        """Writes a second review by a run on ``backend``, published, as
        seal-claim keeps it."""
        return _second_review(self.root, backend, **review)

    def _problems(self) -> list[str]:
        """Seals the claim on the first review, as seal-claim does after the
        second one, and checks the pull request."""
        if 'toy:better_bound' not in freeze.read_lock(self.root).units:
            seal.seal(self.root,
                      'toy:better_bound',
                      self.first,
                      runner=fake_repo.lean_ok)
            lock_fixture.publish_runs(self.root)
        head = self._commit('Seal')
        return review_gate.check(self.root, self.base, head).problems

    def test_a_second_review_by_another_backend_passes(self):
        self._second()
        self.assertEqual(self._problems(), [])

    def test_approved_needs_a_second_review(self):
        self.assertTrue(
            any('needs a second review by another model' in problem
                for problem in self._problems()))

    def test_the_second_review_approves_with_the_grade(self):
        self._second(significance='INCREMENTAL')
        self.assertTrue(
            any('review_second.md to end with' in problem
                for problem in self._problems()))

    def test_the_second_review_approves(self):
        self._second(verdict='REVISE')
        self.assertTrue(
            any('review_second.md to end with' in problem
                for problem in self._problems()))

    def test_the_second_review_is_by_another_model(self):
        self._second(backend='fake')
        self.assertTrue(
            any('a second review is by another model' in problem
                for problem in self._problems()))

    def test_the_same_named_model_through_another_backend_fails(self):
        _name_model(self.root, self.first, 'model-a')
        self._second(model='model-a')
        self.assertTrue(
            any('a second review is by another model' in problem
                for problem in self._problems()))

    def test_another_named_model_on_the_same_backend_passes(self):
        _name_model(self.root, self.first, 'model-a')
        self._second(backend='fake', model='model-b')
        self.assertEqual(self._problems(), [])

    def test_the_second_review_comes_with_its_run(self):
        self._second()
        (self.root / _RESULT / 'review_second.md'
        ).write_text('Edited.\n\nSIGNIFICANCE: SUBSTANTIVE\nVERDICT: APPROVE\n')
        self.assertTrue(
            any('the second review comes with the published record' in problem
                for problem in self._problems()))

    def test_a_claim_approved_before_needs_none(self):
        self._problems()
        self.base = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        (self.root / _RESULT / 'summary.md').write_text('Later.\n')
        self.assertFalse(
            any('second review' in problem for problem in self._problems()))


class AnsweredQuestionTest(fake_repo.TestCase):
    """The seal of a claim retires the open questions that its reviews say
    it answers in full, and no others (``ci.gate.retirements``)."""

    _REGISTER = 'domains/toy/questions.json'
    _FRONTIER = 'domains/toy/frontier.md'
    _FULL = 'ANSWERS: how_bad full\n'

    def setUp(self):
        super().setUp()
        fake_repo.write_domain(self.root)
        seal.seal(self.root,
                  'toy',
                  fake_repo.review(self.root, 'toy').run_id,
                  runner=fake_repo.lean_ok)
        self.text = ''
        for number, question in enumerate(('how_bad', 'other'), 1):
            fake_repo.write_question(self.root,
                                     question=question,
                                     number=number)
            self.text = frontier.with_question(
                self.text, f'The question {question}', {
                    **{
                        label: 'Some text.' for label in frontier.PARTS
                    }, 'Id': f'`{question}`'
                }, 'Open questions on `toy`')
        (self.root / self._FRONTIER).write_text(self.text)
        fake_repo.write_claim(self.root)
        (self.root / _RECORD).parent.mkdir(parents=True, exist_ok=True)
        lock_fixture.publish_runs(self.root)
        fake_repo.init_git(self.root)
        self.first = self.base = ''
        self.fields = {}

    def _commit(self, message: str) -> str:
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '--allow-empty', '-m', message)
        return fake_repo.git(self.root, 'rev-parse', 'HEAD')

    def _merge(self, said: str, grade: str = 'INCREMENTAL') -> None:
        """Merges the claim with a review that says which questions it
        answers: the base of its seal."""
        self.first = fake_repo.review(self.root,
                                      'toy:better_bound',
                                      significance=grade,
                                      body=f'Right.\n\n{said}').run_id
        self.fields = {
            'review_verdict': 'APPROVE',
            'review_significance': grade,
            'review_run': self.first
        }
        (self.root / _RECORD).write_text(_record(**self.fields))
        self.base = self._commit('Merge the claim')

    def _sealed(self,
                *retired: str,
                status: str = 'verified',
                kept: bool = False,
                sealing: bool = True,
                strict: bool = False) -> list[str]:
        """Seals the claim, retires questions as answered by it, and checks
        the pull request."""
        if sealing:
            seal.seal(self.root,
                      'toy:better_bound',
                      self.first,
                      runner=fake_repo.lean_ok)
            lock_fixture.publish_runs(self.root)
        (self.root / _RECORD).write_text(_record(status=status, **self.fields))
        path = self.root / self._REGISTER
        register = json.loads(path.read_text())
        for question in retired:
            register[question].update(status='answered',
                                      answered_by='better_bound')
        path.write_text(json.dumps(register, indent=2) + '\n')
        if not kept:
            (self.root / self._FRONTIER).write_text(
                frontier.without_questions(self.text, retired))
        head = self._commit('Seal')
        problems = review_gate.check(self.root, self.base, head,
                                     strict).problems
        fake_repo.git(self.root, 'reset', '-q', '--hard', self.base)
        return problems

    def _assert_refused(self, problems: list[str], message: str) -> None:
        self.assertTrue(any(message in problem for problem in problems),
                        problems)

    def test_the_seal_retires_what_the_review_says_is_answered(self):
        self._merge(self._FULL)
        self.assertEqual(self._sealed('how_bad'), [])
        self.assertEqual(self._sealed(), [])
        self._assert_refused(self._sealed('how_bad', 'other'),
                             f'{self._REGISTER}: seals change')
        self._assert_refused(self._sealed('how_bad', kept=True),
                             f'{self._FRONTIER}: seals take')

    def test_a_question_that_the_review_does_not_give_stays(self):
        for said in ('', 'ANSWERS: none\n', 'ANSWERS: how_bad part\n'):
            with self.subTest(review=said):
                self._merge(said)
                self._assert_refused(self._sealed('how_bad'),
                                     'must not change a domain\'s open')

    def test_only_the_seal_of_a_claim_that_holds_retires(self):
        self._merge(self._FULL)
        self._assert_refused(self._sealed('how_bad', status='candidate'),
                             'must not change a domain\'s open')
        self._assert_refused(self._sealed('how_bad', sealing=False),
                             'must not change a domain\'s open')
        self._assert_refused(self._sealed('how_bad', strict=True),
                             'must not change a domain\'s open')

    def test_the_second_review_has_to_say_it_too(self):
        self._merge(self._FULL, 'SUBSTANTIVE')
        _second_review(self.root, 'other')
        self._assert_refused(self._sealed('how_bad', status='approved'),
                             'must not change a domain\'s open')
        _second_review(self.root, 'other', answers=self._FULL)
        self.assertEqual(self._sealed('how_bad', status='approved'), [])


if __name__ == '__main__':
    unittest.main()
