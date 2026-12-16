"""Tests for loopgt.pipelines.leads: claims that the operator asks for."""

import json
import pathlib
import shutil
import unittest

from loopgt.pipelines import leads
from loopgt.pipelines import pipeline
from loopgt.pipelines import survey_review
from loopgt.records import frontier
from tests import fake_repo
from tests import fake_research

_QUESTION = 'mixed_learnable'
_REASON = 'Answered yes by an explicit profile, so it should be a claim.'
_ANSWER = '**Drop.** The profile mixes after one state.'
_REVIEW_PATH = frontier.review_path('toy')


def _review(question: str = _QUESTION, section: str = _ANSWER) -> str:
    """A survey's review that keeps one question and drops another."""
    order = [{
        'id': 'kept_question',
        'verdict': survey_review.KEEP
    }, {
        'id': question,
        'verdict': survey_review.DROP,
        'reason': _REASON
    }]
    return (f'# Review\n\n## `kept_question`\n\nOpen.\n\n## `{_QUESTION}`\n\n'
            f'{section}\n\n## Order\n\n```json\n{json.dumps(order)}\n```\n')


class ReadTest(fake_repo.TestCase):
    """Reading what the review says of a question."""

    def _read(self, text: str | None, question: str = _QUESTION) -> leads.Lead:
        if text is not None:
            path = self.root / _REVIEW_PATH
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        return leads.read(self.root, 'toy', question)

    def test_a_dropped_question_with_its_reason(self):
        self.assertEqual(self._read(_review()),
                         leads.Lead(_QUESTION, _REVIEW_PATH, _REASON))

    def test_what_is_no_lead_is_refused(self):
        cases = (
            (None, _QUESTION, 'there is no review of a survey of toy'),
            (_review(), 'kept_question',
             f'does not drop the question `kept_question`; it drops: '
             f'{_QUESTION}$'),
            ('# Review\n', _QUESTION, 'it drops: none'),
            (_review(section=''), _QUESTION, 'has no section'),
            (_review('other_question'), 'other_question', 'has no section'),
        )
        for text, question, message in cases:
            with self.subTest(message=message):
                with self.assertRaisesRegex(pipeline.PipelineError, message):
                    self._read(text, question)

    def test_the_named_round_is_in_the_research_loop(self):
        loop = (pathlib.Path(__file__).parents[2] /
                'agents/prompts/research_loop.md')
        self.assertIn("\n### An answer from the survey's review\n",
                      loop.read_text(encoding='utf-8'))
        self.assertIn('"An answer from the survey\'s review"',
                      self._read(_review()).instruction())


class BriefTest(fake_repo.TestCase):
    """Reading the operator's own description of a claim."""

    def test_the_task_quotes_the_whole_file(self):
        path = self.root / 'brief.md'
        path.write_text('Strict equilibria\n\nare stable.\n\n')
        brief = leads.read_brief(path)
        self.assertEqual(brief, leads.Brief('Strict equilibria\n\nare stable.'))
        self.assertIn('word for word:\n\n> Strict equilibria\n>\n> are stable.',
                      brief.quotation())

    def test_what_is_no_brief_is_refused(self):
        path = self.root / 'brief.md'
        with self.assertRaisesRegex(pipeline.PipelineError, 'cannot be read'):
            leads.read_brief(path)
        path.write_bytes(b'\xff\xfe\x00')
        with self.assertRaisesRegex(pipeline.PipelineError, 'cannot be read'):
            leads.read_brief(path)
        path.write_text(' \n')
        with self.assertRaisesRegex(pipeline.PipelineError, 'is empty'):
            leads.read_brief(path)

    def test_the_named_round_is_in_the_research_loop(self):
        loop = (pathlib.Path(__file__).parents[2] /
                'agents/prompts/research_loop.md')
        self.assertIn('\n### A claim that the operator describes\n',
                      loop.read_text(encoding='utf-8'))
        self.assertIn('"A claim that the operator describes"',
                      leads.Brief('x').instruction())


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class LeadRoundTest(fake_research.TestCase):
    """The rounds of a claim that the operator asked for."""

    _LEAD = leads.Lead(_QUESTION, _REVIEW_PATH, _REASON)

    def test_the_researcher_is_told_which_claim_to_develop(self):
        agent = fake_research.ScriptedResearcher()
        outcome = self.research_one(agent, lead=self._LEAD)
        self.assertEqual(outcome.problems, ())
        task = agent.tasks[0]
        self.assertIn(self._LEAD.instruction() + '. Stop after', task)
        self.assertIn(f'word for word: "{_REASON}"', task)
        # The Reviewer reviews it like any other claim.
        self.assertNotIn(_QUESTION, agent.reviews[0])

    def test_the_researcher_is_given_the_brief(self):
        brief = leads.Brief('Strict equilibria are stable.')
        agent = fake_research.ScriptedResearcher()
        outcome = self.research_one(agent, lead=brief)
        self.assertEqual(outcome.problems, ())
        self.assertIn(brief.instruction() + '. Stop after', agent.tasks[0])
        self.assertIn('> Strict equilibria are stable.', agent.tasks[0])
        self.assertNotIn('Strict equilibria', agent.reviews[0])

    def test_without_a_lead_the_researcher_chooses(self):
        agent = fake_research.ScriptedResearcher()
        self.research_one(agent)
        self.assertIn('otherwise develop one new claim. Stop after',
                      agent.tasks[0])

    def test_the_same_command_runs_the_next_round(self):
        first = self.research_one(fake_research.ScriptedResearcher(),
                                  lead=self._LEAD)
        agent = fake_research.ScriptedResearcher('APPROVE')
        second = self.research_one(agent, lead=self._LEAD)
        self.assertEqual(second.branch, first.branch)
        self.assertIn("run that claim's next round; otherwise", agent.tasks[0])
        self.assertEqual(second.verdicts, {fake_research.CLAIM: 'APPROVE'})

    def test_only_the_first_candidate_is_asked_for(self):
        agent = fake_research.ScriptedResearcher(reviews=[('APPROVE', 'KNOWN')])
        outcomes = self.research(agent, lead=self._LEAD, candidates=2)
        self.assertEqual(len(outcomes), 2)
        self.assertIn(_QUESTION, agent.tasks[0])
        self.assertNotIn(_QUESTION, agent.tasks[1])


if __name__ == '__main__':
    unittest.main()
