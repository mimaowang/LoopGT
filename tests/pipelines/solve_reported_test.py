"""Tests for the attempts that the repository reports, in the scheduler."""

import json
import unittest

from loopgt.core import challenges
from loopgt.pipelines import solve
from loopgt.pipelines import solve_briefs
from loopgt.pipelines import solve_planning
from loopgt.pipelines import solve_state
from loopgt.records import paper_runs
from loopgt.records import searched
from tests import fake_repo
from tests.pipelines import solve_test
from tests.records import paper_runs_test

_UNIT = f'toy@{solve_test.QUESTION}'
_RUN = '20261205T100000Z-solver-claude-code-1a2b'


class ReportedTest(solve_test.SchedulerCase):
    """A conjecture in a clone that has no run of its own."""

    kind = 'conjecture'

    def setUp(self):
        super().setUp()
        record = paper_runs_test.record()
        record['searched'] = [
            searched.entry(_UNIT,
                           'proof',
                           _RUN,
                           'two players; by hand; one case stays open',
                           method='a potential',
                           obstacle='the case of four players',
                           candidate='the game with payoffs 3, 5, 7'),
            searched.entry('toy@other', 'proof', _RUN, 'not this one'),
        ]
        self.record = self.root / paper_runs.path('toy', record['branch'])
        self.record.parent.mkdir(parents=True, exist_ok=True)
        self.record.write_text(paper_runs.dump(record))
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'Record the paper')

    def _fails(self, **more) -> dict:
        return {'proves': False, 'obstacle': 'the induction step', **more}

    def test_both_directions_are_told_what_the_repository_reports(self):
        self.solve({'proof': [self._fails()], 'refutation': [self._fails()]})
        said = (f'un `{_RUN}`: {solve_state.REPORTED}. Method: a potential. '
                'Obstacle: the case of four players. Candidate, not settled: '
                'the game with payoffs 3, 5, 7. Searched without success: two '
                'players; by hand; one case stays open.')
        proof = self.solver.tasks['proof'][0]
        self.assertIn(f'Earlier attempts in this direction:\n\n*   R{said}',
                      proof)
        self.assertNotIn('in the other direction', proof)
        refutation = self.solver.tasks['refutation'][0]
        self.assertIn('Earlier attempts in the other direction.', refutation)
        self.assertIn(f'*   `proof`, r{said}', refutation)
        self.assertNotIn('not this one', proof + refutation)
        for task in (proof, refutation):
            self.assertEqual(task.count(solve_briefs.UNCHECKED), 1)

    def test_the_first_round_has_a_planner_that_is_told(self):
        challenge = challenges.load(self.root, 'toy', solve_test.QUESTION)
        head = fake_repo.git(self.root, 'rev-parse', 'HEAD').strip()
        self.assertEqual(solve.rounds_planned(self.root, challenge, head, 2, 1),
                         1)
        planner = solve_test.ScriptedPlanner([{
            'routes': [
                solve_test.route('proof', 'induction'),
                solve_test.route('refutation', 'the open candidate'),
            ]
        }])
        self.solver = solve_test.ScriptedSolver(self.lean, {
            'proof': [self._fails()],
            'refutation': [self._fails()]
        })
        solve.solve(self.root,
                    'toy',
                    solve_test.QUESTION,
                    solve.SolveOptions(rounds=1),
                    environ=fake_repo.ENVIRON,
                    executor=fake_repo.reporting(
                        solve_test.agents(self.solver, planner)),
                    runner_factory=lambda env: self.lean,
                    git_runner=fake_repo.git_runner,
                    log=lambda line: None)
        self.assertIn('the game with payoffs 3, 5, 7', planner.tasks[0])
        self.assertIn(solve_planning.PROMPT, planner.tasks[0])

    def test_a_run_of_this_machine_is_listed_once(self):
        attempts = [{
            'number': 1,
            'side': 'proof',
            'run_id': _RUN,
            'outcome': solve.NOT_VERIFIED
        }]
        self.assertEqual(solve_state.elsewhere(self.root, _UNIT, attempts), [])
        self.assertEqual(len(solve_state.earlier(self.root, _UNIT, attempts)),
                         1)
        self.assertEqual([
            found['run_id']
            for found in solve_state.elsewhere(self.root, _UNIT, [])
        ], [_RUN])

    def test_what_stopped_a_run_is_kept_whole(self):
        long = 'the next attempt should try ' + 'x' * 900 + ' at last'
        outcome = self.solve({
            'proof': [self._fails(obstacle=long)],
            'refutation': [self._fails(candidate='payoffs 1, 2')]
        })
        kept = {found['side']: found for found in outcome.attempts}
        self.assertEqual(kept['proof']['obstacle'], long)
        self.assertEqual(kept['refutation']['candidate'], 'payoffs 1, 2')
        state = json.loads(solve.state_path(self.root, _UNIT).read_text())
        self.assertEqual(len(state['attempts']), 2)


if __name__ == '__main__':
    unittest.main()
