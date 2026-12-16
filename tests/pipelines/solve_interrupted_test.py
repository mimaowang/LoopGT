"""Tests for the interrupted attempts of Solvers (``solve_interrupted``).

The Solvers are scripted (``solve_test.ScriptedSolver``) and Lean is a
stand-in; git, the work trees, the snapshots and the runs are real.
"""

import json
import shutil
import unittest
from unittest import mock

from loopgt.core import paths
from loopgt.pipelines import budget
from loopgt.pipelines import delivery
from loopgt.pipelines import resume
from loopgt.pipelines import solve
from loopgt.pipelines import solve_interrupted
from loopgt.pipelines import solve_state
from tests import fake_repo
from tests.pipelines import solve_test

QUESTION = solve_test.QUESTION
CHECKPOINT = solve_interrupted.CHECKPOINT
# The test case's own ``solve`` hides the module in its body.
SolveOutcome = solve.SolveOutcome


def _quiet(_):
    pass


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class InterruptedAttemptTest(fake_repo.TestCase):
    """The scheduler on the toy bound, whose Solvers stop."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        table_file = self.root / 'agents' / 'backends.json'
        table = json.loads(table_file.read_text())
        table['backends']['fake']['resume'] = ['--resume', '{session}']
        table_file.write_text(json.dumps(table))
        fake_repo.write_solvable(self.root, kind='bound')
        fake_repo.init_git(self.root)
        self.lean = solve_test.ProvedTheorems()
        self.solver = None

    def solve(self, plans, **options) -> SolveOutcome:
        """Runs the scheduler with a scripted Solver that follows plans."""
        self.solver = solve_test.ScriptedSolver(self.lean, plans)
        options.setdefault('rounds', 1)
        options.setdefault('planning', False)
        return solve.solve(self.root,
                           'toy',
                           QUESTION,
                           solve.SolveOptions(**options),
                           environ=fake_repo.ENVIRON,
                           executor=fake_repo.reporting(self.solver),
                           runner_factory=lambda env: self.lean,
                           git_runner=fake_repo.git_runner,
                           log=_quiet)

    def state(self) -> dict:
        """The file of the attempts, from HEAD."""
        return solve_state.load(self.root, f'toy@{QUESTION}',
                                fake_repo.git(self.root, 'rev-parse', 'HEAD'))

    def side(self, outcome: SolveOutcome, side: str) -> list[dict]:
        """The entries of one direction."""
        return [a for a in outcome.attempts if a['side'] == side]

    def snapshots(self) -> list[str]:
        """The snapshots that are left."""
        return fake_repo.git(self.root, 'for-each-ref', '--format=%(refname)',
                             resume.REF_PREFIX).split()

    def test_an_interrupted_run_is_resumed_on_its_files_in_its_session(self):
        outcome = self.solve({
            'lower': [{
                'value': '17/12',
                'commit': False,
                'write': {
                    CHECKPOINT: 'Next: the cycle of three.\n'
                },
                'stop': True
            }, {
                'value': '17/12'
            }],
            'upper': [{
                'value': '2'
            }]
        })
        lower = self.side(outcome, 'lower')
        self.assertEqual([a['outcome'] for a in lower],
                         ['interrupted', 'verified'])
        self.assertEqual(lower[0]['number'], lower[1]['number'])
        self.assertEqual(lower[0]['branch'], lower[1]['branch'])
        first = lower[0]['run_id']
        self.assertEqual(lower[1]['resumes'], [first])
        self.assertIn('the agent exited with code 1', lower[0]['ended'])
        self.assertIn(CHECKPOINT, lower[0]['files'])
        calls = self.solver.calls['lower']
        self.assertEqual(calls[1]['cwd'], calls[0]['cwd'])
        self.assertIn(CHECKPOINT, calls[1]['found'])
        self.assertTrue(
            any(name.endswith('Proof.lean') for name in calls[1]['found']))
        argv = calls[1]['argv']
        self.assertEqual(argv[argv.index('--resume') + 1],
                         f'session-{first[-4:]}')
        self.assertNotIn('--resume', calls[0]['argv'])
        task = self.solver.tasks['lower'][1]
        self.assertIn(f'The run {first} of this task stopped before it ended',
                      task)
        self.assertIn('This run resumes that run\'s session', task)
        self.assertIn(
            'Solve the challenge `toy@worst_ratio` in the direction `lower`',
            task)
        self.assertEqual(set(outcome.best), {'lower', 'upper'})
        self.assertEqual(self.state()['rounds'], 1)
        self.assertEqual(self.snapshots(), [])
        resumed = json.loads((self.root / paths.RUNS_DIR / lower[1]['run_id'] /
                              'resumed.json').read_text())
        self.assertEqual(resumed['runs'], [first])

    def test_an_attempt_that_stops_three_times_is_closed(self):
        stop = {'value': '17/12', 'commit': False, 'stop': True}
        outcome = self.solve({
            'lower': [dict(stop), dict(stop),
                      dict(stop)],
            'upper': [{
                'value': '2'
            }]
        })
        lower = self.side(outcome, 'lower')
        self.assertEqual([a['outcome'] for a in lower],
                         ['interrupted', 'interrupted', 'not verified'])
        self.assertIn('it stopped 3 times, so it is closed',
                      lower[-1]['problems'])
        self.assertEqual(lower[2]['resumes'],
                         [lower[0]['run_id'], lower[1]['run_id']])
        self.assertEqual(set(outcome.best), {'upper'})
        self.assertEqual(self.snapshots(), [])
        self.assertEqual(self.state()['rounds'], 1)
        self.assertNotIn(lower[0]['branch'],
                         fake_repo.git(self.root, 'branch', '--list'))

    def test_a_usage_limit_ends_the_command_and_the_next_one_resumes(self):
        first = self.solve({
            'lower': [{
                'value': '17/12',
                'commit': False,
                'limit': True
            }],
            'upper': [{
                'value': '2'
            }]
        })
        self.assertIn('usage limit', first.ended)
        self.assertEqual(first.limited, self.side(first, 'lower')[-1]['run_id'])
        lower = self.side(first, 'lower')
        self.assertEqual(lower[-1]['outcome'], 'interrupted')
        self.assertIn('usage limit', lower[-1]['ended'])
        self.assertEqual(self.state()['rounds'], 0)
        self.assertEqual(len(self.snapshots()), 1)
        second = self.solve({'lower': [{'value': '17/12'}]})
        self.assertEqual([a['outcome'] for a in self.side(second, 'lower')],
                         ['interrupted', 'verified'])
        self.assertEqual(second.limited, '')
        self.assertEqual(set(second.best), {'lower', 'upper'})
        self.assertEqual(self.state()['rounds'], 1)
        self.assertEqual(self.snapshots(), [])

    def test_a_usage_limit_holds_nothing_up_once_the_budget_is_spent(self):
        with mock.patch.object(budget, 'spent', return_value=50.0):
            outcome = self.solve(
                {
                    'lower': [{
                        'value': '17/12',
                        'commit': False,
                        'limit': True
                    }],
                    'upper': [{
                        'value': '2'
                    }]
                },
                budget=60,
                solvers=2)
            self.assertNotEqual(outcome.limited, '')
        with mock.patch.object(budget, 'spent', side_effect=[0.0, 70.0, 70.0]):
            outcome = self.solve(
                {'lower': [{
                    'value': '17/12',
                    'commit': False,
                    'limit': True
                }]},
                budget=60)
        self.assertEqual((outcome.limited, outcome.capped), ('', True))

    def test_a_usage_limit_ends_the_command_if_nothing_can_be_resumed(self):
        with mock.patch.object(solve_interrupted, 'keep', return_value=None):
            outcome = self.solve(
                {
                    'lower': [{
                        'value': '17/12',
                        'commit': False,
                        'limit': True
                    }],
                    'upper': [{
                        'value': '2'
                    }]
                },
                rounds=2)
        lower = self.side(outcome, 'lower')
        self.assertEqual([a['outcome'] for a in lower], ['not verified'])
        self.assertEqual(outcome.limited, lower[0]['run_id'])
        self.assertIn('and it goes on', outcome.ended)
        self.assertEqual(self.state()['rounds'], 1)

    def test_a_command_that_stops_is_settled_at_the_next_start(self):
        with self.assertRaises(KeyboardInterrupt):
            self.solve({
                'lower': [{
                    'value': '17/12',
                    'commit': False,
                    'write': {
                        CHECKPOINT: 'Next: the cycle of three.\n'
                    },
                    'interrupt': True
                }],
                'upper': [{
                    'value': '2'
                }]
            })
        running = self.state()['running']
        self.assertEqual(len(running), 2)
        tree = resume.tree_path(self.root, running[0]['branch'])
        self.assertTrue(tree.is_dir())
        outcome = self.solve({'lower': [{'value': '17/12'}]})
        lower = self.side(outcome, 'lower')
        self.assertEqual([a['outcome'] for a in lower],
                         ['interrupted', 'verified'])
        self.assertEqual(lower[0]['ended'],
                         'the command that started it stopped while it ran')
        record = json.loads((self.root / paths.RUNS_DIR / lower[0]['run_id'] /
                             'run.json').read_text())
        self.assertEqual(record['status'], 'failed')
        self.assertEqual(record['stopped_because'],
                         'the command that started it stopped while it ran')
        self.assertIn(CHECKPOINT, self.solver.calls['lower'][0]['found'])
        self.assertEqual(set(outcome.best), {'lower', 'upper'})
        self.assertEqual(self.state()['running'], [])
        self.assertEqual(self.state()['rounds'], 1)
        self.assertFalse(tree.parent.exists())

    def test_an_attempt_that_waits_on_another_base_is_closed(self):
        self.solve({
            'lower': [{
                'value': '17/12',
                'commit': False,
                'limit': True
            }],
            'upper': [{
                'value': '2'
            }]
        })
        self.assertEqual(len(self.snapshots()), 1)
        fake_repo.git(self.root, 'commit', '-q', '--allow-empty', '-m',
                      'Move the base')
        outcome = self.solve({
            'lower': [{
                'value': '17/12'
            }],
            'upper': [{
                'value': '2'
            }]
        })
        lower = self.side(outcome, 'lower')
        self.assertEqual(lower[0]['outcome'], 'not verified')
        self.assertIn('the base moved', lower[0]['problems'][-1])
        self.assertEqual(lower[-1]['outcome'], 'verified')
        self.assertNotEqual(lower[0]['number'], lower[-1]['number'])
        self.assertEqual(len(self.snapshots()), 1)

    def test_a_resumption_that_does_not_start_waits_then_closes(self):
        self.solve({
            'lower': [{
                'value': '17/12',
                'commit': False,
                'limit': True
            }],
            'upper': [{
                'value': '2'
            }]
        })
        with mock.patch.object(resume,
                               'restore',
                               side_effect=delivery.DeliveryError('no tree')):
            outcome = self.solve({'lower': []})
        lower = self.side(outcome, 'lower')
        self.assertEqual(
            [a['outcome'] for a in lower],
            ['interrupted', 'interrupted', 'interrupted', 'not verified'])
        self.assertIsNone(lower[1]['run_id'])
        self.assertIn('did not start: no tree', lower[1]['problems'][-1])
        self.assertIn('so it is closed', lower[-1]['problems'][-1])
        # Its files stay for the operator, and no tree is left.
        self.assertEqual(self.snapshots(), [lower[0]['snapshot']])
        self.assertFalse(
            resume.tree_path(self.root, lower[0]['branch']).parent.exists())
        self.assertEqual(self.state()['rounds'], 1)

    def test_a_brief_leaves_out_the_runs_that_were_resumed(self):
        self.solve(
            {
                'lower': [{
                    'value': '17/12',
                    'commit': False,
                    'stop': True
                }, {
                    'value': '17/12',
                    'proves': False,
                    'method': 'a cycle of three players'
                }, {
                    'value': '3/2'
                }],
                'upper': [{
                    'value': '2'
                }, {
                    'value': '9/5'
                }]
            },
            rounds=2)
        brief = self.solver.tasks['lower'][2]
        self.assertIn('a cycle of three players', brief)
        self.assertNotIn(': interrupted', brief)


if __name__ == '__main__':
    unittest.main()
