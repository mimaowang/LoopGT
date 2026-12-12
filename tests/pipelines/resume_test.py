"""Tests for loopgt.pipelines.resume: snapshots, paths and resumed runs."""

import json
import shutil
import unittest
from unittest import mock

from loopgt.launcher import run_record
from loopgt.pipelines import delivery
from loopgt.pipelines import pipeline
from loopgt.pipelines import resume
from loopgt.records import run_files
from tests import fake_repo


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class SnapshotTest(fake_repo.TestCase):
    """A Solver's work tree, kept and put back."""

    def setUp(self):
        super().setUp()
        (self.root / 'kept.txt').write_text('kept\n')
        (self.root / 'gone.txt').write_text('gone\n')
        fake_repo.init_git(self.root)
        self.repository = delivery.Repository(self.root, fake_repo.git_runner)
        self.base = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        self.branch = 'agent/solve-test-1'
        self.tree = resume.new_tree(self.root, self.repository, self.base,
                                    self.branch)
        self.addCleanup(resume.remove_tree, self.repository, self.tree)

    def test_a_tree_keeps_its_path_from_its_branch(self):
        self.assertEqual(self.tree, resume.tree_path(self.root, self.branch))
        self.assertTrue(
            self.tree.parent.name.startswith(run_files.WORK_TREE_PREFIX))
        text = f'I wrote {self.tree}/notes/a.md in {self.tree} today'
        self.assertEqual(run_files.sanitize(text, self.root, {}),
                         'I wrote ./notes/a.md in . today')

    def test_nothing_beyond_the_base_is_no_snapshot(self):
        self.assertIsNone(
            resume.snapshot(self.repository, self.tree, self.base, 'r1'))

    def test_a_snapshot_keeps_the_files_and_the_commits_of_a_run(self):
        fake_repo.git(self.tree, 'switch', '-q', self.branch)
        (self.tree / 'kept.txt').write_text('committed\n')
        fake_repo.git(self.tree, 'commit', '-q', '-am', 'A step.')
        head = fake_repo.git(self.tree, 'rev-parse', 'HEAD')
        (self.tree / 'kept.txt').write_text('changed\n')
        (self.tree / 'gone.txt').unlink()
        (self.tree / 'new.lean').write_text('theorem t : True := trivial\n')
        (self.tree / 'notes').mkdir()
        (self.tree / 'notes' / 'checkpoint_solve.md').write_text('Next.\n')
        (self.tree / 'big.csv').write_bytes(b'0' * (resume.LARGEST_FILE + 1))
        found = resume.snapshot(self.repository, self.tree, self.base, 'r1')
        self.assertEqual(found.ref, f'{resume.REF_PREFIX}r1')
        self.assertEqual(
            sorted(found.files),
            ['gone.txt', 'kept.txt', 'new.lean', 'notes/checkpoint_solve.md'])
        self.assertEqual(found.left_out, ('big.csv',))
        self.assertEqual(
            fake_repo.git(self.root, 'rev-parse', f'{found.commit}^'), head)
        # The tree's files and index are as the run left them.
        self.assertEqual((self.tree / 'kept.txt').read_text(), 'changed\n')
        self.assertEqual(
            fake_repo.git(self.tree, 'diff', '--cached', '--name-only'), '')
        resume.remove_tree(self.repository, self.tree)
        self.assertFalse(self.tree.parent.exists())
        resume.restore(self.root, self.repository, found.commit, self.branch,
                       self.tree)
        self.assertEqual(fake_repo.git(self.tree, 'branch', '--show-current'),
                         self.branch)
        self.assertEqual(fake_repo.git(self.tree, 'rev-parse', 'HEAD'), head)
        self.assertEqual((self.tree / 'kept.txt').read_text(), 'changed\n')
        self.assertFalse((self.tree / 'gone.txt').exists())
        self.assertEqual(
            (self.tree / 'notes' / 'checkpoint_solve.md').read_text(),
            'Next.\n')
        self.assertFalse((self.tree / 'big.csv').exists())
        # Uncommitted, as the run left them.
        self.assertEqual(
            sorted(
                delivery.Repository(self.tree,
                                    fake_repo.git_runner).changed_paths()),
            ['gone.txt', 'kept.txt', 'new.lean'])
        resume.delete(self.repository, found.ref)
        self.assertEqual(
            fake_repo.git(self.root, 'for-each-ref', resume.REF_PREFIX), '')


class ParagraphTest(unittest.TestCase):
    """The head of a resumed run's task."""

    def test_a_resumed_session_and_a_fresh_one_are_told_apart(self):
        talk = resume.paragraph(['r1', 'r2'], 'the agent exited with code 1',
                                True, 'notes/checkpoint_solve.md')
        self.assertTrue(talk.startswith('The run r2 of this task stopped'))
        self.assertIn('It resumed r1, which stopped too.', talk)
        self.assertIn('resumes that run\'s session', talk)
        self.assertIn('`notes/checkpoint_solve.md`', talk)
        fresh = resume.paragraph(['r1'], 'it stopped', False, None)
        self.assertIn('work out from them where it stood', fresh)
        self.assertNotIn('checkpoint', fresh)


class ProverAgent:
    """A Prover that stops after it left a file, or ends.

    Attributes:
        calls: The command line and the task of each run.
    """

    def __init__(self, *codes: int):
        self.codes = list(codes)
        self.calls = []

    def __call__(self, argv, cwd, env, stdin):
        del stdin  # Unused.
        task = (cwd / env[run_record.RUN_DIR_ENV] / 'prompt.md').read_text()
        self.calls.append({'argv': list(argv), 'task': task})
        (cwd / 'Partial.lean').write_text(f'-- run {len(self.calls)}\n')
        return self.codes.pop(0)


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class RunInTreeTest(fake_repo.TestCase):
    """A Prover in the repository's own work tree, interrupted and
    resumed."""

    def setUp(self):
        super().setUp()
        fake_repo.report_as_claude_code(self.root)
        table_file = self.root / 'agents' / 'backends.json'
        table = json.loads(table_file.read_text())
        table['backends']['fake']['resume'] = ['--resume', '{session}']
        table_file.write_text(json.dumps(table))
        fake_repo.init_git(self.root)
        fake_repo.git(self.root, 'switch', '-q', '-c', 'agent/calibration-1')
        self.repository = delivery.Repository(self.root, fake_repo.git_runner)

    def run_prover(self, agent, unit='calibration:toy'):
        """Runs a Prover of a unit, as a pipeline would."""
        context = pipeline.make_context(self.root,
                                        None,
                                        False,
                                        environ=fake_repo.ENVIRON,
                                        executor=fake_repo.reporting(agent),
                                        log=lambda line: None)
        return resume.run_in_tree(
            context, self.repository, pipeline.PROVER_ROLE, unit, 'Prove it.',
            lambda text, session: pipeline.run_role(
                context, pipeline.PROVER_ROLE, text, session=session))

    def test_an_interrupted_prover_is_resumed_in_its_session(self):
        agent = ProverAgent(1, 0)
        first = self.run_prover(agent)
        found = resume.find_in_tree(self.root, self.repository,
                                    pipeline.PROVER_ROLE)
        self.assertEqual(found.runs, (first.run_id,))
        self.assertEqual(found.changes, ('Partial.lean',))
        self.assertEqual(
            resume.leftovers(self.root, self.repository, pipeline.PROVER_ROLE,
                             'calibration:'), ('Partial.lean',))
        self.assertEqual(
            resume.leftovers(self.root, self.repository, pipeline.PROVER_ROLE,
                             'repair:'), ())
        second = self.run_prover(agent)
        argv = agent.calls[1]['argv']
        self.assertEqual(argv[argv.index('--resume') + 1],
                         f'session-{first.run_id[-4:]}')
        self.assertTrue(agent.calls[1]['task'].split('# Task\n\n')
                        [1].startswith(f'The run {first.run_id} of this task'))
        self.assertIn('Prove it.', agent.calls[1]['task'])
        self.assertIsNone(
            resume.find_in_tree(self.root, self.repository,
                                pipeline.PROVER_ROLE))
        self.assertEqual(resume.with_resumed(self.root, [second.run_id]),
                         [first.run_id, second.run_id])

    def test_another_unit_or_another_change_is_not_resumed(self):
        agent = ProverAgent(1, 0, 0)
        self.run_prover(agent)
        self.run_prover(agent, unit='repair:toy')
        self.assertNotIn('--resume', agent.calls[1]['argv'])
        (self.root / 'other.txt').write_text('mine\n')
        self.run_prover(agent)
        self.assertNotIn('--resume', agent.calls[2]['argv'])

    def test_a_run_resumed_twice_is_not_resumed_again(self):
        agent = ProverAgent(1, 1, 1, 1, 0)
        for _ in range(5):
            self.run_prover(agent)
        # The fourth starts afresh, and the fifth resumes the fourth.
        self.assertEqual(['--resume' in call['argv'] for call in agent.calls],
                         [False, True, True, False, True])

    def test_a_commit_of_the_pipeline_carries_the_record_forward(self):
        agent = ProverAgent(1, 0)
        self.run_prover(agent)
        before = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        fake_repo.git(self.root, 'commit', '-q', '--allow-empty', '-m',
                      'Record the runs.')
        self.assertIsNone(
            resume.find_in_tree(self.root, self.repository,
                                pipeline.PROVER_ROLE))
        resume.carry_forward(self.root, before,
                             fake_repo.git(self.root, 'rev-parse', 'HEAD'))
        self.run_prover(agent)
        self.assertIn('--resume', agent.calls[1]['argv'])


class CloseLeftTest(fake_repo.TestCase):
    """A run that a stopped command left behind."""

    def test_a_run_left_running_is_closed_as_failed(self):
        folder = self.root / 'runs' / 'r1'
        folder.mkdir(parents=True)
        (folder / 'run.json').write_text(
            json.dumps({
                'run_id': 'r1',
                'status': 'running',
                'role': 'solver',
                'backend': 'fake',
                'model': None,
                'protocol': None,
                'endpoint': None,
                'headless': True,
                'permission': 'auto',
                'base_commit': None,
                'started': '2026-12-12T10:00:00+00:00'
            }))
        (folder / 'events.jsonl').write_text(
            json.dumps({
                'type': 'system',
                'subtype': 'init',
                'session_id': 's-1',
                'model': 'm'
            }) + '\n')
        record = resume.close_left(self.root, 'r1', 'claude-stream-json', {})
        self.assertEqual(record.status, 'running')
        self.assertEqual(resume.how_it_ended(self.root, record),
                         'the command that started it stopped while it ran')
        stored = json.loads((folder / 'run.json').read_text())
        self.assertEqual(stored['status'], 'failed')
        self.assertEqual(stored['reported_model'], 'm')
        self.assertEqual(resume.session(self.root, 'r1', 'claude-stream-json'),
                         's-1')
        self.assertIsNone(resume.session(self.root, 'r1', None))
        with mock.patch.object(pipeline, 'read_json', return_value={}):
            self.assertIsNone(resume.close_left(self.root, 'r1', None, {}))


if __name__ == '__main__':
    unittest.main()
