"""Tests for loopgt.launcher.processes: what a run leaves running."""

import os
import pathlib
import shutil
import signal
import subprocess
import tempfile
import time
import unittest
from unittest import mock

from loopgt.launcher import processes
from loopgt.launcher import run_record
from loopgt.launcher import runner
from loopgt.records import run_files

_CAN_READ = (pathlib.Path('/proc/self/cwd').exists() or
             shutil.which('lsof') is not None)


def _end(pid: int) -> None:
    """Ends a process if it is still there."""
    try:
        os.kill(pid, signal.SIGKILL)
    except OSError:
        pass


def _gone(pid: int, wait: float = 5.0) -> bool:
    """Whether a process ended within some seconds."""
    deadline = time.monotonic() + wait
    while time.monotonic() < deadline:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return True
        time.sleep(0.05)
    return False


class PipelineTreeTest(unittest.TestCase):
    """Which folders are a pipeline's work trees."""

    def test_a_tree_in_a_prefixed_folder_of_the_temporary_directory(self):
        base = pathlib.Path(tempfile.gettempdir())
        self.assertTrue(
            processes.pipeline_tree(base / f'{run_files.WORK_TREE_PREFIX}x1' /
                                    'tree'))
        self.assertFalse(
            processes.pipeline_tree(base / f'{run_files.WORK_TREE_PREFIX}x1' /
                                    'other'))
        self.assertFalse(processes.pipeline_tree(base / 'elsewhere' / 'tree'))
        self.assertFalse(processes.pipeline_tree(pathlib.Path.cwd()))


@unittest.skipUnless(_CAN_READ, 'no way to read working directories here')
class EndLeftTest(unittest.TestCase):
    """Processes in a run's tree are ended, others are not."""

    def folder(self, prefix: str) -> pathlib.Path:
        """Makes ``tree`` in a new folder of the temporary directory."""
        parent = pathlib.Path(tempfile.mkdtemp(prefix=prefix))
        self.addCleanup(shutil.rmtree, parent, True)
        tree = parent / 'tree'
        tree.mkdir()
        return tree

    def start(self, cwd: pathlib.Path) -> subprocess.Popen:
        """Starts a long process in its own session, as one that escaped."""
        # pylint: disable-next=consider-using-with
        process = subprocess.Popen(['sleep', '60'],
                                   cwd=cwd,
                                   start_new_session=True)
        self.addCleanup(process.wait)
        self.addCleanup(process.kill)
        return process

    def test_a_process_in_the_tree_is_ended(self):
        tree = self.folder(run_files.WORK_TREE_PREFIX)
        (tree / 'deep').mkdir()
        inside = self.start(tree / 'deep')
        ended = processes.end_left(tree, grace=0.5)
        self.assertEqual([line.split()[0] for line in ended], [str(inside.pid)])
        self.assertIsNotNone(inside.wait(timeout=5))

    def test_a_process_elsewhere_is_left_alone(self):
        tree = self.folder(run_files.WORK_TREE_PREFIX)
        outside = self.start(self.folder('elsewhere-'))
        self.assertEqual(processes.end_left(tree, grace=0.5), [])
        self.assertIsNone(outside.poll())

    def test_a_tree_that_no_pipeline_made_is_left_alone(self):
        tree = self.folder('mine-')
        inside = self.start(tree)
        self.assertEqual(processes.end_left(tree, grace=0.5), [])
        self.assertIsNone(inside.poll())

    def agent(self, tree: pathlib.Path) -> int:
        """Runs an agent that leaves a process behind; returns its id."""
        code = runner.run_subprocess(
            ['sh', '-c', 'sleep 60 > /dev/null 2>&1 & echo $! > pid'], tree,
            {'PATH': os.environ.get('PATH', '')}, None)
        self.assertEqual(code, 0)
        pid = int((tree / 'pid').read_text())
        self.addCleanup(_end, pid)
        return pid

    def test_the_runner_ends_what_the_agent_left_behind(self):
        tree = self.folder(run_files.WORK_TREE_PREFIX)
        environ = {
            name: value
            for name, value in os.environ.items()
            if name != run_record.RUN_DIR_ENV
        }
        with mock.patch.dict(os.environ, environ, clear=True):
            pid = self.agent(tree)
        self.assertTrue(_gone(pid))

    def test_a_run_inside_a_run_leaves_the_tree_to_the_outer_run(self):
        tree = self.folder(run_files.WORK_TREE_PREFIX)
        with mock.patch.dict(os.environ, {run_record.RUN_DIR_ENV: 'runs/x'}):
            pid = self.agent(tree)
        self.assertFalse(_gone(pid, wait=0.3))


if __name__ == '__main__':
    unittest.main()
