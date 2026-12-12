"""Tests for loopgt.pipelines.lean_cache: the build of fresh work trees."""

import fcntl
import json
import os
import pathlib
import shutil
import tempfile
import time
import unittest

from loopgt.pipelines import delivery
from loopgt.pipelines import lean_cache
from tests import fake_repo


class FakeLake:
    """Plays ``lake build``: writes an output file per module, with the
    commit of its tree, and keeps what each build found already built."""

    def __init__(self, code: int = 0):
        self.code = code
        self.calls: list[dict] = []

    def __call__(self, argv, cwd, output):
        build = cwd / '.lake' / 'build'
        self.calls.append({
            'argv': list(argv),
            'cwd': cwd,
            'found': sorted(path.name for path in build.glob('*.olean'))
        })
        output.write('built\n')
        if self.code == 0:
            build.mkdir(parents=True, exist_ok=True)
            commit = fake_repo.git(cwd, 'rev-parse', 'HEAD')
            for module in argv[2:]:
                (build / f'{module}.olean').write_text(commit)
        return self.code


@unittest.skipUnless(shutil.which('git'), 'git is not installed')
class LeanCacheTest(unittest.TestCase):
    """A build made once at origin/main and cloned into each tree."""

    def setUp(self):
        super().setUp()
        # pylint: disable-next=consider-using-with
        temp_dir = tempfile.TemporaryDirectory()
        self.addCleanup(temp_dir.cleanup)
        self.root = pathlib.Path(temp_dir.name) / 'repo'
        (self.root / 'lean' / 'Toy').mkdir(parents=True)
        (self.root / 'lean' / 'Toy.lean').write_text('-- toy\n')
        (self.root / 'lean' / 'Toy' / 'Basic.lean').write_text('-- basic\n')
        (self.root / 'lakefile.toml').write_text('name = "Toy"\n')
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v4\n')
        (self.root /
         'lake-manifest.json').write_text(json.dumps({'packages': []}) + '\n')
        (self.root / '.gitignore').write_text('.lake/\n')
        (self.root / '.lake' / 'packages').mkdir(parents=True)
        fake_repo.git(self.root, 'init', '-q', '-b', 'main')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'base')
        self.publish()
        self.repository = delivery.Repository(self.root, fake_repo.git_runner)
        self.lake = FakeLake()
        self.trees = pathlib.Path(temp_dir.name) / 'trees'

    def publish(self) -> str:
        """Makes HEAD the commit of origin/main, and returns it."""
        commit = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        fake_repo.git(self.root, 'update-ref', 'refs/remotes/origin/main',
                      commit)
        return commit

    def tree(self, name: str) -> pathlib.Path:
        """Adds a fresh work tree at HEAD and gets it ready."""
        tree = self.trees / name
        self.repository.git('worktree', 'add', '--detach', str(tree), 'HEAD')
        lean_cache.prepare(self.root, self.repository, tree, self.lake)
        return tree

    def cache(self) -> pathlib.Path:
        """Where the build is kept."""
        return self.root / '.git' / 'loopgt' / 'lean-build'

    def kept(self, commit: str) -> pathlib.Path:
        """Where the build for a commit is kept."""
        return self.cache() / lean_cache.inputs_key(self.repository, commit)

    def test_one_build_at_origin_main_serves_every_tree(self):
        commit = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        first, second = self.tree('one'), self.tree('two')
        self.assertEqual(len(self.lake.calls), 1)
        call = self.lake.calls[0]
        self.assertEqual(call['argv'], ['lake', 'build', 'Toy', 'Toy.Basic'])
        self.assertNotIn(call['cwd'], (self.root, first, second))
        self.assertFalse(call['cwd'].exists())
        self.assertTrue((self.kept(commit) / 'complete').is_file())
        for tree in (first, second):
            self.assertEqual(
                (tree / '.lake' / 'build' / 'Toy.olean').read_text(), commit)
            self.assertTrue((tree / '.lake' / 'packages').is_symlink())
        # What a run writes into its tree's build stays in that tree.
        (first / '.lake' / 'build' / 'Toy.olean').write_text('forged')
        self.assertEqual(
            (self.kept(commit) / 'build' / 'Toy.olean').read_text(), commit)
        self.assertEqual((second / '.lake' / 'build' / 'Toy.olean').read_text(),
                         commit)

    def test_a_new_commit_builds_from_the_last_build_and_replaces_it(self):
        old = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        self.tree('one')
        (self.root / 'lean' / 'Toy' / 'More.lean').write_text('-- more\n')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'more')
        new = self.publish()
        tree = self.tree('two')
        self.assertEqual(len(self.lake.calls), 2)
        self.assertEqual(self.lake.calls[1]['found'],
                         ['Toy.Basic.olean', 'Toy.olean'])
        self.assertEqual(
            (tree / '.lake' / 'build' / 'Toy.More.olean').read_text(), new)
        self.assertTrue((self.kept(new) / 'complete').is_file())
        self.assertEqual(lean_cache.newest(self.cache()), self.kept(new))
        # A tree may still clone the build before; it goes with the next.
        self.assertTrue(self.kept(old).exists())
        (self.root / 'lean' / 'Toy' / 'Last.lean').write_text('-- last\n')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'last')
        last = self.publish()
        self.tree('three')
        self.assertFalse(self.kept(old).exists())
        self.assertTrue(self.kept(new).exists())
        self.assertEqual(lean_cache.newest(self.cache()), self.kept(last))

    def test_a_commit_that_changes_no_lean_input_needs_no_build(self):
        old = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        self.tree('one')
        (self.root / 'README.md').write_text('Python only.\n')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'readme')
        new = self.publish()
        self.assertEqual(self.kept(old), self.kept(new))
        tree = self.tree('two')
        self.assertEqual(len(self.lake.calls), 1)
        self.assertEqual((tree / '.lake' / 'build' / 'Toy.olean').read_text(),
                         old)

    def test_a_tree_off_origin_main_gets_the_build_of_origin_main(self):
        base = fake_repo.git(self.root, 'rev-parse', 'HEAD')
        (self.root / 'lean' / 'Toy' / 'Agent.lean').write_text('-- agent\n')
        fake_repo.git(self.root, 'add', '-A')
        fake_repo.git(self.root, 'commit', '-q', '-m', 'not on main')
        tree = self.tree('one')
        self.assertEqual(len(self.lake.calls), 1)
        self.assertEqual(self.lake.calls[0]['argv'],
                         ['lake', 'build', 'Toy', 'Toy.Basic'])
        self.assertEqual((tree / '.lake' / 'build' / 'Toy.olean').read_text(),
                         base)
        self.assertFalse(
            (tree / '.lake' / 'build' / 'Toy.Agent.olean').exists())

    def test_without_origin_main_nothing_is_built(self):
        fake_repo.git(self.root, 'update-ref', '-d', 'refs/remotes/origin/main')
        tree = self.tree('one')
        self.assertEqual(self.lake.calls, [])
        self.assertFalse((tree / '.lake' / 'build').exists())
        self.assertTrue((tree / '.lake' / 'packages').is_symlink())

    def test_without_packages_nothing_is_linked_or_built(self):
        shutil.rmtree(self.root / '.lake')
        tree = self.tree('one')
        self.assertEqual(self.lake.calls, [])
        self.assertFalse((tree / '.lake').exists())

    def test_another_toolchain_in_the_work_tree_builds_nothing(self):
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v9\n')
        tree = self.tree('one')
        self.assertEqual(self.lake.calls, [])
        self.assertFalse((tree / '.lake' / 'build').exists())

    def test_packages_not_as_the_commit_wants_build_nothing(self):
        (self.root / 'lake-manifest.json').write_text(
            json.dumps({'packages': [{
                'name': 'pkg',
                'rev': 'abc'
            }]}) + '\n')
        tree = self.tree('one')
        self.assertEqual(self.lake.calls, [])
        self.assertFalse((tree / '.lake' / 'build').exists())

    def test_a_failed_build_is_kept_nowhere_and_tried_again_later(self):
        self.lake.code = 1
        first, second = self.tree('one'), self.tree('two')
        self.assertEqual(len(self.lake.calls), 1)
        for tree in (first, second):
            self.assertFalse((tree / '.lake' / 'build').exists())
        self.assertIsNone(lean_cache.newest(self.cache()))
        an_hour_ago = time.time() - 3601
        for marker in self.cache().glob('*.failed'):
            os.utime(marker, (an_hour_ago, an_hour_ago))
        self.lake.code = 0
        tree = self.tree('three')
        self.assertEqual(len(self.lake.calls), 2)
        self.assertTrue((tree / '.lake' / 'build' / 'Toy.olean').is_file())
        self.assertEqual(list(self.cache().glob('*.failed')), [])

    def test_a_build_that_another_process_makes_is_not_waited_for(self):
        self.cache().mkdir(parents=True)
        with (self.cache() / 'lock').open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            tree = self.tree('one')
        self.assertEqual(self.lake.calls, [])
        self.assertFalse((tree / '.lake' / 'build').exists())
        # Once it is free, the next tree makes the build.
        self.tree('two')
        self.assertEqual(len(self.lake.calls), 1)

    def test_a_tree_that_has_a_build_keeps_it(self):
        self.tree('one')
        tree = self.trees / 'two'
        self.repository.git('worktree', 'add', '--detach', str(tree), 'HEAD')
        (tree / '.lake' / 'build').mkdir(parents=True)
        (tree / '.lake' / 'build' / 'Own.olean').write_text('own')
        self.assertFalse(lean_cache.seed(self.repository, tree))
        self.assertEqual(
            sorted(path.name for path in (tree / '.lake' / 'build').iterdir()),
            ['Own.olean'])


if __name__ == '__main__':
    unittest.main()
