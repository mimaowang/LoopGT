"""A trusted build of the repository's Lean modules for fresh work trees.

Every fresh work tree (``seal_solutions.fresh_tree``, ``resume.new_tree``)
shares the Lean packages of the repository's own work tree, and used to
build the repository's own modules from nothing: some 250 of them, minutes
of every core. A tree now starts from a copy of a build that the pipeline
made itself (``prepare``), and ``lake`` rebuilds only what differs from it,
since its traces are digests of each module's source and of what it imports,
not times or paths.

*   **The build** (``refresh``) is made at the commit of ``origin/main``,
    whose Lean files the gate checked, in a work tree of its own where no
    agent runs, from the build before it. It is never the build in the
    repository's own work tree, where agents run. It is kept in the
    repository's git directory, ``<git dir>/loopgt/lean-build/<key>/``,
    outside every work tree, with a file ``complete`` written once the build
    has ended; the newest is kept, and the one before it until the next
    build, since a tree may still be cloning it. Its key is a digest of
    what goes into it at that commit (``INPUTS``): the ``lean/`` folder,
    ``lakefile.toml``, ``lake-manifest.json`` and ``lean-toolchain``, so
    that a commit that changes none of them needs no build. A build that
    fails is not tried again for that key for an hour. It is made only
    where the repository's work tree has the commit's ``lakefile.toml``,
    ``lake-manifest.json`` and ``lean-toolchain`` and the packages are at
    the commits that the manifest names, so that ``lake`` changes nothing
    that the work trees share, and by one process at a time: another finds
    it locked and goes on without.
*   **A tree** gets a copy-on-write clone of it (``cp -c`` on macOS,
    ``cp --reflink=auto`` elsewhere), so that what a run writes into its
    tree's build stays in that tree.

The build saves time and decides nothing: where there is none, or a step
fails, the tree builds from nothing as before, and every check still builds
the modules of its own tree. It is as safe as the repository's git
directory, which holds it and the ref ``origin/main``: an agent with a shell
could write either. ``lake``'s traces make a build of other sources
harmless, and the checks that count are CI's (``docs/verification.md``).
"""

from collections.abc import Callable, Sequence
import contextlib
import fcntl
import hashlib
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Iterator, TextIO

from loopgt.launcher import processes
from loopgt.pipelines import delivery
from loopgt.pipelines import solve_checks
from loopgt.records import run_files

# Where the build is kept, below the repository's git directory.
CACHE_DIR = 'loopgt/lean-build'
COMPLETE = 'complete'
BUILD_LOG = 'build.log'
TRUSTED = 'origin/main'
_BUILD = '.lake/build'
_PACKAGES = '.lake/packages'
_LOCK = 'lock'
_PART = '.part'
# Marks a key whose build failed, so that it is not tried again soon: a
# failure can pass, a full disk or a stopped command.
_FAILED = '.failed'
_FAILED_FOR = 60 * 60
_MANIFEST = 'lake-manifest.json'
_LAKEFILE = 'lakefile.toml'
_LEAN_DIR = 'lean'
# What goes into the build: the sources, the project, the packages and the
# toolchain.
INPUTS = (_LEAN_DIR, _LAKEFILE, _MANIFEST, 'lean-toolchain')
# What must be the same in the repository's work tree as at the commit, so
# that the build there uses the packages as they are.
_PROJECT = INPUTS[1:]
_KEY_LENGTH = 16
# A build of every module from nothing takes some minutes; one that takes
# more than this is stopped and its work thrown away.
_TIMEOUT = 2 * 60 * 60

# Runs a command in a folder with its output to a file; returns its exit
# code.
Builder = Callable[[Sequence[str], pathlib.Path, TextIO], int]


def _run_lake(argv: Sequence[str], cwd: pathlib.Path, output: TextIO) -> int:
    """Default builder."""
    try:
        return subprocess.run(argv,
                              cwd=cwd,
                              stdin=subprocess.DEVNULL,
                              stdout=output,
                              stderr=subprocess.STDOUT,
                              timeout=_TIMEOUT,
                              check=False).returncode
    except (OSError, subprocess.SubprocessError) as error:
        output.write(f'{error}\n')
        return 1


def cache_dir(repository: delivery.Repository) -> pathlib.Path | None:
    """Returns where the build is kept, or None if git cannot say."""
    try:
        common = repository.git('rev-parse', '--path-format=absolute',
                                '--git-common-dir')
    except delivery.DeliveryError:
        return None
    return pathlib.Path(common) / CACHE_DIR


def newest(cache: pathlib.Path) -> pathlib.Path | None:
    """Returns the folder of the newest complete build, or None."""
    try:
        found = [
            folder for folder in cache.iterdir()
            if not folder.name.endswith(_PART) and
            (folder / COMPLETE).is_file() and (folder / 'build').is_dir()
        ]
    except OSError:
        return None
    return max(found,
               key=lambda folder: (folder / COMPLETE).stat().st_mtime,
               default=None)


def _clone(source: pathlib.Path, target: pathlib.Path) -> bool:
    """Copies a folder as a copy-on-write clone where the file system can;
    returns whether it worked. A copy that failed leaves nothing."""
    argv = (['cp', '-c', '-R']
            if sys.platform == 'darwin' else ['cp', '-R', '--reflink=auto'])
    try:
        done = subprocess.run(
            [*argv, str(source), str(target)],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            check=False)
    except OSError:
        done = None
    if done is not None and done.returncode == 0:
        return True
    shutil.rmtree(target, ignore_errors=True)
    return False


def seed(repository: delivery.Repository, tree: pathlib.Path) -> bool:
    """Gives a work tree a clone of the newest build, if there is one and
    the tree has no build; returns whether it did."""
    cache = cache_dir(repository)
    found = newest(cache) if cache else None
    target = tree / _BUILD
    if found is None or target.exists():
        return False
    target.parent.mkdir(parents=True, exist_ok=True)
    return _clone(found / 'build', target)


def link_packages(root: pathlib.Path, tree: pathlib.Path) -> bool:
    """Shares the Lean packages of the repository with a work tree; returns
    whether the repository has any."""
    packages = root / _PACKAGES
    if not packages.is_dir():
        return False
    link = tree / _PACKAGES
    link.parent.mkdir(parents=True, exist_ok=True)
    if not link.exists():
        link.symlink_to(packages, target_is_directory=True)
    return True


def _modules(repository: delivery.Repository, commit: str) -> list[str]:
    """The Lean modules of the repository at a commit."""
    files = repository.git('ls-tree', '-r', '--name-only', commit, '--',
                           _LEAN_DIR).splitlines()
    return [
        path[len(_LEAN_DIR) + 1:-len('.lean')].replace('/', '.')
        for path in files
        if path.endswith('.lean')
    ]


def _packages_ready(root: pathlib.Path, repository: delivery.Repository,
                    commit: str) -> bool:
    """Whether the shared Lean packages are what the commit wants: its
    project, manifest and toolchain are the repository's own, and each
    package is at its commit, so that ``lake`` leaves them alone."""
    for name in _PROJECT:
        try:
            wanted = repository.git('show', f'{commit}:{name}')
            have = (root / name).read_text(encoding='utf-8')
        except (delivery.DeliveryError, OSError):
            return False
        if wanted.strip() != have.strip():
            return False
    return not solve_checks.packages_problems(root, delivery.run_subprocess)


def _failed_lately(marker: pathlib.Path) -> bool:
    """Whether a build failed less than ``_FAILED_FOR`` seconds ago."""
    try:
        return time.time() - marker.stat().st_mtime < _FAILED_FOR
    except OSError:
        return False


@contextlib.contextmanager
def _locked(cache: pathlib.Path) -> Iterator[bool]:
    """Holds the lock of the build, if no other process does; yields
    whether it holds it."""
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / _LOCK).open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            yield False
            return
        try:
            yield True
        finally:
            fcntl.flock(lock, fcntl.LOCK_UN)


def _trusted_commit(root: pathlib.Path,
                    repository: delivery.Repository) -> str | None:
    """The commit to build at, or None where there is nothing to build: no
    ``origin/main``, no Lean project, no Lean packages."""
    if not (root / _LAKEFILE).is_file() or not (root / _PACKAGES).is_dir():
        return None
    try:
        return repository.git('rev-parse', '--verify', '-q',
                              f'{TRUSTED}^{{commit}}')
    except delivery.DeliveryError:
        return None


def inputs_key(repository: delivery.Repository, commit: str) -> str:
    """Names the build of a commit by what goes into it (``INPUTS``), so
    that a commit that changes none of it shares the build of the commit
    before."""
    listed = repository.git('ls-tree', commit, '--', *INPUTS)
    return hashlib.sha256(listed.encode()).hexdigest()[:_KEY_LENGTH]


def refresh(root: pathlib.Path,
            repository: delivery.Repository,
            builder: Builder = _run_lake) -> pathlib.Path | None:
    """Makes the build for the commit of ``origin/main`` if there is none
    yet (module docstring).

    Args:
        root: Repository root.
        repository: The repository.
        builder: Runs ``lake``.

    Returns:
        The folder of the build for that commit, or None if there is none:
        nothing to build, the packages are not ready, another process holds
        the lock, or a step failed.
    """
    commit = _trusted_commit(root, repository)
    cache = cache_dir(repository) if commit else None
    if not commit or cache is None:
        return None
    try:
        key = inputs_key(repository, commit)
    except delivery.DeliveryError:
        return None
    folder = cache / key
    if (folder / COMPLETE).is_file():
        return folder
    if _failed_lately(cache / f'{key}{_FAILED}') or not _packages_ready(
            root, repository, commit):
        return None
    with _locked(cache) as held:
        if not held:
            return None
        if (folder / COMPLETE).is_file():
            return folder
        return _build(root, repository, (commit, key), cache, builder)


def _keep(tree: pathlib.Path, cache: pathlib.Path, commit: str,
          key: str) -> pathlib.Path | None:
    """Keeps a tree's build under its key as the newest, and deletes the
    builds before the one it replaces."""
    part = cache / f'{key}{_PART}'
    part.mkdir()
    try:
        os.replace(tree / _BUILD, part / 'build')
    except OSError:
        if not _clone(tree / _BUILD, part / 'build'):
            return None
    (part / COMPLETE).write_text(commit + '\n', encoding='utf-8')
    # A tree may still be cloning the build before this one, so it goes with
    # the next build.
    keep = {key, getattr(newest(cache), 'name', key)}
    os.replace(part, cache / key)
    for other in cache.iterdir():
        if other.is_dir() and other.name not in keep:
            shutil.rmtree(other, ignore_errors=True)
        elif other.name.endswith(_FAILED):
            other.unlink(missing_ok=True)
    return cache / key


def _build(root: pathlib.Path, repository: delivery.Repository, at: tuple[str,
                                                                          str],
           cache: pathlib.Path, builder: Builder) -> pathlib.Path | None:
    """Builds every module at a commit, named by its key, in a work tree of
    its own, from the newest build, and keeps the result (``_keep``)."""
    commit, key = at
    for folder in cache.glob(f'*{_PART}'):
        shutil.rmtree(folder, ignore_errors=True)
    parent = pathlib.Path(tempfile.mkdtemp(prefix=run_files.WORK_TREE_PREFIX))
    tree = parent / 'tree'
    print(f'building the Lean modules at {commit[:12]} for fresh work trees',
          file=sys.stderr,
          flush=True)
    try:
        repository.git('worktree', 'add', '--detach', str(tree), commit)
        link_packages(root, tree)
        seed(repository, tree)
        with (cache / BUILD_LOG).open('w', encoding='utf-8') as output:
            code = builder(['lake', 'build', *_modules(repository, commit)],
                           tree, output)
        if code == 0:
            return _keep(tree, cache, commit, key)
        (cache / f'{key}{_FAILED}').touch()
        print(
            f'the Lean build at {commit[:12]} failed; fresh work trees build '
            f'from nothing ({cache / BUILD_LOG})',
            file=sys.stderr,
            flush=True)
        return None
    except (delivery.DeliveryError, OSError) as error:
        print(f'the Lean build at {commit[:12]} was not kept: {error}',
              file=sys.stderr,
              flush=True)
        return None
    finally:
        # What a stopped ``lake`` left running, such as its workers.
        processes.end_left(tree)
        if tree.exists():
            try:
                repository.git('worktree', 'remove', '--force', str(tree))
            except delivery.DeliveryError:
                pass
        shutil.rmtree(parent, ignore_errors=True)


def prepare(root: pathlib.Path,
            repository: delivery.Repository,
            tree: pathlib.Path,
            builder: Builder = _run_lake) -> None:
    """Gets a fresh work tree ready for Lean: shares the packages, makes the
    build if it is due, and gives the tree a clone of it."""
    if link_packages(root, tree):
        refresh(root, repository, builder)
        seed(repository, tree)
