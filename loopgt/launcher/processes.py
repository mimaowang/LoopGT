"""Ending what an agent run leaves running in its work tree.

An agent can start a process in the background, such as a numerical search
with a pool of workers, that outlives its run: its parent is gone, and it
keeps the cores busy for the runs after it. When a run in a work tree that
a pipeline made for it ends (``pipeline_tree``), the launcher ends every
process whose working directory is in that tree (``end_left``): first with
``SIGTERM``, then, after ``GRACE`` seconds, with ``SIGKILL``. The launcher's
own process and its ancestors are spared.

A run in the repository's own work tree is left alone: the owner's shells
and editors work there too. So is the tree of a run that an agent started
from inside its own run (``runner.run_subprocess``): the agent around it and
its tools still work there, and its own run ends what is left. A process
that left the tree for another folder is not found.

The working directories come from ``/proc`` on Linux and from ``lsof``
elsewhere; without either, nothing is ended.
"""

from collections.abc import Sequence
import os
import pathlib
import signal
import subprocess
import tempfile
import time

from loopgt.records import run_files

GRACE = 5.0
_TREE_NAME = 'tree'
_POLL = 0.1
_TIMEOUT = 60


def pipeline_tree(path: pathlib.Path) -> bool:
    """Whether a folder is a work tree that a pipeline made for its runs:
    ``tree`` in a folder of the temporary directory whose name starts with
    ``run_files.WORK_TREE_PREFIX``."""
    real = pathlib.Path(os.path.realpath(path))
    temporary = pathlib.Path(os.path.realpath(tempfile.gettempdir()))
    return (real.name == _TREE_NAME and real.parent.parent == temporary and
            real.parent.name.startswith(run_files.WORK_TREE_PREFIX))


def _run(argv: Sequence[str]) -> str:
    """Runs a command and returns what it printed; nothing if it failed."""
    try:
        return subprocess.run(argv,
                              stdin=subprocess.DEVNULL,
                              capture_output=True,
                              text=True,
                              errors='replace',
                              timeout=_TIMEOUT,
                              check=False).stdout
    except (OSError, subprocess.SubprocessError):
        return ''


def _working_directories() -> dict[int, str]:
    """The working directory of each process that can be read."""
    proc = pathlib.Path('/proc')
    if (proc / 'self' / 'stat').exists():
        found = {}
        for entry in proc.iterdir():
            if entry.name.isdigit():
                try:
                    found[int(entry.name)] = os.readlink(entry / 'cwd')
                except OSError:
                    pass
        return found
    found, pid = {}, None
    for line in _run(['lsof', '-w', '-d', 'cwd', '-F', 'pn']).splitlines():
        if line.startswith('p') and line[1:].isdigit():
            pid = int(line[1:])
        elif line.startswith('n') and pid is not None:
            found[pid] = line[1:]
    return found


def _processes() -> dict[int, tuple[int, str]]:
    """The parent and the command name of each process."""
    found = {}
    for line in _run(['ps', '-A', '-o', 'pid=', '-o', 'ppid=', '-o',
                      'comm=']).splitlines():
        fields = line.split(None, 2)
        if len(fields) >= 2 and fields[0].isdigit() and fields[1].isdigit():
            found[int(fields[0])] = (int(fields[1]),
                                     fields[2] if len(fields) > 2 else '')
    return found


def _ancestors(processes: dict[int, tuple[int, str]]) -> set[int]:
    """This process and its ancestors."""
    found, pid = set(), os.getpid()
    while pid > 1 and pid not in found:
        found.add(pid)
        pid = processes.get(pid, (0, ''))[0]
    return found


def _alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    except PermissionError:
        return True
    return True


def _signal(pids: Sequence[int], number: int) -> None:
    for pid in pids:
        try:
            os.kill(pid, number)
        except OSError:
            pass


def _inside(tree: pathlib.Path) -> set[int]:
    """The processes whose working directory is in a folder."""
    real = os.path.realpath(tree)
    return {
        pid for pid, cwd in _working_directories().items()
        if cwd == real or cwd.startswith(real + os.sep)
    }


def end_left(tree: pathlib.Path, grace: float = GRACE) -> list[str]:
    """Ends every process whose working directory is in a pipeline's work
    tree (module docstring).

    Args:
        tree: The run's work tree. Nothing is ended unless it is one that
            a pipeline made (``pipeline_tree``).
        grace: Seconds between ``SIGTERM`` and ``SIGKILL``.

    Returns:
        Each process that was ended, as its id and command name.
    """
    if not pipeline_tree(tree):
        return []
    inside = _inside(tree)
    if not inside:
        return []
    processes = _processes()
    spared = _ancestors(processes)
    found = sorted(pid for pid in inside if pid not in spared)
    _signal(found, signal.SIGTERM)
    deadline = time.monotonic() + grace
    while time.monotonic() < deadline and any(_alive(pid) for pid in found):
        time.sleep(_POLL)
    if any(_alive(pid) for pid in found):
        # Only those still in the tree: an id that ended may be reused.
        still = _inside(tree)
        _signal([pid for pid in found if pid in still], signal.SIGKILL)
    return [f'{pid} {processes.get(pid, (0, "?"))[1]}'.strip() for pid in found]
