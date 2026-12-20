"""Runs the tools of TeX on a source that an agent wrote.

TeX runs without the shell (``TEX``), may read and write no file outside
its directory and the TeX installation, and gets an environment of its own:
the search path, an empty home directory, so that no file of the user's
configures it, and a fixed clock (``Scratch``). ``writeup_build`` builds the
PDF of a paper this way, and ``writeup_web`` its web text.
"""

from collections.abc import Callable, Mapping, Sequence
import dataclasses
import os
import pathlib
import signal
import subprocess

# How TeX runs: it asks nothing, stops at the first error, starts no
# program.
TEX = ('-interaction=nonstopmode', '-halt-on-error', '-no-shell-escape')
# How long one build may take, in seconds.
TIMEOUT = 600
# The lines of TeX's output that a failed build reports.
MOST_LINES = 40
KEPT_ENV = ('PATH', 'TMPDIR', 'LANG')

# A runner executes argv in a directory with an environment and returns
# (exit code, output).
Runner = Callable[[Sequence[str], pathlib.Path, Mapping[str, str]], tuple[int,
                                                                          str]]


class BuildError(RuntimeError):
    """A paper could not be built, or its PDF does not pass the check."""


def run_subprocess(argv: Sequence[str], cwd: pathlib.Path,
                   env: Mapping[str, str]) -> tuple[int, str]:
    """Runs a tool of the build and returns its exit code and its output.

    The tool runs in a process group of its own, which goes as a whole
    when the time is up: TeX in a loop does not outlive its build.
    """
    try:
        # pylint: disable-next=consider-using-with
        process = subprocess.Popen(list(argv),
                                   cwd=cwd,
                                   env=dict(env),
                                   stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT,
                                   stdin=subprocess.DEVNULL,
                                   start_new_session=True)
    except FileNotFoundError:
        return 127, f'{argv[0]}: not found'
    try:
        output, _ = process.communicate(timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.communicate()
        return 124, f'{argv[0]}: no end after {TIMEOUT} seconds'
    return process.returncode, output.decode('utf-8', errors='replace')


def _environment(environ: Mapping[str, str],
                 home: pathlib.Path) -> dict[str, str]:
    """The environment of a build (module docstring)."""
    env = {key: environ[key] for key in KEPT_ENV if key in environ}
    return {
        **env, 'HOME': str(home),
        'openin_any': 'p',
        'openout_any': 'p',
        'SOURCE_DATE_EPOCH': '0',
        'FORCE_SOURCE_DATE': '1'
    }


def _errors(output: str) -> str:
    """The lines of TeX's output that say what failed: each error with the
    lines after it, or the end of the output if TeX named none."""
    lines = output.splitlines()
    kept: list[str] = []
    for index, line in enumerate(lines):
        if line.startswith('!'):
            kept += lines[index:index + 4]
    return '\n'.join((kept or lines[-MOST_LINES:])[:MOST_LINES])


@dataclasses.dataclass(frozen=True)
class Scratch:
    """A directory of one build, with the home directory and the
    environment that its tools get."""
    top: pathlib.Path
    work: pathlib.Path
    env: dict[str, str]
    runner: Runner

    @classmethod
    def make(cls, top: str, runner: Runner,
             environ: Mapping[str, str] | None) -> 'Scratch':
        """Makes the directories of a build inside ``top``."""
        environ = os.environ if environ is None else environ
        work = pathlib.Path(top) / 'work'
        home = pathlib.Path(top) / 'home'
        work.mkdir()
        home.mkdir()
        return cls(pathlib.Path(top), work, _environment(environ, home), runner)

    def run(self, tool: str, *arguments: str, fails_from: int = 1) -> None:
        """Runs a tool on the source.

        Raises:
            BuildError: If its exit code is ``fails_from`` or more.
        """
        code, output = self.runner([tool, *arguments], self.work, self.env)
        if code >= fails_from:
            raise BuildError(f'{tool} ended with exit code {code}:\n' +
                             _errors(output).replace(str(self.top), '<build>'))
