"""What Solvers report of their attempts: reported, never verified.

A Solver ends its run with lines that say how it went
(``agents/prompts/solver.md``)::

    METHOD: <how it went about it>
    OBSTACLE: <what stopped it, and what to try next>
    CANDIDATE: <an instance that it could not settle, with its numbers>
    SEARCHED: <range or family>; <method>; <outcome>

The scheduler of the Solvers keeps these lines with the attempt
(``loopgt.pipelines.solve``), and two pipelines keep them in the repository,
as entries of one form, so that whoever works on the challenge next, on any
machine, goes on from them (``loopgt.records.reported``)::

    {"challenge": "<d>@<q>", "side": "upper", "run_id": "<run id>",
     "text": "<the line SEARCHED>", "method": "<the line METHOD>",
     "obstacle": "<the line OBSTACLE>", "candidate": "<the line CANDIDATE>"}

``text`` is '' where the attempt searched nothing. ``method``, ``obstacle``
and ``candidate`` are there only if the run said something; an entry written
before they were kept has none of them.

*   ``auto-solve`` delivers the entries of its runs with a solution, in the
    solution's result: ``results/<claim>/searched.json``, an object whose
    only key ``searched`` holds the list (``path``). The gate takes the file
    only in the pull request that adds that solution, only about its
    challenge and only from runs that its record of runs has
    (``ci/gate/solution_rules.py``). A pull request of failed attempts
    alone is not accepted.
*   ``auto-paper --auto-solve`` keeps them in the record of the paper,
    under ``searched`` (``paper_runs``).

Nobody checks what an entry says: a line says what an agent reports, not
what is true. The site lists the entries of a challenge on its question's
page as reported and not verified. Each is one line of at most ``MAX_TEXT``
characters. An attempt that says ``none`` to all of what it searched, what
stopped it and a candidate leaves no entry (``from_attempts``). A pipeline
takes paths of the machine and credentials out of the lines before it
commits them (``published``), as out of the files of a run.
"""

from collections.abc import Iterable, Mapping, Sequence
import json
import os
import pathlib
import re
from typing import Any

from loopgt.core import challenges
from loopgt.core import domains
from loopgt.core import paths
from loopgt.core import solutions
from loopgt.records import run_files

FILE_NAME = 'searched.json'
KEY = 'searched'
KEYS = ('challenge', 'side', 'run_id', 'text')
# The keys that an entry has only if the run said something (module
# docstring).
OPTIONAL_KEYS = ('method', 'obstacle', 'candidate')
# An obstacle says what the next attempt should try, and a candidate gives
# its numbers: both need room.
MAX_TEXT = 2000
# What a Solver writes where it has nothing to say, with or without a period.
NOTHING = 'none'

_RUN_ID = re.compile(r'\d{8}T\d{6}Z-[a-z][a-z_]*-[a-z0-9][a-z0-9-]*-[0-9a-f]+')


class SearchedError(ValueError):
    """A record of what was searched cannot be read."""


def path(claim: str) -> str:
    """Returns the record of a solution's result, from the root."""
    return f'{paths.RESULTS_DIR}/{claim}/{FILE_NAME}'


def is_record(found: str) -> bool:
    """Whether a path, from the root, is the record of a result."""
    parts = found.split('/')
    return (len(parts) == 3 and parts[0] == paths.RESULTS_DIR and
            parts[2] == FILE_NAME)


def is_challenge(name: Any) -> bool:
    """Whether a value names a challenge, ``<domain>@<question>``."""
    if not isinstance(name, str):
        return False
    domain, at, question = name.partition('@')
    return bool(at) and domains.is_valid_name(
        domain) and challenges.is_valid_question(question)


def is_nothing(text: str) -> bool:
    """Whether a line says nothing, such as that nothing was searched."""
    return text.strip().rstrip('.').strip().lower() in ('', NOTHING)


def one_line(text: str) -> str:
    """A text on one line and cut to ``MAX_TEXT``; '' if it says nothing."""
    return '' if is_nothing(text) else ' '.join(text.split())[:MAX_TEXT]


def entry(challenge: str, side: str, run_id: str, text: str,
          **said: str) -> dict:
    """Returns an entry.

    Args:
        challenge: The challenge, ``<domain>@<question>``.
        side: The direction.
        run_id: The run.
        text: What it searched without success.
        **said: What it said under each of ``OPTIONAL_KEYS``; one that says
            nothing is left out.
    """
    found = {
        'challenge': challenge,
        'side': side,
        'run_id': run_id,
        'text': one_line(text),
    }
    for key in OPTIONAL_KEYS:
        line = one_line(said.get(key) or '')
        if line:
            found[key] = line
    return found


def from_attempts(challenge: str, attempts: Iterable[Mapping[str,
                                                             Any]]) -> list:
    """Returns the entries of the attempts that leave something to know.

    Args:
        challenge: The challenge, ``<domain>@<question>``.
        attempts: Attempts of the scheduler (``solve``): each has ``side``,
            ``run_id`` and ``searched``, and ``OPTIONAL_KEYS``, each the
            line without its key.

    Returns:
        One entry per attempt with a run that says what it searched, what
        stopped it or a candidate, in their order.
    """
    found = []
    for attempt in attempts:
        if not attempt.get('run_id'):
            continue
        made = entry(challenge, attempt['side'], attempt['run_id'],
                     attempt.get('searched') or '',
                     **{key: attempt.get(key) or '' for key in OPTIONAL_KEYS})
        if _says_something(made):
            found.append(made)
    return found


def published(root: pathlib.Path, entries: Iterable[Mapping[str, Any]]) -> list:
    """Returns entries as a pipeline commits them: without paths of the
    machine and credentials (``run_files.sanitize``), which the gate
    refuses."""
    return [{
        key:
            one_line(run_files.sanitize(value, root, os.environ))
            if key in ('text', *OPTIONAL_KEYS) else value
        for key, value in found.items()
    }
            for found in entries]


def _says_something(found: Mapping[str, Any]) -> bool:
    """Whether an entry leaves something to know but its method."""
    return any(found.get(key) for key in ('text', 'obstacle', 'candidate'))


def dump(entries: Sequence[Mapping[str, Any]]) -> str:
    """Returns the text of a result's record."""
    return json.dumps({KEY: [dict(found) for found in entries]},
                      indent=2,
                      ensure_ascii=False) + '\n'


def parse(text: str) -> list[dict]:
    """Reads the entries of a result's record.

    Raises:
        SearchedError: If it is not an object whose only key ``searched``
            holds a list of objects.
    """
    try:
        data = json.loads(text)
    except ValueError as error:
        raise SearchedError(f'not JSON: {error}') from error
    found = data.get(KEY) if isinstance(data, dict) else None
    if (not isinstance(data, dict) or set(data) != {KEY} or
            not isinstance(found, list) or
            not all(isinstance(item, dict) for item in found)):
        raise SearchedError(f'must be an object whose only key "{KEY}" holds '
                            'a list of objects')
    return found


def load(file: pathlib.Path) -> tuple[dict, ...]:
    """Returns the entries of a record that has its form; none otherwise."""
    try:
        found = parse(file.read_text(encoding='utf-8'))
    except (OSError, SearchedError):
        return ()
    return () if problems(found) else tuple(found)


def entry_problems(found: Mapping[str, Any]) -> list[str]:
    """Checks the form of one entry (module docstring)."""
    if not set(KEYS) <= set(found) <= {*KEYS, *OPTIONAL_KEYS}:
        return [
            f'its keys must be exactly {list(KEYS)}, and any of '
            f'{list(OPTIONAL_KEYS)}'
        ]
    wrong = []
    if not is_challenge(found['challenge']):
        wrong.append('"challenge" is not a challenge, <domain>@<question>')
    if found['side'] not in solutions.SIDES:
        wrong.append(f'"side" must be one of {list(solutions.SIDES)}')
    if not (isinstance(found['run_id'], str) and
            _RUN_ID.fullmatch(found['run_id'])):
        wrong.append('"run_id" is not the id of a run')
    if found['text'] != '' or not _says_something(found):
        wrong += _text_problems('text', found['text'])
    for key in OPTIONAL_KEYS:
        if key in found:
            wrong += _text_problems(key, found[key])
    return wrong


def _text_problems(key: str, text: Any) -> list[str]:
    """Checks one text of an entry."""
    if (not isinstance(text, str) or is_nothing(text) or '\n' in text or
            len(text) > MAX_TEXT):
        return [
            f'"{key}" is one line of at most {MAX_TEXT} characters, not '
            f'"{NOTHING}"'
        ]
    return [
        problem.replace('<text>: ', '')
        for problem in run_files.text_problems('<text>', text)
    ]


def problems(entries: Sequence[Mapping[str, Any]]) -> list[str]:
    """Checks the form of every entry, and that none appears twice."""
    found = []
    seen = []
    for index, item in enumerate(entries):
        found += [
            f'entry {index + 1}: {problem}' for problem in entry_problems(item)
        ]
        if item in seen:
            found.append(f'entry {index + 1}: appears twice')
        seen.append(item)
    return found
