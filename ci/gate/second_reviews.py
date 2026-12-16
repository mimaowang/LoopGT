"""The second review of a claim, as the result review checks it.

A claim graded ``SUBSTANTIVE`` is sealed only after a second review by
another model (``docs/review_modes.md``, "Second review"), kept as
``results/<id>/review_second.md`` with the published record of its run. A
record that a pull request raises to ``approved`` needs one that approves
with that grade (``problems``; ``review_gate``, rule 3). A seal that retires
the questions that the claim answers rests on what it says, whatever its
grade (``run_problems``; ``retirements``).
"""

from collections.abc import Callable
import pathlib

from loopgt.core import freeze
from loopgt.core import paths
from loopgt.core import seal
from loopgt.records import ledger
from loopgt.records import run_files
from loopgt.records import unit_runs
from ci.gate import seal_checks


def problems(root: pathlib.Path, result_id: str, unit_name: str,
             entry: dict) -> list[str]:
    """Checks the second review of a claim raised to ``approved``.

    Args:
        root: The pull request's tree.
        result_id: The result.
        unit_name: Its claim unit, ``<domain>:<claim>``.
        entry: The claim's seal in ``sealed.lock``.

    Returns:
        One message per problem.
    """
    name = f'{paths.RESULTS_DIR}/{result_id}/{ledger.SECOND_REVIEW_NAME}'
    where = f'{result_id}: the status "approved"'
    path = root / name
    if not path.is_file():
        return [
            f'{where} needs a second review by another model, {name} '
            '(docs/review_modes.md, "Second review")'
        ]
    found = []
    if (seal.verdict(path) != seal.APPROVE or
            ledger.significance(path) != ledger.SUBSTANTIVE):
        found.append(f'{where} needs {name} to end with "SIGNIFICANCE: '
                     f'{ledger.SUBSTANTIVE}" and "VERDICT: {seal.APPROVE}" '
                     f'(found: {ledger.significance(path)}, '
                     f'{seal.verdict(path)})')
    return found + [
        f'{where}: {problem}'
        for problem in run_problems(root, result_id, unit_name, entry)
    ]


def run_problems(root: pathlib.Path, result_id: str, unit_name: str,
                 entry: dict) -> list[str]:
    """Checks that a published run of another model left the second review,
    of the content that the claim's seal holds.

    Args:
        root: The pull request's tree, which has the second review.
        result_id: The result.
        unit_name: Its claim unit, ``<domain>:<claim>``.
        entry: The claim's seal in ``sealed.lock``.

    Returns:
        One message per problem.
    """
    name = f'{paths.RESULTS_DIR}/{result_id}/{ledger.SECOND_REVIEW_NAME}'
    first_id = str(_mapping(entry, 'review').get('run_id'))
    reader = seal_checks.published_reader(root, unit_name)
    digest = freeze.digest(root / name)
    left = _second_run(root, result_id, reader, first_id, digest)
    if left is None:
        return [
            'no run published in '
            f'{run_files.directory(f"{paths.RESULTS_DIR}/{result_id}")}/ left '
            f'{name}; the second review comes with the published record of '
            'its run'
        ]
    run_id, run = left
    found = [
        f'second review: {problem}' for problem in seal.content_review_problems(
            root, seal.parse_unit(unit_name), run_id, run,
            _mapping(entry, 'files'), _mapping(entry, 'imports'), digest)
    ]
    first = reader(first_id) or _mapping(entry, 'review')
    if unit_runs.same_model(first, run.get('backend'), unit_runs.model_of(run)):
        found.append(
            f'the second review run {run_id} ran on {run.get("backend")} with '
            f'{unit_runs.model_of(run)}, and the review run {first_id} on '
            f'{first.get("backend")} with {unit_runs.model_of(first)}: a '
            'second review is by another model')
    return found


def _mapping(entry: dict, key: str) -> dict:
    """A field of a seal entry that is a mapping, or an empty one."""
    found = entry.get(key)
    return found if isinstance(found, dict) else {}


def _second_run(root: pathlib.Path, result_id: str,
                reader: Callable[[str], dict | None], first_id: str,
                digest: str) -> tuple[str, dict] | None:
    """Finds the published run, other than the seal's review run, that left
    the second review with this digest."""
    for run_id in run_files.published(root, f'{paths.RESULTS_DIR}/{result_id}'):
        record = reader(run_id) if run_id != first_id else None
        if record is not None and record.get('review_sha256') == digest:
            return run_id, record
    return None
