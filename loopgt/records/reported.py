"""What the repository reports of the attempts on a challenge.

The attempts of a machine are in its ``runs/``, which is not committed. What
Solvers said of them reaches the repository in two places: with a solution,
``results/<claim>/searched.json``, and in the record of a paper
(``loopgt.records.searched``). This module reads both, for the site, which
lists them on the page of the question, and for the scheduler of the
Solvers, which tells them to the next ones (``solve_state.earlier``), also
in a fresh clone that has no run of its own. Reported, never verified.
"""

import json
import pathlib

from loopgt.core import paths
from loopgt.records import ledger
from loopgt.records import paper_runs
from loopgt.records import searched


def papers(root: pathlib.Path, domain: str) -> tuple[dict, ...]:
    """The records of a model's papers that have their form, newest first."""
    found = []
    for file in sorted((root / paths.DOMAINS_DIR / domain /
                        paper_runs.DIR_NAME).glob('*.json')):
        record = paper_runs.load(file)
        if record and not paper_runs.problems(record):
            found.append(record)
    return tuple(
        sorted(found, key=lambda record: record['recorded'], reverse=True))


def on_challenge(root: pathlib.Path, domain: str,
                 unit: str) -> tuple[dict, ...]:
    """Returns what Solvers reported of their attempts on a challenge.

    Args:
        root: Repository root.
        domain: The challenge's domain.
        unit: The challenge, ``<domain>@<question>``.

    Returns:
        Each entry once (``searched``), with where it is kept: ``result``,
        the solution that brought it, or ``paper``, the branch of the paper
        whose record keeps it; the other is ''.
    """
    found = []
    for file in sorted(
        (root / paths.RESULTS_DIR).glob(f'*/{searched.FILE_NAME}')):
        try:
            record = json.loads(
                (file.parent / ledger.RECORD_NAME).read_text(encoding='utf-8'))
        except (OSError, ValueError):
            continue
        solves = record.get('solves') if isinstance(record, dict) else None
        if isinstance(solves, dict) and solves.get('challenge') == unit:
            found += [{
                **entry, 'result': file.parent.name,
                'paper': ''
            } for entry in searched.load(file)]
    for record in papers(root, domain):
        found += [{
            **entry, 'result': '',
            'paper': record['branch']
        } for entry in record.get('searched', [])]
    kept, seen = [], set()
    for entry in found:
        key = (entry['run_id'], entry['side'], entry['text'])
        if entry['challenge'] == unit and key not in seen:
            seen.add(key)
            kept.append(entry)
    return tuple(kept)
