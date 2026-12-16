"""Which open questions a claim answers, as its reviews say.

A solution answers the question of its challenge, and code decides whether
it settles it (``loopgt.core.settled``). A claim is a theorem of its own, and
whether it answers a question of the register (``questions``) is a judgment:
the question is prose, and a claim of the same name may prove a part of it.
So the Reviewer makes it (``agents/roles/reviewer.md``) and writes it down,
in lines directly before the two that end the review, one for each open
question that the theorem answers, or one that names none:

    ANSWERS: <question id> full
    ANSWERS: <question id> part
    ANSWERS: none

``full`` is the question as its section of ``frontier.md`` asks it, with
nothing left open; ``part`` is anything less. A question keeps its id only
while it stays the same question (``agents/prompts/survey.md``), so the id
says which question the Reviewer read.

A claim answers in full what its review says, and for the grade
``SUBSTANTIVE`` what its second review says too, since that claim is sealed
on both (``in_full``). Three places ask this one: ``seal_claim`` retires
those questions, the gate takes no other retirement from the seal of a claim
(``ci.gate.retirements``), and neither the gate nor the survey pipeline lets
an agent retire a question as answered by a claim otherwise
(``unsupported``).
"""

from collections.abc import Mapping
import json
import pathlib
import re

from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import solutions
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import questions

PREFIX = 'ANSWERS:'
FULL = 'full'
PART = 'part'
# The statuses of a sealed or frozen claim that holds.
HOLDS = ('verified', 'approved', 'accepted')
_NONE = re.compile(rf'{PREFIX}\s*(?i:none)\.?')
_LINE = re.compile(
    rf'{PREFIX}\s*`?({frontier.ID.pattern})`?:?\s+((?i:{FULL}|{PART}))\.?')


def _closing_lines(review: str) -> list[str]:
    """The ``ANSWERS:`` lines directly before the grade that ends a review."""
    if ledger.significance_in(review) is None:
        return []
    lines = [line.strip() for line in review.splitlines() if line.strip()]
    end = start = len(lines) - 2
    while start > 0 and lines[start - 1].startswith(PREFIX):
        start -= 1
    return lines[start:end]


def stated(review: str) -> dict[str, str] | None:
    """Reads which questions a review says that its claim answers.

    Args:
        review: The review's text.

    Returns:
        ``full`` or ``part`` for each question, by its id, in the order of
        the lines; ``part`` for one of which the lines say both. A line that
        does not read names no question (``unread``). None if the review
        has no such line.
    """
    lines = _closing_lines(review)
    if not lines:
        return None
    found = {}
    for line in lines:
        match = _LINE.fullmatch(line)
        if match:
            question, how = match[1], match[2].lower()
            found[question] = how if found.get(question, how) == how else PART
    return found


def unread(review: str) -> list[str]:
    """Says why a review does not tell which questions its claim answers, in
    words that follow its name; nothing if it tells."""
    lines = _closing_lines(review)
    if not lines:
        return [f'has no {PREFIX} line directly before its grade']
    return [
        f'has a line that does not read: {line}' for line in lines
        if not _NONE.fullmatch(line) and not _LINE.fullmatch(line)
    ]


def in_full(review: str, second: str | None) -> list[str]:
    """Returns the questions that a claim answers in full, by the reviews
    that its seal rests on.

    Args:
        review: The text of its review.
        second: The text of its second review, or None. It counts for a
            claim that the first one grades ``SUBSTANTIVE``, and that claim
            answers nothing without it; for any other it is one of an
            earlier round, and is not read.

    Returns:
        The questions' ids, in the order of the review.
    """
    first = stated(review) or {}
    if ledger.significance_in(review) == ledger.SUBSTANTIVE:
        other = stated(second or '') or {}
    else:
        other = first
    return [
        question for question, how in first.items()
        if how == FULL and other.get(question) == FULL
    ]


def of_claim(root: pathlib.Path, claim: str) -> list[str]:
    """Returns the questions that a result of the tree answers in full: none
    unless its status says that its claim is sealed and holds."""
    folder = root / paths.RESULTS_DIR / claim
    try:
        record = json.loads((folder / ledger.RECORD_NAME).read_text('utf-8'))
        review = (folder / seal.CLAIM_REVIEW_FILE).read_text('utf-8')
    except (OSError, ValueError):
        return []
    if not isinstance(record, dict) or record.get('status') not in HOLDS:
        return []
    second = folder / ledger.SECOND_REVIEW_NAME
    return in_full(review,
                   second.read_text('utf-8') if second.is_file() else None)


def is_solution(root: pathlib.Path, domain: str, claim: str) -> bool:
    """Whether a claim of a domain is a solution of a challenge."""
    try:
        return solutions.load(root, domain, claim) is not None
    except (OSError, ValueError):
        return False


def newly_answered(before: Mapping[str, dict],
                   after: Mapping[str, dict]) -> dict[str, object]:
    """Returns what a change of a register gives as the answer of each
    question that it marks ``answered``, or gives another answer."""
    return {
        question: record.get('answered_by')
        for question, record in after.items()
        if record.get('status') == questions.ANSWERED and (before.get(
            question) or {}).get('answered_by') != record.get('answered_by')
    }


def unsupported(root: pathlib.Path, domain: str, before: Mapping[str, dict],
                after: Mapping[str, dict]) -> list[str]:
    """Lists the questions that a change of a register answers by a claim
    whose reviews do not say so.

    Args:
        root: The tree of the change.
        domain: The register's domain.
        before: The register before the change.
        after: The register after it.

    Returns:
        One message per question. A solution is not judged here: code says
        what it settles (``loopgt.core.settled``).
    """
    return [
        f'question "{question}" is answered by {claim}, and no sealed claim '
        'of that name that holds has reviews that say so, with '
        f'"{PREFIX} {question} {FULL}" (docs/review_modes.md, "Open questions '
        'that a claim answers")'
        for question, claim in newly_answered(before, after).items()
        if not isinstance(claim, str) or not is_solution(root, domain, claim)
        and question not in of_claim(root, claim)
    ]
