"""Which open questions a claim answers, as its reviews say.

A solution answers the question of its challenge, and code decides whether
it settles it (``loopgt.core.settled``). A claim is a theorem of its own, and
whether it answers a question of the register (``questions``) is a judgment:
the question is prose, and a claim of the same name may prove a part of it.
So the Reviewer makes it (``agents/roles/reviewer.md``) and writes it down,
in lines directly before the grade that ends the review, one for each open
question that the theorem answers, or one that names none:

    ANSWERS: <question id> full
    ANSWERS: <question id> part
    ANSWERS: none

``full`` is the question as the register's domain asks it, with nothing left
open; ``part`` is anything less. ``seal_claim`` retires the questions that a
claim answers in full by every review that it keeps, the second review among
them (``in_full``), and the gate takes no other retirement from a seal of a
claim (``ci.gate.retirements``).
"""

import re

from loopgt.records import frontier

PREFIX = 'ANSWERS:'
FULL = 'full'
PART = 'part'
_GRADE_PREFIX = 'SIGNIFICANCE:'
_LINE = re.compile(rf'{PREFIX}\s*`?({frontier.ID.pattern})`?\s+({FULL}|{PART})')


def stated(review: str) -> dict[str, str] | None:
    """Reads which questions a review says that its claim answers.

    Args:
        review: The review's text.

    Returns:
        ``full`` or ``part`` for each question, by its id, in the order of
        the lines; ``part`` for one that several lines name differently. A
        line of another form names no question. None if the review has no
        such line, as those before this form have none.
    """
    lines = [line.strip() for line in review.splitlines() if line.strip()]
    if len(lines) < 2 or not lines[-2].startswith(_GRADE_PREFIX):
        return None
    end = start = len(lines) - 2
    while start > 0 and lines[start - 1].startswith(PREFIX):
        start -= 1
    if start == end:
        return None
    found = {}
    for line in lines[start:end]:
        match = _LINE.fullmatch(line)
        if match:
            question, how = match.groups()
            found[question] = how if found.get(question, how) == how else PART
    return found


def in_full(reviews: list[str]) -> list[str]:
    """Returns the questions that a claim answers in full by each of its
    reviews.

    Args:
        reviews: The texts of its review and, if it has one, of its second
            review.

    Returns:
        The questions' ids, in the order of the first review. None without
        a review, and none if one of them does not say.
    """
    said = [stated(review) or {} for review in reviews]
    return [
        question for question in (said[0] if said else {}) if all(
            found.get(question) == FULL for found in said)
    ]
