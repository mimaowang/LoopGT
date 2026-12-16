"""Open questions that seals retire (``seal_solutions``, ``seal_claim``).

``seal-solutions`` retires each open question that the solutions it seals
settle (``loopgt.core.settled``): the register,
``domains/<d>/questions.json``, marks it ``answered`` by one of them, and its
section leaves ``domains/<d>/frontier.md``
(``loopgt.records.questions.retire``). ``seal-claim`` does the same with the
questions that a claim answers in full, which is its reviews' to say
(``loopgt.records.answers``). A pull request that touches a result leaves the
open questions alone (``review_gate``), but for these two, under the owner's
rules, alone or as a paper's stage of seals:

*   one that changes only solutions that its base has, which is what
    ``seal-solutions`` delivers (``sealed``);
*   one that seals a claim whose review its base has, which is what
    ``seal-claim`` delivers, for the questions that this review says the
    claim answers in full, and its second review too if it has one
    (``reviewed``).

Such a pull request changes the open questions only by retirements: a
question that was open is now answered by a solution of its challenge or by
the claim that the pull request seals, and nothing else of its record
changed; the sections of those questions leave the list, and nothing else of
it changes (``problems``). And in any pull request, a question that it
answers by a solution is one that the sealed solutions of its challenge
settle, and the solution closes its gap (``answer_problems``,
``loopgt.core.settled``).
"""

from collections.abc import Collection, Sequence
import json
import pathlib

from loopgt.core import paths
from loopgt.core import seal
from loopgt.core import settled
from loopgt.core import solutions as solutions_lib
from loopgt.records import answers
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import questions
from ci.gate import locks
from ci.gate import solution_rules
from ci import git

# The domain of each result that a pull request may retire questions with,
# and those questions, by the result's id.
Answers = dict[str, tuple[str, frozenset[str]]]
# The statuses of a claim that holds, as ``seal_claim`` sets them.
_HOLDS = ('verified', 'approved')


def retiring(root: pathlib.Path, base: str, head: str, touched: Collection[str],
             solved: Sequence[str], strict: bool) -> Answers:
    """Returns the results that a pull request may retire questions with:
    ``sealed`` of the solutions among those that it touches, ``solved``, and
    ``reviewed`` of the others."""
    claims = set(touched) - set(solved)
    return {
        **sealed(root, base, head, solved, strict),
        **reviewed(root, base, head, claims, strict)
    }


def sealed(root: pathlib.Path, base: str, head: str, solved: Sequence[str],
           strict: bool) -> Answers:
    """Returns the solutions that a pull request may retire questions with.

    Args:
        root: Any directory inside the repository.
        base: The commit the pull request started from.
        head: The pull request's head commit.
        solved: The solutions that it touches (``solution_rules.check``).
        strict: Whether it gets the strict rules.

    Returns:
        The domain and the question of each solution, by its claim's name:
        under the owner's rules, those of a pull request that changes only
        solutions that its base has; nothing otherwise.
    """
    if strict or not solved or any(
            solution_rules.solution_at(root, base, claim) is None
            for claim in solved):
        return {}
    found = {}
    for claim in solved:
        at_head = solution_rules.solution_at(root, head, claim)
        if at_head is not None:
            found[claim] = (at_head[0],
                            frozenset([str(at_head[1].get('challenge'))]))
    return found


def reviewed(root: pathlib.Path, base: str, head: str, claims: Collection[str],
             strict: bool) -> Answers:
    """Returns the claims that a pull request may retire questions with.

    Args:
        root: Any directory inside the repository.
        base: The commit the pull request started from.
        head: The pull request's head commit.
        claims: The results that it touches and that are no solutions.
        strict: Whether it gets the strict rules.

    Returns:
        Under the owner's rules, the domain of each claim that the pull
        request seals and that holds, and the questions that it answers in
        full: by its review, which the base has, and by its second review,
        if the head has one. A claim that answers none is left out.
    """
    if strict or not claims:
        return {}
    try:
        before, after = (
            locks.lock_at(root, revision).units for revision in (base, head))
    except locks.LockError:
        return {}
    found = {}
    for claim in sorted(claims):
        folder = f'{paths.RESULTS_DIR}/{claim}'
        record = _record(root, head, f'{folder}/{ledger.RECORD_NAME}')
        domain = str(record.get('domain'))
        unit = f'{domain}:{claim}'
        if (unit not in before and unit in after and
                record.get('status') in _HOLDS):
            found[claim] = (domain, _in_full(root, base, head, folder))
    return {claim: entry for claim, entry in found.items() if entry[1]}


def _in_full(root: pathlib.Path, base: str, head: str,
             folder: str) -> frozenset[str]:
    """The questions that a claim answers in full by its review at the base
    and by its second review at the head, if the head has one."""
    reviews = [_text(root, base, f'{folder}/{seal.CLAIM_REVIEW_FILE}')]
    second = f'{folder}/{ledger.SECOND_REVIEW_NAME}'
    if git.show(root, head, second) is not None:
        reviews.append(_text(root, head, second))
    return frozenset(answers.in_full(reviews))


def checked(path: str, results: Answers) -> bool:
    """Whether ``problems`` checks the changes of a path: the open questions
    or the register of a domain of the results."""
    return (frontier.is_frontier(path) or questions.is_register(path)) and (
        path.split('/')[1] in {domain for domain, _ in results.values()})


def problems(root: pathlib.Path, base: str, head: str,
             results: Answers) -> list[str]:
    """Checks that a pull request changes the open questions only to retire
    those that the results it seals answer (module docstring).

    Args:
        root: Any directory inside the repository.
        base: The commit the pull request started from.
        head: The pull request's head commit.
        results: As ``sealed`` and ``reviewed`` return them.

    Returns:
        One message per file that changes otherwise.
    """
    found = []
    for domain in sorted({domain for domain, _ in results.values()}):
        may = {
            result: answered
            for result, (where, answered) in results.items()
            if where == domain
        }
        name = questions.path(domain)
        retired = _retired(
            *(_register(root, revision, name) for revision in (base, head)),
            may)
        if retired is None:
            found.append(
                f'{name}: seals change the open questions only to retire '
                'those that what they seal answers: each question that '
                'changes was open and is answered by a solution of its '
                'challenge, or by a claim that answers it in full as its '
                'reviews say, and nothing else of it changes')
        listed = frontier.path(domain)
        texts = [_text(root, revision, listed) for revision in (base, head)]
        if texts[1] != frontier.without_questions(texts[0], retired or []):
            found.append(
                f'{listed}: seals take out of the list the sections of the '
                'questions they retire, and change nothing else of it')
    return found


def _retired(before: dict[str, dict] | None, after: dict[str, dict] | None,
             may: dict[str, frozenset[str]]) -> list[str] | None:
    """Returns the questions that a register retires as answered by the
    results, each by one that may (``Answers``), or None if it changes
    otherwise."""
    if before is None or after is None or set(after) != set(before):
        return None
    retired = []
    for question, entry in before.items():
        new = after[question]
        if new == entry:
            continue
        claim = new.get('answered_by')
        if (entry.get('status') != questions.OPEN or
                question not in may.get(claim, ()) or new != dict(
                    entry, status=questions.ANSWERED, answered_by=claim)):
            return None
        retired.append(question)
    return retired


def answer_problems(root: pathlib.Path, domain: str, before: dict[str, dict],
                    after: dict[str, dict]) -> list[str]:
    """Checks the questions that a change of a register answers by a
    solution: the solution closes its question's gap (module docstring).

    A question answered by another result, a claim that a review approved,
    is the review's to judge: a seal retires it only if the review says so
    (``reviewed``), and the owner may retire it in a pull request that
    touches no result.

    Args:
        root: A work tree of the change's head.
        domain: The register's domain.
        before: The register before the change.
        after: The register after it.

    Returns:
        One message per such question whose solution does not close its gap.
    """
    found = []
    for question, record in after.items():
        claim = record.get('answered_by')
        if (record.get('status') != questions.ANSWERED or
            (before.get(question) or {}).get('status') == questions.ANSWERED or
                not isinstance(claim, str) or
                not _is_solution(root, domain, claim)):
            continue
        closing = [
            item.closing for item in settled.settled(root, domain, [question])
        ]
        if not closing or claim not in closing[0]:
            found.append(
                f'{questions.path(domain)}: {question} is answered by the '
                f'solution {claim}, which does not close the gap of its '
                'challenge: the sealed solutions do not settle it '
                '(loopgt/core/settled.py)')
    return found


def _is_solution(root: pathlib.Path, domain: str, claim: str) -> bool:
    """Whether a claim of a domain is a solution of a challenge."""
    try:
        return solutions_lib.load(root, domain, claim) is not None
    except (OSError, ValueError):
        return False


def _text(root: pathlib.Path, revision: str, name: str) -> str:
    """Reads a file at a revision, '' if it is absent."""
    return (git.show(root, revision, name) or b'').decode('utf-8', 'replace')


def _record(root: pathlib.Path, revision: str, name: str) -> dict:
    """Reads a result's record at a revision, {} if it does not read."""
    try:
        found = json.loads(_text(root, revision, name))
    except ValueError:
        return {}
    return found if isinstance(found, dict) else {}


def _register(root: pathlib.Path, revision: str,
              name: str) -> dict[str, dict] | None:
    """Reads a register at a revision: {} if it is absent, None if it does
    not read as ``questions`` reads it."""
    text = git.show(root, revision, name)
    if text and git.mode(root, revision, name) not in git.REGULAR:
        return None
    try:
        return questions.parse(text)
    except questions.QuestionsError:
        return None
