"""A claim that a survey's review describes, for a round of research.

The review of a survey drops a new question that an argument answers
(``survey_review``): the question is not open, so it gets no number and the
Researcher, who starts from the open questions, never sees it. The answer may
still be a result that no source has. With ``auto-research --lead <question>``
the operator asks for that claim: the Researcher's task names the question and
the review's section on it, and the round takes that answer as its one
candidate (``agents/prompts/research_loop.md``, "An answer from the survey's
review").

A lead says only which new claim to develop. On a branch that already holds a
claim the round goes on with that claim, so the same command also runs the
later rounds, and again after a usage limit (``limit_wait``). The review is a
sketch by one agent that nobody checked, so the claim is searched, refuted and
reviewed like any other.
"""

import dataclasses
import pathlib

from loopgt.pipelines import claim_review
from loopgt.pipelines import pipeline
from loopgt.pipelines import survey_review
from loopgt.records import frontier

# The section of agents/prompts/research_loop.md for this round.
_ROUND = "An answer from the survey's review"


@dataclasses.dataclass(frozen=True)
class Lead:
    """The claim that the operator asks for.

    Attributes:
        question: The id of the question that the review dropped.
        review: The review, from the repository root.
        reason: Why the review dropped it, in its words.
    """
    question: str
    review: str
    reason: str

    def instruction(self) -> str:
        """Returns what the Researcher's task says of the new claim."""
        return (
            'develop one new claim, the one that the operator asks for: the '
            f'answer to the question `{self.question}` that the section '
            f'`{self.question}` of {self.review} describes. Follow "{_ROUND}" '
            'of step 2 in place of choosing among three candidates')

    def quotation(self) -> str:
        """Returns the reason for the drop, as the task quotes it."""
        return ('Why the review dropped the question, word for word: '
                f'"{self.reason}"')


def read(root: pathlib.Path, domain: str, question: str) -> Lead:
    """Reads what the review of a domain's last survey says of a question.

    Args:
        root: Repository root.
        domain: The domain.
        question: The id of a question that the review dropped.

    Returns:
        The lead.

    Raises:
        PipelineError: If the domain has no such review, or the review did
            not drop the question or has no section on it.
    """
    name = frontier.review_path(domain)
    path = root / name
    if not path.is_file():
        raise pipeline.PipelineError(
            f'there is no review of a survey of {domain}, {name}')
    text = path.read_text(encoding='utf-8')
    dropped = survey_review.drops(text)
    if question not in dropped:
        raise pipeline.PipelineError(
            f'{name} does not drop the question `{question}`; it drops: ' +
            (', '.join(dropped) or 'none'))
    if not (claim_review.section(text, f'`{question}`') or '').strip():
        raise pipeline.PipelineError(
            f'{name} has no section "`{question}`" that describes an answer')
    return Lead(question, name, dropped[question])
