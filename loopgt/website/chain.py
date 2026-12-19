"""The chain from a model's questions to its results.

The chain shows what happened to each question: under a question come the
results on it, oldest first, which are the solutions of its challenge and
the claim that answered it. The page of a model has its claims on no listed
question, then the chain of its questions; the list of questions has the chain
of every model. Every list of results has a result in the same form: one row
that says what it did, how it was checked, how it was judged and when
(``head``), with a line of small print under it.

A proof in natural language is not in the chain: no machine checked it, so
it is counted with no claim and no solution, and the page of its question
lists it apart (``informal_view``).
"""

import collections
from collections.abc import Iterable
from collections.abc import Sequence
import dataclasses

from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.website import bounds
from loopgt.website import bounds_bar
from loopgt.website import chain_wording
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import models
from loopgt.website import notation
from loopgt.website import papers
from loopgt.website import results
from loopgt.website import text
from loopgt.website import trust
from loopgt.website import wording

# A longer text on what papers already have of a claim is folded.
_LONG = 200


@dataclasses.dataclass(frozen=True)
class Link:
    """A result on a question.

    Attributes:
        result: The result.
        did: What a solution did to its question: the bound that it moved,
            or how it settled the conjecture. None for the claim that
            answered the question, which has its title.
    """
    result: results.Result
    did: str | None = None


def answers(page: layout.Page) -> dict[str, list[models.Question]]:
    """Returns the questions that each result answered, as the registers
    record them, by the result's id."""
    found = collections.defaultdict(list)
    for model in page.corpus.models:
        for question in model.retired:
            answered = question.record.get('answered_by')
            if isinstance(answered, str):
                found[answered].append(question)
    return found


def _held(page: layout.Page, result: results.Result) -> dict[papers.Paper, str]:
    """Returns what each paper already has of a claim, each part with its
    place."""
    found = collections.defaultdict(list)
    for relation in page.corpus.relations_from(result.result_id):
        if relation.label == wording.CONTAINS:
            found[relation.paper].append(', '.join(
                filter(None, (relation.value, relation.place))))
    return {
        paper: '; '.join(filter(None, parts)) for paper, parts in found.items()
    }


def _checked(result: results.Result) -> markup.Html:
    """Returns the badge of how a result was checked: its trust level once
    the checks of that level passed, and before that, that it is not
    verified yet. A stale result says so beside its level."""
    if not result.is_proved:
        return layout.badge(wording.NOT_VERIFIED, 'amber')
    level = result.record.trust_level
    found = layout.badge(trust.short(level) or level, trust.colour(level))
    if result.stale:
        return markup.join(found, ' ', layout.badge(wording.STALE, 'amber'))
    return found


def _judged(result: results.Result) -> markup.Html:
    """Returns the badge of how a result was judged: the grade of a claim,
    or that a solution needs no review."""
    if result.solution:
        return layout.badge(chain_wording.NO_REVIEW)
    return layout.grade_badge(result)


def head(page: layout.Page,
         result: results.Result,
         title: object = None) -> markup.Html:
    """Returns a result in one row: what it did, how it was checked, how it
    was judged and when.

    Args:
        page: The page.
        result: The result, a claim or a solution. A proof in natural
            language has a row of its own (``informal_view``).
        title: What stands in place of its title, such as what it did to its
            question (``Link``).
    """
    return el('div',
              page.link(title or result.title,
                        layout.result_path(result.result_id),
                        class_='title'),
              el('span',
                 _checked(result),
                 ' ',
                 _judged(result),
                 ' ',
                 layout.time(result.date),
                 class_='aside'),
              class_='row')


def _parts(
    page: layout.Page,
    result: results.Result,
    named: papers.Paper | None = None
) -> tuple[markup.Html | None, markup.Html | None]:
    """Returns what papers already have of a claim: a phrase for the small
    print under it, or where the texts are long the same folded, under the
    names of the papers.

    Args:
        page: The page.
        result: The claim, or a solution, which no paper has a part of.
        named: A paper that the line has just named, which the phrase then
            calls "the paper".

    Returns:
        The phrase and the fold: one of them, or neither if there is nothing
        to say.
    """
    held = _held(page, result) if result.is_claim else {}
    if not held:
        return None, None
    if sum(map(len, held.values())) > _LONG:
        names = ', '.join(paper.label for paper in held)
        rows = [
            el('li', page.paper(paper), ': ', notation.setting(parts))
            for paper, parts in held.items()
        ]
        return None, el('details',
                        el('summary',
                           chain_wording.HELD_IN.format(papers=names)),
                        el('ul', *rows),
                        class_='held')
    return markup.join(*(markup.join(
        wording.THE_PAPER if paper is named else page.paper(paper),
        chain_wording.HELD, ': ' if parts else None, notation.setting(parts))
                         for paper, parts in held.items()),
                       sep=' · '), None


def line(page: layout.Page,
         result: results.Result,
         did: str | None = None) -> markup.Html:
    """Returns a result where its model, and its question if it has one,
    stand above it: its row (``head``) and, under a claim, what papers
    already have of it."""
    phrase, fold = _parts(page, result)
    return markup.join(head(page, result, did),
                       el('p', phrase, class_='note') if phrase else None, fold)


def _solved(page: layout.Page, result: results.Result) -> markup.Html | None:
    """Returns a solution in a list of results: its question, with what it did
    to it under it; None if no question has it, as before its checks."""
    question = bounds_bar.question_of(page, result.result_id)
    if question is None:
        return None
    did = bounds.moves(question.challenge)[result.result_id]
    return markup.join(
        head(page, result, _titled(page, question)),
        el('p',
           el('strong', did),
           wording.ON_ITS_MODEL,
           page.home_of(result.record.domain),
           class_='note'))


def _titled(page: layout.Page, question: models.Question) -> markup.Html:
    """Returns the title of a question after its number."""
    return markup.join(f'{question.label} · ' if question.label else None,
                       page.inline(question.title))


def entry(page: layout.Page, result: results.Result) -> markup.Html:
    """Returns a result where nothing stands above it, as in a list of
    results: a solution by its question, with what it did to it, and a claim
    by its title, with the question that it answered, if any; then the model
    that it is on and what papers already have of a claim."""
    shown = _solved(page, result) if result.solution else None
    if shown is not None:
        return shown
    model = page.home_of(result.record.domain)
    answered = [
        page.link(_titled(page, question),
                  layout.question_path(question.question_id))
        for question in answers(page).get(result.result_id, ())
    ]
    if answered:
        said = [
            markup.join(wording.ANSWERED_QUESTION,
                        markup.join(*answered, sep=', ')),
            markup.join(wording.ON_MODEL, model)
        ]
    else:
        said = [
            markup.join(
                wording.CLAIM_NEW if result.is_claim else wording.ON_MODEL,
                model)
        ]
    phrase, fold = _parts(page, result,
                          page.corpus.source_of(result.record.domain))
    return markup.join(
        head(page, result),
        el('p', markup.join(*said, phrase, sep=' · '), class_='note'), fold)


def entries(page: layout.Page, found: Iterable[results.Result]) -> markup.Html:
    """Returns a list of results (``entry``)."""
    return el('ul',
              *(el('li', entry(page, result)) for result in found),
              class_='rows')


def on_question(page: layout.Page, question: models.Question) -> list[Link]:
    """Returns the results on a question: the solutions of its challenge as
    its history has them, then the claim that answered it."""
    found = []
    if question.challenge is not None:
        for result_id, did in bounds.moves(question.challenge).items():
            result = page.corpus.result(result_id)
            if result is not None:
                found.append(Link(result, did))
    answered = page.corpus.result(question.record.get('answered_by') or '')
    if answered is not None and all(
            link.result is not answered for link in found):
        found.append(Link(answered))
    return found


def unlisted(page: layout.Page, model: models.Model) -> list[results.Result]:
    """Returns the claims on a model that answered no listed question, the
    best grade first."""
    answered = answers(page)
    grades = (*ledger.GRADES, None)
    found = [
        result for result in page.corpus.results
        if result.record.domain == model.name and result.is_claim and
        result.result_id not in answered
    ]
    return sorted(found,
                  key=lambda result: grades.index(result.grade if result.grade
                                                  in ledger.GRADES else None))


def _kinds(found: Sequence[results.Result]) -> str:
    """Returns how many of some results are claims and how many solutions."""
    solved = sum(1 for result in found if result.solution)
    return ' and '.join(
        text.count(number, kind)
        for number, kind in ((len(found) - solved, 'claim'), (solved,
                                                              'solution'))
        if number)


def counted(shown: Iterable[results.Result], words: str, none: str) -> str:
    """Returns how many of the results that a list shows count, by kind:
    those whose checks passed (``results.Result.is_proved``). What is not
    verified yet is said after them, and counted with none.

    Args:
        shown: The claims and the solutions of the list.
        words: The sentence, with ``{results}`` and ``{kinds}``.
        none: The sentence where none counts.
    """
    shown = list(shown)
    proved = [result for result in shown if result.is_proved]
    waiting = [result for result in shown if not result.is_proved]
    said = [
        words.format(results=text.count(len(proved), 'result'),
                     kinds=_kinds(proved)) if proved else none
    ]
    if waiting:
        said.append(chain_wording.WAITING.format(kinds=_kinds(waiting)))
    return ' '.join(said)


def listed_order(model: models.Model) -> list[models.Question]:
    """Returns a model's questions as the lists show them: the open ones in
    the order of the survey, which ranks them, then those that left the
    list, by number."""
    return list(model.questions) + sorted(model.retired,
                                          key=lambda q:
                                          (q.number or 10**9, q.anchor))


def _bounds(question: models.Question) -> markup.Html:
    """Returns where a question stands in a list: its bounds as a small
    number line and in digits, or that nobody has stated it in Lean yet."""
    if bounds_bar.left_unsettled(question):
        return el('span', class_='qbounds')
    if question.challenge is None:
        return el('span', chain_wording.NOT_STATED, class_='qbounds none')
    picture = bounds_bar.mini(question)
    return el('span',
              picture,
              el('span',
                 bounds_bar.short(question),
                 class_='qtext' if picture else 'qsaid'),
              class_='qbounds')


def question_row(page: layout.Page,
                 model: models.Model,
                 question: models.Question,
                 brief: bool = False) -> markup.Html:
    """Returns a question in one row of a list: its number, its title, its
    bounds and where it stands, and under them the results on it, one line
    each.

    Args:
        page: The page.
        model: The question's model.
        question: The question.
        brief: Whether the row has neither where the question stands nor the
            results on it, in a list whose heading says the first.
    """
    title = page.inline(question.title, models.path(model.name, frontier.NAME))
    if question.question_id:
        title = page.link(title, layout.question_path(question.question_id))
    links = [] if brief else on_question(page, question)
    return el(
        'li',
        el('span', question.label or '', class_='qnum'),
        el('span', title, class_='qtitle'),
        _bounds(question),
        None if brief else el(
            'span', bounds_bar.state_badge(question), class_='qstate'),
        el('ul',
           *(el('li', line(page, link.result, link.did)) for link in links),
           class_='qresults') if links else None,
        id=question.anchor,
        data_tags=' '.join((bounds.ALL, *bounds.tags(question))))


def question_lists(page: layout.Page, model: models.Model) -> markup.Html:
    """Returns the questions of a model: the open ones, then those that left
    the list, folded."""
    left = listed_order(model)[len(model.questions):]
    return markup.join(
        el('ol',
           *(question_row(page, model, question)
             for question in model.questions),
           class_='qlist') if model.questions else None,
        el('details',
           el('summary',
              chain_wording.LEFT_LIST.format(why=bounds_bar.left_words(left))),
           el('ol',
              *(question_row(page, model, question) for question in left),
              class_='qlist'),
           data_fold=True,
           class_='left') if left else None)


def results_on(page: layout.Page, model: models.Model) -> list[results.Result]:
    """Returns the claims and the solutions of a model, each once, in the
    order of its questions."""
    found = [
        link.result
        for question in listed_order(model)
        for link in on_question(page, question)
    ]
    return list({r.result_id: r for r in (*found, *unlisted(page, model))
                }.values())


def key() -> markup.Html:
    """Returns how to read a list of questions with their results, folded."""
    return el('details',
              el('summary', wording.KEY),
              el('p', chain_wording.NOTE, class_='note'),
              class_='key-of')


def part(page: layout.Page, model: models.Model) -> layout.Part | None:
    """Returns the chain of a model, the part of its page that has its
    questions and the results on it, or None if it has none."""
    claims = unlisted(page, model)
    if not model.questions and not model.retired and not claims:
        return None
    content = [
        el('p', bounds_bar.standing(page, [model], solutions=False), ' ',
           layout.badge(wording.NOT_REVIEWED, 'amber'))
        if model.questions or model.retired else None,
        el(
            'p',
            counted(results_on(page, model), chain_wording.RESULTS,
                    chain_wording.NO_RESULTS)),
    ]
    if claims:
        content += [
            el('h3',
               chain_wording.UNLISTED,
               ' ',
               el('span', len(claims), class_='count'),
               id='unlisted'),
            el('p', chain_wording.UNLISTED_NOTE, class_='note'),
            el('ul',
               *(el('li', line(page, result)) for result in claims),
               class_='rows'),
        ]
    if model.questions or model.retired:
        content += [
            el('h3', wording.QUESTIONS) if claims else None,
            el('p', chain_wording.QUESTIONS_BY_AGENTS, class_='note'),
            key(),
            question_lists(page, model),
        ]
    return layout.part(chain_wording.TITLE, *content, anchor='questions')
