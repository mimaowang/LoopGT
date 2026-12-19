"""The page of a paper: its record, and what on this site touches it.

What came of a paper that a model is from is on the page of the model
(``model_page``), and this page leads there. The numbers at the top and the
picture are on both pages (``numbers``, ``graph_part``).
"""

import collections
from collections.abc import Sequence
import itertools

from loopgt.records import sources
from loopgt.website import bounds_bar
from loopgt.website import chain
from loopgt.website import chain_wording
from loopgt.website import counts_wording
from loopgt.website import graph
from loopgt.website import layout
from loopgt.website import markdown
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website.markup import join
from loopgt.website import models
from loopgt.website import notation
from loopgt.website import papers
from loopgt.website import relations
from loopgt.website import text
from loopgt.website import wording

# What a result does with a paper, in the order of the table of places, each
# with the id of its group and its words among the numbers at the top, which
# leave out where a result's model is defined.
_GROUPS = (
    ('advanced', wording.BOUND_ADVANCED, counts_wording.ADVANCED),
    ('answered', wording.QUESTION_ANSWERED, counts_wording.ANSWERED),
    ('answered-in-part', wording.QUESTION_ANSWERED_PART,
     counts_wording.ANSWERED_PART),
    ('contains', wording.CONTAINS, counts_wording.CONTAINS),
    ('construction', wording.CONSTRUCTION, counts_wording.CONSTRUCTIONS),
    ('bounds', wording.BOUND_CITED, counts_wording.BOUNDS),
    ('cited', wording.QUESTION_CITED, counts_wording.QUESTIONS_CITED),
    ('defined', wording.MODEL_CITED, None),
)


def _place_rows(page: layout.Page, anchor: str, label: str,
                found: Sequence[relations.Relation]) -> markup.Html:
    """Returns what our results do with a paper in one way, as a group of
    rows under its name."""
    contains = label == wording.CONTAINS
    rows = [
        el(
            'tr',
            el('th',
               wording.CONTAINS_HEADING if contains else label,
               el('span', wording.CONTAINS_NOTE, class_='note')
               if contains else None,
               colspan=3,
               scope='rowgroup'))
    ]
    for result_id, together in itertools.groupby(
            found, key=lambda relation: relation.result_id):
        result = page.corpus.result(result_id)
        why = None
        if contains:
            why = page.link(wording.WHY_GRADE,
                            f'{layout.result_path(result_id)}#review')
        places = list(together)
        # The result stands once, beside all its places.
        cell = el(
            'td',
            page.result(result),
            ' ' if result.informal is None else None,
            layout.result_badge(result) if result.informal is None else None,
            ' · ' if why else None,
            why,
            rowspan=len(places) if len(places) > 1 else None)
        for relation in places:
            value = relation.value or (wording.PART_NOT_SAID
                                       if contains else '')
            rows.append(
                el('tr', el('td', notation.setting(relation.place or '')),
                   el('td', notation.setting(value)), cell))
            cell = None
    return el('tbody', *rows, id=anchor)


def _places(page: layout.Page, paper: papers.Paper) -> layout.Part | None:
    """Returns what our results do with a paper, place by place: the bounds
    and the questions that they advanced and the parts that the paper
    already has, then, folded, what they only cite."""
    found = page.corpus.relations_of(paper)
    groups = [(anchor, label, [r
                               for r in found
                               if r.label == label])
              for anchor, label, _ in _GROUPS]
    groups = [group for group in groups if group[2]]
    if not groups:
        return None

    def table(chosen: Sequence[tuple]) -> markup.Html:
        return layout.table((wording.PLACE, wording.VALUE, wording.RESULT),
                            [_place_rows(page, *group) for group in chosen],
                            grouped=True)

    first = [group for group in groups if group[1] in relations.REACHING]
    rest = [group for group in groups if group[1] not in relations.REACHING]
    number = sum(len(group[2]) for group in groups)
    content = [table(first)] if first else []
    if rest and first:
        cited = sum(len(group[2]) for group in rest)
        content.append(
            el('details', el('summary', wording.places_cited(cited)),
               table(rest)))
    elif rest:
        content.append(table(rest))
    return layout.part(wording.PLACES,
                       el('p', wording.PLACES_NOTE, class_='note'),
                       *content,
                       anchor='places',
                       number=number)


def _cited_by(page: layout.Page, paper: papers.Paper) -> str:
    """Returns how many models and results cite a paper."""
    return text.listing(
        text.count(number, noun)
        for number, noun in ((len(page.corpus.models_of(paper)), 'model'),
                             (len(_posing(page, paper)), 'open question'),
                             (len(page.corpus.citing(paper)), 'result'))
        if number)


def _posing(page: layout.Page, paper: papers.Paper) -> list[models.Question]:
    """Returns the open questions whose challenges cite a paper, but those
    of the model that the paper is the source of."""
    return [
        question for model, question in page.corpus.questions_citing(paper)
        if page.corpus.source_of(model.name) is not paper
    ]


def _posed(page: layout.Page, paper: papers.Paper) -> layout.Part | None:
    """Returns the open questions that cite a paper, each where it stands."""
    found = _posing(page, paper)
    if not found:
        return None
    rows = [
        el(
            'li',
            page.link(
                join(f'{question.label} · ' if question.label else None,
                     page.inline(question.title)),
                layout.question_path(question.question_id)), ' ',
            bounds_bar.state_badge(question)) for question in found
    ]
    return layout.part(wording.CITED_BY_QUESTIONS,
                       el('p', wording.CITED_BY_QUESTIONS_NOTE, class_='note'),
                       el('ul', *rows, class_='links'),
                       anchor='posed',
                       number=len(found))


def identifiers(paper_text: papers.Text) -> list[markup.Html]:
    """Returns the links of a text: its DOI, its arXiv id and its links."""
    found = []
    if paper_text.doi:
        found.append(
            (f'doi:{paper_text.doi}', f'https://doi.org/{paper_text.doi}'))
    if paper_text.arxiv:
        found.append((f'arXiv:{paper_text.arxiv}',
                      f'https://arxiv.org/abs/{paper_text.arxiv}'))
    known = {address for _, address in found}
    found += [(link.split('://', 1)[-1].split('/', 1)[0], link)
              for link in paper_text.links
              if link not in known]
    return [el('a', name, href=address) for name, address in found]


def _record(page: layout.Page, paper: papers.Paper) -> layout.Part:
    venues = el('ul',
                *(el('li', found.venue or page.inline(found.title), ' ',
                     page.unread(found.read) if len(paper.texts) > 1 else None)
                  for found in paper.texts),
                class_='plain')
    links = [
        el('li', link) for found in paper.texts for link in identifiers(found)
    ]
    # A challenge's records (``<model>@<question>``) say much about the
    # challenge; they are the notes of a paper only that nothing else cites.
    own = [entry for entry in paper.entries if '@' not in entry.unit]
    notes = dict.fromkeys(entry.record['note']
                          for entry in own or paper.entries
                          if entry.record.get('note'))
    rows = [
        (wording.AUTHORS, ', '.join(paper.names)),
        (wording.VENUE if len(paper.texts) == 1 else wording.VENUES, venues),
        (wording.LINKS,
         el('ul', *dict.fromkeys(links), class_='plain') if links else None),
        (wording.CITED_BY, _cited_by(page, paper)),
        (wording.READ_BY, wording.read(paper.read)),
        (wording.NOTES,
         el('ul', *(el('li', note) for note in notes), class_='plain')
         if notes else None),
    ]
    return layout.part(wording.RECORD,
                       layout.definitions(rows, 'uses'),
                       anchor='record')


def _models(page: layout.Page, paper: papers.Paper) -> layout.Part | None:
    """Returns what leads to the models that are from a paper, or None if
    none is. The ids are those of the parts that stood on this page, so that
    an old link still leads to them."""
    found = page.corpus.models_of(paper)
    if not found:
        return None
    content = []
    for number, model in enumerate(found):
        is_first = page.corpus.source_of(model.name) is paper
        target = layout.model_path(model.name)
        posed, cited = page.corpus.cited_around(model)
        # What stands there, with the id that it had here, if it is there.
        parts = (
            ('questions', model.questions or model.retired, chain_wording.TITLE,
             bounds_bar.standing(page, [model])),
            ('reproduced', model.calibration,
             wording.reproduced(model.proved, len(model.calibration)), None),
            ('around', posed or
             cited, wording.AROUND_HEADING, str(len(posed) + len(cited))),
        )
        content += [
            el('p',
               wording.FIRST_SOURCE if is_first else wording.SECOND_SOURCE,
               page.link(model.short_title, target),
               id=None if number else 'new'),
            el(
                'ul',
                *(el('li',
                     page.link(title, f'{target}#{anchor}'),
                     f': {more}' if more else None,
                     id=None if number else anchor)
                  for anchor, is_there, title, more in parts
                  if is_there))
        ]
    return layout.part(wording.LEAN_MODEL, *content, anchor='model')


def _linked(page: layout.Page, paper: papers.Paper) -> markup.Html | None:
    """Returns the papers that the results citing this one reach."""
    found = dict.fromkeys(
        relation.paper
        for result in page.corpus.citing(paper)
        for relation in page.corpus.relations_from(result.result_id)
        if relation.label in relations.REACHING and relation.paper is not paper)
    if not found:
        return None
    return layout.section(wording.LINKED_PAPERS,
                          el('ul',
                             *(el('li', page.paper(other)) for other in found),
                             class_='links'),
                          class_='side')


def yours() -> markup.Html:
    """Returns what the authors of a paper can do about a mistake."""
    return layout.section(wording.YOURS,
                          el('p', wording.YOURS_NOTE),
                          el(
                              'p',
                              el('a',
                                 wording.OPEN_ISSUE,
                                 href=f'{wording.REPOSITORY_URL}/issues')),
                          class_='side boxed')


def _of_model(page: layout.Page, model: models.Model,
              first: bool) -> list[tuple[int, object, str]]:
    """Returns how much the page of a model has of each thing: what came
    first, the statements and the results, or the rest."""
    path = layout.model_path(model.name)
    if first:
        found = chain.results_on(page, model)
        claims = [result for result in found if not result.solution]
        place = 'unlisted' if chain.unlisted(page, model) else 'questions'
        return [(model.proved, counts_wording.REPRODUCED, f'{path}#reproduced'),
                (len(claims), counts_wording.CLAIMS, f'{path}#{place}'),
                (len(found) - len(claims), counts_wording.SOLUTIONS,
                 f'{path}#questions')]
    return [(model.findings, counts_wording.FINDINGS, f'{path}#findings'),
            (len(model.questions), counts_wording.QUESTIONS,
             f'{path}#questions'),
            (sum(map(len, page.corpus.cited_around(model))),
             counts_wording.AROUND, f'{path}#around')]


def numbers(page: layout.Page, paper: papers.Paper | None,
            found: Sequence[models.Model]) -> markup.Html | None:
    """Returns how much there is of each thing that came of a paper, each
    number a link to it: to the page of a model for what stands there, to
    the page of the paper for the rest. None if there is nothing.

    Args:
        page: The page, of a paper or of a model.
        paper: The paper, or None for a model that is from none.
        found: The models.
    """
    shown = [entry for model in found for entry in _of_model(page, model, True)]
    if paper is not None:
        path = layout.paper_path(paper)
        places = collections.Counter(
            relation.label for relation in page.corpus.relations_of(paper))
        shown += [(places[label], words, f'{path}#{anchor}')
                  for anchor, label, words in _GROUPS
                  if words is not None]
        posing = len(_posing(page, paper))
        shown.append((posing, counts_wording.POSED, f'{path}#posed'))
    shown += [
        entry for model in found for entry in _of_model(page, model, False)
    ]
    links = [
        page.link(
            join(el('b', number), ' ',
                 words if isinstance(words, str) else words[number != 1]),
            target) for number, words, target in shown if number
    ]
    if not links:
        return None
    return el('nav', *links, aria_label=wording.COUNTS, class_='pills')


def _head(page: layout.Page, paper: papers.Paper) -> markup.Html:
    byline = ' · '.join(filter(None, (', '.join(paper.names), paper.venue)))
    first = identifiers(paper.texts[0])
    tags = [
        layout.badge(join(wording.SOURCE_OF_MODEL, page.model(model.name)))
        for model in page.corpus.models_of(paper)
    ]
    tags.append(
        layout.badge(wording.read(paper.read),
                     'grey' if paper.read == sources.FULL else 'amber'))
    return el('section',
              el('p',
                 page.link(wording.PAPERS_ON_RECORD, layout.PAPERS_ON_RECORD),
                 ' / ',
                 paper.label,
                 class_='crumbs'),
              el('h1', page.title(paper)),
              el('p', byline, class_='byline'),
              el('p', join(*first, sep=' · ')) if first else None,
              el('p', join(*tags, sep=' ')),
              numbers(page, paper, page.corpus.models_of(paper)),
              class_='head')


def graph_part(page: layout.Page, paper: papers.Paper) -> layout.Part | None:
    """Returns the picture of what came of a paper, or None if nothing did."""
    picture = graph.of_paper(page, paper)
    if picture is None:
        return None
    legend = [
        el('span', el('span', '', class_=f'key {colour}'), ' ', words)
        for colour, words in wording.LEGEND
    ]
    return layout.part(wording.FROM_THIS_PAPER,
                       el('div', picture, class_='canvas', tabindex='0'),
                       el('p', *legend, class_='legend'),
                       anchor='picture')


def render(page: layout.Page, paper: papers.Paper) -> str:
    """Returns the page of a paper: the picture of what came of it, where its
    model is, if it has one, what our results and questions do with it, and
    its record."""
    parts = [
        graph_part(page, paper),
        _models(page, paper),
        _places(page, paper),
        _posed(page, paper),
        _record(page, paper)
    ]
    return page.render(paper.label,
                       _head(page, paper),
                       layout.columns(parts, _linked(page, paper), yours()),
                       description=wording.paper_description(
                           markdown.plain(paper.title), paper.names),
                       current=wording.MODELS)
