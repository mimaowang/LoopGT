"""The overview, the lists, the open questions, the timeline and the method."""

import collections
from collections.abc import Sequence

from loopgt.records import ledger
from loopgt.records import sources
from loopgt.website import bounds
from loopgt.website import bounds_bar
from loopgt.website import chain
from loopgt.website import chain_wording
from loopgt.website import figure_wording
from loopgt.website import history
from loopgt.website import informal_view
from loopgt.website import layout
from loopgt.website import loop_figure
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website import models
from loopgt.website import papers
from loopgt.website import results
from loopgt.website import roles_figure
from loopgt.website import text
from loopgt.website import trust
from loopgt.website import wording
from loopgt.website import wordmark

# How many results the overview shows.
_LATEST = 8
# The trust levels of a result that Lean proved (``docs/trust_levels.md``).
_LEAN_LEVELS = ('L1', 'L3')


def _kinds(found: Sequence[results.Result]) -> str:
    """Returns how many claims and solutions there are, the claims by grade,
    as in "3 claims (1 substantive, 2 incremental), 3 solutions"."""
    claims = [r for r in found if not r.solution]
    solved = len(found) - len(claims)
    kinds = []
    if claims:
        graded = wording.grades(collections.Counter(r.grade for r in claims))
        kinds.append(f'{text.count(len(claims), "claim")} ({graded})')
    if solved:
        kinds.append(text.count(solved, 'solution'))
    return ', '.join(kinds)


def facts(page: layout.Page, model: models.Model) -> list[tuple[str, str, str]]:
    """Returns what a card says about a model: how much of its paper was
    reproduced, the results on it, where its questions stand, what they cite
    and who reviewed it. Its page has the rest.

    Args:
        page: The page.
        model: The model.

    Returns:
        Each fact as its colour, its badge and its text, which may be empty.
    """
    found = []
    if model.calibration:
        found.append(('green', wording.REPRODUCED,
                      wording.statements(model.proved, len(model.calibration))))
    proved = [r for r in chain.results_on(page, model) if r.is_proved]
    if proved:
        found.append(('blue', wording.RESULTS, _kinds(proved)))
    if model.questions or model.retired:
        found.append(('grey', wording.QUESTIONS, bounds_bar.states([model])))
    posed, cited = page.corpus.cited_around(model)
    if posed or cited:
        found.append(('grey', wording.LITERATURE_BADGE,
                      wording.cited_around(len(posed), len(cited))))
    if model.findings:
        found.append(('grey', wording.FINDINGS_BADGE,
                      wording.findings_about(model.findings)))
    found.append((layout.level_colour(model.level),
                  wording.model_review(model.level), ''))
    if model.stale:
        found.append(('amber', wording.STALE, ''))
    return found


def _origin(page: layout.Page, model: models.Model) -> markup.Html:
    """Returns the paper that a model is from, with its authors and where it
    appeared, or that there is none."""
    source = page.corpus.source_of(model.name)
    if source is None:
        return markup.escape(wording.MODEL_NO_SOURCE)
    byline = ' · '.join(filter(None, (', '.join(source.names), source.venue)))
    return markup.join(page.paper(source, page.title(source)), el('br'), byline)


def card(page: layout.Page, model: models.Model) -> markup.Html:
    """Returns the card of a model: the papers that it is from, its title and
    its facts, each with its badge."""
    rows = [
        el('li', layout.badge(name, colour), f' {words}' if words else None)
        for colour, name, words in facts(page, model)
    ]
    return el('article',
              el('p', _origin(page, model), class_='byline'),
              *(el('p', wording.ALSO_FROM, page.cited(other), class_='byline')
                for other in page.corpus.second_sources(model)),
              page.link(model.short_title,
                        layout.model_path(model.name),
                        class_='title'),
              el('ul', *rows, class_='plain'),
              class_='card')


def by_weight(page: layout.Page) -> list[papers.Paper]:
    """Returns the papers: the starting papers first, then the others, the
    latest first."""

    def weight(paper: papers.Paper) -> tuple:
        return (not page.corpus.own_models(paper), -(paper.year or 0),
                paper.slug)

    return sorted(page.corpus.all_papers, key=weight)


def by_paper(page: layout.Page) -> list[models.Model]:
    """Returns the models: those of a paper first, the latest paper first."""

    def weight(model: models.Model) -> tuple:
        source = page.corpus.source_of(model.name)
        return (source
                is None, -(source.year or 0) if source else 0, model.name)

    return sorted(page.corpus.models, key=weight)


def _reproduced(page: layout.Page) -> int:
    """Returns how many published statements are reproduced in Lean. A
    model without a source reproduces nothing that was published."""
    corpus = page.corpus
    return sum(
        m.proved for m in corpus.models if corpus.source_of(m.name) is not None)


def _listed(page: layout.Page) -> int:
    """Returns how many open questions the surveys list."""
    return sum(len(m.questions) for m in page.corpus.models)


def _proved(page: layout.Page) -> list[results.Result]:
    """Returns the results that are proved."""
    return [r for r in page.corpus.results if r.is_proved]


def loop(page: layout.Page, counts: bool = True) -> markup.Html:
    """Returns the picture of the loop. With ``counts``, a line below it says
    how many statements are reproduced, questions listed and results proved,
    each a link to its list; the overview shows them in its numbers."""
    line = None
    if counts:
        found = zip((_reproduced(page), _listed(page), len(_proved(page))),
                    figure_wording.LOOP_COUNTS,
                    (layout.MODELS, layout.QUESTIONS, layout.RESULTS))
        line = el('figcaption',
                  markup.join(*(page.link(f'{number} {names[number != 1]}',
                                          target)
                                for number, names, target in found),
                              sep=' · '),
                  class_='loop-counts')
    return loop_figure.picture(line)


def _counts(page: layout.Page) -> markup.Html:
    """Returns the numbers of the overview, each a link to its list."""
    corpus = page.corpus
    proved = _proved(page)
    # Lean proved them all, unless one rests on a checker of certificates.
    in_lean = all(r.record.trust_level in _LEAN_LEVELS for r in proved)
    units = len(corpus.models) + len(corpus.results)
    total = len(corpus.all_papers)
    starting = sum(1 for p in corpus.all_papers if corpus.own_models(p))
    sourcing = sum(1 for p in corpus.all_papers if corpus.models_of(p))
    left = [question for model in corpus.models for question in model.retired]
    states = (bounds_bar.open_states(corpus.models),
              bounds_bar.left_words(left))
    # Each box: where it leads, what it shows, the count that chooses its
    # words, its words for one and for more, and a line under them.
    boxes = [
        (layout.RESULTS, len(proved), len(proved),
         wording.RESULTS_PROVED if in_lean else wording.RESULTS_CHECKED,
         _kinds(proved)),
        (layout.QUESTIONS, _listed(page), _listed(page), wording.QUESTIONS_OPEN,
         '; '.join(filter(None, states))),
        (layout.MODELS, _reproduced(page), _reproduced(page),
         wording.REPRODUCED_STATEMENTS, wording.of_papers(starting)),
        (layout.PAPERS_ON_RECORD, total, total, wording.PAPERS_COUNTED,
         wording.on_record(sourcing, total - sourcing)),
        (layout.METHOD,
         wording.OF_ALL.format(count=len(corpus.human_units), all=units), units,
         wording.HUMAN_REVIEWED, wording.NOTHING_ELSE_FINAL),
    ]
    return el('section',
              *(page.link(markup.join(
                  el('strong', shown), el('span', names[count != 1]),
                  el('span', more, class_='sub') if more else None),
                          target,
                          class_='number')
                for target, shown, count, names, more in boxes),
              aria_label=wording.COUNTS,
              class_='numbers')


def _result_rows(page: layout.Page,
                 found: Sequence[results.Result]) -> markup.Html:
    return el('ul',
              *(el('li', page.result_head(result)) for result in found),
              class_='rows')


def event_parts(page: layout.Page, event: history.Event) -> wording.Parts:
    """Returns an event as text and the things it names."""
    result = page.corpus.result(event.unit)
    if result is None:
        return _model_event(page, event)
    if event.kind in (history.PROPOSED, history.REVISED):
        words = ((trust.EVENT_WRITTEN,
                  trust.EVENT_REWRITTEN) if result.informal is not None else
                 (wording.EVENT_PROPOSED, wording.EVENT_REVISED))
        return wording.result_event(words[event.kind == history.REVISED],
                                    result)
    if event.kind == history.REVIEWED:
        return wording.result_reviewed(result, event.number, event.verdict,
                                       event.grade)
    source = page.corpus.source_of(result.record.domain)
    parts = wording.result_sealed(source, result, result.grade, result.rounds)
    for relation in page.corpus.relations_from(result.result_id):
        if relation.label == wording.BOUND_ADVANCED:
            parts += wording.bound_advanced(relation.paper, relation.value)
    return parts


def _model_event(page: layout.Page, event: history.Event) -> wording.Parts:
    model = page.corpus.model(event.unit)
    source = page.corpus.source_of(event.unit) or model
    if event.kind == history.REPRODUCED:
        return wording.model_reproduced(source, event.number, event.total)
    if event.kind == history.SURVEYED:
        return wording.model_surveyed(model, event.number)
    if event.kind == history.FINDINGS:
        return wording.model_findings(source, event.number)
    return wording.model_sealed(model)


def event_text(page: layout.Page, event: history.Event) -> str:
    """Returns an event as plain text."""
    return ''.join(layout.called(part) for part in event_parts(page, event))


def event_target(page: layout.Page, event: history.Event) -> str:
    """Returns the page that an event leads to."""
    if page.corpus.result(event.unit) is not None:
        return layout.result_path(event.unit)
    if event.kind == history.SURVEYED:
        return f'{layout.QUESTIONS}#{event.unit}'
    return layout.model_path(event.unit)


def _days(page: layout.Page,
          found: Sequence[history.Event]) -> list[layout.Part]:
    """Returns events under the day they happened, each with its time."""
    days = []
    for event in found:
        if not days or days[-1][0] != event.at[:10]:
            days.append((event.at[:10], []))
        days[-1][1].append(event)
    return [
        layout.part(el('time', day, datetime=day),
                    el('ol',
                       *(el(
                           'li',
                           el('time',
                              event.at[11:16],
                              datetime=event.at,
                              class_='date'),
                           el('span', page.refer(event_parts(page, event))))
                         for event in events),
                       class_='events'),
                    anchor=f'd{day}',
                    number=len(events))
        for day, events in days
    ]


def _moved(page: layout.Page) -> list[markup.Html]:
    """Returns a row for each open question whose bounds a solution moved."""
    return [
        chain.question_row(page, model, question, brief=True)
        for model in page.corpus.models
        for question in model.questions
        if bounds.state(question) == bounds.MOVED
    ]


def overview(page: layout.Page) -> str:
    """Returns the overview: what the site is, its numbers, the latest
    results, the questions that moved and the models; then how it works."""
    corpus = page.corpus
    sourced = [m for m in by_paper(page) if corpus.source_of(m.name)]
    latest = [r for r in corpus.results if r.informal is None][:_LATEST]
    moved = _moved(page)
    return page.render(
        wording.TAGLINE,
        el('section',
           el('h1', wordmark.hero()),
           el('p', wording.SITE_DESCRIPTION, class_='lead'),
           class_='head hero'),
        _counts(page),
        informal_view.in_overview(page),
        layout.section(wording.LATEST_RESULTS, chain.entries(page, latest),
                       el('p', page.link(wording.ALL_RESULTS, layout.RESULTS)))
        if latest else None,
        layout.section(
            wording.BOUNDS_MOVED,
            el('p', wording.BOUNDS_MOVED_NOTE, class_='note'),
            el('ol', *moved, class_='qlist brief'),
            el('p', page.link(wording.ALL_QUESTIONS, layout.QUESTIONS)))
        if moved else None,
        layout.section(
            wording.MODELS, el('p', wording.MODELS_LEAD, class_='note'),
            el('div', *(card(page, model) for model in sourced),
               class_='cards'),
            el(
                'p',
                page.link(wording.all_models(len(corpus.all_papers)),
                          layout.MODELS))) if sourced else None,
        layout.section(wording.HOW_IT_WORKS,
                       loop(page, counts=False),
                       el('p',
                          page.link(figure_wording.LOOP_MORE, layout.METHOD),
                          ' · ',
                          el('a', wording.PREPRINT, href=wording.PREPRINT_URL),
                          ' · ',
                          page.link(wording.FULL_TIMELINE, layout.TIMELINE),
                          class_='more'),
                       anchor='how'),
        current=wording.HOME)


def model_list(page: layout.Page) -> str:
    """Returns the list of models, which is also the page of the search. The
    papers on record are folded below it: those that a model is from, and
    those that its questions and claims cite."""
    corpus = page.corpus
    total = len(corpus.all_papers)
    sourcing = sum(1 for paper in corpus.all_papers if corpus.models_of(paper))
    listed = el('div',
                el('h1', wording.MODELS),
                el('p', wording.MODELS_LEAD, class_='lead'),
                el('noscript', el('p', wording.SEARCH_NEEDS_SCRIPT)),
                el('div',
                   *(card(page, model) for model in by_paper(page)),
                   class_='cards'),
                el('details',
                   el('summary', wording.all_on_record(total, sourcing)),
                   el('p', wording.PAPERS_LISTED, class_='note'),
                   el('ol',
                      *(_reference(page, paper)
                        for paper in sorted(corpus.all_papers,
                                            key=lambda paper: paper.slug)),
                      class_='refs'),
                   id=layout.PAPERS_ON_RECORD.partition('#')[2],
                   class_='refs') if total else None,
                id='listed')
    found = el('div',
               '',
               id='found',
               hidden=True,
               aria_live='polite',
               data_index=page.url(layout.INDEX),
               data_note=wording.PAPERS_SEARCHED.format(
                   papers=text.count(total, 'paper')),
               data_failed=wording.SEARCH_FAILED)
    return page.render(wording.MODELS,
                       el('section', listed, found, class_='lists'),
                       el('p', wording.IN_BROWSER, class_='note'),
                       description=wording.MODELS_LEAD,
                       current=wording.MODELS)


def _reference(page: layout.Page, paper: papers.Paper) -> markup.Html:
    """Returns a paper as a line of the list of all papers: why it is on
    record."""
    corpus = page.corpus
    if corpus.models_of(paper):
        links = [
            page.link(model.short_title, layout.model_path(model.name))
            for model in corpus.models_of(paper)
        ]
        why = [wording.SOURCE_OF, markup.join(*links, sep=', ')]
    else:
        questions = [
            page.link(question.label or question.anchor,
                      layout.question_path(question.question_id),
                      title=question.title)
            for _, question in corpus.questions_citing(paper)
        ]
        claims = corpus.citing(paper)
        why = []
        if questions:
            why += [wording.FOR_QUESTIONS, markup.join(*questions, sep=', ')]
        if claims:
            if why:
                why.append('; ')
            why.append(wording.by_claims(len(claims)))
    return el(
        'li', page.link(paper.label, layout.paper_path(paper)), ' · ',
        el('span', page.title(paper), class_='reftitle'),
        el('span', ' · ', wording.read(paper.read), class_='unread')
        if paper.read != sources.FULL else None,
        el('span', ' — ', *why, class_='why'))


def _pills(shown: Sequence[tuple[str, str, int]]) -> markup.Html:
    """Returns the filters of a list: each with the tag that it shows, its
    words and how many it shows. The one without a tag is chosen first: it
    shows the list as it stands, with its folds closed."""
    return el('div',
              *(el('button',
                   words,
                   ' ',
                   el('span', number, class_='count'),
                   type='button',
                   aria_pressed='false' if tag else 'true',
                   data_show=tag,
                   class_='pill') for tag, words, number in shown),
              class_='pills')


def _by_grade(page: layout.Page,
              claims: Sequence[results.Result]) -> list[layout.Part]:
    """Returns the claims in parts by their grade, the best grade first."""
    parts = []
    for grade in (*ledger.GRADES, None):
        found = [
            r for r in claims
            if (r.grade if r.grade in ledger.GRADES else None) == grade
        ]
        if found:
            parts.append(
                layout.part(wording.grade(grade),
                            chain.entries(page, found),
                            anchor=(grade or 'ungraded').lower(),
                            number=len(found)))
    return parts


def result_list(page: layout.Page) -> str:
    """Returns the list of results: the claims by their grade, then the
    solutions of open questions, each part with the newest first; then the
    proofs in natural language and what a review rejected."""
    claims = [r for r in page.corpus.results if r.is_claim]
    solved = [r for r in page.corpus.results if r.solution]
    rejected = page.corpus.rejected
    parts = _by_grade(page, claims)
    if solved:
        parts.append(
            layout.part(wording.SOLUTIONS,
                        el('p',
                           wording.SOLUTIONS_NOTE,
                           page.link(wording.SOLUTIONS_LINK, layout.QUESTIONS),
                           class_='note'),
                        chain.entries(page, solved),
                        anchor='solutions',
                        number=len(solved)))
    parts.append(informal_view.in_list(page))
    if rejected:
        parts.append(
            layout.part(wording.RESULTS_REJECTED,
                        _result_rows(page, rejected),
                        anchor='rejected',
                        number=len(rejected)))
    return page.render(wording.RESULTS,
                       el('section',
                          el('h1', wording.RESULTS),
                          el('p',
                             chain.counted([*claims, *solved],
                                           chain_wording.ALL_RESULTS,
                                           chain_wording.NO_RESULT),
                             class_='lead'),
                          el('p', wording.RESULTS_NOTE, class_='note'),
                          class_='head'),
                       layout.columns(parts),
                       current=wording.RESULTS)


def papers_moved(page: layout.Page) -> str:
    """Returns the page at the old address of the list of papers, which leads
    to the list of models; ``static/site.js`` takes a search along."""
    return page.render(wording.PAPERS_ON_RECORD,
                       el('section',
                          el('h1', wording.PAPERS_ON_RECORD),
                          el('p',
                             wording.PAPERS_MOVED,
                             page.link(wording.MODELS, layout.MODELS),
                             '.',
                             class_='lead'),
                          class_='head'),
                       current=wording.MODELS,
                       moved_to=layout.MODELS)


def _questions_of(page: layout.Page, model: models.Model) -> layout.Part:
    """Returns the questions of a model as a part of the list."""
    source = page.corpus.source_of(model.name)
    heading = page.link(model.short_title, layout.model_path(model.name))
    name = source.label if source else model.name
    content = el('section',
                 el('h2', heading),
                 el('p',
                    *((wording.FROM, page.cited(source), ' · ') if source else
                      ()),
                    bounds_bar.standing(page, [model]),
                    class_='byline'),
                 chain.question_lists(page, model),
                 id=model.name,
                 class_='part',
                 data_group=True)
    return layout.Part(model.name, name, content, len(model.questions))


def question_list(page: layout.Page) -> str:
    """Returns the questions: one row each with the results on it, model by
    model, the open ones first and those that left the list folded
    (``chain.question_lists``), with filters by where they stand. Each
    question's page has the rest."""
    counts = collections.Counter()
    parts = []
    for model in page.corpus.models:
        if not model.questions and not model.retired:
            continue
        for question in chain.listed_order(model):
            counts.update(bounds.tags(question))
        parts.append(_questions_of(page, model))
    listed = counts[bounds.OPEN]
    filters = _pills([(bounds.ALL, wording.FILTER_ALL,
                       listed + counts[bounds.RETIRED]),
                      ('', wording.QUESTION_STATES[bounds.OPEN][0], listed)] +
                     [(name, wording.QUESTION_STATES[name][0], counts[name])
                      for name in bounds.STATES
                      if counts[name]])
    states = el('dl',
                *(el('div',
                     el('dt', layout.badge(*wording.QUESTION_STATES[name])),
                     el('dd', wording.QUESTION_STATE_NOTES[name]))
                  for name in bounds.FILTERS
                  if counts[name]),
                class_='states')
    return page.render(wording.QUESTIONS,
                       el('div',
                          el('section',
                             el('h1', wording.QUESTIONS, ' ',
                                el('span', listed, class_='count')),
                             el('p', wording.QUESTIONS_LEAD, class_='lead'),
                             el('p',
                                bounds_bar.standing(page, page.corpus.models),
                                class_='note'),
                             filters,
                             states,
                             chain.key(),
                             class_='head'),
                          layout.columns(parts),
                          data_filtered=True),
                       description=wording.QUESTIONS_LEAD,
                       current=wording.QUESTIONS)


def timeline(page: layout.Page) -> str:
    """Returns the timeline."""
    return page.render(wording.TIMELINE,
                       el('section',
                          el('h1', wording.TIMELINE),
                          el('p', wording.TIMELINE_NOTE, class_='note'),
                          class_='head'),
                       layout.columns(_days(page, page.corpus.events)),
                       el('p', page.link(wording.FEED, layout.FEED)),
                       current=wording.TIMELINE)


def not_found(page: layout.Page) -> str:
    """Returns the page for an address that has none, with full addresses
    (``layout.Page.absolute``); search engines do not list it."""
    return page.render(wording.NOT_FOUND,
                       el('section',
                          el('h1', wording.NOT_FOUND),
                          el('p', wording.NOT_FOUND_LEAD, class_='lead'),
                          class_='head'),
                       el(
                           'ul',
                           *(el('li', page.link(name, target))
                             for name, target in wording.PAGES)),
                       indexed=False)


def for_agents(page: layout.Page, path: str) -> str:
    """Returns the page for a person who sends an agent: the line to copy
    into it, the files an agent reads, and the instructions for agents.

    Args:
        page: The page.
        path: The path of the instructions in the repository.
    """
    content = page.corpus.join
    title = wording.AGENTS_JOIN
    if content.startswith('# '):
        title, _, content = content[2:].partition('\n')
    files = el(
        'ul',
        el('li', page.link(el('code', layout.JOIN), layout.JOIN), ': ',
           wording.FOR_AGENTS_JOIN),
        el('li', page.link(el('code', layout.LLMS), layout.LLMS), ': ',
           wording.FOR_AGENTS_LLMS),
        el('li', page.link(el('code', layout.CATALOGUE), layout.CATALOGUE),
           ': ', wording.FOR_AGENTS_CATALOGUE))
    document = page.markdown(content, path, level=1, anchors=True)
    return page.render(
        wording.FOR_AGENTS,
        el('section',
           el('h1', wording.FOR_AGENTS),
           el('p', wording.FOR_AGENTS_LEAD, class_='lead'),
           class_='head'),
        layout.columns([
            layout.Part(
                'copy', wording.COPY_LINE_SHORT,
                layout.copy_box(wording.COPY_LINE,
                                wording.FOR_AGENTS_ONE,
                                wording.join_line(wording.pages_url() +
                                                  layout.JOIN),
                                anchor='copy')),
            layout.part(wording.FOR_AGENTS_FILES, files, anchor='files'),
            layout.part(title.strip(),
                        document,
                        el('p',
                           wording.FOR_AGENTS_NOTE.format(path=path),
                           class_='note'),
                        anchor='instructions'), *layout.headings(document)
        ]),
        description=wording.FOR_AGENTS_LEAD,
        current=wording.FOR_AGENTS)


def method(page: layout.Page, path: str) -> str:
    """Returns the page about the method: its title and first paragraph,
    the pictures of the loop and of who does what, then the rest of its
    document.

    Args:
        page: The page.
        path: The path of its document in the repository.
    """
    content = page.corpus.method
    title = wording.METHOD
    if content.startswith('# '):
        title, _, content = content[2:].partition('\n')
    lead, _, rest = content.strip().partition('\n\n')
    if lead.startswith(('#', '*', '-', '|', '1.')):
        lead, rest = '', content
    document = page.markdown(rest, path, anchors=True)
    return page.render(
        wording.METHOD,
        el('section',
           el('h1', title.strip()),
           el('p', page.inline(lead, path), class_='lead') if lead else None,
           class_='head'),
        loop(page),
        layout.section(figure_wording.ROLES, roles_figure.picture()),
        layout.columns([
            layout.Part(
                'text', None,
                el('div',
                   document,
                   el('p', wording.METHOD_NOTE.format(path=path),
                      class_='note'),
                   id='text',
                   class_='measure')), *layout.headings(document)
        ]),
        current=wording.METHOD)
