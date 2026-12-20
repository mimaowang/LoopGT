"""The page of a result."""

from loopgt.core import paths
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import sources
from loopgt.website import bounds
from loopgt.website import bounds_bar
from loopgt.website import history
from loopgt.website import informal_view
from loopgt.website import layout
from loopgt.website import markdown
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website.markup import join
from loopgt.website import models
from loopgt.website import notation
from loopgt.website import preprint_page
from loopgt.website import preprint_wording
from loopgt.website import relations
from loopgt.website import results
from loopgt.website import runs
from loopgt.website import text
from loopgt.website import trust
from loopgt.website import wording

# A formal statement of more lines scrolls in its place.
_LONG = 28
# A longer history is folded.
_EVENTS = 8


def _head(page: layout.Page, result: results.Result) -> markup.Html:
    """Returns the top of the page: how the result was checked, who reviewed
    its statement, how it was judged and when it was sealed, each a badge."""
    record = result.record
    tags = [
        layout.badge(trust.name(record.trust_level),
                     trust.colour(record.trust_level)),
        layout.badge(wording.STATEMENT_LEVELS[result.level],
                     layout.level_colour(result.level)),
        layout.badge(wording.SOLUTION_BADGE)
        if result.solution and result.grade is None else layout.badge(
            wording.graded(result.grade), layout.grade_colour(result.grade)),
    ]
    if result.stale:
        tags.append(layout.badge(wording.STALE, 'amber'))
    if result.is_rejected:
        tags.append(layout.badge(wording.REJECTED, 'amber'))
    elif result.informal is not None:
        # No machine verifies it: its state says what has become of it.
        tags.append(informal_view.badge(result))
    elif not result.is_proved:
        tags.append(layout.badge(wording.NOT_VERIFIED, 'amber'))
    if result.sealed is not None:
        tags.append(
            layout.badge(wording.SEALED_ON.format(date=result.sealed.at[:10])))
    return el('section',
              el('p',
                 page.link(wording.RESULTS, layout.RESULTS),
                 ' / ',
                 page.model(record.domain),
                 ' / ',
                 el('code', layout.breakable(result.result_id)),
                 class_='crumbs'),
              el('h1', result.title),
              el('p', join(*(tag for tag in tags if tag), sep=' ')),
              informal_view.banner(page, result),
              class_='head')


def _file_link(file: results.File) -> markup.Html:
    return el('a',
              wording.file_lines(file.label, file.lines)
              if file.lines else file.label,
              href=wording.file_url(file.commit, file.path))


def _lean(result: results.Result) -> list[markup.Html]:
    """Returns the formal statement, with a link to its file. A long one
    scrolls in its place."""
    found = []
    if result.statement:
        lines = len(result.statement.splitlines())
        found.append(
            el('pre',
               el('code', result.statement),
               tabindex='0' if lines > _LONG else None,
               class_='long' if lines > _LONG else None))
    for file in result.files:
        if file.label == wording.FILE_STATEMENT:
            link = el('a',
                      wording.file_lines(wording.STATEMENT_FILE, file.lines),
                      href=wording.file_url(file.commit, file.path))
            found.append(el('p', link, class_='note'))
    return found


def _solved(page: layout.Page, result: results.Result,
            question: models.Question) -> list[markup.Html]:
    """Returns what a solution says: what it did to its question, the text of
    the question, and where the bounds stand."""
    did = bounds.moves(question.challenge).get(result.result_id)
    stated = question.parts.get(frontier.QUESTION_PART)
    base = models.path(result.record.domain, frontier.NAME)
    title = page.link(
        join(f'{question.label} · ' if question.label else None,
             page.inline(question.title)),
        layout.question_path(question.question_id))
    return [
        el('p', el('strong', did), class_='lead') if did else None,
        el('p', wording.OF_QUESTION, title),
        page.markdown(stated, base) if stated else None,
        bounds_bar.panel(question, None, result.result_id),
        el('p', result.record.claim, class_='note'),
    ]


def _statement(page: layout.Page, result: results.Result) -> layout.Part:
    question = (bounds_bar.question_of(page, result.result_id)
                if result.solution else None)
    if question is not None:
        content = _solved(page, result, question)
    else:
        content = [
            el('p', notation.setting(result.record.claim), class_='lead claim')
        ]
    return layout.part(wording.STATEMENT,
                       *content,
                       *informal_view.statement(page, result),
                       *_lean(result),
                       anchor='statement')


def _literature(page: layout.Page,
                result: results.Result) -> layout.Part | None:
    """Returns the table of what the sources are to the result, in the order
    of the records, then, folded, the others with what was read of them; None
    if the result has none."""
    rows, others = [], []
    for entry in result.entries:
        paper = page.corpus.table.paper_of(entry)
        record = entry.record
        place = join(
            page.link(paper.label,
                      layout.paper_path(paper),
                      title=markdown.plain(paper.title)),
            page.unread(record.get('read'), ' '), _rechecked(result, record))
        uses = record.get('uses') or ()
        for use in uses:
            label = relations.label(use)
            if label is None:
                continue
            value = relations.value(use)
            rows.append(
                el(
                    'tr', el('th', label, scope='row'),
                    el('td', place, ', ' if use.get('place') else '',
                       notation.setting(use.get('place') or '')),
                    el('td', notation.setting(value))))
        if not uses and record.get('note'):
            others.append(
                el('li', place, el('span', record['note'], class_='why')))
    for entry in result.record.unverified_sources:
        rows.append(
            el('tr',
               el('th', wording.NOT_READ_IN_FULL, scope='row'),
               el('td', entry, colspan=2),
               class_='warn'))
    if not rows and not others:
        return None
    table = layout.table((wording.ROLE, wording.SOURCE, wording.GIVES), rows)
    folded = el('details',
                el('summary', wording.OTHER_SOURCES.format(count=len(others))),
                el('ul', *others, class_='sources'))
    return layout.part(wording.LITERATURE,
                       el('p', wording.LITERATURE_NOTE, class_='note'),
                       table if rows else None,
                       folded if others else None,
                       anchor='literature',
                       name=wording.LITERATURE_BADGE)


def _rechecked(result: results.Result, record: dict) -> markup.Html | None:
    """Returns the badge of a source that a recheck read in full, though its
    record says that whoever wrote it did not."""
    if record.get('read') == sources.FULL or not any(
            sources.matches(citation, record) for citation in result.rechecked):
        return None
    return join(' ', layout.badge(wording.READ_IN_RECHECK, 'green'))


def _review(result: results.Result) -> layout.Part | None:
    """Returns the last review."""
    reviews = [e for e in result.events if e.kind == history.REVIEWED]
    if not reviews:
        return None
    last = reviews[-1]
    links = [
        el('a', file.label, href=wording.file_url(file.commit, file.path))
        for file in (result.review, result.literature)
        if file is not None
    ]
    return layout.part(
        wording.REVIEW,
        el('div',
           el(
               'p',
               el('strong',
                  wording.review_round(last.number, last.verdict, last.grade)),
               ' ',
               el('span',
                  wording.agent(wording.ROLE_REVIEWER, last.backend, last.model)
                  if last.backend else None,
                  ' ',
                  layout.time(last.at),
                  class_='aside')),
           el('p', join(*links, sep=' · ')),
           class_='card'),
        anchor='review')


def event_text(event: history.Event, informal: bool = False) -> markup.Html:
    """Returns what happened to a result, for its own page.

    Args:
        event: The event.
        informal: Whether the result is an informal one, whose research is
            a proof that an Informal Prover wrote.
    """
    if event.kind == history.SEALED:
        return markup.escape(wording.EVENT_SEALED)
    if event.kind == history.CHANGED:
        files = text.listing(event.details)
        return markup.escape(wording.EVENT_AFTER.format(files=files))
    if event.kind == history.PUBLISHED:
        return markup.escape(
            wording.EVENT_PUBLISHED.format(
                runs=text.count(event.number, 'run')))
    if event.kind == history.RECHECKED:
        said = wording.EVENT_RECHECKED.format(
            outcome=wording.rechecked(event.verdict, event.grade))
        if event.details:
            said += wording.EVENT_READ.format(
                read=text.count(len(event.details), 'text'))
        return markup.escape(said)
    if event.kind == history.CORRECTED:
        return markup.escape(
            wording.EVENT_CORRECTED.format(
                outcome=wording.reviewed(event.verdict, None)))
    role = trust.PROVER if informal else wording.ROLE_RESEARCHER
    if event.kind == history.REVIEWED:
        role = wording.ROLE_REVIEWER
        what = wording.review_round(event.number, event.verdict, event.grade)
        if event.details:
            changes = '; '.join(event.details)
            what = f'{what} {wording.REQUIRED}{changes}.'
    elif informal:
        what = (trust.EVENT_WRITTEN
                if event.kind == history.PROPOSED else trust.EVENT_REWRITTEN)
    else:
        what = (wording.EVENT_PROPOSED
                if event.kind == history.PROPOSED else wording.EVENT_REVISED)
    who = (el('span',
              wording.agent(role, event.backend, event.model),
              class_='aside') if event.backend else None)
    return join(what, ' ', who)


def _history(result: results.Result) -> layout.Part:
    rows = [
        el('li', layout.time(event.at, minutes=True),
           el('span', event_text(event, result.informal is not None)))
        for event in result.events
    ]
    listed = el('ol', *rows, class_='events')
    if len(rows) > _EVENTS:
        listed = el(
            'details',
            el(
                'summary',
                wording.events(len(rows), result.events[0].at[:10],
                               result.events[-1].at[:10])), listed)
    return layout.part(wording.HISTORY,
                       listed,
                       el('p', wording.HISTORY_NOTE, class_='note'),
                       anchor='history')


def _summary(page: layout.Page, result: results.Result) -> layout.Part | None:
    if not result.summary:
        return None
    base = f'{paths.RESULTS_DIR}/{result.result_id}/{ledger.SUMMARY_NAME}'
    body = result.summary
    if body.startswith('# '):
        body = body.partition('\n')[2]
    return layout.part(wording.SUMMARY,
                       el(
                           'details',
                           el('summary',
                              f'{wording.SUMMARY} ({ledger.SUMMARY_NAME})'),
                           page.markdown(body, base, level=1)),
                       anchor='summary')


def _verification(page: layout.Page, result: results.Result) -> markup.Html:
    record = result.record
    model = page.corpus.model(record.domain)
    sealed = None
    if result.sealed is not None:
        sealed = join(
            result.sealed.at[:10], ' ', result.sealed.at[11:16], ' UTC, ',
            el('a',
               result.sealed.commit[:7],
               href=f'{wording.REPOSITORY_URL}/commit/{result.sealed.commit}',
               class_='mono'))
    rows = [
        (wording.LEAN_THEOREM, el('code', layout.breakable(record.lean_theorem))
         if record.lean_theorem else None),
        (wording.TRUST_LEVEL, trust.name(record.trust_level)),
        (wording.STATUS, record.status),
        *informal_view.rows(page, result),
        (wording.STATEMENT_REVIEW, wording.LEVELS[result.level]),
        (wording.STALE, wording.stale(result.stale) if result.stale else None),
        (wording.MODEL_REVIEW,
         join(wording.LEVELS[model.level], ', ', page.model(model.name))
         if model else None),
        (wording.SEALED_AT, sealed),
        (wording.RECHECK, _check(result, history.RECHECKED)),
        (wording.CORRECTION, _check(result, history.CORRECTED)),
        (preprint_wording.WRITTEN_UP,
         preprint_page.written_up(page, result.result_id)),
    ]
    return layout.section(wording.VERIFICATION,
                          layout.definitions(rows),
                          class_='side boxed')


def _check(result: results.Result, kind: str) -> markup.Html | None:
    """Returns the outcome of a result's last recheck or correction, with
    its date and a link to its file."""
    event = result.last(kind)
    if event is None:
        return None
    if kind == history.RECHECKED:
        said = wording.rechecked(event.verdict, event.grade)
        label = wording.FILE_RECHECK
    else:
        said = wording.reviewed(event.verdict, None)
        label = wording.FILE_CORRECTION
    found = [file for file in result.checks if file.label == label]
    return join(said, ', ', event.at[:10],
                *((' · ', _file_link(found[0])) if found else ()))


def _who(result: results.Result) -> markup.Html:
    record = result.record
    research = history.run_backend(record.research_run)
    review = history.run_backend(record.review_run)
    models_used = [
        e.model
        for e in result.events
        if e.kind == history.REVIEWED and e.number == result.rounds
    ]
    model = (result.sealed.model if result.sealed else
             None) or (models_used[0] if models_used else None)
    rows = [
        (wording.RESEARCH, research or wording.NOT_RECORDED),
        (wording.REVIEW_OF_RECORD, ', '.join(filter(None, (review, model))) or
         wording.NOT_RECORDED),
        (wording.REVIEW_ROUNDS, str(result.rounds)),
        (wording.UNREAD_SOURCES, str(len(record.unverified_sources))),
    ]
    return layout.section(wording.WHO,
                          layout.definitions(rows),
                          class_='side boxed')


def _files(result: results.Result) -> markup.Html:
    note = wording.FILES_SEALED if result.sealed else wording.FILES_BUILT
    if result.sealed and any(
            file.commit != result.files_commit for file in result.files):
        note = wording.FILES_CORRECTED
    return layout.section(
        wording.FILES,
        el('ul',
           *(el('li', _file_link(file)) for file in result.files),
           class_='links'),
        el('p', note, class_='note'),
        class_='side boxed')


def _also(page: layout.Page, result: results.Result) -> markup.Html | None:
    question = (bounds_bar.question_of(page, result.result_id)
                if result.solution else None)
    if result.informal is not None:
        heading, others = informal_view.others(page, result)
    elif question is not None:
        mine = {b.result_id for b in question.challenge.history
               } - {result.result_id}
        others = [r for r in page.corpus.results if r.result_id in mine]
        heading = wording.SOLUTIONS_OF_QUESTION.format(question=question.label)
    else:
        others = [
            other for other in page.corpus.results
            if other.record.domain == result.record.domain and
            other is not result and other.is_claim
        ]
        heading = wording.ALSO_ON_MODEL
    if not others:
        return None
    return layout.section(
        heading,
        el('ul',
           *(el('li', page.result(other)) for other in others),
           class_='links'),
        class_='side')


def render(page: layout.Page, result: results.Result) -> str:
    """Returns the page of a result."""
    note = (wording.RUNS_OF_SOLUTION
            if result.solution else wording.RUNS_OF_RESULT)
    parts = [
        _statement(page, result),
        _literature(page, result),
        _review(result),
        _history(result),
        _summary(page, result),
        # At the commit the site is built from: a run's files can be
        # published after the seal.
        runs.part(result.runs, note, f'{paths.RESULTS_DIR}/{result.result_id}',
                  result.published, page.corpus.head.hash),
    ]
    return page.render(result.title,
                       _head(page, result),
                       layout.columns(parts, _verification(page, result),
                                      _who(result), _files(result),
                                      _also(page, result)),
                       description=result.record.claim,
                       current=wording.RESULTS)
