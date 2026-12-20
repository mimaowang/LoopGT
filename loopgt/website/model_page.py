"""The page of a model: what came of it, then its technical details.

It names the paper that the model is from and says who reviewed it. First
stand the questions, the results on them and the statements of the paper that
the model reproduced, with what writing it showed and the papers cited around
it. Then come its other targets, the records of the pipeline that built it and
every agent run.
"""

from collections.abc import Sequence
import re

from loopgt.core import paths
from loopgt.records import frontier
from loopgt.records import ledger
from loopgt.records import paper_runs
from loopgt.records import sources
from loopgt.records import statement
from loopgt.website import chain
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website.markup import join
from loopgt.website import models
from loopgt.website import paper_page
from loopgt.website import preprint_page
from loopgt.website import runs
from loopgt.website import wording

# A longer reason is folded under its first sentence (``_reason``).
_LONG = 240
# How the text of a target begins that names itself (``_stated``).
_NAMED = re.compile(
    r'`Stmt_\w+`(?: says that | (?:restates|is) \[[^\]]+\], |: )')


def _sources(page: layout.Page, model: models.Model) -> list[markup.Html]:
    """Returns the paper that a model is from, with its authors and where to
    read it, then its other sources; or that there is none."""
    source = page.corpus.source_of(model.name)
    if source is None:
        return [el('p', wording.MODEL_NO_SOURCE, class_='byline')]
    byline = ' · '.join(filter(None, (', '.join(source.names), source.venue)))
    links = paper_page.identifiers(source.texts[0])
    return [
        el('p',
           wording.FROM,
           page.paper(source, page.title(source)),
           class_='lead'),
        el('p', byline, class_='byline'),
        el('p', join(*links, sep=' · ')) if links else markup.Html(''),
        *(el('p', wording.ALSO_FROM, page.cited(other))
          for other in page.corpus.second_sources(model)),
    ]


def _head(page: layout.Page, model: models.Model) -> markup.Html:
    tags = [
        layout.badge(wording.model_review(model.level),
                     layout.level_colour(model.level)),
        layout.badge(wording.reproduced(model.proved, len(model.calibration)),
                     'green') if model.calibration else None,
    ]
    if model.stale:
        tags.insert(1, layout.badge(wording.STALE, 'amber'))
    return el('section',
              el('p',
                 page.link(wording.MODELS, layout.MODELS),
                 ' / ',
                 el('code', model.name),
                 class_='crumbs'),
              el('h1', model.short_title),
              *_sources(page, model),
              el('p', join(*(tag for tag in tags if tag), sep=' ')),
              el('p', wording.stale(model.stale), class_='note')
              if model.stale else None,
              el('p',
                 wording.RECHECK,
                 ': ',
                 layout.recheck(page, model.recheck),
                 class_='note') if model.recheck else None,
              paper_page.numbers(page, page.corpus.source_of(model.name),
                                 [model]),
              class_='head')


def _stated(target: models.Target) -> str:
    """Returns the statement of a target without its name in Lean, which the
    table shows in a column of its own: "`Stmt_x` restates [A], Theorem 1:
    for ..." is "Theorem 1: for ...", and "`Stmt_x` says that for ..." is "For
    ...". Any other text stays as it is."""
    found = _NAMED.match(target.text)
    if found is None:
        return target.text
    rest = target.text[found.end():]
    return rest[:1].upper() + rest[1:]


def _targets(page: layout.Page, model: models.Model,
             found: Sequence[models.Target]) -> markup.Html:
    """Returns a table of statements of a model with their Lean theorems and
    whether Lean proved them."""
    base = models.path(model.name, ledger.CALIBRATION_NAME)
    rows = [
        el(
            'tr', el('td', page.inline(_stated(target), base)),
            el('td', el('code', layout.breakable(target.name))),
            el(
                'td',
                layout.badge(wording.PROVED, 'green') if target.is_proved else
                layout.badge(wording.NOT_PROVED, 'amber'))) for target in found
    ]
    return layout.table(
        (wording.STATEMENT, wording.LEAN_THEOREM, wording.PROOF), rows)


def _reproduced(page: layout.Page, model: models.Model) -> layout.Part | None:
    """Returns the statements of its source that a model proved; None if it
    has none."""
    if not model.calibration:
        return None
    sourced = page.corpus.source_of(model.name) is not None
    return layout.part(wording.reproduced(model.proved, len(model.calibration)),
                       el('p',
                          f'{wording.REPRODUCED_NOTE} ' if sourced else None,
                          wording.CALIBRATION_NOTE,
                          class_='note'),
                       _targets(page, model, model.calibration),
                       el('p',
                          wording.COMPARED_BY,
                          layout.badge(wording.LEVELS[model.level],
                                       layout.level_colour(model.level)),
                          class_='note') if sourced else None,
                       anchor='reproduced',
                       name=wording.REPRODUCED)


def _others(page: layout.Page, model: models.Model) -> layout.Part | None:
    others = [t for t in model.targets if not t.is_calibration]
    if not others:
        return None
    return layout.part(wording.OTHER_TARGETS,
                       el('p', wording.OTHER_TARGETS_NOTE, class_='note'),
                       _targets(page, model, others),
                       anchor='targets',
                       number=len(others))


def _findings(page: layout.Page, model: models.Model) -> layout.Part | None:
    """Returns the findings, each folded under its title and with its id;
    None if there are none."""
    if not model.findings:
        return None
    base = models.path(model.name, ledger.FINDINGS_NAME)
    content = []
    for kind in model.kinds:
        content.append(
            el('h3', page.inline(kind.title, base), f': {len(kind.findings)}'))
        content += [
            el('details',
               el('summary', page.inline(finding.title, base)),
               page.markdown(finding.body, base, level=3),
               id=finding.anchor) for finding in kind.findings
        ]
    return layout.part(wording.FINDINGS_ABOUT,
                       el('p',
                          wording.FINDINGS_NOTE,
                          ' ',
                          layout.badge(wording.NOT_REVIEWED, 'amber'),
                          class_='note'),
                       *content,
                       anchor='findings',
                       name=wording.FINDINGS_BADGE,
                       number=model.findings)


def _around(page: layout.Page, model: models.Model) -> layout.Part | None:
    """Returns the papers cited around a model, folded: those behind its
    open questions, then those that its claims cite."""
    posed, cited = page.corpus.cited_around(model)
    if not posed and not cited:
        return None
    parts = []
    for heading, note, found in ((wording.PAPERS_POSED,
                                  wording.PAPERS_POSED_NOTE, posed),
                                 (wording.PAPERS_CITED,
                                  wording.PAPERS_CITED_NOTE, cited)):
        if not found:
            continue
        rows = []
        for paper, citing in found:
            links = [
                page.link(
                    join(f'{unit.label} · ' if unit.label else None,
                         page.inline(unit.title)),
                    layout.question_path(unit.question_id)) if isinstance(
                        unit, models.Question) else page.result(unit)
                for unit in citing
            ]
            rows.append(
                el(
                    'li', page.link(paper.label, layout.paper_path(paper)),
                    ' · ', el('span', page.title(paper), class_='reftitle'),
                    el('span', ' · ', wording.read(paper.read), class_='unread')
                    if paper.read != sources.FULL else None,
                    el('span', ' — ', join(*links, sep='; '), class_='why')))
        parts += [
            el('h3', f'{heading}: {len(found)}'),
            el('p', note, class_='note'),
            el('ol', *rows, class_='refs')
        ]
    return layout.part(wording.AROUND_HEADING,
                       el('details',
                          el('summary',
                             wording.cited_around(len(posed), len(cited))),
                          *parts,
                          class_='refs'),
                       anchor='around',
                       number=len(posed) + len(cited))


def _text(page: layout.Page, label: str, content: str | None,
          base: str) -> markup.Html | None:
    """A text that a record of a paper keeps, folded, or None."""
    if not content:
        return None
    return el('details', el('summary', label),
              page.markdown(content, base, level=1))


def _tokens(record: dict) -> str | None:
    """The tokens of every run of a paper, by counter."""
    totals: dict[str, int] = {}
    for run in record['runs']:
        for name, count in (run['entry'].get('tokens') or {}).items():
            totals[name] = totals.get(name, 0) + count
    if not totals:
        return None
    return ', '.join(
        wording.counter(name, count) for name, count in totals.items())


def _source(page: layout.Page, model: models.Model,
            source: dict) -> markup.Html:
    """What a paper was built from, by its name. A statement that the model
    keeps is linked, if its file has the digest that the record holds."""
    name = el(
        'code',
        source.get('name') or source.get('description') or
        wording.RUN_NOT_RECORDED)
    for question, digest in model.statements:
        if (source.get('name') == statement.file_name(question) and
                source.get('sha256') == digest):
            return el('a',
                      name,
                      href=wording.file_url(
                          page.corpus.head.hash,
                          statement.path(model.name, question)))
    return name


def _reason(why: str) -> markup.Html:
    """Returns why something was left aside. Of an agent's report, which is
    long, the first sentence, and the whole folded under it."""
    if len(why) <= _LONG:
        return markup.escape(why)
    first = re.split(r'(?<=[.:;]) ', why, maxsplit=1)[0]
    return join(first, el('details', el('summary', wording.PAPER_REPORT), why))


def _paper(page: layout.Page, model: models.Model, record: dict) -> markup.Html:
    """One record of a paper."""
    base = paper_runs.path(model.name, record['branch'])
    source = record['source'] or {}
    merged = sum(1 for stage in record['stages'] if stage['merged'])
    not_merged = [(entry, claim) for entry in record['candidates']
                  if not entry['merged'] for claim in entry['claims']]
    rows = [
        el('li', el('code', claim['claim']), ': ', claim['verdict'] or '-',
           ', ', claim['grade'] or '-', '. ', _reason(entry['why']),
           _text(page, wording.PAPER_CLAIM, claim['claim_text'], base),
           _text(page, wording.PAPER_REVIEW, claim['review'], base),
           _text(page, wording.PAPER_LESSON, claim['negative_example'], base))
        for entry, claim in not_merged
    ]
    rows += [
        el('li', wording.PAPER_NO_CLAIM, ': ', el('code', entry['run_id']),
           _text(page, wording.PAPER_NO_CLAIM, entry['no_claim'], base))
        for entry in record['candidates']
        if entry['no_claim']
    ]
    aside = [
        el('li', el('code', entry['unit'] or entry['branch']), ': ',
           _reason(entry['why']),
           _text(page, wording.PAPER_REVIEW, entry['review'], base))
        for entry in record['aside']
        if not (entry['unit'] and ':' in entry['unit'])
    ]
    tokens = _tokens(record)
    return el('article',
              el('h3', el('code', record['branch'])),
              el('p',
                 layout.time(record['recorded']),
                 ' · ',
                 wording.PAPER_SOURCE,
                 ': ',
                 _source(page, model, source),
                 ' · ',
                 wording.paper_facts(merged, len(record['stages']),
                                     len(record['runs'])),
                 f' · {tokens}' if tokens else None,
                 class_='small'),
              el('h4', wording.PAPER_NOT_MERGED) if rows else None,
              el('ul', *rows) if rows else None,
              el('h4', wording.PAPER_ASIDE) if aside else None,
              el('ul', *aside) if aside else None,
              el(
                  'p', wording.PAPER_QUESTIONS, ': ',
                  join(*(el('code', question)
                         for question in record['questions_not_sealed']),
                       sep=', ')) if record['questions_not_sealed'] else None,
              class_='paper-run')


def _papers(page: layout.Page, model: models.Model) -> layout.Part | None:
    """The section of the records of the papers built on a model."""
    if not model.papers:
        return None
    return layout.part(
        wording.MODEL_PAPERS,
        el('p', wording.MODEL_PAPERS_NOTE, class_='note'),
        *(_paper(page, model, record) for record in model.papers),
        anchor='papers',
        number=len(model.papers))


def render(page: layout.Page, model: models.Model) -> str:
    """Returns the page of a model."""
    source = page.corpus.source_of(model.name)
    about = None
    if model.about:
        about = layout.part(wording.ABOUT_MODEL,
                            page.markdown(
                                model.about,
                                models.path(model.name, frontier.NAME)),
                            anchor='about')
    parts = [
        paper_page.graph_part(page, source) if source else None,
        chain.part(page, model),
        _reproduced(page, model), about,
        _findings(page, model),
        _around(page, model),
        _others(page, model),
        _papers(page, model),
        runs.part(model.runs, wording.RUNS_OF_MODEL,
                  f'{paths.DOMAINS_DIR}/{model.name}', model.published,
                  page.corpus.head.hash)
    ]
    return page.render(model.short_title,
                       _head(page, model),
                       layout.columns(
                           parts, preprint_page.about_model(page, model.name),
                           paper_page.yours() if source else None),
                       description=model.title,
                       current=wording.MODELS)
