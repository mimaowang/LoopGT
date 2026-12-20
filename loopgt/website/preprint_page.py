"""The pages of the papers that the project wrote, laid out as on arXiv.

The list (``render_list``) has one entry for each paper, by day. Each paper
has a page with its abstract and its data (``render``), its text as a web page
(``render_text``), and its PDF.
"""

import dataclasses
import html
import itertools
import re

from loopgt.core import seal
from loopgt.records import webtext
from loopgt.website import layout
from loopgt.website import markup
from loopgt.website.markup import el
from loopgt.website.markup import join
from loopgt.website import preprint_wording as words
from loopgt.website import preprints
from loopgt.website import results
from loopgt.website import trust
from loopgt.website import wording

_LEVELS = (seal.DRAFT, seal.AGENT, seal.HUMAN)


def files(page: layout.Page,
          preprint: preprints.Preprint) -> dict[str, str | bytes]:
    """Returns the files of a paper, by their paths in the site."""

    def at(path: str) -> layout.Page:
        return dataclasses.replace(page, path=path)

    path = layout.preprint_path(preprint.number)
    found: dict[str,
                str | bytes] = {
                    path: render(at(path), preprint),
                    layout.pdf_path(preprint.number): preprint.last.pdf,
                    **{
                        layout.pdf_path(preprint.number, version.number):
                            version.pdf for version in preprint.versions
                    },
                }
    if preprint.text:
        path = layout.text_path(preprint.number)
        found[path] = render_text(at(path), preprint)
        for name, figure in preprint.figures.items():
            found[_figure_path(preprint, name)] = figure
    return found


def _figure_path(preprint: preprints.Preprint, name: str) -> str:
    return f'{layout.TEXT_DIR}{preprint.number}/{name}'


def _source(page: layout.Page, preprint: preprints.Preprint) -> str:
    """Returns the address of a paper's TeX, at the commit of its version."""
    return wording.directory_url(preprint.last.commit or page.corpus.head.hash,
                                 preprint.latex_path)


def _covered(page: layout.Page,
             preprint: preprints.Preprint) -> list[results.Result]:
    """Returns the results that a paper covers, in its order."""
    found = [page.corpus.result(name) for name in preprint.facts.results]
    return [result for result in found if result is not None]


def _checks(result: results.Result) -> list[markup.Html]:
    """Returns how a result was checked, as its own page says it."""
    level = result.record.trust_level
    return [
        layout.badge(trust.name(level), trust.colour(level)),
        layout.badge(wording.STATEMENT_LEVELS[result.level],
                     layout.level_colour(result.level)),
    ]


def _badges(page: layout.Page, preprint: preprints.Preprint) -> markup.Html:
    """Returns the badges of a paper: those that all its results have, the
    lowest review level for them all, and that no person has reviewed it."""
    covered = _covered(page, preprint)
    levels = {result.record.trust_level for result in covered}
    tags = [
        layout.badge(trust.name(level), trust.colour(level))
        for level in sorted(levels)
    ]
    if covered:
        lowest = min((result.level for result in covered), key=_LEVELS.index)
        tags.append(
            layout.badge(wording.STATEMENT_LEVELS[lowest],
                         layout.level_colour(lowest)))
    tags.append(layout.badge(words.NOT_REVIEWED, 'amber'))
    return el('p', join(*tags, sep=' '), class_='tags')


def _comments(preprint: preprints.Preprint) -> str:
    return words.comments(preprints.pages(preprint.last.pdf),
                          preprint.count('figure'), preprint.count('table'),
                          preprint.count('reference'))


def _ways(page: layout.Page, preprint: preprints.Preprint) -> markup.Html:
    """Returns the links to the forms of a paper, as a line of the list."""
    number = preprint.number
    ways = [page.link(words.ABSTRACT_PAGE, layout.preprint_path(number))]
    if preprint.text:
        ways.append(page.link(words.HTML, layout.text_path(number)))
    ways += [
        page.link(words.PDF, layout.pdf_path(number)),
        el('a', words.TEX, href=_source(page, preprint)),
    ]
    return join('[', join(*ways, sep=', '), ']')


def _model(page: layout.Page, preprint: preprints.Preprint) -> markup.Html:
    """Returns a link to the model that a paper is about, by its title."""
    model = page.corpus.model(preprint.facts.domain)
    if model is None:
        return markup.escape(preprint.facts.domain)
    return page.link(model.short_title, layout.model_path(model.name))


def _entry(page: layout.Page, preprint: preprints.Preprint,
           place: int) -> markup.Html:
    """Returns the entry of a paper in the list."""
    number = preprint.number
    revised = None
    if len(preprint.versions) > 1:
        revised = join(f'v{preprint.last.number}, ',
                       layout.time(preprint.last.at))
    return el('article',
              el('p',
                 el('span', f'[{place}]', class_='place'),
                 ' ',
                 page.link(words.label(number),
                           layout.preprint_path(number),
                           class_='mono'),
                 ' ',
                 _ways(page, preprint),
                 class_='ways'),
              el(
                  'div',
                  el(
                      'h3',
                      page.link(preprint.title,
                                layout.preprint_path(number),
                                class_='title')),
                  el('p', words.AUTHOR, class_='byline'),
                  layout.definitions(
                      ((words.COMMENTS, _comments(preprint)),
                       (words.FORMAL_PROOF,
                        words.formal_proof(len(preprint.facts.results))),
                       (words.MODEL, _model(page, preprint)),
                       (words.REVISED, revised)),
                      class_='said'), _badges(page, preprint)),
              class_='entry',
              id=f'p{number}')


def render_list(page: layout.Page) -> str:
    """Returns the list of the papers, the newest first, by day."""
    found = page.corpus.preprints
    places = itertools.count(1)
    days = [
        layout.section(el('time', day, datetime=day),
                       *(_entry(page, preprint, next(places))
                         for preprint in those),
                       anchor=f'd{day}')
        for day, those in itertools.groupby(
            found, key=lambda preprint: preprint.submitted[:10])
    ]
    note = el('p', words.NOT_REVIEWED_LIST, class_='warning') if found else None
    return page.render(
        wording.PREPRINTS,
        el('section',
           el('h1', wording.PREPRINTS),
           el('p', words.LEAD, class_='lead'),
           note,
           class_='head'),
        el('div',
           el('p',
              words.total(len(found)) if found else words.NONE_YET,
              class_='note'),
           *days,
           class_='entries'),
        el('p',
           words.FRAMEWORK,
           el('a', words.FRAMEWORK_ID, href=wording.PREPRINT_URL),
           '.',
           class_='note framework'),
        description=words.LEAD,
        current=wording.PREPRINTS)


# --- The page of a paper --------------------------------------------------


def _head(page: layout.Page, preprint: preprints.Preprint, *more:
          object) -> markup.Html:
    """Returns the top of a paper's page and of its text."""
    last = preprint.last
    when = join(words.LISTED_ON, layout.time(preprint.submitted))
    if last.number > 1:
        when = join(when, ' (v1), ', words.LAST_REVISED, ' ',
                    layout.time(last.at), f' ({words.THIS_VERSION}, ',
                    f'v{last.number})')
    return el('section',
              el('p',
                 page.link(wording.PREPRINTS, layout.PREPRINTS),
                 ' / ',
                 el('code', words.label(preprint.number)),
                 class_='crumbs'),
              el('h1', preprint.title),
              el('p', words.AUTHOR, class_='byline'),
              el('p', when, class_='note'),
              _badges(page, preprint),
              *more,
              class_='head')


def _links(page: layout.Page, preprint: preprints.Preprint,
           here: str) -> list[markup.Html]:
    """Returns the links to the forms of a paper but the one that is shown."""
    number = preprint.number
    ways = [
        (words.VIEW_ABSTRACT, layout.preprint_path(number), True),
        (words.VIEW_HTML, layout.text_path(number), bool(preprint.text)),
        (words.VIEW_PDF, layout.pdf_path(number), True),
    ]
    found = [
        page.link(name, path)
        for name, path, there in ways
        if there and path != here
    ]
    return [*found, el('a', words.VIEW_TEX, href=_source(page, preprint))]


def _buttons(page: layout.Page, preprint: preprints.Preprint) -> markup.Html:
    """Returns the links to the forms of a paper in one row."""
    return el('p', *_links(page, preprint, page.path), class_='actions')


def _placed(page: layout.Page, preprint: preprints.Preprint,
            text: str) -> markup.Html:
    """Returns a piece of a paper's text for a page of the site: its links
    lead to the page of the text, and its figures come from their folder.

    The text is HTML that ``webtext.problems`` checked when it was read.
    """
    home = layout.text_path(preprint.number)
    if page.path != home:
        text = text.replace('href="#', f'href="{page.url(home)}#')
        text = re.sub(r' id="[^"]*"', '', text)
    folder = page.url(_figure_path(preprint, ''))
    return markup.Html(text.replace('src="', f'src="{folder}/'))


def _covers(page: layout.Page, preprint: preprints.Preprint) -> layout.Part:
    """Returns the table of the results that a paper covers."""
    rows = []
    for result in _covered(page, preprint):
        number = preprint.facts.numbers.get(result.result_id, '')
        called = words.theorem(number)
        if f'id="theorem-{number}"' in preprint.text:
            called = page.link(
                called, f'{layout.text_path(preprint.number)}#theorem-{number}')
        rows.append(
            el('tr', el('th', called, scope='row'), el('td',
                                                       page.result(result)),
               el('td', join(*_checks(result), sep=' '))))
    return layout.part(words.RESULTS,
                       el('p', words.RESULTS_NOTE, class_='note'),
                       layout.table(words.COLUMNS, rows),
                       anchor='results')


def _history(page: layout.Page, preprint: preprints.Preprint) -> layout.Part:
    """Returns the versions of a paper, each with its PDF and with what was
    new in it."""
    rows = [
        el(
            'li', layout.time(version.at, minutes=bool(version.commit)),
            el(
                'span',
                page.link(f'v{version.number}',
                          layout.pdf_path(preprint.number, version.number)),
                f' ({words.THIS_VERSION})'
                if version is preprint.last else None, ': ', version.changes))
        for version in preprint.versions
    ]
    return layout.part(words.HISTORY,
                       el('p', words.HISTORY_NOTE, class_='note'),
                       el('ol', *rows, class_='events'),
                       anchor='history')


def _neighbours(page: layout.Page, preprint: preprints.Preprint) -> markup.Html:
    """Returns the links to the paper before and after a paper."""
    found = page.corpus.preprints
    at = found.index(preprint)
    rows = [
        el(
            'li', name,
            page.link(words.label(found[place].number),
                      layout.preprint_path(found[place].number),
                      title=found[place].title))
        for name, place in ((words.NEWER, at - 1), (words.OLDER, at + 1))
        if 0 <= place < len(found)
    ]
    return layout.section(words.BROWSE,
                          el('ul',
                             *rows,
                             el('li', page.link(words.ALL, layout.PREPRINTS)),
                             class_='links'),
                          class_='side boxed')


def _access(page: layout.Page, preprint: preprints.Preprint) -> markup.Html:
    """Returns the box with the forms of a paper and its licence."""
    return layout.section(
        words.ACCESS,
        el('ul',
           *(el('li', link) for link in _links(page, preprint, page.path)),
           class_='links'),
        el('p', el('a', words.LICENCE, href=words.LICENCE_URL), class_='note'),
        class_='side boxed')


def _details(page: layout.Page, preprint: preprints.Preprint) -> layout.Part:
    """Returns the data of a paper."""
    number, last = preprint.number, preprint.last
    cited = join(el('code', words.label(number)), words.OR,
                 el('code', words.label(number, last.number)),
                 words.FOR_THIS_VERSION)
    rows = (
        (words.COMMENTS, _comments(preprint)),
        (words.MODEL, _model(page, preprint)),
        (words.FORMAL_PROOF, words.formal_proof(len(preprint.facts.results))),
        (words.CITE_AS, cited),
        (words.CHECKSUM, el('code', preprint.facts.sha256)),
    )
    return layout.part(words.DETAILS,
                       layout.definitions(rows, class_='uses boxed'),
                       anchor='details')


def _bibtex(preprint: preprints.Preprint) -> layout.Part:
    """Returns the entry for a bibliography, with a button that copies it."""
    number = preprint.number
    entry = words.bibtex(number, preprint.last.number, preprint.title,
                         preprint.last.at[:4],
                         wording.pages_url() + layout.preprint_path(number))
    return layout.part(words.BIBTEX,
                       el('div',
                          el('code', entry),
                          layout.copy_button(),
                          class_='copyline entryline'),
                       anchor='bibtex')


def render(page: layout.Page, preprint: preprints.Preprint) -> str:
    """Returns the page of a paper: its abstract and its data."""
    abstract = webtext.abstract(preprint.text) if preprint.text else None
    shown = (el('div', _placed(page, preprint, abstract), class_='paper')
             if abstract else el('p', words.ABSTRACT_IN_PDF, class_='note'))
    parts = [
        layout.part(words.ABSTRACT, shown, anchor='abstract'),
        _details(page, preprint),
        _covers(page, preprint),
        _history(page, preprint),
        _bibtex(preprint),
    ]
    return page.render(
        preprint.title,
        _head(page, preprint, _buttons(page, preprint)),
        layout.columns((dataclasses.replace(part, name=None) for part in parts),
                       _access(page, preprint), _neighbours(page, preprint)),
        description=re.sub(r'\s+', ' ', plain(abstract or '')) or words.LEAD,
        current=wording.PREPRINTS)


def plain(text: str) -> str:
    """Returns a piece of a paper's text without its markup."""
    return html.unescape(re.sub(r'<[^>]*>', '', text)).strip()


def render_text(page: layout.Page, preprint: preprints.Preprint) -> str:
    """Returns the text of a paper, with its contents beside it."""
    abstract = _placed(page, preprint, webtext.abstract(preprint.text) or '')
    body = _placed(page, preprint, webtext.body(preprint.text))
    document = el('article',
                  el('section',
                     el('h2', words.ABSTRACT),
                     abstract,
                     class_='abstract',
                     id=webtext.ABSTRACT),
                  body,
                  class_='paper',
                  id='text')
    contents = [
        layout.Part(webtext.ABSTRACT, words.ABSTRACT, markup.Html('')),
        *layout.headings(body)
    ]
    return page.render(
        preprint.title,
        _head(page, preprint, _buttons(page, preprint),
              el('p', words.NOT_REVIEWED_NOTE, class_='warning')),
        layout.columns([layout.Part('text', None, document), *contents]),
        description=words.LEAD,
        current=wording.PREPRINTS)


def written_up(page: layout.Page, result_id: str) -> markup.Html | None:
    """Returns the papers that cover a result, each with the theorem that
    states it; None if there is none."""
    found = []
    for preprint in page.corpus.preprints:
        if result_id not in preprint.facts.results:
            continue
        number = preprint.facts.numbers.get(result_id, '')
        path = layout.preprint_path(preprint.number)
        if f'id="theorem-{number}"' in preprint.text:
            path = f'{layout.text_path(preprint.number)}#theorem-{number}'
        found.append(
            join(
                page.link(preprint.title,
                          layout.preprint_path(preprint.number)), ', ',
                page.link(words.theorem(number), path)))
    return join(*found, sep=markup.Html('<br>')) if found else None


def about_model(page: layout.Page, name: str) -> markup.Html | None:
    """Returns the box with the papers about a model; None without any."""
    found = [
        el('li', page.link(preprint.title,
                           layout.preprint_path(preprint.number)), ' ',
           el('span', words.label(preprint.number), class_='note'))
        for preprint in page.corpus.preprints
        if preprint.facts.domain == name
    ]
    if not found:
        return None
    return layout.section(words.WRITTEN_UP,
                          el('ul', *found, class_='links'),
                          class_='side boxed')
