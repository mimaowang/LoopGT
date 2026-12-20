"""Tests for the papers that the project wrote, on the site."""

import hashlib
import json
import pathlib
import re
import tempfile
import unittest

from loopgt.records import webtext
from loopgt.records import writeups
from loopgt.website import build
from loopgt.website import gitlog
from loopgt.website import links
from loopgt.website import preprint_wording
from loopgt.website import preprints
from tests import website_fixture as fixture

_NAME = 'tree_bounds'
_TOP = f'{writeups.DIR}/{_NAME}'
_TITLE = 'Bounds for the ratio of trees'
_TEXT = '''\
<section class="abstract" id="abstract">
<p>We bound the ratio, see <a href="#theorem-1">Theorem 1</a>.</p>
</section>
<h2 id="section-1"><span class="counter">1</span> Introduction</h2>
<section class="statement" id="theorem-1">
<p><strong>Theorem 1.</strong> The ratio is at most 2.</p>
</section>
<figure class="figure" id="figure-1">
<img src="figure-1.svg" alt="Figure 1">
<figcaption><strong>Figure 1.</strong> A tree.</figcaption>
</figure>
'''
_FIGURE = '<svg xmlns="http://www.w3.org/2000/svg"/>'


def _pdf(words: str) -> str:
    return f'%PDF-1.5 /Type /Page {words}'


def _paper(*versions: tuple[str, str],
           name: str = _NAME,
           title: str = _TITLE,
           text: str = _TEXT) -> dict[str, str]:
    """The files of a paper, whose PDF is that of the last version.

    Args:
        versions: The content and the changes of each version.
        name: The name of its folder.
        title: Its title.
        text: Its web text, or '' for none.
    """
    top = f'{writeups.DIR}/{name}'
    web = {webtext.TEXT_NAME: text, 'figure-1.svg': _FIGURE} if text else {}
    listed = tuple(
        writeups.Version('2026-12-11',
                         hashlib.sha256(_pdf(words).encode()).hexdigest(),
                         changes) for words, changes in versions)
    facts = writeups.Facts(
        name=name,
        title=title,
        domain='toy',
        results=('better_bound',),
        numbers={'better_bound': '1'},
        sha256=listed[-1].sha256,
        web=writeups.web_digest({
            name: content.encode() for name, content in web.items()
        }) if text else '',
        versions=listed)
    row = writeups.Row('better_bound', 'Trees: a better bound', 'LoopGT.Toy.x',
                       '-', 'L1', 'agent', 'verified')
    files = {
        f'{top}/README.md': writeups.readme([row], facts),
        f'{top}/paper.pdf': _pdf(versions[-1][0]),
    }
    for file_name, content in web.items():
        files[f'{top}/{webtext.DIR}/{file_name}'] = content
    return files


class NumberTest(unittest.TestCase):
    """The number of a paper, from the history."""

    def test_the_month_and_the_place_in_it(self):
        commits = [
            gitlog.Commit(
                '1' * 40, '2026-12-11T17:31:00Z',
                (f'{writeups.DIR}/b/paper.pdf', f'{writeups.DIR}/a/paper.pdf')),
            gitlog.Commit(
                '2' * 40, '2026-12-16T10:00:00Z',
                (f'{writeups.DIR}/a/paper.pdf', f'{writeups.DIR}/c/paper.pdf')),
            gitlog.Commit('3' * 40, '2027-01-02T10:00:00Z',
                          (f'{writeups.DIR}/d/paper.pdf',)),
        ]
        found = preprints.numbered(commits)
        self.assertEqual({
            name: number for name, (number, _) in found.items()
        }, {
            'a': '2612.0001',
            'b': '2612.0002',
            'c': '2612.0003',
            'd': '2701.0001'
        })
        self.assertEqual([commit.hash[0] for commit in found['a'][1]],
                         ['1', '2'])

    def test_the_pages_of_a_pdf(self):
        self.assertEqual(
            preprints.pages(b'%PDF /Type /Page x /Type /Pages /Type/Page y'), 2)
        self.assertEqual(preprints.pages(b'%PDF'), 0)


class PreprintsTest(fixture.SiteTestCase):
    """A paper about the result ``better_bound``, in two versions."""

    def setUp(self):
        super().setUp()
        self.commit(_paper(('one', 'First version.')))
        self.commit(
            _paper(('one', 'First version.'), ('two', 'A shorter proof.')))
        self.number = self.corpus().preprints[0].number

    def _broken(self, files: dict[str, str | bytes]) -> list[str]:
        """The links of a site that lead nowhere."""
        with tempfile.TemporaryDirectory() as name:
            out = pathlib.Path(name)
            build.save(files, out)
            return links.broken(out)

    def test_every_version_has_its_pdf(self):
        files = build.files(self.corpus())
        one, two = _pdf('one').encode(), _pdf('two').encode()
        self.assertEqual(files[f'pdf/{self.number}v1.pdf'], one)
        self.assertEqual(files[f'pdf/{self.number}v2.pdf'], two)
        self.assertEqual(files[f'pdf/{self.number}.pdf'], two)
        page = files[f'abs/{self.number}.html']
        history = page[page.index('id="history"'):]
        self.assertRegex(
            history, r'(?s)v1</a>: First version\..*v2</a> '
            r'\(this version\): A shorter proof\.')
        self.assertIn(f'pdf/{self.number}v1.pdf"', history)
        self.assertIn(f'loopgt:{self.number}v2', page)

    def test_a_version_that_no_commit_holds_yet(self):
        self.write(
            _paper(('one', 'First version.'), ('two', 'A shorter proof.'),
                   ('three', 'New layout.')))
        last = self.corpus().preprints[0].last
        self.assertEqual((last.number, last.at[:10], last.commit),
                         (3, '2026-12-11', ''))
        files = build.files(self.corpus())
        self.assertEqual(files[f'pdf/{self.number}.pdf'],
                         _pdf('three').encode())

    def test_a_version_that_is_nowhere(self):
        self.write(_paper(('zero', 'First version.'), ('two', 'More.')))
        with self.assertRaisesRegex(
                Exception, 'no commit of the history has the PDF of v1'):
            self.corpus()

    def test_a_new_paper_has_no_number_before_its_commit(self):
        self.write(_paper(('x', 'First version.'), name='other_bounds'))
        self.assertEqual(len(self.corpus().preprints), 1)
        self.commit({})
        numbers = [preprint.number for preprint in self.corpus().preprints]
        self.assertEqual(len(set(numbers)), 2)
        self.assertEqual(numbers[-1], self.number)

    def test_the_list_and_the_pages_lead_to_each_other(self):
        corpus = self.corpus()
        files = build.files(corpus)
        self.assertEqual(self._broken(files), [])
        for path in ('preprints.html', 'results/better_bound.html',
                     'models/toy.html'):
            with self.subTest(path=path):
                self.assertIn(_TITLE, files[path])
                self.assertIn(f'abs/{self.number}.html', files[path])
        self.assertIn(f'html/{self.number}.html#theorem-1"',
                      files['results/better_bound.html'])

    def test_no_page_says_more_than_the_records(self):
        files = build.files(self.corpus())
        for path in (f'abs/{self.number}.html', f'html/{self.number}.html',
                     'preprints.html'):
            with self.subTest(path=path):
                self.assertIn(preprint_wording.NOT_REVIEWED, files[path])
                self.assertIn('not a human', files[path])

    def test_the_text(self):
        files = build.files(self.corpus())
        page = files[f'html/{self.number}.html']
        self.assertIn('id="theorem-1"', page)
        self.assertIn(f'src="{self.number}/figure-1.svg"', page)
        self.assertEqual(files[f'html/{self.number}/figure-1.svg'],
                         _FIGURE.encode())
        # In the abstract on its own page a link leads into the text.
        self.assertIn(f'html/{self.number}.html#theorem-1',
                      files[f'abs/{self.number}.html'])

    def test_a_paper_without_a_web_text(self):
        self.commit(
            _paper(('x', 'First version.'), name='other_bounds', text=''))
        found = next(preprint for preprint in self.corpus().preprints
                     if preprint.facts.name == 'other_bounds')
        files = build.files(self.corpus())
        self.assertNotIn(f'html/{found.number}.html', files)
        self.assertIn(preprint_wording.ABSTRACT_IN_PDF,
                      files[f'abs/{found.number}.html'])
        self.assertEqual(self._broken(files), [])

    def test_a_text_with_a_script_is_not_shown(self):
        self.write({
            f'{_TOP}/{webtext.DIR}/{webtext.TEXT_NAME}':
                _TEXT + '<script>alert(1)</script>\n'
        })
        with self.assertRaisesRegex(Exception, 'the element script'):
            self.corpus()

    def test_the_search_finds_it(self):
        files = build.files(self.corpus())
        name = next(
            path for path in files if re.search(r'search.*\.json', path))
        entry, = json.loads(files[name])['preprints']
        self.assertEqual(entry['title'], _TITLE)
        self.assertEqual(entry['url'], f'abs/{self.number}.html')
        self.assertIn('we bound the ratio', entry['words'])


if __name__ == '__main__':
    unittest.main()
