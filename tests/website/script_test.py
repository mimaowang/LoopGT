"""Tests for what the site's script does beside the search and the theme."""

import json
import pathlib
import shutil
import subprocess
import unittest

_SCRIPT = (pathlib.Path(__file__).resolve().parents[2] / 'loopgt' / 'website' /
           'static' / 'site.js')

# A page with what the script asks for, and what the script does to it.
_PAGE = """
const listeners = {};
const fetched = [];
const pictures = [];
let watch = null;
const options = JSON.parse(process.argv[2]);
globalThis.location = new URL('https://loopgt.example/questions.html?show=open');
Object.defineProperty(globalThis, 'navigator',
                      {value: {connection: {saveData: options.saveData}}});
globalThis.window = {addEventListener: () => {}};
globalThis.document = {
  addEventListener: (kind, listener) => { listeners[kind] = listener; },
  querySelector: () => null,
  querySelectorAll: (selector) =>
      selector === 'svg.hero-name, svg.sketch' ? pictures : [],
  getElementById: () => null,
};
globalThis.fetch = async (url) => { fetched.push(url); };
globalThis.IntersectionObserver = class {
  constructor(listener) { watch = listener; }
  observe(picture) { picture.observed = true; }
};
// Time passes when the test says so.
let waiting = null;
globalThis.setTimeout = (call, wait) => (waiting = {call, wait});
globalThis.clearTimeout = () => { waiting = null; };
const rest = () => { const {call} = waiting || {}; waiting = null; call?.(); };
// The pointer on a link, or on nothing.
const on = (href) => ({target: {
  closest: () => href ? new Proxy(new URL(href), {
    get: (url, name) => url[name]}) : null}});
"""


@unittest.skipUnless(shutil.which('node'), 'node is not installed')
class ScriptTest(unittest.TestCase):
    """Pages fetched ahead, and pictures that rest out of view."""

    def _run(self, code: str, **options) -> object:
        done = subprocess.run([
            'node',
            '-e',
            f'{_PAGE}{code}',
            str(_SCRIPT),
            json.dumps(options),
        ],
                              capture_output=True,
                              text=True,
                              check=True,
                              timeout=60)
        return json.loads(done.stdout)

    _VISIT = """
require(process.argv[1]);
const over = listeners.pointerover, touch = listeners.touchstart;
const seen = [];
const say = () => seen.push(fetched.splice(0));
over?.(on('https://loopgt.example/results.html#x')); say(); rest(); say();
over?.(on('https://loopgt.example/results.html')); rest(); say();
over?.(on('https://loopgt.example/papers.html')); over?.(on(null)); rest(); say();
over?.(on('https://loopgt.example/questions.html?show=open#q3')); rest(); say();
over?.(on('https://elsewhere.example/a.html')); rest(); say();
over?.(on('https://loopgt.example/feed.xml')); rest(); say();
touch?.(on('https://loopgt.example/models.html')); rest(); say();
console.log(JSON.stringify(seen));
"""

    def test_a_page_is_fetched_once_the_pointer_rests_on_its_link(self):
        found = self._run(self._VISIT)
        self.assertEqual(
            found,
            [
                [],  # The pointer has just come.
                ['https://loopgt.example/results.html'],
                [],  # It was fetched already.
                [],  # The pointer only crossed the link.
                [],  # The page itself.
                [],  # Another site.
                [],  # No page.
                ['https://loopgt.example/models.html'],
            ])

    def test_a_reader_who_saves_data_gets_nothing_ahead(self):
        self.assertEqual(self._run(self._VISIT, saveData=True), [[]] * 8)

    def test_an_old_address_takes_a_search_along(self):
        code = """
const went = [];
const at = (url) => {
  globalThis.location = Object.assign(new URL(url), {
    replace: (to) => went.push(to)});
};
const parts = {
  'meta[http-equiv="refresh"]': {},
  'link[rel="canonical"]': {href: 'https://loopgt.example/models.html'},
};
document.querySelector = (selector) => parts[selector] || null;
for (const url of ['papers.html?q=mms&x#a', 'papers.html']) {
  at(`https://loopgt.example/${url}`);
  delete require.cache[require.resolve(process.argv[1])];
  require(process.argv[1]);
}
// A page that has not moved stays, whatever its address asks for.
delete parts['meta[http-equiv="refresh"]'];
at('https://loopgt.example/models.html?q=mms');
delete require.cache[require.resolve(process.argv[1])];
require(process.argv[1]);
console.log(JSON.stringify(went));
"""
        self.assertEqual(self._run(code),
                         ['https://loopgt.example/models.html?q=mms&x#a'])

    def test_a_picture_rests_while_it_is_out_of_view(self):
        found = self._run("""
const did = [];
pictures.push({
  toggleAttribute: (name, value) => did.push([name, value]),
  pauseAnimations: () => did.push('pause'),
  unpauseAnimations: () => did.push('go on'),
});
require(process.argv[1]);
const [target] = pictures;
watch([{target, isIntersecting: false}]);
watch([{target, isIntersecting: true}]);
console.log(JSON.stringify([target.observed, did]));
""")
        self.assertEqual(found, [
            True, [['data-still', True], 'pause', ['data-still', False], 'go on'
                  ]
        ])

    def test_a_filter_opens_the_folds_that_hold_what_it_shows(self):
        # Two groups of questions, the first with a fold. A row is its tags.
        code = """
const {filter} = require(process.argv[1]);
const row = (tags) => ({dataset: {tags}, hidden: false, tags});
const part = (dataset, rows) => ({dataset, rows, hidden: false, open: false,
  querySelector: () => rows.find((row) => !row.hidden) || null});
const rows = [row('all open moved'), row('all open'), row('all left'),
              row('all open')];
const fold = part({fold: ''}, [rows[2]]);
const groups = [part({group: ''}, rows.slice(0, 3)), part({group: ''}, [rows[3]])];
const buttons = ['all', '', 'moved', 'left'].map((show) => ({dataset: {show},
  setAttribute(name, value) { this.pressed = value; }}));
const listed = {querySelectorAll: (selector) => ({
  '[data-show]': buttons, '[data-tags]': rows,
  '[data-fold], [data-group]': [fold, ...groups]})[selector]};
const seen = [];
for (const show of ['moved', 'left', 'all', '']) {
  filter(listed, show);
  seen.push([rows.filter((row) => !row.hidden).map((row) => row.tags),
             [fold.hidden, fold.open], groups.map((group) => group.hidden),
             buttons.find((button) => button.pressed === 'true').dataset.show]);
}
console.log(JSON.stringify(seen));
"""
        done = subprocess.run(
            ['node', '-e', code, str(_SCRIPT)],
            capture_output=True,
            text=True,
            check=True,
            timeout=60)
        self.assertEqual(
            json.loads(done.stdout),
            [
                [['all open moved'], [True, False], [False, True], 'moved'],
                [['all left'], [False, True], [False, True], 'left'],
                # All of them, with the fold open; and the list as it stands.
                [['all open moved', 'all open', 'all left', 'all open'],
                 [False, True], [False, False], 'all'],
                [['all open moved', 'all open', 'all left', 'all open'],
                 [False, False], [False, False], ''],
            ])


if __name__ == '__main__':
    unittest.main()
