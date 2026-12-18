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


if __name__ == '__main__':
    unittest.main()
