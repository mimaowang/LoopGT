"""Sets the formulas that a record writes in plain text.

A claim is a sentence in plain words, with its formulas as a keyboard has
them: ``tau_i = gamma a^2/rho``, ``n >= 2``, ``[n,inf)``. ``setting`` shows
them as a printed page does: Greek letters, indices and powers, ``≥`` and a
real minus sign, and variables in italics. It changes no word and reads no
structure into a formula, so a fraction stays on its line.

It looks at one word at a time, a run of characters without a space. A word
is a formula only if every name in it is one that formulas use (``_is_name``),
so ``and/or``, ``n-player`` and ``affine_congestion`` stay words.
"""

import re

from loopgt.website import markup
from loopgt.website.markup import el

_GREEK = {
    'alpha': 'α',
    'beta': 'β',
    'gamma': 'γ',
    'delta': 'δ',
    'epsilon': 'ε',
    'eps': 'ε',
    'eta': 'η',
    'theta': 'θ',
    'kappa': 'κ',
    'lambda': 'λ',
    'mu': 'μ',
    'nu': 'ν',
    'xi': 'ξ',
    'pi': 'π',
    'rho': 'ρ',
    'sigma': 'σ',
    'tau': 'τ',
    'phi': 'φ',
    'chi': 'χ',
    'psi': 'ψ',
    'omega': 'ω',
}
# Names that stand upright in a formula, with the sign of those that have one.
_UPRIGHT = {
    'inf': '∞',
    'infinity': '∞',
    'sum': '∑',
    'max': 'max',
    'min': 'min',
    'mean': 'mean',
    'log': 'log',
    'exp': 'exp',
}
_SIGNS = {
    '<=': '≤',
    '>=': '≥',
    '!=': '≠',
    '->': '→',
    '-': '−',
    '*': '·',
}
_RELATIONS = frozenset({'=', '<', '>', '<=', '>=', '!=', '->', '+', '-'})
_TERMS = frozenset({'+', '-'})
_BAR = re.compile(r'([A-Za-z])bar')
_MACRON = '\N{COMBINING MACRON}'
_NAMES = re.compile(r'[A-Za-z]+')
_NEGATIVE = re.compile(r'[(\[]?-\d')
# What has the form of a formula and is none: the number of a section or of a
# condition, as in "B.1" and "C2".
_NUMBERED = re.compile(r'[A-Z]\.?\d+(?:\.\d+)*')
# The punctuation of the sentence around a formula.
_AROUND = '.,;:()[]'
# A letter that a word goes on from, as in "n-player".
_PREFIX = re.compile(r'([(\[]?)([a-zA-Z])-([a-z]{2}.*)', re.S)
_TOKEN = re.compile(r'(?P<script>[_^])(?P<of>[A-Za-z]+|\d+|\((?P<in>[^()]*)\))|'
                    r'(?P<name>[A-Za-z]+)|(?P<sign><=|>=|!=|->|[-*])|'
                    r'(?P<rest>.)')


def _is_name(name: str) -> bool:
    """Whether formulas use a name: one letter, a Greek letter, a letter
    with a bar, or the name of a function."""
    return (len(name) == 1 or name in _GREEK or name in _UPRIGHT or
            _BAR.fullmatch(name) is not None)


def _name(name: str, scripted: bool) -> markup.Html:
    """Returns a name of a formula.

    Args:
        name: The name.
        scripted: Whether an index follows it: ``l_p`` is the norm's ℓ.
    """
    if name in _UPRIGHT:
        return markup.escape(_UPRIGHT[name])
    barred = _BAR.fullmatch(name)
    if barred:
        return el('i', barred[1] + _MACRON)
    if name == 'l' and scripted:
        return markup.escape('ℓ')
    return el('i', _GREEK.get(name, name))


def _formula(word: str) -> markup.Html:
    """Returns a word that is a formula."""
    found = []
    for token in _TOKEN.finditer(word):
        if token['script']:
            inner = token['in'] if token['in'] is not None else token['of']
            found.append(
                el('sub' if token['script'] == '_' else 'sup', _formula(inner)))
        elif token['name']:
            after = word[token.end():token.end() + 1]
            found.append(_name(token['name'], after == '_'))
        elif token['sign']:
            found.append(_SIGNS[token['sign']])
        else:
            found.append(token['rest'])
    return markup.join(*found)


def _is_formula(word: str, letters: frozenset[str]) -> bool:
    """Whether a word is a formula.

    Args:
        word: The word.
        letters: The capital letters that a formula of the same text uses;
            any other one is a word, such as the "B" of "Appendix B".
    """
    if word in _RELATIONS or _NEGATIVE.match(word):
        return True
    names = _NAMES.findall(word)
    if not names or not all(_is_name(name) for name in names):
        return False
    bare = word.strip(_AROUND)
    if bare in _UPRIGHT or _NUMBERED.fullmatch(bare):
        return False  # "the sum of the costs", "Appendix B.1"
    if len(bare) != 1:
        # "e.g." and the like have letters only between their points.
        return re.fullmatch(r'(?:[a-z]\.)+[a-z]?', word.strip('(,;)')) is None
    return bare in letters if bare.isupper() else bare != 'a'


def _letters(words: list[str]) -> frozenset[str]:
    """Returns the capital letters that stand in a formula of a text, beside
    a digit, a sign or an index, or before or after a relation."""
    found = set()
    for number, word in enumerate(words):
        names = _NAMES.findall(word)
        if (not all(_is_name(name) for name in names) or
                _NUMBERED.fullmatch(word.strip(_AROUND))):
            continue
        near = words[max(number - 1, 0):number] + words[number + 1:number + 2]
        if len(word.strip(_AROUND)) > 1 or _RELATIONS.intersection(near):
            found.update(name for name in names if name.isupper())
    return frozenset(found)


def _is_variable_a(words: list[str], number: int) -> bool:
    """Whether the word "a" at a place is a variable and not the article:
    it stands beside a relation, or ends a product, as in "n a,"."""
    before = words[number - 1] if number else ''
    after = words[number + 1] if number + 1 < len(words) else ''
    if before in _RELATIONS or after in _RELATIONS:
        return True
    return (words[number] != 'a' and
            re.fullmatch(r'[b-z\d]', before.strip(_AROUND)) is not None)


def _is_page(words: list[str], number: int) -> bool:
    """Whether the word at a place is the "p." before the number of a page."""
    after = words[number + 1] if number + 1 < len(words) else ''
    return words[number].lstrip('(') == 'p.' and after[:1].isdigit()


def setting(text: str) -> markup.Html:
    """Returns a text with its formulas set.

    Args:
        text: The text. What it has between dollar signs is left as it is.
    """
    words = text.split(' ')
    letters = _letters(words)
    found = []
    for number, word in enumerate(words):
        prefixed = _PREFIX.fullmatch(word)
        if _is_page(words, number):
            shown = markup.escape(word)
        elif (_is_formula(word, letters) or
              word.strip(_AROUND) == 'a' and _is_variable_a(words, number)):
            shown = _formula(word)
        elif prefixed and prefixed[2] not in 'aAI' and (prefixed[2].islower() or
                                                        prefixed[2] in letters):
            shown = markup.join(prefixed[1], el('i', prefixed[2]),
                                f'-{prefixed[3]}')
        else:
            shown = markup.escape(word)
        # A line breaks after a relation, never before it, and never at a plus
        # or a minus.
        if number:
            joined = word in _RELATIONS or words[number - 1] in _TERMS
            found.append('\N{NO-BREAK SPACE}' if joined else ' ')
        found.append(shown)
    return markup.join(*found)
