"""The words of the page that shows what a search found."""

from loopgt.website import wording

# The words of the page that shows what a search found (``static/site.js``).
WORDS = {
    'all': wording.FILTER_ALL,
    'allFound': 'All that matches "{query}"',
    'cited': 'Cited by {number}.',
    'fields': {
        'authors': 'the authors',
        'title': 'the title',
        'venue': 'the venue or the year',
    },
    'inModel': 'Source of the model.',
    'inResult': 'In that result: ',
    'linked': 'Papers matched through a linked result',
    'through': 'Through ',
    'linkedModel': ('Their own records do not contain the words. They are the '
                    'source of the model '),
    'linkedResult': ('Their own records do not contain the words. They are '
                     'cited by the result '),
    'also': 'Also through ',
    'match': ['{counts} matches "{query}"', '{counts} match "{query}"'],
    'matched': 'Matched in {fields}.',
    'none': 'Nothing matches "{query}"',
    'models': wording.MODELS,
    'nouns': {
        'models': ['model', 'models'],
        'papers': ['paper', 'papers'],
        'preprints': ['preprint', 'preprints'],
        'questions': ['open question', 'open questions'],
        'results': ['result', 'results'],
    },
    'own': 'Papers whose own record matches',
    'papers': wording.PAPERS,
    'preprints': wording.PREPRINTS,
    'questions': wording.QUESTIONS,
    'results': wording.RESULTS,
}
