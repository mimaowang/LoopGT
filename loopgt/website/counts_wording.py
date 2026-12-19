"""The words of the numbers at the top of the pages of a paper and of a model
(``paper_page.numbers``). Only words live here, as in ``wording``: for each
number the word after it, or a word for one thing and one for more."""

REPRODUCED = 'reproduced'
CLAIMS = ('claim', 'claims')
SOLUTIONS = ('solution', 'solutions')
# What our results do with the paper.
ADVANCED = ('bound advanced', 'bounds advanced')
ANSWERED = ('question answered', 'questions answered')
ANSWERED_PART = ('question answered in part', 'questions answered in part')
CONTAINS = ('claim the paper already contains in part',
            'claims the paper already contains in part')
CONSTRUCTIONS = ('construction reused', 'constructions reused')
BOUNDS = ('bound cited', 'bounds cited')
QUESTIONS_CITED = ('question cited', 'questions cited')
POSED = ('open question cites the paper', 'open questions cite the paper')
# What else the page of the model has.
FINDINGS = ('finding', 'findings')
QUESTIONS = ('open question', 'open questions')
AROUND = ('paper cited around it', 'papers cited around it')
