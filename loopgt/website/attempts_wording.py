"""The words of what Solvers reported of their attempts on a challenge
(``loopgt.records.searched``). Only words live here, as in ``wording``."""

TITLE = 'What Solvers reported'
REPORTS = '{reports}, run by run'
BADGE = 'Reported, not verified'
LEAD = (
    'What Solvers said of their attempts, from the lines that end their runs: '
    'how they went about it, what stopped them, a candidate that they could '
    'not settle, and what they searched without success. Reported, not '
    'verified: nothing checks these lines.')
# The line of an attempt, and the parts under it, by the key of the entry.
HEAD = '{side} (run {run_id}, {where})'
WITH_SOLUTION = 'with the solution {result}'
IN_PAPER = 'in the record of {paper}'
PARTS = (
    ('method', 'Method'),
    ('obstacle', 'What stopped it'),
    ('candidate', 'Candidate, not settled'),
    ('text', 'Searched without success'),
)
