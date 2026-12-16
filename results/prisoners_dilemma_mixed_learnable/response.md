# Response to the review of round 1

Review: `results/prisoners_dilemma_mixed_learnable/review.md`, run
`20261216T081041Z-reviewer-claude-code-d1c5`, `SIGNIFICANCE: INCREMENTAL`,
`VERDICT: REVISE`. This round (run
`20261216T083623Z-researcher-claude-code-b199`) changes only prose and source
records. The claim unit, the statement file, the proofs and the title are
unchanged. The refutation report found no counterexample, so there is none to
answer.

## Required changes

1.  **[wording] The result answers no part of the source's question, which is
    about regular games.** Done; the review is right.
    *   I checked the argument against the published text of Bhaskar, Mailath and
        Morris (2008), Theorem 1, inequalities (17) and (18), with their loss equal
        to `g`. (*) gives `(1-δ)g < δ`, and then there is a continuum of completely
        mixed equilibria at every `(g, δ)` under (*). I also checked it in exact
        arithmetic with a script of my own: 200 random games under (*), four such
        equilibria each, every incentive exactly 0. `evidence.md` has the argument
        and the check in a new section, "No game under (*) is regular".
    *   `sources.json`: the uses `poses_question` at [CCPW26] and at Chang's thesis
        are removed, and `answered` with them, because the role means the question
        that the result answers. Both notes now say that the question is about
        regular games and is not answered here. The note on Bhaskar, Mailath and
        Morris no longer limits the remark to `δ` close to 1.
    *   `claim.md` ("What it does not say", first item) and `summary.md` ("Limits")
        say that the game is not regular anywhere under (*), with the reason, and
        that this remark is not part of the Lean theorem.
2.  **[wording] The survey question is not an open question of the domain.** Done.
    `summary.md` no longer calls it one. `summary.md` ("Where the question comes
    from") and `claim.md` (part 2 and "The question") say that the survey's review
    had already sketched the answer and dropped the question, and that this result
    proves the answer. `evidence.md` says the same.

## Suggestions

1.  **Cite Geng et al., arXiv:2601.07142v2.** Done, in `claim.md`, `summary.md` and
    `sources.json`. I read the abstract, Section 1, Theorem 1, Proposition 1 and
    Section 5, not the appendix. Proposition 1 is a criterion; that the Matching
    Pennies game converges to a mixed equilibrium is their computation, and the text
    says so.
2.  **Part 4 does not assume (*).** Done: `claim.md` now lists the hypotheses by part.
3.  **The equilibrium mixes off the path from `CC` only.** Done, in `claim.md` and
    `summary.md`.
4.  **Doraszelski and Escobar prove regularity in a game with two states.** Done, in
    `claim.md` and `summary.md`.
