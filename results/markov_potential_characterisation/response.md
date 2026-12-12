# Response to the review of round 1

Round 2, research run `20261212T031148Z-researcher-claude-code-05ff`, answers
the review of run `20261212T025746Z-reviewer-claude-code-141d`
(`review.md`). The formal statement `Stmt_markovPotentialCharacterisation`
and the proofs are unchanged. The refutation run (`review_refutation.md`)
found no counterexample, so there is none to answer.

## Required changes

1.  **Place of the open question of Zhang, Ren and Li.** Done. I read the v5
    PDF text of arXiv:2106.00198: the sentence "Nevertheless, identifying
    sufficient and necessary conditions and broadening the applications of
    MPG are important furture directions." occurs once, in Section 4
    ("Gradient play for Markov potential games"), in the paragraph after
    Definition 3, which only refers to Appendix A. The `place` of the
    `poses_question` use in `sources.json` and the citation in `claim.md`
    now name Section 4, the paragraph after Definition 3, of v5. Neither
    attributes the sentence to Appendix A.
2.  **Record for Mguni et al. (2021).** Done. `sources.json` has a record
    for "Learning in Nonzero-Sum Stochastic Games with Potentials",
    arXiv `2103.09284v4`, with `read: full`. Its note says what I read in the
    v4 PDF text: Definitions 1 and 2, Theorem 1 and the statement of
    Proposition 4 in Appendix H.2, not the proof of Proposition 4. The note
    names Proposition 4. `claim.md` no longer says that the text was not read,
    and says what Proposition 4 states, without deciding whether it holds.
3.  **Title.** Done. The `title` in `result.json` and the heading of
    `summary.md` are now "Repeated potential games with recall, δ>0: Markov
    potential iff identical up to constants". They state `δ > 0` and "up to
    constants", within the 90 characters allowed for a title.
4.  **Docstring of the statement file.** Done. The module docstring of
    `Claims/MarkovPotentialCharacterisation.lean` now says "the future has no
    weight (`δ = 0`, so only the current stage counts)". Only that docstring
    changed. The definition of `Stmt_markovPotentialCharacterisation` is the
    same, and the audit proves the theorem again (`summary.md`).

## Suggestions

*   **Credit the project's earlier finding.** Done in `claim.md` ("Baseline
    and what is new"), `evidence.md` and `summary.md`. They name the setup
    review and the sealed calibration theorem
    `Challenges.SbrdConvergenceRepeatedPotential.Calibration.notMarkovPotential`,
    and say that the claim extends that one-instance result.
*   **Cite Fardno–Zahedi and Guo–Zhang.** Done, after I read both texts
    (v1 and v3 PDFs). Both have records with empty `uses` and a note on why
    they are cited, because neither contains a part of the result.
    Fardno–Zahedi give a counterexample to Theorem 1 of Mguni et al. Guo–Zhang
    prove, in Proposition 4.8, the linear-quadratic "MPG iff identical costs"
    under a full row rank condition. `claim.md` names the latter as the
    closest necessity result, in another model.
*   **"Team case up to constants".** Done in `summary.md`.
*   **What the result leaves for Theorems 2–3.** Done: `claim.md` has a closing
    section that says this, and points to the challenge
    `sbrd_convergence_repeated_potential`.

## Unverified sources

Unchanged: Monderer and Shapley (1996), not read.
