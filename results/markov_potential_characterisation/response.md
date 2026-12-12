# Response to the review of run 20261212T075921Z-reviewer-codex-e412

Round 3, research run `20261212T085036Z-researcher-claude-code-b8c8`. This is
a revision that the operator asked for. It makes the required changes of the
review in `runs/20261212T075921Z-reviewer-codex-e412/review.md` (`REVISE`,
`SUBSTANTIVE`) and nothing else. That review is not on this branch, so its two
required changes are quoted word for word below. The formal statement
`Stmt_markovPotentialCharacterisation`, the proofs, `evidence.md` and the
title are unchanged. The audit proves the theorem again: `proved`, with axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Required changes

1.  > [wording] Correct the statement of the closest finite-game baseline.
    > Explain the zero-noise specialization of Zhang, Ren and Li's Game 1,
    > the constant payoff shift at `g = 1`, and the lifting of the binary
    > observation policies to positive full recall. The sentence in
    > `summary.md` asserting that single counterexamples were known only
    > for other state structures omits this overlap. The source record also
    > implies that the printed counterexample uses noisy transitions and
    > combines the locations of the counterexample and Lemma 7. Done when:
    > `claim.md`, `summary.md` and `sources.json` credit the noiseless
    > calculation and its overlap at `g = 1`, state that the general
    > classification is the advance, and identify the counterexample and
    > the action-independent sufficiency result at their own locations.

    Done. I read the v5 PDF text of arXiv:2106.00198 again: Section 5.1
    (Game 1, Table 2) and Appendix A, parts B.1 (Lemma 6, Proposition 2 and
    its proof, pp. 21-23) and B.2 (Lemma 7, p. 23).

    *   `claim.md`, "Baseline and what is new": the bullet that said single
        counterexamples were known only in other state structures is now a
        bullet on the closest finite-game baseline. It says that the proof
        of Proposition 2 sets `ε = 0` and starts in the cooperation state,
        so the state is exactly the indicator "the last profile was mutual
        cooperation". It says that Game 1's rewards are the source's `g = 1`
        payoffs minus 2 at every profile, which cancels in deviations. It
        says that the three policies read only that indicator, so read on
        the last slot of the history they lift to every recall `m >= 1`
        and give the cycle sum `3δ/(1-δ) > 0`. So the negative half of part
        2 at `g = 1` is their calculation, lifted. On the general gain table
        the same cycle has sum `(1+2g)δ/(1-δ)`, which gives the whole
        negative half of part 2. The bullet then states that the advance is
        the general classification of part 1. Lemma 7 is cited separately,
        at Appendix A, part B.2, p. 23, in the bullet on sufficiency. The
        bullet on the project's earlier finding says that its instance
        `prisonersDilemma 1 (1/2) 1` is also covered by this calculation.
        "Why a standard argument does not already give it" says that for the
        Prisoners' dilemma the lifted cycle of Game 1 already works, and
        that the content is a cycle for every potential stage game.
    *   `summary.md`, "Why it matters": the sentence on single
        counterexamples is replaced. The new text credits the noiseless
        calculation, the shift by 2, the lifting and the overlap at `g = 1`,
        and says that the general classification is what is new. It cites
        Lemma 7 at its own location.
    *   `sources.json`, record of Zhang, Ren and Li: the one
        `contains_result` use that combined Game 1 and Lemma 7, with "noisy
        transitions", is now two uses. The first is at "Section 5.1 (Game 1,
        Table 2) and Appendix A, B.1 (Lemma 6, Proposition 2 and its proof,
        with epsilon = 0)", for the noiseless calculation and its overlap
        with part 2 at `g = 1`. The second is at "Appendix A, B.2, Lemma 7",
        for sufficiency with action-independent transitions. The note
        describes the zero noise, the shift and the lifting.
    *   I checked the four steps of the lifted cycle with exact rationals
        for `m = 1, 2, 4`, several `δ` and several `g`. The sum is
        `(1+2g)δ/(1-δ)` in every case. The review notes that one step
        gains 0. I also found that the first step gains `(2δ-1)/(1-δ)`,
        which is negative for `δ < 1/2`, although their text says that each
        step gains. Only the sum matters for their Lemma 6, so `claim.md`
        and the note say this in passing.

2.  > [wording] Record the refuted lemmas as source context. The source rules
    > reserve `contains_result` for a result or a specific part already
    > contained in the cited text. The entries for the journal article and the
    > thesis attribute the result's refutation and characterization to the
    > sources by using that role for their blanket positive implications.
    > The source format supports a note for the refuted statement. Done when:
    > each record identifies the pertinent lemma in its note, the journal
    > record retains its `model` use, and any `contains_result` use identifies
    > only a precise part already established by that source.

    Done. The record of Cartea, Chang, Penalva and Waldon (2026) keeps its
    `model` use and has no `contains_result` use. Its note names Lemma 1,
    quotes it, and says that the result refutes it and that the article
    establishes no part of the result. The record of Chang's thesis has an
    empty `uses` and a note that names Chapter 4, Lemma 1 as the same
    statement, refuted likewise, and says why the thesis is cited. The only
    `contains_result` uses left are those of Leonardos et al. (Proposition
    3.2 and Remark 3, the "if" direction, unchanged) and the two of Zhang,
    Ren and Li above. Each names a precise part that the source proves.

## Unverified sources

Unchanged: Monderer and Shapley (1996) and González-Sánchez and
Hernández-Lerma (2013), not read. The review also lists the journal article of
Cartea et al. (2026), which it could not read. I read it from the owner's copy
in rounds 1 and 2. As the round rules say, the next review replaces the list by
its own.
