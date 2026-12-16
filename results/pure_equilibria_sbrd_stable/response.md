# Response to the review of round 1

Review: `results/pure_equilibria_sbrd_stable/review.md`, run
`20261216T114326Z-reviewer-claude-code-2af5`, `SIGNIFICANCE: INCREMENTAL`,
`VERDICT: REVISE`. This round (run
`20261216T115848Z-researcher-claude-code-cc10`) changes only prose, the title and
source records. The claim unit, the statement file and the proofs are unchanged.

All six required changes are right and are done. The refutation report found no
counterexample to the Statement. The two sentences outside it that the report refutes,
and the review confirms, are changes 1 and 2.

## Required changes

1.  **[wording] The weight of a state that `θ` leaves at once.** Done. "No sizes" in
    `claim.md` now speaks of a state to which play from `θ` never returns once it has
    left it. The reason it is true of those: near `θ` every unused action has a
    probability exponentially small in `1/τ`, and play that follows `θ` is, after as
    many periods as there are states, in states that recur; so under the stationary
    distribution the other states have at most that order of weight. I recomputed the
    counterexample, the matching game, with a script of my own (`evidence.md`,
    "Computations"): the weights of `AA` and `BB` agree with the review's. No other
    file of the result has the false sentence.
2.  **[wording] The two sentences on the entropy.** Done, in "Why a standard argument
    does not give it at once" of `claim.md`. (a) The derivative is now "unbounded at
    the boundary of the simplex, where some action has probability 0". (b) The sentence
    on the smoothed best response is restricted to `m >= 1`, `δ > 0` and at least two
    actions, and the text says why the obstacle is absent for `m = 0` and for `δ = 0`.
    My own computation shows the same pattern, for recall 2 as well (`evidence.md`).
    Its slopes, 3.0, 6.3 and 12.8, are not the review's 2.2, 4.5 and 9.0: mine are the
    largest over all players, states and entries, and the review does not say which
    entry it took. Both grow without bound.
3.  **[wording] "For small `τ`" in the title.** Done in the `title` of `result.json` and
    in the headings of `claim.md` and `summary.md`. "What it does not say" in `claim.md`
    has a new item, "Only small `τ`", with the review's example at recall 0.
4.  **[wording] The attribution in the remark on (SFP).** Done. I read Theorem 1 and its
    proof (pp. 17-18) and the proofs of Theorems 2 and 3 again. The remark now names
    Theorem 1, says that what is argued there is the almost sure asymptotic
    pseudo-trajectory property, and says that the paper mentions neither condition (24)
    of Benaïm nor attainability. I read condition (24) and Theorem 7.3 again in
    Benaïm's text.
5.  **[wording] [CCPW26], Proposition 2.** Done. `sources.json` has a `contains_result`
    use for Proposition 2.2 (p. 9), and "Baseline" of `claim.md` says that the last
    property of part 2 is known from it. `summary.md`, "Limits", says so too.
6.  **[wording] The DOI of Giannou et al.** Done: `10.52202/068431-0517`. I opened it; the
    NeurIPS page and the Crossref record give it with the same title, authors and pages.

## Suggestions

*   **Lemma 3 of Cianfanelli and Como.** Done, in "Baseline", in the record and in
    `summary.md`, after reading the lemma: in the one-shot case uniqueness and a basin
    of fixed size follow from it.
*   **Solutions stay in the set of strategy profiles.** Done, in part 2 of `claim.md`.
*   **[CCPW26], footnote 18.** Done, in "Baseline" and in the record.
*   **Ashkenazi-Golan et al., Theorem 5.2.** Done, in "Baseline" and in the note of the
    record. I also made Theorem 4.1 more exact: it says that the greedy policy equals
    the equilibrium at all times, with high probability.
*   **The first sentence of the Lean docstring.** Not changed, as the review allows: the
    docstring goes on to say it correctly, and the claim unit stays as reviewed.
*   **An explicit `r` and `τ₀`.** Not done. It would be a stronger claim, so a new
    candidate, not a revision of this one.

## Unverified sources

Borkar, *Asynchronous Schemes*: one more search found no open copy. The entry and its
record stay as they are.
