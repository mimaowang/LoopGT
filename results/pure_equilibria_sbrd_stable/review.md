# Review: `pure_equilibria_sbrd_stable`

Round 2. Reviewed unit: `algorithmic_collusion:pure_equilibria_sbrd_stable` (claim JSON and
`Claims/PureEquilibriaSbrdStable.lean`, both unchanged since round 1). I wrote `review_literature.md` after
reading `claim.md`, the unit and the Setup only, and before I opened the evidence, the proof, the earlier
review, the response, the refutation report or `frontier.md`.

**Outcome.** The theorem is proved, faithful to the Setup and not vacuous. The text claims no more than it
proves, and the six changes required in round 1 are done. The verdict is `APPROVE`. The gain over the source's
own lemmas and the known one-shot theorem is small, so the grade is `INCREMENTAL`.

## Verification

*   `python -m loopgt audit algorithmic_collusion`, whole domain: exit code 0.
    `LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable.pureEquilibriaSbrdStable` is `proved`, with the axioms
    `propext`, `Classical.choice`, `Quot.sound` and no literature axiom. All 42 theorems listed are `proved`.
*   `python -m loopgt freeze check`: frozen files OK. No `sorry`, `axiom` or `native_decide` in the claim's folder.
    The result cites no certificate, so there was nothing for `verify`.
*   I read `Proof.lean` in full, and parts of `Local.lean` and `Basin.lean`. They follow the argument in
    `evidence.md`. I did not read the other proof files line by line; Lean checks them.

## My reading of the Lean statement

Written from the Lean files alone. An instance has `I` players with the same `n` actions, real payoffs, a discount
factor `δ` and a recall `m`. It is valid if `I >= 2`, `n >= 1` and `0 <= δ < 1`. Distances are the largest difference of
two entries. The statement is a conjunction of four parts.

1.  A valid instance exists. In every valid instance, for every strategy profile `θ` with entries 0 or 1: `θ` is an
    SPE at `τ = 0` against stationary `m`-recall deviations and, for some reference actions that `θ` plays, the map
    `M` is differentiable at `θ` with an injective derivative, **iff** in every state every player has one action
    that `θ` plays and whose action value at `τ = 0` is strictly above that of each other action.
2.  Some valid instance has a regular pure equilibrium. In every valid instance, for **every** such `θ`: there is
    `r > 0` such that for all `ε > 0` there is `τ₀ > 0` such that for all `τ` in `(0, τ₀)` some `p` satisfies
    *   `p` is a rest point of (SBRD) at distance less than `r` from `θ`, and the only one there;
    *   the field with the weights `Γ` has a derivative at `p` within the strategy profiles, and every complex
        eigenvalue with an eigenvector in the complexified tangent space has a negative real part;
    *   some `c > 0` gives `|x(t) - p| <= exp(-c t) |x(0) - p|` for all `t >= 0` and every forward solution `x` that
        stays in the strategy profiles and has `|x(0) - θ| < r`;
    *   `|p - θ| < ε`, all continuation values at `τ = 0` differ by less than `ε`, and `p` is an `ε`-SPE at `τ = 0`.

    So `r` depends on neither `ε` nor `τ`, while `p` and `c` may depend on `τ`.
3.  Some valid instance has an exact potential, is regular and has a pure SPE. On valid instances that condition
    implies "has a regular pure equilibrium", and some valid instance satisfies the second and not the first.
4.  For all real `g > 0` and `g/(1+g) < δ < 1`, with recall 1: Nash reversion in the Prisoners' dilemma is a regular
    equilibrium, is pure and has the property of part 2, and the game is not regular.

**Comparison.** The title, "Statement" in `claim.md`, the `claim` field of `result.json` and `summary.md` say the same
and no more. They name "small `τ`", that `r` does not depend on `τ`, and that nothing is said about (SFP). `claim.md`
adds that `c` may depend on `τ`, that no sizes are given and that existence of solutions is not claimed.

**Hypotheses.** All can hold. Part 2: the Prisoners' dilemma with `g = 1`, `δ = 3/4`, `m = 1` and Nash reversion (gaps 2
after `CC` and 1 elsewhere, recomputed). Part 3: the same stage game at `δ = 0`. The bound on solutions is not vacuous: the
constant path at `p` is a solution that starts in the ball.

**Faithfulness.** The statement is about the sealed Setup and uses the definitions of a sealed claim
(`IsLinearlyStable`) and a sealed challenge (`IsSbrdSolution`). `IsRegularPotentialWithPure` is the hypothesis of
Theorem 3 as printed on p. 10, with Definitions 4 to 6. `StrictlyWeaker` is proved, and a `Witness` of the baseline
stands beside it.

## The changes required in round 1

| Change | Checked | Done |
|---|---|---|
| 1. Weight of a state that `θ` leaves | The sentence now speaks of states to which play never returns once it has left them. Such states are transient under `θ`, and their weight is of the order of the mistake probabilities. | yes |
| 2. Entropy at the boundary | (a) now says "at the boundary of the simplex". (b) is restricted to `m >= 1`, `δ > 0`, two actions. I checked (b) by hand: two actions lead to different next states, and `(Id - δP)^{-1}` is invertible, so the entropy of some state enters a payoff difference with a nonzero factor. | yes |
| 3. "For small `τ`" in the title | `result.json`, `claim.md`, `summary.md` | yes |
| 4. Attribution in the (SFP) remark | It names Theorem 1. The source mentions neither condition (24) nor attainability of a point. Theorem 7.3 of Benaïm is quoted correctly. | yes |
| 5. Proposition 2.2 of the source | In "Baseline", `summary.md` and the record, with p. 9 | yes |
| 6. DOI of Giannou et al. | 10.52202/068431-0517 resolves; Crossref has the same title, authors and pages | yes |

## The refutation report

`review_refutation.md` (the second Explorer run) reports no counterexample. I checked its instances with my own
implementation, written from `Setup.lean` (`scripts/check.py` and `check.txt` in my run directory; L5).

*   **Prisoners' dilemma, `g = 1`, `δ = 3/4`, recall 1, Nash reversion: confirmed.** The gaps are 2, 1, 1, 1 for both
    players, and the Jacobian of `M` has rank 16 of 16.
*   **The mixed equilibrium with probabilities `1, 2/3, 1/3, 0` and `1, 1/3, 2/3, 0`: confirmed.** Both players are
    indifferent in every state. The rank is 12 of 16 for each of the 16 admissible choices of reference actions, so the
    equilibrium is not regular whatever the choice.
*   **`δ = 0`: confirmed by hand.** `D` beats `C` by `g` against every profile, so "always `D`" is the only equilibrium
    and is strict.
*   **The rest point `1/(1 + exp(1/τ))` at recall 0: confirmed by hand.**
*   Its failures at `τ` = 0.2 and 0.1 of the gap do not contradict a claim about small `τ`.

**Boundary cases.** The report reached one action, `m = 0`, `δ = 0`, ties, and `δ` just above the threshold. It lists more
than three players, more than three actions and `m >= 3` as not covered. I tried those: for a radius `r` fixed before
`τ`, I computed the largest ratio `|B̃(x) - p| / |x - p|` over sampled `x` in the ball, boundary points, `θ` itself and
points next to `p` included.

| Cases | Equilibria | Largest ratio at `τ` = gap/10 | gap/20 | gap/40 |
|---|---|---|---|---|
| Prisoners' dilemma, recall 1, `δ` = 0.75 and 0.502 | 2 | 0.49 | 1.2e-4 | 2.9e-12 |
| Prisoners' dilemma, recall 3, `g` = 1 and 3, `δ` = 0.9 | 2 | 0.0072 | 7.8e-7 | 9.4e-15 |
| 4 players, 2 actions, `m` = 0 and 1 | 6 | 0.0036 | 5.8e-7 | 3.6e-15 |
| 2 players, 4 actions, `m` = 0 and 1 | 6 | 0.0036 | 4.2e-7 | 9.6e-15 |
| 3 players, 3 actions, `m` = 1 | 3 | 0.0044 | 5.1e-7 | 3.9e-15 |
| 2 players, 2 actions, `m` = 3, random payoffs | 1 | 0.0013 | 1.3e-7 | 1.1e-15 |

A ratio below 1 on the ball gives uniqueness and the exponential bound there. The random games had no potential
imposed. The run reached its time limit in the last random recall-3 games, so a planned row with 5 players was not
computed. Nothing found contradicts the claim.

## Significance

**Closest result.** [CCPW26], Lemmas 8 and 10: a rest point near every regular equilibrium and, at one near a pure
equilibrium, a Jacobian of `B̃ - θ` that tends to `-Id`. The arguments use only the regularity of that equilibrium, and no
potential. Positive weights on the rows keep strict diagonal dominance with a negative diagonal. So existence and
linear stability for (SBRD), in every repeated game, follow from the source's lemmas in a few lines.

**What goes beyond it.** A ball that does not shrink as `τ → 0` with exactly one rest point, and an exponential bound
from all of it. For one-shot games this follows from Cianfanelli and Como, Lemma 3. Here the entropy of future play
breaks their smooth extension to zero noise. The claim repairs this with a secant bound for `x ln x` that needs only
the rest point to be bounded away from the boundary. I found this step in no source. It is correct, needed and short:
the strict gap makes the logit factor `exp(-α/τ)/τ`, which beats the logarithm.

**Criteria.**

*   Criterion 4 holds: the condition is strictly weaker, with the source's own example as witness, and no source has the
    uniform ball.
*   Criterion 5 holds: Nash reversion in the repeated Prisoners' dilemma is an instance that people care about.
*   Criterion 6 holds only in part, and here the gain is small. Part 1 is Doraszelski and Escobar, Proposition 1. The
    non-regularity in part 4 follows from Bhaskar, Mailath and Morris, Theorem 1, on the whole range of `δ`. The last
    property of part 2 is the source's Proposition 2.2. Linear stability is Lemma 10 with a row scaling. What is left
    is the uniform ball, with no size for `r`, `τ₀` or `c`, and with nothing about the learning process, for which
    Ashkenazi-Golan et al. already have local convergence to strict equilibria under other rules.

So the grade is `INCREMENTAL`. The criterion that fails is 6, in the sense "its gain is small", against the baseline
[CCPW26], Lemmas 8 and 10, with Cianfanelli and Como, Theorem 1 and Lemma 3. I considered `KNOWN` and rejected it: no
text has the result, and the one-shot argument does not carry over as it stands when `m >= 1` and `δ > 0`. What would
raise the grade is convergence of (SFP) to `p` with positive probability without Lemma 1, or explicit `r` and `τ₀`.

**The strongest reason to reject**, and why it fails: the claim could be read as a repair of Theorem 3 of the source,
which is about the stochastic process, while it proves only a statement about the mean dynamics. But `claim.md` says
first under "What it does not say" that nothing is claimed about (SFP), `result.json` and `summary.md` repeat it, and the
remark names the two missing facts and claims neither.

## Required changes

none

## Source checks

I opened every link and DOI of the records. The DOI 10.3982/TE632 leads to Wiley, which refuses automated access; I read
the open copy that the record links to. The two Elsevier DOIs lead to the publisher's redirect page; I read those texts
in the copies named below.

| Source | Text read | Record |
|---|---|---|
| Cartea, Chang, Penalva, Waldon 2026 | yes, owner's copy: Sections 4.2 to 5.1, Appendix A.2 and A.3, footnotes 18 and 23 | right; see Suggestions for the range of sections |
| Doraszelski, Escobar 2010 | yes: Section 5.1 with Proposition 1, p. 383 | right |
| Bhaskar, Mailath, Morris 2008 | yes: Theorem 1 in the published version that the record links to, its proof in Cowles paper 1571 | right |
| Cianfanelli, Como, arXiv:2307.03507v2 | yes: Lemma 3 with its proof, Theorem 1 | right |
| Ashkenazi-Golan et al., arXiv:2411.12725v3 | yes: Sections 4.1 and 5.2 to 5.4 | right |
| Giannou et al. 2022 | yes, in part: Theorem 3 and the text around it | right |
| Benaïm 1999 | yes: condition (24), Section 7.1 with Theorem 7.3 | right |
| Borkar 2008 | no | the bibliographic data agree with Crossref; `read` is `none`, as it should be |

No record has `improved_to` or `answered`, and none is missing: the claim improves no bound of a source and does not say
that it answers a question of one. Every source that the result's files cite has a record.

## Open questions

I read the sections of the five open questions after my search.

*   `patient_repeated_games_not_regular` asks, for every stage game of a class, for non-regularity at all `δ` near 1
    **and all recall lengths from some `m̄` on**. Part 4 gives it for one stage game at recall 1 only. That settles the
    question for no stage game, and its section already lists this case as known. Not answered.
*   `sbrd_convergence_small_perturbation`, `sbrd_convergence_identical_interests` and
    `sbrd_convergence_prisoners_dilemma` ask about **every** solution of (SBRD). The theorem covers those that start near a
    strict equilibrium, and decides no instance. Not answered.
*   `belief_free_limit_longer_recall` is about completely mixed equilibria. Not touched.

## Suggestions

Not required.

*   Cite A. Satpathy, *Coarse Learning in Markov Decision Problems*, arXiv:2612.17088v1 (10 December 2026), Theorem 2, as
    a neighbour. With logit choice and discounted continuation in a finite Markov decision process, a fixed
    neighbourhood of a strict equilibrium valuation contains exactly one smooth equilibrium for every large
    sensitivity, and it is locally exponentially stable for the learning dynamics. It has one decision maker, valuations
    as state variables and no entropy in the continuation, so the sentence "We found no source that has the whole of
    part 2" stays true.
*   R. Zhang, Z. Ren and N. Li, arXiv:2106.00198v5, Theorem 2, give an **explicit** radius of attraction of strict Nash
    equilibria of discounted stochastic games under gradient play. It is a model for a version of this claim with sizes.
*   In the record of the source, the place of the role `model` could be "Sections 3 and 4" in place of "Sections 2-4".
    Section 2 is the related literature.
*   A stronger claim: explicit `r` and `τ₀` in terms of the gap, `δ`, `I`, `n`, `m` and the span of the payoffs. The proof
    seems to give them.

## Unverified sources

*   V. S. Borkar, *Asynchronous Schemes*, in: Stochastic Approximation, Hindustan Book Agency, Gurgaon, 2008, pp. 78-87, https://doi.org/10.1007/978-93-86279-38-5_7.
    *   [CCPW26], footnote 23, cites pp. 85-86 of this book for the passage from `B̃ - θ` to the field with the weights. The
        chapter may contain the general argument that positive weights preserve the stability of maps that contract in
        the max norm.
    *   That could turn the linear stability, and the exponential bound once the contraction is known, into a citation. It
        would not change the verdict. I already count the weights as a standard step, so I am confident in the grade
        without it. One more search found no open copy, and there is none in `notes/sources/`.

## Source records

none

ANSWERS: none
SIGNIFICANCE: INCREMENTAL
VERDICT: APPROVE
