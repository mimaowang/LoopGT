# Review: `pure_equilibria_sbrd_stable`

Round 1. Reviewed unit: `algorithmic_collusion:pure_equilibria_sbrd_stable` (claim JSON and
`Claims/PureEquilibriaSbrdStable.lean`). My own literature search was written to
`review_literature.md` before I opened the evidence, the proof, the refutation report or
`frontier.md`.

**Outcome.** The theorem is proved, faithful to the Setup and not vacuous. I found no error in the
Lean statement and none in the proof. The verdict is `REVISE` because `claim.md` contains four false
sentences outside its Statement, two of them with a counterexample of the Explorer that I
confirmed, because the title drops the assumption "for small `τ`", and because two source records
are incomplete. All six changes are to
prose and records. None touches the claim unit or the proof.

## Verification

*   `python -m loopgt audit algorithmic_collusion`:
    `LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable.pureEquilibriaSbrdStable` is `proved`, with the
    axioms `propext`, `Classical.choice` and `Quot.sound` and no literature axiom. All 42 theorems
    of the domain that the audit lists are `proved`.
*   `python -m loopgt freeze check`: frozen files OK. No `sorry`, `axiom` or `native_decide` in the claim's
    folder. The result cites no certificate, so there was nothing for `verify` to check.
*   I read `Stability.lean` from the derivative bound on, and the main lemmas of `Local.lean`, `Basin.lean`,
    `NotRegular.lean` and `Proof.lean`. They follow the argument that `evidence.md` describes. I did not
    read `Estimates.lean` and `Regular.lean` line by line; Lean checks them.

## My reading of the Lean statement

Written from the Lean files alone. An instance has `I` players with the same `n` actions, real
payoffs, a discount factor `δ` and a recall `m`; it is valid if `I >= 2`, `n >= 1` and `0 <= δ < 1`.
Distances are the sup norm over all entries. The statement is a conjunction of four parts.

1.  Some valid instance exists. For every valid instance and every array `θ` that is a strategy
    profile with entries 0 or 1: `θ` is an SPE at `τ = 0` (against stationary `m`-recall deviations)
    at which, for some reference actions that `θ` plays, the map `M` is differentiable with an
    injective derivative, **iff** there is one action per player and state that `θ` plays and whose
    action value at `τ = 0` is strictly above that of every other action, in every state.
2.  Some valid instance has a regular equilibrium that is pure. For every valid instance that has
    one and for **every** such `θ`: there is `r > 0` such that for all `ε > 0` there is `τ₀ > 0` such
    that for all `τ` in `(0, τ₀)` there is a `p` such that
    *   `p` is a rest point, `|p - θ| < r`, and every rest point within `r` of `θ` is `p`;
    *   the field of (SBRD), with `Γ` the stationary distribution under `B̃(τ; ·)`, has at `p` a
        derivative within the strategy profiles, and each of its complex eigenvalues with an
        eigenvector in the complexified tangent space has a negative real part;
    *   some `c > 0` has `|x(t) - p| <= exp(-c t) |x(0) - p|` for all `t >= 0` and all forward
        solutions `x` **inside the set of strategy profiles** with `|x(0) - θ| < r`;
    *   `|p - θ| < ε`, the continuation values at `τ = 0` differ by less than `ε` for every player
        and state, and `p` is an `ε`-SPE at `τ = 0`.

    The order of the quantifiers makes `r` independent of `ε` and `τ`, and lets `c` depend on `τ`.
3.  Some valid instance has an exact potential stage game, is regular and has a pure SPE. On valid
    instances this implies "has a regular pure equilibrium", and some valid instance has the second
    property and not the first.
4.  For all real `g > 0` and `g/(1+g) < δ < 1`, recall 1: Nash reversion is a regular equilibrium, it
    is pure, it has the property of part 2, and the game is not regular.

**Comparison.** `claim.md`, "Statement", the `claim` field of `result.json` and the statement of
`summary.md` say the same and no more. They name that `r` does not depend on `τ`, that `c` may, and
that nothing is said about (SFP), about sizes or about the existence of solutions. The title says
more than the theorem (required change 3).

**Hypotheses.** All can hold. Part 2: the Prisoners' dilemma with `g = 1`, `δ = 3/4`, `m = 1` and Nash
reversion, whose gaps are 2 after `CC` and 1 elsewhere. Part 3: the same stage game at `δ = 0`. The
set of solutions in part 2 is not empty: the constant solution at `p` is one, and my integrations
below follow others. The separating instance of part 3 is the source's own example, not a corner.

**Faithfulness.** The statement uses the sealed Setup, `IsLinearlyStable` of a sealed claim and
`IsSbrdSolution` of a sealed challenge. `IsRegularPotentialWithPure` states the hypothesis of Theorem 3
of the source as printed (p. 10), with Definitions 4 and 5. `Witness` stands beside every `Holds` and
beside `StrictlyWeaker`.

## The refutation report

`review_refutation.md` gives no counterexample to the Statement. I checked what it gives.

*   **Weight of a state that `θ` leaves at once: confirmed, the sentence of `claim.md` is false.** Both
    players get 1 if they match and 0 otherwise, `δ = 0`, `m = 1`, `θ` plays `BB` after `AA` and `AA` after
    every other state. `θ` is strict (gap 1) and leaves `AA` and `BB` at once. In my own computation the
    weights of `AA` and `BB` are 0.4964 and 0.4893 at `τ = 1/5`, and both round to 0.5 at
    `τ = 1/20`. Required change 1.
*   **"Infinite exactly at pure profiles": confirmed, false.** At `(1/2, 1/2, 0)` the slope of
    `Σ y ln y` towards the third action is infinite. Required change 2.
*   Its instances satisfy the hypotheses as it says: I recomputed the gaps of the Prisoners' dilemma, the
    case `δ = 0`, `m = 0`, and the case with one action. The family of mixed equilibria in its part 4
    is the line that `NotRegular.lean` uses, and I checked by hand that Theorem 1 of Bhaskar, Mailath and
    Morris, with their loss equal to `g`, gives a continuum exactly when `δ > g/(1+g)`.

**What it missed, and what I tried** (own implementation from `Setup.lean`, 40 to 150 digits; scripts and
outputs in my run directory; L5). It reached `m = 0`, `δ = 0`, `n = 1`, ties, and the threshold of part 4.

*   `δ` very close to the threshold and to 1 for part 2: `(g, δ)` = (1, 0.501), (1, 0.999), (0.001, 0.9),
    (100, 0.9999), and recall 2 at (1, 0.9). With one radius per game, scaled to its gap, the ratio
    `|B̃(x) - p| / |x - p|` falls to at most 7.1e-10 at the second of the values of `τ`, and all starting
    points of the ball lead to the same rest point. With the fixed radius 0.02 the ratio exceeds 1 at
    `δ = 0.501` and `δ = 0.999`. That is no conflict: `r` may depend on the game, and `claim.md` gives
    no size.
*   14 random games with 2 or 3 players, 2 or 3 actions and recall 0 to 2, no potential imposed: same
    outcome at the two smaller values of `τ`. At the largest one, `τ` between 0.05 and 0.25 times the
    gap, the iteration from `θ` ends outside the ball, or does not end, in six of them. The claim needs "small `τ`", and so does its title.
*   12 weighted trajectories, some from `θ` itself, with `min Γ` from 3.4e-4 down to 7.6e-11, until
    `t = 12 / min Γ`: the distance from `p` never increases, and the least average rate is between 0.90
    and 1.13 times `min Γ`.
*   Seven of the rows of the table in `evidence.md` (the Prisoners' dilemma at `r = 0.02`): `|p - θ|`, `min Γ`
    and the spectrum agree. The largest ratios differ, as I used other sample points.

None of this found a counterexample to the Statement.

## Significance

**Closest result.** [CCPW26], Lemmas 8 and 10: a rest point near every regular equilibrium, and at a
pure one the Jacobian of `B̃ - θ` tends to `-Id`. Their proofs use the regularity of that one
equilibrium only. At a rest point the weights multiply the rows of this Jacobian by positive numbers,
which keeps strict diagonal dominance. So existence and linear stability for (SBRD), without a
potential and without a regular game, follow from the source's own lemmas in a few lines.

**What goes beyond it.** The only rest point in a ball that does not shrink with `τ`, and the
exponential bound from the whole ball. For one-shot games Cianfanelli and Como, Lemma 3, have the
self-map of a fixed neighbourhood and its `C¹` extension to zero noise, from which both follow. Here
the entropy in the action values destroys that extension when `m >= 1` and `δ > 0`, and the claim
handles it by contracting only towards profiles with entries at least `η`. That is a real step and I
found it in no source. It is also short and of a known type: strict gaps make the logit exponentially
flat, which beats the factor `1/τ` and the logarithm.

**Criteria.** 4 holds: the hypothesis is strictly weaker with an interpretable witness, and no source
has the uniform ball. 5 holds: Nash reversion in the source's Prisoners' dilemma is an instance people
care about. 6 holds only in part: regular = strict is Doraszelski and Escobar, Proposition 1;
non-regularity in part 4 follows from Bhaskar, Mailath and Morris, Theorem 1; linear stability is
the source's Lemma 10 with a row scaling; and the new part gives no size for `r`, `τ₀` or `c` and no
statement about the learning process. Ashkenazi-Golan et al., Theorems 4.1 and 5.2, already have local
convergence of the *process* to strict equilibria of general repeated games for other learning rules.

So the gain over the strongest baseline is small, and the grade is `INCREMENTAL`: criterion 6, against
[CCPW26], Lemmas 8 and 10, with the row scaling, and Cianfanelli and Como, Lemma 3. The strongest
argument for `SUBSTANTIVE` is that the claim makes rigorous the step on which the source's folk theorem
rests, in games that its Theorem 3 excludes. It fails because that repair alone is the short part. What
would raise the grade: convergence of (SFP) to `p` with positive probability, or explicit bounds on `r`
and `τ₀` in terms of the gap.

## Required changes

1.  [wording] Correct the sentence on the weight of states in "No sizes" of `claim.md`. It says that "a
    state that `θ` leaves at once has a weight `Γ(s)` that is exponentially small in `1/τ`". This is false
    for a state to which play returns: in the matching game above, `θ` leaves `AA` and `BB` at once and
    both weights tend to 1/2. It is true of a state to which play from `θ` never returns.
    Done when: the sentence speaks of states to which play from `θ` never returns, or is removed, and no
    other file of the result has the false form.
2.  [wording] Correct the two false sentences on the entropy in "Why a standard argument does not give it
    at once" of `claim.md`. (a) The derivative of the entropy is not infinite "exactly at pure profiles" but
    wherever some probability is 0, such as at `(1/2, 1/2, 0)`. (b) "So the smoothed best response has no
    bounded derivative on any ball around `θ`" is false for `m = 0` and for `δ = 0`, which the claim covers:
    there the entropy adds the same constant to all action values of a state, the logit does not see it,
    and the derivative is bounded. At `g = 1`, `τ = 1/2` the slope at the boundary grows without bound for
    `m = 1`, `δ = 0.7` (2.2, 4.5, 9.0 at steps 1e-10, 1e-20, 1e-40) and not for `m = 0` or `δ = 0`.
    Done when: (a) says "at the boundary of the simplex" or the like, and (b) is restricted to `m >= 1`,
    `δ > 0` and at least two actions.
3.  [wording] Name the small perturbation in the title. "Near every regular pure equilibrium the learning
    dynamics (SBRD) have a sink" has no condition on `τ`, and it fails for larger `τ`: in the Prisoners'
    dilemma with `g = 1` and `m = 0` the only rest point plays `C` with probability `1/(1 + exp(1/τ))`,
    which is 0.27 at `τ = 1`, while the regular pure equilibrium plays `D` for sure. With `m = 1`,
    `δ = 3/4` and `τ = 1/2` the rest point that I reached from three starts is at distance 0.88 from
    Nash reversion.
    Done when: the `title` of `result.json` and the headings of `claim.md` and `summary.md` say "for small
    `τ`" or "for small perturbations".
4.  [wording] Correct the attribution in the remark on (SFP) in `claim.md`. It says that [CCPW26] argue for
    Benaïm's condition (24) "in their proof of Theorem 2". The argument that (SFP) follows the flow is
    their Theorem 1 and its proof (pp. 17-18), which shows an asymptotic pseudo-trajectory almost surely;
    the proof of Theorem 2 only uses it. They do not mention condition (24).
    Done when: the remark names Theorem 1 and says that what is argued there is the almost sure
    asymptotic pseudo-trajectory property.
5.  [wording] Add [CCPW26], Proposition 2, to the baseline and to its source record. Part 2.2 of that
    proposition says that for small `τ` every rest point of (SBRD) is an `m`-recall `ε`-SPE of the
    unperturbed game, without a potential. This is the last property of part 2 of the claim. The record's
    `contains_result` names Lemmas 8 and 10 only, and the section "Baseline" of `claim.md` does not
    mention it.
    Done when: a `contains_result` use of the record names Proposition 2.2 (p. 9) with this part, and
    "Baseline" of `claim.md` says so.
6.  [wording] Give the record of Giannou et al. its DOI. The record has `"doi": null`, but the NeurIPS page
    that it links to gives the DOI 10.52202/068431-0517, which Crossref has with the same pages.
    Done when: the `doi` of that record is `10.52202/068431-0517`.

## Source checks

I opened every link and DOI. The two Elsevier DOIs lead to the publisher's redirect page, and
10.3982/TE632 to Wiley, which refuses automated access; I read those three texts in other copies.

| Source | Text read | Record |
|---|---|---|
| Cartea, Chang, Penalva, Waldon 2026 | yes: Sections 3 to 5, Appendices A and B | incomplete: Proposition 2.2 is missing (required change 5); the rest is right |
| Doraszelski, Escobar 2010 | yes: Section 5.1 with Proposition 1 | right |
| Bhaskar, Mailath, Morris 2008 | yes: Section 3 with Theorem 1 | right |
| Cianfanelli, Como, arXiv:2307.03507v2 | yes: model, Lemma 3, Theorem 1 | right; see Suggestions |
| Ashkenazi-Golan et al., arXiv:2411.12725v3 | yes: Theorems 4.1, 4.2, 5.2, 5.3 with their settings | right; v3 is of 11 December 2026 |
| Giannou et al. 2022 | yes: the model and Section 4.3 | the DOI is missing (required change 6); the rest is right |
| Benaïm 1999 | yes: Section 7 to Theorem 7.3 | right |

No record has `improved_to` or `answered`, and none is missing: the claim improves no bound and does not
say that it answers a question of a source.

## Open questions

I read the sections of the five open questions of the domain after my search.

*   `patient_repeated_games_not_regular` asks whether, for every stage game of a class, the repeated game
    is not regular for all `δ` near 1 **and all recall lengths from some `m̄` on**. Part 4 gives
    non-regularity for one stage game at recall 1 only. That settles the question for no stage game, and
    the question's section already lists it as known. Not answered, not even in part.
*   `sbrd_convergence_small_perturbation`, `sbrd_convergence_identical_interests` and
    `sbrd_convergence_prisoners_dilemma` ask about **every** solution of (SBRD). The theorem covers
    solutions that start near a strict equilibrium and decides no instance.
*   `belief_free_limit_longer_recall` is about equilibria that are not pure. Not touched.

## Suggestions

Not required.

*   In the record of Cianfanelli and Como and in "Baseline", mention Lemma 3: it has the self-map of a
    fixed neighbourhood for all small noise, from which uniqueness and a basin of fixed size follow in
    the one-shot case.
*   In part 2 of `claim.md`, say that solutions stay in the set of strategy profiles, as `IsSbrdSolution`
    does. The Explorer had to test two readings.
*   [CCPW26], footnote 18, itself says that every strict equilibrium is regular, citing Doraszelski and
    Escobar. "Baseline" could say so for part 1.
*   Ashkenazi-Golan et al., Theorem 5.2, converge to the class of profiles that agree with the equilibrium
    on its path, not to the profile. "Baseline" could be more exact.
*   The first sentence of the docstring of the Lean file calls the equilibria themselves "sinks"; the
    sinks are rest points near them, for small `τ`. The docstring goes on to say this correctly, so it is
    no reason to change the unit.
*   A stronger claim: an explicit `r` and `τ₀` in terms of the gap, `δ`, `I`, `n` and the span of the
    payoffs. The proof seems to give them.

## Unverified sources

*   V. S. Borkar, *Asynchronous Schemes*, in: Stochastic Approximation, Hindustan Book Agency, Gurgaon, 2008, pp. 78-87, https://doi.org/10.1007/978-93-86279-38-5_7.
    *   [CCPW26], footnote 23, cites pp. 85-86 of the Cambridge edition of this book for the passage from
        `B̃ - θ` to the weighted field. The chapter may contain the general argument that positive weights
        preserve stability for maps that contract in the max norm. That would make the linear stability,
        and the exponential bound once the contraction is known, a citation.
    *   It could lower the weight of the novelty, not the verdict. I already count the weights as a
        standard step, so I am confident in the grade `INCREMENTAL` without it.

## Source records

```json
[
  {"authors": ["V. S. Borkar"], "title": "Asynchronous Schemes",
   "venue": "Stochastic Approximation, Hindustan Book Agency, Gurgaon, pages 78-87",
   "year": 2008, "doi": "10.1007/978-93-86279-38-5_7", "arxiv": null,
   "links": ["https://doi.org/10.1007/978-93-86279-38-5_7"],
   "read": "none",
   "note": "Not read: no open copy found. Cartea et al. (2026), footnote 23, cite pp. 85-86 of the Cambridge edition of the book for the passage from the field without weights to (SBRD). It might contain the general argument that positive weights preserve stability for max-norm contractions.",
   "uses": []}
]
```

ANSWERS: none
SIGNIFICANCE: INCREMENTAL
VERDICT: REVISE
