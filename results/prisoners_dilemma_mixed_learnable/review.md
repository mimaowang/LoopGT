# Review: `prisoners_dilemma_mixed_learnable`

Round 1. Unit: `algorithmic_collusion:prisoners_dilemma_mixed_learnable`.

**Outcome.** The theorem is proved, faithful to the Setup, and I could not
refute it. The verdict is `REVISE` because of two public statements around the
theorem, not because of the theorem. Two source records say that it answers part
of the question of [CCPW26]. That question is about *regular* repeated games,
and no game that the theorem covers is regular (shown below). Both changes are
to prose and records; the Lean files can stay as they are.

## My reading of the Lean statement

From the claim's file, the sealed challenge and the Setup alone.

*   `IsPatientPD G`: `G` is `prisonersDilemma g δ 1` for some real `g > 0` and
    `δ` with `4g(1-δ) < δ(1+g(1-δ))`. `Valid` adds `0 ≤ δ < 1`. Two players,
    actions `C = 0` and `D = 1`, payoffs `1, -g, 1+g, 0`; the state is the last
    action profile.
*   `IsLinearlyStable G τ θ`: the (SBRD) vector field has a derivative `L` at `θ`
    within the set of strategy profiles, and every complex eigenvalue of `L` with
    an eigenvector in the complexified tangent space has a negative real part.
    At a rest point with `τ > 0` all probabilities are positive, so `L` is
    unique on the tangent space and maps it to itself. The choice `∃ L` leaves
    no loophole.
*   `StableNear G θ`: (a) for all `r > 0` there is `τ₀ > 0` such that for all
    `τ ∈ (0, τ₀)` some rest point is within `r` of `θ`; (b) there are `r, τ₀ > 0`
    such that for all `τ ∈ (0, τ₀)` every rest point within `r` is linearly
    stable. By (a), (b) is not vacuous.

The statement is a conjunction of four parts:

1.  Some valid instance satisfies `IsPatientPD`, and every one has a `θ` that is
    a regular equilibrium of the game at `τ = 0`, not pure, with `StableNear`.
2.  For every `g > 0` there is `δ₀ < 1` such that every `δ ∈ (δ₀, 1)` has a
    non-pure SPE `θ` such that for every `r > 0` there is `τ₀ > 0` such that for
    every `τ ∈ (0, τ₀)` some rest point within `r` of `θ` is linearly stable.
3.  For `g > 0`, `0 ≤ δ < 1` and the strict inequality there are
    `x ∈ (1/2, 1)` and `y ∈ (0, 1)` for which `mixAfterCD g δ x y` has all the
    properties of part 1.
4.  For `g > 0`, `0 ≤ δ < 1` and any `x, y ∈ (0, 1)`: if `mixAfterCD g δ x y` is
    an SPE at `τ = 0`, the inequality holds with `≤`.

It says nothing about the paths of (SFP), the size of `r` or `τ₀`, the basin of
attraction, or whether the *game* is regular.

**Comparison.** The title, the four items of `claim.md` and the first paragraph
of `summary.md` say the same. The text claims more in one respect only, the
relation to the literature's question and to the domain's list (required changes
1 and 2).

## Soundness

*   **Verification.** `python -m loopgt audit algorithmic_collusion`: the
    theorem is `proved`, with the axioms `propext`, `Classical.choice` and
    `Quot.sound`; all 41 theorems of the domain are `proved`. `freeze check`:
    OK. No `sorry`, `axiom` or `native_decide` in the proof folder. There are no
    certificates. L1 is the right label.
*   **Faithfulness.** The Setup is the sealed one. Part 1 uses `Witness` and
    `Holds`. Parts 2 to 4 are direct statements over sealed definitions and the
    file's own `IsLinearlyStable`, `StableNear` and `mixAfterCD`, which I checked
    above. Payoffs agree with Appendix B of the published paper.
*   **Hypotheses.** They can hold: `g = 1/20`, `δ = 1/6` (`24/144 < 25/144`), with
    `x = 3/5`, `y = 1/7`. Every bound type has elements.
*   **Formulas in the prose.** Checked: at `g = 1` the condition is
    `δ² - 6δ + 4 < 0`, so `δ > 3 - √5`; `δ > (1+3g)/(2+3g)` suffices; with the
    continuation values fixed the `2 × 2` game after `CD` is of coordination
    type; the value of player 1 at `CD` is `xL - (1-x)g`.

### The refutation report

`review_refutation.md` reports no counterexample, and I found none. I checked
its instances with my own code, written from the Setup's definitions:

| `(g, δ, x, y)` | (*) | SPE, exact | determinant of the two gains after `CD` in `(x, y)` |
|---|---|---|---|
| `(1/20, 1/6, 3/5, 1/7)` | yes | yes | `3185/196608` |
| `(95/31, 19/21, 15/29, 1/4)` | yes | yes | not 0 |
| `(99/34, 11/12, 9/13, 4/19)` | yes | yes | not 0 |
| `(46/49, 23/30, 5/8, 4/19)` | yes | yes | not 0 |

In each, the derivative of either gain in the player's own mix is exactly 0, the
two cross derivatives have opposite signs, and all other incentives are strict.
So all four are confirmed, and so is regularity. Its symbolic argument for
part 4 is right and is the one that the Lean proof uses (`bound_of_isSPE`).

### What I tried beyond it

Scripts are in this run's `scripts/`. The numerical values are L5.

*   **Spectrum by direct computation, with 300 to 1,200 digits**, at the rest
    point that Newton's method finds from `θ`. It includes the weights `Γ`,
    computed by an elimination that keeps tiny weights accurate. In units of
    `Γ(CD)`:

    | `g` | `δ` | `τ` | distance to `θ` | largest pair |
    |---|---|---|---|---|
    | 0.05 | 1/6 | 0.001 | 0.033 | `-1.00 ± 24.98i` |
    | 1 | 0.76395 (threshold 0.763932) | 0.002 | 0.014 | `-1.00 ± 117.87i` |
    | 1 | 0.8 | 0.01 | 0.003 | `-1.00 ± 103.88i` |
    | 1 | 0.95 | 0.002 | 0.00003 | `-1.00 ± 3207i` |
    | 0.001 | 0.005 | 0.00002 | 0.018 | `-1.00 ± 31.81i` |
    | 100 | 0.998 | 1 | 0.0005 | `-1.00 ± 195.7i` |

    Every eigenvalue at every computed rest point near `θ` has a negative real
    part. The values at `(1, 0.8, 0.01)` and at `(5, 0.95, 0.05)`, `±114.86i`,
    agree with the table in `evidence.md`.
*   **The partner `1 - x`.** An eigenvalue with a positive real part at all nine
    points where Newton's method converged and the precision sufficed, as
    `claim.md` says. At two more points the result was not usable.
*   **What did not come out.** For patient players and a `τ` that is too large
    (`(1, 0.95, 0.03)`, `(1, 0.99, 0.1)`, `(0.001, 0.5, 0.0001)`) Newton's method
    leaves `θ` for permanent defection. At `(1, 0.99, 0.004)` the rest point
    found is stable but 0.22 away. That is consistent with "for small `τ`". My
    last 1,200-digit batch hit its time limit after three of seven cases. I
    then ran `g = 100` (`τ = 1` and `2`) and `g = 1000` (`τ = 20`) at 300 digits,
    and they were stable. `(0.001, 0.5)` at a `τ` small enough to stay near `θ`
    was never computed; the proof covers it, my computation does not.
*   **The edge `x = 1/2`, equality in (*).** Not covered, and `claim.md` says so.
*   **Is the game ever regular under (*)?** No. This is required change 1.

### No game of the claim is regular

`claim.md` and `summary.md` say that the game is not regular "for `δ` close to 1".
In fact it is not regular at any `(g, δ)` that satisfies (*).

(*) is `g(1-δ)(4-δ) < δ`, and `4 - δ > 1`, so `(1-δ)g < δ`. Bhaskar, Mailath and
Morris (2008), Theorem 1, with their loss `ℓ = g` as here, give a completely
mixed one-memory equilibrium for all values `W_CD < W_CC < 1` of each player with
`(1-δ)g ≤ δ W_CD` and `(1-δ)g/δ + δ W_CD ≤ (1-δ)g + W_CC`. Once `(1-δ)g < δ`,
every `W_CD` strictly between `(1-δ)g/δ` and 1 and every `W_CC` strictly between
`W_CD` and 1 satisfy both strictly, so there is a continuum. The map `M` of
Definition 4 vanishes along it, for every choice of reference actions, so its
derivative there is not injective. These equilibria are not regular, and neither
is the game (Definition 5).

As a check I took 150 random rational points `(g, δ)` of the region, `g` from
0.001 to 400, and two such equilibria at each. All 300 are completely mixed and
are SPE in exact arithmetic.

## Required changes

1.  [wording] The result answers no part of the source's question, which is about
    regular games. `sources.json` has `"answered": "part"` at Section 4.3 of
    [CCPW26] and at p. 45 of Chang's thesis. Both places ask "if mixed equilibria
    can be learned in a regular repeated potential game". By the argument above,
    every game that the theorem covers fails to be regular, so the theorem
    settles no case of that question. A `part` needs at least one. The note of
    the first record ("The result answers it for one equilibrium") and the words
    "for `δ` close to 1" in `claim.md` and "for `δ` near 1" in `summary.md` leave
    the reader to think that some covered games might be regular.
    Done when: neither record has the field `answered`, and each either keeps
    `poses_question` with a note that the question is about regular games and is
    not answered here, or has no such use; the note of the first record no longer
    says that the result answers the question; and `claim.md` and `summary.md`
    say that the game is not regular anywhere under (*), with the reason
    (`(1-δ)g < δ` and Theorem 1 of Bhaskar, Mailath and Morris), and that this
    remark is not part of the Lean theorem.
2.  [wording] `summary.md` calls the survey question an open question of the
    domain, which it is not. It says "This answers the domain's open question
    `prisoners_dilemma_mixed_learnable` with yes". `questions.json` has no such
    question: the survey proposed it, and the review of that survey dropped it as
    answered yes, with the equilibrium and the `2 × 2` Jacobian that this claim
    proves. `evidence.md` says where the argument comes from; the summary, which
    more people read, and the bullet "The question" in `claim.md` do not.
    Done when: `summary.md` no longer calls it an open question of the domain,
    and `summary.md` and `claim.md` each say that the survey's review had already
    sketched the answer and that this result proves it.

## Significance

**Grade: INCREMENTAL.**

*   **Closest results.** (a) The project's sealed
    `mixed_equilibria_unstable_refutation`: one two-player potential game, regular,
    `m = 1`, `δ = 1/2`, an equilibrium in which both players mix in one state, and
    rest points near it that are not linearly unstable. (b) Hofbauer and Hopkins
    (2005), Lemma 4.4 and Theorems 4.5 and 4.6: the sign of the product of the
    cross effects decides between a stable pair and a saddle. (c) Geng et al.,
    arXiv:2601.07142v2: with entropy regularisation, mixed equilibria of a
    constant-sum stochastic game become stable under actor-critic learning.
*   **What is new.** No source that I found has a mixed equilibrium of the repeated
    Prisoners' dilemma that is stable under smooth fictitious play or (SBRD).
    Against (a) the gain is real: linear stability and not only the absence of
    instability, every rest point near the equilibrium, the standard example, all
    `g > 0`, an explicit range of `δ`, and a threshold.
*   **Criterion that fails: 4, against baseline (a); the gain is small.** The
    surprising fact, that with recall a mixed equilibrium of a potential game
    need not be unstable under (SBRD), is already in (a), and
    `claim.md` says that the method is that of (a) with parameters. The
    conjecture of the literature is refuted by (a), not here, and this claim
    covers no game of its class. The question that it does answer was posed by the
    project and was answered there by a sketch of half a page.
*   **Criterion 5** holds in part. The parameters are those that a modeller uses.
    The equilibrium mixes only after `CD`, which is off the path from `CC`, where
    play and payoffs are those of Nash reversion. So learning it yields no new
    outcome from `CC`. The eigenvalues of that state carry `Γ(CD)`, between
    `1e-10` and `1e-200` at the points of the table above, so the dynamics near
    the rest point are extremely slow.
*   **Strongest reason for `SUBSTANTIVE`, and why it fails.** Two papers expect
    the opposite, and this is the canonical game for all `g`. But neither paper
    states a theorem that this contradicts, and the expectation had already failed
    in (a).
*   **What would raise it.** Convergence of (SFP) to such a rest point with
    positive probability, a stable mixed equilibrium whose payoffs no stable pure
    one gives, or a criterion for general repeated games that decides which mixed
    equilibria are stable.

## Open questions

None of the five questions that `questions.json` lists as `open` is answered.

*   `sbrd_convergence_prisoners_dilemma` asks whether *every* solution of (SBRD)
    converges to the rest points, for all `g`, `δ` and `τ`. Local stability of
    some rest points at small `τ` decides neither direction.
*   `sbrd_convergence_small_perturbation` and
    `sbrd_convergence_identical_interests` ask for global convergence in classes
    of games; the same holds.
*   `patient_repeated_games_not_regular` is about every stage game of the folk
    theorem and long recall. The theorem says nothing on the regularity of a game.
*   `belief_free_limit_longer_recall` is about completely mixed equilibria and
    longer recall. This equilibrium mixes in one state, with recall 1.

Part 2 of the theorem is the affirmative form of the question
`prisoners_dilemma_mixed_learnable` of the first version of the survey. It is not
in `questions.json`, so it has no line below.

## Source checks

| Source | Text read | Record |
|---|---|---|
| Cartea, Chang, Penalva, Waldon (2026) | yes, the published version in `notes/sources/`: Sections 4.3 and 5.1, Definitions 4 to 6, Appendix B | identifiers right; `answered: part` and the note are wrong (required change 1) |
| Chang (2025), thesis | p. 45 and the theorem before it; the rest searched for mixed equilibria | identifiers right; `answered: part` is wrong (required change 1) |
| Hofbauer, Hopkins (2005) | yes: Theorems 3.3, 4.5, 4.6, 4.9, Lemma 4.4 | right |
| Doraszelski, Escobar (2010) | yes, Example 2 | right; `contains_result` names all that it contains of the result |
| Bhaskar, Mailath, Morris (2008) | yes, the published version at the link: Theorems 1 and 2 | right; but Theorem 1 covers the whole region (*) here, not only `δ` close to 1 |
| Ashkenazi-Golan, Mergoni Cecchelli, Plumb, Possnig, arXiv:2411.12725v3 | yes, Section 6 | right; the PDF spells the first author as the record does, the arXiv page without the first "h" |
| Zhang, Ren, Li, arXiv:2106.00198v5 | yes, Theorem 4 and Remark 2 | right |
| Possnig (2026) | yes, the version of 20 March 2026 at the link: Theorems 1 and 2 | right |
| Dutta, Siconolfi (2010) | abstract only | right as far as the abstract and Crossref show |
| Ellison, Fudenberg (2000) | no; what Hofbauer and Hopkins report | identifiers right |

Every source that the result's files cite has a record.

## Suggestions

Not required.

1.  Cite Geng, Chen, Barfuss, Liu, Wang, Tang and Fu, arXiv:2601.07142v2, next to
    the sentence that stable mixed equilibria are known for other *one-shot* games.
    Their Proposition 1 and their two-state Matching Pennies show one in a
    constant-sum stochastic game under entropy-regularised learning.
2.  `claim.md` lists (*) among the hypotheses of the whole statement. Part 4 does
    not assume it, and would be empty if it did. Say that part 4 assumes only
    `g > 0` and `0 ≤ δ < 1`.
3.  Say that the equilibrium mixes off the path from `CC` only, so that its
    payoffs there are those of Nash reversion.
4.  Doraszelski and Escobar prove regularity in a game with two states. "A regular
    mixed equilibrium of this game was known" in `summary.md` could say so.

## Unverified sources

*   P. K. Dutta and P. Siconolfi, Mixed strategy equilibria in repeated games with one-period memory, International Journal of Economic Theory 6 (2010) 167-187, https://doi.org/10.1111/j.1742-7363.2009.00128.x
    *   Read: the abstract. It characterises the *totally* mixed equilibria with
        one-period memory. It could contain facts on partially mixed equilibria
        such as `mixAfterCD`, which would reduce the novelty of parts 3 and 4, not
        of the stability. It would not change the verdict. Confidence without it:
        high.
*   G. Ellison and D. Fudenberg, Learning Purified Mixed Equilibria, Journal of Economic Theory 90 (2000) 84-115, https://doi.org/10.1006/jeth.1999.2581
    *   Known from Hofbauer and Hopkins. One-shot games. It could contain a
        stability criterion that applies to the block after `CD`, which would
        support the grade, not change the verdict. Confidence without it: high.

## Source records

none

ANSWERS: none
SIGNIFICANCE: INCREMENTAL
VERDICT: REVISE
