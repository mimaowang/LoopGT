# Review: `prisoners_dilemma_mixed_learnable`

Round 2. Unit: `algorithmic_collusion:prisoners_dilemma_mixed_learnable`.

**Outcome.** The theorem is proved, it is about the sealed Setup, and I could
not refute it. Both changes that round 1 required are done. The text claims no
more than the theorem. The result is new but its gain over this project's own
earlier result is small, so the verdict is `APPROVE` and the grade
`INCREMENTAL`.

## My reading of the Lean statement

From the claim's file, the sealed challenge and the Setup alone, before I
compared it with the text.

*   **The game.** `prisonersDilemma g δ 1`: two players, `C = 0`, `D = 1`, payoffs
    `1, -g, 1+g, 0` at `CC, CD, DC, DD`, own action first; the state is the last
    action profile. `IsPatientPD` asks for real `g > 0` and
    `4g(1-δ) < δ(1+g(1-δ))`, called (*) below; `Valid` adds `0 ≤ δ < 1`.
*   **`IsLinearlyStable G τ θ`.** The (SBRD) vector field has a derivative `L` at
    `θ` within the set of strategy profiles, and every complex eigenvalue of `L`
    with an eigenvector in the complexified tangent space has a negative real
    part. The `∃ L` is no loophole: at a rest point with `τ > 0` all probabilities
    are positive, so `L` is unique on the tangent space and maps it to itself.
*   **`StableNear G θ`.** (a) For all `r > 0` some `τ₀ > 0` such that for all
    `τ ∈ (0, τ₀)` a rest point lies within `r` of `θ`. (b) Some `r > 0` and
    `τ₀ > 0` such that for all `τ ∈ (0, τ₀)` every rest point within `r` is
    linearly stable. By (a), (b) is not empty.

The statement is the conjunction of:

1.  Some valid instance satisfies `IsPatientPD`, and each that does has a regular
    equilibrium (Definition 4) of the game at `τ = 0` that is not pure and is
    `StableNear`.
2.  For every `g > 0` some `δ₀ < 1` such that for every `δ ∈ (δ₀, 1)` some SPE that
    is not pure has, for every `r > 0`, a `τ₀ > 0` such that for all
    `τ ∈ (0, τ₀)` some rest point within `r` is linearly stable. The range
    `δ₀ < δ < 1` does not say `δ ≥ 0`; that only makes the statement stronger.
3.  For `g > 0`, `0 ≤ δ < 1` and (*) there are `x ∈ (1/2, 1)` and `y ∈ (0, 1)`
    such that `mixAfterCD g δ x y` has the three properties of part 1.
4.  For `g > 0`, `0 ≤ δ < 1` and any `x, y ∈ (0, 1)`: if `mixAfterCD g δ x y` is an
    SPE at `τ = 0`, then (*) holds with `≤`.

It says nothing on the paths of (SFP), on the size of `r`, `τ₀` or a basin, or on
whether the *game* is regular.

**Comparison.** The title, `claim.md`, the `claim` field of `result.json` and
`summary.md` say the same or less. The title calls the equilibrium "linearly
stable", short for "the rest points near it are"; the first paragraph of the
summary says so in full.

## Soundness

*   **Verification.** `python -m loopgt audit algorithmic_collusion`: all 41
    theorems `proved`, this one included, with the axioms `propext`,
    `Classical.choice` and `Quot.sound` only. `freeze check`: OK. No `sorry`,
    `axiom` or `native_decide` in the proof folder. There are no certificates. L1
    is right.
*   **Faithfulness.** The Setup is the sealed one. Part 1 uses `Witness` and
    `Holds`; parts 2 to 4 are direct statements over sealed definitions and the
    file's own three, which I read above. The payoffs are those of Appendix B of
    the published paper, and Definitions 4 to 6 agree with it.
*   **Hypotheses.** They can hold: `g = 1/20`, `δ = 1/6`, `x = 3/5`, `y = 1/7`.
*   **The prose argument** in `evidence.md`. I rederived the values at `CD`, both
    equations of indifference, the strict incentives elsewhere, the sufficient
    bound `δ > (1+3g)/(2+3g)`, and the signs of the cross effects with fixed and
    with moving continuation values. All are right. The count of 968 grid points
    and the ten predicted pairs of the table reproduce exactly.

### The earlier required changes

1.  *The result answers no part of the source's question.* **Done.** Both records
    lost `poses_question` and `answered`, and both notes say that the question is
    about regular games and is not answered. `claim.md` and `summary.md` say that
    the game is not regular anywhere under (*), give the reason, and say that this
    is not part of the Lean theorem. I checked the remark again, below.
2.  *The survey question is no open question of the domain.* **Done.** `summary.md`
    and `claim.md` say that the survey's review had sketched the answer and
    dropped the question. `frontier_review_agent.md` has that sketch.

### The refutation report

It reports no counterexample and I found none. I checked its instances with my own
code, written from the Setup's definitions (`scripts/exact.py`, `regular.py` in
my run directory):

| Instance | SPE, exact | Determinant of the 16 × 16 Jacobian of `M` |
|---|---|---|
| `(g, δ, x, y) = (1/20, 1/6, 3/5, 1/7)` | yes | `91/2097152000000`, as it says |
| the same with `x = 2/5` (the second root; mine, not in the report) | yes | `-273/1982464000000` |
| both mix after `CC`, `g = 1/3`, `δ = 9/16`, probability `2/3` | yes | `-16/59049` |

For the first, its action-value gaps and the two cross effects `91/256` and
`-35/768` are right. For the third, both cross effects are `4/3`, so the sign
pattern is that of a saddle. Its formula for player 1's gain proves part 4, and
its eigenvalue formula agrees with my computation.

### What I tried beyond it

The numerical values are L5.

*   **Part 4.** At 3,709 random rational `(g, δ)` where (*) fails strictly,
    `δ = 0` included, player 1's gain from `C` after `CD` is negative at a random
    `x` and at `x = 1/2`. No equilibrium of the form, as the theorem says.
*   **Other rest points in a fixed ball**, which the report could test only in
    part. For `(g, δ, τ) = (1, 0.8, 0.01)`, `(0.1, 0.4, 0.002)`,
    `(5, 0.95, 0.05)` and `(1, 0.765, 0.0005)`, 25 random starts each in a ball of
    half the distance to the nearest edge: all 100 reach the same rest point.
*   **Spectrum with the true weights `Γ`**, 300 to 900 digits, at six points from
    `g = 0.05` to `30`, one of them just above the threshold
    (`g = 1`, `δ = 0.7640`). All eight eigenvalues have a negative real part, and
    the largest is `-1.0` times the smallest weight. The pair at
    `(1, 0.8, 0.02)`, `-1.00015 ± 52.41i` in units of `Γ(CD)`, is that of
    `evidence.md`.
*   **The partner `1 - x`.** An eigenvalue with a positive real part at all six
    points, as `claim.md` says.
*   **Equality in (*)**, which the claim excludes. At `g = 1`, `δ = 3 - √5` there
    are two rest points on either side of `x = 1/2`, one stable and one a saddle,
    for `τ = 0.01` and `0.003`. At `τ = 0.001` my precision did not suffice. This
    suggests that "every rest point near it is stable" fails there, so that the
    strict inequality in the theorem is needed; I did not prove it.
*   **No game under (*) is regular.** At 200 random rational `(g, δ)` under (*) I
    built a completely mixed profile from Theorem 1 of Bhaskar, Mailath and Morris
    with `W_CD` and `W_CC` strictly inside their range. All 200 have
    probabilities strictly between 0 and 1, are indifferent in every state and are
    SPE, in exact arithmetic. The argument in `evidence.md` is right.

## Required changes

none

## Significance

**Grade: INCREMENTAL.** Criterion 4 of the rubric holds only with a small gain.

*   **Closest results.** (a) The project's sealed
    `mixed_equilibria_unstable_refutation`: in one potential game with recall 1,
    rest points near a mixed equilibrium are not linearly unstable. It already
    refutes the published conjecture. (b) Geng et al., arXiv:2601.07142v2: with
    exploration, a constant-sum stochastic game converges to a mixed equilibrium,
    by computation and for another learning rule. (c) Hofbauer and Hopkins (2005),
    Lemma 4.4 and Theorems 4.5 to 4.9: the sign of the product of the cross effects
    decides between a stable pair and a saddle.
*   **What is new.** My search found no mixed equilibrium of a repeated Prisoners'
    dilemma that is stable under smooth fictitious play or (SBRD). Against (a) the
    result has stability and not only the absence of instability, every nearby
    rest point, the standard example, all `g > 0`, and a threshold that is sharp
    for this form.
*   **Why the gain is small.** The surprising fact, that recall can undo the
    instability of mixed equilibria, is already in (a), by the same method. No
    published question is answered: the one in the source is about regular games,
    and none of these games is regular. The survey's review had sketched the
    argument.
*   **Criterion 5** holds in part. The parameters are those of a modeller. But the
    mixing is off the path from `CC`, where play and payoffs are those of Nash
    reversion, and the dynamics near the rest point carry the factor `Γ(CD)`,
    between `1e-9` and `1e-407` at my six points.
*   **What would raise it.** Convergence of (SFP) to such a rest point with positive
    probability; a stable mixed equilibrium with payoffs that no stable pure one
    has; or a criterion that decides, for a class of repeated games, which mixed
    equilibria are stable.

**Why not `KNOWN`.** The standard argument for one-shot games gives a saddle here,
and the step that changes the sign, the derivative of the continuation value, is
not in a source that I found. The sketch is a note of this project, not
literature, and has neither the exact condition nor the proofs.

**Strongest reason to reject that I considered.** That "learnable", in the id and
in the question, says more than is proved: no statement about (SFP) is proved, the
basin has no size, and the games lie outside the class for which the source proves
that learning converges. It fails because the title, the statement and the summary
say "linearly stable" and (SBRD), and `claim.md` and `summary.md` say that nothing
is proved about (SFP) and that the games are not regular.

## Open questions

None of the five questions with the status `open` is answered, in full or in part.

*   `sbrd_convergence_prisoners_dilemma` asks whether *every* solution of (SBRD)
    converges to the rest points, for all `g`, `δ` and `τ`. The theorem gives local
    stability of some rest points for small `τ`, no case `(g, δ, τ)` in which every
    solution converges, and no solution that fails to.
*   `sbrd_convergence_small_perturbation` and `sbrd_convergence_identical_interests`
    ask the same for classes of games. The same holds.
*   `patient_repeated_games_not_regular` asks for a nonregular game for every stage
    game of the folk theorem and long recall. The theorem has one regular
    equilibrium and says nothing on the game.
*   `belief_free_limit_longer_recall` is about equilibria that mix in every state
    and recall at least 2. This one mixes in one state, with recall 1.

Part 2 of the theorem answers `prisoners_dilemma_mixed_learnable`, which is not in
`questions.json`, so it has no line below.

## Source checks

I compared authors, title, venue, year and pages with Crossref or arXiv, and opened
the texts as the table says. For `10.3982/TE632` I used the paper itself.

| Source | Text read | Record |
|---|---|---|
| Cartea, Chang, Penalva, Waldon (2026) | yes, the published version in `notes/sources/`: Section 4.3, Lemma 10, the proof of Theorem 3, Appendix B | right |
| Chang (2025), thesis | yes, Section 4.3.1 and p. 45 | right |
| Hofbauer, Hopkins (2005) | yes, Theorems 4.5, 4.6, 4.9 with their proofs | right |
| Doraszelski, Escobar (2010) | yes, Example 2 | right; `contains_result` names all that it has of the result |
| Bhaskar, Mailath, Morris (2008) | yes, the published version: Theorem 1; of Theorem 2 the statement | right |
| Ashkenazi-Golan, Mergoni Cecchelli, Plumb, Possnig, arXiv:2411.12725v3 | yes, Section 6 | right; the arXiv page spells the first author "Askenazi-Golan", the PDF as the record does |
| Zhang, Ren, Li, arXiv:2106.00198v5 | yes, Theorem 4 and Remark 2 | right |
| Possnig (2026) | yes, Theorems 1 and 2 | right |
| Dutta, Siconolfi (2010) | no; the abstract, as search results report it | right as far as Crossref shows |
| Ellison, Fudenberg (2000) | no; the abstract, as search results report it | right as far as Crossref shows |
| Geng, Chen, Barfuss, Liu, Wang, Tang, Fu, arXiv:2601.07142v2 | yes, Proposition 1 and Section 5; not the appendix | right |

Every source that the result's files cite has a record. No record has
`improved_to` or `answered`, and none is missing.

## Suggestions

Not required.

1.  `summary.md`, "Why it matters", says that the source proves "that regular pure
    equilibria of repeated potential games can be learned". Its Theorem 3 is about
    pure equilibria of *regular repeated potential games*: the game is regular, not
    only the equilibrium. `claim.md` has it right. It is not a required change,
    because it credits the source with more and the claim with nothing more. But the
    next sentence speaks of the Prisoners' dilemma with patient players, where
    Theorem 3 does not apply, so the order of the words matters.
2.  By symmetry the profile that mixes after `DC` in place of `CD` is stable too.
    One sentence in `claim.md` could say so.
3.  G. So and Y.-A. Ma, *Learnable Mixed Nash Equilibria are Collectively Rational*,
    arXiv:2510.14907v2, characterise which mixed equilibria of normal-form games
    smoothed best-response dynamics can approach. It is the recent work nearest to
    the one-shot side of the comparison.
4.  The equality case seems to have two rest points near `x = 1/2`, one stable and
    one a saddle. `claim.md` could say why equality is excluded and not only that
    it is.
5.  For a stronger claim, see "What would raise it" above.

`review_literature.md` was written before I found the published version of the
source in `notes/sources/`, and says that I had read only the thesis. I have since
read the sections named above in the published version. They agree.

## Unverified sources

*   P. K. Dutta and P. Siconolfi, Mixed strategy equilibria in repeated games with one-period memory, International Journal of Economic Theory 6 (2010) 167-187, https://doi.org/10.1111/j.1742-7363.2009.00128.x
    *   No open copy found. The abstract announces a characterisation of the
        *totally* mixed equilibria with one-period memory. It might also treat
        equilibria that mix in one state, which would reduce the novelty of parts 3
        and 4, not of the stability. It would not change the verdict, and hardly the
        grade. Confidence without it: high.
*   G. Ellison and D. Fudenberg, Learning Purified Mixed Equilibria, Journal of Economic Theory 90 (2000) 84-115, https://doi.org/10.1006/jeth.1999.2581
    *   No open copy found. One-shot games. It might have a criterion for 2 × 2 games
        that covers the block after `CD` once the cross effects are given, which
        would support the grade. It would not change the verdict. Confidence
        without it: high.

## Source records

none

ANSWERS: none
SIGNIFICANCE: INCREMENTAL
VERDICT: APPROVE
