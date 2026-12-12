# Review of the challenge `algorithmic_collusion@mixed_equilibria_unstable`

Run `20261212T021403Z-setup_reviewer-claude-code-6f94`, Setup Reviewer, unattended.

Unit: `domains/algorithmic_collusion/challenges/mixed_equilibria_unstable.json`,
`lean/LoopGT/Domains/AlgorithmicCollusion/Challenges/MixedEquilibriaUnstable.lean`,
`domains/algorithmic_collusion/challenges/mixed_equilibria_unstable/calibration.json` and
`lean/LoopGT/Domains/AlgorithmicCollusion/Challenges/MixedEquilibriaUnstable/Calibration.lean`.

The question (Q34) was read first, then [CCPW26] (local copy of the published text,
`notes/survey_algorithmic_collusion/ccpw26.txt`): Sections 3.1 to 4.3 ((1) to (14), (SBRD),
Definitions 2 to 6, Propositions 1 and 2, Theorems 2 and 3 and the paragraph after Theorem 3 that
states the conjecture) and Appendix A.2 (Proposition 3, (A.17), C1 to C5, Lemmas 7 to 10, (A.18)
to (A.23)). Notes on what a faithful statement must say were written to the run directory
(`notes_step1.md`) before the Lean files were opened. The sealed Setup was not reviewed again;
only the definitions the challenge uses were read.

Checks run: `lake build LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable
LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration`: build
completed successfully. `python -m loopgt status`: ledger OK. `python -m loopgt freeze check`:
frozen files OK. The audit quoted in the task proves all twelve targets from the three standard
axioms.

## Sides and baselines

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none (`kind: conjecture`) | `stmt : Prop`, no baseline | the source states a conjecture, no bound ([CCPW26], Section 4.3) | right |

## Definitions and statements

| Definition / statement | Source reference | Verdict | Note |
|---|---|---|---|
| `instanceClass` | Theorem 3 and Section 4.3, "regular repeated potential game"; Definition 5; Lemma 1 | right | `IsPotentialGame` (exact potential of the stage game) ∧ `IsRegularGame`; `Valid` is added by `Holds`/`Witness` through `family`. Every `m ≥ 0` and `δ ∈ [0, 1)` admitted, as the question says. |
| `IsNonPureEquilibrium` | Definitions 3 (with `τ = 0`) and 6 | right | `IsSPE 0 θ ∧ ¬ IsPure θ`. `IsSPE` contains `IsStrategyProfile`, so "not pure" is "some probability is neither 0 nor 1", which admits profiles pure in some states (Definition 6 calls pure only a pure strategy profile). The equilibrium is of the unperturbed game, not a rest point. |
| `strategyProfiles` | Section 3.1, `G = Δ(A^i)^{I×|S|}` | right | |
| `sbrdWeight` | (12), (13); Section 4.1 (unique for `τ > 0`) | right | `Classical.choose` of a stationary distribution of `P_{B̃(τ;θ)}`. On `G` and for `τ > 0` the chain is irreducible (every profile has positive probability and the window shift reaches every state in `m` steps), so the choice is the unique `Γ`; the derivative within `G` only sees these values. |
| `sbrdVectorField` | (SBRD), Section 3.4 | right | `Γ(s) (B̃^i_{a|s}(τ;θ) − θ^i_{a|s})` via the Setup's `sbrdField`; it is the (SBRD) field, not `H^τ` of (A.18). |
| `tangentSpace` | the directions of the affine hull of `G` | right | `∑_a v^i_{a|s} = 0` for every `i, s`. |
| `HasUnstableEigenvalueOn` | question, "an eigenvalue with positive real part" | right | Complex eigenpair written over `ℝ`: `L u = x u − y w`, `L w = y u + x w`, `x > 0`, `(u, w) ≠ 0`, `u, w ∈ T`. Since the field maps `G` into `T`, the derivative maps `T` into `T`, and this says exactly that `L|_T` has a complex eigenvalue with positive real part. Strict `>`. |
| `IsLinearlyUnstable` | question; Lemma 10's linearisation, for the (SBRD) field | right | `∃ L`, `HasFDerivWithinAt (sbrdVectorField G τ) L (strategyProfiles G) θ` ∧ unstable eigenvalue on `T`. At a rest point for `τ > 0` (interior: `IsRestPoint` contains `IsStrategyProfile`, and `Γ > 0` forces `θ = B̃ > 0`) the tangent cone of `G` is `T`, so `L|_T` is unique and is the Jacobian on the tangent space. The field restricted to `G` near such a point equals a smooth function (closed form (A.15) with `Id − δP_θ` invertible, logit, entropy at positive arguments, the stationary distribution of an irreducible chain), so a derivative exists: the definition is not trivially false (misreading 3), and junk values off `G` play no role. |
| `UnstableNear` | question; Lemma 8 (`ε` fixed before `τ̂`), Lemma 10 | right | `∃ r > 0, ∃ τ₀ > 0, ∀ τ ∈ (0, τ₀), ∀ θ'`, rest point at `τ`, `dist θ' θ < r` → linearly unstable. The radius precedes `τ`; "∃ r" is right because the condition gets weaker as `r` shrinks. Supremum distance; all norms are equivalent on the finite-dimensional array. |
| `stmt` | Section 4.3, the conjecture as the question states it | right | `Witness family instanceClass ∧ Holds family instanceClass (∀ θ, IsNonPureEquilibrium G θ → UnstableNear G θ)`. The `Witness` conjunct is true (target `witness`) and only meets rule 2; `¬ stmt` is the refutation the question describes. |
| Imports | `docs/domain_packs.md`, "Challenges" | right | The challenge imports only the Setup; the calibration imports only the challenge. |
| Docstrings | | right | They describe the definitions accurately and cite the passages above. |

### Calibration targets

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `witness` | witness | `oneActionGame` is valid and in `instanceClass` (`φ ≡ 0`; only profile `θ ≡ 1`; `M(θ) = θ − 1`, injective derivative) | right; meets the kind (see Suggestion 1) |
| `noRecallField` | known | [CCPW26], Section 3.4: with `|S| = 1`, `Γ ≡ 1` and the field is `B̃ − θ`, at every array and every `τ` (the logit sums to 1, so `P = [[1]]`) | right |
| `nearFixedRadius` | distinguish | misreading 1 (radius after `τ`) and misreading 4 read as "for some `τ`": at `DD` in PD (`m = 0`) the `τ`-dependent version holds for every `τ > 0`, while `UnstableNear` fails because `pdRest 0 τ → DD` with Jacobian `−Id` | right |
| `complexEigenvalue` | distinguish | misreading 2: `[[1, −1], [1, 1]]` satisfies `HasUnstableEigenvalueOn` and has no real eigenvalue | right |
| `jacobianNonzero` | distinguish | misreading 3: in Coord (`c = 1`) at `τ = 1/4`, a derivative within `G` at `half` exists and maps `e_0 + e_1` to itself; `half` is linearly unstable. Checked by hand: the Jacobian on `T` is `[[−1, 2], [2, −1]]` | right |
| `perturbationDependence` | distinguish | a field or Jacobian that ignores `τ`: `half` in Coord unstable at `τ = 1/4`, a rest point and not unstable at `τ = 1`. Its note now says it does not separate misreading 4 | right |
| `smallPerturbation` | distinguish | misreading 4 ("for every `τ > 0`"): `UnstableNear` holds at `pdRest 0 1` in PD while that point is itself a stable rest point at `τ = 1`; misreading 5 (existential or unbounded "near"): no rest point of PD is unstable, so both readings fail at `pdRest 0 1` while `UnstableNear` holds | right |
| `everyRestPoint` | distinguish | a linear-instability definition constant on rest points: in `coordLn` at `τ = 1`, `half` (off-diagonal `ln 3 > 1`) unstable and `q34` (off-diagonal `(3/4) ln 3 < 1`) not, both within `1` of `00`. Checked by hand: `σ(ln 3) = 3/4`. Its note now says it does not separate a misreading of `UnstableNear` | right |
| `partlyPure` | distinguish | misreading 6, narrowed: in Coord with `m = 1`, `δ = 0`, the profile pure in state `00` and `½, ½` elsewhere is a non-pure equilibrium, not interior. With `δ = 0` each state's mixed actions are a stage Nash equilibrium, so it is an SPE of `G^∞_1(0)` | right |
| `equilibriumNotRestPoint` | distinguish | misreading 6, widened: PD (`m = 0`) has no non-pure equilibrium, while `pdRest 0 1` is a non-pure, non-equilibrium, stable rest point (and an SPE of the perturbed game, Proposition 2.1), so reading the quantified object as a non-pure rest point or perturbed SPE would falsify the first conjunct | right |
| `positiveRealPart` | distinguish | misreading 7: the rotation (eigenvalues `±i`) and `half` in Coord at `τ = 1/2` (eigenvalues `0, −2`, `L(e_0 + e_1) = 0`) are not linearly unstable | right |
| `fieldWeight` | distinguish | misreading 8: in PD with `m = 1` at `τ = 1`, `L pdDirCC = −Γ(CC) pdDirCC` with `Γ(CC) = (1/(e + 1))²`; `H^τ` would give `−1`, the uniform weight `−1/4`. Checked by hand: `V_D − V_C = g = 1` against both actions, so `B̃` and `Γ` are constant on `G` | right |

Each target's hypotheses can hold (only `noRecallField` has hypotheses, and Coord, PD satisfy
them), and no target assumes the answer to the question on another instance: the points where
`UnstableNear` is stated are a pure equilibrium (`DD`) or no equilibrium (`pdRest 0 1`).

### Misreadings of the task

| Misreading | Ruled out by |
|---|---|
| 1. radius chosen after `τ` | `nearFixedRadius` |
| 2. real eigenvalues only | `complexEigenvalue` |
| 3. `fderiv` of a non-differentiable field | `jacobianNonzero` |
| 4. smallness of `τ` dropped or its quantifier changed | "for every `τ`": `smallPerturbation`; "for some `τ`": `nearFixedRadius`; "for arbitrarily small `τ`" (`∃ r ∀ τ̄ ∃ τ < τ̄`): equivalent to the intended reading on every instance (below, Open choices), so it is not a different statement |
| 5. "some rest point near `θ`" or unbounded "near" | `smallPerturbation` |
| 6. "not pure" narrowed / object widened | `partlyPure`, `equilibriumNotRestPoint` |
| 7. "not linearly stable" | `positiveRealPart` |
| 8. Jacobian of `B̃ − θ` or uniform `Γ` | `fieldWeight` |

### Source records (`mixed_equilibria_unstable/sources.json`)

| Source | Text read | Record |
|---|---|---|
| [CCPW26], GEB 157 (2026) 1–21, doi:10.1016/j.geb.2025.11.012 | yes, the sections listed above, from the local copy | right (Crossref: title, four authors, GEB 157, pages 1–21, 2026) |
| Hofbauer and Hopkins, GEB 52(1) (2005) 133–152, doi:10.1016/j.geb.2004.06.006 | no; only the 2000 Edinburgh discussion paper (No. 53) of the same title in `notes/survey_algorithmic_collusion/dl/`, partly | right, `read: quoted` (Crossref agrees on title, authors, volume, issue, pages) |
| Pemantle, Ann. Probab. 18(2) (1990) 698–712, doi:10.1214/aop/1176990853 | no | right, `read: quoted` (Crossref agrees) |
| Brandière, Adv. Appl. Probab. 30(1) (1998) 137–151, doi:10.1239/aap/1035227996 | no | right, `read: quoted` (Crossref agrees) |

## Required changes

none

## Suggestions

1.  Add a target that some valid instance in `instanceClass` has a non-pure equilibrium, for
    example `family.valid (coordGame 1 0) ∧ instanceClass (coordGame 1 0) ∧
    IsNonPureEquilibrium (coordGame 1 0) (binaryProfile (coordGame 1 0) (1/2))`. The `witness`
    target meets its kind, but `oneActionGame` has no non-pure equilibrium, so no target shows
    that the hypothesis of the `Holds` part can hold; if it could not, `stmt` would be trivially
    true. A check by hand finds that it can: the SPE of Coord (`c = 1`, `δ = 0`, `m = 0`) are
    `00`, `11` and `half`; at `half` with reference action `0`, the Jacobian of `M` has rows
    `[1,1,0,0]`, `[0,0,−½,½]`, `[0,0,1,1]`, `[−½,½,0,0]` (full rank), and at the pure ones the
    entry for the other action is `V_1 − V_0 = −1` (full rank). So Coord is regular and the
    hypothesis holds. I do not require it, because the reviewer settles it by hand, but a proved
    target would make that check permanent.
2.  The Hofbauer–Hopkins record could say that the 2000 discussion-paper version is in
    `notes/survey_algorithmic_collusion/dl/`. Its Theorem 4.6 (an isolated interior equilibrium
    of a rescaled partnership game gives a perturbed equilibrium that is unstable for all small
    `τ`) agrees with the reading of the question for `m = 0`.

## Open choices

*   **Order of the radius and `τ`.** The question says only "near `θ`"; the challenge fixes
    `∃ r > 0` before `∃ τ̄`, as the `ε` of Lemma 8 precedes `τ̂`. The alternative is vacuous
    (misreading 1).
*   **"For arbitrarily small `τ`" against "for all small `τ`".** For fixed `r`, the set of
    `τ > 0` at which every rest point within `r` is linearly unstable is definable in `ℝ_exp`
    (exp, log at positive arguments, rational operations, a stationary distribution, a
    finite-dimensional derivative and eigenpair, with real parameters), so it is a finite union
    of intervals and points. Near `0` it therefore contains an interval `(0, ε)` or misses one.
    The two readings agree on every instance, and the challenge's choice is the question's.
*   **Distance.** The supremum distance of Mathlib on the array; any norm gives the same `stmt`.
*   **The Jacobian on the tangent space.** It is taken as the derivative within `G`, restricted
    to `T`, where it is unique at interior points, as the question says; the extension of the
    field off `G` plays no role.
*   **`Γ` off its uniqueness domain.** `Classical.choose`, or `0` when there is no stationary
    distribution. This never matters where `stmt` uses it (on `G`, for `τ > 0`).
*   **Range of `m` and `δ`.** Every `m ≥ 0` and `δ ∈ [0, 1)`, which the question does not
    restrict.
*   **Rest points with an eigenvalue of real part `0`.** They count as not linearly unstable, so
    on the refutation side they count against `stmt`. The question's "positive real part" fixes
    this.
*   **`Witness` conjunct.** Added to `stmt` for rule 2; true, so it changes neither answer.

## Doubts for a human

none

## Unverified sources

*   J. Hofbauer and E. Hopkins, *Learning in perturbed asymmetric games*, Games and Economic
    Behavior 52(1) (2005) 133–152, doi:10.1016/j.geb.2004.06.006. Only a 2000 discussion-paper
    version was seen, in part. It supports the question only as background; no value or
    definition of the challenge rests on it.
*   R. Pemantle, *Nonconvergence to unstable points in urn models and stochastic
    approximations*, The Annals of Probability 18(2) (1990) 698–712, doi:10.1214/aop/1176990853.
    Not read.
*   O. Brandière, *The dynamic system method and the traps*, Advances in Applied Probability
    30(1) (1998) 137–151, doi:10.1239/aap/1035227996. Not read.

VERDICT: APPROVE
