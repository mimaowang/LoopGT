module

public import LoopGT.Domains.AlgorithmicCollusion.Setup

/-!
# Challenge `mixed_equilibria_unstable`

The question (`domains/algorithmic_collusion/questions.json`, Q34): can mixed equilibria be
learned in regular repeated potential games? For every valid instance whose stage game is an exact
potential game and whose unperturbed game `G^∞_m(0)` is regular, and for every `m`-recall subgame
perfect equilibrium `θ` of `G^∞_m(0)` that is not pure: are there a radius `r > 0` and a
`τ̄ > 0` such that, for every `τ ∈ (0, τ̄)`, every rest point of (SBRD) within distance `r` of `θ`
is linearly unstable, that is, the Jacobian of the (SBRD) vector field on the tangent space of the
set of strategy profiles has an eigenvalue with positive real part? A proof answers yes. One
instance and one such equilibrium `θ` near which, for arbitrarily small `τ`, some rest point is
not linearly unstable answer no.

It is a yes-or-no question about all these instances at once, so the challenge is a conjecture:
a solution proves `stmt`, the answer yes, or `¬ stmt`, the answer no. It has no baseline.

## Source

[CCPW26] Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic collusion and a folk theorem
from learning with bounded rationality*, Games and Economic Behavior 157 (2026) 1–21,
https://doi.org/10.1016/j.geb.2025.11.012, the source of the sealed Setup:

* Section 4.3, after Theorem 3: "this result does not say if mixed equilibria can be learned in a
  regular repeated potential game. We conjecture that mixed equilibria cannot be learned in a
  regular repeated potential game because mixed equilibria cannot be learned in a potential game
  with classical smooth fictitious play (see Hofbauer and Hopkins, 2005). However, this remains an
  open question beyond the scope of this paper."
* Section 4.3, before (25): "(SFP) cannot converge to an unstable rest point of (SBRD), see for
  example Pemantle (1990) or Brandière (1998)". That is what makes linear instability of the rest
  points near `θ` the sense in which `θ` "cannot be learned"; the two texts were not read.
* Definitions 4 to 6 (regular equilibrium, regular game, pure equilibrium), Lemma 8 (for every
  `ε > 0` there is `τ̂ > 0` such that for all `τ ∈ (0, τ̂)` a rest point of (SBRD) lies within `ε`
  of a regular equilibrium) and Lemma 10 (the counterpart for a pure equilibrium: all the
  eigenvalues have negative real parts for all `τ ∈ (0, τ̂)`), whose order of quantifiers the
  statement follows;
* (12), (13) and (SBRD), Section 3.4:
  `θ̇^i_s(t) = Γ_{B̃(τ; θ(t))}(s) (B̃^i_s(τ; θ(t)) - θ^i_s(t))`.

## The statement

`stmt` is built from the Setup alone, through named parts, so that the calibration can state facts
about each:

* `instanceClass`: valid instances whose stage game is an exact potential game
  (`Instance.IsPotentialGame`) and whose game `G^∞_m(0)` is regular (`Instance.IsRegularGame`,
  Definition 5). Every recall `m ≥ 0` is admitted: the question does not restrict it, and
  `m = 0` is the classical case that [CCPW26] compares with.
* `IsNonPureEquilibrium`: an `m`-recall subgame perfect equilibrium of the unperturbed game
  `G^∞_m(0)` (Definition 3 with `τ = 0`) that is not a pure strategy profile (Definition 6): some
  probability is neither `0` nor `1`. It may be pure in some states and mixed in others.
* `sbrdWeight`: the weight `Γ_{B̃(τ; θ)}` of (SBRD), a stationary distribution of the transition
  matrix `P_{B̃(τ; θ)}` (12), picked by `Classical.choose`. For `τ > 0` and every strategy
  profile `θ` it is the only one (the Setup's target `Stmt_stationaryUnique`), so the choice
  changes nothing where the statement uses it, on strategy profiles.
* `sbrdVectorField`: the right-hand side of (SBRD) as a function of the point,
  `θ ↦ Γ_{B̃(τ; θ)}(s) (B̃^i_s(τ; θ) - θ^i_s)`.
* `tangentSpace`: the arrays `v` with `∑_a v^i_{a|s} = 0` for every player `i` and state `s`, the
  directions of the affine hull of the set `G` of strategy profiles.
* `HasUnstableEigenvalueOn L T`: the real linear map `L` has a complex eigenvalue `x + i y` with
  `x > 0` whose complex eigenvector `u + i w` has `u, w ∈ T`. Written out over `ℝ`,
  `L(u + i w) = (x + i y)(u + i w)` is `L u = x u - y w` and `L w = y u + x w`. A pair of complex
  eigenvalues counts, not only a real eigenvalue.
* `IsLinearlyUnstable`: the vector field has, at the point, a derivative `L` within the set
  `strategyProfiles` of strategy profiles, and `HasUnstableEigenvalueOn L tangentSpace`. At a
  rest point for `τ > 0` every probability is positive (`B̃ > 0`), so near it the set of strategy
  profiles is an open piece of the affine hull of `G` and its tangent cone is `tangentSpace`. Two
  such derivatives therefore agree on `tangentSpace`, and the field maps `G` into `tangentSpace`
  (`∑_a B̃^i_{a|s} = 1`), so `L` restricted to `tangentSpace` is the Jacobian of (SBRD) on the
  tangent space, determined by the field on `G` alone. Arrays outside `G`, where the Setup's
  closed form of the continuation payoff may meet Lean's inverse `0` of a singular matrix, play no
  role.
* `UnstableNear`: for some radius `r > 0` and some `τ̄ > 0`, for every `τ ∈ (0, τ̄)`, every rest
  point (`Instance.IsRestPoint`) at distance less than `r` from `θ` is linearly unstable. The
  radius is fixed before `τ`, as the `ε` of Lemma 8 is. The distance is the supremum distance of
  Mathlib on the array; all norms on it are equivalent. As the question says, the condition is
  on every rest point near `θ` and asserts none; Lemma 8 gives one near every regular equilibrium
  for small `τ`.

`stmt` is `Witness` of `instanceClass`, which is true and only keeps the `Holds` part from being
vacuous (`AGENTS.md`, rule 2), and `Holds`: in every valid instance of `instanceClass`, every
non-pure equilibrium `θ` is `UnstableNear`. `¬ stmt` says that some valid instance of
`instanceClass` has a non-pure equilibrium `θ` such that for every `r > 0` and every `τ̄ > 0`
some `τ ∈ (0, τ̄)` has a rest point within `r` of `θ` that is not linearly unstable.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

open LoopGT.AlgorithmicCollusion

/-- The instances of the question: the stage game is an exact potential game ([CCPW26],
Theorem 3, "a regular repeated potential game"; `Instance.IsPotentialGame`) and the unperturbed
game `G^∞_m(0)` is regular (Definition 5, `Instance.IsRegularGame`). `stmt` passes it to both
`Witness` and `Holds`, which add the standing assumptions `Instance.Valid`. -/
def instanceClass : LoopGT.Condition family :=
  fun G => G.IsPotentialGame ∧ G.IsRegularGame

/-- `θ` is a mixed equilibrium in the sense of the question: an `m`-recall subgame perfect
equilibrium of the unperturbed game `G^∞_m(0)` ([CCPW26], Definition 3 with `τ = 0`) that is not
a pure equilibrium (Definition 6), since it is not a pure strategy profile. -/
def IsNonPureEquilibrium (G : Instance) (θ : G.StrategyProfile) : Prop :=
  G.IsSPE 0 θ ∧ ¬ G.IsPure θ

/-- The set `G` of strategy profiles ([CCPW26], Section 3.1). -/
def strategyProfiles (G : Instance) : Set G.StrategyProfile :=
  {θ | G.IsStrategyProfile θ}

open Classical in
/-- The weight `Γ_{B̃(τ; θ)}` of (SBRD) ([CCPW26], (12) and (13)): a stationary distribution of the
transition matrix `P_{B̃(τ; θ)}` of the states when every player plays the smoothed best response
to `θ`, and `0` if there is none. For `τ > 0` and every strategy profile `θ` there is exactly one,
so there it is `Γ_{B̃(τ; θ)}`. -/
def sbrdWeight (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) : G.State → ℝ :=
  if h : ∃ Γ, G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) Γ then
    h.choose
  else
    0

/-- The vector field of (SBRD) ([CCPW26], Section 3.4) as a function of the point `θ`:
`θ ↦ Γ_{B̃(τ; θ)}(s) (B̃^i_{a|s}(τ; θ) - θ^i_{a|s})`. -/
def sbrdVectorField (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) : G.StrategyProfile :=
  G.sbrdField τ θ (sbrdWeight G τ θ)

/-- The tangent space of the set of strategy profiles: the arrays `v` whose entries sum to `0` in
every player's every state, `∑_a v^i_{a|s} = 0`. -/
def tangentSpace (G : Instance) : Set G.StrategyProfile :=
  {v | ∀ i s, ∑ a, v i s a = 0}

/-- The real linear map `L` has an eigenvalue with positive real part whose eigenvector lies in
`T`, over `ℂ`: some `x > 0`, some `y` and some `u, w ∈ T`, not both `0`, with
`L u = x u - y w` and `L w = y u + x w`, that is, `L (u + i w) = (x + i y) (u + i w)` for the
complexified map. With `y = 0` and `w = 0` it is a real eigenvalue `x > 0`. -/
def HasUnstableEigenvalueOn {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] V)
    (T : Set V) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ ∃ u ∈ T, ∃ w ∈ T, (u ≠ 0 ∨ w ≠ 0) ∧ L u = x • u - y • w ∧
    L w = y • u + x • w

/-- `θ` is linearly unstable for (SBRD) at `τ`: the vector field `sbrdVectorField G τ` has at `θ`
a derivative `L` within the set of strategy profiles, and the Jacobian `L` on the tangent space
has an eigenvalue with positive real part. At a rest point for `τ > 0`, which gives every action
a positive probability, every such `L` is the same on `tangentSpace`. -/
def IsLinearlyUnstable (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) : Prop :=
  ∃ L : G.StrategyProfile →L[ℝ] G.StrategyProfile,
    HasFDerivWithinAt (sbrdVectorField G τ) L (strategyProfiles G) θ ∧
      HasUnstableEigenvalueOn L.toLinearMap (tangentSpace G)

/-- Every rest point of (SBRD) near `θ` is linearly unstable for small `τ`: for some radius
`r > 0` and some `τ̄ > 0`, for every `τ ∈ (0, τ̄)`, every rest point `θ'` of (SBRD) at `τ` with
`dist θ' θ < r` is linearly unstable. `r` does not depend on `τ` ([CCPW26], Lemmas 8 and 10). -/
def UnstableNear (G : Instance) (θ : G.StrategyProfile) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
    ∀ θ' : G.StrategyProfile, G.IsRestPoint τ θ' → dist θ' θ < r → IsLinearlyUnstable G τ θ'

/-- The conjecture ([CCPW26], Section 4.3): mixed equilibria cannot be learned in a regular
repeated potential game. Some valid instance is in `instanceClass`; and in every one that is, near
every non-pure `m`-recall subgame perfect equilibrium of `G^∞_m(0)`, every rest point of (SBRD) is
linearly unstable for all small enough `τ > 0`. -/
def stmt : Prop :=
  LoopGT.Witness family instanceClass ∧
    LoopGT.Holds family instanceClass
      (fun G => ∀ θ : G.StrategyProfile, IsNonPureEquilibrium G θ → UnstableNear G θ)

end LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable
