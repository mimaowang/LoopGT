module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

/-!
# Calibration of the challenge `mixed_equilibria_unstable`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/algorithmic_collusion/challenges/mixed_equilibria_unstable/calibration.json` lists names
one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the Core
and libraries.

The targets test the parts of `stmt`: `instanceClass` (`Stmt_witness`), `IsNonPureEquilibrium`
(`Stmt_partlyPure`, `Stmt_equilibriumNotRestPoint`), `sbrdVectorField` and `sbrdWeight`
(`Stmt_noRecallField`, `Stmt_jacobianNonzero`, `Stmt_fieldWeight`), `HasUnstableEigenvalueOn` and
`IsLinearlyUnstable` (`Stmt_complexEigenvalue`, `Stmt_positiveRealPart`,
`Stmt_perturbationDependence`) and `UnstableNear` (`Stmt_nearFixedRadius`,
`Stmt_smallPerturbation`, `Stmt_everyRestPoint`). No target assumes or asserts an answer to the
question on another instance than its own; the instances whose `UnstableNear` they state are not
in `instanceClass` with a non-pure equilibrium at the point they name, or the point is no
equilibrium.

## Instances

All have two players, the discount factor `δ = 0`, recall `0` unless said otherwise, and two
actions `0` and `1` but for the witness. With `δ = 0` the action value of an action in a state is
its expected stage payoff against the others' mixed actions in that state, minus the entropy term
of the player's own mixed action, which is the same for all her actions and cancels in the logit
(8). With recall `0` there is one state and `Γ ≡ 1` (`Stmt_noRecallField`). On a strategy profile
`θ`, write `θ^i_0` for the probability of action `0`; the tangent directions at a profile of recall
`0` are spanned by `e_0` and `e_1`, where `e_i` moves player `i` by `(+1, -1)` on `(0, 1)`.

* `oneActionGame`: one action, `u^i ≡ 0`. Every strategy profile is the one profile, which is pure;
  the map `M` of (25) is `θ ↦ θ - 1`, so the game is regular.
* `coordGame c m`, **Coord**: `u^i(a) = c` if `a^0 = a^1` and `0` otherwise, recall `m`; an exact
  potential game with `φ = u^0`. On strategy profiles,
  `B̃^0_0(τ; θ) = σ(c (2 θ^1_0 - 1) / τ)` with `σ` the logistic function, and symmetrically for
  player `1`. The profile `half` with every probability `1/2` is a rest point for every `τ > 0`.
  With `c = 1`, the Jacobian of (SBRD) at `half` on the tangent space has, in the basis
  `e_0, e_1`, the matrix `[[-1, 1/(2τ)], [1/(2τ), -1]]`, with eigenvalues `-1 ± 1/(2τ)` and
  eigenvectors `e_0 ± e_1`: at `τ = 1/4` they are `1` and `-3`, at `τ = 1/2` they are `0` and
  `-2`, at `τ = 1` they are `-1/2` and `-3/2`. The symmetric matrix shows that no complex
  eigenvalue arises. `symDir` is `e_0 + e_1`.
* `coordGame (2 ln 3) 0` at `τ = 1`: the profile `q34` with `θ^i_0 = 3/4` for both players is a
  rest point, since `σ(2 ln 3 · 1/2) = σ(ln 3) = 3/4`. At `half` the Jacobian on the tangent space
  is `[[-1, ln 3], [ln 3, -1]]`, eigenvalues `-1 ± ln 3`, and `ln 3 > 1`; at `q34` it is
  `[[-1, (3/4) ln 3], [(3/4) ln 3, -1]]`, since `σ' = σ (1 - σ) = 3/16`, with eigenvalues
  `-1 ± (3/4) ln 3`, both negative as `ln 3 < 4/3`.
* `prisonersDilemma 1 0 m`, **PD**, the Prisoners' dilemma of [CCPW26], Appendix B, with `g = 1`,
  `δ = 0` and recall `m`, from the Setup. On strategy profiles `V_D - V_C = g = 1` in every state
  for each player, so `B̃(τ; θ)` is the same for every `θ ∈ G`: `D` with probability
  `e^{1/τ} / (e^{1/τ} + 1)`. Its only rest point is `pdRest m τ`, which plays that mixed action in
  every state. With recall `0` the Jacobian on the tangent space is `-Id`. With recall `1` the next
  state is the profile played, `Γ(s)` is the probability of the profile `s` under `pdRest 1 τ`, and
  the Jacobian on the tangent space is `v ↦ -Γ(s) v^i_s`; at `τ = 1`,
  `Γ(CC) = (1 / (e + 1))^2`. The only `m`-recall subgame perfect equilibrium of `G^∞_0(0)` is the
  pure `DD`, since `D` is strictly dominant.
* `coordGame 1 1` with the profile `partlyPureProfile`: action `0` for sure in the state `00` and
  `1/2, 1/2` in the three other states. With `δ = 0` the continuation payoff of a state is the
  stage payoff there, and each state's mixed actions form a stage Nash equilibrium, so it is a
  subgame perfect equilibrium of `G^∞_1(0)`.

## Source

[CCPW26] Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic collusion and a folk theorem
from learning with bounded rationality*, Games and Economic Behavior 157 (2026) 1–21,
https://doi.org/10.1016/j.geb.2025.11.012: Section 3.4 for `Stmt_noRecallField`, Appendix B for
the Prisoners' dilemma.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration

open LoopGT.AlgorithmicCollusion

/-! ## Instances, profiles and directions -/

/-- Two players with one action each, the zero stage payoff, `δ = 0` and recall `0`. -/
abbrev oneActionGame : Instance where
  numPlayers := 2
  numActions := 1
  payoff := fun _ _ => 0
  discount := 0
  recallLength := 0

/-- **Coord**: two players, two actions, `u^i(a) = c` if both play the same action and `0`
otherwise, `δ = 0` and recall `m`. -/
abbrev coordGame (c : ℝ) (m : ℕ) : Instance where
  numPlayers := 2
  numActions := 2
  payoff := fun _ a => if a 0 = a 1 then c else 0
  discount := 0
  recallLength := m

/-- **Coord** with `c = 2 ln 3` and recall `0`, whose rest points at `τ = 1` include the explicit
profile `q34` with `θ^i_0 = 3/4`. -/
abbrev coordLn : Instance :=
  coordGame (2 * Real.log 3) 0

/-- The profile in which every player gives action `0` the probability `p`, and every other action
`1 - p`, in every state. Used for instances with two actions. -/
def binaryProfile (G : Instance) (p : ℝ) : G.StrategyProfile :=
  fun _ _ a => if a.val = 0 then p else 1 - p

/-- The direction `e_0 + e_1`: every player moves `+1` on action `0` and `-1` on the other
actions, in every state. -/
def symDir (G : Instance) : G.StrategyProfile :=
  fun _ _ a => if a.val = 0 then 1 else -1

/-- The rest point of (SBRD) of the Prisoners' dilemma `prisonersDilemma 1 0 m` at `τ`: `C` with
probability `1 / (e^{1/τ} + 1)` and `D` with probability `e^{1/τ} / (e^{1/τ} + 1)`, in every
state. -/
def pdRest (m : ℕ) (τ : ℝ) : (prisonersDilemma 1 0 m).StrategyProfile :=
  binaryProfile (prisonersDilemma 1 0 m) (1 / (Real.exp (1 / τ) + 1))

/-- The state `CC` of the Prisoners' dilemma with recall `1`: both players cooperated in the last
period. -/
def pdStateCC : (prisonersDilemma 1 0 1).State :=
  fun _ => pdCooperate

/-- The tangent direction of player `0` in the state `CC` of the Prisoners' dilemma with recall
`1`: `+1` on `D`, `-1` on `C`, `0` everywhere else. -/
def pdDirCC : (prisonersDilemma 1 0 1).StrategyProfile :=
  fun i s a => if i.val = 0 ∧ s = pdStateCC then (if a.val = 1 then 1 else -1) else 0

/-- The profile of **Coord** with recall `1` that plays action `0` for sure in the state `00`
(both played `0` in the last period) and `1/2, 1/2` in the three other states. -/
def partlyPureProfile : (coordGame 1 1).StrategyProfile :=
  fun _ s a => if s = (fun _ _ => 0) then (if a.val = 0 then 1 else 0) else 1 / 2

/-- The matrix `[[1, -1], [1, 1]]`, with the complex eigenvalues `1 ± i` and no real one. -/
def spiralOut : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -1; 1, 1]

/-- The rotation `[[0, -1], [1, 0]]`, with the eigenvalues `± i`. -/
def rotation : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

/-! ## The instances of the question -/

/-- `witness`: the class that `stmt` quantifies over has a valid instance, `oneActionGame`: an
exact potential game (`φ ≡ 0`) whose only strategy profile is pure and regular. -/
def Stmt_witness : Prop :=
  family.valid oneActionGame ∧ instanceClass oneActionGame

/-! ## The vector field -/

/-- Known, [CCPW26], Section 3.4: "If `|S| = 1` then `Γ_{B̃(τ; θ(t))} ≡ 1`, and (SBRD) reduces to
the standard smoothed best response dynamics". In a valid instance with recall `0`, at every
array `θ` and every `τ`, the vector field is `B̃(τ; θ) - θ`. -/
def Stmt_noRecallField : Prop :=
  ∀ (G : Instance) (τ : ℝ) (θ : G.StrategyProfile), G.Valid → G.recallLength = 0 →
    sbrdVectorField G τ θ = fun i s a => G.smoothedBestResponse τ θ i s a - θ i s a

/-- Misreading 3: the Jacobian is `fderiv` of a field that is not differentiable at the rest point,
for example through a weight `Γ` defined by a choice or a junk value, so that it is `0` and no rest
point is unstable. In **Coord** with `c = 1` at `τ = 1/4`, `half` is a rest point, the field has a
derivative there within the strategy profiles, and it maps the tangent direction `e_0 + e_1` to
itself (eigenvalue `1`): the Jacobian is not `0`, and `half` is linearly unstable. -/
def Stmt_jacobianNonzero : Prop :=
  (coordGame 1 0).IsRestPoint (1 / 4) (binaryProfile (coordGame 1 0) (1 / 2)) ∧
    symDir (coordGame 1 0) ∈ tangentSpace (coordGame 1 0) ∧
    (∃ L : (coordGame 1 0).StrategyProfile →L[ℝ] (coordGame 1 0).StrategyProfile,
      HasFDerivWithinAt (sbrdVectorField (coordGame 1 0) (1 / 4)) L
          (strategyProfiles (coordGame 1 0)) (binaryProfile (coordGame 1 0) (1 / 2)) ∧
        L (symDir (coordGame 1 0)) = symDir (coordGame 1 0)) ∧
    IsLinearlyUnstable (coordGame 1 0) (1 / 4) (binaryProfile (coordGame 1 0) (1 / 2))

/-- Misreading 8: the Jacobian is taken of `B̃(τ; θ) - θ`, the map `H^τ` of [CCPW26], (A.18),
or with `Γ` replaced by the uniform distribution, instead of the (SBRD) field
`Γ_{B̃(τ; θ)}(s) (B̃^i_s(τ; θ) - θ^i_s)`. In the Prisoners' dilemma with recall `1` at `τ = 1`,
`pdRest 1 1` is a rest point, and the field's Jacobian maps the tangent direction `pdDirCC` to
`-Γ(CC) pdDirCC = -(1 / (e + 1))^2 pdDirCC`; the Jacobian of `B̃ - θ` maps it to `-pdDirCC`, and
with the uniform weight to `-pdDirCC / 4`. -/
def Stmt_fieldWeight : Prop :=
  (prisonersDilemma 1 0 1).IsRestPoint 1 (pdRest 1 1) ∧
    pdDirCC ∈ tangentSpace (prisonersDilemma 1 0 1) ∧
    ∃ L : (prisonersDilemma 1 0 1).StrategyProfile →L[ℝ] (prisonersDilemma 1 0 1).StrategyProfile,
      HasFDerivWithinAt (sbrdVectorField (prisonersDilemma 1 0 1) 1) L
          (strategyProfiles (prisonersDilemma 1 0 1)) (pdRest 1 1) ∧
        L pdDirCC = (-(1 / (Real.exp 1 + 1) ^ 2)) • pdDirCC

/-! ## Linear instability -/

/-- Misreading 2: "an eigenvalue with positive real part" read with real eigenvalues only, which
misses a pair `a ± bi` with `a > 0`. The map with the matrix `[[1, -1], [1, 1]]`, eigenvalues
`1 ± i`, has an eigenvalue with positive real part in the sense of `HasUnstableEigenvalueOn`, and
no real eigenvalue. -/
def Stmt_complexEigenvalue : Prop :=
  HasUnstableEigenvalueOn (Matrix.toLin' spiralOut) Set.univ ∧
    ∀ c : ℝ, ¬ Module.End.HasEigenvalue (Matrix.toLin' spiralOut) c

/-- Misreading 7: "linearly unstable" read as "not linearly stable", some eigenvalue with real
part `≥ 0`. The rotation, eigenvalues `± i`, has the complex eigenvector `e_1 - i e_2` with
eigenvalue `i` (real part `0`) and no eigenvalue with positive real part. In **Coord** with `c = 1`
at `τ = 1/2`, `half` is a rest point at which the Jacobian has the eigenvalue `0` on the tangent
direction `e_0 + e_1`, and `half` is not linearly unstable. -/
def Stmt_positiveRealPart : Prop :=
  ¬ HasUnstableEigenvalueOn (Matrix.toLin' rotation) Set.univ ∧
    (∃ u w : Fin 2 → ℝ, (u ≠ 0 ∨ w ≠ 0) ∧ Matrix.toLin' rotation u = -w ∧
      Matrix.toLin' rotation w = u) ∧
    (coordGame 1 0).IsRestPoint (1 / 2) (binaryProfile (coordGame 1 0) (1 / 2)) ∧
    (∃ L : (coordGame 1 0).StrategyProfile →L[ℝ] (coordGame 1 0).StrategyProfile,
      HasFDerivWithinAt (sbrdVectorField (coordGame 1 0) (1 / 2)) L
          (strategyProfiles (coordGame 1 0)) (binaryProfile (coordGame 1 0) (1 / 2)) ∧
        L (symDir (coordGame 1 0)) = 0) ∧
    ¬ IsLinearlyUnstable (coordGame 1 0) (1 / 2) (binaryProfile (coordGame 1 0) (1 / 2))

/-- `IsLinearlyUnstable` depends on `τ`. In **Coord** with `c = 1`, the rest point `half` is
linearly unstable at `τ = 1/4` and, still a rest point at `τ = 1`, not linearly unstable there
(eigenvalues `-1/2` and `-3/2`), so a field or a Jacobian that ignored `τ` would fail it. It does
not mention `UnstableNear` and so does not tell misreading 4 ("for every `τ > 0`") apart:
`Stmt_smallPerturbation` does. -/
def Stmt_perturbationDependence : Prop :=
  IsLinearlyUnstable (coordGame 1 0) (1 / 4) (binaryProfile (coordGame 1 0) (1 / 2)) ∧
    (coordGame 1 0).IsRestPoint 1 (binaryProfile (coordGame 1 0) (1 / 2)) ∧
    ¬ IsLinearlyUnstable (coordGame 1 0) 1 (binaryProfile (coordGame 1 0) (1 / 2))

/-! ## Rest points near a point -/

/-- Misreading 1: the radius of "near `θ`" chosen after `τ`, which makes the condition hold at
every `θ` that is no rest point; and misreading 4 read as "for some `τ`". In the Prisoners' dilemma
with recall `0`, at the pure profile `DD` (`binaryProfile _ 0`): for every `τ > 0` some radius
`r > 0` leaves out every rest point, so the condition with a `τ`-dependent radius holds, and so
does the one with "some `τ`"; but `UnstableNear` fails, since the rest point `pdRest 0 τ`, which
is not linearly unstable (Jacobian `-Id`), tends to `DD` as `τ → 0`. -/
def Stmt_nearFixedRadius : Prop :=
  (∀ τ : ℝ, 0 < τ → ∃ r : ℝ, 0 < r ∧ ∀ θ' : (prisonersDilemma 1 0 0).StrategyProfile,
      (prisonersDilemma 1 0 0).IsRestPoint τ θ' →
        dist θ' (binaryProfile (prisonersDilemma 1 0 0) 0) < r →
          IsLinearlyUnstable (prisonersDilemma 1 0 0) τ θ') ∧
    ¬ UnstableNear (prisonersDilemma 1 0 0) (binaryProfile (prisonersDilemma 1 0 0) 0)

/-- Misreading 4, the smallness of `τ` dropped: "for every `τ > 0`". In the Prisoners' dilemma
with recall `0`, at the profile `pdRest 0 1`: for `τ < 1/2` the only rest point `pdRest 0 τ` stays
away from it, so `UnstableNear` holds; but at `τ = 1` it is itself a rest point and not linearly
unstable, so the condition "for every `τ > 0`" fails there.

Misreading 5 too: "every rest point near `θ`" weakened to "some rest point near `θ`", or "near"
left unbounded. Every rest point of this game is some `pdRest 0 τ`, and none is linearly unstable
(Jacobian `-Id`). So the reading "some rest point within `r` is linearly unstable" fails at
`pdRest 0 1` for every `r`, and so does the reading "every rest point, at any distance", since
`pdRest 0 τ` is a rest point for every `τ > 0`; `UnstableNear` holds there. -/
def Stmt_smallPerturbation : Prop :=
  UnstableNear (prisonersDilemma 1 0 0) (pdRest 0 1) ∧
    (prisonersDilemma 1 0 0).IsRestPoint 1 (pdRest 0 1) ∧
    ¬ IsLinearlyUnstable (prisonersDilemma 1 0 0) 1 (pdRest 0 1)

/-- `IsLinearlyUnstable` tells rest points apart at one `τ`. In `coordLn`, **Coord** with
`c = 2 ln 3`, at `τ = 1`, within distance `1` of the pure profile `00` (`binaryProfile _ 1`) lie
the rest point `half`, which is linearly unstable, and the rest point `q34`
(`binaryProfile _ (3/4)`), which is not; a definition of linear instability that is constant on
rest points would fail it. It does not mention `UnstableNear` and tells no misreading of it apart:
misreading 5 is told apart by `Stmt_smallPerturbation`. -/
def Stmt_everyRestPoint : Prop :=
  coordLn.IsRestPoint 1 (binaryProfile coordLn (1 / 2)) ∧
    IsLinearlyUnstable coordLn 1 (binaryProfile coordLn (1 / 2)) ∧
    dist (binaryProfile coordLn (1 / 2)) (binaryProfile coordLn 1) < 1 ∧
    coordLn.IsRestPoint 1 (binaryProfile coordLn (3 / 4)) ∧
    ¬ IsLinearlyUnstable coordLn 1 (binaryProfile coordLn (3 / 4)) ∧
    dist (binaryProfile coordLn (3 / 4)) (binaryProfile coordLn 1) < 1

/-! ## The equilibria of the question -/

/-- Misreading 6, narrowed: "not pure" read as "interior" or "mixed in every state". In
**Coord** with recall `1`, `partlyPureProfile` is a non-pure equilibrium in the sense of the
challenge, though it is not interior and is pure in the state `00`. -/
def Stmt_partlyPure : Prop :=
  IsNonPureEquilibrium (coordGame 1 1) partlyPureProfile ∧
    ¬ (coordGame 1 1).IsInteriorProfile partlyPureProfile ∧
    ∃ s : (coordGame 1 1).State, ∀ i a, partlyPureProfile i s a = 0 ∨ partlyPureProfile i s a = 1

/-- Misreading 6, widened: the quantified object is a non-pure rest point of (SBRD), or an
equilibrium of the perturbed game, instead of an equilibrium of `G^∞_m(0)`. In the Prisoners'
dilemma with recall `0`, no profile is a non-pure equilibrium, so `stmt` asks nothing of it; but
at `τ = 1` the rest point `pdRest 0 1` is not pure, not an equilibrium of `G^∞_0(0)`, and not
linearly unstable. -/
def Stmt_equilibriumNotRestPoint : Prop :=
  (∀ θ : (prisonersDilemma 1 0 0).StrategyProfile,
      ¬ IsNonPureEquilibrium (prisonersDilemma 1 0 0) θ) ∧
    (prisonersDilemma 1 0 0).IsRestPoint 1 (pdRest 0 1) ∧
    ¬ (prisonersDilemma 1 0 0).IsPure (pdRest 0 1) ∧
    ¬ (prisonersDilemma 1 0 0).IsSPE 0 (pdRest 0 1) ∧
    ¬ IsLinearlyUnstable (prisonersDilemma 1 0 0) 1 (pdRest 0 1)

end LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration
