module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential

/-!
# Calibration of the challenge `sbrd_convergence_repeated_potential`

The statements that test the definitions of the challenge (`docs/domain_packs.md`, "Calibration
of a challenge"). Each target that
`domains/algorithmic_collusion/challenges/sbrd_convergence_repeated_potential/calibration.json`
lists names one `Prop` here, `Stmt_<name>`, and its theorem `<name>`, which a Prover writes in
`Calibration/Proof.lean`. This file holds statements only, from the challenge, the Setup, the Core
and libraries.

The targets test the parts of `stmt`: `instanceClass` (`Stmt_witness`, `Stmt_exactPotentialClass`,
`Stmt_notMarkovPotential`, `Stmt_recallRange`), `perturbations` (`Stmt_positivePerturbation`),
`IsSbrdVelocity` (`Stmt_stationaryWeight`, `Stmt_noRecallWeight`), `IsSbrdSolution`
(`Stmt_timeShift`, `Stmt_boundaryStart`) and `ConvergesToRestPoints` (`Stmt_restSetNoLimit`,
`Stmt_accumulationNotConvergence`, `Stmt_nonvacuous`). No target assumes or asserts an answer to the
question: the instances whose solutions they name have a single rest point, or are about the
definitions in every instance at once.

## Instances

All have two players and two actions, numbered `0` and `1`, and the discount factor `δ = 0`, under
which `continuationValue` is the perturbed stage payoff and every action value of a state depends
on that state alone; the misreadings that the targets test do not depend on `δ`.

* `zeroGame m`, **Z**: `u^i ≡ 0`, recall `m`. An exact potential game (`φ ≡ 0`) with identical
  payoffs. Every action value of player `i` in the state `s` is `-C^i(τ; θ^i_s)`, the same for both
  actions, so `B̃(τ; θ)` is uniform for every `θ` and every `τ`. With `m = 1` a state is the last
  profile, the next state is the profile played, and `P_{B̃}(s' | s) = 1/4`, so the stationary
  distribution is `Γ ≡ 1/4`, and the only rest point is the uniform profile `ū`. (SBRD) is
  `θ̇ = (1/4) (ū - θ)`.
* `ownActionGame`, **O**: `u^i(a) = ln 3` if `a^i = 0` and `0` otherwise, recall `1`. An exact
  potential game with `φ(a) = ∑_i u^i(a)`. At `ū`, the action values of player `i` in every state are
  `ln 3 - C` and `-C`, so `B̃^i_s(1; ū) = (3/4, 1/4)` (`exp (ln 3) = 3`). The next state is the
  profile played, so `P_{B̃(1; ū)}(s' | s)` is the probability of the profile `s'` and the stationary
  distribution is the product `Γ(00) = 9/16`, `Γ(01) = Γ(10) = 3/16`, `Γ(11) = 1/16`.
* `weightedGame`: `u^0 = [[2, 0], [0, 1]]`, `u^1 = [[1, 0], [0, 1]]`, row = the action of player
  `0`, recall `1`. A weighted potential game, with `w^i (u^i(b, a^{-i}) - u^i(a)) = φ(b, a^{-i}) -
  φ(a)` for the weights `w^0 = 1`, `w^1 = 3/2`, but no exact one: along the deviations
  `(0,0) → (1,0) → (1,1) → (0,1) → (0,0)` the payoff changes of the deviating players sum to
  `-2 + 1 - 1 + 1 = -1 ≠ 0`.
* `prisonersDilemma 1 (1/2) 1`, the Prisoners' dilemma of [CCPW26], Appendix B, with `g = 1`,
  `δ = 1/2` and `m = 1`, from the Setup.

## Source

[CCPW26] Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic collusion and a folk theorem
from learning with bounded rationality*, Games and Economic Behavior 157 (2026) 1–21,
https://doi.org/10.1016/j.geb.2025.11.012: Section 3.4 for `Stmt_noRecallWeight`, Appendix B for
the Prisoners' dilemma.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration

open LoopGT.AlgorithmicCollusion

/-! ## Instances, points and curves -/

/-- **Z**: two players, two actions, the zero stage payoff `u^i ≡ 0`, `δ = 0` and recall `m`. -/
abbrev zeroGame (m : ℕ) : Instance where
  numPlayers := 2
  numActions := 2
  payoff := fun _ _ => 0
  discount := 0
  recallLength := m

/-- **O**: two players, two actions, `u^i(a) = ln 3` if `a^i = 0` and `0` otherwise, `δ = 0` and
recall `1`. -/
abbrev ownActionGame : Instance where
  numPlayers := 2
  numActions := 2
  payoff := fun i a => if a i = 0 then Real.log 3 else 0
  discount := 0
  recallLength := 1

/-- A weighted, not exact, potential game: two players, two actions,
`u^0 = [[2, 0], [0, 1]]` and `u^1 = [[1, 0], [0, 1]]` with the action of player `0` as the row,
`δ = 0` and recall `1`. -/
abbrev weightedGame : Instance where
  numPlayers := 2
  numActions := 2
  payoff := fun i a =>
    if i = 0 then ![![2, 0], ![0, 1]] (a 0) (a 1) else ![![1, 0], ![0, 1]] (a 0) (a 1)
  discount := 0
  recallLength := 1

/-- The uniform profile `ū`: every action has probability `1 / |A^i|` in every state. -/
def uniformProfile (G : Instance) : G.StrategyProfile :=
  fun _ _ _ => 1 / (G.numActions : ℝ)

/-- The pure profile of **Z** in which every player plays action `0` in every state. -/
def zeroPure (m : ℕ) : (zeroGame m).StrategyProfile :=
  fun _ _ a => if a = 0 then 1 else 0

/-- The state of recall `1` whose one profile is `a`. -/
def lastProfile (G : Instance) (a : G.Profile) : G.State :=
  fun _ => a

/-- The curve `ū + sin²(t) (v - ū)` of **Z** with recall `1`, from the uniform profile `ū` to the
pure profile `v = zeroPure 1` and back, with period `π`. -/
def oscillation : ℝ → (zeroGame 1).StrategyProfile :=
  fun t => uniformProfile (zeroGame 1) + Real.sin t ^ 2 • (zeroPure 1 - uniformProfile (zeroGame 1))

/-- The solution of (SBRD) in **Z** with recall `1` and `τ = 1` from the pure profile `zeroPure 1`:
`θ^i_s(t)(0) = 1/2 + e^{-t/4} / 2` and `θ^i_s(t)(1) = 1/2 - e^{-t/4} / 2`. It solves
`θ̇ = (1/4) (ū - θ)` for every `t`, lies in `G` for `t ≥ 0`, and leaves `G` for `t < 0`. -/
def decay : ℝ → (zeroGame 1).StrategyProfile :=
  fun t _ _ a => if a = 0 then 1 / 2 + Real.exp (-t / 4) / 2 else 1 / 2 - Real.exp (-t / 4) / 2

/-! ## The instances of the question -/

/-- `witness`: the class that `stmt` quantifies over has a valid instance, **Z** with recall `1`. -/
def Stmt_witness : Prop :=
  family.valid (zeroGame 1) ∧ instanceClass (zeroGame 1)

/-- Misreading 7: the class of stage games is wrong, such as Markov potential games, identical
payoffs only, or weighted or ordinal potential games instead of exact ones. The Prisoners' dilemma of
[CCPW26], Appendix B, with `g = 1`, `δ = 1/2` and `m = 1`, is a valid instance of `instanceClass`
whose players have different payoffs; `weightedGame` is valid, has a weighted potential and is not
in `instanceClass`. -/
def Stmt_exactPotentialClass : Prop :=
  family.valid (prisonersDilemma 1 (1 / 2) 1) ∧ instanceClass (prisonersDilemma 1 (1 / 2) 1) ∧
    (prisonersDilemma 1 (1 / 2) 1).payoff (0 : Fin 2) ≠
      (prisonersDilemma 1 (1 / 2) 1).payoff (1 : Fin 2) ∧
    family.valid weightedGame ∧ ¬ instanceClass weightedGame

/-- Misreading 7, Markov potential games in place of repeated potential games: the Prisoners' dilemma
of `Stmt_exactPotentialClass`, which is in `instanceClass`, is no Markov potential game
(`Instance.IsMarkovPotential`, [CCPW26], Definition 2), as `domains/algorithmic_collusion/findings.md`
records. In the state `DD`, let player `0` play `C` everywhere or `D` in `DD` alone, and player `1`
play `C` everywhere or `D` in `DC` alone (`DC`: player `0` plays `D`, player `1` plays `C`). The
cross-difference `V(θ, φ) - V(θ', φ) - V(θ, φ') + V(θ', φ')` of the continuation payoffs
`V^i_{DD}(0; ·)` of these four profiles is `2 - 3 - 2 + 2 = -1` for player `0` and
`2 - 0 - 2 + 1/2 = 1/2` for player `1`; a potential would make both equal. -/
def Stmt_notMarkovPotential : Prop :=
  ¬ (prisonersDilemma 1 (1 / 2) 1).IsMarkovPotential

/-- Misreading 8: the recall is not `m ≥ 1`, such as `m ≥ 0`, which adds the dynamics without states,
or `m = 1` alone. **Z** with recall `2` is a valid instance of `instanceClass`; **Z** with recall `0`
is valid and is not. -/
def Stmt_recallRange : Prop :=
  family.valid (zeroGame 2) ∧ instanceClass (zeroGame 2) ∧
    family.valid (zeroGame 0) ∧ ¬ instanceClass (zeroGame 0)

/-! ## The perturbation -/

/-- Misreading 6: `τ` ranges over all reals or over `τ ≥ 0`. `1` is in `perturbations` and `0` and
`-1` are not. At these three values the Setup's smoothed best response of player `0` to `ū` in the
state `00` of **O** gives action `0` the probabilities `3/4`, `1/2` (Lean's `x / 0 = 0` makes it
uniform) and `1/4`: only the first is the logit (8). -/
def Stmt_positivePerturbation : Prop :=
  (1 : ℝ) ∈ perturbations ∧ (0 : ℝ) ∉ perturbations ∧ (-1 : ℝ) ∉ perturbations ∧
    ownActionGame.smoothedBestResponse 1 (uniformProfile ownActionGame) 0
        (lastProfile ownActionGame fun _ => 0) 0 = 3 / 4 ∧
    ownActionGame.smoothedBestResponse 0 (uniformProfile ownActionGame) 0
        (lastProfile ownActionGame fun _ => 0) 0 = 1 / 2 ∧
    ownActionGame.smoothedBestResponse (-1) (uniformProfile ownActionGame) 0
        (lastProfile ownActionGame fun _ => 0) 0 = 1 / 4

/-! ## The right-hand side of (SBRD) -/

/-- Misreading 1: the weight in (SBRD) is not the stationary distribution of `P_{B̃(τ; θ(t))}` at
the current point, but `Γ ≡ 1` (Fig. B.1, "without the scaling factor"), the uniform `1/|S|`, the
stationary distribution of `P_{θ(t)}`, or an arbitrary function of `t`. In **O** at `ū` with
`τ = 1`, (SBRD) has a right-hand side, and every right-hand side gives player `0` and action `0` the
rate `9/16 · (3/4 - 1/2) = 9/64` in the state `00` and `1/16 · (3/4 - 1/2) = 1/64` in the state `11`;
`Γ ≡ 1` gives `1/4` in both, and the uniform weight and the stationary distribution of `P_ū`, which
is uniform, give `1/16` in both. -/
def Stmt_stationaryWeight : Prop :=
  (∃ v, IsSbrdVelocity ownActionGame 1 (uniformProfile ownActionGame) v) ∧
    ∀ v, IsSbrdVelocity ownActionGame 1 (uniformProfile ownActionGame) v →
      v 0 (lastProfile ownActionGame fun _ => 0) 0 = 9 / 64 ∧
        v 0 (lastProfile ownActionGame fun _ => 1) 0 = 1 / 64

/-- Known, [CCPW26], Section 3.4: "If `|S| = 1` then `Γ_{B̃(τ; θ(t))} ≡ 1`, and (SBRD) reduces to the
standard smoothed best response dynamics". In a valid instance with recall `0` there is one state,
and the right-hand side of (SBRD) at any array `θ` and any `τ` is exactly `B̃(τ; θ) - θ`. (Without
an action the chain (12) would have no stationary distribution; `Instance.Valid` excludes it.) -/
def Stmt_noRecallWeight : Prop :=
  ∀ (G : Instance) (τ : ℝ) (θ v : G.StrategyProfile), G.Valid → G.recallLength = 0 →
    (IsSbrdVelocity G τ θ v ↔ v = fun i s a => G.smoothedBestResponse τ θ i s a - θ i s a)

/-! ## Solutions -/

/-- Misreading 1, a weight frozen at `θ(0)`: the solutions are invariant under a forward time shift.
In every instance and for every `τ`, if `θ` solves (SBRD) then so does `t ↦ θ(t + c)` for every
`c ≥ 0`; with the weight `Γ_{B̃(τ; θ(0))}` kept fixed along the curve the shifted curve would need
the weight at `θ(c)`. -/
def Stmt_timeShift : Prop :=
  ∀ (G : Instance) (τ : ℝ) (θ : ℝ → G.StrategyProfile) (c : ℝ), 0 ≤ c →
    IsSbrdSolution G τ θ → IsSbrdSolution G τ (fun t => θ (t + c))

/-- Misreading 4: the wrong solutions are quantified over: curves that stay in `G` for every
`t ∈ ℝ`, curves that start in the interior, or curves from arrays outside `G`. In **Z** with recall
`1` and `τ = 1`, `decay` is a solution; it starts at the pure profile `zeroPure 1`, on the boundary
of `G` and not in its interior, and it is not in `G` at `t = -4`. And every solution starts in `G`,
in every instance. -/
def Stmt_boundaryStart : Prop :=
  IsSbrdSolution (zeroGame 1) 1 decay ∧ decay 0 = zeroPure 1 ∧
    ¬ (zeroGame 1).IsInteriorProfile (decay 0) ∧ ¬ (zeroGame 1).IsStrategyProfile (decay (-4)) ∧
    ∀ (G : Instance) (τ : ℝ) (θ : ℝ → G.StrategyProfile),
      IsSbrdSolution G τ θ → G.IsStrategyProfile (θ 0)

/-! ## Convergence to the rest points -/

/-- Misreading 2: "converges to the set of rest points" read as "converges to a rest point", which
needs a limit. In every instance and for every `τ`, a curve that is a rest point at every time
`t ≥ 0` converges to the set of rest points, whether or not it has a limit. -/
def Stmt_restSetNoLimit : Prop :=
  ∀ (G : Instance) (τ : ℝ) (θ : ℝ → G.StrategyProfile),
    (∀ t : ℝ, 0 ≤ t → G.IsRestPoint τ (θ t)) → ConvergesToRestPoints G τ θ

/-- Misreading 3: convergence weakened to accumulation, such as a `liminf` of the distance equal to
`0`, or a sequence of times along which the curve tends to a rest point. In **Z** with recall `1`
and `τ = 1`, the curve `oscillation` is a rest point at every time `kπ` and does not converge to the
set of rest points. -/
def Stmt_accumulationNotConvergence : Prop :=
  (∀ k : ℕ, (zeroGame 1).IsRestPoint 1 (oscillation (k * Real.pi))) ∧
    ¬ ConvergesToRestPoints (zeroGame 1) 1 oscillation

/-- Misreading 5: a vacuous statement, through an empty set of rest points or a notion of solution
that no curve satisfies. In **Z** with recall `1` and `τ = 1`, `ū` is a rest point, the constant
curve at `ū` is a solution, and the nonconstant solution `decay` converges to the set of rest points.
And in every instance a curve that converges to the set of rest points has one. -/
def Stmt_nonvacuous : Prop :=
  (zeroGame 1).IsRestPoint 1 (uniformProfile (zeroGame 1)) ∧
    IsSbrdSolution (zeroGame 1) 1 (fun _ => uniformProfile (zeroGame 1)) ∧
    ConvergesToRestPoints (zeroGame 1) 1 decay ∧
    ∀ (G : Instance) (τ : ℝ) (θ : ℝ → G.StrategyProfile),
      ConvergesToRestPoints G τ θ → ∃ p, G.IsRestPoint τ p

end LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration
