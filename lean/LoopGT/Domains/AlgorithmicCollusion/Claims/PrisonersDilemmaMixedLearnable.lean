module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

/-!
# Claim `prisoners_dilemma_mixed_learnable`

A mixed equilibrium of the repeated Prisoners' dilemma that is linearly stable under the learning
dynamics (SBRD). The game is the Prisoners' dilemma of [CCPW26], Appendix B, with recall `m = 1`,
gain `g > 0` and a discount factor `δ ∈ [0, 1)` with

  `4 g (1 - δ) < δ (1 + g (1 - δ))`,

which holds for every `g > 0` once `δ` is close enough to `1`. Both players play `C` after `CC` and
`D` after `DC` and `DD`; after `CD` player `0` plays `C` with a probability `x ∈ (1/2, 1)` and
player `1` with a probability `y ∈ (0, 1)`. For suitable `x` and `y` this profile is a regular
subgame perfect equilibrium of the unperturbed game `G^∞_1(0)`, it is not pure, for every small
`τ > 0` there are rest points of (SBRD) near it, and every rest point near it is linearly stable:
all eigenvalues of the Jacobian of (SBRD) on the tangent space of the strategy profiles have
negative real parts. For `4 g (1 - δ) > δ (1 + g (1 - δ))` no profile of this form is an
equilibrium.

[CCPW26] is Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic collusion and a folk
theorem from learning with bounded rationality*, Games and Economic Behavior 157 (2026) 1–21,
https://doi.org/10.1016/j.geb.2025.11.012. Its Section 4.3 leaves open whether mixed equilibria can
be learned and conjectures that they cannot in a regular repeated potential game. The claim does
not say that `G^∞_1(0)` is a regular game, only that this equilibrium is regular, and it says
nothing about the stochastic process (SFP) itself. Baseline: the sealed solution
`mixed_equilibria_unstable_refutation` of this domain has, in one asymmetric potential game with
`δ = 1/2`, rest points near a mixed equilibrium that are not linearly unstable. Without recall the
answer is the opposite one: J. Hofbauer and E. Hopkins, Games and Economic Behavior 52 (2005)
133–152, https://doi.org/10.1016/j.geb.2004.06.006, Theorem 4.9, for regular mixed equilibria of
two-player rescaled partnership games.

The vector field of (SBRD), the tangent space and the set of strategy profiles are those of the
sealed challenge `mixed_equilibria_unstable`.

Definitions and the statement only. The proof is `prisonersDilemmaMixedLearnable` in
`PrisonersDilemmaMixedLearnable/Proof.lean`, which this file never imports.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable

open LoopGT.AlgorithmicCollusion
open LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

/-- `G` is the Prisoners' dilemma of [CCPW26], Appendix B, with recall `1`, a gain `g > 0` and a
discount factor `δ` with `4 g (1 - δ) < δ (1 + g (1 - δ))`. `Instance.Valid` adds `0 ≤ δ < 1`. -/
def IsPatientPD : LoopGT.Condition family :=
  fun G => ∃ g δ : ℝ, 0 < g ∧ 4 * g * (1 - δ) < δ * (1 + g * (1 - δ)) ∧
    G = prisonersDilemma g δ 1

/-- `θ` is linearly stable for (SBRD) at `τ`: the vector field `sbrdVectorField G τ` has at `θ` a
derivative `L` within the set of strategy profiles, and every complex eigenvalue `x + i y` of `L`
with an eigenvector `u + i w ≠ 0`, `u, w ∈ tangentSpace G`, has `x < 0`. Over `ℝ`,
`L (u + i w) = (x + i y) (u + i w)` is `L u = x u - y w` and `L w = y u + x w`. At a rest point for
`τ > 0` every such `L` is the same on `tangentSpace G`. It is the counterpart of
`IsLinearlyUnstable` of the challenge, and excludes it there. -/
def IsLinearlyStable (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) : Prop :=
  ∃ L : G.StrategyProfile →L[ℝ] G.StrategyProfile,
    HasFDerivWithinAt (sbrdVectorField G τ) L (strategyProfiles G) θ ∧
      ∀ x y : ℝ, ∀ u ∈ tangentSpace G, ∀ w ∈ tangentSpace G, (u ≠ 0 ∨ w ≠ 0) →
        L u = x • u - y • w → L w = y • u + x • w → x < 0

/-- For small `τ` the rest points of (SBRD) near `θ` exist and are linearly stable: for every
`r > 0` there is, for all small `τ > 0`, a rest point within `r` of `θ`; and for some `r > 0`, for
all small `τ > 0`, every rest point within `r` of `θ` is linearly stable. -/
def StableNear (G : Instance) (θ : G.StrategyProfile) : Prop :=
  (∀ r : ℝ, 0 < r → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
    ∃ θ' : G.StrategyProfile, G.IsRestPoint τ θ' ∧ dist θ' θ < r) ∧
  ∃ r : ℝ, 0 < r ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
    ∀ θ' : G.StrategyProfile, G.IsRestPoint τ θ' → dist θ' θ < r → IsLinearlyStable G τ θ'

/-- The probability of `C` for player `i` after the profile `a`: `1` after `CC`; `x` for player `0`
and `y` for player `1` after `CD`; `0` after `DC` and `DD`. The action `0` is `C`. -/
def coopAfter (x y : ℝ) (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  if a 0 = 0 then (if a 1 = 0 then 1 else if i = 0 then x else y) else 0

/-- The one-recall strategy profile of the Prisoners' dilemma in which both players play `C` after
`CC` and `D` after `DC` and `DD`, and after `CD` player `0` plays `C` with probability `x` and
player `1` with probability `y`. -/
def mixAfterCD (g δ x y : ℝ) : (prisonersDilemma g δ 1).StrategyProfile :=
  fun (i : Fin 2) (s : Fin 1 → Fin 2 → Fin 2) (b : Fin 2) =>
    if b = 0 then coopAfter x y i (s 0) else 1 - coopAfter x y i (s 0)

/-- The statement, in words:

1. some valid instance satisfies `IsPatientPD`, and every one that does has a regular equilibrium
   of the unperturbed game that is not pure and near which, for small `τ`, rest points of (SBRD)
   exist and all of them are linearly stable;
2. the question `prisoners_dilemma_mixed_learnable`, answered yes: for every `g > 0` there is a
   `δ₀ < 1` such that for every `δ ∈ (δ₀, 1)` the game `G^∞_1(0)` has a subgame perfect equilibrium
   `θ` that is not pure and that has, for every `r > 0`, a `τ₀ > 0` such that for every
   `τ ∈ (0, τ₀)` some rest point within `r` of `θ` is linearly stable;
3. the equilibrium of part 1 is `mixAfterCD g δ x y` for some `x ∈ (1/2, 1)` and `y ∈ (0, 1)`;
4. the condition on `g` and `δ` is the one under which this form of equilibrium exists, up to
   equality: if `mixAfterCD g δ x y` with `x, y ∈ (0, 1)` is a subgame perfect equilibrium, then
   `4 g (1 - δ) ≤ δ (1 + g (1 - δ))`. -/
def Stmt_prisonersDilemmaMixedLearnable : Prop :=
  (LoopGT.Witness family IsPatientPD ∧
    LoopGT.Holds family IsPatientPD (fun G => ∃ θ : G.StrategyProfile,
      G.IsRegularEquilibrium θ ∧ ¬ G.IsPure θ ∧ StableNear G θ)) ∧
  (∀ g : ℝ, 0 < g → ∃ δ₀ : ℝ, δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 →
    ∃ θ : (prisonersDilemma g δ 1).StrategyProfile,
      (prisonersDilemma g δ 1).IsSPE 0 θ ∧ ¬ (prisonersDilemma g δ 1).IsPure θ ∧
        ∀ r : ℝ, 0 < r → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
          ∃ θ' : (prisonersDilemma g δ 1).StrategyProfile,
            (prisonersDilemma g δ 1).IsRestPoint τ θ' ∧ dist θ' θ < r ∧
              IsLinearlyStable (prisonersDilemma g δ 1) τ θ') ∧
  (∀ g δ : ℝ, 0 < g → 0 ≤ δ → δ < 1 → 4 * g * (1 - δ) < δ * (1 + g * (1 - δ)) →
    ∃ x y : ℝ, 1 / 2 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      (prisonersDilemma g δ 1).IsRegularEquilibrium (mixAfterCD g δ x y) ∧
        ¬ (prisonersDilemma g δ 1).IsPure (mixAfterCD g δ x y) ∧
          StableNear (prisonersDilemma g δ 1) (mixAfterCD g δ x y)) ∧
  ∀ g δ x y : ℝ, 0 < g → 0 ≤ δ → δ < 1 → 0 < x → x < 1 → 0 < y → y < 1 →
    (prisonersDilemma g δ 1).IsSPE 0 (mixAfterCD g δ x y) →
      4 * g * (1 - δ) ≤ δ * (1 + g * (1 - δ))

end LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable
