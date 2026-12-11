module

public import LoopGT.Domains.AlgorithmicCollusion.Setup

/-!
# Domain `algorithmic_collusion`: target statements

Each `Stmt_*` is a `Prop` built from the Setup. The audit checks every proof against these
definitions. New statements enter this file only after Reviewer approval and a human sign-off.
Sealed or listed in `FROZEN` after the Setup review.

The calibration targets are results of [CCPW26] (Á. Cartea, P. Chang, J. Penalva and H. Waldon,
*Algorithmic collusion and a folk theorem from learning with bounded rationality*, Games and
Economic Behavior 157 (2026) 1–21, https://doi.org/10.1016/j.geb.2025.11.012) about the
definitions: the representations (3), (A.2), (A.4), (7) and (8) of Sections 3 and Appendix A, the
remark on `m = 0` of Section 3.3, the agreement of (6) with the update (9), the uniqueness of the
state frequencies of Section 4.1, Proposition 2 and the remark that follows it, footnote 11, and
the Prisoners' dilemma of Section 5.1 and Appendix B.

Not targets (`domains/algorithmic_collusion/setup_review.md`): Theorems 1 to 5 and Corollary 1,
which are about the limit of a stochastic process that the Setup does not define; Proposition 1
and Lemmas 1 and 2, for which numerical checks found counterexamples to Lemmas 1 and 2 as stated;
and the steps of the proofs in Appendix A.

Every statement through `Holds` states `Witness` beside it for the same condition (`AGENTS.md`,
rule 2).
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion

open Instance Matrix

/-- Non-emptiness: some instance satisfies the standing assumptions, so results about the family
are not vacuously true. Required before the Setup can be sealed without a human review. -/
def Stmt_nonempty : Prop :=
  LoopGT.Witness family (fun _ => True)

/-! ## Values -/

/-- Calibration, [CCPW26], (3) and (A.15): for every strategy profile `θ` and `τ ≥ 0`, the
continuation payoff is the expected discounted perturbed payoff
`V^i_s(τ; θ) = ∑_{k ≥ 0} δ^k E[ũ^i(θ_{s_k}) | s_0 = s] = ∑_k δ^k (P_θ^k ũ^i(θ))(s)`, and the
series converges. -/
def Stmt_continuationSeries : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      ∀ (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player) (s : G.State),
        0 ≤ τ → G.IsStrategyProfile θ →
          HasSum
            (fun k : ℕ =>
              G.discount ^ k * ((G.transitionMatrix θ ^ k) *ᵥ fun s' => G.perturbedPayoff τ θ i s') s)
            (G.continuationValue τ θ i s))

/-- Calibration, [CCPW26], (A.2) and the remark after (A.4): for every strategy profile `θ` and
`τ ≥ 0`, the continuation payoffs solve
`V^i_s(τ; θ) = u^i(θ_s) - C^i(τ; θ^i_s) + δ ∑_{s'} P_θ(s' | s) V^i_{s'}(τ; θ)`, and
`V^i_s(τ; θ) = θ^i_s · V^i_{·|s}(τ; θ)` ("the continuation payoff of state `s` is
`∑_a θ^i_{a|s} V^i_{a|s}`", end of Section 3.2). -/
def Stmt_bellman : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      ∀ (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player) (s : G.State),
        0 ≤ τ → G.IsStrategyProfile θ →
          G.continuationValue τ θ i s =
              G.perturbedPayoff τ θ i s +
                G.discount * ∑ s', G.transitionMatrix θ s s' * G.continuationValue τ θ i s' ∧
            G.continuationValue τ θ i s = ∑ a, θ i s a * G.actionValue τ θ i s a)

/-- Calibration, [CCPW26], Section 3.3, the paragraph after Example 1: with no recall, `m = 0`,
the vector of action values of player `i` is her expected payoff vector
`(u^i(a, θ^{-i}))_a` plus a constant that is the same across all actions. -/
def Stmt_noRecallActionValues : Prop :=
  LoopGT.Witness family (fun G => G.recallLength = 0) ∧
    LoopGT.Holds family (fun G => G.recallLength = 0) (fun G =>
      ∀ (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player), 0 ≤ τ → G.IsStrategyProfile θ →
        ∃ c : ℝ, ∀ (s : G.State) (a : G.Action),
          G.actionValue τ θ i s a = ∑ b, G.deviationProb θ i s a b * G.payoff i b + c)

/-! ## The smoothed best response and its dynamics -/

/-- Calibration, [CCPW26], (7) and (8): for `τ > 0` the logit `B̃^i_s(τ; θ)` lies in the interior
of the simplex and is the unique maximiser there of
`J^i_s(y, θ; τ) = y · V^i_{·|s}(τ; θ) - C^i(τ; y)`. So `B̃(τ; θ)` is a strategy profile in
`G_int` (Section 3.3). -/
def Stmt_smoothedBestResponse : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      ∀ (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player) (s : G.State),
        0 < τ → G.IsStrategyProfile θ →
          G.IsInteriorMixed (G.smoothedBestResponse τ θ i s) ∧
            ∀ y, G.IsInteriorMixed y → y ≠ G.smoothedBestResponse τ θ i s →
              G.smoothedObjective τ θ i s y <
                G.smoothedObjective τ θ i s (G.smoothedBestResponse τ θ i s))

/-- Calibration, [CCPW26], Section 4.1, first paragraph: for `τ > 0` and every belief `θ`, the
states under the smoothed best response `B̃(τ; θ)` form a Markov chain (12) with exactly one
stationary distribution `Γ_{B̃(τ; θ)}`, and it gives every state a positive frequency. -/
def Stmt_stationaryUnique : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      ∀ (τ : ℝ) (θ : G.StrategyProfile), 0 < τ → G.IsStrategyProfile θ →
        (∃! Γ, G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) Γ) ∧
          ∀ Γ, G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) Γ →
            ∀ s, 0 < Γ s)

/-- Calibration, [CCPW26], Section 4.2, after Proposition 2: for `τ > 0`, (SBRD) vanishes at a
strategy profile `θ` if and only if `B̃(τ; θ) = θ`. -/
def Stmt_restPointIff : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      ∀ (τ : ℝ) (θ : G.StrategyProfile), 0 < τ →
        (G.IsRestPoint τ θ ↔ G.IsStrategyProfile θ ∧ G.smoothedBestResponse τ θ = θ))

/-! ## Equilibria -/

/-- Calibration, [CCPW26], Proposition 2.1: for `τ > 0`, a strategy profile is an `m`-recall
subgame perfect equilibrium of the perturbed game `G^∞_m(τ)` if and only if it is a rest point of
(SBRD). -/
def Stmt_restPointSPE : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      ∀ (τ : ℝ) (θ : G.StrategyProfile), 0 < τ → (G.IsSPE τ θ ↔ G.IsRestPoint τ θ))

/-- Calibration, [CCPW26], Proposition 2.2: for every `ε > 0` there is `τ̃ > 0` such that, for
every `τ ∈ (0, τ̃)`, every rest point of (SBRD) is an `m`-recall `ε`-subgame perfect equilibrium
of the unperturbed game `G^∞_m(0)`. -/
def Stmt_restPointApproxSPE : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      ∀ ε : ℝ, 0 < ε → ∃ τ₀ : ℝ, 0 < τ₀ ∧
        ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∀ θ, G.IsRestPoint τ θ → G.IsEpsSPE 0 ε θ)

/-- Calibration, [CCPW26], Section 4.3 and its footnote 11: if `θ` is an `m`-recall subgame
perfect equilibrium of the unperturbed game and every reference action `a^i_s` has
`θ^i_{a^i_s|s} > 0`, then `M(θ) = 0`. -/
def Stmt_equilibriumZero : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      ∀ (θ : G.StrategyProfile) (ref : G.Player → G.State → G.Action),
        G.IsSPE 0 θ → (∀ i s, 0 < θ i s (ref i s)) → G.regularityMap ref θ = 0)

/-! ## Learning -/

/-- Calibration, [CCPW26], (6), (9) and (10): along every path of play, the empirical
frequencies (6) follow the update (9),
`θ^i_{n+1}(a | s) = θ^i_n(a | s) + γ^s_{n+1} (1{a^i_n = a} - θ^i_n(a | s))`, with the learning
rate (10). -/
def Stmt_beliefUpdate : Prop :=
  LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G =>
      ∀ (s₀ : G.State) (acts : ℕ → G.Profile) (n : ℕ) (i : G.Player) (s : G.State)
        (a : G.Action),
        G.empiricalBelief s₀ acts (n + 1) i s a =
          G.empiricalBelief s₀ acts n i s a +
            G.learningRate s₀ acts n s *
              ((if acts n i = a then 1 else 0) - G.empiricalBelief s₀ acts n i s a))

/-! ## The Prisoners' dilemma -/

/-- Calibration, the Prisoners' dilemma of [CCPW26], Appendix B, with any gain `g`, any
`δ ∈ [0, 1)` and any recall `m`: it is a valid instance, and its stage game is an exact
potential game, so it is a repeated potential game, the class of Theorems 2 to 5. -/
def Stmt_pdPotential : Prop :=
  ∀ (g δ : ℝ) (m : ℕ), 0 ≤ δ → δ < 1 →
    (prisonersDilemma g δ m).Valid ∧ (prisonersDilemma g δ m).IsPotentialGame

/-- Calibration, the Prisoners' dilemma with one-recall perfect monitoring of [CCPW26],
Section 5.1 and Appendix B, for a gain `g > 0` and `δ ∈ [0, 1)`:

* `DD` is its only pure stage Nash equilibrium, and `v_{CC}` Pareto dominates `v_{DD}`, the
  hypothesis of Corollary 1;
* the pure minmax payoff of each player is `0`, so `v_{CC} = (1, 1)` is feasible and individually
  rational;
* "the one-recall Nash reversion strategy profile is an equilibrium for
  `δ > δ̲ = g / (1 + g)`" (Appendix B): it is then a pure equilibrium, with the normalized
  continuation payoff `(1 - δ) V^i_s(0; θ_{NR})` equal to `v^i_{CC} = 1` in the state
  `s = CC` and to `v^i_{DD} = 0` in every other state (Section 5.1, after Corollary 1);
* below `δ̲` it is no subgame perfect equilibrium of the unperturbed game, which makes `δ̲` the
  threshold. -/
def Stmt_pdNashReversion : Prop :=
  ∀ g δ : ℝ, 0 < g → 0 ≤ δ → δ < 1 →
    let G := prisonersDilemma g δ 1
    let θ := G.nashReversion pdCooperate pdDefect
    (∀ e : G.Profile, G.IsStageNash e ↔ e = pdDefect) ∧
      G.ParetoDominates (G.payoffVector pdCooperate) (G.payoffVector pdDefect) ∧
      (∀ i, G.pureMinmax i = 0) ∧
      G.payoffVector pdCooperate ∈ G.feasibleRationalPayoffs ∧
      (g / (1 + g) < δ →
        G.IsPureEquilibrium θ ∧
          ∀ (i : G.Player) (s : G.State),
            (s = (fun _ => pdCooperate) → G.normalizedValue 0 θ i s = 1) ∧
              (s ≠ (fun _ => pdCooperate) → G.normalizedValue 0 θ i s = 0)) ∧
      (δ < g / (1 + g) → ¬ G.IsSPE 0 θ)

end LoopGT.AlgorithmicCollusion
