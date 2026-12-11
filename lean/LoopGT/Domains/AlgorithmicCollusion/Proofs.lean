module

public import LoopGT.Domains.AlgorithmicCollusion.Statements
public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.Values
public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.Logit
public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.Stationary

/-!
# Domain `algorithmic_collusion`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.AlgorithmicCollusion

open Instance Matrix

/-- The Prisoners' dilemma of Appendix B satisfies the standing assumptions for every gain `g`,
every recall `m` and every `δ ∈ [0, 1)`. -/
theorem prisonersDilemma_valid (g δ : ℝ) (m : ℕ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (prisonersDilemma g δ m).Valid :=
  ⟨le_rfl, by simp [prisonersDilemma], h0, h1⟩

/-- The witness of every `Witness family (fun _ => True)`: the Prisoners' dilemma with `g = 1`,
`δ = 0` and `m = 1`. -/
theorem witness_true : LoopGT.Witness family (fun _ => True) :=
  ⟨prisonersDilemma 1 0 1, prisonersDilemma_valid 1 0 1 le_rfl one_pos, trivial⟩

theorem familyNonempty : Stmt_nonempty :=
  witness_true

theorem continuationSeries : Stmt_continuationSeries := by
  refine ⟨witness_true, fun G (hG : G.Valid) _ τ θ i s _ hθ => ?_⟩
  have hP := isStochastic_transitionMatrix hθ
  have h := fun j => neumann_entry hP hG.discount_nonneg hG.discount_lt_one s j
  have hs := hasSum_sum (s := Finset.univ) fun j _ =>
    (h j).mul_right (G.perturbedPayoff τ θ i j)
  convert hs using 1
  · funext k
    simp [smul_pow, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  · rfl

theorem bellman : Stmt_bellman :=
  ⟨witness_true, fun G (hG : G.Valid) _ τ _ i s _ hθ =>
    ⟨continuationValue_bellman hθ hG τ i s, continuationValue_eq_sum_actionValue hθ hG τ i s⟩⟩

/-- With no recall there is one state: every two states are equal. -/
theorem state_eq_of_recallLength_eq_zero {G : Instance} (hm : G.recallLength = 0)
    (s t : G.State) : s = t :=
  funext fun k => (Fin.cast hm k).elim0

theorem noRecallActionValues : Stmt_noRecallActionValues := by
  refine ⟨⟨prisonersDilemma 1 0 0, prisonersDilemma_valid 1 0 0 le_rfl one_pos, rfl⟩,
    fun (G : Instance) (hG : G.Valid) (hm : G.recallLength = 0) τ θ i _ hθ => ?_⟩
  let s₀ : G.State := fun k => (Fin.cast hm k).elim0
  refine ⟨G.discount * G.continuationValue τ θ i s₀ - G.entropyCost τ (θ i s₀), fun s a => ?_⟩
  rw [state_eq_of_recallLength_eq_zero hm s s₀]
  have hnext : ∀ b, G.next s₀ b = s₀ := fun b => state_eq_of_recallLength_eq_zero hm _ _
  have hsum := sum_deviationProb hθ i s₀ a
  unfold actionValue
  simp only [transition, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hnext, mul_add]
  rw [Finset.sum_add_distrib]
  simp only [mul_left_comm _ G.discount, ← Finset.mul_sum, ← Finset.sum_mul, hsum]
  ring

theorem smoothedBestResponseMaximizes : Stmt_smoothedBestResponse :=
  ⟨witness_true, fun G (hG : G.Valid) _ _ θ i s hτ _ =>
    ⟨isInteriorMixed_smoothedBestResponse hG _ θ i s, fun _ hy hne =>
      objective_lt_smoothedBestResponse hG hτ θ i s ⟨fun a => (hy.1 a).le, hy.2⟩ hne⟩⟩

theorem stationaryUnique : Stmt_stationaryUnique :=
  ⟨witness_true, fun G (hG : G.Valid) _ τ θ _ _ => stationary_smoothedBestResponse hG τ θ⟩

/-- A rest point of (SBRD) is a fixed point of the smoothed best response, and conversely. -/
theorem isRestPoint_iff {G : Instance} (hG : G.Valid) (τ : ℝ) (θ : G.StrategyProfile) :
    G.IsRestPoint τ θ ↔ G.IsStrategyProfile θ ∧ G.smoothedBestResponse τ θ = θ := by
  constructor
  · rintro ⟨hθ, h⟩
    obtain ⟨⟨Γ, hΓ, -⟩, hpos⟩ := stationary_smoothedBestResponse hG τ θ
    refine ⟨hθ, funext fun i => funext fun s => funext fun a => ?_⟩
    have := congrFun (congrFun (congrFun (h Γ hΓ) i) s) a
    simp only [sbrdField, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h0 | h0
    · exact absurd h0 (hpos Γ hΓ s).ne'
    · linarith
  · rintro ⟨hθ, h⟩
    refine ⟨hθ, fun Γ _ => ?_⟩
    funext i s a
    simp [sbrdField, h]

theorem restPointIff : Stmt_restPointIff :=
  ⟨witness_true, fun _ hG _ τ θ _ => isRestPoint_iff hG τ θ⟩

theorem restPointSPE : Stmt_restPointSPE := by
  sorry

theorem restPointApproxSPE : Stmt_restPointApproxSPE := by
  sorry

theorem equilibriumZero : Stmt_equilibriumZero := by
  sorry

theorem beliefUpdate : Stmt_beliefUpdate := by
  sorry

theorem pdPotential : Stmt_pdPotential := by
  sorry

theorem pdNashReversion : Stmt_pdNashReversion := by
  sorry

end LoopGT.AlgorithmicCollusion
