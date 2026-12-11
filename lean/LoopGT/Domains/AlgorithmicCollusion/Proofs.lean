module

public import LoopGT.Domains.AlgorithmicCollusion.Statements
public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.Values
public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.Logit
public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.Stationary
public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.PrisonersDilemma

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

/-- For `τ > 0`, at a strategy profile that is a fixed point of the smoothed best response no
mixed action improves the objective (7), and conversely. -/
theorem objective_le_iff_fixed {G : Instance} (hG : G.Valid) {τ : ℝ} (hτ : 0 < τ)
    {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ) :
    (∀ i s y, G.IsMixed y → G.smoothedObjective τ θ i s y ≤ G.smoothedObjective τ θ i s (θ i s)) ↔
      G.smoothedBestResponse τ θ = θ := by
  have hB := isStrategyProfile_smoothedBestResponse hG τ θ
  constructor
  · intro h
    funext i s
    by_contra hne
    have := objective_lt_smoothedBestResponse hG hτ θ i s (hθ i s) (Ne.symm hne)
    linarith [h i s _ (hB i s)]
  · intro h i s y hy
    rcases eq_or_ne y (G.smoothedBestResponse τ θ i s) with rfl | hne
    · rw [h]
    · have := objective_lt_smoothedBestResponse hG hτ θ i s hy hne
      rw [h] at this
      exact this.le

theorem restPointSPE : Stmt_restPointSPE := by
  refine ⟨witness_true, fun G (hG : G.Valid) _ τ θ hτ => ?_⟩
  rw [isRestPoint_iff hG τ θ]
  constructor
  · intro h
    exact ⟨h.1, (objective_le_iff_fixed hG hτ h.1).mp fun i s y hy =>
      objective_le_of_isSPE hG h i s hy⟩
  · rintro ⟨hθ, h⟩
    exact isSPE_of_objective_le hG hθ ((objective_le_iff_fixed hG hτ hθ).mpr h)

/-- The perturbed value is the unperturbed value minus the discounted entropy cost. -/
theorem continuationValue_eq_sub {G : Instance} (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player)
    (s : G.State) :
    G.continuationValue τ θ i s = G.continuationValue 0 θ i s -
      ((1 - G.discount • G.transitionMatrix θ)⁻¹ *ᵥ fun t => G.entropyCost τ (θ i t)) s := by
  unfold continuationValue perturbedPayoff
  have h0 : (fun t => G.expectedPayoff θ i t - G.entropyCost 0 (θ i t)) =
      fun t => G.expectedPayoff θ i t := by
    funext t; simp [entropyCost]
  rw [h0, ← Pi.sub_apply, ← mulVec_sub]
  rfl

/-- On a strategy profile the perturbed value lies within `τ ln n / (1 - δ)` below the
unperturbed one, for `τ ≥ 0`. -/
theorem continuationValue_bounds {G : Instance} (hG : G.Valid) {τ : ℝ} (hτ : 0 ≤ τ)
    {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ) (i : G.Player) (s : G.State) :
    G.continuationValue τ θ i s ≤ G.continuationValue 0 θ i s + τ * Real.log G.numActions /
        (1 - G.discount) ∧
      G.continuationValue 0 θ i s ≤ G.continuationValue τ θ i s := by
  have hP := isStochastic_transitionMatrix hθ
  rw [continuationValue_eq_sub τ θ i s]
  have hup := neumann_mulVec_le hP hG.discount_nonneg hG.discount_lt_one
    (fun t => entropyCost_nonpos hG hτ (hθ i t)) s
  have hlo := le_neumann_mulVec hP hG.discount_nonneg hG.discount_lt_one
    (fun t => neg_le_entropyCost hG hτ (hθ i t)) s
  rw [zero_div] at hup
  rw [neg_div] at hlo
  constructor <;> linarith

theorem restPointApproxSPE : Stmt_restPointApproxSPE := by
  refine ⟨witness_true, fun G (hG : G.Valid) _ ε hε => ?_⟩
  have hδ : 0 < 1 - G.discount := by linarith [hG.discount_lt_one]
  have hlog : 0 ≤ Real.log G.numActions :=
    Real.log_nonneg (by exact_mod_cast hG.numActions_pos)
  refine ⟨ε * (1 - G.discount) / (Real.log G.numActions + 1), by positivity,
    fun τ hτ hτ₀ θ hθr => ?_⟩
  obtain ⟨hθ, hfix⟩ := (isRestPoint_iff hG τ θ).mp hθr
  have hspe : G.IsSPE τ θ :=
    isSPE_of_objective_le hG hθ ((objective_le_iff_fixed hG hτ hθ).mpr hfix)
  refine ⟨hθ, fun i σ hσ s => ?_⟩
  have h1 := hspe.2 i σ hσ s
  have h2 := (continuationValue_bounds hG hτ.le (hθ.update i hσ) i s).2
  have h3 := (continuationValue_bounds hG hτ.le hθ i s).1
  have h4 : τ * Real.log G.numActions / (1 - G.discount) < ε := by
    rw [div_lt_iff₀ hδ]
    rw [lt_div_iff₀ (by linarith)] at hτ₀
    nlinarith
  linarith

/-- At an `m`-recall subgame perfect equilibrium of the unperturbed game, every action that
`θ^i_s` plays with positive probability has the largest action value: the value of the state. -/
theorem actionValue_eq_of_isSPE {G : Instance} (hG : G.Valid) {θ : G.StrategyProfile}
    (h : G.IsSPE 0 θ) (i : G.Player) (s : G.State) {a : G.Action} (ha : 0 < θ i s a) :
    G.actionValue 0 θ i s a = ∑ c, θ i s c * G.actionValue 0 θ i s c := by
  set M := ∑ c, θ i s c * G.actionValue 0 θ i s c
  have hle : ∀ b, G.actionValue 0 θ i s b ≤ M := fun b => by
    have := objective_le_of_isSPE hG h i s (G.isStrategy_pureStrategy b s)
    simpa [smoothedObjective, entropyCost, pureStrategy] using this
  have hsum : ∑ c, θ i s c * (M - G.actionValue 0 θ i s c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (h.1 i s).2, one_mul, M,
      sub_self]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
    mul_nonneg ((h.1 i s).1 c) (sub_nonneg.mpr (hle c))).mp hsum a (Finset.mem_univ a)
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact absurd h0 ha.ne'
  · linarith

theorem equilibriumZero : Stmt_equilibriumZero := by
  refine ⟨witness_true, fun G (hG : G.Valid) _ θ ref h href => ?_⟩
  funext i s a
  simp only [regularityMap, Pi.zero_apply]
  split_ifs with ha
  · rw [(h.1 i s).2, sub_self]
  · rcases ((h.1 i s).1 a).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · rw [actionValue_eq_of_isSPE hG h i s h0, actionValue_eq_of_isSPE hG h i s (href i s),
        sub_self, mul_zero]

/-- Counting over the first `n + 1` periods adds period `n` to the count over the first `n`. -/
theorem card_filter_range_succ (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((Finset.range (n + 1)).filter p).card =
      ((Finset.range n).filter p).card + if p n then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_of_notMem (by simp)
  · rfl

theorem beliefUpdate : Stmt_beliefUpdate := by
  refine ⟨witness_true, fun G _ _ s₀ acts n i s a => ?_⟩
  simp only [empiricalBelief, learningRate, visitCount, card_filter_range_succ]
  set c := ((Finset.range n).filter fun k => G.pathState s₀ acts k = s ∧ acts k i = a).card
  set v := ((Finset.range n).filter fun k => G.pathState s₀ acts k = s).card
  have hcv : c ≤ v := Finset.card_le_card fun k hk => by
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.1⟩
  by_cases hs : G.pathState s₀ acts n = s
  · have hv : (0 : ℝ) < v + 1 := by positivity
    by_cases ha : acts n i = a
    · simp only [hs, ha, and_self, ite_true, Nat.cast_add, Nat.cast_one]
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · have hc0 : c = 0 := by omega
        simp [hc0, h0]
      · have : (0 : ℝ) < v := by exact_mod_cast h0
        field_simp
        ring
    · simp only [hs, ha, and_false, ite_true, ite_false, Nat.cast_add, Nat.cast_one, add_zero]
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · have hc0 : c = 0 := by omega
        simp [hc0, h0]
      · have : (0 : ℝ) < v := by exact_mod_cast h0
        field_simp
        ring
  · simp [hs]

/-- The exact potential of the Prisoners' dilemma: `g` times the number of defectors. -/
def pdPotentialFun (g : ℝ) (a : Fin 2 → Fin 2) : ℝ :=
  g * (((a 0 : ℕ) : ℝ) + ((a 1 : ℕ) : ℝ))

theorem pdPotential_aux (g : ℝ) (i : Fin 2) (a : Fin 2 → Fin 2) (b : Fin 2) :
    (if i = 0 then pdStagePayoff g (Function.update a i b 0) (Function.update a i b 1)
      else pdStagePayoff g (Function.update a i b 1) (Function.update a i b 0)) -
      (if i = 0 then pdStagePayoff g (a 0) (a 1) else pdStagePayoff g (a 1) (a 0)) =
    pdPotentialFun g (Function.update a i b) - pdPotentialFun g a := by
  rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq (a 0) with ha0 | ha0 <;>
    rcases fin_two_eq (a 1) with ha1 | ha1 <;> rcases fin_two_eq b with rfl | rfl <;>
    simp [pdStagePayoff, pdPotentialFun, ha0, ha1] <;> ring

theorem pdPotential : Stmt_pdPotential := by
  intro g δ m h0 h1
  exact ⟨prisonersDilemma_valid g δ m h0 h1, pdPotentialFun g, fun i a b => pdPotential_aux g i a b⟩

theorem pdNashReversion : Stmt_pdNashReversion := by
  intro g δ hg h0 h1
  dsimp only
  rw [pdCooperate_eq g δ 1, pdDefect_eq g δ 1]
  have hδ1 : 0 < 1 - δ := by linarith
  have hpay : ∀ i, (prisonersDilemma g δ 1).payoffVector (pdDD g δ 1) i = 0 ∧
      (prisonersDilemma g δ 1).payoffVector (pdCC g δ 1) i = 1 := fun i =>
    ⟨pd_payoff_dd g δ 1 i, pd_payoff_cc g δ 1 i⟩
  refine ⟨fun e => pd_isStageNash_iff δ 1 hg e, ⟨fun i => ?_, pdRow g δ 1, ?_⟩,
    fun i => pd_pureMinmax δ 1 hg.le i, ⟨subset_convexHull ℝ _ ⟨pdCC g δ 1, rfl⟩, fun i => ?_⟩,
    fun hδ => ?_, fun hδ hspe => ?_⟩
  · rw [(hpay i).1, (hpay i).2]; norm_num
  · rw [(hpay _).1, (hpay _).2]; norm_num
  · rw [pd_pureMinmax δ 1 hg.le i, (hpay i).2]; norm_num
  · have hle : 1 + g ≤ 1 / (1 - δ) := by
      rw [div_lt_iff₀ (by linarith)] at hδ
      rw [le_div_iff₀ hδ1]
      nlinarith
    refine ⟨⟨(pd_isSPE_iff hg.le h0 h1).mpr hle, pd_playsProfile.isPure⟩, fun i s => ⟨?_, ?_⟩⟩
    · intro hs
      subst hs
      rw [normalizedValue, pd_continuationValue h0 h1]
      change (1 - δ) * pdNRValue g δ (pdCCState g δ) = 1
      rw [pdNRValue_cc]
      field_simp
    · intro hs
      rw [normalizedValue, pd_continuationValue h0 h1, pdNRValue_ne hs, mul_zero]
  · have hle := (pd_isSPE_iff hg.le h0 h1).mp hspe
    rw [lt_div_iff₀ (by linarith)] at hδ
    rw [le_div_iff₀ hδ1] at hle
    nlinarith

end LoopGT.AlgorithmicCollusion
