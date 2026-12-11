module

public import LoopGT.Domains.AlgorithmicCollusion.Setup

/-!
# Domain `algorithmic_collusion`: the logit and the Gibbs inequality

For `τ > 0` and any values `V_a`, the logit `B_a = exp(V_a / τ) / ∑_b exp(V_b / τ)` is the unique
maximiser of `y · V - τ ∑_a y_a ln y_a` over the whole simplex, boundary included (with
`0 ln 0 = 0`). The proof is the Gibbs inequality `y ln b - y ln y ≤ b - y`, strict unless
`y = b`. The same inequality against the uniform distribution bounds the entropy term:
`-ln n ≤ ∑_a y_a ln y_a ≤ 0`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion

open Real

/-- The Gibbs inequality for one term: `y ln b - y ln y ≤ b - y` for `y ≥ 0` and `b > 0`. -/
theorem gibbs_term {y b : ℝ} (hy : 0 ≤ y) (hb : 0 < b) : y * log b - y * log y ≤ b - y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [hb.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hb hy)
    rw [Real.log_div hb.ne' hy.ne'] at h
    have := mul_le_mul_of_nonneg_left h hy.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hy.ne'] at this
    linarith

/-- The Gibbs inequality for one term is strict unless `y = b`. -/
theorem gibbs_term_lt {y b : ℝ} (hy : 0 ≤ y) (hb : 0 < b) (hne : y ≠ b) :
    y * log b - y * log y < b - y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [hb]
  · have hne' : b / y ≠ 1 := fun h => hne ((div_eq_one_iff_eq hy.ne').mp h).symm
    have h := Real.log_lt_sub_one_of_pos (div_pos hb hy) hne'
    rw [Real.log_div hb.ne' hy.ne'] at h
    have := mul_lt_mul_of_pos_left h hy
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hy.ne'] at this
    linarith

section Finite

variable {α : Type*} [Fintype α]

/-- The logit of the values `V` at the temperature `τ`. -/
def logit (τ : ℝ) (V : α → ℝ) : α → ℝ :=
  fun a => exp (V a / τ) / ∑ b, exp (V b / τ)

theorem sum_mul_log_nonpos {y : α → ℝ} (hy0 : ∀ a, 0 ≤ y a) (hy1 : ∑ a, y a = 1) :
    ∑ a, y a * log (y a) ≤ 0 := by
  refine Finset.sum_nonpos fun a _ => Real.mul_log_nonpos (hy0 a) ?_
  rw [← hy1]
  exact Finset.single_le_sum (fun b _ => hy0 b) (Finset.mem_univ a)

variable [Nonempty α]

theorem logit_sum_pos (τ : ℝ) (V : α → ℝ) : 0 < ∑ b, exp (V b / τ) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem logit_pos (τ : ℝ) (V : α → ℝ) (a : α) : 0 < logit τ V a :=
  div_pos (exp_pos _) (logit_sum_pos τ V)

theorem sum_logit (τ : ℝ) (V : α → ℝ) : ∑ a, logit τ V a = 1 := by
  unfold logit
  rw [← Finset.sum_div, div_self (logit_sum_pos τ V).ne']

/-- `V_a = τ (ln B_a + ln Z)`. -/
theorem value_eq_log_logit {τ : ℝ} (hτ : 0 < τ) (V : α → ℝ) (a : α) :
    V a = τ * (log (logit τ V a) + log (∑ b, exp (V b / τ))) := by
  unfold logit
  rw [Real.log_div (exp_pos _).ne' (logit_sum_pos τ V).ne', Real.log_exp]
  field_simp
  ring

/-- `y · V - τ ∑ y ln y = τ ln Z + τ (∑ y ln B - ∑ y ln y)` for `∑ y = 1`. -/
theorem objective_eq {τ : ℝ} (hτ : 0 < τ) (V : α → ℝ) {y : α → ℝ} (hy : ∑ a, y a = 1) :
    ∑ a, y a * V a - τ * ∑ a, y a * log (y a) =
      τ * log (∑ b, exp (V b / τ)) +
        τ * ∑ a, (y a * log (logit τ V a) - y a * log (y a)) := by
  set L := log (∑ b, exp (V b / τ))
  have hV : ∀ a, V a = τ * (log (logit τ V a) + L) := value_eq_log_logit hτ V
  calc ∑ a, y a * V a - τ * ∑ a, y a * log (y a)
      = ∑ a, (τ * (y a * log (logit τ V a)) + τ * L * y a) - τ * ∑ a, y a * log (y a) := by
        congr 1
        exact Finset.sum_congr rfl fun a _ => by rw [hV a]; ring
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy,
          Finset.sum_sub_distrib]
        ring

/-- The logit is the unique maximiser of `y · V - τ ∑ y ln y` on the simplex. -/
theorem objective_lt_logit {τ : ℝ} (hτ : 0 < τ) (V : α → ℝ) {y : α → ℝ} (hy0 : ∀ a, 0 ≤ y a)
    (hy1 : ∑ a, y a = 1) (hne : y ≠ logit τ V) :
    ∑ a, y a * V a - τ * ∑ a, y a * log (y a) <
      ∑ a, logit τ V a * V a - τ * ∑ a, logit τ V a * log (logit τ V a) := by
  rw [objective_eq hτ V hy1, objective_eq hτ V (sum_logit τ V)]
  simp only [sub_self, Finset.sum_const_zero, mul_zero, add_zero]
  have hlt : ∑ a, (y a * log (logit τ V a) - y a * log (y a)) < ∑ a, (logit τ V a - y a) := by
    obtain ⟨a, ha⟩ : ∃ a, y a ≠ logit τ V a := by
      by_contra h
      push Not at h
      exact hne (funext h)
    exact Finset.sum_lt_sum (fun b _ => gibbs_term (hy0 b) (logit_pos τ V b))
      ⟨a, Finset.mem_univ a, gibbs_term_lt (hy0 a) (logit_pos τ V a) ha⟩
  have h0 : ∑ a, (logit τ V a - y a) = 0 := by
    rw [Finset.sum_sub_distrib, sum_logit, hy1, sub_self]
  rw [h0] at hlt
  have := mul_neg_of_pos_of_neg hτ hlt
  linarith

/-- The entropy term of a probability vector lies in `[-ln n, 0]`. -/
theorem neg_log_card_le_sum_mul_log {y : α → ℝ} (hy0 : ∀ a, 0 ≤ y a) (hy1 : ∑ a, y a = 1) :
    -log (Fintype.card α) ≤ ∑ a, y a * log (y a) := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    gibbs_term (hy0 a) (inv_pos.mpr hn)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hy1, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne', Real.log_inv] at h
  linarith

end Finite

namespace Instance

variable {G : Instance}

theorem smoothedBestResponse_eq_logit (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player)
    (s : G.State) :
    G.smoothedBestResponse τ θ i s = logit τ (G.actionValue τ θ i s) := rfl

theorem Valid.nonempty_action (hG : G.Valid) : Nonempty G.Action :=
  ⟨⟨0, hG.numActions_pos⟩⟩

/-- For `τ > 0` the smoothed best response is an interior mixed action. -/
theorem isInteriorMixed_smoothedBestResponse (hG : G.Valid) (τ : ℝ) (θ : G.StrategyProfile)
    (i : G.Player) (s : G.State) : G.IsInteriorMixed (G.smoothedBestResponse τ θ i s) := by
  have := hG.nonempty_action
  exact ⟨logit_pos τ _, sum_logit τ _⟩

theorem isStrategyProfile_smoothedBestResponse (hG : G.Valid) (τ : ℝ) (θ : G.StrategyProfile) :
    G.IsStrategyProfile (G.smoothedBestResponse τ θ) := fun i s =>
  ⟨fun a => (isInteriorMixed_smoothedBestResponse hG τ θ i s).1 a |>.le,
    (isInteriorMixed_smoothedBestResponse hG τ θ i s).2⟩

/-- For `τ > 0` the smoothed best response is the unique maximiser of the objective (7) over all
mixed actions, boundary included. -/
theorem objective_lt_smoothedBestResponse (hG : G.Valid) {τ : ℝ} (hτ : 0 < τ)
    (θ : G.StrategyProfile) (i : G.Player) (s : G.State) {y : G.Action → ℝ} (hy : G.IsMixed y)
    (hne : y ≠ G.smoothedBestResponse τ θ i s) :
    G.smoothedObjective τ θ i s y <
      G.smoothedObjective τ θ i s (G.smoothedBestResponse τ θ i s) := by
  have := hG.nonempty_action
  exact objective_lt_logit hτ _ hy.1 hy.2 hne

/-- The entropy cost of a mixed action lies in `[τ (-ln n), 0]` for `τ ≥ 0`. -/
theorem entropyCost_nonpos (hG : G.Valid) {τ : ℝ} (hτ : 0 ≤ τ) {y : G.Action → ℝ}
    (hy : G.IsMixed y) : G.entropyCost τ y ≤ 0 := by
  have := hG.nonempty_action
  exact mul_nonpos_of_nonneg_of_nonpos hτ (sum_mul_log_nonpos hy.1 hy.2)

theorem neg_le_entropyCost (hG : G.Valid) {τ : ℝ} (hτ : 0 ≤ τ) {y : G.Action → ℝ}
    (hy : G.IsMixed y) : -(τ * log G.numActions) ≤ G.entropyCost τ y := by
  have := hG.nonempty_action
  have h := neg_log_card_le_sum_mul_log hy.1 hy.2
  simp only [Fintype.card_fin] at h
  unfold entropyCost
  nlinarith

end Instance

end LoopGT.AlgorithmicCollusion
