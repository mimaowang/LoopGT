module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PrisonersDilemmaMixedLearnable.Linear

/-!
# Claim `prisoners_dilemma_mixed_learnable`: the equilibrium

The two equations of indifference after `CD` have solutions with the properties `EqSys` exactly
under the condition of the claim (`exists_eqSys`, `bound_of_isSPE`), and `EqSys` makes the profile
a regular subgame perfect equilibrium that is not pure.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable

open LoopGT.AlgorithmicCollusion Instance Matrix Filter Topology
open LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

variable {g δ a b : ℝ}

/-- The condition of the claim holds for every `g > 0` once `δ` is close to `1`. -/
theorem exists_threshold (hg : 0 < g) : ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ < 1 →
    4 * g * (1 - δ) < δ * (1 + g * (1 - δ)) := by
  have hpos : 0 < 2 + 3 * g := by linarith
  refine ⟨(1 + 3 * g) / (2 + 3 * g), by positivity, by rw [div_lt_one hpos]; linarith, ?_⟩
  intro δ h h1
  rw [div_lt_iff₀ hpos] at h
  have h2 : 0 < δ := by nlinarith
  nlinarith [mul_pos hg (sub_pos.2 h1), mul_pos h2 (mul_pos hg (sub_pos.2 h1))]

/-- The gain of player `0` at the equilibrium values, written out. -/
theorem gA_eqX (hL : δ * (1 / (1 - δ)) = 1 / (1 - δ) - 1) (q : ℝ) :
    gA (cX g δ (eqX g δ b)) q =
      q * (1 / (1 - δ) - 1 - g) + (1 - q) * (-g + δ * (1 + g) * b) := by
  simp only [gA, cX, eqX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hL]
  ring

/-- The gain of player `1` at the equilibrium values, written out. -/
theorem gB_eqY (hL : δ * (1 / (1 - δ)) = 1 / (1 - δ) - 1) (p : ℝ) :
    gB (cY g δ (eqY g δ a)) p =
      p * (1 / (1 - δ) - 1 - g - δ * (a * (1 / (1 - δ)) - (1 - a) * g)) - (1 - p) * g := by
  simp only [gB, cY, eqY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hL]
  ring

/-- The slope of the gain of player `0`, multiplied by its denominator. -/
theorem slope0_mul (hL : δ * (1 / (1 - δ)) = 1 / (1 - δ) - 1)
    (hd : 1 - δ * (a * (1 - b)) ≠ 0) :
    slope0 g δ (eqX g δ b) (eqP a) (eqP b) * (1 - δ * (a * (1 - b))) =
      1 / (1 - δ) - 1 + δ * (1 + g) - 2 * (δ * (1 + g) * b) := by
  simp only [slope0, cross, l0, e0, wt, eqP, cX, eqX, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hL]
  rw [add_mul, div_mul_cancel₀ _ hd]
  ring

/-- The slope of the gain of player `1`, multiplied by its denominator. -/
theorem slope1_mul (hL : δ * (1 / (1 - δ)) = 1 / (1 - δ) - 1)
    (hd : 1 - δ * (a * (1 - b)) ≠ 0) :
    slope1 g δ (eqY g δ a) (eqP a) (eqP b) * (1 - δ * (a * (1 - b))) =
      δ * (1 / (1 - δ) + g) * (1 - 2 * a) := by
  simp only [slope1, cross, l1, e1, wt, eqP, cY, eqY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hL]
  rw [add_mul, div_mul_cancel₀ _ hd]
  linear_combination -hL

theorem exists_eqSys (hg : 0 < g) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (h : 4 * g * (1 - δ) < δ * (1 + g * (1 - δ))) : ∃ a b : ℝ, EqSys g δ a b := by
  have hpos : 0 < 1 - δ := by linarith
  have hL : δ * (1 / (1 - δ)) = 1 / (1 - δ) - 1 := by field_simp; ring
  have h4 : 4 * g < δ * (1 / (1 - δ) + g) := by
    have := mul_lt_mul_of_pos_right h (one_div_pos.2 hpos)
    have e1 : 4 * g * (1 - δ) * (1 / (1 - δ)) = 4 * g := by field_simp
    have e2 : δ * (1 + g * (1 - δ)) * (1 / (1 - δ)) = δ * (1 / (1 - δ) + g) := by field_simp
    rwa [e1, e2] at this
  have hL1 : 0 < 1 / (1 - δ) - 1 - g := by
    nlinarith [mul_lt_mul_of_pos_right h1 hg]
  -- the indifference of player `1`
  obtain ⟨a, ⟨a0, a1⟩, ha⟩ : ∃ a ∈ Set.Ioo (1 / 2 : ℝ) 1,
      δ * (1 / (1 - δ) + g) * (a * (1 - a)) - g = 0 :=
    intermediate_value_Ioo' (f := fun a : ℝ => δ * (1 / (1 - δ) + g) * (a * (1 - a)) - g)
      (by norm_num) (by fun_prop) ⟨by norm_num; exact hg, by norm_num at h4 ⊢; linarith⟩
  -- the indifference of player `0`
  obtain ⟨b, ⟨b0, b1⟩, hb⟩ : ∃ b ∈ Set.Ioo (0 : ℝ) 1,
      b * (1 / (1 - δ) - 1 - g) + (1 - b) * (-g + δ * (1 + g) * b) = 0 :=
    intermediate_value_Ioo
      (f := fun b : ℝ => b * (1 / (1 - δ) - 1 - g) + (1 - b) * (-g + δ * (1 + g) * b))
      zero_le_one (by fun_prop) ⟨by norm_num; exact hg, by norm_num at hL1 ⊢; linarith⟩
  have hdd : -g + δ * (1 + g) * b < 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_pos b0 hL1, mul_nonneg (sub_nonneg.2 b1.le) hc]
  have hab : a * (1 - b) < 1 := by nlinarith
  have hab0 : 0 ≤ a * (1 - b) := mul_nonneg (by linarith) (by linarith)
  have hden : 0 < 1 - δ * (a * (1 - b)) := by nlinarith
  refine ⟨a, b, hg, h0, h1, a0, a1, b0, b1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gA_eqX hL]; exact hb
  · rw [gB_eqY hL]; linear_combination ha - a * hL
  · rw [gA_eqX hL]; linarith
  · rw [gB_eqY hL]
    refine pos_of_mul_pos_right (a := a) ?_ (by linarith)
    have : 0 < (1 - a) * g := mul_pos (by linarith) hg
    refine this.trans_eq ?_
    linear_combination a * hL - ha
  · rw [gA_eqX hL]; linarith
  · rw [gB_eqY hL]; linarith
  · refine pos_of_mul_pos_left (b := 1 - δ * (a * (1 - b))) ?_ hden.le
    rw [slope0_mul hL hden.ne']
    refine pos_of_mul_pos_right (a := b) ?_ b0.le
    have h5 : δ * (1 + g) * b * b ≤ δ * (1 + g) * b * 1 :=
      mul_le_mul_of_nonneg_left b1.le (by positivity)
    have h6 : 0 < g - δ * (1 + g) * b * b := by linarith
    refine h6.trans_eq ?_
    linear_combination -hb
  · refine neg_of_mul_neg_left (b := 1 - δ * (a * (1 - b))) ?_ hden.le
    rw [slope1_mul hL hden.ne']
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

theorem mixAfterCD_eq (g δ a b : ℝ) :
    mixAfterCD g δ a b = prof (g := g) (δ := δ) (eqP a) (eqP b) := by
  funext i s c
  obtain ⟨k, rfl⟩ := st_surj (g := g) (δ := δ) s
  obtain ⟨c0, c1, c2, c3⟩ := prof_vals (g := g) (δ := δ) (eqP a) (eqP b) k
  have m0 : mixAfterCD g δ a b (0 : Fin 2) (st k) (0 : Fin 2) = eqP a k := by
    fin_cases k <;> simp [mixAfterCD, coopAfter, st, pr, eqP]
  have m1 : mixAfterCD g δ a b (0 : Fin 2) (st k) (1 : Fin 2) = 1 - eqP a k := by
    fin_cases k <;> simp [mixAfterCD, coopAfter, st, pr, eqP]
  have m2 : mixAfterCD g δ a b (1 : Fin 2) (st k) (0 : Fin 2) = eqP b k := by
    fin_cases k <;> simp [mixAfterCD, coopAfter, st, pr, eqP]
  have m3 : mixAfterCD g δ a b (1 : Fin 2) (st k) (1 : Fin 2) = 1 - eqP b k := by
    fin_cases k <;> simp [mixAfterCD, coopAfter, st, pr, eqP]
  fin_cases i <;> fin_cases c
  · exact m0.trans c0.symm
  · exact m1.trans c1.symm
  · exact m2.trans c2.symm
  · exact m3.trans c3.symm

theorem eqP_bounds (a0 : 0 ≤ a) (a1 : a ≤ 1) (k : Fin 4) : 0 ≤ eqP a k ∧ eqP a k ≤ 1 := by
  fin_cases k <;> simp [eqP, a0, a1]

theorem eqP_isStrategyProfile (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    (pd g δ).IsStrategyProfile (prof (eqP a) (eqP b)) :=
  prof_isStrategyProfile (fun k => (eqP_bounds a0 a1 k).1) (fun k => (eqP_bounds a0 a1 k).2)
    (fun k => (eqP_bounds b0 b1 k).1) fun k => (eqP_bounds b0 b1 k).2

theorem EqSys.isStrategyProfile (h : EqSys g δ a b) :
    (pd g δ).IsStrategyProfile (prof (eqP a) (eqP b)) :=
  eqP_isStrategyProfile (by linarith [h.a0]) h.a1.le h.b0.le h.b1.le

/-- The continuation payoffs of the equilibrium in the unperturbed game. -/
theorem EqSys.value (h : EqSys g δ a b) (k : Fin 4) :
    (pd g δ).continuationValue 0 (prof (eqP a) (eqP b)) 0 (st k) = eqX g δ b k ∧
      (pd g δ).continuationValue 0 (prof (eqP a) (eqP b)) 1 (st k) = eqY g δ a k := by
  have hpos : 1 - δ ≠ 0 := by linarith [h.d1]
  have hL : δ * (1 / (1 - δ)) = 1 / (1 - δ) - 1 := by field_simp; ring
  have iA := h.indA
  have iB := h.indB
  refine value_of_bellman h.d0 h.d1 h.isStrategyProfile (fun k => ?_) (fun k => ?_) k
  · rw [zero_mul, sub_zero]
    fin_cases k
    · simp [lowA, gA, cX, eqX, eqP]
      simp only [one_div] at hL
      linarith
    · change b * (1 + g) = lowA (cX g δ (eqX g δ b)) b + a * gA (cX g δ (eqX g δ b)) b
      rw [iA]
      simp [lowA, cX, eqX]
    · simp [lowA, gA, cX, eqX, eqP]
    · simp [lowA, gA, cX, eqX, eqP]
  · rw [zero_mul, sub_zero]
    fin_cases k
    · simp [lowB, gB, cY, eqY, eqP]
      simp only [one_div] at hL
      linarith
    · change a * (1 / (1 - δ)) - (1 - a) * g =
        lowB (cY g δ (eqY g δ a)) a + b * gB (cY g δ (eqY g δ a)) a
      rw [iB]
      rw [gB_eqY hL] at iB
      simp only [lowB, cY, eqY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination iB
    · simp [lowB, gB, cY, eqY, eqP]
    · simp [lowB, gB, cY, eqY, eqP]

/-- The gains of the two players at the equilibrium. -/
theorem EqSys.gain_eq (h : EqSys g δ a b) (k : Fin 4) :
    gain 0 (prof (g := g) (δ := δ) (eqP a) (eqP b)) 0 k =
        gA (cX g δ (eqX g δ b)) (eqP b k) ∧
      gain 0 (prof (g := g) (δ := δ) (eqP a) (eqP b)) 1 k =
        gB (cY g δ (eqY g δ a)) (eqP a k) :=
  gain_prof (fun k => (h.value k).1) (fun k => (h.value k).2) k

/-- Both players play optimally in every state. -/
theorem EqSys.optimal (h : EqSys g δ a b) (k : Fin 4) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    y * gA (cX g δ (eqX g δ b)) (eqP b k) ≤ eqP a k * gA (cX g δ (eqX g δ b)) (eqP b k) ∧
      y * gB (cY g δ (eqY g δ a)) (eqP a k) ≤
        eqP b k * gB (cY g δ (eqY g δ a)) (eqP a k) := by
  fin_cases k
  · exact ⟨mul_le_mul_of_nonneg_right y1 h.ccA.le, mul_le_mul_of_nonneg_right y1 h.ccB.le⟩
  · have e1 : gA (cX g δ (eqX g δ b)) (eqP b 1) = 0 := h.indA
    have e2 : gB (cY g δ (eqY g δ a)) (eqP a 1) = 0 := h.indB
    constructor
    · change y * gA _ (eqP b 1) ≤ _ * gA _ (eqP b 1)
      rw [e1, mul_zero, mul_zero]
    · change y * gB _ (eqP a 1) ≤ _ * gB _ (eqP a 1)
      rw [e2, mul_zero, mul_zero]
  · exact ⟨mul_le_mul_of_nonpos_right y0 h.ddA.le, mul_le_mul_of_nonpos_right y0 h.ddB.le⟩
  · exact ⟨mul_le_mul_of_nonpos_right y0 h.ddA.le, mul_le_mul_of_nonpos_right y0 h.ddB.le⟩

theorem EqSys.isSPE (h : EqSys g δ a b) : (pd g δ).IsSPE 0 (prof (eqP a) (eqP b)) := by
  refine isSPE_of_objective_le (pd_valid' h.d0 h.d1) h.isStrategyProfile fun i s y hy => ?_
  obtain ⟨k, rfl⟩ := st_surj s
  have hy0 : 0 ≤ y 0 := hy.1 0
  have hy1 : 0 ≤ y 1 := hy.1 1
  have hys := hy.2
  rw [sum_action] at hys
  obtain ⟨o0, o1⟩ := h.optimal k hy0 (by linarith)
  obtain ⟨c0, c1, c2, c3⟩ := prof_vals (g := g) (δ := δ) (eqP a) (eqP b) k
  rw [← (h.gain_eq k).1] at o0
  rw [← (h.gain_eq k).2] at o1
  unfold gain at o0 o1
  have hy1' : y 1 = 1 - y 0 := by linarith
  unfold smoothedObjective
  rw [sum_action, sum_action, entropyCost_zero, entropyCost_zero, sub_zero, sub_zero, hy1']
  fin_cases i
  · change y 0 * (pd g δ).actionValue 0 (prof (eqP a) (eqP b)) 0 (st k) 0 +
      (1 - y 0) * (pd g δ).actionValue 0 (prof (eqP a) (eqP b)) 0 (st k) 1 ≤
        prof (eqP a) (eqP b) 0 (st k) 0 *
            (pd g δ).actionValue 0 (prof (eqP a) (eqP b)) 0 (st k) 0 +
          prof (eqP a) (eqP b) 0 (st k) 1 *
            (pd g δ).actionValue 0 (prof (eqP a) (eqP b)) 0 (st k) 1
    rw [c0, c1]
    linarith
  · change y 0 * (pd g δ).actionValue 0 (prof (eqP a) (eqP b)) 1 (st k) 0 +
      (1 - y 0) * (pd g δ).actionValue 0 (prof (eqP a) (eqP b)) 1 (st k) 1 ≤
        prof (eqP a) (eqP b) 1 (st k) 0 *
            (pd g δ).actionValue 0 (prof (eqP a) (eqP b)) 1 (st k) 0 +
          prof (eqP a) (eqP b) 1 (st k) 1 *
            (pd g δ).actionValue 0 (prof (eqP a) (eqP b)) 1 (st k) 1
    rw [c2, c3]
    linarith

theorem EqSys.not_isPure (h : EqSys g δ a b) : ¬ (pd g δ).IsPure (prof (eqP a) (eqP b)) := by
  intro hp
  have h1 := hp.2 0 (st 1) 0
  rw [(prof_vals (g := g) (δ := δ) (eqP a) (eqP b) 1).1] at h1
  have h2 : eqP a 1 = a := rfl
  rw [h2] at h1
  rcases h1 with h1 | h1 <;> linarith [h.a0, h.a1]

/-! ## Regularity -/

/-- The reference actions: `D` where it has a positive probability, and `C` elsewhere. -/
def refA (θ : (pd g δ).StrategyProfile) (i : (pd g δ).Player) (s : (pd g δ).State) :
    (pd g δ).Action :=
  if 0 < θ i s 1 then 1 else 0

theorem refA_pos {θ : (pd g δ).StrategyProfile} (hθ : (pd g δ).IsStrategyProfile θ)
    (i : (pd g δ).Player) (s : (pd g δ).State) : 0 < θ i s (refA θ i s) := by
  unfold refA
  split_ifs with h
  · exact h
  · have h1 := (hθ i s).2
    rw [sum_action] at h1
    push Not at h
    linarith

theorem differentiableAt_entropyCost_zero (θ : (pd g δ).StrategyProfile) (i : (pd g δ).Player)
    (s : (pd g δ).State) : DifferentiableAt ℝ
      (fun θ : (pd g δ).StrategyProfile => (pd g δ).entropyCost 0 (θ i s)) θ := by
  simp only [entropyCost_zero]
  exact differentiableAt_const _

theorem differentiableAt_actionValue {θ : (pd g δ).StrategyProfile}
    (hdet : (resolvent θ).det ≠ 0) (i : (pd g δ).Player) (s : (pd g δ).State)
    (a : (pd g δ).Action) : DifferentiableAt ℝ
      (fun θ : (pd g δ).StrategyProfile => (pd g δ).actionValue 0 θ i s a) θ := by
  have hV := differentiableAt_value hdet (differentiableAt_entropyCost_zero θ)
  have hV' : ∀ i k, DifferentiableAt ℝ (fun θ => payk g i k +
      δ * (pd g δ).continuationValue 0 θ i (st k)) θ := fun i k =>
    ((hV i (st k)).const_mul δ).const_add (payk g i k)
  have he := fun i s => differentiable_entry (g := g) (δ := δ) i s
  fin_cases i
  · simp only [Fin.zero_eta, actionValue_zero, entropyCost_zero, sub_zero, mix]
    refine ((((he 1 s 0).differentiableAt.mul (hV' 0 0)).add
      ((he 1 s 1).differentiableAt.mul (hV' 0 1))).const_mul _).add
      ((((he 1 s 0).differentiableAt.mul (hV' 0 2)).add
      ((he 1 s 1).differentiableAt.mul (hV' 0 3))).const_mul _)
  · simp only [Fin.mk_one, actionValue_one, entropyCost_zero, sub_zero, mix]
    refine ((he 0 s 0).differentiableAt.mul (((hV' 1 0).const_mul _).add
      ((hV' 1 1).const_mul _))).add ((he 0 s 1).differentiableAt.mul
      (((hV' 1 2).const_mul _).add ((hV' 1 3).const_mul _)))

theorem differentiableAt_regularityMap {θ : (pd g δ).StrategyProfile}
    (hdet : (resolvent θ).det ≠ 0) (ref : (pd g δ).Player → (pd g δ).State → (pd g δ).Action) :
    DifferentiableAt ℝ ((pd g δ).regularityMap ref) θ := by
  refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun s =>
    differentiableAt_pi.2 fun a => ?_
  unfold Instance.regularityMap
  split_ifs
  · simp only [sum_action]
    fun_prop
  · exact (differentiable_entry i s a).differentiableAt.mul
      ((differentiableAt_actionValue hdet i s a).sub (differentiableAt_actionValue hdet i s _))

theorem hasDerivAt_line' (θ v : (pd g δ).StrategyProfile) :
    HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ

/-- The gains have derivatives along every line. -/
theorem exists_hasDerivAt_gain {θ : (pd g δ).StrategyProfile} (hdet : (resolvent θ).det ≠ 0)
    (v : (pd g δ).StrategyProfile) (i : Fin 2) (k : Fin 4) :
    ∃ dg, HasDerivAt (fun t : ℝ => gain 0 (θ + t • v) i k) dg 0 := by
  have hd : DifferentiableAt ℝ (fun θ : (pd g δ).StrategyProfile => gain 0 θ i k) θ :=
    (differentiableAt_actionValue hdet i (st k) 0).sub
      (differentiableAt_actionValue hdet i (st k) 1)
  have h1 : HasFDerivAt (fun θ : (pd g δ).StrategyProfile => gain 0 θ i k)
      (fderiv ℝ (fun θ : (pd g δ).StrategyProfile => gain 0 θ i k) θ) (θ + (0 : ℝ) • v) := by
    simpa using hd.hasFDerivAt
  exact ⟨_, HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => θ + t • v) (0 : ℝ) h1
    (hasDerivAt_line' θ v)⟩

/-- What a vector in the kernel of the derivative of `M` satisfies for one player in one state:
`dg` is the derivative of her gain from `C`. -/
theorem kernel_entry {θ v : (pd g δ).StrategyProfile} (hθ : (pd g δ).IsStrategyProfile θ)
    (hdiff : DifferentiableAt ℝ ((pd g δ).regularityMap (refA θ)) θ)
    (hv : fderiv ℝ ((pd g δ).regularityMap (refA θ)) θ v = 0) (i : Fin 2) (k : Fin 4) {dg : ℝ}
    (hdg : HasDerivAt (fun t : ℝ => gain 0 (θ + t • v) i k) dg 0) :
    v i (st k) 1 = -v i (st k) 0 ∧
      ((θ i (st k) 0 < 1 ∧ v i (st k) 0 * gain 0 θ i k + θ i (st k) 0 * dg = 0) ∨
        (θ i (st k) 0 = 1 ∧ v i (st k) 0 * gain 0 θ i k = 0)) := by
  have h0 : HasDerivAt (fun t : ℝ => (pd g δ).regularityMap (refA θ) (θ + t • v)) 0 0 := by
    have h1 : HasFDerivAt ((pd g δ).regularityMap (refA θ))
        (fderiv ℝ ((pd g δ).regularityMap (refA θ)) θ) (θ + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => θ + t • v) (0 : ℝ) h1
      (hasDerivAt_line' θ v)
    rwa [hv] at h2
  have hc : ∀ a, HasDerivAt
      (fun t : ℝ => (pd g δ).regularityMap (refA θ) (θ + t • v) i (st k) a) 0 0 := fun a =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 h0 i) (st k)) a
  have hs : HasDerivAt (fun t : ℝ => ∑ a, (θ + t • v) i (st k) a - 1)
      (v i (st k) 0 + v i (st k) 1) 0 := by
    simp only [sum_action]
    exact ((hasDerivAt_line θ v i (st k) 0).add (hasDerivAt_line θ v i (st k) 1)).sub_const 1
  have hone := (hθ i (st k)).2
  rw [sum_action] at hone
  by_cases hr : 0 < θ i (st k) 1
  · have href : refA θ i (st k) = 1 := by unfold refA; rw [ite_eq_left hr]
    have h1 := hc 1
    have h2 := hc 0
    simp only [Instance.regularityMap, href, ite_true] at h1
    simp only [Instance.regularityMap, href, zero_ne_one, ite_false] at h2
    have e1 := hs.unique h1
    have e2 := ((hasDerivAt_line θ v i (st k) 0).mul hdg).unique h2
    simp only [zero_smul, add_zero] at e2
    exact ⟨by linarith, Or.inl ⟨by linarith, e2⟩⟩
  · have href : refA θ i (st k) = 0 := by unfold refA; rw [ite_eq_right hr]
    have h1 := hc 0
    have h2 := hc 1
    simp only [Instance.regularityMap, href, ite_true] at h1
    simp only [Instance.regularityMap, href, one_ne_zero, ite_false] at h2
    have hz : θ i (st k) 1 = 0 := le_antisymm (not_lt.1 hr) ((hθ i (st k)).1 1)
    have e1 := hs.unique h1
    have e2 := ((hasDerivAt_line θ v i (st k) 1).mul hdg.neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by
        change _ = (θ + t • v) i (st k) 1 * -gain 0 (θ + t • v) i k
        unfold gain
        ring) |>.unique h2
    simp only [zero_smul, add_zero, hz, zero_mul, Pi.neg_apply] at e2
    refine ⟨by linarith, Or.inr ⟨by linarith, ?_⟩⟩
    have : v i (st k) 0 = -v i (st k) 1 := by linarith
    rw [this]
    linarith

/-- Where a player plays a pure action and strictly prefers it, her mix does not change. -/
theorem kernel_off {θ v : (pd g δ).StrategyProfile} (hdet : (resolvent θ).det ≠ 0)
    (hθ : (pd g δ).IsStrategyProfile θ)
    (hdiff : DifferentiableAt ℝ ((pd g δ).regularityMap (refA θ)) θ)
    (hv : fderiv ℝ ((pd g δ).regularityMap (refA θ)) θ v = 0) (i : Fin 2) (k : Fin 4)
    (hg : gain 0 θ i k ≠ 0) (hp : θ i (st k) 0 = 0 ∨ θ i (st k) 0 = 1) : v i (st k) 0 = 0 := by
  obtain ⟨dg, hdg⟩ := exists_hasDerivAt_gain hdet v i k
  rcases (kernel_entry hθ hdiff hv i k hdg).2 with ⟨hlt, h⟩ | ⟨-, h⟩
  · rw [hp.resolve_right hlt.ne, zero_mul, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_right hg
  · exact (mul_eq_zero.1 h).resolve_right hg

/-- Where a player mixes, the derivative of her gain is `0`. -/
theorem kernel_mix {θ v : (pd g δ).StrategyProfile} (hθ : (pd g δ).IsStrategyProfile θ)
    (hdiff : DifferentiableAt ℝ ((pd g δ).regularityMap (refA θ)) θ)
    (hv : fderiv ℝ ((pd g δ).regularityMap (refA θ)) θ v = 0) (i : Fin 2) (k : Fin 4)
    (hg : gain 0 θ i k = 0) (h0 : 0 < θ i (st k) 0) (h1 : θ i (st k) 0 < 1) {dg : ℝ}
    (hdg : HasDerivAt (fun t : ℝ => gain 0 (θ + t • v) i k) dg 0) : dg = 0 := by
  rcases (kernel_entry hθ hdiff hv i k hdg).2 with ⟨-, h⟩ | ⟨h, -⟩
  · rw [hg, mul_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_left h0.ne'
  · exact absurd h h1.ne

/-- The change of the gain after `CD` determines the change of the other player's mix, if the
mixes do not change in the other states and the slope is not `0`. -/
theorem mix_eq_zero (h0 : 0 ≤ δ) (h1 : δ < 1) {dz dm e : Fin 4 → ℝ} {w l : Fin 4 → Fin 4 → ℝ}
    {κ : ℝ} (hdz : ∀ k, dz k = dm k * e k + δ * dot (w k) dz) (hw0 : ∀ k j, 0 ≤ w k j)
    (hw1 : ∀ k, w k 0 + w k 1 + w k 2 + w k 3 = 1) (hw2 : ∀ k, k ≠ 1 → w k 1 ≤ 0)
    (hl : ∀ k j, |l k j| ≤ 1) (hdm : ∀ k, k ≠ 1 → dm k = 0)
    (hs : κ + δ * l 1 1 * e 1 / (1 - δ * w 1 1) ≠ 0)
    (hg : dm 1 * κ + δ * dot (l 1) dz = 0) (k : Fin 4) : dm k = 0 := by
  have p0 := abs_nonneg (e 0)
  have p1 := abs_nonneg (e 1)
  have p2 := abs_nonneg (e 2)
  have p3 := abs_nonneg (e 3)
  have p4 := abs_nonneg κ
  obtain ⟨K, -, hK⟩ := lin_bound (δ := δ) (E := |e 0| + |e 1| + |e 2| + |e 3| + |κ|) h0 h1
    (by positivity)
  have h := (hK hdz (fun k => by fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> linarith) hw0 hw1 hw2 le_rfl zero_le_one hl (by linarith)).1
  have hoff : off dm = 0 := by
    unfold off
    rw [hdm 0 (by decide), hdm 2 (by decide), hdm 3 (by decide)]
    simp
  rw [hg, hoff, zero_mul, add_zero, mul_zero, zero_sub, abs_neg] at h
  by_cases hk : k = 1
  · rw [hk]
    exact (mul_eq_zero.1 (abs_nonpos_iff.1 h)).resolve_left hs
  · exact hdm k hk

theorem wt_facts {p q : Fin 4 → ℝ} (p0 : ∀ k, 0 ≤ p k ∧ p k ≤ 1) (q0 : ∀ k, 0 ≤ q k ∧ q k ≤ 1) :
    (∀ k j, 0 ≤ wt p q k j) ∧ (∀ k, wt p q k 0 + wt p q k 1 + wt p q k 2 + wt p q k 3 = 1) ∧
      (∀ k j, |l0 q k j| ≤ 1) ∧ ∀ k j, |l1 p k j| ≤ 1 := by
  refine ⟨fun k j => ?_, fun k => ?_, fun k j => ?_, fun k j => ?_⟩
  · have a1 := (p0 k).1
    have a2 := sub_nonneg.2 (p0 k).2
    have a3 := (q0 k).1
    have a4 := sub_nonneg.2 (q0 k).2
    fin_cases j
    · exact mul_nonneg a1 a3
    · exact mul_nonneg a1 a4
    · exact mul_nonneg a2 a3
    · exact mul_nonneg a2 a4
  · simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · obtain ⟨a1, a2⟩ := q0 k
    rw [abs_le]
    fin_cases j <;> simp [l0] <;> constructor <;> linarith
  · obtain ⟨a1, a2⟩ := p0 k
    rw [abs_le]
    fin_cases j <;> simp [l1] <;> constructor <;> linarith

theorem EqSys.isRegularEquilibrium (h : EqSys g δ a b) :
    (pd g δ).IsRegularEquilibrium (prof (eqP a) (eqP b)) := by
  have hθ := h.isStrategyProfile
  have hdet := det_ne_zero h.d0 h.d1 hθ
  have hdiff := differentiableAt_regularityMap hdet (refA (prof (eqP a) (eqP b)))
  refine ⟨h.isSPE, refA _, refA_pos hθ, hdiff, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hpv := prof_vals (g := g) (δ := δ) (eqP a) (eqP b)
  have hneg : ∀ i k, v i (st k) 1 = -v i (st k) 0 := fun i k =>
    (kernel_entry hθ hdiff hv i k (exists_hasDerivAt_gain hdet v i k).choose_spec).1
  have pure_prob : ∀ {c : ℝ} {k : Fin 4}, k ≠ 1 → eqP c k = 0 ∨ eqP c k = 1 := by
    intro c k hk
    fin_cases k
    · exact Or.inr rfl
    · simp at hk
    · exact Or.inl rfl
    · exact Or.inl rfl
  -- outside `CD` the mixes do not change
  have z0 : ∀ k, k ≠ 1 → v 0 (st k) 0 = 0 := fun k hk => by
    refine kernel_off hdet hθ hdiff hv 0 k ?_ (by rw [(hpv k).1]; exact pure_prob hk)
    rw [(h.gain_eq k).1]
    fin_cases k
    · exact h.ccA.ne'
    · simp at hk
    · exact h.ddA.ne
    · exact h.ddA.ne
  have z1 : ∀ k, k ≠ 1 → v 1 (st k) 0 = 0 := fun k hk => by
    refine kernel_off hdet hθ hdiff hv 1 k ?_ (by rw [(hpv k).2.2.1]; exact pure_prob hk)
    rw [(h.gain_eq k).2]
    fin_cases k
    · exact h.ccB.ne'
    · simp at hk
    · exact h.ddB.ne
    · exact h.ddB.ne
  have i0 : gA (cX g δ (eqX g δ b)) (eqP b 1) = 0 := h.indA
  have i1 : gB (cY g δ (eqY g δ a)) (eqP a 1) = 0 := h.indB
  have hvT : v ∈ tangentSpace (pd g δ) := by
    intro i s
    obtain ⟨k, rfl⟩ := st_surj s
    rw [sum_action, hneg, add_neg_cancel]
  obtain ⟨dx, dy, hdx, hdy, hG, hH⟩ := gain_deriv (τ := 0) (E' := fun _ _ => 0) h.d0 h.d1 hθ
    (fun k => (h.value k).1) (fun k => (h.value k).2) (differentiableAt_entropyCost_zero _) hvT
    (fun i s => by simpa only [entropyCost_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
    (fun k => by
      by_cases hk : k = 1
      · rw [hk, i0, mul_zero]
      · rw [z0 k hk, zero_mul])
    (fun k => by
      by_cases hk : k = 1
      · rw [hk, i1, mul_zero]
      · rw [z1 k hk, zero_mul])
  -- after `CD` the derivatives of the gains vanish
  have hP1 : ∀ c : ℝ, eqP c 1 = c := fun _ => rfl
  have g0 := kernel_mix hθ hdiff hv 0 1 (by rw [(h.gain_eq 1).1, i0])
    (by rw [(hpv 1).1, hP1]; linarith [h.a0]) (by rw [(hpv 1).1, hP1]; exact h.a1) (hG 1)
  have g1 := kernel_mix hθ hdiff hv 1 1 (by rw [(h.gain_eq 1).2, i1])
    (by rw [(hpv 1).2.2.1, hP1]; exact h.b0) (by rw [(hpv 1).2.2.1, hP1]; exact h.b1) (hH 1)
  obtain ⟨w0, w1, wl0, wl1⟩ := wt_facts (fun k => eqP_bounds (by linarith [h.a0]) h.a1.le k)
    (fun k => eqP_bounds h.b0.le h.b1.le k)
  have w2 : ∀ k, k ≠ 1 → wt (eqP a) (eqP b) k 1 ≤ 0 := by
    intro k hk
    fin_cases k <;> simp [wt, eqP] at hk ⊢
  have y1 := mix_eq_zero h.d0 h.d1 hdx w0 w1 w2 wl0 z1 h.sA.ne' g0
  have y0 := mix_eq_zero h.d0 h.d1 hdy w0 w1 w2 wl1 z0 h.sB.ne g1
  funext i s c
  obtain ⟨k, rfl⟩ := st_surj s
  have n0 := hneg 0 k
  have n1 := hneg 1 k
  rw [y0 k, neg_zero] at n0
  rw [y1 k, neg_zero] at n1
  fin_cases i <;> fin_cases c
  · exact y0 k
  · exact n0
  · exact y1 k
  · exact n1

/-- No profile of this form is an equilibrium beyond the threshold. -/
theorem bound_of_isSPE (hg : 0 < g) (h0 : 0 ≤ δ) (h1 : δ < 1) (a0 : 0 < a) (a1 : a < 1)
    (b0 : 0 < b) (b1 : b < 1) (h : (pd g δ).IsSPE 0 (prof (eqP a) (eqP b))) :
    4 * g * (1 - δ) ≤ δ * (1 + g * (1 - δ)) := by
  have hθ := h.1
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → ℝ, ∀ k,
    (pd g δ).continuationValue 0 (prof (eqP a) (eqP b)) 0 (st k) = x k := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → ℝ, ∀ k,
    (pd g δ).continuationValue 0 (prof (eqP a) (eqP b)) 1 (st k) = y k := ⟨_, fun _ => rfl⟩
  have hb := fun k => (bellman_prof h0 h1 0 hθ hx hy k).2
  obtain ⟨-, -, c2, c3⟩ := prof_vals (g := g) (δ := δ) (eqP a) (eqP b) 1
  have v0 := actionValue_eq_of_isSPE (pd_valid' h0 h1) h 1 (st 1) (a := 0) (by rw [c2]; exact b0)
  have v1 := actionValue_eq_of_isSPE (pd_valid' h0 h1) h 1 (st 1) (a := 1)
    (by rw [c3]; exact sub_pos.2 b1)
  have hg0 : gB (cY g δ y) (eqP a 1) = 0 := by
    rw [← (gain_prof hx hy 1).2]
    unfold gain
    rw [v0, v1, sub_self]
  have e0 := hb 0
  have e1 := hb 1
  have e2 := hb 2
  have e3 := hb 3
  rw [hg0] at e1
  simp only [lowB, gB, cY, eqP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_mul, sub_zero] at e0 e1 e2 e3 hg0
  have hpos : 0 < 1 - δ := by linarith
  have y3 : y 3 = 0 := by
    have : y 3 * (1 - δ) = 0 := by linear_combination e3
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have y2 : y 2 = 0 := by rw [y3] at e2; linear_combination e2
  have y0 : y 0 * (1 - δ) = 1 := by linear_combination e0
  rw [y3] at e1
  rw [y2, y3] at hg0
  have e1' : y 1 = a * y 0 - (1 - a) * g := by linear_combination e1 - hg0 - a * e0
  have key : δ * (1 + g * (1 - δ)) * (a * (1 - a)) = g * (1 - δ) := by
    rw [e1'] at hg0
    linear_combination (1 - δ) * hg0 - δ * (a * (1 - a)) * y0
  have hq : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have hp : 0 ≤ δ * (1 + g * (1 - δ)) := by positivity
  linarith [mul_le_mul_of_nonneg_left hq hp]

end LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable
