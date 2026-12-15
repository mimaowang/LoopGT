module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.MixedEquilibriaUnstableRefutation.Regular
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Claim `mixed_equilibria_unstable_refutation`: rest points near the mixed equilibrium

`RestSys τ x y p q` is the system of the rest points of (SBRD) of `cg` at `τ > 0`, in the
probabilities `p`, `q` of action `0` and the perturbed continuation payoffs `x`, `y`. It is written
as `F (τ, z) = 0` for a map `F` that is continuously differentiable near `τ = 0`, where the terms
`exp (-g / τ)` of the actions that are not played vanish with all their derivatives
(`expNegInvGlue`). The derivative of `(τ, z) ↦ (τ, F (τ, z))` at the mixed equilibrium is
injective, so by the inverse function theorem there are solutions near it for all small `τ`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation

open LoopGT.AlgorithmicCollusion Instance Matrix Filter Topology

/-! ## The system of a rest point -/

/-- The system of a rest point of (SBRD) at `τ`. -/
structure RestSys (τ : ℝ) (x y p q : Fin 4 → ℝ) : Prop where
  p0 : ∀ k, 0 < p k
  p1 : ∀ k, p k < 1
  q0 : ∀ k, 0 < q k
  q1 : ∀ k, q k < 1
  hp : ∀ k, valA x (q k) - valB x (q k) = τ * (Real.log (p k) - Real.log (1 - p k))
  hx : ∀ k, x k = valB x (q k) - τ * Real.log (1 - p k)
  hq : ∀ k, valC y (p k) - valD y (p k) = τ * (Real.log (q k) - Real.log (1 - q k))
  hy : ∀ k, y k = valD y (p k) - τ * Real.log (1 - q k)

/-- The strategy profile with the probabilities `p`, `q` of action `0`. -/
def prof (p q : Fin 4 → ℝ) : cg.StrategyProfile := ofProb ![p, q]

theorem prof_vals (p q : Fin 4 → ℝ) (k : Fin 4) :
    prof p q 0 (st k) 0 = p k ∧ prof p q 0 (st k) 1 = 1 - p k ∧
      prof p q 1 (st k) 0 = q k ∧ prof p q 1 (st k) 1 = 1 - q k :=
  ⟨ofProb_zero _ 0 k, ofProb_one _ 0 k, ofProb_zero _ 1 k, ofProb_one _ 1 k⟩

namespace RestSys

variable {τ : ℝ} {x y p q : Fin 4 → ℝ}

theorem isStrategyProfile (h : RestSys τ x y p q) : cg.IsStrategyProfile (prof p q) := by
  refine ofProb_isStrategyProfile (fun i k => ?_) fun i k => ?_
  · fin_cases i
    · exact (h.p0 k).le
    · exact (h.q0 k).le
  · fin_cases i
    · exact (h.p1 k).le
    · exact (h.q1 k).le

theorem entropy_vals (τ : ℝ) (p q : Fin 4 → ℝ) (k : Fin 4) :
    cg.entropyCost τ (prof p q 0 (st k)) =
        τ * (p k * Real.log (p k) + (1 - p k) * Real.log (1 - p k)) ∧
      cg.entropyCost τ (prof p q 1 (st k)) =
        τ * (q k * Real.log (q k) + (1 - q k) * Real.log (1 - q k)) := by
  obtain ⟨e0, e1, e2, e3⟩ := prof_vals p q k
  unfold Instance.entropyCost
  rw [sum_action, sum_action, e0, e1, e2, e3]
  exact ⟨rfl, rfl⟩

theorem value (h : RestSys τ x y p q) (k : Fin 4) :
    cg.continuationValue τ (prof p q) 0 (st k) = x k ∧
      cg.continuationValue τ (prof p q) 1 (st k) = y k := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := payk_vals
  have h0 : cg.continuationValue τ (prof p q) 0 = fun s => x (stEquiv.symm s) := by
    refine continuationValue_eq_of_bellman cg_valid h.isStrategyProfile τ 0 fun s => ?_
    obtain ⟨j, rfl⟩ := st_surj s
    rw [bellman_rhs, (entropy_vals τ p q j).1]
    obtain ⟨e0, e1, e2, e3⟩ := prof_vals p q j
    simp only [mix, e0, e1, e2, e3, symm_st, a0, a1, a2, a3]
    have hp := h.hp j
    have hx := h.hx j
    unfold valA valB at hp
    unfold valB at hx
    linear_combination hx - p j * hp
  have h1 : cg.continuationValue τ (prof p q) 1 = fun s => y (stEquiv.symm s) := by
    refine continuationValue_eq_of_bellman cg_valid h.isStrategyProfile τ 1 fun s => ?_
    obtain ⟨j, rfl⟩ := st_surj s
    rw [bellman_rhs, (entropy_vals τ p q j).2]
    obtain ⟨e0, e1, e2, e3⟩ := prof_vals p q j
    simp only [mix, e0, e1, e2, e3, symm_st, b0, b1, b2, b3]
    have hp := h.hq j
    have hx := h.hy j
    unfold valC valD at hp
    unfold valD at hx
    linear_combination hx - q j * hp
  rw [h0, h1]
  simp [symm_st]

theorem gain_eq (h : RestSys τ x y p q) (k : Fin 4) :
    gain τ (prof p q) 0 k = valA x (q k) - valB x (q k) ∧
      gain τ (prof p q) 1 k = valC y (p k) - valD y (p k) := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := payk_vals
  obtain ⟨e0, e1, e2, e3⟩ := prof_vals p q k
  rw [gain_zero, gain_one]
  simp only [cont, (h.value _).1, (h.value _).2, e0, e1, e2, e3, a0, a1, a2, a3, b0, b1, b2, b3]
  unfold valA valB valC valD
  constructor <;> ring

theorem logit_eq {τ a b p : ℝ} (hτ : 0 < τ) (h0 : 0 < p) (h1 : p < 1)
    (h : a - b = τ * (Real.log p - Real.log (1 - p))) :
    Real.exp (a / τ) / (Real.exp (a / τ) + Real.exp (b / τ)) = p ∧
      Real.exp (b / τ) / (Real.exp (a / τ) + Real.exp (b / τ)) = 1 - p := by
  have h2 : 0 < 1 - p := by linarith
  have he : Real.exp (a / τ) = Real.exp (b / τ) * (p / (1 - p)) := by
    rw [← Real.exp_log (div_pos h0 h2), ← Real.exp_add, Real.log_div h0.ne' h2.ne']
    congr 1
    field_simp
    linarith
  have hb := Real.exp_pos (b / τ)
  rw [he]
  constructor <;> field_simp <;> ring

theorem isRestPoint (h : RestSys τ x y p q) (hτ : 0 < τ) : cg.IsRestPoint τ (prof p q) := by
  rw [isRestPoint_iff cg_valid]
  refine ⟨h.isStrategyProfile, ?_⟩
  funext i s a
  obtain ⟨k, rfl⟩ := st_surj s
  obtain ⟨e0, e1, e2, e3⟩ := prof_vals p q k
  have g := h.gain_eq k
  unfold gain at g
  have l0 := logit_eq hτ (h.p0 k) (h.p1 k) (g.1.trans (h.hp k))
  have l1 := logit_eq hτ (h.q0 k) (h.q1 k) (g.2.trans (h.hq k))
  unfold Instance.smoothedBestResponse
  rw [sum_action]
  fin_cases i <;> fin_cases a
  · exact l0.1.trans e0.symm
  · exact l0.2.trans e1.symm
  · exact l1.1.trans e2.symm
  · exact l1.2.trans e3.symm

end RestSys

/-! ## The smooth extension to `τ = 0` -/

/-- `exp (-g / τ)` for `τ, g > 0`, and `0` for `τ ≤ 0 < g`. -/
def ee (τ g : ℝ) : ℝ := expNegInvGlue (τ / g)

theorem ee_nonneg (τ g : ℝ) : 0 ≤ ee τ g := expNegInvGlue.nonneg _

theorem ee_zero (g : ℝ) : ee 0 g = 0 := by
  unfold ee
  rw [zero_div]
  exact expNegInvGlue.zero_of_nonpos le_rfl

theorem ee_pos {τ g : ℝ} (hτ : 0 < τ) (hg : 0 < g) : ee τ g = Real.exp (-g / τ) := by
  have h : ¬ τ / g ≤ 0 := not_le.2 (div_pos hτ hg)
  unfold ee expNegInvGlue
  rw [ite_eq_right h, inv_div, neg_div]

/-- The logit probability of the worse action, whose loss is `g`. -/
def wr (τ g : ℝ) : ℝ := ee τ g / (1 + ee τ g)

/-- The excess of `τ ln (e^{a/τ} + e^{b/τ})` over the larger of `a`, `b`, which differ by `g`. -/
def xs (τ g : ℝ) : ℝ := τ * Real.log (1 + ee τ g)

theorem wr_xs {τ g : ℝ} (hτ : 0 < τ) (hg : 0 < g) :
    0 < wr τ g ∧ wr τ g < 1 ∧ g = τ * (Real.log (1 - wr τ g) - Real.log (wr τ g)) ∧
      xs τ g = -(τ * Real.log (1 - wr τ g)) := by
  have he : 0 < ee τ g := by rw [ee_pos hτ hg]; exact Real.exp_pos _
  have h1 : 1 - wr τ g = (1 + ee τ g)⁻¹ := by
    unfold wr
    field_simp
    ring
  have hl : Real.log (ee τ g) = -g / τ := by rw [ee_pos hτ hg, Real.log_exp]
  refine ⟨div_pos he (by linarith), ?_, ?_, ?_⟩
  · unfold wr
    rw [div_lt_one (by linarith)]
    linarith
  · rw [h1, Real.log_inv]
    unfold wr
    rw [Real.log_div he.ne' (by linarith), hl]
    field_simp
    ring
  · rw [h1, Real.log_inv]
    unfold xs
    ring

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t g : E → ℝ} {e : E}

theorem contDiffAt_ee (ht : ContDiffAt ℝ 1 t e) (hg : ContDiffAt ℝ 1 g e) (h : g e ≠ 0) :
    ContDiffAt ℝ 1 (fun z => ee (t z) (g z)) e :=
  (expNegInvGlue.contDiff (n := 1)).contDiffAt.comp e (ht.div hg h)

theorem contDiffAt_wr (ht : ContDiffAt ℝ 1 t e) (hg : ContDiffAt ℝ 1 g e) (h : g e ≠ 0) :
    ContDiffAt ℝ 1 (fun z => wr (t z) (g z)) e := by
  have he := contDiffAt_ee ht hg h
  refine he.div (contDiffAt_const.add he) ?_
  have := ee_nonneg (t e) (g e)
  positivity

theorem contDiffAt_xs (ht : ContDiffAt ℝ 1 t e) (hg : ContDiffAt ℝ 1 g e) (h : g e ≠ 0) :
    ContDiffAt ℝ 1 (fun z => xs (t z) (g z)) e := by
  have he := contDiffAt_ee ht hg h
  refine ht.mul ((contDiffAt_const.add he).log ?_)
  have := ee_nonneg (t e) (g e)
  positivity

end Smooth

/-- The unknowns: `z 0 = x`, `z 1 = y`, `z 2 = p` and `z 3 = q`. -/
abbrev Z : Type := Fin 4 → Fin 4 → ℝ

/-- The gain of player `0` from action `0` in the state `k`. -/
def g0 (z : Z) (k : Fin 4) : ℝ := valA (z 0) (z 3 k) - valB (z 0) (z 3 k)

/-- The gain of player `1` from action `0` in the state `k`. -/
def g1 (z : Z) (k : Fin 4) : ℝ := valC (z 1) (z 2 k) - valD (z 1) (z 2 k)

/-- The map whose zeros at `τ > 0` near the mixed equilibrium are the rest points. -/
def F (τ : ℝ) (z : Z) : Z :=
  ![![z 0 0 - valA (z 0) (z 3 0) - xs τ (g0 z 0), z 0 1 - valA (z 0) (z 3 1) - xs τ (g0 z 1),
      z 0 2 - valB (z 0) (z 3 2) + τ * Real.log (1 - z 2 2),
      z 0 3 - valB (z 0) (z 3 3) - xs τ (-g0 z 3)],
    ![z 1 0 - valC (z 1) (z 2 0) - xs τ (g1 z 0), z 1 1 - valC (z 1) (z 2 1) - xs τ (g1 z 1),
      z 1 2 - valD (z 1) (z 2 2) + τ * Real.log (1 - z 3 2),
      z 1 3 - valD (z 1) (z 2 3) - xs τ (-g1 z 3)],
    ![z 2 0 - 1 + wr τ (g0 z 0), z 2 1 - 1 + wr τ (g0 z 1),
      g0 z 2 - τ * (Real.log (z 2 2) - Real.log (1 - z 2 2)), z 2 3 - wr τ (-g0 z 3)],
    ![z 3 0 - 1 + wr τ (g1 z 0), z 3 1 - 1 + wr τ (g1 z 1),
      g1 z 2 - τ * (Real.log (z 3 2) - Real.log (1 - z 3 2)), z 3 3 - wr τ (-g1 z 3)]]

/-- The mixed equilibrium. -/
def z₀ : Z := ![eqV 0, eqV 1, eqP 0, eqP 1]

theorem g_vals : g0 z₀ 0 = 3 ∧ g0 z₀ 1 = 3 ∧ g0 z₀ 3 = -2 ∧ g1 z₀ 0 = 18 ∧ g1 z₀ 1 = 18 ∧
    g1 z₀ 3 = -9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [g0, g1, z₀, eqV, eqP, valA, valB, valC, valD] <;> norm_num

/-- Near the mixed equilibrium, a zero of `F` at `τ > 0` is a rest point. -/
theorem restSys_of_F {τ : ℝ} (hτ : 0 < τ) {z : Z} (hF : F τ z = 0) (h00 : 0 < g0 z 0)
    (h01 : 0 < g0 z 1) (h03 : g0 z 3 < 0) (h10 : 0 < g1 z 0) (h11 : 0 < g1 z 1)
    (h13 : g1 z 3 < 0) (hp : 0 < z 2 2) (hp' : z 2 2 < 1) (hq : 0 < z 3 2) (hq' : z 3 2 < 1) :
    RestSys τ (z 0) (z 1) (z 2) (z 3) := by
  have f : ∀ i k, F τ z i k = 0 := fun i k => by rw [hF]; rfl
  have key1 : ∀ {P X A B g : ℝ}, 0 < g → A - B = g → X - A - xs τ g = 0 →
      P - 1 + wr τ g = 0 → 0 < P ∧ P < 1 ∧ A - B = τ * (Real.log P - Real.log (1 - P)) ∧
        X = B - τ * Real.log (1 - P) := by
    intro P X A B g hg hAB hX hP
    obtain ⟨w0, w1, w2, w3⟩ := wr_xs hτ hg
    have e1 : P = 1 - wr τ g := by linarith
    have e2 : 1 - P = wr τ g := by linarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [e2, e1, hAB]; exact w2
    · rw [e2]; linarith
  have key2 : ∀ {P X A B g : ℝ}, 0 < -g → A - B = g → X - B - xs τ (-g) = 0 →
      P - wr τ (-g) = 0 → 0 < P ∧ P < 1 ∧ A - B = τ * (Real.log P - Real.log (1 - P)) ∧
        X = B - τ * Real.log (1 - P) := by
    intro P X A B g hg hAB hX hP
    obtain ⟨w0, w1, w2, w3⟩ := wr_xs hτ hg
    have e1 : P = wr τ (-g) := by linarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [e1, hAB]; linarith
    · rw [e1]; linarith
  have a0 := key1 h00 rfl (f 0 0) (f 2 0)
  have a1 := key1 h01 rfl (f 0 1) (f 2 1)
  have a3 := key2 (neg_pos.2 h03) rfl (f 0 3) (f 2 3)
  have b0 := key1 h10 rfl (f 1 0) (f 3 0)
  have b1 := key1 h11 rfl (f 1 1) (f 3 1)
  have b3 := key2 (neg_pos.2 h13) rfl (f 1 3) (f 3 3)
  have a2 : 0 < z 2 2 ∧ z 2 2 < 1 ∧ valA (z 0) (z 3 2) - valB (z 0) (z 3 2) =
      τ * (Real.log (z 2 2) - Real.log (1 - z 2 2)) ∧
      z 0 2 = valB (z 0) (z 3 2) - τ * Real.log (1 - z 2 2) := by
    have e1 : g0 z 2 - τ * (Real.log (z 2 2) - Real.log (1 - z 2 2)) = 0 := f 2 2
    have e2 : z 0 2 - valB (z 0) (z 3 2) + τ * Real.log (1 - z 2 2) = 0 := f 0 2
    unfold g0 at e1
    exact ⟨hp, hp', by linarith, by linarith⟩
  have b2 : 0 < z 3 2 ∧ z 3 2 < 1 ∧ valC (z 1) (z 2 2) - valD (z 1) (z 2 2) =
      τ * (Real.log (z 3 2) - Real.log (1 - z 3 2)) ∧
      z 1 2 = valD (z 1) (z 2 2) - τ * Real.log (1 - z 3 2) := by
    have e1 : g1 z 2 - τ * (Real.log (z 3 2) - Real.log (1 - z 3 2)) = 0 := f 3 2
    have e2 : z 1 2 - valD (z 1) (z 2 2) + τ * Real.log (1 - z 3 2) = 0 := f 1 2
    unfold g1 at e1
    exact ⟨hq, hq', by linarith, by linarith⟩
  have a : ∀ k, 0 < z 2 k ∧ z 2 k < 1 ∧ valA (z 0) (z 3 k) - valB (z 0) (z 3 k) =
      τ * (Real.log (z 2 k) - Real.log (1 - z 2 k)) ∧
      z 0 k = valB (z 0) (z 3 k) - τ * Real.log (1 - z 2 k) := by
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
    · exact a3
  have b : ∀ k, 0 < z 3 k ∧ z 3 k < 1 ∧ valC (z 1) (z 2 k) - valD (z 1) (z 2 k) =
      τ * (Real.log (z 3 k) - Real.log (1 - z 3 k)) ∧
      z 1 k = valD (z 1) (z 2 k) - τ * Real.log (1 - z 3 k) := by
    intro k
    fin_cases k
    · exact b0
    · exact b1
    · exact b2
    · exact b3
  exact ⟨fun k => (a k).1, fun k => (a k).2.1, fun k => (b k).1, fun k => (b k).2.1,
    fun k => (a k).2.2.1, fun k => (a k).2.2.2, fun k => (b k).2.2.1, fun k => (b k).2.2.2⟩

theorem contDiff_g0 (k : Fin 4) : ContDiff ℝ 1 (fun w : ℝ × Z => g0 w.2 k) := by
  unfold g0 valA valB
  fun_prop

theorem contDiff_g1 (k : Fin 4) : ContDiff ℝ 1 (fun w : ℝ × Z => g1 w.2 k) := by
  unfold g1 valC valD
  fun_prop

theorem contDiffAt_F : ContDiffAt ℝ 1 (fun w : ℝ × Z => F w.1 w.2) (0, z₀) := by
  obtain ⟨v0, v1, v3, w0, w1, w3⟩ := g_vals
  have hτ : ContDiffAt ℝ 1 (fun w : ℝ × Z => w.1) (0, z₀) := contDiffAt_fst
  have G0 := fun k => (contDiff_g0 k).contDiffAt (x := ((0 : ℝ), z₀))
  have G1 := fun k => (contDiff_g1 k).contDiffAt (x := ((0 : ℝ), z₀))
  have x00 := contDiffAt_xs hτ (G0 0) (by simp only [v0]; norm_num)
  have x01 := contDiffAt_xs hτ (G0 1) (by simp only [v1]; norm_num)
  have x03 := contDiffAt_xs hτ (G0 3).neg (by simp only [v3]; norm_num)
  have x10 := contDiffAt_xs hτ (G1 0) (by simp only [w0]; norm_num)
  have x11 := contDiffAt_xs hτ (G1 1) (by simp only [w1]; norm_num)
  have x13 := contDiffAt_xs hτ (G1 3).neg (by simp only [w3]; norm_num)
  have r00 := contDiffAt_wr hτ (G0 0) (by simp only [v0]; norm_num)
  have r01 := contDiffAt_wr hτ (G0 1) (by simp only [v1]; norm_num)
  have r03 := contDiffAt_wr hτ (G0 3).neg (by simp only [v3]; norm_num)
  have r10 := contDiffAt_wr hτ (G1 0) (by simp only [w0]; norm_num)
  have r11 := contDiffAt_wr hτ (G1 1) (by simp only [w1]; norm_num)
  have r13 := contDiffAt_wr hτ (G1 3).neg (by simp only [w3]; norm_num)
  have e : ∀ i k, ContDiffAt ℝ 1 (fun w : ℝ × Z => w.2 i k) (0, z₀) := fun i k => by fun_prop
  have l0 : ContDiffAt ℝ 1 (fun w : ℝ × Z => Real.log (w.2 2 2)) (0, z₀) :=
    (e 2 2).log (by simp [z₀, eqP])
  have l0' : ContDiffAt ℝ 1 (fun w : ℝ × Z => Real.log (1 - w.2 2 2)) (0, z₀) :=
    (contDiffAt_const.sub (e 2 2)).log (by simp [z₀, eqP]; norm_num)
  have l1 : ContDiffAt ℝ 1 (fun w : ℝ × Z => Real.log (w.2 3 2)) (0, z₀) :=
    (e 3 2).log (by simp [z₀, eqP])
  have l1' : ContDiffAt ℝ 1 (fun w : ℝ × Z => Real.log (1 - w.2 3 2)) (0, z₀) :=
    (contDiffAt_const.sub (e 3 2)).log (by simp [z₀, eqP]; norm_num)
  have A : ∀ k, ContDiffAt ℝ 1 (fun w : ℝ × Z => valA (w.2 0) (w.2 3 k)) (0, z₀) := fun k => by
    unfold valA; fun_prop
  have B : ∀ k, ContDiffAt ℝ 1 (fun w : ℝ × Z => valB (w.2 0) (w.2 3 k)) (0, z₀) := fun k => by
    unfold valB; fun_prop
  have C : ∀ k, ContDiffAt ℝ 1 (fun w : ℝ × Z => valC (w.2 1) (w.2 2 k)) (0, z₀) := fun k => by
    unfold valC; fun_prop
  have D : ∀ k, ContDiffAt ℝ 1 (fun w : ℝ × Z => valD (w.2 1) (w.2 2 k)) (0, z₀) := fun k => by
    unfold valD; fun_prop
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun k => ?_
  fin_cases i <;> fin_cases k
  · exact ((e 0 0).sub (A 0)).sub x00
  · exact ((e 0 1).sub (A 1)).sub x01
  · exact ((e 0 2).sub (B 2)).add (hτ.mul l0')
  · exact ((e 0 3).sub (B 3)).sub x03
  · exact ((e 1 0).sub (C 0)).sub x10
  · exact ((e 1 1).sub (C 1)).sub x11
  · exact ((e 1 2).sub (D 2)).add (hτ.mul l1')
  · exact ((e 1 3).sub (D 3)).sub x13
  · exact ((e 2 0).sub contDiffAt_const).add r00
  · exact ((e 2 1).sub contDiffAt_const).add r01
  · exact (G0 2).sub (hτ.mul (l0.sub l0'))
  · exact (e 2 3).sub r03
  · exact ((e 3 0).sub contDiffAt_const).add r10
  · exact ((e 3 1).sub contDiffAt_const).add r11
  · exact (G1 2).sub (hτ.mul (l1.sub l1'))
  · exact (e 3 3).sub r13

/-! ## The derivative at the mixed equilibrium -/

theorem F_zero (z : Z) : F 0 z =
    ![![z 0 0 - valA (z 0) (z 3 0), z 0 1 - valA (z 0) (z 3 1), z 0 2 - valB (z 0) (z 3 2),
        z 0 3 - valB (z 0) (z 3 3)],
      ![z 1 0 - valC (z 1) (z 2 0), z 1 1 - valC (z 1) (z 2 1), z 1 2 - valD (z 1) (z 2 2),
        z 1 3 - valD (z 1) (z 2 3)],
      ![z 2 0 - 1, z 2 1 - 1, g0 z 2, z 2 3], ![z 3 0 - 1, z 3 1 - 1, g1 z 2, z 3 3]] := by
  simp [F, xs, wr, ee_zero]

theorem F_z₀ : F 0 z₀ = 0 := by
  rw [F_zero]
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [z₀, eqV, eqP, valA, valB, valC, valD, g0, g1] <;> norm_num

theorem hasDerivAt_affine (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

section Line

variable (x dx : Fin 4 → ℝ) (q dq : ℝ)

theorem hasDerivAt_valA :
    HasDerivAt (fun t : ℝ => valA (x + t • dx) (q + t * dq)) (dvalA x dx q dq) 0 := by
  unfold valA
  have h := ((hasDerivAt_affine q dq).mul (((hasDerivAt_affine (x 0) (dx 0)).div_const 2).const_add
    49)).add (((hasDerivAt_affine q dq).const_sub 1).mul
      (((hasDerivAt_affine (x 1) (dx 1)).div_const 2).const_add (-51)))
  refine h.congr_deriv ?_
  unfold dvalA
  simp
  ring

theorem hasDerivAt_valB :
    HasDerivAt (fun t : ℝ => valB (x + t • dx) (q + t * dq)) (dvalB x dx q dq) 0 := by
  unfold valB
  have h := ((hasDerivAt_affine q dq).mul (((hasDerivAt_affine (x 2) (dx 2)).div_const 2).const_add
    76)).add (((hasDerivAt_affine q dq).const_sub 1).mul
      ((hasDerivAt_affine (x 3) (dx 3)).div_const 2))
  refine h.congr_deriv ?_
  unfold dvalB
  simp
  ring

theorem hasDerivAt_valC :
    HasDerivAt (fun t : ℝ => valC (x + t • dx) (q + t * dq)) (dvalC x dx q dq) 0 := by
  unfold valC
  have h := ((hasDerivAt_affine q dq).mul ((hasDerivAt_affine (x 0) (dx 0)).div_const 2)).add
    (((hasDerivAt_affine q dq).const_sub 1).mul
      (((hasDerivAt_affine (x 2) (dx 2)).div_const 2).const_add (-6)))
  refine h.congr_deriv ?_
  unfold dvalC
  simp
  ring

theorem hasDerivAt_valD :
    HasDerivAt (fun t : ℝ => valD (x + t • dx) (q + t * dq)) (dvalD x dx q dq) 0 := by
  unfold valD
  have h := ((hasDerivAt_affine q dq).mul (((hasDerivAt_affine (x 1) (dx 1)).div_const 2).const_add
    (-18))).add (((hasDerivAt_affine q dq).const_sub 1).mul
      ((hasDerivAt_affine (x 3) (dx 3)).div_const 2))
  refine h.congr_deriv ?_
  unfold dvalD
  simp
  ring

end Line

/-- The derivative of `F 0` at the mixed equilibrium is injective. -/
theorem F_kernel {dz : Z} (h : HasDerivAt (fun t : ℝ => F 0 (z₀ + t • dz)) 0 0) : dz = 0 := by
  have hc : ∀ i k, HasDerivAt (fun t : ℝ => F 0 (z₀ + t • dz) i k) 0 0 := fun i k =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 h i) k
  simp only [F_zero] at hc
  have e : ∀ i k, HasDerivAt (fun t : ℝ => (z₀ + t • dz) i k) (dz i k) 0 := fun i k =>
    hasDerivAt_affine (z₀ i k) (dz i k)
  have A := fun k => hasDerivAt_valA (z₀ 0) (dz 0) (z₀ 3 k) (dz 3 k)
  have B := fun k => hasDerivAt_valB (z₀ 0) (dz 0) (z₀ 3 k) (dz 3 k)
  have C := fun k => hasDerivAt_valC (z₀ 1) (dz 1) (z₀ 2 k) (dz 2 k)
  have D := fun k => hasDerivAt_valD (z₀ 1) (dz 1) (z₀ 2 k) (dz 2 k)
  have c00 := ((e 0 0).sub (A 0)).unique (hc 0 0)
  have c01 := ((e 0 1).sub (A 1)).unique (hc 0 1)
  have c02 := ((e 0 2).sub (B 2)).unique (hc 0 2)
  have c03 := ((e 0 3).sub (B 3)).unique (hc 0 3)
  have c10 := ((e 1 0).sub (C 0)).unique (hc 1 0)
  have c11 := ((e 1 1).sub (C 1)).unique (hc 1 1)
  have c12 := ((e 1 2).sub (D 2)).unique (hc 1 2)
  have c13 := ((e 1 3).sub (D 3)).unique (hc 1 3)
  have c20 := ((e 2 0).sub_const 1).unique (hc 2 0)
  have c21 := ((e 2 1).sub_const 1).unique (hc 2 1)
  have c22 := ((A 2).sub (B 2)).unique (hc 2 2)
  have c23 := (e 2 3).unique (hc 2 3)
  have c30 := ((e 3 0).sub_const 1).unique (hc 3 0)
  have c31 := ((e 3 1).sub_const 1).unique (hc 3 1)
  have c32 := ((C 2).sub (D 2)).unique (hc 3 2)
  have c33 := (e 3 3).unique (hc 3 3)
  clear hc e A B C D h
  unfold dvalA at c00 c01 c22
  unfold dvalB at c02 c03 c22
  unfold dvalC at c10 c11 c32
  unfold dvalD at c12 c13 c32
  rw [c20] at c10
  rw [c21] at c11
  rw [c23] at c13
  rw [c30] at c00
  rw [c31] at c01
  rw [c33] at c03
  simp [z₀, eqV, eqP] at c00 c01 c02 c03 c10 c11 c12 c13
  simp [z₀, eqV, eqP] at c22 c32
  funext i k
  fin_cases i <;> fin_cases k <;> simp <;> linarith

/-- For all small `τ > 0` the system of the rest points has a solution near the mixed
equilibrium. -/
theorem exists_restSys {U : Set Z} (hU : U ∈ 𝓝 z₀) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ z ∈ U, RestSys τ (z 0) (z 1) (z 2) (z 3) := by
  set Φ : ℝ × Z → ℝ × Z := fun w => (w.1, F w.1 w.2)
  have hΦ : ContDiffAt ℝ 1 Φ (0, z₀) := contDiffAt_fst.prodMk contDiffAt_F
  have hs := hΦ.hasStrictFDerivAt (hΦ.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  set L := fderiv ℝ Φ (0, z₀)
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dτ, dz⟩ hL
    have h1 : HasDerivAt (fun t : ℝ => Φ ((0, z₀) + t • (dτ, dz))) 0 0 := by
      have hline : HasDerivAt (fun t : ℝ => ((0 : ℝ), z₀) + t • (dτ, dz)) (dτ, dz) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dτ, dz)).const_add ((0 : ℝ), z₀)
      have h2 : HasFDerivAt Φ L (((0 : ℝ), z₀) + (0 : ℝ) • (dτ, dz)) := by
        simpa using hs.hasFDerivAt
      have h3 := HasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => ((0 : ℝ), z₀) + t • (dτ, dz)) (0 : ℝ) h2 hline
      rwa [hL] at h3
    have hτ : dτ = 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (0 : ℝ) + t * dτ) 0 0 := h1.fst
      exact (hasDerivAt_affine 0 dτ).unique h2
    subst hτ
    have h2 : HasDerivAt (fun t : ℝ => F (0 + t * 0) (z₀ + t • dz)) 0 0 := h1.snd
    simp only [mul_zero, add_zero] at h2
    rw [F_kernel h2]
    rfl
  have hsurj : L.range = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective (f := L.toLinearMap) hinj)
  have hmap := hs.map_nhds_eq_of_surj hsurj
  have hg : ∀ {f : Z → ℝ} {S : Set ℝ}, Continuous f → IsOpen S → f z₀ ∈ S →
      ∀ᶠ z in 𝓝 z₀, f z ∈ S := fun hf hS h => hf.continuousAt.eventually_mem (hS.mem_nhds h)
  have c0 : ∀ k, Continuous fun z : Z => g0 z k := fun k => by
    unfold g0 valA valB; fun_prop
  have c1 : ∀ k, Continuous fun z : Z => g1 z k := fun k => by
    unfold g1 valC valD; fun_prop
  obtain ⟨v0, v1, v3, w0, w1, w3⟩ := g_vals
  have hV : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ 0 < g0 z 0 ∧ 0 < g0 z 1 ∧ g0 z 3 < 0 ∧ 0 < g1 z 0 ∧
      0 < g1 z 1 ∧ g1 z 3 < 0 ∧ z 2 2 ∈ Set.Ioo (0 : ℝ) 1 ∧ z 3 2 ∈ Set.Ioo (0 : ℝ) 1 := by
    have i1 : Continuous fun z : Z => z 2 2 := by fun_prop
    have i2 : Continuous fun z : Z => z 3 2 := by fun_prop
    filter_upwards [hU, hg (c0 0) (isOpen_Ioi (a := (0 : ℝ))) (by simp [v0]),
      hg (c0 1) (isOpen_Ioi (a := (0 : ℝ))) (by simp [v1]),
      hg (c0 3) (isOpen_Iio (a := (0 : ℝ))) (by simp [v3]),
      hg (c1 0) (isOpen_Ioi (a := (0 : ℝ))) (by simp [w0]),
      hg (c1 1) (isOpen_Ioi (a := (0 : ℝ))) (by simp [w1]),
      hg (c1 3) (isOpen_Iio (a := (0 : ℝ))) (by simp [w3]),
      hg i1 (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) (by simp [z₀, eqP]; norm_num),
      hg i2 (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) (by simp [z₀, eqP]; norm_num)]
      with z h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hW : {w : ℝ × Z | w.2 ∈ {z | z ∈ U ∧ 0 < g0 z 0 ∧ 0 < g0 z 1 ∧ g0 z 3 < 0 ∧ 0 < g1 z 0 ∧
      0 < g1 z 1 ∧ g1 z 3 < 0 ∧ z 2 2 ∈ Set.Ioo (0 : ℝ) 1 ∧ z 3 2 ∈ Set.Ioo (0 : ℝ) 1}} ∈
        𝓝 ((0 : ℝ), z₀) := continuousAt_snd.preimage_mem_nhds hV
  have himg := Filter.image_mem_map (m := Φ) hW
  rw [hmap] at himg
  have hΦ0 : Φ (0, z₀) = (0, 0) := by simp only [Φ, F_z₀]
  rw [hΦ0] at himg
  have hcurve : Tendsto (fun τ : ℝ => (τ, (0 : Z))) (𝓝 0) (𝓝 (0, 0)) :=
    (Continuous.prodMk_left (0 : Z)).tendsto' _ _ rfl
  filter_upwards [(hcurve.mono_left nhdsWithin_le_nhds).eventually_mem himg,
    self_mem_nhdsWithin] with τ hτ hpos
  obtain ⟨⟨τ', z⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, he⟩ := hτ
  have e1 : τ' = τ := congrArg Prod.fst he
  have e2 : F τ' z = 0 := congrArg Prod.snd he
  subst e1
  exact ⟨z, h1, restSys_of_F hpos e2 h2 h3 h4 h5 h6 h7 h8.1 h8.2 h9.1 h9.2⟩

end LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation
