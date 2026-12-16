module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PrisonersDilemmaMixedLearnable.Equilibrium
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Claim `prisoners_dilemma_mixed_learnable`: rest points near the equilibrium

`RestSys` is the system of the rest points of (SBRD) at `τ > 0`. It is written as `F (τ, z) = 0` for
a map that is continuously differentiable near `τ = 0`, so by the inverse function theorem it has
solutions near the equilibrium for all small `τ` (`exists_restSys`). Conversely, every rest point
near the equilibrium solves it, with continuation payoffs near those of the equilibrium
(`restSys_of_isRestPoint`).
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable

open LoopGT.AlgorithmicCollusion Instance Matrix Filter Topology
open LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

variable {g δ a b : ℝ}

/-- The unknowns: `z 0 = x`, `z 1 = y`, `z 2 = p` and `z 3 = q`. -/
abbrev Z : Type := Fin 4 → Fin 4 → ℝ

/-- The equilibrium. -/
def zEq (g δ a b : ℝ) : Z := ![eqX g δ b, eqY g δ a, eqP a, eqP b]

theorem RestSys.isStrategyProfile {τ : ℝ} {x y p q : Fin 4 → ℝ} (h : RestSys g δ τ x y p q) :
    (pd g δ).IsStrategyProfile (prof p q) :=
  prof_isStrategyProfile (fun k => (h.p0 k).le) (fun k => (h.p1 k).le) (fun k => (h.q0 k).le)
    fun k => (h.q1 k).le

/-- The continuation payoffs of a rest point. -/
theorem RestSys.value (h0 : 0 ≤ δ) (h1 : δ < 1) {τ : ℝ} {x y p q : Fin 4 → ℝ}
    (h : RestSys g δ τ x y p q) (k : Fin 4) :
    (pd g δ).continuationValue τ (prof p q) 0 (st k) = x k ∧
      (pd g δ).continuationValue τ (prof p q) 1 (st k) = y k :=
  value_of_bellman h0 h1 h.isStrategyProfile
    (fun k => by linear_combination h.hx k - p k * h.hp k)
    (fun k => by linear_combination h.hy k - q k * h.hq k) k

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

theorem RestSys.isRestPoint (h0 : 0 ≤ δ) (h1 : δ < 1) {τ : ℝ} {x y p q : Fin 4 → ℝ}
    (h : RestSys g δ τ x y p q) (hτ : 0 < τ) : (pd g δ).IsRestPoint τ (prof p q) := by
  rw [isRestPoint_iff (pd_valid' h0 h1)]
  refine ⟨h.isStrategyProfile, ?_⟩
  funext i s a
  obtain ⟨k, rfl⟩ := st_surj s
  obtain ⟨e0, e1, e2, e3⟩ := prof_vals (g := g) (δ := δ) p q k
  have G := gain_prof (fun k => (h.value h0 h1 k).1) (fun k => (h.value h0 h1 k).2) k
  unfold gain at G
  have l0 := logit_eq hτ (h.p0 k) (h.p1 k) (G.1.trans (h.hp k))
  have l1 := logit_eq hτ (h.q0 k) (h.q1 k) (G.2.trans (h.hq k))
  unfold Instance.smoothedBestResponse
  rw [sum_action]
  fin_cases i <;> fin_cases a
  · exact l0.1.trans e0.symm
  · exact l0.2.trans e1.symm
  · exact l1.1.trans e2.symm
  · exact l1.2.trans e3.symm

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

/-! ## The map of the rest points -/

/-- The gain of player `0` from `C` in the state `k`. -/
def gn0 (g δ : ℝ) (z : Z) (k : Fin 4) : ℝ := gA (cX g δ (z 0)) (z 3 k)

/-- The gain of player `1` from `C` in the state `k`. -/
def gn1 (g δ : ℝ) (z : Z) (k : Fin 4) : ℝ := gB (cY g δ (z 1)) (z 2 k)

/-- The value of `D` for player `0` in the state `k`. -/
def lw0 (g δ : ℝ) (z : Z) (k : Fin 4) : ℝ := lowA (cX g δ (z 0)) (z 3 k)

/-- The value of `D` for player `1` in the state `k`. -/
def lw1 (g δ : ℝ) (z : Z) (k : Fin 4) : ℝ := lowB (cY g δ (z 1)) (z 2 k)

/-- The map whose zeros at `τ > 0` near the equilibrium are the rest points. -/
def F (g δ τ : ℝ) (z : Z) : Z :=
  ![![z 0 0 - (lw0 g δ z 0 + gn0 g δ z 0) - xs τ (gn0 g δ z 0),
      z 0 1 - lw0 g δ z 1 + τ * Real.log (1 - z 2 1),
      z 0 2 - lw0 g δ z 2 - xs τ (-gn0 g δ z 2), z 0 3 - lw0 g δ z 3 - xs τ (-gn0 g δ z 3)],
    ![z 1 0 - (lw1 g δ z 0 + gn1 g δ z 0) - xs τ (gn1 g δ z 0),
      z 1 1 - lw1 g δ z 1 + τ * Real.log (1 - z 3 1),
      z 1 2 - lw1 g δ z 2 - xs τ (-gn1 g δ z 2), z 1 3 - lw1 g δ z 3 - xs τ (-gn1 g δ z 3)],
    ![z 2 0 - 1 + wr τ (gn0 g δ z 0),
      gn0 g δ z 1 - τ * (Real.log (z 2 1) - Real.log (1 - z 2 1)),
      z 2 2 - wr τ (-gn0 g δ z 2), z 2 3 - wr τ (-gn0 g δ z 3)],
    ![z 3 0 - 1 + wr τ (gn1 g δ z 0),
      gn1 g δ z 1 - τ * (Real.log (z 3 1) - Real.log (1 - z 3 1)),
      z 3 2 - wr τ (-gn1 g δ z 2), z 3 3 - wr τ (-gn1 g δ z 3)]]

/-- The strict incentives and the mixing after `CD`, which persist near the equilibrium. -/
structure NearEq (g δ : ℝ) (z : Z) : Prop where
  a0 : 0 < gn0 g δ z 0
  a2 : 0 < -gn0 g δ z 2
  a3 : 0 < -gn0 g δ z 3
  b0 : 0 < gn1 g δ z 0
  b2 : 0 < -gn1 g δ z 2
  b3 : 0 < -gn1 g δ z 3
  p0 : 0 < z 2 1
  p1 : z 2 1 < 1
  q0 : 0 < z 3 1
  q1 : z 3 1 < 1

theorem near_zEq (h : EqSys g δ a b) : NearEq g δ (zEq g δ a b) where
  a0 := h.ccA
  a2 := neg_pos.2 h.ddA
  a3 := neg_pos.2 h.ddA
  b0 := h.ccB
  b2 := neg_pos.2 h.ddB
  b3 := neg_pos.2 h.ddB
  p0 := (by norm_num : (0 : ℝ) < 1 / 2).trans h.a0
  p1 := h.a1
  q0 := h.b0
  q1 := h.b1

theorem contDiff_gn0 (k : Fin 4) : ContDiff ℝ 1 (fun z : Z => gn0 g δ z k) := by
  simp only [gn0, gA, cX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

theorem contDiff_gn1 (k : Fin 4) : ContDiff ℝ 1 (fun z : Z => gn1 g δ z k) := by
  simp only [gn1, gB, cY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

theorem contDiff_lw0 (k : Fin 4) : ContDiff ℝ 1 (fun z : Z => lw0 g δ z k) := by
  simp only [lw0, lowA, cX, Matrix.cons_val]
  fun_prop

theorem contDiff_lw1 (k : Fin 4) : ContDiff ℝ 1 (fun z : Z => lw1 g δ z k) := by
  simp only [lw1, lowB, cY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

theorem eventually_near (h : EqSys g δ a b) : ∀ᶠ z in 𝓝 (zEq g δ a b), NearEq g δ z := by
  have n := near_zEq h
  have pos : ∀ {f : Z → ℝ}, Continuous f → 0 < f (zEq g δ a b) →
      ∀ᶠ z in 𝓝 (zEq g δ a b), 0 < f z := fun hf h => hf.continuousAt.eventually_const_lt h
  have c0 := fun k => (contDiff_gn0 (g := g) (δ := δ) k).continuous
  have c1 := fun k => (contDiff_gn1 (g := g) (δ := δ) k).continuous
  have i1 : Continuous fun z : Z => z 2 1 := by fun_prop
  have i2 : Continuous fun z : Z => z 3 1 := by fun_prop
  filter_upwards [pos (c0 0) n.a0, pos (c0 2).neg n.a2, pos (c0 3).neg n.a3, pos (c1 0) n.b0,
    pos (c1 2).neg n.b2, pos (c1 3).neg n.b3, pos i1 n.p0, pos i2 n.q0,
    i1.continuousAt.eventually_lt_const n.p1, i2.continuousAt.eventually_lt_const n.q1]
    with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h9, h8, h10⟩

/-- Near the equilibrium, a zero of `F` at `τ > 0` is a rest point. -/
theorem restSys_of_F {τ : ℝ} (hτ : 0 < τ) {z : Z} (hF : F g δ τ z = 0) (n : NearEq g δ z) :
    RestSys g δ τ (z 0) (z 1) (z 2) (z 3) := by
  have f : ∀ i k, F g δ τ z i k = 0 := fun i k => by rw [hF]; rfl
  have key1 : ∀ {P X L G : ℝ}, 0 < G → X - (L + G) - xs τ G = 0 →
      P - 1 + wr τ G = 0 → 0 < P ∧ P < 1 ∧ G = τ * (Real.log P - Real.log (1 - P)) ∧
        X = L - τ * Real.log (1 - P) := by
    intro P X L G hG hX hP
    obtain ⟨w0, w1, w2, w3⟩ := wr_xs hτ hG
    have e1 : P = 1 - wr τ G := by linarith
    have e2 : 1 - P = wr τ G := by linarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [e2, e1]; exact w2
    · rw [e2]; linarith
  have key2 : ∀ {P X L G : ℝ}, 0 < -G → X - L - xs τ (-G) = 0 →
      P - wr τ (-G) = 0 → 0 < P ∧ P < 1 ∧ G = τ * (Real.log P - Real.log (1 - P)) ∧
        X = L - τ * Real.log (1 - P) := by
    intro P X L G hG hX hP
    obtain ⟨w0, w1, w2, w3⟩ := wr_xs hτ hG
    have e1 : P = wr τ (-G) := by linarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [e1]; linarith
    · rw [e1]; linarith
  have key3 : ∀ {P X L G : ℝ}, 0 < P → P < 1 → X - L + τ * Real.log (1 - P) = 0 →
      G - τ * (Real.log P - Real.log (1 - P)) = 0 →
        0 < P ∧ P < 1 ∧ G = τ * (Real.log P - Real.log (1 - P)) ∧
          X = L - τ * Real.log (1 - P) :=
    fun h0 h1 hX hP => ⟨h0, h1, by linarith, by linarith⟩
  have a : ∀ k, 0 < z 2 k ∧ z 2 k < 1 ∧ gn0 g δ z k =
      τ * (Real.log (z 2 k) - Real.log (1 - z 2 k)) ∧
      z 0 k = lw0 g δ z k - τ * Real.log (1 - z 2 k) := by
    intro k
    fin_cases k
    · exact key1 n.a0 (f 0 0) (f 2 0)
    · exact key3 n.p0 n.p1 (f 0 1) (f 2 1)
    · exact key2 n.a2 (f 0 2) (f 2 2)
    · exact key2 n.a3 (f 0 3) (f 2 3)
  have b : ∀ k, 0 < z 3 k ∧ z 3 k < 1 ∧ gn1 g δ z k =
      τ * (Real.log (z 3 k) - Real.log (1 - z 3 k)) ∧
      z 1 k = lw1 g δ z k - τ * Real.log (1 - z 3 k) := by
    intro k
    fin_cases k
    · exact key1 n.b0 (f 1 0) (f 3 0)
    · exact key3 n.q0 n.q1 (f 1 1) (f 3 1)
    · exact key2 n.b2 (f 1 2) (f 3 2)
    · exact key2 n.b3 (f 1 3) (f 3 3)
  exact ⟨fun k => (a k).1, fun k => (a k).2.1, fun k => (b k).1, fun k => (b k).2.1,
    fun k => (a k).2.2.1, fun k => (a k).2.2.2, fun k => (b k).2.2.1, fun k => (b k).2.2.2⟩

theorem contDiffAt_F (h : EqSys g δ a b) :
    ContDiffAt ℝ 1 (fun w : ℝ × Z => F g δ w.1 w.2) (0, zEq g δ a b) := by
  have n := near_zEq h
  set z₀ := zEq g δ a b
  have hτ : ContDiffAt ℝ 1 (fun w : ℝ × Z => w.1) (0, z₀) := contDiffAt_fst
  have comp : ∀ {f : Z → ℝ}, ContDiff ℝ 1 f →
      ContDiffAt ℝ 1 (fun w : ℝ × Z => f w.2) (0, z₀) := fun hf =>
    (hf.comp contDiff_snd).contDiffAt
  have G0 := fun k => comp (contDiff_gn0 (g := g) (δ := δ) k)
  have G1 := fun k => comp (contDiff_gn1 (g := g) (δ := δ) k)
  have L0 := fun k => comp (contDiff_lw0 (g := g) (δ := δ) k)
  have L1 := fun k => comp (contDiff_lw1 (g := g) (δ := δ) k)
  have e : ∀ i k, ContDiffAt ℝ 1 (fun w : ℝ × Z => w.2 i k) (0, z₀) := fun i k => by fun_prop
  have l0 : ContDiffAt ℝ 1 (fun w : ℝ × Z => Real.log (w.2 2 1)) (0, z₀) :=
    (e 2 1).log n.p0.ne'
  have l0' : ContDiffAt ℝ 1 (fun w : ℝ × Z => Real.log (1 - w.2 2 1)) (0, z₀) :=
    (contDiffAt_const.sub (e 2 1)).log (sub_pos.2 n.p1).ne'
  have l1 : ContDiffAt ℝ 1 (fun w : ℝ × Z => Real.log (w.2 3 1)) (0, z₀) :=
    (e 3 1).log n.q0.ne'
  have l1' : ContDiffAt ℝ 1 (fun w : ℝ × Z => Real.log (1 - w.2 3 1)) (0, z₀) :=
    (contDiffAt_const.sub (e 3 1)).log (sub_pos.2 n.q1).ne'
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun k => ?_
  fin_cases i <;> fin_cases k
  · exact ((e 0 0).sub ((L0 0).add (G0 0))).sub (contDiffAt_xs hτ (G0 0) n.a0.ne')
  · exact ((e 0 1).sub (L0 1)).add (hτ.mul l0')
  · exact ((e 0 2).sub (L0 2)).sub (contDiffAt_xs hτ (G0 2).neg n.a2.ne')
  · exact ((e 0 3).sub (L0 3)).sub (contDiffAt_xs hτ (G0 3).neg n.a3.ne')
  · exact ((e 1 0).sub ((L1 0).add (G1 0))).sub (contDiffAt_xs hτ (G1 0) n.b0.ne')
  · exact ((e 1 1).sub (L1 1)).add (hτ.mul l1')
  · exact ((e 1 2).sub (L1 2)).sub (contDiffAt_xs hτ (G1 2).neg n.b2.ne')
  · exact ((e 1 3).sub (L1 3)).sub (contDiffAt_xs hτ (G1 3).neg n.b3.ne')
  · exact ((e 2 0).sub contDiffAt_const).add (contDiffAt_wr hτ (G0 0) n.a0.ne')
  · exact (G0 1).sub (hτ.mul (l0.sub l0'))
  · exact (e 2 2).sub (contDiffAt_wr hτ (G0 2).neg n.a2.ne')
  · exact (e 2 3).sub (contDiffAt_wr hτ (G0 3).neg n.a3.ne')
  · exact ((e 3 0).sub contDiffAt_const).add (contDiffAt_wr hτ (G1 0) n.b0.ne')
  · exact (G1 1).sub (hτ.mul (l1.sub l1'))
  · exact (e 3 2).sub (contDiffAt_wr hτ (G1 2).neg n.b2.ne')
  · exact (e 3 3).sub (contDiffAt_wr hτ (G1 3).neg n.b3.ne')

/-! ## The derivative at the equilibrium -/

theorem F_zero (z : Z) : F g δ 0 z =
    ![![z 0 0 - (lw0 g δ z 0 + gn0 g δ z 0), z 0 1 - lw0 g δ z 1, z 0 2 - lw0 g δ z 2,
        z 0 3 - lw0 g δ z 3],
      ![z 1 0 - (lw1 g δ z 0 + gn1 g δ z 0), z 1 1 - lw1 g δ z 1, z 1 2 - lw1 g δ z 2,
        z 1 3 - lw1 g δ z 3],
      ![z 2 0 - 1, gn0 g δ z 1, z 2 2, z 2 3], ![z 3 0 - 1, gn1 g δ z 1, z 3 2, z 3 3]] := by
  simp [F, xs, wr, ee_zero]

theorem F_zEq (h : EqSys g δ a b) : F g δ 0 (zEq g δ a b) = 0 := by
  have hd : 1 - δ ≠ 0 := (sub_pos.2 h.d1).ne'
  have hv : 1 + δ * (1 / (1 - δ)) = 1 / (1 - δ) := by field_simp; ring
  have iA := h.indA
  have iB := h.indB
  rw [F_zero]
  funext i k
  fin_cases i <;> fin_cases k
  all_goals
    simp [zEq, gn0, gn1, lw0, lw1, lowA, lowB, gA, gB, cX, cY, eqX, eqY, eqP] at iA iB hv ⊢
  all_goals first | linarith | linear_combination iB - a * hv

theorem hasDerivAt_affine (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

/-- The derivative of the gain of player `0` along a line. -/
theorem hasDerivAt_gA (x dx : Fin 4 → ℝ) (q dq : ℝ) :
    HasDerivAt (fun t : ℝ => gA (cX g δ (x + t • dx)) (q + t * dq))
      (dq * cross (cX g δ x) + δ * (q * (dx 0 - dx 2) + (1 - q) * (dx 1 - dx 3))) 0 := by
  have e := fun k => ((hasDerivAt_affine (x k) (dx k)).const_mul δ)
  have h := ((hasDerivAt_affine q dq).fun_mul (((e 0).const_add 1).fun_sub
    ((e 2).const_add (1 + g)))).fun_add (((hasDerivAt_affine q dq).const_sub 1).fun_mul
      (((e 1).const_add (-g)).fun_sub (e 3)))
  refine h.congr_deriv ?_
  simp [cross, cX]
  ring

/-- The derivative of the value of `D` of player `0` along a line. -/
theorem hasDerivAt_lowA (x dx : Fin 4 → ℝ) (q dq : ℝ) :
    HasDerivAt (fun t : ℝ => lowA (cX g δ (x + t • dx)) (q + t * dq))
      (dq * (cX g δ x 2 - cX g δ x 3) + δ * (q * dx 2 + (1 - q) * dx 3)) 0 := by
  have e := fun k => ((hasDerivAt_affine (x k) (dx k)).const_mul δ)
  have h := ((hasDerivAt_affine q dq).fun_mul ((e 2).const_add (1 + g))).fun_add
    (((hasDerivAt_affine q dq).const_sub 1).fun_mul (e 3))
  refine h.congr_deriv ?_
  simp [cX]
  ring

/-- The derivative of the gain of player `1` along a line. -/
theorem hasDerivAt_gB (y dy : Fin 4 → ℝ) (p dp : ℝ) :
    HasDerivAt (fun t : ℝ => gB (cY g δ (y + t • dy)) (p + t * dp))
      (dp * cross (cY g δ y) + δ * (p * (dy 0 - dy 1) + (1 - p) * (dy 2 - dy 3))) 0 := by
  have e := fun k => ((hasDerivAt_affine (y k) (dy k)).const_mul δ)
  have h := ((hasDerivAt_affine p dp).fun_mul (((e 0).const_add 1).fun_sub
    ((e 1).const_add (1 + g)))).fun_add (((hasDerivAt_affine p dp).const_sub 1).fun_mul
      (((e 2).const_add (-g)).fun_sub (e 3)))
  refine h.congr_deriv ?_
  simp [cross, cY]
  ring

/-- The derivative of the value of `D` of player `1` along a line. -/
theorem hasDerivAt_lowB (y dy : Fin 4 → ℝ) (p dp : ℝ) :
    HasDerivAt (fun t : ℝ => lowB (cY g δ (y + t • dy)) (p + t * dp))
      (dp * (cY g δ y 1 - cY g δ y 3) + δ * (p * dy 1 + (1 - p) * dy 3)) 0 := by
  have e := fun k => ((hasDerivAt_affine (y k) (dy k)).const_mul δ)
  have h := ((hasDerivAt_affine p dp).fun_mul ((e 1).const_add (1 + g))).fun_add
    (((hasDerivAt_affine p dp).const_sub 1).fun_mul (e 3))
  refine h.congr_deriv ?_
  simp [cY]
  ring

/-- A change of the mix of the other player after `CD` alone that keeps the gain is zero, and so is
the change of the values. -/
theorem kernel_aux (h0 : 0 ≤ δ) (h1 : δ < 1) {dz dm e : Fin 4 → ℝ} {w l : Fin 4 → Fin 4 → ℝ}
    {κ : ℝ} (hz : ∀ k, dz k = dm k * e k + δ * dot (w k) dz) (w0 : ∀ k j, 0 ≤ w k j)
    (w1 : ∀ k, w k 0 + w k 1 + w k 2 + w k 3 = 1) (w2 : ∀ k, k ≠ 1 → w k 1 ≤ 0)
    (hl : ∀ k j, |l k j| ≤ 1) (hm : ∀ k, k ≠ 1 → dm k = 0)
    (hG : dm 1 * κ + δ * dot (l 1) dz = 0)
    (hs : κ + δ * l 1 1 * e 1 / (1 - δ * w 1 1) ≠ 0) : dm = 0 ∧ dz = 0 := by
  have hE : 0 ≤ (∑ k, |e k|) + |κ| := by positivity
  obtain ⟨K, -, hK⟩ := lin_bound h0 h1 hE
  have he : ∀ k, |e k| ≤ (∑ k, |e k|) + |κ| := fun k =>
    (Finset.single_le_sum (f := fun k => |e k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hκ : |κ| ≤ (∑ k, |e k|) + |κ| :=
    le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨c1, -, c3⟩ := hK hz he w0 w1 w2 le_rfl zero_le_one hl hκ
  have ho : off dm = 0 := by
    simp [off, hm 0 (by decide), hm 2 (by decide), hm 3 (by decide)]
  rw [hG, ho, zero_mul, add_zero, mul_zero, zero_sub, abs_neg] at c1
  have d1 : dm 1 = 0 :=
    (mul_eq_zero.1 (abs_nonpos_iff.1 c1)).resolve_left hs
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · by_cases hk : k = 1
    · rw [hk]; exact d1
    · exact hm k hk
  · have := c3 k
    rw [ho, d1, abs_zero, add_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this

/-- The derivative of `F 0` at the equilibrium is injective. -/
theorem F_kernel (h : EqSys g δ a b) {dz : Z}
    (hd : HasDerivAt (fun t : ℝ => F g δ 0 (zEq g δ a b + t • dz)) 0 0) : dz = 0 := by
  have hc : ∀ i k, HasDerivAt (fun t : ℝ => F g δ 0 (zEq g δ a b + t • dz) i k) 0 0 :=
    fun i k => hasDerivAt_pi.1 (hasDerivAt_pi.1 hd i) k
  simp only [F_zero] at hc
  have e : ∀ i k, HasDerivAt (fun t : ℝ => (zEq g δ a b + t • dz) i k) (dz i k) 0 := fun i k =>
    hasDerivAt_affine (zEq g δ a b i k) (dz i k)
  have A := fun k => hasDerivAt_gA (g := g) (δ := δ) (eqX g δ b) (dz 0) (eqP b k) (dz 3 k)
  have A' := fun k => hasDerivAt_lowA (g := g) (δ := δ) (eqX g δ b) (dz 0) (eqP b k) (dz 3 k)
  have B := fun k => hasDerivAt_gB (g := g) (δ := δ) (eqY g δ a) (dz 1) (eqP a k) (dz 2 k)
  have B' := fun k => hasDerivAt_lowB (g := g) (δ := δ) (eqY g δ a) (dz 1) (eqP a k) (dz 2 k)
  have c00 := ((e 0 0).fun_sub ((A' 0).fun_add (A 0))).unique (hc 0 0)
  have c01 := ((e 0 1).fun_sub (A' 1)).unique (hc 0 1)
  have c02 := ((e 0 2).fun_sub (A' 2)).unique (hc 0 2)
  have c03 := ((e 0 3).fun_sub (A' 3)).unique (hc 0 3)
  have c10 := ((e 1 0).fun_sub ((B' 0).fun_add (B 0))).unique (hc 1 0)
  have c11 := ((e 1 1).fun_sub (B' 1)).unique (hc 1 1)
  have c12 := ((e 1 2).fun_sub (B' 2)).unique (hc 1 2)
  have c13 := ((e 1 3).fun_sub (B' 3)).unique (hc 1 3)
  have c20 := ((e 2 0).sub_const 1).unique (hc 2 0)
  have c21 := (A 1).unique (hc 2 1)
  have c22 := (e 2 2).unique (hc 2 2)
  have c23 := (e 2 3).unique (hc 2 3)
  have c30 := ((e 3 0).sub_const 1).unique (hc 3 0)
  have c31 := (B 1).unique (hc 3 1)
  have c32 := (e 3 2).unique (hc 3 2)
  have c33 := (e 3 3).unique (hc 3 3)
  clear hc e A A' B B' hd
  have a0 : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans h.a0
  have p0 : ∀ k, 0 ≤ eqP a k := fun k => by fin_cases k <;> simp [eqP, a0.le]
  have p1 : ∀ k, eqP a k ≤ 1 := fun k => by fin_cases k <;> simp [eqP, h.a1.le]
  have q0 : ∀ k, 0 ≤ eqP b k := fun k => by fin_cases k <;> simp [eqP, h.b0.le]
  have q1 : ∀ k, eqP b k ≤ 1 := fun k => by fin_cases k <;> simp [eqP, h.b1.le]
  have w0 : ∀ k j, 0 ≤ wt (eqP a) (eqP b) k j := fun k j => by
    have := p0 k
    have := sub_nonneg.2 (p1 k)
    have := q0 k
    have := sub_nonneg.2 (q1 k)
    fin_cases j <;> simp only [wt] <;> simp <;> positivity
  have w1 : ∀ k, wt (eqP a) (eqP b) k 0 + wt (eqP a) (eqP b) k 1 + wt (eqP a) (eqP b) k 2 +
      wt (eqP a) (eqP b) k 3 = 1 := fun k => by
    simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have w2 : ∀ k, k ≠ 1 → wt (eqP a) (eqP b) k 1 ≤ 0 := fun k hk => by
    fin_cases k <;> simp [wt, eqP] at hk ⊢
  have hl : ∀ {m : Fin 4 → ℝ}, (∀ k, 0 ≤ m k) → (∀ k, m k ≤ 1) →
      ∀ k, |m k| ≤ 1 ∧ |1 - m k| ≤ 1 ∧ |-m k| ≤ 1 ∧ |-(1 - m k)| ≤ 1 := fun m0 m1 k => by
    have := m0 k
    have := m1 k
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  have l0' : ∀ k j, |l0 (eqP b) k j| ≤ 1 := fun k j => by
    obtain ⟨h1, h2, h3, h4⟩ := hl q0 q1 k
    fin_cases j
    exacts [h1, h2, h3, h4]
  have l1' : ∀ k j, |l1 (eqP a) k j| ≤ 1 := fun k j => by
    obtain ⟨h1, h2, h3, h4⟩ := hl p0 p1 k
    fin_cases j
    exacts [h1, h3, h2, h4]
  have k0 := kernel_aux h.d0 h.d1 (dz := dz 0) (dm := dz 3)
    (e := e0 (cX g δ (eqX g δ b)) (eqP a)) (w := wt (eqP a) (eqP b)) (l := l0 (eqP b))
    (κ := cross (cX g δ (eqX g δ b))) (fun k => by
      simp only [e0, wt, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [cross] at c00 c21
      fin_cases k <;> simp [eqP] at c00 c01 c02 c03 c21 ⊢
      · linear_combination c00
      · linear_combination c01 - a * c21
      · linear_combination c02
      · linear_combination c03)
    w0 w1 w2 l0' (fun k hk => by
      fin_cases k
      exacts [c30, (hk rfl).elim, c32, c33])
    (by
      simp only [l0, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination c21) h.sA.ne'
  have k1 := kernel_aux h.d0 h.d1 (dz := dz 1) (dm := dz 2)
    (e := e1 (cY g δ (eqY g δ a)) (eqP b)) (w := wt (eqP a) (eqP b)) (l := l1 (eqP a))
    (κ := cross (cY g δ (eqY g δ a))) (fun k => by
      simp only [e1, wt, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [cross] at c10 c31
      fin_cases k <;> simp [eqP] at c10 c11 c12 c13 c31 ⊢
      · linear_combination c10
      · linear_combination c11 - b * c31
      · linear_combination c12
      · linear_combination c13)
    w0 w1 w2 l1' (fun k hk => by
      fin_cases k
      exacts [c20, (hk rfl).elim, c22, c23])
    (by
      simp only [l1, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination c31) h.sB.ne
  funext i
  fin_cases i
  exacts [k0.2, k1.2, k1.1, k0.1]

/-- For all small `τ > 0` the system of the rest points has a solution near the equilibrium. -/
theorem exists_restSys (h : EqSys g δ a b) {U : Set Z} (hU : U ∈ 𝓝 (zEq g δ a b)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∃ z ∈ U, RestSys g δ τ (z 0) (z 1) (z 2) (z 3) := by
  set Φ : ℝ × Z → ℝ × Z := fun w => (w.1, F g δ w.1 w.2)
  have hΦ : ContDiffAt ℝ 1 Φ (0, zEq g δ a b) := contDiffAt_fst.prodMk (contDiffAt_F h)
  have hs := hΦ.hasStrictFDerivAt (hΦ.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  set L := fderiv ℝ Φ (0, zEq g δ a b)
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dτ, dz⟩ hL
    have h1 : HasDerivAt (fun t : ℝ => Φ ((0, zEq g δ a b) + t • (dτ, dz))) 0 0 := by
      have hline : HasDerivAt (fun t : ℝ => ((0 : ℝ), zEq g δ a b) + t • (dτ, dz)) (dτ, dz) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dτ, dz)).const_add ((0 : ℝ), zEq g δ a b)
      have h2 : HasFDerivAt Φ L (((0 : ℝ), zEq g δ a b) + (0 : ℝ) • (dτ, dz)) := by
        simpa using hs.hasFDerivAt
      have h3 := HasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ => ((0 : ℝ), zEq g δ a b) + t • (dτ, dz)) (0 : ℝ) h2 hline
      rwa [hL] at h3
    have hτ : dτ = 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (0 : ℝ) + t * dτ) 0 0 := h1.fst
      exact (hasDerivAt_affine 0 dτ).unique h2
    subst hτ
    have h2 : HasDerivAt (fun t : ℝ => F g δ (0 + t * 0) (zEq g δ a b + t • dz)) 0 0 := h1.snd
    simp only [mul_zero, add_zero] at h2
    rw [F_kernel h h2]
    rfl
  have hsurj : L.range = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective (f := L.toLinearMap) hinj)
  have hmap := hs.map_nhds_eq_of_surj hsurj
  have hW : {w : ℝ × Z | w.2 ∈ U ∧ NearEq g δ w.2} ∈ 𝓝 ((0 : ℝ), zEq g δ a b) :=
    continuousAt_snd.preimage_mem_nhds (t := {z | z ∈ U ∧ NearEq g δ z})
      (Filter.inter_mem hU (eventually_near h))
  have himg := Filter.image_mem_map (m := Φ) hW
  rw [hmap] at himg
  have hΦ0 : Φ (0, zEq g δ a b) = (0, 0) := by simp only [Φ, F_zEq h]
  rw [hΦ0] at himg
  have hcurve : Tendsto (fun τ : ℝ => (τ, (0 : Z))) (𝓝 0) (𝓝 (0, 0)) :=
    (Continuous.prodMk_left (0 : Z)).tendsto' _ _ rfl
  filter_upwards [(hcurve.mono_left nhdsWithin_le_nhds).eventually_mem himg,
    self_mem_nhdsWithin] with τ hτ hpos
  obtain ⟨⟨τ', z⟩, ⟨h1, h2⟩, he⟩ := hτ
  have e1 : τ' = τ := congrArg Prod.fst he
  have e2 : F g δ τ' z = 0 := congrArg Prod.snd he
  subst e1
  exact ⟨z, h1, restSys_of_F hpos e2 h2⟩

/-! ## Rest points near the equilibrium solve the system -/

theorem continuous_resolvent : Continuous (resolvent (g := g) (δ := δ)) := by
  refine continuous_pi fun s => continuous_pi fun s' => ?_
  obtain ⟨k, rfl⟩ := st_surj s'
  simp only [resolvent, Matrix.sub_apply, Matrix.smul_apply, transitionMatrix_eq, smul_eq_mul]
  fun_prop

theorem continuous_perturbedPayoff (i : (pd g δ).Player) (s : (pd g δ).State) :
    Continuous fun w : ℝ × (pd g δ).StrategyProfile => (pd g δ).perturbedPayoff w.1 w.2 i s := by
  unfold Instance.perturbedPayoff Instance.expectedPayoff Instance.entropyCost
  simp only [sum_profile, profileProb_eq]
  have e : ∀ a, Continuous fun w : ℝ × (pd g δ).StrategyProfile => w.2 i s a := fun a => by
    fun_prop
  refine Continuous.sub (by fun_prop) (continuous_fst.mul (continuous_finsetSum _ fun a _ => ?_))
  exact Real.continuous_mul_log.comp (e a)

/-- The continuation payoffs are continuous in `τ` and the strategy profile together. -/
theorem continuousAt_value (h0 : 0 ≤ δ) (h1 : δ < 1) (τ : ℝ) {θ : (pd g δ).StrategyProfile}
    (hθ : (pd g δ).IsStrategyProfile θ) (i : (pd g δ).Player) (s : (pd g δ).State) :
    ContinuousAt (fun w : ℝ × (pd g δ).StrategyProfile =>
      (pd g δ).continuationValue w.1 w.2 i s) (τ, θ) := by
  have h : (fun w : ℝ × (pd g δ).StrategyProfile => (pd g δ).continuationValue w.1 w.2 i s) =
      fun w => ((resolvent w.2).det)⁻¹ *
        ∑ j, (resolvent w.2).adjugate s j * (pd g δ).perturbedPayoff w.1 w.2 i j := by
    funext w
    change ((resolvent w.2)⁻¹ *ᵥ fun s => (pd g δ).perturbedPayoff w.1 w.2 i s) s = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [h]
  have hR : Continuous fun w : ℝ × (pd g δ).StrategyProfile => resolvent w.2 :=
    continuous_resolvent.comp continuous_snd
  refine (hR.matrix_det.continuousAt.inv₀ (det_ne_zero h0 h1 hθ)).mul ?_
  exact (continuous_finsetSum _ fun j _ =>
    (hR.matrix_adjugate.matrix_elem s j).mul (continuous_perturbedPayoff i j)).continuousAt

/-- The logit in terms of the gain. -/
theorem gain_of_logit {τ a b p : ℝ} (hτ : 0 < τ)
    (h0 : Real.exp (a / τ) / (Real.exp (a / τ) + Real.exp (b / τ)) = p)
    (h1 : Real.exp (b / τ) / (Real.exp (a / τ) + Real.exp (b / τ)) = 1 - p) :
    0 < p ∧ p < 1 ∧ a - b = τ * (Real.log p - Real.log (1 - p)) := by
  have ha := Real.exp_pos (a / τ)
  have hb := Real.exp_pos (b / τ)
  have hs := add_pos ha hb
  have p0 : 0 < p := h0 ▸ div_pos ha hs
  have p1 : 0 < 1 - p := h1 ▸ div_pos hb hs
  refine ⟨p0, by linarith, ?_⟩
  rw [← h1, ← h0, Real.log_div ha.ne' hs.ne', Real.log_div hb.ne' hs.ne', Real.log_exp,
    Real.log_exp]
  field_simp
  ring

/-- A rest point solves the system, with its continuation payoffs. -/
theorem restSys_of_prof (h0 : 0 ≤ δ) (h1 : δ < 1) {τ : ℝ} (hτ : 0 < τ) {p q x y : Fin 4 → ℝ}
    (h : (pd g δ).IsRestPoint τ (prof p q))
    (hx : ∀ k, (pd g δ).continuationValue τ (prof p q) 0 (st k) = x k)
    (hy : ∀ k, (pd g δ).continuationValue τ (prof p q) 1 (st k) = y k) :
    RestSys g δ τ x y p q := by
  obtain ⟨hθ, hf⟩ := (isRestPoint_iff (pd_valid' h0 h1) τ _).1 h
  have B := bellman_prof h0 h1 τ hθ hx hy
  have key : ∀ k, (0 < p k ∧ p k < 1 ∧
      gA (cX g δ x) (q k) = τ * (Real.log (p k) - Real.log (1 - p k))) ∧
      (0 < q k ∧ q k < 1 ∧
        gB (cY g δ y) (p k) = τ * (Real.log (q k) - Real.log (1 - q k))) := by
    intro k
    obtain ⟨e0, e1, e2, e3⟩ := prof_vals (g := g) (δ := δ) p q k
    obtain ⟨G0, G1⟩ := gain_prof hx hy k
    rw [← G0, ← G1]
    have f : ∀ i a, Real.exp ((pd g δ).actionValue τ (prof p q) i (st k) a / τ) /
        (Real.exp ((pd g δ).actionValue τ (prof p q) i (st k) 0 / τ) +
          Real.exp ((pd g δ).actionValue τ (prof p q) i (st k) 1 / τ)) =
            prof (g := g) (δ := δ) p q i (st k) a := fun i a => by
      rw [← sum_action fun a => Real.exp ((pd g δ).actionValue τ (prof p q) i (st k) a / τ)]
      exact congrFun (congrFun (congrFun hf i) (st k)) a
    exact ⟨gain_of_logit hτ ((f 0 0).trans e0) ((f 0 1).trans e1),
      gain_of_logit hτ ((f 1 0).trans e2) ((f 1 1).trans e3)⟩
  exact ⟨fun k => (key k).1.1, fun k => (key k).1.2.1, fun k => (key k).2.1,
    fun k => (key k).2.2.1, fun k => (key k).1.2.2,
    fun k => by linear_combination (B k).1 + p k * (key k).1.2.2,
    fun k => (key k).2.2.2, fun k => by linear_combination (B k).2 + q k * (key k).2.2.2⟩

/-- The unknowns of a strategy profile. -/
def coord (g δ τ : ℝ) (θ : (pd g δ).StrategyProfile) : Z :=
  ![fun k => (pd g δ).continuationValue τ θ 0 (st k),
    fun k => (pd g δ).continuationValue τ θ 1 (st k),
    fun k => θ 0 (st k) 0, fun k => θ 1 (st k) 0]

theorem restSys_coord (h0 : 0 ≤ δ) (h1 : δ < 1) {τ : ℝ} (hτ : 0 < τ)
    {θ : (pd g δ).StrategyProfile} (h : (pd g δ).IsRestPoint τ θ) :
    RestSys g δ τ (coord g δ τ θ 0) (coord g δ τ θ 1) (coord g δ τ θ 2) (coord g δ τ θ 3) := by
  have hp : prof (coord g δ τ θ 2) (coord g δ τ θ 3) = θ := (eq_prof h.1).symm
  have h' : (pd g δ).IsRestPoint τ (prof (coord g δ τ θ 2) (coord g δ τ θ 3)) := by
    rw [hp]; exact h
  refine restSys_of_prof h0 h1 hτ h' (fun k => ?_) fun k => ?_
  · rw [hp]; rfl
  · rw [hp]; rfl

theorem restPoint_eqP_isStrategyProfile (h : EqSys g δ a b) :
    (pd g δ).IsStrategyProfile (prof (eqP a) (eqP b)) := by
  have a0 : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans h.a0
  refine prof_isStrategyProfile (fun k => ?_) (fun k => ?_) (fun k => ?_) fun k => ?_ <;>
    fin_cases k <;> simp [eqP, a0.le, h.a1.le, h.b0.le, h.b1.le]

theorem coord_eq (h : EqSys g δ a b) :
    coord g δ 0 (prof (eqP a) (eqP b)) = zEq g δ a b := by
  funext i k
  obtain ⟨e0, -, e2, -⟩ := prof_vals (g := g) (δ := δ) (eqP a) (eqP b) k
  fin_cases i
  exacts [(h.value k).1, (h.value k).2, e0, e2]

theorem continuousAt_coord (h : EqSys g δ a b) :
    ContinuousAt (fun w : ℝ × (pd g δ).StrategyProfile => coord g δ w.1 w.2)
      (0, prof (eqP a) (eqP b)) := by
  have hθ := restPoint_eqP_isStrategyProfile h
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun k => ?_
  fin_cases i
  · exact continuousAt_value h.d0 h.d1 0 hθ 0 (st k)
  · exact continuousAt_value h.d0 h.d1 0 hθ 1 (st k)
  · exact Continuous.continuousAt
      (f := fun w : ℝ × (pd g δ).StrategyProfile => w.2 0 (st k) 0) (by fun_prop)
  · exact Continuous.continuousAt
      (f := fun w : ℝ × (pd g δ).StrategyProfile => w.2 1 (st k) 0) (by fun_prop)

/-- Every rest point near the equilibrium at a small `τ > 0` solves the system, near the
equilibrium. -/
theorem restSys_of_isRestPoint (h : EqSys g δ a b) {U : Set Z} (hU : U ∈ 𝓝 (zEq g δ a b)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ θ : (pd g δ).StrategyProfile,
      (pd g δ).IsRestPoint τ θ → dist θ (prof (eqP a) (eqP b)) < r →
        ∃ z ∈ U, RestSys g δ τ (z 0) (z 1) (z 2) (z 3) ∧ θ = prof (z 2) (z 3) := by
  have hc := (continuousAt_coord h).preimage_mem_nhds
    (t := U) (by simpa only [coord_eq h] using hU)
  rw [nhds_prod_eq] at hc
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.1 hc
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 hT
  refine ⟨r, hr, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hS, self_mem_nhdsWithin] with τ hτS hτ θ hθ hd
  have hU' : coord g δ τ θ ∈ U := @hST (τ, θ) ⟨hτS, hrT hd⟩
  exact ⟨coord g δ τ θ, hU', restSys_coord h.d0 h.d1 hτ hθ, eq_prof hθ.1⟩

/-- Near the equilibrium in the unknowns, the strategy profile is near the equilibrium. -/
theorem eventually_dist {r : ℝ} (hr : 0 < r) : ∀ᶠ z in 𝓝 (zEq g δ a b),
    dist (prof (g := g) (δ := δ) (z 2) (z 3)) (prof (eqP a) (eqP b)) < r := by
  have hc : Continuous fun z : Z => prof (g := g) (δ := δ) (z 2) (z 3) := by
    refine continuous_pi fun i => continuous_pi fun s => continuous_pi fun a => ?_
    unfold prof
    fin_cases i <;> fin_cases a <;> simp <;> fun_prop
  have hd : Continuous fun z : Z => dist (prof (g := g) (δ := δ) (z 2) (z 3))
      (prof (zEq g δ a b 2) (zEq g δ a b 3)) := hc.dist continuous_const
  have h0 := hd.tendsto (zEq g δ a b)
  rw [dist_self] at h0
  exact h0.eventually_lt_const hr

end LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable
