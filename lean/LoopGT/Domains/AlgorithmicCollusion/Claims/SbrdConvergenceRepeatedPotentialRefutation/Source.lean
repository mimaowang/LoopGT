module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.SbrdConvergenceRepeatedPotentialRefutation.Planar

/-!
# The interior rest point is a source

The derivative of the planar field at `(1/2, 1/2)`, and the quadratic form
`3 u² - 10 u v + 9 v²` in the distances `u = X - 1/2`, `v = Z - 1/2`, which does not decrease along
the field near that point.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation

open Set Filter Topology Real ContinuousLinearMap

/-- The interior rest point. -/
def mid : ℝ × ℝ := (1 / 2, 1 / 2)

theorem mid_mem : mid ∈ square := by
  simp only [mid, square, mem_prod, mem_Ioo]; norm_num

theorem K_mid : K mid = log 3 := K_diag _

/-- The product rule at a zero of one factor needs only continuity of the other. -/
theorem hasFDerivAt_mul_of_zero {w u : ℝ × ℝ → ℝ} {u' : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w p) (hu : HasFDerivAt u u' p) (h0 : u p = 0) :
    HasFDerivAt (fun q => w q * u q) (w p • u') p := by
  have h := hw.hasFDerivAt.mul hu
  rw [h0, zero_smul, add_zero] at h
  exact h

theorem hasDerivAt_gain_half : HasDerivAt gain 4 (1 / 2) := by
  have hl : HasDerivAt (fun X : ℝ => (1 + X) / 2) (1 / 2) (1 / 2) :=
    ((hasDerivAt_id _).const_add 1).div_const 2
  have hr : HasDerivAt (fun X : ℝ => (1 - X) / 2) (-1 / 2) (1 / 2) :=
    ((hasDerivAt_id _).const_sub 1).div_const 2
  have hl' := hl.mul (hl.log (by norm_num))
  have hr' := hr.mul (hr.log (by norm_num))
  have hs : HasDerivAt (fun X : ℝ => X ^ 2) (2 * (1 / 2)) (1 / 2) := by
    simpa using hasDerivAt_pow 2 (1 / 2 : ℝ)
  have h := (hs.const_mul (4 + log 3 / 4)).add ((hl'.add hr').neg.div_const 2)
  have e1 : log ((1 + 1 / 2) / 2) = log 3 - log 4 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  have e2 : log ((1 - 1 / 2) / 2) = -log 4 := by
    rw [← log_inv]; norm_num
  refine HasDerivAt.congr_deriv (f := gain) h ?_
  rw [e1, e2]
  ring

theorem hasFDerivAt_K_mid : HasFDerivAt K ((2 : ℝ) • (fst ℝ ℝ ℝ - snd ℝ ℝ ℝ)) mid := by
  have g1 : HasFDerivAt (fun q : ℝ × ℝ => gain q.1) ((4 : ℝ) • fst ℝ ℝ ℝ) mid :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.fst) mid hasDerivAt_gain_half hasFDerivAt_fst
  have g2 : HasFDerivAt (fun q : ℝ × ℝ => gain q.2) ((4 : ℝ) • snd ℝ ℝ ℝ) mid :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.snd) mid hasDerivAt_gain_half hasFDerivAt_snd
  have hn := (g1.sub g2).mul_const (1 / 2 : ℝ)
  have hw : DifferentiableAt ℝ (fun q : ℝ × ℝ => (1 - 3 / 8 * (q.1 ^ 2 - q.2 ^ 2))⁻¹) mid := by
    have := (den_pos mid_mem).ne'
    fun_prop (disch := assumption)
  have h := (hasFDerivAt_mul_of_zero hw hn (by simp [mid])).const_add (log 3)
  have e : K = fun q : ℝ × ℝ =>
      log 3 + (1 - 3 / 8 * (q.1 ^ 2 - q.2 ^ 2))⁻¹ * ((gain q.1 - gain q.2) * (1 / 2)) := by
    funext q; unfold K; ring
  rw [e]
  refine h.congr_fderiv ?_
  ext <;> simp [mid] <;> norm_num

theorem hasFDerivAt_gap1 : HasFDerivAt (fun q : ℝ × ℝ => T (K q * q.1) - q.1)
    ((3 / 4 * log 3 - 1 / 4) • fst ℝ ℝ ℝ - (3 / 4 : ℝ) • snd ℝ ℝ ℝ) mid := by
  have h := hasFDerivAt_K_mid.mul (hasFDerivAt_fst (p := mid))
  have hT := hasDerivAt_T (K mid * mid.1)
  have h2 := (HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ => K q * q.1) mid hT h).sub
    (hasFDerivAt_fst (p := mid))
  refine HasFDerivAt.congr_fderiv h2 ?_
  have e : T (K mid * mid.1) = 1 / 2 := by rw [K_mid]; exact T_half
  rw [e, K_mid]
  ext <;> simp [mid] <;> ring

theorem hasFDerivAt_gap2 : HasFDerivAt (fun q : ℝ × ℝ => T (K q * q.2) - q.2)
    ((3 / 4 : ℝ) • fst ℝ ℝ ℝ + (3 / 4 * log 3 - 7 / 4) • snd ℝ ℝ ℝ) mid := by
  have h := hasFDerivAt_K_mid.mul (hasFDerivAt_snd (p := mid))
  have hT := hasDerivAt_T (K mid * mid.2)
  have h2 := (HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ => K q * q.2) mid hT h).sub
    (hasFDerivAt_snd (p := mid))
  refine HasFDerivAt.congr_fderiv h2 ?_
  have e : T (K mid * mid.2) = 1 / 2 := by rw [K_mid]; exact T_half
  rw [e, K_mid]
  ext <;> simp [mid] <;> ring

theorem freq_mid : freq (T (K mid * mid.1)) (T (K mid * mid.2)) = 7 / 16 := by
  have e1 : T (K mid * mid.1) = 1 / 2 := by rw [K_mid]; exact T_half
  have e2 : T (K mid * mid.2) = 1 / 2 := by rw [K_mid]; exact T_half
  rw [e1, e2, freq, pu]; norm_num

theorem isRest_mid : IsRest mid := by
  constructor <;> rw [K_mid] <;> exact T_half

theorem F_mid : F mid = 0 := by
  have h := isRest_mid
  unfold F
  rw [h.1, h.2]
  simp

theorem hasFDerivAt_F1 : HasFDerivAt (fun q => (F q).1)
    ((7 / 32 : ℝ) • ((3 / 4 * log 3 - 1 / 4) • fst ℝ ℝ ℝ - (3 / 4 : ℝ) • snd ℝ ℝ ℝ)) mid := by
  have hw : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => freq (T (K q * q.1)) (T (K q * q.2)) / 2) mid := by
    have := (contDiffAt_freq mid_mem).differentiableAt (by norm_num)
    fun_prop
  have h := hasFDerivAt_mul_of_zero hw hasFDerivAt_gap1 (sub_eq_zero.2 isRest_mid.1)
  rw [freq_mid] at h
  norm_num at h ⊢
  exact h

theorem hasFDerivAt_F2 : HasFDerivAt (fun q => (F q).2)
    ((3 / 32 : ℝ) • ((3 / 4 : ℝ) • fst ℝ ℝ ℝ + (3 / 4 * log 3 - 7 / 4) • snd ℝ ℝ ℝ)) mid := by
  have hw : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => (1 - freq (T (K q * q.1)) (T (K q * q.2))) / 6) mid := by
    have := (contDiffAt_freq mid_mem).differentiableAt (by norm_num)
    fun_prop
  have h := hasFDerivAt_mul_of_zero hw hasFDerivAt_gap2 (sub_eq_zero.2 isRest_mid.2)
  rw [freq_mid] at h
  norm_num at h ⊢
  exact h

/-- The quadratic inequality behind the source, with errors. -/
theorem quad_nonneg {u v n e₁ e₂ l : ℝ} (hl : 1.0986122885 < l) (hl' : l < 1.0986122888)
    (hn : 0 ≤ n) (hu : |u| ≤ n) (hv : |v| ≤ n) (hn2 : n ^ 2 ≤ u ^ 2 + v ^ 2)
    (h1 : |e₁| ≤ 1 / 20000 * n) (h2 : |e₂| ≤ 1 / 20000 * n) :
    0 ≤ (3 * u - 5 * v) * (7 / 32 * ((3 / 4 * l - 1 / 4) * u - 3 / 4 * v) + e₁) +
      (-5 * u + 9 * v) * (3 / 32 * (3 / 4 * u + (3 / 4 * l - 7 / 4) * v) + e₂) := by
  have b1 : |(3 * u - 5 * v) * e₁| ≤ 8 * n * (1 / 20000 * n) := by
    rw [abs_mul]
    refine mul_le_mul ?_ h1 (abs_nonneg _) (by linarith)
    rw [abs_le] at hu hv ⊢; constructor <;> linarith
  have b2 : |(-5 * u + 9 * v) * e₂| ≤ 14 * n * (1 / 20000 * n) := by
    rw [abs_mul]
    refine mul_le_mul ?_ h2 (abs_nonneg _) (by linarith)
    rw [abs_le] at hu hv ⊢; constructor <;> linarith
  have main : 1 / 500 * (u ^ 2 + v ^ 2) ≤
      (3 * u - 5 * v) * (7 / 32 * ((3 / 4 * l - 1 / 4) * u - 3 / 4 * v)) +
      (-5 * u + 9 * v) * (3 / 32 * (3 / 4 * u + (3 / 4 * l - 7 / 4) * v)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hl.le) (sq_nonneg (u - v)),
      mul_nonneg (sub_nonneg.2 hl'.le) (sq_nonneg (u - v)),
      mul_nonneg (sub_nonneg.2 hl.le) (sq_nonneg u), mul_nonneg (sub_nonneg.2 hl.le) (sq_nonneg v),
      mul_nonneg (sub_nonneg.2 hl'.le) (sq_nonneg u),
      mul_nonneg (sub_nonneg.2 hl'.le) (sq_nonneg v),
      sq_nonneg (u - 11 / 10 * v), sq_nonneg (u - v), sq_nonneg u, sq_nonneg v]
  have c1 := (abs_le.1 b1).1
  have c2 := (abs_le.1 b2).1
  nlinarith

/-- Near `(1/2, 1/2)` the form `3 u² - 10 u v + 9 v²` does not decrease along the field. -/
theorem eventually_form_nonneg : ∀ᶠ q in 𝓝 mid,
    0 ≤ (3 * (q.1 - 1 / 2) - 5 * (q.2 - 1 / 2)) * (F q).1 +
      (-5 * (q.1 - 1 / 2) + 9 * (q.2 - 1 / 2)) * (F q).2 := by
  have h1 := hasFDerivAt_F1.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 20000)
  have h2 := hasFDerivAt_F2.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 20000)
  filter_upwards [h1, h2] with q h1 h2
  have e1 : (F mid).1 = 0 := by rw [F_mid]; rfl
  have e2 : (F mid).2 = 0 := by rw [F_mid]; rfl
  rw [e1, Real.norm_eq_abs] at h1
  rw [e2, Real.norm_eq_abs] at h2
  have hu : |q.1 - 1 / 2| ≤ ‖q - mid‖ := norm_fst_le (q - mid)
  have hv : |q.2 - 1 / 2| ≤ ‖q - mid‖ := norm_snd_le (q - mid)
  have hn2 : ‖q - mid‖ ^ 2 ≤ (q.1 - 1 / 2) ^ 2 + (q.2 - 1 / 2) ^ 2 := by
    have : ‖q - mid‖ = max |q.1 - 1 / 2| |q.2 - 1 / 2| := rfl
    rw [this]
    rcases max_choice |q.1 - 1 / 2| |q.2 - 1 / 2| with h | h <;> rw [h, sq_abs] <;>
      nlinarith [sq_nonneg (q.1 - 1 / 2), sq_nonneg (q.2 - 1 / 2)]
  have key := quad_nonneg log_three_gt_d9 log_three_lt_d9 (norm_nonneg _) hu hv hn2 h1 h2
  have a1 : ((7 / 32 : ℝ) • ((3 / 4 * log 3 - 1 / 4) • fst ℝ ℝ ℝ - (3 / 4 : ℝ) • snd ℝ ℝ ℝ))
      (q - mid) =
      7 / 32 * ((3 / 4 * log 3 - 1 / 4) * (q.1 - 1 / 2) - 3 / 4 * (q.2 - 1 / 2)) := rfl
  have a2 : ((3 / 32 : ℝ) • ((3 / 4 : ℝ) • fst ℝ ℝ ℝ + (3 / 4 * log 3 - 7 / 4) • snd ℝ ℝ ℝ))
      (q - mid) =
      3 / 32 * (3 / 4 * (q.1 - 1 / 2) + (3 / 4 * log 3 - 7 / 4) * (q.2 - 1 / 2)) := rfl
  rw [a1, a2] at key
  refine key.trans_eq ?_
  ring

end LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation
