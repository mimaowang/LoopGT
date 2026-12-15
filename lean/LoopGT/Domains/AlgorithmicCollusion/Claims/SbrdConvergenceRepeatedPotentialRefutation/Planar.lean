module

public import Mathlib

/-!
# The planar system: definitions and elementary facts

The (SBRD) of the counterexample, restricted to an invariant plane, is the system `F` below in the
coordinates `(X, Z) ∈ [0, 1)²`. `T` is the hyperbolic tangent, written with one exponential.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation

open Set Filter Topology Real

/-- The hyperbolic tangent. -/
def T (u : ℝ) : ℝ := 1 - 2 / (exp (2 * u) + 1)

/-- The entropy of the mixed action `((1 + X) / 2, (1 - X) / 2)`. -/
def ent (X : ℝ) : ℝ := -((1 + X) / 2 * log ((1 + X) / 2) + (1 - X) / 2 * log ((1 - X) / 2))

/-- The perturbed stage payoff, up to a constant, when the coordinate is `X`. -/
def gain (X : ℝ) : ℝ := (4 + log 3 / 4) * X ^ 2 + ent X / 2

/-- The common incentive factor. -/
def K (q : ℝ × ℝ) : ℝ :=
  log 3 + (1 - 3 / 8 * (q.1 ^ 2 - q.2 ^ 2))⁻¹ * ((gain q.1 - gain q.2) / 2)

/-- The probability of a unanimous profile when the coordinate is `x`. -/
def pu (x : ℝ) : ℝ := (1 + 3 * x ^ 2) / 4

/-- The long-run frequency of the unanimous states. -/
def freq (b c : ℝ) : ℝ := pu c / (1 - pu b + pu c)

/-- The planar field. -/
def F (q : ℝ × ℝ) : ℝ × ℝ :=
  (freq (T (K q * q.1)) (T (K q * q.2)) / 2 * (T (K q * q.1) - q.1),
    (1 - freq (T (K q * q.1)) (T (K q * q.2))) / 6 * (T (K q * q.2) - q.2))

/-! ## The function `T` -/

theorem hasDerivAt_T (u : ℝ) : HasDerivAt T (1 - T u ^ 2) u := by
  have hpos : exp (2 * u) + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun u : ℝ => exp (2 * u) + 1) (exp (2 * u) * 2) u := by
    simpa using (((hasDerivAt_id u).const_mul 2).exp.add_const 1)
  have h3 : HasDerivAt T (-((0 * (exp (2 * u) + 1) - 2 * (exp (2 * u) * 2)) /
      (exp (2 * u) + 1) ^ 2)) u :=
    ((hasDerivAt_const u (2 : ℝ)).div h1 hpos).const_sub 1
  convert h3 using 1
  unfold T
  field_simp
  ring

theorem T_zero : T 0 = 0 := by norm_num [T]

theorem T_lt_one (u : ℝ) : T u < 1 := by
  have : 0 < 2 / (exp (2 * u) + 1) := by positivity
  unfold T; linarith

theorem neg_one_lt_T (u : ℝ) : -1 < T u := by
  have : 2 / (exp (2 * u) + 1) < 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [exp_pos (2 * u)]
  unfold T; linarith

theorem T_sq_lt_one (u : ℝ) : T u ^ 2 < 1 := by
  nlinarith [T_lt_one u, neg_one_lt_T u]

theorem continuous_T : Continuous T :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_T u).continuousAt

theorem strictMono_T : StrictMono T :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_T u).deriv]; linarith [T_sq_lt_one u]

theorem T_pos {u : ℝ} (hu : 0 < u) : 0 < T u := T_zero ▸ strictMono_T hu

theorem T_nonpos {u : ℝ} (hu : u ≤ 0) : T u ≤ 0 := T_zero ▸ strictMono_T.monotone hu

/-- `T u < u` for `u > 0`. -/
theorem T_lt_self {u : ℝ} (hu : 0 < u) : T u < u := by
  have hm : StrictMonoOn (fun u => u - T u) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_id.sub continuous_T).continuousOn fun x hx => ?_
    have hx' : 0 < x := by simpa using hx
    have hd : HasDerivAt (fun u => u - T u) (1 - (1 - T x ^ 2)) x :=
      (hasDerivAt_id x).sub (hasDerivAt_T x)
    rw [hd.deriv]
    have := T_pos hx'
    nlinarith
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hu.le) hu
  simp only [T_zero] at this
  linarith

/-- `u ≤ (1 + u) T u`, from `1 + 2 u ≤ exp (2 u)`. -/
theorem le_one_add_mul_T (u : ℝ) : u ≤ (1 + u) * T u := by
  have h := add_one_le_exp (2 * u)
  have hpos : 0 < exp (2 * u) + 1 := by positivity
  have : (1 + u) * T u - u = (exp (2 * u) - 1 - 2 * u) / (exp (2 * u) + 1) := by
    unfold T; field_simp; ring
  have h2 : 0 ≤ (exp (2 * u) - 1 - 2 * u) / (exp (2 * u) + 1) :=
    div_nonneg (by linarith) hpos.le
  linarith

theorem strictConcaveOn_T : StrictConcaveOn ℝ (Ici 0) T := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) continuous_T.continuousOn ?_
  intro x hx y hy hxy
  rw [interior_Ici] at hx hy
  rw [(hasDerivAt_T x).deriv, (hasDerivAt_T y).deriv]
  have h1 := T_pos (mem_Ioi.1 hx)
  have h2 := strictMono_T hxy
  nlinarith

theorem no_two_fixed {k X Z : ℝ} (hX : 0 < X) (hXZ : X < Z) (h1 : T (k * X) = X)
    (h2 : T (k * Z) = Z) : False := by
  have hk : 0 < k := by
    by_contra hk
    have := T_nonpos (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hk) hX.le)
    linarith
  have hZ := hX.trans hXZ
  have hr : X / Z < 1 := (div_lt_one hZ).2 hXZ
  have h := strictConcaveOn_T.2 (mem_Ici.2 (mul_pos hk hZ).le) (mem_Ici.2 le_rfl)
    (mul_pos hk hZ).ne' (div_pos hX hZ) (sub_pos.2 hr) (by ring)
  have e : X / Z * (k * Z) = k * X := by field_simp
  simp only [smul_eq_mul, T_zero, mul_zero, add_zero, e, h1, h2] at h
  rw [div_mul_cancel₀ _ hZ.ne'] at h
  exact lt_irrefl _ h

/-- For a fixed factor, `T (k x) = x` has at most one positive solution. -/
theorem fixed_unique {k X Z : ℝ} (hX : 0 < X) (hZ : 0 < Z) (h1 : T (k * X) = X)
    (h2 : T (k * Z) = Z) : X = Z := by
  rcases lt_trichotomy X Z with h | h | h
  · exact (no_two_fixed hX h h1 h2).elim
  · exact h
  · exact (no_two_fixed hZ h h2 h1).elim

theorem T_half : T (log 3 * (1 / 2)) = 1 / 2 := by
  have : 2 * (log 3 * (1 / 2)) = log 3 := by ring
  rw [T, this, exp_log (by norm_num)]
  norm_num

/-! ## The frequency and the factor `K` -/

theorem pu_lt_one {x : ℝ} (hx : x ^ 2 < 1) : pu x < 1 := by unfold pu; linarith

theorem pu_pos (x : ℝ) : 0 < pu x := by unfold pu; positivity

theorem freq_pos {b : ℝ} (c : ℝ) (hb : b ^ 2 < 1) : 0 < freq b c :=
  div_pos (pu_pos c) (by linarith [pu_lt_one hb, pu_pos c])

theorem freq_lt_one {b : ℝ} (c : ℝ) (hb : b ^ 2 < 1) : freq b c < 1 := by
  rw [freq, div_lt_one] <;> linarith [pu_lt_one hb, pu_pos c]

theorem K_diag (X : ℝ) : K (X, X) = log 3 := by simp [K]

theorem one_lt_log_three : 1 < log 3 := by linarith [log_three_gt_d9]

/-- The rest points of the planar field. -/
def IsRest (q : ℝ × ℝ) : Prop := T (K q * q.1) = q.1 ∧ T (K q * q.2) = q.2

/-- The only rest point with two positive coordinates is `(1/2, 1/2)`. -/
theorem IsRest.eq_half {q : ℝ × ℝ} (h : IsRest q) (h1 : 0 < q.1) (h2 : 0 < q.2) :
    q = (1 / 2, 1 / 2) := by
  obtain ⟨X, Z⟩ := q
  simp only [IsRest] at h h1 h2
  obtain rfl : X = Z := fixed_unique h1 h2 h.1 h.2
  rw [K_diag] at h
  have := fixed_unique h1 (by norm_num) h.1 T_half
  rw [this]

theorem one_lt_of_fixed {k X : ℝ} (hX : 0 < X) (h : T (k * X) = X) : 1 < k := by
  have hk : 0 < k * X := by
    by_contra hk
    have := T_nonpos (not_lt.1 hk)
    linarith
  have := T_lt_self hk
  rw [h] at this
  exact (lt_mul_iff_one_lt_left hX).1 this

/-- At a rest point of the closed quadrant the factor is above `1`. -/
theorem IsRest.one_lt_K {q : ℝ × ℝ} (h : IsRest q) (h1 : 0 ≤ q.1) (h2 : 0 ≤ q.2) : 1 < K q := by
  rcases h1.eq_or_lt with h1 | h1
  · rcases h2.eq_or_lt with h2 | h2
    · have : q = (0, 0) := Prod.ext h1.symm h2.symm
      rw [this, K_diag]; exact one_lt_log_three
    · exact one_lt_of_fixed h2 h.2
  · exact one_lt_of_fixed h1 h.1

/-! ## Regularity -/

/-- The open square on which the field is smooth. -/
def square : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-1) 1

theorem den_pos {q : ℝ × ℝ} (hq : q ∈ square) : 0 < 1 - 3 / 8 * (q.1 ^ 2 - q.2 ^ 2) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := hq
  nlinarith [sq_nonneg q.2]

theorem contDiffAt_T (u : ℝ) : ContDiffAt ℝ 1 T u := by
  unfold T
  have : exp (2 * u) + 1 ≠ 0 := by positivity
  fun_prop (disch := assumption)

theorem contDiffAt_gain {X : ℝ} (h1 : -1 < X) (h2 : X < 1) : ContDiffAt ℝ 1 gain X := by
  unfold gain ent
  have e1 : (1 + X) / 2 ≠ 0 := by linarith
  have e2 : (1 - X) / 2 ≠ 0 := by linarith
  fun_prop (disch := assumption)

theorem contDiffAt_K {q : ℝ × ℝ} (hq : q ∈ square) : ContDiffAt ℝ 1 K q := by
  have hd := (den_pos hq).ne'
  have g1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => gain q.1) q :=
    (contDiffAt_gain hq.1.1 hq.1.2).comp q contDiffAt_fst
  have g2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => gain q.2) q :=
    (contDiffAt_gain hq.2.1 hq.2.2).comp q contDiffAt_snd
  unfold K
  refine contDiffAt_const.add (ContDiffAt.mul (ContDiffAt.inv (by fun_prop) hd) ?_)
  exact (g1.sub g2).div_const 2

theorem contDiffAt_T1 {q : ℝ × ℝ} (hq : q ∈ square) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => T (K q * q.1)) q :=
  (contDiffAt_T _).comp q ((contDiffAt_K hq).mul contDiffAt_fst)

theorem contDiffAt_T2 {q : ℝ × ℝ} (hq : q ∈ square) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => T (K q * q.2)) q :=
  (contDiffAt_T _).comp q ((contDiffAt_K hq).mul contDiffAt_snd)

theorem contDiffAt_freq {q : ℝ × ℝ} (hq : q ∈ square) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => freq (T (K q * q.1)) (T (K q * q.2))) q := by
  have h1 := contDiffAt_T1 hq
  have h2 := contDiffAt_T2 hq
  unfold freq pu
  refine ContDiffAt.div (by fun_prop) (by fun_prop) ?_
  have := pu_lt_one (T_sq_lt_one (K q * q.1))
  have := pu_pos (T (K q * q.2))
  unfold pu at *
  linarith

theorem contDiffAt_F {q : ℝ × ℝ} (hq : q ∈ square) : ContDiffAt ℝ 1 F q := by
  have h1 := contDiffAt_T1 hq
  have h2 := contDiffAt_T2 hq
  have h3 := contDiffAt_freq hq
  unfold F
  exact ContDiffAt.prodMk (by fun_prop) (by fun_prop)

end LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation
