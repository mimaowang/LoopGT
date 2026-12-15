module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.SbrdConvergenceRepeatedPotentialRefutation.Flow
public import LoopGT.Domains.AlgorithmicCollusion.Claims.SbrdConvergenceRepeatedPotentialRefutation.Source

/-!
# An orbit of the planar system that does not converge to the rest points

The field, with its argument clamped to a square `[0, r]²`, is bounded and Lipschitz, so it has a
global solution from `(3/4, 1/2)`, which stays in `(0, r]²`. If all its cluster points were rest
points, then its coordinates would stay away from `0`, since at a rest point with a zero coordinate
the factor `K` is above `1` and that coordinate grows; so it would converge to `(1/2, 1/2)`, where
the form of `Source` does not decrease.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation

open Set Filter Topology Real
open scoped NNReal

/-- The closed square `[0, r]²`. -/
def box (r : ℝ) : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc 0 r

theorem isCompact_box (r : ℝ) : IsCompact (box r) := isCompact_Icc.prod isCompact_Icc

theorem box_subset_square {r : ℝ} (hr : r < 1) : box r ⊆ square := fun _ h =>
  ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

/-- The clamp of a real number to `[0, r]`. -/
def clamp (r u : ℝ) : ℝ := max 0 (min u r)

theorem clamp_mem {r : ℝ} (hr : 0 ≤ r) (u : ℝ) : clamp r u ∈ Icc 0 r :=
  ⟨le_max_left _ _, max_le hr (min_le_right _ _)⟩

theorem clamp_of_mem {r u : ℝ} (h : u ∈ Icc 0 r) : clamp r u = u := by
  rw [clamp, min_eq_left h.2, max_eq_right h.1]

theorem lipschitz_clamp (r : ℝ) : LipschitzWith 1 (clamp r) :=
  (LipschitzWith.id.min_const r).const_max 0

/-- The field at the clamped argument. -/
def clampF (r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := F (clamp r q.1, clamp r q.2)

theorem lipschitz_clampPair (r : ℝ) :
    LipschitzWith 1 (fun q : ℝ × ℝ => (clamp r q.1, clamp r q.2)) := by
  simpa using ((lipschitz_clamp r).comp LipschitzWith.prod_fst).prodMk
    ((lipschitz_clamp r).comp LipschitzWith.prod_snd)

theorem exists_lipschitz_F {r : ℝ} (hr : r < 1) : ∃ C : ℝ≥0, LipschitzOnWith C F (box r) := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_box r) fun q hq => ?_
  obtain ⟨C, t, ht, h⟩ := (contDiffAt_F (box_subset_square hr hq)).exists_lipschitzOnWith
  exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, h⟩

theorem exists_lipschitz_clampF {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) :
    ∃ C : ℝ≥0, LipschitzWith C (clampF r) := by
  obtain ⟨C, hC⟩ := exists_lipschitz_F hr
  refine ⟨C * 1, lipschitzOnWith_univ.1 ?_⟩
  exact hC.comp (lipschitz_clampPair r).lipschitzOnWith fun q _ =>
    ⟨clamp_mem h0 _, clamp_mem h0 _⟩

theorem exists_bound_clampF {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) :
    ∃ B : ℝ≥0, ∀ q, ‖clampF r q‖ ≤ B := by
  have hc : ContinuousOn F (box r) := fun q hq =>
    (contDiffAt_F (box_subset_square hr hq)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_box r).exists_bound_of_continuousOn hc
  refine ⟨B.toNNReal, fun q => (hB _ ⟨clamp_mem h0 _, clamp_mem h0 _⟩).trans ?_⟩
  exact Real.le_coe_toNNReal B

/-- A bound `r < 1`, above `3/4`, that the field points below. -/
theorem exists_radius : ∃ r : ℝ, 3 / 4 < r ∧ r < 1 ∧ ∀ q ∈ box r, T (K q * r) < r := by
  have hc : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1) := by
    have hg : Continuous gain := by
      have h1 : Continuous fun X : ℝ => (1 + X) / 2 * log ((1 + X) / 2) :=
        Real.continuous_mul_log.comp (by fun_prop : Continuous fun X : ℝ => (1 + X) / 2)
      have h2 : Continuous fun X : ℝ => (1 - X) / 2 * log ((1 - X) / 2) :=
        Real.continuous_mul_log.comp (by fun_prop : Continuous fun X : ℝ => (1 - X) / 2)
      unfold gain ent
      fun_prop
    unfold K
    refine continuousOn_const.add (ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) ?_)
      (by fun_prop))
    rintro q ⟨⟨h1, h2⟩, -⟩
    have : 0 < 1 - 3 / 8 * (q.1 ^ 2 - q.2 ^ 2) := by nlinarith [sq_nonneg q.2]
    exact this.ne'
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  obtain ⟨r, h1, h2⟩ := exists_between (max_lt (T_lt_one M) (by norm_num : (3 / 4 : ℝ) < 1))
  have h3 := (le_max_right _ _).trans_lt h1
  refine ⟨r, h3, h2, fun q hq => ?_⟩
  have hK := hM q ⟨⟨hq.1.1, hq.1.2.trans h2.le⟩, ⟨hq.2.1, hq.2.2.trans h2.le⟩⟩
  rw [Real.norm_eq_abs] at hK
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hK
  have : K q * r ≤ M := by
    calc K q * r ≤ M * r := mul_le_mul_of_nonneg_right (abs_le.1 hK).2 (by linarith)
      _ ≤ M := by nlinarith
  exact (strictMono_T.monotone this).trans_lt ((le_max_left _ _).trans_lt h1)

/-! ## Signs of the field -/

theorem freqK_pos (q : ℝ × ℝ) : 0 < freq (T (K q * q.1)) (T (K q * q.2)) :=
  freq_pos _ (T_sq_lt_one _)

theorem freqK_lt_one (q : ℝ × ℝ) : freq (T (K q * q.1)) (T (K q * q.2)) < 1 :=
  freq_lt_one _ (T_sq_lt_one _)

theorem F_fst_nonpos_iff (q : ℝ × ℝ) : (F q).1 ≤ 0 ↔ T (K q * q.1) ≤ q.1 := by
  have := freqK_pos q
  unfold F
  constructor
  · intro h
    by_contra hc
    have : 0 < freq (T (K q * q.1)) (T (K q * q.2)) / 2 * (T (K q * q.1) - q.1) :=
      mul_pos (by linarith) (by linarith [not_le.1 hc])
    simp only at h
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem F_snd_nonpos_iff (q : ℝ × ℝ) : (F q).2 ≤ 0 ↔ T (K q * q.2) ≤ q.2 := by
  have := freqK_lt_one q
  unfold F
  constructor
  · intro h
    by_contra hc
    have : 0 < (1 - freq (T (K q * q.1)) (T (K q * q.2))) / 6 * (T (K q * q.2) - q.2) :=
      mul_pos (by linarith) (by linarith [not_le.1 hc])
    simp only at h
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem F_fst_neg {q : ℝ × ℝ} (h : T (K q * q.1) < q.1) : (F q).1 < 0 := by
  have := freqK_pos q
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

theorem F_snd_neg {q : ℝ × ℝ} (h : T (K q * q.2) < q.2) : (F q).2 < 0 := by
  have := freqK_lt_one q
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- If the coordinate `x ∈ (0, 1)` does not grow, then `k ≤ 1 + k x`. -/
theorem factor_le {k x : ℝ} (h0 : 0 < x) (h1 : x < 1) (h : T (k * x) ≤ x) : k ≤ 1 + k * x := by
  have h2 := le_one_add_mul_T (k * x)
  rcases le_or_gt 0 (1 + k * x) with hs | hs
  · have : k * x ≤ (1 + k * x) * x := h2.trans (mul_le_mul_of_nonneg_left h hs)
    exact le_of_mul_le_mul_right this h0
  · have hk : k < 0 := by
      by_contra hk
      have := mul_nonneg (not_lt.1 hk) h0.le
      linarith
    nlinarith

/-! ## One-dimensional comparison lemmas -/

/-- A coordinate whose velocity vanishes at `0` stays positive. -/
theorem pos_of_field {X : ℝ → ℝ} {v : ℝ → ℝ → ℝ} {C : ℝ≥0} (hv : ∀ t, LipschitzWith C (v t))
    (h0 : ∀ t, v t 0 = 0) (hX : ∀ t, HasDerivAt X (v t (X t)) t) (hpos : 0 < X 0) (t : ℝ) :
    0 < X t := by
  have hne : ∀ s, X s ≠ 0 := by
    intro s hs
    have : X = fun _ => 0 := ODE_solution_unique_univ (v := v) (s := fun _ => univ) (K := C)
      (t₀ := s) (fun t => (hv t).lipschitzOnWith) (fun t => ⟨hX t, trivial⟩)
      (fun t => ⟨by simpa [h0 t] using hasDerivAt_const t (0 : ℝ), trivial⟩) hs
    rw [this] at hpos
    exact lt_irrefl _ hpos
  by_contra hc
  have hcont : Continuous X := continuous_iff_continuousAt.2 fun t => (hX t).continuousAt
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t, not_lt.1 hc⟩ ⟨0, hpos.le⟩
  exact hne s hs

/-- A coordinate that falls at the level `r` stays below it. -/
theorem le_of_field {X X' : ℝ → ℝ} {r : ℝ} (hX : ∀ t, HasDerivAt X (X' t) t) (h0 : X 0 ≤ r)
    (hr : ∀ t, X t = r → X' t < 0) {t : ℝ} (ht : 0 ≤ t) : X t ≤ r :=
  image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t) (B := fun _ => r) (B' := fun _ => 0)
    (fun s _ => (hX s).continuousAt.continuousWithinAt) (fun s _ => (hX s).hasDerivWithinAt) h0
    (fun s => hasDerivAt_const s r) (fun s _ h => hr s h) (right_mem_Icc.2 ht)

/-- At a time `t > 0` at which a function is at most its past values its derivative is `≤ 0`. -/
theorem deriv_nonpos_of_record {X : ℝ → ℝ} {d t : ℝ} (hX : HasDerivAt X d t) (ht : 0 < t)
    (h : ∀ s ∈ Icc 0 t, X t ≤ X s) : d ≤ 0 := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp : t ∉ Iio t)).1
    (hX.hasDerivWithinAt (s := Iio t))
  refine le_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith [h s ⟨hs.1.le, hs.2.le⟩]) (by linarith [hs.2])

/-! ## The orbit -/

/-- What the proof uses of the orbit: it is a global solution of the clamped field and stays in
`(0, r]²` for `t ≥ 0`. -/
theorem exists_orbit : ∃ r : ℝ, 3 / 4 < r ∧ r < 1 ∧ ∃ x : ℝ → ℝ × ℝ, x 0 = (3 / 4, 1 / 2) ∧
    (∀ t, HasDerivAt x (clampF r (x t)) t) ∧
      ∀ t, 0 ≤ t → 0 < (x t).1 ∧ 0 < (x t).2 ∧ x t ∈ box r := by
  obtain ⟨r, hr, hr1, hT⟩ := exists_radius
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨C, hC⟩ := exists_lipschitz_clampF hr0 hr1
  obtain ⟨B, hB⟩ := exists_bound_clampF hr0 hr1
  obtain ⟨x, h0, hx⟩ := exists_global_solution hC hB (3 / 4, 1 / 2)
  have hx1 : ∀ t, HasDerivAt (fun t => (x t).1) (clampF r (x t)).1 t := fun t =>
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t (hx t)
  have hx2 : ∀ t, HasDerivAt (fun t => (x t).2) (clampF r (x t)).2 t := fun t =>
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t (hx t)
  have hc0 : clamp r 0 = 0 := clamp_of_mem ⟨le_rfl, hr0⟩
  have hcr : clamp r r = r := clamp_of_mem ⟨hr0, le_rfl⟩
  have p1 : ∀ t, 0 < (x t).1 := by
    refine pos_of_field (X := fun t => (x t).1) (v := fun t X => (clampF r (X, (x t).2)).1)
      (C := C) (fun t => ?_) (fun t => ?_) hx1 (by simp [h0])
    · have := LipschitzWith.prod_fst.comp (hC.comp (LipschitzWith.prodMk_right (x t).2))
      simpa [Function.comp_def] using this
    · simp [clampF, F, hc0, T_zero]
  have p2 : ∀ t, 0 < (x t).2 := by
    refine pos_of_field (X := fun t => (x t).2) (v := fun t Z => (clampF r ((x t).1, Z)).2)
      (C := C) (fun t => ?_) (fun t => ?_) hx2 (by simp [h0])
    · have := LipschitzWith.prod_snd.comp (hC.comp (LipschitzWith.prodMk_left (x t).1))
      simpa [Function.comp_def] using this
    · simp [clampF, F, hc0, T_zero]
  have q1 : ∀ t, 0 ≤ t → (x t).1 ≤ r := fun t ht => by
    refine le_of_field hx1 (by rw [h0]; exact hr.le) (fun s hs => ?_) ht
    refine F_fst_neg ?_
    simp only [hs, hcr]
    exact hT _ ⟨⟨hr0, le_rfl⟩, clamp_mem hr0 _⟩
  have q2 : ∀ t, 0 ≤ t → (x t).2 ≤ r := fun t ht => by
    refine le_of_field hx2 (by rw [h0]; norm_num; linarith) (fun s hs => ?_) ht
    refine F_snd_neg ?_
    simp only [hs, hcr]
    exact hT _ ⟨clamp_mem hr0 _, ⟨hr0, le_rfl⟩⟩
  exact ⟨r, hr, hr1, x, h0, hx, fun t ht =>
    ⟨p1 t, p2 t, ⟨⟨(p1 t).le, q1 t ht⟩, ⟨(p2 t).le, q2 t ht⟩⟩⟩⟩

theorem clampF_of_mem {r : ℝ} {q : ℝ × ℝ} (hq : q ∈ box r) : clampF r q = F q := by
  unfold clampF
  rw [clamp_of_mem hq.1, clamp_of_mem hq.2]

/-- The smaller coordinate. -/
def low (q : ℝ × ℝ) : ℝ := min q.1 q.2

theorem continuous_low : Continuous low := continuous_fst.min continuous_snd

/-- The points of the box at which the smaller coordinate may stop growing. -/
def stall (r : ℝ) : Set (ℝ × ℝ) := {q | q ∈ box r ∧ K q ≤ 1 + K q * low q}

theorem isClosed_stall {r : ℝ} (hr : r < 1) : IsClosed (stall r) := by
  have hK : ContinuousOn K (box r) := fun q hq =>
    (contDiffAt_K (box_subset_square hr hq)).continuousAt.continuousWithinAt
  exact (isCompact_box r).isClosed.isClosed_le hK
    (continuousOn_const.add (hK.mul continuous_low.continuousOn))

/-- A cluster point of a map that is eventually in a closed set is in it. -/
theorem cluster_mem {ι : Type*} {l : Filter ι} {u : ι → ℝ × ℝ} {y : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hy : MapClusterPt y l u) (hS : IsClosed S) (h : ∀ᶠ i in l, u i ∈ S) : y ∈ S := by
  have : ClusterPt y (𝓟 S) := ClusterPt.mono hy (le_principal_iff.2 h)
  exact isClosed_iff_clusterPt.1 hS y this

section Orbit

variable {r : ℝ} {x : ℝ → ℝ × ℝ} (hr : 3 / 4 < r) (hr1 : r < 1)
  (hx : ∀ t, HasDerivAt x (clampF r (x t)) t)
  (hbox : ∀ t, 0 ≤ t → 0 < (x t).1 ∧ 0 < (x t).2 ∧ x t ∈ box r)

include hr1 hx hbox in
/-- At a time at which the smaller coordinate is at its lowest so far the orbit is in `stall`. -/
theorem mem_stall_of_record {t : ℝ} (ht : 0 < t) (h : ∀ s ∈ Icc 0 t, low (x t) ≤ low (x s)) :
    x t ∈ stall r := by
  obtain ⟨p1, p2, hb⟩ := hbox t ht.le
  have hd := hx t
  rw [clampF_of_mem hb] at hd
  refine ⟨hb, ?_⟩
  rcases le_total (x t).1 (x t).2 with hle | hle
  · have hl : low (x t) = (x t).1 := min_eq_left hle
    have h1 : HasDerivAt (fun t => (x t).1) (F (x t)).1 t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t hd
    have := deriv_nonpos_of_record h1 ht fun s hs => by
      have := h s hs
      rw [hl] at this
      exact this.trans (min_le_left _ _)
    rw [hl]
    exact factor_le p1 (hb.1.2.trans_lt hr1) ((F_fst_nonpos_iff _).1 this)
  · have hl : low (x t) = (x t).2 := min_eq_right hle
    have h1 : HasDerivAt (fun t => (x t).2) (F (x t)).2 t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t hd
    have := deriv_nonpos_of_record h1 ht fun s hs => by
      have := h s hs
      rw [hl] at this
      exact this.trans (min_le_right _ _)
    rw [hl]
    exact factor_le p2 (hb.2.2.trans_lt hr1) ((F_snd_nonpos_iff _).1 this)

include hr1 hx hbox in
/-- If all cluster points are rest points, the coordinates stay away from `0`. -/
theorem exists_low_bound (hrest : ∀ y, MapClusterPt y atTop x → IsRest y) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, 0 ≤ t → c ≤ low (x t) := by
  by_contra hcon
  push Not at hcon
  have hcont : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hlow : Continuous fun t => low (x t) := continuous_low.comp hcont
  have hmin : ∀ n : ℕ, ∃ t ∈ Icc (0 : ℝ) n, ∀ s ∈ Icc (0 : ℝ) n, low (x t) ≤ low (x s) := fun n =>
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 n.cast_nonneg⟩ hlow.continuousOn
  choose τ hτ hτm using hmin
  have hlowpos : ∀ t, 0 ≤ t → 0 < low (x t) := fun t ht =>
    lt_min (hbox t ht).1 (hbox t ht).2.1
  have hsmall : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, low (x (τ n)) < c := by
    intro c hc
    obtain ⟨t, ht, htc⟩ := hcon c hc
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
    exact (hτm n t ⟨ht, (Nat.le_ceil t).trans (by exact_mod_cast hn)⟩).trans_lt htc
  have htend : Tendsto τ atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    have hN := hsmall (low (x (τ ⌈N⌉₊))) (hlowpos _ (hτ _).1)
    filter_upwards [hN] with n hn
    by_contra hc
    have := hτm ⌈N⌉₊ (τ n) ⟨(hτ n).1, (not_le.1 hc).le.trans (Nat.le_ceil N)⟩
    linarith
  obtain ⟨y, -, hy⟩ := (isCompact_box r).exists_mapClusterPt (f := atTop) (u := fun n => x (τ n))
    (tendsto_principal.2 (Eventually.of_forall fun n => (hbox _ (hτ n).1).2.2))
  have hyx : MapClusterPt y atTop x := hy.of_comp htend
  have hstall : y ∈ stall r := by
    refine cluster_mem hy (isClosed_stall hr1) ?_
    filter_upwards [htend.eventually_gt_atTop 0] with n hn
    exact mem_stall_of_record hr1 hx hbox hn fun s hs =>
      hτm n s ⟨hs.1, hs.2.trans (hτ n).2⟩
  have hzero : low y ≤ 0 := by
    refine le_of_forall_pos_le_add fun c hc => ?_
    have : y ∈ {q | low q ≤ c} := cluster_mem hy (isClosed_le continuous_low continuous_const)
      ((hsmall c hc).mono fun n hn => hn.le)
    simpa using this
  have hl0 : low y = 0 := le_antisymm hzero (le_min hstall.1.1.1 hstall.1.2.1)
  have h1 := (hrest y hyx).one_lt_K hstall.1.1.1 hstall.1.2.1
  have h2 := hstall.2
  rw [hl0] at h2
  linarith

include hr hr1 hx hbox in
/-- The orbit from `(3/4, 1/2)` has a cluster point that is not a rest point. -/
theorem exists_cluster_not_rest (h0 : x 0 = (3 / 4, 1 / 2)) :
    ∃ y, MapClusterPt y atTop x ∧ ¬ IsRest y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc, hlow⟩ := exists_low_bound hr1 hx hbox hcon
  have hlim : Tendsto x atTop (𝓝 mid) := by
    refine (isCompact_box r).tendsto_nhds_of_unique_mapClusterPt
      ((eventually_ge_atTop 0).mono fun t ht => (hbox t ht).2.2) fun y _ hy => ?_
    have : y ∈ {q | c ≤ low q} := cluster_mem hy (isClosed_le continuous_const continuous_low)
      ((eventually_ge_atTop 0).mono fun t ht => hlow t ht)
    have hcy : c ≤ low y := this
    exact (hcon y hy).eq_half (hc.trans_le (hcy.trans (min_le_left _ _)))
      (hc.trans_le (hcy.trans (min_le_right _ _)))
  let V : ℝ → ℝ := fun t => 3 * ((x t).1 - 1 / 2) ^ 2 -
    10 * (((x t).1 - 1 / 2) * ((x t).2 - 1 / 2)) + 9 * ((x t).2 - 1 / 2) ^ 2
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((hlim.eventually eventually_form_nonneg).and
    (eventually_ge_atTop 0))
  have hV : ∀ t, S ≤ t → HasDerivAt V
      (2 * ((3 * ((x t).1 - 1 / 2) - 5 * ((x t).2 - 1 / 2)) * (F (x t)).1 +
        (-5 * ((x t).1 - 1 / 2) + 9 * ((x t).2 - 1 / 2)) * (F (x t)).2)) t := by
    intro t ht
    have hd := hx t
    rw [clampF_of_mem (hbox t (hS t ht).2).2.2] at hd
    have h1 : HasDerivAt (fun t => (x t).1 - 1 / 2) (F (x t)).1 t :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t hd).sub_const _
    have h2 : HasDerivAt (fun t => (x t).2 - 1 / 2) (F (x t)).2 t :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t hd).sub_const _
    refine ((((h1.pow 2).const_mul 3).sub ((h1.mul h2).const_mul 10)).add
      ((h2.pow 2).const_mul 9)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hmono : MonotoneOn V (Ici S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici S)
      (fun t ht => (hV t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hV t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht' : S ≤ t := interior_subset ht
    rw [(hV t ht').deriv]
    linarith [(hS t ht').1]
  have hVlim : Tendsto V atTop (𝓝 0) := by
    have hc : Continuous fun q : ℝ × ℝ => 3 * (q.1 - 1 / 2) ^ 2 -
        10 * ((q.1 - 1 / 2) * (q.2 - 1 / 2)) + 9 * (q.2 - 1 / 2) ^ 2 := by fun_prop
    have := (hc.tendsto mid).comp hlim
    simpa [mid, Function.comp_def, V] using this
  have hVS : V S ≤ 0 := ge_of_tendsto hVlim ((eventually_ge_atTop S).mono fun t ht =>
    hmono self_mem_Ici ht ht)
  have hxS : x S = mid := by
    have e2 : (x S).2 - 1 / 2 = 0 := by
      have : ((x S).2 - 1 / 2) ^ 2 ≤ 0 := by
        simp only [V] at hVS
        nlinarith [sq_nonneg (3 * ((x S).1 - 1 / 2) - 5 * ((x S).2 - 1 / 2))]
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    have e1 : (x S).1 - 1 / 2 = 0 := by
      have : ((x S).1 - 1 / 2) ^ 2 ≤ 0 := by
        simp only [V, e2] at hVS
        nlinarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    exact Prod.ext (sub_eq_zero.1 e1) (sub_eq_zero.1 e2)
  obtain ⟨C, hC⟩ := exists_lipschitz_clampF (by linarith : (0 : ℝ) ≤ r) hr1
  have hmid : clampF r mid = 0 := by
    rw [clampF_of_mem, F_mid]
    constructor <;> constructor <;> norm_num [mid] <;> linarith
  have : x = fun _ => mid := ODE_solution_unique_univ (v := fun _ => clampF r)
    (s := fun _ => univ) (K := C) (t₀ := S) (fun t => hC.lipschitzOnWith)
    (fun t => ⟨hx t, trivial⟩)
    (fun t => ⟨by simpa [hmid] using hasDerivAt_const t mid, trivial⟩) hxS
  rw [this] at h0
  have := congrArg Prod.fst h0
  norm_num [mid] at this

end Orbit

/-- **The planar orbit.** A solution of the planar field in `[0, 1)²` on `[0, ∞)` with a cluster
point in `[0, 1)²` that is not a rest point. -/
theorem exists_planar_orbit : ∃ x : ℝ → ℝ × ℝ,
    (∀ t, 0 ≤ t → (x t).1 ∈ Ico 0 1 ∧ (x t).2 ∈ Ico 0 1 ∧ HasDerivAt x (F (x t)) t) ∧
      ∃ y : ℝ × ℝ, y.1 ∈ Ico 0 1 ∧ y.2 ∈ Ico 0 1 ∧ MapClusterPt y atTop x ∧ ¬ IsRest y := by
  obtain ⟨r, hr, hr1, x, h0, hx, hbox⟩ := exists_orbit
  obtain ⟨y, hy, hny⟩ := exists_cluster_not_rest hr hr1 hx hbox h0
  have hyb : y ∈ box r := cluster_mem hy (isCompact_box r).isClosed
    ((eventually_ge_atTop 0).mono fun t ht => (hbox t ht).2.2)
  refine ⟨x, fun t ht => ?_, y, ⟨hyb.1.1, hyb.1.2.trans_lt hr1⟩,
    ⟨hyb.2.1, hyb.2.2.trans_lt hr1⟩, hy, hny⟩
  have hb := (hbox t ht).2.2
  refine ⟨⟨hb.1.1, hb.1.2.trans_lt hr1⟩, ⟨hb.2.1, hb.2.2.trans_lt hr1⟩, ?_⟩
  rw [← clampF_of_mem hb]
  exact hx t

end LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation
