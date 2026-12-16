module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PureEquilibriaSbrdStable.Regular

/-!
# Claim `pure_equilibria_sbrd_stable`: linear stability

At a rest point `B̃ - θ` vanishes, so the derivative of (SBRD) there is `Γ(s)` times that of
`B̃ - θ`: the weights need only be continuous (`tendsto_weight`). By the contraction estimate the
derivative `E` of `B̃` has norm at most `1/2` on the tangent space, for the supremum norm. For an
eigenvalue `x + i y` with the eigenvector `u + i w`, look at the entry where `u² + w²` is largest,
as in the proof of Gershgorin's theorem: it gives `x ≤ -Γ(s) / 2`, whatever the sizes of the
weights.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable

open LoopGT.AlgorithmicCollusion Instance Matrix Filter Topology
open LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable
open LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable (IsLinearlyStable)

variable {G : Instance}

/-! ## The weight of (SBRD) -/

theorem weight_isStationary (hG : G.Valid) (τ : ℝ) (θ : G.StrategyProfile) :
    G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) (sbrdWeight G τ θ) := by
  have h := (stationary_smoothedBestResponse hG τ θ).1.exists
  unfold sbrdWeight
  rw [dite_eq_left h]
  exact h.choose_spec

theorem weight_pos (hG : G.Valid) (τ : ℝ) (θ : G.StrategyProfile) (s : G.State) :
    0 < sbrdWeight G τ θ s :=
  (stationary_smoothedBestResponse hG τ θ).2 _ (weight_isStationary hG τ θ) s

/-- The weight of (SBRD) is continuous in the smoothed best response. -/
theorem tendsto_weight (hG : G.Valid) {α : Type*} {l : Filter α} {τ : ℝ}
    {f : α → G.StrategyProfile} {θ : G.StrategyProfile}
    (h : Tendsto (fun t => G.smoothedBestResponse τ (f t)) l (𝓝 (G.smoothedBestResponse τ θ))) :
    Tendsto (fun t => sbrdWeight G τ (f t)) l (𝓝 (sbrdWeight G τ θ)) := by
  have hK : IsCompact (stdSimplex ℝ G.State) := isCompact_stdSimplex ℝ G.State
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun t => ⟨(weight_isStationary hG τ (f t)).1,
      (weight_isStationary hG τ (f t)).2.1⟩) ?_
  intro Γ hΓ hcl
  obtain ⟨U, hU, hUΓ⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  refine (stationary_smoothedBestResponse hG τ θ).1.unique
    ⟨hΓ.1, hΓ.2, ?_⟩ (weight_isStationary hG τ θ)
  funext s'
  have hc : ∀ s, Tendsto (fun t => sbrdWeight G τ (f t) s) U (𝓝 (Γ s)) := fun s =>
    (tendsto_pi_nhds.1 hUΓ) s
  have hP : ∀ s, Tendsto (fun t => G.transitionMatrix (G.smoothedBestResponse τ (f t)) s s') U
      (𝓝 (G.transitionMatrix (G.smoothedBestResponse τ θ) s s')) := fun s =>
    (differentiableAt_transitionMatrix (G.smoothedBestResponse τ θ) s s').continuousAt.tendsto.comp
      (h.mono_left hU)
  have hl : Tendsto (fun t => ∑ s, sbrdWeight G τ (f t) s *
      G.transitionMatrix (G.smoothedBestResponse τ (f t)) s s') U
      (𝓝 (∑ s, Γ s * G.transitionMatrix (G.smoothedBestResponse τ θ) s s')) :=
    tendsto_finsetSum _ fun s _ => (hc s).mul (hP s)
  have heq : ∀ t, ∑ s, sbrdWeight G τ (f t) s *
      G.transitionMatrix (G.smoothedBestResponse τ (f t)) s s' = sbrdWeight G τ (f t) s' :=
    fun t => congrFun (weight_isStationary hG τ (f t)).2.2 s'
  simp only [heq] at hl
  exact tendsto_nhds_unique hl (hc s')

/-! ## Derivatives -/

/-- The product of a function that is continuous at a point with one that is differentiable and
zero there is differentiable. -/
theorem hasFDerivAt_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c h : E → ℝ} {h' : E →L[ℝ] ℝ} {x : E} (hc : ContinuousAt c x) (hh : HasFDerivAt h h' x)
    (h0 : h x = 0) : HasFDerivAt (fun y => c y * h y) (c x • h') x := by
  have e1 : HasFDerivAt (fun y => c x * h y) (c x • h') x := hh.const_mul (c x)
  have hO : h =O[𝓝 x] fun y => y - x := by simpa [h0] using hh.isBigO_sub
  have ho : (fun y => c y - c x) =o[𝓝 x] fun _ => (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa using hc.tendsto.sub_const (c x)
  have e2 : HasFDerivAt (fun y => (c y - c x) * h y) (0 : E →L[ℝ] ℝ) x := by
    rw [hasFDerivAt_iff_isLittleO]
    refine ((ho.mul_isBigO hO.norm_right).congr (fun y => ?_) fun y => one_mul _).of_norm_right
    simp [h0]
  have e := e1.fun_add e2
  rw [add_zero] at e
  exact e.congr_of_eventuallyEq (Eventually.of_forall fun y => by ring)

/-- At an interior strategy profile the smoothed best response is differentiable. -/
theorem differentiableAt_best (hG : G.Valid) (τ : ℝ) {θ : G.StrategyProfile}
    (hθ : G.IsStrategyProfile θ) (hpos : ∀ i s a, 0 < θ i s a) :
    DifferentiableAt ℝ (G.smoothedBestResponse τ) θ := by
  have hne := hG.nonempty_action
  have hE : ∀ i s, DifferentiableAt ℝ
      (fun q : G.StrategyProfile => G.entropyCost τ (q i s)) θ := fun i s => by
    unfold entropyCost
    exact (DifferentiableAt.fun_sum fun a _ => (differentiableAt_entry θ i s a).fun_mul
      ((differentiableAt_entry θ i s a).log (hpos i s a).ne')).const_mul τ
  refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun s => differentiableAt_pi.2
    fun a => ?_
  have hx : ∀ a, DifferentiableAt ℝ
      (fun q : G.StrategyProfile => Real.exp (core G τ q i s a / τ)) θ := fun a => by
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_core hG hθ hE i s a).mul_const _).exp
  have e : (fun q : G.StrategyProfile => G.smoothedBestResponse τ q i s a) =
      fun q => Real.exp (core G τ q i s a / τ) * (∑ b, Real.exp (core G τ q i s b / τ))⁻¹ := by
    funext q
    rw [best_eq_logit_core, logit, div_eq_mul_inv]
  rw [e]
  exact (hx a).fun_mul ((DifferentiableAt.fun_sum fun b _ => hx b).fun_inv
    (logit_sum_pos τ (core G τ θ i s)).ne')

/-- The derivative of the smoothed best response at an interior point of contraction has norm at
most `k` on the tangent space. -/
theorem ContractsNear.norm_deriv_le {θ p : G.StrategyProfile} {r k τ η : ℝ}
    (h : ContractsNear G θ r k τ η) (k0 : 0 ≤ k) (hp : G.IsStrategyProfile p) (hd : dist p θ < r)
    (hη : ∀ i s a, η ≤ p i s a) {E : G.StrategyProfile →L[ℝ] G.StrategyProfile}
    (hE : HasFDerivAt (G.smoothedBestResponse τ) E p) {v : G.StrategyProfile}
    (hv : v ∈ tangentSpace G) : ‖E v‖ ≤ k * ‖v‖ := by
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hE' : HasFDerivAt (G.smoothedBestResponse τ) E (p + (0 : ℝ) • v) := by simpa using hE
  have hg := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => p + t • v) (0 : ℝ) hE' hline
  refine HasDerivAt.le_of_lip' hg (by positivity) ?_
  have hc : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    have := hline.continuousAt.tendsto
    rwa [zero_smul, add_zero] at this
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), dist (p + t • v) θ < r :=
    hc.eventually ((continuous_id.dist continuous_const).continuousAt.eventually_lt
      continuousAt_const hd)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i s a, 0 < (p + t • v) i s a := by
    refine eventually_all.2 fun i => eventually_all.2 fun s => eventually_all.2 fun a => ?_
    exact hc.eventually (ContinuousAt.eventually_lt continuousAt_const
      (differentiableAt_entry p i s a).continuousAt (h.eta_pos.trans_le (hη i s a)))
  filter_upwards [h1, h2] with t ht1 ht2
  have hq : G.IsStrategyProfile (p + t • v) := fun i s => by
    refine ⟨fun a => (ht2 i s a).le, ?_⟩
    have e : ∀ a, (p + t • v) i s a = p i s a + t * v i s a := fun a => rfl
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [(hp i s).2, hv i s, mul_zero, add_zero]
  have := h.lip p (p + t • v) hp hq hd ht1 hη
  rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul] at this
  simp only [Function.comp_apply, zero_smul, add_zero, sub_zero]
  linarith

/-- An eigenvalue of `D (E - 1)`, with `D` a positive diagonal and `E` of norm at most `1/2`, has a
negative real part. -/
theorem eigenvalue_neg {Γ : G.State → ℝ} (hΓ : ∀ s, 0 < Γ s)
    {E : G.StrategyProfile →L[ℝ] G.StrategyProfile}
    (hE : ∀ v ∈ tangentSpace G, ‖E v‖ ≤ 1 / 2 * ‖v‖) {x y : ℝ} {u w : G.StrategyProfile}
    (hu : u ∈ tangentSpace G) (hw : w ∈ tangentSpace G) (hne : u ≠ 0 ∨ w ≠ 0)
    (h1 : ∀ i s a, Γ s * (E u i s a - u i s a) = x * u i s a - y * w i s a)
    (h2 : ∀ i s a, Γ s * (E w i s a - w i s a) = y * u i s a + x * w i s a) : x < 0 := by
  classical
  set f : G.Player × G.State × G.Action → ℝ :=
    fun j => u j.1 j.2.1 j.2.2 ^ 2 + w j.1 j.2.1 j.2.2 ^ 2 with hf
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < f j := by
    by_contra hc
    push Not at hc
    have hz : ∀ i s a, u i s a = 0 ∧ w i s a = 0 := fun i s a => by
      have := hc (i, s, a)
      simp only [hf] at this
      constructor <;> nlinarith [sq_nonneg (u i s a), sq_nonneg (w i s a)]
    rcases hne with h | h
    · exact h (funext fun i => funext fun s => funext fun a => (hz i s a).1)
    · exact h (funext fun i => funext fun s => funext fun a => (hz i s a).2)
  obtain ⟨⟨i, s, a⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ f ⟨j₀, Finset.mem_univ _⟩
  set R := f (i, s, a) with hR
  have R0 : 0 < R := hj₀.trans_le (hmax j₀ (Finset.mem_univ _))
  have hRe : R = u i s a ^ 2 + w i s a ^ 2 := rfl
  set z : G.StrategyProfile := u i s a • u + w i s a • w with hz
  have hzT : z ∈ tangentSpace G := fun i' s' => by
    have e : ∀ b, z i' s' b = u i s a * u i' s' b + w i s a * w i' s' b := fun b => rfl
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hu i' s', hw i' s']
    ring
  have hzn : ‖z‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg R0.le).2 fun i' => (pi_norm_le_iff_of_nonneg R0.le).2 fun s' =>
      (pi_norm_le_iff_of_nonneg R0.le).2 fun b => ?_
    have e : z i' s' b = u i s a * u i' s' b + w i s a * w i' s' b := rfl
    have hb : u i' s' b ^ 2 + w i' s' b ^ 2 ≤ R := hmax (i', s', b) (Finset.mem_univ _)
    rw [e, Real.norm_eq_abs, abs_le]
    constructor <;>
      nlinarith [sq_nonneg (u i s a - u i' s' b), sq_nonneg (w i s a - w i' s' b),
        sq_nonneg (u i s a + u i' s' b), sq_nonneg (w i s a + w i' s' b)]
  have hEz : E z i s a = u i s a * E u i s a + w i s a * E w i s a := by
    rw [hz, map_add, map_smul, map_smul]
    rfl
  have hbound : E z i s a ≤ 1 / 2 * R := by
    have n1 : |E z i s a| ≤ ‖E z‖ :=
      (norm_le_pi_norm (E z i s) a).trans ((norm_le_pi_norm (E z i) s).trans (norm_le_pi_norm _ i))
    have := hE z hzT
    linarith [le_abs_self (E z i s a)]
  have key : x * R = Γ s * (E z i s a - R) := by
    rw [hEz, hRe]
    linear_combination -(u i s a) * h1 i s a - w i s a * h2 i s a
  have : Γ s * (E z i s a - R) < 0 := mul_neg_of_pos_of_neg (hΓ s) (by linarith)
  rw [← key] at this
  exact (neg_iff_pos_of_mul_neg this).2 R0

/-- The rest point is linearly stable. -/
theorem ContractsNear.isLinearlyStable (hG : G.Valid) {θ p : G.StrategyProfile} {r k τ η : ℝ}
    (h : ContractsNear G θ r k τ η) (k0 : 0 ≤ k) (hk : k ≤ 1 / 2) (hp : G.IsRestPoint τ p)
    (hd : dist p θ < r) (hη : ∀ i s a, η ≤ p i s a) : IsLinearlyStable G τ p := by
  obtain ⟨hp1, hfix⟩ := (isRestPoint_iff hG τ p).1 hp
  have hB := differentiableAt_best hG τ hp1 fun i s a => h.eta_pos.trans_le (hη i s a)
  set E := fderiv ℝ (G.smoothedBestResponse τ) p with hE
  have hBE : HasFDerivAt (G.smoothedBestResponse τ) E p := hB.hasFDerivAt
  have hcont : ∀ s, ContinuousAt (fun q => sbrdWeight G τ q s) p := fun s =>
    tendsto_pi_nhds.1 (tendsto_weight (f := fun q => q) hG hB.continuousAt.tendsto) s
  have hD : ∀ i s a, HasFDerivAt
      (fun q : G.StrategyProfile => G.smoothedBestResponse τ q i s a - q i s a)
      ((entryL G i s a).comp E - entryL G i s a) p := fun i s a =>
    ((entryL G i s a).hasFDerivAt.comp p hBE).fun_sub (entryL G i s a).hasFDerivAt
  set L : G.StrategyProfile →L[ℝ] G.StrategyProfile :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun s =>
      ContinuousLinearMap.pi fun a =>
        sbrdWeight G τ p s • ((entryL G i s a).comp E - entryL G i s a) with hL
  have hLv : ∀ v i s a, L v i s a = sbrdWeight G τ p s * (E v i s a - v i s a) :=
    fun v i s a => rfl
  refine ⟨L, HasFDerivAt.hasFDerivWithinAt ?_, fun x y u hu w hw hne h1 h2 => ?_⟩
  · refine hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun s => hasFDerivAt_pi.2 fun a => ?_
    exact hasFDerivAt_mul_of_eq_zero (hcont s) (hD i s a) (by rw [hfix, sub_self])
  · refine eigenvalue_neg (weight_pos hG τ p) (E := E) (y := y) (fun v hv => ?_) hu hw hne
      (fun i s a => ?_) fun i s a => ?_
    · exact (h.norm_deriv_le k0 hp1 hd hη hBE hv).trans
        (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
    · rw [← hLv, h1]; rfl
    · rw [← hLv, h2]; rfl

end LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable
