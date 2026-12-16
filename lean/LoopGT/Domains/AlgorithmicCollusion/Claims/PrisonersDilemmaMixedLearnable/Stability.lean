module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PrisonersDilemmaMixedLearnable.RestPoint

/-!
# Claim `prisoners_dilemma_mixed_learnable`: the rest points are linearly stable

At a rest point `B̃ - θ` vanishes, so the derivative of (SBRD) there is `Γ(s)` times that of
`B̃ - θ`. By the envelope argument (`gain_deriv`) the gain of each player moves only with the mix of
the other. Near the equilibrium the two main terms have opposite signs, and a weighted quadratic
form of the Jacobian is negative definite (`quad_neg`): every eigenvalue has a negative real part.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable

open LoopGT.AlgorithmicCollusion Instance Matrix Filter Topology
open LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

variable {g δ a b : ℝ}

namespace Stability

/-! ## The weight of (SBRD) -/

theorem weight_isStationary (h0 : 0 ≤ δ) (h1 : δ < 1) (τ : ℝ) (θ : (pd g δ).StrategyProfile) :
    (pd g δ).IsStationaryDist ((pd g δ).transitionMatrix ((pd g δ).smoothedBestResponse τ θ))
      (sbrdWeight (pd g δ) τ θ) := by
  have h := (stationary_smoothedBestResponse (pd_valid' (g := g) h0 h1) τ θ).1.exists
  unfold sbrdWeight
  rw [dite_eq_left h]
  exact h.choose_spec

theorem weight_pos (h0 : 0 ≤ δ) (h1 : δ < 1) (τ : ℝ) (θ : (pd g δ).StrategyProfile)
    (s : (pd g δ).State) : 0 < sbrdWeight (pd g δ) τ θ s :=
  (stationary_smoothedBestResponse (pd_valid' (g := g) h0 h1) τ θ).2 _
    (weight_isStationary h0 h1 τ θ) s

/-- The weight of (SBRD) is continuous in the smoothed best response. -/
theorem tendsto_weight (h0 : 0 ≤ δ) (h1 : δ < 1) {α : Type*} {l : Filter α} {τ : ℝ}
    {f : α → (pd g δ).StrategyProfile} {θ : (pd g δ).StrategyProfile}
    (h : ∀ i s a, Tendsto (fun t => (pd g δ).smoothedBestResponse τ (f t) i s a) l
      (𝓝 ((pd g δ).smoothedBestResponse τ θ i s a))) :
    Tendsto (fun t => sbrdWeight (pd g δ) τ (f t)) l (𝓝 (sbrdWeight (pd g δ) τ θ)) := by
  have hK : IsCompact (stdSimplex ℝ (pd g δ).State) := isCompact_stdSimplex ℝ (pd g δ).State
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun t => ⟨(weight_isStationary h0 h1 τ (f t)).1,
      (weight_isStationary h0 h1 τ (f t)).2.1⟩) ?_
  intro Γ hΓ hcl
  obtain ⟨U, hU, hUΓ⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  refine (stationary_smoothedBestResponse (pd_valid' (g := g) h0 h1) τ θ).1.unique
    ⟨hΓ.1, hΓ.2, ?_⟩ (weight_isStationary h0 h1 τ θ)
  funext s'
  obtain ⟨k, rfl⟩ := st_surj s'
  have hc : ∀ s, Tendsto (fun t => sbrdWeight (pd g δ) τ (f t) s) U (𝓝 (Γ s)) := fun s =>
    (tendsto_pi_nhds.1 hUΓ) s
  have hl : Tendsto (fun t => ∑ s, sbrdWeight (pd g δ) τ (f t) s *
      (pd g δ).transitionMatrix ((pd g δ).smoothedBestResponse τ (f t)) s (st k)) U
      (𝓝 (∑ s, Γ s *
        (pd g δ).transitionMatrix ((pd g δ).smoothedBestResponse τ θ) s (st k))) := by
    refine tendsto_finsetSum _ fun s _ => (hc s).mul ?_
    simp only [transitionMatrix_eq]
    exact ((h 0 s _).mono_left hU).mul ((h 1 s _).mono_left hU)
  have heq : ∀ t, ∑ s, sbrdWeight (pd g δ) τ (f t) s *
      (pd g δ).transitionMatrix ((pd g δ).smoothedBestResponse τ (f t)) s (st k) =
        sbrdWeight (pd g δ) τ (f t) (st k) := fun t =>
    congrFun (weight_isStationary h0 h1 τ (f t)).2.2 (st k)
  simp only [heq] at hl
  exact tendsto_nhds_unique hl (hc (st k))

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

/-- The smoothed best response in terms of the gain. -/
theorem best_eq {τ : ℝ} (hτ : 0 < τ) (θ : (pd g δ).StrategyProfile) (i : Fin 2) (k : Fin 4) :
    (pd g δ).smoothedBestResponse τ θ i (st k) 0 = (1 + Real.exp (-(gain τ θ i k / τ)))⁻¹ := by
  unfold Instance.smoothedBestResponse gain
  rw [sum_action]
  have h : Real.exp (-(((pd g δ).actionValue τ θ i (st k) 0 -
      (pd g δ).actionValue τ θ i (st k) 1) / τ)) =
      Real.exp ((pd g δ).actionValue τ θ i (st k) 1 / τ) /
        Real.exp ((pd g δ).actionValue τ θ i (st k) 0 / τ) := by
    rw [← Real.exp_sub]
    congr 1
    field_simp
    ring
  rw [h]
  have h0 := Real.exp_pos ((pd g δ).actionValue τ θ i (st k) 0 / τ)
  have h1 := Real.exp_pos ((pd g δ).actionValue τ θ i (st k) 1 / τ)
  field_simp

theorem hasDerivAt_logistic {f : ℝ → ℝ} {f' τ P : ℝ} (hf : HasDerivAt f f' 0)
    (hP : (1 + Real.exp (-(f 0 / τ)))⁻¹ = P) :
    HasDerivAt (fun t => (1 + Real.exp (-(f t / τ)))⁻¹) (P * (1 - P) / τ * f') 0 := by
  have hpos : 0 < 1 + Real.exp (-(f 0 / τ)) := by positivity
  have h := ((hf.div_const τ).fun_neg.exp.const_add 1).fun_inv hpos.ne'
  refine h.congr_deriv ?_
  rw [← hP]
  field_simp
  ring

section Rest

variable {τ : ℝ} {x y p q : Fin 4 → ℝ}

theorem prof_pos (h : RestSys g δ τ x y p q) (i : (pd g δ).Player) (s : (pd g δ).State)
    (a : (pd g δ).Action) : 0 < prof (g := g) (δ := δ) p q i s a := by
  obtain ⟨k, rfl⟩ := st_surj s
  obtain ⟨e0, e1, e2, e3⟩ := prof_vals (g := g) (δ := δ) p q k
  fin_cases i <;> fin_cases a
  · exact (h.p0 k).trans_eq e0.symm
  · exact (sub_pos.2 (h.p1 k)).trans_eq e1.symm
  · exact (h.q0 k).trans_eq e2.symm
  · exact (sub_pos.2 (h.q1 k)).trans_eq e3.symm

theorem differentiableAt_entropy (h : RestSys g δ τ x y p q) (i : (pd g δ).Player)
    (s : (pd g δ).State) :
    DifferentiableAt ℝ (fun θ : (pd g δ).StrategyProfile => (pd g δ).entropyCost τ (θ i s))
      (prof p q) := by
  unfold Instance.entropyCost
  simp only [sum_action]
  have e := fun a => (differentiable_entry i s a).differentiableAt
    (x := prof (g := g) (δ := δ) p q)
  exact (((e 0).fun_mul ((e 0).log (prof_pos h i s 0).ne')).fun_add
    ((e 1).fun_mul ((e 1).log (prof_pos h i s 1).ne'))).const_mul τ

/-- The smoothed best response is differentiable at a rest point. -/
theorem differentiableAt_best (h0 : 0 ≤ δ) (h1 : δ < 1) (h : RestSys g δ τ x y p q)
    (i : (pd g δ).Player) (s : (pd g δ).State) (a : (pd g δ).Action) :
    DifferentiableAt ℝ
      (fun θ : (pd g δ).StrategyProfile => (pd g δ).smoothedBestResponse τ θ i s a)
      (prof p q) := by
  have hV := differentiableAt_value (det_ne_zero h0 h1 h.isStrategyProfile)
    (differentiableAt_entropy h)
  have e := fun i s a => (differentiable_entry i s a).differentiableAt
    (x := prof (g := g) (δ := δ) p q)
  have hA : ∀ a, DifferentiableAt ℝ
      (fun θ : (pd g δ).StrategyProfile => (pd g δ).actionValue τ θ i s a) (prof p q) := by
    intro a
    have hc : ∀ k, DifferentiableAt ℝ (fun θ : (pd g δ).StrategyProfile =>
        payk g i k + δ * (pd g δ).continuationValue τ θ i (st k)) (prof p q) := fun k =>
      ((hV i (st k)).const_mul δ).const_add _
    have hent := differentiableAt_entropy h i s
    fin_cases i
    · refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.fun_sub ?_ hent)
        (Eventually.of_forall fun θ => actionValue_zero τ θ s a)
      unfold mix
      exact (((e 1 s 0).fun_mul (hc 0)).fun_add ((e 1 s 1).fun_mul (hc 1))).const_mul _ |>.fun_add
        ((((e 1 s 0).fun_mul (hc 2)).fun_add ((e 1 s 1).fun_mul (hc 3))).const_mul _)
    · refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.fun_sub ?_ hent)
        (Eventually.of_forall fun θ => actionValue_one τ θ s a)
      unfold mix
      exact ((e 0 s 0).fun_mul (((hc 0).const_mul _).fun_add ((hc 1).const_mul _))).fun_add
        ((e 0 s 1).fun_mul (((hc 2).const_mul _).fun_add ((hc 3).const_mul _)))
  unfold Instance.smoothedBestResponse
  simp only [sum_action, div_eq_mul_inv]
  have hx := fun a => ((hA a).mul_const τ⁻¹).exp
  exact (hx a).fun_mul (((hx 0).fun_add (hx 1)).fun_inv (by positivity))

/-- The Jacobian of (SBRD) at a rest point exists, and in coordinates it is given by the derivative
`dg` of the gain. -/
theorem exists_jacobian (h0 : 0 ≤ δ) (h1 : δ < 1) (h : RestSys g δ τ x y p q) (hτ : 0 < τ) :
    ∃ L : (pd g δ).StrategyProfile →L[ℝ] (pd g δ).StrategyProfile,
      HasFDerivAt (sbrdVectorField (pd g δ) τ) L (prof p q) ∧
        ∀ (v : (pd g δ).StrategyProfile) (dg : Fin 2 → Fin 4 → ℝ),
          (∀ i k, HasDerivAt (fun t : ℝ => gain τ (prof p q + t • v) i k) (dg i k) 0) →
            ∀ (i : Fin 2) (k : Fin 4),
              L v i (st k) 0 = sbrdWeight (pd g δ) τ (prof p q) (st k) * (-v i (st k) 0 +
                prof (g := g) (δ := δ) p q i (st k) 0 *
                  (1 - prof (g := g) (δ := δ) p q i (st k) 0) / τ * dg i k) := by
  have hfix := ((isRestPoint_iff (pd_valid' (g := g) h0 h1) τ _).1 (h.isRestPoint h0 h1 hτ)).2
  set θ := prof (g := g) (δ := δ) p q with hθ
  have hB := differentiableAt_best h0 h1 h
  rw [← hθ] at hB
  have hcont : ∀ s, ContinuousAt (fun θ' => sbrdWeight (pd g δ) τ θ' s) θ := fun s =>
    tendsto_pi_nhds.1 (tendsto_weight (f := fun θ' => θ') h0 h1
      fun i s a => (hB i s a).continuousAt.tendsto) s
  have hD : ∀ i s a, HasFDerivAt
      (fun θ' : (pd g δ).StrategyProfile => (pd g δ).smoothedBestResponse τ θ' i s a - θ' i s a)
      (fderiv ℝ (fun θ' : (pd g δ).StrategyProfile =>
        (pd g δ).smoothedBestResponse τ θ' i s a - θ' i s a) θ) θ := fun i s a =>
    ((hB i s a).fun_sub (differentiable_entry i s a).differentiableAt).hasFDerivAt
  refine ⟨ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun s =>
    ContinuousLinearMap.pi fun a => sbrdWeight (pd g δ) τ θ s •
      fderiv ℝ (fun θ' : (pd g δ).StrategyProfile =>
        (pd g δ).smoothedBestResponse τ θ' i s a - θ' i s a) θ, ?_, ?_⟩
  · refine hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun s => hasFDerivAt_pi.2 fun a => ?_
    exact hasFDerivAt_mul_of_eq_zero (hcont s) (hD i s a) (by rw [hfix, sub_self])
  · intro v dg hg i k
    have hline : HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    have hD' := hD i (st k) 0
    have hD'' : HasFDerivAt (fun θ' : (pd g δ).StrategyProfile =>
        (pd g δ).smoothedBestResponse τ θ' i (st k) 0 - θ' i (st k) 0)
        (fderiv ℝ (fun θ' : (pd g δ).StrategyProfile =>
          (pd g δ).smoothedBestResponse τ θ' i (st k) 0 - θ' i (st k) 0) θ)
        (θ + (0 : ℝ) • v) := by
      simpa using hD'
    have d1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => θ + t • v) (0 : ℝ) hD'' hline
    have d2 : HasDerivAt
        (fun t : ℝ => (pd g δ).smoothedBestResponse τ (θ + t • v) i (st k) 0)
        (θ i (st k) 0 * (1 - θ i (st k) 0) / τ * dg i k) 0 := by
      simp only [best_eq hτ]
      refine hasDerivAt_logistic (hg i k) ?_
      rw [← best_eq hτ]
      simp only [zero_smul, add_zero]
      rw [hfix]
    have e := d1.unique (d2.fun_sub (hasDerivAt_line θ v i (st k) 0))
    refine (congrArg (fun t => sbrdWeight (pd g δ) τ θ (st k) * t) e).trans ?_
    ring

/-- The derivatives of the gains at a rest point along a tangent direction. -/
theorem rest_gain_deriv (h0 : 0 ≤ δ) (h1 : δ < 1) (h : RestSys g δ τ x y p q)
    {v : (pd g δ).StrategyProfile} (hv : v ∈ tangentSpace (pd g δ)) :
    ∃ dx dy : Fin 4 → ℝ,
      (∀ k, dx k = v 1 (st k) 0 * e0 (cX g δ x) p k + δ * dot (wt p q k) dx) ∧
      (∀ k, dy k = v 0 (st k) 0 * e1 (cY g δ y) q k + δ * dot (wt p q k) dy) ∧
      (∀ k, HasDerivAt (fun t : ℝ => gain τ (prof p q + t • v) 0 k)
        (v 1 (st k) 0 * cross (cX g δ x) + δ * dot (l0 q k) dx) 0) ∧
      (∀ k, HasDerivAt (fun t : ℝ => gain τ (prof p q + t • v) 1 k)
        (v 0 (st k) 0 * cross (cY g δ y) + δ * dot (l1 p k) dy) 0) := by
  set θ := prof (g := g) (δ := δ) p q with hθ
  have hv1 : ∀ i s, v i s 1 = -v i s 0 := fun i s => by
    have := hv i s
    rw [sum_action] at this
    linarith
  have hE' : ∀ i s, HasDerivAt (fun t : ℝ => (pd g δ).entropyCost τ ((θ + t • v) i s))
      (τ * (v i s 0 * (Real.log (θ i s 0) - Real.log (θ i s 1)))) 0 := by
    intro i s
    unfold Instance.entropyCost
    simp only [sum_action]
    have l := fun a => hasDerivAt_line θ v i s a
    have hpos : ∀ a, θ i s a ≠ 0 := fun a => (prof_pos h i s a).ne'
    have hne : ∀ a, (θ + (0 : ℝ) • v) i s a ≠ 0 := fun a => by simpa using hpos a
    have := (((l 0).fun_mul ((l 0).log (hne 0))).fun_add
      ((l 1).fun_mul ((l 1).log (hne 1)))).const_mul τ
    refine this.congr_deriv ?_
    simp only [zero_smul, add_zero, hv1]
    have z0 := hpos 0
    have z1 := hpos 1
    field_simp
    ring
  refine gain_deriv h0 h1 h.isStrategyProfile (fun k => (h.value h0 h1 k).1)
    (fun k => (h.value h0 h1 k).2) (differentiableAt_entropy h) hv hE' (fun k => ?_) fun k => ?_
  · obtain ⟨c0, c1, -, -⟩ := prof_vals (g := g) (δ := δ) p q k
    rw [hθ, c0, c1, h.hp k]
    ring
  · obtain ⟨-, -, c2, c3⟩ := prof_vals (g := g) (δ := δ) p q k
    rw [hθ, c2, c3, h.hq k]
    ring

end Rest

/-! ## Near the equilibrium -/

/-- The conditions on the unknowns near the equilibrium, with constants `c`, `m`, `E`, `S`, under
which the rest points are linearly stable. -/
structure Near (g δ c m E S : ℝ) (z : Z) : Prop where
  a0 : c < gA (cX g δ (z 0)) (z 3 0)
  a2 : gA (cX g δ (z 0)) (z 3 2) < -c
  a3 : gA (cX g δ (z 0)) (z 3 3) < -c
  b0 : c < gB (cY g δ (z 1)) (z 2 0)
  b2 : gB (cY g δ (z 1)) (z 2 2) < -c
  b3 : gB (cY g δ (z 1)) (z 2 3) < -c
  x01 : |cX g δ (z 0) 0 - cX g δ (z 0) 1| < E
  x23 : |cX g δ (z 0) 2 - cX g δ (z 0) 3| < E
  xc : |cross (cX g δ (z 0))| < E
  y02 : |cY g δ (z 1) 0 - cY g δ (z 1) 2| < E
  y13 : |cY g δ (z 1) 1 - cY g δ (z 1) 3| < E
  yc : |cross (cY g δ (z 1))| < E
  s0 : slope0 g δ (z 0) (z 2) (z 3) < S
  s1 : -S < slope1 g δ (z 1) (z 2) (z 3)
  r0 : m < slope0 g δ (z 0) (z 2) (z 3) * (z 2 1 * (1 - z 2 1))
  r1 : m < -slope1 g δ (z 1) (z 2) (z 3) * (z 3 1 * (1 - z 3 1))

/-- The conditions `Near` hold near the equilibrium for suitable constants. -/
theorem exists_near (h : EqSys g δ a b) : ∃ c m E S : ℝ, 0 < c ∧ 0 < m ∧ 0 ≤ E ∧
    ∀ᶠ z in 𝓝 (zEq g δ a b), Near g δ c m E S z := by
  have e : ∀ i k, Continuous fun z : Z => z i k := fun i k => by fun_prop
  have cx : ∀ j, Continuous fun z : Z => cX g δ (z 0) j := fun j => by
    fin_cases j <;> simp [cX] <;> fun_prop
  have cy : ∀ j, Continuous fun z : Z => cY g δ (z 1) j := fun j => by
    fin_cases j <;> simp [cY] <;> fun_prop
  have cA : ∀ k, Continuous fun z : Z => gA (cX g δ (z 0)) (z 3 k) := fun k =>
    ((e 3 k).mul ((cx 0).sub (cx 2))).add
      ((continuous_const.sub (e 3 k)).mul ((cx 1).sub (cx 3)))
  have cB : ∀ k, Continuous fun z : Z => gB (cY g δ (z 1)) (z 2 k) := fun k =>
    ((e 2 k).mul ((cy 0).sub (cy 1))).add
      ((continuous_const.sub (e 2 k)).mul ((cy 2).sub (cy 3)))
  have cxc : Continuous fun z : Z => cross (cX g δ (z 0)) :=
    (((cx 0).sub (cx 1)).sub (cx 2)).add (cx 3)
  have cyc : Continuous fun z : Z => cross (cY g δ (z 1)) :=
    (((cy 0).sub (cy 1)).sub (cy 2)).add (cy 3)
  have hden : 1 - δ * (zEq g δ a b 2 1 * (1 - zEq g δ a b 3 1)) ≠ 0 := by
    have h2 : 0 ≤ a * (1 - b) := mul_nonneg (by linarith [h.a0]) (by linarith [h.b1])
    have h3 : a * (1 - b) ≤ 1 := by nlinarith [h.a0, h.a1, h.b0, h.b1]
    have h4 : δ * (a * (1 - b)) < 1 := by nlinarith [h.d0, h.d1]
    exact (sub_pos.2 h4).ne'
  have S0 : ContinuousAt (fun z : Z => slope0 g δ (z 0) (z 2) (z 3)) (zEq g δ a b) := by
    refine cxc.continuousAt.add (ContinuousAt.div ?_ ?_ hden)
    · exact ((continuous_const.mul (continuous_const.sub (e 3 1))).mul
        (((e 2 1).mul ((cx 0).sub (cx 1))).add
          ((continuous_const.sub (e 2 1)).mul ((cx 2).sub (cx 3))))).continuousAt
    · exact (continuous_const.sub (continuous_const.mul
        ((e 2 1).mul (continuous_const.sub (e 3 1))))).continuousAt
  have S1 : ContinuousAt (fun z : Z => slope1 g δ (z 1) (z 2) (z 3)) (zEq g δ a b) := by
    refine cyc.continuousAt.add (ContinuousAt.div ?_ ?_ hden)
    · exact ((continuous_const.mul (e 2 1).neg).mul
        (((e 3 1).mul ((cy 0).sub (cy 2))).add
          ((continuous_const.sub (e 3 1)).mul ((cy 1).sub (cy 3))))).continuousAt
    · exact (continuous_const.sub (continuous_const.mul
        ((e 2 1).mul (continuous_const.sub (e 3 1))))).continuousAt
  have cr : ∀ i, ContinuousAt (fun z : Z => z i 1 * (1 - z i 1)) (zEq g δ a b) := fun i =>
    ((e i 1).mul (continuous_const.sub (e i 1))).continuousAt
  have pa : 0 < slope0 g δ (eqX g δ b) (eqP a) (eqP b) * (a * (1 - a)) :=
    mul_pos h.sA (mul_pos (by linarith [h.a0]) (by linarith [h.a1]))
  have pb : 0 < -slope1 g δ (eqY g δ a) (eqP a) (eqP b) * (b * (1 - b)) :=
    mul_pos (neg_pos.2 h.sB) (mul_pos h.b0 (by linarith [h.b1]))
  obtain ⟨m, hm, hm'⟩ := exists_between (lt_min pa pb)
  obtain ⟨c, hc, hc'⟩ := exists_between
    (lt_min (lt_min h.ccA h.ccB) (lt_min (neg_pos.2 h.ddA) (neg_pos.2 h.ddB)))
  simp only [lt_min_iff] at hm' hc'
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc'
  have up : ∀ {f : Z → ℝ}, Continuous f → ∃ M : ℝ, ∀ᶠ z in 𝓝 (zEq g δ a b), |f z| < M :=
    fun {f} hf => ⟨|f (zEq g δ a b)| + 1,
      hf.abs.continuousAt.eventually_lt_const (lt_add_one _)⟩
  obtain ⟨M1, u1⟩ := up ((cx 0).sub (cx 1))
  obtain ⟨M2, u2⟩ := up ((cx 2).sub (cx 3))
  obtain ⟨M3, u3⟩ := up cxc
  obtain ⟨M4, u4⟩ := up ((cy 0).sub (cy 2))
  obtain ⟨M5, u5⟩ := up ((cy 1).sub (cy 3))
  obtain ⟨M6, u6⟩ := up cyc
  obtain ⟨E, hE⟩ := exists_gt (max 0 (max (max M1 M2) (max (max M3 M4) (max M5 M6))))
  simp only [max_lt_iff] at hE
  obtain ⟨E0, ⟨E1, E2⟩, ⟨E3, E4⟩, E5, E6⟩ := hE
  obtain ⟨S, hS⟩ := exists_gt (max (slope0 g δ (eqX g δ b) (eqP a) (eqP b))
    (-slope1 g δ (eqY g δ a) (eqP a) (eqP b)))
  rw [max_lt_iff] at hS
  refine ⟨c, m, E, S, hc, hm, E0.le, ?_⟩
  filter_upwards [(cA 0).continuousAt.eventually_const_lt (show c < _ from c1),
    (cA 2).continuousAt.eventually_lt_const (show _ < -c from lt_neg.1 c3),
    (cA 3).continuousAt.eventually_lt_const (show _ < -c from lt_neg.1 c3),
    (cB 0).continuousAt.eventually_const_lt (show c < _ from c2),
    (cB 2).continuousAt.eventually_lt_const (show _ < -c from lt_neg.1 c4),
    (cB 3).continuousAt.eventually_lt_const (show _ < -c from lt_neg.1 c4),
    u1, u2, u3, u4, u5, u6, S0.eventually_lt_const (show _ < S from hS.1),
    S1.eventually_const_lt (show -S < _ from neg_lt.1 hS.2),
    (S0.mul (cr 2)).eventually_const_lt (show m < _ from hm'.1),
    (S1.neg.mul (cr 3)).eventually_const_lt (show m < _ from hm'.2)]
    with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  exact ⟨h1, h2, h3, h4, h5, h6, h7.trans E1, h8.trans E2, h9.trans E3, h10.trans E4,
    h11.trans E5, h12.trans E6, h13, h14, h15, h16⟩

theorem wrong_le {τ P f c : ℝ} (hτ : 0 < τ) (h0 : 0 < P) (h1 : P < 1) (hf : c < f)
    (h : f = τ * (Real.log P - Real.log (1 - P))) : 1 - P ≤ Real.exp (-(c / τ)) := by
  have h2 : 0 < 1 - P := by linarith
  have hl : Real.log P < 0 := Real.log_neg h0 h1
  rw [← Real.log_le_iff_le_exp h2]
  have h3 : c / τ < Real.log P - Real.log (1 - P) := by
    rw [div_lt_iff₀ hτ, mul_comm, ← h]
    exact hf
  linarith

theorem wrong_le' {τ P f c : ℝ} (hτ : 0 < τ) (h0 : 0 < P) (h1 : P < 1) (hf : f < -c)
    (h : f = τ * (Real.log P - Real.log (1 - P))) : P ≤ Real.exp (-(c / τ)) := by
  have := wrong_le (P := 1 - P) (f := -f) hτ (by linarith) (by linarith) (lt_neg.1 hf)
    (by rw [sub_sub_cancel]; linarith)
  linarith

/-- The conclusion of `lin_bound` for the constant `K`. -/
def LinBound (δ E K : ℝ) : Prop :=
  ∀ {dz dm e : Fin 4 → ℝ} {w l : Fin 4 → Fin 4 → ℝ} {ε κ : ℝ},
    (∀ k, dz k = dm k * e k + δ * dot (w k) dz) → (∀ k, |e k| ≤ E) → (∀ k j, 0 ≤ w k j) →
    (∀ k, w k 0 + w k 1 + w k 2 + w k 3 = 1) → (∀ k, k ≠ 1 → w k 1 ≤ ε) → 0 ≤ ε → ε ≤ 1 →
    (∀ k j, |l k j| ≤ 1) → |κ| ≤ E →
    |dm 1 * κ + δ * dot (l 1) dz - (κ + δ * l 1 1 * e 1 / (1 - δ * w 1 1)) * dm 1| ≤
        K * (off dm + ε * |dm 1|) ∧
      ∀ k, |dm k * κ + δ * dot (l k) dz| ≤ K * (off dm + |dm 1|)

/-- The bounds hold for a constant above any given one. -/
theorem exists_linBound {E : ℝ} (S : ℝ) (h0 : 0 ≤ δ) (h1 : δ < 1) (hE : 0 ≤ E) :
    ∃ K : ℝ, 1 ≤ K ∧ S ≤ K ∧ LinBound δ E K := by
  obtain ⟨K, hK, H⟩ := lin_bound h0 h1 hE
  refine ⟨max K S, hK.trans (le_max_left _ _), le_max_right _ _, ?_⟩
  intro dz dm e w l ε κ a1 a2 a3 a4 a5 a6 a7 a8 a9
  obtain ⟨b1, b2, -⟩ := H a1 a2 a3 a4 a5 a6 a7 a8 a9
  have ho : 0 ≤ off dm := by unfold off; positivity
  exact ⟨b1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun k => (b2 k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

/-- The weights of the quadratic form. -/
def wgt (g δ : ℝ) (z : Z) (w : ℝ) : Fin 2 → Fin 4 → ℝ :=
  ![![w, -slope1 g δ (z 1) (z 2) (z 3) * (z 3 1 * (1 - z 3 1)), w, w],
    ![w, slope0 g δ (z 0) (z 2) (z 3) * (z 2 1 * (1 - z 2 1)), w, w]]

theorem eq_zero_of_tangent {v : (pd g δ).StrategyProfile} (hv : v ∈ tangentSpace (pd g δ))
    (h0 : ∀ i k, v i (st k) 0 = 0) : v = 0 := by
  funext i s a
  obtain ⟨k, rfl⟩ := st_surj s
  have h1 := hv i (st k)
  rw [sum_action, h0 i k, zero_add] at h1
  fin_cases a
  · exact h0 i k
  · exact h1

/-- A weighted quadratic form of the Jacobian at a rest point near the equilibrium is negative. -/
theorem form_neg {τ c m E S K : ℝ} {z : Z} (h0 : 0 ≤ δ) (h1 : δ < 1) (hτ : 0 < τ) (hm : 0 < m)
    (hK : 1 ≤ K) (hSK : S ≤ K) (hB : LinBound δ E K)
    (hs : Real.exp (-(c / τ)) ≤ 1 ∧ K ^ 2 / τ * Real.exp (-(c / τ)) ≤ m / 8 ∧
      12 * (K ^ 2 / τ) ^ 2 / m * (K * Real.exp (-(c / τ)) / τ) ≤ m / 4 ∧
        K * Real.exp (-(c / τ)) / τ ≤ 1 / 18)
    (hz : Near g δ c m E S z) (h : RestSys g δ τ (z 0) (z 1) (z 2) (z 3))
    {L : (pd g δ).StrategyProfile →L[ℝ] (pd g δ).StrategyProfile}
    (hL : ∀ (v : (pd g δ).StrategyProfile) (dg : Fin 2 → Fin 4 → ℝ),
      (∀ i k, HasDerivAt (fun t : ℝ => gain τ (prof (z 2) (z 3) + t • v) i k) (dg i k) 0) →
        ∀ (i : Fin 2) (k : Fin 4),
          L v i (st k) 0 = sbrdWeight (pd g δ) τ (prof (z 2) (z 3)) (st k) * (-v i (st k) 0 +
            prof (g := g) (δ := δ) (z 2) (z 3) i (st k) 0 *
              (1 - prof (g := g) (δ := δ) (z 2) (z 3) i (st k) 0) / τ * dg i k))
    {v : (pd g δ).StrategyProfile} (hv : v ∈ tangentSpace (pd g δ)) (hne : v ≠ 0) :
    ∑ i : Fin 2, ∑ k : Fin 4, wgt g δ z (12 * (K ^ 2 / τ) ^ 2 / m) i k /
      sbrdWeight (pd g δ) τ (prof (z 2) (z 3)) (st k) * (v i (st k) 0 * L v i (st k) 0) < 0 := by
  obtain ⟨dx, dy, hdx, hdy, hg0, hg1⟩ := rest_gain_deriv h0 h1 h hv
  set x := z 0
  set y := z 1
  set p := z 2
  set q := z 3
  set ε := Real.exp (-(c / τ))
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have ep0 : 1 - p 0 ≤ ε := wrong_le hτ (h.p0 0) (h.p1 0) hz.a0 (h.hp 0)
  have ep2 : p 2 ≤ ε := wrong_le' hτ (h.p0 2) (h.p1 2) hz.a2 (h.hp 2)
  have ep3 : p 3 ≤ ε := wrong_le' hτ (h.p0 3) (h.p1 3) hz.a3 (h.hp 3)
  have eq0 : 1 - q 0 ≤ ε := wrong_le hτ (h.q0 0) (h.q1 0) hz.b0 (h.hq 0)
  have eq2 : q 2 ≤ ε := wrong_le' hτ (h.q0 2) (h.q1 2) hz.b2 (h.hq 2)
  have eq3 : q 3 ≤ ε := wrong_le' hτ (h.q0 3) (h.q1 3) hz.b3 (h.hq 3)
  have p0 := fun k => (h.p0 k).le
  have p1 := fun k => sub_nonneg.2 (h.p1 k).le
  have q0 := fun k => (h.q0 k).le
  have q1 := fun k => sub_nonneg.2 (h.q1 k).le
  have pl : ∀ k, 1 - p k ≤ 1 := fun k => by linarith [p0 k]
  have ql : ∀ k, 1 - q k ≤ 1 := fun k => by linarith [q0 k]
  have left_le : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → a * b ≤ a := fun ha hb => by nlinarith
  have hw0 : ∀ k j, 0 ≤ wt p q k j := by
    intro k j
    fin_cases j
    · exact mul_nonneg (p0 k) (q0 k)
    · exact mul_nonneg (p0 k) (q1 k)
    · exact mul_nonneg (p1 k) (q0 k)
    · exact mul_nonneg (p1 k) (q1 k)
  have hw1 : ∀ k, wt p q k 0 + wt p q k 1 + wt p q k 2 + wt p q k 3 = 1 := by
    intro k
    simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hw2 : ∀ k, k ≠ 1 → wt p q k 1 ≤ ε := by
    intro k hk
    change p k * (1 - q k) ≤ ε
    fin_cases k
    · exact (mul_comm (p 0) _).trans_le ((left_le (q1 0) (h.p1 0).le).trans eq0)
    · simp at hk
    · exact (left_le (p0 2) (ql 2)).trans ep2
    · exact (left_le (p0 3) (ql 3)).trans ep3
  have conv : ∀ {a b c : ℝ}, 0 ≤ c → 0 ≤ 1 - c → |a| < E → |b| < E →
      |c * a + (1 - c) * b| ≤ E := by
    intro a b c h0 h1 ha hb
    rw [abs_le]
    have := abs_lt.1 ha
    have := abs_lt.1 hb
    constructor <;> nlinarith
  have he0 : ∀ k, |e0 (cX g δ x) p k| ≤ E := fun k => conv (p0 k) (p1 k) hz.x01 hz.x23
  have he1 : ∀ k, |e1 (cY g δ y) q k| ≤ E := fun k => conv (q0 k) (q1 k) hz.y02 hz.y13
  have hl0 : ∀ k j, |l0 q k j| ≤ 1 := by
    intro k j
    have a := q0 k
    have b := q1 k
    fin_cases j <;> simp only [l0] <;> simp <;> rw [abs_le] <;> constructor <;> linarith
  have hl1 : ∀ k j, |l1 p k j| ≤ 1 := by
    intro k j
    have a := p0 k
    have b := p1 k
    fin_cases j <;> simp only [l1] <;> simp <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨hG1, hG⟩ := hB (dm := fun k => v 1 (st k) 0) hdx he0 hw0 hw1 hw2 hε0 hs.1 hl0 hz.xc.le
  obtain ⟨hH1, hH⟩ := hB (dm := fun k => v 0 (st k) 0) hdy he1 hw0 hw1 hw2 hε0 hs.1 hl1 hz.yc.le
  have hre : ∀ k, k ≠ 1 → p k * (1 - p k) ≤ ε := by
    intro k hk
    fin_cases k
    · exact (mul_comm (p 0) _).trans_le ((left_le (p1 0) (h.p1 0).le).trans ep0)
    · simp at hk
    · exact (left_le (p0 2) (pl 2)).trans ep2
    · exact (left_le (p0 3) (pl 3)).trans ep3
  have hse : ∀ k, k ≠ 1 → q k * (1 - q k) ≤ ε := by
    intro k hk
    fin_cases k
    · exact (mul_comm (q 0) _).trans_le ((left_le (q1 0) (h.q1 0).le).trans eq0)
    · simp at hk
    · exact (left_le (q0 2) (ql 2)).trans eq2
    · exact (left_le (q0 3) (ql 3)).trans eq3
  have hne' : (fun k => v 0 (st k) 0) ≠ 0 ∨ (fun k => v 1 (st k) 0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hne (eq_zero_of_tangent hv fun i k => ?_)
    fin_cases i
    · exact congrFun hcon.1 k
    · exact congrFun hcon.2 k
  have Q := quad_neg (dp := fun k => v 0 (st k) 0) (dq := fun k => v 1 (st k) 0)
    (G := fun k => v 1 (st k) 0 * cross (cX g δ x) + δ * dot (l0 q k) dx)
    (H := fun k => v 0 (st k) 0 * cross (cY g δ y) + δ * dot (l1 p k) dy)
    (r := fun k => p k * (1 - p k)) (s := fun k => q k * (1 - q k)) (α := slope0 g δ x p q)
    (β := slope1 g δ y p q) hτ hε0 hm hK (hz.s0.le.trans hSK)
    ((neg_le_neg hSK).trans hz.s1.le) hz.r0.le hz.r1.le (fun k => mul_nonneg (p0 k) (p1 k))
    (fun k => mul_nonneg (q0 k) (q1 k)) (fun k => (left_le (p0 k) (pl k)).trans (h.p1 k).le)
    (fun k => (left_le (q0 k) (ql k)).trans (h.q1 k).le) hre hse hG1 hG hH1 hH
    hs.2.1 hs.2.2.1 hs.2.2.2 hne'
  have J := hL v ![fun k => v 1 (st k) 0 * cross (cX g δ x) + δ * dot (l0 q k) dx,
      fun k => v 0 (st k) 0 * cross (cY g δ y) + δ * dot (l1 p k) dy] (fun i k => by
        fin_cases i
        · exact hg0 k
        · exact hg1 k)
  have cancel : ∀ (k : Fin 4) (c u r : ℝ), c / sbrdWeight (pd g δ) τ (prof p q) (st k) *
      (u * (sbrdWeight (pd g δ) τ (prof p q) (st k) * r)) = c * (u * r) := by
    intro k c u r
    have := (weight_pos h0 h1 τ (prof (g := g) (δ := δ) p q) (st k)).ne'
    field_simp
  have term0 : ∀ (k : Fin 4) (c : ℝ),
      c / sbrdWeight (pd g δ) τ (prof p q) (st k) * (v 0 (st k) 0 * L v 0 (st k) 0) =
        c * (v 0 (st k) 0 * (-v 0 (st k) 0 + p k * (1 - p k) / τ *
          (v 1 (st k) 0 * cross (cX g δ x) + δ * dot (l0 q k) dx))) := by
    intro k c
    have e := J 0 k
    rw [(prof_vals p q k).1] at e
    exact (congrArg (fun t => c / _ * (v 0 (st k) 0 * t)) e).trans (cancel k c _ _)
  have term1 : ∀ (k : Fin 4) (c : ℝ),
      c / sbrdWeight (pd g δ) τ (prof p q) (st k) * (v 1 (st k) 0 * L v 1 (st k) 0) =
        c * (v 1 (st k) 0 * (-v 1 (st k) 0 + q k * (1 - q k) / τ *
          (v 0 (st k) 0 * cross (cY g δ y) + δ * dot (l1 p k) dy))) := by
    intro k c
    have e := J 1 k
    rw [(prof_vals p q k).2.2.1] at e
    exact (congrArg (fun t => c / _ * (v 1 (st k) 0 * t)) e).trans (cancel k c _ _)
  refine lt_of_eq_of_lt ?_ Q
  rw [Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [term0, term1]
  simp only [wgt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- A linear map with a negative weighted quadratic form on the tangent space has only eigenvalues
with negative real parts there. -/
theorem eigenvalue_neg {L : (pd g δ).StrategyProfile →L[ℝ] (pd g δ).StrategyProfile}
    {c : Fin 2 → Fin 4 → ℝ} (hc : ∀ i k, 0 < c i k)
    (hF : ∀ v ∈ tangentSpace (pd g δ), v ≠ 0 →
      ∑ i : Fin 2, ∑ k : Fin 4, c i k * (v i (st k) 0 * L v i (st k) 0) < 0)
    {X Y : ℝ} {u w : (pd g δ).StrategyProfile} (hu : u ∈ tangentSpace (pd g δ))
    (hw : w ∈ tangentSpace (pd g δ)) (hne : u ≠ 0 ∨ w ≠ 0) (hLu : L u = X • u - Y • w)
    (hLw : L w = Y • u + X • w) : X < 0 := by
  have hF' : ∀ v ∈ tangentSpace (pd g δ),
      ∑ i : Fin 2, ∑ k : Fin 4, c i k * (v i (st k) 0 * L v i (st k) 0) ≤ 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      simp
    · exact (hF v hv hv0).le
  have hadd : (∑ i : Fin 2, ∑ k : Fin 4, c i k * (u i (st k) 0 * L u i (st k) 0)) +
      ∑ i : Fin 2, ∑ k : Fin 4, c i k * (w i (st k) 0 * L w i (st k) 0) < 0 := by
    rcases hne with hn | hn
    · exact add_neg_of_neg_of_nonpos (hF u hu hn) (hF' w hw)
    · exact add_neg_of_nonpos_of_neg (hF' u hu) (hF w hw hn)
  have hLu' : ∀ i k, L u i (st k) 0 = X * u i (st k) 0 - Y * w i (st k) 0 := fun i k =>
    congrFun (congrFun (congrFun hLu i) (st k)) 0
  have hLw' : ∀ i k, L w i (st k) 0 = Y * u i (st k) 0 + X * w i (st k) 0 := fun i k =>
    congrFun (congrFun (congrFun hLw i) (st k)) 0
  have hsum : (∑ i : Fin 2, ∑ k : Fin 4, c i k * (u i (st k) 0 * L u i (st k) 0)) +
      ∑ i : Fin 2, ∑ k : Fin 4, c i k * (w i (st k) 0 * L w i (st k) 0) =
        ∑ i : Fin 2, ∑ k : Fin 4, c i k * (X * (u i (st k) 0 ^ 2 + w i (st k) 0 ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hLu', hLw']
    ring
  by_contra hX
  rw [hsum] at hadd
  exact absurd hadd (not_lt.2 (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hc i k).le (mul_nonneg (not_lt.1 hX) (by positivity))))

end Stability

/-- Near the equilibrium, at small `τ > 0`, every rest point is linearly stable. -/
theorem exists_stable_nhds (h : EqSys g δ a b) : ∃ U ∈ 𝓝 (zEq g δ a b),
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ z ∈ U, RestSys g δ τ (z 0) (z 1) (z 2) (z 3) →
      IsLinearlyStable (pd g δ) τ (prof (z 2) (z 3)) := by
  obtain ⟨c, m, E, S, hc, hm, hE, hN⟩ := Stability.exists_near h
  obtain ⟨K, hK, hSK, hB⟩ := Stability.exists_linBound S h.d0 h.d1 hE
  refine ⟨_, hN, ?_⟩
  filter_upwards [eventually_small hc hm hK, self_mem_nhdsWithin] with τ hs hτ z hz hR
  have hτ' : 0 < τ := hτ
  have hz' : Stability.Near g δ c m E S z := hz
  obtain ⟨L, hL, hJ⟩ := Stability.exists_jacobian h.d0 h.d1 hR hτ'
  refine ⟨L, hL.hasFDerivWithinAt, fun X Y u hu w hw hne hLu hLw => ?_⟩
  refine Stability.eigenvalue_neg (c := fun i k =>
    Stability.wgt g δ z (12 * (K ^ 2 / τ) ^ 2 / m) i k /
      sbrdWeight (pd g δ) τ (prof (z 2) (z 3)) (st k)) (fun i k => ?_) (fun v hv hv0 =>
        Stability.form_neg h.d0 h.d1 hτ' hm hK hSK hB hs hz' hR hJ hv hv0) hu hw hne hLu hLw
  refine div_pos ?_ (Stability.weight_pos h.d0 h.d1 _ _ _)
  have hw0 : 0 < 12 * (K ^ 2 / τ) ^ 2 / m := by positivity
  fin_cases i <;> fin_cases k
  · exact hw0
  · exact hm.trans hz'.r1
  · exact hw0
  · exact hw0
  · exact hw0
  · exact hm.trans hz'.r0
  · exact hw0
  · exact hw0

end LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable
