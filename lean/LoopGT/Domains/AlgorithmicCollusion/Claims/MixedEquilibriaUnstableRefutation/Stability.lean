module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.MixedEquilibriaUnstableRefutation.RestPoint
public import LoopGT.Domains.AlgorithmicCollusion.Claims.MixedEquilibriaUnstableRefutation.Quadratic

/-!
# Claim `mixed_equilibria_unstable_refutation`: the rest points are not linearly unstable

At a rest point `B̃ - θ` vanishes, so the derivative of (SBRD) along a line is `Γ(s)` times that of
`B̃ - θ`, for `Γ` is continuous. Own changes of the mix do not move a player's continuation payoffs
to first order, so the gain of each player moves only with the mix of the other. Near the mixed
equilibrium the two main terms have opposite signs, and a weighted quadratic form of the Jacobian
is nonpositive (`quad_nonpos`): no eigenvalue has a positive real part.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation

open LoopGT.AlgorithmicCollusion Instance Matrix Filter Topology
open LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

/-! ## The weight of (SBRD) -/

theorem sbrdWeight_isStationary (τ : ℝ) (θ : cg.StrategyProfile) :
    cg.IsStationaryDist (cg.transitionMatrix (cg.smoothedBestResponse τ θ))
      (sbrdWeight cg τ θ) := by
  have h := (stationary_smoothedBestResponse cg_valid τ θ).1.exists
  unfold sbrdWeight
  rw [dite_eq_left h]
  exact h.choose_spec

theorem sbrdWeight_pos (τ : ℝ) (θ : cg.StrategyProfile) (s : cg.State) :
    0 < sbrdWeight cg τ θ s :=
  (stationary_smoothedBestResponse cg_valid τ θ).2 _ (sbrdWeight_isStationary τ θ) s

/-- The weight of (SBRD) is continuous in the smoothed best response. -/
theorem tendsto_sbrdWeight {α : Type*} {l : Filter α} {τ : ℝ} {f : α → cg.StrategyProfile}
    {θ : cg.StrategyProfile}
    (h : ∀ i s a, Tendsto (fun t => cg.smoothedBestResponse τ (f t) i s a) l
      (𝓝 (cg.smoothedBestResponse τ θ i s a))) :
    Tendsto (fun t => sbrdWeight cg τ (f t)) l (𝓝 (sbrdWeight cg τ θ)) := by
  have hK : IsCompact (stdSimplex ℝ cg.State) := isCompact_stdSimplex ℝ cg.State
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun t => ⟨(sbrdWeight_isStationary τ (f t)).1,
      (sbrdWeight_isStationary τ (f t)).2.1⟩) ?_
  intro Γ hΓ hcl
  obtain ⟨U, hU, hUΓ⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  refine (stationary_smoothedBestResponse cg_valid τ θ).1.unique ⟨hΓ.1, hΓ.2, ?_⟩
    (sbrdWeight_isStationary τ θ)
  funext s'
  obtain ⟨k, rfl⟩ := st_surj s'
  have hc : ∀ s, Tendsto (fun t => sbrdWeight cg τ (f t) s) U (𝓝 (Γ s)) := fun s =>
    (tendsto_pi_nhds.1 hUΓ) s
  have hl : Tendsto (fun t => ∑ s, sbrdWeight cg τ (f t) s *
      cg.transitionMatrix (cg.smoothedBestResponse τ (f t)) s (st k)) U
      (𝓝 (∑ s, Γ s * cg.transitionMatrix (cg.smoothedBestResponse τ θ) s (st k))) := by
    refine tendsto_finsetSum _ fun s _ => (hc s).mul ?_
    simp only [transitionMatrix_eq]
    exact ((h 0 s _).mono_left hU).mul ((h 1 s _).mono_left hU)
  have heq : ∀ t, ∑ s, sbrdWeight cg τ (f t) s *
      cg.transitionMatrix (cg.smoothedBestResponse τ (f t)) s (st k) =
        sbrdWeight cg τ (f t) (st k) := fun t =>
    congrFun (sbrdWeight_isStationary τ (f t)).2.2 (st k)
  simp only [heq] at hl
  exact tendsto_nhds_unique hl (hc (st k))

/-! ## Derivatives -/

/-- A product with a factor that vanishes at the point needs only continuity of the other. -/
theorem hasDerivAt_mul_of_eq_zero {c h : ℝ → ℝ} {h' : ℝ} (hc : ContinuousAt c 0)
    (hh : HasDerivAt h h' 0) (h0 : h 0 = 0) : HasDerivAt (fun t => c t * h t) (c 0 * h') 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hh ⊢
  have h1 := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul hh
  refine h1.congr fun t => ?_
  simp only [slope, vsub_eq_sub, smul_eq_mul, h0]
  ring

/-- One coordinate of a derivative within the strategy profiles is the derivative of the
coordinate along a line. -/
theorem apply_eq_of_line {f : cg.StrategyProfile → cg.StrategyProfile}
    {L : cg.StrategyProfile →L[ℝ] cg.StrategyProfile} {θ v : cg.StrategyProfile}
    (hL : HasFDerivWithinAt f L (strategyProfiles cg) θ)
    (hseg : ∀ᶠ t : ℝ in 𝓝 0, θ + t • v ∈ strategyProfiles cg) (i : cg.Player) (s : cg.State)
    (a : cg.Action) {d : ℝ} (hd : HasDerivAt (fun t : ℝ => f (θ + t • v) i s a) d 0) :
    L v i s a = d := by
  have hg : HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have hL' : HasFDerivWithinAt f L (strategyProfiles cg) (θ + (0 : ℝ) • v) := by simpa using hL
  have h := hL'.comp_hasDerivWithinAt (0 : ℝ)
    (s := {t : ℝ | θ + t • v ∈ strategyProfiles cg}) hg.hasDerivWithinAt fun t ht => ht
  have h' := h.hasDerivAt hseg
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 h' i) s) a
  exact h2.unique hd

/-- The smoothed best response in terms of the gain. -/
theorem smoothedBestResponse_eq {τ : ℝ} (hτ : 0 < τ) (θ : cg.StrategyProfile) (i : Fin 2)
    (k : Fin 4) :
    cg.smoothedBestResponse τ θ i (st k) 0 = (1 + Real.exp (-(gain τ θ i k / τ)))⁻¹ := by
  unfold Instance.smoothedBestResponse gain
  rw [sum_action]
  have h : Real.exp (-((cg.actionValue τ θ i (st k) 0 - cg.actionValue τ θ i (st k) 1) / τ)) =
      Real.exp (cg.actionValue τ θ i (st k) 1 / τ) /
        Real.exp (cg.actionValue τ θ i (st k) 0 / τ) := by
    rw [← Real.exp_sub]
    congr 1
    field_simp
    ring
  rw [h]
  have h0 := Real.exp_pos (cg.actionValue τ θ i (st k) 0 / τ)
  have h1 := Real.exp_pos (cg.actionValue τ θ i (st k) 1 / τ)
  field_simp

theorem smoothedBestResponse_one (τ : ℝ) (θ : cg.StrategyProfile) (i : Fin 2) (k : Fin 4) :
    cg.smoothedBestResponse τ θ i (st k) 1 = 1 - cg.smoothedBestResponse τ θ i (st k) 0 := by
  have := (isInteriorMixed_smoothedBestResponse cg_valid τ θ i (st k)).2
  rw [sum_action] at this
  linarith

theorem hasDerivAt_logistic {g : ℝ → ℝ} {g' τ P : ℝ} (hg : HasDerivAt g g' 0)
    (hP : (1 + Real.exp (-(g 0 / τ)))⁻¹ = P) :
    HasDerivAt (fun t => (1 + Real.exp (-(g t / τ)))⁻¹) (P * (1 - P) / τ * g') 0 := by
  have hpos : 0 < 1 + Real.exp (-(g 0 / τ)) := by positivity
  have h := ((hg.div_const τ).fun_neg.exp.const_add 1).fun_inv hpos.ne'
  refine h.congr_deriv ?_
  rw [← hP]
  field_simp
  ring

/-- The values of the profiles `00, 01, 10, 11` for player `0`. -/
def cX (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![49 + x 0 / 2, -51 + x 1 / 2, 76 + x 2 / 2, x 3 / 2]

/-- The values of the profiles `00, 01, 10, 11` for player `1`. -/
def cY (y : Fin 4 → ℝ) : Fin 4 → ℝ := ![y 0 / 2, -18 + y 1 / 2, -6 + y 2 / 2, y 3 / 2]

/-- The probabilities of the profiles in the state `k`. -/
def wt (p q : Fin 4 → ℝ) (k : Fin 4) : Fin 4 → ℝ :=
  ![p k * q k, p k * (1 - q k), (1 - p k) * q k, (1 - p k) * (1 - q k)]

/-- The coefficients of the gain of player `0`. -/
def l0 (q : Fin 4 → ℝ) (k : Fin 4) : Fin 4 → ℝ := ![q k, 1 - q k, -q k, -(1 - q k)]

/-- The coefficients of the gain of player `1`. -/
def l1 (p : Fin 4 → ℝ) (k : Fin 4) : Fin 4 → ℝ := ![p k, -p k, 1 - p k, -(1 - p k)]

/-- The effect of the other player's mix on player `0`. -/
def e0 (x p : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  p k * (cX x 0 - cX x 1) + (1 - p k) * (cX x 2 - cX x 3)

/-- The effect of the other player's mix on player `1`. -/
def e1 (y q : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  q k * (cY y 0 - cY y 2) + (1 - q k) * (cY y 1 - cY y 3)

/-- The cross difference of a vector over the profiles. -/
def cross (X : Fin 4 → ℝ) : ℝ := X 0 - X 1 - X 2 + X 3

namespace RestSys

variable {τ : ℝ} {x y p q : Fin 4 → ℝ}

theorem cont_eq (h : RestSys τ x y p q) (j : Fin 4) :
    cont τ (prof p q) 0 j = cX x j ∧ cont τ (prof p q) 1 j = cY y j := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := payk_vals
  unfold cont
  rw [(h.value j).1, (h.value j).2]
  fin_cases j <;> simp [cX, cY, a0, a1, a2, a3, b0, b1, b2, b3]

theorem pos (h : RestSys τ x y p q) (i : cg.Player) (s : cg.State) (a : cg.Action) :
    0 < prof p q i s a := by
  obtain ⟨k, rfl⟩ := st_surj s
  obtain ⟨e0, e1, e2, e3⟩ := prof_vals p q k
  fin_cases i <;> fin_cases a
  · exact (h.p0 k).trans_eq e0.symm
  · exact (sub_pos.2 (h.p1 k)).trans_eq e1.symm
  · exact (h.q0 k).trans_eq e2.symm
  · exact (sub_pos.2 (h.q1 k)).trans_eq e3.symm

theorem differentiableAt_entropy (h : RestSys τ x y p q) (i : cg.Player) (s : cg.State) :
    DifferentiableAt ℝ (fun θ : cg.StrategyProfile => cg.entropyCost τ (θ i s)) (prof p q) := by
  unfold Instance.entropyCost
  simp only [sum_action]
  have e := fun a => (differentiable_entry i s a).differentiableAt (x := prof p q)
  exact (((e 0).mul ((e 0).log (h.pos i s 0).ne')).add
    ((e 1).mul ((e 1).log (h.pos i s 1).ne'))).const_mul τ

/-- The derivatives of the gains at a rest point along a tangent direction. -/
theorem gain_deriv (h : RestSys τ x y p q) {v : cg.StrategyProfile} (hv : v ∈ tangentSpace cg) :
    ∃ dx dy : Fin 4 → ℝ,
      (∀ k, dx k = v 1 (st k) 0 * e0 x p k + (wt p q k 0 * dx 0 + wt p q k 1 * dx 1 +
        wt p q k 2 * dx 2 + wt p q k 3 * dx 3) / 2) ∧
      (∀ k, dy k = v 0 (st k) 0 * e1 y q k + (wt p q k 0 * dy 0 + wt p q k 1 * dy 1 +
        wt p q k 2 * dy 2 + wt p q k 3 * dy 3) / 2) ∧
      (∀ k, HasDerivAt (fun t : ℝ => gain τ (prof p q + t • v) 0 k)
        (v 1 (st k) 0 * cross (cX x) + (l0 q k 0 * dx 0 + l0 q k 1 * dx 1 +
          l0 q k 2 * dx 2 + l0 q k 3 * dx 3) / 2) 0) ∧
      (∀ k, HasDerivAt (fun t : ℝ => gain τ (prof p q + t • v) 1 k)
        (v 0 (st k) 0 * cross (cY y) + (l1 p k 0 * dy 0 + l1 p k 1 * dy 1 +
          l1 p k 2 * dy 2 + l1 p k 3 * dy 3) / 2) 0) := by
  set θ := prof p q
  have hv1 : ∀ i k, v i (st k) 1 = -v i (st k) 0 := fun i k => by
    have := hv i (st k)
    rw [sum_action] at this
    linarith
  have hE' : ∀ i s, HasDerivAt (fun t : ℝ => cg.entropyCost τ ((θ + t • v) i s))
      (τ * ((v i s 0 * Real.log (θ i s 0) + θ i s 0 * (v i s 0 / θ i s 0)) +
        (v i s 1 * Real.log (θ i s 1) + θ i s 1 * (v i s 1 / θ i s 1)))) 0 := by
    intro i s
    unfold Instance.entropyCost
    simp only [sum_action]
    have l := fun a => hasDerivAt_line θ v i s a
    have hne : ∀ a, (θ + (0 : ℝ) • v) i s a ≠ 0 := fun a => by
      simpa using (h.pos i s a).ne'
    have := (((l 0).mul ((l 0).log (hne 0))).add ((l 1).mul ((l 1).log (hne 1)))).const_mul τ
    simpa using this
  obtain ⟨V', hV', hVeq⟩ := exists_value_deriv v (det_ne_zero h.isStrategyProfile)
    h.differentiableAt_entropy hE'
  refine ⟨V' 0, V' 1, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [hVeq 0 k]
    obtain ⟨f0, f1, f2, f3⟩ := prof_vals p q k
    have c := fun j => (h.cont_eq j).1
    unfold cont at c
    simp only [mix, c, hv1]
    simp only [θ, f0, f1, f2, f3]
    have hp := h.hp k
    have p0 := (h.p0 k).ne'
    have p1 := (sub_pos.2 (h.p1 k)).ne'
    have z0 : p k * (v 0 (st k) 0 / p k) = v 0 (st k) 0 := by field_simp
    have z1 : (1 - p k) * (-v 0 (st k) 0 / (1 - p k)) = -v 0 (st k) 0 := by field_simp
    rw [z0, z1]
    unfold valA valB at hp
    simp only [e0, wt, cX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (v 0 (st k) 0) * hp
  · rw [hVeq 1 k]
    obtain ⟨f0, f1, f2, f3⟩ := prof_vals p q k
    have c := fun j => (h.cont_eq j).2
    unfold cont at c
    simp only [mix, c, hv1]
    simp only [θ, f0, f1, f2, f3]
    have hp := h.hq k
    have p0 := (h.q0 k).ne'
    have p1 := (sub_pos.2 (h.q1 k)).ne'
    have z0 : q k * (v 1 (st k) 0 / q k) = v 1 (st k) 0 := by field_simp
    have z1 : (1 - q k) * (-v 1 (st k) 0 / (1 - q k)) = -v 1 (st k) 0 := by field_simp
    rw [z0, z1]
    unfold valC valD at hp
    simp only [e1, wt, cY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (v 1 (st k) 0) * hp
  · refine (hasDerivAt_gain_zero hV' k).congr_deriv ?_
    obtain ⟨f0, f1, f2, f3⟩ := prof_vals p q k
    simp only [f2, f3, hv1, (h.cont_eq _).1]
    simp only [cross, l0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · refine (hasDerivAt_gain_one hV' k).congr_deriv ?_
    obtain ⟨f0, f1, f2, f3⟩ := prof_vals p q k
    simp only [f0, f1, hv1, (h.cont_eq _).2]
    simp only [cross, l1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

theorem segment (h : RestSys τ x y p q) {v : cg.StrategyProfile} (hv : v ∈ tangentSpace cg) :
    ∀ᶠ t : ℝ in 𝓝 0, prof p q + t • v ∈ strategyProfiles cg := by
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ i s a, 0 < (prof p q + t • v) i s a := by
    refine eventually_all.2 fun i => eventually_all.2 fun s => eventually_all.2 fun a => ?_
    have hc := (hasDerivAt_line (prof p q) v i s a).continuousAt
    refine hc.eventually_const_lt ?_
    simpa using h.pos i s a
  filter_upwards [h1] with t ht
  refine fun i s => ⟨fun a => (ht i s a).le, ?_⟩
  have e1 := (h.isStrategyProfile i s).2
  have e2 := hv i s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, e1, e2, mul_zero, add_zero]

/-- The Jacobian of (SBRD) at a rest point in coordinates, from the derivative `dg` of the gain. -/
theorem jacobian (h : RestSys τ x y p q) (hτ : 0 < τ)
    {L : cg.StrategyProfile →L[ℝ] cg.StrategyProfile}
    (hL : HasFDerivWithinAt (sbrdVectorField cg τ) L (strategyProfiles cg) (prof p q))
    {v : cg.StrategyProfile} (hv : v ∈ tangentSpace cg) {dg : Fin 2 → Fin 4 → ℝ}
    (hg : ∀ i k, HasDerivAt (fun t : ℝ => gain τ (prof p q + t • v) i k) (dg i k) 0) (i : Fin 2)
    (k : Fin 4) :
    L v i (st k) 0 = sbrdWeight cg τ (prof p q) (st k) * (-v i (st k) 0 +
      prof p q i (st k) 0 * (1 - prof p q i (st k) 0) / τ * dg i k) := by
  have hfix := ((isRestPoint_iff cg_valid τ _).1 (h.isRestPoint hτ)).2
  have hB : ∀ i k, HasDerivAt
      (fun t : ℝ => cg.smoothedBestResponse τ (prof p q + t • v) i (st k) 0)
      (prof p q i (st k) 0 * (1 - prof p q i (st k) 0) / τ * dg i k) 0 := by
    intro i k
    simp only [smoothedBestResponse_eq hτ]
    refine hasDerivAt_logistic (hg i k) ?_
    rw [← smoothedBestResponse_eq hτ]
    simp only [zero_smul, add_zero]
    rw [hfix]
  have hcont : ContinuousAt (fun t : ℝ => sbrdWeight cg τ (prof p q + t • v) (st k)) 0 := by
    have hT : Tendsto (fun t : ℝ => sbrdWeight cg τ (prof p q + t • v)) (𝓝 0)
        (𝓝 (sbrdWeight cg τ (prof p q + (0 : ℝ) • v))) := by
      refine tendsto_sbrdWeight fun i s a => ?_
      obtain ⟨j, rfl⟩ := st_surj s
      fin_cases a
      · exact (hB i j).continuousAt.tendsto
      · have := ((hB i j).continuousAt.tendsto).const_sub 1
        refine (this.congr fun t => (smoothedBestResponse_one τ _ i j).symm).trans_eq ?_
        exact congrArg 𝓝 (smoothedBestResponse_one τ _ i j).symm
    exact (tendsto_pi_nhds.1 hT) (st k)
  have hd := hasDerivAt_mul_of_eq_zero hcont
    ((hB i k).sub (hasDerivAt_line (prof p q) v i (st k) 0))
    (by simp [hfix])
  have := apply_eq_of_line hL (h.segment hv) i (st k) 0 (d := _) hd
  rw [this]
  simp only [zero_smul, add_zero]
  ring

end RestSys

/-! ## Near the mixed equilibrium -/

/-- The coefficient of the mix of player `1` in the gain of player `0` in the state `10`. -/
def slope0 (z : Z) : ℝ :=
  cross (cX (z 0)) + l0 (z 3) 2 2 * e0 (z 0) (z 2) 2 / (2 - wt (z 2) (z 3) 2 2)

/-- The coefficient of the mix of player `0` in the gain of player `1` in the state `10`. -/
def slope1 (z : Z) : ℝ :=
  cross (cY (z 1)) + l1 (z 2) 2 2 * e1 (z 1) (z 3) 2 / (2 - wt (z 2) (z 3) 2 2)

/-- The conditions on the unknowns near the mixed equilibrium under which the rest points are not
linearly unstable. -/
structure Near (z : Z) : Prop where
  g00 : 1 < g0 z 0
  g01 : 1 < g0 z 1
  g03 : g0 z 3 < -1
  g10 : 1 < g1 z 0
  g11 : 1 < g1 z 1
  g13 : g1 z 3 < -1
  x01 : |cX (z 0) 0 - cX (z 0) 1| < 200
  x23 : |cX (z 0) 2 - cX (z 0) 3| < 200
  xc : |cross (cX (z 0))| < 200
  y02 : |cY (z 1) 0 - cY (z 1) 2| < 200
  y13 : |cY (z 1) 1 - cY (z 1) 3| < 200
  yc : |cross (cY (z 1))| < 200
  s0 : slope0 z ∈ Set.Ioo (-20 : ℝ) (-15)
  s1 : slope1 z ∈ Set.Ioo (20 : ℝ) 30
  p2 : 1 / 5 < z 2 2 * (1 - z 2 2)
  q2 : 1 / 5 < z 3 2 * (1 - z 3 2)

theorem eventually_near : ∀ᶠ z in 𝓝 z₀, Near z := by
  have hg : ∀ {f : Z → ℝ} {S : Set ℝ}, IsOpen S → ContinuousAt f z₀ → f z₀ ∈ S →
      ∀ᶠ z in 𝓝 z₀, f z ∈ S := fun hS hf h => hf.eventually_mem (hS.mem_nhds h)
  have e : ∀ i k, Continuous fun z : Z => z i k := fun i k => by fun_prop
  have c0 : ∀ k, ContinuousAt (fun z : Z => g0 z k) z₀ := fun k => by
    unfold g0 valA valB; fun_prop
  have c1 : ∀ k, ContinuousAt (fun z : Z => g1 z k) z₀ := fun k => by
    unfold g1 valC valD; fun_prop
  have cx : ∀ j, Continuous fun z : Z => cX (z 0) j := fun j => by
    fin_cases j <;> simp [cX] <;> fun_prop
  have cy : ∀ j, Continuous fun z : Z => cY (z 1) j := fun j => by
    fin_cases j <;> simp [cY] <;> fun_prop
  have hX : cX (z₀ 0) 0 = 98 ∧ cX (z₀ 0) 1 = -2 ∧ cX (z₀ 0) 2 = 95 ∧ cX (z₀ 0) 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cX, z₀, eqV] <;> norm_num
  have hY : cY (z₀ 1) 0 = 0 ∧ cY (z₀ 1) 1 = -18 ∧ cY (z₀ 1) 2 = -9 ∧ cY (z₀ 1) 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cY, z₀, eqV] <;> norm_num
  obtain ⟨X0, X1, X2, X3⟩ := hX
  obtain ⟨Y0, Y1, Y2, Y3⟩ := hY
  have P2 : z₀ 2 2 = 1 / 3 := by simp [z₀, eqP]
  have Q2 : z₀ 3 2 = 2 / 5 := by simp [z₀, eqP]
  obtain ⟨v0, v1, v3, w0, w1, w3⟩ := g_vals
  have hden : (2 : ℝ) - (1 - z₀ 2 2) * z₀ 3 2 ≠ 0 := by rw [P2, Q2]; norm_num
  have S0 : ContinuousAt slope0 z₀ := by
    unfold slope0 cross e0
    simp only [l0, wt, Matrix.cons_val]
    have h1 := fun j => (cx j).continuousAt (x := z₀)
    have h2 := fun i k => (e i k).continuousAt (x := z₀)
    exact ((((h1 0).sub (h1 1)).sub (h1 2)).add (h1 3)).add
      (((h2 3 2).neg.mul (((h2 2 2).mul ((h1 0).sub (h1 1))).add
        ((continuousAt_const.sub (h2 2 2)).mul ((h1 2).sub (h1 3))))).div
        (continuousAt_const.sub ((continuousAt_const.sub (h2 2 2)).mul (h2 3 2))) hden)
  have S1 : ContinuousAt slope1 z₀ := by
    unfold slope1 cross e1
    simp only [l1, wt, Matrix.cons_val]
    have h1 := fun j => (cy j).continuousAt (x := z₀)
    have h2 := fun i k => (e i k).continuousAt (x := z₀)
    exact ((((h1 0).sub (h1 1)).sub (h1 2)).add (h1 3)).add
      (((continuousAt_const.sub (h2 2 2)).mul (((h2 3 2).mul ((h1 0).sub (h1 2))).add
        ((continuousAt_const.sub (h2 3 2)).mul ((h1 1).sub (h1 3))))).div
        (continuousAt_const.sub ((continuousAt_const.sub (h2 2 2)).mul (h2 3 2))) hden)
  have V0 : slope0 z₀ = -225 / 13 := by
    unfold slope0 cross e0
    simp only [l0, wt, Matrix.cons_val, X0, X1, X2, X3, P2, Q2]
    norm_num
  have V1 : slope1 z₀ = 315 / 13 := by
    unfold slope1 cross e1
    simp only [l1, wt, Matrix.cons_val, Y0, Y1, Y2, Y3, P2, Q2]
    norm_num
  have ax : ∀ i j, ContinuousAt (fun z : Z => |cX (z 0) i - cX (z 0) j|) z₀ := fun i j =>
    ((cx i).sub (cx j)).abs.continuousAt
  have ay : ∀ i j, ContinuousAt (fun z : Z => |cY (z 1) i - cY (z 1) j|) z₀ := fun i j =>
    ((cy i).sub (cy j)).abs.continuousAt
  have axc : ContinuousAt (fun z : Z => |cross (cX (z 0))|) z₀ :=
    ((((cx 0).sub (cx 1)).sub (cx 2)).add (cx 3)).abs.continuousAt
  have ayc : ContinuousAt (fun z : Z => |cross (cY (z 1))|) z₀ :=
    ((((cy 0).sub (cy 1)).sub (cy 2)).add (cy 3)).abs.continuousAt
  have i2 : ∀ i, ContinuousAt (fun z : Z => z i 2 * (1 - z i 2)) z₀ := fun i =>
    ((e i 2).mul (continuous_const.sub (e i 2))).continuousAt
  filter_upwards [hg (isOpen_Ioi (a := (1 : ℝ))) (c0 0) (by simp [v0]),
    hg (isOpen_Ioi (a := (1 : ℝ))) (c0 1) (by simp [v1]),
    hg (isOpen_Iio (a := (-1 : ℝ))) (c0 3) (by simp [v3]),
    hg (isOpen_Ioi (a := (1 : ℝ))) (c1 0) (by simp [w0]),
    hg (isOpen_Ioi (a := (1 : ℝ))) (c1 1) (by simp [w1]),
    hg (isOpen_Iio (a := (-1 : ℝ))) (c1 3) (by simp [w3]),
    hg (isOpen_Iio (a := (200 : ℝ))) (ax 0 1)
      (by simp only [X0, X1, Set.mem_Iio, abs_lt]; norm_num),
    hg (isOpen_Iio (a := (200 : ℝ))) (ax 2 3)
      (by simp only [X2, X3, Set.mem_Iio, abs_lt]; norm_num),
    hg (isOpen_Iio (a := (200 : ℝ))) axc
      (by simp only [cross, X0, X1, X2, X3, Set.mem_Iio, abs_lt]; norm_num),
    hg (isOpen_Iio (a := (200 : ℝ))) (ay 0 2)
      (by simp only [Y0, Y2, Set.mem_Iio, abs_lt]; norm_num),
    hg (isOpen_Iio (a := (200 : ℝ))) (ay 1 3)
      (by simp only [Y1, Y3, Set.mem_Iio, abs_lt]; norm_num),
    hg (isOpen_Iio (a := (200 : ℝ))) ayc
      (by simp only [cross, Y0, Y1, Y2, Y3, Set.mem_Iio, abs_lt]; norm_num),
    hg (isOpen_Ioo (a := (-20 : ℝ)) (b := -15)) S0 (by rw [V0]; constructor <;> norm_num),
    hg (isOpen_Ioo (a := (20 : ℝ)) (b := 30)) S1 (by rw [V1]; constructor <;> norm_num),
    hg (isOpen_Ioi (a := (1 / 5 : ℝ))) (i2 2) (by simp only [P2, Set.mem_Ioi]; norm_num),
    hg (isOpen_Ioi (a := (1 / 5 : ℝ))) (i2 3) (by simp only [Q2, Set.mem_Ioi]; norm_num)]
    with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- The conditions on `τ`, with `ε = e^{-1/τ}`. -/
structure Small (τ : ℝ) : Prop where
  h1 : Real.exp (-(1 / τ)) ≤ 1 / 2
  h2 : 4000 / τ * Real.exp (-(1 / τ)) ≤ 1 / 2
  h3 : (4000 / τ) ^ 2 * (Real.exp (-(1 / τ)) / τ * 2000) ≤ 1 / 2
  h4 : 12 ≤ (4000 / τ) ^ 2

theorem eventually_small : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Small τ := by
  have hinv : Tendsto (fun τ : ℝ => τ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have T := fun n : ℕ => (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hinv
  have t0 := (T 0).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  have t1 := (T 1).eventually_lt_const (show (0 : ℝ) < 1 / 8000 by norm_num)
  have t3 := (T 3).eventually_lt_const (show (0 : ℝ) < 1 / 64000000000 by norm_num)
  have t4 := hinv.eventually_ge_atTop 1
  filter_upwards [t0, t1, t3, t4] with τ h0 h1 h3 h4
  simp only [Function.comp, pow_zero, one_mul, pow_one] at h0 h1 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_div]; exact h0.le
  · rw [one_div, div_eq_mul_inv]
    linarith
  · rw [one_div, div_eq_mul_inv, div_eq_mul_inv]
    have : (4000 * τ⁻¹) ^ 2 * (Real.exp (-τ⁻¹) * τ⁻¹ * 2000) =
        32000000000 * (τ⁻¹ ^ 3 * Real.exp (-τ⁻¹)) := by ring
    rw [this]
    linarith
  · rw [div_eq_mul_inv]
    nlinarith

theorem wrong_le {τ P g : ℝ} (hτ : 0 < τ) (h0 : 0 < P) (h1 : P < 1) (hg : 1 < g)
    (h : g = τ * (Real.log P - Real.log (1 - P))) : 1 - P ≤ Real.exp (-(1 / τ)) := by
  have h2 : 0 < 1 - P := by linarith
  have hl : Real.log P < 0 := Real.log_neg h0 h1
  rw [← Real.log_le_iff_le_exp h2]
  have h3 : 1 / τ < Real.log P - Real.log (1 - P) := by
    rw [div_lt_iff₀ hτ, mul_comm, ← h]
    exact hg
  linarith

theorem wrong_le' {τ P g : ℝ} (hτ : 0 < τ) (h0 : 0 < P) (h1 : P < 1) (hg : g < -1)
    (h : g = τ * (Real.log P - Real.log (1 - P))) : P ≤ Real.exp (-(1 / τ)) := by
  have := wrong_le (P := 1 - P) (g := -g) hτ (by linarith) (by linarith) (by linarith)
    (by rw [sub_sub_cancel]; linarith)
  linarith

/-- The weights of the quadratic form. -/
def wgt (z : Z) (w : ℝ) : Fin 2 → Fin 4 → ℝ :=
  ![![w, w, slope1 z * (z 3 2 * (1 - z 3 2)), w], ![w, w, -slope0 z * (z 2 2 * (1 - z 2 2)), w]]

/-- A weighted quadratic form of the Jacobian at a rest point near the mixed equilibrium is
nonpositive. -/
theorem form_nonpos {τ : ℝ} {z : Z} (hτ : 0 < τ) (hs : Small τ) (hz : Near z)
    (h : RestSys τ (z 0) (z 1) (z 2) (z 3))
    {L : cg.StrategyProfile →L[ℝ] cg.StrategyProfile}
    (hL : HasFDerivWithinAt (sbrdVectorField cg τ) L (strategyProfiles cg) (prof (z 2) (z 3)))
    {v : cg.StrategyProfile} (hv : v ∈ tangentSpace cg) :
    ∑ i : Fin 2, ∑ k : Fin 4, wgt z ((4000 / τ) ^ 2) i k /
      sbrdWeight cg τ (prof (z 2) (z 3)) (st k) * (v i (st k) 0 * L v i (st k) 0) ≤ 0 := by
  obtain ⟨dx, dy, hdx, hdy, hg0, hg1⟩ := h.gain_deriv hv
  set x := z 0
  set y := z 1
  set p := z 2
  set q := z 3
  set ε := Real.exp (-(1 / τ))
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have ep0 : 1 - p 0 ≤ ε := wrong_le hτ (h.p0 0) (h.p1 0) hz.g00 (h.hp 0)
  have ep1 : 1 - p 1 ≤ ε := wrong_le hτ (h.p0 1) (h.p1 1) hz.g01 (h.hp 1)
  have ep3 : p 3 ≤ ε := wrong_le' hτ (h.p0 3) (h.p1 3) hz.g03 (h.hp 3)
  have eq0 : 1 - q 0 ≤ ε := wrong_le hτ (h.q0 0) (h.q1 0) hz.g10 (h.hq 0)
  have eq1 : 1 - q 1 ≤ ε := wrong_le hτ (h.q0 1) (h.q1 1) hz.g11 (h.hq 1)
  have eq3 : q 3 ≤ ε := wrong_le' hτ (h.q0 3) (h.q1 3) hz.g13 (h.hq 3)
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
  have hw2 : ∀ k, k ≠ 2 → wt p q k 2 ≤ ε := by
    intro k hk
    change (1 - p k) * q k ≤ ε
    fin_cases k
    · exact (left_le (p1 0) (h.q1 0).le).trans ep0
    · exact (left_le (p1 1) (h.q1 1).le).trans ep1
    · simp at hk
    · rw [mul_comm]
      exact (left_le (q0 3) (pl 3)).trans eq3
  have conv : ∀ {a b c : ℝ}, 0 ≤ c → 0 ≤ 1 - c → |a| < 200 → |b| < 200 →
      |c * a + (1 - c) * b| ≤ 200 := by
    intro a b c h0 h1 ha hb
    rw [abs_le]
    have := abs_lt.1 ha
    have := abs_lt.1 hb
    constructor <;> nlinarith
  have he0 : ∀ k, |e0 x p k| ≤ 200 := fun k => conv (p0 k) (p1 k) hz.x01 hz.x23
  have he1 : ∀ k, |e1 y q k| ≤ 200 := fun k => conv (q0 k) (q1 k) hz.y02 hz.y13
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
  obtain ⟨⟨R, hR1, hR2⟩, hG⟩ := lin_bound (dm := fun k => v 1 (st k) 0) hdx he0 hw0 hw1 hw2 hε0
    hs.h1 hl0 hz.xc.le
  obtain ⟨⟨R', hR1', hR2'⟩, hH⟩ := lin_bound (dm := fun k => v 0 (st k) 0) hdy he1 hw0 hw1 hw2
    hε0 hs.h1 hl1 hz.yc.le
  have quarter : ∀ a : ℝ, a * (1 - a) ≤ 1 / 4 := fun a => by nlinarith [sq_nonneg (a - 1 / 2)]
  have hre : ∀ k, k ≠ 2 → p k * (1 - p k) ≤ ε := by
    intro k hk
    fin_cases k
    · exact (mul_comm (p 0) _).trans_le ((left_le (p1 0) (h.p1 0).le).trans ep0)
    · exact (mul_comm (p 1) _).trans_le ((left_le (p1 1) (h.p1 1).le).trans ep1)
    · simp at hk
    · exact (left_le (p0 3) (pl 3)).trans ep3
  have hse : ∀ k, k ≠ 2 → q k * (1 - q k) ≤ ε := by
    intro k hk
    fin_cases k
    · exact (mul_comm (q 0) _).trans_le ((left_le (q1 0) (h.q1 0).le).trans eq0)
    · exact (mul_comm (q 1) _).trans_le ((left_le (q1 1) (h.q1 1).le).trans eq1)
    · simp at hk
    · exact (left_le (q0 3) (ql 3)).trans eq3
  have Q := quad_nonpos (dp := fun k => v 0 (st k) 0) (dq := fun k => v 1 (st k) 0)
    (G := fun k => v 1 (st k) 0 * cross (cX x) + (l0 q k 0 * dx 0 + l0 q k 1 * dx 1 +
      l0 q k 2 * dx 2 + l0 q k 3 * dx 3) / 2)
    (H := fun k => v 0 (st k) 0 * cross (cY y) + (l1 p k 0 * dy 0 + l1 p k 1 * dy 1 +
      l1 p k 2 * dy 2 + l1 p k 3 * dy 3) / 2)
    (r := fun k => p k * (1 - p k)) (s := fun k => q k * (1 - q k)) (a := slope0 z)
    (b := slope1 z) (w := (4000 / τ) ^ 2) hτ hε0 hz.s0.1.le hz.s0.2.le hz.s1.1.le hz.s1.2.le
    hz.p2.le (quarter _) hz.q2.le (quarter _) (fun k => mul_nonneg (p0 k) (p1 k))
    (fun k => mul_nonneg (q0 k) (q1 k)) hre hse hR1 hR2 hG hR1' hR2' hH rfl hs.h4 hs.h2 hs.h3
  have J := h.jacobian hτ hL hv (dg := ![fun k => v 1 (st k) 0 * cross (cX x) +
      (l0 q k 0 * dx 0 + l0 q k 1 * dx 1 + l0 q k 2 * dx 2 + l0 q k 3 * dx 3) / 2,
      fun k => v 0 (st k) 0 * cross (cY y) + (l1 p k 0 * dy 0 + l1 p k 1 * dy 1 +
      l1 p k 2 * dy 2 + l1 p k 3 * dy 3) / 2]) (fun i k => by
        fin_cases i
        · exact hg0 k
        · exact hg1 k)
  have cancel : ∀ (k : Fin 4) (c u r : ℝ), c / sbrdWeight cg τ (prof p q) (st k) *
      (u * (sbrdWeight cg τ (prof p q) (st k) * r)) = c * (u * r) := by
    intro k c u r
    have := (sbrdWeight_pos τ (prof p q) (st k)).ne'
    field_simp
  have term0 : ∀ (k : Fin 4) (c : ℝ),
      c / sbrdWeight cg τ (prof p q) (st k) * (v 0 (st k) 0 * L v 0 (st k) 0) =
        c * (v 0 (st k) 0 * (-v 0 (st k) 0 + p k * (1 - p k) / τ *
          (v 1 (st k) 0 * cross (cX x) + (l0 q k 0 * dx 0 + l0 q k 1 * dx 1 +
            l0 q k 2 * dx 2 + l0 q k 3 * dx 3) / 2))) := by
    intro k c
    have e := J 0 k
    rw [(prof_vals p q k).1] at e
    exact (congrArg (fun t => c / _ * (v 0 (st k) 0 * t)) e).trans (cancel k c _ _)
  have term1 : ∀ (k : Fin 4) (c : ℝ),
      c / sbrdWeight cg τ (prof p q) (st k) * (v 1 (st k) 0 * L v 1 (st k) 0) =
        c * (v 1 (st k) 0 * (-v 1 (st k) 0 + q k * (1 - q k) / τ *
          (v 0 (st k) 0 * cross (cY y) + (l1 p k 0 * dy 0 + l1 p k 1 * dy 1 +
            l1 p k 2 * dy 2 + l1 p k 3 * dy 3) / 2))) := by
    intro k c
    have e := J 1 k
    rw [(prof_vals p q k).2.2.1] at e
    exact (congrArg (fun t => c / _ * (v 1 (st k) 0 * t)) e).trans (cancel k c _ _)
  refine le_trans (le_of_eq ?_) Q
  rw [Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [term0, term1]
  simp only [wgt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- A rest point near the mixed equilibrium at a small `τ` is not linearly unstable. -/
theorem not_isLinearlyUnstable {τ : ℝ} {z : Z} (hτ : 0 < τ) (hs : Small τ) (hz : Near z)
    (h : RestSys τ (z 0) (z 1) (z 2) (z 3)) :
    ¬ IsLinearlyUnstable cg τ (prof (z 2) (z 3)) := by
  rintro ⟨L, hL, X, Y, hX, u, hu, w, hw, hne, hLu, hLw⟩
  have Fu := form_nonpos hτ hs hz h hL hu
  have Fw := form_nonpos hτ hs hz h hL hw
  set c : Fin 2 → Fin 4 → ℝ := fun i k => wgt z ((4000 / τ) ^ 2) i k /
    sbrdWeight cg τ (prof (z 2) (z 3)) (st k)
  have hc : ∀ i k, 0 < c i k := by
    intro i k
    refine div_pos ?_ (sbrdWeight_pos _ _ _)
    have h4 : 0 < (4000 / τ) ^ 2 := by positivity
    have a1 : 0 < slope1 z * (z 3 2 * (1 - z 3 2)) :=
      mul_pos (by linarith [hz.s1.1]) (by linarith [hz.q2])
    have a0 : 0 < -slope0 z * (z 2 2 * (1 - z 2 2)) :=
      mul_pos (by linarith [hz.s0.2]) (by linarith [hz.p2])
    fin_cases i <;> fin_cases k
    · exact h4
    · exact h4
    · exact a1
    · exact h4
    · exact h4
    · exact h4
    · exact a0
    · exact h4
  have hLu' : ∀ i k, L u i (st k) 0 = X * u i (st k) 0 - Y * w i (st k) 0 := fun i k =>
    congrFun (congrFun (congrFun hLu i) (st k)) 0
  have hLw' : ∀ i k, L w i (st k) 0 = Y * u i (st k) 0 + X * w i (st k) 0 := fun i k =>
    congrFun (congrFun (congrFun hLw i) (st k)) 0
  have hsum : ∑ i : Fin 2, ∑ k : Fin 4, c i k * (X * (u i (st k) 0 ^ 2 + w i (st k) 0 ^ 2)) ≤
      0 := by
    refine le_trans (le_of_eq ?_) (add_nonpos Fu Fw)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hLu', hLw']
    simp only [c]
    ring
  have hnn : ∀ i k, 0 ≤ c i k * (X * (u i (st k) 0 ^ 2 + w i (st k) 0 ^ 2)) := fun i k =>
    mul_nonneg (hc i k).le (mul_nonneg hX.le (by positivity))
  have hzero : ∀ i k, u i (st k) 0 = 0 ∧ w i (st k) 0 = 0 := by
    intro i k
    have h1 : c i k * (X * (u i (st k) 0 ^ 2 + w i (st k) 0 ^ 2)) ≤ 0 := by
      refine le_trans ?_ hsum
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ k : Fin 4,
        c i k * (X * (u i (st k) 0 ^ 2 + w i (st k) 0 ^ 2)))
        (fun i _ => Finset.sum_nonneg fun k _ => hnn i k) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun k =>
        c i k * (X * (u i (st k) 0 ^ 2 + w i (st k) 0 ^ 2)))
        (fun k _ => hnn i k) (Finset.mem_univ k)
    have h2 : u i (st k) 0 ^ 2 + w i (st k) 0 ^ 2 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      exact absurd h1 (not_le.2 (mul_pos (hc i k) (mul_pos hX hcon)))
    constructor <;> nlinarith [sq_nonneg (u i (st k) 0), sq_nonneg (w i (st k) 0)]
  have zero_of : ∀ {v : cg.StrategyProfile}, v ∈ tangentSpace cg →
      (∀ i k, v i (st k) 0 = 0) → v = 0 := by
    intro v hv h0
    funext i s a
    obtain ⟨k, rfl⟩ := st_surj s
    have h1 := hv i (st k)
    rw [sum_action, h0 i k, zero_add] at h1
    fin_cases a
    · exact h0 i k
    · exact h1
  rcases hne with h0 | h0
  · exact h0 (zero_of hu fun i k => (hzero i k).1)
  · exact h0 (zero_of hw fun i k => (hzero i k).2)

end LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation
