module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PureEquilibriaSbrdStable.Local

/-!
# Claim `pure_equilibria_sbrd_stable`: regular and strict

The continuation payoffs and the action values are differentiable at a strategy profile wherever the
entropy terms are: at every profile for `τ = 0`, and at interior ones for `τ > 0`. At a pure profile
the derivative of the map `M` of [CCPW26], Definition 4, is explicit (`hasFDerivAt_regularityMap`):
in the row of an unused action `a` it is the entry `a` times the gap between the action value of `a`
and that of the action played. So it is injective if and only if no gap vanishes. This is U.
Doraszelski and J. F. Escobar, Theoretical Economics 5 (2010), Proposition 1, for pure profiles.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable

open LoopGT.AlgorithmicCollusion Instance Matrix

/-! ## Differentiability -/

section Diff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : Type*} [Fintype n]
  [DecidableEq n]

theorem differentiableAt_prod {ι : Type*} (S : Finset ι) {f : ι → E → ℝ} {e : E}
    (hf : ∀ j, DifferentiableAt ℝ (f j) e) : DifferentiableAt ℝ (fun x => ∏ j ∈ S, f j x) e := by
  classical
  exact (HasFDerivAt.finsetProd (u := S) (g := f) fun j _ => (hf j).hasFDerivAt).differentiableAt

theorem differentiableAt_det {A : E → Matrix n n ℝ} {e : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) e) :
    DifferentiableAt ℝ (fun x => (A x).det) e := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_smul ?_ _
  exact differentiableAt_prod _ fun i => hA (σ i) i

theorem differentiableAt_inv_mulVec {A : E → Matrix n n ℝ} {r : E → n → ℝ} {e : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) e)
    (hr : ∀ i, DifferentiableAt ℝ (fun x => r x i) e) (hdet : (A e).det ≠ 0) (i : n) :
    DifferentiableAt ℝ (fun x => ((A x)⁻¹ *ᵥ r x) i) e := by
  have h : (fun x => ((A x)⁻¹ *ᵥ r x) i) =
      fun x => ((A x).det)⁻¹ * ∑ j, (A x).adjugate i j * r x j := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [h]
  refine ((differentiableAt_det hA).inv hdet).mul ?_
  refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.mul ?_ (hr j)
  simp only [Matrix.adjugate_apply]
  refine differentiableAt_det fun a b => ?_
  by_cases hab : a = j
  · subst hab
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne hab]
    exact hA a b

end Diff

variable {G : Instance}

/-- The entry `(i, s, a)` of an array, as a continuous linear map. -/
def entryL (G : Instance) (i : G.Player) (s : G.State) (a : G.Action) :
    G.StrategyProfile →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Action => ℝ) a).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.State => G.Action → ℝ) s).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G.Player => G.Strategy) i))

theorem entryL_apply (i : G.Player) (s : G.State) (a : G.Action) (v : G.StrategyProfile) :
    entryL G i s a v = v i s a := rfl

theorem hasFDerivAt_entry (θ : G.StrategyProfile) (i : G.Player) (s : G.State) (a : G.Action) :
    HasFDerivAt (fun q : G.StrategyProfile => q i s a) (entryL G i s a) θ :=
  (entryL G i s a).hasFDerivAt

theorem differentiableAt_entry (θ : G.StrategyProfile) (i : G.Player) (s : G.State) (a : G.Action) :
    DifferentiableAt ℝ (fun q : G.StrategyProfile => q i s a) θ := by
  fun_prop

theorem differentiableAt_transitionMatrix (θ : G.StrategyProfile) (s s' : G.State) :
    DifferentiableAt ℝ (fun q : G.StrategyProfile => G.transitionMatrix q s s') θ := by
  unfold transitionMatrix profileProb
  exact DifferentiableAt.fun_sum fun a _ =>
    (differentiableAt_prod _ fun j => differentiableAt_entry θ j s (a j)).const_mul _

theorem differentiableAt_value (hG : G.Valid) {τ : ℝ} {θ : G.StrategyProfile}
    (hθ : G.IsStrategyProfile θ)
    (hE : ∀ i s, DifferentiableAt ℝ (fun q : G.StrategyProfile => G.entropyCost τ (q i s)) θ)
    (i : G.Player) (s : G.State) :
    DifferentiableAt ℝ (fun q : G.StrategyProfile => G.continuationValue τ q i s) θ := by
  have hdet : (1 - G.discount • G.transitionMatrix θ).det ≠ 0 := by
    have h := (neumann (isStochastic_transitionMatrix hθ) hG.discount_nonneg
      hG.discount_lt_one).2.1
    intro h0
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  refine differentiableAt_inv_mulVec (A := fun q => 1 - G.discount • G.transitionMatrix q)
    (r := fun q s => G.perturbedPayoff τ q i s) (fun s s' => ?_) (fun s => ?_) hdet s
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((differentiableAt_transitionMatrix θ s s').const_mul _).const_sub _
  · unfold perturbedPayoff expectedPayoff profileProb
    exact DifferentiableAt.fun_sub (DifferentiableAt.fun_sum fun a _ =>
      (differentiableAt_prod _ fun j => differentiableAt_entry θ j s (a j)).mul_const _) (hE i s)

theorem differentiableAt_core (hG : G.Valid) {τ : ℝ} {θ : G.StrategyProfile}
    (hθ : G.IsStrategyProfile θ)
    (hE : ∀ i s, DifferentiableAt ℝ (fun q : G.StrategyProfile => G.entropyCost τ (q i s)) θ)
    (i : G.Player) (s : G.State) (a : G.Action) :
    DifferentiableAt ℝ (fun q : G.StrategyProfile => core G τ q i s a) θ := by
  unfold core follow
  refine DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_mul ?_
    (((differentiableAt_value hG hθ hE i (G.next s b)).const_mul _).const_add _)
  unfold deviationProb
  split_ifs
  · exact differentiableAt_prod _ fun j => differentiableAt_entry θ j s (b j)
  · exact differentiableAt_const _

theorem differentiableAt_actionValue_zero (hG : G.Valid) {θ : G.StrategyProfile}
    (hθ : G.IsStrategyProfile θ) (i : G.Player) (s : G.State) (a : G.Action) :
    DifferentiableAt ℝ (fun q : G.StrategyProfile => G.actionValue 0 q i s a) θ := by
  simp only [actionValue_eq_core, entropyCost_zero, sub_zero]
  refine differentiableAt_core hG hθ (fun i s => ?_) i s a
  simp only [entropyCost_zero]
  exact differentiableAt_const _

/-! ## The map `M` at a pure profile -/

/-- The derivative of `M` at a profile that plays `e s i` for sure, with the reference actions
`e s i`. -/
theorem hasFDerivAt_regularityMap (hG : G.Valid) {θ : G.StrategyProfile}
    {e : G.State → G.Profile} (he : PlaysProfile θ e) :
    ∃ L : G.StrategyProfile →L[ℝ] G.StrategyProfile,
      HasFDerivAt (G.regularityMap fun i s => e s i) L θ ∧ ∀ v i s a, L v i s a =
        if a = e s i then ∑ b, v i s b
        else v i s a * (G.actionValue 0 θ i s a - G.actionValue 0 θ i s (e s i)) := by
  have hθ := he.isStrategyProfile
  have key : ∀ i s a, ∃ l : G.StrategyProfile →L[ℝ] ℝ,
      HasFDerivAt (fun q => G.regularityMap (fun i s => e s i) q i s a) l θ ∧
        ∀ v, l v = if a = e s i then ∑ b, v i s b
          else v i s a * (G.actionValue 0 θ i s a - G.actionValue 0 θ i s (e s i)) := by
    intro i s a
    have pr := hasFDerivAt_entry θ i s
    unfold regularityMap
    by_cases ha : a = e s i
    · simp only [ha, ite_true]
      refine ⟨_, (HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => pr b).sub_const 1, fun v => ?_⟩
      simp [entryL_apply]
    · simp only [ha, ite_false]
      have hQ := ((differentiableAt_actionValue_zero hG hθ i s a).fun_sub
        (differentiableAt_actionValue_zero hG hθ i s (e s i))).hasFDerivAt
      refine ⟨_, (pr a).mul hQ, fun v => ?_⟩
      have h0 : θ i s a = 0 := by rw [he i s a, ite_eq_right ha]
      simp [h0, mul_comm, entryL_apply]
  choose l hl hl' using key
  exact ⟨ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun s =>
    ContinuousLinearMap.pi fun a => l i s a,
    hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun s => hasFDerivAt_pi.2 fun a => hl i s a,
    fun v i s a => hl' i s a v⟩

theorem exists_playsProfile {θ : G.StrategyProfile} (h : G.IsPure θ) :
    ∃ e : G.State → G.Profile, PlaysProfile θ e := by
  have h1 : ∀ i s, ∃ a, θ i s a = 1 := by
    intro i s
    by_contra hc
    push Not at hc
    have h0 : ∀ a, θ i s a = 0 := fun a => (h.2 i s a).resolve_right (hc a)
    have := (h.1 i s).2
    simp [h0] at this
  choose e he using h1
  refine ⟨fun s i => e i s, fun i s a => ?_⟩
  split_ifs with ha
  · rw [ha]; exact he i s
  · refine (h.2 i s a).resolve_right fun h1 => ?_
    have h2 := (h.1 i s).2
    have h3 : θ i s a + θ i s (e i s) ≤ ∑ b, θ i s b := by
      rw [← Finset.sum_pair ha]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun b _ _ => (h.1 i s).1 b
    rw [h1, he i s, h2] at h3
    norm_num at h3

theorem IsStrictPure.isSPE (hG : G.Valid) {θ : G.StrategyProfile} (h : IsStrictPure G θ) :
    G.IsSPE 0 θ := by
  obtain ⟨e, he, hs⟩ := h
  refine (PlaysProfile.isSPE_iff (e := e) hG he).2 fun i s a => ?_
  by_cases ha : a = e s i
  · rw [ha]
  · exact (hs i s a ha).le

theorem IsStrictPure.isPure {θ : G.StrategyProfile} (h : IsStrictPure G θ) : G.IsPure θ := by
  obtain ⟨e, he, -⟩ := h
  exact PlaysProfile.isPure (e := e) he

/-- A strict pure profile is a regular equilibrium. -/
theorem IsStrictPure.isRegular (hG : G.Valid) {θ : G.StrategyProfile} (h : IsStrictPure G θ) :
    G.IsRegularEquilibrium θ := by
  have hspe := h.isSPE hG
  obtain ⟨e, he, hs⟩ := h
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_regularityMap (e := e) hG he
  refine ⟨hspe, fun i s => e s i, fun i s => by rw [he]; simp, hL.differentiableAt, ?_⟩
  rw [hL.fderiv]
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  have h0 : ∀ i s a, a ≠ e s i → v i s a = 0 := fun i s a ha => by
    have := hLv v i s a
    rw [hv, ite_eq_right ha] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (sub_ne_zero.2 (hs i s a ha).ne)
  funext i s a
  by_cases ha : a = e s i
  · have := hLv v i s a
    rw [hv, ite_eq_left ha,
      Finset.sum_eq_single (e s i) (fun b _ hb => h0 i s b hb) (by simp)] at this
    rw [ha]
    exact this.symm
  · exact h0 i s a ha

/-- A pure regular equilibrium is strict. -/
theorem isStrictPure_of_regular (hG : G.Valid) {θ : G.StrategyProfile} (hp : G.IsPure θ)
    (h : G.IsRegularEquilibrium θ) : IsStrictPure G θ := by
  obtain ⟨e, he⟩ := exists_playsProfile hp
  obtain ⟨hspe, ref, href, -, hinj⟩ := h
  have hr : ref = fun i s => e s i := by
    funext i s
    by_contra hc
    have := href i s
    rw [he i s (ref i s), ite_eq_right hc] at this
    exact lt_irrefl _ this
  subst hr
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_regularityMap hG he
  rw [hL.fderiv] at hinj
  have hle := (he.isSPE_iff hG).1 hspe
  refine ⟨e, he, fun i s a ha => (hle i s a).lt_of_ne fun heq => ?_⟩
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj
  obtain ⟨v, hv⟩ := hsurj fun _ _ _ => 1
  have := hLv v i s a
  rw [hv, ite_eq_right ha, heq, sub_self, mul_zero] at this
  exact one_ne_zero this

end LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable
