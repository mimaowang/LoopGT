module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.MixedEquilibriaUnstableRefutation.Algebra
public import LoopGT.Domains.AlgorithmicCollusion.Claims.MixedEquilibriaUnstableRefutation.Game

/-!
# Claim `mixed_equilibria_unstable_refutation`: the counterexample is regular

The subgame perfect equilibria of `cg` solve `EqSystem`, and a vector in the kernel of the
derivative of the map `M` of (25) at one of them solves `LinSystem`; so every equilibrium is
regular. `eqm` is the mixed equilibrium at which the conjecture fails: both players play `0` after
`00` and `01`, both play `1` after `11`, and after `10` they play `0` with the probabilities `1/3`
and `2/5`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation

open LoopGT.AlgorithmicCollusion Instance Matrix

theorem sum_action (f : cg.Action → ℝ) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The payoff of player `i` from the profile number `k` on. -/
def cont (τ : ℝ) (θ : cg.StrategyProfile) (i : Fin 2) (k : Fin 4) : ℝ :=
  payk i k + cg.continuationValue τ θ i (st k) / 2

/-- The gain of player `i` from action `0` over action `1` in the state `st k`. -/
def gain (τ : ℝ) (θ : cg.StrategyProfile) (i : Fin 2) (k : Fin 4) : ℝ :=
  cg.actionValue τ θ i (st k) 0 - cg.actionValue τ θ i (st k) 1

theorem gain_zero (τ : ℝ) (θ : cg.StrategyProfile) (k : Fin 4) :
    gain τ θ 0 k = θ 1 (st k) 0 * (cont τ θ 0 0 - cont τ θ 0 2) +
      θ 1 (st k) 1 * (cont τ θ 0 1 - cont τ θ 0 3) := by
  unfold gain
  rw [actionValue_zero, actionValue_zero]
  simp only [mix, cont]
  simp
  ring

theorem gain_one (τ : ℝ) (θ : cg.StrategyProfile) (k : Fin 4) :
    gain τ θ 1 k = θ 0 (st k) 0 * (cont τ θ 1 0 - cont τ θ 1 1) +
      θ 0 (st k) 1 * (cont τ θ 1 2 - cont τ θ 1 3) := by
  unfold gain
  rw [actionValue_one, actionValue_one]
  simp only [mix, cont]
  simp
  ring

/-- The derivative of the gain of player `0` along a line. -/
theorem hasDerivAt_gain_zero {τ : ℝ} {θ v : cg.StrategyProfile} {V' : cg.Player → Fin 4 → ℝ}
    (hV : ∀ i k, HasDerivAt (fun t : ℝ => cg.continuationValue τ (θ + t • v) i (st k)) (V' i k) 0)
    (k : Fin 4) :
    HasDerivAt (fun t : ℝ => gain τ (θ + t • v) 0 k)
      (v 1 (st k) 0 * (cont τ θ 0 0 - cont τ θ 0 2) +
        v 1 (st k) 1 * (cont τ θ 0 1 - cont τ θ 0 3) +
        (θ 1 (st k) 0 * (V' 0 0 - V' 0 2) + θ 1 (st k) 1 * (V' 0 1 - V' 0 3)) / 2) 0 := by
  have hc : ∀ j, HasDerivAt (fun t : ℝ => cont τ (θ + t • v) 0 j) (V' 0 j / 2) 0 := fun j =>
    ((hV 0 j).div_const 2).const_add _
  have h := ((hasDerivAt_line θ v 1 (st k) 0).mul ((hc 0).sub (hc 2))).add
    ((hasDerivAt_line θ v 1 (st k) 1).mul ((hc 1).sub (hc 3)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp
    ring
  · exact gain_zero τ _ k

/-- The derivative of the gain of player `1` along a line. -/
theorem hasDerivAt_gain_one {τ : ℝ} {θ v : cg.StrategyProfile} {V' : cg.Player → Fin 4 → ℝ}
    (hV : ∀ i k, HasDerivAt (fun t : ℝ => cg.continuationValue τ (θ + t • v) i (st k)) (V' i k) 0)
    (k : Fin 4) :
    HasDerivAt (fun t : ℝ => gain τ (θ + t • v) 1 k)
      (v 0 (st k) 0 * (cont τ θ 1 0 - cont τ θ 1 1) +
        v 0 (st k) 1 * (cont τ θ 1 2 - cont τ θ 1 3) +
        (θ 0 (st k) 0 * (V' 1 0 - V' 1 1) + θ 0 (st k) 1 * (V' 1 2 - V' 1 3)) / 2) 0 := by
  have hc : ∀ j, HasDerivAt (fun t : ℝ => cont τ (θ + t • v) 1 j) (V' 1 j / 2) 0 := fun j =>
    ((hV 1 j).div_const 2).const_add _
  have h := ((hasDerivAt_line θ v 0 (st k) 0).mul ((hc 0).sub (hc 1))).add
    ((hasDerivAt_line θ v 0 (st k) 1).mul ((hc 2).sub (hc 3)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp
    ring
  · exact gain_one τ _ k

/-! ## The system of an equilibrium -/

theorem payk_vals : payk 0 0 = 49 ∧ payk 0 1 = -51 ∧ payk 0 2 = 76 ∧ payk 0 3 = 0 ∧
    payk 1 0 = 0 ∧ payk 1 1 = -18 ∧ payk 1 2 = -6 ∧ payk 1 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [payk, pay, pr]

/-- The probability of action `0` of player `i` in the state `st k`. -/
def prob (θ : cg.StrategyProfile) (i : Fin 2) (k : Fin 4) : ℝ := θ i (st k) 0

theorem prob_one {θ : cg.StrategyProfile} (hθ : cg.IsStrategyProfile θ) (i : Fin 2)
    (k : Fin 4) : θ i (st k) 1 = 1 - prob θ i k := by
  have := (hθ i (st k)).2
  rw [Fin.sum_univ_two] at this
  unfold prob
  linarith

/-- The continuation payoff of the unperturbed game in the state `st k`. -/
def val (θ : cg.StrategyProfile) (i : Fin 2) (k : Fin 4) : ℝ := cg.continuationValue 0 θ i (st k)

theorem actionValues {θ : cg.StrategyProfile} (hθ : cg.IsStrategyProfile θ) (k : Fin 4) :
    cg.actionValue 0 θ 0 (st k) 0 = valA (val θ 0) (prob θ 1 k) ∧
    cg.actionValue 0 θ 0 (st k) 1 = valB (val θ 0) (prob θ 1 k) ∧
    cg.actionValue 0 θ 1 (st k) 0 = valC (val θ 1) (prob θ 0 k) ∧
    cg.actionValue 0 θ 1 (st k) 1 = valD (val θ 1) (prob θ 0 k) := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := payk_vals
  have h0 := prob_one hθ 0 k
  have h1 := prob_one hθ 1 k
  rw [actionValue_zero, actionValue_zero, actionValue_one, actionValue_one]
  simp only [mix, entropyCost_zero, h0, h1, a0, a1, a2, a3, b0, b1, b2, b3]
  unfold valA valB valC valD val prob
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

theorem eqSystem_of_isSPE {θ : cg.StrategyProfile} (h : cg.IsSPE 0 θ) :
    EqSystem (prob θ 0) (prob θ 1) (val θ 0) (val θ 1) := by
  have hθ := h.1
  have hle : ∀ (i : cg.Player) (k : Fin 4) (a : cg.Action),
      cg.actionValue 0 θ i (st k) a ≤ val θ i k := by
    intro i k a
    have h1 := objective_le_of_isSPE cg_valid h i (st k) (cg.isStrategy_pureStrategy a (st k))
    have h2 := continuationValue_eq_objective hθ cg_valid 0 i (st k)
    unfold val
    rw [h2, entropyCost_zero, add_zero]
    refine le_trans (le_of_eq ?_) h1
    simp [smoothedObjective, entropyCost_zero, pureStrategy]
  have hsum : ∀ (i : cg.Player) (k : Fin 4), val θ i k =
      prob θ i k * cg.actionValue 0 θ i (st k) 0 +
        (1 - prob θ i k) * cg.actionValue 0 θ i (st k) 1 := by
    intro i k
    unfold val
    rw [continuationValue_eq_sum_actionValue hθ cg_valid 0 i (st k), Fin.sum_univ_two,
      prob_one hθ i k]
    rfl
  have hp1 : ∀ i k, prob θ i k ≤ 1 := fun i k => (hθ i (st k)).le_one 0
  have hp0 : ∀ i k, 0 ≤ prob θ i k := fun i k => (hθ i (st k)).1 0
  refine ⟨hp0 0, hp1 0, hp0 1, hp1 1, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_,
    fun k => ?_, fun k => ?_⟩
  · rw [← (actionValues hθ k).1, ← (actionValues hθ k).2.1]
    exact hsum 0 k
  · rw [← (actionValues hθ k).1]
    exact hle 0 k 0
  · rw [← (actionValues hθ k).2.1]
    exact hle 0 k 1
  · rw [← (actionValues hθ k).2.2.1, ← (actionValues hθ k).2.2.2]
    exact hsum 1 k
  · rw [← (actionValues hθ k).2.2.1]
    exact hle 1 k 0
  · rw [← (actionValues hθ k).2.2.2]
    exact hle 1 k 1

/-! ## Regularity -/

/-- The reference actions: `1` where it has a positive probability, and `0` elsewhere. -/
def refA (θ : cg.StrategyProfile) (i : cg.Player) (s : cg.State) : cg.Action :=
  if 0 < θ i s 1 then 1 else 0

theorem refA_pos {θ : cg.StrategyProfile} (hθ : cg.IsStrategyProfile θ) (i : cg.Player)
    (s : cg.State) : 0 < θ i s (refA θ i s) := by
  unfold refA
  split_ifs with h
  · exact h
  · have h1 := (hθ i s).2
    have h2 := (hθ i s).1 1
    rw [Fin.sum_univ_two] at h1
    push Not at h
    linarith

theorem differentiableAt_entropyCost_zero (θ : cg.StrategyProfile) (i : cg.Player)
    (s : cg.State) :
    DifferentiableAt ℝ (fun θ : cg.StrategyProfile => cg.entropyCost 0 (θ i s)) θ := by
  simp only [entropyCost_zero]
  exact differentiableAt_const _

theorem differentiableAt_actionValue {θ : cg.StrategyProfile} (hdet : (resolvent θ).det ≠ 0)
    (i : cg.Player) (s : cg.State) (a : cg.Action) :
    DifferentiableAt ℝ (fun θ : cg.StrategyProfile => cg.actionValue 0 θ i s a) θ := by
  have hV := differentiableAt_value hdet (differentiableAt_entropyCost_zero θ)
  have hV' : ∀ i k, DifferentiableAt ℝ (fun θ => payk i k +
      cg.continuationValue 0 θ i (st k) / 2) θ := fun i k => by
    simpa only [div_eq_mul_inv] using
      ((hV i (st k)).mul_const (2⁻¹ : ℝ)).const_add (payk i k)
  have he := fun i s => differentiable_entry i s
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

theorem differentiableAt_regularityMap {θ : cg.StrategyProfile} (hdet : (resolvent θ).det ≠ 0)
    (ref : cg.Player → cg.State → cg.Action) :
    DifferentiableAt ℝ (cg.regularityMap ref) θ := by
  refine differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun s =>
    differentiableAt_pi.2 fun a => ?_
  unfold Instance.regularityMap
  split_ifs
  · simp only [sum_action]
    fun_prop
  · exact (differentiable_entry i s a).differentiableAt.mul
      ((differentiableAt_actionValue hdet i s a).sub (differentiableAt_actionValue hdet i s _))

/-- What a vector in the kernel of the derivative of `M` satisfies for one player in one state:
`dg` is the derivative of her gain from action `0`. -/
theorem kernel_entry {θ v : cg.StrategyProfile} (hθ : cg.IsStrategyProfile θ)
    (hdiff : DifferentiableAt ℝ (cg.regularityMap (refA θ)) θ)
    (hv : fderiv ℝ (cg.regularityMap (refA θ)) θ v = 0) (i : Fin 2) (k : Fin 4) {dg : ℝ}
    (hdg : HasDerivAt (fun t : ℝ => gain 0 (θ + t • v) i k) dg 0) :
    v i (st k) 1 = -v i (st k) 0 ∧
      ((prob θ i k < 1 ∧ v i (st k) 0 * gain 0 θ i k + prob θ i k * dg = 0) ∨
        (prob θ i k = 1 ∧ v i (st k) 0 * gain 0 θ i k = 0)) := by
  have hline : HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have h0 : HasDerivAt (fun t : ℝ => cg.regularityMap (refA θ) (θ + t • v)) 0 0 := by
    have h1 : HasFDerivAt (cg.regularityMap (refA θ))
        (fderiv ℝ (cg.regularityMap (refA θ)) θ) (θ + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => θ + t • v) (0 : ℝ) h1 hline
    rwa [hv] at h2
  have hc : ∀ a, HasDerivAt
      (fun t : ℝ => cg.regularityMap (refA θ) (θ + t • v) i (st k) a) 0 0 := fun a =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 h0 i) (st k)) a
  have hs : HasDerivAt (fun t : ℝ => ∑ a, (θ + t • v) i (st k) a - 1)
      (v i (st k) 0 + v i (st k) 1) 0 := by
    simp only [sum_action]
    exact ((hasDerivAt_line θ v i (st k) 0).add (hasDerivAt_line θ v i (st k) 1)).sub_const 1
  have hone := prob_one hθ i k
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

theorem isRegularGame : cg.IsRegularGame := by
  intro θ hspe
  have hθ := hspe.1
  have hdet := det_ne_zero hθ
  have hdiff := differentiableAt_regularityMap hdet (refA θ)
  have hsys := eqSystem_of_isSPE hspe
  refine ⟨hspe, refA θ, refA_pos hθ, hdiff, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨V', hV', hVeq⟩ := exists_value_deriv (τ := 0) (E' := fun _ _ => 0) v hdet
    (differentiableAt_entropyCost_zero θ)
    (fun i s => by simpa only [entropyCost_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have k0 := fun k => kernel_entry hθ hdiff hv 0 k (hasDerivAt_gain_zero hV' k)
  have k1 := fun k => kernel_entry hθ hdiff hv 1 k (hasDerivAt_gain_one hV' k)
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := payk_vals
  have g0 : ∀ k, gain 0 θ 0 k = valA (val θ 0) (prob θ 1 k) - valB (val θ 0) (prob θ 1 k) :=
    fun k => by unfold gain; rw [(actionValues hθ k).1, (actionValues hθ k).2.1]
  have g1 : ∀ k, gain 0 θ 1 k = valC (val θ 1) (prob θ 0 k) - valD (val θ 1) (prob θ 0 k) :=
    fun k => by unfold gain; rw [(actionValues hθ k).2.2.1, (actionValues hθ k).2.2.2]
  have d0 : ∀ k, (v 1 (st k) 0 * (cont 0 θ 0 0 - cont 0 θ 0 2) +
        v 1 (st k) 1 * (cont 0 θ 0 1 - cont 0 θ 0 3) +
        (θ 1 (st k) 0 * (V' 0 0 - V' 0 2) + θ 1 (st k) 1 * (V' 0 1 - V' 0 3)) / 2) =
      dvalA (val θ 0) (V' 0) (prob θ 1 k) (v 1 (st k) 0) -
        dvalB (val θ 0) (V' 0) (prob θ 1 k) (v 1 (st k) 0) := by
    intro k
    rw [(k1 k).1, prob_one hθ 1 k]
    simp only [cont, a0, a1, a2, a3]
    unfold dvalA dvalB val prob
    ring
  have d1 : ∀ k, (v 0 (st k) 0 * (cont 0 θ 1 0 - cont 0 θ 1 1) +
        v 0 (st k) 1 * (cont 0 θ 1 2 - cont 0 θ 1 3) +
        (θ 0 (st k) 0 * (V' 1 0 - V' 1 1) + θ 0 (st k) 1 * (V' 1 2 - V' 1 3)) / 2) =
      dvalC (val θ 1) (V' 1) (prob θ 0 k) (v 0 (st k) 0) -
        dvalD (val θ 1) (V' 1) (prob θ 0 k) (v 0 (st k) 0) := by
    intro k
    rw [(k0 k).1, prob_one hθ 0 k]
    simp only [cont, b0, b1, b2, b3]
    unfold dvalC dvalD val prob
    ring
  have hlin : LinSystem (prob θ 0) (prob θ 1) (val θ 0) (val θ 1)
      (fun k => v 0 (st k) 0) (fun k => v 1 (st k) 0) (V' 0) (V' 1) := by
    refine ⟨fun k => ?_, fun k => ?_, fun k hne => ?_, fun k he => ?_, fun k hne => ?_,
      fun k he => ?_⟩
    · rw [hVeq 0 k]
      simp only [mix, (k0 k).1, (k1 k).1, prob_one hθ 0 k, prob_one hθ 1 k, a0, a1, a2, a3]
      unfold dvalA dvalB valA valB val prob
      ring
    · rw [hVeq 1 k]
      simp only [mix, (k0 k).1, (k1 k).1, prob_one hθ 0 k, prob_one hθ 1 k, b0, b1, b2, b3]
      unfold dvalC dvalD valC valD val prob
      ring
    · have hk := (k0 k).2
      rw [d0 k, g0 k] at hk
      have hne' := sub_ne_zero.2 hne
      rcases hk with ⟨hlt, hk⟩ | ⟨-, hk⟩
      · have hp : prob θ 0 k = 0 := by
          rcases lt_or_gt_of_ne hne with hc | hc
          · exact hsys.p_eq_zero hc
          · exact absurd (hsys.p_eq_one hc) hlt.ne
        rw [hp, zero_mul, add_zero] at hk
        exact EqSystem.mul_eq_zero_left hk hne'
      · exact EqSystem.mul_eq_zero_left hk hne'
    · have hk := (k0 k).2
      rw [d0 k, g0 k, sub_eq_zero.2 he] at hk
      have hn := (hsys.nondegenerate k).1 he
      rcases hk with ⟨-, hk⟩ | ⟨hp, -⟩
      · rw [mul_zero, zero_add] at hk
        exact sub_eq_zero.1 ((mul_eq_zero.1 hk).resolve_left hn.1.ne')
      · exact absurd hp hn.2.ne
    · have hk := (k1 k).2
      rw [d1 k, g1 k] at hk
      have hne' := sub_ne_zero.2 hne
      rcases hk with ⟨hlt, hk⟩ | ⟨-, hk⟩
      · have hp : prob θ 1 k = 0 := by
          rcases lt_or_gt_of_ne hne with hc | hc
          · exact hsys.q_eq_zero hc
          · exact absurd (hsys.q_eq_one hc) hlt.ne
        rw [hp, zero_mul, add_zero] at hk
        exact EqSystem.mul_eq_zero_left hk hne'
      · exact EqSystem.mul_eq_zero_left hk hne'
    · have hk := (k1 k).2
      rw [d1 k, g1 k, sub_eq_zero.2 he] at hk
      have hn := (hsys.nondegenerate k).2 he
      rcases hk with ⟨-, hk⟩ | ⟨hp, -⟩
      · rw [mul_zero, zero_add] at hk
        exact sub_eq_zero.1 ((mul_eq_zero.1 hk).resolve_left hn.1.ne')
      · exact absurd hp hn.2.ne
  have hz := fun k => hsys.kernel hlin k
  funext i s a
  obtain ⟨k, rfl⟩ := st_surj s
  have z0 : v 0 (st k) 0 = 0 := (hz k).1
  have z1 : v 1 (st k) 0 = 0 := (hz k).2
  have z2 := (k0 k).1
  have z3 := (k1 k).1
  rw [z0, neg_zero] at z2
  rw [z1, neg_zero] at z3
  fin_cases i <;> fin_cases a
  · exact z0
  · exact z2
  · exact z1
  · exact z3

/-! ## The mixed equilibrium -/

/-- The strategy profile with the probabilities `P i k` of action `0` in the state `st k`. -/
def ofProb (P : Fin 2 → Fin 4 → ℝ) : cg.StrategyProfile :=
  fun i s a => if a = 0 then P i (stEquiv.symm s) else 1 - P i (stEquiv.symm s)

theorem symm_st (k : Fin 4) : stEquiv.symm (st k) = k :=
  stEquiv.symm_apply_apply k

theorem ofProb_zero (P : Fin 2 → Fin 4 → ℝ) (i : Fin 2) (k : Fin 4) :
    ofProb P i (st k) 0 = P i k := by
  simp [ofProb, symm_st]

theorem ofProb_one (P : Fin 2 → Fin 4 → ℝ) (i : Fin 2) (k : Fin 4) :
    ofProb P i (st k) 1 = 1 - P i k := by
  simp [ofProb, symm_st]

theorem ofProb_isStrategyProfile {P : Fin 2 → Fin 4 → ℝ} (h0 : ∀ i k, 0 ≤ P i k)
    (h1 : ∀ i k, P i k ≤ 1) : cg.IsStrategyProfile (ofProb P) := by
  intro i s
  obtain ⟨k, rfl⟩ := st_surj s
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases a
    · exact (h0 i k).trans_eq (ofProb_zero P i k).symm
    · exact (sub_nonneg.2 (h1 i k)).trans_eq (ofProb_one P i k).symm
  · rw [Fin.sum_univ_two, ofProb_zero, ofProb_one]
    ring

/-- The probabilities of action `0` in the mixed equilibrium. -/
def eqP : Fin 2 → Fin 4 → ℝ := ![![1, 1, 1 / 3, 0], ![1, 1, 2 / 5, 0]]

/-- The mixed equilibrium at which the conjecture fails. -/
def eqm : cg.StrategyProfile := ofProb eqP

theorem eqP_bounds (i : Fin 2) (k : Fin 4) : 0 ≤ eqP i k ∧ eqP i k ≤ 1 := by
  fin_cases i <;> fin_cases k <;> simp [eqP] <;> norm_num

theorem eqm_isStrategyProfile : cg.IsStrategyProfile eqm :=
  ofProb_isStrategyProfile (fun i k => (eqP_bounds i k).1) fun i k => (eqP_bounds i k).2

/-- The continuation payoffs of the mixed equilibrium. -/
def eqV : Fin 2 → Fin 4 → ℝ := ![![98, 98, 38, 0], ![0, 0, -6, 0]]

theorem eqm_value (i : Fin 2) (k : Fin 4) : val eqm i k = eqV i k := by
  have h : cg.continuationValue 0 eqm i = fun s => eqV i (stEquiv.symm s) := by
    refine continuationValue_eq_of_bellman cg_valid eqm_isStrategyProfile 0 i fun s => ?_
    obtain ⟨k, rfl⟩ := st_surj s
    rw [bellman_rhs, entropyCost_zero]
    obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := payk_vals
    simp only [mix, eqm, ofProb_zero, ofProb_one, symm_st]
    fin_cases i <;> fin_cases k <;>
      simp [eqP, eqV, a0, a1, a2, a3, b0, b1, b2, b3] <;> norm_num
  unfold val
  rw [h]
  simp [symm_st]

theorem eqm_isSPE : cg.IsSPE 0 eqm := by
  refine isSPE_of_objective_le cg_valid eqm_isStrategyProfile fun i s y hy => ?_
  obtain ⟨k, rfl⟩ := st_surj s
  have hy0 := hy.1 0
  have hy1 := hy.1 1
  have hys := hy.2
  rw [Fin.sum_univ_two] at hys
  obtain ⟨e0, e1, e2, e3⟩ := actionValues eqm_isStrategyProfile k
  unfold smoothedObjective
  simp only [sum_action, entropyCost_zero, sub_zero]
  have p0 : ∀ i, prob eqm i k = eqP i k := fun i => ofProb_zero eqP i k
  have q0 : ∀ i, eqm i (st k) 0 = eqP i k := fun i => ofProb_zero eqP i k
  have q1 : ∀ i, eqm i (st k) 1 = 1 - eqP i k := fun i => ofProb_one eqP i k
  have hV : ∀ i, val eqm i = eqV i := fun i => funext (eqm_value i)
  fin_cases i
  · simp only [Fin.zero_eta, e0, e1, p0, q0, q1, hV]
    fin_cases k <;> simp [valA, valB, eqP, eqV] <;> linarith
  · simp only [Fin.mk_one, e2, e3, p0, q0, q1, hV]
    fin_cases k <;> simp [valC, valD, eqP, eqV] <;> linarith

theorem eqm_not_isPure : ¬ cg.IsPure eqm := by
  intro h
  have := h.2 0 (st 2) 0
  rw [eqm, ofProb_zero] at this
  simp [eqP] at this

end LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation
