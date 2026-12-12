module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.Basic

/-!
# Calibration of `mixed_equilibria_unstable`: the instance **Coord**

In **Coord** (`coordGame c m`, `δ = 0`) the action value of `a` for player `i` is
`c θ^{-i}_{a|s}` minus the entropy cost of `θ^i_s`, at every array `θ`, so the smoothed best
response is the logit of `c θ^{-i}_s / τ`. With recall `0` the vector field of (SBRD) is
`B̃(τ; θ) - θ`, differentiable everywhere. At the profile `P(x₀, x₁)`, in which player `i` plays
action `0` with probability `x_i`, it is `(h(x₁) - x₀) e_0 + (h(x₀) - x₁) e_1`, where
`h(x) = e^{c x / τ} / (e^{c x / τ} + e^{c (1 - x) / τ})`; hence at `binaryProfile p` the
derivative of the field acts on `e_0`, `e_1` by `[[-1, k], [k, -1]]` with `k = h'(p)`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration

open LoopGT.AlgorithmicCollusion Instance Matrix

/-! ## Sums over the profiles of two players with two actions -/

theorem sum_profile_two (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ b, f b = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem coord_erase_zero (c : ℝ) (m : ℕ) :
    (Finset.univ : Finset (coordGame c m).Player).erase 0 = {1} := by
  ext j; fin_cases j <;> simp

theorem coord_erase_one (c : ℝ) (m : ℕ) :
    (Finset.univ : Finset (coordGame c m).Player).erase 1 = {0} := by
  ext j; fin_cases j <;> simp

theorem coord_valid (c : ℝ) (m : ℕ) : (coordGame c m).Valid :=
  ⟨le_rfl, by norm_num, le_rfl, one_pos⟩

/-! ## Action values and the smoothed best response -/

/-- In **Coord** the action value of `a` for player `i` is `c θ^{-i}_{a|s}` minus the entropy
cost of `θ^i_s`, at every array `θ`. -/
theorem coord_actionValue (c τ : ℝ) (m : ℕ) (θ : (coordGame c m).StrategyProfile)
    (i : (coordGame c m).Player) (s : (coordGame c m).State) (a : (coordGame c m).Action) :
    (coordGame c m).actionValue τ θ i s a =
      c * θ (1 - i) s a - (coordGame c m).entropyCost τ (θ i s) := by
  unfold Instance.actionValue Instance.deviationProb
  simp only [zero_mul, add_zero]
  rw [sum_profile_two]
  fin_cases i <;> fin_cases a <;> simp [coord_erase_zero, coord_erase_one] <;> ring

/-- In **Coord** the smoothed best response is the logit of `c θ^{-i}_s / τ`, at every array. -/
theorem coord_smoothedBestResponse (c τ : ℝ) (m : ℕ) (θ : (coordGame c m).StrategyProfile)
    (i : (coordGame c m).Player) (s : (coordGame c m).State) (a : (coordGame c m).Action) :
    (coordGame c m).smoothedBestResponse τ θ i s a =
      Real.exp (c * θ (1 - i) s a / τ) / ∑ b, Real.exp (c * θ (1 - i) s b / τ) := by
  simp only [Instance.smoothedBestResponse, coord_actionValue]
  set E := (coordGame c m).entropyCost τ (θ i s)
  have h : ∀ x : ℝ, Real.exp ((x - E) / τ) = Real.exp (x / τ) * Real.exp (-E / τ) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [h, ← Finset.sum_mul]
  have hE := Real.exp_pos (-E / τ)
  rw [mul_div_mul_right _ _ hE.ne']

/-- With recall `0` the vector field of (SBRD) of **Coord** in closed form. -/
theorem coord_sbrdVectorField (c τ : ℝ) (θ : (coordGame c 0).StrategyProfile) :
    sbrdVectorField (coordGame c 0) τ θ = fun i s a =>
      Real.exp (c * θ (1 - i) s a / τ) / ∑ b, Real.exp (c * θ (1 - i) s b / τ) - θ i s a := by
  rw [sbrdVectorField_of_recall_zero (coord_valid c 0) rfl]
  funext i s a
  rw [coord_smoothedBestResponse]

/-- With recall `0` the vector field of (SBRD) of **Coord** is differentiable everywhere. -/
theorem coord_differentiableAt (c τ : ℝ) (θ : (coordGame c 0).StrategyProfile) :
    DifferentiableAt ℝ (sbrdVectorField (coordGame c 0) τ) θ := by
  have hF : sbrdVectorField (coordGame c 0) τ = fun θ : (coordGame c 0).StrategyProfile =>
      fun i s a =>
        Real.exp (c * θ (1 - i) s a / τ) / ∑ b, Real.exp (c * θ (1 - i) s b / τ) - θ i s a :=
    funext (coord_sbrdVectorField c τ)
  rw [hF]
  rw [differentiableAt_pi]
  intro i
  rw [differentiableAt_pi]
  intro s
  rw [differentiableAt_pi]
  intro a
  have hpos : ∀ θ : (coordGame c 0).StrategyProfile,
      ∑ b, Real.exp (c * θ (1 - i) s b / τ) ≠ 0 := fun θ =>
    (Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have h : DifferentiableAt ℝ (fun θ : (coordGame c 0).StrategyProfile =>
      Real.exp (c * θ (1 - i) s a / τ) * (∑ b, Real.exp (c * θ (1 - i) s b / τ))⁻¹ -
        θ i s a) θ := by
    refine DifferentiableAt.sub (DifferentiableAt.mul ?_ (DifferentiableAt.inv ?_ (hpos θ))) ?_ <;>
      fun_prop
  simpa only [div_eq_mul_inv] using h

/-! ## Two-parameter profiles -/

/-- The logistic response `h(x) = e^{c x / τ} / (e^{c x / τ} + e^{c (1 - x) / τ})`: the
probability of action `0` in the smoothed best response to an opponent who plays it with
probability `x`. -/
def coordH (c τ x : ℝ) : ℝ :=
  Real.exp (c * x / τ) / (Real.exp (c * x / τ) + Real.exp (c * (1 - x) / τ))

theorem coordH_eq (c τ x : ℝ) : coordH c τ x = 1 / (1 + Real.exp (c * (1 - 2 * x) / τ)) := by
  unfold coordH
  have h1 := Real.exp_pos (c * x / τ)
  have h2 : Real.exp (c * (1 - x) / τ) = Real.exp (c * x / τ) * Real.exp (c * (1 - 2 * x) / τ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  have h3 := Real.exp_pos (c * (1 - 2 * x) / τ)
  field_simp

/-- The derivative of the logistic response: `h'(x) = (2 c / τ) h(x) (1 - h(x))`. -/
theorem hasDerivAt_coordH (c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (x : ℝ) :
    HasDerivAt (coordH c τ) (2 * c / τ * coordH c τ x * (1 - coordH c τ x)) x := by
  have hu : HasDerivAt (fun x => Real.exp (c * x / τ)) (Real.exp (c * x / τ) * (c / τ)) x := by
    have h : HasDerivAt (fun x => c * x / τ) (c / τ) x := by
      convert ((hasDerivAt_id' x).const_mul c).div_const τ using 1
      ring
    exact h.exp
  have hv : HasDerivAt (fun x => Real.exp (c * (1 - x) / τ))
      (Real.exp (c * (1 - x) / τ) * (-c / τ)) x := by
    have h : HasDerivAt (fun x => c * (1 - x) / τ) (-c / τ) x := by
      convert (((hasDerivAt_id' x).const_sub 1).const_mul c).div_const τ using 1
      ring
    exact h.exp
  have hpos : Real.exp (c * x / τ) + Real.exp (c * (1 - x) / τ) ≠ 0 := by positivity
  have h : HasDerivAt (coordH c τ)
      ((Real.exp (c * x / τ) * (c / τ) * (Real.exp (c * x / τ) + Real.exp (c * (1 - x) / τ)) -
        Real.exp (c * x / τ) * (Real.exp (c * x / τ) * (c / τ) +
          Real.exp (c * (1 - x) / τ) * (-c / τ))) /
        (Real.exp (c * x / τ) + Real.exp (c * (1 - x) / τ)) ^ 2) x :=
    hu.div (hu.add hv) hpos
  refine h.congr_deriv ?_
  unfold coordH
  set eu := Real.exp (c * x / τ)
  set ev := Real.exp (c * (1 - x) / τ)
  field_simp
  ring

/-- The profile `P(x₀, x₁)` of **Coord** in which player `i` plays action `0` with probability
`x_i` in every state. -/
def coordP (c : ℝ) (m : ℕ) (x₀ x₁ : ℝ) : (coordGame c m).StrategyProfile :=
  fun j _ a => if j = 0 then (if a = 0 then x₀ else 1 - x₀) else (if a = 0 then x₁ else 1 - x₁)

theorem binaryProfile_eq_coordP (c : ℝ) (m : ℕ) (p : ℝ) :
    binaryProfile (coordGame c m) p = coordP c m p p := by
  funext j s a
  fin_cases j <;> fin_cases a <;> simp [binaryProfile, coordP]

theorem coordP_isStrategyProfile (c : ℝ) (m : ℕ) {x₀ x₁ : ℝ} (h₀ : 0 ≤ x₀) (h₀' : x₀ ≤ 1)
    (h₁ : 0 ≤ x₁) (h₁' : x₁ ≤ 1) : (coordGame c m).IsStrategyProfile (coordP c m x₀ x₁) := by
  intro j s
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases j <;> fin_cases a <;> simp [coordP] <;> linarith
  · rw [Fin.sum_univ_two]
    fin_cases j <;> simp [coordP]

/-- The smoothed best response to `P(x₀, x₁)` is `P(h(x₁), h(x₀))`. -/
theorem coord_smoothedBestResponse_coordP (c τ : ℝ) (m : ℕ) (x₀ x₁ : ℝ) :
    (coordGame c m).smoothedBestResponse τ (coordP c m x₀ x₁) =
      coordP c m (coordH c τ x₁) (coordH c τ x₀) := by
  funext j s a
  rw [coord_smoothedBestResponse, Fin.sum_univ_two]
  have hH : ∀ x : ℝ, 1 - coordH c τ x =
      Real.exp (c * (1 - x) / τ) / (Real.exp (c * x / τ) + Real.exp (c * (1 - x) / τ)) := by
    intro x
    unfold coordH
    have : Real.exp (c * x / τ) + Real.exp (c * (1 - x) / τ) ≠ 0 := by positivity
    field_simp
    ring
  fin_cases j <;> fin_cases a <;> simp [coordP, hH] <;> rfl

/-- With recall `0`, the vector field of (SBRD) at `P(x₀, x₁)` is
`(h(x₁) - x₀) e_0 + (h(x₀) - x₁) e_1`. -/
theorem coord_sbrdVectorField_coordP (c τ : ℝ) (x₀ x₁ : ℝ) :
    sbrdVectorField (coordGame c 0) τ (coordP c 0 x₀ x₁) =
      (coordH c τ x₁ - x₀) • dir (0 : (coordGame c 0).Action) 0 +
        (coordH c τ x₀ - x₁) • dir (0 : (coordGame c 0).Action) 1 := by
  rw [sbrdVectorField_of_recall_zero (coord_valid c 0) rfl,
    coord_smoothedBestResponse_coordP]
  funext j s a
  fin_cases j <;> fin_cases a <;> simp [coordP, dir]

theorem binaryProfile_add_dir_zero (c : ℝ) (p t : ℝ) :
    binaryProfile (coordGame c 0) p + t • dir (0 : (coordGame c 0).Action) 0 =
      coordP c 0 (p + t) p := by
  funext j s a
  fin_cases j <;> fin_cases a <;> simp [binaryProfile, coordP, dir]
  ring

theorem binaryProfile_add_dir_one (c : ℝ) (p t : ℝ) :
    binaryProfile (coordGame c 0) p + t • dir (0 : (coordGame c 0).Action) 1 =
      coordP c 0 p (p + t) := by
  funext j s a
  fin_cases j <;> fin_cases a <;> simp [binaryProfile, coordP, dir]
  ring

/-! ## The derivative at `binaryProfile p` -/

theorem coord_cases_player (c : ℝ) (m : ℕ) (j : (coordGame c m).Player) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

theorem coord_cases_action (c : ℝ) (m : ℕ) (a : (coordGame c m).Action) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

theorem coord_player_ne (c : ℝ) (m : ℕ) : (0 : (coordGame c m).Player) ≠ 1 := by
  simp

theorem coord_action_ne (c : ℝ) (m : ℕ) : (0 : (coordGame c m).Action) ≠ 1 := by
  simp

/-- With recall `0`, every derivative of the vector field of (SBRD) of **Coord** within the
strategy profiles at `binaryProfile p`, `0 < p < 1`, acts on `e_0`, `e_1` by
`[[-1, k], [k, -1]]` with `k = h'(p)`. -/
theorem coord_apply_dir {c τ p : ℝ} (hτ : τ ≠ 0) (hp0 : 0 < p) (hp1 : p < 1)
    {L : (coordGame c 0).StrategyProfile →L[ℝ] (coordGame c 0).StrategyProfile}
    (hL : HasFDerivWithinAt (sbrdVectorField (coordGame c 0) τ) L
      (strategyProfiles (coordGame c 0)) (binaryProfile (coordGame c 0) p)) :
    L (dir 0 0) = -dir 0 0 + (2 * c / τ * coordH c τ p * (1 - coordH c τ p)) • dir 0 1 ∧
      L (dir 0 1) = (2 * c / τ * coordH c τ p * (1 - coordH c τ p)) • dir 0 0 - dir 0 1 := by
  set k := 2 * c / τ * coordH c τ p * (1 - coordH c τ p)
  have hθ : (coordGame c 0).IsStrategyProfile (binaryProfile (coordGame c 0) p) := by
    rw [binaryProfile_eq_coordP]
    exact coordP_isStrategyProfile c 0 hp0.le hp1.le hp0.le hp1.le
  have hε : ∀ j s a, min p (1 - p) ≤ binaryProfile (coordGame c 0) p j s a := by
    intro j s a
    simp only [binaryProfile]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hε0 : 0 < min p (1 - p) := lt_min hp0 (by linarith)
  have hk : HasDerivAt (fun t => coordH c τ (p + t)) k 0 := by
    have := hasDerivAt_coordH c hτ (p + 0)
    simpa using this.comp_const_add p 0
  have hc : HasDerivAt (fun t : ℝ => p + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add p
  constructor
  · refine apply_dir_eq (coord_action_ne c 0) (coord_cases_action c 0) hθ hε0 hε hL 0 ?_
    simp only [binaryProfile_add_dir_zero, coord_sbrdVectorField_coordP]
    have h := ((hc.const_sub (coordH c τ p)).smul_const (dir (0 : (coordGame c 0).Action) 0)).add
      ((hk.sub_const p).smul_const (dir (0 : (coordGame c 0).Action) 1))
    convert h using 1
    simp
  · refine apply_dir_eq (coord_action_ne c 0) (coord_cases_action c 0) hθ hε0 hε hL 1 ?_
    simp only [binaryProfile_add_dir_one, coord_sbrdVectorField_coordP]
    have h := ((hk.sub_const p).smul_const (dir (0 : (coordGame c 0).Action) 0)).add
      ((hc.const_sub (coordH c τ p)).smul_const (dir (0 : (coordGame c 0).Action) 1))
    convert h using 1
    simp [sub_eq_add_neg]

/-- With recall `0` and `0 < p < 1`: if `h'(p) ^ 2 ≤ 1`, `binaryProfile p` is not linearly
unstable. -/
theorem coord_not_isLinearlyUnstable {c τ p : ℝ} (hτ : τ ≠ 0) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : (2 * c / τ * coordH c τ p * (1 - coordH c τ p)) ^ 2 ≤ 1) :
    ¬ IsLinearlyUnstable (coordGame c 0) τ (binaryProfile (coordGame c 0) p) := by
  rintro ⟨L, hL, hU⟩
  obtain ⟨h₀, h₁⟩ := coord_apply_dir hτ hp0 hp1 hL
  exact not_hasUnstableEigenvalueOn rfl (coord_player_ne c 0) (coord_cases_player c 0)
    (coord_action_ne c 0) (coord_cases_action c 0) hk L.toLinearMap h₀ h₁ hU

/-- With recall `0` and `0 < p < 1`, the derivative `fderiv` of the vector field at
`binaryProfile p` is a derivative within the strategy profiles. -/
theorem coord_hasFDerivWithinAt (c τ p : ℝ) :
    HasFDerivWithinAt (sbrdVectorField (coordGame c 0) τ)
      (fderiv ℝ (sbrdVectorField (coordGame c 0) τ) (binaryProfile (coordGame c 0) p))
      (strategyProfiles (coordGame c 0)) (binaryProfile (coordGame c 0) p) :=
  (coord_differentiableAt c τ _).hasFDerivAt.hasFDerivWithinAt

/-- With recall `0` and `0 < p < 1`: if `h'(p) > 1`, `binaryProfile p` is linearly unstable. -/
theorem coord_isLinearlyUnstable {c τ p : ℝ} (hτ : τ ≠ 0) (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 1 < 2 * c / τ * coordH c τ p * (1 - coordH c τ p)) :
    IsLinearlyUnstable (coordGame c 0) τ (binaryProfile (coordGame c 0) p) := by
  refine ⟨_, coord_hasFDerivWithinAt c τ p, ?_⟩
  obtain ⟨h₀, h₁⟩ := coord_apply_dir hτ hp0 hp1 (coord_hasFDerivWithinAt c τ p)
  exact hasUnstableEigenvalueOn rfl (coord_player_ne c 0) (coord_action_ne c 0)
    (coord_cases_action c 0) hk _ h₀ h₁

/-- With recall `0`, `binaryProfile p` with `0 ≤ p ≤ 1` is a rest point at `τ` if `h(p) = p`. -/
theorem coord_isRestPoint {c τ p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : coordH c τ p = p) :
    (coordGame c 0).IsRestPoint τ (binaryProfile (coordGame c 0) p) := by
  rw [isRestPoint_iff (coord_valid c 0), binaryProfile_eq_coordP,
    coord_smoothedBestResponse_coordP, h]
  exact ⟨coordP_isStrategyProfile c 0 hp0 hp1 hp0 hp1, rfl⟩

theorem coordH_half (c τ : ℝ) : coordH c τ (1 / 2) = 1 / 2 := by
  rw [coordH_eq]
  norm_num

end LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration
