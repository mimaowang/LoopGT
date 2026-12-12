module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration
public import LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.Basic
public import LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.Coord
public import LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.PD

/-!
# Calibration of the challenge `mixed_equilibria_unstable`: proofs

Each theorem proves the statement `Stmt_<name>` of `Calibration.lean`. The general facts are in
`Calibration/Basic.lean`, those about **Coord** in `Calibration/Coord.lean` and those about the
Prisoners' dilemma in `Calibration/PD.lean`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration

open LoopGT.AlgorithmicCollusion Instance Matrix

/-! ## Helpers -/

theorem symDir_eq (c : ℝ) :
    symDir (coordGame c 0) = dir (0 : (coordGame c 0).Action) 0 + dir 0 1 := by
  funext j s a
  fin_cases j <;> fin_cases a <;> simp [symDir, dir]

theorem symDir_mem (c : ℝ) : symDir (coordGame c 0) ∈ tangentSpace (coordGame c 0) := by
  intro i s
  rw [Fin.sum_univ_two]
  simp [symDir]

/-- The coupling `k = h'(1/2) = c / (2 τ)` at the profile `half`. -/
theorem coord_k_half (c τ : ℝ) :
    2 * c / τ * coordH c τ (1 / 2) * (1 - coordH c τ (1 / 2)) = c / (2 * τ) := by
  rw [coordH_half]
  ring

theorem coord_half_isRestPoint (c τ : ℝ) :
    (coordGame c 0).IsRestPoint τ (binaryProfile (coordGame c 0) (1 / 2)) :=
  coord_isRestPoint (by norm_num) (by norm_num) (coordH_half c τ)

/-- In **Coord** with `c = 1`, at `half` and `τ ≠ 0`, the derivative `fderiv` maps `e_0 + e_1` to
`(1 / (2 τ) - 1) (e_0 + e_1)`. -/
theorem coord_fderiv_symDir {τ : ℝ} (hτ : τ ≠ 0) :
    fderiv ℝ (sbrdVectorField (coordGame 1 0) τ) (binaryProfile (coordGame 1 0) (1 / 2))
        (symDir (coordGame 1 0)) = (1 / (2 * τ) - 1) • symDir (coordGame 1 0) := by
  obtain ⟨h₀, h₁⟩ := coord_apply_dir hτ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (coord_hasFDerivWithinAt 1 τ (1 / 2))
  rw [coord_k_half] at h₀ h₁
  rw [symDir_eq, map_add, h₀, h₁]
  module

theorem coord_half_isLinearlyUnstable_quarter :
    IsLinearlyUnstable (coordGame 1 0) (1 / 4) (binaryProfile (coordGame 1 0) (1 / 2)) := by
  refine coord_isLinearlyUnstable (by norm_num) (by norm_num) (by norm_num) ?_
  rw [coord_k_half]
  norm_num

/-- `1 < ln 3`, since `e < 3`. -/
theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

/-- `ln 3 ≤ 4/3`, since `e^{4/3} ≥ e (1 + 1/3) > 3`. -/
theorem log_three_le : Real.log 3 ≤ 4 / 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : Real.exp (4 / 3) = Real.exp 1 * Real.exp (1 / 3) := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.add_one_le_exp (1 / 3 : ℝ)
  have h3 := Real.exp_one_gt_d9
  rw [h1]
  nlinarith

/-- In `coordLn` at `τ = 1`, `h(3/4) = 3/4`: `σ(ln 3) = 3/4`. -/
theorem coordLn_h_q34 : coordH (2 * Real.log 3) 1 (3 / 4) = 3 / 4 := by
  rw [coordH_eq]
  have h : 2 * Real.log 3 * (1 - 2 * (3 / 4)) / 1 = -Real.log 3 := by ring
  rw [h, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-! ## The instances of the question -/

theorem witness : Stmt_witness := by
  refine ⟨⟨le_rfl, by norm_num, le_rfl, one_pos⟩, ⟨fun _ => 0, fun _ _ _ => by simp⟩, ?_⟩
  intro θ hθ
  have hM : oneActionGame.regularityMap (fun _ _ => 0) =
      fun θ' => θ' - fun _ _ _ => (1 : ℝ) := by
    funext θ' i s a
    have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    simp [regularityMap]
  refine ⟨hθ, fun _ _ => 0, fun i s => ?_, ?_, ?_⟩
  · have h := (hθ.1 i s).2
    rw [Fin.sum_univ_one] at h
    rw [h]
    exact one_pos
  · rw [hM]
    exact differentiableAt_id.sub_const _
  · rw [hM, fderiv_sub_const, fderiv_fun_id]
    exact Function.injective_id

/-! ## The vector field -/

theorem noRecallField : Stmt_noRecallField :=
  fun _ τ θ hG hm => sbrdVectorField_of_recall_zero hG hm τ θ

theorem jacobianNonzero : Stmt_jacobianNonzero := by
  refine ⟨coord_half_isRestPoint 1 (1 / 4), symDir_mem 1, ⟨_, coord_hasFDerivWithinAt 1 _ _, ?_⟩,
    coord_half_isLinearlyUnstable_quarter⟩
  rw [coord_fderiv_symDir (by norm_num)]
  norm_num

/-- `pdDirCC` with the fields of the instance spelled out. -/
def pdDir : (pdG 1).StrategyProfile :=
  fun i s a => if i.val = 0 ∧ s = (fun _ _ => 0) then (if a.val = 1 then 1 else -1) else 0

theorem fieldWeight : Stmt_fieldWeight := by
  show (pdG 1).IsRestPoint 1 (binaryProfile (pdG 1) (pdQ 1)) ∧ pdDir ∈ tangentSpace (pdG 1) ∧
    ∃ L : (pdG 1).StrategyProfile →L[ℝ] (pdG 1).StrategyProfile,
      HasFDerivWithinAt (sbrdVectorField (pdG 1) 1) L (strategyProfiles (pdG 1))
          (binaryProfile (pdG 1) (pdQ 1)) ∧
        L pdDir = (-(1 / (Real.exp 1 + 1) ^ 2)) • pdDir
  refine ⟨pd_isRestPoint 1 1, ?_, negScale pdGamma, pd1_hasFDerivWithinAt, ?_⟩
  · intro i s
    rw [Fin.sum_univ_two]
    simp only [pdDir]
    split_ifs <;> simp_all
  · funext i s a
    rw [negScale_apply]
    by_cases h : i.val = 0 ∧ s = (fun _ _ => 0)
    · have hs : pdGamma s = pdQ 1 ^ 2 := by
        rw [h.2]
        exact pdGamma_cc
      simp only [pdDir, Pi.smul_apply, smul_eq_mul, hs, ite_eq_left h]
      unfold pdQ
      rw [div_one]
      have he : (0 : ℝ) < Real.exp 1 + 1 := by positivity
      field_simp
    · simp only [pdDir, Pi.smul_apply, smul_eq_mul, ite_eq_right h]
      ring

/-! ## Linear instability -/

theorem complexEigenvalue : Stmt_complexEigenvalue := by
  refine ⟨⟨1, 1, one_pos, ![1, 0], trivial, ![0, -1], trivial, Or.inl ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · funext k
    fin_cases k <;> simp [spiralOut, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · funext k
    fin_cases k <;> simp [spiralOut, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · intro c h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hmem := Module.End.mem_eigenspace_iff.mp hv.1
    have e0 := congrFun hmem 0
    have e1 := congrFun hmem 1
    simp [spiralOut, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (1 - c)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (1 - c)]
    apply hv.2
    funext k
    fin_cases k
    · exact h0
    · exact h1

theorem positiveRealPart : Stmt_positiveRealPart := by
  refine ⟨?_, ⟨![1, 0], ![0, -1], Or.inl ?_, ?_, ?_⟩, coord_half_isRestPoint 1 (1 / 2),
    ⟨_, coord_hasFDerivWithinAt 1 _ _, ?_⟩, ?_⟩
  · rintro ⟨x, y, hx, u, -, w, -, hne, hu, hw⟩
    have e0 := congrFun hu 0
    have e1 := congrFun hu 1
    have e2 := congrFun hw 0
    have e3 := congrFun hw 1
    simp [rotation, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1 e2 e3
    have hS : x * (u 0 ^ 2 + u 1 ^ 2 + w 0 ^ 2 + w 1 ^ 2) = 0 := by
      linear_combination (-u 0) * e0 + (-u 1) * e1 + (-w 0) * e2 + (-w 1) * e3
    have hS' : u 0 ^ 2 + u 1 ^ 2 + w 0 ^ 2 + w 1 ^ 2 = 0 := by
      rcases mul_eq_zero.mp hS with h | h
      · exact absurd h hx.ne'
      · exact h
    have hall : u 0 = 0 ∧ u 1 = 0 ∧ w 0 = 0 ∧ w 1 = 0 := by
      have h1 := sq_nonneg (u 0)
      have h2 := sq_nonneg (u 1)
      have h3 := sq_nonneg (w 0)
      have h4 := sq_nonneg (w 1)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply pow_eq_zero_iff (two_ne_zero) |>.mp <;> linarith
    obtain ⟨hu0, hu1, hw0, hw1⟩ := hall
    rcases hne with h | h
    · exact h (funext fun k => by fin_cases k <;> simp [hu0, hu1])
    · exact h (funext fun k => by fin_cases k <;> simp [hw0, hw1])
  · intro h
    have := congrFun h 0
    simp at this
  · funext k
    fin_cases k <;> simp [rotation, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · funext k
    fin_cases k <;> simp [rotation, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · rw [coord_fderiv_symDir (by norm_num)]
    norm_num
  · refine coord_not_isLinearlyUnstable (by norm_num) (by norm_num) (by norm_num) ?_
    rw [coord_k_half]
    norm_num

theorem perturbationDependence : Stmt_perturbationDependence := by
  refine ⟨coord_half_isLinearlyUnstable_quarter, coord_half_isRestPoint 1 1, ?_⟩
  refine coord_not_isLinearlyUnstable (by norm_num) (by norm_num) (by norm_num) ?_
  rw [coord_k_half]
  norm_num

/-! ## Rest points near a point -/

/-- The distance from `binaryProfile p` to `binaryProfile p'` in the Prisoners' dilemma with
recall `0` is at least `|p - p'|`. -/
theorem pd0_abs_le_dist (p p' : ℝ) :
    |p - p'| ≤ dist (binaryProfile (pdG 0) p) (binaryProfile (pdG 0) p') := by
  have h := abs_sub_le_dist (binaryProfile (pdG 0) p) (binaryProfile (pdG 0) p') 0
    (fun k => k.elim0) 0
  simpa [binaryProfile] using h

/-- The distance from `binaryProfile p` to `binaryProfile p'` is at most `|p - p'|`. -/
theorem binary_dist_le (G : Instance) (p p' : ℝ) :
    dist (binaryProfile G p) (binaryProfile G p') ≤ |p - p'| := by
  refine dist_le_of_abs_sub_le (abs_nonneg _) fun i s a => ?_
  simp only [binaryProfile]
  split_ifs
  · exact le_rfl
  · rw [show 1 - p - (1 - p') = -(p - p') by ring, abs_neg]

theorem nearFixedRadius : Stmt_nearFixedRadius := by
  refine ⟨fun τ _ => ⟨pdQ τ, pdQ_pos τ, fun θ' hθ' hd => ?_⟩, ?_⟩
  · exfalso
    have hθ'' : θ' = binaryProfile (pdG 0) (pdQ τ) := pd_eq_of_isRestPoint 0 hθ'
    rw [hθ''] at hd
    have h := pd0_abs_le_dist (pdQ τ) 0
    rw [sub_zero, abs_of_pos (pdQ_pos τ)] at h
    change dist (binaryProfile (pdG 0) (pdQ τ)) (binaryProfile (pdG 0) 0) < pdQ τ at hd
    linarith
  · rintro ⟨r, hr, τ₀, hτ₀, h⟩
    set τ := min τ₀ r / 2
    have hτ : 0 < τ := by positivity
    have hττ₀ : τ < τ₀ := by
      have := min_le_left τ₀ r
      simp only [τ]
      linarith
    have hτr : τ < r := by
      have := min_le_right τ₀ r
      simp only [τ]
      linarith
    have hq : pdQ τ < τ := by
      unfold pdQ
      have h1 := Real.add_one_le_exp (1 / τ)
      rw [div_lt_iff₀ (by positivity)]
      have : 1 / τ * τ = 1 := by field_simp
      nlinarith
    have hd : dist (binaryProfile (pdG 0) (pdQ τ)) (binaryProfile (pdG 0) 0) < r := by
      have := binary_dist_le (pdG 0) (pdQ τ) 0
      rw [sub_zero, abs_of_pos (pdQ_pos τ)] at this
      linarith
    exact pd0_not_isLinearlyUnstable τ (h τ hτ hττ₀ _ (pd_isRestPoint 0 τ) hd)

theorem smallPerturbation : Stmt_smallPerturbation := by
  have hq1 : pdQ 1 = 1 / (Real.exp 1 + 1) := by simp [pdQ]
  have hlt : 1 / (Real.exp 2 + 1) < pdQ 1 := by
    rw [hq1]
    have : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    gcongr
  refine ⟨⟨pdQ 1 - 1 / (Real.exp 2 + 1), by linarith, 1 / 2, by norm_num,
    fun τ hτ hτ₀ θ' hθ' hd => ?_⟩, pd_isRestPoint 0 1, pd0_not_isLinearlyUnstable 1⟩
  exfalso
  have hθ'' : θ' = binaryProfile (pdG 0) (pdQ τ) := pd_eq_of_isRestPoint 0 hθ'
  rw [hθ''] at hd
  have hqτ : pdQ τ < 1 / (Real.exp 2 + 1) := by
    unfold pdQ
    have h2 : 2 < 1 / τ := by
      rw [lt_div_iff₀ hτ]
      linarith
    have : Real.exp 2 < Real.exp (1 / τ) := Real.exp_lt_exp.mpr h2
    gcongr
  have h := pd0_abs_le_dist (pdQ τ) (pdQ 1)
  rw [abs_sub_comm, abs_of_pos (by linarith)] at h
  change dist (binaryProfile (pdG 0) (pdQ τ)) (binaryProfile (pdG 0) (pdQ 1)) <
    pdQ 1 - 1 / (Real.exp 2 + 1) at hd
  linarith

theorem everyRestPoint : Stmt_everyRestPoint := by
  have hlog := one_lt_log_three
  have hlog' := log_three_le
  refine ⟨coord_half_isRestPoint _ 1, ?_, ?_, coord_isRestPoint (by norm_num) (by norm_num)
    coordLn_h_q34, ?_, ?_⟩
  · refine coord_isLinearlyUnstable (by norm_num) (by norm_num) (by norm_num) ?_
    rw [coord_k_half]
    linarith
  · have := binary_dist_le coordLn (1 / 2) 1
    norm_num at this
    linarith
  · refine coord_not_isLinearlyUnstable (by norm_num) (by norm_num) (by norm_num) ?_
    rw [coordLn_h_q34]
    have hk : 2 * (2 * Real.log 3) / 1 * (3 / 4) * (1 - 3 / 4) = 3 / 4 * Real.log 3 := by ring
    rw [hk]
    nlinarith
  · have := binary_dist_le coordLn (3 / 4) 1
    norm_num at this
    linarith

/-! ## The equilibria of the question -/

theorem partlyPure_isStrategyProfile :
    (coordGame 1 1).IsStrategyProfile partlyPureProfile := by
  intro j s
  refine ⟨fun a => ?_, ?_⟩
  · simp only [partlyPureProfile]
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_two]
    simp only [partlyPureProfile]
    split_ifs <;> simp_all
    norm_num

theorem partlyPure : Stmt_partlyPure := by
  have hs0 : ∀ i a, partlyPureProfile i (fun _ _ => 0) a = if a.val = 0 then 1 else 0 := by
    intro i a
    simp [partlyPureProfile]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨fun _ _ => 0, fun i a => ?_⟩⟩
  · refine isSPE_of_objective_le (coord_valid 1 1) partlyPure_isStrategyProfile
      fun i s y hy => ?_
    have hy1 := hy.2
    have hy0 := hy.1
    rw [Fin.sum_univ_two] at hy1
    simp only [smoothedObjective, coord_actionValue, entropyCost_zero]
    by_cases hs : s = fun _ _ => 0
    · subst hs
      simp [hs0]
      linarith [hy0 1]
    · simp [partlyPureProfile, hs, ← Finset.sum_mul, hy.2]
  · rintro ⟨-, h⟩
    have hs1 : (fun _ _ => 1 : (coordGame 1 1).State) ≠ fun _ _ => 0 := fun h => by
      have := congrFun (congrFun h 0) 0
      simp at this
    have hv : partlyPureProfile 0 (fun _ _ => 1) 0 = 1 / 2 := by
      unfold partlyPureProfile
      exact ite_eq_right hs1
    rcases h 0 (fun _ _ => 1) 0 with h | h <;> rw [hv] at h <;> norm_num at h
  · intro h
    have := (h 0 (fun _ _ => 0)).1 1
    simp [hs0] at this
  · rw [hs0]
    split_ifs <;> simp

theorem equilibriumNotRestPoint : Stmt_equilibriumNotRestPoint := by
  show (∀ θ : (pdG 0).StrategyProfile, ¬ IsNonPureEquilibrium (pdG 0) θ) ∧
    (pdG 0).IsRestPoint 1 (binaryProfile (pdG 0) (pdQ 1)) ∧
    ¬ (pdG 0).IsPure (binaryProfile (pdG 0) (pdQ 1)) ∧
    ¬ (pdG 0).IsSPE 0 (binaryProfile (pdG 0) (pdQ 1)) ∧
    ¬ IsLinearlyUnstable (pdG 0) 1 (binaryProfile (pdG 0) (pdQ 1))
  have hnspe : ¬ (pdG 0).IsSPE 0 (binaryProfile (pdG 0) (pdQ 1)) := by
    intro h
    have := pd_isSPE_zero 0 h 0 (fun k => k.elim0)
    simp [binaryProfile] at this
    exact (pdQ_pos 1).ne' this
  refine ⟨fun θ ⟨h, hnp⟩ => hnp ⟨h.1, fun i s a => ?_⟩, pd_isRestPoint 0 1, ?_, hnspe,
    pd0_not_isLinearlyUnstable 1⟩
  · have h0 := pd_isSPE_zero 0 h i s
    have hs := (h.1 i s).2
    rw [Fin.sum_univ_two] at hs
    rcases pd_cases_action 0 a with rfl | rfl
    · exact Or.inl h0
    · right
      linarith
  · rintro ⟨-, h⟩
    rcases h 0 (fun k => k.elim0) 0 with h | h
    · simp [binaryProfile] at h
      exact (pdQ_pos 1).ne' h
    · simp [binaryProfile] at h
      exact (pdQ_lt_one 1).ne h

end LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration
