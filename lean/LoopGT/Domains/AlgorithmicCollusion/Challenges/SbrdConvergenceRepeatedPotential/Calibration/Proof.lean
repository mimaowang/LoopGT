module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration
public import LoopGT.Domains.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration.Basic
public import LoopGT.Domains.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration.MarkovPotential

/-!
# Calibration of the challenge `sbrd_convergence_repeated_potential`: proofs

Each theorem proves the statement `Stmt_<name>` of `Calibration.lean`. The facts about the
instances **Z**, **O** and the Prisoners' dilemma are in `Calibration/Basic.lean` and
`Calibration/MarkovPotential.lean`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration

open LoopGT.AlgorithmicCollusion Instance

/-! ## Helpers -/

/-- `weightedGame` has no exact potential: the payoff changes of the deviating players along the
cycle `(0,0) → (1,0) → (1,1) → (0,1) → (0,0)` sum to `-1`. -/
theorem weightedGame_not_isPotentialGame : ¬ weightedGame.IsPotentialGame := by
  rintro ⟨φ, hφ⟩
  have h1 := hφ 0 ![0, 0] 1
  have h2 := hφ 1 ![1, 0] 1
  have h3 := hφ 0 ![1, 1] 0
  have h4 := hφ 1 ![0, 1] 0
  have e1 : Function.update (![0, 0] : weightedGame.Profile) 0 1 = ![1, 0] := by
    funext j; fin_cases j <;> rfl
  have e2 : Function.update (![1, 0] : weightedGame.Profile) 1 1 = ![1, 1] := by
    funext j; fin_cases j <;> rfl
  have e3 : Function.update (![1, 1] : weightedGame.Profile) 0 0 = ![0, 1] := by
    funext j; fin_cases j <;> rfl
  have e4 : Function.update (![0, 1] : weightedGame.Profile) 1 0 = ![0, 0] := by
    funext j; fin_cases j <;> rfl
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  simp at h1 h2 h3 h4
  linarith

/-- `decay t` is a strategy profile for `t ≥ 0`. -/
theorem decay_isStrategyProfile {t : ℝ} (ht : 0 ≤ t) :
    (zeroGame 1).IsStrategyProfile (decay t) := by
  have he : Real.exp (-t / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp := Real.exp_pos (-t / 4)
  refine fun i s => ⟨fun a => ?_, ?_⟩
  · unfold decay
    split_ifs <;> linarith
  · simp only [decay]
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ite_true, one_ne_zero, ite_false]
    ring

/-- `decay` solves `θ̇ = (1/4) (ū - θ)` at every time. -/
theorem hasDerivAt_decay (t : ℝ) :
    HasDerivAt decay (fun i s a => 1 / 4 * (1 / 2 - decay t i s a)) t := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t / 4)) (Real.exp (-t / 4) * (-1 / 4)) t := by
    have := ((hasDerivAt_neg t).div_const 4).exp
    convert this using 1
  rw [hasDerivAt_pi]
  intro i
  rw [hasDerivAt_pi]
  intro s
  rw [hasDerivAt_pi]
  intro a
  by_cases ha : a = 0
  · simp only [decay, ha, ite_true]
    convert (hexp.div_const 2).const_add (1 / 2) using 1
    ring
  · simp only [decay, ha, ite_false]
    convert (hexp.div_const 2).const_sub (1 / 2) using 1
    ring

/-- `decay` is a solution of (SBRD) in **Z** with recall `1` and `τ = 1`. -/
theorem decay_isSbrdSolution : IsSbrdSolution (zeroGame 1) 1 decay := fun t ht =>
  ⟨decay_isStrategyProfile ht, _, (zeroGame_isSbrdVelocity_iff 1 _ _).mpr rfl,
    (hasDerivAt_decay t).hasDerivWithinAt⟩

/-! ## The instances of the question -/

theorem witness : Stmt_witness :=
  ⟨zeroGame_valid 1, zeroGame_isPotentialGame 1, le_rfl⟩

theorem exactPotentialClass : Stmt_exactPotentialClass := by
  refine ⟨prisonersDilemma_valid 1 (1 / 2) 1 (by norm_num) (by norm_num),
    ⟨(pdPotential 1 (1 / 2) 1 (by norm_num) (by norm_num)).2, le_rfl⟩, ?_,
    ⟨le_rfl, by norm_num, le_rfl, one_pos⟩, fun h => weightedGame_not_isPotentialGame h.1⟩
  show pdHalf.payoff 0 ≠ pdHalf.payoff 1
  intro h
  have := congrFun h ![0, 1]
  norm_num [pdStagePayoff] at this

theorem notMarkovPotential : Stmt_notMarkovPotential :=
  pdHalf_not_isMarkovPotential

theorem recallRange : Stmt_recallRange :=
  ⟨zeroGame_valid 2, ⟨zeroGame_isPotentialGame 2, by norm_num⟩, zeroGame_valid 0,
    fun h => Nat.not_succ_le_zero 0 h.2⟩

/-! ## The perturbation -/

theorem positivePerturbation : Stmt_positivePerturbation := by
  refine ⟨Set.mem_Ioi.mpr one_pos, fun h => lt_irrefl 0 (Set.mem_Ioi.mp h),
    fun h => by norm_num [perturbations] at h, ?_, ?_, ?_⟩ <;>
    rw [ownActionGame_smoothedBestResponse] <;>
    simp only [Fin.isValue, ite_true, div_one, div_zero, Real.exp_zero, div_neg, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)] <;>
    norm_num

/-! ## The right-hand side of (SBRD) -/

theorem stationaryWeight : Stmt_stationaryWeight := by
  refine ⟨⟨_, ownGamma, ownActionGame_isStationaryDist, rfl⟩, ?_⟩
  rintro v ⟨Γ, hΓ, rfl⟩
  have hu := (stationary_smoothedBestResponse ownActionGame_valid 1
    (uniformProfile ownActionGame)).1
  rw [hu.unique hΓ ownActionGame_isStationaryDist]
  simp only [Instance.sbrdField, ownActionGame_smoothedBestResponse_one, ownGamma, lastProfile,
    ownQ, uniformProfile]
  norm_num

theorem noRecallWeight : Stmt_noRecallWeight := by
  intro G τ θ v hG hm
  have : Subsingleton G.State := ⟨state_eq_of_recallLength_eq_zero hm⟩
  have key : ∀ Γ, G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) Γ →
      Γ = fun _ => 1 := by
    intro Γ hΓ
    funext s
    have h := hΓ.2.1
    rwa [Fintype.sum_subsingleton _ s] at h
  constructor
  · rintro ⟨Γ, hΓ, rfl⟩
    rw [key Γ hΓ]
    funext i s a
    simp [Instance.sbrdField]
  · rintro rfl
    obtain ⟨Γ, hΓ, -⟩ := (stationary_smoothedBestResponse hG τ θ).1
    refine ⟨Γ, hΓ, ?_⟩
    rw [key Γ hΓ]
    funext i s a
    simp [Instance.sbrdField]

/-! ## Solutions -/

theorem timeShift : Stmt_timeShift := by
  intro G τ θ c hc hθ t ht
  obtain ⟨hp, v, hv, hd⟩ := hθ (t + c) (by linarith)
  refine ⟨hp, v, hv, ?_⟩
  have h := hd.scomp t ((hasDerivAt_id t).add_const c).hasDerivWithinAt
    (fun x (hx : x ∈ Set.Ici (0 : ℝ)) => by
      simp only [Set.mem_Ici, id] at hx ⊢
      linarith)
  simpa [Function.comp_def] using h

theorem boundaryStart : Stmt_boundaryStart := by
  have h0 : decay 0 = zeroPure 1 := by
    funext i s a
    by_cases ha : a = 0
    · simp [decay, zeroPure, ha]
      norm_num
    · simp [decay, zeroPure, ha]
  refine ⟨decay_isSbrdSolution, h0, fun h => ?_, fun h => ?_,
    fun _ _ _ h => (h 0 le_rfl).1⟩
  · have := (h 0 fun _ _ => 0).1 1
    simp [decay] at this
  · have := (h 0 fun _ _ => 0).1 1
    have he := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num [decay] at this
    linarith

/-! ## Convergence to the rest points -/

theorem restSetNoLimit : Stmt_restSetNoLimit := by
  intro G τ θ h ε hε
  exact ⟨0, fun t ht => ⟨θ t, h t ht, by simpa using hε⟩⟩

theorem accumulationNotConvergence : Stmt_accumulationNotConvergence := by
  refine ⟨fun k => ?_, fun h => ?_⟩
  · rw [zeroGame_isRestPoint_iff]
    simp [oscillation, Real.sin_nat_mul_pi]
  · obtain ⟨T, hT⟩ := h (1 / 4) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_gt T
    set t := Real.pi / 2 + n * (2 * Real.pi)
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have ht : T ≤ t := by
      have := Real.pi_gt_three
      have hn2 : (n : ℝ) ≤ n * (2 * Real.pi) := by nlinarith
      simp only [t]
      linarith
    obtain ⟨p, hp, hd⟩ := hT t ht
    rw [zeroGame_isRestPoint_iff] at hp
    subst hp
    have hs : Real.sin t = 1 := by
      simp only [t, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have ho : oscillation t = zeroPure 1 := by
      funext i s a
      simp [oscillation, hs]
    rw [ho] at hd
    let s : (zeroGame 1).State := fun _ _ => 0
    have h1 := (dist_le_pi_dist (oscillation t 0 s) (uniformProfile (zeroGame 1) 0 s) 0).trans
      ((dist_le_pi_dist (oscillation t 0) (uniformProfile (zeroGame 1) 0) s).trans
        (dist_le_pi_dist (oscillation t) (uniformProfile (zeroGame 1)) 0))
    simp [oscillation, hs, uniformProfile, zeroPure, Real.dist_eq] at h1
    norm_num [abs_of_pos] at h1
    linarith

theorem nonvacuous : Stmt_nonvacuous := by
  refine ⟨(zeroGame_isRestPoint_iff 1 _).mpr rfl, fun t _ => ⟨uniformProfile_isStrategyProfile 1,
    0, (zeroGame_isSbrdVelocity_iff 1 _ _).mpr ?_, hasDerivWithinAt_const _ _ _⟩, ?_, ?_⟩
  · funext i s a
    simp [uniformProfile]
  · intro ε hε
    refine ⟨-4 * Real.log ε, fun t ht => ⟨uniformProfile (zeroGame 1),
      (zeroGame_isRestPoint_iff 1 _).mpr rfl, ?_⟩⟩
    have he : Real.exp (-t / 4) ≤ ε := by
      rw [← Real.exp_log hε]
      exact Real.exp_le_exp.mpr (by linarith)
    have hp := Real.exp_pos (-t / 4)
    rw [dist_pi_lt_iff hε]
    intro i
    rw [dist_pi_lt_iff hε]
    intro s
    rw [dist_pi_lt_iff hε]
    intro a
    rw [Real.dist_eq]
    by_cases ha : a = 0
    · simp only [decay, ha, ite_true, uniformProfile]
      rw [abs_lt]
      constructor <;> norm_num <;> linarith
    · simp only [decay, ha, ite_false, uniformProfile]
      rw [abs_lt]
      constructor <;> norm_num <;> linarith
  · intro G τ θ h
    obtain ⟨T, hT⟩ := h 1 one_pos
    obtain ⟨p, hp, -⟩ := hT T le_rfl
    exact ⟨p, hp⟩

end LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration
