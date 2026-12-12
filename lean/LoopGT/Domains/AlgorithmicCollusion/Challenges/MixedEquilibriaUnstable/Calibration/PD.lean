module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.Coord

/-!
# Calibration of `mixed_equilibria_unstable`: the Prisoners' dilemma

The Prisoners' dilemma `prisonersDilemma 1 0 m`, written `pdG m` with its fields spelled out.
With `δ = 0` the action value of `D` exceeds that of `C` by `∑_y θ^{-i}_{y|s}`, which is `1` on
strategy profiles. So on strategy profiles the smoothed best response is the constant
`binaryProfile (pdQ τ)`, `pdQ τ = 1 / (e^{1/τ} + 1)`, which is the only rest point, and the
vector field is `Γ(s) (B̃ - θ)` with a constant weight `Γ`: its derivative within the strategy
profiles is `v ↦ -Γ(s) v`. In `G^∞_m(0)` every subgame perfect equilibrium plays `D` for sure,
since `D` is strictly dominant.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration

open LoopGT.AlgorithmicCollusion Instance Matrix

/-- `prisonersDilemma 1 0 m` with its fields spelled out. -/
abbrev pdG (m : ℕ) : Instance where
  numPlayers := 2
  numActions := 2
  payoff := fun i a => if i = 0 then pdStagePayoff 1 (a 0) (a 1) else pdStagePayoff 1 (a 1) (a 0)
  discount := 0
  recallLength := m

theorem pdG_eq (m : ℕ) : prisonersDilemma 1 0 m = pdG m :=
  rfl

theorem pdG_valid (m : ℕ) : (pdG m).Valid :=
  ⟨le_rfl, by norm_num, le_rfl, one_pos⟩

theorem pd_erase_zero (m : ℕ) : (Finset.univ : Finset (pdG m).Player).erase 0 = {1} := by
  ext j; fin_cases j <;> simp

theorem pd_erase_one (m : ℕ) : (Finset.univ : Finset (pdG m).Player).erase 1 = {0} := by
  ext j; fin_cases j <;> simp

theorem pd_cases_player (m : ℕ) (j : (pdG m).Player) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

theorem pd_cases_action (m : ℕ) (a : (pdG m).Action) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

theorem pd_player_ne (m : ℕ) : (0 : (pdG m).Player) ≠ 1 := by
  simp

theorem pd_action_ne (m : ℕ) : (0 : (pdG m).Action) ≠ 1 := by
  simp

/-- The action values of the Prisoners' dilemma with `g = 1` and `δ = 0`, at every array. -/
theorem pd_actionValue (m : ℕ) (τ : ℝ) (θ : (pdG m).StrategyProfile) (i : (pdG m).Player)
    (s : (pdG m).State) :
    (pdG m).actionValue τ θ i s 0 =
        θ (1 - i) s 0 - θ (1 - i) s 1 - (pdG m).entropyCost τ (θ i s) ∧
      (pdG m).actionValue τ θ i s 1 = 2 * θ (1 - i) s 0 - (pdG m).entropyCost τ (θ i s) := by
  unfold Instance.actionValue Instance.deviationProb
  simp only [zero_mul, add_zero]
  rw [sum_profile_two, sum_profile_two]
  fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp [pd_erase_zero, pd_erase_one, pdStagePayoff] <;> ring

/-- On strategy profiles, the action value of `D` exceeds that of `C` by `1`. -/
theorem pd_actionValue_one (m : ℕ) (τ : ℝ) {θ : (pdG m).StrategyProfile}
    (hθ : (pdG m).IsStrategyProfile θ) (i : (pdG m).Player) (s : (pdG m).State) :
    (pdG m).actionValue τ θ i s 1 = (pdG m).actionValue τ θ i s 0 + 1 := by
  obtain ⟨h0, h1⟩ := pd_actionValue m τ θ i s
  have hs := (hθ (1 - i) s).2
  rw [Fin.sum_univ_two] at hs
  rw [h0, h1]
  linarith

/-- The probability of `C` at the rest point: `1 / (e^{1/τ} + 1)`. -/
def pdQ (τ : ℝ) : ℝ :=
  1 / (Real.exp (1 / τ) + 1)

theorem pdQ_pos (τ : ℝ) : 0 < pdQ τ := by
  unfold pdQ; positivity

theorem pdQ_lt_one (τ : ℝ) : pdQ τ < 1 := by
  unfold pdQ
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (1 / τ)]

theorem pdRest_eq (m : ℕ) (τ : ℝ) : pdRest m τ = binaryProfile (pdG m) (pdQ τ) :=
  rfl

theorem binary_isStrategyProfile (m : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (pdG m).IsStrategyProfile (binaryProfile (pdG m) p) := by
  intro j s
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases a <;> simp [binaryProfile] <;> linarith
  · rw [Fin.sum_univ_two]
    simp [binaryProfile]

theorem pd_rest_isStrategyProfile (m : ℕ) (τ : ℝ) :
    (pdG m).IsStrategyProfile (binaryProfile (pdG m) (pdQ τ)) :=
  binary_isStrategyProfile m (pdQ_pos τ).le (pdQ_lt_one τ).le

theorem logit_pdQ (τ V : ℝ) :
    Real.exp (V / τ) / (Real.exp (V / τ) + Real.exp ((V + 1) / τ)) = pdQ τ ∧
      Real.exp ((V + 1) / τ) / (Real.exp (V / τ) + Real.exp ((V + 1) / τ)) = 1 - pdQ τ := by
  have he : Real.exp ((V + 1) / τ) = Real.exp (V / τ) * Real.exp (1 / τ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hV := Real.exp_pos (V / τ)
  have h1 := Real.exp_pos (1 / τ)
  rw [he]
  unfold pdQ
  constructor <;> field_simp <;> ring

/-- On strategy profiles the smoothed best response is `binaryProfile (pdQ τ)`. -/
theorem pd_smoothedBestResponse (m : ℕ) (τ : ℝ) {θ : (pdG m).StrategyProfile}
    (hθ : (pdG m).IsStrategyProfile θ) :
    (pdG m).smoothedBestResponse τ θ = binaryProfile (pdG m) (pdQ τ) := by
  funext i s a
  unfold Instance.smoothedBestResponse
  rw [Fin.sum_univ_two, pd_actionValue_one m τ hθ i s]
  obtain ⟨h0, h1⟩ := logit_pdQ τ ((pdG m).actionValue τ θ i s 0)
  fin_cases a
  · simpa [binaryProfile] using h0
  · simpa [binaryProfile, pd_actionValue_one m τ hθ i s] using h1

theorem pd_isRestPoint (m : ℕ) (τ : ℝ) :
    (pdG m).IsRestPoint τ (binaryProfile (pdG m) (pdQ τ)) := by
  rw [isRestPoint_iff (pdG_valid m)]
  exact ⟨pd_rest_isStrategyProfile m τ,
    pd_smoothedBestResponse m τ (pd_rest_isStrategyProfile m τ)⟩

/-- `binaryProfile (pdQ τ)` is the only rest point at `τ`. -/
theorem pd_eq_of_isRestPoint (m : ℕ) {τ : ℝ} {θ : (pdG m).StrategyProfile}
    (h : (pdG m).IsRestPoint τ θ) : θ = binaryProfile (pdG m) (pdQ τ) := by
  obtain ⟨hθ, hfix⟩ := (isRestPoint_iff (pdG_valid m) τ θ).mp h
  rw [← hfix, pd_smoothedBestResponse m τ hθ]

/-- On strategy profiles the vector field is `Γ(s) (B̃ - θ)` with the stationary distribution `Γ`
of the transition matrix of the rest point. -/
theorem pd_sbrdVectorField (m : ℕ) {τ : ℝ} {Γ : (pdG m).State → ℝ}
    (hΓ : (pdG m).IsStationaryDist ((pdG m).transitionMatrix (binaryProfile (pdG m) (pdQ τ))) Γ)
    {θ : (pdG m).StrategyProfile} (hθ : (pdG m).IsStrategyProfile θ) :
    sbrdVectorField (pdG m) τ θ =
      fun i s a => Γ s * (binaryProfile (pdG m) (pdQ τ) i s a - θ i s a) := by
  have hΓ' : (pdG m).IsStationaryDist
      ((pdG m).transitionMatrix ((pdG m).smoothedBestResponse τ θ)) Γ := by
    rwa [pd_smoothedBestResponse m τ hθ]
  unfold sbrdVectorField sbrdField
  rw [sbrdWeight_eq (pdG_valid m) hΓ', pd_smoothedBestResponse m τ hθ]

/-! ## Recall `0` -/

/-- With recall `0`, the rest point is not linearly unstable: the derivative is `-Id` on the
tangent directions. -/
theorem pd0_not_isLinearlyUnstable (τ : ℝ) :
    ¬ IsLinearlyUnstable (pdG 0) τ (binaryProfile (pdG 0) (pdQ τ)) := by
  rintro ⟨L, hL, hU⟩
  have hθ := pd_rest_isStrategyProfile 0 τ
  have hΓ : (pdG 0).IsStationaryDist
      ((pdG 0).transitionMatrix (binaryProfile (pdG 0) (pdQ τ))) fun _ => 1 := by
    have := isStationaryDist_one_of_recall_zero (pdG_valid 0) rfl τ
      (binaryProfile (pdG 0) (pdQ τ))
    rwa [pd_smoothedBestResponse 0 τ hθ] at this
  set ε := min (pdQ τ) (1 - pdQ τ)
  have hε0 : 0 < ε := lt_min (pdQ_pos τ) (by linarith [pdQ_lt_one τ])
  have hε : ∀ j s a, ε ≤ binaryProfile (pdG 0) (pdQ τ) j s a := by
    intro j s a
    simp only [binaryProfile]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hd : ∀ i, HasDerivAt
      (fun t : ℝ => sbrdVectorField (pdG 0) τ (binaryProfile (pdG 0) (pdQ τ) +
        t • dir (0 : (pdG 0).Action) i)) (-dir (0 : (pdG 0).Action) i) 0 := by
    intro i
    have hlin : HasDerivAt (fun t : ℝ => (-t) • dir (0 : (pdG 0).Action) i)
        ((-1 : ℝ) • dir (0 : (pdG 0).Action) i) 0 :=
      (hasDerivAt_neg 0).smul_const (dir (0 : (pdG 0).Action) i)
    rw [neg_one_smul] at hlin
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε0) hε0] with t ht
    rw [pd_sbrdVectorField 0 hΓ (add_smul_dir_mem (pd_action_ne 0) (pd_cases_action 0) hθ hε i t
      (abs_lt.mpr ht))]
    funext j s a
    simp
  have h₀ := apply_dir_eq (pd_action_ne 0) (pd_cases_action 0) hθ hε0 hε hL 0 (hd 0)
  have h₁ := apply_dir_eq (pd_action_ne 0) (pd_cases_action 0) hθ hε0 hε hL 1 (hd 1)
  refine not_hasUnstableEigenvalueOn rfl (pd_player_ne 0) (pd_cases_player 0) (pd_action_ne 0)
    (pd_cases_action 0) (k := 0) (by norm_num) L.toLinearMap ?_ ?_ hU
  · simpa using h₀
  · simpa [sub_eq_add_neg] using h₁

/-! ## Recall `1` -/

/-- With recall `1` the next state is the profile played. -/
theorem next_eq_of_recall_one {G : Instance} (hm : G.recallLength = 1) (s : G.State)
    (a : G.Profile) : G.next s a = fun _ => a := by
  funext k
  have hk : ¬ (k.val + 1 < G.recallLength) := by
    have := k.isLt; omega
  unfold Instance.next
  simp [hk]

/-- With recall `1` the transition matrix of `θ` from `s` to `s'` is the probability in `s` of
the profile that `s'` lists. -/
theorem transitionMatrix_of_recall_one {G : Instance} (hm : G.recallLength = 1)
    (θ : G.StrategyProfile) (s s' : G.State) :
    G.transitionMatrix θ s s' = G.profileProb θ s (s' ⟨0, by omega⟩) := by
  unfold Instance.transitionMatrix Instance.transition
  rw [Finset.sum_eq_single (s' ⟨0, by omega⟩)]
  · rw [next_eq_of_recall_one hm, ite_eq_left, one_mul]
    funext k
    congr 1
    ext
    have := k.isLt
    simp only
    omega
  · intro b _ hb
    rw [next_eq_of_recall_one hm, ite_eq_right, zero_mul]
    intro h
    exact hb (congrFun h _).symm
  · simp

/-- The stationary distribution at the rest point with recall `1` and `τ = 1`: the probability
of the profile that the state lists. -/
def pdGamma (s : (pdG 1).State) : ℝ :=
  ∏ j, binaryProfile (pdG 1) (pdQ 1) j s (s 0 j)

theorem pd_transitionMatrix_one (s s' : (pdG 1).State) :
    (pdG 1).transitionMatrix (binaryProfile (pdG 1) (pdQ 1)) s s' = pdGamma s' := by
  rw [transitionMatrix_of_recall_one rfl]
  rfl

theorem pd_isStationaryDist_one :
    (pdG 1).IsStationaryDist ((pdG 1).transitionMatrix (binaryProfile (pdG 1) (pdQ 1)))
      pdGamma := by
  have hθ := pd_rest_isStrategyProfile 1 1
  have hsum : ∑ s, pdGamma s = 1 := by
    obtain ⟨s₀⟩ := (pdG_valid 1).nonempty_state
    have := (isStochastic_transitionMatrix hθ).2 s₀
    simpa only [pd_transitionMatrix_one] using this
  refine ⟨fun s => Finset.prod_nonneg fun j _ => (hθ j s).1 _, hsum, ?_⟩
  funext s'
  simp only [vecMul, dotProduct, pd_transitionMatrix_one]
  rw [← Finset.sum_mul, hsum, one_mul]

theorem pdGamma_cc : pdGamma pdStateCC = pdQ 1 ^ 2 := by
  simp [pdGamma, pdStateCC, pdCooperate, binaryProfile, sq]

/-- With recall `1` and `τ = 1`, the derivative of the vector field within the strategy profiles
at the rest point is `v ↦ -Γ(s) v`. -/
theorem pd1_hasFDerivWithinAt :
    HasFDerivWithinAt (sbrdVectorField (pdG 1) 1) (negScale pdGamma)
      (strategyProfiles (pdG 1)) (binaryProfile (pdG 1) (pdQ 1)) := by
  set θ₀ := binaryProfile (pdG 1) (pdQ 1)
  have hg : HasFDerivAt (fun θ => (fun i s a => pdGamma s * θ₀ i s a) + negScale pdGamma θ)
      (negScale pdGamma) θ₀ :=
    (negScale pdGamma).hasFDerivAt.const_add _
  have heq : ∀ θ, (pdG 1).IsStrategyProfile θ → sbrdVectorField (pdG 1) 1 θ =
      (fun i s a => pdGamma s * θ₀ i s a) + negScale pdGamma θ := by
    intro θ hθ
    rw [pd_sbrdVectorField 1 pd_isStationaryDist_one hθ, negScale_apply]
    funext i s a
    simp only [Pi.add_apply]
    ring
  exact hg.hasFDerivWithinAt.congr (fun θ hθ => heq θ hθ) (heq θ₀ (pd_rest_isStrategyProfile 1 1))

/-! ## Equilibria of `G^∞_m(0)` -/

/-- In an `m`-recall subgame perfect equilibrium of `G^∞_m(0)`, `C` has probability `0`. -/
theorem pd_isSPE_zero (m : ℕ) {θ : (pdG m).StrategyProfile} (h : (pdG m).IsSPE 0 θ)
    (i : (pdG m).Player) (s : (pdG m).State) : θ i s 0 = 0 := by
  have hle := objective_le_of_isSPE (pdG_valid m) h i s ((pdG m).isStrategy_pureStrategy 1 s)
  have hD := pd_actionValue_one m 0 h.1 i s
  have hs := (h.1 i s).2
  have hn := (h.1 i s).1 0
  unfold Instance.smoothedObjective at hle
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hD] at hle
  rw [Fin.sum_univ_two] at hs
  simp [pureStrategy, entropyCost_zero] at hle
  have hlin : θ i s 0 * (pdG m).actionValue 0 θ i s 0 +
      θ i s 1 * ((pdG m).actionValue 0 θ i s 0 + 1) =
        (pdG m).actionValue 0 θ i s 0 + θ i s 1 := by
    linear_combination (pdG m).actionValue 0 θ i s 0 * hs
  linarith

end LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration
