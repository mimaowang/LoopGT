module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration
public import LoopGT.Domains.AlgorithmicCollusion.Proofs
public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.Pure

/-!
# Calibration of `sbrd_convergence_repeated_potential`: the instances

Facts about the instances of the calibration: with recall `1` the transition matrix of a profile
is the probability of the next profile; in **Z** the smoothed best response is uniform at every
array, so the right-hand side of (SBRD) is `(1/4) (ū - θ)` with recall `1`; in **O** the smoothed
best response to `ū` with `τ = 1` is `(3/4, 1/4)` and the stationary distribution is the product.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration

open LoopGT.AlgorithmicCollusion Instance Matrix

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

/-! ## The instance **Z** -/

theorem zeroGame_valid (m : ℕ) : (zeroGame m).Valid :=
  ⟨le_rfl, by norm_num, le_rfl, one_pos⟩

theorem zeroGame_isPotentialGame (m : ℕ) : (zeroGame m).IsPotentialGame :=
  ⟨fun _ => 0, fun _ _ _ => by simp⟩

/-- In **Z** every action value of a player in a state is minus the entropy cost of her mixed
action there. -/
theorem zeroGame_actionValue (m : ℕ) (τ : ℝ) (θ : (zeroGame m).StrategyProfile)
    (i : (zeroGame m).Player) (s : (zeroGame m).State) (a : (zeroGame m).Action) :
    (zeroGame m).actionValue τ θ i s a = -(zeroGame m).entropyCost τ (θ i s) := by
  simp [Instance.actionValue]

/-- In **Z** the smoothed best response to every array is uniform. -/
theorem zeroGame_smoothedBestResponse (m : ℕ) (τ : ℝ) (θ : (zeroGame m).StrategyProfile) :
    (zeroGame m).smoothedBestResponse τ θ = uniformProfile (zeroGame m) := by
  funext i s a
  simp only [Instance.smoothedBestResponse, zeroGame_actionValue, uniformProfile]
  rw [Fin.sum_univ_two]
  have := Real.exp_pos (-(zeroGame m).entropyCost τ (θ i s) / τ)
  field_simp
  norm_num

theorem uniformProfile_isStrategyProfile (m : ℕ) :
    (zeroGame m).IsStrategyProfile (uniformProfile (zeroGame m)) :=
  fun _ _ => ⟨fun _ => by simp [uniformProfile], by simp [uniformProfile]⟩

/-- In **Z** with recall `1` the transition matrix of `ū` is `1/4` everywhere. -/
theorem zeroGame_transitionMatrix (s s' : (zeroGame 1).State) :
    (zeroGame 1).transitionMatrix (uniformProfile (zeroGame 1)) s s' = 1 / 4 := by
  rw [transitionMatrix_of_recall_one rfl]
  simp [Instance.profileProb, uniformProfile]
  norm_num

theorem zeroGame_card_state : Fintype.card (zeroGame 1).State = 4 := by
  simp

/-- The stationary distribution of `P_ū` in **Z** with recall `1` is `1/4`. -/
theorem zeroGame_isStationaryDist :
    (zeroGame 1).IsStationaryDist
      ((zeroGame 1).transitionMatrix (uniformProfile (zeroGame 1))) fun _ => 1 / 4 := by
  refine ⟨fun _ => by norm_num, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, zeroGame_card_state]
    norm_num
  · funext s'
    simp only [vecMul, dotProduct, zeroGame_transitionMatrix]
    rw [Finset.sum_const, Finset.card_univ, zeroGame_card_state]
    norm_num

/-- The right-hand side of (SBRD) in **Z** with recall `1`: `(1/4) (ū - θ)`, for every `τ` and
every array `θ`. -/
theorem zeroGame_isSbrdVelocity_iff (τ : ℝ) (θ v : (zeroGame 1).StrategyProfile) :
    IsSbrdVelocity (zeroGame 1) τ θ v ↔ v = fun i s a => 1 / 4 * (1 / 2 - θ i s a) := by
  have hΓ : ∀ Γ, (zeroGame 1).IsStationaryDist
      ((zeroGame 1).transitionMatrix ((zeroGame 1).smoothedBestResponse τ θ)) Γ ↔
        Γ = fun _ => 1 / 4 := by
    intro Γ
    have h := (stationary_smoothedBestResponse (zeroGame_valid 1) τ θ).1
    rw [zeroGame_smoothedBestResponse] at h ⊢
    exact ⟨fun hΓ => h.unique hΓ zeroGame_isStationaryDist, fun h => h ▸ zeroGame_isStationaryDist⟩
  have hf : (zeroGame 1).sbrdField τ θ (fun _ => 1 / 4) = fun i s a => 1 / 4 * (1 / 2 - θ i s a) := by
    funext i s a
    simp [Instance.sbrdField, zeroGame_smoothedBestResponse, uniformProfile]
  constructor
  · rintro ⟨Γ, hs, rfl⟩
    rw [(hΓ Γ).1 hs, hf]
  · rintro rfl
    exact ⟨_, (hΓ _).2 rfl, hf.symm⟩

/-- In **Z** with recall `1` and every `τ` the rest points are `ū` alone. -/
theorem zeroGame_isRestPoint_iff (τ : ℝ) (θ : (zeroGame 1).StrategyProfile) :
    (zeroGame 1).IsRestPoint τ θ ↔ θ = uniformProfile (zeroGame 1) := by
  rw [isRestPoint_iff (zeroGame_valid 1), zeroGame_smoothedBestResponse]
  constructor
  · rintro ⟨-, h⟩
    exact h.symm
  · rintro rfl
    exact ⟨uniformProfile_isStrategyProfile 1, rfl⟩

/-! ## The instance **O** -/

theorem ownActionGame_valid : ownActionGame.Valid :=
  ⟨le_rfl, by norm_num, le_rfl, one_pos⟩

theorem ownAction_isStrategyProfile :
    ownActionGame.IsStrategyProfile (uniformProfile ownActionGame) :=
  fun _ _ => ⟨fun _ => by simp [uniformProfile], by simp [uniformProfile]⟩

/-- In **O** the action value of `a` at a strategy profile is `u^i(a) - C^i(τ; θ^i_s)`, with
`u^i(a) = ln 3` for `a = 0` and `0` otherwise. -/
theorem ownActionGame_actionValue (τ : ℝ) {θ : ownActionGame.StrategyProfile}
    (hθ : ownActionGame.IsStrategyProfile θ) (i : ownActionGame.Player)
    (s : ownActionGame.State) (a : ownActionGame.Action) :
    ownActionGame.actionValue τ θ i s a =
      (if a = 0 then Real.log 3 else 0) - ownActionGame.entropyCost τ (θ i s) := by
  unfold Instance.actionValue
  congr 1
  have h : ∀ b, ownActionGame.deviationProb θ i s a b *
      (ownActionGame.payoff i b + ownActionGame.discount *
        ∑ s', ownActionGame.transition s b s' * ownActionGame.continuationValue τ θ i s') =
      ownActionGame.deviationProb θ i s a b * (if a = 0 then Real.log 3 else 0) := by
    intro b
    unfold Instance.deviationProb
    split_ifs with hb <;> simp_all
  rw [Finset.sum_congr rfl fun b _ => h b, ← Finset.sum_mul, sum_deviationProb hθ, one_mul]

/-- In **O** the smoothed best response to `ū` gives `a` the probability
`exp (u^i(a) / τ) / (exp (ln 3 / τ) + 1)`. -/
theorem ownActionGame_smoothedBestResponse (τ : ℝ) (i : ownActionGame.Player)
    (s : ownActionGame.State) (a : ownActionGame.Action) :
    ownActionGame.smoothedBestResponse τ (uniformProfile ownActionGame) i s a =
      Real.exp ((if a = 0 then Real.log 3 else 0) / τ) / (Real.exp (Real.log 3 / τ) + 1) := by
  simp only [Instance.smoothedBestResponse,
    ownActionGame_actionValue τ ownAction_isStrategyProfile]
  rw [Fin.sum_univ_two]
  set c := ownActionGame.entropyCost τ (uniformProfile ownActionGame i s)
  have h : ∀ x : ℝ, Real.exp ((x - c) / τ) = Real.exp (x / τ) * Real.exp (-c / τ) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [h]
  have hc := Real.exp_pos (-c / τ)
  have h3 := Real.exp_pos (Real.log 3 / τ)
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, zero_div, Real.exp_zero, one_mul]
  field_simp

/-- The smoothed best response of **O** to `ū` with `τ = 1`: `3/4` for action `0` and `1/4` for
action `1`. -/
def ownQ (a : Fin 2) : ℝ :=
  if a = 0 then 3 / 4 else 1 / 4

theorem ownActionGame_smoothedBestResponse_one (i : ownActionGame.Player)
    (s : ownActionGame.State) (a : ownActionGame.Action) :
    ownActionGame.smoothedBestResponse 1 (uniformProfile ownActionGame) i s a = ownQ a := by
  rw [ownActionGame_smoothedBestResponse]
  simp only [div_one, ownQ]
  split_ifs <;> simp [Real.exp_log] <;> norm_num

/-- The stationary distribution of `P_{B̃(1; ū)}` in **O**: the probability of the profile that a
state lists. -/
def ownGamma (s : ownActionGame.State) : ℝ :=
  ∏ j, ownQ (s 0 j)

theorem sum_ownGamma : ∑ s, ownGamma s = 1 := by
  have h : ∀ s : ownActionGame.State, ownGamma s = ∏ k : Fin 1, ∏ j : Fin 2, ownQ (s k j) := by
    intro s
    rw [Fin.prod_univ_one]
    rfl
  rw [Finset.sum_congr rfl fun s _ => h s,
    ← Fintype.prod_sum (fun (_ : Fin 1) (a : Fin 2 → Fin 2) => ∏ j : Fin 2, ownQ (a j)),
    ← Fintype.prod_sum (fun (_ : Fin 2) (x : Fin 2) => ownQ x)]
  simp [ownQ]
  norm_num

theorem ownActionGame_transitionMatrix (s s' : ownActionGame.State) :
    ownActionGame.transitionMatrix
        (ownActionGame.smoothedBestResponse 1 (uniformProfile ownActionGame)) s s' =
      ownGamma s' := by
  rw [transitionMatrix_of_recall_one rfl]
  simp only [Instance.profileProb, ownActionGame_smoothedBestResponse_one, ownGamma]
  rfl

theorem ownActionGame_isStationaryDist :
    ownActionGame.IsStationaryDist
      (ownActionGame.transitionMatrix
        (ownActionGame.smoothedBestResponse 1 (uniformProfile ownActionGame))) ownGamma := by
  refine ⟨fun s => Finset.prod_nonneg fun j _ => ?_, sum_ownGamma, ?_⟩
  · unfold ownQ; split_ifs <;> norm_num
  · funext s'
    simp only [vecMul, dotProduct, ownActionGame_transitionMatrix]
    rw [← Finset.sum_mul, sum_ownGamma, one_mul]

end LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration
