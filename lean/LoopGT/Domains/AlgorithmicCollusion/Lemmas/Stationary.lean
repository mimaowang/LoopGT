module

public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.Values
public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.Logit

/-!
# Domain `algorithmic_collusion`: stationary distributions

Every stochastic matrix `P` on a finite nonempty set has a stationary distribution: `P - 1` kills
the constant vector, so `det (P - 1) = 0` and some `x ≠ 0` has `x P = x`; then `|x| P ≥ |x|`
entrywise with equal sums, so `|x| P = |x|`, and `|x| / ∑ |x|` is stationary. If some power
`P^k` has only positive entries, every stationary distribution is positive and there is only
one.

For `τ > 0` every action profile has a positive probability under the smoothed best response,
and from any state `s` the chain reaches any state `s'` in `m` steps, by playing the profiles of
`s'` in order. So `P^m` is positive.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion

open Matrix

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A stochastic matrix on a finite nonempty set has a stationary distribution. -/
theorem exists_stationary [Nonempty ι] {P : Matrix ι ι ℝ} (hP : IsStochastic P) :
    ∃ Γ : ι → ℝ, (∀ i, 0 ≤ Γ i) ∧ ∑ i, Γ i = 1 ∧ Γ ᵥ* P = Γ := by
  have h1 : (P - 1) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    funext i
    simp [mulVec, dotProduct, hP.2 i, Matrix.one_apply]
  have hdet : (P - 1).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, fun h => by
      simpa using congrFun h (Classical.arbitrary ι), h1⟩
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hxP : x ᵥ* P = x := by
    rw [vecMul_sub, vecMul_one, sub_eq_zero] at hx
    exact hx
  set w : ι → ℝ := fun i => |x i|
  have hge : ∀ j, w j ≤ (w ᵥ* P) j := fun j => by
    calc w j = |(x ᵥ* P) j| := by rw [hxP]
      _ = |∑ i, x i * P i j| := rfl
      _ ≤ ∑ i, |x i * P i j| := Finset.abs_sum_le_sum_abs _ _
      _ = (w ᵥ* P) j := by
          simp only [vecMul, dotProduct, abs_mul, abs_of_nonneg (hP.1 _ j), w]
  have hsum : ∑ j, (w ᵥ* P) j = ∑ j, w j := by
    simp only [vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hP.2]
  have hwP : w ᵥ* P = w := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hge j))).mp
      (by rw [Finset.sum_sub_distrib, hsum, sub_self])
    funext j
    linarith [h j (Finset.mem_univ j)]
  have hpos : 0 < ∑ i, w i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    exact Finset.sum_pos' (fun j _ => abs_nonneg _) ⟨i, Finset.mem_univ i, abs_pos.mpr hi⟩
  refine ⟨fun i => w i / ∑ j, w j, fun i => div_nonneg (abs_nonneg _) hpos.le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hpos.ne']
  · funext j
    have := congrFun hwP j
    simp only [vecMul, dotProduct] at this ⊢
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, this]

omit [DecidableEq ι] in
/-- A nonnegative fixed vector of a positive matrix that vanishes somewhere vanishes
everywhere. -/
theorem eq_zero_of_vecMul_pos {Q : Matrix ι ι ℝ} (hQ : ∀ i j, 0 < Q i j) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hdQ : d ᵥ* Q = d) {j : ι} (hj : d j = 0) : d = 0 := by
  have h : ∑ i, d i * Q i j = 0 := by
    have := congrFun hdQ j
    simp only [vecMul, dotProduct] at this
    rw [this, hj]
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hd k) (hQ k j).le).mp h i
    (Finset.mem_univ i)
  exact (mul_eq_zero.mp this).resolve_right (hQ i j).ne'

theorem vecMul_pow_of_vecMul {P : Matrix ι ι ℝ} {Γ : ι → ℝ} (h : Γ ᵥ* P = Γ) (k : ℕ) :
    Γ ᵥ* P ^ k = Γ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, h]

/-- If `P^k` is positive, every stationary distribution of `P` is positive. -/
theorem stationary_pos {P : Matrix ι ι ℝ} {k : ℕ} (hQ : ∀ i j, 0 < (P ^ k) i j) {Γ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ Γ i) (h1 : ∑ i, Γ i = 1) (hΓ : Γ ᵥ* P = Γ) (j : ι) : 0 < Γ j := by
  rcases (h0 j).eq_or_lt with h | h
  · have := eq_zero_of_vecMul_pos hQ h0 (vecMul_pow_of_vecMul hΓ k) h.symm
    simp [this] at h1
  · exact h

/-- If `P^k` is positive, `P` has at most one stationary distribution. -/
theorem stationary_unique {P : Matrix ι ι ℝ} {k : ℕ} (hQ : ∀ i j, 0 < (P ^ k) i j)
    {Γ Γ' : ι → ℝ} (h1 : ∑ i, Γ i = 1) (hΓ : Γ ᵥ* P = Γ)
    (h0' : ∀ i, 0 ≤ Γ' i) (h1' : ∑ i, Γ' i = 1) (hΓ' : Γ' ᵥ* P = Γ') : Γ = Γ' := by
  have hp' := stationary_pos hQ h0' h1' hΓ'
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at h1
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => Γ i / Γ' i) hne
  set c := Γ j / Γ' j
  set d : ι → ℝ := Γ - c • Γ'
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    have := hj i (Finset.mem_univ i)
    rw [le_div_iff₀ (hp' i)] at this
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hdj : d j = 0 := by
    simp only [d, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ (hp' j).ne', sub_self]
  have hdP : d ᵥ* P ^ k = d := by
    simp only [d]
    rw [sub_vecMul, smul_vecMul, vecMul_pow_of_vecMul hΓ k, vecMul_pow_of_vecMul hΓ' k]
  have hd := eq_zero_of_vecMul_pos hQ hd0 hdP hdj
  have hΓc : Γ = c • Γ' := sub_eq_zero.mp hd
  have hc : c = 1 := by
    have := congrArg (fun v : ι → ℝ => ∑ i, v i) hΓc
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1, h1'] at this
    linarith
  rw [hΓc, hc, one_smul]

end General

namespace Instance

variable {G : Instance}

theorem Valid.nonempty_state (hG : G.Valid) : Nonempty G.State :=
  ⟨fun _ _ => ⟨0, hG.numActions_pos⟩⟩

/-- Playing `a` in `s` leads to `next s a` with at least the probability of `a`. -/
theorem profileProb_le_transitionMatrix {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ)
    (s : G.State) (a : G.Profile) : G.profileProb θ s a ≤ G.transitionMatrix θ s (G.next s a) := by
  unfold transitionMatrix
  calc G.profileProb θ s a = G.transition s a (G.next s a) * G.profileProb θ s a := by
        simp [transition]
    _ ≤ ∑ b, G.transition s b (G.next s a) * G.profileProb θ s b :=
        Finset.single_le_sum (f := fun b => G.transition s b (G.next s a) * G.profileProb θ s b)
          (fun b _ => mul_nonneg (by unfold transition; split_ifs <;> norm_num)
            (profileProb_nonneg hθ s b)) (Finset.mem_univ a)

/-- If every profile has a positive probability in every state, the chain moves along every
path with positive probability. -/
theorem pow_transitionMatrix_pathState_pos {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ)
    (hpos : ∀ s a, 0 < G.profileProb θ s a) (s : G.State) (acts : ℕ → G.Profile) (k : ℕ) :
    0 < (G.transitionMatrix θ ^ k) s (G.pathState s acts k) := by
  induction k with
  | zero => simp [pathState]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hP := isStochastic_transitionMatrix hθ
    calc 0 < (G.transitionMatrix θ ^ k) s (G.pathState s acts k) *
          G.transitionMatrix θ (G.pathState s acts k) (G.pathState s acts (k + 1)) :=
          mul_pos ih (lt_of_lt_of_le (hpos _ (acts k))
            (profileProb_le_transitionMatrix hθ _ (acts k)))
      _ ≤ _ := Finset.single_le_sum
          (f := fun u => (G.transitionMatrix θ ^ k) s u *
            G.transitionMatrix θ u (G.pathState s acts (k + 1)))
          (fun u _ => mul_nonneg (pow_nonneg_of_nonneg hP.1 k s u) (hP.1 _ _))
          (Finset.mem_univ _)

/-- The profiles of `s'` in order, then a fixed profile `e`. -/
def pathTo (s' : G.State) (e : G.Profile) : ℕ → G.Profile :=
  fun k => if h : k < G.recallLength then s' ⟨k, h⟩ else e

/-- After `k ≤ m` steps of `pathTo s' e` from `s`, the state lists the last `m - k` profiles of
`s` and then the first `k` profiles of `s'`. -/
theorem pathState_pathTo (s s' : G.State) (e : G.Profile) {k : ℕ} (hk : k ≤ G.recallLength)
    (j : Fin G.recallLength) :
    G.pathState s (pathTo s' e) k j =
      if h : j.val + k < G.recallLength then s ⟨j.val + k, h⟩
      else s' ⟨j.val + k - G.recallLength, by omega⟩ := by
  induction k generalizing j with
  | zero => simp [pathState, j.isLt]
  | succ k ih =>
    simp only [pathState, next]
    by_cases h1 : j.val + 1 < G.recallLength
    · simp only [h1, ↓reduceDIte]
      rw [ih (by omega)]
      simp only
      split_ifs <;> first | omega | (congr 1; ext; simp only; omega)
    · simp only [h1, ↓reduceDIte, pathTo, show k < G.recallLength by omega]
      split_ifs <;> first | omega | (congr 1; ext; simp only; omega)

theorem pathState_pathTo_self (s s' : G.State) (e : G.Profile) :
    G.pathState s (pathTo s' e) G.recallLength = s' := by
  funext j
  rw [pathState_pathTo s s' e le_rfl j]
  split_ifs with h
  · omega
  · congr 1
    ext
    simp

/-- If every profile has a positive probability in every state, `P_θ^m` is positive. -/
theorem pow_transitionMatrix_pos (hG : G.Valid) {θ : G.StrategyProfile}
    (hθ : G.IsStrategyProfile θ) (hpos : ∀ s a, 0 < G.profileProb θ s a) (s s' : G.State) :
    0 < (G.transitionMatrix θ ^ G.recallLength) s s' := by
  have h := pow_transitionMatrix_pathState_pos hθ hpos s (pathTo s' fun _ => ⟨0, hG.numActions_pos⟩)
    G.recallLength
  rwa [pathState_pathTo_self] at h

theorem profileProb_smoothedBestResponse_pos (hG : G.Valid) (τ : ℝ) (θ : G.StrategyProfile)
    (s : G.State) (a : G.Profile) : 0 < G.profileProb (G.smoothedBestResponse τ θ) s a :=
  Finset.prod_pos fun j _ => (isInteriorMixed_smoothedBestResponse hG τ θ j s).1 (a j)

/-- For any `τ` the chain of the states under the smoothed best response has exactly one
stationary distribution, and it is positive. -/
theorem stationary_smoothedBestResponse (hG : G.Valid) (τ : ℝ) (θ : G.StrategyProfile) :
    (∃! Γ, G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) Γ) ∧
      ∀ Γ, G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) Γ →
        ∀ s, 0 < Γ s := by
  have hB := isStrategyProfile_smoothedBestResponse hG τ θ
  have hP := isStochastic_transitionMatrix hB
  have hQ := pow_transitionMatrix_pos hG hB (profileProb_smoothedBestResponse_pos hG τ θ)
  have := hG.nonempty_state
  obtain ⟨Γ, h0, h1, hΓ⟩ := exists_stationary hP
  refine ⟨⟨Γ, ⟨h0, h1, hΓ⟩, fun Γ' hΓ' => ?_⟩, fun Γ' hΓ' => ?_⟩
  · exact stationary_unique hQ hΓ'.2.1 hΓ'.2.2 h0 h1 hΓ
  · exact stationary_pos hQ hΓ'.1 hΓ'.2.1 hΓ'.2.2

end Instance

end LoopGT.AlgorithmicCollusion
