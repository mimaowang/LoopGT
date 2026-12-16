module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PureEquilibriaSbrdStable.Local

/-!
# Claim `pure_equilibria_sbrd_stable`: the basin of attraction

* `exists_weight_lower`: where every action has a probability at least `η` under the smoothed best
  response, every state has a stationary frequency of at least `γ > 0`, a constant that depends on
  `η` and the instance alone.
* `ContractsNear.solution_bound`: along a solution of (SBRD) in the ball, the distance from the rest
  point decreases at a rate of at least `γ / 4`. Where the distance is `D`, one Euler step of length
  `h ≤ 1` leaves every entry of the difference at most `(1 - h Γ(s)) D + h Γ(s) D / 2`, because the
  smoothed best response halves the distance.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable

open LoopGT.AlgorithmicCollusion Instance Matrix Filter Topology Set
open LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential

variable {G : Instance}

/-! ## A lower bound of the weights -/

theorem pow_le_pow_transitionMatrix {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ) {β : ℝ}
    (hβ : 0 ≤ β) (hpos : ∀ s a, β ≤ G.profileProb θ s a) (s : G.State) (acts : ℕ → G.Profile)
    (k : ℕ) : β ^ k ≤ (G.transitionMatrix θ ^ k) s (G.pathState s acts k) := by
  induction k with
  | zero => simp [pathState]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply]
    have hP := isStochastic_transitionMatrix hθ
    calc β ^ k * β ≤ (G.transitionMatrix θ ^ k) s (G.pathState s acts k) *
          G.transitionMatrix θ (G.pathState s acts k) (G.pathState s acts (k + 1)) :=
          mul_le_mul ih ((hpos _ (acts k)).trans (profileProb_le_transitionMatrix hθ _ (acts k))) hβ
            (pow_nonneg_of_nonneg hP.1 k _ _)
      _ ≤ _ := Finset.single_le_sum
          (f := fun u => (G.transitionMatrix θ ^ k) s u *
            G.transitionMatrix θ u (G.pathState s acts (k + 1)))
          (fun u _ => mul_nonneg (pow_nonneg_of_nonneg hP.1 k s u) (hP.1 _ _))
          (Finset.mem_univ _)

theorem exists_weight_lower (hG : G.Valid) {η : ℝ} (hη : 0 < η) : ∃ γ : ℝ, 0 < γ ∧
    ∀ B : G.StrategyProfile, G.IsStrategyProfile B → (∀ i s a, η ≤ B i s a) →
      ∀ Γ, G.IsStationaryDist (G.transitionMatrix B) Γ → ∀ s, γ ≤ Γ s := by
  refine ⟨(η ^ G.numPlayers) ^ G.recallLength, by positivity, fun B hB hBη Γ hΓ s' => ?_⟩
  have hprob : ∀ s a, η ^ G.numPlayers ≤ G.profileProb B s a := fun s a => by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : G.Player => η)
      (g := fun j => B j s (a j)) (fun _ _ => hη.le) fun j _ => hBη j s (a j)
    simpa [profileProb] using this
  have hlow : ∀ s, (η ^ G.numPlayers) ^ G.recallLength ≤
      (G.transitionMatrix B ^ G.recallLength) s s' := fun s => by
    have := pow_le_pow_transitionMatrix hB (by positivity) hprob s
      (pathTo s' fun _ => ⟨0, hG.numActions_pos⟩) G.recallLength
    rwa [pathState_pathTo_self] at this
  have h := congrFun (vecMul_pow_of_vecMul hΓ.2.2 G.recallLength) s'
  simp only [vecMul, dotProduct] at h
  rw [← h]
  calc (η ^ G.numPlayers) ^ G.recallLength =
        ∑ s, Γ s * (η ^ G.numPlayers) ^ G.recallLength := by
          rw [← Finset.sum_mul, hΓ.2.1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hlow s) (hΓ.1 s)

/-! ## Decrease of a norm along a curve -/

/-- If the Euler steps from `z t` shrink the norm at the rate `m`, so do the slopes of the norm. -/
theorem frequently_slope_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : ℝ → E}
    {v : E} {t m r : ℝ} (hz : HasDerivWithinAt z v (Ici t) t)
    (hstep : ∀ h : ℝ, 0 < h → h ≤ 1 → ‖z t + h • v‖ ≤ ‖z t‖ - h * m) (hr : -m < r) :
    ∃ᶠ u in 𝓝[>] t, slope (norm ∘ z) t u < r := by
  refine Eventually.frequently ?_
  have hε : 0 < (r + m) / 2 := by linarith
  have h1 : ∀ᶠ u in 𝓝[>] t, ‖z u - z t - (u - t) • v‖ ≤ (r + m) / 2 * ‖u - t‖ :=
    (hz.mono Ioi_subset_Ici_self).isLittleO.def hε
  have h2 : ∀ᶠ u in 𝓝[>] t, u < t + 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [h1, h2, self_mem_nhdsWithin] with u hu hu1 hut
  have hpos : 0 < u - t := sub_pos.2 hut
  have h3 := hstep (u - t) hpos (by linarith)
  have h4 : ‖z u‖ ≤ ‖z t + (u - t) • v‖ + (r + m) / 2 * (u - t) := by
    have e : z u = (z t + (u - t) • v) + (z u - z t - (u - t) • v) := by abel
    rw [Real.norm_eq_abs, abs_of_pos hpos] at hu
    calc ‖z u‖ = ‖(z t + (u - t) • v) + (z u - z t - (u - t) • v)‖ := by rw [← e]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hu)
  rw [slope_def_field, div_lt_iff₀ hpos]
  simp only [Function.comp_apply]
  nlinarith

/-- A curve whose norm, wherever it meets the barrier `A exp (-(c t))`, decreases at `C` times its
size, with `C > c`, stays below the barrier. -/
theorem norm_le_of_barrier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z v : ℝ → E}
    {A c C : ℝ} (hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (v t) (Ici 0) t) (h0 : ‖z 0‖ ≤ A) (hA : 0 < A)
    (hcC : c < C)
    (hstep : ∀ t, 0 ≤ t → ‖z t‖ = A * Real.exp (-(c * t)) →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ‖z t + h • v t‖ ≤ ‖z t‖ - h * (C * ‖z t‖)) :
    ∀ t, 0 ≤ t → ‖z t‖ ≤ A * Real.exp (-(c * t)) := by
  classical
  intro T hT
  have hB : ∀ t, HasDerivAt (fun t => A * Real.exp (-(c * t)))
      (A * (Real.exp (-(c * t)) * -(c * 1))) t := fun t =>
    (((hasDerivAt_id t).const_mul c).fun_neg.exp).const_mul A
  have hz' : ∀ t, 0 ≤ t → HasDerivWithinAt z (v t) (Ici t) t := fun t ht =>
    (hz t ht).mono (Ici_subset_Ici.2 ht)
  refine image_norm_le_of_liminf_right_slope_norm_lt_deriv_boundary (a := 0) (b := T) (f := z)
    (f' := fun t => if ‖z t‖ = A * Real.exp (-(c * t)) then -(C * ‖z t‖) else ‖v t‖)
    (B := fun t => A * Real.exp (-(c * t)))
    (B' := fun t => A * (Real.exp (-(c * t)) * -(c * 1)))
    (fun t ht => ((hz t ht.1).mono Icc_subset_Ici_self).continuousWithinAt) ?_ (by simpa using h0)
    (fun t _ => (hB t).continuousAt.continuousWithinAt) (fun t _ => (hB t).hasDerivWithinAt) ?_
    ⟨hT, le_rfl⟩
  · intro t ht r hr
    by_cases hc : ‖z t‖ = A * Real.exp (-(c * t))
    · simp only [hc, ite_true] at hr
      refine frequently_slope_lt (hz' t ht.1) (hstep t ht.1 hc) ?_
      rw [hc]; exact hr
    · simp only [hc, ite_false] at hr
      refine ((hz' t ht.1).liminf_right_slope_norm_le hr).mono fun u hu => ?_
      rw [slope_def_field, div_eq_inv_mul]
      exact hu
  · intro t _ hc
    simp only [hc, ite_true]
    have : 0 < A * Real.exp (-(c * t)) := by positivity
    nlinarith

/-! ## Solutions of (SBRD) in the ball -/

theorem stationary_le_one {P : Matrix G.State G.State ℝ} {Γ : G.State → ℝ}
    (h : G.IsStationaryDist P Γ) (s : G.State) : Γ s ≤ 1 := by
  rw [← h.2.1]
  exact Finset.single_le_sum (fun s _ => h.1 s) (Finset.mem_univ s)

/-- An Euler step of (SBRD) towards the rest point `p` shrinks the distance from `p`. -/
theorem ContractsNear.euler_step {θ p q : G.StrategyProfile} {r k τ η γ : ℝ}
    (h : ContractsNear G θ r k τ η) (hk : k ≤ 1 / 2) (hp : G.IsStrategyProfile p)
    (hfix : G.smoothedBestResponse τ p = p) (hdp : dist p θ < r) (hη : ∀ i s a, η ≤ p i s a)
    (hq : G.IsStrategyProfile q) (hdq : dist q θ < r) {Γ : G.State → ℝ} (hΓ : ∀ s, γ ≤ Γ s)
    (hΓ1 : ∀ s, Γ s ≤ 1) (γ0 : 0 < γ) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) :
    ‖(q - p) + t • G.sbrdField τ q Γ‖ ≤ ‖q - p‖ - t * (γ / 2 * ‖q - p‖) := by
  set D := ‖q - p‖ with hD
  have D0 : 0 ≤ D := norm_nonneg _
  have hB : dist p (G.smoothedBestResponse τ q) ≤ 1 / 2 * D := by
    have := h.lip p q hp hq hdp hdq hη
    rw [hfix, dist_comm p q, dist_eq_norm q p] at this
    exact this.trans (mul_le_mul_of_nonneg_right hk D0)
  have hγ1 : γ ≤ 1 ∨ IsEmpty G.State := by
    rcases isEmpty_or_nonempty G.State with he | ⟨⟨s⟩⟩
    · exact Or.inr he
    · exact Or.inl ((hΓ s).trans (hΓ1 s))
  rcases hγ1 with hγ1 | he
  swap
  · have e : ∀ x : G.StrategyProfile, x = 0 := fun x => funext fun i => funext fun s => he.elim s
    rw [e (_ + _), hD, e (q - p)]
    simp
  have hR : 0 ≤ D - t * (γ / 2 * D) := by
    have : t * (γ / 2 * D) ≤ 1 * (1 * D) := by
      refine mul_le_mul t1 (mul_le_mul_of_nonneg_right (by linarith) D0) (by positivity) zero_le_one
    linarith
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i => (pi_norm_le_iff_of_nonneg hR).2 fun s =>
    (pi_norm_le_iff_of_nonneg hR).2 fun a => ?_
  have e : ((q - p) + t • G.sbrdField τ q Γ) i s a =
      (1 - t * Γ s) * (q i s a - p i s a) +
        t * Γ s * (G.smoothedBestResponse τ q i s a - p i s a) := by
    change q i s a - p i s a + t * (Γ s * (G.smoothedBestResponse τ q i s a - q i s a)) = _
    ring
  have b1 : |q i s a - p i s a| ≤ D := by
    have := abs_entry_sub_le q p i s a
    rwa [dist_eq_norm] at this
  have b2 : |G.smoothedBestResponse τ q i s a - p i s a| ≤ 1 / 2 * D := by
    rw [abs_sub_comm]
    exact (abs_entry_sub_le p _ i s a).trans hB
  have c0 : 0 < Γ s := γ0.trans_le (hΓ s)
  have c1 : t * Γ s ≤ 1 :=
    (mul_le_mul t1 (hΓ1 s) c0.le zero_le_one).trans_eq (one_mul 1)
  rw [e, Real.norm_eq_abs]
  calc _ ≤ (1 - t * Γ s) * D + t * Γ s * (1 / 2 * D) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left b1 (by linarith)
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left b2 (by positivity)
    _ = D - t * (Γ s / 2 * D) := by ring
    _ ≤ _ := by
        have : t * (γ / 2 * D) ≤ t * (Γ s / 2 * D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [hΓ s]) D0) t0.le
        linarith

/-- Every solution of (SBRD) that starts within `r - 2 dist p θ` of `θ` converges to the rest point
`p` at a rate that does not depend on the solution. -/
theorem ContractsNear.solution_bound (hG : G.Valid) {θ p : G.StrategyProfile} {r k τ η : ℝ}
    (h : ContractsNear G θ r k τ η) (hk : k ≤ 1 / 2) (hp : G.IsRestPoint τ p) (hdp : dist p θ < r)
    (hη : ∀ i s a, η ≤ p i s a) : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ → G.StrategyProfile,
      IsSbrdSolution G τ x → dist (x 0) θ + 2 * dist p θ < r →
        ∀ t : ℝ, 0 ≤ t → dist (x t) p ≤ Real.exp (-(c * t)) * dist (x 0) p := by
  obtain ⟨hp1, hfix⟩ := (isRestPoint_iff hG τ p).1 hp
  obtain ⟨γ, γ0, hγ⟩ := exists_weight_lower hG h.eta_pos
  refine ⟨γ / 4, by positivity, fun x hx hx0 t ht => ?_⟩
  have hsol : ∀ t : ℝ, ∃ v : G.StrategyProfile, 0 ≤ t →
      IsSbrdVelocity G τ (x t) v ∧ HasDerivWithinAt x v (Ici 0) t := fun t => by
    by_cases ht : 0 ≤ t
    · obtain ⟨v, hv⟩ := (hx t ht).2
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose v hv using hsol
  -- The bound with a barrier slightly above the initial distance.
  have key : ∀ A : ℝ, dist (x 0) p < A → A + dist p θ < r →
      dist (x t) p ≤ A * Real.exp (-(γ / 4 * t)) := by
    intro A hA hAr
    have A0 : 0 < A := dist_nonneg.trans_lt hA
    rw [dist_eq_norm] at hA ⊢
    refine norm_le_of_barrier (z := fun t => x t - p) (v := v) (C := γ / 2)
      (fun t ht => (hv t ht).2.sub_const p) hA.le A0 (by linarith) (fun t ht hc s s0 s1 => ?_) t ht
    obtain ⟨Γ, hΓ, hvt⟩ := (hv t ht).1
    have hd : dist (x t) θ < r := by
      refine (dist_triangle _ p _).trans_lt (lt_of_le_of_lt (add_le_add ?_ le_rfl) hAr)
      rw [dist_eq_norm]
      refine hc.le.trans (mul_le_of_le_one_right A0.le (Real.exp_le_one_iff.2 ?_))
      have : 0 ≤ γ / 4 * t := by positivity
      linarith
    rw [hvt]
    have hlow := hγ _ (isStrategyProfile_smoothedBestResponse hG τ (x t)) (h.low _ (hx t ht).1) Γ hΓ
    exact h.euler_step hk hp1 hfix hdp hη (hx t ht).1 hd hlow (stationary_le_one hΓ) γ0 s0 s1
  have hgap : dist (x 0) p + dist p θ < r := by
    have := dist_triangle (x 0) θ p
    rw [dist_comm θ p] at this
    linarith
  have hE := Real.exp_pos (-(γ / 4 * t))
  refine le_of_forall_pos_lt_add fun ε ε0 => ?_
  set A := dist (x 0) p + min (ε / 2) ((r - (dist (x 0) p + dist p θ)) / 2) with hAdef
  have m0 : 0 < min (ε / 2) ((r - (dist (x 0) p + dist p θ)) / 2) :=
    lt_min (by linarith) (by linarith)
  have m1 := min_le_right (ε / 2) ((r - (dist (x 0) p + dist p θ)) / 2)
  have hb := key A (by linarith) (by linarith)
  have hE1 : Real.exp (-(γ / 4 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ γ / 4 * t := by positivity
    linarith)
  have h3 : min (ε / 2) ((r - (dist (x 0) p + dist p θ)) / 2) * Real.exp (-(γ / 4 * t)) ≤ ε / 2 :=
    (mul_le_of_le_one_right m0.le hE1).trans (min_le_left _ _)
  calc dist (x t) p ≤ A * Real.exp (-(γ / 4 * t)) := hb
    _ = Real.exp (-(γ / 4 * t)) * dist (x 0) p +
        min (ε / 2) ((r - (dist (x 0) p + dist p θ)) / 2) * Real.exp (-(γ / 4 * t)) := by
          rw [hAdef]; ring
    _ < _ := by linarith

end LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable
