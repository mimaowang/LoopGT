module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PureEquilibriaSbrdStable.Estimates

/-!
# Claim `pure_equilibria_sbrd_stable`: the smoothed best response near a strict profile

`exists_contractsNear`: around a strict pure profile `θ` there is a ball, whose radius does not
depend on `τ`, on which for small `τ` the smoothed best response is close to `θ` and is a
contraction towards every profile `p` whose probabilities are at least `η`, a lower bound of the
smoothed best response itself. The other profile may lie on the boundary of the simplex, where the
entropy has an infinite slope: this is why the estimate also covers solutions that start at pure
profiles.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable

open LoopGT.AlgorithmicCollusion Instance Matrix

variable {G : Instance}

/-- At `τ`, on the ball of radius `r` around `θ`, the smoothed best response is within `k` of `θ`
and contracts by the factor `k` towards every profile with probabilities at least `η`. Everywhere
its own probabilities are at least `η`. -/
structure ContractsNear (G : Instance) (θ : G.StrategyProfile) (r k τ η : ℝ) : Prop where
  eta_pos : 0 < η
  eta_le_one : η ≤ 1
  low : ∀ q, G.IsStrategyProfile q → ∀ i s a, η ≤ G.smoothedBestResponse τ q i s a
  near : ∀ q, G.IsStrategyProfile q → dist q θ < r → dist (G.smoothedBestResponse τ q) θ ≤ k
  lip : ∀ p q, G.IsStrategyProfile p → G.IsStrategyProfile q → dist p θ < r → dist q θ < r →
    (∀ i s a, η ≤ p i s a) →
      dist (G.smoothedBestResponse τ p) (G.smoothedBestResponse τ q) ≤ k * dist p q

theorem IsStrictPure.exists_gap (hG : G.Valid) {θ : G.StrategyProfile} {e : G.State → G.Profile}
    (h : ∀ i s a, a ≠ e s i → G.actionValue 0 θ i s a < G.actionValue 0 θ i s (e s i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i s a, a ≠ e s i → core G 0 θ i s a ≤ core G 0 θ i s (e s i) - 3 * c := by
  classical
  have : Nonempty (G.Player × G.State × G.Action) :=
    ⟨⟨⟨0, by have := hG.two_le_numPlayers; omega⟩, hG.nonempty_state.some, ⟨0, hG.numActions_pos⟩⟩⟩
  obtain ⟨x, hx⟩ := Finite.exists_min fun x : G.Player × G.State × G.Action =>
    if x.2.2 = e x.2.1 x.1 then (1 : ℝ) else
      core G 0 θ x.1 x.2.1 (e x.2.1 x.1) - core G 0 θ x.1 x.2.1 x.2.2
  have h' : ∀ i s a, a ≠ e s i → core G 0 θ i s a < core G 0 θ i s (e s i) := fun i s a ha => by
    have := h i s a ha
    rw [actionValue_eq_core, actionValue_eq_core] at this
    linarith
  set m := if x.2.2 = e x.2.1 x.1 then (1 : ℝ) else
      core G 0 θ x.1 x.2.1 (e x.2.1 x.1) - core G 0 θ x.1 x.2.1 x.2.2 with hm
  have m0 : 0 < m := by
    rw [hm]
    split_ifs with hc
    · exact one_pos
    · exact sub_pos.2 (h' _ _ _ hc)
  refine ⟨m / 3, by positivity, fun i s a ha => ?_⟩
  have := hx (i, s, a)
  simp only [ha, ite_false] at this
  linarith

/-- The logarithm of the lower bound of the smoothed best response, times `τ`, stays bounded. -/
theorem abs_entropyCost_sub_le {τ K l η : ℝ} (hτ : 0 < τ) (h1 : τ ≤ 1) (hl : 0 ≤ l) (hη : 0 < η)
    (hlog : |Real.log η| ≤ 2 * K / τ + l) {p q : G.StrategyProfile} (hp : G.IsStrategyProfile p)
    (hq : G.IsStrategyProfile q) (hpη : ∀ i s a, η ≤ p i s a) (i : G.Player) (s : G.State) :
    |G.entropyCost τ (p i s) - G.entropyCost τ (q i s)| ≤
      G.numActions * (1 + l + 2 * K) * dist p q := by
  unfold entropyCost
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hτ]
  have h2 : |∑ a, (p i s a * Real.log (p i s a) - q i s a * Real.log (q i s a))| ≤
      G.numActions * ((1 + (2 * K / τ + l)) * dist p q) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _a : G.Action, (1 + (2 * K / τ + l)) * dist p q := Finset.sum_le_sum fun a _ => by
          refine (abs_mul_log_sub_le hη (hpη i s a) ((hp i s).le_one a) ((hq i s).nonneg a)
            ((hq i s).le_one a)).trans ?_
          exact mul_le_mul (by linarith) (abs_entry_sub_le p q i s a) (abs_nonneg _)
            (by linarith [abs_nonneg (Real.log η)])
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left h2 hτ.le).trans ?_
  have e : τ * (G.numActions * ((1 + (2 * K / τ + l)) * dist p q)) =
      G.numActions * (τ * (1 + l) + 2 * K) * dist p q := by
    field_simp
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) dist_nonneg
  nlinarith

theorem exp_div_le {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    Real.exp (-(c / τ)) / τ ≤ 2 * τ / c ^ 2 := by
  have hu : 0 < c / τ := by positivity
  have h := Real.quadratic_le_exp_of_nonneg hu.le
  have h2 : (c / τ) ^ 2 / 2 ≤ Real.exp (c / τ) := by linarith
  rw [Real.exp_neg, div_le_div_iff₀ hτ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  calc c ^ 2 = (c / τ) ^ 2 / 2 * (2 * τ * τ) := by field_simp
    _ ≤ Real.exp (c / τ) * (2 * τ * τ) := mul_le_mul_of_nonneg_right h2 (by positivity)

theorem exists_contractsNear (hG : G.Valid) {θ : G.StrategyProfile} (h : IsStrictPure G θ) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℝ, 0 < k → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      ∃ η : ℝ, ContractsNear G θ r k τ η := by
  obtain ⟨e, he, hs⟩ := h
  have hθ : G.IsStrategyProfile θ := PlaysProfile.isStrategyProfile (e := e) he
  obtain ⟨c, c0, hc⟩ := IsStrictPure.exists_gap hG hs
  obtain ⟨K, κ, K0, κ0, hK, hκ⟩ := exists_core_bound hG
  have := hG.nonempty_action
  set n : ℝ := (G.numActions : ℝ) with hn
  have n1 : 1 ≤ n := by rw [hn]; exact_mod_cast hG.numActions_pos
  set l := Real.log n with hl
  have l0 : 0 ≤ l := Real.log_nonneg n1
  set Λ := n * (1 + l + 2 * K) with hΛ
  have Λ0 : 0 ≤ Λ := by positivity
  refine ⟨c / (2 * κ), by positivity, fun k k0 => ?_⟩
  set M := κ * l + n * (2 / c ^ 2) + (n + 1) * (2 * (κ * (1 + Λ)) * (2 / c ^ 2)) + 1 with hM
  have M0 : 0 < M := by positivity
  refine ⟨min 1 (min (c / 2) k / M), by positivity, fun τ t0 ht => ?_⟩
  have t1 : τ ≤ 1 := (ht.trans_le (min_le_left _ _)).le
  have hτM : M * τ ≤ min (c / 2) k := by
    have := (ht.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ M0] at this
    linarith
  have hM1 : κ * l * τ ≤ c / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ t0.le) (hτM.trans (min_le_left _ _))
    rw [hM]
    have : 0 ≤ n * (2 / c ^ 2) + (n + 1) * (2 * (κ * (1 + Λ)) * (2 / c ^ 2)) := by positivity
    linarith
  have hM2 : n * (2 / c ^ 2) * τ ≤ k := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ t0.le) (hτM.trans (min_le_right _ _))
    rw [hM]
    have : 0 ≤ κ * l + (n + 1) * (2 * (κ * (1 + Λ)) * (2 / c ^ 2)) := by positivity
    linarith
  have hM3 : (n + 1) * (2 * (κ * (1 + Λ)) * (2 / c ^ 2)) * τ ≤ k := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ t0.le) (hτM.trans (min_le_right _ _))
    rw [hM]
    have : 0 ≤ κ * l + n * (2 / c ^ 2) := by positivity
    linarith
  set E := Real.exp (-(c / τ)) with hE
  have E0 : 0 < E := Real.exp_pos _
  have hEτ : E / τ ≤ 2 / c ^ 2 * τ := (exp_div_le c0 t0).trans_eq (by ring)
  have hE1 : E ≤ 2 / c ^ 2 * τ := by
    refine le_trans ?_ hEτ
    rw [le_div_iff₀ t0]
    exact mul_le_of_le_one_right E0.le t1
  have hEn : n * E ≤ k := by
    refine le_trans ?_ hM2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hE1 (by linarith)
  -- The gap between the played action and the others persists in the ball.
  have hgap : ∀ q, G.IsStrategyProfile q → dist q θ < c / (2 * κ) → ∀ i s a, a ≠ e s i →
      core G τ q i s a ≤ core G τ q i s (e s i) - c := by
    intro q hq hd i s a ha
    have hb : ∀ b, |core G τ q i s b - core G 0 θ i s b| ≤ c := fun b => by
      refine ((hκ τ 0 le_rfl zero_le_one q θ hq hθ i (τ * l) (fun s => ?_) s).2 b).trans ?_
      · rw [entropyCost_zero, sub_zero]
        exact abs_entropyCost_le hG t0.le (hq i s)
      · have : κ * dist q θ ≤ c / 2 := by
          rw [lt_div_iff₀ (by positivity)] at hd
          linarith
        nlinarith
    have b1 := (abs_le.1 (hb a)).2
    have b2 := (abs_le.1 (hb (e s i))).1
    linarith [hc i s a ha]
  set η := Real.exp (-(2 * K / τ)) / n with hη
  have η0 : 0 < η := by positivity
  have hlow : ∀ q, G.IsStrategyProfile q → ∀ i s a, η ≤ G.smoothedBestResponse τ q i s a := by
    intro q hq i s a
    rw [best_eq_logit_core]
    have := le_logit (C := 2 * K) t0 (V := core G τ q i s) (fun a b => by
      have b1 := abs_le.1 (hK τ t0.le t1 q hq i s a)
      have b2 := abs_le.1 (hK τ t0.le t1 q hq i s b)
      linarith [b1.1, b2.2]) a
    rwa [Fintype.card_fin] at this
  have hlog : |Real.log η| ≤ 2 * K / τ + l := by
    rw [hη, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, abs_of_nonpos]
    · linarith
    · have : 0 ≤ 2 * K / τ := by positivity
      linarith
  refine ⟨η, η0, ?_, hlow, ?_, ?_⟩
  · rw [hη, div_le_one (by positivity)]
    refine le_trans (Real.exp_le_one_iff.2 ?_) n1
    have : 0 ≤ 2 * K / τ := by positivity
    linarith
  · intro q hq hd
    refine dist_le_of_entry k0.le fun i s a => ?_
    have hB := isInteriorMixed_smoothedBestResponse hG τ q i s
    have hother : ∀ b, b ≠ e s i → G.smoothedBestResponse τ q i s b ≤ E := fun b hb => by
      rw [best_eq_logit_core]
      exact logit_le_of_gap t0 (hgap q hq hd i s b hb)
    have hEk : E ≤ k := le_trans (le_mul_of_one_le_left E0.le n1) hEn
    rw [he i s a]
    split_ifs with ha
    · subst ha
      have h1 : 1 - G.smoothedBestResponse τ q i s (e s i) ≤ n * E := by
        rw [← hB.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (e s i)), add_sub_cancel_left]
        refine (Finset.sum_le_sum fun b hb => hother b (Finset.ne_of_mem_erase hb)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ E0.le
        have := Finset.card_le_univ (Finset.univ.erase (e s i))
        rw [Fintype.card_fin] at this
        rw [hn]
        exact_mod_cast this
      have h2 : G.smoothedBestResponse τ q i s (e s i) ≤ 1 :=
        (isStrategyProfile_smoothedBestResponse hG τ q i s).le_one _
      rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [sub_zero, abs_of_pos (hB.1 a)]
      exact (hother a ha).trans hEk
  · intro p q hp hq hdp hdq hpη
    have d0 : 0 ≤ dist p q := dist_nonneg
    refine dist_le_of_entry (by positivity) fun i s a => ?_
    have hD := fun a => (hκ τ τ t0.le t1 p q hp hq i (Λ * dist p q)
      (fun s => abs_entropyCost_sub_le t0 t1 l0 η0 hlog hp hq hpη i s) s).2 a
    rw [best_eq_logit_core, best_eq_logit_core]
    refine (abs_logit_sub_le t0 (hgap p hp hdp i s) (hgap q hq hdq i s) hD a).trans ?_
    rw [Fintype.card_fin, ← hn]
    calc (n + 1) * (E * (2 * (κ * (dist p q + Λ * dist p q)) / τ)) =
          (n + 1) * (2 * (κ * (1 + Λ)) * (E / τ)) * dist p q := by ring
      _ ≤ (n + 1) * (2 * (κ * (1 + Λ)) * (2 / c ^ 2 * τ)) * dist p q := by gcongr
      _ = (n + 1) * (2 * (κ * (1 + Λ)) * (2 / c ^ 2)) * τ * dist p q := by ring
      _ ≤ k * dist p q := mul_le_mul_of_nonneg_right hM3 d0

/-! ## The rest point -/

theorem isClosed_strategyProfile : IsClosed {q : G.StrategyProfile | G.IsStrategyProfile q} := by
  have e : ∀ i s a, Continuous fun q : G.StrategyProfile => q i s a := fun i s a => by fun_prop
  have : {q : G.StrategyProfile | G.IsStrategyProfile q} =
      ⋂ i, ⋂ s, ({q | ∀ a, 0 ≤ q i s a} ∩ {q | ∑ a, q i s a = 1}) := by
    ext q
    simp [IsStrategyProfile, IsStrategy, IsMixed]
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun s => IsClosed.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const (e i s a)
  · exact isClosed_eq (continuous_finsetSum _ fun a _ => e i s a) continuous_const

/-- For small `τ` there is exactly one rest point in the ball, and it lies within `k` of `θ`. -/
theorem ContractsNear.exists_restPoint (hG : G.Valid) {θ : G.StrategyProfile}
    (hθ : G.IsStrategyProfile θ) {r k τ η : ℝ} (h : ContractsNear G θ r k τ η) (hk : k ≤ 1 / 2)
    (hkr : k < r) (k0 : 0 < k) :
    ∃ p, G.IsRestPoint τ p ∧ (∀ i s a, η ≤ p i s a) ∧ dist p θ ≤ k ∧
      ∀ q, G.IsRestPoint τ q → dist q θ < r → q = p := by
  set S : Set G.StrategyProfile :=
    {q | G.IsStrategyProfile q} ∩ (Metric.closedBall θ k ∩ {q | ∀ i s a, η ≤ q i s a}) with hS
  have hcl : IsClosed S := by
    refine isClosed_strategyProfile.inter (Metric.isClosed_closedBall.inter ?_)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun s => isClosed_iInter fun a =>
      isClosed_le continuous_const (by fun_prop)
  have hball : ∀ q ∈ S, dist q θ < r := fun q hq => (Metric.mem_closedBall.1 hq.2.1).trans_lt hkr
  have hstep : ∀ q, G.IsStrategyProfile q → dist q θ < r → G.smoothedBestResponse τ q ∈ S :=
    fun q hq hd => ⟨isStrategyProfile_smoothedBestResponse hG τ q,
      Metric.mem_closedBall.2 (h.near q hq hd), h.low q hq⟩
  have hmaps : Set.MapsTo (G.smoothedBestResponse τ) S S := fun q hq => hstep q hq.1 (hball q hq)
  have hcontr : ContractingWith (1 / 2) (hmaps.restrict (G.smoothedBestResponse τ) S S) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
    have := h.lip p.1 q.1 p.2.1 q.2.1 (hball _ p.2) (hball _ q.2) p.2.2.2
    refine this.trans ?_
    have e : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right hk dist_nonneg
  obtain ⟨p, hpS, hp, -⟩ := ContractingWith.exists_fixedPoint' hcl.isComplete hmaps hcontr
    (hstep θ hθ (by rw [dist_self]; linarith)) (edist_ne_top _ _)
  refine ⟨p, (isRestPoint_iff hG τ p).2 ⟨hpS.1, hp⟩, hpS.2.2, Metric.mem_closedBall.1 hpS.2.1, ?_⟩
  intro q hq hd
  obtain ⟨hq1, hq2⟩ := (isRestPoint_iff hG τ q).1 hq
  have := h.lip p q hpS.1 hq1 (hball p hpS) hd hpS.2.2
  rw [hq2, show G.smoothedBestResponse τ p = p from hp] at this
  have d0 : dist p q ≤ 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact (dist_le_zero.1 d0).symm

end LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable
