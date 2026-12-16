module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PureEquilibriaSbrdStable
public import LoopGT.Domains.AlgorithmicCollusion.Proofs

/-!
# Claim `pure_equilibria_sbrd_stable`: estimates

* `abs_logit_sub_le`: where one value exceeds all others by `c`, the logit at the temperature `τ` is
  Lipschitz in the values with a constant of order `exp (-c / τ) / τ`.
* `abs_mul_log_sub_le`: `x ln x` is Lipschitz from a point `x ≥ η`, uniformly in the other point,
  which may be `0`.
* `core`: the action value without the entropy term of the current period, which the logit ignores.
  `exists_core_bound` bounds its change between two strategy profiles and two perturbations by the
  distance of the profiles and the change of the entropy terms.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable

open LoopGT.AlgorithmicCollusion Instance Matrix

/-! ## Real functions -/

theorem abs_exp_sub_le {x y m : ℝ} (hx : x ≤ m) (hy : y ≤ m) :
    |Real.exp x - Real.exp y| ≤ Real.exp m * |x - y| := by
  have key : ∀ u v : ℝ, u ≤ m → Real.exp u - Real.exp v ≤ Real.exp m * |u - v| := by
    intro u v hu
    have h1 : Real.exp v = Real.exp u * Real.exp (v - u) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (v - u)
    have h3 := Real.exp_pos u
    calc Real.exp u - Real.exp v ≤ Real.exp u * (u - v) := by rw [h1]; nlinarith
      _ ≤ Real.exp u * |u - v| := mul_le_mul_of_nonneg_left (le_abs_self _) h3.le
      _ ≤ Real.exp m * |u - v| :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hu) (abs_nonneg _)
  rw [abs_le]
  constructor
  · have := key y x hy
    rw [abs_sub_comm] at this
    linarith
  · exact key x y hx

theorem abs_mul_log_sub_le {x y η : ℝ} (hη : 0 < η) (hx : η ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) : |x * Real.log x - y * Real.log y| ≤ (1 + |Real.log η|) * |x - y| := by
  have x0 : 0 < x := hη.trans_le hx
  have hlx : Real.log x ≤ 0 := Real.log_nonpos x0.le hx1
  have hle : Real.log η ≤ Real.log x := Real.log_le_log hη hx
  rw [abs_of_nonpos (hle.trans hlx)]
  have g1 := gibbs_term hy x0
  rw [abs_le]
  constructor
  · rcases le_total y x with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      have : y * Real.log y ≤ y * Real.log x := by
        rcases hy.eq_or_lt with rfl | h0
        · simp
        · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 h) hy
      nlinarith
    · rw [abs_of_nonpos (sub_nonpos.2 h)]
      have y0 : 0 < y := x0.trans_le h
      have g2 := gibbs_term x0.le y0
      have hly : Real.log y ≤ 0 := Real.log_nonpos hy hy1
      nlinarith
  · rcases le_total y x with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      nlinarith
    · rw [abs_of_nonpos (sub_nonpos.2 h)]
      nlinarith

theorem abs_prod_sub_prod_le {ι : Type*} (S : Finset ι) {x y : ι → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j ≤ 1) (hy : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j ≤ 1) :
    |∏ j ∈ S, x j - ∏ j ∈ S, y j| ≤ ∑ j ∈ S, |x j - y j| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have e : x i * ∏ j ∈ S, x j - y i * ∏ j ∈ S, y j =
        (x i - y i) * ∏ j ∈ S, x j + y i * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    have p0 : 0 ≤ ∏ j ∈ S, x j := Finset.prod_nonneg fun j _ => hx j
    have p1 : ∏ j ∈ S, x j ≤ 1 := Finset.prod_le_one₀ (fun j _ => hx j) fun j _ => hx1 j
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg p0]
      exact mul_le_of_le_one_right (abs_nonneg _) p1
    · rw [abs_mul, abs_of_nonneg (hy i)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hy1 i)).trans ih

/-! ## The logit -/

section Logit

variable {α : Type*} [Fintype α]

theorem logit_sub_const (τ : ℝ) (V : α → ℝ) (k : ℝ) : logit τ (fun a => V a - k) = logit τ V := by
  funext a
  unfold logit
  simp only [sub_div, Real.exp_sub]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (Real.exp_pos _).ne']

theorem logit_eq_shift (τ : ℝ) (V : α → ℝ) (e a : α) :
    logit τ V a = Real.exp ((V a - V e) / τ) / ∑ b, Real.exp ((V b - V e) / τ) :=
  congrFun (logit_sub_const τ V (V e)).symm a

theorem one_le_sum_shift (τ : ℝ) (V : α → ℝ) (e : α) :
    1 ≤ ∑ b, Real.exp ((V b - V e) / τ) := by
  have := Finset.single_le_sum (f := fun b => Real.exp ((V b - V e) / τ))
    (fun b _ => (Real.exp_pos _).le) (Finset.mem_univ e)
  simpa using this

/-- The logit is `exp (-c / τ)`-close to the pure action whose value exceeds the others by `c`. -/
theorem logit_le_of_gap {τ c : ℝ} (hτ : 0 < τ) {V : α → ℝ} {e a : α} (h : V a ≤ V e - c) :
    logit τ V a ≤ Real.exp (-(c / τ)) := by
  rw [logit_eq_shift τ V e]
  refine (div_le_self (Real.exp_pos _).le (one_le_sum_shift τ V e)).trans ?_
  rw [Real.exp_le_exp, ← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) hτ.le

/-- All values within `C` of each other bound the logit from below. -/
theorem le_logit [Nonempty α] {τ C : ℝ} (hτ : 0 < τ) {V : α → ℝ} (h : ∀ a b, V b - V a ≤ C)
    (a : α) : Real.exp (-(C / τ)) / Fintype.card α ≤ logit τ V a := by
  rw [logit_eq_shift τ V a, sub_self, zero_div, Real.exp_zero, Real.exp_neg, ← one_div, div_div]
  have h1 := one_le_sum_shift τ V a
  refine one_div_le_one_div_of_le (by linarith) ?_
  calc ∑ b, Real.exp ((V b - V a) / τ) ≤ ∑ _b : α, Real.exp (C / τ) :=
        Finset.sum_le_sum fun b _ =>
          Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h a b) hτ.le)
    _ = Real.exp (C / τ) * Fintype.card α := by simp [mul_comm]

/-- Where the value of `e` exceeds the others by `c`, the logit has a small Lipschitz constant. -/
theorem abs_logit_sub_le {τ c D : ℝ} (hτ : 0 < τ) {V W : α → ℝ} {e : α}
    (hV : ∀ a, a ≠ e → V a ≤ V e - c) (hW : ∀ a, a ≠ e → W a ≤ W e - c)
    (hD : ∀ a, |V a - W a| ≤ D) (a : α) :
    |logit τ V a - logit τ W a| ≤
      (Fintype.card α + 1) * (Real.exp (-(c / τ)) * (2 * D / τ)) := by
  have D0 : 0 ≤ D := (abs_nonneg _).trans (hD e)
  set T := Real.exp (-(c / τ)) * (2 * D / τ) with hT
  have T0 : 0 ≤ T := by positivity
  have ht : ∀ b, |Real.exp ((V b - V e) / τ) - Real.exp ((W b - W e) / τ)| ≤ T := by
    intro b
    by_cases hb : b = e
    · subst hb; simpa using T0
    · refine (abs_exp_sub_le (m := -(c / τ)) ?_ ?_).trans ?_
      · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith [hV b hb]) hτ.le
      · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith [hW b hb]) hτ.le
      · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← sub_div, abs_div, abs_of_pos hτ]
        refine div_le_div_of_nonneg_right ?_ hτ.le
        have h1 := abs_le.1 (hD b)
        have h2 := abs_le.1 (hD e)
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [logit_eq_shift τ V e, logit_eq_shift τ W e]
  set u := Real.exp ((V a - V e) / τ)
  set w := Real.exp ((W a - W e) / τ)
  set Z := ∑ b, Real.exp ((V b - V e) / τ)
  set Y := ∑ b, Real.exp ((W b - W e) / τ)
  have hZ : 1 ≤ Z := one_le_sum_shift τ V e
  have hY : 1 ≤ Y := one_le_sum_shift τ W e
  have w0 : 0 ≤ w := (Real.exp_pos _).le
  have hwY : w ≤ Y := Finset.single_le_sum (f := fun b => Real.exp ((W b - W e) / τ))
    (fun b _ => (Real.exp_pos _).le) (Finset.mem_univ a)
  have hZY : |Y - Z| ≤ Fintype.card α * T := by
    rw [abs_sub_comm, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => ht b).trans ?_)
    simp
  have e1 : u / Z - w / Y = (u - w) / Z + w / Y * ((Y - Z) / Z) := by
    field_simp
    ring
  have Z0 : 0 < Z := by linarith
  have Y0 : 0 < Y := by linarith
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have a1 : |(u - w) / Z| ≤ T := by
    rw [abs_div, abs_of_pos Z0]
    exact (div_le_self (abs_nonneg _) hZ).trans (ht a)
  have a2 : |w / Y * ((Y - Z) / Z)| ≤ Fintype.card α * T := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos Z0, abs_of_pos Y0, abs_of_nonneg w0]
    have b1 : w / Y ≤ 1 := (div_le_one Y0).2 hwY
    have b2 : |Y - Z| / Z ≤ Fintype.card α * T := (div_le_self (abs_nonneg _) hZ).trans hZY
    calc w / Y * (|Y - Z| / Z) ≤ 1 * (|Y - Z| / Z) :=
          mul_le_mul_of_nonneg_right b1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact b2
  linarith

end Logit

/-! ## Values -/

variable {G : Instance}

theorem abs_entry_sub_le (θ θ' : G.StrategyProfile) (i : G.Player) (s : G.State) (a : G.Action) :
    |θ i s a - θ' i s a| ≤ dist θ θ' := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (θ i s) (θ' i s) a).trans
    ((dist_le_pi_dist (θ i) (θ' i) s).trans (dist_le_pi_dist θ θ' i))

theorem dist_le_of_entry {θ θ' : G.StrategyProfile} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i s a, |θ i s a - θ' i s a| ≤ d) : dist θ θ' ≤ d :=
  (dist_pi_le_iff hd).2 fun i => (dist_pi_le_iff hd).2 fun s => (dist_pi_le_iff hd).2 fun a => by
    rw [Real.dist_eq]; exact h i s a

/-- The payoff of the profile `b` in the state `s` with the continuation payoff that follows. -/
def follow (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player) (s : G.State)
    (b : G.Profile) : ℝ :=
  G.payoff i b + G.discount * G.continuationValue τ θ i (G.next s b)

/-- The action value without the entropy term of the current period. -/
def core (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player) (s : G.State)
    (a : G.Action) : ℝ :=
  ∑ b, G.deviationProb θ i s a b * follow G τ θ i s b

theorem actionValue_eq_core (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player) (s : G.State)
    (a : G.Action) : G.actionValue τ θ i s a = core G τ θ i s a - G.entropyCost τ (θ i s) := by
  simp [actionValue, core, follow, transition]

theorem best_eq_logit_core (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player) (s : G.State) :
    G.smoothedBestResponse τ θ i s = logit τ (core G τ θ i s) := by
  rw [smoothedBestResponse_eq_logit, ← logit_sub_const τ (core G τ θ i s) (G.entropyCost τ (θ i s))]
  congr 1
  funext a
  exact actionValue_eq_core τ θ i s a

theorem value_eq_follow {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ) (hG : G.Valid) (τ : ℝ)
    (i : G.Player) (s : G.State) : G.continuationValue τ θ i s =
      ∑ b, G.profileProb θ s b * follow G τ θ i s b - G.entropyCost τ (θ i s) := by
  have h : ∑ s', G.transitionMatrix θ s s' * G.continuationValue τ θ i s' =
      ∑ b, G.profileProb θ s b * G.continuationValue τ θ i (G.next s b) := by
    unfold transitionMatrix transition
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
  rw [continuationValue_bellman hθ hG τ i s, h]
  unfold perturbedPayoff expectedPayoff follow
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have : ∀ b, G.discount * (G.profileProb θ s b * G.continuationValue τ θ i (G.next s b)) =
      G.profileProb θ s b * (G.discount * G.continuationValue τ θ i (G.next s b)) := fun b => by
    ring
  simp only [this]
  ring

theorem abs_profileProb_sub_le {θ θ' : G.StrategyProfile} (h : G.IsStrategyProfile θ)
    (h' : G.IsStrategyProfile θ') (s : G.State) (b : G.Profile) :
    |G.profileProb θ s b - G.profileProb θ' s b| ≤ G.numPlayers * dist θ θ' := by
  refine (abs_prod_sub_prod_le Finset.univ (fun j => (h j s).nonneg _) (fun j => (h j s).le_one _)
    (fun j => (h' j s).nonneg _) fun j => (h' j s).le_one _).trans ?_
  refine (Finset.sum_le_sum fun j _ => abs_entry_sub_le θ θ' j s (b j)).trans ?_
  simp

theorem abs_deviationProb_sub_le {θ θ' : G.StrategyProfile} (h : G.IsStrategyProfile θ)
    (h' : G.IsStrategyProfile θ') (i : G.Player) (s : G.State) (a : G.Action) (b : G.Profile) :
    |G.deviationProb θ i s a b - G.deviationProb θ' i s a b| ≤ G.numPlayers * dist θ θ' := by
  unfold deviationProb
  split_ifs
  · refine (abs_prod_sub_prod_le _ (fun j => (h j s).nonneg _) (fun j => (h j s).le_one _)
      (fun j => (h' j s).nonneg _) fun j => (h' j s).le_one _).trans ?_
    refine (Finset.sum_le_sum fun j _ => abs_entry_sub_le θ θ' j s (b j)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    have := Finset.card_le_univ (Finset.univ.erase i)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  · simpa using by positivity

/-- The difference of two averages. -/
theorem abs_average_sub_le {ι : Type*} [Fintype ι] {p q f h : ι → ℝ} {d K M : ℝ}
    (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) (hpq : ∀ b, |p b - q b| ≤ d) (hh : ∀ b, |h b| ≤ K)
    (hfh : ∀ b, |f b - h b| ≤ M) :
    |∑ b, p b * f b - ∑ b, q b * h b| ≤ Fintype.card ι * (d * K) + M := by
  have e : ∑ b, p b * f b - ∑ b, q b * h b =
      ∑ b, (p b - q b) * h b + ∑ b, p b * (f b - h b) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b, |(p b - q b) * h b| ≤ ∑ _b : ι, d * K := Finset.sum_le_sum fun b _ => by
          rw [abs_mul]
          exact mul_le_mul (hpq b) (hh b) (abs_nonneg _) ((abs_nonneg _).trans (hpq b))
      _ = _ := by simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b, |p b * (f b - h b)| ≤ ∑ b, p b * M := Finset.sum_le_sum fun b _ => by
          rw [abs_mul, abs_of_nonneg (hp b)]
          exact mul_le_mul_of_nonneg_left (hfh b) (hp b)
      _ = M := by rw [← Finset.sum_mul, hp1, one_mul]

theorem abs_entropyCost_le (hG : G.Valid) {τ : ℝ} (hτ : 0 ≤ τ) {y : G.Action → ℝ}
    (hy : G.IsMixed y) : |G.entropyCost τ y| ≤ τ * Real.log G.numActions := by
  have h1 := entropyCost_nonpos hG hτ hy
  have h2 := neg_le_entropyCost hG hτ hy
  rw [abs_of_nonpos h1]
  linarith

/-- For `τ ∈ [0, 1]` the payoffs with continuation are bounded by one constant. -/
theorem exists_follow_bound (hG : G.Valid) : ∃ K : ℝ, 0 < K ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
    ∀ θ, G.IsStrategyProfile θ → ∀ i s b, |follow G τ θ i s b| ≤ K := by
  have hδ : 0 < 1 - G.discount := by linarith [hG.discount_lt_one]
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ i b, |G.payoff i b| ≤ U := by
    refine ⟨∑ i, ∑ b, |G.payoff i b|, fun i b => ?_⟩
    exact (Finset.single_le_sum (f := fun b => |G.payoff i b|) (fun b _ => abs_nonneg _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun i => ∑ b, |G.payoff i b|)
        (fun i _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i))
  set l := Real.log G.numActions with hl
  have l0 : 0 ≤ l := Real.log_natCast_nonneg _
  have U0 : 0 ≤ U := (abs_nonneg _).trans
    (hU ⟨0, by have := hG.two_le_numPlayers; omega⟩ fun _ => ⟨0, hG.numActions_pos⟩)
  set W := (U + l) / (1 - G.discount) with hW
  have W0 : 0 ≤ W := by positivity
  refine ⟨U + W + 1, by positivity, fun τ h0 h1 θ hθ i s b => ?_⟩
  have hP := isStochastic_transitionMatrix hθ
  have hp : ∀ s, |G.perturbedPayoff τ θ i s| ≤ U + l := fun s => by
    unfold perturbedPayoff
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |G.profileProb θ s a * G.payoff i a| ≤ ∑ a, G.profileProb θ s a * U :=
            Finset.sum_le_sum fun a _ => by
              rw [abs_mul, abs_of_nonneg (profileProb_nonneg hθ s a)]
              exact mul_le_mul_of_nonneg_left (hU i a) (profileProb_nonneg hθ s a)
        _ = U := by rw [← Finset.sum_mul, sum_profileProb hθ, one_mul]
    · exact (abs_entropyCost_le hG h0 (hθ i s)).trans (mul_le_of_le_one_left l0 h1)
  have hV : |G.continuationValue τ θ i (G.next s b)| ≤ W := by
    rw [abs_le]
    constructor
    · have := le_neumann_mulVec hP hG.discount_nonneg hG.discount_lt_one
        (fun s => (abs_le.1 (hp s)).1) (G.next s b)
      rw [neg_div] at this
      exact this
    · exact neumann_mulVec_le hP hG.discount_nonneg hG.discount_lt_one
        (fun s => (abs_le.1 (hp s)).2) (G.next s b)
  unfold follow
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hG.discount_nonneg]
  have := mul_le_of_le_one_left (abs_nonneg (G.continuationValue τ θ i (G.next s b)))
    hG.discount_lt_one.le
  linarith [hU i b]

/-- The bounds on values that the proof uses, with two constants that depend on the instance
alone. `h` bounds the change of the entropy terms. -/
theorem exists_core_bound (hG : G.Valid) : ∃ K κ : ℝ, 0 < K ∧ 0 < κ ∧
    (∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ∀ θ, G.IsStrategyProfile θ → ∀ i s a, |core G τ θ i s a| ≤ K) ∧
    ∀ τ τ' : ℝ, 0 ≤ τ' → τ' ≤ 1 → ∀ θ θ', G.IsStrategyProfile θ → G.IsStrategyProfile θ' →
      ∀ i, ∀ h : ℝ, (∀ s, |G.entropyCost τ (θ i s) - G.entropyCost τ' (θ' i s)| ≤ h) →
        ∀ s, |G.continuationValue τ θ i s - G.continuationValue τ' θ' i s| ≤
            κ * (dist θ θ' + h) ∧
          ∀ a, |core G τ θ i s a - core G τ' θ' i s a| ≤ κ * (dist θ θ' + h) := by
  obtain ⟨K, K0, hK⟩ := exists_follow_bound hG
  have hδ : 0 < 1 - G.discount := by linarith [hG.discount_lt_one]
  have d0 := hG.discount_nonneg
  set A : ℝ := Fintype.card G.Profile * (G.numPlayers * K) with hA
  have A0 : 0 ≤ A := by positivity
  set κ₁ := (A + 1) / (1 - G.discount) with hκ₁
  have k0 : 0 < κ₁ := by positivity
  refine ⟨K, A + κ₁, K0, by positivity, fun τ h0 h1 θ hθ i s a => ?_, ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b, |G.deviationProb θ i s a b * follow G τ θ i s b| ≤
          ∑ b, G.deviationProb θ i s a b * K := Finset.sum_le_sum fun b _ => by
            rw [abs_mul, abs_of_nonneg (deviationProb_nonneg hθ i s a b)]
            exact mul_le_mul_of_nonneg_left (hK τ h0 h1 θ hθ i s b)
              (deviationProb_nonneg hθ i s a b)
      _ = K := by rw [← Finset.sum_mul, sum_deviationProb hθ, one_mul]
  intro τ τ' h0 h1 θ θ' hθ hθ' i h hh
  have hne := hG.nonempty_state
  have hh0 : 0 ≤ h := (abs_nonneg _).trans (hh (Classical.arbitrary _))
  set D : G.State → ℝ := fun s => |G.continuationValue τ θ i s - G.continuationValue τ' θ' i s|
    with hD
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  have hf : ∀ s b, |follow G τ θ i s b - follow G τ' θ' i s b| ≤ G.discount * D s₀ := by
    intro s b
    have : follow G τ θ i s b - follow G τ' θ' i s b = G.discount *
        (G.continuationValue τ θ i (G.next s b) - G.continuationValue τ' θ' i (G.next s b)) := by
      unfold follow; ring
    rw [this, abs_mul, abs_of_nonneg d0]
    exact mul_le_mul_of_nonneg_left (hs₀ _ (Finset.mem_univ _)) d0
  have dn : 0 ≤ dist θ θ' := dist_nonneg
  have hstep : D s₀ ≤ A * dist θ θ' + G.discount * D s₀ + h := by
    have e : G.continuationValue τ θ i s₀ - G.continuationValue τ' θ' i s₀ =
        (∑ b, G.profileProb θ s₀ b * follow G τ θ i s₀ b -
          ∑ b, G.profileProb θ' s₀ b * follow G τ' θ' i s₀ b) -
        (G.entropyCost τ (θ i s₀) - G.entropyCost τ' (θ' i s₀)) := by
      rw [value_eq_follow hθ hG, value_eq_follow hθ' hG]; ring
    calc D s₀ = |(∑ b, G.profileProb θ s₀ b * follow G τ θ i s₀ b -
          ∑ b, G.profileProb θ' s₀ b * follow G τ' θ' i s₀ b) -
        (G.entropyCost τ (θ i s₀) - G.entropyCost τ' (θ' i s₀))| := by rw [← e]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add
          (abs_average_sub_le (profileProb_nonneg hθ s₀) (sum_profileProb hθ s₀)
            (abs_profileProb_sub_le hθ hθ' s₀) (hK τ' h0 h1 θ' hθ' i s₀) (hf s₀)) (hh s₀))
      _ = _ := by rw [hA]; ring
  have hDs : D s₀ ≤ κ₁ * (dist θ θ' + h) := by
    rw [hκ₁, div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith [mul_nonneg A0 hh0]
  have D0 : 0 ≤ D s₀ := abs_nonneg _
  intro s
  refine ⟨?_, fun a => ?_⟩
  · refine (hs₀ s (Finset.mem_univ s)).trans (hDs.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h2 := abs_average_sub_le (deviationProb_nonneg hθ i s a) (sum_deviationProb hθ i s a)
      (abs_deviationProb_sub_le hθ hθ' i s a) (hK τ' h0 h1 θ' hθ' i s) (hf s)
    have h3 : G.discount * D s₀ ≤ D s₀ := mul_le_of_le_one_left D0 hG.discount_lt_one.le
    unfold core
    calc _ ≤ _ := h2
      _ ≤ A * dist θ θ' + κ₁ * (dist θ θ' + h) := by rw [hA]; linarith
      _ ≤ _ := by nlinarith [mul_nonneg A0 hh0]

end LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable
