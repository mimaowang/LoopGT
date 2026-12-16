module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PureEquilibriaSbrdStable.Regular

/-!
# Claim `pure_equilibria_sbrd_stable`: regular and non-regular Prisoners' dilemmas

The repeated Prisoners' dilemma of [CCPW26], Appendix B, with recall `1`.

* For `δ > g / (1 + g)` it is not a regular game (`not_isRegularGame_pd`). Let
  `D = g / (δ (1 + g)) < 1`. For every `t ∈ [D, 1]` the profile `recip g δ t`, in which each player
  plays `C` with probability `t` if the other played `C` in the last period and `t - D` if the other
  played `D`, makes each player indifferent in every state, so it is an equilibrium. A line of
  equilibria passes through `recip g δ t`, so the derivative of the map `M` vanishes along it. These
  are equilibria of the family of V. Bhaskar, G. J. Mailath and S. Morris, Review of Economic
  Dynamics 11 (2008) 515–528, Theorem 1, after J. C. Ely and J. Välimäki (2002).
* For `δ = 0` it is a regular game (`isRegularGame_pd_zero`): `D` is dominant in every state, so the
  only equilibrium plays `DD` everywhere and is strict.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable

open LoopGT.AlgorithmicCollusion Instance Matrix Filter Topology

/-- The Prisoners' dilemma with recall `1`, with its fields visible to unification. -/
abbrev pd (g δ : ℝ) : Instance where
  numPlayers := 2
  numActions := 2
  payoff := fun i a => if i = 0 then pdStagePayoff g (a 0) (a 1) else pdStagePayoff g (a 1) (a 0)
  discount := δ
  recallLength := 1

theorem pd_eq (g δ : ℝ) : prisonersDilemma g δ 1 = pd g δ := rfl

theorem pdv (g : ℝ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) : (pd g δ).Valid :=
  pd_valid (g := g) h0 h1

theorem pd_next' {g δ : ℝ} (s : (pd g δ).State) (b : (pd g δ).Profile) :
    (pd g δ).next s b = fun _ => b := pd_next (g := g) (δ := δ) s b

/-- The other player. -/
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem other_other (i : Fin 2) : other (other i) = i := by
  rcases fin_two_eq i with rfl | rfl <;> simp [other]

theorem other_ne (i : Fin 2) : other i ≠ i := by
  rcases fin_two_eq i with rfl | rfl <;> simp [other]

theorem sum_fin_two_profile (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ b, f b = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, finTwoArrowEquiv]

/-- The average of a payoff that is a sum of a term of the other player's action and a term of the
own one. -/
theorem average_fin_two (p : Fin 2 → Fin 2 → ℝ) (hp : ∀ j, p j 0 + p j 1 = 1) (i : Fin 2) (k : ℝ)
    (h : Fin 2 → ℝ) :
    ∑ b : Fin 2 → Fin 2, (∏ j, p j (b j)) * (k * (if b (other i) = 0 then 1 else 0) + h (b i)) =
      k * p (other i) 0 + (p i 0 * h 0 + p i 1 * h 1) := by
  have h0 : p 0 1 = 1 - p 0 0 := by linarith [hp 0]
  have h1 : p 1 1 = 1 - p 1 0 := by linarith [hp 1]
  rw [sum_fin_two_profile]
  rcases fin_two_eq i with rfl | rfl <;> simp [other, Fin.prod_univ_two, h0, h1] <;> ring

variable {g δ : ℝ}

theorem pd_average {q : (pd g δ).StrategyProfile}
    (hq : (pd g δ).IsStrategyProfile q) (i : Fin 2)
    (s : (pd g δ).State) (k : ℝ) (h : Fin 2 → ℝ) :
    ∑ b : (pd g δ).Profile, (pd g δ).profileProb q s b *
        (k * (if b (other i) = 0 then 1 else 0) + h (b i)) =
      k * q (other i) s (0 : Fin 2) + (q i s (0 : Fin 2) * h 0 + q i s (1 : Fin 2) * h 1) := by
  refine average_fin_two (fun j a => q j s a) (fun j => ?_) i k h
  have := (hq j s).2
  exact (Fin.sum_univ_two (fun a : Fin 2 => q j s a)).symm.trans this

theorem pd_payoff_eq (i : Fin 2) (b : Fin 2 → Fin 2) :
    (pd g δ).payoff i b =
      (1 + g) * (if b (other i) = 0 then 1 else 0) + (if b i = 0 then -g else 0) := by
  have h : (if i = 0 then pdStagePayoff g (b 0) (b 1) else pdStagePayoff g (b 1) (b 0)) =
      (1 + g) * (if b (other i) = 0 then 1 else 0) + (if b i = 0 then -g else 0) := by
    rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq (b 0) with h0 | h0 <;>
      rcases fin_two_eq (b 1) with h1 | h1 <;> simp [other, pdStagePayoff, h0, h1]
  exact h

/-- The action value at a profile whose payoffs with continuation split as in `pd_average`. -/
theorem pd_core_eq {q : (pd g δ).StrategyProfile}
    (hq : (pd g δ).IsStrategyProfile q) (i : Fin 2)
    (s : (pd g δ).State) {k : ℝ} {h : Fin 2 → ℝ}
    (hf : ∀ b : Fin 2 → Fin 2, follow (pd g δ) 0 q i s b =
      k * (if b (other i) = 0 then 1 else 0) + h (b i)) (a : Fin 2) :
    (pd g δ).actionValue 0 q i s a = k * q (other i) s (0 : Fin 2) + h a := by
  rw [actionValue_eq_core, entropyCost_zero, sub_zero]
  unfold core
  simp only [deviationProb_eq]
  have e := pd_average (hq.update i ((pd g δ).isStrategy_pureStrategy a)) i s k h
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (e.trans ?_)
  · rw [hf b]
  · rw [Function.update_of_ne (other_ne i), Function.update_self]
    have hp : ∀ c : Fin 2, (pd g δ).pureStrategy a s c = if c = a then 1 else 0 :=
      fun c => rfl
    rw [hp, hp]
    rcases fin_two_eq a with rfl | rfl <;> simp

/-! ## A line of mixed equilibria -/

/-- The loss `D = g / (δ (1 + g))` in the probability of `C` that punishes a defection. -/
def drop (g δ : ℝ) : ℝ := g / (δ * (1 + g))

/-- Each player plays `C` with probability `t` after a `C` of the other, and `t - D` after a `D`. -/
def recip (g δ t : ℝ) : (pd g δ).StrategyProfile :=
  fun (i : Fin 2) (s : Fin 1 → Fin 2 → Fin 2) (a : Fin 2) =>
    if a = 0 then (if s 0 (other i) = 0 then t else t - drop g δ)
    else 1 - (if s 0 (other i) = 0 then t else t - drop g δ)

theorem recip_zero (t : ℝ) (i : Fin 2) (s : Fin 1 → Fin 2 → Fin 2) :
    recip g δ t i s (0 : Fin 2) = if s 0 (other i) = 0 then t else t - drop g δ := rfl

theorem recip_pos {t : ℝ} (hD : 0 < drop g δ) (h0 : drop g δ < t) (h1 : t < 1)
    (i : (pd g δ).Player) (s : (pd g δ).State)
    (a : (pd g δ).Action) : 0 < recip g δ t i s a := by
  have h : ∀ (i : Fin 2) (s : Fin 1 → Fin 2 → Fin 2) (a : Fin 2), 0 <
      (if a = 0 then (if s 0 (other i) = 0 then t else t - drop g δ)
        else 1 - (if s 0 (other i) = 0 then t else t - drop g δ)) := fun i s a => by
    split_ifs <;> linarith
  exact h i s a

theorem recip_isStrategyProfile {t : ℝ} (hD : 0 < drop g δ) (h0 : drop g δ < t) (h1 : t < 1) :
    (pd g δ).IsStrategyProfile (recip g δ t) := by
  refine fun i s => ⟨fun a => (recip_pos hD h0 h1 i s a).le, ?_⟩
  have h : ∀ z : ℝ, ∑ a : Fin 2, (if a = 0 then z else 1 - z) = 1 := fun z => by
    rw [Fin.sum_univ_two]; simp
  exact h _

theorem drop_spec (hg : 0 < g) (hδ : 0 < δ) : δ * ((1 + g) * drop g δ) = g := by
  unfold drop
  field_simp

/-- In `recip g δ t` every player is indifferent in every state, so it is an equilibrium. -/
theorem recip_isSPE (hg : 0 < g) (hδ : 0 < δ) (hδ1 : δ < 1) {t : ℝ} (h0 : drop g δ < t)
    (h1 : t < 1) : (pd g δ).IsSPE 0 (recip g δ t) := by
  have hD : 0 < drop g δ := by unfold drop; positivity
  have hG := pdv g hδ.le hδ1
  have hq := recip_isStrategyProfile hD h0 h1
  have hds := drop_spec hg hδ
  have h1δ : (1 - δ) ≠ 0 := by linarith
  set B := (δ * (1 + g) * t - g) / (1 - δ) with hB
  have hBe : B = δ * (1 + g) * t - g + δ * B := by rw [hB]; field_simp; ring
  -- The value of player `i`.
  have hW : ∀ i : Fin 2, (pd g δ).continuationValue 0 (recip g δ t) i =
      fun s => (1 + g) * recip g δ t (other i) s (0 : Fin 2) + B := by
    intro i
    refine continuationValue_eq_of_bellman hG hq 0 i fun s => ?_
    have hP : ∀ W : (pd g δ).State → ℝ,
        ∑ s', (pd g δ).transitionMatrix (recip g δ t) s s' * W s' =
          ∑ b, (pd g δ).profileProb (recip g δ t) s b * W fun _ => b := fun W => by
      unfold transitionMatrix transition
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [pd_next']
    have hav := pd_average hq i s (1 + g) fun _ => B
    have hs : recip g δ t i s (0 : Fin 2) + recip g δ t i s (1 : Fin 2) = 1 :=
      (Fin.sum_univ_two (fun a : Fin 2 => recip g δ t i s a)).symm.trans (hq i s).2
    have hav' : (1 + g) * recip g δ t (other i) s (0 : Fin 2) + B =
        ∑ b : (pd g δ).Profile,
          (pd g δ).profileProb (recip g δ t) s b *
            ((1 + g) * (if b (other i) = 0 then 1 else 0) + B) := by
      rw [hav, ← add_mul, hs, one_mul]
    rw [hP, perturbedPayoff, entropyCost_zero, sub_zero, expectedPayoff]
    refine hav'.trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hp := pd_payoff_eq (g := g) (δ := δ) i b
    have hr : recip g δ t (other i) (fun _ => b) (0 : Fin 2) =
        if b i = 0 then t else t - drop g δ := by
      have := recip_zero (g := g) (δ := δ) t (other i) fun _ => b
      rwa [other_other] at this
    rw [hp, hr]
    rcases fin_two_eq (b i) with hb | hb <;> simp only [hb] <;>
      simp only [one_ne_zero, ite_true, ite_false]
    · linear_combination (pd g δ).profileProb (recip g δ t) s b * hBe
    · linear_combination (pd g δ).profileProb (recip g δ t) s b * (hBe + hds)
  have hfol : ∀ (i : Fin 2) (s : (pd g δ).State) (b : Fin 2 → Fin 2),
      follow (pd g δ) 0 (recip g δ t) i s b =
        (1 + g) * (if b (other i) = 0 then 1 else 0) + (fun _ => B) (b i) := by
    intro i s b
    have hr : recip g δ t (other i) (fun _ => b) (0 : Fin 2) =
        if b i = 0 then t else t - drop g δ := by
      have := recip_zero (g := g) (δ := δ) t (other i) fun _ => b
      rwa [other_other] at this
    have hp := pd_payoff_eq (g := g) (δ := δ) i b
    unfold follow
    rw [hW i, hp, pd_next']
    change _ + δ * _ = _
    simp only [hr]
    rcases fin_two_eq (b i) with hb | hb <;> simp only [hb] <;>
      simp only [one_ne_zero, ite_true, ite_false]
    · linear_combination -hBe
    · linear_combination -(hBe + hds)
  refine isSPE_of_objective_le hG hq fun i s y hy => ?_
  have hQ : ∀ a, (pd g δ).actionValue 0 (recip g δ t) i s a =
      (1 + g) * recip g δ t (other i) s (0 : Fin 2) + B := fun a =>
    pd_core_eq (k := 1 + g) (h := fun _ => B) hq i s (hfol i s) a
  simp only [smoothedObjective, entropyCost_zero, sub_zero, hQ, ← Finset.sum_mul]
  rw [hy.2, (hq i s).2]

/-- Above the threshold of Nash reversion the Prisoners' dilemma is not a regular game. -/
theorem not_isRegularGame_pd (hg : 0 < g) (h : g / (1 + g) < δ) (h1 : δ < 1) :
    ¬ (pd g δ).IsRegularGame := by
  have hδ : 0 < δ := (by positivity : 0 < g / (1 + g)).trans h
  have hG := pdv g hδ.le h1
  have hD : 0 < drop g δ := by unfold drop; positivity
  have hD1 : drop g δ < 1 := by
    unfold drop
    rw [div_lt_one (by positivity)]
    rwa [div_lt_iff₀ (by positivity)] at h
  obtain ⟨t₀, l0, l1⟩ := exists_between hD1
  intro hreg
  obtain ⟨-, ref, href, hdiff, hinj⟩ := hreg _ (recip_isSPE hg hδ h1 l0 l1)
  set v : (pd g δ).StrategyProfile :=
    fun (_ : Fin 2) (_ : Fin 1 → Fin 2 → Fin 2) (a : Fin 2) => if a = 0 then 1 else -1 with hv
  have hline : HasDerivAt (recip g δ) v t₀ := by
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun s => hasDerivAt_pi.2 fun a => ?_
    have key : ∀ (c : Prop) [Decidable c] (a : Fin 2), HasDerivAt (fun t : ℝ =>
        if a = 0 then (if c then t else t - drop g δ) else 1 - (if c then t else t - drop g δ))
        (if a = 0 then 1 else -1) t₀ := by
      intro c _ a
      have hz : HasDerivAt (fun t : ℝ => if c then t else t - drop g δ) 1 t₀ := by
        by_cases hc : c
        · simpa [hc] using hasDerivAt_id' t₀
        · simpa [hc] using (hasDerivAt_id' t₀).sub_const (drop g δ)
      by_cases ha : a = 0
      · simpa [ha] using hz
      · simpa [ha] using hz.const_sub 1
    exact key _ a
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t₀ hline
  have hzero : (fun t => (pd g δ).regularityMap ref (recip g δ t)) =ᶠ[𝓝 t₀]
      fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds l0 l1] with t ht
    exact equilibriumZero.2 _ hG trivial _ ref (recip_isSPE hg hδ h1 ht.1 ht.2)
      fun i s => recip_pos hD ht.1 ht.2 i s _
  have e := hcomp.unique ((hasDerivAt_const t₀ _).congr_of_eventuallyEq hzero)
  have hv0 : v = 0 := hinj (e.trans (map_zero _).symm)
  have : v (0 : Fin 2) (fun _ => pdCooperate) (0 : Fin 2) = 0 := by rw [hv0]; rfl
  simp [hv] at this

/-! ## Without a future -/

/-- The profile that plays `DD` in every state. -/
def alwaysDefect (g δ : ℝ) : (pd g δ).StrategyProfile :=
  fun _ _ a => if a = 1 then 1 else 0

theorem pd_actionValue_zero {q : (pd g 0).StrategyProfile}
    (hq : (pd g 0).IsStrategyProfile q) (i : Fin 2)
    (s : (pd g 0).State) (a : Fin 2) :
    (pd g 0).actionValue 0 q i s a =
      (1 + g) * q (other i) s (0 : Fin 2) + if a = 0 then -g else 0 := by
  refine pd_core_eq (h := fun a => if a = 0 then -g else 0) hq i s (fun b => ?_) a
  have hp := pd_payoff_eq (g := g) (δ := 0) i b
  unfold follow
  rw [hp]
  change _ + (0 : ℝ) * _ = _
  rw [zero_mul, add_zero]

theorem isStrictPure_alwaysDefect (hg : 0 < g) :
    IsStrictPure (pd g 0) (alwaysDefect g 0) := by
  have hpl : PlaysProfile (alwaysDefect g 0) fun _ => pdDefect := fun i s a => rfl
  refine ⟨fun _ => pdDefect, hpl, fun i s a ha => ?_⟩
  have hq := hpl.isStrategyProfile
  rcases fin_two_eq a with rfl | rfl
  · have e0 := pd_actionValue_zero hq i s 0
    have e1 := pd_actionValue_zero hq i s 1
    simp only [ite_true, one_ne_zero, ite_false] at e0 e1
    refine e0.trans_lt (lt_of_lt_of_eq ?_ e1.symm)
    linarith
  · exact absurd rfl ha

/-- With `δ = 0` the Prisoners' dilemma is a regular game: its only equilibrium plays `DD` in every
state. -/
theorem isRegularGame_pd_zero (hg : 0 < g) : (pd g 0).IsRegularGame := by
  have hG := pdv g le_rfl zero_lt_one
  intro θ hθ
  have hC : ∀ (i : Fin 2) s, θ i s (0 : Fin 2) = 0 := by
    intro i s
    have h := objective_le_of_isSPE hG hθ i s
      ((pd g 0).isStrategy_pureStrategy 1 s)
    have e : ∀ y : (pd g 0).Action → ℝ,
        (pd g 0).smoothedObjective 0 θ i s y =
          y (0 : Fin 2) * ((1 + g) * θ (other i) s (0 : Fin 2) + -g) +
            y (1 : Fin 2) * ((1 + g) * θ (other i) s (0 : Fin 2) + 0) := fun y => by
      unfold smoothedObjective
      rw [entropyCost_zero, sub_zero]
      refine (Fin.sum_univ_two (fun a : Fin 2 =>
        y a * (pd g 0).actionValue 0 θ i s a)).trans ?_
      have e0 := pd_actionValue_zero hθ.1 i s 0
      have e1 := pd_actionValue_zero hθ.1 i s 1
      simp only [ite_true, one_ne_zero, ite_false] at e0 e1
      exact congrArg₂ (· + ·) (congrArg (y (0 : Fin 2) * ·) e0) (congrArg (y (1 : Fin 2) * ·) e1)
    rw [e, e] at h
    have p0 : (pd g 0).pureStrategy 1 s (0 : Fin 2) = 0 := rfl
    have p1 : (pd g 0).pureStrategy 1 s (1 : Fin 2) = 1 := rfl
    have hs : θ i s (0 : Fin 2) + θ i s (1 : Fin 2) = 1 :=
      (Fin.sum_univ_two (fun a : Fin 2 => θ i s a)).symm.trans (hθ.1 i s).2
    have hn : 0 ≤ θ i s (0 : Fin 2) := (hθ.1 i s).1 _
    rw [p0, p1] at h
    have h1 : θ i s (1 : Fin 2) = 1 - θ i s (0 : Fin 2) := by linarith
    rw [h1] at h
    nlinarith
  have hθD : θ = alwaysDefect g 0 := by
    funext i s a
    have hs : θ i s (0 : Fin 2) + θ i s (1 : Fin 2) = 1 :=
      (Fin.sum_univ_two (fun a : Fin 2 => θ i s a)).symm.trans (hθ.1 i s).2
    rcases fin_two_eq a with rfl | rfl
    · exact hC i s
    · have : θ i s (1 : Fin 2) = 1 := by linarith [hC i s]
      exact this
  rw [hθD]
  exact (isStrictPure_alwaysDefect hg).isRegular hG

end LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable
