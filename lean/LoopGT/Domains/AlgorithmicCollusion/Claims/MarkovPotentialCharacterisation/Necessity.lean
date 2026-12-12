module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.MarkovPotentialCharacterisation
public import LoopGT.Domains.AlgorithmicCollusion.Proofs

/-!
# Claim `markov_potential_characterisation`: the necessary condition

Let `G` be a valid instance with recall `m ≥ 1`, discount `δ > 0` and an exact stage potential
`φ`, and suppose that `G^∞_m(0)` is a Markov potential game. Write `d^i = u^i - φ`; it ignores
player `i`'s own action. For two players `i ≠ k`, a profile `a`, an action `x ≠ a^k` of `k` and an
action `x' ≠ a^i` of `i`, compare four pure profiles from the state `s₀ = (a, ..., a)`: everyone
plays `a` forever; player `i` switches to `x'` forever; player `k` plays `a^k` when the last
profile shows `a^i` for player `i` and `x` otherwise; both switch. The Markov potential cancels in
the cross difference of player `i`'s and of player `k`'s values, which gives
`δ / (1 - δ) (u^i(a'') - u^i(a')) = δ / (1 - δ) (u^k(a'') - u^k(a'))` with `a' = (x', a^{-i})`
and `a'' = (x, a'^{-k})`. With the potential identity for `k` this says `d^i(a'') = d^i(a')`, so
`d^i` ignores the action of `k` too. Then `d^i` is constant, and `u^i - u^j = d^i - d^j` is
constant: the stage game has identical interests up to constants.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation

open LoopGT.AlgorithmicCollusion LoopGT.AlgorithmicCollusion.Instance Matrix

variable {G : Instance}

/-! ## Pure profiles -/

/-- A pure strategy of one player switched into a profile that plays pure profiles. -/
theorem playsProfile_update_pure {θ : G.StrategyProfile} {e : G.State → G.Profile}
    (h : PlaysProfile θ e) (k : G.Player) (f : G.State → G.Action) :
    PlaysProfile (Function.update θ k (fun s y => if y = f s then 1 else 0))
      (fun s => Function.update (e s) k (f s)) := by
  intro j s y
  by_cases hj : j = k
  · subst hj
    simp
  · simp [Function.update_of_ne hj, h.apply j s y]

/-- The Bellman equation of a pure profile in the unperturbed game. -/
theorem playsProfile_bellman_zero (hG : G.Valid) {θ : G.StrategyProfile}
    {e : G.State → G.Profile} (h : PlaysProfile θ e) (i : G.Player) (s : G.State) :
    G.continuationValue 0 θ i s =
      G.payoff i (e s) + G.discount * G.continuationValue 0 θ i (G.next s (e s)) := by
  rw [continuationValue_bellman h.isStrategyProfile hG 0 i s, h.perturbedPayoff]
  simp [h.transitionMatrix]

/-- If a pure profile plays `p` on a set of states that `p` never leaves, its value there is
`u^i(p) / (1 - δ)`. -/
theorem playsProfile_continuationValue_of_closed (hG : G.Valid) {θ : G.StrategyProfile}
    {e : G.State → G.Profile} (h : PlaysProfile θ e) (i : G.Player) (S : Set G.State)
    (p : G.Profile) (hS : ∀ s ∈ S, e s = p ∧ G.next s p ∈ S) :
    ∀ s ∈ S, G.continuationValue 0 θ i s = G.payoff i p / (1 - G.discount) := by
  classical
  have h0 := hG.discount_nonneg
  have h1 := hG.discount_lt_one
  have hδ : 1 - G.discount ≠ 0 := by linarith
  set V := G.continuationValue 0 θ i
  set c := G.payoff i p / (1 - G.discount)
  have hc : c = G.payoff i p + G.discount * c := by
    simp only [c]
    field_simp
    ring
  have hstep : ∀ s ∈ S, V s - c = G.discount * (V (G.next s p) - c) := by
    intro s hs
    have hB := playsProfile_bellman_zero hG h i s
    rw [(hS s hs).1] at hB
    simp only [V] at hB ⊢
    linarith
  intro s hs
  obtain ⟨t, ht, hmax⟩ := (Finset.univ.filter (· ∈ S)).exists_max_image (fun s => |V s - c|)
    ⟨s, by simpa using hs⟩
  have ht' : t ∈ S := by simpa using ht
  have hle : |V t - c| ≤ G.discount * |V t - c| := by
    calc |V t - c| = G.discount * |V (G.next t p) - c| := by
          rw [hstep t ht', abs_mul, abs_of_nonneg h0]
      _ ≤ G.discount * |V t - c| :=
          mul_le_mul_of_nonneg_left (hmax _ (by simpa using (hS t ht').2)) h0
  have hz : |V t - c| ≤ 0 := by nlinarith [abs_nonneg (V t - c)]
  have hs' := hmax s (by simpa using hs)
  have : |V s - c| = 0 := le_antisymm (hs'.trans hz) (abs_nonneg _)
  rw [abs_eq_zero, sub_eq_zero] at this
  exact this

/-! ## Functions invariant under every single change -/

/-- A function of the profiles that no change of one player's action changes is constant. -/
theorem eq_of_invariant {f : G.Profile → ℝ}
    (hf : ∀ (k : G.Player) (a : G.Profile) (x : G.Action), f (Function.update a k x) = f a)
    (a b : G.Profile) : f a = f b := by
  classical
  have key : ∀ T : Finset G.Player, f (fun j => if j ∈ T then b j else a j) = f a := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      have : (fun l => if l ∈ insert j T then b l else a l) =
          Function.update (fun l => if l ∈ T then b l else a l) j (b j) := by
        funext l
        by_cases hl : l = j
        · subst hl
          simp
        · simp [hl]
      rw [this, hf, ih]
  have := key Finset.univ
  simp only [Finset.mem_univ, ite_true] at this
  exact this.symm

/-! ## The cross difference -/

/-- The last profile of a state, for recall `m ≥ 1`. -/
def lastProfile (hm : 1 ≤ G.recallLength) (s : G.State) : G.Profile :=
  s ⟨G.recallLength - 1, by omega⟩

theorem lastProfile_next (hm : 1 ≤ G.recallLength) (s : G.State) (p : G.Profile) :
    lastProfile hm (G.next s p) = p := by
  unfold lastProfile next
  have : ¬ (G.recallLength - 1 + 1 < G.recallLength) := by omega
  simp [this]

theorem next_const (s : G.Profile) : G.next (fun _ => s) s = fun _ => s := by
  funext k
  unfold next
  split_ifs <;> rfl

/-- In a Markov potential game with recall and discounting, `u^i - φ` ignores the action of
every other player `k`. -/
theorem invariant_of_isMarkovPotential (hG : G.Valid) (hm : 1 ≤ G.recallLength)
    (hδ : 0 < G.discount) (hM : G.IsMarkovPotential) {φ : G.Profile → ℝ}
    (hφ : ∀ (i : G.Player) (a : G.Profile) (b : G.Action),
      G.payoff i (Function.update a i b) - G.payoff i a = φ (Function.update a i b) - φ a)
    {i k : G.Player} (hik : i ≠ k) (a : G.Profile) (x : G.Action) :
    G.payoff i (Function.update a k x) - φ (Function.update a k x) = G.payoff i a - φ a := by
  classical
  by_cases hx : x = a k
  · subst hx
    simp
  -- An action of player `i` other than `a i`.
  obtain ⟨x', hx'⟩ : ∃ x' : G.Action, x' ≠ a i := by
    by_cases h : a i = x
    · exact ⟨a k, fun h' => hx (h ▸ h'.symm ▸ rfl)⟩
    · exact ⟨x, fun h' => h h'.symm⟩
  have h1δ : 1 - G.discount ≠ 0 := by linarith [hG.discount_lt_one]
  -- The strategies.
  set last := lastProfile (G := G) hm
  set θ₁ : G.StrategyProfile := fun l _ y => if y = a l then 1 else 0 with hθ₁def
  set σi : G.Strategy := fun _ y => if y = x' then 1 else 0
  set fk : G.State → G.Action := fun s => if last s i = a i then a k else x
  set σk : G.Strategy := fun s y => if y = fk s then 1 else 0
  set θi := Function.update θ₁ i σi
  set θk := Function.update θ₁ k σk
  set θik := Function.update θi k σk
  have hcomm : Function.update θk i σi = θik := Function.update_comm hik.symm _ _ _
  have p₁ : PlaysProfile θ₁ (fun _ => a) := fun _ _ _ => rfl
  have pi : PlaysProfile θi (fun _ => Function.update a i x') :=
    playsProfile_update_pure p₁ i (fun _ => x')
  have pk : PlaysProfile θk (fun s => Function.update a k (fk s)) := playsProfile_update_pure p₁ k fk
  have pik : PlaysProfile θik (fun s => Function.update (Function.update a i x') k (fk s)) :=
    playsProfile_update_pure pi k fk
  have hσi : G.IsStrategy σi := fun s =>
    ⟨fun y => by simp only [σi]; split_ifs <;> norm_num, by simp [σi]⟩
  have hσk : G.IsStrategy σk := fun s =>
    ⟨fun y => by simp only [σk]; split_ifs <;> norm_num, by simp [σk]⟩
  -- The starting state and the profiles played.
  set s₀ : G.State := fun _ => a
  set a' := Function.update a i x'
  set a'' := Function.update a' k x
  have hfk0 : fk s₀ = a k := ite_eq_left_iff.mpr fun h => absurd rfl h
  have hka' : a' k = a k := Function.update_of_ne hik.symm x' a
  have hia'' : a'' i = x' := by
    simp only [a'', a']
    rw [Function.update_of_ne hik, Function.update_self]
  -- The four values.
  have v₁ : ∀ l, G.continuationValue 0 θ₁ l s₀ = G.payoff l a / (1 - G.discount) := fun l =>
    playsProfile_continuationValue_of_closed hG p₁ l Set.univ a
      (fun _ _ => ⟨rfl, trivial⟩) s₀ trivial
  have vi : ∀ l, G.continuationValue 0 θi l s₀ = G.payoff l a' / (1 - G.discount) := fun l =>
    playsProfile_continuationValue_of_closed hG pi l Set.univ a'
      (fun _ _ => ⟨rfl, trivial⟩) s₀ trivial
  have vk : ∀ l, G.continuationValue 0 θk l s₀ = G.payoff l a / (1 - G.discount) := by
    intro l
    refine playsProfile_continuationValue_of_closed hG pk l {s₀} a (fun s hs => ?_) s₀ rfl
    rw [Set.mem_singleton_iff] at hs
    subst hs
    refine ⟨?_, ?_⟩
    · show Function.update a k (fk s₀) = a
      rw [hfk0, Function.update_eq_self]
    · rw [Set.mem_singleton_iff]
      exact next_const a
  have vik : ∀ l, G.continuationValue 0 θik l s₀ =
      G.payoff l a' + G.discount * (G.payoff l a'' / (1 - G.discount)) := by
    intro l
    rw [playsProfile_bellman_zero hG pik l s₀]
    have he0 : Function.update a' k (fk s₀) = a' := by
      rw [hfk0, ← hka', Function.update_eq_self]
    show G.payoff l (Function.update a' k (fk s₀)) + G.discount *
        G.continuationValue 0 θik l (G.next s₀ (Function.update a' k (fk s₀))) = _
    rw [he0]
    congr 2
    refine playsProfile_continuationValue_of_closed hG pik l {s | last s i = x'} a''
      (fun s hs => ?_) _ ?_
    · have hs' : last s i = x' := hs
      have hfs : fk s = x := by
        simp only [fk, hs', hx', ite_false]
      refine ⟨?_, ?_⟩
      · show Function.update a' k (fk s) = a''
        rw [hfs]
      · show last (G.next s a'') i = x'
        simp only [last]
        rw [lastProfile_next, hia'']
    · show last (G.next s₀ a') i = x'
      simp only [last]
      rw [lastProfile_next]
      exact Function.update_self i x' a
  -- The Markov potential cancels in the cross differences.
  obtain ⟨Φ, hΦ⟩ := hM
  have e1 : Φ s₀ θ₁ - Φ s₀ θi =
      G.continuationValue 0 θ₁ i s₀ - G.continuationValue 0 θi i s₀ :=
    hΦ i θ₁ σi s₀ p₁.isStrategyProfile hσi
  have e2 : Φ s₀ θk - Φ s₀ θik =
      G.continuationValue 0 θk i s₀ - G.continuationValue 0 θik i s₀ := by
    rw [← hcomm]
    exact hΦ i θk σi s₀ pk.isStrategyProfile hσi
  have e3 : Φ s₀ θ₁ - Φ s₀ θk =
      G.continuationValue 0 θ₁ k s₀ - G.continuationValue 0 θk k s₀ :=
    hΦ k θ₁ σk s₀ p₁.isStrategyProfile hσk
  have e4 : Φ s₀ θi - Φ s₀ θik =
      G.continuationValue 0 θi k s₀ - G.continuationValue 0 θik k s₀ :=
    hΦ k θi σk s₀ pi.isStrategyProfile hσk
  rw [v₁, vi] at e1
  rw [vk, vik] at e2
  rw [v₁, vk] at e3
  rw [vi, vik] at e4
  have hc : G.payoff i a / (1 - G.discount) - G.payoff i a' / (1 - G.discount) -
      (G.payoff i a / (1 - G.discount) -
        (G.payoff i a' + G.discount * (G.payoff i a'' / (1 - G.discount)))) =
      G.payoff k a / (1 - G.discount) - G.payoff k a / (1 - G.discount) -
      (G.payoff k a' / (1 - G.discount) -
        (G.payoff k a' + G.discount * (G.payoff k a'' / (1 - G.discount)))) := by
    linarith
  have key : G.discount * (G.payoff i a'' - G.payoff i a') =
      G.discount * (G.payoff k a'' - G.payoff k a') := by
    field_simp at hc
    linarith
  have key' := mul_left_cancel₀ hδ.ne' key
  have hpk := hφ k a' x
  have hpi := hφ i (Function.update a k x) x'
  have hpi' := hφ i a x'
  rw [Function.update_comm hik.symm x x' a] at hpi
  linarith

end LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation
