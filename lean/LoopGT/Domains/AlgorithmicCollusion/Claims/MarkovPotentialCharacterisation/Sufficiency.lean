module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.MarkovPotentialCharacterisation
public import LoopGT.Domains.AlgorithmicCollusion.Proofs

/-!
# Claim `markov_potential_characterisation`: the three sufficient conditions

If there is no recall (`m = 0`) or no discounting (`δ = 0`), the continuation payoff of a
strategy profile is its expected stage payoff divided by `1 - δ`. In a potential game the part
`u^i - φ` of a player's payoff does not depend on her own action, so its expectation does not
change when she changes her strategy, and `Φ_s(θ) = E_θ[φ] / (1 - δ)` is a Markov potential.

If the stage game has identical interests up to constants, `u^i = u^0 + c_i`, the continuation
payoffs differ by the constants `c_i / (1 - δ)`, and the continuation payoff of player `0` is a
Markov potential. This case needs no stage potential.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation

open LoopGT.AlgorithmicCollusion LoopGT.AlgorithmicCollusion.Instance Matrix

variable {G : Instance}

/-! ## Expectations of a function that ignores one player's action -/

/-- The involution of the profiles that swaps the actions `x` and `x'` of player `i`. -/
def swapAt (i : G.Player) (x x' : G.Action) : Equiv.Perm G.Profile :=
  Function.Involutive.toPerm (fun a => Function.update a i (Equiv.swap x x' (a i))) (by
    intro a
    simp)

/-- If `h` ignores the action of player `i`, its sum over the profiles in which player `i`
plays `x` does not depend on `x`. -/
theorem sum_ite_eq_of_invariant (i : G.Player) {h : G.Profile → ℝ}
    (hh : ∀ a y, h (Function.update a i y) = h a) (x x' : G.Action) :
    ∑ a, (if a i = x then h a else 0) = ∑ a, (if a i = x' then h a else 0) := by
  rw [← Equiv.sum_comp (swapAt i x x')]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (swapAt i x x' a) i = Equiv.swap x x' (a i) := by simp [swapAt]
  have h2 : h (swapAt i x x' a) = h a := hh a _
  rw [h1, h2]
  congr 1
  apply propext
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]

/-- If `h` ignores the action of player `i`, then averaging over player `i`'s action with a
probability vector `y` gives the sum over the profiles in which she plays `x`. -/
theorem sum_mul_eq_of_invariant (i : G.Player) {h : G.Profile → ℝ}
    (hh : ∀ a y, h (Function.update a i y) = h a) {y : G.Action → ℝ} (hy : ∑ x, y x = 1)
    (x₀ : G.Action) :
    ∑ a, y (a i) * h a = ∑ a, (if a i = x₀ then h a else 0) := by
  have h1 : ∀ a : G.Profile, y (a i) * h a = ∑ x, (if a i = x then y x * h a else 0) := by
    intro a
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : G.Action, ∑ a : G.Profile, (if a i = x then y x * h a else 0) =
      y x * ∑ a : G.Profile, (if a i = x₀ then h a else 0) := by
    intro x
    rw [← sum_ite_eq_of_invariant i hh x x₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  simp_rw [h2]
  rw [← Finset.sum_mul, hy, one_mul]

theorem profileProb_eq_mul (θ : G.StrategyProfile) (i : G.Player) (s : G.State) (b : G.Profile) :
    G.profileProb θ s b = θ i s (b i) * ∏ j ∈ Finset.univ.erase i, θ j s (b j) := by
  have h := G.profileProb_update θ i (θ i) s b
  rwa [Function.update_eq_self] at h

/-- The expectation of a function that ignores player `i`'s action does not change when she
changes her mixed action. -/
theorem sum_profileProb_update_eq (θ : G.StrategyProfile) (i : G.Player) (σ : G.Strategy)
    (s : G.State) (hθ : ∑ x, θ i s x = 1) (hσ : ∑ x, σ s x = 1) {f : G.Profile → ℝ}
    (hf : ∀ a y, f (Function.update a i y) = f a) :
    ∑ a, G.profileProb (Function.update θ i σ) s a * f a = ∑ a, G.profileProb θ s a * f a := by
  set h : G.Profile → ℝ := fun a => (∏ j ∈ Finset.univ.erase i, θ j s (a j)) * f a with hdef
  have hh : ∀ a y, h (Function.update a i y) = h a := by
    intro a y
    simp only [hdef, hf]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have e1 : ∀ a, G.profileProb (Function.update θ i σ) s a * f a = σ s (a i) * h a := by
    intro a
    rw [profileProb_update]
    simp only [hdef]
    ring
  have e2 : ∀ a, G.profileProb θ s a * f a = θ i s (a i) * h a := by
    intro a
    rw [profileProb_eq_mul θ i]
    simp only [hdef]
    ring
  simp_rw [e1, e2]
  have x₀ : G.Action := (Finset.univ_nonempty_iff.mp
    (Finset.nonempty_of_sum_ne_zero (by rw [hσ]; exact one_ne_zero))).some
  rw [sum_mul_eq_of_invariant i hh hσ x₀, sum_mul_eq_of_invariant i hh hθ x₀]

/-! ## No recall or no discounting -/

theorem perturbedPayoff_zero (θ : G.StrategyProfile) (i : G.Player) (s : G.State) :
    G.perturbedPayoff 0 θ i s = G.expectedPayoff θ i s := by
  simp [perturbedPayoff, entropyCost_zero]

/-- With no recall or no discounting, the continuation payoff is the expected stage payoff
divided by `1 - δ`. -/
theorem continuationValue_eq_div (hG : G.Valid)
    (h : G.discount = 0 ∨ G.recallLength = 0) {θ : G.StrategyProfile}
    (hθ : G.IsStrategyProfile θ) (i : G.Player) (s : G.State) :
    G.continuationValue 0 θ i s = G.expectedPayoff θ i s / (1 - G.discount) := by
  have hδ : 1 - G.discount ≠ 0 := by linarith [hG.discount_lt_one]
  refine congrFun (continuationValue_eq_of_bellman hG hθ 0 i
    (W := fun s => G.expectedPayoff θ i s / (1 - G.discount)) fun t => ?_) s
  rw [perturbedPayoff_zero]
  rcases h with h | h
  · rw [h]
    simp
  · have hsum : ∑ s', G.transitionMatrix θ t s' * (G.expectedPayoff θ i s' / (1 - G.discount)) =
        G.expectedPayoff θ i t / (1 - G.discount) := by
      have : ∀ s', G.transitionMatrix θ t s' * (G.expectedPayoff θ i s' / (1 - G.discount)) =
          G.transitionMatrix θ t s' * (G.expectedPayoff θ i t / (1 - G.discount)) := fun s' => by
        rw [state_eq_of_recallLength_eq_zero h s' t]
      simp_rw [this]
      rw [← Finset.sum_mul, (isStochastic_transitionMatrix hθ).2 t, one_mul]
    rw [hsum]
    field_simp
    ring

/-- With no recall or no discounting, a repeated potential game is a Markov potential game. -/
theorem isMarkovPotential_of_trivial (hG : G.Valid) (hpot : G.IsPotentialGame)
    (h : G.discount = 0 ∨ G.recallLength = 0) : G.IsMarkovPotential := by
  obtain ⟨φ, hφ⟩ := hpot
  refine ⟨fun s θ => (∑ a, G.profileProb θ s a * φ a) / (1 - G.discount),
    fun i θ σ s hθ hσ => ?_⟩
  have hθ' := hθ.update i hσ
  rw [continuationValue_eq_div hG h hθ, continuationValue_eq_div hG h hθ', div_sub_div_same,
    div_sub_div_same]
  congr 1
  have hf : ∀ (a : G.Profile) y, (fun b => G.payoff i b - φ b) (Function.update a i y) =
      (fun b => G.payoff i b - φ b) a := by
    intro a y
    have := hφ i a y
    simp only
    linarith
  have key := sum_profileProb_update_eq θ i σ s (hθ i s).2 (hσ s).2
    (f := fun b => G.payoff i b - φ b) hf
  simp only [mul_sub, Finset.sum_sub_distrib] at key
  unfold expectedPayoff
  linarith

/-! ## Identical interests up to constants -/

/-- With identical interests up to constants, the continuation payoffs of two players differ by
a constant. -/
theorem continuationValue_eq_add (hG : G.Valid) (hI : IdenticalUpToConstants G)
    {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ) (i i₀ : G.Player) (a₀ : G.Profile) :
    G.continuationValue 0 θ i = fun s => G.continuationValue 0 θ i₀ s +
      (G.payoff i a₀ - G.payoff i₀ a₀) / (1 - G.discount) := by
  have hδ : 1 - G.discount ≠ 0 := by linarith [hG.discount_lt_one]
  set c := G.payoff i a₀ - G.payoff i₀ a₀
  refine continuationValue_eq_of_bellman hG hθ 0 i fun s => ?_
  have hP := isStochastic_transitionMatrix hθ
  have hB := continuationValue_bellman hθ hG 0 i₀ s
  have hpay : G.perturbedPayoff 0 θ i s = G.perturbedPayoff 0 θ i₀ s + c := by
    simp only [perturbedPayoff_zero, expectedPayoff]
    have : ∀ a, G.profileProb θ s a * G.payoff i a =
        G.profileProb θ s a * G.payoff i₀ a + G.profileProb θ s a * c := by
      intro a
      have := hI i i₀ a a₀
      rw [← mul_add]
      congr 1
      simp only [c]
      linarith
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_profileProb hθ s, one_mul]
  have hsum : ∑ s', G.transitionMatrix θ s s' * (G.continuationValue 0 θ i₀ s' +
      c / (1 - G.discount)) = ∑ s', G.transitionMatrix θ s s' * G.continuationValue 0 θ i₀ s' +
      c / (1 - G.discount) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP.2 s, one_mul]
  rw [hsum, hpay, hB]
  field_simp
  ring

/-- With identical interests up to constants, the game is a Markov potential game. -/
theorem isMarkovPotential_of_identical (hG : G.Valid) (hI : IdenticalUpToConstants G) :
    G.IsMarkovPotential := by
  have hI0 : 0 < G.numPlayers := by linarith [hG.two_le_numPlayers]
  set i₀ : G.Player := ⟨0, hI0⟩
  set a₀ : G.Profile := fun _ => ⟨0, hG.numActions_pos⟩
  refine ⟨fun s θ => G.continuationValue 0 θ i₀ s, fun i θ σ s hθ hσ => ?_⟩
  rw [continuationValue_eq_add hG hI hθ i i₀ a₀, continuationValue_eq_add hG hI (hθ.update i hσ) i
    i₀ a₀]
  ring

end LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation
