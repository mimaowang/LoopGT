module

public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.Values

/-!
# Domain `algorithmic_collusion`: pure strategy profiles

A pure stationary profile plays the profile `e s` in the state `s`. Its probabilities, transitions
and action values are those of `e`, and in the unperturbed game it is an `m`-recall subgame
perfect equilibrium exactly when, in every state, no player has an action whose action value
beats the one she plays. A vector that satisfies the Bellman equation of a strategy profile is
its continuation payoff.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion

open Matrix

namespace Instance

variable {G : Instance}

/-- A vector that solves the Bellman equation (A.2) of a strategy profile is its continuation
payoff. -/
theorem continuationValue_eq_of_bellman (hG : G.Valid) {θ : G.StrategyProfile}
    (hθ : G.IsStrategyProfile θ) (τ : ℝ) (i : G.Player) {W : G.State → ℝ}
    (hW : ∀ s, W s = G.perturbedPayoff τ θ i s +
      G.discount * ∑ s', G.transitionMatrix θ s s' * W s') :
    G.continuationValue τ θ i = W := by
  have hN := (neumann (isStochastic_transitionMatrix hθ) hG.discount_nonneg
    hG.discount_lt_one).2.1
  have h : (1 - G.discount • G.transitionMatrix θ) *ᵥ W = fun s => G.perturbedPayoff τ θ i s := by
    funext s
    simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hW s]
    simp [mulVec, dotProduct]
  unfold continuationValue
  rw [← h, mulVec_mulVec, hN, one_mulVec]

/-- `θ` plays the profile `e s` in the state `s`. -/
def PlaysProfile (θ : G.StrategyProfile) (e : G.State → G.Profile) : Prop :=
  ∀ j s x, θ j s x = if x = e s j then 1 else 0

variable {θ : G.StrategyProfile} {e : G.State → G.Profile}

theorem PlaysProfile.apply (h : PlaysProfile θ e) (j : G.Player) (s : G.State) (x : G.Action) :
    θ j s x = if x = e s j then 1 else 0 :=
  h j s x

theorem PlaysProfile.isStrategyProfile (h : PlaysProfile θ e) : G.IsStrategyProfile θ :=
  fun j s => ⟨fun x => by rw [h.apply]; split_ifs <;> norm_num, by simp [h.apply]⟩

theorem PlaysProfile.isPure (h : PlaysProfile θ e) : G.IsPure θ :=
  ⟨h.isStrategyProfile, fun j s x => by rw [h.apply]; split_ifs <;> simp⟩

theorem PlaysProfile.profileProb (h : PlaysProfile θ e) (s : G.State) (b : G.Profile) :
    G.profileProb θ s b = if b = e s then 1 else 0 := by
  unfold Instance.profileProb
  simp only [h.apply]
  rw [Finset.prod_boole]
  simp [funext_iff]

theorem PlaysProfile.update (h : PlaysProfile θ e) (i : G.Player) (a : G.Action) :
    PlaysProfile (Function.update θ i (G.pureStrategy a))
      (fun s => Function.update (e s) i a) := by
  intro j s x
  by_cases hj : j = i
  · subst hj; simp [pureStrategy]
  · simp [Function.update_of_ne hj, h.apply j s x]

theorem PlaysProfile.deviationProb (h : PlaysProfile θ e) (i : G.Player) (s : G.State)
    (a : G.Action) (b : G.Profile) :
    G.deviationProb θ i s a b = if b = Function.update (e s) i a then 1 else 0 := by
  rw [deviationProb_eq, (h.update i a).profileProb]

theorem PlaysProfile.transitionMatrix (h : PlaysProfile θ e) (s s' : G.State) :
    G.transitionMatrix θ s s' = if s' = G.next s (e s) then 1 else 0 := by
  unfold Instance.transitionMatrix
  simp [h.profileProb, transition]

theorem entropyCost_zero (y : G.Action → ℝ) : G.entropyCost 0 y = 0 := by
  simp [entropyCost]

theorem PlaysProfile.perturbedPayoff (h : PlaysProfile θ e) (i : G.Player) (s : G.State) :
    G.perturbedPayoff 0 θ i s = G.payoff i (e s) := by
  simp [Instance.perturbedPayoff, expectedPayoff, h.profileProb, entropyCost_zero]

/-- The action value of `a` at a pure profile in the unperturbed game. -/
theorem PlaysProfile.actionValue (h : PlaysProfile θ e) (i : G.Player) (s : G.State)
    (a : G.Action) :
    G.actionValue 0 θ i s a = G.payoff i (Function.update (e s) i a) +
      G.discount * G.continuationValue 0 θ i (G.next s (Function.update (e s) i a)) := by
  simp [Instance.actionValue, h.deviationProb, entropyCost_zero, transition]

/-- The value of a pure profile in the unperturbed game solves `W s = u^i(e s) + δ W(next s (e s))`
and is the only such vector. -/
theorem PlaysProfile.continuationValue_eq (hG : G.Valid) (h : PlaysProfile θ e) (i : G.Player)
    {W : G.State → ℝ} (hW : ∀ s, W s = G.payoff i (e s) + G.discount * W (G.next s (e s))) :
    G.continuationValue 0 θ i = W := by
  refine continuationValue_eq_of_bellman hG h.isStrategyProfile 0 i fun s => ?_
  simp [h.perturbedPayoff, h.transitionMatrix, hW s]

/-- In the unperturbed game a pure profile is an `m`-recall subgame perfect equilibrium if and
only if no action has a larger action value than the one played, in any state. -/
theorem PlaysProfile.isSPE_iff (hG : G.Valid) (h : PlaysProfile θ e) :
    G.IsSPE 0 θ ↔ ∀ i s a, G.actionValue 0 θ i s a ≤ G.actionValue 0 θ i s (e s i) := by
  have hobj : ∀ i s (y : G.Action → ℝ),
      G.smoothedObjective 0 θ i s y = ∑ a, y a * G.actionValue 0 θ i s a := fun i s y => by
    simp [smoothedObjective, entropyCost_zero]
  have hθobj : ∀ i s, G.smoothedObjective 0 θ i s (θ i s) = G.actionValue 0 θ i s (e s i) :=
    fun i s => by simp [hobj, h.apply]
  constructor
  · intro hspe i s a
    have := objective_le_of_isSPE hG hspe i s (G.isStrategy_pureStrategy a s)
    rw [hθobj, hobj] at this
    simpa [pureStrategy] using this
  · intro hle
    refine isSPE_of_objective_le hG h.isStrategyProfile fun i s y hy => ?_
    rw [hθobj, hobj]
    calc ∑ a, y a * G.actionValue 0 θ i s a ≤ ∑ a, y a * G.actionValue 0 θ i s (e s i) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle i s a) (hy.1 a)
      _ = G.actionValue 0 θ i s (e s i) := by rw [← Finset.sum_mul, hy.2, one_mul]

end Instance

end LoopGT.AlgorithmicCollusion
