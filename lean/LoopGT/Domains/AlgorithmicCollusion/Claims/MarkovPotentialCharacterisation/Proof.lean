module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.MarkovPotentialCharacterisation.Sufficiency
public import LoopGT.Domains.AlgorithmicCollusion.Claims.MarkovPotentialCharacterisation.Necessity

/-!
# Claim `markov_potential_characterisation`: proof

Agent-editable. `markovPotentialCharacterisation` proves `Stmt_markovPotentialCharacterisation`. Helper lemmas go here or in other files of
this folder, in the claim's namespace. The domain's module does not depend on this file:
`python -m loopgt audit algorithmic_collusion` builds it on its own.

The three sufficient conditions are in `Sufficiency.lean`, the cross-difference argument for the
converse in `Necessity.lean`. Here they are put together, and the Prisoners' dilemma has
identical interests up to constants exactly when `g = -1/2`.
-/

@[expose] public section

namespace LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation

open LoopGT.AlgorithmicCollusion LoopGT.AlgorithmicCollusion.Instance

variable {G : Instance}

/-- In a repeated potential game with recall and discounting that is a Markov potential game,
the stage game has identical interests up to constants. -/
theorem identical_of_isMarkovPotential (hG : G.Valid) (hm : 1 ≤ G.recallLength)
    (hδ : 0 < G.discount) (hpot : G.IsPotentialGame) (hM : G.IsMarkovPotential) :
    IdenticalUpToConstants G := by
  obtain ⟨φ, hφ⟩ := hpot
  have hd : ∀ (i k : G.Player) (a : G.Profile) (x : G.Action),
      G.payoff i (Function.update a k x) - φ (Function.update a k x) = G.payoff i a - φ a := by
    intro i k a x
    by_cases hik : i = k
    · subst hik
      have := hφ i a x
      linarith
    · exact invariant_of_isMarkovPotential hG hm hδ hM hφ hik a x
  intro i j a b
  have hi := eq_of_invariant (f := fun a => G.payoff i a - φ a) (hd i) a b
  have hj := eq_of_invariant (f := fun a => G.payoff j a - φ a) (hd j) a b
  linarith

/-- The characterisation for one valid instance with an exact stage potential. -/
theorem isMarkovPotential_iff (hG : G.Valid) (hpot : G.IsPotentialGame) :
    G.IsMarkovPotential ↔
      (G.recallLength = 0 ∨ G.discount = 0 ∨ IdenticalUpToConstants G) := by
  constructor
  · intro hM
    by_cases hm : G.recallLength = 0
    · exact Or.inl hm
    by_cases hδ : G.discount = 0
    · exact Or.inr (Or.inl hδ)
    exact Or.inr (Or.inr (identical_of_isMarkovPotential hG (by omega)
      (lt_of_le_of_ne hG.discount_nonneg (Ne.symm hδ)) hpot hM))
  · rintro (hm | hδ | hI)
    · exact isMarkovPotential_of_trivial hG hpot (Or.inr hm)
    · exact isMarkovPotential_of_trivial hG hpot (Or.inl hδ)
    · exact isMarkovPotential_of_identical hG hI

/-- The Prisoners' dilemma has identical interests up to constants exactly when `g = -1/2`. -/
theorem pd_identical_iff (g δ : ℝ) (m : ℕ) :
    IdenticalUpToConstants (prisonersDilemma g δ m) ↔ g = -1 / 2 := by
  constructor
  · intro h
    have := h (0 : Fin 2) (1 : Fin 2) (fun _ => (0 : Fin 2)) (![0, 1] : Fin 2 → Fin 2)
    simp [prisonersDilemma, pdStagePayoff] at this
    linarith
  · rintro rfl
    have hsym : ∀ (i : Fin 2) (a : Fin 2 → Fin 2),
        (prisonersDilemma (-1 / 2) δ m).payoff i a = pdStagePayoff (-1 / 2) (a 0) (a 1) := by
      intro i a
      show (if i = 0 then _ else _) = _
      rcases fin_two_eq i with rfl | rfl
      · simp
      · rcases fin_two_eq (a 0) with h0 | h0 <;> rcases fin_two_eq (a 1) with h1 | h1 <;>
          simp [pdStagePayoff, h0, h1] <;> norm_num
    intro i j a b
    rw [hsym i a, hsym j a, hsym i b, hsym j b]
    ring

theorem markovPotentialCharacterisation : Stmt_markovPotentialCharacterisation := by
  refine ⟨⟨prisonersDilemma 1 (1 / 2) 1,
      prisonersDilemma_valid 1 (1 / 2) 1 (by norm_num) (by norm_num),
      (pdPotential 1 (1 / 2) 1 (by norm_num) (by norm_num)).2⟩,
    fun G (hG : G.Valid) hpot => isMarkovPotential_iff hG hpot, ?_⟩
  intro g δ m h0 h1 hm
  rw [isMarkovPotential_iff (prisonersDilemma_valid g δ m h0.le h1)
    (pdPotential g δ m h0.le h1).2, pd_identical_iff]
  have hm' : (prisonersDilemma g δ m).recallLength ≠ 0 := by
    show m ≠ 0
    omega
  have hδ' : (prisonersDilemma g δ m).discount ≠ 0 := by
    show δ ≠ 0
    exact h0.ne'
  constructor
  · rintro (h | h | h)
    · exact absurd h hm'
    · exact absurd h hδ'
    · exact h
  · exact fun h => Or.inr (Or.inr h)

end LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation
