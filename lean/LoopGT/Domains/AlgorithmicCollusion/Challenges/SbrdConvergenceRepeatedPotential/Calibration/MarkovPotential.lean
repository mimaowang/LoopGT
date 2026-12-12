module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration.Basic

/-!
# Calibration of `sbrd_convergence_repeated_potential`: no Markov potential

The Prisoners' dilemma of [CCPW26], Appendix B, with `g = 1`, `δ = 1/2` and `m = 1` is no Markov
potential game. Player `0` plays `C` everywhere, or `D` in the state `DD` alone; player `1` plays
`C` everywhere, or `D` in the state `DC` alone. The four pure profiles reach the absorbing state
`CC`, of value `2`, within three periods; their values in the state `DD` give the cross-differences
`-1` for player `0` and `1/2` for player `1`, which a potential would make equal.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration

open LoopGT.AlgorithmicCollusion Instance

/-- The Prisoners' dilemma with `g = 1`, `δ = 1/2` and `m = 1`, with its fields unfolded. -/
abbrev pdHalf : Instance where
  numPlayers := 2
  numActions := 2
  payoff := fun i a => if i = 0 then pdStagePayoff 1 (a 0) (a 1) else pdStagePayoff 1 (a 1) (a 0)
  discount := 1 / 2
  recallLength := 1

theorem pdHalf_eq : prisonersDilemma 1 (1 / 2) 1 = pdHalf :=
  rfl

theorem pdHalf_valid : pdHalf.Valid :=
  ⟨le_rfl, by norm_num, by norm_num, by norm_num⟩

/-- The pure profile that plays `e s` in the state `s`. -/
def pureOf (e : pdHalf.State → pdHalf.Profile) : pdHalf.StrategyProfile :=
  fun j s x => if x = e s j then 1 else 0

theorem playsProfile_pureOf (e : pdHalf.State → pdHalf.Profile) : PlaysProfile (pureOf e) e :=
  fun _ _ _ => rfl

/-- Player `0` defects in the state `DD` alone. -/
def dev0 (s : pdHalf.State) : Fin 2 :=
  if s 0 0 = 1 ∧ s 0 1 = 1 then 1 else 0

/-- Player `1` defects in the state `DC` alone. -/
def dev1 (s : pdHalf.State) : Fin 2 :=
  if s 0 0 = 1 ∧ s 0 1 = 0 then 1 else 0

/-- The four profiles: `e00` both cooperate everywhere; `e10` player `0` deviates; `e01` player
`1` deviates; `e11` both deviate. -/
def e00 (_ : pdHalf.State) : pdHalf.Profile := ![0, 0]
def e10 (s : pdHalf.State) : pdHalf.Profile := ![dev0 s, 0]
def e01 (s : pdHalf.State) : pdHalf.Profile := ![0, dev1 s]
def e11 (s : pdHalf.State) : pdHalf.Profile := ![dev0 s, dev1 s]

theorem update_e00_0 : Function.update (pureOf e00) 0 (pureOf e11 0) = pureOf e10 := by
  funext j s x
  fin_cases j
  · simp [pureOf, e10, e11]
    rfl
  · simp [pureOf, e00, e10]

theorem update_e01_0 : Function.update (pureOf e01) 0 (pureOf e11 0) = pureOf e11 := by
  funext j s x
  fin_cases j <;> simp [pureOf, e01, e11]

theorem update_e00_1 : Function.update (pureOf e00) 1 (pureOf e11 1) = pureOf e01 := by
  funext j s x
  fin_cases j
  · simp [pureOf, e00, e01]
    rfl
  · simp [pureOf, e01, e11]

theorem update_e10_1 : Function.update (pureOf e10) 1 (pureOf e11 1) = pureOf e11 := by
  funext j s x
  fin_cases j
  · simp [pureOf, e10, e11]
    rfl
  · simp [pureOf, e11]

/-- A value given by a table of the profile that the state lists. -/
def tbl (M : Fin 2 → Fin 2 → ℝ) (s : pdHalf.State) : ℝ :=
  M (s 0 0) (s 0 1)

/-- The value of a pure profile in the unperturbed game, from a table that solves its Bellman
equation on the four profiles. -/
theorem continuationValue_pureOf (e : pdHalf.State → pdHalf.Profile) (i : pdHalf.Player)
    (M : Fin 2 → Fin 2 → ℝ)
    (hM : ∀ s, M (s 0 0) (s 0 1) = pdHalf.payoff i (e s) + 1 / 2 * M (e s 0) (e s 1)) :
    pdHalf.continuationValue 0 (pureOf e) i = tbl M := by
  refine (playsProfile_pureOf e).continuationValue_eq pdHalf_valid i fun s => ?_
  rw [next_eq_of_recall_one rfl]
  exact hM s

/-- The state `DD`. -/
def stDD : pdHalf.State := fun _ => ![1, 1]

/-- Every state is determined by the profile it lists. -/
theorem state_cases (P : pdHalf.State → Prop)
    (h : ∀ x y : Fin 2, P (fun _ => ![x, y])) (s : pdHalf.State) : P s := by
  have hs : s = fun _ => ![s 0 0, s 0 1] := by
    funext k j
    fin_cases k
    fin_cases j <;> rfl
  rw [hs]
  exact h _ _

theorem value_e00 (i : pdHalf.Player) :
    pdHalf.continuationValue 0 (pureOf e00) i = tbl ![![2, 2], ![2, 2]] := by
  refine continuationValue_pureOf _ i _ (state_cases _ fun x y => ?_)
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [e00, pdStagePayoff] <;> norm_num

theorem value_e10_0 :
    pdHalf.continuationValue 0 (pureOf e10) 0 = tbl ![![2, 2], ![2, 3]] := by
  refine continuationValue_pureOf _ 0 _ (state_cases _ fun x y => ?_)
  fin_cases x <;> fin_cases y <;> simp [e10, dev0, pdStagePayoff] <;> norm_num

theorem value_e10_1 :
    pdHalf.continuationValue 0 (pureOf e10) 1 = tbl ![![2, 2], ![2, 0]] := by
  refine continuationValue_pureOf _ 1 _ (state_cases _ fun x y => ?_)
  fin_cases x <;> fin_cases y <;> simp [e10, dev0, pdStagePayoff] <;> norm_num

theorem value_e01_0 :
    pdHalf.continuationValue 0 (pureOf e01) 0 = tbl ![![2, 2], ![0, 2]] := by
  refine continuationValue_pureOf _ 0 _ (state_cases _ fun x y => ?_)
  fin_cases x <;> fin_cases y <;> simp [e01, dev1, pdStagePayoff] <;> norm_num

theorem value_e01_1 :
    pdHalf.continuationValue 0 (pureOf e01) 1 = tbl ![![2, 2], ![3, 2]] := by
  refine continuationValue_pureOf _ 1 _ (state_cases _ fun x y => ?_)
  fin_cases x <;> fin_cases y <;> simp [e01, dev1, pdStagePayoff] <;> norm_num

theorem value_e11_0 :
    pdHalf.continuationValue 0 (pureOf e11) 0 = tbl ![![2, 2], ![0, 2]] := by
  refine continuationValue_pureOf _ 0 _ (state_cases _ fun x y => ?_)
  fin_cases x <;> fin_cases y <;> simp [e11, dev0, dev1, pdStagePayoff] <;> norm_num

theorem value_e11_1 :
    pdHalf.continuationValue 0 (pureOf e11) 1 = tbl ![![2, 2], ![3, 1 / 2]] := by
  refine continuationValue_pureOf _ 1 _ (state_cases _ fun x y => ?_)
  fin_cases x <;> fin_cases y <;> simp [e11, dev0, dev1, pdStagePayoff] <;> norm_num

/-- The Prisoners' dilemma with `g = 1`, `δ = 1/2` and `m = 1` is no Markov potential game. -/
theorem pdHalf_not_isMarkovPotential : ¬ pdHalf.IsMarkovPotential := by
  rintro ⟨Φ, hΦ⟩
  have hsp := fun e => (playsProfile_pureOf e).isStrategyProfile
  have ha := hΦ 0 (pureOf e00) (pureOf e11 0) stDD (hsp _) (hsp _ 0)
  have hb := hΦ 0 (pureOf e01) (pureOf e11 0) stDD (hsp _) (hsp _ 0)
  have hc := hΦ 1 (pureOf e00) (pureOf e11 1) stDD (hsp _) (hsp _ 1)
  have hd := hΦ 1 (pureOf e10) (pureOf e11 1) stDD (hsp _) (hsp _ 1)
  rw [update_e00_0, value_e00, value_e10_0] at ha
  rw [update_e01_0, value_e01_0, value_e11_0] at hb
  rw [update_e00_1, value_e00, value_e01_1] at hc
  rw [update_e10_1, value_e10_1, value_e11_1] at hd
  simp [tbl, stDD] at ha hb hc hd
  linarith

end LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration
