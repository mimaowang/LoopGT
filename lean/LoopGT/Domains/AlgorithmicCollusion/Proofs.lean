module

public import LoopGT.Domains.AlgorithmicCollusion.Statements

/-!
# Domain `algorithmic_collusion`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.AlgorithmicCollusion

/-- The Prisoners' dilemma of Appendix B satisfies the standing assumptions for every gain `g`,
every recall `m` and every `δ ∈ [0, 1)`. -/
theorem prisonersDilemma_valid (g δ : ℝ) (m : ℕ) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (prisonersDilemma g δ m).Valid :=
  ⟨le_rfl, by simp [prisonersDilemma], h0, h1⟩

/-- The witness of every `Witness family (fun _ => True)`: the Prisoners' dilemma with `g = 1`,
`δ = 0` and `m = 1`. -/
theorem witness_true : LoopGT.Witness family (fun _ => True) :=
  ⟨prisonersDilemma 1 0 1, prisonersDilemma_valid 1 0 1 le_rfl one_pos, trivial⟩

theorem familyNonempty : Stmt_nonempty :=
  witness_true

theorem continuationSeries : Stmt_continuationSeries := by
  sorry

theorem bellman : Stmt_bellman := by
  sorry

theorem noRecallActionValues : Stmt_noRecallActionValues := by
  sorry

theorem smoothedBestResponseMaximizes : Stmt_smoothedBestResponse := by
  sorry

theorem stationaryUnique : Stmt_stationaryUnique := by
  sorry

theorem restPointIff : Stmt_restPointIff := by
  sorry

theorem restPointSPE : Stmt_restPointSPE := by
  sorry

theorem restPointApproxSPE : Stmt_restPointApproxSPE := by
  sorry

theorem equilibriumZero : Stmt_equilibriumZero := by
  sorry

theorem beliefUpdate : Stmt_beliefUpdate := by
  sorry

theorem pdPotential : Stmt_pdPotential := by
  sorry

theorem pdNashReversion : Stmt_pdNashReversion := by
  sorry

end LoopGT.AlgorithmicCollusion
