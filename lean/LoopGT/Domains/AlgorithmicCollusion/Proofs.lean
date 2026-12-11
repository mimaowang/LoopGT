module

public import LoopGT.Domains.AlgorithmicCollusion.Statements

/-!
# Domain `algorithmic_collusion`: proofs

Agent-editable. Each theorem proves one `Stmt_*` from `Statements.lean`.
Helper lemmas go here or in `Lemmas/*.lean`.
-/

@[expose] public section

namespace LoopGT.AlgorithmicCollusion

theorem familyNonempty : Stmt_nonempty := by
  sorry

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
