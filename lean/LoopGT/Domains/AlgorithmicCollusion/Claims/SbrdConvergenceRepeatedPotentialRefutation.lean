module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential

/-!
# Solution `sbrd_convergence_repeated_potential_refutation`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`SbrdConvergenceRepeatedPotentialRefutation/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation

/-- The conjecture of the challenge `sbrd_convergence_repeated_potential` fails. -/
def Stmt_solution : Prop :=
  ¬ LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.stmt

end LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation
