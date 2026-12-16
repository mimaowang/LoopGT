module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

/-!
# Solution `mixed_equilibria_unstable_refutation`

Written by `python -m loopgt new-solution`, and checked against what it writes, byte for
byte: a solution states nothing but what its challenge asks. The proof is `solution` in
`MixedEquilibriaUnstableRefutation/Proof.lean`.
-/

@[expose] public section

namespace LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation

/-- The conjecture of the challenge `mixed_equilibria_unstable` fails. -/
def Stmt_solution : Prop :=
  ¬ LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.stmt

end LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation
