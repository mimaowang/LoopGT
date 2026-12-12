module

public import LoopGT.Domains.AlgorithmicCollusion.Setup

/-!
# Claim `markov_potential_characterisation`

Which repeated potential games with recall are Markov potential games. Among the valid instances
of the Setup whose stage game is an exact potential game (`IsPotentialGame`), the unperturbed game
`G^∞_m(0)` is a Markov potential game in the sense of [CCPW26], Definition 2
(`IsMarkovPotential`), if and only if there is no recall (`m = 0`), or the future has no weight
(`δ = 0`, so only the current stage counts), or the stage game has identical interests up to a constant for each player:
`u^i(a) - u^j(a)` does not depend on the profile `a`, for all players `i` and `j`
(`IdenticalUpToConstants`). In particular, for the Prisoners' dilemma of [CCPW26], Appendix B,
with gain `g`, `δ ∈ (0, 1)` and recall `m ≥ 1`, the game is a Markov potential game if and only
if `g = -1/2`; for every gain `g > 0` of the source it is none.

[CCPW26] is Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic collusion and a folk
theorem from learning with bounded rationality*, Games and Economic Behavior 157 (2026) 1–21,
https://doi.org/10.1016/j.geb.2025.11.012. Its Lemma 1 says that every repeated potential game
with bounded recall strategies is a Markov potential game; the claim shows that this holds exactly
in the three cases above. Baseline: S. Leonardos, W. Overman, I. Panageas and G. Piliouras,
arXiv:2106.01969, Proposition 3.2 and Remark 3, give sufficient conditions for stochastic games,
which include the identical-interest case; R. Zhang, Z. Ren and N. Li, arXiv:2106.00198,
Proposition 2 and Game 1, give one stochastic Prisoners' dilemma, with two states and noisy
transitions, that is not a Markov potential game. Neither characterises the instances of the
Setup.

Definitions and the statement only. The proof is `markovPotentialCharacterisation` in
`MarkovPotentialCharacterisation/Proof.lean`, which this file never imports.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation

open LoopGT.AlgorithmicCollusion.Instance

/-- The stage game has identical interests up to a constant for each player: for all players
`i` and `j`, the difference `u^i(a) - u^j(a)` is the same at every action profile `a`.
Equivalently, `u^i = u^0 + c_i` for constants `c_i`. -/
def IdenticalUpToConstants (G : Instance) : Prop :=
  ∀ (i j : G.Player) (a b : G.Profile),
    G.payoff i a - G.payoff j a = G.payoff i b - G.payoff j b

/-- The statement, in words:

1. some valid instance has an exact potential stage game (the condition is not vacuous);
2. for every valid instance whose stage game is an exact potential game, `G^∞_m(0)` is a Markov
   potential game ([CCPW26], Definition 2) if and only if `m = 0`, or `δ = 0`, or the stage game
   has identical interests up to constants;
3. the Prisoners' dilemma of [CCPW26], Appendix B, with any real gain `g`, any `δ ∈ (0, 1)` and
   any recall `m ≥ 1` is a Markov potential game if and only if `g = -1/2`; so for every `g > 0`
   it is a repeated potential game (`Stmt_pdPotential`) that is no Markov potential game, a
   counterexample to [CCPW26], Lemma 1. -/
def Stmt_markovPotentialCharacterisation : Prop :=
  LoopGT.Witness family (fun G => G.IsPotentialGame) ∧
    LoopGT.Holds family (fun G => G.IsPotentialGame) (fun G =>
      G.IsMarkovPotential ↔
        (G.recallLength = 0 ∨ G.discount = 0 ∨ IdenticalUpToConstants G)) ∧
    ∀ (g δ : ℝ) (m : ℕ), 0 < δ → δ < 1 → 1 ≤ m →
      ((prisonersDilemma g δ m).IsMarkovPotential ↔ g = -1 / 2)

end LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation
