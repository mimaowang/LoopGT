# Recheck of the model of algorithmic_collusion against the full text of its cited source

This recheck reads one source, which the review of the model had not read, and
checks every statement of the unit that rests on it. Nothing else in the unit
is judged again.

## Source read

[1] D. Monderer, L. S. Shapley, "Potential Games", Games and Economic Behavior
14(1), pages 124-143, 1996, DOI 10.1006/game.1996.0044. Text:
`notes/sources/algorithmic_collusion/monderer-shapley-1996.pdf`, 20 pages,
read in full: Sections 1 to 6, Appendices A and B and the references.

What the text establishes and the unit uses:

*   **Definitions (Section 2).** A game Γ has a finite set of players
    `N = {1, ..., n}`, strategy sets `Y^i` and payoffs `u^i : Y → R`. An
    *ordinal potential* satisfies (2.1),
    `u^i(y^{-i}, x) - u^i(y^{-i}, z) > 0 iff P(y^{-i}, x) - P(y^{-i}, z) > 0`.
    For positive weights `w = (w_i)`, a *w-potential* satisfies (2.2),
    `u^i(y^{-i}, x) - u^i(y^{-i}, z) = w_i (P(y^{-i}, x) - P(y^{-i}, z))` for
    every `i`, every `y^{-i}` and every `x, z ∈ Y^i`. An *exact potential*,
    "or, in short, a potential", is a w-potential with every `w_i = 1`, and
    Γ is then "an exact potential game (or, in short, a potential game)"
    (page 128). The paper gives the Prisoners' dilemma `G` with potential `P`
    as its first example of an exact potential.
*   **Cycle characterisation.** Theorem 2.8 and Corollary 2.9: Γ is a
    potential game if and only if the payoff changes of the deviating players
    sum to zero along every closed path, equivalently along every simple
    closed path of length 4 (the 4-cycle `A → B → C → D → A` of two players
    `i, j`). Appendix A proves it.
*   **Decomposition.** Appendix B, (B.4): by (2.2), `u^i(a^{-i}, a^i) -
    P(a^{-i}, a^i)` does not depend on `a^i`.
*   **Cournot examples (Section 1).** The quasi-Cournot game with linear
    inverse demand `F(Q) = a - bQ` and arbitrary differentiable costs has the
    exact potential (1.2) with (1.3). The symmetric Cournot game with linear
    costs and an arbitrary positive inverse demand has an ordinal potential
    (1.1).
*   **Bibliographic data.** First page: "GAMES AND ECONOMIC BEHAVIOR 14,
    124–143 (1996), ARTICLE NO. 0044", "Potential Games", Dov Monderer and
    Lloyd S. Shapley. The article number matches the DOI suffix
    `game.1996.0044`. The text does not print the issue number.

## What the unit says of it, statement by statement

| Where | What the unit says | What the text says | Verdict |
|---|---|---|---|
| `lean/LoopGT/Domains/AlgorithmicCollusion/Setup.lean`, `IsPotentialGame` and its docstring | "The stage game is an exact potential game (Monderer and Shapley, 1996 ...): some `φ : A → ℝ` has `u^i(b, a^{-i}) - u^i(a) = φ(b, a^{-i}) - φ(a)` for every player `i`, profile `a` and action `b`." The definition quantifies over `i`, a profile `a` and an action `b`, with `Function.update a i b`. | (2.2) with `w_i = 1`, for every `i`, `y^{-i}` and `x, z ∈ Y^i`. Taking `y^{-i} = a^{-i}`, `z = a^i`, `x = b` gives the Setup's identity. Conversely the Setup's identity with `a = (y^{-i}, z)` and `b = x` gives (2.2). | consistent: the definition is exactly the paper's exact potential |
| `domains/algorithmic_collusion/sources.json`, record of [1] | authors D. Monderer, L. S. Shapley (full names Dov Monderer, Lloyd S. Shapley); title "Potential Games"; GEB 14(1), pages 124-143; 1996; DOI 10.1006/game.1996.0044; note: "the Setup's IsPotentialGame is the exact potential of this paper" | authors, full names, title, volume, pages and year as on the first page; article number 0044 matches the DOI. The issue is not printed in the text and nothing in it contradicts 14(1). The exact potential is (2.2) with `w_i = 1`, as above. | consistent. The fields `read: "none"` and "the text was not read" describe the earlier review; the text does not contradict them, and the pipeline that runs this recheck updates how far it was read. |
| `domains/algorithmic_collusion/setup_review.md`, table row `IsPotentialGame` | "Section 1 and Section 5.1 cite Monderer and Shapley (1996)"; "exact potential of the stage game" | the paper's (exact) potential game is (2.2) with unit weights | consistent |
| `setup_review.md`, open choice "A potential game is an exact potential game" | "... cites Monderer and Shapley (1996), whose potential games are exact potential games; Cournot oligopoly with linear demand, its example, is one. Weighted and ordinal potentials are not covered." | page 128: "an exact potential game (or, in short, a potential game)". Weighted (2.2) and ordinal (2.1) potentials are separate, broader notions. The quasi-Cournot game with linear inverse demand has the exact potential (1.2). | consistent |
| `domains/algorithmic_collusion/setup_review_agent.md`, row `IsPotentialGame` and open choice "Exact potential" | "Exact potential of the stage game"; "This is Monderer and Shapley's definition ... Weighted and ordinal potentials are not covered." | as above | consistent |
| `setup_review_agent.md`, source record row of [1] | "right as a record. Crossref agrees on title, authors, volume, issue and pages." `read: "none"` | the printed data agree, as above | consistent |
| `lean/LoopGT/Domains/AlgorithmicCollusion/Statements.lean`, `Stmt_pdPotential`, with `calibration.md`, section `pdPotential` | the Prisoners' dilemma of [CCPW26] is valid and its stage game "is an exact potential game", with potential `g` times the number of defectors | the claim does not cite [1] for a fact; it uses [1]'s notion. Checked against (2.2) with unit weights: a switch from `C` to `D` raises the deviator's payoff by `g` against either action of the other player (`1 → 1 + g`, `-g → 0`) and raises `φ` by `g`, so `φ(CC) = 0`, `φ(CD) = φ(DC) = g`, `φ(DD) = 2g` is an exact potential for every real `g`. | consistent |
| `lean/.../Challenges/SbrdConvergenceRepeatedPotential/Calibration.lean`, `weightedGame` and `Stmt_exactPotentialClass` (a challenge's calibration, which rests on the same notion) | `weightedGame` is "a weighted potential game, with `w^i (u^i(b, a^{-i}) - u^i(a)) = φ(b, a^{-i}) - φ(a)` for the weights `w^0 = 1`, `w^1 = 3/2`, but no exact one", because the payoff changes along the 4-cycle `(0,0) → (1,0) → (1,1) → (0,1) → (0,0)` sum to `-1` | (2.2) puts the weight on the potential's side, `u^i diff = w_i (P diff)`. The docstring puts it on the payoff side, so its `w^i` are the reciprocals of the paper's: `w = (1, 2/3)` in the paper's form. Positive weights are closed under taking reciprocals, so the class of weighted potential games is the same, and the docstring does not attribute its form of the identity to [1]. Checked: `φ(00) = 0`, `φ(10) = -2`, `φ(11) = -1/2`, `φ(01) = -3/2` satisfies both players' identities. The 4-cycle sum is `-2 + 1 - 1 + 1 = -1 ≠ 0`, so by Corollary 2.9 the game has no exact potential. | consistent |
| `lean/.../Challenges/MixedEquilibriaUnstable/Calibration.lean`, `coordGame`; `lean/.../Challenges/SbrdConvergenceRepeatedPotential/Calibration.lean`, `zeroGame`, `ownActionGame` | exact potential games with `φ = u^0`, `φ ≡ 0`, `φ = ∑_i u^i` | each satisfies (2.2) with unit weights: identical payoffs; zero payoffs; in `ownActionGame` each `u^i` depends on `a^i` alone, so `∑_j u^j` changes by exactly the deviator's change | consistent |
| `domains/algorithmic_collusion/frontier_review_agent.md`, question on Markov potential games | "By Monderer and Shapley (1996), an exact potential game has `u^i = φ + d^i` with `d^i` independent of `a^i`"; the cross-difference test is "sum the defining identity ... around the 4-cycle, the argument of Monderer and Shapley (1996)" | (B.4): `u^i - P` does not depend on `a^i`. Theorem 2.8 and Corollary 2.9 with the proof in Appendix A are this 4-cycle argument. Applying it to the strategies of `IsMarkovPotential` is the review's own step, and it is valid: summing the defining identity around a closed 4-cycle telescopes the potential to zero. | consistent |

No other file of the unit says what [1] proves, assumes, defines or leaves
open. Neither the Setup nor its targets nor the challenges take a bound or a
baseline from [1].

## Contradictions

None. Every statement of the unit about [1] agrees with its text:
`IsPotentialGame` is the paper's exact potential (2.2) with `w_i = 1`. The
record's bibliographic data match the printed article. The uses of the
4-cycle test and of the decomposition `u^i = P + d^i` are the paper's
Corollary 2.9 and (B.4).

One remark, not a contradiction. The docstring of `weightedGame` writes the
weighted identity with the weight on the payoff side, the reciprocal of the
paper's convention in (2.2). It defines the same class of games and does not
cite [1] for the formula. If it is ever edited, it could say "`w^0 = 1`,
`w^1 = 2/3` in the form (2.2) of Monderer and Shapley" so that the two agree.

READ: 1
FINDING: NONE
RECHECK: CONSISTENT
