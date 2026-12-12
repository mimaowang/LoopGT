# Claim: which repeated potential games with recall are Markov potential games

Model: the sealed Setup of `algorithmic_collusion`, unchanged. It is the model
of Á. Cartea, P. Chang, J. Penalva and H. Waldon, Games and Economic Behavior
157 (2026) 1-21 ([CCPW26]), Section 3.1: `I >= 2` players with the same
finite, nonempty action set repeat a stage game with payoffs `u^i` forever,
with perfect monitoring and a common discount factor `δ ∈ [0, 1)`. With recall
`m` the state is the list of the last `m` action profiles, and a stationary
`m`-recall strategy gives a mixed action in every state. `V^i_s(0; θ)` is the
unperturbed continuation payoff (`continuationValue 0`, the closed form (A.15)
of the discounted sum (3)). A *repeated potential game* is an instance whose
stage game has an exact potential `φ` (Monderer and Shapley):
`u^i(b, a^{-i}) - u^i(a) = φ(b, a^{-i}) - φ(a)` (`IsPotentialGame`). The game
`G^∞_m(0)` is a *Markov potential game* ([CCPW26], Definition 2,
`IsMarkovPotential`) if some `Φ_s(θ)` has
`Φ_s(θ) - Φ_s(θ^{i'}, θ^{-i}) = V^i_s(0; θ) - V^i_s(0; θ^{i'}, θ^{-i})` for
every player `i`, state `s`, strategy profile `θ` and stationary `m`-recall
strategy `θ^{i'}`.

## Statement

`Stmt_markovPotentialCharacterisation` in
`lean/LoopGT/Domains/AlgorithmicCollusion/Claims/MarkovPotentialCharacterisation.lean`
says:

1.  **Characterisation.** For every valid instance (`I >= 2`, at least one
    action, `0 <= δ < 1`, any `m >= 0`) whose stage game is an exact potential
    game, `G^∞_m(0)` is a Markov potential game **if and only if**
    *   `m = 0` (no recall), or
    *   `δ = 0` (no weight on the future), or
    *   the stage game has *identical interests up to constants*: for all
        players `i, j`, `u^i(a) - u^j(a)` is the same at every profile `a`
        (`IdenticalUpToConstants`), that is `u^i = u^1 + c_i` for constants
        `c_i`.
2.  **The Prisoners' dilemma of [CCPW26], Appendix B.** For every real gain
    `g`, every `δ ∈ (0, 1)` and every `m >= 1`, `prisonersDilemma g δ m` is a
    Markov potential game if and only if `g = -1/2` (then the stage game is
    the identical-interest game `1, 1/2, 1/2, 0`). So for every gain `g > 0`
    that the source considers it is a repeated potential game
    (`Stmt_pdPotential`) and not a Markov potential game.
3.  Some valid instance has an exact potential stage game (the condition of
    part 1 is not vacuous).

So with recall `m >= 1` and `δ > 0` the only repeated potential games that are
Markov potential games are, up to a constant in each player's payoff, the
games in which all players have the same payoff.

No hypothesis beyond these: there is no assumption on the number of players,
the number of actions, or regularity. Perturbation: the claim is about the
unperturbed game `G^∞_m(0)`, the game of Definition 2; it says nothing about
`G^∞_m(τ)` for `τ > 0`.

## Baseline and what is new

*   [CCPW26], Lemma 1: "A repeated potential game with bounded recall
    strategies is a Markov potential game." Its proof (Appendix A) refers to
    Proposition 4 of D. Mguni et al., arXiv:2103.09284 (ICML 2021), Appendix
    H.2. That proposition states an equality of expected value differences
    under `s ~ P`, not one in every state as Definition 2 asks; the claim does
    not decide whether it holds as its authors intend it. (F. Fardno and S. M.
    Zahedi, arXiv:2405.08206, give a counterexample to Theorem 1 of Mguni et
    al., which rests on that proposition, in a game with continuous states and
    actions.) Part 2 refutes the lemma at every instance of the Prisoners'
    dilemma of its own Appendix B with `g > 0`, `δ > 0` and `m >= 1`, and part
    1 says exactly where the lemma holds.
*   Earlier in this project: the failure of Lemma 1 at one instance,
    `prisonersDilemma 1 (1/2) 1`, was found in the domain's
    `setup_review.md` and `findings.md`, and is proved in Lean as the sealed
    calibration theorem
    `Challenges.SbrdConvergenceRepeatedPotential.Calibration.notMarkovPotential`.
    That instance is also covered by the noiseless calculation of Zhang, Ren
    and Li below. The claim extends it to every `g ≠ -1/2`, `δ ∈ (0, 1)` and
    `m >= 1`, and to every repeated potential game: the characterisation of
    part 1. The same lemma is Lemma 1 of P. Chang's DPhil thesis
    (Oxford 2025), Chapter 4, with "bounded memory" for "bounded recall".
    Proposition 1 of [CCPW26] (the perturbed potential is a strict Lyapunov
    function of (SBRD)) and through it Theorems 2 and 3 assume Lemma 1 for
    repeated potential games; the claim does not decide whether their
    conclusions hold, only that this route to them is closed outside identical
    interests.
*   The sufficiency of identical interests up to constants is known in a wider
    setting: S. Leonardos, W. Overman, I. Panageas and G. Piliouras,
    arXiv:2106.01969, Proposition 3.2 and Remark 3, give sufficient conditions
    for a stochastic game that is a potential game in every state to be a
    Markov potential game: C1, transitions that do not depend on the actions,
    which covers `m = 0` (one state); and C2, which by their Remark 3, item 2,
    holds when every dummy term is a constant, the case of identical interests
    up to constants. R. Zhang, Z. Ren and N. Li, arXiv:2106.00198, Lemma 7
    (Appendix A, part B.2, p. 23), give the case of action-independent
    transitions as well. The `δ = 0` case
    is the multilinear extension of the potential of the stage game. So the
    "if" direction of part 1 is known, or immediate. Part 1 adds that these are the *only* cases for the sliding-window
    state of the Setup: the necessity direction, for every number of players,
    actions and recall length.
*   **The closest finite-game baseline: Zhang, Ren and Li's Game 1.** Their
    Game 1 (arXiv:2106.00198 v5, Section 5.1, Table 2) is a two-player
    stochastic Prisoners' dilemma with two states that indicate, with error
    rate `ε`, whether the last profile was mutual cooperation. In the proof
    of their Proposition 2 (Appendix A, part B.1, pp. 22-23), which uses the
    cycle test of their Lemma 6, they set `ε = 0` and start in the
    cooperation state: the noiseless game, whose state is exactly the
    indicator "the last profile was mutual cooperation". Its rewards are the
    payoffs of the Prisoners' dilemma of [CCPW26], Appendix B, at `g = 1`
    minus 2 for each player at every profile, a constant shift that cancels
    in every deviation. Their three policies (defect always; cooperate after
    mutual cooperation; cooperate always) use only that indicator. Read on
    the last slot of the history, they are stationary `m`-recall strategies
    for every `m >= 1`. Started from a history whose last profile is mutual
    cooperation, they give the same four trajectories, so their cycle has sum
    `3δ/(1-δ) > 0` for every `δ ∈ (0, 1)` and every `m >= 1`. So the
    negative half of part 2 at `g = 1` is their calculation, lifted to full
    recall. On the general gain table the same lifted cycle has sum
    `(1+2g)δ/(1-δ)`, nonzero for every `g ≠ -1/2`, so it gives the whole
    negative half of part 2. (Their text says that each of the four steps
    gains. With the policies as printed, one step gains 0 and the first
    gains `(2δ-1)/(1-δ)`. Only the sum matters for Lemma 6, and it is
    positive. I checked the sums with exact rationals for `m = 1, 2, 4`.)
    Leonardos et al., Examples 1 and 2, give other stochastic games that
    are potential games in every state and not Markov potential games.
    **The advance of the claim is the general classification of part 1:**
    necessity for every exact potential stage game, every number of
    players and actions and every recall length, including asymmetric
    games and games with more than two players. That one cycle refutes one
    payoff table is the standard test, and for the source's own table at
    `g = 1` (up to the shift) the calculation was done. Part 2's statement that `g = -1/2` is
    a Markov potential game follows from the "if" direction. Zhang, Ren and
    Li (v5, Section 4, the paragraph after Definition 3) write that
    "identifying sufficient and necessary conditions and broadening the
    applications of MPG are important furture directions" [sic]. No source
    found characterises the Markov potential games with the state of the
    Setup; the domain lists the question as open
    (`domains/algorithmic_collusion/frontier.md`,
    `markov_potential_characterisation`: "An answer is a condition on the
    stage payoffs, δ and m, proved equivalent. No source proposes one.").
*   **The closest necessity result: Macua, Zazo and Zazo, Theorem 2.**
    S. Valcarcel Macua, J. Zazo and S. Zazo, "Learning Parametric
    Closed-Loop Policies for Markov Potential Games", ICLR 2018,
    arXiv:1802.00899 v2, Section 4, Theorem 2, give a necessary and
    sufficient condition in discrete-time stochastic games with closed-loop
    parametric policies `π_k(x, w_k)`, deterministic maps from a real state
    vector `x` to actions, with parameters `w_k`. Their Definition 2 (15)
    asks, like Definition 2 of [CCPW26], an equality of discounted value
    differences in every state. Under their Assumptions 1 to 4 (Section 2:
    the state set `X` and the parameter set `W` are nonempty and convex; the
    rewards are twice continuously differentiable in `X × W`; the transition
    function and constraints are continuously differentiable in `X × W` with
    a regularity condition; the rewards are proper, with bounded level
    sets), the game is a Markov potential game if and only if (25) every
    agent's reward is a term `J` common to all agents plus a term `Θ_k` that
    depends neither on the state components of that agent nor on its policy
    parameter, and (26) the expected gradient of `Θ_k` with respect to those
    state components is zero. Zhang, Ren and Li cite it as [35] among the
    "efforts attempting to identify conditions such that a SG is a MPG"
    (v5, p. 8). It does not cover the instances of the Setup. For `m >= 1`
    and at least two actions the state, the list of the last `m` action
    profiles, ranges over a finite set with more than one element, which is
    not convex (Assumption 1); the transition that slides the window is not
    a differentiable function on a convex set (Assumption 3); and condition
    (26) is a gradient in the state, which a finite state set does not have.
    The strategies of the Setup are mixed actions over a finite action set,
    not deterministic maps into a real action space whose rewards are
    differentiable in the parameter. (For `m = 0` there is one state, and
    that case is in the "if" direction, which is known anyway.) So Theorem 2
    does not give part 1, and its condition is a different one: it splits
    the reward at a given state into a common and a dummy term in a
    continuous model, while part 1 says, for the sliding-window state, that
    the dummy terms of the stage game must be constant. Another necessity
    result, further away, is X. Guo and Y. Zhang, arXiv:2310.02259,
    Proposition 4.8: a continuous-time linear-quadratic game whose control
    coefficients have full row rank is a Markov potential game if and only
    if all players have identical cost coefficients. They remark (Remark
    2.1) that "there are few known examples of MPGs beyond the team Markov
    game". Neither covers finite repeated games with recall.

## Why a standard argument does not already give it

Sufficiency is standard (above). Necessity needs, for every potential stage
game with a non-constant dummy term, a closed 4-cycle of strategy profiles
along which the two players' value changes differ. The argument (in
`evidence.md`) uses the recall: a player `j` who conditions on another player
`i`'s last action lets `i` move `j`'s future play, so `i`'s dummy term, which
`j`'s action moves, enters `i`'s value but not the potential. The general
cycle test (Zhang, Ren and Li, Lemma 6, which they call a generalisation of
Theorem 2.8 of Monderer and Shapley) is the tool, and for the Prisoners'
dilemma the lifted cycle of their Game 1 already works (above). The content
is a cycle that works for every potential stage game with a non-constant
dummy term: it detects a change of one player's dummy term in any other
player's action, with any fixed actions of the remaining players.

## What it leaves for the source's convergence theorems

With `m >= 1` and `δ > 0` the only repeated potential games that are Markov
potential games are team games up to constants. So the route of [CCPW26]
through Lemma 1 and Proposition 1 covers only those. Whether (SBRD) converges
in other repeated potential games stays open by any other route (the sealed
challenge `sbrd_convergence_repeated_potential`); the claim does not decide it.
