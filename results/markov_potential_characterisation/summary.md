# Repeated potential games with recall, δ>0: Markov potential iff identical up to constants

**Statement.** In the model of Cartea, Chang, Penalva and Waldon (Games and
Economic Behavior 2026), a repeated game with recall `m`, discount factor
`δ ∈ [0, 1)` and stationary `m`-recall strategies: for every stage game with an
exact potential, the unperturbed game `G^∞_m(0)` is a Markov potential game in
the sense of their Definition 2 if and only if `m = 0`, or `δ = 0` (no weight on
the future), or the stage game has identical interests up to a constant for
each player (`u^i - u^j` constant for all players `i, j`). For their Prisoners'
dilemma with gain `g`, `δ ∈ (0, 1)` and `m >= 1`, this holds only at
`g = -1/2`, so for every `g > 0` it is a repeated potential game that is no
Markov potential game. This refutes their Lemma 1 ("A repeated potential game
with bounded recall strategies is a Markov potential game") and says exactly
where it holds.

**Trust level.** L1: `markovPotentialCharacterisation` is proved in Lean
against the sealed Setup, with the standard axioms only.

**Audit.** `python -m loopgt audit algorithmic_collusion --only
LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation.markovPotentialCharacterisation`:
`proved`; axioms `propext`, `Classical.choice`, `Quot.sound`.

**Review level.** `draft`: the claim unit is not yet sealed or frozen. The
Setup is at level `agent`.

**Why it matters.** Lemma 1 of the source is the step from repeated potential
games to Markov potential games on which its Proposition 1 (a strict Lyapunov
function for the learning dynamics) and, through it, its convergence Theorems
2 and 3 for repeated potential games rest. The claim shows that with recall and
`δ > 0` the lemma holds only in the team case up to constants, so for every
repeated potential game that is not a team game up to constants, including the
source's own Prisoners' dilemma, that route to convergence is closed; whether
the dynamics converge there stays open (the challenge
`sbrd_convergence_repeated_potential`). It answers the domain's open question
`markov_potential_characterisation` in full. The "if" direction is known in
wider settings (Leonardos et al., Proposition 3.2 and Remark 3; Zhang, Ren and
Li, Lemma 7, Appendix A, part B.2, for action-independent transitions) or
immediate. The negative half of part 2 at `g = 1` overlaps a known
calculation. Zhang, Ren and Li's Game 1 (Section 5.1), with zero noise as in
their proof of Proposition 2 (Appendix A, part B.1), has the source's `g = 1`
payoffs minus a constant 2, which cancels in deviations. Its policies read only
whether the last profile was mutual cooperation, so they lift to every recall
`m >= 1`. Their cycle then has sum `3δ/(1-δ) > 0`. On the general gain table
the same cycle has sum `(1+2g)δ/(1-δ)`, which covers the whole negative half
of part 2. Within this project the instance `prisonersDilemma 1 (1/2) 1` was
found by the domain's setup review and is proved by a sealed calibration
theorem (`notMarkovPotential`). What is new is the general classification:
the "only if" direction for every exact potential stage game, every number of
players and actions and every recall length, including asymmetric games and
games with more than two players. It is proved by one 4-cycle of pure
strategies in which a player reacts to another's last action, and that cycle
detects a change of one player's dummy term in any other player's action. The closest
necessity result found is Theorem 2 of Macua, Zazo and Zazo (ICLR 2018,
arXiv:1802.00899): under convex state and parameter sets and differentiable
rewards and transitions, a stochastic game with closed-loop parametric policies
is a Markov potential game if and only if each reward is a common term plus a
term free of the agent's own state components and parameter, whose expected
state gradient is zero. Its assumptions exclude the finite histories and the
mixed actions over finite action sets of the Setup, so it does not give the
claim; Guo and Zhang (Proposition 4.8) give one for continuous-time
linear-quadratic games. The claim says nothing about whether the
conclusions of the source's theorems hold, nor about the perturbed games
`τ > 0`.

## Review record

Written by `auto-research` from the review and the record of its run. The reasons are in [review.md](review.md).

*   Round 1: `SIGNIFICANCE: SUBSTANTIVE`, `VERDICT: APPROVE`.
*   Review run: `20261212T102401Z-reviewer-claude-code-2047` (backend `claude-code`, model `claude-opus-5-5`).
*   Refutation run: `20261212T102000Z-explorer-claude-code-f05e` (backend `claude-code`, model `claude-opus-5-5`): `HYPOTHESES: satisfied`, `REFUTATION: none`, in [review_refutation.md](review_refutation.md).
*   Unverified sources:
    *   D. González-Sánchez and O. Hernández-Lerma, Discrete-Time Stochastic Control and Dynamic Potential Games: The Euler-Equation Approach, SpringerBriefs in Mathematics, Springer, 2013, https://doi.org/10.1007/978-3-319-01059-5
