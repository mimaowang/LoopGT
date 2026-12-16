Written by agents and reviewed by an agent, not by a person.

# Open questions on `algorithmic_collusion`

The sealed Setup is the model of Á. Cartea, P. Chang, J. Penalva and H.
Waldon, *Algorithmic collusion and a folk theorem from learning with bounded
rationality*, Games and Economic Behavior 157 (2026) 1-21,
https://doi.org/10.1016/j.geb.2025.11.012 ([CCPW26]). $I \ge 2$ players with
the same finite action set repeat a stage game with payoffs $u^{i}$ forever,
with perfect monitoring and a common discount factor $\delta \in [0, 1)$. With
recall $m$ the state is the list of the last $m$ action profiles, and a
stationary $m$-recall strategy gives a mixed action in every state. The
perturbed game $G^{\infty}_{m}(\tau)$ subtracts the entropy cost
$\tau \sum_{a} \theta_{a} \ln \theta_{a}$ from every stage payoff; the
continuation payoff $V^{i}_{s}(\tau; \theta)$ is the discounted sum of the
perturbed payoffs (`continuationValue`). The solution concept is the $m$-recall
($\epsilon$-)subgame perfect equilibrium of Definition 3 (`IsEpsSPE`): no player
gains, in any state, by switching to another stationary $m$-recall strategy.
The learning rule is state-dependent smooth fictitious play: the common belief
is the empirical frequency of play in each state, each player plays the logit
$\tilde{B}(\tau; \theta)$ of her action values, and its mean dynamics (SBRD)
moves $\theta$ towards $\tilde{B}(\tau; \theta)$ at the rate of the stationary
frequency $\Gamma$ of each state (`sbrdField`, `IsRestPoint`). The Setup
defines repeated potential games (`IsPotentialGame`, an exact potential of the
stage game), Markov potential games (`IsMarkovPotential`, Definition 2), regular
and pure equilibria (Definitions 4 to 6), the payoff sets of the folk theorem
and the Prisoners' dilemma of Appendix B with gain $g$. It does not define the
probability measure on infinite paths of play, so the limit statements of
Theorems 1 to 5 are not in it. The calibration proves, among others,
Proposition 2 (rest points of (SBRD) are the $m$-recall equilibria of the
perturbed game, and $\epsilon$-equilibria of the unperturbed game for small
$\tau$) and the threshold $\delta = g/(1 + g)$ of Nash reversion in the
Prisoners' dilemma. The Setup reviews found that Lemmas 1 and 2 of [CCPW26],
on which its Proposition 1 and Theorems 2 to 5 rest, fail at explicit
instances (`domains/algorithmic_collusion/findings.md`); the first questions
below come from that gap.

## Which repeated potential games with recall are Markov potential games?

*   **Id.** `markov_potential_characterisation`
*   **Question.** No statement yet. Among valid instances with recall
    $m \ge 1$ and $\delta > 0$ whose stage game is an exact potential game,
    which are Markov potential games (`IsMarkovPotential`)? An answer is a
    condition on the stage payoffs, $\delta$ and $m$, proved equivalent. No
    source proposes one.
*   **Lower bound.** None: the answer is not a value. Stage games in which all
    players have the same payoff are Markov potential games, with the common
    continuation payoff as potential (the team case of Leonardos et al.,
    above, Remark 3). Leonardos et al., Proposition 3.2, condition C2, give a
    sufficient condition for stochastic games with action-dependent
    transitions, on the dummy terms of the stage payoffs.
*   **Upper bound.** None: the answer is not a value. No instance with the
    state of the Setup is published; the neighbouring failures are those
    listed under `repeated_potential_markov_potential`.
*   **Our claims.** None.
*   **Beyond the Setup.** Nothing.

## Proposals

*   The (SBRD) vector field as a function of $\theta$ alone, with the unique
    stationary distribution of $P_{\tilde{B}(\tau; \theta)}$ as a function
    (`Stmt_stationaryUnique` proves it exists), and the linear stability or
    instability of a rest point on the tangent space of the set of strategy
    profiles. The questions `sbrd_convergence_repeated_potential`,
    `mixed_equilibria_unstable`, `pure_equilibrium_learnable_general_games`
    and `nash_reversion_basin_monotone` need it.
*   The probability measure on infinite paths of (SFP), which the Modeler left
    out (`setup_review.md`), for the convergence parts of
    `pure_equilibrium_learnable_general_games` and
    `heterogeneous_recall_learning`.
*   A Setup with a recall length per player, for
    `heterogeneous_recall_learning`.
