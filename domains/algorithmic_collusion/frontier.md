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

## Does (SBRD) converge in repeated potential games with recall?

*   **Id.** `sbrd_convergence_repeated_potential`
*   **Question.** For every valid instance whose stage game is an exact
    potential game, with recall $m \ge 1$ and $\tau > 0$: does every solution
    of (SBRD) in the set of strategy profiles converge to the set of its rest
    points? [CCPW26] derives this from Proposition 1 (the perturbed potential
    is a strict Lyapunov function of (SBRD)), which rests on Lemmas 1 and 2,
    and uses it for Theorem 2 (convergence of (SFP) with probability one) and,
    through footnote 23, for Theorem 3. A proof answers yes; a refutation is
    one instance and one solution of (SBRD) that does not converge to the rest
    points, such as a periodic orbit. The question is open also for stage
    games in which all players have the same payoff.
*   **Lower bound.** None: the answer is not a value. With $m = 0$ there is
    one state, $\Gamma \equiv 1$, and (SBRD) is the perturbed best response
    dynamics ([CCPW26], Section 3.4). For two players, J. Hofbauer and E.
    Hopkins, *Learning in perturbed asymmetric games*, Games and Economic
    Behavior 52 (2005) 133-152, https://doi.org/10.1016/j.geb.2004.06.006,
    prove that each orbit converges to the set of perturbed equilibria in
    every rescaled partnership game (Theorem 3.3 of the discussion paper
    version, Edinburgh School of Economics DP 53, 2000; the published version
    was not read). For stochastic games with identical payoffs that are
    ergodic (every sequence of $T$ action profiles reaches every state from
    every state with positive probability), L. Baudin and R. Laraki, *Smooth
    Fictitious Play in Stochastic Games with Perturbed Payoffs and Unknown
    Transitions*, NeurIPS 2022, arXiv:2207.03109, Theorem 3.1, prove that their
    smooth fictitious play converges to the set of regularized stationary
    equilibria. Their learning rule also learns continuation payoffs, and
    their ergodicity fails for the deterministic transitions of recall
    $m \ge 1$.
*   **Upper bound.** None: the answer is not a value. No instance is known in
    which (SBRD) of a repeated potential game fails to converge.
*   **Our claims.** None.
*   **Beyond the Setup.** The solutions of (SBRD) as an ordinary differential
    equation, and its vector field as a function of $\theta$ alone: the Setup
    has `sbrdField` for given state frequencies and `IsStationaryDist`, but no
    function that gives the stationary distribution of
    $P_{\tilde{B}(\tau; \theta)}$.

## Can mixed equilibria be learned in regular repeated potential games?

*   **Id.** `mixed_equilibria_unstable`
*   **Question.** [CCPW26], Section 4.3, conjectures that "mixed equilibria
    cannot be learned in a regular repeated potential game". As a statement:
    for every regular valid instance (`IsRegularGame`) whose stage game is an
    exact potential game, and every $m$-recall subgame perfect equilibrium
    $\theta$ of $G^{\infty}_{m}(0)$ that is not pure, is there $\bar{\tau} > 0$
    such that for every $\tau \in (0, \bar{\tau})$ every rest point of (SBRD)
    near $\theta$ is linearly unstable, that is, the Jacobian of the (SBRD)
    vector field on the tangent space of the set of strategy profiles has an
    eigenvalue with positive real part? [CCPW26], Section 4.3, cites Pemantle
    (1990) and Brandière (1998) (not read) for the fact that (SFP) does not
    converge to an unstable rest point. A proof answers yes; a refutation is
    one instance and one such equilibrium with a linearly stable rest point
    nearby for arbitrarily small $\tau$.
*   **Lower bound.** None: the answer is not a value. With recall $m = 0$ and
    two players: Hofbauer and Hopkins, above, Theorem 4.6 of the discussion
    paper version, prove that the perturbed equilibrium near an isolated
    interior equilibrium of a rescaled partnership game is unstable for every
    admissible perturbation and every small perturbation size; [CCPW26] cites
    the paper for this case.
*   **Upper bound.** None: the answer is not a value. In the nearest wider
    class it fails: Hofbauer and Hopkins, above (abstract), show that in
    two-player games linearly equivalent to zero-sum games the mixed
    equilibrium is asymptotically stable under all perturbed best response
    dynamics. No case of recall $m \ge 1$ is known.
*   **Our claims.** None.
*   **Beyond the Setup.** The (SBRD) vector field as a function of $\theta$
    (the stationary distribution as a function), its Jacobian on the tangent
    space of the set of strategy profiles, and linear instability.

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
