Written by agents, not reviewed.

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

## Is every repeated potential game a Markov potential game?

*   **Id.** `repeated_potential_markov_potential`
*   **Question.** For every valid instance whose stage game is an exact
    potential game (`IsPotentialGame`), with any recall $m$: is it a Markov
    potential game in the sense of Definition 2 of [CCPW26]
    (`IsMarkovPotential`), that is, is there a potential $\Phi_{s}(\theta)$ in
    every state $s$ whose change under a unilateral change of stationary
    $m$-recall strategy equals the change of the deviator's unperturbed
    continuation payoff $V^{i}_{s}(0; \theta)$? [CCPW26], Lemma 1, says yes; its
    proof (Appendix A) cites Proposition 4 of D. Mguni et al., *Learning in
    nonzero-sum stochastic games with potentials*, ICML 2021, 7688-7699 (not
    read). A proof answers yes; a refutation is one valid instance, with its
    payoffs, $\delta$ and $m$, that is a repeated potential game and not a
    Markov potential game.
*   **Lower bound.** None: the answer is not a value. The statement holds
    where the transitions do not depend on the actions, which in this model is
    recall $m = 0$ (one state): S. Leonardos, W. Overman, I. Panageas and G.
    Piliouras, *Global Convergence of Multi-Agent Policy Gradient in Markov
    Potential Games*, ICLR 2022, arXiv:2106.01969, Proposition 3.2, condition
    C1; also R. Zhang, Z. Ren and N. Li, *Gradient play in stochastic games:
    stationary points, convergence, and sample complexity*, arXiv:2106.00198v5
    (2023), Lemma 7. It also holds when all players have the same stage
    payoff, the team case of Leonardos et al., Remark 3. P. Chang, *Algorithmic
    Collusion: Theory & Practice*, DPhil thesis, University of Oxford (2025),
    https://doi.org/10.5287/ora-2zzb1a9gw, Chapter 4, states the same lemma for
    bounded memory, with the same reference.
*   **Upper bound.** None: the answer is not a value. In a neighbouring model
    the statement fails: Zhang, Ren and Li, above, Proposition 2 and Section
    5.1 (Game 1), give a two-player stochastic game with the stage payoffs of a
    Prisoners' dilemma in every state, a potential game, whose state is a noisy
    indicator of whether both players cooperated in the previous period, and
    show by a closed path of four unilateral changes (their Lemma 6) that it is
    not a Markov potential game. Leonardos et al., above, Example 1, give
    another stochastic game with a potential game in every state that is not a
    Markov potential game. Neither has the state of the Setup, the last $m$
    action profiles. F. Fardno and S. M. Zahedi, *Beyond Theorems: A
    Counterexample to Potential Markov Game Criteria*, arXiv:2405.08206 (2024),
    refute Theorem 1 of Mguni et al., not its Proposition 4.
*   **Our claims.** None. The Setup reviews (`setup_review.md`, "Results of the
    source that are not targets") report a computation in exact rational
    arithmetic, not proved in Lean: the Prisoners' dilemma of Appendix B with
    $g = 1$, $\delta = 1/2$ and $m = 1$ has no potential in the state $DD$.
*   **Beyond the Setup.** Nothing.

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

## Is the perturbed game of a Markov potential game a Markov potential game?

*   **Id.** `perturbed_markov_potential`
*   **Question.** For every valid instance with recall $m \ge 1$ that is a
    Markov potential game (`IsMarkovPotential`) and every $\tau > 0$: is the
    perturbed game $G^{\infty}_{m}(\tau)$ a Markov potential game, that is, is
    there $\Phi^{\tau}_{s}(\theta)$ whose change under a unilateral change of
    stationary $m$-recall strategy equals the change of the deviator's
    perturbed continuation payoff $V^{i}_{s}(\tau; \theta)$? [CCPW26], Lemma 2,
    says yes, with the potential (23): $\Phi_{s}(\theta)$ minus the expected
    discounted entropy cost of all players. A proof answers yes; a refutation
    is one instance, one $\tau$ and a computation showing that no such
    potential exists. Stage games in which all players have the same payoff,
    which are Markov potential games, are a case of the question.
*   **Lower bound.** None: the answer is not a value. [CCPW26] proves Lemma 2
    by citing C. Maheshwari, M. Wu, D. Pai and S. Sastry, *Independent and
    Decentralized Learning in Markov Potential Games*, arXiv:2205.14590v4
    (2023), Lemma 3.1 (a), which states it for stochastic games with any
    transitions; the latest version, v8 (2025), no longer has a Lemma 3.1. The
    statement holds where the transitions do not depend on the actions, $m = 0$
    here: the entropy cost of the other players then does not depend on the
    deviator's strategy.
*   **Upper bound.** None: the answer is not a value. No failure is published.
*   **Our claims.** None. The Setup reviews (`setup_review.md`) report
    floating-point evidence only (L5) that the statement fails for the stage
    game with payoff $3$ to both players at $CC$, $1$ at $DD$ and $0$
    otherwise, with $\delta = 1/2$, $\tau = 1$ and $m = 1$.
*   **Beyond the Setup.** Nothing: the statement uses `continuationValue` at
    $\tau$; `IsMarkovPotential` is defined at $\tau = 0$ only, so a challenge
    states the perturbed condition inline.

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

## Is Theorem 3 true without the potential assumption?

*   **Id.** `pure_equilibrium_learnable_general_games`
*   **Question.** For every regular valid instance, potential or not, every
    pure equilibrium $\theta_{\mathrm{pure}}$ (`IsPureEquilibrium`) and every
    small $\tau > 0$: is the rest point $\theta^{*}_{\tau}$ of (SBRD) near
    $\theta_{\mathrm{pure}}$ (which exists by [CCPW26], Lemma 8, whose
    statement assumes no potential) linearly stable under (SBRD), and does
    (SFP) converge to it with positive probability? [CCPW26], Theorem 3,
    proves this for regular repeated potential games; its Lemma 10 shows,
    without a potential assumption, that every eigenvalue of the Jacobian of
    $\tilde{B}(\tau; \theta) - \theta$ at $\theta^{*}_{\tau}$ has negative real
    part, and its footnote 23 transfers this to (SBRD) through Proposition 1.
    A yes would carry Corollary 1 and Theorem 4, the folk theorem from
    learning, to every regular game; a refutation is one regular instance, one
    pure equilibrium and small $\tau$ at which the rest point is not stable or
    not reached with positive probability.
*   **Lower bound.** None: the answer is not a value. For regular repeated
    potential games: [CCPW26], Theorem 3, whose proof uses Proposition 1. For
    other learning rules with finite recall in every finite game: G.
    Askenazi-Golan, D. Mergoni Cecchelli, E. Plumb and C. Possnig, *The Bounds
    of Algorithmic Collusion; Q-learning, Gradient Learning, and the Folk
    Theorem*, arXiv:2411.12725v2 (2026), Theorem 4.1 (independent Q-learning)
    and Theorem 5.3 (q-replicator dynamics), prove local convergence with high
    probability to strict finite-recall subgame perfect equilibria that
    approximate every payoff above the pure minmax payoffs (their Theorem
    3.3).
*   **Upper bound.** None: the answer is not a value. No regular game is known
    in which a pure equilibrium cannot be learned by (SFP).
*   **Our claims.** None.
*   **Beyond the Setup.** The (SBRD) vector field as a function of $\theta$
    and its Jacobian, for the stability part; the probability measure on
    infinite paths of (SFP), for the convergence part.

## Does learned Nash reversion spend most of the time punishing?

*   **Id.** `nash_reversion_time_average`
*   **Question.** In the Prisoners' dilemma of [CCPW26], Appendix B
    (`prisonersDilemma`), with gain $g > 0$, recall $m = 1$ and
    $g/(1 + g) < \delta < 1$: let $\theta_{\tau}$ be rest points of (SBRD) of
    $G^{\infty}_{1}(\tau)$ that converge to the Nash reversion profile
    $\theta_{NR}$ (`nashReversion`) as $\tau \to 0$, and let $\Gamma_{\tau}$ be
    the stationary distribution of $P_{\tilde{B}(\tau; \theta_{\tau})}$. Does
    $\Gamma_{\tau}(CC) \to 0$ as $\tau \to 0$, so that the long-run average
    stage payoff tends to $v_{DD} = 0$? [CCPW26], Section 5.1, says without
    proof that after convergence "a large portion of time will be spent in the
    paths of play corresponding to the punishment phase" and that the time
    average payoff without discounting is "near $v_{DD}$", while the
    discounted payoff from the state $CC$ is near $v_{CC}$. A proof answers
    yes for all such $g$ and $\delta$; a refutation is one pair
    $(g, \delta)$ at which $\Gamma_{\tau}(CC)$ does not tend to $0$.
*   **Lower bound.** None: the answer is not a value. No case is proved; the
    source gives the argument above in words only.
*   **Upper bound.** None: the answer is not a value. No case in which it
    fails is published. For win-stay, lose-shift [CCPW26], Section 5.1, says
    that the cooperative state returns soon after an error.
*   **Our claims.** None.
*   **Beyond the Setup.** Nothing: `smoothedBestResponse`, `transitionMatrix`,
    `IsStationaryDist`, `IsRestPoint` and `nashReversion` state it.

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

## Does the basin of the collusive rest point grow with patience?

*   **Id.** `nash_reversion_basin_monotone`
*   **Question.** In the Prisoners' dilemma of [CCPW26], Appendix B, with
    $g = 1$, $m = 1$ and $\tau = 0.01$: for $1/2 < \delta < \delta' < 1$, is
    the basin of attraction under (SBRD) of the rest point near the Nash
    reversion profile at $\delta$ contained in its basin at $\delta'$?
    [CCPW26], Section 5.2 and Figure B.1, state that "the basin of attraction
    of the collusive equilibrium grows" as $\delta$ increases, from vector
    fields plotted without the factor $\Gamma$ on a two-dimensional symmetric
    slice, and write that "the true basins of attraction may be different". A
    proof answers yes; a refutation is a pair $\delta < \delta'$ and a belief
    in the first basin and not in the second.
*   **Lower bound.** None: the answer is not a value. Numerical plots only
    ([CCPW26], Figure B.1), for the dynamics without $\Gamma$.
*   **Upper bound.** None: the answer is not a value. None known.
*   **Our claims.** None.
*   **Beyond the Setup.** The flow of (SBRD), its vector field as a function
    of $\theta$, and basins of attraction.

## Learning with different recall lengths

*   **Id.** `heterogeneous_recall_learning`
*   **Question.** No statement yet. When players have different recall
    lengths, does (SFP) converge, and which strategy profiles can it learn?
    [CCPW26], footnote 19, leaves both open and observes only that a repeated
    stage Nash equilibrium stays an equilibrium; Section 6 calls the common
    recall bound a limitation and its origin an open problem.
*   **Lower bound.** None: the answer is not a value. With a common recall,
    [CCPW26], Theorems 2 and 3. Askenazi-Golan et al., above, allow different
    recall lengths (their footnote 6) for Q-learning and the q-replicator
    dynamics.
*   **Upper bound.** None: the answer is not a value. None known.
*   **Our claims.** None.
*   **Beyond the Setup.** A recall length for each player, with the state of
    each player its own window of past profiles, and the strategies,
    continuation payoffs and (SBRD) on those states.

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
