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
perturbed game $G_{m}(\tau)$ subtracts the entropy cost
$\tau \sum_{a} \theta_{a} \ln \theta_{a}$ from every stage payoff;
$V^{i}_{s}(\tau; \theta)$ is the discounted sum of the perturbed payoffs
(`continuationValue`), and $(1 - \delta) V^{i}_{s}$ is the normalized payoff.
The solution concept is the $m$-recall ($\epsilon$-)subgame perfect equilibrium
(SPE) of Definition 3 (`IsEpsSPE`): no player gains, in any state, by switching
to another stationary $m$-recall strategy. The learning rule is state-dependent
smooth fictitious play (SFP): the common belief $\theta$ is the empirical
frequency of play in each state, and each player plays the logit
$\tilde{B}(\tau; \theta)$ of the action values. Its mean dynamics (SBRD) moves
$\theta$ in each state $s$ towards $\tilde{B}(\tau; \theta)$ at the rate
$\Gamma(s)$, the stationary frequency of $s$ when everyone plays
$\tilde{B}(\tau; \theta)$ (`sbrdField`, `IsRestPoint`). The Setup defines
repeated potential games (`IsPotentialGame`, an exact potential of the stage
game), Markov potential games (`IsMarkovPotential`, Definition 2), regular and
pure equilibria and regular games (Definitions 4 to 6), the payoff sets of the
folk theorem, the condition NEU of nonequivalent utilities, and the Prisoners'
dilemma of Appendix B, with the payoff $1$ at $CC$, $-g$ at $CD$, $1 + g$ at
$DC$ and $0$ at $DD$ for the player named first. It does not define the
probability measure on infinite paths of play, so the limit statements of
Theorems 1 to 5 are not in it. Below, a rest point is *linearly stable* if
every eigenvalue of the Jacobian of (SBRD) there, on the tangent space of the
set of strategy profiles, has a negative real part. Three results of this
project bear on the questions: Lemma 1 of [CCPW26], on which the proofs of its
Theorems 2 and 3 rest, holds only if $m = 0$, or $\delta = 0$, or the players
have identical interests up to constants (`markov_potential_characterisation`); (SBRD) need not converge in a repeated
potential game (`sbrd_convergence_repeated_potential_refutation`); and an
equilibrium that is not pure need not be linearly unstable in a regular one
(`mixed_equilibria_unstable_refutation`).

## Does (SBRD) converge in repeated potential games when the perturbation is small?

*   **Id.** `sbrd_convergence_small_perturbation`
*   **Question.** For every valid instance whose stage game is an exact
    potential game, with recall $m \ge 1$: is there a $\bar{\tau} > 0$, which
    may depend on the instance, such that for every
    $\tau \in (0, \bar{\tau})$ every solution of (SBRD) in the set of strategy
    profiles converges to the set of rest points of (SBRD)? A proof answers
    yes. One instance in which, for arbitrarily small $\tau > 0$, some solution
    does not converge to the rest points answers no. This is the range of
    $\tau$ of Theorem 2 of [CCPW26], which claims that for every $\epsilon$
    there is a $\tilde{\tau} > 0$ such that for $\tau \in (0, \tilde{\tau})$
    play converges to $\epsilon$-SPE with probability one.
*   **Lower bound.** None: the answer is not a value. Proved for $m = 0$, for
    every $\tau > 0$ and any number of players, where (SBRD) is the perturbed
    best response dynamics of a potential game: J. Hofbauer and W. H. Sandholm,
    *On the global convergence of stochastic fictitious play*, Econometrica 70
    (2002) 2265-2294, https://doi.org/10.1111/1468-0262.00376 (not read; as
    J. Hofbauer and E. Hopkins, cited below, quote it at the end of their
    Section 3 for potential games with many players). For
    $m \ge 1$, [CCPW26], Theorem 2, claims the yes through its Proposition 1
    and Lemmas 1 and 2; Lemma 1 fails (see "Our claims").
*   **Upper bound.** None: the answer is not a value. No instance is known in
    the literature in which convergence fails for arbitrarily small $\tau$.
*   **Our claims.** `sbrd_convergence_repeated_potential_refutation`
    (verified, a solution without a grade, review level `agent`): the version
    for every $\tau > 0$ is false. Its instance has three players, two actions,
    $m = 1$, $\delta = 1/2$ and the one value $\tau = 1/2$; it says nothing
    about smaller $\tau$. `markov_potential_characterisation` (verified,
    `INCREMENTAL`, review level `agent`): with $m \ge 1$ and $\delta > 0$,
    Lemma 1 of [CCPW26] holds only for stage games with identical interests up
    to a constant for each player.
*   **Beyond the Setup.** Solutions of (SBRD) and their convergence to the
    rest points, as the sealed challenge
    `algorithmic_collusion@sbrd_convergence_repeated_potential` defines them.

## Is any game of the folk theorem from learning regular when players are patient?

*   **Id.** `patient_repeated_games_not_regular`
*   **Question.** Take a stage game with an exact potential that satisfies NEU
    and has a feasible payoff profile in which every player gets strictly more
    than the pure minmax payoff. Are there, for every such stage game, a
    $\bar{\delta} < 1$ and an $\bar{m}$ such that for every
    $\delta \in (\bar{\delta}, 1)$ and every $m \ge \bar{m}$ the game
    $G_{m}(0)$ is not regular (Definition 5: some $m$-recall SPE is not
    regular)? A proof answers yes, and then the hypothesis of Theorem 4 of
    [CCPW26], the folk theorem from learning, fails for all of these games at
    the discount factors and recall lengths near the limit. One such stage game
    with $G_{m}(0)$ regular for $\delta$ arbitrarily close to $1$ and $m$
    arbitrarily large answers no.
*   **Lower bound.** None: the answer is not a value. Non-regularity is known
    for the Prisoners' dilemma, which is such a stage game, with $m = 1$ and
    $\delta$ close to $1$: V. Bhaskar, G. J. Mailath and S. Morris,
    *Purification in the infinitely-repeated prisoners' dilemma*, Review of
    Economic Dynamics 11 (2008) 515-528,
    https://doi.org/10.1016/j.red.2007.10.004, Theorem 1, gives a
    four-dimensional manifold of one-recall equilibria, which are also
    $m$-recall equilibria for every $m \ge 1$, after J. C. Ely and J.
    Välimäki, Journal of Economic Theory 102 (2002) 84-105,
    https://doi.org/10.1006/jeth.2000.2774 (not read), while a regular game has
    finitely many equilibria ([CCPW26], Lemma 9).
*   **Upper bound.** None: the answer is not a value. [CCPW26], Section 4.3 and
    footnote 12, says that almost all games $G_{m}(0)$ are regular, by Theorem 1
    of U. Doraszelski and J. F. Escobar, *A theory of regular Markov perfect
    equilibria in dynamic stochastic games*, Theoretical Economics 5 (2010)
    369-402, https://doi.org/10.3982/TE632. That theorem is about almost all
    payoffs that may depend on the state, and those of a repeated game do not;
    the continuum above exists for every $g > 0$ once $\delta$ is close to $1$,
    so the extension fails in the Prisoners' dilemma. Regularity for almost all
    stage games is known for $m = 0$, the one-shot game (J. C. Harsanyi, 1973,
    as Doraszelski and Escobar quote it; not read).
*   **Our claims.** None on the question. The counterexample of
    `mixed_equilibria_unstable_refutation` (verified, a solution without a
    grade, review level `agent`) is a regular repeated potential game with
    $m = 1$ and $\delta = 1/2$, so regular games with recall exist.
*   **Beyond the Setup.** Nothing: `IsPotentialGame`, `NEU`,
    `feasiblePayoffs`, `pureMinmax` and `IsRegularGame` are in it.

## Can patient players learn a mixed equilibrium of the repeated Prisoners' dilemma?

*   **Id.** `prisoners_dilemma_mixed_learnable`
*   **Question.** In the Prisoners' dilemma of Appendix B with recall $m = 1$:
    is there, for every $g > 0$, a $\bar{\delta} < 1$ such that for every
    $\delta \in (\bar{\delta}, 1)$ the game $G_{1}(0)$ has an SPE $\theta$ that
    is not pure and that has, for every $r > 0$, a $\bar{\tau} > 0$ such that
    for every $\tau \in (0, \bar{\tau})$ some rest point of (SBRD) within
    distance $r$ of $\theta$ is linearly stable? A proof answers yes. A $g > 0$
    for which discount factors arbitrarily close to $1$ have no such
    equilibrium answers no.
*   **Lower bound.** None: the answer is not a value. No mixed equilibrium of
    the repeated Prisoners' dilemma is known in the literature to be stable
    under (SBRD).
*   **Upper bound.** None: the answer is not a value. For $m = 0$ a mixed
    equilibrium of a two-player rescaled partnership game is unstable under the
    logit dynamics for small $\tau$: J. Hofbauer and E. Hopkins, *Learning in
    perturbed asymmetric games*, Games and Economic Behavior 52 (2005) 133-152,
    https://doi.org/10.1016/j.geb.2004.06.006, Theorems 4.6 and 4.9. [CCPW26],
    Section 4.3, conjectures that mixed equilibria cannot be learned in a
    regular repeated potential game. G. Ashkenazi-Golan, D. Mergoni Cecchelli,
    E. Plumb and C. Possnig, arXiv:2411.12725v3 (2026), Section 6, remark
    without proof that strategies that leave a player indifferent, belief-free
    equilibria among them, "are not natural candidates for learning
    algorithms". Bhaskar, Mailath and Morris (2008), Theorem 2: for generic
    payoff shocks of their class, no completely mixed equilibrium of their
    class is the limit of one-recall equilibria of the perturbed game.
*   **Our claims.** `mixed_equilibria_unstable_refutation` (verified, a
    solution without a grade, review level `agent`): the conjecture of
    [CCPW26] is false in an asymmetric two-player potential game with $m = 1$
    and $\delta = 1/2$, near an equilibrium that mixes in one state. That game
    is no Prisoners' dilemma, and the result says "not linearly unstable", not
    "linearly stable".
*   **Beyond the Setup.** The vector field of (SBRD) as a function of $\theta$
    and the tangent space, as the sealed challenge
    `algorithmic_collusion@mixed_equilibria_unstable` defines them, and linear
    stability of a rest point.

## Can payoffs between the mixed and the pure minmax be learned?

*   **Id.** `mixed_minmax_folk_theorem_learning`
*   **Question.** Take a stage game with $I \ge 3$ players and an exact
    potential that satisfies NEU, a feasible payoff profile $v$ in which every
    player gets strictly more than the minmax payoff in mixed actions, and an
    $\epsilon > 0$. Are there always a $\bar{\delta} < 1$ and an $m$ such that
    for every $\delta \in (\bar{\delta}, 1)$ the game $G_{m}(0)$ has an SPE
    $\theta$ with a state in which the normalized payoffs are within
    $\epsilon$ of $v$, and with, for every $r > 0$, a $\bar{\tau} > 0$ such that
    for every $\tau \in (0, \bar{\tau})$ some rest point of (SBRD) within $r$ of
    $\theta$ is linearly stable? A proof answers yes; one stage game, $v$ and
    $\epsilon$ for which it fails answer no.
*   **Lower bound.** None: the answer is not a value. With the pure minmax in
    place of the mixed one, pure equilibria with these payoffs exist:
    M. Barlo, G. Carmona and H. Sabourian, *Bounded memory Folk Theorem*,
    Journal of Economic Theory 163 (2016) 728-774,
    https://doi.org/10.1016/j.jet.2016.03.001, Theorem 1 (read in the working
    paper of 2011, where it assumes a full-dimensional set of payoffs or
    two players); [CCPW26], Theorem 4, adds their learnability for regular
    games. For Q-learning and gradient rules the pure minmax is also the bound:
    Ashkenazi-Golan et al., arXiv:2411.12725v3, Theorems 3.6, 4.1 and 5.2.
*   **Upper bound.** None: the answer is not a value. [CCPW26], footnote 18,
    claims the mixed version for more than two players: it takes the
    equilibria in behavior strategies of Barlo et al. (2016), Theorem 2 (not
    read; as [CCPW26] quotes it), and says that they can be made strict, hence
    pure. That step fails: in a pure $m$-recall SPE a player can best respond
    to the pure profile of the others in every state, so no player gets less
    than the pure minmax payoff. The equilibria that the question needs are
    therefore not pure, and [CCPW26], Theorem 3, does not cover them.
*   **Our claims.** None on the question.
    `mixed_equilibria_unstable_refutation` (verified, a solution without a
    grade, review level `agent`) shows, in one two-player game, that an
    equilibrium that is not pure need not be linearly unstable.
*   **Beyond the Setup.** The minmax payoff in mixed actions (the Setup has
    `pureMinmax`), and the linear stability of a rest point.

## Does (SBRD) converge in repeated games with identical interests?

*   **Id.** `sbrd_convergence_identical_interests`
*   **Question.** For every valid instance whose players all have the same
    stage payoff, with recall $m \ge 1$, and for every $\tau > 0$: does every
    solution of (SBRD) in the set of strategy profiles converge to the set of
    rest points of (SBRD)? A proof answers yes; one instance, one $\tau > 0$ and
    one solution that does not converge answer no.
*   **Lower bound.** None: the answer is not a value. Proved for $m = 0$ (the
    potential games of Hofbauer and Sandholm 2002, cited above). For $m \ge 1$
    the nearest result is L. Baudin and R. Laraki, *Smooth fictitious play in
    stochastic games with perturbed payoffs and unknown transitions*, NeurIPS
    2022, arXiv:2207.03109, Theorem 3.1: convergence to the regularized
    stationary equilibria in ergodic stochastic games with identical interests.
    It differs in three ways: the continuation payoffs are estimated by
    separate variables, the game is ergodic whatever the actions, and all
    players share the same regularizer, so that the regularized payoffs stay
    identical. In (SBRD) each player's payoff has only that player's own
    entropy cost.
*   **Upper bound.** None: the answer is not a value. No failure is known for
    identical interests. In the wider class of exact potential stage games
    convergence fails (see "Our claims").
*   **Our claims.** `sbrd_convergence_repeated_potential_refutation`
    (verified, a solution without a grade, review level `agent`):
    convergence fails at $\tau = 1/2$ in a potential game whose players do not
    have identical interests. `markov_potential_characterisation` (verified,
    `INCREMENTAL`, review level `agent`): with $m \ge 1$ and $\delta > 0$, the
    repeated potential games for which $G_{m}(0)$ is a Markov potential game
    are those with identical interests up to constants. It says nothing about
    the perturbed game, whose potential [CCPW26], Lemma 2, asserts.
*   **Beyond the Setup.** Solutions of (SBRD) and their convergence to the
    rest points, as the sealed challenge
    `algorithmic_collusion@sbrd_convergence_repeated_potential` defines them.

## Is there a folk theorem for the time-average payoffs of learned equilibria?

*   **Id.** `time_average_folk_theorem`
*   **Question.** Take a stage game with an exact potential that satisfies NEU,
    a feasible payoff profile $v$ in which every player gets strictly more than
    the pure minmax payoff, and an $\epsilon > 0$. Are there always a
    $\bar{\delta} < 1$ and an $m$ such that for every
    $\delta \in (\bar{\delta}, 1)$ the game $G_{m}(0)$ has a regular pure SPE
    $\theta$ with the following property: for some $r > 0$ and
    $\bar{\tau} > 0$, at every rest point $\theta'$ of (SBRD) within $r$ of
    $\theta$ for a $\tau \in (0, \bar{\tau})$, the time-average payoff
    $\sum_{s} \Gamma(s) u^{i}(\theta'_{s})$ of every player $i$ is within
    $\epsilon$ of $v^{i}$? Here $\Gamma$ is the stationary distribution of the
    states under $\theta'$. A proof answers yes; one stage game, $v$ and
    $\epsilon$ for which it fails answer no.
*   **Lower bound.** None: the answer is not a value. For payoffs discounted
    from the first visit to a suitable state in place of time averages, the
    claim is [CCPW26], Theorem 4 (for regular games), with the equilibria of
    Barlo, Carmona and Sabourian (2016), Theorem 1. For a strict equilibrium of
    the stage game played in every state, the time average tends to its payoff
    as $\tau \to 0$.
*   **Upper bound.** None: the answer is not a value. [CCPW26], Section 5.1,
    says without proof that for Nash reversion in the Prisoners' dilemma the
    time-average payoff after convergence is near the payoff of $DD$, not of
    $CC$, because both players must err at once to return to cooperation. No
    source was found that treats time averages at the rest points for other
    equilibria.
*   **Our claims.** None.
*   **Beyond the Setup.** Nothing: the stationary distribution
    (`IsStationaryDist`), the rest points and `expectedPayoff` are in it.

## Are belief-free equilibria of the Prisoners' dilemma limits of rest points with longer recall?

*   **Id.** `belief_free_limit_longer_recall`
*   **Question.** In the Prisoners' dilemma of Appendix B with $g > 0$, let
    $\theta$ be a one-recall SPE of $G_{1}(0)$ in which both players mix in
    every state and each is indifferent between $C$ and $D$ whatever the other
    plays (the equilibria of Bhaskar, Mailath and Morris 2008, Theorem 1, with
    their loss equal to the gain $g$). Read $\theta$ as an $m$-recall profile
    that looks only at the last action profile. Is there, for every such $g$,
    $\delta$ and $\theta$, a recall $m \ge 2$ such that for every $r > 0$ some
    $\bar{\tau} > 0$ has, for every $\tau \in (0, \bar{\tau})$, a rest point of
    (SBRD) for $G_{m}(\tau)$ within $r$ of $\theta$? A proof answers yes; one
    $\theta$ for which no $m$ works answers no.
*   **Lower bound.** None: the answer is not a value. With unbounded recall
    every symmetric completely mixed equilibrium of this class is such a limit,
    for shocks with bounded support: Bhaskar, Mailath and Morris (2008),
    Theorem 3.
*   **Upper bound.** None: the answer is not a value. With one recall none of
    them is the limit of equilibria of the perturbed game, for generic shock
    distributions on $[0, 1]$: the same paper, Theorem 2; for special
    distributions some are. The paper leaves open whether a finite recall
    greater than one suffices (Introduction and Remark 2, where it withdraws an
    earlier proof that it does not). It perturbs the payoff of $C$ by a shock
    with bounded support; the question takes the entropy perturbation of
    [CCPW26], whose equilibria are the rest points of (SBRD) ([CCPW26],
    Proposition 2.1).
*   **Our claims.** None.
*   **Beyond the Setup.** The reading of a one-recall profile as an $m$-recall
    profile. The equilibria are `IsSPE` for `prisonersDilemma`, and the limit
    is stated with `IsRestPoint`.

## Does (SBRD) converge in the repeated Prisoners' dilemma at every perturbation?

*   **Id.** `sbrd_convergence_prisoners_dilemma`
*   **Question.** In the Prisoners' dilemma of Appendix B with recall $m = 1$,
    for every $g > 0$, $\delta \in [0, 1)$ and $\tau > 0$: does every solution
    of (SBRD) in the set of strategy profiles converge to the set of rest
    points of (SBRD)? A proof answers yes; one triple $(g, \delta, \tau)$ and
    one solution that does not converge answer no.
*   **Lower bound.** None: the answer is not a value. Immediate for
    $\delta = 0$, where the action values do not depend on the continuation.
    [CCPW26], Section 5.2 and Appendix B, illustrates convergence at $g = 1$ and
    $\tau = 0.01$ by plots of a two-dimensional slice, without the factor
    $\Gamma$; its Theorem 2 would give convergence, but the proof uses Lemma 1,
    which fails here.
*   **Upper bound.** None: the answer is not a value. No failure is known in
    the literature for the Prisoners' dilemma or for any two-player potential
    stage game under (SBRD).
*   **Our claims.** `sbrd_convergence_repeated_potential_refutation`
    (verified, a solution without a grade, review level `agent`): convergence
    fails in a three-player potential game with $m = 1$.
    `markov_potential_characterisation` (verified, `INCREMENTAL`, review level
    `agent`): for $\delta \in (0, 1)$ and $g > 0$ the Prisoners' dilemma is no
    Markov potential game.
*   **Beyond the Setup.** Solutions of (SBRD) and their convergence to the
    rest points, as the sealed challenge
    `algorithmic_collusion@sbrd_convergence_repeated_potential` defines them.

## Proposals

*   A shared definition of the (SBRD) vector field as a function of $\theta$
    alone, of its solutions, of their convergence to the rest points, and of
    the linear stability and instability of a rest point on the tangent space.
    The two sealed challenges of this domain define these each for itself. The
    questions `sbrd_convergence_small_perturbation`,
    `sbrd_convergence_identical_interests`,
    `sbrd_convergence_prisoners_dilemma`, `prisoners_dilemma_mixed_learnable`
    and `mixed_minmax_folk_theorem_learning` need them again.
*   The minmax payoff in mixed actions, for
    `mixed_minmax_folk_theorem_learning`.
*   The probability measure on infinite paths of (SFP), which the Modeler left
    out (`setup_review.md`). Without it no claim can say that play converges, or
    fails to converge, with positive probability, so every question above is
    about (SBRD).
