# Setup review: algorithmic_collusion

The Setup is frozen only after a human has ticked every box. Lean guarantees
that a proof matches the Setup. Only this review guarantees that the Setup
matches the intended model.

Source: Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic collusion
and a folk theorem from learning with bounded rationality*, Games and Economic
Behavior 157 (2026) 1–21, https://doi.org/10.1016/j.geb.2025.11.012, cited
below as [CCPW26].

## The model in short

$I \ge 2$ players repeat a finite stage game forever, with perfect monitoring.
Each player has the same finite set of actions $A^i$ (Section 3.1: "we assume
that $A^i = A^j$") and a stage payoff $u^i : A \to \mathbb{R}$. The discount
factor $\delta \in [0, 1)$ is common. With recall $m$, the state is the list
of the last $m$ action profiles, $S = A^m$, and it moves as a sliding window.
A stationary $m$-recall strategy gives a mixed action $\theta^i_s$ in every
state; the players randomise independently. The perturbed game
$G^\infty_m(\tau)$ subtracts the entropy cost $C^i(\tau; \theta^i_s) = \tau
\sum_a \theta^i_{a|s} \ln \theta^i_{a|s}$ from every stage payoff; $\tau = 0$
is the unperturbed game.

Solution concept: the $m$-recall ($\epsilon$-)subgame perfect equilibrium of
Definition 3. In every state, no player gains (more than $\epsilon$) by
switching to another stationary $m$-recall strategy, mixed or pure, while the
others keep theirs. Complete information about the game; no correlation.

Learning: state-dependent smooth fictitious play (Section 3.3). The common
belief is the empirical frequency (6); each player plays the logit (8) of her
action values (5) computed under the belief; the belief follows (9) with the
learning rate (10). The rule is uncoupled: player $i$ uses only $u^i$ and the
belief.

An instance is the stage game together with $\delta$ and $m$
(`Instance`). $\tau$ is an argument of every perturbed quantity, and $\epsilon$
an argument of `IsEpsSPE`.

## Degenerate instances

| Excluded instance | Source passage | Excluded by | Status |
|---|---|---|---|
| fewer than two players, in particular none | Section 3.1: "played by $I \ge 2$ players" | `Instance.Valid.two_le_numPlayers` | [ ] |
| a player without actions, $A^i = \emptyset$; then no mixed action $\theta^i_s \in \Delta(A^i)$ exists | Section 3.1: "$A^i$ denote the finite set of actions", with $\theta^i_s \in \Delta(A^i)$ in every state | `Instance.Valid.numActions_pos` | [ ] |
| a discount factor below $0$ | Section 3.1: "$\delta \in [0, 1)$ is the common parameter used to discount" | `Instance.Valid.discount_nonneg` | [ ] |
| a discount factor of $1$ or more, for which the sums (3) and (5) diverge | the same passage | `Instance.Valid.discount_lt_one` | [ ] |
| players with different numbers of actions | Section 3.1: "we assume that $A^i = A^j$ for all $0 < i, j \le I$" | the type: one `numActions` for all players | [ ] |
| a mixed action with a negative weight, or weights that do not sum to $1$ | Section 3.1, $\theta^i_s \in \Delta(A^i)$ | `IsMixed`, `IsStrategy`, `IsStrategyProfile`, in every statement | [ ] |
| a negative perturbation $\tau < 0$ | Section 3.2: $\tau > 0$ is the perturbation parameter, $C^i$ is defined "for $\tau \ge 0$" | a hypothesis `0 ≤ τ` or `0 < τ` of every statement that uses $\tau$; Proposition 2.2 uses $\tau = 0$ | [ ] |

Not excluded, because the model of Section 3.1 has them: one action per
player (a trivial game), recall $m = 0$ (one state, the empty history,
Section 3.3: "In the case with no recall $m = 0$"), $\delta = 0$ (Section
3.3: "if $\delta = 0$, then (SFP) reduces to conditional smooth fictitious
play"), and any real payoffs.

## Definitions

| Item | Source | Status | Notes |
|---|---|---|---|
| `Instance`: `numPlayers`, `numActions`, `payoff`, `discount`, `recallLength` | Section 3.1, $G^\infty = \langle (A^i), (u^i), \delta\rangle$ and $m$ | [ ] | `recallLength` because `recall` is a keyword of Mathlib |
| `Instance.Valid` | Section 3.1 | [ ] | see the table above |
| `Player`, `Action`, `Profile` | Section 3.1, $A^i$, $A$ | [ ] | numbered from `0` |
| `State` | Section 3.1, $S = A^m$, $T^m(h) = (a_{\ell(h)-m}, \dots, a_{\ell(h)-1})$ | [ ] | `s 0` is the oldest profile |
| `next`, `transition` | Section 3.1, "Illustration", $p(s' \mid s, a)$ | [ ] | drop the oldest, append $a$; for $m = 0$ the state never changes |
| `IsMixed`, `IsInteriorMixed` | $\Delta(A^i)$, $\mathrm{int}(\Delta(A^i))$ | [ ] | |
| `Strategy`, `StrategyProfile`, `IsStrategy`, `IsStrategyProfile`, `IsInteriorProfile` | Section 3.1, $\theta^i$, $\theta$, $G$; Appendix A, $G_{int}$ | [ ] | a `StrategyProfile` is any real array, so that `M` of (25) can be evaluated off the simplex (Appendix A.2, $G_\epsilon$) |
| `IsPure` | Definition 6, "a pure strategy profile" | [ ] | |
| `profileProb` | $\prod_j \theta^j_{a^j \mid s}$ in (1) and (4) | [ ] | independent randomisation (Remark 2) |
| `expectedPayoff` | (1), $u^i(\theta_s)$ | [ ] | |
| `entropyCost` | (2) | [ ] | `Real.log 0 = 0`, so $0 \ln 0 = 0$ on the boundary of the simplex |
| `perturbedPayoff` | (1), $\tilde u^i(\theta_s)$ | [ ] | |
| `transitionMatrix` | (4), $P_\theta$ | [ ] | rows are the current state |
| `continuationValue` | (3), by its closed form (A.15) | [ ] | see "Open choices"; `Stmt_continuationSeries` is (3) |
| `normalizedValue` | Section 5.1, $(1 - \delta) V^i_s(\tau; \theta)$ | [ ] | |
| `deviationProb` | the weights $\prod_{j \ne i} \theta^j_{a^j \mid s}$ of (A.3) | [ ] | |
| `actionValue` | (5), in the form (A.4) | [ ] | first-period perturbation $C^i(\tau; \theta^i_s)$, as in (A.3) and (A.4) |
| `IsEpsSPE`, `IsSPE` | Definition 3, (24) | [ ] | deviations: every stationary $m$-recall strategy, `Function.update θ i σ` |
| `IsPureEquilibrium` | Definition 6 | [ ] | SPE of the unperturbed game ($\tau = 0$) and pure |
| `regularityMap` | (25), $M$ | [ ] | defined for every array, through the closed form (A.15), with $\tau = 0$ |
| `IsRegularEquilibrium` | Definition 4 | [ ] | "full rank" of the square Jacobian is an injective `fderiv`; `DifferentiableAt` is stated too, so that `fderiv` is not Lean's `0` of a non-differentiable map |
| `IsRegularGame` | Definition 5 | [ ] | every SPE of $G^\infty_m(0)$ is regular |
| `IsPotentialGame` | Section 1 and Section 5.1 cite Monderer and Shapley (1996) | [ ] | exact potential of the stage game; the source does not define the term, see "Open choices" |
| `IsMarkovPotential` | Definition 2, (22) | [ ] | $\Phi_s$ is any function of the array; the identity is required on strategy profiles only |
| `smoothedObjective` | (7), $J^i_s$ | [ ] | |
| `smoothedBestResponse` | (8) | [ ] | the logit; (7) is the target `Stmt_smoothedBestResponse` |
| `IsStationaryDist` | (13), $\Gamma_{\tilde B(\tau; \theta)}$ | [ ] | see "Open choices" |
| `sbrdField` | (SBRD), Section 3.4 | [ ] | the right-hand side, for given state frequencies $\Gamma$ |
| `IsRestPoint` | Sections 3.4 and 4.2, "rest point of (SBRD)" | [ ] | a strategy profile at which (SBRD) vanishes for the stationary $\Gamma$ |
| `pathState` | Section 3.3, $s_n$ | [ ] | a path starts in a given state at period $0$, see "Open choices" |
| `visitCount` | after (6), $s^\#_n$ | [ ] | |
| `empiricalBelief` | (6) | [ ] | $0$ before the state is first visited, see "Open choices" |
| `learningRate` | (10), $\gamma^s_{n+1}$ | [ ] | the rate of the update from $n$ to $n + 1$ |
| `sfpStepProb` | Section 3.3, the summary after (SFP) | [ ] | probability of the profile at period $n$ given the path so far |
| `IsStageNash` | Section 5.1, $V^e$ | [ ] | pure |
| `payoffVector`, `purePayoffs`, `pureNashPayoffs`, `feasiblePayoffs` | Section 5.1, $V^a$, $V^e$, $V = \mathrm{co}(V^a)$ | [ ] | |
| `pureMinmax` | Section 5.1, $\underline v^i = \min_{a^{-i}} \max_{a^i} u^i$ | [ ] | `⨅` over whole profiles whose $i$-th action is replaced, so only $a^{-i}$ matters |
| `feasibleRationalPayoffs` | Section 5.1, $V^\dagger$ | [ ] | weak inequality $v^i \ge \underline v^i$, as in the source |
| `ParetoDominates` | Section 5.1 and Corollary 1, "Pareto dominates" | [ ] | not defined in the source; weak form, see "Open choices" |
| `NEU` | footnote 17 | [ ] | literal: constants $c, d > 0$, see "Formulas" |
| `nashReversion` | Section 5.1, "one-recall Nash-reversion strategy profile" | [ ] | for $m = 1$, "the state is $a$"; for other $m$, every listed profile is $a$ |
| `pdStagePayoff`, `prisonersDilemma`, `pdCooperate`, `pdDefect` | Appendix B, the payoff matrix | [ ] | $C = 0$, $D = 1$; player `0` is the row player |
| `family` | Section 3.1 | [ ] | `Inst := Instance`, `valid := Instance.Valid` |

## Statements

Every `Holds` is paired with a `Witness` for the same condition (`AGENTS.md`,
rule 2). The Prisoners' dilemma statements are about explicit instances and
need neither.

| Item | Source | Status | Notes |
|---|---|---|---|
| `Stmt_nonempty` | non-emptiness target | [ ] | for example the Prisoners' dilemma with $\delta = 0$ |
| `Stmt_continuationSeries` | (3) and (A.15) | [ ] | the series $\sum_k \delta^k (P_\theta^k \tilde u^i)(s)$ converges to `continuationValue`, for strategy profiles and $\tau \ge 0$ |
| `Stmt_bellman` | (A.2), and "the continuation payoff of state $s$ is $\sum_a \theta^i_{a\mid s} V^i_{a\mid s}$" (end of Section 3.2) | [ ] | |
| `Stmt_noRecallActionValues` | Section 3.3, the paragraph after Example 1, $m = 0$ | [ ] | action values = expected payoffs + a constant |
| `Stmt_smoothedBestResponse` | (7) and (8), and "$\tilde B^i_s(\tau; \theta) \in \mathrm{int}(\Delta(A^i))$" (Section 3.3) | [ ] | the logit is interior and the unique maximiser of $J$ on the interior, for $\tau > 0$ |
| `Stmt_stationaryUnique` | Section 4.1, first paragraph | [ ] | unique stationary distribution, positive in every state, for $\tau > 0$ |
| `Stmt_restPointIff` | Section 4.2, after Proposition 2: "(SBRD) equals zero if and only if $\tilde B(\tau; \theta^*) = \theta^*$" | [ ] | |
| `Stmt_restPointSPE` | Proposition 2.1 | [ ] | |
| `Stmt_restPointApproxSPE` | Proposition 2.2 | [ ] | |
| `Stmt_equilibriumZero` | Section 4.3 and footnote 11: "then $M(\theta) = 0$" | [ ] | |
| `Stmt_beliefUpdate` | (6), (9), (10) | [ ] | for every path, also before a state is first visited |
| `Stmt_pdPotential` | Appendix B and Section 5.1: the Prisoners' dilemma serves as the example of a repeated potential game | [ ] | valid for $\delta \in [0, 1)$; exact potential, any $g$ |
| `Stmt_pdNashReversion` | Section 5.1 (Corollary 1 and the discussion after it) and Appendix B: "the one-recall Nash reversion strategy profile is an equilibrium for $\delta > \underline\delta = g/(1 + g)$" | [ ] | $g > 0$. Adds: $DD$ is the only pure stage equilibrium, $v_{CC}$ Pareto dominates $v_{DD}$, the pure minmax is $0$, $v_{CC} \in V^\dagger$, the normalized values $1$ in $CC$ and $0$ elsewhere, and no SPE below $\underline\delta$, which makes $\underline\delta$ a threshold |

### Results of the source that are not targets

*   **Theorems 1 to 5 and Corollary 1.** They are about the limit of the
    stochastic process (SFP): almost sure asymptotic pseudo-trajectories,
    convergence with probability one, a non-zero probability of converging,
    and a probability at least $1 - \varepsilon$. The Setup defines the
    transition law of the process (`sfpStepProb`, `learningRate`,
    `empiricalBelief`) but not the probability measure on infinite paths,
    and their proofs rest on stochastic approximation theorems (Benaïm 1999,
    Borkar 2008, Benveniste et al. 1990) that Mathlib lacks. Theorem 4 also
    rests on Barlo, Carmona and Sabourian (2016).
*   **Lemma 1** is false as stated, for the Setup's reading of Definition 2.
    A numerical search found a counterexample, with exact rational arithmetic:
    the repeated Prisoners' dilemma of Appendix B with $g = 1$, $\delta = 1/2$
    and $m = 1$, a repeated potential game, is not a Markov potential game.
    In the state $DD$, let $\theta^1$ and $\theta^2$ always play $C$, let
    $\theta^{1\prime}$ play $D$ in $DD$ only, and let $\theta^{2\prime}$ play
    $D$ in $DC$ only. A potential needs
    $V^1(\theta^1, \theta^2) - V^1(\theta^{1\prime}, \theta^2) - V^1(\theta^1,
    \theta^{2\prime}) + V^1(\theta^{1\prime}, \theta^{2\prime})$ to equal the
    same expression for $V^2$, but it is $2 - 3 - 2 + 2 = -1$ for player 1 and
    $2 - 0 - 2 + 1/2 = 1/2$ for player 2. Player 1's strategy moves the
    state, and with it the play of player 2. Nothing in the Setup rests on
    Lemma 1. Proving the counterexample is a claim for later, not a target.
*   **Lemma 2** also appears false as stated: in a repeated identical-interest
    game, a Markov potential game with $\Phi = V^1(0; \cdot)$, the perturbed
    game failed the same cross-difference test in floating point ($u = 3$ at
    $CC$, $1$ at $DD$, $0$ elsewhere, $\delta = 1/2$, $\tau = 1$, $m = 1$,
    random interior strategies: $1.359$ against $1.413$ in the state $CC$).
    This is numerical evidence only (L5). The entropy of the other players
    depends on the states that player $i$'s strategy reaches.
*   **Proposition 1** rests on Lemmas 1 and 2, so it is not a target either.
    Whether it holds for repeated potential games is open here.
*   **Lemmas 3 to 10, Corollaries 2 to 4 and Proposition 3** are steps of the
    proofs, or results of other papers (Proposition 3 is from Govindan et al.
    2003 and Doraszelski and Escobar 2010).
*   **Win-stay, lose-shift** (Section 5.1, "also a symmetric pure equilibrium
    of $G^\infty_1(0)$"): the source gives no $g$ and no $\delta$ for it. With
    the matrix of Appendix B, a one-shot deviation from $CC$ gains unless
    $\delta \ge g$, so for $g = 1$ it is no equilibrium for any $\delta < 1$.
    Not a target, and flagged below.

## Open choices made by the Modeler

*   **The continuation payoff is defined by (A.15), not by (3).** Both are in
    the source; (A.15) also extends $V$ to arrays near $G$, which the map $M$
    of (25) needs (Appendix A.2 builds $G_\epsilon$ from (A.16)). On strategy
    profiles they agree, and that is the target `Stmt_continuationSeries`.
*   **The action value is (A.4).** (5) leaves open which perturbation the first
    period carries; (A.3) and (A.4) say $C^i(\tau; \theta^i_s)$. It does not
    depend on the action, so it does not change the logit.
*   **The stationary distribution, not the limit (13).** $\Gamma$ in (SBRD) is
    "the unique probability distribution" of the chain (12), which (13)
    expresses as a Cesàro limit. The Setup uses the stationary equation
    $\Gamma P = \Gamma$, and `IsRestPoint` quantifies over every stationary
    $\Gamma$; `Stmt_stationaryUnique` says there is exactly one, positive,
    for $\tau > 0$.
*   **Rest points are strategy profiles.** The ODE (SBRD) lives in $G$.
*   **A potential game is an exact potential game.** The source says "repeated
    potential game" and cites Monderer and Shapley (1996), whose potential
    games are exact potential games; Cournot oligopoly with linear demand, its
    example, is one. Weighted and ordinal potentials are not covered.
*   **Pareto dominance** is weak: every player at least as well off and one
    strictly. The source does not define it. In the Prisoners' dilemma
    $v_{CC} = (1, 1)$ dominates $v_{DD} = (0, 0)$ strictly for both players,
    so either reading works there.
*   **Paths start in a given state.** (6) counts from period $0$ but states
    exist only from period $m$ on (footnote 6). A path of play here starts in a
    state $s_0$ at its period $0$, which is some period $n_0 \ge m$ of the repeated game.
*   **The belief before the first visit.** (6) divides by $s^\#_n$, which is
    $0$ until $s$ is visited; Lean's $x / 0 = 0$ makes the belief $0$ there.
    Footnote 7 assumes every state visited ("players draw random actions until
    they form a valid belief"), and Theorem 5 mentions a prior $N$; neither
    is modelled. `Stmt_beliefUpdate` holds for every path all the same.
*   **The probability measure of (SFP) is not defined**, only its one-step
    law `sfpStepProb`. See "Results of the source that are not targets".
*   **`nashReversion` for any recall.** For $m = 1$ it is the source's
    profile. For $m \ne 1$, "the state is $a$" is read as "every profile of the
    state is $a$"; the source defines the profile for $m = 1$ only.
*   **One action set for all players**, as the source assumes "for simplicity
    and without loss of generality".
*   **No public correlation device** (Remark 2 mentions it as an option).

## Formulas that could not be read cleanly from the source

*   **NEU (footnote 17)** reads "there are no constants $c, d > 0$ such that
    $u^i(a) = c + d\, u^j(a)$". Abreu, Dutta and Smith (1994) require only
    $d > 0$, with $c$ any real. `NEU` follows the source literally, with
    $c > 0$; it is used by no target. A reviewer should decide whether to
    drop $0 < c$.
*   **Win-stay, lose-shift** is called a pure equilibrium in Section 5.1
    without $g$ or $\delta$; see above.
*   **Corollary 1's threshold** is written $\underline\delta$ in Section 5.1
    and given as $g / (1 + g)$ in Appendix B. `Stmt_pdNashReversion` uses the
    value of Appendix B.
*   In Definition 3, the right-hand side of (24) is "replaced with $\epsilon$":
    read as $\le \epsilon$.
*   Section 3.1 writes $\theta^i \in \Delta(A^i)^{|S|}$ in the PDF with the
    superscript garbled; it is read as one mixed action per state.

Reviewer: ____  Date: ____
