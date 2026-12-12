Written by an agent (Reviewer, survey review), not reviewed by a human.

# Review of the survey of `algorithmic_collusion`

## What I read and what I could not read

*   `AGENTS.md`, `agents/prompts/survey_review.md`,
    `agents/review_examples/negative_examples.md`, the Setup
    (`lean/LoopGT/Domains/AlgorithmicCollusion/Setup.lean`), `Statements.lean`,
    `findings.md`, `setup_review.md`, `setup_review_agent.md`, `sources.json`
    and `domain.json`. The domain has no `Claims/`, no results in `results/`
    and no register `questions.json`, so all nine questions are new and each
    may be dropped.
*   **The source.** I could not open the GEB article: the DOI resolves to
    ScienceDirect, which refused the automated fetch (HTTP 403), and
    `notes/sources/` does not exist. I read instead P. Chang, *Algorithmic
    Collusion: Theory & Practice*, DPhil thesis, University of Oxford (2025),
    Chapters 4 and 5 and Appendix A.2, from the open-access PDF on ORA
    (https://ora.ox.ac.uk/objects/uuid:c8a7e461-02ac-41f0-940e-c6830632c58f).
    Chapter 4 is the paper as a working paper: it says "memory" for
    "recall", and its numbering differs. Below, "thesis" means this text,
    and I give the thesis numbers with what I take to be the GEB numbers.
    The map I used, from content: thesis Proposition 2 (Lyapunov) = GEB
    Proposition 1; thesis Proposition 3 = GEB Proposition 2; thesis
    Theorem 4 = GEB Theorem 2; thesis Theorem 5 = GEB Theorem 3; thesis
    Lemma 11 = GEB Lemma 8; thesis Lemma 13 = GEB Lemma 10; thesis
    Theorem 7 = GEB Theorem 5. Lemmas 1 and 2 and Definitions 2 to 6 have
    the same numbers. Where the frontier cites a passage that the thesis does
    not have (GEB footnotes 19 and 23, GEB Appendix B and Figure B.1), I say
    so: I have not checked them.
*   Other texts are listed in each section, with how far I read them.

My own computations are in my run directory,
`runs/20261211T234858Z-reviewer-claude-code-5f9a/scratch/` (`pd.py`,
`lemma1.py`, `lemma2.py`, `nr_dec.py`, `basin.py`, `basin2.py`,
`charac.py`). They are evidence for this review, not results: exact
rational arithmetic where I say "exact", and 120-digit decimal arithmetic
(L5) otherwise.

Summary of the decisions: I keep three questions and drop six. Four of the
six dropped questions are answered by a standard argument, which in three
cases is a short computation that should become a claim rather than a
challenge; two are not precise enough.

## `sbrd_convergence_repeated_potential`

**Keep. First.**

*   **Open.** The thesis derives the convergence of (SBRD) and of (SFP) in
    repeated potential games (thesis Theorem 4, GEB Theorem 2) only from the
    Lyapunov function of thesis Proposition 2 (GEB Proposition 1), whose
    proof says "The perturbed game G(τ) is a Markov potential game by
    Lemma 2". Both Lemma 1 and Lemma 2 fail at explicit instances (see the
    two sections on them below, where I checked both exactly). So no proof of
    the statement remains, for $m \ge 1$, even for identical-interest stage
    games: the perturbed identical-interest game fails Lemma 2 too. I found
    no other source that proves it. Baudin and Laraki (NeurIPS 2022), the
    closest learning result in stochastic games, assume ergodicity, which the
    deterministic sliding-window transitions of the Setup violate.
*   **Its bounds.** The case $m = 0$ is right as far as it goes, but the
    frontier cites only the two-player result of Hofbauer and Hopkins
    (2005). For $m = 0$ and any number of players, (SBRD) is the perturbed
    best response dynamics of a potential game, whose perturbed potential is
    a strict Lyapunov function: J. Hofbauer and W. H. Sandholm, *On the
    global convergence of stochastic fictitious play*, Econometrica 70
    (2002) 2265–2294 (potential games are one of its four classes; I read
    the abstract and the authors' summary, not the theorem). The next survey
    should cite it for the lower bound.
*   **Precise.** Yes: one ODE, $\dot\theta = \Gamma(\theta) \odot
    (\tilde B(\tau; \theta) - \theta)$, on the product of simplices, and one
    property (every solution converges to the set of rest points). It needs
    the stationary distribution as a function of $\theta$ and solutions of an
    ODE, as "Beyond the Setup" says; the Setup's `IsStationaryDist` and
    `Stmt_stationaryUnique` give the first.
*   **This model.** Yes.
*   **Why first.** It is what Theorems 2 to 5 of the source need and what
    their proof has lost. A proof restores the convergence half of the
    source's folk theorem from learning; a periodic orbit in, say, the
    Prisoners' dilemma with $m = 1$ would show that "repeated potential game"
    is the wrong class for it. Both answers matter, and the source's
    published proof does not settle it.
*   **For the next survey.** Say that the question is open for $m \ge 1$ and
    known for $m = 0$ (Hofbauer and Sandholm 2002 for any $I$).

## `mixed_equilibria_unstable`

**Keep. Second.**

*   **The conjecture is the source's.** The thesis, after its Theorem 5 (GEB
    Theorem 3), says: "this result does not say if mixed equilibria can be
    learned in a regular repeated potential game. We conjecture that mixed
    equilibria cannot be learned in a regular repeated potential game because
    mixed equilibria cannot be learned in a potential game with classical
    smooth fictitious play (see Hofbauer and Hopkins, 2005). However, this
    remains an open question beyond the scope of this paper." It cites
    Pemantle (1990) and Brandière (1998) for non-convergence to unstable rest
    points. I did not check the GEB Section 4.3 wording.
*   **Open.** For $m = 0$ a standard argument very likely settles it for any
    number of players, not only two. A mixed equilibrium of a potential game
    is a critical point of a multilinear potential, which is affine in each
    player's own mixed action, so it is never a local maximum. Under the
    perturbed best response dynamics of a potential game, a rest point is
    stable only near a local maximum of the perturbed potential, so for small
    $\tau$ the rest point near a regular mixed equilibrium is unstable. I have
    not written out the last step, the link between the Jacobian and the
    Hessian of the perturbed potential. For $m \ge 1$ the potential structure is gone (Lemma 1
    fails), so this argument does not carry over, and I found no source on
    it. The question is open, and a refutation is a plausible outcome: a
    regular repeated Prisoners' dilemma with $m = 1$ and a mixed $m$-recall
    equilibrium whose nearby perturbed rest point is linearly stable would
    settle it, and it can be searched for by computation.
*   **Its bounds.** The lower bound (Hofbauer and Hopkins 2005, two players,
    $m = 0$) and the upper bound (games linearly equivalent to zero-sum
    games) both rest on that paper. Its abstract confirms the upper bound
    but not the instability result that the lower bound attributes to its
    discussion paper (see "Sources checked by others"). The next survey
    should say that the case $m = 0$ holds for any $I$ by the argument
    above, which needs no citation beyond the regularity of the equilibrium.
*   **Precise.** Nearly. "Every rest point of (SBRD) near $\theta$" needs a
    quantifier: there is a neighbourhood $U$ of $\theta$ and $\bar\tau > 0$
    such that for every $\tau \in (0, \bar\tau)$ every rest point in $U$ is
    linearly unstable. The Jacobian must be that of the (SBRD) field with the
    factor $\Gamma$, as the question says, and not that of
    $\tilde B - \theta$: a positive diagonal scaling can change stability in
    general, though not the Gershgorin argument of the next-but-one section.
    The challenge should state it this way.
*   **This model.** Yes.

## `markov_potential_characterisation`

**Keep. Third.**

*   **Open.** No source that I found characterises the Markov potential
    games among stochastic games with the sliding-window state of the Setup.
    Leonardos et al. (Proposition 3.2) and Zhang, Ren and Li give sufficient
    conditions and counterexamples in other state structures; Fardno and
    Zahedi refute a criterion of Mguni et al. None is a characterisation.
*   **A conjectured answer, for the next survey.** By Monderer and Shapley
    (1996), an exact potential game has $u^{i} = \phi + d^{i}$ with $d^{i}$
    independent of $a^{i}$. The common part $\phi$ gives a Markov potential,
    its discounted sum, so the instance is a Markov potential game if and
    only if the game with payoffs $d^{i}$ is one. In my computation
    (`charac.py`: two players, two actions, $m = 1$, $\delta = 1/2$, three
    potentials $\phi$, twelve dummy terms, 3000 pure 4-cycles in every state,
    exact arithmetic) every game with a non-constant dummy term failed the
    cycle test, and all three with constant dummy terms passed. So the answer
    is probably "the stage game is an identical-interest game up to a
    constant for each player", for $m \ge 1$, $\delta > 0$ and at least two
    actions. That is evidence (L5 in kind: a finite sample), not a proof,
    and the necessity direction for all $I$, $n$ and $m$ needs an argument.
    It does not make the question a standard one.
*   **Precise.** Yes: which instances (valid, $m \ge 1$, $\delta > 0$, exact
    potential stage game), which property (`IsMarkovPotential`), and it asks
    for a characterisation. It is stated on the Setup alone.
*   **This model.** Yes.
*   **Why third.** It locates exactly where Lemma 1 holds, which corrects a
    published lemma. But it does not rescue Proposition 1 even where it
    holds, because Lemma 2 fails for identical-interest games as well (below),
    so it matters less than the two questions above.
*   **For the next survey.** Mention the reduction to the dummy terms, which
    turns the question into one about the games with payoffs $d^{i}$.

## `pure_equilibrium_learnable_general_games`

**Drop: a standard argument answers it, yes for the stability part, from
the source's own lemma.**

*   The thesis's Lemma 13 (GEB Lemma 10) proves, for a pure equilibrium of a
    regular game and with no potential assumption, that the Jacobian of
    $H^{\tau} = \tilde B(\tau; \cdot) - \theta$ at the nearby rest point
    $\theta^{*}_{\tau}$ tends to $-\mathrm{Id}$ as $\tau \to 0$ ("Therefore,
    we have ∇H(θ*) → −Id as τ → 0"), and concludes by the Gershgorin circle
    theorem.
*   The (SBRD) field is $F(\theta) = \Gamma(\theta) \odot H^{\tau}(\theta)$,
    with $\Gamma(\theta)$ smooth in $\theta$ (the stationary distribution of
    an irreducible chain whose entries are smooth in $\theta$) and positive
    (`Stmt_stationaryUnique`). At a zero of $H^{\tau}$ the term with the
    derivative of $\Gamma$ vanishes, so $DF = \mathrm{diag}(\Gamma)\,
    DH^{\tau}$. Row $(i, a, s)$ of it is row $(i, a, s)$ of $DH^{\tau}$
    multiplied by $\Gamma(s) > 0$, so its Gershgorin disc is the disc of
    $DH^{\tau}$ scaled by $\Gamma(s)$ about $0$. Once $DH^{\tau}$ is
    diagonally dominant with negative diagonal, which the source's Lemma 10
    gives for small $\tau$, every disc of $DF$ lies in the open left half
    plane. So the rest point is linearly stable under (SBRD) itself, in every
    regular game. The tangent space of the product of simplices is invariant
    under $DF$, so the restriction is stable too. Nothing here uses a
    potential.
*   The convergence part, "(SFP) converges to it with positive probability",
    follows by the source's own local argument: the proof of thesis
    Theorem 7 (GEB Theorem 5) uses only the local asymptotic stability of
    $\theta^{*}_{\tau}$ to bound the probability of convergence from a
    compact part of its basin, and the logit gives every finite sequence of
    play positive probability, so the belief reaches that part with positive
    probability (attainability, as in Benaïm 1999, Theorem 7.3). The
    potential enters the proof of thesis Theorem 5 only through thesis
    Theorem 4, the global convergence, which this step does not need. I am
    less sure of this part than of the stability part, because attainability
    with the state-dependent step sizes takes some care, but I found no step
    of it that uses a potential.
*   So the question restates what the source's own lemmas give, with one
    routine step added. It is a claim that a Researcher could state and
    prove (the stability part needs only the Jacobian of (SBRD), the first
    proposal of the frontier), not an open question. The consequence the
    frontier names, that Corollary 1 and Theorem 4 of the source hold in
    every regular game, would be worth stating carefully in such a claim.
    I could not read GEB footnote 23, which the frontier says transfers
    Lemma 10 to (SBRD) through Proposition 1. The Gershgorin step above does
    without it.

## `repeated_potential_markov_potential`

**Drop: answered, no, by an explicit computation. It should be a claim.**

*   The thesis states Lemma 1 ("A repeated potential game with bounded
    memory strategies is a Markov potential game") and proves it in one line
    by Proposition 4 of Mguni et al. (2021), as the frontier says.
*   The instance of `setup_review.md` refutes it. I recomputed it in exact
    rational arithmetic (`lemma1.py`): the Prisoners' dilemma with $g = 1$,
    $\delta = 1/2$, $m = 1$; in the state $DD$, with $\theta^{1} = \theta^{2}
    =$ always $C$, $\theta^{1\prime}$ = $D$ in $DD$ only and
    $\theta^{2\prime}$ = $D$ in $DC$ only, the cross-difference of the four
    continuation payoffs is $2 - 3 - 2 + 2 = -1$ for player 1 and
    $2 - 0 - 2 + 1/2 = 1/2$ for player 2. A Markov potential forces the two
    to be equal: sum the defining identity of `IsMarkovPotential` around the
    4-cycle, the argument of Monderer and Shapley (1996). In the same
    instance 826 of 1200 random pure 4-cycles fail.
*   So the answer is known, by a standard test applied to a finite
    computation that both Setup reviews and I have done. It is not open. The
    refutation is a valuable result, a machine-checked counterexample to a
    published lemma, and "Beyond the Setup" is "Nothing": a Researcher should
    propose it as a claim (the negation of `IsMarkovPotential` for
    `prisonersDilemma 1 (1/2) 1`, with `Stmt_pdPotential` beside it), as
    `setup_review_agent.md` already suggests.
*   The question `markov_potential_characterisation`, which I keep, asks
    what remains open here.

## `perturbed_markov_potential`

**Drop: answered, no, by an explicit computation, now exact. It should be a
claim.**

*   The thesis states Lemma 2 with the potential that the frontier quotes and
    proves it by "Lemma 3.1 (a) in Maheshwari et al. (2023)", as the
    frontier says.
*   The frontier and the Setup reviews have floating-point evidence only. I
    made it exact (`lemma2.py`): stage payoff $3$ to both at $CC$, $1$ at
    $DD$, $0$ otherwise (identical interests, so a Markov potential game),
    $\delta = 1/2$, $\tau = 1$, $m = 1$, with strategies whose probabilities
    are $0$, $1/2$ or $1$. The entropy cost is then $0$ or $-\ln 2$, so
    every continuation payoff is $r + q \ln 2$ with rational $r$ and $q$,
    computed exactly. With states ordered $(CC, CD, DC, DD)$ and each
    strategy given by its probability of $C$ in each state:
    $\theta^{1} = (1, 0, 0, 0)$, $\theta^{1\prime} = (0, 0, 1, 1)$,
    $\theta^{2} = (1/2, 1, 0, 0)$, $\theta^{2\prime} = (0, 0, 1, 1)$. In the
    state $CC$ the cross-difference of the perturbed continuation payoffs is
    $14/3$ for player 1 and $14/3 + (1/3) \ln 2$ for player 2. They differ,
    since $\ln 2 \ne 0$, so $G^{\infty}_{1}(1)$ has no Markov potential. The
    rational parts agree, as they must for an identical-interest game at
    $\tau = 0$.
*   The mechanism is the one `findings.md` names: with $m \ge 1$ a player's
    strategy moves the state, and with it the entropy cost of the others.
    With $m = 0$ the statement holds, as the frontier says.
*   So this is known too, by the same standard test, and not open. It should
    be a claim alongside the refutation of Lemma 1. A Lean proof needs only
    $\ln 2 \ne 0$ and the closed form (A.15) on a 4-state chain; "Beyond the
    Setup" is "Nothing", except that `IsMarkovPotential` is defined at
    $\tau = 0$, so the claim states the perturbed condition inline, as the
    frontier says.

## `nash_reversion_time_average`

**Drop: a standard argument answers it, no. It should be a claim that
corrects the source.**

*   The passage is in the thesis, Section 4.3.1 (GEB Section 5.1): "after
    convergence, a large portion of time will be spent in the paths of play
    corresponding to the punishment phase ... returning to cooperation will
    require a simultaneous error in the action choice from both players ...
    if one computes the average payoff ... as the time average payoff
    without discounting, then the strategy profile produces an average
    payoff near v_DD".
*   **The standard argument** is a comparison of exit costs, as in Young
    (1993) and Freidlin and Wentzell. At $\theta_{NR}$ and $\tau = 0$, the
    gap between the action values at $CC$ is $\Delta_{1} = \delta / (1 -
    \delta) - g$, and in each of the three punishment states it is
    $\Delta_{2} = g$ for both players. At the rest points $\theta_{\tau} \to
    \theta_{NR}$ the gaps tend to these values, so the logit leaves $CC$ with
    probability $\exp(-(\Delta_{1} + o(1))/\tau)$, one player's mistake, and
    returns to $CC$ only with probability $\exp(-(2g + o(1))/\tau)$, two
    simultaneous mistakes, since a single cooperation leads to $CD$ or $DC$,
    which are punishment states. On this chain with four states,
    $\tau \ln(\Gamma_{\tau}(CC) / (1 - \Gamma_{\tau}(CC))) \to \Delta_{1} -
    2g = \delta / (1 - \delta) - 3g$. So $\Gamma_{\tau}(CC) \to 0$ for
    $g/(1+g) < \delta < 3g/(1+3g)$, and $\Gamma_{\tau}(CC) \to 1$ for
    $\delta > 3g/(1+3g)$. Patient players spend almost all their time
    cooperating, and the source's sentence is false for them.
*   **Computation** (`nr_dec.py`, 120-digit arithmetic, L5): with $g = 1$
    (threshold $1/2$, switch $3/4$) I computed the rest points from
    $\theta_{NR}$ for $\tau$ from $0.1$ down to $0.01$. The quantity
    $\tau \ln(\Gamma/(1-\Gamma))$ is $-1.5069$ at $\delta = 0.6$ (predicted
    $-1.5$), $-0.6736$ at $0.7$ ($-0.667$), $-0.1608$ at $0.74$
    ($-0.154$), $+0.1597$ at $0.76$ ($+0.167$) and $+0.986$ at $0.8$
    ($+1$, $\tau = 0.02$). At $\delta = 0.76$ and $\tau = 0.01$,
    $\Gamma_{\tau}(CC) = 1 - O(10^{-7})$. Plain double precision gets this
    wrong: it rounds $1 - \theta(C \mid CC)$ to $0$, makes $CC$ absorbing and
    returns $\Gamma(CC) = 1$ at $\delta = 0.7$. A future computation should
    keep the small probabilities exactly.
*   So the question as posed, "yes for all such $g$ and $\delta$", is
    answered no, and the answer is a routine argument whose only inputs are
    continuity of the action values and the logit. What is left is a claim:
    the exact dichotomy at $3g/(1+3g)$, which corrects the source, with the
    boundary case $\delta = 3g/(1+3g)$ open (the $o(1)/\tau$ terms decide
    it). "Beyond the Setup" is "Nothing", as the frontier says, so it is
    statable now.

## `nash_reversion_basin_monotone`

**Drop: not precise. It presupposes a rest point that does not exist on
part of its range, and "near" is undefined.**

*   The question fixes $g = 1$, $m = 1$, $\tau = 0.01$ and asks about "the
    rest point near the Nash reversion profile" for every $\delta \in (1/2,
    1)$. For $\delta$ close to $1/2$ the incentive gap at $CC$,
    $\delta/(1-\delta) - 1$, is of the order of $\tau$, and no such rest point
    exists. In my computation (`basin.py`, `basin2.py`) the iteration from
    $\theta_{NR}$ goes to the all-defect rest point for every $\delta \le
    0.51$. On the symmetric slice (both players with the same probability
    $x$ of $C$ at $CC$, punishment states at their rest values),
    $\tilde B(C \mid CC) - x$ has no zero with $x \in (0.44, 1)$ for
    $\delta \le 0.515$, and two zeros at $\delta = 0.52$ (at
    $1 - x \approx 5.6 \cdot 10^{-3}$ and $1.8 \cdot 10^{-4}$), the
    signature of a saddle-node bifurcation between $0.515$ and $0.52$. That
    computation is L5 and covers only the symmetric slice, but it is enough
    to show that the object the question compares does not exist for all the
    $\delta$ it names.
*   "Near" is not defined either: at $\delta = 0.52$ there are two candidate
    rest points.
*   I could not check the GEB passage (Section 5.2, Figure B.1). The thesis
    version of the figure (Chapter 5, Figure 5.1) is about a different
    model: one-memory strategies whose state is a public signal (good if
    both played $M$, bad otherwise), not the last action profile. It says
    only that "the basin of attraction of the collusive equilibrium increases
    as the value of the common discount factor δ increases", from plots.
*   A precise version would fix a range of $\delta$ on which the rest point
    exists and is unique near $\theta_{NR}$, and define it, for example as
    the continuation in $\delta$ from $\delta$ near $1$. Even then it is a
    property of one instance at one $\tau$, read off plots of a related
    model, and it needs the flow of (SBRD), which the Setup lacks. I would
    rank it last if a later survey states it precisely.

## `heterogeneous_recall_learning`

**Drop: not precise.**

*   The part "Question" starts with `No statement yet.`, so it must name
    the games, the property, and whether it asks for instances or a
    characterisation. It names no class of games, asks two questions
    (whether (SFP) converges and which profiles it can learn), and says
    neither what kind of answer it asks for nor what "learn" means for the
    second.
*   For general games the convergence half is not even plausible as a "yes":
    smooth fictitious play fails to converge in some games with no recall at
    all (the non-convergence results that Hofbauer and Sandholm 2002 recall,
    after Benaïm and Hirsch). So the question needs a class, such as
    potential stage games or the Prisoners' dilemma.
*   The source passage I could read (thesis Section 4.4, GEB Section 6)
    calls the common bound "a limitation" and asks "how do players arrive at
    a common m-memory bound? ... this question remains an open problem".
    That is a question about where the common bound comes from, not about
    convergence with different bounds. I could not check GEB footnote 19,
    which the frontier quotes for the convergence question; the thesis has
    no such footnote.
*   It also needs a different Setup (a recall length per player), so it is
    on a near variant at best. A later survey could restate it precisely,
    for example: in two-player potential stage games with recall lengths
    $(0, 1)$, does every solution of the corresponding (SBRD) converge to its
    rest points?

## Sources checked by others

In this run, fetch helpers read the texts below on arXiv or RePEc and
reported verbatim quotes, which I checked against the frontier's citations.
"Not read" means that neither I nor the helper reached the text.

*   **Hofbauer and Hopkins, GEB 52 (2005) 133–152.** Only the RePEc
    abstract was read (the publisher's page returned a redirect stub). It
    supports the upper bound of `mixed_equilibria_unstable`: the mixed
    equilibrium is "asymptotically stable under all such dynamics if and
    only if the game is linearly equivalent to a zero sum game". It supports
    "global convergence to the set of perturbed equilibria" in (rescaled)
    partnership games, for two-player games, as the lower bound of
    `sbrd_convergence_repeated_potential` says. It does not state the
    instability of an interior perturbed equilibrium of a partnership game
    that the lower bound of `mixed_equilibria_unstable` attributes to
    Theorem 4.6 of the discussion paper. That paper was not read, so this
    citation is unverified.
*   **Baudin and Laraki, arXiv:2207.03109 (v1).** Right as cited: Theorem 3.1
    is "Convergence in identical-interest ergodic DSG", to the set of
    regularized stationary Nash equilibria. The ergodicity assumption is as
    the frontier paraphrases it, and the players learn continuation payoffs
    indexed by the state. The NeurIPS 2022 venue was not checked.
*   **Askenazi-Golan, Mergoni Cecchelli, Plumb and Possnig,
    arXiv:2411.12725v2 (2026).** Right as cited. Footnote 6: "Our convergence
    results, in fact, allow for different players to have different lengths
    of recall." Theorems 4.1 and 5.3 give local convergence with probability
    at least $1 - \eta$, and Theorem 3.3 gives strict finite-recall
    equilibria within $\epsilon$ of every feasible payoff strictly above the
    pure minmax, for $\delta$ near $1$. They cite [CCPW26] (as 2025) and say
    nothing about smooth fictitious play with recall.
*   **Leonardos et al., arXiv:2106.01969 (v4).** Right as cited, with one
    detail for the next survey: Proposition 3.2 says "If either C1 or C2 are
    true, then 𝒢 is a MPG", where C1 is action-independent transitions and C2
    is a condition on the dummy terms with arbitrary transitions. Example 1
    (potential games in both states, not an MPG) and Remark 3 (team games)
    are as cited.
*   **Zhang, Ren and Li, arXiv:2106.00198v5.** Section 5.1 is "Game 1:
    multi-stage prisoner's dilemma", as cited. Lemma 7 (action-independent
    transitions), Lemma 6 (closed paths) and the proof of Proposition 2 are
    in Appendix A, which the helper reached only through a summary. They
    agree with the frontier but are not verified verbatim.
*   **Maheshwari, Wu, Pai and Sastry, arXiv:2205.14590.** Right as cited:
    v4 (2023) has Lemma 3.1(a), that the entropy-perturbed game of an MPG is
    an MPG with the potential that [CCPW26] copies as (23), with no condition
    on the transitions, and v8 (2025) has no Lemma 3.1. The arXiv page gives
    no reason. My exact counterexample in `perturbed_markov_potential`
    shows that v4's Lemma 3.1(a) fails for action-dependent transitions,
    which may be why it was removed.
*   **Fardno and Zahedi, arXiv:2405.08206.** Right as cited: they refute
    Theorem 1 of Mguni et al. and do not mention Proposition 4.
*   **Mguni et al., ICML 2021,** which Lemma 1 cites, was not read, as the
    frontier also says. It does not matter to my decisions: the
    counterexample to Lemma 1 stands whatever Proposition 4 says.
*   **Follow-ups of [CCPW26].** My web searches found no paper that points
    out the failure of Lemmas 1 and 2 or proves convergence of (SBRD) with
    recall. The searches were short, and finding nothing is weak evidence.

## Order

```json
[
  {"id": "sbrd_convergence_repeated_potential", "verdict": "keep"},
  {"id": "mixed_equilibria_unstable", "verdict": "keep"},
  {"id": "markov_potential_characterisation", "verdict": "keep"},
  {"id": "pure_equilibrium_learnable_general_games", "verdict": "drop", "reason": "Answered yes by a standard argument: the source's own Lemma 10 gives a Jacobian of the smoothed best response map near -Id at the rest point with no potential assumption, the positive factor Gamma keeps every Gershgorin disc of the (SBRD) Jacobian in the left half plane, and the source's local convergence argument then needs no potential."},
  {"id": "repeated_potential_markov_potential", "verdict": "drop", "reason": "Answered no by an explicit exact computation (Prisoners' dilemma, g = 1, delta = 1/2, m = 1, state DD: cross-differences -1 and 1/2), so it is a claim refuting Lemma 1 of the source, not an open question."},
  {"id": "perturbed_markov_potential", "verdict": "drop", "reason": "Answered no by an explicit exact computation (identical-interest game 3/0/0/1, delta = 1/2, tau = 1, m = 1, state CC: cross-differences 14/3 and 14/3 + (ln 2)/3), so it is a claim refuting Lemma 2 of the source, not an open question."},
  {"id": "nash_reversion_time_average", "verdict": "drop", "reason": "Answered no by a standard exit-cost argument, confirmed numerically: Gamma_tau(CC) tends to 1, not 0, for delta > 3g/(1+3g), because leaving CC costs delta/(1-delta) - g and returning costs 2g."},
  {"id": "nash_reversion_basin_monotone", "verdict": "drop", "reason": "Not precise: at tau = 0.01 no rest point near Nash reversion exists for delta near 1/2 (none on the symmetric slice for delta <= 0.515 in my computation), and 'near' is undefined where two exist."},
  {"id": "heterogeneous_recall_learning", "verdict": "drop", "reason": "Not precise: it names no class of games, asks two questions, and says neither what form an answer takes nor what 'learn' means."}
]
```

## Merged order

Written by the survey pipeline: the order of `frontier.md` is the sum of each question's places in the survey's order and in this review's, ties by the survey's.

| Question | Survey | Review | Now |
|---|---|---|---|
| `sbrd_convergence_repeated_potential` | 2 | 1 | 1 |
| `mixed_equilibria_unstable` | 4 | 2 | 2 |
| `markov_potential_characterisation` | 7 | 3 | 3 |

Dropped, and not numbered:

*   `pure_equilibrium_learnable_general_games`: Answered yes by a standard argument: the source's own Lemma 10 gives a Jacobian of the smoothed best response map near -Id at the rest point with no potential assumption, the positive factor Gamma keeps every Gershgorin disc of the (SBRD) Jacobian in the left half plane, and the source's local convergence argument then needs no potential.
*   `repeated_potential_markov_potential`: Answered no by an explicit exact computation (Prisoners' dilemma, g = 1, delta = 1/2, m = 1, state DD: cross-differences -1 and 1/2), so it is a claim refuting Lemma 1 of the source, not an open question.
*   `perturbed_markov_potential`: Answered no by an explicit exact computation (identical-interest game 3/0/0/1, delta = 1/2, tau = 1, m = 1, state CC: cross-differences 14/3 and 14/3 + (ln 2)/3), so it is a claim refuting Lemma 2 of the source, not an open question.
*   `nash_reversion_time_average`: Answered no by a standard exit-cost argument, confirmed numerically: Gamma_tau(CC) tends to 1, not 0, for delta > 3g/(1+3g), because leaving CC costs delta/(1-delta) - g and returning costs 2g.
*   `nash_reversion_basin_monotone`: Not precise: at tau = 0.01 no rest point near Nash reversion exists for delta near 1/2 (none on the symmetric slice for delta <= 0.515 in my computation), and 'near' is undefined where two exist.
*   `heterogeneous_recall_learning`: Not precise: it names no class of games, asks two questions, and says neither what form an answer takes nor what 'learn' means.
