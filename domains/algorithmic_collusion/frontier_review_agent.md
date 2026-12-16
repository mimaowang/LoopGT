Written by an agent (Reviewer, survey review), not reviewed by a human.

# Review of the survey of `algorithmic_collusion`

All eight questions are new: the register `questions.json` holds only the
three answered ones (Q33 to Q35). I keep five questions and drop three.

*   **Dropped, answered by a published example as posed:**
    `mixed_minmax_folk_theorem_learning` and `time_average_folk_theorem`. Both
    assume `NEU`, and the condition `NEU` of the sealed Setup, read literally,
    admits games in which all players have the same payoff.
*   **Dropped, answered yes by an elementary construction:**
    `prisoners_dilemma_mixed_learnable`. It should be a claim.
*   **Kept, with numerical evidence for the answer no:**
    `sbrd_convergence_prisoners_dilemma`.

## What I read and what I could not read

Read, in the repository: `AGENTS.md`, the negative examples, `Setup.lean`,
`findings.md`, both sealed challenge statements, the register, the records and
summaries of the three results, the reviews of
`markov_potential_characterisation` (the first in most parts, of the second the
closing lines), parts of the two refutation proofs, and the review of the
earlier survey.

Read, in the sources, at the passages cited below:

*   V. Bhaskar, G. J. Mailath and S. Morris, Review of Economic Dynamics 11
    (2008) 515-528 ([BMM08]): Introduction, Theorems 1 and 2, Remark 2, start of
    Section 5. I did not read the statement of Theorem 3 itself.
*   G. J. Mailath and W. Olszewski, *Folk theorems with bounded recall under
    (almost) perfect monitoring*, PIER working paper 08-027 ([MO]; published in
    Games and Economic Behavior 71 (2011) 174-192, not read): Theorems 1 to 4
    and the appendix.
*   M. Barlo, G. Carmona and H. Sabourian, *The bounded memory folk theorem*,
    working paper of 2011,
    https://research.sabanciuniv.edu/id/eprint/17106/: Theorem 1 and Sections
    3.1 and 3.2.
*   D. Fudenberg and E. Maskin, Econometrica 54 (1986) 533-554 ([FM86]):
    Example 3 and its proof.
*   D. Abreu, P. K. Dutta and L. Smith, Econometrica 62 (1994) 939-948: the
    introduction, which motivates NEU.
*   U. Doraszelski and J. F. Escobar, Theoretical Economics 5 (2010) 369-402:
    the repeated Prisoners' dilemma example, and Theorem 1.
*   J. Hofbauer and E. Hopkins, *Learning in perturbed asymmetric games*,
    version of May 2004: end of Section 3, Theorems 4.5 to 4.7 and 4.9.
*   L. Baudin and R. Laraki, arXiv:2207.03109: Theorem 3.1 and the model.
*   G. Ashkenazi-Golan et al., arXiv:2411.12725v3: Theorem 3.6, its proof, and
    the remark on indifference in Section 6.
*   P. Chang, DPhil thesis, Oxford (2025), Sections 4.2 to 4.4, the working
    paper version of the source.

**Not read:** the published article [CCPW26], which is behind a paywall;
`notes/sources/` is not in this work tree. So I could not check its footnote 18
(the mixed minmax), its Appendix B or its Figure B.1; the thesis has no
counterpart of footnote 18. Also not read: J. Hofbauer and W. H. Sandholm
(2002), J. C. Ely and J. Välimäki (2002), and the published version of Barlo,
Carmona and Sabourian (2016). P. K. Dutta and P. Siconolfi (2010) I know only by
its abstract (see `patient_repeated_games_not_regular`).

My computations are in `runs/20261216T044256Z-reviewer-claude-code-edcf/scratch/`.
They are evidence for this review (L5), not results. Where I give an argument by
hand, it is a sketch that no machine has checked.

## The literal `NEU` condition, which decides two questions

`NEU` in `Setup.lean` follows footnote 17 of the source: there are no constants
`c, d > 0` with $u^{i} = c + d u^{j}$. If two players have the same payoff
function and it is not constant, the only solution is $c = 0$, $d = 1$, and
$c = 0$ is excluded. So **games with identical payoffs satisfy the Setup's
`NEU`**. Abreu, Dutta and Smith allow every real $c$, and the purpose of their
condition is to exclude exactly such games. `findings.md` notes the difference
in the constants, but not this consequence.

Example 3 of [FM86] is then an instance: three players, two actions, payoff $1$
to everyone if all three choose the same action, and $0$ otherwise. It is an
exact potential game (the common payoff is the potential), and it satisfies the
literal `NEU`. Its minmax payoff is $0$, in pure and in mixed actions, and every
$v = (x, x, x)$ with $0 < x \le 1$ is feasible and strictly above it. [FM86]
prove that for every $\delta < 1$ no subgame perfect equilibrium has an average
payoff below $1/4$. For pure profiles more is true: in every state two players
choose the same action, so the third can get $1$ at once, and every pure
equilibrium has payoff $1$ in every state.

**For the next survey.** State the condition of Abreu, Dutta and Smith inline
(no real $c$ and $d > 0$ with $u^{i} = c + d u^{j}$ for $i \ne j$) in place of
the Setup's `NEU`, and say so under "Beyond the Setup". The owner may want this
consequence in `notes/frozen_issues.md`: read literally, footnote 17 also leaves
this game inside the class of [CCPW26], Theorem 4.

## `sbrd_convergence_small_perturbation`

**Keep. First.**

*   **Open.** The only proof of the yes for $m \ge 1$ goes through Lemma 1 of the
    source, which fails outside identical interests
    (`markov_potential_characterisation`). Our refutation has one value,
    $\tau = 1/2$. I found no follow-up that repairs the proof or gives a
    counterexample at small $\tau$. H. Wang and M. Wu (arXiv:2610.36306), which
    cites the source, studies another learning rule.
*   **Its bounds.** Right. Hofbauer and Hopkins say at the end of Section 3 that
    Hofbauer and Sandholm (2002) have the convergence result for potential games
    with many players, as the survey reports.
*   **Precise.** Yes. The order of the quantifiers is clear ($\bar{\tau}$ may
    depend on the instance), and both answers are described. The definitions of
    the sealed challenge for Q33 can be used again.
*   **This model.** Yes.
*   **Why first.** This is the range of $\tau$ in which the source claims its
    Theorem 2, and the global convergence there rests on it. Q33 refutes only
    the version for every $\tau$.
*   **Evidence, for the next survey.** I followed the limit cycle of the
    Prisoners' dilemma described below from $\tau = 0.05$ down to $\tau = 0.018$,
    at $g = 0.05$ and $\delta = 0.75$. It persists, but its range shrinks from
    $0.33$ to $0.09$. So this family does not suggest a refutation at
    arbitrarily small $\tau$.

## `belief_free_limit_longer_recall`

**Keep. Second.**

*   **Open.** [BMM08] pose it. The Introduction says: "We have not resolved the
    question of whether they can be purified by strategies with finite memory
    greater than one." Remark 2 withdraws the earlier claim of a negative
    answer: "the argument we gave was invalid, and while the assertion might be
    true, we have been unsuccessful in obtaining a proof." My searches found no
    later answer for simultaneous moves and perfect monitoring. The related
    later results, as far as I saw from abstracts and search results, are about
    sequential moves or private monitoring.
*   **Its bounds.** Theorem 1 is as used. I checked by hand that with loss equal
    to gain the family is nonempty for every $g > 0$ once $\delta$ is close to
    $1$. One correction: the survey says of Theorem 2 that "none of them" is a
    limit for generic shocks. The theorem fixes the equilibrium first and then
    takes generic shocks. The paper says that it "does not rule out the
    possibility that, for generic shock distributions, there will be some mixed
    strategy equilibrium $p$ (depending on the shock distribution) that is
    purified with one-period memory strategies".
*   **Precise.** Yes: the games, the equilibria, the reading as an $m$-recall
    profile and the limit are all defined. The survey rightly says that the
    perturbation is the entropy of the source, whose equivalent shocks have
    unbounded support, so an answer here is not automatically one for the shocks
    of [BMM08].
*   **This model.** Yes. The equilibria of the perturbed game are the rest points
    of (SBRD).
*   **Why second.** A published paper asks it, it has been open since 2008, and
    it decides whether the best known mixed equilibria of the repeated
    Prisoners' dilemma can be rest points of learning with finite recall.
*   **A remark on the difficulty, not checked in detail.** Two states that differ
    only in the oldest profile lead to the same $2 \times 2$ logit game. If the
    solution of that game near $\theta$ is locally unique, play cannot depend on
    the oldest profile, and induction on $m$ leads back to $m = 1$. The step
    fails where the solution is degenerate. An answer probably has to treat
    these degenerate cases.

## `patient_repeated_games_not_regular`

**Keep. Third.**

*   **Open.** I found no result on regularity for repeated games in general.
    Doraszelski and Escobar's Theorem 1 is about almost all payoffs
    $u_{i}(a, s)$ that may depend on the state, as the survey says. The thesis
    asserts in a footnote that "the result readily extends" to repeated games,
    without a proof.
*   **Its bounds.** Right. The four-dimensional manifold of [BMM08], Theorem 1,
    shows that $G_{m}(0)$ is not regular for the Prisoners' dilemma with $g > 0$
    and $\delta$ close to $1$. Doraszelski and Escobar cite this continuum
    themselves. They also give a regular mixed equilibrium of the same game, for
    a two-state trigger automaton.
*   **Precise.** Yes, and the negation is stated correctly. It needs nothing
    beyond the Setup. The literal `NEU` does not settle it, as far as I see: it
    only adds games with identical payoffs to the class. The next survey should
    still state the condition of Abreu, Dutta and Smith, so that such a game is
    not the intended counterexample.
*   **This model.** Yes.
*   **Why third.** The source's folk theorem from learning assumes a regular
    game. A yes would leave that theorem empty for patient players. A no would
    show a game in which it applies. No paper asks the question, which is why it
    stands below the second.
*   **For the next survey.** A candidate for the answer no is the two-player game
    $u^{i}(a) = 2 a_{i} + a_{j}$ with $a_{i} \in \{0, 1\}$ (feasible payoff
    $3$, pure minmax $2$). The one-recall belief-free construction needs
    $\min_{a_{i}} u^{i}(a_{i}, 1) > \max_{a_{i}} u^{i}(a_{i}, 0)$, and here it is
    $1 < 2$. That does not show that the game is regular. The survey should also
    read Dutta and Siconolfi, *Mixed strategy equilibria in repeated games with
    one-period memory*, International Journal of Economic Theory 6 (2010)
    167-187. By its abstract it characterises all totally mixed one-recall
    equilibria and gives necessary and sufficient conditions for a game to have
    "strongly mixed" ones. It may extend the known cases beyond the Prisoners'
    dilemma, but it covers one recall only.

## `sbrd_convergence_identical_interests`

**Keep. Fourth.**

*   **Open.** Baudin and Laraki's Theorem 3.1 is the nearest result, and it does
    not cover the question, for the three reasons that the survey gives. I
    checked each in the text: continuation payoffs are separate variables, the
    game is ergodic "for any sequence of actions", and identical interests there
    include a common regularizer. Other work on identical-interest stochastic
    games that my search returned uses separate value estimates too, as far as
    its abstracts say.
*   **Its bounds.** Right.
*   **Precise.** Yes. **This model.** Yes.
*   **Why fourth.** Up to constants this is the only class with recall in which
    Lemma 1 of the source holds, so it asks whether anything of Theorem 2
    survives with the source's own method. Lemma 2 fails here as well: the review
    of the earlier survey computed an exact counterexample.
*   **Evidence.** In 3000 orbits of two-player games with two actions and $m = 1$
    (random payoffs, $\delta$ from $0.3$ to $0.97$, $\tau$ from $0.08$ to $1.6$),
    33 were still moving at time 6000. I restarted 15 of those instances from two
    new points each and ran them to time $10^{5}$: none of the 30 orbits was
    still cycling. I did not extend the other 18. This supports a yes weakly, for
    the smallest games only.

## `sbrd_convergence_prisoners_dilemma`

**Keep. Fifth.**

*   **Open, but the answer is probably no.** I found no published result, and I
    have no proof. Numerically the statement fails. At $g = 1/20$,
    $\delta = 3/4$, $\tau = 1/20$, three of six random starting points lead to a
    persistent cycle in which some probability moves over a range of $0.33$ and
    the largest component of the field never falls below $0.007$. `scipy`'s
    DOP853, LSODA and Radau agree on the orbit and on its period, $43.4$
    (`two.py`). It is not a slow transient: with a fixed-step Runge-Kutta scheme
    at similar parameters, the same range repeats up to time $10^{5}$.
*   **A lead for a proof.** The profile that plays $C$ with probability
    $1/(1 + e^{g/\tau})$ in every state is a rest point for every $g$, $\delta$
    and $\tau$. At $g = 0.05$ and $\delta = 0.75$ its leading eigenvalue is
    $-0.008 \pm 0.258 i$ at $\tau = 0.06$ and $0.089 \pm 0.244 i$ at
    $\tau = 0.05$, which points to a Hopf bifurcation in between. Continuation
    values there do not depend on the state, so its Jacobian should have a closed
    form.
*   **Its bounds.** Right for $\delta = 0$. The survey's "no failure is known"
    for two-player potential games was right in the literature, but I also see
    persistent cycles in random two-player potential games with dummy terms.
*   **Precise.** Yes. **This model.** Yes.
*   **Why last.** A refutation would show the failure in the source's own
    example, with two players. But Q33 already refutes the general statement, the
    cycles that I found have $\tau$ of the order of $g$, and the source claims
    convergence only for small $\tau$. The first question is the one that matters
    for Theorem 2.

## `prisoners_dilemma_mixed_learnable`

**Drop: answered yes, by an explicit equilibrium and a $2 \times 2$ Jacobian. It
should be a claim.**

*   **The equilibrium.** Both players play $C$ after $CC$ and $D$ after $DC$ and
    $DD$. After $CD$ player 1 plays $C$ with probability $x$ and player 2 with
    probability $y$. Write $L = 1/(1 - \delta)$. The value is $L$ at $CC$ and $0$
    at $DC$ and $DD$. At $CD$ it is $V^{1} = y(1 + g)$ and
    $V^{2} = xL - (1 - x) g$. Indifference at $CD$ is
    $yL + (1 - y)(-g + \delta(1 + g) y) = y(1 + g)$ for player 1 and
    $(1 - \delta x)(xL - (1 - x) g) = x(1 + g)$ for player 2.
*   **It exists for every $g > 0$ once $L > 2 + 3g$.** The first equation, as left
    side minus right side, is a concave quadratic in $y$, negative at $0$ and
    positive at $1$, so it has exactly one root and crosses zero upwards there.
    The second is a concave quadratic in $x$, equal to $-g$ at $0$ and at $1$ and
    positive at $1/2$. Take the larger root, where it crosses downwards.
*   **All other incentives are strict.** Player 1 at $CC$ needs $L > 1 + g$.
    Player 2 at $CC$ needs $(1 - \delta x) L > 1 + g$, which the second equation
    gives. At $DC$ and $DD$ player 2 loses $g$ by playing $C$, and player 1 needs
    $\delta y (1 + g) < g$, which holds because the first equation is already
    positive at $y = g/(1 + g)$.
*   **Stability.** At a rest point of (SBRD) the action values of a player do not
    change to first order with that player's own strategy (envelope theorem for
    the perturbed game). So on the two mixing coordinates the Jacobian is
    $\Gamma(CD)$ times the matrix with diagonal $-1, -1$ and off-diagonal entries
    $\alpha/\tau$ and $-\beta/\tau$, with $\alpha, \beta > 0$ by the two crossing
    directions. Its eigenvalues are
    $\Gamma(CD)(-1 \pm i \sqrt{\alpha \beta}/\tau)$. The other rows are $-1$ on
    the diagonal up to terms exponentially small in $1/\tau$, each multiplied by
    its $\Gamma(s) > 0$, so no eigenvalue has a nonnegative real part for small
    $\tau$. The equilibrium is regular, so rest points near it exist ([CCPW26],
    Lemma 8).
*   **Computation.** An enumeration of the one-recall equilibria in which each
    player mixes in one state (`pdmix2.py`) finds this equilibrium at
    every point of a grid with $g$ from $0.05$ to $20$ and $L > 2 + 3g$, except
    two points with $\delta = 0.9999$, where $x$ is so close to $1$ that I
    attribute the miss to the tolerance of the search. With 120 digits
    (`verify_pd2.py`) I computed the perturbed rest points for $g$ from $0.01$ to
    $20$. Every one near the equilibrium has the predicted signs in the mixing
    block. Where the precision suffices for the whole spectrum, the pair is the
    predicted one: at $g = 1$, $\delta = 0.875$, $\tau = 0.00585$ it is
    $-1 \pm 388.2 i$ in units of $\Gamma(CD)$, and every other eigenvalue is
    negative. For $\delta$ closer to $1$ the weights $\Gamma(s)$ differ by more
    than the precision, and I rely on the argument above.
*   **What to do with it.** No source that I found has this, and it is worth a
    claim: it strengthens `mixed_equilibria_unstable_refutation` from "not
    linearly unstable" in one game to "linearly stable" in the source's own
    example, for every $g > 0$ and all patient players. It does not contradict
    [BMM08], whose equilibria mix in every state.
*   **The survey's bounds.** Hofbauer and Hopkins, Theorems 4.6 and 4.9, are right
    as cited. The summary of [BMM08], Theorem 2, needs the correction given under
    `belief_free_limit_longer_recall`.

## `mixed_minmax_folk_theorem_learning`

**Drop: as posed, answered no by [FM86], Example 3.**

*   The question assumes `NEU`, and "Beyond the Setup" does not list another
    version of it, so it is the Setup's. The common-payoff game above then
    satisfies every hypothesis: three players, an exact potential, `NEU`, and
    $v = (1/10, 1/10, 1/10)$ strictly above the mixed minmax payoff $0$. Every
    subgame perfect equilibrium pays at least $1/4$, for every $\delta$ and $m$.
    So with $\epsilon = 1/20$ there is no equilibrium with payoffs near $v$, and
    the stability condition is never reached.
*   **With the condition of Abreu, Dutta and Smith the question is open, as far
    as I can tell, and it is a good one.** The survey's objection to the
    source's footnote is right as it reports the footnote: in a pure $m$-recall
    equilibrium a player can best respond to the others in every state, so nobody
    gets less than the pure minmax payoff, and the equilibria needed cannot be
    pure. I could not read the footnote itself.
*   **For the next survey.** List it again with the condition stated inline, and
    consider splitting it. One part is existence: for every $\delta$ near $1$, an
    equilibrium in mixed stationary $m$-recall strategies with payoffs near $v$.
    That may be Theorem 2 of Barlo, Carmona and Sabourian (2016), which neither
    the survey nor I could read. The other part is linear stability, which is
    what is new. By the envelope argument above, the leading part of the Jacobian
    in the mixing coordinates has trace zero, so stability at small $\tau$ needs
    purely imaginary eigenvalues there. That makes the second part restrictive.

## `time_average_folk_theorem`

**Drop: as posed, answered no by the same example; for two players a published
construction answers it yes.**

*   **As posed, no.** The question assumes `NEU` and says that nothing beyond the
    Setup is needed. In the common-payoff game of [FM86], Example 3, every pure
    equilibrium pays $1$ in every state, so each cycle of its play has average
    payoff $1$. As $\tau \to 0$ the stationary distribution at the nearby rest
    points concentrates on such cycles, and the time average tends to $1$. With
    $v = (1/10, 1/10, 1/10)$ and $\epsilon = 1/20$ this fails. A regular pure
    equilibrium has nearby rest points, so the condition is not empty.
*   **Two players, yes.** [MO], Theorem 3 and its appendix, gives for two players
    a stationary bounded recall profile that is a strict subgame perfect
    equilibrium for all $\delta$ near $1$. After every history it plays the mutual
    minmax for a bounded number of periods and then returns to the target cycle,
    whose average payoff is near $v$. The play without mistakes therefore has one
    recurrent class, the target cycle. The profile is strict, hence regular, and
    the stationary distribution at the nearby rest points tends to the uniform
    distribution on that cycle.
*   **Three or more players with the condition of Abreu, Dutta and Smith.** I
    expect the answer yes by a modification of a known construction, but I have
    not written it out. The construction of Barlo, Carmona and Sabourian rewards
    the punishers on a player-specific path that goes on for ever, so several
    recurrent classes exist. Ending the reward after a long fixed number of
    periods and returning to the equilibrium path keeps the incentives for
    $\delta$ near $1$ and leaves one class. What remains is to check that bounded
    recall can identify the end of the reward phase.
*   **For the next survey.** A harder question that remains is which equilibria
    the stationary distribution favours when there are several recurrent classes.
    The earlier review settled this for Nash reversion in the Prisoners' dilemma,
    where $\delta = 3g/(1 + 3g)$ separates the two cases. That also corrects the
    passage of Section 5.1 that the survey cites under the upper bound: for
    $\delta > 3g/(1 + 3g)$ the time average is near the payoff of $CC$, not of
    $DD$.

## Order

```json
[
  {"id": "sbrd_convergence_small_perturbation", "verdict": "keep"},
  {"id": "belief_free_limit_longer_recall", "verdict": "keep"},
  {"id": "patient_repeated_games_not_regular", "verdict": "keep"},
  {"id": "sbrd_convergence_identical_interests", "verdict": "keep"},
  {"id": "sbrd_convergence_prisoners_dilemma", "verdict": "keep"},
  {"id": "prisoners_dilemma_mixed_learnable", "verdict": "drop", "reason": "Answered yes by an elementary construction, so it should be a claim: for every g > 0 and delta near 1, the profile that plays C after CC, D after DC and DD, and mixes for both players after CD is an equilibrium whose nearby rest points have the eigenvalue pair Gamma(CD)(-1 +- i w/tau) and otherwise negative ones."},
  {"id": "mixed_minmax_folk_theorem_learning", "verdict": "drop", "reason": "Answered no as posed by Fudenberg and Maskin (1986), Example 3: that common-payoff game satisfies the Setup's literal NEU and no subgame perfect equilibrium pays less than 1/4, while the minmax payoff is 0; it can be listed again with the NEU condition of Abreu, Dutta and Smith stated inline."},
  {"id": "time_average_folk_theorem", "verdict": "drop", "reason": "Answered no as posed by the common-payoff game of Fudenberg and Maskin (1986), Example 3, which satisfies the Setup's literal NEU and whose pure equilibria all pay 1; for two players the bounded recall construction of Mailath and Olszewski, Theorem 3, which always returns to the target cycle, answers it yes."}
]
```

## Merged order

Written by the survey pipeline: the order of `frontier.md` is the sum of each question's places in the survey's order and in this review's, ties by the survey's.

| Question | Survey | Review | Now |
|---|---|---|---|
| `sbrd_convergence_small_perturbation` | 1 | 1 | 1 |
| `patient_repeated_games_not_regular` | 2 | 3 | 2 |
| `belief_free_limit_longer_recall` | 7 | 2 | 3 |
| `sbrd_convergence_identical_interests` | 5 | 4 | 4 |
| `sbrd_convergence_prisoners_dilemma` | 8 | 5 | 5 |

Dropped, and not numbered:

*   `prisoners_dilemma_mixed_learnable`: Answered yes by an elementary construction, so it should be a claim: for every g > 0 and delta near 1, the profile that plays C after CC, D after DC and DD, and mixes for both players after CD is an equilibrium whose nearby rest points have the eigenvalue pair Gamma(CD)(-1 +- i w/tau) and otherwise negative ones.
*   `mixed_minmax_folk_theorem_learning`: Answered no as posed by Fudenberg and Maskin (1986), Example 3: that common-payoff game satisfies the Setup's literal NEU and no subgame perfect equilibrium pays less than 1/4, while the minmax payoff is 0; it can be listed again with the NEU condition of Abreu, Dutta and Smith stated inline.
*   `time_average_folk_theorem`: Answered no as posed by the common-payoff game of Fudenberg and Maskin (1986), Example 3, which satisfies the Setup's literal NEU and whose pure equilibria all pay 1; for two players the bounded recall construction of Mailath and Olszewski, Theorem 3, which always returns to the target cycle, answers it yes.
