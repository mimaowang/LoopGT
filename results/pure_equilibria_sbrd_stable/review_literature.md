# Independent literature search: `pure_equilibria_sbrd_stable`

Written by the Reviewer after reading only `claim.md`, the claim's JSON and its statement file, and
before opening the evidence, the proof, the refutation report or `frontier.md`. Searches of
2026-12-16 (web and arXiv); "read" says how far each text was read.

## The question searched

Is it known that near a strict (= regular and pure) stationary equilibrium of a repeated or
stochastic game the logit / smooth-fictitious-play ODE with state weights has, for small noise, one
rest point, that it is linearly and exponentially stable, and that its basin contains a ball whose
size does not shrink with the noise?

Searched under these names: smooth fictitious play with finite recall; state-dependent smoothed best
response; logit dynamics near strict equilibria; perturbed best response; Markov (logit) quantal
response equilibrium near strict Markov perfect equilibria; entropy-regularised Markov games near
deterministic policies; stochastic games and best-response dynamics; asynchronous stochastic
approximation with max-norm contractions; learning and algorithmic collusion, 2022 to 2026.

## The closest results

1.  **Cartea, Chang, Penalva, Waldon, GEB 157 (2026) 1-21** (read: Sections 3 to 5, Appendices A
    and B). Lemma 8: near every *regular equilibrium* there is a rest point for small `τ`. Lemma 10:
    at a rest point near a pure equilibrium the Jacobian of `B̃ - θ` tends to `-Id`, so by Gershgorin
    its eigenvalues have negative real parts. Lemma 10 assumes a regular game, but its proof uses
    only the one equilibrium. Footnote 23 carries this to (SBRD) by Proposition 1, the Lyapunov
    function of a Markov potential game, and "see for example Borkar, 2008, pp. 85-86". The proof of
    Theorem 3 says that the rest point is "isolated and asymptotically stable". No radius, no
    uniqueness in a ball that is uniform in `τ`, no rate.
2.  **Cianfanelli and Como, arXiv:2307.03507v2** (read: Section III, Lemma 3 and Theorem 1). One-shot
    population games with differentiable rewards independent of the noise: each strict equilibrium
    is the limit of asymptotically stable logit equilibria. Lemma 3 shows more than the theorem
    says: the logit map, extended by the constant `x*` at noise zero, is continuously differentiable
    on a fixed neighbourhood of `x*`, and maps that neighbourhood into itself for all small noise.
    That gives a uniform contraction, so for one-shot games uniqueness and a basin of fixed size are
    a short step from the published proof. This is the template for the claim's part 2.
3.  **Ashkenazi-Golan, Mergoni Cecchelli, Plumb, Possnig, arXiv:2411.12725v3** (read: Sections 3 to
    5). Theorems 4.1 and 5.2: Q-learning and q-replicator dynamics converge locally, with high
    probability, to (essentially) strict subgame perfect equilibria of finite recall, in general
    repeated games, without a potential. Other learning rules; a stronger kind of conclusion, since
    it is about the stochastic process.
4.  **Giannou, Lotidis, Mertikopoulos, Vlatakis-Gkaragkounis, NeurIPS 2022, arXiv:2210.08857** (read:
    Section 4). Theorem 3: lazy policy gradient converges to deterministic Nash policies in generic
    stochastic games, locally and with high probability. No entropy and no logit.
5.  **Doraszelski and Escobar, TE 5 (2010) 369-402** (read: Section 5.1). Proposition 1: strict implies
    regular, regular implies quasistrict. For a pure profile this is the claim's part 1.
6.  **Possnig, Reinforcement Learning and Collusion** (Waterloo working paper; statements read).
    Proposition 1 and Corollary 1: for an actor-critic rule, asymptotically stable rest points of a
    (smoothed) best-response ODE attract the rule with positive probability. Continuous actions;
    stability is a hypothesis there, checked in examples, and not derived from strictness.
7.  **Baudin and Laraki, arXiv:2207.03109** (statements read). Smooth fictitious play in stochastic games:
    global convergence for identical-interest and zero-sum games only. Nothing local at strict
    equilibria.
8.  **"How Learning Selects Equilibria and When It Leads to Collusion", arXiv:2610.36306** (scanned). Bounded
    recall, entropy-regularised best responses to stationary beliefs, and it cites item 1. Beliefs
    live on a finite grid and selection is by stochastic stability; no ODE and no local stability of
    a strict equilibrium under (SBRD).
9.  **Meylahn and Schäfer, arXiv:2607.13607** (scanned). Epsilon-greedy Q-learning in the repeated Prisoners'
    dilemma with one-period memory. Another rule.
10. **Eibelshäuser and Poensgen, VfS 2019** (abstract only). Logit Markov quantal response equilibria exist
    and their limit points are Markov perfect equilibria. Statics only, no dynamics.
11. **Alós-Ferrer and Netzer, logit-response and strict equilibria** (abstract and introduction read). A
    discrete stochastic revision process in normal-form games; another object.
12. **Benaïm and Hirsch, GEB 29 (1999) 36-72; Benaïm 1999 (Séminaire XXXIII)**. The one-shot route from
    an attractor of the ODE to positive probability of convergence of the process.

No source found states the claim's part 2 for (SBRD) or for another logit ODE in repeated or
stochastic games.

## Does a standard argument give it?

*   **Existence and linear stability: nearly.** Item 1 has both for `B̃ - θ`. At a rest point the
    derivative of `Γ(s)(B̃ - θ)` is the derivative of `B̃ - θ` with its rows multiplied by
    `Γ(s) > 0`. Positive row weights preserve strict row diagonal dominance with negative diagonal,
    so Gershgorin gives stability at once. Neither Proposition 1 nor a potential is needed. This is
    the known argument of asynchronous schemes for max-norm contractions.
*   **Unique rest point and a basin of fixed size: by a short argument of known type, with one real
    obstacle.** At a strict profile the action gaps are bounded below on a fixed ball for small `τ`,
    so `B̃(τ; ·)` sends the whole ball to within `exp(-c/τ)` of the profile. The obstacle is the
    entropy in the action values, whose derivative is unbounded at the boundary of the simplex, so
    that the uniform `C¹` extension of item 2, Lemma 3 is not available. It is overcome because the
    values of `B̃` have entries at least `exp(-C/τ)`, so that `τ log` stays bounded along them.
*   Hence the increment over the strongest baseline is: the weights, the uniform radius, uniqueness in
    the ball and the exponential bound, for a dynamic whose payoffs contain the entropy; and a
    hypothesis on one equilibrium instead of on the whole game.

## Baseline for the grade

Item 1, Lemmas 8 and 10, together with the row-scaling remark, for part 2 without the uniform ball;
item 2, Lemma 3 and Theorem 1, for the uniform ball in one-shot games; item 5 for part 1.
