# Literature search of the Reviewer: `pure_equilibria_sbrd_stable`

Written after reading only `claim.md`, the claim unit and the sealed Setup, and before reading the evidence, the
earlier review, the response, the refutation report, the source records, the proof or
`domains/algorithmic_collusion/frontier.md`. It replaces the search of the earlier round. Date: 2026-12-16.

## What was searched

Web searches (standard and extended) for: the source and its follow-ups; strict equilibria under logit or
smoothed best-response dynamics; smooth fictitious play in repeated and stochastic games; entropy-regularised
Markov games near strict equilibria; Markov quantal response equilibrium and its limit; learning and collusion with
finite recall; regular and strict Markov perfect equilibria; the mixed equilibria of the repeated Prisoners'
dilemma. Texts were opened where a hit could contain part 2, or is cited by `claim.md`.

## The source

Á. Cartea, P. Chang, J. Penalva, H. Waldon, GEB 157 (2026) 1-21, doi 10.1016/j.geb.2025.11.012 (read: Sections
4.2 to 5.1, Appendix A.2 and A.3).

*   Lemma 8: for small `τ` a rest point of (SBRD) near every **regular equilibrium**. No potential, and only the
    regularity of that equilibrium, is used.
*   Lemma 10: at a rest point near a pure equilibrium "of the regular unperturbed game" the Jacobian of
    `B̃(θ) - θ` tends to `-Id`, so by Gershgorin its eigenvalues have negative real parts. The proof uses Lemma 8 and
    strictness (condition C5), not the regularity of the other equilibria and not a potential.
*   Proposition 2.2: rest points are `ε`-SPE of the unperturbed game for small `τ`.
*   Proof of Theorem 3 and footnote 23: the passage to (SBRD) with the weights `Γ` goes through Proposition 1
    (Lyapunov function, potential game). "Isolated" comes from Corollary 4 (regular game).
*   Not in the source: a neighbourhood that does not shrink with `τ`, a rate, or a stability statement for (SBRD)
    without a potential.

## Closest results found

| Result | What it has | What it lacks against part 2 |
|---|---|---|
| The source, Lemmas 8 and 10 | existence, closeness, eigenvalues without `Γ`, in the same model | `Γ`, the fixed ball, the rate |
| Cianfanelli and Como, arXiv:2307.03507v2, Theorem 1 and Lemma 3 (read) | every strict equilibrium of a population game is the limit of a curve of asymptotically stable logit equilibria; the logit map sends a fixed neighbourhood into itself and its derivative vanishes as the noise does | one-shot, payoffs independent of the noise, no state weights |
| A. Satpathy, *Coarse Learning in Markov Decision Problems*, arXiv:2612.17088v1 (10 Dec 2026), Theorem 2 (read: introduction, Section 3.2) | logit choice with discounted continuation in a finite MDP; a fixed neighbourhood `U` of a strict equilibrium valuation contains, for every large sensitivity, exactly one smooth equilibrium, and it is locally exponentially stable for the learning ODE | one decision maker; the state variable is a vector of valuations, not a strategy profile; no entropy in the continuation values |
| Ashkenazi-Golan, Mergoni Cecchelli, Plumb, Possnig, arXiv:2411.12725v3, Theorems 4.1, 5.2 (read) | local convergence with high probability to strict finite-recall SPE in general repeated games, for the stochastic process | Q-learning and `q`-replicator, not logit fictitious play |
| Giannou et al., arXiv:2210.08857, Theorem 3 (read) | local convergence with high probability to deterministic Nash policies of stochastic games | lazy policy gradient |
| R. Zhang, Z. Ren, N. Li, arXiv:2106.00198v5, Theorem 2 (read) | strict Nash equilibria of discounted stochastic games attract gradient play from an **explicit** radius in finitely many steps | gradient play, no noise parameter |
| C. Possnig, working paper (20 Mar 2026), Theorem 1 (read) | positive probability of convergence to asymptotically stable rest points of the limiting ODE of actor-critic learners, with diagonal weights | stability is a hypothesis there |
| L. Baudin, R. Laraki, arXiv:2207.03109, Theorems 3.1, 3.2 (read: Section 3) | smooth fictitious play with logit in ergodic discounted stochastic games, global convergence | identical-interest and zero-sum only; nothing local about strict equilibria |
| H. Wang, M. Wu, arXiv:2610.36306v1 (26 Oct 2026) (read: introduction, results list) | entropy-regularised best responses in repeated games with bounded public recall | selection by hypothesis testing and exploration (stochastic stability), no mean dynamics, no sinks |
| J. Hofbauer, *Selection* 1 (2000) 81-88 (read) | smoothed best-response dynamics, interior ESS and potential games | one-shot; does not state the strict case |
| J. Meylahn, M. Schäfer, arXiv:2607.13607 (read: introduction) | stability in the repeated Prisoners' dilemma with recall 1 | `ε`-greedy Q-learning, numerical boundary |

## Parts 1 and 4

*   Doraszelski and Escobar, TE 5 (2010), Proposition 1 (read): "Every strict equilibrium is regular. Every regular
    equilibrium is quasistrict." For a pure profile this is part 1.
*   Bhaskar, Mailath, Morris, Theorem 1 (read in Cowles discussion paper 1571): a manifold of mixed equilibria with
    one-period memory. With `ℓ = g` its conditions (9), (10) can be met whenever `g(1-δ)/δ < 1`, that is for every
    `δ > g/(1+g)`; so non-regularity in part 4 follows from it on the whole range.

## Baseline for the grade

The strongest baseline is the source's own Lemmas 8 and 10 together with the one-shot theorem of Cianfanelli and
Como. From them, two elementary steps lead to part 2:

1.  positive row weights keep a strictly row-dominant matrix with negative diagonal stable (so footnote 23 needs no
    Lyapunov function, and Lemmas 8 and 10 need only the regularity of `θ`);
2.  a bound that is uniform on a fixed ball. Payoff differences are bounded away from 0 there, so the logit factor
    `exp(-α/τ)/τ` beats every Lipschitz constant. The one new obstacle is the entropy of future play, whose derivative
    is unbounded at the boundary. A secant bound handles it: `|x ln x - y ln y| <= (1 + ln(1/y)) |x - y|`, up to a
    constant, with only `y` (the rest point, `y >= exp(-C/τ)`) bounded below.

No text found contains the result. Both steps are short, and the second is the part that goes beyond the
literature.
