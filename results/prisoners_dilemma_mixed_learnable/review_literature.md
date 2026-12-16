# Reviewer's own literature search

Written before reading `evidence.md`, `sources.json`, the proof,
`review_refutation.md` or `domains/algorithmic_collusion/frontier.md`. Read up
to here: `claim.md`, the claim unit, the sealed Setup and the sealed challenge
file that the statement imports.

## Questions searched

1.  Follow-ups of [CCPW26] (citation lists of OpenAlex and Semantic Scholar,
    and web search): has anyone settled whether mixed equilibria of a repeated
    potential game can be learned?
2.  The same question for the repeated Prisoners' dilemma with one-period
    memory, under other names: memory-one strategies, Markov games, stochastic
    games, belief-free equilibria, logit or quantal response equilibrium,
    Boltzmann Q-learning, policy gradient, adaptive dynamics.
3.  Stability of mixed equilibria under smooth fictitious play, perturbed best
    response or logit dynamics, in one-shot and in stochastic games.

## What was found

Sources opened, with the part that matters:

*   **Á. Cartea, P. Chang, J. Penalva, H. Waldon**, GEB 157 (2026) 1-21, through
    the text of P. Chang's Oxford thesis (p. 45 there). It proves that pure
    regular equilibria have a positive probability of being learned, says that
    "this result does not say if mixed equilibria can be learned in a regular
    repeated potential game", conjectures that they cannot and leaves it open.
*   **J. Hofbauer, E. Hopkins**, GEB 52 (2005) 133-152 (read: Theorems 3.3,
    4.5, 4.6, 4.9). Two-player one-shot games. The eigenvalues of the perturbed
    best response dynamics at a perturbed mixed equilibrium are those of
    `QH/ε` minus one, and those of `QH` are square roots of the eigenvalues of
    a product `Q₁AQ₂B`. Rescaled partnership games: always a saddle. Rescaled
    zero-sum games: always all real parts negative. For `2 × 2` blocks the
    sign of the product of the two cross effects therefore decides. This is the
    standard argument that a claim like this one has to be compared with.
*   **Y. Geng, X. Chen, W. Barfuss, L. Liu, X. Wang, S. Tang, F. Fu**,
    "Exploration stabilizes learning dynamics and promotes cooperation in
    stochastic games", arXiv:2601.07142v2 (17 November 2026; read: abstract,
    Sections 1, 4.2, 4.3, 5). The closest work on *stochastic* games.
    Entropy-regularised actor-critic learning; its rest points are logit fixed
    points of the action values, as here. Theorem 1: without exploration no
    interior equilibrium is asymptotically stable. Proposition 1: with
    exploration rate `η` an interior equilibrium is exponentially stable if and
    only if the largest real part of the eigenvalues of the value-feedback
    Jacobian is below `η`. Two examples, by computation: a constant-sum
    two-state Matching Pennies, where a mixed equilibrium becomes stable, and a
    Prisoner's dilemma with two exogenous environment states, where the stable
    equilibria are a cooperative and a defective branch. It treats another
    learning rule, no repeated game with recall, no mixed equilibrium of the
    unperturbed Prisoner's dilemma and no limit of vanishing perturbation at
    one. It shows that a stable mixed equilibrium of a stochastic game under
    entropy-regularised learning is not new as a phenomenon, in a constant-sum
    game.
*   **U. Doraszelski, J. F. Escobar**, TE 5 (2010) 369-402 (read: Example 2).
    The same Prisoners' dilemma payoffs, with a regular symmetric mixed
    equilibrium of one-period memory: mix after `CC` with
    `√(g/(δ(1+g)))`, defect otherwise. Regular, strongly stable (in the sense
    of the payoffs) and purifiable. No learning dynamics.
*   **V. Bhaskar, G. J. Mailath, S. Morris**, RED 11 (2008) 515-528, through
    Cowles Discussion Paper 1571 (read: Theorem 1). A four-dimensional manifold
    of one-memory mixed equilibria of the repeated Prisoners' dilemma, for `δ`
    close to 1. So the game is not regular for such `δ`.
*   **G. Ashkenazi-Golan, D. Mergoni Cecchelli, E. Plumb, C. Possnig**,
    arXiv:2411.12725 (read: Section 6). Strategies in which a player is
    indifferent "are not natural candidates for learning algorithms". Local
    convergence to strict equilibria only.
*   **C. Possnig**, "Reinforcement Learning and Collusion", version of 2024
    (read: Theorems 1 and 2). Actor-critic learning: asymptotically stable rest
    points are learned with positive probability, linearly unstable ones are
    not. It concerns deterministic policies with exploration noise.
*   **A. Giannou, K. Lotidis, P. Mertikopoulos, E.-V. Vlatakis-Gkaragkounis**,
    arXiv:2210.08857, and **R. Zhang, Z. Ren, N. Li**, arXiv:2106.00198:
    policy gradient in stochastic games. Local convergence to second-order
    stationary and to strict equilibria; fully mixed equilibria of Markov
    potential games are saddles.
*   **J. M. Meylahn, M. Schäfer**, arXiv:2607.13607; **J. M. Meylahn, L.
    Janssen**, arXiv:2107.13995; **Y. Usui, M. Ueda**, arXiv:2101.11861;
    **H. Liu, Z. Xu, W. Zhao**, arXiv:2612.18408 (abstract): Q-learning in the
    repeated Prisoners' dilemma with one-period memory. Pure strategy profiles
    only.
*   **H. Wang, M. Wu**, arXiv:2610.36306, cites [CCPW26]: stochastic
    stability with belief testing; nothing on mixed equilibria.
*   **Y. Heller**, JET 168 (2017) 261-286 (abstract): belief-free equilibria are
    not evolutionarily stable. Evolutionary stability, not learning.
*   **P. Dutta, P. Siconolfi**, IJET 6 (2010) 167-187: abstract only. It
    characterises the totally mixed equilibria with one-period memory. The
    profile of this claim is not totally mixed.

Of the works that cite [CCPW26] in Semantic Scholar's list, none addresses its
question on mixed equilibria, apart from a preprint of this project.

## Assessment before reading the Researcher's material

*   No source found contains the claim: a mixed equilibrium of the repeated
    Prisoners' dilemma that is stable under smooth fictitious play or (SBRD).
    Two sources express the opposite expectation.
*   Baseline to compare with: the project's own sealed
    `mixed_equilibria_unstable_refutation`, a single numerical game. It already
    answers the conjecture of [CCPW26]; what remains new is linear stability
    (not only the absence of instability), the source's own game, and a range
    of parameters. After it, the question left is not one that the literature
    poses in this form; it is posed by the project's survey.
*   Standard argument to test: given the equilibrium, stability in the limit
    reduces to the sign of the product of two cross effects in the one state
    where both players mix (Hofbauer and Hopkins' Lemma 4.4), plus a trace term
    that must not spoil it. What that argument does not give is the equilibrium,
    the sign there, and the control of the trace as `τ → 0`.
