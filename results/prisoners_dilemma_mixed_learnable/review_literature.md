# Reviewer's literature search: `prisoners_dilemma_mixed_learnable`

Written 2026-12-16, after reading only `claim.md`, the claim unit and the
rubric, and before the evidence, the proofs, the refutation report, the
earlier review and `domains/algorithmic_collusion/frontier.md`.

## What I looked for

The mathematical statement, under several names: a mixed (not pure)
stationary equilibrium of a repeated game or stochastic game, with one-period
memory, whose nearby rest points are linearly stable under logit (smoothed)
best-response dynamics, for small noise; in particular in the repeated
Prisoners' dilemma. Queries (web search, and OpenAlex by keyword): smooth
fictitious play and one-period memory; logit or smoothed best-response
dynamics in stochastic games; Boltzmann Q-learning, actor-critic, replicator
and gradient learning with memory-one strategies; best-response dynamics in
general-sum stochastic games; purification and regularity of one-memory mixed
equilibria; learning mixed equilibria; the works that OpenAlex lists as citing
the source paper (19 returned).

## What I found

| Source | How read | What it has | Against the claim |
|---|---|---|---|
| Cartea, Chang, Penalva, Waldon, GEB 157 (2026) 1-21, doi 10.1016/j.geb.2025.11.012 | Chapter 4 of Chang's Oxford thesis (2025), which is the same text with other theorem numbers; not the journal version | Theorem 5 there: rest points near *pure* equilibria are learned. Then: "this result does not say if mixed equilibria can be learned in a regular repeated potential game. We conjecture that mixed equilibria cannot be learned ... remains an open question beyond the scope of this paper." | The question is about *regular games*. A stable mixed equilibrium in a game that is not shown to be regular is evidence against the intuition, not an answer. |
| Hofbauer and Hopkins, GEB 52 (2005) 133-152, doi 10.1016/j.geb.2004.06.006 | authors' version, relevant theorems | Theorem 4.5: stable for rescaled zero-sum games. Theorems 4.6 and 4.9: mixed equilibria of rescaled partnership games are unstable under logit dynamics for small noise | One-shot. The sign of the product of the two cross effects decides a 2x2 block; the same linear algebra applies to one state of a repeated game once continuation values are differentiated. |
| Doraszelski and Escobar, TE 5 (2010) 369-402, doi 10.3982/TE632 | journal version, Example 2 | A regular mixed equilibrium of the repeated PD with the same payoffs, mixing while nobody has defected | Existence and regularity of a mixed equilibrium in this game are not new. No learning. |
| Bhaskar, Mailath, Morris, RED 11 (2008) 515-528 | Cowles discussion paper 1571, Theorems 1 and 2 | A four-dimensional manifold of completely mixed one-memory equilibria, for `δ` close to 1; not purifiable with one-period memory | So the one-memory game is not regular for patient players. No learning. |
| Geng et al., arXiv:2601.07142 | Sections 4 and 5 | Without exploration, no asymptotically stable interior equilibrium; with exploration `η`, the Jacobian is shifted by `-η`, and a constant-sum two-state Matching Pennies converges to a mixed equilibrium | Closest dynamic result: a stable mixed equilibrium in a stochastic game, at fixed exploration, for actor-critic learning, zero-sum, by computation. Not for small noise, not a PD. |
| Ashkenazi-Golan, Mergoni Cecchelli, Plumb, Possnig, arXiv:2411.12725v3 | Section 6 | Strict equilibria are learned; equilibria with indifference "are not natural candidates for learning algorithms" | A remark, against which the claim is a counterexample in spirit, for another rule. |
| So and Ma, arXiv:2510.14907v2 | introduction and main results | For *normal-form* games: uniformly stable mixed equilibria can be approached by smoothed best-response dynamics, and must be weakly Pareto optimal up to strategic equivalence | Normal form only. General-sum mixed equilibria can be stable, so stability of some mixed equilibrium is not surprising by itself. Not cited by the claim; background, not a baseline. |
| Wang and Wu, arXiv:2610.36306 | model and introduction | Equilibrium selection by hypothesis testing in Markov games with bounded recall | Another learning process; selection of pure profiles. |
| Meylahn and Schaefer, arXiv:2607.13607; Meylahn and Janssen, arXiv:2107.13995 | first: in part; second: abstract | Q-learning with memory one in the repeated PD; pure profiles (AD, grim, WSLS) | No mixed equilibrium. |
| Zhang, Ren, Li, arXiv:2106.00198v5 | abstract and statement list only | Gradient play in stochastic games; strict equilibria are locally stable | Another rule; Markov potential games. |
| Menshikov et al., PLoS ONE 12(11) (2017) e0180754 | abstract, word search | A totally mixed equilibrium in memory-one strategies of the iterated PD | Existence only; no dynamics. |
| Leslie, Perkins, Xu, JET 189 (2020); Baudin and Laraki (2022) | abstract, title | Best-response dynamics in zero-sum and identical-interest stochastic games | Not general sum; no local stability of mixed equilibria that I could see. |
| Ellison and Fudenberg, JET 90 (2000) | abstract | Local stability of mixed equilibria under smoothed fictitious play, 2x2 and 3x3 | One-shot. Full text not reached. |
| Dutta and Siconolfi, IJET 6 (2010) 167-187, doi 10.1111/j.1742-7363.2009.00128.x | abstract | Characterises totally mixed one-memory equilibria | Existence, not learning. The equilibrium here is not totally mixed. Full text not reached. |

None of the works that cite the source studies mixed equilibria, by title.

## Baseline that I take into the review

1.  Outside the project: no result on the stability of a mixed equilibrium of
    a repeated game under smooth fictitious play or (SBRD). The nearest is
    Geng et al. (a stable mixed equilibrium of a constant-sum stochastic game,
    with fixed exploration), and for the mechanism Hofbauer and Hopkins.
2.  Inside the project, by the claim's own account: the sealed
    `mixed_equilibria_unstable_refutation`, which already breaks the
    conjecture as stated with rest points that are not linearly unstable, and
    the survey review's sketch of exactly this equilibrium.

So the result looks new. What has to be decided is its size: it answers no
question that the literature poses, since the question of the source is about
regular games, and it treats one family of off-path mixing in one game.
