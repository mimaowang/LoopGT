# Reviewer's literature search: markov_potential_characterisation

Written before reading `evidence.md`, `summary.md`, `sources.json`,
`result.json`, the proof, or `domains/algorithmic_collusion/frontier.md`. Only
`claim.md`, the claim unit (its JSON and `Claims/MarkovPotentialCharacterisation.lean`)
and the sealed Setup were read before this search.

## Question searched

When is a stochastic game whose state is the last `m` action profiles (a
repeated game with bounded recall, deterministic sliding-window transitions)
and whose stage game is an exact potential game a Markov potential game (MPG)
in the policy-space sense of Leonardos et al. (Definition 2)? Is there a known
necessary condition, a characterisation in terms of stage payoffs, or a known
counterexample to "repeated potential game with bounded recall is an MPG"
([CCPW26], Lemma 1)?

Searches (web, December 2026): "necessary and sufficient conditions Markov
potential game", "Markov potential game identical interest necessary
condition action-dependent transitions", "repeated game bounded memory
potential game Markov potential game counterexample", "Markov potential game
repeated game memory strategies prisoner's dilemma", and the title of [CCPW26]
with "erratum / corrigendum / comment". Texts read (through arXiv HTML, by
fetch): the five below in part; the others only through search snippets.

## What I found

1.  **Leonardos, Overman, Panageas, Piliouras, arXiv:2106.01969**, "Global
    Convergence of Multi-Agent Policy Gradient in Markov Potential Games".
    Read in part (HTML v4). Definition 2 is the MPG definition the Setup uses
    (state-wise `Φ_s` on policies, unilateral deviations). Proposition 3.2:
    sufficient conditions C1 (agent-independent transitions) and C2 (dummy
    terms whose discounted sum has policy gradient constant), and Remark 3,
    item 2: C2 holds trivially when the dummy terms are constants (team Markov
    games). Examples 1 and 2: games potential in every state that are not
    (exact) MPGs; Example 1 has deterministic XOR transitions on two states.
    Only sufficient conditions on stage payoffs; no necessity.
2.  **Zhang, Ren, Li, arXiv:2106.00198**, "Gradient play in stochastic games:
    stationary points, convergence, and sample complexity". Read in part
    (HTML v5). Lemma 6: in an MPG every finite closed path of unilateral
    deviations has zero total value change, "a direct generalization of
    Theorem 2.8 in [Monderer–Shapley]". Lemma 7: per-state potential plus
    action-independent transitions gives an MPG. Proposition 2 with Game 1: a
    two-state stochastic Prisoners' dilemma whose state is a noisy indicator
    of mutual cooperation in the last period, state-independent potential
    rewards, not an MPG (closed 4-path with positive integral, at `ε = 0`).
    This is the closest single counterexample: with `ε = 0` its state is a
    coarsening of the 1-recall state, and it shows the phenomenon of the claim
    for one PD. The sentence "identifying sufficient and necessary conditions
    and broadening the applications of MPG are important furture directions"
    is in the opening paragraph of Section 4 of v5 (not in Appendix A).
3.  **Mguni et al., arXiv:2103.09284** (ICML 2021), "Learning in Nonzero-Sum
    Stochastic Games with Potentials". Read in part (HTML of the supplement).
    Proposition 4 (Appendix H.2) asserts a function `B` with
    `E_{s~P}[v_i^π(s) - v_i^{π'}(s)] = E_{s~P}[B^π(s) - B^{π'}(s)]`, under the
    paper's standing "state transitivity" assumption. This is the proposition
    that [CCPW26]'s proof of Lemma 1 relies on, per `claim.md`. Its
    conclusion is an equality in expectation over states, under an assumption
    (state transitivity) that a sliding-window repeated PD does not obviously
    satisfy; it is not the state-wise MPG property.
4.  **Fardno, Zahedi, arXiv:2405.08206** (2024), "Beyond Theorems: A
    Counterexample to Potential Markov Game Criteria". Read (HTML v1). A
    counterexample to Theorem 1 of Mguni et al. (2021): a continuous-state game,
    potential at each state with a dummy term, state-transitive, in which the
    dual-MDP policy is not a Nash equilibrium. It shows that the Mguni et al.
    route is unreliable in general, but says nothing about repeated games,
    bounded recall, or a characterisation.
5.  **Guo, Zhang, arXiv:2310.02259** (2023/24), "Towards An Analytical
    Framework for Dynamic Potential Games". Read in part (HTML v3). Theorem 2.2:
    a game is an MPG iff each value function splits as a common potential plus
    a term depending only on the others' policies (a value-level
    characterisation, continuous time). Abstract: under a rank condition on
    control coefficients, a linear-quadratic game is an MPG iff all players
    have identical cost functions. Remark 2.1: "few known examples of MPGs
    beyond the team Markov game". This is the closest *analogue* of the claim's
    necessity direction ("MPG only for identical interests"), but in a
    different model (continuous-time LQ diffusions), not for finite repeated
    games with recall. Its LQ theorem (Proposition 4.8) I read only through a
    summary.
6.  **Guo, Li, Maheshwari, Sastry, Wu, arXiv:2305.12553**, "Markov α-Potential
    Games". Read in part (main text). Every finite Markov game is an
    α-potential game; MPG is `α = 0`. No characterisation of `α = 0` in terms
    of stage payoffs; it names state-independent transitions and identical
    payoffs as the known special cases.
7.  Others seen through snippets only: Macua, Zazo, Zazo, arXiv:1802.00899
    (closed-loop MPGs with parametric policies; states conditions on rewards
    it calls necessary and sufficient, in a continuous, state-dependent-
    potential framework different from the Setup's); arXiv:2611.15482 (Markov
    population potential games: "a Markov game is not necessarily a potential
    game even if each stage is"); Ueda arXiv:2109.03447 and Duersch et al. (TFT
    unbeatable iff the stage game is a potential game; unrelated notion).
8.  [CCPW26] itself (GEB 157, 2026, doi:10.1016/j.geb.2025.11.012): paywalled,
    not read. No erratum, corrigendum or comment found. P. Chang's DPhil
    thesis (Oxford 2025, ORA) holds the same material; its text was not read.

## Baseline, by this search

*   Sufficiency of `m = 0` (one state, i.e. action-independent transitions):
    Leonardos et al. Proposition 3.2 C1; Zhang–Ren–Li Lemma 7.
*   Sufficiency of identical interests up to constants: Leonardos et al.
    Remark 3 item 2 (team games and constant dummy terms).
*   Sufficiency of `δ = 0`: immediate (the value is the expected stage payoff).
*   Necessity: no characterisation in terms of stage payoffs for finite
    stochastic games found. Known: single counterexamples (Zhang–Ren–Li Game 1,
    a noisy-state stochastic PD; Leonardos et al. Examples 1, 2), the general
    closed-path test (Zhang–Ren–Li Lemma 6), and an "MPG iff identical costs"
    theorem in the LQ continuous-time setting (Guo–Zhang). The stated "open"
    status in Zhang–Ren–Li Section 4 supports that the general question is
    open.
*   Lemma 1 of [CCPW26]: I found no published refutation. Its cited support,
    Mguni et al. Proposition 4, is an in-expectation statement under state
    transitivity; Fardno–Zahedi refute a theorem of the same paper.

So the search finds nothing that gives the necessity direction of part 1 for
the sliding-window state, nor the refutation of [CCPW26] Lemma 1 at the PD of
its Appendix B. The closest results are Zhang–Ren–Li Game 1 (one PD instance in
a related but different state structure) and Guo–Zhang's LQ "iff identical
costs".
