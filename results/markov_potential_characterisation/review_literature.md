# Reviewer's literature search: `markov_potential_characterisation`

Written before reading `evidence.md`, the proofs, the earlier review,
`response.md`, `summary.md`, `sources.json` or `domains/algorithmic_collusion/frontier.md`.
I had read only `claim.md` and the claim unit (the JSON and the statement file).

## Question

For a repeated game with an exact potential stage game, a common discount factor `δ` and
stationary `m`-recall strategies (state = last `m` action profiles), when is the game a Markov
potential game (MPG) in the sense of Leonardos et al. / [CCPW26] Definition 2, i.e. an equality
of value differences in **every** state? Is a necessary-and-sufficient condition known, and is
the failure of [CCPW26] Lemma 1 known?

## Searches run (2026-12-12)

1.  "Markov potential game characterization necessary and sufficient condition repeated game
    bounded recall" (extended).
2.  "potential games are not Markov potential games" stochastic game counterexample.
3.  Cartea Chang Penalva Waldon, Lemma 1, Markov potential.
4.  "Markov potential game only if identical interests team game necessary condition finite
    stochastic game recall memory state" (extended).
5.  "repeated potential game" "Markov potential game" memory strategies, smooth fictitious play.
6.  Citations of "Algorithmic collusion and a folk theorem from learning with bounded rationality".

## What I found

*   **Source.** Á. Cartea, P. Chang, J. Penalva, H. Waldon, *Algorithmic collusion and a folk
    theorem from learning with bounded rationality*, Games and Economic Behavior 157 (2026)
    1-21, doi:10.1016/j.geb.2025.11.012 (paywalled; the RePEc and OpenAlex records confirm the
    bibliographic data). P. Chang's Oxford DPhil thesis (2025, ORA) has the same framework in
    Chapter 4. I found no paper that cites the source and discusses its Lemma 1.
*   **Leonardos, Overman, Panageas, Piliouras**, arXiv:2106.01969, *Global Convergence of
    Multi-Agent Policy Gradient in Markov Potential Games* (read in the HTML of v4). Definition
    of MPG: equality of value differences for every agent, every state and all policies.
    Proposition 3.2: if every state is a potential game, then C1 (transitions independent of
    actions) or C2 (dummy terms whose discounted effect has constant gradient) gives an MPG.
    Remark 3, item 2: C2 holds "trivially" when the dummy term depends neither on the state nor
    on the other agents' actions (so identical interests up to constants). Examples 1 and 2:
    games potential at every state that are not MPGs. No necessary condition found beyond the
    existence of a deterministic Nash policy (Theorem 3.1). So the "if" direction of the claim
    for `m = 0` and for identical interests up to constants is in this paper.
*   **Zhang, Ren, Li**, arXiv:2106.00198 v5, *Gradient play in stochastic games: stationary
    points, convergence, and sample complexity* (read in the HTML of v5). Definition 3 (MPG,
    slightly stronger than Leonardos et al.), followed by: "identifying sufficient and necessary
    conditions and broadening the applications of MPG are important furture directions." Game 1
    (Section 5.1, Table 2): a two-state multi-stage Prisoners' dilemma whose state is a noisy
    indicator of mutual cooperation in the last round; rewards (-1,-1), (-3,0), (0,-3), (-2,-2).
    Appendix A: Lemma 6 (closed-path test: `I(τ) = 0` for every finite closed path in an MPG,
    a generalisation of Monderer-Shapley Theorem 2.8); Proposition 2 (state-wise potential,
    cross-state potential, or state-independent potential rewards do not imply MPG), proved on
    Game 1 with `ε = 0`, `s0 = 1` and a four-step closed path of the policies Defect, Coop and
    Always_coop; the positivity of each step is asserted, not computed. Lemma 7: state-wise
    potential plus action-independent transitions gives an MPG.
    This is the closest finite-game baseline: with `ε = 0` the state of Game 1 is a function
    of the last profile, so its policies are 1-recall strategies, and its reward table is the
    [CCPW26] Prisoners' dilemma at gain 1 shifted by a constant. So the failure of Lemma 1 at
    `g = 1`, `m = 1` is essentially in Zhang-Ren-Li (if the lifted cycle sum is nonzero for all
    `δ`, which needs checking; they fix `γ = 0.95` in the experiments only).
*   **Fardno, Zahedi**, arXiv:2405.08206, *Beyond Theorems: A Counterexample to Potential Markov
    Game Criteria*: counterexample to Theorem 1 of Mguni et al. (continuous states and actions).
    Relevant only because [CCPW26] Lemma 1's proof cites Mguni et al.
*   **Guo, Zhang**, arXiv:2310.02259, *Towards an analytical framework for dynamic potential
    games*: a necessary and sufficient condition for linear-quadratic MPGs (identical costs under
    a rank condition). Another model; it shows the "MPG iff team game" phenomenon in a
    different class, and is the closest *necessity* result I found.
*   arXiv:2305.13476, *On linear quadratic potential games* (search snippet only; authors not
    checked): in LQ games a potential stage cost is neither necessary nor sufficient for
    a dynamic potential game. Another model.
*   Other hits (Markov population potential games arXiv:2611.15482, MPG construction
    arXiv:2503.22867, policy-gradient papers) give sufficient conditions only.

## Strongest baseline by my search

*   Sufficiency of all three cases (`m = 0`, `δ = 0`, identical interests up to constants):
    known (Leonardos et al. Prop. 3.2 / Remark 3; Zhang-Ren-Li Lemma 7) or immediate (`δ = 0`).
*   Failure of state-wise potential for the Prisoners' dilemma with a "last round" state:
    Zhang-Ren-Li Proposition 2 / Game 1, essentially the `g = 1`, `m = 1` instance.
*   Necessity for every finite exact-potential stage game with sliding-window recall: not found.
    No source states it, and Zhang-Ren-Li list necessary conditions as open in general.
    The necessity direction of part 1 is the only part I could not find; whether it is a
    standard argument depends on how much work the general cycle takes (to judge after reading
    the proof).
