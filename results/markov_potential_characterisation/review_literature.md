# Literature search of the Reviewer (round after `response.md`)

I wrote this before reading anything in `results/markov_potential_characterisation/`
except `claim.md`, the claim unit (its JSON file and `Claims/MarkovPotentialCharacterisation.lean`)
and the sealed Setup. I did not read `domains/algorithmic_collusion/frontier.md`.

## The question, in my words

The stage game of a repeated game has an exact potential. The state is the window of the last `m`
action profiles, and strategies are stationary `m`-recall strategies. When is the unperturbed
repeated game a Markov potential game (MPG) in the sense of [CCPW26], Definition 2? That is the
same sense as Leonardos et al. and Zhang, Ren and Li: a state-wise potential whose unilateral
differences equal the value differences, at every state. The claim says this holds iff `m = 0`, or
`δ = 0`, or identical interests up to constants hold.

## Searches

Web searches (all 2026-12-12) on: "Markov potential game" with necessary and sufficient
conditions; MPG characterisation; stage potential game but not an MPG; repeated potential
game with bounded recall and MPG; Cartea Chang Penalva Waldon Lemma 1 corrigendum; "Stochastic
Potential Games"; MPG with memory/recall/last action profile and identical interests.

## What I found

*   **[CCPW26]**: Á. Cartea, P. Chang, J. Penalva, H. Waldon, *Algorithmic collusion and a
    folk theorem from learning with bounded rationality*, GEB 157 (2026) 1–21,
    doi:10.1016/j.geb.2025.11.012 (IDEAS and OpenAlex listings seen; full text not opened in
    this round). I found no corrigendum or erratum. The SSRN working paper 4293831 (2022) is an
    earlier version. P. Chang's Oxford DPhil thesis (ORA, uuid c8a7e461-…) has the same
    bounded-memory folk theorem. I did not open it in this round.
*   **Mguni et al., arXiv:2103.09284 (ICML 2021)**, *Learning in nonzero-sum stochastic games with
    potentials*: the source of the "stage potential implies MPG" route in its Proposition 4. It
    supersedes D. Mguni, arXiv:2005.13527, *Stochastic Potential Games*, which was **withdrawn**
    (abstract page: "superseded by arXiv:2103.09284"). That paper gives no
    necessary-and-sufficient condition in its abstract.
*   **Fardno and Zahedi, arXiv:2405.08206 (2024)**, *Beyond theorems: a counterexample to
    potential Markov game criteria*: a counterexample to Theorem 1 of Mguni et al., which rests on
    the stage-potential criterion.
*   **Leonardos, Overman, Panageas, Piliouras, arXiv:2106.01969 (ICLR 2022)**: they define MPGs and
    give sufficient conditions (Prop. 3.2: C1 action-independent transitions, C2 conditions on dummy
    terms). They also give examples in which every state game is potential but the game is no MPG.
    They have no necessity result for a given state structure.
*   **Zhang, Ren, Li, arXiv:2106.00198**, *Gradient play in stochastic games*: Lemma 6, a
    cycle/path-integral necessary condition; Proposition 2 and Game 1, a two-state stochastic
    Prisoners' dilemma that is a stage potential game but no MPG. They name necessary and
    sufficient conditions as an open direction.
*   **Guo, Li, Maheshwari, Sastry, Wu, arXiv:2305.12553 (v7, 2025)**, *Markov α-potential games*:
    "the difficulty of certifying games as MPGs ... except in special cases (e.g., state-independent
    transitions or identical payoffs)". It has no necessity theorem.
*   **Guo and Zhang, arXiv:2310.02259**: in continuous-time LQ games with full-row-rank control
    coefficients, the game is an MPG iff the cost coefficients are identical. This is a necessity
    result in another model.
*   **Hosseinirad et al. / LQ potential games, arXiv:2305.13476**: in LQ dynamic games a potential
    stage cost is neither necessary nor sufficient for the dynamic game to be potential. This is
    another model.
*   **Valcarcel Macua, Zazo, Zazo, arXiv:1802.00899 (presented at ICLR 2018)**, *Learning
    parametric closed-loop policies for Markov potential games*. **This is the closest
    necessary-and-sufficient result I found, and `claim.md` does not cite it.** Its Theorem 2 reads:
    "game (8) is an MPG if and only if: i) the reward function of every agent can be expressed as
    the sum of a term common to all agents plus another term" `Θ_k` that depends neither on agent
    k's own state components nor on its own policy parameter, and ii) the expected gradient of
    `Θ_k` with respect to agent k's state components vanishes (their (26)). Its setting differs:
    continuous states and actions, `C^2` rewards, smooth parametric Markov policies `π(x, w_k)`,
    and agent-specific state components. Bounded-recall repeated games, finite actions and mixed
    strategies over a finite window state are not instances of it. Its message is the same in
    spirit: a dummy term that a player can move through the state breaks the MPG property. Its
    own introduction says, more strongly than its theorem, that the CL game is an MPG "if and only
    if all agents' policies depend on disjoint subsets of components of the state vector". I read
    this paper through a fetch of its HTML version (statements verbatim, proofs not checked).
*   Memory-`n` repeated games as Markov games with the action window as state are standard
    (e.g. IJCAI 2023, multi-memory learning). None of them treats the MPG property.

## Conclusion of the search

I found no source that characterises the MPGs among repeated potential games with the sliding
window state, and no source that states the necessity direction for finite repeated games with
recall. Sufficiency (one state, `δ = 0`, identical interests up to constants) is standard or in
Leonardos et al. The nearest result in kind is Valcarcel Macua et al. (2018), Theorem 2: an iff
for smooth parametric policies with continuous states, whose condition i)–ii) plays the role of
"no dummy term that the state lets a player move". It does not cover this setting, and the claim
should discuss it. Without it a referee could say the necessity direction is the finite analogue
of a known differential characterisation.

My baseline, taken from my own search and not from `frontier.md`: [CCPW26], Lemma 1 asserts MPG
for every repeated potential game with bounded recall. The known sufficient conditions are
Leonardos et al. Prop. 3.2 / Remark 3 and Zhang–Ren–Li Lemma 7. The known necessity results are
in other models: Valcarcel Macua et al. Theorem 2 and Guo–Zhang Prop. 4.8.
