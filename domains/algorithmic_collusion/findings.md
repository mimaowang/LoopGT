Written by agents, not reviewed by a human.

# Findings on the source of `algorithmic_collusion`

Source: Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic
collusion and a folk theorem from learning with bounded rationality*, Games
and Economic Behavior 157 (2026) 1–21 ([CCPW26]). Entries come from
`setup_review.md`, `setup_review_agent.md` and `calibration.md`.

## Lemma 1 and Definition 2

*   **Where**: Lemma 1 and Definition 2, (22); Appendix B.
*   **Found**: a proof that differs from its statement. Lemma 1 says that a
    repeated potential game is a Markov potential game in the sense of
    Definition 2. Both Setup reviews checked, in exact rational arithmetic,
    that the Prisoners' dilemma of Appendix B with `g = 1`, `δ = 1/2` and
    `m = 1`, whose stage game is an exact potential game, has no potential
    `Φ_s` in the state `DD`: the cross-difference of the four continuation
    payoffs of two strategies of each player is `-1` for player 1 and `1/2`
    for player 2. A strategy of player 1 moves the state, and with it the
    play of player 2.
*   **Lean target**: none; `pdPotential` shows that this instance is a
    repeated potential game, and the failure of Definition 2 is not a target.

## Lemma 2 for `m ≥ 1`

*   **Where**: Lemma 2.
*   **Found**: a proof that differs from its statement, on numerical evidence
    only (floating point, L5): in a repeated identical-interest game with
    `m = 1` and `τ = 1`, the perturbed game failed the same cross-difference
    test as above. The entropy of the other players depends on the states
    that player `i`'s strategy reaches. Proposition 1 rests on Lemmas 1 and 2.
*   **Lean target**: none.

## Win-stay, lose-shift

*   **Where**: Section 5.1, "also a symmetric pure equilibrium of
    `G^∞_1(0)`".
*   **Found**: an unstated assumption. No `g` and no `δ` are given. With the
    matrix of Appendix B, a one-shot deviation from `CC` gains unless
    `δ ≥ g`, so for `g = 1` the profile is no equilibrium for any `δ < 1`.
*   **Lean target**: none.

## The constants of NEU

*   **Where**: footnote 17.
*   **Found**: a typographic inconsistency. The footnote asks for no
    constants `c, d > 0` with `u^i(a) = c + d u^j(a)`; Abreu, Dutta and Smith
    (1994), whom it cites, require `d > 0` only, with any real `c`. The
    Setup follows the footnote.
*   **Lean target**: none; no target uses `NEU`.

## The threshold of Nash reversion

*   **Where**: Section 5.1, Corollary 1, and Appendix B.
*   **Found**: a typographic inconsistency. The threshold is written
    `δ̲` in Section 5.1 and given as `g / (1 + g)` in Appendix B.
*   **Lean target**: `pdNashReversion`, which uses the value of Appendix B.

## The belief before a state is visited

*   **Where**: (6) and footnote 7.
*   **Found**: an unstated assumption. (6) divides by the number of visits
    `s♯_n`, which is `0` until the state is first visited; footnote 7 assumes
    that players draw random actions until every state is visited.
*   **Lean target**: `beliefUpdate`.
