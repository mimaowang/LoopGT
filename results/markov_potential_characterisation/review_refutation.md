# Refutation attempt: markov_potential_characterisation

Explorer run `20261212T102000Z-explorer-claude-code-f05e`. I read only
`claim.md` and the Setup (`lean/LoopGT/Domains/AlgorithmicCollusion/Setup.lean`).
All numbers below are exact rationals (Python 3.14.3, `fractions.Fraction`,
no other library). Scripts are in
`runs/20261212T102000Z-explorer-claude-code-f05e/scripts/`, and their outputs
are saved next to them in the run directory.

## Reading

I take the objects from the Setup: `Instance.Valid` (`I >= 2`, `n >= 1`
actions, `0 <= δ < 1`), `IsPotentialGame`, `continuationValue 0` (the closed
form `(Id - δ P_θ)^{-1} u^i(θ)`), and `IsMarkovPotential`, which asks for
some `Φ : State → StrategyProfile → ℝ` such that for **every** player `i`,
**every** strategy profile `θ` (mixed, stationary `m`-recall), **every**
strategy `σ` of `i`, and **every** state `s`,
`Φ_s(θ) - Φ_s(θ[i↦σ]) = V^i_s(θ) - V^i_s(θ[i↦σ])`.

*   **Part 1.** For every valid instance with an exact potential stage game:
    `IsMarkovPotential ⇔ (m = 0) ∨ (δ = 0) ∨ IdenticalUpToConstants`, where
    `IdenticalUpToConstants` means that `u^i(a) - u^j(a)` does not depend on
    `a`, for all `i, j`.
    *   "If": three sufficient cases.
    *   "Only if": `m >= 1`, `δ > 0` and payoffs that are not identical up to
        constants imply that no `Φ` exists.
*   **Part 2.** For every real `g`, every `δ ∈ (0,1)` and every `m >= 1`:
    `IsMarkovPotential (prisonersDilemma g δ m) ⇔ g = -1/2`.
*   **Part 3.** Some valid instance has an exact potential stage game.

A test that refutes "Markov potential" is a closed 4-cycle of unilateral
deviations
`(x,y) -k-> (x',y) -l-> (x',y') -k-> (x,y') -l-> (x,y)`, with the other
players fixed. If the sum of the deviators' value changes is nonzero at some
state, no `Φ` exists, because the `Φ` differences telescope to 0. This is
exact and a single cycle is enough. A test of the "if" direction checks an
explicit candidate `Φ` on random mixed rational profiles and deviations:
`Φ_s = Σ_a θ_s(a) φ(a)` for `δ = 0`, `Φ = φ(θ)/(1-δ)` for `m = 0`, and
`Φ = V^0` for identical interests up to constants. Sampling can only support
the "if" direction, never prove it.

Readings I checked for ambiguity:
*   The phrase "for every gain `g > 0` that the source considers ... a
    repeated potential game" holds for every real `g`. The 4-cycle test of
    Monderer and Shapley on the PD table gives `g + g - g - g = 0`, so the PD
    is an exact potential game for every `g`, and it is identical up to
    constants iff `-1 - 2g = 0`. Part 2 is therefore consistent with part 1.
*   `numActions = 1` counts as identical up to constants, because there is
    only one profile. The claim then says the game is Markov potential, and
    `Φ = V^0` checks.
*   I found no reading under which the statement is vague. Deviations range
    over mixed stationary strategies. The pure cycles that I use for the
    "only if" direction are a special case of these, so they are enough.

## Instances that satisfy the hypotheses

*   `prisonersDilemma 1 (1/2) 1` (`I = 2`, `n = 2`, `δ = 1/2`, `m = 1`). It is
    valid, and its stage game has the exact potential
    `φ(CC)=0, φ(DC)=1, φ(CD)=1, φ(DD)=2` (from `is_potential`, checked on all
    deviations). It is not identical up to constants: `u^0 - u^1` is `0` at
    CC and `-3` at CD. This instance satisfies the hypotheses of part 1 and
    part 2, and it is also the witness for part 3.
*   `prisonersDilemma (-1/2) δ m` satisfies the hypotheses of the "if" side.
*   About 1,800 random potential games, listed below, also satisfy the
    hypotheses.

## Attempts

1.  **"Only if" direction of part 1 (random search),
    `scripts/necessity_search.py SEED 400`, seeds 1 to 5.** Each game has
    random integer `φ ∈ [-4,4]` and dummy terms `d_i(a^{-i})`. The dummy
    terms come in three kinds: general in `[-3,3]`, only player 0 with a
    dummy, and sparse 0/1. Configurations `(I,n,m)`: (2,2,1), (2,3,1),
    (3,2,1), (2,2,2), (4,2,1). `δ ∈ {1/100, 1/2, 9/10, 99/100}`. I kept only
    the games that are **not** identical up to constants: 1,819 games. For
    each, up to 60 random pure 4-cycles, then 20 mixed ones. **Result:** every
    one of the 1,819 games has a cycle with nonzero sum, with no misses
    (`necessity_search.txt`).
2.  **"Only if" direction (minimal dummies),
    `scripts/pd_and_sufficiency.py 7`.** `φ = 0` and exactly one dummy entry
    equal to 1, for every player and every entry, in (3,2,1), (2,3,1) and
    (2,2,2), with `δ ∈ {1/100, 1/2}`: 44 games. These are the games closest
    to identical interests. A nonzero cycle exists in all 44.
3.  **Part 2, same script.** `m ∈ {1,2}`,
    `g ∈ {-2,-1,-1/2,-1/3,0,1/10,1,3}`, `δ ∈ {1/100,1/2,9/10,99/100}`, and
    `m = 3` with `δ = 1/2`. For `g ≠ -1/2`, a nonzero cycle exists in all 56
    cases. For `g = -1/2` (identical), `Φ = V^0` satisfies the defining
    equality exactly on 15 random mixed deviations, at every state, in all 9
    cases (`pd_and_sufficiency_seed7.txt`).
4.  **Explicit cycle for part 2, `scripts/explicit_pd_cycle.py`.** Player 0
    switches between ALLC and ALLD. Player 1 switches between ALLC and
    tit-for-tat read on the last slot of the state. Starting with ALLC for
    both, the hand value of the cycle sum is `(1+2g)δ/(1-δ)`. It agrees
    exactly at all 756 states checked: `m ∈ {1,2,3}`,
    `g ∈ {-3,-1/2,0,1/10,1,5/2}`, `δ ∈ {1/1000,1/2,9/10}`, at every state
    whose last slot has player 0 playing C (`explicit_pd_cycle.txt`). The sum
    is zero iff `g = -1/2`. This is the same sum that `claim.md` reports for
    the lifted cycle.
5.  **"If" direction of part 1, `scripts/pd_and_sufficiency.py 7`.** 40
    random potential games in (2,2,1), (3,2,1), (2,3,1), (2,2,2), each tested
    in three cases: `δ = 0` with general dummies; `m = 0` with
    `δ ∈ {1/7,1/2,9/10}`; and identical up to random constants with `m >= 1`,
    `δ > 0`. Each case used 8 random mixed deviations, and the candidate `Φ`
    held exactly every time, with 0 failures. The edge case `n = 1`
    (`I = 3`, `m = 2`, constants 1, 5, -2) also checks.

I looked hardest for a non-identical potential game in which every cycle
cancels: sparse dummies, a dummy for one player only, three and four players,
`δ` near 0 and near 1, and `m = 2, 3`. I found none.

## Counterexample

none found

HYPOTHESES: satisfied
REFUTATION: none
