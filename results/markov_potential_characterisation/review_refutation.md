# Refutation attempt: markov_potential_characterisation

Explorer run `20261212T031728Z-explorer-claude-code-2a29`, from `claim.md`
and the Setup `lean/LoopGT/Domains/AlgorithmicCollusion/Setup.lean` alone.
I did not read the claim's Lean files or any other file of the result.
Scripts and their output are in
`runs/20261212T031728Z-explorer-claude-code-2a29/scripts/`. Run them from
that run directory. Every number below is exact rational arithmetic
(Python `fractions`, Python 3.14.3) unless I say otherwise.

## Reading

I read the definitions from the Setup: `IsPotentialGame`,
`continuationValue 0` (`V = (Id - δ P_θ)^{-1} u(θ)`, states `A^m` oldest
first, sliding window) and `IsMarkovPotential`. `Φ` is an arbitrary function
of the state and the array, constrained only on strategy profiles and
strategies, and separately in each state.

*   **Part 1.** For all `G` with `I >= 2`, `n >= 1` actions, `0 <= δ < 1`, any
    `m >= 0`, and `IsPotentialGame G`:
    `IsMarkovPotential G ⟺ m = 0 ∨ δ = 0 ∨ ∀ i j, a ↦ u^i(a) - u^j(a)` is
    constant.
    *   I tested "⇐" by checking explicit potentials exactly:
        `Φ_s = V^1_s` in the identical case, and
        `Φ_s(θ) = (1-δ)^{-1} Σ_a Π_j θ^j_s(a^j) φ(a)` for `δ = 0` and for
        `m = 0`.
    *   I tested "⇒" through the cycle condition. If `Φ` exists, then in
        every state the payoff changes around every closed 4-cycle of
        unilateral deviations by two players `i, j` sum to zero. So one
        4-cycle with a nonzero sum in one state refutes `IsMarkovPotential`.
    *   Write `u^i = φ + d_i(a^{-i})`. Identical up to constants is
        equivalent to every `d_i` being constant. I checked this by hand:
        `d_i(a^{-i}) - d_j(a^{-j})` constant forces `d_i` to be independent
        of every `a^j`.
*   **Part 2.** For all real `g`, all `δ ∈ (0,1)` and all `m >= 1`:
    `IsMarkovPotential (prisonersDilemma g δ m) ⟺ g = -1/2`.
*   **Part 3.** Some valid instance has `IsPotentialGame`.

I found only one reading. The claim's "identical interests up to constants"
and `u^i = u^1 + c_i` say the same thing.

## Instances that satisfy the hypotheses

*   `prisonersDilemma 1 (1/2) 1`: two players, two actions, `δ = 1/2`,
    `m = 1`. It is a potential game: exact `φ(CC)=0, φ(CD)=1, φ(DC)=1,
    φ(DD)=2`, checked by `is_potential`. It is not identical up to constants.
    This is an instance of the "only if" side and of part 3.
*   `prisonersDilemma (-1/2) (1/2) m` for `m = 1, 2, 3`: identical interests
    `1, 1/2, 1/2, 0`. This is an instance of the "if" side with `m >= 1` and
    `δ > 0`.
*   Random integer potential games `u^i = φ + d_i` with 2 to 4 players and 2
    to 4 actions (below).

## Attempts

All runs use `python3 -I scripts/mpg_exact.py` with seed `20261212` (output
in `scripts/mpg_exact.out`, about 50 s).

*   **Value solver check.** `python3 -I scripts/value_sanity.py`, seed 7,
    compares the closed form (A.15) with the truncated series (3) in floating
    point (L5, for the solver only). Over 20 random games the largest gap was
    `2.1e-14`.
*   **Part 2 grid.** I took `g ∈ {-1, -3/4, -1/2, -1/3, 0, 1/100, 1/2, 1, 2,
    10}`, `δ ∈ {1/100, 1/3, 1/2, 9/10, 99/100}` and `m ∈ {1, 2}`: 100
    instances.
    *   Each instance is a potential game.
    *   It is identical up to constants exactly when `g = -1/2`.
    *   For `g ≠ -1/2`, a nonzero 4-cycle was found in every case.
    *   For `g = -1/2`, 20 random mixed 4-cycles per instance all summed to
        exactly 0, and the potential `Φ = V^1` passed 10 random deviations.
    *   Spot checks with `m = 3` (64 states):
        *   `g = 1, δ = 1/2`: cycle sum `3`.
        *   `g = -1/2 + 1/1000, δ = 1/1000`, the hardest near-boundary case
            I tried: cycle sum `1/499500 ≠ 0`.
        *   `g = -1/2`: no non-constant dummy.
*   **Necessity, random games.** I drew 198 potential games with
    non-constant dummy terms. They span `(I, n, m) ∈ {(2,2,1), (2,3,1),
    (3,2,1), (2,2,2), (3,2,2), (4,2,1), (2,4,1)}`, with `δ ∈ {1/10, …,
    9/10}` and integer `φ, d_i ∈ [-3, 3]`. I tested each with the following
    4-cycle:
    *   Find `i ≠ j`, a profile `a` and an action `b` of `j` with
        `d_i(a) ≠ d_i(a with a^j = b)`.
    *   The others play `a` constantly.
    *   `i` switches between the constants `x = a^i` and `x' ≠ x`.
    *   `j` switches between the constant `a^j` and "play `a^j` if `i`'s last
        action was `x`, else `b`".
    *   By hand, the sum is `±δ/(1-δ) (d_i(…a^j…) - d_i(…b…))` in every
        state. The `d_j` terms cancel because `i` and the others are
        constant.
    *   Result: a nonzero sum in all 198 games, 0 failures.
    *   Separately, 150 random mixed 4-cycles in 2×2 games with `m = 1`,
        `δ = 1/2` and non-constant dummies were all nonzero.
*   **Sufficiency, random games.** I drew 600 games: 200 each of the
    identical-up-to-constants case (`m >= 1`, `δ > 0`), `δ = 0` (`m >= 1`)
    and `m = 0`. In each, the explicit `Φ` satisfied the defining equation
    of Definition 2 exactly on 3 random deviations, in every state, with
    mixed and pure profiles and strategies. There were 0 failures.
*   **Degenerate cases.** With one action (`n = 1`, 2 or 3 players), the
    game is potential and identical up to constants, so the claim predicts a
    Markov potential game. That holds trivially: there is a single strategy
    profile. The claim's statement covers `n = 1` correctly. With `δ = 0`
    and `m = 0`, sufficiency holds as above. I found no boundary case where
    the three disjuncts disagree with the definition.

## Counterexample

none found

The cycle above, which I derived from the English statement alone, gives a
short argument for the "only if" direction in every instance with `m >= 1`,
`δ > 0`, `n >= 2` and a non-constant dummy. The "if" direction has explicit
potentials. Both agree with every exact computation. This is evidence, not a
proof.

HYPOTHESES: satisfied
REFUTATION: none
