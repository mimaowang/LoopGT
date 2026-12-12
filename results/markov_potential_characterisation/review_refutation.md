# Refutation attempt: markov_potential_characterisation

Explorer run `runs/20261212T025355Z-explorer-claude-code-9ea6/`. I read
only `claim.md` and the Setup (`lean/LoopGT/Domains/AlgorithmicCollusion/Setup.lean`,
`Statements.lean`, `domains/algorithmic_collusion/`). I did not read the
claim's Lean files, its `evidence.md` or its `summary.md`. Every number below
is exact (`fractions.Fraction`). None of it is floating point.

## Reading

The objects are those of the Setup: states `S = A^m`, a sliding window,
oldest profile first; stationary `m`-recall strategies, mixed allowed;
`V^i(0; θ) = (Id - δ P_θ)^{-1} u^i(θ)`.
`IsMarkovPotential`: there exists `Φ : S × Θ → ℝ` such that for every player
`i`, every strategy profile `θ`, every stationary `m`-recall strategy `σ` of
player `i` and every state `s`,
`Φ_s(θ) - Φ_s(σ, θ^{-i}) = V^i_s(θ) - V^i_s(σ, θ^{-i})`.
`IdenticalUpToConstants`: for all players `i, j`, `u^i(a) - u^j(a)` does not
depend on `a`.

1.  For every valid instance (`I ≥ 2`, `n ≥ 1` actions, `0 ≤ δ < 1`,
    `m ≥ 0`) with an exact potential stage game:
    MPG ⇔ (`m = 0`) ∨ (`δ = 0`) ∨ `IdenticalUpToConstants`.
    *   (⇐) I tested it by checking Definition 2 exactly with an explicit
        potential. For `m = 0`: `Φ = φ(θ)/(1-δ)`. For `δ = 0`:
        `Φ_s = Σ_a ∏_j θ^j(a^j|s) φ(a)`. For identical interests:
        `Φ = V^0`.
    *   (⇒) I tested the contrapositive. If `m ≥ 1`, `δ > 0` and the game is
        not identical up to constants, some closed 4-cycle of unilateral
        deviations by two players `i ≠ j` has a nonzero sum
        `[V^i(θ)-V^i(θ₁)] + [V^j(θ₁)-V^j(θ₁₂)] - [V^i(θ₂)-V^i(θ₁₂)] - [V^j(θ)-V^j(θ₂)]`
        at some state. Every `Φ` makes this sum telescope to `0`, so one
        nonzero sum proves that no potential exists.
2.  For every real `g`, `δ ∈ (0,1)` and `m ≥ 1`, `prisonersDilemma g δ m` is
    an MPG ⇔ `g = -1/2`.
3.  Some valid instance has an exact potential stage game.

I tested two readings:
*   (a) The literal reading: `θ` and `σ` range over all stationary,
    possibly mixed, strategies. This is the reading of the claim and of the
    Setup.
*   (b) A weaker reading for the necessity direction: only pure profiles and
    pure deviations are tested. A violation found by pure cycles alone shows
    failure under both readings.

## Instances that satisfy the hypotheses

*   `prisonersDilemma 1 (1/2) 1`: `I = 2`, `n = 2`, `g = 1`, `δ = 1/2`,
    `m = 1`, payoffs `1, -1, 2, 0`. Its stage game is an exact potential
    game, with `φ(x,y) = g(1{x=D} + 1{y=D})`. I checked this exactly with the
    Monderer–Shapley 4-cycle test (`is_potential` in the script). It is not
    identical up to constants: `u^0 - u^1` is `0` at `CC` and `-1-2g = -3`
    at `CD`. So it satisfies the hypotheses of part 1 and falls in its
    "not MPG" branch.
*   The other branches:
    *   `g = -1/2` (stage game `1, 1/2, 1/2, 0`) is identical up to
        constants.
    *   Random potential games with `m = 0` or with `δ = 0`.
    *   The degenerate case `n = 1`, which is trivially identical up to
        constants and trivially an MPG.

All branches of the "iff" are inhabited.

HYPOTHESES (part 3) holds: the instance above is valid and potential.

## Attempts

Scripts are in `runs/20261212T025355Z-explorer-claude-code-9ea6/scripts/`.
Python 3.14.3, standard library only. The Setup is reimplemented in
`mpg_refute.py`: sliding-window `next`, `profileProb`, and the closed form
solved by exact Gaussian elimination.

Each random game is `u^i = φ + d^i(a^{-i})`, with `φ` and the dummy terms
`d^i` drawn from quarter-integers in `[-5, 5]`. The dummy kinds are:
*   general;
*   only player 0 has a nonzero dummy;
*   `d^i` depends only on player `i+1`'s action;
*   "tiny": one dummy entry equal to `10^{-6}`, everything else `0`.

The discount factors are `δ ∈ {1/1000, 999/1000, k/100}`.

1.  **Sufficiency**: `python3 scripts/mpg_refute.py 20261212` and
    `... 1`, writing `out_seed20261212.txt` and `out_seed1.txt`.
    *   120 random potential games over the three cases.
    *   `I ∈ {2,3}`, `n ∈ {1,2,3}`, `m ∈ {0,1,2}`.
    *   Random rational mixed or pure `θ` and `σ`.
    *   **1953 + 2172 exact checks of Definition 2, 0 failures.**
2.  **Necessity** (same runs): 119 + 120 potential games that are not
    identical up to constants.
    *   `I ∈ {2,3}`, `n ∈ {2,3}`, `m ∈ {1,2}`.
    *   Up to 40 random 4-cycles per game: first 20 pure, then mixed.
    *   **Every game had a nonzero 4-cycle**: 225 at the first try, the
        others within 6 tries.
    *   The smallest violation, for a "tiny" dummy at `δ = 1/1000`, is
        about `3·10^{-9}`. It is still exactly nonzero.
3.  **Necessity, pure cycles only (reading b), and larger instances**:
    `cd scripts && python3 mpg_more.py 7`, writing `out_more_seed7.txt`.
    *   199 non-identical games over `(I,n,m) ∈ {(2,2,1), (2,3,1), (3,2,1), (2,2,2)}`
        with pure cycles only: **0 games without a violation** (182 at the
        first try, all within 3).
    *   20 games over `{(4,2,1), (3,2,2), (2,2,3), (2,4,1), (3,3,1)}`:
        0 without a violation.
4.  **Part 2, the Prisoners' dilemma** (`check_pd` in `mpg_refute.py`):
    *   Grid: `g ∈ {-1/2, -1/2 + 10^{-6}, -1, 0, 1/1000, 1/2, 1, 2, 100}`,
        `δ ∈ {1/1000, 1/2, 999/1000}`, `m ∈ {1, 2}`, and `m = 3` at
        `δ = 1/2`. 63 instances.
    *   Canonical cycle: `θ` = both players always `C`; `σ₀` = player 0
        always plays `D`; `σ₁` = player 1 plays the action that player 0
        played in the newest profile of the state.
    *   At the state "all `CC`" its sum is **exactly `-(1+2g)·δ/(1-δ)`** in
        all 63 instances (checked by a separate comparison over the output).
        It is nonzero at every `g ≠ -1/2`, including `g = -1/2 + 10^{-6}`.
    *   At `g = -1/2` the canonical cycle is `0`, and 40 random cycles
        (20 at `m = 3`) were all `0`. This is consistent with `Φ = V^0`.

I tried no symbolic sweep over all real `δ` or `g`. The closed form in item 4
is an exact observation at 63 instances, not a proof for every `(g, δ, m)`.

## Counterexample

None found.

*   Under readings (a) and (b), no instance in the three cases violated the
    explicit potential.
*   No potential game outside them, among 458 tested, passed the 4-cycle
    test.
*   No Prisoners' dilemma with `g ≠ -1/2` escaped the canonical cycle.

Sampling cannot prove the "only if" direction for every instance. In
particular I tested no instance with more than 64 states, and none with
`I ≥ 5` or `m ≥ 4`. The domain has no certificate checker for this property,
so no certificate was written.

HYPOTHESES: satisfied
REFUTATION: none
