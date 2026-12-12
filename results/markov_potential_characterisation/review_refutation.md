# Refutation attempt: markov_potential_characterisation

Explorer run `20261212T085453Z-explorer-claude-code-03e0`. I read only
`claim.md`, the domain's Setup (`lean/LoopGT/Domains/AlgorithmicCollusion/Setup.lean`)
and its pack. I did not read the claim's Lean files, its evidence or the
earlier rounds. Scripts and outputs are in
`runs/20261212T085453Z-explorer-claude-code-03e0/` (Python 3.14.3, standard
library only, `fractions.Fraction` throughout; no floating point is used anywhere).

## Reading

Setup objects: `Instance` with `I` players, `n` actions, payoffs `u^i`,
discount `δ`, recall `m`. The state is the last `m` profiles, oldest first, and
moves as a sliding window. `V^i_s(0; θ) = ((Id - δ P_θ)^{-1} u^i(θ))_s`.
`IsPotentialGame`: some `φ` with `u^i(b, a^{-i}) - u^i(a) = φ(b, a^{-i}) - φ(a)`.
`IsMarkovPotential`: some `Φ : State → StrategyProfile → ℝ` with
`Φ_s(θ) - Φ_s(σ, θ^{-i}) = V^i_s(θ) - V^i_s(σ, θ^{-i})` for every `i`, every
`s`, every strategy profile `θ` and every stationary strategy `σ` (mixed
allowed).

Part 1, as tested: for every `I ≥ 2`, `n ≥ 1`, `δ ∈ [0, 1)`, `m ≥ 0` and every
payoff table whose stage game is an exact potential game,
`IsMarkovPotential ⇔ (m = 0 ∨ δ = 0 ∨ ∀ i j, a ↦ u^i(a) - u^j(a) is constant)`.

Part 2: for every real `g`, `δ ∈ (0, 1)`, `m ≥ 1`:
`IsMarkovPotential (prisonersDilemma g δ m) ⇔ g = -1/2`.

Part 3: some valid instance has an exact potential stage game.

The test I used: a Markov potential exists only if every closed 4-cycle of
unilateral deviations, `(α, β) → (α', β) → (α', β') → (α, β') → (α, β)`
(player `i` moves, then `j`, the others fixed), has deviators' value changes
that sum to 0 in every state `s`. That condition is necessary. The sum is linear in the payoff
vector, so each (cycle, state) pair is a linear functional `f` on payoffs, and
the games that pass a set `F` of cycles form the linear space `null(F)`.
Potential games form a linear space `Pot` (`u^k = φ + d^k(a^{-k})`), and games
with identical interests up to constants form `Ident ⊂ Pot`, of dimension
`n^I + I - 1`.

I read the claim one way only. The only choice was that "identical interests up
to constants" means `u^i - u^j` is constant for every pair, which is the same as
`u^i = u^0 + c_i`. Whether players are numbered from 0 or from 1 does not matter.

## Instances that satisfy the hypotheses

*   `prisonersDilemma 1 (1/2) 1`: `I = 2`, `n = 2`, `δ = 1/2`, `m = 1`, valid.
    It is an exact potential game with `φ(x, y) = g·([x = D] + [y = D])`, since
    `u(D, y) - u(C, y) = g` for both `y`, and this holds for every real `g`. It is
    not identical up to constants, so part 1 predicts "not Markov potential".
*   Instances on the "if" side: `prisonersDilemma (-1/2) δ m` (stage game
    `1, 1/2, 1/2, 0` for both players, identical), and every potential game
    with `m = 0` or `δ = 0`.

Hand check of the value code (`scripts/sanity.py`), PD with `g = 1`, `δ = 1/2`,
`m = 1`, from state CC:
*   D-always against tit-for-tat gives `V = (2, -1)`.
*   C-always against C-always gives `(2, 2)`.
*   Uniform against uniform gives `V^0 = 1`.

All three match the closed form.

## Attempts

1.  **Part 1, exact rank test** (`scripts/part1_rank.py`, grid in
    `scripts/run_part1.sh`, output in `part1_output.txt`). For each
    `(I, n, m, δ)` I sample random 4-cycles: random player pair, the remaining
    players fixed, and with probability 1/2 pure stationary strategies,
    otherwise mixed ones with rational weights `k/≤7` in every state. I compute
    the functionals exactly and then `dim(Pot ∩ null(F))`. Grid:
    *   `(I, n, m) ∈ {(2,2,1), (2,2,2), (2,2,3), (2,3,1), (2,3,2), (2,4,1),
        (3,2,1), (3,3,1), (4,2,1)}`.
    *   `δ ∈ {1/1000, 1/7, 1/3, 1/2, 2/3, 3/4, 9/10, 999/1000}`, one or two values per size.
    *   Cycles per point: 6 to 200. The rank saturates after 1 or 2 cycles on
        `(2,2,1)`.

    Result: at every grid point with `m ≥ 1` and `δ > 0`,
    `dim(Pot ∩ null(F)) = n^I + I - 1 = dim(Ident)`, and no sampled functional
    is nonzero on `Ident`. Each cycle's functional vanishes on every Markov
    potential game, so at these grid points every potential game outside
    `Ident` fails a sampled cycle. Necessity holds exactly there, by this
    (uncertified) code.
2.  **Part 1, "if" direction.**
    *   `m = 0` at `(2,2,½)`, `(2,3,9/10)` and `(3,2,1/3)`.
    *   `δ = 0` at `(2,2,1)`, `(2,2,2)`, `(3,2,1)` and `(2,3,1)`.

    For each, 60 to 200 random cycles with mixed and pure strategies. No
    functional is nonzero on `Pot`. Across every run of attempt 1, no
    functional is nonzero on `Ident`. Sampling cannot prove this direction.
    The arguments are short anyway: `Φ = φ(θ)/(1-δ)`, `Φ_s = φ(θ_s)`, and
    `Φ = V^0`, since `V^i = V^0 + c_i/(1-δ)` because `P_θ` is stochastic.
3.  **Edge cases**: `n = 1` at `(I, m) = (2, 1)` and `(3, 2)`. Every game is
    identical up to constants there, and the test agrees (`dim Pot = dim Ident`).
4.  **Part 2** (`scripts/part2_pd.py 7 30`, output `part2_output.txt`). I write
    the payoffs as `u = u0 + g·u1` and collect `f(u0) + g·f(u1)` for 30 random
    cycles (pure or mixed) at each `m ∈ {1, 2, 3}` and
    `δ ∈ {1/1000, 1/3, 1/2, 9/10, 999/1000}`. Then I solve exactly for the `g`
    at which every sum vanishes. Result: exactly `{-1/2}` at all 15 points.
    The same script evaluates the claim's "lifted Game 1" policies (D always;
    C iff the last profile is CC; C always) from the all-CC state for
    `m ∈ {1, 2, 4}` and `δ ∈ {1/2, 1/3, 9/10}`. 24 of their 4-cycles have sum
    exactly `±(1+2g)δ/(1-δ)`, for example `(α, α', β, β') = (D, CCC, D, C)`.
    That agrees with the claim's formula.

Reproduce: from `runs/20261212T085453Z-explorer-claude-code-03e0/scripts/`, run
`./run_part1.sh`, `python3 part1_rank.py 2 1 1 1/2 41 50 0.5`,
`python3 part1_rank.py 3 1 2 1/2 42 50 0.5`, `python3 part2_pd.py 7 30` and
`python3 sanity.py`. Seeds are given on each command line.

What I did not cover:
*   Irrational `δ`, `m ≥ 4` in part 1, and `I ≥ 3` with `n ≥ 3` beyond
    `(3, 3, 1)`.
*   Any proof that the "if" direction holds against every mixed cycle. Only
    the short arguments above cover it.

The domain has no certificate checker, so no certificate was produced.

## Counterexample

None found. Every computation agrees with the claim. In particular, at every
sampled `(I, n, m ≥ 1, δ > 0)`, the potential games that pass the sampled
cycles are exactly those with identical interests up to constants. For the
Prisoners' dilemma, `g = -1/2` is the only gain that passes.

HYPOTHESES: satisfied
REFUTATION: none
