# Evidence: pure_equilibria_sbrd_stable

## Where the argument comes from

The claim and a sketch of its proof are in the operator's brief, quoted in the task
of the research run. The brief is no evidence; each step was checked. No mistake was
found in it. What changed:

*   **Existence.** The brief maps a small ball into itself (Brouwer). Here the
    smoothed best response is shown to contract, which also gives uniqueness in a
    ball whose radius does not depend on `τ`.
*   **The entropy.** The brief bounds its derivatives at a rest point. That is
    enough for linear stability, not for uniqueness or the basin, where the other
    profile can lie on the boundary of the simplex and `x ln x` has an infinite slope.
    The estimate below handles that.
*   **Added:** the exponential bound for every solution from the ball, the strictly
    weaker hypothesis, and the Prisoners' dilemma that is not regular.
*   The brief's two requests "if within reach", uniqueness and regular = strict, are
    proved. The second is known (`claim.md`).

## The proof in words

Files in `lean/LoopGT/Domains/AlgorithmicCollusion/Claims/PureEquilibriaSbrdStable/`.

1.  **Regular = strict** (`Regular.lean`). At a pure profile the row of the
    derivative of `M` that belongs to an unused action `a` is the gap between its
    action value and that of the action played, times the variation of `θ_a`. If a gap
    is zero the derivative is not injective. If all gaps are negative it is, since
    then every unused entry of a vector in the kernel is zero, and the rows of the
    reference actions make the last one zero.
2.  **The contraction** (`Estimates.lean`, `Local.lean`). Let `θ` be strict with
    least gap `Δ`. In a ball of fixed radius `r` and for small `τ` all gaps stay above
    `Δ/3`, so every unused action has probability at most `exp(-Δ/(3τ))` in
    `B̃(τ; x)`. Everywhere `B̃` has entries at least some `η(τ) = exp(-C/τ)` (up to
    constants). For `x` in the ball and `p` in it with entries at least `η`,

        |B̃(τ; x) - B̃(τ; p)| <= k |x - p|,

    where `k → 0` as `τ → 0`. The entropy enters through
    `|x ln x - p ln p| <= (1 + |ln η|) |x - p|`, which needs the lower bound for `p`
    only. So it costs a factor `τ |ln η|`, which stays bounded, while the logit
    gives the factor `exp(-Δ/(3τ))/τ`.
3.  **The rest point** (`exists_restPoint`). `B̃` maps the profiles in the ball with
    entries at least `η` into themselves and contracts there: one fixed point, by
    Banach's theorem. Every rest point in the ball equals `B̃` of itself, so it has
    such entries and is this one.
4.  **Linear stability** (`Stability.lean`). The derivative `E` of `B̃` at `p` on the
    tangent space has norm at most `k <= 1/2`. The derivative of the field is
    `v ↦ Γ(s) (E v - v)`; the derivative of `Γ` drops out because `B̃(p) = p`. Take
    an eigenvector, and an entry of the largest modulus, in state `s`: the eigenvalue
    has real part at most `-Γ(s)/2`. The sizes of the weights do not matter.
5.  **The basin** (`Basin.lean`). On the ball the field points towards `p` in the same
    sense, and the weights have a positive lower bound `γ(τ)`. An Euler step shows
    that `|x(t) - p|` cannot cross `exp(-γ t/4) |x(0) - p|`, and that the solution
    stays in the ball.
6.  **Not regular** (`NotRegular.lean`). For `δ > g/(1+g)` a line of mixed profiles
    makes both players indifferent in every state. All of them are equilibria, so the
    map `M` vanishes along the line and its derivative is not injective there. At
    `δ = 0` defection is dominant, there is one equilibrium, and the game is regular.

## Machine check

`python -m loopgt audit algorithmic_collusion --only
LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable.pureEquilibriaSbrdStable`:
`proved`; axioms `propext`, `Classical.choice`, `Quot.sound`; no literature axioms.

Review level: the claim is `draft`; the Setup is at level `agent`.

## Computations (L5: evidence, not part of the proof)

Own implementation of the model, apart from the Lean code, in multiple precision
(`mpmath`). Scripts and outputs are in
`runs/20261216T104706Z-researcher-claude-code-290f/scratch/` (not committed). For a
strict pure profile with least gap `Δ` and for `τ = Δ/10, Δ/20` (and smaller in some
cases) they compute:

*   `p`, by iterating `B̃` from `θ`;
*   the spectrum of the derivative of the full field of (SBRD) at `p`, by central
    differences: the largest real part divided by the least weight `min Γ`. The proof
    gives at most `-1/2` for small `τ`;
*   the largest ratio `|B̃(x) - p| / |x - p|` over 60 profiles `x` in the ball of
    radius `r` around `θ`, `θ` itself and other boundary points included. The
    proof gives a bound that tends to 0 for a fixed small `r`.

| game | Δ | r | Δ/τ | `\|p - θ\|` | min Γ | max Re / min Γ | largest ratio |
|---|---|---|---|---|---|---|---|
| PD, g=1, δ=0.55 | 0.222 | 0.02 | 10 | 4.6e-5 | 8.9e-36 | -0.989 | 0.94 |
| PD, g=1, δ=0.55 | 0.222 | 0.02 | 20 | 2.1e-9 | 1.6e-70 | -1.000 | 0.025 |
| PD, g=1, δ=0.9 | 1 | 0.02 | 10 | 4.6e-5 | 8.0e-31 | -0.995 | 0.013 |
| PD, g=1, δ=0.9 | 1 | 0.02 | 20 | 2.1e-9 | 3.2e-61 | -1.000 | 7.9e-6 |
| PD, g=5, δ=0.9 | 4 | 0.02 | 10 | 4.6e-5 | 1.5e-7 | -0.983 | 7.0 |
| PD, g=5, δ=0.9 | 4 | 0.02 | 20 | 2.1e-9 | 4.7e-14 | -1.000 | 0.83 |
| PD, g=5, δ=0.9 | 4 | 0.02 | 40 | 4.3e-18 | 4.4e-27 | -1.000 | 0.037 |
| PD, g=5, δ=0.9 | 4 | 0.005 | 10 | 4.6e-5 | 1.5e-7 | -0.983 | 0.089 |
| random, I=2, 3 actions, m=1, δ=0.61 | 0.064 | 0.02 | 20 | 2.1e-9 | 1.1e-465 | -1.000 | 6.3 |
| the same game | 0.064 | 0.005 | 20 | 2.1e-9 | 1.1e-465 | -1.000 | 3.9e-5 |

PD is Nash reversion in the Prisoners' dilemma with recall 1. Two more scripts ran
on eight random games each (2 or 3 players, 2 or 3 actions, recall 1 or 2), at
`Δ/τ = 10` and `20`. In all of them the largest real part is between `-1.0000` and
`-0.9995` times `min Γ`. The largest ratio is `0.79` in one set (`r = 0.02`, 1000
digits) and `0.084` in the other (`r = 0.02` and `0.002`, 1500 digits).

What the computations do and do not show:

*   Ratios above 1 occur where the ball is too large for that `Δ` and `τ`. They are
    no conflict, since the claim says only that some `r` and `τ₀` exist, but they
    show that neither is large.
*   The rates are tiny: `min Γ` is the size of the slowest eigenvalue.
*   Precision matters. A first run in double precision could not resolve the
    spectrum. With 80 digits three rows printed a large positive value, each where
    `min Γ` was below the working precision (down to `3e-287`). The same games
    computed again with 1000 digits give `-1.000` in all three. With 900 digits the
    same happened in two games where `min Γ` is `4e-1165` and `1e-930`; those rows
    were not computed again, and nothing is concluded from them.
*   No trajectory was computed over a time in which the slow states converge: at these
    rates that is out of reach. The exponential bound rests on the proof alone.

Round 2 recomputed the two facts behind the corrected sentences of `claim.md`, with a
script of its own (`runs/20261216T115848Z-researcher-claude-code-cc10/scratch/check.py`,
120 digits, not committed):

*   **Weights.** Both players get 1 if they match and 0 otherwise, `δ = 0`, `m = 1`,
    and `θ` plays `BB` after `AA` and `AA` after every other state. At the rest point
    near `θ` the weights of `AA` and `BB` are 0.4964 and 0.4893 at `τ = 1/5`, and 0.5000
    each at `τ = 1/20`; those of `AB` and `BA` are 2.1e-9 there. So a state that `θ`
    leaves at once can keep its weight if play returns to it.
*   **Slope at the boundary.** Prisoners' dilemma, `g = 1`, `τ = 1/2`, Nash reversion,
    one unused action moved to probability `h = 1e-10, 1e-20, 1e-40`. The largest
    change of the smoothed best response divided by `h` is 3.0, 6.3, 12.8 for
    `δ = 0.7` with recall 1, and the same with recall 2. It stays 0, up to rounding,
    for `m = 0` and for `δ = 0`.

## Literature search

Standard and extended web searches for the stability of strict equilibria under
logit, smoothed best response and entropy-regularised dynamics in repeated and
stochastic games, and for follow-ups of [CCPW26]. The nearest sources are in
`claim.md`, with records in `sources.json`. A search cannot show that no source
has the claim.
