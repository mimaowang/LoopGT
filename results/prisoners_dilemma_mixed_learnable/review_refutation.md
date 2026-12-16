# Refutation attempt: `prisoners_dilemma_mixed_learnable`

By the Explorer, from `claim.md`, the Setup and the sealed challenge
`mixed_equilibria_unstable` alone. No counterexample was found. The claim's
Lean statement and proof were not read, so nothing here says that they match
`claim.md`.

## Reading

Model: `prisonersDilemma g δ 1`; states `CC, CD, DC, DD`, player 0 named first.
Hypotheses: `g > 0`, `0 <= δ < 1`, and (*) `4g(1-δ) < δ(1+g(1-δ))`.

*   **Part 1.** For every such `(g, δ)` there is one profile `θ` that is a
    subgame perfect equilibrium at `τ = 0` (no gain from any stationary
    1-recall deviation, in any state), regular (Definition 4) and not pure, with
    *   (a) for all `r > 0` there is `τ₀ > 0` such that for all `τ` in
        `(0, τ₀)` a rest point lies within `r` of `θ`;
    *   (b) there are `r, τ₀ > 0` such that for all `τ` in `(0, τ₀)` every rest
        point within `r` of `θ` has all its eigenvalues on the tangent space in
        the open left half-plane.
*   **Part 2.** For every `g > 0` there is `δ₀ < 1` such that every `δ` in
    `(δ₀, 1)` has a non-pure equilibrium with, for every `r`, a `τ₀` such that
    for every `τ < τ₀` some rest point within `r` is linearly stable. It follows
    from part 1, since (*) holds for `δ` near 1. `δ₀` may depend on `g`, and `r`
    and `τ₀` on `(g, δ)`.
*   **Part 3.** `θ` has the form `mixAfterCD g δ x y`, `x` in `(1/2, 1)`, `y` in
    `(0, 1)`.
*   **Part 4.** For `g > 0`, `0 <= δ < 1`: if `mixAfterCD g δ x y` with `x, y` in
    `(0, 1)` is an equilibrium, then (*) holds with `<=`.

Two points were open to interpretation. Neither changes the outcome.

*   "Within `r`" names no norm. The sup norm of the challenge was used; all
    norms are equivalent here.
*   Part 4 does not repeat `g > 0`. It was read with the standing hypotheses.

## Instances that satisfy the hypotheses

`g = 1/20`, `δ = 1/6`, `x = 3/5`, `y = 1/7`. All numbers are exact.

*   (*): `4g(1-δ) = 1/6 = 24/144 < 25/144 = δ(1+g(1-δ))`.
*   Action value of `C` minus that of `D`, with `θ` played afterwards:

    | | `CC` | `CD` | `DC` | `DD` |
    |---|---|---|---|---|
    | player 0 | 3/20 | 0 | -1/40 | -1/40 |
    | player 1 | 1/30 | 0 | -1/20 | -1/20 |

    So each player is indifferent at `CD` and strict elsewhere, as the form
    needs. All 16 pure stationary deviations of each player were also tried in
    every state: none gains. Against a fixed opponent a pure stationary strategy
    is optimal in all states at once, so this covers mixed deviations.
*   Regular: the 16 x 16 Jacobian of the map `M` has determinant
    `91/2097152000000`, not 0.

Three more rational instances with `x > 1/2` passed the same checks:
`(g, δ, x, y)` = `(95/31, 19/21, 15/29, 1/4)`, `(99/34, 11/12, 9/13, 4/19)` and
`(46/49, 23/30, 5/8, 4/19)`.

## Attempts

Scripts are in `runs/20261216T075620Z-explorer-claude-code-1738/scripts/`. They
implement the Setup's definitions directly and do not use the author's
formulas, except where a script solves for `x` and `y` to obtain instances; the
equations for that were derived here.

**Exact arithmetic**

1.  *Equilibrium, parts 1, 3 and 4* (`exact.py`). All `δ` with denominator up to
    60 and `x` with denominator up to 40 for which `y` is rational: 34 profiles
    (both `x` and `1 - x`). All are equilibria, and all agree with (*).
2.  *Part 4 without a formula for `x` or `y`* (`part4.py`). `δ, x, y` over all
    fractions with denominator up to 13, 185,193 triples, solving for `g`. Only
    two have both players indifferent at `CD` with `g > 0`: the instance above
    and its partner `x = 2/5`. Both satisfy (*). A first search on a fixed grid
    of `g` (446,292 profiles, in `exact.py`) met no equilibrium, so it tested
    nothing.
3.  *Part 4, symbolically* (`symbolic.py`, `part4.py`). Player 1's gap at `CD` is
    `(δ(1+g(1-δ))x(1-x) - g(1-δ)) / ((1-δ)(1-δx(1-y)))`. Indifference and
    `x(1-x) <= 1/4` give (*) with `<=`; equality is `x = 1/2`. This leaves no
    room for a counterexample to part 4.
4.  *Regularity* (`regular.py`): the determinant is not 0 at five rational
    points, the four above and `x = 2/5`.
5.  *`δ > (1+3g)/(2+3g)` suffices for (*)*: 100,000 random rational pairs, no
    failure (`exact.py`).

**High precision, not exact (L5)**

6.  *Check of the Jacobian* (`scan.py jac`). At `g = 1, δ = 0.8, τ = 0.1` the
    analytic Jacobian and central differences of the whole field, `Γ` included,
    have the same eight eigenvalues to the 8 digits printed.
7.  *Wide scan* (`scan.py scan`, seeds 11 to 14, 50 digits). 1,200 random
    instances, `g` log-uniform in `[1e-4, 1e4]`, `δ` from a relative distance of
    about `1e-5` to the threshold up towards 1 (`1-δ` down to about `1e-3` of its
    largest allowed value). Three values of `τ` each, scaled to the instance:
    3,600 runs. Every run found a rest point near `θ`, and every one passed a
    sufficient test for stability (docstring of `scan.py`) that holds for any
    positive `Γ`. The test is needed because `Γ(CD)` can be below `1e-300`.
8.  *Other rest points near `θ`, part 1 (b)*. In each run Newton's method also
    started from 4 random points with the `CD` entries within `r` of `θ`, where
    `r = min(x-1/2, 1-x, y, 1-y)/2`: 14,400 starts. None gave a second rest point
    within `r`. Starts that did not converge or ended outside `r` were not
    counted separately.
9.  *All small `τ`* (`taugrid.py`). Six pairs `(g, δ)`, among them `(1/20, 1/6)`
    and `(1, 0.764)`, just above `3 - √5 = 0.76393...`. On a grid from `1e-8`
    with 62.5 points per decade the test passed at every `τ` up to a value
    between `1.8e-4` and `0.2`, depending on the pair. There the test, which is
    only sufficient, stops applying, or Newton's method leaves `θ`: at
    `(1, 0.764)` it goes to a rest point near permanent defection at
    `τ = 0.0325` (`point.py`). The claim promises only small `τ`.
10. *Direct eigenvalues* (`numeric.py fixed`). Where the precision sufficed, the
    spectrum at `x > 1/2` was in the left half-plane. At the partner `1 - x` one
    eigenvalue was positive, a saddle, as `claim.md` says. For the smallest `τ`
    at `δ = 0.9` and `0.99`, rows for `1 - x` exceeded the 3,000-digit cap and
    are meaningless; they were discarded.

**Why the search found nothing.** This is a calculation by hand, not a verified
proof. At a rest point the entropy term cancels each player's own effect at
`CD`, so the `CD` block of the Jacobian is `Γ(CD) [[-1, a], [b, -1]]`, with
eigenvalues `Γ(CD)(-1 ± √(ab))`. As `τ → 0`, `a > 0`, and `b` has the sign of
`1 - 2x`. For `x > 1/2` the pair is complex with real part `-Γ(CD)`. The rows of
the other states are exponentially small apart from their `-Γ(s)`. At the
instance above `aτ → 0.0853125` and `bτ → -0.00558036`, and the numerical values
converge to these (`point.py`).

**Not tested**

*   The claims about the literature, and the remark that the game is not regular
    for `δ` near 1.
*   The saddle that `claim.md` reports at the equilibrium of Doraszelski and
    Escobar.

**To reproduce**, in the run directory (Python 3.11.10, numpy 2.4.6, scipy
1.17.1, sympy 1.14.0, mpmath 1.3.0):

```
uv venv venv && uv pip install --python venv/bin/python numpy scipy sympy mpmath
cd scripts
../venv/bin/python symbolic.py
../venv/bin/python exact.py
../venv/bin/python part4.py
../venv/bin/python regular.py
../venv/bin/python numeric.py fixed
../venv/bin/python scan.py jac
../venv/bin/python scan.py scan <seed> 300 4     # seeds 11, 12, 13, 14
../venv/bin/python taugrid.py
../venv/bin/python point.py
```

## Counterexample

none found. The domain has no certificate checker, so there is no certificate.

HYPOTHESES: satisfied
REFUTATION: none
