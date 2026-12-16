# Refutation attempt: `prisoners_dilemma_mixed_learnable`

Explorer run `20261216T083949Z-explorer-claude-code-377b`. I read `claim.md`,
the domain's `Setup.lean` and the sealed challenge
`mixed_equilibria_unstable`, and not the claim's Lean statement, its proof or
its other result files. No counterexample was found. What follows is evidence:
the statements about rest points are floating-point observations (L5).

## Reading

The game is `prisonersDilemma g δ 1`. States are named by the action of player
0, then that of player 1. Write `(*)` for `4g(1-δ) < δ(1+g(1-δ))`.

1.  For all real `g > 0` and `0 <= δ < 1` with (*), there is a `θ` that is an
    equilibrium of `G^∞_1(0)` in every state (Definition 3), regular
    (Definition 4: some reference actions of positive probability give `M` an
    injective derivative on all arrays) and not pure, with
    *   (a) for all `r > 0` some `τ₀ > 0` such that for all `τ ∈ (0, τ₀)` a
        rest point lies within `r` of `θ`;
    *   (b) some `r > 0` and `τ₀ > 0` such that for all `τ ∈ (0, τ₀)` every
        rest point within `r` of `θ` is linearly stable: all 8 eigenvalues of
        the Jacobian on the tangent space have a negative real part.
2.  For all `g > 0` some `δ₀ < 1` such that for all `δ ∈ (δ₀, 1)` some
    equilibrium that is not pure has, for all `r > 0`, a `τ₀ > 0` such that for
    all `τ ∈ (0, τ₀)` some linearly stable rest point lies within `r`. With (*)
    true near `δ = 1`, part 1 implies it, so I tested it through part 1.
3.  The `θ` of part 1 is `mixAfterCD g δ x y` with `1/2 < x < 1` and
    `0 < y < 1`.
4.  For all `g > 0`, `0 <= δ < 1` and `x, y ∈ (0, 1)`: if
    `mixAfterCD g δ x y` is an equilibrium, then (*) holds with `<=`.

Two points of reading:

*   In (b) `r` is fixed before `τ`. A rest point far from `θ`, or at a `τ` that
    is not small, is no counterexample.
*   `claim.md` does not say how `mixAfterCD` depends on `g` and `δ`. I took
    them to fix the game only, with `x` and `y` free.

## Instances that satisfy the hypotheses

Smallest rational instance found: `g = 1/20`, `δ = 1/6`, `x = 3/5`,
`y = 1/7`. Everything here is exact (`exact.py`).

*   (*): `4g(1-δ) = 1/6 < 25/144 = δ(1+g(1-δ))`.
*   Values in `CC, CD, DC, DD`: player 0 `6/5, 3/20, 0, 0`; player 1
    `6/5, 7/10, 0, 0`.
*   Value of `C` minus value of `D`: player 0 `3/20, 0, -1/40, -1/40`; player 1
    `1/30, 0, -1/20, -1/20`. Both are indifferent after `CD` only, and every
    other choice is strictly best.
*   No deviation to any of the 16 pure stationary strategies gains in any
    state. For a fixed opponent a pure stationary strategy is optimal, so no
    mixed one gains either.
*   The determinant of the 16 × 16 Jacobian of `M` is
    `91/2097152000000`, not 0: the equilibrium is regular.
*   After `CD` the advantage of `C` has the gradient in `(x, y)`
    `(0, 91/256)` for player 0 and `(-35/768, 0)` for player 1. The cross
    effects have opposite signs, as the claim says.

## Attempts

Scripts are in `runs/20261216T083949Z-explorer-claude-code-377b/scripts/`,
their output one folder up. They implement `Setup.lean` from scratch: the full
four-state linear system, not the claim's formulas. Run them in that folder:

```bash
P="uv run --no-project --python 3.12 --with mpmath==1.4.1 --with gmpy2 python"
$P exact.py; $P after_cc.py; $P rest.py 1
for k in 10 100 1000 100000 10000000; do $P scan.py 1 $k; done
```

**Exact arithmetic** (`exact.py`, seed 1; `after_cc.py`, no seed).

*   *Indifference.* At 3000 random rational `(g, δ, x, y)`, `δ = 0` among the
    values drawn, the advantage of `C` after `CD`, times `1 - δx(1-y)`, equals
    *   player 1: `δ(1/(1-δ) + g) x(1-x) - g`;
    *   player 0: `yδ/(1-δ) - g + δ(1+g) y(1-y)`.

    The first is 0 only if `x(1-x) = g(1-δ)/(δ(1+g(1-δ)))`. As
    `x(1-x) <= 1/4`, that is part 4, for every `y`; at `δ = 0` there is no such
    equilibrium. Equality in (*) means `x = 1/2`.
*   *Equilibrium and regularity.* I searched `δ` with denominator up to 40 and
    `x` with denominator up to 12 for a rational `y`: 12 instances, 6 with
    `x > 1/2` and 6 with `x < 1/2`. All are equilibria, regular, and strict
    outside `CD`.
*   *Does (*) suffice?* On 14903 points `(g, δ)` with (*), `g` from `10^-6` to
    `10^6` and `δ` up to `1 - 5·10^-10`, the signs that give a root
    `y ∈ (0, 1)` and make `D` strictly best for player 0 after `DC` and `DD`
    were always right.
*   *Remarks on (*).* The bound `δ > (1+3g)/(2+3g)`, the form
    `g(1-δ)(4-δ) < δ` and the consequence `(1-δ)g < δ` held at 20000 random
    points. At `g = 1` the threshold lies between `0.763` and `0.764`.
*   *"The game is not regular at any `(g, δ)` with (*)".* In 300 of 300 random
    games with (*) I built two completely mixed equilibria, each player
    indifferent in every state, from a family with free parameters. This agrees
    with the remark.
*   *The equilibrium that mixes after `CC`.* At `g = 1/3`, `δ = 9/16` it has
    `p = 2/3`, is an equilibrium and is regular also with the four states used
    here. Both cross effects are `4/3 > 0`, the sign pattern of a saddle, as
    the claim says.

**Rest points and eigenvalues** (mpmath, L5).

`t` places `δ` between the threshold of (*), `t = 0`, and 1, `t = 1`. The ball
has radius `r`, half the distance of `(x, y)` to `x = 1/2` and to the faces,
and `τ` is (smallest strict gap) · `min(1, (2x-1)^2)` / `k`.

*   `scan.py` (seed 1): 141 pairs `(g, t)`, 81 on a grid with `g` from `10^-6`
    to `10^6` and `t` from `10^-6` to `1 - 10^-6`, and 60 random. Newton's method
    from `θ`, then 4 random restarts in the ball. Stability was tested with a
    block Lyapunov function that does not involve `Γ`: where the test passes,
    the point is linearly stable for every positive `Γ`. The test is
    sufficient, not necessary.

    | `k` | rest point in the ball | test passed | largest distance / `r` |
    |---|---|---|---|
    | 10 | 92 of 141 | 58 | 0.83 |
    | 100 | 141 of 141 | 133 | 0.014 |
    | 1000 | 141 of 141 | 141 | 0.0014 |
    | 10^5 | 141 of 141 | 141 | 1.4e-5 |
    | 10^7 | 141 of 141 | 141 | 1.4e-7 |

    From `k = 1000` on, every pair has a stable rest point and its distance to
    `θ` falls in proportion to `τ`. The failures are at larger `τ` only, which
    the claim does not cover. About 300 of the 564 restarts for each
    `k >= 100` ended in the ball, always at the same rest point; the others left
    it or did not converge.
*   `rest.py` (seed 1): all 8 eigenvalues with the true `Γ`, with up to 6000
    digits, for `k = 3, 10, 30, 100` on 49 pairs `(g, t)`. Of 196 cells, 132
    were skipped because `Γ` needs more digits; 1 gave no rest point and 10 led
    to a point outside the ball. The other 53 rest points are all linearly
    stable, each with a complex pair, and the largest real part is `-1.0` times
    the smallest entry of `Γ`.
*   The second root, `1 - x`: 53 rest points found near it, all with exactly one
    eigenvalue with positive real part. It is a saddle, as the claim says.

**By hand.** I also looked for a gap in the argument and found none. This is not
a checked proof. At a rest point the derivative of a player's own gap in her own
probability is 0, because the rest point maximises the perturbed payoff. So the
block of `CD` is `Γ(CD)` times a matrix with `-1` on the diagonal and cross
terms of opposite sign, with eigenvalues `Γ(CD)(-1 ± i c/τ)`. The coupling back
from the other states is exponentially small in `1/τ`, and the Lyapunov function
above absorbs it whatever the ratios of the entries of `Γ`.

**Not tested.** The eigenvalues with the true `Γ` at very small `τ`, except
through the test that holds for every `Γ`; rest points in the ball that Newton's
method does not reach; and the statements of `claim.md` about the literature,
which are the Reviewer's.

## Counterexample

none found

No checker of the domain takes a rest point or an equilibrium of this form, so
there is no certificate.

HYPOTHESES: satisfied
REFUTATION: none
