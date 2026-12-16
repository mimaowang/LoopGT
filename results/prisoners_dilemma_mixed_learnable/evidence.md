# Evidence: prisoners_dilemma_mixed_learnable

## Where the argument comes from

The equilibrium and the argument are sketched in the section
`prisoners_dilemma_mixed_learnable` of
`domains/algorithmic_collusion/frontier_review_agent.md`, by the agent that
reviewed the last survey. Nobody had checked it. Changes made here:

*   the exact condition (*) in place of the sufficient `1/(1-δ) > 2 + 3g`, from
    the form `-g + δ(L+g) x(1-x)` of the second equation below, and the converse
    (part 4 of the claim);
*   the statement is about every rest point near the equilibrium, and existence
    is proved here (inverse function theorem), not taken from [CCPW26], Lemma 8;
*   regularity of the equilibrium is proved;
*   "exponentially small" terms are bounded, by a weighted quadratic form.

## The proof in words

States are the last profiles `CC, CD, DC, DD`; `L = 1/(1-δ)`.

**The equilibrium.** The values are `L` after `CC` and `0` after `DC` and `DD`.
After `CD` they are `V^0 = y(1+g)` and `V^1 = xL - (1-x)g`. Indifference after
`CD` is

    player 0:  h(y) = yL + (1-y)(-g + δ(1+g)y) - y(1+g) = 0,
    player 1:  f(x) = -g + δ(L+g) x(1-x) = 0.

`f` has a root in `(0, 1)` if and only if `δ(L+g) >= 4g`, which is (*) with
`<=`; under (*) take the larger root, `x > 1/2`, where `f' < 0`. `h` is a
concave quadratic with `h(0) = -g < 0` and `h(1) = L - 1 - g > 0`, so it has one
root `y` in `(0, 1)`, and `h'(y) > 0`. The other incentives are strict: after
`CC` the loss from `D` is `L - 1 - g > 0` for player 0 and `(1-x)g/x > 0` for
player 1; after `DC` and `DD` the loss from `C` is `g - δ(1+g)y > 0` for player
0 and `g` for player 1.

**The Jacobian.** At a rest point a player's own change of the mix does not move
her values to first order (envelope argument, `gain_deriv`). So the gain of each
player from `C` moves only with the mix of the other, and after `CD`

    d(gain of 0) = α dy + small,   α → h'(y) / (1 - δx(1-y)) > 0,
    d(gain of 1) = β dx + small,   β → f'(x) / (1 - δx(1-y)) < 0.

After `CD` the Jacobian of (SBRD) is `Γ(CD)` times
`[[-1, x(1-x)α/τ], [y(1-y)β/τ, -1]]`, with the eigenvalues
`Γ(CD)(-1 ± i √(x(1-x) y(1-y) α|β|)/τ)`. In the other states the factor
`p(1-p)` is at most `e^{-c/τ}`, so those rows are `-Γ(s)` on the diagonal up to
terms that vanish with `τ`. The weights `Γ(s)` are positive but of very different
sizes, so the proof does not perturb eigenvalues: it divides each row by `Γ(s)`
and shows that a weighted quadratic form of the Jacobian is negative definite.
The weights after `CD` cancel the two main terms, and the weights of the other
states are of order `1/τ²` (`quad_neg`). Adding the form at the real and the
imaginary part of an eigenvector gives a negative real part.

**Rest points.** They solve a system that extends to `τ = 0` as a continuously
differentiable map whose derivative at the equilibrium is invertible
(`exists_restSys`); conversely a rest point near the equilibrium at small `τ`
solves it, with values near those of the equilibrium (`restSys_of_isRestPoint`).

## Computations (L5: evidence, not part of the proof)

Scripts in `runs/20261216T073306Z-researcher-claude-code-fb05/scratch/` (not
committed), in multiple precision with `mpmath`.

*   `exact.py`, 60 digits: on the grid `g ∈ {0.01, 0.1, 0.5, 1, 3, 10, 100}`,
    `δ = k/400` for `k = 1, ..., 399`, the equations have roots in `(0, 1)`
    exactly where (*) holds, at 968 points, and there both roots `x` and `1 - x`
    give a profile with all incentives satisfied. No exception.
*   `spec.py`, 160 digits: the spectrum of the full 8 × 8 Jacobian in units of
    `Γ(CD)`, by central differences of the vector field, compared with the pair
    above.

    | g | δ | τ | predicted pair | computed pair |
    |---|---|---|---|---|
    | 1 | 0.8 | 0.05 | -1 ± 20.58i | -7.57 ± 23.89i |
    | 1 | 0.8 | 0.02 | -1 ± 51.46i | -1.0002 ± 52.41i |
    | 1 | 0.8 | 0.01 | -1 ± 102.91i | -1.0000 ± 103.88i |
    | 1 | 0.77 | 0.01 | -1 ± 53.87i | -1.0000 ± 56.96i |
    | 1 | 0.9 | 0.03 | -1 ± 99.61i | -1.22 ± 103.21i |
    | 0.1 | 0.4 | 0.002 | -1 ± 54.15i | -2.61 ± 55.34i |
    | 5 | 0.95 | 0.1 | -1 ± 57.02i | -1.0003 ± 57.83i |
    | 5 | 0.95 | 0.05 | -1 ± 114.04i | -1.0000 ± 114.86i |
    | 0.01 | 0.06 | 0.0002 | -1 ± 38.46i | -1.21 ± 38.78i |
    | 20 | 0.99 | 0.3 | -1 ± 126.82i | -1.15 ± 127.31i |

    These are all the points where the script finished. The fit is worse where `τ`
    is larger (first row). No computed eigenvalue has a positive real part. In some rows the largest
    real part prints as `0.0` in units of `Γ(CD)`: an eigenvalue so small
    against the largest that the finite differences do not resolve it. The proof
    covers those; the computation does not. At several smaller `τ` the script
    stopped with a division by zero, because probabilities round to 0 or 1.
*   The second root `1 - x`, same script: at every point computed there is a
    positive eigenvalue, close to the prediction; for example at `g = 1`,
    `δ = 0.8`, `τ = 0.01` it is `67.93`, predicted `68.17`, in units of `Γ(CD)`.
    Not part of the claim.
*   `de.py`, 120 digits: the mixed equilibrium of Doraszelski and Escobar
    (2010), Example 2, read as a one-recall profile, has nearby rest points with
    a positive eigenvalue (`16.2`, `21.9` and `18.7` in units of `Γ(CC)` at
    `(g, δ, τ) = (1, 0.8, 0.05)`, `(0.1, 0.4, 0.005)`, `(5, 0.95, 0.2)`). Not part
    of the claim.
