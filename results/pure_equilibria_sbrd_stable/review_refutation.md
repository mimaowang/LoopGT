# Refutation attempt: `pure_equilibria_sbrd_stable`

Explorer run `20261216T120257Z-explorer-claude-code-4b5d`. Read: `claim.md`, the
domain's `Setup.lean`, `AGENTS.md` and the two prompts. Not read: the claim's Lean
files, `evidence.md`, earlier reviews, other runs, and the sources themselves. What
`claim.md` says about the literature was therefore not checked.

No counterexample was found. Parts 1, 3 and 4 were tested in exact arithmetic on
finitely many instances. Part 2 was tested in floating point of high precision:
that evidence is L5 and proves nothing.

## Reading

An instance is valid if `I >= 2`, `n >= 1` and `0 <= δ < 1`; payoffs are any reals
and the recall is any `m >= 0`.

1.  For every valid instance and every pure strategy profile `θ`: (`θ` is a subgame
    perfect equilibrium at `τ = 0` against stationary `m`-recall deviations, and the
    derivative of `M` at `θ` is injective for some reference actions with positive
    probability) if and only if, for all `i`, all `s` and all `a` not played,
    `V^i_{a|s}(0; θ) < V^i_{played|s}(0; θ)`.
2.  For every valid instance and every regular pure equilibrium `θ`: there is `r > 0`,
    for all `ε > 0` there is `τ₀ > 0`, for all `τ` in `(0, τ₀)` there are `p` and
    `c > 0` with: `p` is the only rest point within `r` of `θ`; it is linearly stable
    for the field with `Γ`; `|x(t) - p| <= exp(-c t) |x(0) - p|` for all `t >= 0` and
    every solution that stays in the strategy profiles and starts within `r` of `θ`;
    and `p`, its payoffs and its regret at `τ = 0` are within `ε`. So `r` depends
    neither on `ε` nor on `τ`, `c` may depend on both, and the constant in front of the
    exponential is exactly 1, in the maximum norm.
3.  "Exact potential, regular game, some pure equilibrium" implies "some regular pure
    equilibrium"; the converse fails for some valid instance; and some valid instance
    satisfies the first condition.
4.  `m = 1`, all `g > 0`, all `δ` in `(g/(1+g), 1)`: Nash reversion is a regular pure
    equilibrium, and some other equilibrium of the same game is not regular.

Two points of reading:

*   A solution that starts within `r` of `θ` may leave that ball, since the bound is
    around `p` and not around `θ`. The claim does not say otherwise. The bound then
    needs the contraction on a slightly larger ball, which a smaller `r` gives.
*   "Linearly stable" was tested as `claim.md` words it. The Lean definition is in a
    claim file that this run did not open.

## Instances that satisfy the hypotheses

*   Smallest: `I = 2`, one action. The only profile is a regular pure equilibrium and
    the only rest point, and part 2 is trivial.
*   Not trivial: the Prisoners' dilemma with `g = 1`, `δ = 3/4`, `m = 1`, Nash
    reversion. The differences of action values (played minus other) are, for each
    player, `2` after `CC` and `1` after `CD`, `DC`, `DD`. The Jacobian of `M` has rank
    16 of 16. So the hypotheses of parts 1, 2 and 4 hold.
*   In the same game the profile in which player 0 plays `C` with probability
    `1, 2/3, 1/3, 0` after `CC, CD, DC, DD`, and player 1 with `1, 1/3, 2/3, 0`, makes
    both actions equally good for both players in every state. It is an equilibrium,
    and the Jacobian of `M` has rank 12 of 16: the game is not regular.
*   Hypothesis of Theorem 3, as `claim.md` words it: the Prisoners' dilemma at `δ = 0`.
    `D` is better than `C` by exactly `g` in every state at every profile, so "always
    `D`" is the only equilibrium, and it is strict. The stage game has an exact
    potential.

Commands: `python3.10 -B epsilon.py` and `python3.10 -B exact.py`.

## Attempts

All scripts are in `runs/20261216T120257Z-explorer-claude-code-4b5d/scripts/` and run
from that folder; their outputs are one level up. Versions: Python 3.10.11, mpmath
1.3.0. `model.py` is an implementation of the Setup written for this run.

**Parts 1, 3, 4, exact** (`python3.10 -B exact.py`, Python fractions, seeds 1 and 3
in the script; output `exact.txt`):

| Test | Instances | Violations |
|---|---|---|
| Part 1, `(I,n,m)` = (2,2,0), (2,3,0), (3,2,0), (2,1,0), (2,1,1), (3,1,2): all pure profiles | 292 games, 1852 profiles, 459 equilibria, 170 regular | 0 |
| Part 1, (2,2,1): sampled profiles | 14 games, 586 profiles, 51 equilibria, 22 regular | 0 |
| Part 1, (2,3,1): sampled profiles | 2 games, 6 profiles, 1 equilibrium, 0 regular | 0 |
| Part 3, `δ = 0`, `g` in {1/100, 1/2, 1, 7}, `m` in {0, 1, 2} | 240 random mixed profiles | 0 |
| Part 4, `g` from 1/1000 to 1000, `δ` from just above the threshold to near 1 | 42 pairs, two mixed equilibria each | 0 |

*   Payoffs in part 1 were integers from -2 to 2, so ties were frequent. Equilibrium was
    decided by brute force over all pure stationary deviations, and regularity by the
    exact rank of the full Jacobian, not by the formula that the claim suggests. For
    (2,3,1) equilibrium was decided by the one-shot criterion instead. That row says
    little.
*   For part 4 the mixed equilibria lie on a line. Its end point has
    `P(C) = 1, 1 - g(1-δ)/δ, g(1-δ)/δ, 0`, indexed by (other's action, own action) =
    `CC, DC, CD, DD`; the two middle values lie in `[0, 1]` exactly when
    `δ >= g/(1+g)`. At and just below the threshold Nash reversion is not strict, as the
    claim implies.

**Part 2, contraction** (`python3.10 -B sink.py 1`, output `sink.txt`, then
`python3.10 -B followup.py 1`, output `followup.txt`, which repeats it and continues the
rows that its digit limit cut short). The aim was a point `x` of a ball fixed before `τ`
at which the distance to `p` does not shrink. `κ` is the largest value found of
`|B̃(x) - p| / |x - p|`. If `κ < 1` on the ball, part 2's uniqueness and its bound follow
there with `c = (1 - κ) min Γ`. "Speed" is the largest value found of the outward
speed, without the weight, at a largest coordinate of `x - p`, divided by `|x - p|`. A
speed `>= 0` as `τ → 0` would be a sign against the bound.

*   40 strict equilibria: Nash reversion for five pairs `(g, δ)`, among them `(1, 0.51)`
    just above the threshold, and 35 of random games with `(I,n,m)` = (2,2,0), (3,3,0),
    (2,2,1), (2,3,1), (3,2,1), (2,2,2) and `δ` in {0.3, 0.6, 0.9, 0.97}.
*   25 to 200 points for each equilibrium and `τ`: corners of the ball, points with
    entries equal to 0 (where the entropy has an unbounded derivative), points at
    distances of many orders of magnitude, points next to `p`, and single changed entries.

| `τ` / smallest payoff gap | Largest `κ` | Largest speed | Rows with `κ >= 1` | Rows with speed `>= 0` |
|---|---|---|---|---|
| 0.2 | 6.2 | 0.13 | 8 of 40 | 1 of 40 |
| 0.1 | 1.7 | -0.94 | 2 of 40 | 0 |
| 0.05 | 0.18 | -1.0 | 0 | 0 |
| 0.02 | 6.8e-10 | -1.0 | 0 | 0 |

The failures at 0.2 are no counterexample: the claim is about small `τ` only, and all
of them disappear with the ball unchanged.

**Part 2, linear stability** (`sink.txt`): 29 of the 40 equilibria, with the derivative
of the full field including that of `Γ`. All 97 spectra computed have negative real
parts, the largest `-0.72 min Γ`. For 12 more, with `min Γ < 1e-50`, only the row sums of
the derivative of `B̃` were computed; all are below 1, which by Gershgorin gives the same
sign.

**Part 2, trajectories** (`python3.10 -B flow.py`, output `flow.txt`, seed 5): (SBRD) with
`Γ`, Runge-Kutta of order 4, up to time `3 / min Γ`, six starts each, for 10 runs: Nash
reversion at two `τ`, four random equilibria with `m = 0` and four with `m = 1`. With
`c = min Γ / 2`, `|x(t) - p| exp(c t) / |x(0) - p|` stayed below 1 in all. Only instances with
`min Γ >= 0.0015` can be integrated in this way, so smaller `τ` rests on the contraction
test alone. One planned instance, `g = 2`, `δ = 0.8`, was left out for this reason.

**Part 2, regret and payoffs of `p`** (`epsilon.txt`): 11 equilibria, regret against all
pure stationary deviations. At `τ` = 0.02 of the gap both are below 1e-20.

**By hand, not a proof.** Three ways in which part 2 could fail were looked at.

*   *Unbounded entropy derivative.* The entropy is concave, so its difference between `x`
    and `p` is at most a constant times `|x - p| log(1 / min p)`, of order `|x - p| / τ`. The
    logit multiplies this by a factor exponentially small in `1/τ`. It matters that one
    end is `p`: between two arbitrary points the ratio is unbounded, as `claim.md` says.
*   *The weights.* `Γ(s)` multiplies a whole row and is positive for `τ > 0`, so it changes
    the rate and not the sign.
*   *Degenerate cases.* One action, `m = 0` and `δ = 0` cause no problem.

Remark in `claim.md` checked: for `g = 1`, recall 0, the gain from `D` is `g` whatever the
other plays, so the rest point has `P(C) = 1/(1 + exp(1/τ))`, 0.269 at `τ = 1`. Correct.

**Discarded outputs.** Earlier versions of `sink.py` reported very large `κ` at a few
points. These were rounding errors: `x` equalled `p` up to the 120 digits used. The script
now sets its precision from the smallest entry of `p`.

**Not covered.** More than three players, more than three actions, `m >= 3`, irrational
payoffs, and a certified (interval) bound on `κ`. Points were sampled, so a small bad
region in a ball could have been missed.

## Counterexample

none found

HYPOTHESES: satisfied
REFUTATION: none
