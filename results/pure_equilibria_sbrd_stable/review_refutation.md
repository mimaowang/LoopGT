# Refutation attempt: `pure_equilibria_sbrd_stable`

Run `20261216T112353Z-explorer-claude-code-a662`. Read: `claim.md`, the Setup,
the core predicates and the domain pack. Not read: the claim's Lean files, its
other result files, `notes/`, other runs. The sources cited under "Baseline" were
not checked; novelty is the Reviewer's question.

No counterexample to the Statement was found. Two sentences of `claim.md` outside
the Statement are false as written (end of "Attempts").

## Reading

A valid instance has `I >= 2` players, `n >= 1` actions, `0 <= δ < 1`, any payoffs
and any recall `m >= 0`.

1.  For every valid instance and every pure profile `θ`: (`θ` is an SPE at `τ = 0`
    and the derivative of `M` at `θ` is injective) if and only if every other
    action has a strictly lower action value at `τ = 0`, for every player and in
    every state. For a pure `θ` the reference actions of `M` can only be those
    that `θ` plays.
2.  For every valid instance and every regular pure equilibrium `θ`:
    `∃ r > 0, ∀ ε > 0, ∃ τ₀ > 0, ∀ τ ∈ (0, τ₀), ∃ p` such that `p` is the only
    rest point within `r` of `θ`, is linearly stable for the weighted field, some
    `c > 0` bounds every solution that starts within `r`, and `p` is `ε`-close in
    the three senses listed. `r` is chosen before `ε` and `τ`; `c` may depend on
    `τ` but not on the solution.
    *   "Solution" can mean a path of strategy profiles, or any path of arrays
        that starts within `r` of `θ`. Both readings were tested; the second one
        with Lean's convention `log x = log |x|` off the simplex.
3.  "Some regular pure equilibrium exists" follows from "exact potential, regular
    game, some pure equilibrium" in every valid instance, the converse fails in
    some valid instance, and some valid instance meets the stronger hypothesis.
4.  For every `g > 0` and `δ ∈ (g/(1+g), 1)`, recall 1: Nash reversion is a regular
    pure equilibrium, and some SPE of the same game is not regular.

## Instances that satisfy the hypotheses

*   **Smallest with a choice.** Prisoners' dilemma, `g = 1`, `δ = 0`, `m = 0`,
    `θ = DD`. `D` beats `C` by exactly 1 against each action, so `θ` is strict.
    Here part 2 can be checked by hand: `B̃(τ; θ')` is the same `p` for every
    `θ'`, with `p(C) = 1/(1 + exp(1/τ))`, the only state has weight 1, and (SBRD)
    is `θ̇ = p - θ`, so `|x(t) - p| = exp(-t) |x(0) - p|`.
*   **With recall.** Prisoners' dilemma, `g = 1`, `δ = 3/4`, `m = 1`, Nash
    reversion. At `CC`, `C` is worth 4 and `D` is worth 2; in the other states `D`
    is worth 0 and `C` is worth -1. Strict, and regular by exact rank.
*   **Hypothesis of Theorem 3 (part 3).** Prisoners' dilemma, `g = 1`, `δ = 0`,
    `m = 0, 1, 2`: potential `φ(a)` = number of players who play `D`; `D` is
    strictly dominant in every state, so all-`D` is the only SPE, and it is regular.
*   **Degenerate.** With `n = 1` the only profile is strict vacuously and regular,
    and part 2 is trivial. The two sides of part 1 agree there.

## Attempts

Scripts are in `runs/20261216T112353Z-explorer-claude-code-a662/scripts/`, written
from the Setup alone. Python 3.11.10, numpy 2.4.6, scipy 1.17.1, sympy 1.14.0,
mpmath 1.3.0 with gmpy2 2.3.2. Below, `S` is that folder and `python` is the one in
the run's `venv`.

**Part 1, exact rationals.** `python S/part1_exact.py SEED 100`, seeds 1 to 4.
400 games with integer payoffs from small ranges, so that ties are common;
`(I, n, m)` among (2,2,0), (2,2,1), (2,2,2), (2,3,0), (2,3,1), (3,2,0), (3,2,1),
(2,1,1), (2,1,2), (3,1,0); `δ` in {0, 1/3, 1/2, 2/3, 3/4, 9/10, 99/100}. All pure
profiles where there are at most 256, otherwise 12 found by best replies. SPE was
decided by policy iteration, not by the one-shot deviation principle, and
regularity by the exact rank of the whole Jacobian of `M`. Of 12,640 profiles, 898
are regular and strict, 1,190 are SPE but neither, 10,552 are not SPE and not
strict. No mismatch.

**Part 2, by hand.** The natural ways to fail were examined: the infinite slope of
the entropy at zero entries, the vanishing weights, and a radius that shrinks with
`τ`. Within a fixed small ball every wrong action has a logit probability of at
most `exp(-const/τ)`. Between `x` and `p` the entropy changes by at most about
`|x - p|/τ`, because the entries of `p` are at least `exp(-const/τ)`. So
`q = |B̃(x) - p| / |x - p|` tends to 0 uniformly on the ball, and every largest
coordinate of `x - p` then shrinks at a rate of at least `(1 - q) min Γ > 0`. This
sketch is no proof; it says why the searches below were expected to fail.

**Part 2, search at high precision (L5).** `python S/part2_search.py SEED 60`,
seeds 1 to 9.

*   540 random games with a strict pure equilibrium (strictness exact), `δ` from 0
    to 19/20. A limit on digits left 525 of them to test. By `(I, n, m)`: 57
    (2,2,0), 266 (2,2,1), 67 (2,2,2), 61 (2,3,0), 40 (2,3,1), 34 (3,2,1). In 69
    the play of `θ` depends on the state. Games whose largest loss from a wrong action
    is over 12 times the least were left out, to limit the digits.
*   For each game one radius, `r = gap (1-δ)² / (8 I n w)`, where `gap` is the
    least loss from a wrong action and `w` the span of the payoffs, and
    `τ = gap (1-δ)/(16 k)`: `k = 1` in 525 games, 4 in 473, 16 in 313, 64 in 103.
*   75,544 points of the balls: vertices, zero entries, points down to distance
    `exp(-2 gap/τ)`, points around `p`, and a quarter of them off the simplex.
    Largest `q`: 3.7e-5 at `k = 1`, 3.0e-24 at `k = 4`, smaller beyond.
*   715 spectra of the weighted linearisation on the tangent space: no eigenvalue
    with a nonnegative real part. The slowest rate was `min Γ` to within 1e-5.
*   `|p - θ|`, the payoff differences and the largest gain from a deviation from
    `p` at `τ = 0` were at most 1.1e-6 at `k = 1` and 1.5e-27 at `k = 4`. The gain
    was not computed for (2,2,2).
*   A first version printed two points with `q > 1`. There `|x - p|` was 8e-90 at
    88 digits, so `x` was `p` up to rounding. Such points are now skipped.

**Part 2, how large the ball can be (L5).** `python S/pd_radius_ode.py`: Nash
reversion at `(g, δ)` = (1, 11/20), (1, 3/4), (1, 9/10), (1/5, 1/2), and
alternation (below) at `δ = 0, 1/2`. The radius at which `q < 1` still holds on the
256 vertices of the ball *grows* to a positive limit as `τ` falls: for (1, 3/4) it
is 0.078, 0.097, 0.105, 0.108, 0.110, 0.111 at `gap/τ` = 5, 10, 20, 40, 80, 160.
These are estimates from vertices, not bounds. At `gap/τ = 5` three of the examples
gave no rest point near `θ`. That fits the claim, which gives no size for `τ₀`.

**Part 2, solutions (L5).** The same script integrates (SBRD) with its weights: 108
solutions in the 9 cases with `min Γ >= 1e-9`. None exceeds
`exp(-c t) |x(0) - p|`, with `c = (1 - q) min Γ`, by more than 2e-16. A first
version also tried weights near 1e-36. Double precision cannot follow those, its
output was discarded, and smaller weights are covered only by the search above.

**Parts 3 and 4.** `python S/part34_exact.py`.

*   Symbolic, for all `g` and `δ`: let each player play `C` with probability
    `x + g/(δ(1+g))` if the opponent's last action was `C`, and `x` otherwise
    (`y` in place of `x` for the second player). Then both are indifferent in all
    four states. These are strategies for `0 <= x, y <= 1 - g/(δ(1+g))`, an
    interval of positive length exactly when `δ > g/(1+g)`. `M` vanishes along this
    family for every choice of reference actions, so its derivative at an interior
    member is not injective, and the game is not regular.
*   Exact, at 35 pairs: `g` from 1/1000 to 1000, `δ` from a relative distance of
    1e-6 above the threshold to 1e-6 below 1. Nash reversion is a strict and
    regular SPE at each, and an interior member of the family is an SPE that is not
    regular. At and below the threshold Nash reversion is not strict. With recall 2
    it is strict at all 35 pairs, as the claim's remark on `m >= 2` expects.
*   The forward direction of part 3 is immediate: in a regular game a pure
    equilibrium is regular.

**Sentences outside the Statement that are false as written.**
`python S/remarks_exact.py`. Neither affects parts 1 to 4.

*   "No sizes": "a state that `θ` leaves at once has a weight `Γ(s)` that is
    exponentially small in `1/τ`". Counterexample: `I = n = 2`, both players get 1
    if their actions match and 0 otherwise, `δ = 0`, `m = 1`; `θ` plays `BB` after
    `AA` and `AA` after every other state. `θ` is strict and regular, and leaves
    both `AA` and `BB` at once. If every wrong action has probability at most `η`,
    each of these states has a weight of at least `k/(1+k)` with `k = (1-η)²`,
    which tends to 1/2 as `τ → 0`. The sentence needs a state to which `θ` never
    returns.
*   "Why a standard argument does not give it at once": the derivative of the
    entropy "is infinite exactly at pure profiles". It is infinite wherever some
    probability is 0, also at the mixed action `(1/2, 1/2, 0)`. "Exactly" should
    go, or the sentence should say "at the boundary of the simplex".

## Counterexample

none found

HYPOTHESES: satisfied
REFUTATION: none
