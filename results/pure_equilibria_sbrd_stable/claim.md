# Claim: near every regular pure equilibrium the learning dynamics (SBRD) have a sink for small τ

Model: the sealed Setup of `algorithmic_collusion`, unchanged. It is the model
of Á. Cartea, P. Chang, J. Penalva and H. Waldon, Games and Economic Behavior
157 (2026) 1-21 ([CCPW26]): `I >= 2` players with the same finite, nonempty
action set repeat a stage game with payoffs `u^i` forever and discount with
`δ ∈ [0, 1)`. With recall `m >= 0` the state `s` is the list of the last `m`
action profiles, and a strategy profile `θ` gives each player a mixed action in
every state. `V^i_{a|s}(τ; θ)` is the action value: the payoff of playing `a` now
and `θ` afterwards, where every player also gets `τ` times the entropy of their
mixed action in every period. `G^∞_m(0)` is the unperturbed game, `τ = 0`. The
mean dynamics of the learning rule, state-dependent smooth fictitious play (SFP),
are, for `τ > 0`,

    (SBRD)   θ̇^i_s = Γ(s) (B̃^i_s(τ; θ) - θ^i_s),

where `B̃^i_s(τ; θ)` is the logit, with parameter `τ`, of the action values
`V^i_{a|s}(τ; θ)`, and `Γ > 0` is the stationary distribution of the states when
everyone plays `B̃(τ; θ)`.

Terms. An equilibrium is an `m`-recall subgame perfect equilibrium of
`G^∞_m(0)`. It is *regular* if it satisfies [CCPW26], Definition 4
(`IsRegularEquilibrium`: the derivative of their map `M` is injective there), and
the game is regular if all its equilibria are (Definition 5). A profile is *pure*
if all its probabilities are 0 or 1, in every state. Distances are the largest
difference of two entries. A rest point is *linearly stable* (`IsLinearlyStable`,
of the sealed claim `prisoners_dilemma_mixed_learnable`) if the vector field of
(SBRD), with its weights `Γ`, has a derivative there within the set of strategy
profiles and every eigenvalue of it on the tangent space has a negative real part.

## Statement

`Stmt_pureEquilibriaSbrdStable` in
`lean/LoopGT/Domains/AlgorithmicCollusion/Claims/PureEquilibriaSbrdStable.lean`.

1.  **Regular means strict.** In every valid instance a pure strategy profile `θ`
    is a regular equilibrium if and only if it is strict: in every state, also in
    those that play from `θ` never reaches, every other action of every player has
    a strictly lower action value at `τ = 0`.
2.  **The sink.** In every valid instance, for every regular pure equilibrium `θ`
    there is a radius `r > 0` such that for every `ε > 0` there is a `τ₀ > 0` such
    that for every `τ ∈ (0, τ₀)` there is a `p` with these properties:
    *   `p` is a rest point of (SBRD) within `r` of `θ`, and the only one there;
    *   `p` is linearly stable;
    *   there is a rate `c > 0` such that every solution `x` of (SBRD) on
        `[0, ∞)` with `x(0)` within `r` of `θ` satisfies
        `|x(t) - p| <= exp(-c t) |x(0) - p|` for all `t >= 0`;
    *   `p` is within `ε` of `θ`, its continuation payoffs in `G^∞_m(0)` are
        within `ε` of those of `θ` in every state, and it is an `m`-recall
        `ε`-subgame perfect equilibrium of `G^∞_m(0)`.

    The radius `r` does not depend on `τ`. The rate `c` may depend on `τ`. A solution
    is a path of strategy profiles: it stays in that set at all times.
3.  **A strictly weaker hypothesis.** "The game has a regular pure equilibrium"
    is strictly weaker than the hypothesis of [CCPW26], Theorem 3: "the stage game
    has an exact potential, the game is regular, and it has a pure equilibrium".
4.  **The Prisoners' dilemma of [CCPW26], Appendix B**, with recall exactly 1:
    payoffs `1` at `CC`, `-g` and `1 + g` at `CD`, `0` at `DD`. For every `g > 0`
    and every `δ ∈ (g/(1+g), 1)` the Nash-reversion profile (`C` after `CC`, `D`
    otherwise) is a regular pure equilibrium to which part 2 applies, while the
    game is not regular. So Theorem 3 of [CCPW26] does not apply there.

Hypotheses of parts 1 and 2: validity of the instance (`I >= 2`, at least one
action, `0 <= δ < 1`) and nothing else. No potential function, no regularity of the
game, any number of players and actions, any recall.

## What it does not say

*   **Nothing about the stochastic process.** [CCPW26], Theorem 3, says that play
    from (SFP) converges to such a `p` with positive probability. The Setup has no
    probability measure on the paths of (SFP), and this claim is about (SBRD)
    only. The remark at the end says what would be needed.
*   **It does not repair Theorem 2 of [CCPW26]** (convergence with probability one)
    and does not show that it fails.
*   **No sizes.** No bound on `r`, `τ₀` or `c`. The rate can be extremely small: a
    state to which play from `θ` never returns, once it has left it, has near `θ` a
    weight `Γ(s)` that is exponentially small in `1/τ`, and in the examples computed
    the slowest rate is about the least weight (`evidence.md`).
*   **Only small `τ`.** For larger `τ` there need not be a rest point near `θ`. In the
    Prisoners' dilemma below with `g = 1` and recall 0 the only rest point plays `C`
    with probability `1/(1 + exp(1/τ))`, about 0.27 at `τ = 1`.
*   **Existence of solutions** of (SBRD) is not part of the claim. The bound is for
    every solution there is; the constant one at `p` is one.
*   **Existence of a regular pure equilibrium** is a hypothesis. Part 1 turns it
    into finitely many strict inequalities.
*   **The case `g/(1+g) < δ` with recall `m >= 2`** is covered by part 2 where Nash
    reversion is strict, but that the game is not regular is proved for `m = 1`
    only.
*   The instance that shows in part 3 that some game meets the hypothesis of
    Theorem 3 is the Prisoners' dilemma at `δ = 0`. The claim does not say how
    often that hypothesis holds for `δ > 0`, and does not decide the remark in
    [CCPW26], footnote 12, that almost all games are regular.

## Baseline: what is known

*   **[CCPW26], Theorem 3 and its proof.** The proof of Theorem 3 takes from Lemma
    8 a rest point near every regular equilibrium, and from Lemma 10, by
    Gershgorin's theorem, that at a rest point near a pure equilibrium of a regular
    game the eigenvalues of `B̃(θ) - θ`, *without* the weights `Γ`, have negative
    real parts. So existence, and stability without the weights, are already there,
    and the arguments for both use the regularity of `θ` only. Proposition 2.2 (p. 9)
    says that for small `τ` every rest point of (SBRD) is an `m`-recall `ε`-subgame
    perfect equilibrium of `G^∞_m(0)`, without a potential. So **the last property of
    part 2 is known** too. To pass to (SBRD)
    footnote 23 appeals to Proposition 1, a Lyapunov function, which rests on Lemma
    1 (a repeated potential game is a Markov potential game). Lemma 1 fails for
    most repeated potential games (the sealed claim
    `markov_potential_characterisation`), so the printed proof has a gap.
*   **U. Doraszelski and J. F. Escobar**, Theoretical Economics 5 (2010) 369-402,
    Proposition 1, for stochastic games: every strict equilibrium is regular, and
    every regular equilibrium is quasistrict. For a pure profile quasistrict means
    strict. **Part 1 is therefore known**; the claim proves it for this Setup.
    [CCPW26], footnote 18 (p. 12), cites the proposition for "strict implies regular".
*   **V. Bhaskar, G. J. Mailath and S. Morris**, Review of Economic Dynamics 11
    (2008) 515-528, Theorem 1: a continuum of mixed equilibria with one-period
    memory in the repeated Prisoners' dilemma. That the games of **part 4** are not
    regular follows from it. The claim proves it in Lean from one line of these
    equilibria.
*   **L. Cianfanelli and G. Como**, arXiv:2307.03507v2, Theorem 1: in one-shot
    population games every strict equilibrium is the limit of asymptotically stable
    rest points of the logit dynamics as the noise vanishes. This is **part 2 for
    one-shot games**, for payoffs that do not depend on the noise and without weights.
    The theorem does not state uniqueness or a basin of fixed size, but both follow
    from their Lemma 3: for small noise the logit response maps a fixed neighbourhood
    of the equilibrium into itself, and it extends to zero noise as a continuously
    differentiable map whose derivative in the profile is zero there.
*   **G. Ashkenazi-Golan, D. Mergoni Cecchelli, E. Plumb and C. Possnig**,
    arXiv:2411.12725v3, for repeated games and equilibria with finite recall, locally
    and with high probability. Theorem 4.1: the greedy policy of independent
    Q-learning that starts near the values of a pure strict subgame perfect
    equilibrium is that equilibrium at all times. Theorem 5.2: a family of gradient
    rules converges to the class of profiles that agree with an essentially strict
    equilibrium at the histories that it reaches, not to the profile itself. These
    are results about the learning process, for other rules; no smooth fictitious
    play and no logit response.
*   **A. Giannou, K. Lotidis, P. Mertikopoulos and E.-V. Vlatakis-Gkaragkounis**,
    NeurIPS 2022, arXiv:2210.08857, Theorem 3: in stochastic games that stop at
    random, a policy gradient method converges locally, with high probability, to
    deterministic Nash policies. Another learning rule, without entropy.

We found no source that has the whole of part 2 for (SBRD), or for another logit
dynamic in repeated or stochastic games.

## What is new

*   Part 2 for (SBRD) itself, with the weights `Γ`, in every repeated game of the
    Setup. It keeps every property that Theorem 3 of [CCPW26] asserts of the limit
    of play, and needs neither Proposition 1 nor Lemma 1.
*   A ball whose radius does not shrink as `τ → 0`, in which the rest point is the
    only one and which lies in its basin. [CCPW26] say that the rest point is
    isolated and asymptotically stable for each `τ`, the first because a regular
    game has finitely many rest points. They show basins of the Prisoners' dilemma
    in figures, computed without the weights (Appendix B).
*   The hypothesis is strictly weaker, and the difference matters in the source's own
    example. Its Corollary 1, on Nash reversion with recall 1, also assumes a regular
    game. In its Prisoners' dilemma with recall 1 the game is not regular at any `δ`
    above the threshold at which Nash reversion sustains cooperation, so neither
    Theorem 3 nor Corollary 1 covers the example there.

## Why a standard argument does not give it at once

Once the rows of the linearisation of `B̃(θ) - θ` are strictly diagonally dominant,
positive row weights do not change that, so the step of footnote 23 is short
without a Lyapunov function. That step is not the main work. The one-shot theorems
assume payoffs that are smooth in `θ` up to the boundary of the simplex and
independent of the noise. Here the action values contain `τ` times the discounted
entropy of future play, whose derivative is unbounded at the boundary of the simplex,
where some action has probability 0. If `m >= 1`, `δ > 0` and there are at least two
actions, the smoothed best response therefore has no bounded derivative on any ball
around `θ`, and its limit as `τ → 0` is not covered by those theorems. If `m = 0` or
`δ = 0`, the entropy adds the same constant to all action values of a player in a
state, the logit does not see it, and this obstacle is absent. The proof treats all
cases alike. It uses that the response contracts *towards* profiles whose
probabilities are not too small, and the rest point is one of them.

## Remark, not part of the claim: convergence of (SFP)

M. Benaïm, *Dynamics of stochastic approximation algorithms* (1999), Theorem 7.3: if
`A` is an attractor of a flow with basin `B(A)`, a process follows the flow in the
sense of his condition (24), and some point of `B(A)` is *attainable* (every
neighbourhood of it is visited after every time with positive probability), then the
limit set of the process lies in `A` with positive probability. By part 2 the set
`{p}` is such an attractor and its basin contains the ball of radius `r` around `θ`
in the set of strategy profiles. So positive probability of convergence to `p`
follows **if** two things hold for (SFP): condition (24), and attainability of a
point of the ball. What [CCPW26] argue for, in Theorem 1 and its proof (pp. 17-18), is
that the interpolated process of (SFP) is almost surely an asymptotic
pseudo-trajectory of (SBRD). They do not mention condition (24), which bounds, given
the past, the probability of a later deviation from the flow, nor attainability. We
have proved neither, and the remark claims neither.
