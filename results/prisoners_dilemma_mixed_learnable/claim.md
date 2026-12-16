# Claim: a mixed equilibrium of the repeated Prisoners' dilemma that is linearly stable

Model: the sealed Setup of `algorithmic_collusion`, unchanged, at recall
`m = 1`. It is the model of Á. Cartea, P. Chang, J. Penalva and H. Waldon,
Games and Economic Behavior 157 (2026) 1-21 ([CCPW26]), and the game is the
repeated Prisoners' dilemma of their Appendix B (`prisonersDilemma g δ 1`): the
player named first gets `1` at `CC`, `-g` at `CD`, `1 + g` at `DC` and `0` at
`DD`; both discount with `δ`. With recall 1 the state is the last action
profile. `G^∞_1(0)` is the unperturbed game, and (SBRD) is the mean dynamics of
the learning rule for the logit parameter `τ > 0`:
`θ̇^i_s = Γ(s) (B̃^i_s(τ; θ) - θ^i_s)`, where `B̃` is the logit of the action
values and `Γ` the stationary distribution of the states when everyone plays
`B̃`. A rest point is *linearly stable* (`IsLinearlyStable`) if the vector field
has a derivative there within the set of strategy profiles and every eigenvalue
of it on the tangent space (arrays whose entries sum to 0 for each player and
state) has a negative real part. The vector field, the tangent space and the set
of strategy profiles are those of the sealed challenge
`algorithmic_collusion@mixed_equilibria_unstable`.

## Statement

`Stmt_prisonersDilemmaMixedLearnable` in
`lean/LoopGT/Domains/AlgorithmicCollusion/Claims/PrisonersDilemmaMixedLearnable.lean`.
Hypotheses of every part: `g > 0`, `0 <= δ < 1` and recall exactly 1. Parts 1 and
3 also assume

    (*)   4 g (1 - δ) < δ (1 + g (1 - δ)).

Part 2 takes `δ` close to 1 instead, and part 4 does not assume (*): it concludes
it, up to equality.

For every `g > 0`, (*) holds for all `δ` close enough to 1; `δ > (1+3g)/(2+3g)`
suffices. At `g = 1` it is `δ > 3 - √5 = 0.763...`.

1.  **A stable mixed equilibrium.** Under (*) the game `G^∞_1(0)` has a subgame
    perfect equilibrium `θ` that is regular ([CCPW26], Definition 4) and not
    pure, such that
    *   for every `r > 0` there is a `τ₀ > 0` such that for every
        `τ ∈ (0, τ₀)` (SBRD) has a rest point within `r` of `θ`; and
    *   there are `r > 0` and `τ₀ > 0` such that for every `τ ∈ (0, τ₀)`
        *every* rest point within `r` of `θ` is linearly stable.
2.  **Patient players.** For every `g > 0` there is a `δ₀ < 1` such
    that for every `δ ∈ (δ₀, 1)` the game has an equilibrium that is not pure
    and that has, for every `r > 0`, a `τ₀ > 0` such that for every
    `τ ∈ (0, τ₀)` some rest point within `r` of it is linearly stable. This is
    the affirmative answer to `prisoners_dilemma_mixed_learnable`, a question
    that the domain's survey proposed and its review dropped as already answered
    (below, "The question").
3.  **Its form.** The equilibrium of part 1 is `mixAfterCD g δ x y`: both
    players play `C` after `CC` and `D` after `DC` and `DD`; after `CD` player 0
    (who played `C`) plays `C` with a probability `x ∈ (1/2, 1)` and player 1
    (who played `D`) with a probability `y ∈ (0, 1)`.
4.  **The condition is the right one for this form, up to equality.** If a
    profile `mixAfterCD g δ x y` with any `x, y ∈ (0, 1)` is a subgame perfect
    equilibrium, then `4 g (1 - δ) <= δ (1 + g (1 - δ))`.

## What it does not say

*   **No part of the question of [CCPW26] on regular games.** They ask (Section
    4.3) whether mixed equilibria can be learned in a *regular* repeated
    potential game, one in which every equilibrium is regular, and conjecture
    that they cannot. The equilibrium here is regular and the stage game has an
    exact potential, but the game is not regular at *any* `(g, δ)` that satisfies
    (*), so the claim settles no case of their question. The reason: (*) says
    `g(1-δ)(4-δ) < δ`, and `4 - δ > 1`, so `(1-δ)g < δ`. Then Theorem 1 of
    Bhaskar, Mailath and Morris (2008), with their loss equal to `g`, gives a
    continuum of completely mixed equilibria with one-period memory, and an
    equilibrium that is not isolated from others of this kind is not regular
    (`evidence.md`). This remark is an argument in prose; it is not part of the
    Lean theorem. The conjecture as stated is refuted by
    `mixed_equilibria_unstable_refutation`, in another game.
*   **No new outcome from `CC`.** The equilibrium mixes after `CD` only. From `CC`
    the players cooperate for ever, as they do under Nash reversion, with the
    same payoffs; the mixing is off that path.
*   **Nothing about the stochastic process.** The claim is about rest points of
    (SBRD). That smooth fictitious play (SFP) then converges to such a rest
    point with positive probability is the usual conclusion from linear
    stability ([CCPW26] draw it in their proof of Theorem 3), but the Setup does
    not define the probability measure on paths and nothing here proves it.
*   **No size.** It gives no bound on `r`, on `τ₀`, on the basin of attraction or
    on the speed. The speed is low: the eigenvalues that belong to the state `CD`
    carry the factor `Γ(CD)`, which is tiny for small `τ` (`evidence.md`).
*   **Not the only equilibrium of this form.** If `x` solves the equation of
    indifference, so does `1 - x`. The claim is silent on the second one; it is a
    saddle in our computations (`evidence.md`, L5). So the sign of `x - 1/2`
    matters, and "mixed equilibria are learned" is false in general.
*   Recall `m >= 2` and `δ` at equality in (*) are not covered.

## Baseline and what is new

*   **The question.** [CCPW26], Section 4.3, say that their Theorem 3 "does not
    say if mixed equilibria can be learned in a regular repeated potential
    game", conjecture that they cannot, and leave it as "an open question beyond
    the scope of this paper". P. Chang's thesis (Oxford 2025, p. 45) repeats it.
    That question is not answered here (above). The first version of this
    domain's survey proposed another one, for the source's own example: can a
    mixed equilibrium of the Prisoners' dilemma with patient players be stable?
    The review of that survey had already sketched the answer, yes, with this
    equilibrium and the `2 × 2` Jacobian after `CD`
    (`domains/algorithmic_collusion/frontier_review_agent.md`), and dropped the
    question, which is not on the domain's list of open questions. This result
    proves that answer, with the exact condition (*), its converse (part 4),
    regularity, and stability of every rest point near the equilibrium.
*   **Nearest result, of this project.** `mixed_equilibria_unstable_refutation`
    (sealed, review level `agent`): in one asymmetric two-player potential game
    with numerical payoffs, `m = 1` and `δ = 1/2`, rest points near one mixed
    equilibrium are *not linearly unstable*. New here: linear *stability* (no
    eigenvalue on the imaginary axis), for *every* rest point near the
    equilibrium, in the source's own symmetric example, for every gain `g > 0`
    and an explicit range of `δ` up to 1, with the threshold of this form of
    equilibrium. The method is that of the earlier proof, with parameters.
*   **Without recall the answer is the opposite.** J. Hofbauer and E. Hopkins,
    Games and Economic Behavior 52 (2005) 133-152, Theorems 4.6 and 4.9: under
    the logit dynamics a mixed equilibrium of a two-player rescaled partnership
    game (which includes potential games) is unstable for small perturbations.
    Stable mixed equilibria are known for other one-shot games (their Theorem
    4.5 for rescaled zero-sum games), so stability of a mixed equilibrium is not
    new in itself.
*   **Nor is it new in stochastic games.** Y. Geng, X. Chen, W. Barfuss, L. Liu,
    X. Wang, S. Tang and F. Fu, arXiv:2601.07142v2, study actor-critic learning
    with entropy regularisation. Their Proposition 1 is a criterion for the
    stability of an interior equilibrium at a given exploration rate, and in
    their computations a constant-sum, two-state Matching Pennies game converges
    to a mixed equilibrium with exploration and not without. Another learning
    rule, and no mixed equilibrium of a repeated Prisoners' dilemma.
*   **Mixed equilibria of this very game.** U. Doraszelski and J. F. Escobar,
    Theoretical Economics 5 (2010) 369-402, Example 2, already have a regular
    mixed equilibrium of the repeated Prisoners' dilemma with the same payoffs:
    both players mix after `CC`, with probability `√(g/(δ(1+g)))` on `C`, and
    defect otherwise. They prove it regular in a game with two states (`on`
    while every past profile was `CC`, `off` afterwards), not with the four states
    used here. So a regular mixed equilibrium with one-period memory is
    not new. They do not study learning, and in our computations that
    equilibrium is a saddle of (SBRD) (`evidence.md`, L5). V. Bhaskar, G. J.
    Mailath and S. Morris, Review of Economic Dynamics 11 (2008) 515-528,
    Theorem 2: their completely mixed one-memory equilibria are not limits of
    one-memory equilibria of the perturbed game, for generic shocks. No conflict:
    the equilibrium here mixes in one state only.
*   **The opposite expectation.** G. Ashkenazi-Golan, D. Mergoni Cecchelli, E.
    Plumb and C. Possnig, arXiv:2411.12725v3, Section 6, remark, for other
    learning rules and without proof, that strategies in which a player is
    indifferent "are not natural candidates for learning algorithms".
*   **Other learning rules.** R. Zhang, Z. Ren and N. Li, arXiv:2106.00198v5,
    Theorem 4 and Remark 2: fully mixed equilibria of Markov potential games are
    unstable under gradient play. The game here is no Markov potential game
    (`markov_potential_characterisation`). C. Possnig (working paper, 2026),
    Theorems 1 and 2: for actor-critic learning, asymptotically stable rest
    points are learned with positive probability and linearly unstable ones are
    not. That is why stability is the question; it is not a theorem about (SFP).
*   No source found shows a mixed equilibrium of a repeated Prisoners' dilemma
    that is stable under smooth fictitious play or (SBRD). Could not be read in
    full: Dutta and Siconolfi (2010), whose abstract announces a
    characterisation of the totally mixed equilibria with one-period memory; and
    Ellison and Fudenberg (2000), on one-shot games. The first might contain
    facts on the existence of mixed equilibria, not on learning as far as the
    abstract says.

## Why a standard argument does not already give it

The one-shot argument says the opposite. With the continuation payoffs held
fixed, the `2 × 2` game after `CD` is of coordination type: each player gains
more from `C` if the other plays `C` more often. That gives a saddle, as in
Hofbauer and Hopkins. But in (SBRD) the continuation payoffs move with the
beliefs. If player 1 plays `D` after `CD` while player 0 plays `C`, the state is
`CD` again, and the value of that state to player 1 rises with `x`. For
`x > 1/2` this effect outweighs the direct one and reverses the sign for player 1
alone. The two cross effects then have opposite signs, the eigenvalue pair is
complex, and smoothing puts it to the left of the imaginary axis.
