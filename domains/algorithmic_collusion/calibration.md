# Calibration of `algorithmic_collusion`

The source is Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic
collusion and a folk theorem from learning with bounded rationality*, Games
and Economic Behavior 157 (2026) 1–21 ([CCPW26]): an infinitely repeated game
with `m`-recall strategies, its entropy-perturbed version `G^∞_m(τ)`, the
learning rule state-dependent smooth fictitious play, and the Prisoners'
dilemma of Appendix B. The audit
(`python -m loopgt audit algorithmic_collusion`) is what certifies the
proofs; this file only explains them. Sections follow the order of
`domain.json`.

Notation: `δ = discount`, `m = recallLength`, `P_θ = transitionMatrix θ`,
`V^i(τ; θ) = continuationValue τ θ i`, `V^i_{a|s}(τ; θ) = actionValue τ θ i s a`,
`J^i_s(y) = smoothedObjective τ θ i s y`, `B̃ = smoothedBestResponse`,
`C(τ; y) = entropyCost τ y`.

## `familyNonempty` (nonempty)

`Stmt_nonempty` says that some instance satisfies the standing assumptions
`Instance.Valid`, so results about the family are not vacuously true.

*   **Proof idea.** The witness is the Prisoners' dilemma of Appendix B with
    gain `g = 1`, `δ = 0` and recall `m = 1`: two players, two actions, and
    `0 ≤ δ < 1`.
*   **Helper lemmas.** In `Proofs.lean`: `prisonersDilemma_valid` (the
    Prisoners' dilemma is valid for every `g`, every `m` and every
    `δ ∈ [0, 1)`) and `witness_true` (the witness itself, reused as the
    `Witness` conjunct of every calibration target whose condition is
    `True`).
*   **Hypotheses found unused.** None (the condition of the `Witness` is
    `True`).

## `continuationSeries` (calibration)

`Stmt_continuationSeries` says that for every strategy profile `θ` and
`τ ≥ 0` the continuation payoff, defined by its closed form (A.15)
`V^i(τ; θ) = (1 - δ P_θ)^{-1} ũ^i(θ)`, is the discounted sum (3)
`∑_k δ^k (P_θ^k ũ^i(θ))(s)`, and that the series converges ([CCPW26], (3)
and (A.15)).

*   **Proof idea.** On a strategy profile `P_θ` is a stochastic matrix, so
    its `ℓ^∞` operator norm is at most `1` and `‖δ P_θ‖ ≤ δ < 1`. In the
    Banach algebra of matrices with that norm the geometric series
    `∑_k (δ P_θ)^k` converges, and its sum is a left inverse of
    `1 - δ P_θ`, hence equal to Lean's inverse `(1 - δ P_θ)^{-1}`. Taking
    the entry `(s, s')`, multiplying by `ũ^i_{s'}(θ)` and summing over the
    finitely many `s'` gives the series of the statement.
*   **Helper lemmas.** In `Lemmas/Values.lean`: `IsStochastic` (nonnegative
    entries, rows summing to `1`); `norm_smul_stochastic_lt_one`
    (`‖δ P‖ < 1` in the `ℓ^∞` operator norm); `neumann`
    (`(1 - δ P)^{-1} = ∑_k (δ P)^k`, and it is a two-sided inverse);
    `neumann_entry` (the same series entry by entry);
    `isStochastic_transitionMatrix` (`P_θ` is stochastic on strategy
    profiles), which rests on `sum_profileProb` (the probabilities
    `∏_j θ^j(a^j | s)` of the profiles sum to `1`, by `Fintype.prod_sum`).
    Library lemmas: `summable_geometric_of_norm_lt_one`,
    `geom_series_mul_neg`, `Matrix.inv_eq_left_inv`,
    `Matrix.linfty_opNorm_def`.
*   **Hypotheses found unused.** `0 ≤ τ`: the series converges to the closed
    form for every real `τ`. Of `Instance.Valid`, only `0 ≤ δ` and `δ < 1`
    are used; `2 ≤ I` and `0 < n` are not.

## `bellman` (calibration)

`Stmt_bellman` says that for every strategy profile `θ` and `τ ≥ 0` the
continuation payoffs solve the Bellman equation (A.2),
`V^i_s = ũ^i(θ_s) + δ ∑_{s'} P_θ(s' | s) V^i_{s'}`, and that the continuation
payoff of a state is the `θ^i_s`-average of the action values,
`V^i_s = ∑_a θ^i_{a|s} V^i_{a|s}` (end of Section 3.2).

*   **Proof idea.** The first identity is `(1 - δ P_θ) (1 - δ P_θ)^{-1} = 1`
    applied to `ũ^i(θ)`, with the inverse two-sided by `neumann`. For the
    second, write the probability of a profile `b` as
    `∑_a θ^i_{a|s} · deviationProb(a, b)`: averaging the action values (A.4)
    over `θ^i_s` gives back `ũ^i(θ_s) + δ ∑_{s'} P_θ(s' | s) V^i_{s'}`, since
    the first-period cost `C(τ; θ^i_s)` is multiplied by `∑_a θ^i_{a|s} = 1`.
    That is `V^i_s` by the first identity.
*   **Helper lemmas.** In `Lemmas/Values.lean`: `continuationValue_bellman`
    (the first identity); `lookahead_update` (for any `σ` with
    `∑_a σ_s(a) = 1`, the one-step lookahead
    `ũ^i(θ'_s) + δ ∑_{s'} P_{θ'}(s' | s) V^i_{s'}(τ; θ)` at
    `θ' = (σ, θ^{-i})` equals `J^i_s(σ_s) + C(τ; θ^i_s)`);
    `continuationValue_eq_objective` and
    `continuationValue_eq_sum_actionValue` (the second identity, as the case
    `σ = θ^i`); `profileProb_update` and `sum_mul_deviationProb` (the
    probability of `b` under `(σ, θ^{-i})` is
    `σ_s(b^i) ∏_{j ≠ i} θ^j(b^j | s)`), together with the lemmas of
    `continuationSeries`.
*   **Hypotheses found unused.** `0 ≤ τ`: both identities hold for every real
    `τ`. Of `Instance.Valid`, only `0 ≤ δ` and `δ < 1` are used.

## `noRecallActionValues` (calibration)

`Stmt_noRecallActionValues` says that with no recall, `m = 0`, the action
values of player `i` are her expected payoffs `u^i(a, θ^{-i})` plus a
constant that is the same for every action ([CCPW26], Section 3.3, the
paragraph after Example 1).

*   **Proof idea.** With `m = 0` there is exactly one state `s₀`, the empty
    history, and every profile leads back to it. The continuation part of
    (A.4) is then `δ V^i_{s₀}` weighted by `∑_b deviationProb(a, b) = 1`, so
    the constant is `c = δ V^i_{s₀}(τ; θ) - C(τ; θ^i_{s₀})`.
*   **Helper lemmas.** In `Proofs.lean`: `state_eq_of_recallLength_eq_zero`
    (with `m = 0` every two states are equal). In `Lemmas/Values.lean`:
    `sum_deviationProb` (the probabilities `deviationProb(a, ·)` sum to `1`
    when the other players play mixed actions), through `deviationProb_eq`
    (they are the probabilities of the profile in which `i` plays the pure
    strategy `a`).
*   **Hypotheses found unused.** `0 ≤ τ`, and of `Instance.Valid` all four
    fields: the identity holds for every instance with `m = 0` and every
    real `τ`.

## `smoothedBestResponseMaximizes` (calibration)

`Stmt_smoothedBestResponse` says that for `τ > 0` the logit (8)
`B̃^i_{a|s} = exp(V^i_{a|s} / τ) / ∑_{a'} exp(V^i_{a'|s} / τ)` lies in the
interior of the simplex and is the unique maximiser there of the objective
(7) `J^i_s(y) = y · V^i_{·|s} - C(τ; y)` ([CCPW26], (7), (8) and Section 3.3).

*   **Proof idea.** The logit is positive and sums to `1`, since there is at
    least one action. For the maximum, write
    `V^i_{a|s} = τ (ln B̃_a + ln Z)` with `Z = ∑_{a'} exp(V^i_{a'|s} / τ)`.
    Then `J(y) = τ ln Z + τ ∑_a (y_a ln B̃_a - y_a ln y_a)` for every
    probability vector `y`, and `J(B̃) = τ ln Z`. The Gibbs inequality
    `y ln b - y ln y ≤ b - y` (from `ln x ≤ x - 1`, and trivial at `y = 0`)
    is strict unless `y = b`, so for `y ≠ B̃` the sum is below
    `∑_a (B̃_a - y_a) = 0`. The argument covers every mixed action, the
    boundary of the simplex included (with `0 ln 0 = 0`), which
    `restPointSPE` uses.
*   **Helper lemmas.** In `Lemmas/Logit.lean`: `gibbs_term` and
    `gibbs_term_lt` (the Gibbs inequality for one term, and its strict
    form); `logit`, `logit_pos`, `sum_logit`, `value_eq_log_logit`,
    `objective_eq` and `objective_lt_logit` (the argument above for any
    finite nonempty set of actions); `isInteriorMixed_smoothedBestResponse`
    and `objective_lt_smoothedBestResponse` (the two conjuncts for the
    Setup's `smoothedBestResponse`). Library lemmas:
    `Real.log_le_sub_one_of_pos`, `Real.log_lt_sub_one_of_pos`.
*   **Hypotheses found unused.** `G.IsStrategyProfile θ`: the logit of any
    array of action values is the unique maximiser. Of `Instance.Valid`,
    only `0 < n` is used.

## `stationaryUnique` (calibration)

`Stmt_stationaryUnique` says that for `τ > 0` and every belief `θ` the chain
(12) of the states under the smoothed best response `B̃(τ; θ)` has exactly
one stationary distribution, and that it gives every state a positive
frequency ([CCPW26], Section 4.1, first paragraph).

*   **Proof idea.** Existence holds for every stochastic matrix `P`: `P - 1`
    kills the constant vector, so `det (P - 1) = 0` and some `x ≠ 0` has
    `x P = x`; then `|x| P ≥ |x|` entrywise by the triangle inequality, with
    equal sums, so `|x| P = |x|`, and `|x| / ∑ |x|` is stationary. The logit
    is positive, so every action profile has a positive probability in every
    state. From any state `s` the chain reaches any state `s'` in `m` steps,
    by playing the profiles of `s'` oldest first, so `P^m` has only positive
    entries. A stationary `Γ` is also fixed by `P^m`; if `Γ_{s'} = 0` then
    `∑_s Γ_s P^m(s, s') = 0` forces `Γ = 0`, so `Γ` is positive. For two
    stationary `Γ, Γ'`, let `c = min_s Γ_s / Γ'_s`: then `Γ - c Γ'` is
    nonnegative, fixed by `P^m` and zero somewhere, hence zero, and the sums
    give `c = 1`.
*   **Helper lemmas.** In `Lemmas/Stationary.lean`: `exists_stationary`
    (existence for a stochastic matrix); `eq_zero_of_vecMul_pos` (a
    nonnegative fixed vector of a positive matrix that vanishes somewhere
    is zero); `vecMul_pow_of_vecMul`; `stationary_pos` and
    `stationary_unique` (positivity and uniqueness when some power `P^k` is
    positive); `profileProb_le_transitionMatrix`,
    `pow_transitionMatrix_pathState_pos`, `pathTo`, `pathState_pathTo`,
    `pathState_pathTo_self` and `pow_transitionMatrix_pos` (`P_θ^m` is
    positive when every profile has positive probability, along the path
    that writes `s'` into the window); `profileProb_smoothedBestResponse_pos`
    and `stationary_smoothedBestResponse` (the statement for the smoothed
    best response). In `Lemmas/Logit.lean`:
    `isInteriorMixed_smoothedBestResponse`. Library lemmas:
    `Matrix.exists_mulVec_eq_zero_iff`, `Matrix.exists_vecMul_eq_zero_iff`,
    `Finset.abs_sum_le_sum_abs`.
*   **Hypotheses found unused.** `0 < τ` and `G.IsStrategyProfile θ`: in
    Lean the logit is positive for every real `τ`, `τ = 0` included (where
    `x / 0 = 0` makes every action value `0`, and the logit uniform), and
    for every array `θ`. Of `Instance.Valid`, only `0 < n` is used.

## `restPointIff` (calibration)

`Stmt_restPointIff` says that for `τ > 0` the right-hand side of (SBRD)
vanishes at a strategy profile `θ` if and only if `B̃(τ; θ) = θ`
([CCPW26], Section 4.2, after Proposition 2).

*   **Proof idea.** (SBRD) is `Γ(s) (B̃^i_{a|s}(τ; θ) - θ^i_{a|s})`. By
    `stationaryUnique` the chain under `B̃(τ; θ)` has a stationary
    distribution and it is positive in every state, so the field vanishes
    for it only if `B̃(τ; θ) = θ`. Conversely, at a fixed point the field is
    `0` for every `Γ`.
*   **Helper lemmas.** In `Proofs.lean`: `isRestPoint_iff` (the
    equivalence, reused by `restPointSPE` and `restPointApproxSPE`). In
    `Lemmas/Stationary.lean`: `stationary_smoothedBestResponse`.
*   **Hypotheses found unused.** `0 < τ`, for the reason given under
    `stationaryUnique`. Of `Instance.Valid`, only `0 < n` is used.

## `restPointSPE` (calibration)

`Stmt_restPointSPE` says that for `τ > 0` a strategy profile is an
`m`-recall subgame perfect equilibrium of the perturbed game `G^∞_m(τ)` if
and only if it is a rest point of (SBRD) ([CCPW26], Proposition 2.1).

*   **Proof idea.** Fix player `i` and the others' strategies. When she
    switches from `θ^i` to a stationary `σ`, the performance difference
    identity gives
    `V^i_s(τ; σ, θ^{-i}) - V^i_s(τ; θ) = ∑_{s'} N(s, s') (J^i_{s'}(σ_{s'}) - J^i_{s'}(θ^i_{s'}))`,
    with `N = (1 - δ P_{(σ, θ^{-i})})^{-1}` and `J` the objective (7) at `θ`.
    `N` has nonnegative entries and a diagonal at least `1` (Neumann
    series). So `θ` is a subgame perfect equilibrium if and only if
    `J^i_s(y) ≤ J^i_s(θ^i_s)` for every player, state and mixed action `y`:
    "if" because every term is then `≤ 0`, "only if" by the deviation that
    changes `θ^i` in the one state `s`. By the Gibbs inequality
    (`smoothedBestResponseMaximizes`, which covers the boundary of the
    simplex) this holds exactly when `θ^i_s = B̃^i_s(τ; θ)` everywhere, which
    is a rest point by `restPointIff`.
*   **Helper lemmas.** In `Proofs.lean`: `objective_le_iff_fixed` (no mixed
    action improves `J` at `θ` if and only if `B̃(τ; θ) = θ`). In
    `Lemmas/Values.lean`: `continuationValue_update_sub` (the performance
    difference identity, from `lookahead_update`,
    `continuationValue_eq_objective` and `neumann`); `neumann_nonneg` and
    `one_le_neumann_diag` (entries of the Neumann series);
    `objective_le_of_isSPE` (no one-state deviation is profitable at an
    equilibrium) and `isSPE_of_objective_le` (the converse). In
    `Lemmas/Logit.lean`: `objective_lt_smoothedBestResponse`. In
    `Proofs.lean`: `isRestPoint_iff`.
*   **Hypotheses found unused.** None of the statement's (`0 < τ` is used
    by the Gibbs inequality). Of `Instance.Valid`, `2 ≤ I` is not used.

## `restPointApproxSPE` (calibration)

`Stmt_restPointApproxSPE` says that for every `ε > 0` there is `τ̃ > 0` such
that for every `τ ∈ (0, τ̃)` every rest point of (SBRD) is an `m`-recall
`ε`-subgame perfect equilibrium of the unperturbed game `G^∞_m(0)`
([CCPW26], Proposition 2.2).

*   **Proof idea.** Take `τ̃ = ε (1 - δ) / (ln n + 1)`, with `n` the number of
    actions. A rest point is a subgame perfect equilibrium of `G^∞_m(τ)`
    (`restPointSPE`). For any strategy profile `φ`,
    `V^i(τ; φ) = V^i(0; φ) - (1 - δ P_φ)^{-1} C(τ; φ^i)`, and the entropy
    cost of a mixed action lies in `[-τ ln n, 0]`; the Neumann series has
    nonnegative entries and rows summing to `1 / (1 - δ)`, so
    `V^i(0; φ) ≤ V^i(τ; φ) ≤ V^i(0; φ) + τ ln n / (1 - δ)`. For a deviation
    `σ` of player `i`, `V^i(0; σ, θ^{-i}) ≤ V^i(τ; σ, θ^{-i}) ≤ V^i(τ; θ) ≤
    V^i(0; θ) + τ ln n / (1 - δ)`, and `τ ln n / (1 - δ) < ε` for `τ < τ̃`.
*   **Helper lemmas.** In `Proofs.lean`: `continuationValue_eq_sub` (the
    decomposition above) and `continuationValue_bounds` (the two
    inequalities). In `Lemmas/Values.lean`: `neumann_row_sum`,
    `neumann_mulVec_le` and `le_neumann_mulVec` (a vector between `a` and
    `b` stays between `a / (1 - δ)` and `b / (1 - δ)` under the Neumann
    series). In `Lemmas/Logit.lean`: `entropyCost_nonpos` and
    `neg_le_entropyCost` (the entropy cost lies in `[-τ ln n, 0]`, by the
    Gibbs inequality against the uniform distribution). In `Proofs.lean`:
    `isRestPoint_iff` and `objective_le_iff_fixed`.
*   **Hypotheses found unused.** None of the statement's. Of
    `Instance.Valid`, `2 ≤ I` is not used. The proof gives an explicit
    `τ̃ = ε (1 - δ) / (ln n + 1)`, which depends on the instance only through
    `δ` and `n`, not on the payoffs.

## `equilibriumZero` (calibration)

`Stmt_equilibriumZero` says that if `θ` is an `m`-recall subgame perfect
equilibrium of the unperturbed game and every reference action `a^i_s` has
`θ^i_{a^i_s|s} > 0`, then the map `M` of (25) vanishes at `θ` ([CCPW26],
Section 4.3 and footnote 11).

*   **Proof idea.** The coordinates at the reference actions are
    `∑_a θ^i_{a|s} - 1 = 0`. For the others: at an equilibrium no one-state
    deviation is profitable (as in `restPointSPE`), and with `τ = 0` the
    objective (7) is linear, `J^i_s(y) = y · V^i_{·|s}(0; θ)`. Deviating to a
    pure action `b` shows `V^i_{b|s}(0; θ) ≤ J^i_s(θ^i_s) = V^i_s`, and since
    `θ^i_s` averages the action values to `V^i_s`, every action it plays with
    positive probability has `V^i_{a|s}(0; θ) = V^i_s`. So
    `θ^i_{a|s} (V^i_{a|s} - V^i_{a^i_s|s})` is `0`: either `θ^i_{a|s} = 0` or
    both values equal `V^i_s`.
*   **Helper lemmas.** In `Proofs.lean`: `actionValue_eq_of_isSPE` (at an
    equilibrium of the unperturbed game every action in the support has the
    value of the state). In `Lemmas/Values.lean`: `objective_le_of_isSPE`,
    `pureStrategy` and `isStrategy_pureStrategy`.
*   **Hypotheses found unused.** None of the statement's. Of
    `Instance.Valid`, `2 ≤ I` and `0 < n` are not used.

## `beliefUpdate` (calibration)

`Stmt_beliefUpdate` says that along every path of play the empirical
frequencies (6) follow the update (9),
`θ^i_{n+1}(a | s) = θ^i_n(a | s) + γ^s_{n+1} (1{a^i_n = a} - θ^i_n(a | s))`,
with the learning rate (10) ([CCPW26], (6), (9) and (10)).

*   **Proof idea.** Let `v` be the number of visits to `s` before period `n`
    and `c` the number of those in which player `i` played `a`, so
    `c ≤ v`. If `s_n ≠ s`, neither count moves and `γ^s_{n+1} = 0`. If
    `s_n = s`, the counts become `v + 1` and `c + 1{a^i_n = a}`, and
    `γ^s_{n+1} = 1 / (v + 1)`; then `c / v + (1{·} - c / v) / (v + 1)
    = (c + 1{·}) / (v + 1)` for `v > 0`. Before the first visit, `v = 0`
    forces `c = 0`, the belief is `0` (Lean's `x / 0 = 0`), and both sides
    equal `1{a^i_n = a}`.
*   **Helper lemmas.** In `Proofs.lean`: `card_filter_range_succ` (a count
    over the first `n + 1` periods adds period `n` to the count over the
    first `n`).
*   **Hypotheses found unused.** All four fields of `Instance.Valid`: the
    identity is about counting and holds for every instance. It holds also
    before a state is first visited, where the source assumes every state
    visited (footnote 7).

## `pdPotential` (calibration)

`Stmt_pdPotential` says that the Prisoners' dilemma of Appendix B, with any
gain `g`, any `δ ∈ [0, 1)` and any recall `m`, is a valid instance whose
stage game is an exact potential game, so a repeated potential game, the
class of Theorems 2 to 5 ([CCPW26], Appendix B and Section 5.1).

*   **Proof idea.** Validity is `prisonersDilemma_valid`. The potential is
    `g` times the number of defectors: `φ(CC) = 0`, `φ(CD) = φ(DC) = g`,
    `φ(DD) = 2g`. A unilateral switch from `C` to `D` raises the deviator's
    payoff by `g` whatever the other plays (`1 → 1 + g` and `-g → 0`), and
    raises `φ` by `g`; the identity is checked on all sixteen cases of
    player, profile and new action.
*   **Helper lemmas.** In `Proofs.lean`: `pdPotentialFun` (the potential),
    `pdPotential_aux` (the identity, case by case) and
    `prisonersDilemma_valid`. In `Lemmas/PrisonersDilemma.lean`:
    `fin_two_eq` (every element of `Fin 2` is `0` or `1`).
*   **Hypotheses found unused.** None of the statement's (`0 ≤ δ` and
    `δ < 1` give validity). The potential exists for every real `g`, also
    `g ≤ 0`, where the source takes `g > 0`.

## `pdNashReversion` (calibration)

`Stmt_pdNashReversion` is about the Prisoners' dilemma with recall `m = 1`,
a gain `g > 0` and `δ ∈ [0, 1)` ([CCPW26], Section 5.1 and Appendix B). It
says that `DD` is the only pure stage Nash equilibrium; that `v_{CC} = (1, 1)`
Pareto dominates `v_{DD} = (0, 0)`; that the pure minmax payoff of each
player is `0`, so `v_{CC}` is feasible and individually rational; that for
`δ > g / (1 + g)` the one-recall Nash-reversion profile is a pure
equilibrium with normalized continuation payoff `1` in the state `CC` and
`0` in every other state; and that for `δ < g / (1 + g)` it is no subgame
perfect equilibrium of the unperturbed game.

*   **Proof idea.** The stage facts are finite checks: a player who
    cooperates gains `g` by defecting, whatever the other plays, so only
    `DD` is an equilibrium; deviating from `DD` gives at most `0`, and
    defecting gives at least `0` against anything, so the pure minmax is
    `0`; `v_{CC}` lies in the convex hull of the pure payoffs. With `m = 1`
    the state is the last profile and moves to the profile just played.
    Nash reversion plays `CC` in the state `CC`, which stays there, and `DD`
    elsewhere, which leads to the state `DD`; the vector equal to
    `1 / (1 - δ)` in `CC` and `0` elsewhere solves its Bellman equation, so
    it is its value (a solution of the Bellman equation of a strategy
    profile is its value, since `1 - δ P_θ` is invertible). A pure profile
    is a subgame perfect equilibrium of the unperturbed game exactly when in
    every state no action has a larger action value than the one played
    (the one-state deviation argument of `restPointSPE`, with a linear
    objective at `τ = 0`). In `CC` the action values are `1 / (1 - δ)` for
    `C` and `1 + g` for `D`; elsewhere `-g` for `C` and `0` for `D`. So Nash
    reversion is an equilibrium if and only if `1 + g ≤ 1 / (1 - δ)`, that
    is `δ ≥ g / (1 + g)`, which gives both threshold conjuncts.
*   **Helper lemmas.** In `Lemmas/Pure.lean`: `continuationValue_eq_of_bellman`
    (a solution of the Bellman equation is the value); `PlaysProfile` (a
    pure profile that plays `e s` in `s`) with `PlaysProfile.isPure`,
    `.profileProb`, `.deviationProb`, `.transitionMatrix`,
    `.perturbedPayoff`, `.actionValue`, `.continuationValue_eq` and
    `.isSPE_iff` (the equilibrium criterion above). In
    `Lemmas/PrisonersDilemma.lean`: `pdC`, `pdD`, `pdRow`, `pdCC`, `pdDD`
    (actions, a player and profiles typed by the instance, equal by
    definition to `0`, `1`, `pdCooperate` and `pdDefect`); the stage payoffs
    `pd_payoff_cc`, `pd_payoff_dd`, `pd_payoff_update_cc`,
    `pd_payoff_update_dd`; `pd_isStageNash_iff` and `pd_pureMinmax`;
    `pd_playsProfile`, `pd_next`, `pdNRValue`, `pd_continuationValue` (the
    value of Nash reversion), `pd_actionValue_cc`, `pd_actionValue_ne` and
    `pd_isSPE_iff` (Nash reversion is an equilibrium if and only if
    `1 + g ≤ 1 / (1 - δ)`). Library lemma: `subset_convexHull`.
*   **Hypotheses found unused.** None: `g > 0` gives the uniqueness of the
    stage equilibrium (with `g = 0`, `CC` is one too), `g ≥ 0` the minmax
    and the equilibrium criterion, and `0 ≤ δ < 1` the value. At `δ = g / (1 + g)` Nash reversion is still an equilibrium (the weak
    inequality of Definition 3), a case the statement leaves out.
