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
