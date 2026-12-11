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
