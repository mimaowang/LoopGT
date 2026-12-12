# Setup review (agent): algorithmic_collusion

Reviewer: Setup Reviewer (Claude Code, claude-opus-5-5), run
`20261211T225325Z-setup_reviewer-claude-code-34e1`, 2026-12-12.

Source: Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic collusion
and a folk theorem from learning with bounded rationality*, Games and Economic
Behavior 157 (2026) 1–21, doi 10.1016/j.geb.2025.11.012 ([CCPW26]). I read it
in full (pp. 1–21, Appendices A and B) from `notes/sources/alvaro2026.pdf`
before I opened the Setup. My notes from that reading are in the run directory
(`notes_source.md`).

Unit: `domains/algorithmic_collusion/domain.json`,
`lean/LoopGT/Domains/AlgorithmicCollusion/Setup.lean`,
`lean/LoopGT/Domains/AlgorithmicCollusion/Statements.lean`.

Checks I ran:

*   `python -m loopgt selftest algorithmic_collusion`: "checkers pass their
    fixtures". The unit has no checkers.
*   `python -m loopgt status`: "ledger OK".
*   `lake build LoopGT.Domains.AlgorithmicCollusion.Statements` and
    `lake build LoopGT.Domains.AlgorithmicCollusion`: both build. The only
    warnings are the `sorry`s in `Proofs.lean`, which is not part of the unit.
    No target is proved yet.
*   For each target I checked by hand that it holds for the Setup's
    definitions. Arguments are below. Provers still have to close them.
*   I checked the counterexample to Lemma 1 that `setup_review.md` reports
    myself, in exact rational arithmetic (script `/tmp/ac_review/lemma1.py`,
    output copied in the run notes). In the state `DD` the cross-differences
    are `2 − 3 − 2 + 2 = −1` for player 1 and `2 − 0 − 2 + 1/2 = 1/2` for
    player 2, as reported. So no potential `Φ_DD` exists.

## Degenerate instances

| Instance | Passage of the source that rules it out | Field of `Valid` that excludes it |
|---|---|---|
| no players, or one player | §3.1: "played by `I ≥ 2` players" | `two_le_numPlayers` |
| a player without actions | §3.1: `A^i` is "the finite set of actions"; every state has a `θ^i_s ∈ Δ(A^i)`, and the logit (8) sums over `A^i` | `numActions_pos` |
| an infinite action set | §3.1: "finite set of actions" | the type: `Fin numActions` |
| `δ < 0` | §3.1: "`δ ∈ [0, 1)`" | `discount_nonneg` |
| `δ ≥ 1` | §3.1: "`δ ∈ [0, 1)`" | `discount_lt_one` |
| players with different action sets | §3.1: "we assume that `A^i = A^j`" (without loss of generality) | the type: one `numActions` |
| a negative recall | §3.1: "any finite integer `m`", `S = A^m`; Theorem 4: `m ∈ ℕ` | the type: `recallLength : ℕ` |
| `τ < 0` | §3.2: `C^i` is defined "for `τ ≥ 0`"; `τ > 0` in the learning results | not an instance field: every statement that uses `τ` assumes `0 ≤ τ` or `0 < τ` (Prop. 2.2 uses `τ = 0` for the unperturbed game, as the source does) |
| a "strategy" that is not a probability vector | §3.1: `θ^i_s ∈ Δ(A^i)` | not an instance field: `IsStrategy` / `IsStrategyProfile` is a hypothesis of every statement and every definition that quantifies over strategies (`IsEpsSPE`, `IsMarkovPotential`, `IsRestPoint`, `IsPure`) |

The model has these, and the Setup rightly admits them: a single action
(a trivial game), `m = 0` (§3.3, "In the case with no recall `m = 0`"),
`δ = 0` (§3.3, "if `δ = 0`") and any real payoffs.

## Definitions and statements

| Item | Source reference | Verdict | Note |
|---|---|---|---|
| `Instance` | §3.1, `G^∞ = ⟨(A^i), (u^i), δ⟩`, and `m` | right | `τ` is an argument of the perturbed quantities, not part of the instance. That fits, since `τ` varies in Prop. 2.2 and Theorems 2–5 for a fixed game. |
| `Instance.Valid` | §3.1 | right | complete. See the table above. |
| `Player`, `Action`, `Profile` | §3.1 | right | numbered from 0 |
| `State` | §3.1, `S = A^m`, `T^m(h) = (a_{ℓ(h)−m}, …, a_{ℓ(h)−1})` | right | oldest first. `m = 0` gives exactly one state. |
| `next`, `transition` | §3.1, "Illustration", `p(s' \| s, a)` | right | entry `k` is `s (k+1)` for `k < m−1`, and the new profile at `m−1` |
| `IsMixed`, `IsInteriorMixed` | `Δ(A^i)`, `int(Δ(A^i))` | right | |
| `Strategy`, `StrategyProfile`, `IsStrategy`, `IsStrategyProfile`, `IsInteriorProfile` | §3.1, `θ^i ∈ Δ(A^i)^{\|S\|}`, `G`; App. A, `G_int` | right | Raw arrays let `M` of (25) be evaluated on `G_ε ⊃ G` (App. A.2). Every use is guarded by `IsStrategyProfile`. |
| `IsPure` | Def. 6 | right | |
| `profileProb` | products in (1), (4) | right | independent randomisation (Remark 2) |
| `expectedPayoff` | (1), `u^i(θ_s)` | right | |
| `entropyCost` | (2) | right | `Real.log 0 = 0` gives `0 ln 0 = 0`, the continuous extension to the boundary |
| `perturbedPayoff` | (1), `ũ^i(θ_s)` | right | own entropy only, as in (1) and (3) |
| `transitionMatrix` | (4), `P_θ` | right | rows are the current state |
| `continuationValue` | (3) via (A.15) | right | On `G`, `Id − δP_θ` is invertible and this is (3). That is the target `Stmt_continuationSeries`. |
| `normalizedValue` | §5.1, `(1 − δ) V^i_s` | right | |
| `deviationProb` | weights of (A.3) | right | |
| `actionValue` | (5), in the form (A.4) | right | The first-period entropy `C^i(τ; θ^i_s)` follows (A.3)/(A.4), and the sum from `k = 0` in (5) agrees. On `G` it equals (A.3), where `C` sits inside the sum, because `∑_b deviationProb = 1`. |
| `IsEpsSPE`, `IsSPE` | Def. 3, (24) | right | `≤ ε`, every player, every state, every stationary `m`-recall deviation `σ ∈ Δ(A^i)^{\|S\|}` (mixed or pure). Weak inequality, as in (24). |
| `IsPureEquilibrium` | Def. 6 | right | SPE of `G^∞_m(0)` and pure |
| `regularityMap` | (25) | right | `τ = 0` action values, reference actions `ref i s` |
| `IsRegularEquilibrium` | Def. 4 | right | For a square Jacobian, full rank is the same as an injective `fderiv`. `DifferentiableAt` stops Lean's junk `fderiv = 0` from deciding. `M` is `C¹` near `G` (App. A.2), and Lean's matrix inverse equals the adjugate formula on the open set where `det ≠ 0`, so the extra condition costs nothing at a point of `G`. |
| `IsRegularGame` | Def. 5 | right | |
| `IsPotentialGame` | §1, §5.1, fn 13, proof of Lemma 1 (App. A): "repeated potential game", Monderer and Shapley (1996) | right | Exact potential of the stage game. The proof of Lemma 1 uses exact differences of `φ`. This is an open choice, recorded below. |
| `IsMarkovPotential` | Def. 2, (22) | right | literal. All `θ^i, θ^{i'}, θ^{−i}` are realised as `θ` and `Function.update θ i σ`. |
| `smoothedObjective` | (7), `J^i_s` | right | |
| `smoothedBestResponse` | (8) | right | logit. (7) is the target `Stmt_smoothedBestResponse`. |
| `IsStationaryDist` | (12), (13), `Γ_{B̃(τ;θ)}` | right | `Γ P = Γ`, a probability vector. Uniqueness for `τ > 0` is a target. |
| `sbrdField` | (SBRD) | right | |
| `IsRestPoint` | §3.4, §4.2 | right | Quantifies over every stationary `Γ`. That is equivalent to the source's unique `Γ` for `τ > 0`. |
| `pathState`, `visitCount` | §3.3, `s_n`, `s♯_n` | right | |
| `empiricalBelief` | (6) | right | `0` before the first visit (Lean's `x / 0`). The source assumes every state has been visited (fn 7). Open choice. |
| `learningRate` | (10) | right | |
| `sfpStepProb` | §3.3, summary after (SFP) | right | the one-step law. No target uses it. |
| `IsStageNash`, `payoffVector`, `purePayoffs`, `pureNashPayoffs`, `feasiblePayoffs` | §5.1, `V^a`, `V^e`, `V = co(V^a)` | right | pure stage Nash, as in §5.1 |
| `pureMinmax` | §5.1, `min_{a^{−i}} max_{a^i} u^i` | right | The infimum runs over whole profiles with the own action overwritten, so only `a^{−i}` matters. The index sets are finite and nonempty on valid instances. |
| `feasibleRationalPayoffs` | §5.1, `V^†` | right | weak `≥`, as in the source |
| `ParetoDominates` | §5.1, Cor. 1 | right | not defined in the source. Weak Pareto dominance. Open choice. |
| `NEU` | fn 17 | right (literal) | "constants `c, d > 0`", read literally. See Doubts. No target uses it. |
| `nashReversion` | §5.1 | right | the source's profile for `m = 1`. Its reading for `m ≠ 1` is an open choice. |
| `pdStagePayoff`, `prisonersDilemma`, `pdCooperate`, `pdDefect` | App. B matrix | right | row player: `CC 1, CD −g, DC 1+g, DD 0`. Column player: the transpose, which matches `(−g, 1+g)` at `(C, D)`. |
| `family` | §3.1 | right | |
| `Stmt_nonempty` | `nonempty` target | right | `Witness family (fun _ => True)`: some valid instance exists, e.g. the PD with `δ = 0`. It does rule out inconsistent assumptions. |
| `Stmt_continuationSeries` | (3), (A.15) | right | true: `P_θ` is stochastic on `G`, so the Neumann series converges for `δ < 1`. For `δ = 0`, `0^0 = 1` gives `V = ũ`. |
| `Stmt_bellman` | (A.2), "`V^i_s = ∑_a θ^i_{a\|s} V^i_{a\|s}`" (end of §3.2, after (A.4)) | right | Both conjuncts hold on `G`. The second uses `∑_a θ^i_{a\|s} = 1`. |
| `Stmt_noRecallActionValues` | §3.3, after Example 1 | right | With one state the constant is `δ V^i − C^i(τ; θ^i_s)`. |
| `Stmt_smoothedBestResponse` | (7), (8), "`B̃^i_s ∈ int(Δ(A^i))`" | right | the Gibbs variational principle, strict concavity of `J` (A.12) |
| `Stmt_stationaryUnique` | §4.1, first paragraph ("aperiodic Markov chain with a single recurrent class", `Γ ≥ η > 0`) | right | For `τ > 0` every state reaches every state in `m` steps with positive probability, so there is one stationary distribution and it is positive. |
| `Stmt_restPointIff` | §4.2, after Prop. 2: "(SBRD) equals zero if and only if `B̃(τ;θ*) = θ*`" | right | follows from the positivity above |
| `Stmt_restPointSPE` | Prop. 2.1 | right | the cited theorem. True: for `θ^{−i}` fixed, a fixed point of the logit of the soft action values is the optimum of the entropy-regularised MDP of player `i` against every stationary policy, boundary ones included (Gibbs inequality with `0 ln 0 = 0`). Conversely, a state where `θ^i_s` is not the logit gives a profitable one-state deviation. |
| `Stmt_restPointApproxSPE` | Prop. 2.2 | right | the cited theorem, with `τ̃` per instance as in the source. True: `0 ≤ V(τ) − V(0) ≤ τ ln n / (1 − δ)`. |
| `Stmt_equilibriumZero` | §4.3 and fn 11 | right | the cited remark. A stationary SPE at `τ = 0` puts weight only on maximisers of `V^i_{·\|s}(0; θ)`, by a one-state deviation. |
| `Stmt_beliefUpdate` | (6), (9), (10) | right | Checked by hand, also for `s♯_n = 0`: the update gives `1{a^i_n = a}`. |
| `Stmt_pdPotential` | App. B; §1 and §5.1 on potential games | right | The PD with constant gain `g` has the exact potential `φ(CC) = 0`, `φ(CD) = φ(DC) = g`, `φ(DD) = 2g` for every `g`. The statement allows every `g`, which is broader than the source's `g > 0` and still true. |
| `Stmt_pdNashReversion` | §5.1 (Cor. 1 premise and the discussion of the appropriate state), App. B: "equilibrium for `δ > δ̲ = g/(1+g)`" | right | I checked every conjunct for `g > 0`: unique stage NE `DD`; `(1,1)` Pareto dominates `(0,0)`; pure minmax `0`; `v_CC ∈ V^†`. For `δ > g/(1+g)`, NR is an SPE, since from `CC` the best deviation earns `1+g` against `1/(1−δ)`, and outside `CC` the state cannot return to `CC`. The normalised values are `1` at `CC` and `0` elsewhere, as §5.1 says. For `δ < g/(1+g)`, defecting always is a profitable stationary deviation. This last conjunct is not stated in the source, but it is true and sharpens the calibration. |

Results of the source that are not targets (Theorems 1–5, Cor. 1, Lemmas 1–2,
Prop. 1): leaving them out is justified. Theorems 1–5 and Corollary 1 are about
the law of an infinite stochastic process, which the Setup does not define and
no target needs. Lemma 1 is false for the literal Definition 2: I confirmed the
counterexample above. Lemma 2 fails for the same reason when `m ≥ 1`, because
player `i`'s strategy changes the discounted entropy of the other players
through the states. No definition of the Setup rests on these results.

## Checkers

The unit has no checkers (`domain.json` names no certificate types).

## Source records

| Source | Text read | Record |
|---|---|---|
| Cartea, Chang, Penalva, Waldon, GEB 157 (2026) 1–21, doi 10.1016/j.geb.2025.11.012 | yes, in full | right. Crossref agrees on title, the four authors, volume 157 and pages 1–21. The DOI link resolves (HTTP 200) to the Elsevier page of PII S0899825625001745. `read: "full"` with the stated reservation is accurate. |
| Monderer and Shapley, "Potential Games", GEB 14(1) (1996) 124–143, doi 10.1006/game.1996.0044 | no | right as a record. Crossref agrees on title, authors, volume, issue and pages. The DOI resolves (HTTP 200) to PII S0899825696900445. `read: "none"` is honest. |

## Required changes

none

## Suggestions

1.  `Statements.lean`, module docstring: "numerical checks found
    counterexamples to Lemmas 1 and 2 as stated" overstates the evidence for
    Lemma 2. Say that Lemma 1 has a counterexample in exact arithmetic and
    Lemma 2 only floating-point evidence (L5), as `setup_review.md` does.
2.  The only target that tells subgame perfection apart from Nash equilibrium
    is the `δ < g/(1+g)` conjunct of `Stmt_pdNashReversion`. A target that
    names a profile which is a Nash equilibrium from one state but fails (24)
    in an off-path state would test that `IsSPE` quantifies over every state.
    Example: in the PD with `m = 1`, the "grim" profile where the other player
    cooperates in `CD`.
3.  The Lemma 1 counterexample (PD, `g = 1`, `δ = 1/2`, `m = 1`, state `DD`)
    could become a claim that `prisonersDilemma 1 (1/2) 1` is a potential game
    but not `IsMarkovPotential`. It would document a gap in the proofs of
    Theorems 2–5 of the source.
4.  If a later unit needs Theorems 2–5, the probability measure of (SFP) on
    infinite paths (Ionescu-Tulcea from `sfpStepProb`) must be added first.
    Until then, no claim should cite these theorems as known results about the
    Setup.

## Open choices

*   **Continuation payoff by (A.15), not (3).** The two agree on `G`, which is
    the target `Stmt_continuationSeries`. Off `G`, (A.15) is the source's own
    extension, used for `M` on `G_ε`. Where `Id − δP_θ` is singular, Lean's
    inverse is `0`. No statement looks there.
*   **First-period perturbation in the action value**: `C^i(τ; θ^i_s)`, from
    (A.3)/(A.4). It is constant in the action, so the logit does not change.
*   **`Γ` as the stationary distribution of (12)**, not as the Cesàro limit
    (13). The two are the same for an irreducible chain. `IsRestPoint`
    quantifies over all stationary `Γ`.
*   **Rest points are strategy profiles** (the ODE lives in `G`).
*   **Exact potential** for "repeated potential game". This is Monderer and
    Shapley's definition and the form the proof of Lemma 1 uses. Weighted and
    ordinal potentials are not covered.
*   **Weak Pareto dominance.** It makes no difference for the PD, where the
    dominance is strict for both players.
*   **Paths start in a state `s₀` at their period 0**, which is some period
    `n₀ ≥ m` of the source's game. Strategies before period `m` are left
    undefined, as in fn 6.
*   **Belief `0` before the first visit to a state**, where (6) divides by
    zero. The source's fn 7 assumes every state is visited, and Theorem 5
    mentions a prior `N`. Neither is modelled.
*   **No probability measure on infinite paths**, only the one-step law.
*   **`nashReversion` for `m ≠ 1`**: "the state is `a`" is read as "every
    listed profile is `a`". The source defines the profile for `m = 1` only,
    and every target uses `m = 1`.
*   **One action set for all players**, as the source assumes.
*   **No public correlation device** (Remark 2 and fn 14 offer it as an
    extension).
*   **`NEU` read literally with `c > 0`.** See Doubts.

## Doubts for a human

1.  **NEU, footnote 17.** The source writes "there are no constants
    `c, d > 0` such that `u^i(a) = c + d u^j(a)`". Abreu, Dutta and Smith
    (1994), whom it cites, require only `d > 0`, with `c` any real. The Setup
    follows the literal text, which gives a weaker condition. Only a
    formalisation of Theorem 4 would use it, and no target does. A human
    should decide which reading is meant before any claim uses `NEU`.
2.  **Win-stay, lose-shift** (§5.1) is called "a symmetric pure equilibrium
    of `G^∞_1(0)`" without `g` or `δ`. With the matrix of App. B, a deviation
    from `CC` gains unless `δ ≥ g`, so for `g = 1` it is no equilibrium for any
    `δ < 1`. The source leaves the parameters open. No target uses this.
3.  **Lemma 1 of the source is false** under its literal Definition 2 (I
    confirmed this in exact arithmetic), and Lemma 2 fails for `m ≥ 1`. The
    Setup's definitions are not at fault. But Theorems 2–5 of the source rest
    on Proposition 1, which rests on these lemmas, so a human should know that
    those theorems are not established results about this model.

VERDICT: APPROVE
