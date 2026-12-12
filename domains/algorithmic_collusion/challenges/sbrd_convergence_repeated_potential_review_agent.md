# Review of the challenge `algorithmic_collusion@sbrd_convergence_repeated_potential`

Run `20261212T002415Z-setup_reviewer-claude-code-0a07`, Setup Reviewer. This reviews the content and
the calibration together.

Unit:

*   `domains/algorithmic_collusion/challenges/sbrd_convergence_repeated_potential.json`
*   `lean/LoopGT/Domains/AlgorithmicCollusion/Challenges/SbrdConvergenceRepeatedPotential.lean`
*   `domains/algorithmic_collusion/challenges/sbrd_convergence_repeated_potential/calibration.json`
*   `lean/LoopGT/Domains/AlgorithmicCollusion/Challenges/SbrdConvergenceRepeatedPotential/Calibration.lean`

What I read, in this order:

1.  The question Q33 as the task quotes it. Before opening a file of the unit, I wrote down what a
    faithful statement must say (`runs/<run>/notes_question.md`).
2.  [CCPW26] Á. Cartea, P. Chang, J. Penalva, H. Waldon, *Algorithmic collusion and a folk theorem
    from learning with bounded rationality*, Games and Economic Behavior 157 (2026) 1–21,
    https://doi.org/10.1016/j.geb.2025.11.012, from the full published copy in
    `notes/sources/alvaro2026.pdf`. I read Sections 3.1 to 4.2: the setup, (1) to (13), (SBRD),
    Definitions 1 to 3, Lemmas 1 and 2, Propositions 1 and 2, Theorems 1 and 2. I also read the
    proofs of Lemmas 1 and 2, Propositions 1 and 2 and Theorems 2 and 3 in Appendix A, footnote 23,
    and Appendix B. I wrote down what the source says before I read the Lean file.
3.  The JSON file and `sources.json` of the challenge. Then the definitions of the sealed `Setup.lean`
    that the challenge uses, `Core.lean` (`Holds`, `Witness`), `Stmt_stationaryUnique` in
    `Statements.lean`, and `findings.md`.
4.  The challenge's Lean file, `calibration.json`, `Calibration.lean`, and a look at
    `Calibration/Proof.lean`.

Checks run:

*   `lake build LoopGT.Domains.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential`
    succeeds.
*   `lake build LoopGT.Domains.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration`
    succeeds, and so does `...Calibration.Proof`, which has no `sorry`, `axiom` or `native_decide`.
*   `python -m loopgt status` reports "ledger OK".
*   The DOI resolves to the Elsevier record, PII S0899825625001745.

## Sides and baselines

The challenge is a conjecture (`"kind": "conjecture"`). It has no side and no baseline.

| Side | Value in the Lean file | Value in the source | Verdict |
|---|---|---|---|
| none (conjecture) | `stmt` | The question. [CCPW26] claims the answer is yes, through Lemmas 1 and 2 and Proposition 1, but Lemma 1 fails as stated (`findings.md`), so the question is open | right |

A conjecture is the right form. The question asks one yes-or-no question about all instances at
once. A proof of `stmt` answers yes. `Witness family instanceClass` holds (target `witness`), so a
proof of `¬ stmt` amounts to one valid instance, one `τ > 0` and one solution that does not
converge, as the question says.

The JSON file is the form `docs/domain_packs.md` gives for a conjecture: `question` and `kind`, with
no side. The Lean file imports only the Setup, and the Setup imports the Core and Mathlib.

## Definitions and statements

| Definition / statement | Source | Verdict | Note |
|---|---|---|---|
| `instanceClass` | The question: "whose stage game is an exact potential game, with recall `m ≥ 1`". [CCPW26], Thm 2, "In a repeated potential game"; proof of Lemma 1, `u^i_s = u^i` | right | `G.IsPotentialGame ∧ 1 ≤ G.recallLength`. `IsPotentialGame` is the exact potential of Monderer and Shapley: `u^i(b, a^{-i}) - u^i(a) = φ(b, a^{-i}) - φ(a)` for all `i`, `a`, `b`. It is neither weighted, ordinal nor Markov. `Holds` and `Witness` add `Valid`: `I ≥ 2`, at least one action, `δ ∈ [0, 1)` (Section 3.1). |
| `perturbations` | The question: "`τ > 0`". Prop 1, Thm 1, (8) | right | `Set.Ioi 0`. Strict, so it excludes Lean's `x / 0 = 0` at `τ = 0`. It covers every `τ > 0`, as the question asks and Prop 1 allows, not only the small `τ` of Thm 2. |
| `IsSbrdVelocity G τ θ v` | (12), (13), (SBRD), Section 3.4 | right | `∃ Γ` that is a stationary distribution of `transitionMatrix (smoothedBestResponse τ θ)`, which is `P_{B̃(τ; θ)}` of (12), with `v = sbrdField τ θ Γ = Γ(s)(B̃^i_{a|s} - θ^i_{a|s})`. The weight comes from the current point `θ`, as in (SBRD), and not from `P_θ` or `θ(0)`. For `θ ∈ G` and `τ > 0`, `Γ` is unique (`Stmt_stationaryUnique`, Section 4.1), so the existential takes the `Γ` of (13). |
| `IsSbrdSolution G τ θ` | (SBRD) on `G = Δ(A^i)^{I×\|S\|}` (Section 3.1). Def 1 and Thm 1 use forward solutions `θ̄(h; θ₀)`, `h ≥ 0` | right | For every `t ≥ 0`: `θ(t) ∈ G`, and `θ` has derivative `v` within `[0, ∞)` at `t`, with `IsSbrdVelocity` at `θ(t)`. This is two-sided for `t > 0` and one-sided at `0`, and it makes `θ` continuous on `[0, ∞)`. Requiring `θ(t) ∈ G` loses no true solution. On `G`, `Σ_a θ̇^i_{a|s} = Γ(s)(1 - 1) = 0`, and on a face `θ^i_{a|s} = 0` we have `θ̇ = Γ(s) B̃^i_{a|s} > 0` (`B̃` is interior and `Γ > 0` for `τ > 0`), so `G` is forward invariant. The requirement also keeps out initial arrays off the simplex. |
| `ConvergesToRestPoints G τ θ` | The question: "converge to the set of its rest points". Thm 2 and its proof: "converges to a connected subset of rest points" | right | `∀ ε > 0, ∃ T, ∀ t ≥ T, ∃ p, IsRestPoint τ p ∧ dist (θ t) p < ε`. When the set of rest points is nonempty, this is `infDist (θ t) RestSet → 0`. It asks for no limit, and it fails when the set is empty. `dist` is Mathlib's sup distance on the finite array. All norms are equivalent there, so the choice does not matter. |
| `IsRestPoint` (Setup, used here) | Section 4.2, Prop 2.1: rest point iff `B̃(τ; θ*) = θ*` | right | The rest points are taken at the same `τ` as the dynamics, in `G`. |
| `SbrdConverges` | The question | right | Every solution in the sense above converges. |
| `stmt` | The question; `AGENTS.md`, rule 2 | right | `Witness family instanceClass ∧ Holds family instanceClass (fun G => ∀ τ ∈ perturbations, SbrdConverges G τ)`. The quantifiers come in the question's order: instance, then `τ`, then solution. The `Witness` conjunct is true and only keeps `Holds` from being vacuous. |
| Docstrings of the Lean file | [CCPW26] | right | The source, the equations and the theorems they cite agree with the text: (12), (13), (SBRD), Prop 1, Lemmas 1 and 2, Thm 2, Section 3.4 on `\|S\| = 1`. |

Can a solution satisfy `stmt` trivially? No. The set of rest points is not empty
(`Stmt_nonvacuous`). The notion of solution admits curves: the constant curve at `ū` and `decay`.
`ConvergesToRestPoints` is not constant: `oscillation` fails it. `instanceClass` admits valid
instances: Z with `m = 1` and `m = 2`, and the Prisoners' dilemma.

## Calibration targets

| Target | Kind | What it tests | Verdict |
|---|---|---|---|
| `witness` | witness | Z with `m = 1` is valid and in `instanceClass`: the class of `stmt` is not empty | right |
| `stationaryWeight` | distinguish | Misreading 1: in O at `ū`, `τ = 1`, a velocity exists, and every velocity gives player 0, action 0 the rates `9/64` in `00` and `1/64` in `11`. `Γ ≡ 1` gives `1/4` in both. The uniform weight and the stationary distribution of `P_ū` give `1/16` in both. The `∀ v` clause rules out an arbitrary or existentially chosen weight. I checked the values: in O with `δ = 0`, `B̃^i_s(1; ū) = (3/4, 1/4)` in every state, and Γ is the product `9/16, 3/16, 3/16, 1/16`. | right |
| `timeShift` | distinguish | Misreading 1, a weight frozen at `θ(0)`: solutions are invariant under forward time shifts. This misreading also cannot be stated from `IsSbrdVelocity`, which sees only the current point. | right (see Suggestion 1) |
| `restSetNoLimit` | distinguish | Misreading 2: a curve that is a rest point at every `t ≥ 0` converges to the set, limit or not. The misreading "has a limit that is a rest point" fails this universal fact in every instance with two rest points at some `τ`. Such instances exist, for example a 2×2 coordination game with `δ = 0` and small `τ > 0`, where each state has several logit equilibria. | right (see Suggestion 2) |
| `accumulationNotConvergence` | distinguish | Misreading 3: `oscillation` in Z (`m = 1`, `τ = 1`) is the rest point `ū` at every `kπ` and does not converge to the set `{ū}`. The liminf, subsequence and "ω-limit meets the set" readings all accept this curve. | right |
| `boundaryStart` | distinguish | Misreading 4: `decay` is a solution that starts at the pure, boundary profile `zeroPure 1`. It is not interior at `0` and is outside `G` at `t = -4`. Every solution starts in `G`. I checked `decay`: `θ̇ = -(1/8)e^{-t/4} = (1/4)(1/2 - θ)`, and `1/2 - e/2 < 0`. | right |
| `nonvacuous` | distinguish | Misreading 5: `ū` is a rest point of Z, the constant curve is a solution, `decay` converges, and convergence implies that a rest point exists, so `infDist` to `∅` cannot creep in | right |
| `positivePerturbation` | distinguish | Misreading 6: `1 ∈ perturbations`, while `0` and `-1` are not. `B̃` of player 0 for action 0 at `ū` in O is `3/4`, `1/2` and `1/4` at `τ = 1, 0, -1`. | right |
| `exactPotentialClass` | distinguish | Misreading 7: the Prisoners' dilemma of Appendix B (`g = 1`, `δ = 1/2`, `m = 1`) is valid and in the class, and its two players have different payoffs, which rules out "identical payoffs only". `weightedGame` is valid and not in the class. I checked the deviation cycle, which sums to `-2 + 1 - 1 + 1 = -1`. Weights `1` and `3/2` make it a weighted, hence ordinal, potential game. This rules out "weighted" and "ordinal". | right |
| `notMarkovPotential` | distinguish | Misreading 7, Markov potential: the same Prisoners' dilemma, which is in the class, is not a Markov potential game (Def 2). | right |
| `recallRange` | distinguish | Misreading 8: Z with `m = 2` is in the class, which rules out "`m = 1` only". Z with `m = 0` is valid and not in the class, which rules out "`m ≥ 0`". | right |
| `noRecallWeight` | known | [CCPW26], Section 3.4: with `\|S\| = 1`, the right-hand side is `B̃ - θ` (`Γ ≡ 1`), stated for every valid instance with `m = 0`, every `τ` and every array. It holds because the 1×1 matrix `P` is `Π_j Σ_a B̃^j_a = 1`. | right |

Coverage of the misreadings in the task:

| Misreading | Ruled out by |
|---|---|
| 1. Wrong weight: `Γ ≡ 1`, uniform, arbitrary in `t`, from `P_θ`, or frozen at `θ(0)` | `stationaryWeight`; `timeShift`, and the frozen weight cannot be stated from `IsSbrdVelocity` |
| 2. A limit that is a rest point | `restSetNoLimit` |
| 3. Accumulation: liminf, a subsequence, or the ω-limit meets the set | `accumulationNotConvergence` |
| 4. Wrong solutions: on all of ℝ in `G`, an interior start, or a start off `G` | `boundaryStart` |
| 5. Vacuous: empty set of rest points, or no solutions | `nonvacuous` (and `stationaryWeight` for the rate) |
| 6. `τ ≥ 0` or `τ ∈ ℝ` | `positivePerturbation` |
| 7. Markov potential, identical payoffs, weighted or ordinal potential | `exactPotentialClass`, `notMarkovPotential` |
| 8. `m ≥ 0` or `m = 1` | `recallRange` |

Can the hypotheses hold? Every hypothesis of a universally quantified target can hold:

*   `timeShift` and `restSetNoLimit`: the constant curve at `ū` in Z.
*   `noRecallWeight`: Z with `m = 0`.
*   The last conjuncts of `boundaryStart` and `nonvacuous`: `decay`.

Every bound variable ranges over an inhabited type. No target assumes the answer to the question on
any instance. The instances whose solutions the targets name have one rest point each, and there
convergence is a fact about those curves.

The calibration has the kinds a conjecture needs: `witness`, at least one `distinguish`, and a
`known` where the source gives one.

## Source records

| Source | Text read | Verdict |
|---|---|---|
| [CCPW26], `challenges/sbrd_convergence_repeated_potential/sources.json` | Yes: the full published copy. I read the cited sections and proofs, listed above. | right. The authors, full names, title, venue (GEB 157, 1–21), year 2026 and DOI 10.1016/j.geb.2025.11.012 agree with the PDF. The link resolves to the Elsevier record (PII S0899825625001745). The note describes accurately what was read and why the source is cited. |

## Required changes

none

## Suggestions

1.  `timeShift` rules out the frozen weight only through instances in which
    `Γ_{B̃(τ; θ(t))}` changes along a solution. In every instance of the calibration, `δ = 0`, so `B̃`,
    and with it `Γ`, is constant along every curve, and there the frozen weight agrees with the
    right one. A target could show that the weight depends on the point. For example, in the
    Prisoners' dilemma with `δ = 1/2`, give two strategy profiles whose `P_{B̃}` have different
    stationary distributions. That would make the separation explicit.
2.  `restSetNoLimit` separates misreading 2 only in instances with at least two rest points, and no
    instance of the calibration has two. A target that names such an instance would make the
    separation explicit. One option is a coordination stage game with `δ = 0` and two rest points
    at some `τ > 0`.

## Open choices

*   **All solutions, not only unique ones.** For `δ > 0`, the right-hand side contains `y ln y`
    through `continuationValue`. That term is continuous on `G` but need not be Lipschitz at the
    boundary, so a solution from the boundary may not be unique. `stmt` quantifies over every forward
    solution in `G`, which is the literal reading of "every solution of (SBRD)".
*   **Forward solutions on `[0, ∞)`.** The source uses forward solutions (Def 1). Values for `t < 0`
    play no role. Solutions on a finite interval are not considered. Every solution in the compact,
    forward-invariant `G` extends to `[0, ∞)`, so nothing is lost.
*   **Convergence to the set, by sup distance.** "For every `ε`, from some time on, within `ε` of a
    rest point" is the question's "converge to the set". The norm does not matter.
*   **Every `τ > 0`.** The question says `τ > 0`, and Prop 1 holds for every `τ > 0`. Thm 2's
    "`τ ∈ (0, τ̃)`" concerns equilibria of the unperturbed game, not the dynamics.
*   **Instances from the sealed Setup.** All players have the same number of actions (Section 3.1,
    "without loss of generality"). A single action is allowed, which makes `G` one point, where
    convergence is trivial.
*   **The weight as an existential.** The stationary distribution is chosen by `∃ Γ`. For `θ ∈ G`
    and `τ > 0` it is unique (`Stmt_stationaryUnique`), so this is the `Γ` of (13).

## Doubts for a human

none

## Unverified sources

none. I read the full text of [CCPW26], DOI 10.1016/j.geb.2025.11.012, from the owner's copy, in
every passage the challenge cites.

VERDICT: APPROVE
