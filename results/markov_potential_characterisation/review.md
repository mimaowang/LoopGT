# Review: markov_potential_characterisation

Reviewer run `20261212T025746Z-reviewer-claude-code-141d`, round 1. The
literature search was written first, in `review_literature.md`, before I read
`evidence.md`, `summary.md`, `sources.json`, `result.json`, the proof or the
domain's `frontier.md`.

## Summary of the judgement

The theorem is proved in Lean against the sealed Setup with the standard axioms
only. It says what the Setup's Definition 2 means, and I found no counterexample
to it, in the Explorer's report or in my own checks. Four labelling and
source-record defects need fixing before approval: a wrong place in a source
record, a cited source with no record, a title that claims more than the
theorem, and a docstring in the statement file that calls `δ = 0` "no
discounting". On significance, it is the first characterisation in the
literature for this state structure. It also refutes, at the source's own
Prisoners' dilemma, a published lemma that the source's convergence theorems
rest on. Graded `SUBSTANTIVE`.

## Soundness

### Verification

`python -m loopgt audit algorithmic_collusion` (full domain, run in this
review): `LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation.markovPotentialCharacterisation`
is `proved`, axioms `propext`, `Classical.choice`, `Quot.sound`, no literature
axiom. The audit's output is in my run directory (`audit.json`). There are no
certificates, so `verify` has nothing to check. The proof files in
`Claims/MarkovPotentialCharacterisation/` contain no `sorry`, `axiom` or
`native_decide`. They import only the claim's statement, its own files and the
domain's `Proofs`.

### Faithfulness

The statement is about the sealed `algorithmic_collusion` Setup (review level
`agent`) and its `family`. It uses `Holds` with the `Witness` of the same
condition beside it. I compared the Setup's `IsMarkovPotential` with Definition
2, (22), of [CCPW26] in the owner's copy (`notes/sources/alvaro2026.pdf`). It
is the same condition: a state-dependent `Φ_s(θ)`, and equality of differences
for every player, state, strategy profile and alternative stationary strategy
`θ^{i'} ∈ Δ^{|S|}`. I compared `prisonersDilemma` with Appendix B, matrix
`1, -g, 1+g, 0` with `g > 0`, and found it the same. The source never defines
"repeated potential game". Its proof of Lemma 1 uses the exact form
`u^i = u^i_s`, the same stage game in every state. The Setup reads it as an
exact Monderer–Shapley potential (`IsPotentialGame`). Exact is the narrowest
reading, so a refutation under it is a refutation under weighted or ordinal
readings too.

### My reading of the Lean statement

`Stmt_markovPotentialCharacterisation` is a conjunction of three parts:

1.  `Witness family IsPotentialGame`: there is an instance with `I ≥ 2`
    players, at least one action, `0 ≤ δ < 1` and any `m`, whose stage game has
    an exact potential `φ`. That is, `u^i(a[i→b]) - u^i(a) = φ(a[i→b]) - φ(a)`
    for every `i`, `a`, `b`.
2.  `Holds family IsPotentialGame (IsMarkovPotential ↔ (m = 0 ∨ δ = 0 ∨
    IdenticalUpToConstants))`: for every such valid instance with an exact
    potential, the next two statements are equivalent.
    *   (a) Some `Φ : State → StrategyProfile → ℝ` satisfies the following.
        For every player `i`, every array `θ` that is a strategy profile (a
        probability vector for each player and state), every strategy `σ` of
        `i` (a probability vector in each state) and every state `s`,
        `Φ s θ - Φ s (θ with i's part replaced by σ)` equals the same
        difference of `continuationValue 0 · i s`, the closed form
        `(Id - δP_θ)^{-1} u^i(θ)`.
    *   (b) The recall length is `0`, or `δ = 0`, or for all players `i, j`
        and profiles `a, b`, `u^i(a) - u^j(a) = u^i(b) - u^j(b)`.
3.  For all reals `g`, `δ` and naturals `m` with `0 < δ < 1` and `m ≥ 1`, the
    two-player, two-action game `prisonersDilemma g δ m` satisfies (a) if and
    only if `g = -1/2`.

There are no other hypotheses: any number of players `≥ 2`, any number of
actions `≥ 1`, any `m`. Part 3 is for every real `g`, including `g ≤ 0`, which
the source excludes. It is stated for all `g`, so it covers the source's
`g > 0`. Part 3 states no validity hypothesis, but `0 < δ < 1` makes the
instance valid.

**Comparison with the text.** `claim.md` matches this reading: it lists all
three parts and names `δ = 0` as "no weight on the future". The `title` in
`result.json`, and the heading of `summary.md` that repeats it, claim more:
"Markov potential games only with identical interests". That is false at
`δ = 0`, where every repeated potential game with recall is a Markov potential
game (part 2, `δ = 0` branch, e.g. `prisonersDilemma 1 0 1`). It is also
stronger than "identical interests up to constants": `u^2 = u^1 + 5` is an MPG
without identical interests. See required change 3. The docstring of the
statement file calls `δ = 0` "no discounting of the future". Under the usual
convention that wording means `δ → 1`; `δ = 0` puts no weight on the future.
See required change 4.

### Refutation

The Explorer's report (`review_refutation.md`) gives no counterexample, and I
checked what it does give.

*   **Its instance** `prisonersDilemma 1 (1/2) 1` is valid and potential. The
    Lean proof uses the same instance as its `Witness` (via `pdPotential`).
    It is not identical up to constants: `u^0 - u^1` is `0` at `CC` and `-3` at
    `CD`.
*   **Its closed form** for the canonical PD cycle (both play `C`; player 0
    switches to always `D`; player 1 switches to copying player 0's newest
    action), `C^0 - C^1 = -(1+2g)δ/(1-δ)` at the all-`CC` state: I
    re-implemented the Setup's closed form exactly (my run directory,
    `scratch/cycle.py`, `fractions`). It matches exactly at 63 instances:
    `g ∈ {-1/2, -1/2 + 10^{-6}, -3, 0, 1/1000, 1, 100}`,
    `δ ∈ {1/1000, 1/2, 999/1000}` and `m ∈ {1, 2, 3}`. This includes the
    boundary `g = -1/2`, where it is `0`, `g` just off `-1/2`, `δ` near both
    ends of `(0, 1)`, and `g ≤ 0`, which the Explorer sampled only at `0` and
    `-1`.
*   **The general cycle of `evidence.md`.** `C^i - C^j = δ(d^i(a[j→b]) -
    d^i(a))/(1-δ)`, where `d^i = u^i - φ` is player `i`'s dummy term. I
    checked it exactly in 40 random potential games with `I ∈ {2, 3}`,
    `n ∈ {2, 3}`, `m ∈ {1, 2}`, `δ ∈ {1/10, ..., 9/10}`. All agree.
*   **Boundary cases the report reached:** `n = 1` (trivially identical up to
    constants), `m = 0`, `δ = 0`, a "tiny" dummy term, and `I` up to 4. It did
    not try `δ` close to `1` for the general necessity, `I ≥ 5` or `m ≥ 4`. The
    Lean proof covers every case, so these gaps do not matter for soundness.
    My `δ = 999/1000` PD checks cover the near-1 end.

### Hypotheses

Every hypothesis can hold, and every branch of the equivalence is inhabited:

*   `prisonersDilemma 1 (1/2) 1`: potential, `m = 1`, `δ = 1/2`, not
    identical. Not an MPG.
*   `prisonersDilemma 1 (1/2) 0`: the `m = 0` branch.
*   `prisonersDilemma 1 0 1`: the `δ = 0` branch.
*   `prisonersDilemma (-1/2) (1/2) 1`: the identical branch.

Part 3's binders `0 < δ < 1`, `m ≥ 1` are satisfied by `δ = 1/2, m = 1`. The
statement is not true for vacuous reasons.

### Honest labelling

*   Trust level L1 is right: the whole statement is proved in Lean.
*   The perturbation is excluded explicitly. The claim is about `G^∞_m(0)`
    only, and `claim.md` says so.
*   `claim.md` cites where the "if" direction is known: Leonardos et al.
    Proposition 3.2 C1, C2 and Remark 3 item 2, and Zhang–Ren–Li Lemma 7. I
    checked these in the texts (below).
*   The cycle test is credited to Zhang–Ren–Li, Lemma 6. I checked the
    attribution: they call it "a direct generalization of Theorem 2.8 in [68]".
*   `evidence.md` credits the domain's `setup_review.md` for first finding
    Lemma 1's failure at `g = 1, δ = 1/2, m = 1`. `claim.md` and `summary.md`
    do not (see Suggestions).
*   The title overclaims (required change 3).

### What the result does with its sources

*   `contains_result` of [CCPW26] Lemma 1: the theorem does show that Lemma 1
    holds exactly in the three cases. Part 3 refutes it at every `g > 0`,
    `δ ∈ (0, 1)`, `m ≥ 1` of Appendix B. Right.
*   Chang (2025), Chapter 4, Lemma 1: I read the text (ORA PDF):
    "Lemma 1. A repeated potential game with bounded memory strategies is a
    Markov potential game." The same statement is refuted likewise. Right.
*   Zhang–Ren–Li `poses_question`, `answered: "part"`: the claim gives
    necessary and sufficient conditions for one class, stage-potential games
    whose state is the last `m` profiles. "part" is right. The `place` is wrong
    (required change 1).

## Required changes

1.  [wording] Correct the place of the open question of Zhang, Ren and Li
    in `sources.json` and in `claim.md`. The record's
    `poses_question` use gives `"place": "Appendix A"`, and `claim.md` says
    "Zhang, Ren and Li (Appendix A) write that ...". In arXiv:2106.00198v5 the
    sentence "Nevertheless, identifying sufficient and necessary conditions and
    broadening the applications of MPG are important furture directions" is in
    Section 4, "Gradient play for Markov potential games", in the paragraph
    after Definition 3. The paragraph only refers to Appendix A, and Appendix A
    ("More about Markov potential games") does not contain the sentence. I
    searched the v5 PDF text: it occurs exactly once.
    Done when: the `place` of that use in `results/markov_potential_characterisation/sources.json`
    and the citation in `claim.md` both name Section 4 (the paragraph after
    Definition 3) of v5, and neither attributes the sentence to Appendix A.
2.  [wording] Add a source record for Mguni et al. (2021), which
    `claim.md` cites. `claim.md` cites "Proposition 4 of Mguni et al. (2021)"
    as the basis of the proof of [CCPW26] Lemma 1. `sources.json` has no
    record of it. The text is D. Mguni, Y. Wu, Y. Du, Y. Yang, Z. Wang, M. Li,
    Y. Wen, J. Jennings, J. Wang, "Learning in Nonzero-Sum Stochastic Games
    with Potentials", ICML 2021, arXiv:2103.09284. The proposition is in its
    supplement, Appendix H.2 of the arXiv version. If the Researcher still has
    not read it, the record says `"read": "none"` and the entry goes into
    `unverified_sources`.
    Done when: `sources.json` holds a record with that title, arXiv id
    `2103.09284` and a `read` field that says how far it was read, with a use
    or note that names Proposition 4.
3.  [wording] Make the title claim no more than the theorem. The `title` in
    `result.json` and the first heading of `summary.md` read "Repeated
    potential games with recall: Markov potential games only with identical
    interests". This leaves out the case `δ = 0`, where every repeated
    potential game with recall is an MPG. It also says "identical interests"
    where the theorem gives "identical interests up to constants". A game with
    `u^2 = u^1 + c`, `c ≠ 0`, is an MPG without identical interests.
    Done when: the title in `result.json` and the heading of `summary.md` both
    state the discounting condition (`δ > 0`, or "with discounting" in the
    sense that the future has positive weight) and say "up to constants" (or
    an equivalent that admits a constant in each payoff).
4.  [statement] Correct the docstring of the statement file, which calls
    `δ = 0` "no discounting of the future". The module docstring of
    `lean/LoopGT/Domains/AlgorithmicCollusion/Claims/MarkovPotentialCharacterisation.lean`
    says "or there is no discounting of the future (`δ = 0`)". `δ = 0` is the
    opposite: the future has no weight. The formal statement
    `Stmt_markovPotentialCharacterisation` is right and need not change.
    Done when: that docstring describes `δ = 0` as no weight on the future (or
    words of the same meaning, as in `claim.md`), and the definition of
    `Stmt_markovPotentialCharacterisation` is unchanged.

## Source checks

| Source | Text read | Check |
|---|---|---|
| Cartea, Chang, Penalva, Waldon, GEB 157 (2026) 1–21, doi:10.1016/j.geb.2025.11.012 | yes, owner's copy in `notes/sources/` (Definition 2, Lemma 1, proof of Lemma 1, Appendix B, header) | right. Authors, title, venue, volume, pages and year agree with the article's header. Lemma 1 is quoted correctly, and its proof does rest on "Proposition 4 in Mguni et al. (2021)". |
| Chang, DPhil thesis, Oxford 2025, doi:10.5287/ora-2zzb1a9gw | yes, Chapter 4 (ORA open PDF); DOI resolves to the ORA record | right. Lemma 1 in Chapter 4 reads "bounded memory strategies". |
| Leonardos, Overman, Panageas, Piliouras, arXiv:2106.01969v4 | yes, the parts used (v4 PDF text) | right. Proposition 3.2, C1/C2 and Remark 3 item 2 say what the record says. (The arXiv v4 page gives no venue. [CCPW26] cites it as ICLR 2022; "arXiv preprint" for the version read is acceptable.) |
| Zhang, Ren, Li, arXiv:2106.00198v5 | yes, the parts used (v5 PDF text) | wrong `place` of the `poses_question` use: Section 4, not Appendix A (required change 1). The rest is right: Proposition 2 with Game 1 (two states, noisy indicator of mutual cooperation, `ε = 0` in the proof), Lemma 6, Lemma 7, and footnote 1 (their definition is "slightly stronger" than Leonardos et al.'s). |
| Monderer, Shapley, GEB 14 (1996) 124–143, doi:10.1006/game.1996.0044 | no | the record honestly says `read: none` and is in `unverified_sources`. I did not read it either. |
| (missing) Mguni et al., arXiv:2103.09284, ICML 2021 | in part, through a fetch of the supplement's HTML | cited in `claim.md` with no record (required change 2). |

## Suggestions

*   Credit the project's earlier finding in `claim.md` ("Baseline and what is
    new") and in `summary.md`. The failure of Lemma 1 at
    `prisonersDilemma 1 (1/2) 1` was found in `domains/algorithmic_collusion/setup_review.md`
    and `findings.md`, and is already proved in Lean as the sealed calibration
    theorem `Challenges.SbrdConvergenceRepeatedPotential.Calibration.notMarkovPotential`.
    `evidence.md` mentions the setup review but not the Lean theorem. Saying
    that the claim extends this one-instance refutation to every `g ≠ -1/2`,
    `δ ∈ (0, 1)`, `m ≥ 1`, and to the characterisation, states the gain more
    honestly.
*   Cite two texts from my search. Fardno and Zahedi, arXiv:2405.08206 (2024),
    give a counterexample to Theorem 1 of Mguni et al. (2021), the paper whose
    Proposition 4 [CCPW26] uses. Guo and Zhang, arXiv:2310.02259, prove a
    value-level "MPG iff the value splits as potential plus others' term"
    (Theorem 2.2). They also state, for linear-quadratic games under a rank
    condition, "MPG iff identical costs". That is the closest analogue of the
    necessity direction in another model, and worth naming beside the claim.
*   In `summary.md`, "Why it matters": "holds only in the team case" would be
    exact as "only in the team case up to constants".
*   A closing remark could say what the characterisation leaves for [CCPW26]'s
    Theorems 2–3. With `m ≥ 1, δ > 0`, the only MPGs are team games up to
    constants. So Proposition 1's route covers only those, and the question of
    convergence in repeated potential games
    (`sbrd_convergence_repeated_potential`) stays open by any other route.

## Unverified sources

*   D. Monderer and L. S. Shapley, Potential Games, Games and Economic Behavior 14(1) (1996) 124-143, https://doi.org/10.1006/game.1996.0044
    *   Cited for the definition of an exact potential and, through Zhang–Ren–Li, for the cycle theorem (Theorem 2.8). The claim's proof uses neither as an axiom: the Setup defines `IsPotentialGame` and the cycle argument is proved in Lean. Nothing in it could change the verdict or the grade; confidence high.

## Source records

none

## Significance

*   **Novelty.** By my search (`review_literature.md`), the strongest
    baselines are as follows. For the "if" direction: Leonardos et al.
    Proposition 3.2 and Remark 3, and Zhang–Ren–Li Lemma 7. For "potential
    stage game does not give MPG": single counterexamples, chiefly Zhang–Ren–Li
    Proposition 2 / Game 1, a two-state noisy stochastic PD, and Leonardos et
    al. Examples 1–2. I found no necessary-and-sufficient condition on stage
    payoffs for any class of finite stochastic games with action-dependent
    transitions. Zhang–Ren–Li name this as an open direction. I found no
    published refutation of [CCPW26] Lemma 1 (nor an erratum).
*   **What goes beyond the closest result.** Zhang–Ren–Li Game 1 shows one PD,
    in a different, coarser state structure, is not an MPG. This claim shows,
    for the sliding-window state of any recall `m ≥ 1` and any `δ > 0`, that
    *every* potential stage game with a non-constant dummy term fails. This
    holds for every number of players and actions, and the converse holds as
    well. It meets criterion 4 twice over. It is a certified refutation of a
    published lemma, in a 2026 GEB article and a 2025 thesis, at the article's
    own example. It is also a first answer, for this class, to a question the
    literature leaves open.
*   **Meaningful (5).** The instances are the source's own Prisoners' dilemma
    for every `g > 0`, and every repeated potential game a modeller would use
    (Cournot with linear demand, which the source names, has non-constant dummy
    terms). The conclusion changes how the source's Proposition 1 and Theorems
    2–3 can be read. That is not a corner.
*   **Not a standard trick (6).** Sufficiency is standard, and `claim.md` says
    so. Necessity uses the standard cycle test, but the cycle that works for
    every instance is the content: one player conditions on another's last
    action, so that player's dummy term enters the value. No source I found
    gives it.

**Strongest reason for a lower grade that I considered.** The necessity proof
is elementary (one 4-cycle of pure strategies), and the outcome, "MPG only for
team games when transitions depend on actions", is folklore. Guo–Zhang remark
that there are "few known examples of MPGs beyond the team Markov game" and
prove "iff identical costs" for LQ games. The refutation of Lemma 1 at one
instance was also already known inside this project. This would make it
`INCREMENTAL` if a published theorem gave the necessity for this or a wider
class of finite stochastic games. My search found none. Folklore and an
analogue in a different model (continuous-time LQ) are not a result for finite
repeated games with recall. The in-project finding is not literature, and it
covers one instance, not the characterisation. A referee would not call it a
re-norming of a known argument, because it overturns a published lemma and the
proof route it supports. What would settle it the other way: a published
necessity result for stochastic games with deterministic, action-dependent
transitions, which my search of the MPG literature (Leonardos et al.,
Zhang–Ren–Li, Mguni et al., Guo et al. α-potential, Guo–Zhang, Fardno–Zahedi)
did not find.

The verdict is `REVISE` because of required changes 1–4, all of them labelling
or record fixes that an agent can make without touching the formal statement or
its proof. Once they are made, I see no soundness obstacle to approval.

SIGNIFICANCE: SUBSTANTIVE
VERDICT: REVISE
