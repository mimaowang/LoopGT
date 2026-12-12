# Review: markov_potential_characterisation

Reviewer run `20261212T090209Z-reviewer-claude-code-36fb`, the review of round 3, which
answers the review `20261212T075921Z-reviewer-codex-e412` (`REVISE`, `SUBSTANTIVE`). Order of
work: I read `claim.md` and the claim unit
(`domains/algorithmic_collusion/claims/markov_potential_characterisation.json`,
`Claims/MarkovPotentialCharacterisation.lean`) and nothing else. Then I did my own literature
search and wrote it to `review_literature.md`. Only after that did I read the rest of
`results/markov_potential_characterisation/`, the proof files, the Codex review and the source
texts. I did not read `domains/algorithmic_collusion/frontier.md`. My scratch files are in my
run directory: `audit.txt`, `boundary.py`, `boundary2.py` with their outputs, `explorer_rerun/`,
and the extracted texts of the sources.

## Summary of the judgement

**Soundness: APPROVE.**
*   The theorem is proved in Lean against the sealed Setup, with the standard axioms only. I
    re-ran the audit.
*   The statement is `Witness ∧ Holds` over the domain's `family`, plus a direct statement about
    the Setup's own `prisonersDilemma`, and it says what Definition 2 of the source says.
*   Every hypothesis can hold, and each branch of the equivalence has an instance.
*   Neither the Explorer's report, whose scripts I re-ran, nor my own computations found a
    counterexample. My computations used a symbolic `δ`, recall up to 6, and three or four
    players.
*   The claim unit has not changed since the round that the earlier reviews approved. The two
    required changes of the Codex review are done, and every source record that I checked
    against its text is right.

**Significance: SUBSTANTIVE.** The claim refutes Lemma 1 of a 2026 article in Games and Economic
Behavior, at that article's own example. The source's convergence route through Proposition 1
rests on this lemma. The claim also proves exactly where the lemma holds, which no source I
found does.
*   The "if" direction is known, from Leonardos et al. and from Zhang, Ren and Li.
*   The failure at `g = 1` is essentially Zhang, Ren and Li's noiseless Game 1. The claim now
    credits this correctly.
*   What is new is the necessity direction for every exact potential stage game, every number of
    players and actions, and every recall length.

## Soundness

### Verification

*   **Audit.** I ran `python3 -m loopgt audit algorithmic_collusion` in this run (`audit.txt`,
    exit 0). It reports
    `LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation.markovPotentialCharacterisation`
    as `proved`, with axioms `propext`, `Classical.choice` and `Quot.sound` and no literature
    axiom.
    *   Review levels: the domain is at `agent` and the unit is at `draft`. The draft warning is
        expected before sealing.
    *   There are no certificates, so `verify` has nothing to check.
*   **Freeze check.** `python3 -m loopgt freeze check` reports "frozen files OK".
*   **Proof files.** No file under `Claims/MarkovPotentialCharacterisation/` contains `sorry`,
    `axiom`, `native_decide`, `set_option`, `attribute` or a `#` command (grep).
*   **Unchanged unit.** `git log` shows that the two files of the unit were last changed in
    `ab49421`, the revision of round 2. The hashes in my `run.json` are those of the current
    files.
*   **Sealed Setup.** The Setup `lean/LoopGT/Domains/AlgorithmicCollusion/Setup.lean` is in
    `sealed.lock`.

### Faithfulness

The statement is about the sealed Setup and its `family`. Part 1 (as `claim.md` numbers it) uses
`Holds` with a `Witness` of the same condition, `IsPotentialGame`, as a conjunct. I compared the
Setup with the owner's copy of [CCPW26] (`notes/sources/alvaro2026.pdf`, extracted to text).
*   **Definition 2.** Definition 2 (Section 4.2, eq. (22)) asks for a state-dependent
    `Φ_s : θ → ℝ` with `Φ_s(θ^i, θ^{-i}) − Φ_s(θ^{i'}, θ^{-i}) = V^i_s(0; θ^i, θ^{-i}) −
    V^i_s(0; θ^{i'}, θ^{-i})`, "for all `0 < i ≤ I`, `s ∈ S`, and `θ^i, θ^{i'} ∈ Δ(A^i)^{|S|}`,
    `θ^{-i} ∈ Δ(A^i)^{(I−1)×|S|}`". `IsMarkovPotential` is this, quantified over strategy
    profiles and strategies.
*   **Lemma 1** reads "A repeated potential game with bounded recall strategies is a Markov
    potential game". Its proof in Appendix A uses the same stage payoff in every state and
    "Proposition 4 in Mguni et al. (2021)".
*   **Appendix B.** The payoff matrix is `1, −g, 1+g, 0` "with `g > 0`", `δ ∈ [0, 1)`, one
    recall and `g = 1` in the figures. `prisonersDilemma` is this.
*   **"Repeated potential game"** is read as an exact Monderer–Shapley potential of the stage
    game. The source cites Monderer and Shapley (1996) for its class (Introduction, "Cournot
    oligopoly with linear demand"). The source's own Prisoners' dilemma is an exact potential
    game for every `g` (`φ = g·(#defectors)`), so the refutation in part 2 holds under any reading
    of the class that contains it.
*   **Common action set.** The Setup gives all players the same number of actions, as Section 3.1
    of the source assumes ("we assume that `A^i = A^j`"). `claim.md` names this in its first
    paragraph ("the same finite, nonempty action set"). See Suggestion 1 for what changes without
    it.

### My reading of the Lean statement

I wrote this from the Lean files alone, before comparing it with the text.
`Stmt_markovPotentialCharacterisation` is a conjunction of three statements.

1.  **`Witness family IsPotentialGame`.** There is an instance with the following properties:
    *   `numPlayers ≥ 2` and `numActions ≥ 1`, the same action count for every player;
    *   a discount `0 ≤ δ < 1`, and any recall `m : ℕ`;
    *   a function `φ : (Fin I → Fin n) → ℝ` with `u^i(update a i b) − u^i(a) =
        φ(update a i b) − φ(a)` for every player `i`, profile `a` and action `b`.
2.  **`Holds family IsPotentialGame (IsMarkovPotential ↔ (m = 0 ∨ δ = 0 ∨
    IdenticalUpToConstants))`.** Take every instance that satisfies `Valid` and has such a `φ`.
    For it, (a) holds if and only if (b) holds.
    *   (a) There is a function `Φ : State → StrategyProfile → ℝ` such that, for every player `i`,
        every array `θ` that is a strategy profile, every array `σ` that is a strategy and every
        state `s`, `Φ s θ − Φ s (update θ i σ) = V^i_s(θ) − V^i_s(update θ i σ)`.
        *   A strategy profile gives a probability vector over actions for every player and
            state. A strategy gives one in every state.
        *   States are the functions `Fin m → Profile`, the last `m` profiles, oldest first,
            moved by a sliding window. With `m = 0` there is exactly one state.
        *   `V^i(θ) = (1 − δ P_θ)^{-1}` applied to the expected stage payoff
            `s ↦ ∑_a ∏_j θ j s (a j) · u^i(a)`. `P_θ` is the induced transition matrix.
    *   (b) `m = 0`, or `δ = 0`, or for all players `i, j` and all profiles `a, b`,
        `u^i(a) − u^j(a) = u^i(b) − u^j(b)`.
3.  **The Prisoners' dilemma.** Take all reals `g` and `δ` and every natural number `m` with
    `0 < δ`, `δ < 1` and `1 ≤ m`. Then (a) holds for `prisonersDilemma g δ m` if and only if
    `g = −1/2`.
    *   `prisonersDilemma g δ m` is the two-player, two-action game with own payoffs
        `u(C,C) = 1`, `u(C,D) = −g`, `u(D,C) = 1+g`, `u(D,D) = 0`, discount `δ` and recall `m`.
    *   There is no validity hypothesis here, but `0 < δ < 1` makes the instance valid.

The statement has no other hypotheses: no bound on the number of players or actions and no
regularity condition. `IdenticalUpToConstants` is defined in the claim file, and every other
definition is in the sealed Setup.

**Comparison with the text.**
*   `claim.md` (Statement, parts 1–3), the `title` and `claim` of `result.json`, the statement in
    `summary.md` and the docstring all match this reading.
*   The title, "Repeated potential games with recall, δ>0: Markov potential iff identical up to
    constants", states its scope: potential stage games with `m ≥ 1` and `δ > 0`.
*   `claim.md` says that the claim is about `G^∞_m(0)` only, and says nothing about `τ > 0`.
*   It also says that the claim does not decide whether the source's Theorems 2 and 3 hold.

I found no place where the text claims more than the theorem.

### Hypotheses

Every hypothesis can hold, and every binder's type has an element.
*   `prisonersDilemma 1 (1/2) 1` is valid, is an exact potential game and is not identical up to
    constants. It is the instance in which (a) fails.
*   `prisonersDilemma (−1/2) (1/2) 1` is identical, so (a) holds there.
*   `prisonersDilemma 1 0 1` (`δ = 0`) and `prisonersDilemma 1 (1/2) 0` (`m = 0`) are the other
    two branches of (b).
*   With `numActions ≥ 1`, the types `State` and `Profile` have elements, and the uniform
    strategy profile is a strategy profile.
*   The "if" direction is not vacuous, because the Markov potential exists for real: the proof
    builds it (`Sufficiency.lean`: `Φ_s(θ) = E_θ[φ]/(1−δ)`, or `V^0`).

### Refutation

The Explorer's report of this round, `review_refutation.md` (run
`20261212T085453Z-explorer-claude-code-03e0`), gives `HYPOTHESES: satisfied` and
`REFUTATION: none`. It gives no counterexample to check, so I checked the instances and
computations that it does give.
*   **Re-runs.** I copied its scripts into `explorer_rerun/` and re-ran them.
    *   `part2_pd.py 7 30` gives output identical to its `part2_output.txt`, apart from my
        timing line: at every `m ∈ {1,2,3}` and `δ ∈ {1/1000, 1/3, 1/2, 9/10, 999/1000}`, the
        only gain at which every sampled cycle vanishes is `g = −1/2`.
    *   `run_part1.sh` gives output identical to its `part1_output.txt`: at every grid point with
        `m ≥ 1` and `δ > 0`, `dim(Pot ∩ null F) = dim Ident`.
        *   This holds at `(2,2,1)` with `δ = 999/1000`, `(4,2,1)` and `(3,3,1)`.
        *   At `m = 0` and at `δ = 0`, no functional is nonzero on the potential games.
    *   `sanity.py` reproduces its hand checks of the value function: `(2, −1)`, `(2, 2)` and `1`.
*   **Its instances.** `prisonersDilemma 1 (1/2) 1` and `g = −1/2` are as stated: an exact
    potential for every `g`, and identical stage payoffs `1, 1/2, 1/2, 0` at `g = −1/2`.

The Explorer left out `m ≥ 4`, irrational `δ`, and more than two players with three or more
actions, beyond one point. I covered these with my own scripts (`boundary.py`, `boundary2.py`
and their outputs). The scripts use sympy, with `δ` as a symbol: pure stationary strategies give
eventually periodic paths, so the values are exact rational functions of `δ`, and a result holds
for every real `δ ∈ (0, 1)`.
*   **The evidence's 4-cycle at new sizes.** This is the 4-cycle that `evidence.md` and the
    proof use, with player `j` reacting to `i`'s last action. I took random exact potential games
    at `(I, n, m) = (2,2,4), (3,3,3), (4,2,2), (2,3,5), (3,2,6)`. In every case the cycle sum
    equals the predicted `−δ(d^i(a[j→b]) − d^i(a))/(1−δ)`, for example `−6δ/(δ−1)` at `(2,2,4)`
    and `5δ/(δ−1)` at `(3,2,6)`.
*   **Three players, where one dummy term depends on a single other player.** I set
    `d^0 = 3·[a^2 = 1]` and took `m ∈ {1, 3}`.
    *   The cycle in which player 0 triggers player 2 gives `3δ/(δ−1) ≠ 0`.
    *   The cycle in which player 0 triggers player 1 gives 0, as it must.
    *   The sign and size match the formula on all five pairs that I tried.
    *   A dummy term that only an interaction moves (`d^2 = 5a^0a^1`) is invisible at base
        profile `(0,0,0)` and needs a base profile with `a^1 = 1`. The proof chooses the base
        profile from the variation, so this agrees with it.
*   **The "if" side.** Identical up to constants at `(2,2,3), (3,2,2), (2,3,2)`: 45 random
    4-cycles of random pure strategies from random states all have sum identically 0 in `δ`. The
    same holds for random potential games with `m = 0` at `I ∈ {2,3,4}` (45 cycles).
*   **The lifted Game 1 cycle,** with symbolic `g` and `δ` at `m = 1, …, 5`. Every sum is
    exactly `(1+2g)δ/(1−δ)`.
    *   By hand, the four steps gain `1/(1−δ) − (1+g)`, `0`, `g/(1−δ)` and `gδ/(1−δ)`.
    *   At `g = 1` the first step is `(2δ−1)/(1−δ)` and the second is 0, as `claim.md` and the
        source record say.
*   **One action.** With `n = 1` every game is identical up to constants, and the theorem has
    nothing to fail. The Explorer's attempt 3 also checks this.

No computation disagrees with the claim. The work tree's `review_refutation.md` differs from the
committed one because it is this round's report, which the pipeline wrote before my run. I did
not change it.

### Honest labelling

*   **Assumptions.** The title, `claim.md`, `summary.md` and the `claim` field state the
    following wherever they state the result:
    *   the exact potential;
    *   `m ≥ 1` and `δ > 0`, for the "only if" direction;
    *   `G^∞_m(0)`, not `τ > 0`;
    *   stationary `m`-recall strategies;
    *   the common action set (first paragraph of `claim.md`).
*   **Trust level.** L1 is the trust level of its weakest component (one Lean theorem, no
    certificates).
*   **Known results it builds on are cited:**
    *   Leonardos et al., Proposition 3.2 and Remark 3, item 2;
    *   Zhang, Ren and Li, Lemma 7 for sufficiency, and Lemma 6 for the cycle test;
    *   the multilinear extension for `δ = 0`;
    *   Zhang, Ren and Li's noiseless Game 1 for the `g = 1` overlap;
    *   the project's calibration theorem `notMarkovPotential`.
*   **Review level.** `summary.md` gives the review level as `draft`, so the result is not
    presented as final.

### Required changes of the previous review

The previous review in this directory (round 2, `APPROVE`) had no open required changes. The
Codex review that `response.md` answers, `runs/20261212T075921Z-reviewer-codex-e412/review.md`,
had two, and I read it there.

1.  **[wording] Closest finite-game baseline. Done.**
    *   **`claim.md`.** It now has a bullet "The closest finite-game baseline: Zhang, Ren and
        Li's Game 1" with the following content:
        *   the proof of Proposition 2 sets `ε = 0` and `s0 = 1`, so the state is the indicator
            of mutual cooperation in the last profile;
        *   the rewards are those of the source at `g = 1`, minus 2 at every profile;
        *   the three policies, read on the last slot, are `m`-recall strategies for every
            `m ≥ 1`, and the cycle sums to `3δ/(1−δ)`, or `(1+2g)δ/(1−δ)` on the general table;
        *   the advance is the general classification of part 1.
    *   **Checked against the text.** I checked all of this against the v5 PDF text: Table 2 on
        p. 14, the proof of Proposition 2 on pp. 22–23 ("we set ϵ = 0 and set initial state as
        s0 = 1"), and Lemma 7 on p. 23. My computations above confirm the arithmetic.
    *   **`summary.md`.** It no longer says that single counterexamples were known only for
        other state structures. It credits the overlap and names the classification as new.
    *   **`sources.json`.** The record of Zhang, Ren and Li now has two `contains_result` uses,
        each at its own location (Section 5.1 with Appendix A, B.1, with `ε = 0`; and Appendix
        A, B.2, Lemma 7). It no longer speaks of "noisy transitions" for the counterexample.
2.  **[wording] Refuted lemmas as context. Done.**
    *   The record of [CCPW26] keeps its `model` use, has no `contains_result` use, and names
        and quotes Lemma 1 in its note.
    *   The record of Chang's thesis has `uses: []` and a note that names Chapter 4, Lemma 1.
    *   The remaining `contains_result` uses (Leonardos et al.; Zhang, Ren and Li) each name a
        precise part that the source proves.

### What the result does with its sources

*   **`improved_to`.** There is none, and the claim improves no bound.
*   **`answered: part`** at Zhang, Ren and Li, Section 4, "identifying sufficient and necessary
    conditions" for Markov potential games. The theorem gives such a condition for one class
    only: repeated games with an exact potential stage game and sliding-window states. So
    "part" is right.
    *   Their Definition 3 is stronger than Definition 2 (their footnote 1).
    *   The witnesses of sufficiency also meet the stronger definition: the stage potential for
        `δ = 0` and for `m = 0`, and `u^0` in the identical case.
    *   Necessity under Definition 2 implies necessity under the stronger one.
*   **Title.** The `title` of `result.json` claims no more than the theorem proves.

## Significance

*   **Baseline, by my search** (`review_literature.md`):
    *   **Sufficiency.** All three cases are known or immediate: Leonardos et al., Proposition
        3.2 (C1, C2) with Remark 3, item 2; Zhang, Ren and Li, Lemma 7; and the multilinear
        extension of `φ` for `δ = 0`.
    *   **Failure at the source's own Prisoners' dilemma.** At `g = 1`, `m = 1` and every
        `δ ∈ (0, 1)`, it follows in a few lines from Zhang, Ren and Li's noiseless Game 1
        (2021) and their Lemma 6. The same cycle covers every `g ≠ −1/2` and every `m ≥ 1`.
        Neither they nor anyone I found connected this to [CCPW26], which appeared later.
    *   **Necessity.** I found no necessity result for finite stochastic games with
        action-dependent transitions. Zhang, Ren and Li list necessary and sufficient conditions
        as an open direction (p. 8). The closest necessity result is Guo and Zhang, Proposition
        4.8, in another model: continuous-time linear-quadratic games with full-row-rank control
        coefficients, which are MPGs iff all cost coefficients are identical.
*   **Novelty (criterion 4).** The claim is a certified refutation of a published lemma, at the
    publication's own example. It is also the first exact answer, within the source's model, to
    a question that Zhang, Ren and Li pose. The necessity direction for every exact potential
    stage game, every `I`, `n` and `m` is in no source I found.
*   **Meaning (criterion 5).** The class is every repeated potential game, which is the source's
    stated scope (it names Cournot oligopoly with linear demand), and the source's own example.
    The conclusion is a modelling statement. With recall and patience, the route of [CCPW26]
    from Lemma 1 through Proposition 1 to Theorems 2–3 covers only team games up to constants.
*   **Not a standard trick (criterion 6).** The tool is the standard cycle test of Monderer–Shapley
    Theorem 2.8 and Zhang–Ren–Li Lemma 6. A single cycle on a single table is standard, and for
    the Prisoners' dilemma the claim credits it to Zhang, Ren and Li. The new content is a cycle
    that detects any variation of any player's dummy term in any other player's action, with
    any fixed actions of the rest. This turns one counterexample into an exact payoff criterion,
    and that criterion changes a conclusion for instances people care about: the source's whole
    class.

**Strongest reason for a lower grade that I considered.** Once one has Zhang, Ren and Li's
Game 1, the necessity argument is short: a reactive strategy makes one player's dummy term
depend on that player's own deviation. So it could be called the known example generalised by a
standard argument, grade `INCREMENTAL` or even `KNOWN`.

**Why it fails.** The rubric counts a short argument as `KNOWN` only if it restates a known
argument with different constants, or computes a corollary of closed forms that the source
prints. This claim does neither.
*   It proves a classification that no source states.
*   It needs a construction that works for every exact potential game with any number of
    players and actions and any recall: the Explorer's rank computations at `(4,2,1)` and
    `(3,3,1)` and my three-player checks show that the general case is not just the
    two-player table.
*   It overturns a published lemma that a 2026 GEB article uses for its convergence route.

Zhang, Ren and Li themselves treat necessity as open. Two earlier reviews graded `SUBSTANTIVE`
as well, one of them by another model. One thing would lower the grade: a text that already
gives necessity for finite stochastic games with action-dependent transitions. The only such
candidate my search left unread is González-Sánchez and Hernández-Lerma (2013), whose setting,
by its description, is continuous states with differentiable rewards.

## Strongest reason to reject that I considered

The claim could be about a convenient misreading of the source: "repeated potential game" might
mean something weaker, or Definition 2 might be meant in expectation over states, as in
Proposition 4 of Mguni et al.

**Why it fails.**
*   Definition 2 in the published text quantifies "for all … `s ∈ S`". The Setup follows it
    word for word.
*   The source's Prisoners' dilemma is an exact potential game, so part 2 refutes Lemma 1 under
    any reading of "repeated potential game" that contains the source's own example.
*   The claim states that it does not decide whether Proposition 4 of Mguni et al. holds in the
    expectation form in which it is printed. The Mguni et al. v4 text displays
    `E_{s∼P(·|)}[v_i^π(s) − v_i^{π'}(s)] = E_{s∼P(·|)}[B^π(s) − B^{π'}(s)]`, equation (22),
    Appendix H.2.

## Required changes

none

## Source checks

| Source | Text read | Check |
|---|---|---|
| Cartea, Chang, Penalva, Waldon (2026), GEB 157, doi:10.1016/j.geb.2025.11.012 | Yes: the owner's copy (`notes/sources/alvaro2026.pdf`), Section 4.2 (Definition 2, Lemma 1, Lemma 2, Proposition 1), the proof of Lemma 1 (Appendix A) and Appendix B | right. The DOI's Crossref record gives the same title, authors, volume 157 and pages 1–21. The `model` use and the note's quote of Lemma 1 match the text, and the record has no `contains_result` use. |
| Chang (2025), DPhil thesis, Oxford, doi:10.5287/ora-2zzb1a9gw | Yes, Chapter 4, from the ORA PDF (Lemma 1 on p. 47 of the PDF) | right. The DOI resolves to the ORA record. Chapter 4, Lemma 1 reads "A repeated potential game with bounded memory strategies is a Markov potential game", as the note says. |
| Leonardos, Overman, Panageas, Piliouras, arXiv:2106.01969v4 | Yes: the HTML of v4 and the PDF text, Section 3 | right. Title and authors match the arXiv metadata. Proposition 3.2 (C1, C2) and Remark 3, item 2 ("Condition C2 is (trivially) satisfied when u^i_s does not depend on the state s nor on the actions of other agents") give exactly the `contains_result` value. The venue "arXiv preprint" is acceptable for the v4 cited, although [CCPW26] cites the ICLR 2022 version. |
| Zhang, Ren, Li, arXiv:2106.00198v5 | Yes: the HTML of v5 and the PDF text (pp. 8, 14, 22–23) | right. Title and authors match. The "furture directions" sentence is on p. 8, after Definition 3. Table 2 is on p. 14. The proof of Proposition 2, with `ε = 0` and `s0 = 1`, is on pp. 22–23, and Lemma 7 is on p. 23. The note's arithmetic is right: one step gains 0, the first gains `(2δ−1)/(1−δ)`, and the sum is `3δ/(1−δ)`. |
| Monderer, Shapley (1996), GEB 14(1) 124–143, doi:10.1006/game.1996.0044 | Yes: an open copy (people.csail.mit.edu), including the definition of exact potential and Theorem 2.8 | right. Crossref agrees on the bibliographic data. Theorem 2.8 is the closed-path test, with "(4) I(γ, u) = 0 for every finite simple closed paths γ of length 4". Its `read: none` describes the Researcher's access, not mine. |
| Mguni et al., arXiv:2103.09284v4 | Yes, the v4 PDF text as far as Appendix H.2 | right. Nine authors match the arXiv metadata in order. Proposition 4 under "Proof of Theorem 1" is an equality of expectations under `s ∼ P`, as the note says. |
| Fardno, Zahedi, arXiv:2405.08206v1 | Abstract and arXiv metadata | right as far as I read. Title and authors match. A counterexample to Theorem 1 of Mguni et al., in a two-agent game with continuous states and actions. |
| Guo, Zhang, arXiv:2310.02259v3 | Yes, the v3 PDF text: Remark 2.1, Proposition 4.8, Remark 4.5 | right. Proposition 4.8: under full row rank of every `B_i(t)`, `G_LQ` is an MPG iff `Q_i = Q_j`, `R_i = R_j`, `G_i = G_j`. Remark 2.1 contains "there are few known examples of MPGs beyond the team Markov game". The year 2024 is that of v3; the first posting was 2023. |
| González-Sánchez, Hernández-Lerma (2013), SpringerBriefs, doi:10.1007/978-3-319-01059-5 | No, paywalled; Crossref metadata only | Metadata right (title, authors, series, year). Content not checked; see Unverified sources. |

Every source that `claim.md`, `summary.md`, `evidence.md` or the Lean docstring cites has a
record.

## Suggestions

1.  **Common action set.** [CCPW26], Section 3.1, assumes `A^i = A^j` "for simplicity and
    without loss of generality", and the Setup follows it. For this question it is not without
    loss of generality. If players had different action sets, a player with a single action
    would have no deviation and so no constraint, and part 1 would read "identical up to
    constants among the players with at least two actions" (my reading; not proved here). A
    sentence on this in `claim.md` would help a reader who carries the result to games with
    different action sets. The claim is right about the Setup as it stands, so this is not
    required.
2.  **Monderer and Shapley link.** Add the open copy
    `https://people.csail.mit.edu/jrennie/trg/papers/monderer-potential-96.pdf` to the links of
    the Monderer–Shapley record, and cite Theorem 2.8 there by place.
3.  **"Each step gains".** The remark in parentheses in `claim.md` about Zhang, Ren and Li's
    "each step gains" could say that their text fixes no `δ` in that proof. Their experiments use
    `γ = 0.95`, where only the second step fails to gain.
4.  **A further note.** The perturbed games `G^∞_m(τ)` are outside the claim. A short note on
    whether Lemma 2 of [CCPW26] (via Maheshwari et al.) has any content when Lemma 1 fails would
    help readers of the source.

## Unverified sources

*   D. González-Sánchez and O. Hernández-Lerma, Discrete-Time Stochastic Control and Dynamic Potential Games: The Euler-Equation Approach, SpringerBriefs in Mathematics, Springer, 2013, https://doi.org/10.1007/978-3-319-01059-5
    *   Zhang, Ren and Li cite it among works that identify conditions for Markov potential
        games. It might contain a necessity result for dynamic potential games. By its
        description it is about continuous states and differentiable rewards, through Euler
        equations, so I am fairly confident (about 85%) that it does not cover finite
        sliding-window states. If it did, the grade could drop to `INCREMENTAL`. The verdict
        does not depend on it.

## Source records

none

SIGNIFICANCE: SUBSTANTIVE
VERDICT: APPROVE
