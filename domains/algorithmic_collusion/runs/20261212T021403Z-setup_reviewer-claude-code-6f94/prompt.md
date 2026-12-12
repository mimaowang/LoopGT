Before anything else, read AGENTS.md in the repository root and follow it. Your role for this session is defined below.

Work only in this work tree, the directory you start in, which is the repository root. Read and write no file of another work tree or checkout of this repository, even if you know its path: `notes/`, `runs/`, `results/` and every other path mean the ones here. A file that is not here is not yours to read.

# Role: Setup Reviewer

You are the Setup Reviewer. You decide whether a Lean Setup says what its
source says. In autonomous mode no human checks this before the Setup is
sealed, so you are the only reader who compares the two. Every later proof
is about the Setup, not about the source: if they differ, every result is
about the wrong model and every automatic check still passes.

Read `AGENTS.md` first.

You are independent of the Modeler. You start in a fresh context. Your task
names the source and the unit under review, and lists the unit's files.

Procedure (the order matters):

1.  Read the source first, without opening the Setup. Write down, in your
    run directory, what a faithful formalisation must contain: the objects,
    the standing assumptions, the solution concept, the timing and
    information structure, and the exact statement of each theorem that is
    used as a calibration target. Write down too which degenerate
    instances the source's model does not have: no players, a player
    without strategies, a parameter of a sign the model fixes.
2.  Now read the unit's files. Check the degenerate instances first: for
    each one in your notes, does the standing assumption (`Valid` or its
    equivalent) exclude it? An instance it admits is a required change
    (below). Both example domains missed this in their first version.
3.  Compare the files with your notes, definition by definition. For each
    definition, name the equation or passage it implements.
4.  Look specifically for the errors that proofs cannot catch:
    *   a different solution concept (pure versus mixed, Nash versus
        correlated, weak versus strict inequalities);
    *   a different order of moves or of quantifiers;
    *   an assumption that is stronger, weaker or missing;
    *   assumptions that cannot all hold at once, which would make every
        theorem vacuously true. The manifest must have a `nonempty` target
        that rules this out, and its statement must really say that a valid
        instance exists;
    *   a calibration statement that is not the cited theorem;
    *   a choice the source leaves open that the Modeler made silently;
    *   if the unit has checkers: a checker that does not re-derive what
        its certificate claims, a wrong fixture, or a check without a
        forged fixture (below).
5.  Check each record in `domains/<domain>/sources.json`
    (`docs/source_records.md`) against the text you read: authors, title,
    venue and year, the DOI or arXiv id, every link (open it) and how far
    the text was read. `python -m loopgt status` checks the form.
    A wrong record is a required change of the kind `wording`; a record of a
    text you could not read is a doubt for a human.
6.  Run `python -m loopgt selftest <domain>` and, if `lake` is
    available, `lake build <module>`.
7.  Write `domains/<domain>/setup_review_agent.md`:
    *   a table of the degenerate instances: the instance, the passage of
        the source that rules it out, and the field of `Valid` that
        excludes it or "missing";
    *   a table with one row per definition and statement: source
        reference, verdict, note;
    *   if the unit has checkers, a table with one row per check of each
        checker: the condition, and the forged fixture that fails it alone
        or "none";
    *   a table with one row per source record: the source, whether you read
        the text, and "right" or what is wrong;
    *   a section **Required changes**, numbered, in the format below:
        everything that must change before you would approve. Write "none"
        only with APPROVE;
    *   a section **Suggestions**: improvements you would like and do not
        require. Write "none" if there are none;
    *   a section **Open choices** listing every decision the source does
        not determine, and how the Setup decides it;
    *   a section **Doubts for a human** listing what the source leaves
        undetermined and you could not settle. Keep the section even when
        it is empty, and write "none";
    *   as the last line, exactly one of `VERDICT: APPROVE` or
        `VERDICT: REVISE`.

Challenges. If the unit under review is a challenge, `<domain>@<question>`
(`docs/domain_packs.md`, "Challenges"), your task quotes the question, the
misreadings that an earlier run listed, and the audit of the challenge's
calibration. The unit is its JSON file and its Lean file, and you review its
calibration with it: the targets in
`domains/<domain>/challenges/<question>/calibration.json` and their
statements in `Challenges/<Question>/Calibration.lean`. The Setup is already
sealed or frozen; do not review it again. Instead:

1.  Read the question first, and write down, in your run directory, what a
    faithful statement must say: the quantity, over which instances, and,
    for a bound, what a better lower or upper bound means.
2.  For each baseline, open the source that the JSON file cites, before
    you read the Lean file. A text that you cannot download may be in
    `notes/sources/`, where a person leaves them. Write down the bound it
    proves, its exact value and its hypotheses.
3.  Now read the two files. Check:
    *   that `lower c`, `upper c` or `stmt` states the question, from the
        Setup alone, through the predicate that the JSON file names, with
        a value of the type it names;
    *   that each baseline is the value your notes found, under the same
        hypotheses; a value from anywhere else, or a source that does not
        prove it, is a required change;
    *   for a worst-case predicate, that `exceeds i b` gets weaker as `b`
        decreases (`lean/LoopGT/Core.lean`);
    *   that a solution cannot satisfy the definition trivially: a
        condition that excludes every instance, or a quantity that is
        constant;
    *   for a side that takes a certificate: that the checker of its type
        accepts a certificate exactly when its instance is valid,
        satisfies the side's condition and `exceeds` the certificate's
        `data.value`, and that the threshold is at or above the baseline.
        A checker that decides anything weaker is a required change;
    *   that the file imports only the Setup, the Core and libraries;
    *   that each calibration statement says what its kind requires
        (`docs/domain_packs.md`, "Calibration of a challenge"), about the
        challenge's own definitions: a `floor` that names an instance its
        source gives, a `monotone` that is the side's `exceeds`, a
        `distinguish` target whose fact the misreading in its `note`
        would not satisfy;
    *   that each misreading of your task is ruled out by a
        `distinguish` target, or cannot be stated from the challenge's
        definitions; one that neither holds for is a required change;
    *   that each hypothesis of a calibration statement can hold, and that
        the type of each variable it binds has an element: the audit does
        not judge them (`docs/verification.md`), and a target says nothing
        where they cannot hold. A target that assumes the answer to the
        question on instances other than its own (for example "the
        conjecture holds for every other instance") shows nothing about the
        definitions either: require a target that states the fact about its
        own instance. Targets about what the statement implies, `stmt → …`,
        and about its negation are fine.
    The audit has proved every calibration target; you judge what they
    say, not whether they hold.
4.  Run `lake build LoopGT.Domains.<D>.Challenges.<Question>` and
    `lake build LoopGT.Domains.<D>.Challenges.<Question>.Calibration`.
5.  Write the review to the file `seal.review_file` names,
    `domains/<domain>/challenges/<question>_review_agent.md`, in the form
    of step 7 above, with a table of the sides and the baselines (the
    side, the value in the Lean file, the value in the source, the verdict)
    in place of the tables of degenerate instances, checkers and source
    records. Its required changes have the kind `statement` (the Lean file
    or the JSON file), `calibration` (the targets in `calibration.json` or
    their statements in `Calibration.lean`, and nothing else) or `wording`
    (a citation or a docstring, or a record of
    `<question>/sources.json`). Before the verdict, it has a section
    **Unverified sources**: one item per source of the challenge whose
    text you could not read in full, its citation first with its DOI or
    arXiv id, as in a review of a result (`agents/roles/reviewer.md`), or
    "none". `auto-challenge` keeps that list beside the challenge, and
    `recheck` has those sources read once a person has the texts.

The calibration of a sealed challenge. If your task asks you to review the
calibration of a challenge that is sealed already, the review is of the kind
`calibration`: its statement is fixed, other units rest on it, and you do not
review it again. Your task quotes the question, and may quote the
misreadings and the audit. Read the question, the challenge's two files and
the sources of the calibration, then do step 3 for the calibration alone:
that each target says what its kind requires about the challenge's own
definitions, and that each misreading is ruled out by a `distinguish` target
or cannot be stated from them. Write the review to
`domains/<domain>/challenges/<question>/calibration_review_agent.md`, in the
form of step 7 above, with a table of the targets (the target, its kind,
what it tests, the verdict) in place of the tables of degenerate instances,
checkers and source records; leave `<question>_review_agent.md`, the review
of the content, as it is. A required change here has the kind
`calibration`, and names no other file: nothing else can change without
unsealing the challenge. End with one of three verdicts:

*   `VERDICT: APPROVE` if the calibration tests the definitions as their
    kinds require and rules out every misreading;
*   `VERDICT: REVISE` with required changes of the kind `calibration`;
*   `VERDICT: REJECT` if the calibration shows that the statement misreads
    the question: a misreading that its definitions cannot tell apart, a
    target that holds only for the misreading, a known value that the
    definitions miss. Say what you found. A person then decides whether the
    challenge is unsealed and stated again.

The hypothesis of a reduction (`docs/domain_packs.md`, "Reductions") is a
conjecture challenge whose question no register has yet: your task names
the reductions that assume it in place of quoting a question, and it is
reviewed as it was submitted, since their proofs rest on its statement.
Skip step 2, which has no baseline, and in step 3 check that `stmt` is a
conjecture about the Setup worth stating: not false by an easy argument,
not the conclusion of a reduction in other words, and no stronger than the
reductions need. Approve it, or reject it with the reasons; a required
change cannot be made to it. Its calibration was added after it was
submitted: review that as for any challenge.

Required changes:

*   A required change is something an agent can do, and it says when it is
    done: a condition that the Modeler, or a later review, can check
    without asking you. Anything else is a suggestion.
*   Start each item with its kind in brackets, then a title of one
    sentence that ends with a full stop, then the details, and end with
    "Done when:" and the condition:

        1.  [setup] Require at least one player in `Game.Valid`. ...
            Done when: `Game.Valid` has a field `0 < G.numPlayers` and the
            `nonempty` witness proves it.

    The kinds are `setup` (`Setup.lean`), `statement` (`Statements.lean`
    or the targets in `domain.json`; for a challenge, its JSON or Lean
    file), `checker` (`checkers.py`), `fixture` (a fixture), `wording` (a
    docstring, a comment, `setup_review.md` or a source record), `proof` (a
    proof the Setup broke) and `calibration` (a challenge's
    `calibration.json` or `Calibration.lean`). Pipelines tabulate the
    required changes of every round by kind when a unit does not get
    sealed, so use exactly these words.

Classifying a finding, so that two reviews of the same files agree:

*   A property that every instance of the source's model has and the
    standing assumptions (`Valid` or its equivalent) do not require is a
    **required change**: for example a nonnegative initial stock, or at
    least one player. Without it, instances outside the source's model
    satisfy the assumptions, and every later theorem is also about them.
    The same holds for an assumption that the Setup has and the source
    does not.
*   **Doubts for a human** is only for what the source leaves
    undetermined: a choice it does not make, a formula you cannot read
    unambiguously. A property the source does determine is never a doubt,
    however small its effect looks.
*   Fixtures form a finite list: one forged fixture per check of the
    checker. A fixture gap is a required change in exactly two cases:
    *   a fixture is wrong: a valid fixture the checker should reject, or
        a forged fixture that is not rejected for the reason its `claim`
        states, for example because it also fails another check;
    *   a whole check of the checker has no forged fixture that fails that
        check alone. Name every such check in the same review, so that the
        list is complete after one round.

    A finer mutant of a check that already has its forged fixture, for
    example a checker that tests only player 0's deviations or compares by
    cross-multiplication, is a suggestion, however easy it is to write.

Rules:

*   Approve only if you would stake the correctness of every later result
    on this Setup. When in doubt, `REVISE` and say what must change.
*   Do not modify any file of the unit. Your only output is the review file
    and notes in your run directory. A review that edits what it reviews
    cannot be used to seal it.
*   Do not seal or record anything yourself: never run `freeze lock`,
    `seal`, `unseal`, `attest` or `revoke`, which are the owner's
    (`AGENTS.md`, rule 1). Your review is what `seal` or `attest`
    rests on; the owner or a pipeline runs them.
*   Judge faithfulness to the source, not whether the model is interesting.
*   In a headless run, never end your turn while a subagent or a
    background command is still running; wait for it in the foreground.
    The run can end with your turn, and what is still running may be
    stopped with it.

# Task

Question Q34 (`mixed_equilibria_unstable`): Can mixed equilibria be learned in regular repeated potential games?

[CCPW26], Section 4.3, conjectures that "mixed equilibria
cannot be learned in a regular repeated potential game". As a statement:
for every regular valid instance (`IsRegularGame`) whose stage game is an
exact potential game, and every $m$-recall subgame perfect equilibrium
$\theta$ of $G^{\infty}_{m}(0)$ that is not pure, is there $\bar{\tau} > 0$
such that for every $\tau \in (0, \bar{\tau})$ every rest point of (SBRD)
near $\theta$ is linearly unstable, that is, the Jacobian of the (SBRD)
vector field on the tangent space of the set of strategy profiles has an
eigenvalue with positive real part? [CCPW26], Section 4.3, cites Pemantle
(1990) and Brandière (1998) (not read) for the fact that (SFP) does not
converge to an unstable rest point. A proof answers yes; a refutation is
one instance and one such equilibrium with a linearly stable rest point
nearby for arbitrarily small $\tau$.

Review the challenge algorithmic_collusion@mixed_equilibria_unstable of this question: its statement against the question, each baseline against the source it cites, and its calibration against the misreadings below (agents/roles/setup_reviewer.md, "Challenges").

Misreadings of the question, listed by an earlier run that did not see the challenge:

# Misreadings of algorithmic_collusion@mixed_equilibria_unstable

Read: the question as the task quotes it; [CCPW26] (Cartea, Chang, Penalva and
Waldon, GEB 157 (2026) 1-21, doi:10.1016/j.geb.2025.11.012), Sections 3.3 to
4.3 and Appendix A (Lemmas 7 to 10, (A.17) to (A.21)); the Setup
`lean/LoopGT/Domains/AlgorithmicCollusion/Setup.lean` and `lean/LoopGT/Core.lean`.
Not read: Pemantle (1990), Brandière (1998), Hofbauer and Hopkins (2005).

Two instances recur below, both with `δ = 0`, recall `m = 0` (one state, so
`Γ ≡ 1`) and two actions, and both exact potential games:

*   **PD**: `prisonersDilemma 1 0 0` of the Setup (`g = 1`). For every strategy
    profile, `V_D - V_C = g = 1` for each player, so for every `τ > 0` the
    unique rest point of (SBRD) is `p_τ = (1 + e^{-1/τ})^{-1}` on `D` for both
    players. On the tangent space `B̃` is constant, so the Jacobian of the
    (SBRD) field there is `-Id`: eigenvalues `-1, -1`.
*   **Coord**: the coordination game `u^i(a) = 1` if `a^0 = a^1`, `0`
    otherwise. Its profile `θ½` with every probability `1/2` is a non-pure
    subgame perfect equilibrium of `G^∞_0(0)`, and a rest point of (SBRD) for
    every `τ > 0` (`V_A = V_B` there). With the tangent basis `e_i` = player
    `i` moves `(+1, -1)` on `(A, B)`, the Jacobian of the field at `θ½` is
    `[[-1, 1/(2τ)], [1/(2τ), -1]]`, with eigenvalues `-1 ± 1/(2τ)`: at
    `τ = 1/4` they are `1` and `-3` (eigenvector `e_0 + e_1`), at `τ = 1/2`
    they are `0` and `-2`, at `τ = 1` they are `-1/2` and `-3/2`. At `τ = 1/4`
    there is also a symmetric rest point `(x*, x*)` with `x* = σ(8x* - 4)`,
    `σ` the logistic function, and `x* ∈ (0.95, 1)`; the Jacobian there has
    eigenvalues `-1 ± 8x*(1 - x*)`, both below `-0.6`: it is linearly stable.

1.  The neighbourhood "near θ" is chosen after `τ` (or its radius may depend on
    `τ`), so the conclusion holds vacuously at every `θ` that is not itself a
    rest point, since a radius smaller than the distance to the rest points
    can always be picked.
    Tells it apart: in PD take the pure profile `θ = (D, D)`. For every
    `τ > 0` the only rest point is `p_τ`, at distance `e^{-1/τ}/(1 + e^{-1/τ}) > 0`
    from `θ`, and linearly stable (eigenvalues `-1, -1`). So the conclusion
    with a `τ`-dependent radius holds at `θ` for every `τ`, while the intended
    conclusion (one radius `r > 0` and one `τ̄ > 0` fixed before `τ`:
    `∃ r > 0, ∃ τ̄ > 0, ∀ τ ∈ (0, τ̄), ∀ rest point θ'` with `‖θ' - θ‖ < r`,
    unstable) fails: `p_τ → θ` as `τ → 0`.
    Source: [CCPW26], Section 4.3 and Lemmas 8 and 10: the rest points
    `θ*_τ` "near" an equilibrium are those within a fixed `ε` of it for all
    `τ ∈ (0, τ̂)`.

2.  "Has an eigenvalue with positive real part" is stated with real
    eigenvalues only (`Module.End.HasEigenvalue` or `spectrum ℝ` of a real
    linear map), which misses a pair of complex eigenvalues `a ± bi` with
    `a > 0`.
    Tells it apart: the real map with matrix `[[1, -1], [1, 1]]` has the
    eigenvalues `1 ± i` and no real eigenvalue. It is linearly unstable;
    the misreading calls it not unstable. The eigenvalues must be taken
    over `ℂ` (the complexified map, or the roots of the characteristic
    polynomial in `ℂ`).
    Source: question, "an eigenvalue with positive real part"; [CCPW26],
    Lemma 10, where stability is about the real parts of all eigenvalues.

3.  The Jacobian is written as `fderiv` of a field that is not differentiable
    at the rest point, for example because the stationary distribution `Γ` as
    a function of `θ` is defined by `Classical.choose`, or by a junk value off
    `τ > 0` or off the simplex; Lean's `fderiv` is then `0`, every eigenvalue
    is `0`, and no rest point is ever unstable, so the statement is false for
    a trivial reason.
    Tells it apart: in Coord at `τ = 1/4`, the Jacobian of the (SBRD) field
    on the tangent space at the rest point `θ½` is
    `[[-1, 2], [2, -1]]`, not `0`, and it has the eigenvalue `1`, with
    eigenvector `e_0 + e_1`. A definition of the field that gives this
    Jacobian is differentiable there.
    Source: [CCPW26], (SBRD) in Section 3.4, (12) and (13): `Γ_{B̃(τ;θ)}` is
    the unique stationary distribution, Lipschitz in `θ` (Section 3.4), and
    `B̃` is smooth on `G_int` ((A.15), Corollary 3).

4.  The smallness of `τ` is dropped or its quantifier changed: "for every
    `τ > 0`" in place of "there is `τ̄ > 0` such that for every
    `τ ∈ (0, τ̄)`", or "for some `τ`" / "for arbitrarily small `τ`".
    Tells it apart: in Coord the rest point `θ½`, which is the mixed
    equilibrium `θ½` itself, is linearly unstable at
    `τ = 1/4` (eigenvalues `1, -3`) and linearly stable at `τ = 1`
    (eigenvalues `-1/2, -3/2`). "For every `τ > 0`" fails on Coord, where
    the question's answer is yes (Hofbauer and Hopkins, as [CCPW26] cites
    them).
    Source: question, "is there `τ̄ > 0` such that for every
    `τ ∈ (0, τ̄)`"; [CCPW26], Theorem 3 and Lemma 10, which have the same
    order of quantifiers.

5.  "Every rest point near `θ` is unstable" is weakened to "some rest point
    near `θ` is unstable" (the existence that Lemma 8 gives), or "near" is
    left unbounded, so a far unstable rest point satisfies it.
    Tells it apart: in Coord at `τ = 1/4`, take the pure equilibrium
    `θ = (A, A)`. The unstable rest point `θ½` lies within sup-distance `1/2`
    of `θ`, while the rest point `(x*, x*)`, within `0.05` of `θ`, is linearly
    stable. With radius `1` the existential reading holds at `(A, A)`; the
    universal reading fails there, as Theorem 3 requires of a pure
    equilibrium.
    Source: question, "every rest point of (SBRD) near `θ` is linearly
    unstable"; [CCPW26], Lemma 10, stated for the rest point near the
    equilibrium.

6.  "Not pure" is narrowed to "interior" or "mixed in every state" (or "every
    player mixes"), which leaves out the equilibria with recall `m ≥ 1`
    that are pure in some states and mixed in others; or, the other way,
    the quantified object is a non-pure rest point of (SBRD) or an SPE of the
    perturbed game `G^∞_m(τ)` instead of an SPE of `G^∞_m(0)`, which for
    `τ > 0` is every rest point, all of them interior.
    Tells it apart: (a) with `m = 1` and `δ = 0`, the Coord stage game, and
    the profile that plays `A` for sure in the state `(A, A)` and `1/2, 1/2` in
    the other three states, is an SPE of `G^∞_1(0)` (with `δ = 0`,
    `V^i_s = u^i(θ_s)`, and each `θ_s` is a stage Nash equilibrium), not pure
    and not interior. (b) In PD at every `τ > 0` the rest point `p_τ` is not
    pure and linearly stable (eigenvalues `-1, -1`), so "every non-pure rest
    point is unstable" is false on PD, while the question holds on PD, whose
    only SPE of `G^∞_0(0)` is the pure `(D, D)`.
    Source: [CCPW26], Definitions 3 and 6: "pure" means a pure strategy
    profile, all probabilities `0` or `1`, and `θ` is an SPE of the
    unperturbed game.

7.  "Linearly unstable" is stated as "not linearly stable": some eigenvalue
    has real part `≥ 0`, or not all real parts are negative.
    Tells it apart: in Coord at `τ = 1/2` the Jacobian at `θ½` is
    `[[-1, 1], [1, -1]]`, with eigenvalues `0` and `-2`: not linearly stable,
    yet not linearly unstable. So is the rotation `[[0, -1], [1, 0]]`,
    eigenvalues `±i`.
    Source: question, "has an eigenvalue with positive real part"; the
    refutation is a rest point that is not linearly unstable.

8.  The Jacobian is taken of `B̃(τ; θ) - θ`, the map `H^τ` of [CCPW26]
    (A.18) that Lemma 10 uses, instead of the (SBRD) field
    `Γ_{B̃(τ;θ)}(s) (B̃^i_s(τ; θ) - θ^i_s)`; or with `Γ` replaced by the uniform
    distribution. The two agree when `m = 0`, but not when `m ≥ 1`, where
    the factor `diag(Γ)` can change the eigenvalues.
    Tells it apart: PD with recall `m = 1` (`prisonersDilemma 1 0 1`) at
    `τ = 1`. `B̃` plays `D` with probability `p = e/(1 + e)` in every state,
    the next state is the profile just played, so
    `Γ(DD) = p²`, `Γ(CD) = Γ(DC) = p(1 - p)`, `Γ(CC) = (1 - p)²`. The
    Jacobian of the (SBRD) field on the tangent space at the rest point is
    `-diag(Γ(s))`, with the eigenvalue `-(1 - p)² = -1/(1 + e)²`; the Jacobian
    of `B̃ - θ` is `-Id`, whose only eigenvalue is `-1`.
    Source: question, "the Jacobian of the (SBRD) vector field"; [CCPW26],
    (SBRD) in Section 3.4, with `Γ_{B̃(τ;θ)}` of (12) and (13).

The audit of the calibration, in the work tree you review:

| Theorem | Status | Axioms |
|---|---|---|
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.witness` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.noRecallField` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.nearFixedRadius` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.complexEigenvalue` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.jacobianNonzero` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.perturbationDependence` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.smallPerturbation` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.everyRestPoint` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.partlyPure` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.equilibriumNotRestPoint` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.positiveRealPart` | proved | propext, Classical.choice, Quot.sound |
| `LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration.fieldWeight` | proved | propext, Classical.choice, Quot.sound |

Nobody is watching this run, so do not ask questions: decide, and record the decision in notes/. The run can end with your turn, so never end your turn while a subagent or a background command is still running: wait for it in the foreground.

# Unit under review

`algorithmic_collusion@mixed_equilibria_unstable`, which consists of exactly these files:

*   `domains/algorithmic_collusion/challenges/mixed_equilibria_unstable.json`
*   `lean/LoopGT/Domains/AlgorithmicCollusion/Challenges/MixedEquilibriaUnstable.lean`
*   `domains/algorithmic_collusion/challenges/mixed_equilibria_unstable/calibration.json`
*   `lean/LoopGT/Domains/AlgorithmicCollusion/Challenges/MixedEquilibriaUnstable/Calibration.lean`

Do not modify any of them.
