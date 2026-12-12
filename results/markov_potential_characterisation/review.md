# Review: markov_potential_characterisation

Reviewer run `20261212T102401Z-reviewer-claude-code-2047`, round 4. Unit
under review: `domains/algorithmic_collusion/claims/markov_potential_characterisation.json`
and `lean/LoopGT/Domains/AlgorithmicCollusion/Claims/MarkovPotentialCharacterisation.lean`,
as they are in the work tree of this run.

I followed the order of the role. I read `claim.md`, the claim unit and the
sealed Setup, then did my own literature search and wrote
`review_literature.md`. Only after that did I read `evidence.md`,
`summary.md`, `response.md`, the previous review, `sources.json`,
`review_refutation.md`, the proof files and the domain's `frontier.md`.
Scratch files are in
`runs/20261212T102401Z-reviewer-claude-code-2047/scratch/`: `check.py`, its
output `check_out.txt`, and the audit output `audit.txt`.

## Summary of the judgement

The claim is sound. The audit proves it with the standard axioms only, the
statement is a faithful instance of `Holds` with its `Witness` on the sealed
Setup, and every hypothesis can hold. The text claims no more than the theorem
proves, and it credits what is known. That covers the "if" direction
(Leonardos et al.; Zhang, Ren and Li, Lemma 7) and the refutation of the
source's own Prisoners' dilemma at `g = 1`, which is the noiseless Game 1 of
Zhang, Ren and Li read on the last slot of the window. The three required
changes that `response.md` quotes from the operator's chosen review are all
done.

Significance: I grade it `SUBSTANTIVE`. My search found no statement of the
"only if" direction for finite stochastic games, and none for repeated games
with recall in particular. The closest necessity results, Macua, Zazo and
Zazo, Theorem 2, and Guo and Zhang, Proposition 4.8, are in continuous models
that exclude the Setup. The result also shows that a lemma in a 2026 Games
and Economic Behavior article, which carries that article's Lyapunov route to
convergence (Proposition 1, Theorems 2 and 3), holds only for team games up to
constants once there is recall and `δ > 0`.

## Soundness

### Verification

`python3 -m loopgt audit algorithmic_collusion`, run in this run, ends with
exit code 0 and reports:

*   `LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation.markovPotentialCharacterisation`:
    `proved`, axioms `propext`, `Classical.choice`, `Quot.sound`, no
    literature axiom, no `vacuous` flag.
*   Review levels: the domain `algorithmic_collusion` at `agent`; the claim
    unit at `draft`, as expected before sealing.

There are no certificates, so there was nothing for `verify`. A search of
`Claims/MarkovPotentialCharacterisation/` finds no `sorry`, `axiom` or
`native_decide`. `python3 -m loopgt freeze check` reports "frozen files OK".
The theorem is `markovPotentialCharacterisation : Stmt_markovPotentialCharacterisation`
(`Proof.lean`, line 83), the theorem named in the claim unit. Trust level L1
is right.

### Faithfulness

The statement uses only definitions of the sealed Setup:
`Instance.Valid`, `IsPotentialGame`, `IsMarkovPotential`, `prisonersDilemma`
and `family`. It adds one definition of its own, `IdenticalUpToConstants`,
which is what its docstring says. I compared the Setup's definitions with the
source, from `notes/sources/alvaro2026.pdf`:

*   `IsMarkovPotential` matches [CCPW26], Definition 2, (22): one `Φ_s(θ)`,
    and the equality "for all `0 < i ≤ I`, `s ∈ S`, and `θ^i, θ^{i'} ∈
    Δ(A^i)^{|S|}`, `θ^{-i}`". That is pointwise in every state, over all
    stationary strategies. The Lean version quantifies over strategy profiles
    `θ` and strategies `σ`, with `Function.update θ i σ`. These are the same
    quantifiers.
*   `IsPotentialGame` is Monderer and Shapley's exact potential.
*   `continuationValue 0` is the closed form (A.15).
*   `prisonersDilemma` is the table of Appendix B: `1, -g, 1+g, 0`, with
    "`g > 0`" in the source.

The statement is `Witness ∧ Holds ∧ (PD part)`. Its `Holds` has the same
family and condition as its `Witness`, as rule 2 asks. This is a
characterisation (an `↔` inside `Holds`), not a generalisation or a bound, so
no `Weaker` or `Tighter` applies.

### My reading of the Lean statement

From the Lean files alone, `Stmt_markovPotentialCharacterisation` says:

1.  **`Witness family IsPotentialGame`.** Some instance `G` exists with
    `G.Valid`: at least two players, at least one action, `0 ≤ δ < 1`. Its
    stage game has an exact potential: some `φ` on profiles has
    `u^i(a[i ↦ b]) − u^i(a) = φ(a[i ↦ b]) − φ(a)` for every player `i`,
    profile `a` and action `b`.
2.  **`Holds family IsPotentialGame (…)`.** Take any instance `G` that is
    valid and has an exact potential stage game, with any recall `m ∈ ℕ`
    (including 0). For it, the following are equivalent:
    *   (a) Some `Φ : State → StrategyProfile → ℝ` has
        `Φ_s(θ) − Φ_s(θ[i ↦ σ]) = V^i_s(0; θ) − V^i_s(0; θ[i ↦ σ])` for every
        player `i`, every strategy profile `θ` (a mixed action in every state
        for every player), every strategy `σ` and every state `s`. Here `V`
        is the closed-form unperturbed continuation value.
    *   (b) `m = 0`, or `δ = 0`, or for all players `i, j` and all profiles
        `a, b`, `u^i(a) − u^j(a) = u^i(b) − u^j(b)`.
3.  **PD part.** For all reals `g` and `δ` and every natural `m` with
    `0 < δ`, `δ < 1` and `1 ≤ m`, `prisonersDilemma g δ m` satisfies (a) if
    and only if `g = −1/2`. No validity or potential hypothesis is written
    here. The theorem holds anyway, since the PD is valid and a potential game
    for every real `g` (`Stmt_pdPotential`).

This is what the title, `claim.md`, `summary.md` and the `claim` field of
`result.json` say, and they say no more. The text's "for every gain `g > 0`
that the source considers it is a repeated potential game and not a Markov
potential game" is part 3 together with `Stmt_pdPotential`. "Refutes Lemma 1
for every `g > 0`", with `δ ∈ (0, 1)` and `m ≥ 1` named, is what part 3
proves. The model paragraph of `claim.md` names the one assumption of the
Setup that the title leaves out: all players have the same action set, an
assumption of the source.

### Hypotheses

Every hypothesis can hold, and every bound type is inhabited.

*   Part 2, case (a) false: `prisonersDilemma 1 (1/2) 1` is valid, has the
    potential `φ(CC)=0, φ(DC)=φ(CD)=1, φ(DD)=2` (I checked every deviation in
    `check.py`), and has `u^0 − u^1 = −3` at `CD` and `0` at `CC`. It is also
    the witness of part 1 in the proof.
*   Part 2, case (a) true: `prisonersDilemma (−1/2) δ m` for any `δ ∈ (0, 1)`
    and `m ≥ 1`.
*   Part 3: `g = 1`, `δ = 1/2`, `m = 1`.

No part is true only because a hypothesis cannot hold.

### Refutation

The Explorer's report (`review_refutation.md`, run
`20261212T102000Z-explorer-claude-code-f05e`) gives `HYPOTHESES: satisfied`
and `REFUTATION: none`. It gives no counterexample. I checked the instances
and computations that it gives, in exact rationals, with my own script
(`check.py`, seed 3):

*   Its potential for `prisonersDilemma 1 (1/2) 1`: it holds on all
    deviations.
*   Its explicit PD cycle, with player 0 switching ALLC ↔ ALLD and player 1
    switching ALLC ↔ "copy player 0's last action", starting at (ALLC, ALLC):
    the cycle sum is `(1+2g)δ/(1−δ)` at every state whose last slot has player
    0 playing C. I checked 1,260 states (`m ∈ {1,2,3}`,
    `g ∈ {−3, −1/2, 0, 1, 7/3}`, `δ ∈ {10^{−6}, 1/2, 999/1000}`), with 0
    mismatches on the states the formula covers. At `g = −1/2` the sum is 0 at
    every state, including those whose last slot has D. I also redid by hand
    the steps of Zhang, Ren and Li's cycle that `claim.md` reports:
    `(2δ−1)/(1−δ)`, `0`, `1/(1−δ)` and `δ/(1−δ)`, with sum `3δ/(1−δ)` at
    `g = 1`, and in general `(1+2g)δ/(1−δ)`. Both agree with `claim.md`.
*   I could not rerun the Explorer's 1,819 random games, since its scripts
    are in its own run directory. My checks below cover the same ground at
    the edges it names.

The Explorer reached the smallest instances (`I = 2`, `n = 2`, `m = 1`), the
single-action case `n = 1`, `δ` near 0 and near 1, three and four players, and
`m = 2, 3`. It did not test `δ = 0` with `m ≥ 1`, or `m = 0` with `δ` near 1,
on a game that is not identical up to constants. These are the edges where the
"if" side holds for a reason other than identical interests. Nor did it test a
dummy term that depends only on a third player. I tried these:

*   `δ = 0`, `m = 2`, PD at `g = 1`: the largest |sum| over 30 random mixed
    4-cycles is 0.
*   `m = 0`, `δ ∈ {1/2, 999/1000}`, PD at `g = 1`: the largest |sum| over 30
    random mixed 4-cycles is 0 in both cases.
*   Three players, `d^0(a) = 1{a^2 = 1}`, with player 1 a bystander, random
    `φ`, `δ ∈ {1/100, 9/10}`, `m ∈ {1, 2}`. The evidence's cycle, with
    `j = 2` reacting to player 0's last action, has sum `−δ/(1−δ)` (`−1/99`
    and `−9`), the formula of `evidence.md` with the sign of its orientation.
    The same cycle with `j = 1` reacting has sum 0. So the choice of `j`
    matters, and the proof picks it right: `j` is a player whose action moves
    `d^i`.
*   Two players, three actions, `m = 1`, `δ = 2/3`, with `u^1 = u^0 + 7/2`
    and random asymmetric `u^0`: `Φ = V^0` satisfies Definition 2 exactly in
    10 random mixed deviations, at every state.

None of this contradicts the claim, and the theorem is proved in Lean anyway.

### Honest labelling

*   The title, `claim.md`, `summary.md` and `result.json` claim no more than
    the theorem (above).
*   `claim.md` says that the claim concerns `G^∞_m(0)` only, and says nothing
    about `τ > 0`. It says that it does not decide whether Proposition 4 of
    Mguni et al. holds as its authors intend it. It also says that it does
    not decide whether the conclusions of Theorems 2 and 3 of [CCPW26] hold.
    All three are right. The proof of Lemma 1 in [CCPW26] rests on Proposition
    4 of Mguni et al., (22) in Appendix H.2 of arXiv:2103.09284, which I read.
    That proposition is an equality of expectations under `s ∼ P`, not one in
    every state.
*   Known results are credited:
    *   "If" direction: Leonardos et al., Proposition 3.2 and Remark 3, item
        2, and Zhang, Ren and Li, Lemma 7.
    *   The refutation at `g = 1`: Zhang, Ren and Li's noiseless Game 1.
    *   The cycle test: Zhang, Ren and Li, Lemma 6, and Monderer and Shapley,
        Theorem 2.8.
    *   Necessity in other models: Macua et al., Theorem 2, and Guo and
        Zhang, Proposition 4.8.
*   `summary.md` gives the trust level L1, the review level `draft` and the
    Setup's level `agent`. It does not present the result as final, as rule 3
    asks.

### Required changes of the previous review

`response.md` answers the review of run
`20261212T091518Z-reviewer-claude-code-2f20`, which the operator chose, and
quotes its three required changes. I checked each one against the files:

1.  **[wording] Game 1 in the statement file. Done.** The module docstring
    now says that the proof of Proposition 2 (Appendix A, part B.1, p. 23)
    sets `ε = 0`. I confirmed this in the v5 PDF: "we set ϵ = 0 and set
    initial state as s0 = 1 in Game 1", at the top of p. 23. It says that the
    noiseless Game 1 has the payoffs of the PD at `g = 1` minus 2. Table 2 of
    v5 gives (−1,−1), (−3,0), (0,−3), (−2,−2), which is right. It says that
    the "no Markov potential game" half at `g = 1` is their calculation,
    read on the last profile. "Noisy transitions" is gone, item 3 of the
    statement's docstring adds the attribution, and the audit reports
    `proved`.
2.  **[wording] Macua, Zazo and Zazo, Theorem 2. Done.** `sources.json` has
    a record of arXiv:1802.00899v2 that says how far it was read. `claim.md`
    states Theorem 2, Assumptions 1 to 4, (25) and (26), and why they exclude
    the Setup. I checked this against the v2 text: Assumption 1, "The state
    and parameter sets, X and W, are nonempty and convex"; Theorem 2 with (25)
    and (26); policies `π_k(x_i, w_k)`. Guo and Zhang are no longer called the
    closest necessity result.
3.  **[wording] Note of the González-Sánchez and Hernández-Lerma record.
    Done.** The note now agrees with p. 8 of v5: "[34,35] found that
    continuous MPGs can model applications such as the great fish war …",
    and "efforts attempting to identify conditions such that a SG is a MPG,
    e.g., [35, 36, 61]".

### What the result does with its sources

*   No record has `improved_to`, and none is needed: the claim improves no
    bound.
*   Zhang, Ren and Li, `poses_question`, Section 4, with `answered: part`.
    Their question, sufficient and necessary conditions for a stochastic game
    to be a Markov potential game, is posed for all stochastic games. The
    claim answers it for the class of repeated potential games with
    sliding-window recall, so `part` is right.
*   The three `contains_result` uses say what is known, in the right places:
    Leonardos et al., Proposition 3.2 and Remark 3, item 2; Zhang, Ren and
    Li, Section 5.1 with Appendix A, B.1; and Zhang, Ren and Li, B.2,
    Lemma 7.
*   The title in `result.json` claims no more than the theorem. It is 88
    characters, and "with recall" stands for `m ≥ 1`.

## Significance

**Novelty.** The "if" direction is known or immediate, and the claim says so.
The refutation of Lemma 1 at the source's own PD with `g = 1` is, as a
computation, Zhang, Ren and Li's noiseless Game 1, lifted to the window. The
claim says so in all three texts and in the source record. Zhang, Ren and Li
did not connect it to [CCPW26], which appeared later. The "only if" direction
is new by my search (`review_literature.md`):

*   No source I found states it for finite stochastic games, nor for any class
    that contains repeated games with recall.
*   The closest necessity results are Macua et al., Theorem 2, and Guo and
    Zhang, Proposition 4.8. The first works with convex state and parameter
    sets and differentiable rewards and transitions; the second with
    continuous-time linear-quadratic games under a controllability (rank)
    condition. Neither model contains the Setup.
*   Guo and Zhang's Remark 4.5 has the same moral: when each player can move
    the state, only identical interests survive. That moral, in a finite
    model with arbitrary payoffs, is the content of the claim.
*   Zhang, Ren and Li write that "identifying sufficient and necessary
    conditions … are important furture directions", and Guo and Zhang that
    "there are few known examples of MPGs beyond the team Markov game".
*   No follow-up of [CCPW26] that I found notices the failure of Lemma 1. The
    one citing work I opened, Wang and Wu, arXiv:2610.36306, does not mention
    Markov potential games.

**Meaningful.** It covers every repeated potential game that a modeller would
write down: any number of players, any number of actions and any recall. The
conclusion is about the source's own example. It also settles the scope of a
published lemma that the source's Proposition 1 and, through it, its Theorems
2 and 3 use for repeated potential games.

**Standard argument?** The tool is standard: a closed 4-cycle telescopes the
potential (Monderer and Shapley, Theorem 2.8; Zhang, Ren and Li, Lemma 6).
The construction is one cycle of pure strategies, in which a player `j`
reacts to `i`'s last action. It works for every potential stage game with a
dummy term that is not constant, and Game 1 of Zhang, Ren and Li already uses
such a reactive strategy. So the proof is short. But rubric item 6 asks
whether the result is a known argument restated "unless the change alters a
conclusion at instances people care about". Here it does. No source states
the classification, and it shows that a published lemma holds only in the
team case up to constants.

**Burden for SUBSTANTIVE.**
*   Closest results, named and cited:
    *   Zhang, Ren and Li, arXiv:2106.00198 v5, Game 1 and Proposition 2:
        one two-player game with an indicator state, which is not a Markov
        potential game.
    *   Macua, Zazo and Zazo, arXiv:1802.00899, Theorem 2, and Guo and
        Zhang, arXiv:2310.02259, Proposition 4.8: necessity in continuous
        models.
*   Why the claim goes beyond them: a full equivalence for every finite exact
    potential stage game under sliding-window recall, a class that none of
    them covers. It turns one non-example into a classification, and it
    refutes, and fixes the scope of, a lemma in [CCPW26].

**Strongest reason for a lower grade, and why it fails.** One could argue
that this is `INCREMENTAL`, or even `KNOWN`. Once Zhang, Ren and Li's Game 1
is known, the necessity direction is "the same cycle with general payoffs":
deviate to a constant action, and let the other player copy your last action.
By that argument it is a standard corollary of their example together with
Lemma 6. I considered this and do not accept it, for three reasons:

*   Their Game 1 refutes one sufficient condition at one payoff table. It does
    not show that only constant dummy terms survive.
*   The step from "some cycle fails for this table" to "for every non-team
    potential game, some cycle fails" needs a choice of the reacting player
    whose action moves `d^i`. My three-player check shows that the wrong
    choice gives sum 0. It also needs a proof that invariance under every
    single change of another player's action makes each `d^i` constant
    (`eq_of_invariant`). This is short but not a restatement.
*   The conclusion changes what is known about a published result at the
    instances that its authors use.

What would settle the grade the other way: a text that states this
classification, or the necessity direction, for finite stochastic games
whose state records past actions. That could be in González-Sánchez and
Hernández-Lerma (2013), which I could not read, though by its abstract and
its descriptions in Macua et al. and Mguni et al. it treats continuous,
differentiable models. It could also be in the literature on dynamic or
"state-based" potential games. My searches found no such text.

## Strongest reason to reject that I considered

The objection would be that "refutes Lemma 1" overstates. The authors cite
Mguni et al.'s Proposition 4, an equality in expectation over states, so
perhaps they meant a weaker, averaged notion, under which Lemma 1 might hold.
Then the Setup's pointwise `IsMarkovPotential` would be a convenient variant
rather than the source's definition.

It fails for three reasons:

*   Definition 2 of [CCPW26], (22), as printed, quantifies over every state
    `s ∈ S`, and the Setup copies it.
*   Proposition 1 of [CCPW26] uses `Φ_μ = Σ_s μ(s) Φ_s` for *every*
    full-support `μ`, which needs a potential in each state.
*   `claim.md` says in words that the claim does not decide whether
    Proposition 4 of Mguni et al. holds as its authors intend it.

A second objection is that the Setup is at review level `agent`, not
`human`. That limits how far the status can go, not the verdict, and
`summary.md` states it.

## Required changes

none

## Source checks

| Source | Read the text? | Check |
|---|---|---|
| Cartea, Chang, Penalva, Waldon, GEB 157 (2026) 1-21, doi:10.1016/j.geb.2025.11.012 | yes: owner's copy in `notes/sources/`, Section 4.2, Definition 2, Lemmas 1-2, Proposition 1, proof of Lemma 1, Appendix B | right. Crossref agrees on authors, title, volume 157 and pages 1-21. Role `model` at Section 3.1, Definition 2 and Appendix B is right |
| P. Chang, DPhil thesis, Oxford 2025, doi:10.5287/ora-2zzb1a9gw | yes: open PDF on ORA, Chapter 4, Definition 2 and Lemma 1 | right. The DOI redirects to the ORA page. Lemma 1 reads "A repeated potential game with bounded memory strategies is a Markov potential game" |
| Leonardos, Overman, Panageas, Piliouras, arXiv:2106.01969v4 | yes: v4 PDF, Definition 2, Examples 1-2, Proposition 3.2, Remark 3 | right. The `contains_result` value agrees with C1, C2 and Remark 3, item 2. (The venue is ICLR 2022, as [CCPW26] cites it; "arXiv preprint" is not wrong for the version read. See Suggestions) |
| Zhang, Ren, Li, arXiv:2106.00198v5 | yes: v5 PDF, Definition 3 and the paragraph after it, footnote 1, Section 5.1, Table 2, Appendix A (Lemma 6, Proposition 2 and its proof, Lemmas 7-8) | right. The places, pages and values agree with the text. The parenthesis "(footnote 1)" is loose, see Suggestions |
| Monderer, Shapley, GEB 14 (1996) 124-143, doi:10.1006/game.1996.0044 | no: Crossref only | right (Crossref agrees). `read: none` and empty `uses` are right |
| Mguni et al., arXiv:2103.09284v4 | yes: Appendix H.2, statement of Proposition 4, (22) | right. It is an expectation under `s ∼ P(·\|)`, not pointwise. Appendix H.2, "Proof of Main Results", is the right place |
| Fardno, Zahedi, arXiv:2405.08206v1 | yes: abstract, Sections 1-3 | right. "We … present a counterexample to Theorem 1 in [12]", with `S = [0,1]` and `A^1 = A^2 = [0,1]` |
| Valcarcel Macua, Zazo, Zazo, arXiv:1802.00899v2 | yes: v2 PDF, Section 2 (Assumptions 1-4), Section 4 (Theorem 2, (25), (26) and the remarks after it) | right |
| Guo, Zhang, arXiv:2310.02259v3 | yes: v3 PDF, introduction, Theorem 2.2, Remark 2.1, Proposition 4.8, Remark 4.5 | right. The quote of Remark 2.1 is word for word. Proposition 4.8 is a continuous-time LQ game with full row rank `B_i`, and equal `Q`, `R` and `G` |
| González-Sánchez, Hernández-Lerma, SpringerBriefs 2013, doi:10.1007/978-3-319-01059-5 | no: Crossref only | right as a record. Crossref agrees on title, authors, series and year. The note's account of p. 8 of Zhang, Ren and Li is right. Not read (see Unverified sources) |

## Suggestions

1.  **Footnote 1 of Zhang, Ren and Li.** The note of their record says that
    their Definition 3 "is stronger than Definition 2 of the GEB article
    (footnote 1)". Footnote 1 compares their definition with that of [36],
    Leonardos et al.: "slightly stronger than the definition in [36] as it
    requires the total potential function to take the particular form as a
    discounted sum of the potential function". Leonardos et al.'s
    definition has the form of [CCPW26]'s Definition 2, so the substance is
    right, but the note could say "(footnote 1, against Leonardos et al.'s
    definition, which has the form of Definition 2)".
2.  **Venues.** Leonardos et al. appeared at ICLR 2022
    (https://openreview.net/forum?id=gfwON7rAm4, as the reference list of
    [CCPW26] gives it). The record could add this in `venue` or `note`.
3.  **Non-team Markov potential games elsewhere.** Two neighbouring positive
    results show what the claim's conclusion depends on, and `claim.md`
    could name them:
    *   Zhang, Ren and Li, Appendix A, B.3, Lemma 8: with local states and
        *localized* policies (each player sees only its own state), stage
        rewards `φ + ψ_i(s_{-i}, a_{-i})` give a Markov potential game
        "beyond the identical-interest case".
    *   Macua et al., remarks after Theorem 2: (26) holds when `Θ_k` depends
        only on the other players' parameters, as in "the great fish war".

    In the Setup every player's strategy sees the whole window, including the
    deviator's past actions. That is what lets `i` move `j`'s future play,
    and it is why only constant dummy terms survive.
4.  **The record of runs in `summary.md`.** The section "Review record" still
    shows round 1. The pipeline writes it, so this is a note for the
    operator, not for the Researcher.

## Unverified sources

*   D. González-Sánchez and O. Hernández-Lerma, Discrete-Time Stochastic Control and Dynamic Potential Games: The Euler-Equation Approach, SpringerBriefs in Mathematics, Springer, 2013, https://doi.org/10.1007/978-3-319-01059-5
    *   It might state necessary and sufficient conditions for dynamic
        potential games. If one of them covered finite stochastic games
        whose state records past actions, the grade would drop. By its
        abstract, by Macua et al. (Section 3, "the standard Euler-equation
        approach") and by Mguni et al. (differentiable concave rewards,
        invertible transition function), it treats continuous-state models
        with differentiable rewards, which exclude the Setup. I am fairly
        confident (about 90%) that it does not contain the "only if"
        direction of the claim. It cannot touch the verdict, which rests on
        the Lean proof.
    *   The same holds for the authors' article "Dynamic potential games: the
        discrete-time stochastic case", Dynamic Games and Applications 4
        (2014) 309-328, doi:10.1007/s13235-014-0105-3, which I know from its
        abstract only.

## Source records

none

SIGNIFICANCE: SUBSTANTIVE
VERDICT: APPROVE
