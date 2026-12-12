# Review: `markov_potential_characterisation`

Blind review of the unit `algorithmic_collusion:markov_potential_characterisation`
(`domains/algorithmic_collusion/claims/markov_potential_characterisation.json`
and `Claims/MarkovPotentialCharacterisation.lean`), as if nobody had reviewed
it before. Order of work: `claim.md` and the claim unit, with the sealed Setup
and `Core.lean` for the definitions; my own search, written to
`review_literature.md`; then `evidence.md`, `summary.md`, `result.json`,
`sources.json` and the three proof files. There is no `review_refutation.md`
in the work tree, so the attempt to refute below is mine alone.

Result: the claim is sound. It is new as a statement, and its gain over what
is in print is small. No required changes.

## Verification

*   `python -m loopgt audit algorithmic_collusion --only
    LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation.markovPotentialCharacterisation`:
    `proved`, axioms `propext`, `Classical.choice`, `Quot.sound`, no
    literature axiom.
*   `python -m loopgt audit algorithmic_collusion` (the whole domain): all 38
    targets `proved`, none with another axiom. The audit warns that the unit
    is a draft, which is its state before a seal. Review levels: the Setup
    `agent`, the claim `draft`.
*   `python -m loopgt freeze check`: frozen files OK.
*   No certificates (`certificates` is empty), so there is nothing for
    `verify`.
*   The proof files have no `sorry`, `axiom` or `native_decide`.

## What the Lean statement says (my reading, from the Lean files alone)

`Stmt_markovPotentialCharacterisation` is a conjunction of three statements.
An *instance* is a number of players `I`, a number of actions `n` (the same
for every player), a payoff `u^i(a)` for each player and profile, a real
`δ` and a natural number `m`. It is *valid* if `I ≥ 2`, `n ≥ 1` and
`0 ≤ δ < 1`. Its stage game *is a potential game* if some real function `φ`
of profiles has `u^i(a[i → b]) - u^i(a) = φ(a[i → b]) - φ(a)` for every
player `i`, profile `a` and action `b`. A state is a list of `m` profiles
(one state if `m = 0`); after `a` is played the oldest profile is dropped and
`a` appended. A strategy of a player gives a probability vector over her
actions in every state. `V^i_s(θ)` is entry `s` of
`(Id - δ P_θ)^{-1}` applied to the expected stage payoffs of `i` under `θ`,
with perturbation `τ = 0`. The instance *is a Markov potential game* if some
real function `Φ` of a state and a profile of strategies has
`Φ_s(θ) - Φ_s(θ[i → σ]) = V^i_s(θ) - V^i_s(θ[i → σ])` for every player `i`,
state `s`, strategy profile `θ` and strategy `σ`. `IdenticalUpToConstants`:
for all players `i, j` and all profiles `a, b`,
`u^i(a) - u^j(a) = u^i(b) - u^j(b)`.

1.  Some valid instance has a potential stage game.
2.  For every valid instance with a potential stage game: it is a Markov
    potential game if and only if `m = 0` or `δ = 0` or
    `IdenticalUpToConstants`.
3.  For all real `g` and `δ` and every natural `m` with `0 < δ < 1` and
    `m ≥ 1`: the instance `prisonersDilemma g δ m` (two players, two actions,
    payoffs `1, -g, 1+g, 0` for `CC, CD, DC, DD` from the mover's side) is a
    Markov potential game if and only if `g = -1/2`.

No other hypothesis: any number of players `≥ 2`, any number of actions
`≥ 1`, any `m`, and any real `g` in 3, including `g ≤ 0`, where the table is
no dilemma.

**Compared with the texts.** The title ("Repeated potential games with
recall, δ>0: Markov potential iff identical up to constants", 89
characters), the `claim` of `result.json`, `claim.md` and `summary.md` state
the same three parts with the same hypotheses, name `τ = 0`, and say that
nothing is claimed for `τ > 0` or about the conclusions of the source's
theorems. That the Prisoners' dilemma is a repeated potential game for every
`g` is not in the statement; the texts attribute it to `Stmt_pdPotential`,
which the domain audit proves. I found no place where the text claims more
than the theorem.

## Faithfulness

*   The statement is about the sealed Setup, unchanged: `family`,
    `IsPotentialGame`, `IsMarkovPotential`, `prisonersDilemma` are the
    Setup's, and the one new definition, `IdenticalUpToConstants`, is in the
    statement file and says what the texts say.
*   Parts 1 and 2 are `Witness family cond ∧ Holds family cond P` with the
    same family and condition, as rule 2 of `AGENTS.md` asks.
*   Part 3 is stated directly, not through a Core predicate. It uses only
    definitions of the sealed Setup and it follows from part 2 with
    `prisonersDilemma_valid` and `pdPotential`, which is how the proof gets
    it. I report it as rule 2 asks ("Report such cases") and decided that it
    is no required change: it asserts nothing beyond a corollary of the
    Core-form conjunct, and no Core predicate fits a statement about a
    parametrised instance. Its sign-off is the owner's.
*   `IsMarkovPotential` agrees with Definition 2 as I read it in Chapter 4
    of P. Chang's thesis (same quantifiers: every player, every state, every
    `θ^i, θ^{i'}` and `θ^{-i}`; the unperturbed game). The journal article I
    could not open (below).

## Refutation: what I tried

Exact rational arithmetic from the Setup's definitions (a solver for
`(Id - δ P_θ) V = u(θ)` over the states `A^m`),
`runs/20261212T103749Z-reviewer-claude-code-7ae0/scratch/check.py`. All
checks came out as the claim says.

*   **Necessity at the edges.** The 4-cycle of `evidence.md`, for every
    choice of the two players, the base profile and the deviation, in random
    potential games `u^i = φ + d_i(a^{-i})`: `(I, n, m, δ)` =
    `(2,2,1,1/100)`, `(2,2,1,99/100)`, `(2,2,3,1/2)`, `(2,3,2,1/3)`,
    `(3,2,1,3/4)`, and three players where only `d_0` is not constant and
    depends on player 2 alone, with `m = 1` and `m = 2`. In all 204 cycles the
    difference of the two cross-differences equals
    `δ (d_i(a[j → b]) - d_i(a)) / (1 - δ)` exactly. The three-player case is
    the one I expected to be the weak point (a dummy term that only one other
    player moves); the cycle finds it.
*   **Sufficiency at the edges**, on random mixed profiles and random mixed
    deviations, in every state: identical interests up to constants with
    `Φ = V^0` at `(2,2,2,2/3)`, `(3,2,1,1/2)`, `(2,3,1,9/10)`; `δ = 0` with
    recall, `(2,2,2)` and `(3,2,1)`; `m = 0` with `δ > 0`, `(2,3,3/4)` and
    `(3,2,1/2)`, with `Φ` the value of `φ`. The identity of Definition 2
    holds exactly each time. With one action there is one profile and one
    strategy, and both sides of part 2 hold.
*   **Part 3.** The closed path of Zhang, Ren and Li's Game 1, read on the
    last profile of the state, from the state of `m` mutual cooperations:
    for `m = 1, 2, 3`, `g ∈ {1, 1/3, 0, -1/2, -2}` and
    `δ ∈ {1/10, 1/2, 19/20}` its sum is `(1 + 2g) δ / (1 - δ)`, zero exactly
    at `g = -1/2`. At `g = 1` the first step gains `(2δ - 1)/(1 - δ)` and the
    second `0`, as `claim.md` says against the source's "each step gains",
    and the shift by `-2` changes no gain. At `g = -1/2` the two payoff
    tables are equal.

## Hypotheses

Every hypothesis can hold, and every bound type has an element.

*   Part 1 and the condition of part 2: `prisonersDilemma 1 (1/2) 1` is valid
    and has the potential `0, 1, 1, 2`; this is the witness of the proof.
*   Both sides of the equivalence of part 2 occur with `m ≥ 1` and `δ > 0`:
    `prisonersDilemma (-1/2) (1/2) 1` is a Markov potential game, and
    `prisonersDilemma 1 (1/2) 1` is none.
*   Part 3: `g = 1`, `δ = 1/2`, `m = 1` satisfies `0 < δ < 1` and `1 ≤ m`.

## Honest labelling

*   Trust level L1 is that of the only component, the Lean proof.
*   Every assumption is named where the result is stated: the potential
    stage game, `τ = 0`, the three cases, and for part 3 the ranges of `g`,
    `δ` and `m`. The Setup's own additions to the source (equal action sets,
    at least one action) are the source's.
*   What is known is cited where the result is stated, in `claim.md`,
    `summary.md` and the docstring of the statement file: sufficiency
    (Leonardos et al.; Zhang, Ren and Li, Lemma 7), the negative half of part
    3 at `g = 1` (Zhang, Ren and Li, Game 1), and the one instance that the
    ledger already holds (`notMarkovPotential`). The texts say that the new
    part is the "only if" direction of part 2. That is what my search found
    too.
*   The texts say that the claim "refutes" Lemma 1 of the source for every
    `g > 0`. The theorem proves this for the lemma as I read it in the thesis
    version; see **Unverified sources** for the journal's wording.
*   `summary.md` gives the review level of the Setup, `agent`, and does not
    present the result as final.

## What the result does with its sources

*   No `improved_to`: the result is not a bound.
*   `answered: "part"` at Zhang, Ren and Li, Section 4: the source asks for
    necessary and sufficient conditions for a stochastic game to be a Markov
    potential game (p. 8, read in the PDF). The theorem gives them for one
    class, the repeated potential games with the sliding-window state. `part`
    is right.
*   Nothing is missing: the claim improves no bound, and the question that it
    says it answers has its use. The refutation of Lemma 1 has no role among
    those of `docs/source_records.md`; the note of the source's record says
    it, which is what that file asks for.
*   The title claims what part 2 proves for `m ≥ 1` and `δ > 0`.

## Significance

**Baseline by my own search** (`review_literature.md`). The closest result
is R. Zhang, Z. Ren and N. Li, arXiv:2106.00198 v5, Proposition 2 with Lemma
6 (Appendix A, pp. 22-23): a stochastic game whose rewards do not depend on
the state and have a potential need not be a Markov potential game, shown on
a Prisoners' dilemma whose state, at zero noise, is a function of the last
profile, by a closed path in which one player conditions on the last
profile. Read on the last slot of the history this is a repeated game with
recall, so Lemma 1 of the source was refuted in print, at one payoff table,
before the source appeared. Sufficiency is in Leonardos et al.,
arXiv:2106.01969, Proposition 3.2 and Remark 3. Necessity results exist for
differentiable models only: Macua, Zazo and Zazo, arXiv:1802.00899, Theorem
2, and Guo and Zhang, arXiv:2310.02259, Proposition 4.8, where under a rank
condition a linear-quadratic Markov potential game is a team game. Guo and
Zhang's Remark 2.1 states the pattern in general words: "there are few known
examples of MPGs beyond the team Markov game". I found no statement of the
claim's equivalence for finite repeated games, no erratum to the source, and
no paper that cites the source and discusses its Lemma 1.

**Criterion 4, new.** Holds, for the "only if" direction of part 2: no
source characterises the Markov potential games among repeated potential
games with recall, and Zhang, Ren and Li pose the general question. The
refutation of Lemma 1 itself is not new: at `g = 1` it is their
calculation, and the ledger holds it as `notMarkovPotential`.

**Criterion 5, meaningful.** Holds. The condition covers every repeated
potential game of the Setup, among them the games the source names as its
applications: the thesis version lists Cournot oligopoly with linear demand
as a repeated potential game, and it is no team game.

**Criterion 6 and the size of the gain.** This is where the grade is
decided. The necessity proof is the closed-path test (Monderer and Shapley,
Theorem 2.8; Zhang, Ren and Li, Lemma 6) on one 4-cycle of pure strategies:
player `j` plays `b` instead of `a^j` after player `i` deviated, and `i`
either deviates for ever or not. With `u^l = φ + d_l(a^{-l})` the `φ` parts
cancel along the cycle and what is left is
`δ (d_i(a[j → b]) - d_i(a)) / (1 - δ)`. This is the cycle of Game 1 with
"cooperate after mutual cooperation" replaced by "react to `i`'s last
action", and general payoffs. Before I opened `evidence.md` I wrote the
argument down from the hint in `claim.md` in a few lines, and it is the
argument of the proof. The Lean proof of necessity is about 250 lines, most
of them the values of pure profiles. So the step from the baseline to the
claim is a uniform statement obtained by the standard test from a direct
generalisation of a published cycle, and its outcome is the one that the
literature on differentiable models leads one to expect. A referee of a
top venue would accept it as a correct and useful note on the source, and
would call the mathematics incremental.

**Grade: INCREMENTAL.** Criteria 4 and 5 hold. The clause of the rubric
that decides is "its gain is small", and criterion 6 is the one that the
claim does not clearly pass: against Zhang, Ren and Li's Proposition 2 and
Lemma 6 (one payoff table, the same test, the same kind of cycle) and the
known sufficient conditions, the claim adds the uniform "only if" by a short
standard argument. I was between `SUBSTANTIVE` and `INCREMENTAL` and give the
stricter grade. For `SUBSTANTIVE` speaks that the change of payoff table
alters the conclusion at instances people use (every non-team repeated
potential game, not one Prisoners' dilemma) and that the equivalence is
complete. It is not `KNOWN`: the equivalence is in no source that I found.
What would raise the grade is under **Suggestions**: a result that decides
something the short argument does not, such as whether the source's
convergence theorems fail where its lemma fails.

**Strongest reason to reject that I considered.** That the claim refutes a
lemma of a paper that the Reviewer could not open, so that "Lemma 1" might
say something else in print: a narrower "repeated potential game", or a
definition of the Markov potential game with an expectation over states, as
in the proposition of Mguni et al. that its proof cites. It fails for the
verdict because the theorem is about the sealed Setup, whose definitions I
read and whose statement I checked by computation, and because the thesis of
one of the authors, which I read, has the definition with "for all ...
`s ∈ S`" and the lemma in the words the claim quotes, with "memory" for
"recall". If the journal's wording differs, the wording about the lemma
changes and the theorem does not. The human who decides on `accepted` has
the article to settle it.

## Required changes

none

## Source checks

| Source | Read by me | Result |
|---|---|---|
| Cartea, Chang, Penalva, Waldon, GEB 157 (2026), doi:10.1016/j.geb.2025.11.012 | no: the publisher refused the download; Crossref record and RePEc abstract only | authors, title, volume, pages, year, DOI and full names right by Crossref; the use `model` and what the note says of Lemma 1, Definition 2, Appendix B and Proposition 1 not checked against the article, consistent with the thesis version |
| P. Chang, DPhil thesis, Oxford 2025, doi:10.5287/ora-2zzb1a9gw | yes, the PDF: Chapter 4 (model, Definition 2, Lemma 1, Lemma 2, Proposition 2, Theorems 4 and 5), the proof of Lemma 1, the Prisoners' dilemma (5.1) | right; the DOI resolves to the ORA page of the link; title and year as DataCite has them |
| Leonardos, Overman, Panageas, Piliouras, arXiv:2106.01969v4 | yes, HTML of v4, Sections 1 to 6; the appendices not word for word | right: Proposition 3.2 with C1 and C2, Remark 3 item 2 and Examples 1 and 2 say what the record and `claim.md` say; the value of `contains_result` is what the source contains of the result |
| Zhang, Ren, Li, arXiv:2106.00198v5 | yes, the PDF of v5: p. 8, Section 5.1, Appendix A parts B.1 and B.2 | right: places, pages (8, 22-23), the quoted sentence with its misprint, Game 1, `ε = 0`, Lemma 6, Lemma 7; the sum `3δ/(1-δ)` and the two step gains I recomputed; `answered: part` is right. One more part of the result that the source states is under Suggestions |
| Monderer, Shapley, GEB 14(1) (1996), doi:10.1006/game.1996.0044 | no, the text not opened; Crossref record | right: authors, title, volume, issue, pages, year, full names |
| Mguni et al., arXiv:2103.09284v4 | yes, the PDF of v4: Proposition 4 in Appendix H.2, (22); the rest in HTML, in part | right: nine authors in order, ICML 2021 in the arXiv comments, Proposition 4 under "Proof of Theorem 1" is an equality of expectations over `s ∼ P` |
| Fardno, Zahedi, arXiv:2405.08206v1 | yes, HTML of v1, in full | right: counterexample to Theorem 1 of Mguni et al., state and actions in `[0, 1]` |
| Valcarcel Macua, Zazo, Zazo, arXiv:1802.00899v2 | yes, HTML of v2, Sections 1 to 6 and Appendices A to C; first page of the PDF | right: Assumptions 1 to 4, Definition 2 (15) for every state, Theorem 2 with (25) and (26); the PDF's first page says "Published as a conference paper at ICLR 2018" |
| Guo, Zhang, arXiv:2310.02259v3 | yes, HTML of v3, about three quarters | right: Remark 2.1 with the quoted sentence, Proposition 4.8 in continuous time with full row rank, Remark 4.5 |
| González-Sánchez, Hernández-Lerma, Springer 2013, doi:10.1007/978-3-319-01059-5 | no: Springer's page asks for a login; Crossref record and chapter titles | authors, title, series, year and DOI right by Crossref; that Zhang, Ren and Li cite it as [34] for the applications I confirmed in their PDF |

Every source that `claim.md`, `evidence.md`, `summary.md`, the statement
file and `unverified_sources` cite has a record.

## Suggestions

*   **Drop the potential hypothesis.** A Markov potential game has a
    potential stage game, for every `m` and every `δ ∈ [0, 1)`: restrict
    `Φ_s` to strategies that ignore the state, where
    `V^i_s = u^i(θ)/(1 - δ)`. And identical interests up to constants give a
    potential, `u^0`. So for every valid instance,
    `IsMarkovPotential ↔ IsPotentialGame ∧ (m = 0 ∨ δ = 0 ∨
    IdenticalUpToConstants)` should hold: a classification of all instances
    of the Setup, not only of the repeated potential games. This is an
    argument on paper; I did not prove it in Lean.
*   **What would be more than a note.** Decide whether the conclusions of the
    source's Proposition 1 or its convergence theorems fail at a repeated
    potential game that is no team game (the sealed challenge
    `sbrd_convergence_repeated_potential`), or whether a weaker potential
    saves them: Leonardos et al., Remark 2, define ordinal and weighted
    Markov potential games, and their Example 2 is an ordinal one. Which
    repeated potential games with recall are ordinal or weighted Markov
    potential games is not answered by the 4-cycle.
*   **Name a second instance of the source.** The source lists Cournot
    oligopoly with linear demand among its repeated potential games (so the
    thesis version, in its introduction). A sentence that it is no team game, so that
    Lemma 1 fails there by part 2, shows the reach of the classification
    better than the Prisoners' dilemma, which Zhang, Ren and Li cover.
*   **Zhang, Ren and Li's definition.** Their Definition 3 is stronger than
    Definition 2 of the source (their footnote 1), so "not a Markov potential
    game" in their sense is by itself weaker than in the source's. The
    closed-path sum refutes both, since any `Φ_s` telescopes. The record's
    note has the footnote; one clause in `claim.md` would say why it does not
    matter.
*   **One more part in the record of Zhang, Ren and Li.** The paper also
    says that an identical-reward game is "one special class of Markov
    potential game" (Section 5.2), the team case of the "if" direction. The
    claim credits that case to Leonardos et al., so nothing is overstated;
    the `contains_result` of this record could name it too.
*   **Years of the arXiv records.** The records of Leonardos et al. (v4 of
    2025) and of Zhang, Ren and Li (v5 of 2023) give the year of the first
    version, 2021, and the record of Guo and Zhang (v3 of 2024, first version
    2023) the year of the version read. One convention would be clearer.
    Leonardos et al. appeared at ICLR 2022 by the reference lists of Zhang,
    Ren and Li and of the thesis; the arXiv page lists no venue.

## Unverified sources

*   Á. Cartea, P. Chang, J. Penalva and H. Waldon, "Algorithmic collusion and
    a folk theorem from learning with bounded rationality", Games and
    Economic Behavior 157 (2026) 1-21,
    https://doi.org/10.1016/j.geb.2025.11.012
    *   The article is the source of the model and of Lemma 1, which the
        claim says it refutes. ScienceDirect refused the download, and the
        task of this run excludes `notes/`, where the record says the
        owner's copy is. I read the Crossref record, the RePEc abstract, and
        the thesis of P. Chang, whose Chapter 4 has Definition 2, Lemma 1
        and its proof.
    *   It might state Lemma 1, Definition 2 or "repeated potential game"
        differently from the thesis, or number Proposition 1, Theorems 2 and
        3 and Appendix B otherwise than the claim's texts do. That would
        change the wording about the lemma, not the theorem, which is about
        the sealed Setup. Confidence that the article says what the claim
        quotes: high, since the thesis has the same sentences and the sealed
        Setup was reviewed against the article.
*   D. González-Sánchez and O. Hernández-Lerma, Discrete-Time Stochastic
    Control and Dynamic Potential Games: The Euler-Equation Approach,
    SpringerBriefs in Mathematics, Springer, 2013,
    https://doi.org/10.1007/978-3-319-01059-5
    *   Listed in `unverified_sources` by the Researcher; I did not read it
        either (Springer's page asks for a login). By its title, its chapter
        titles and what Macua et al. and Zhang, Ren and Li say of it, it
        treats dynamic games with continuous states through Euler equations.
    *   It might contain a necessary and sufficient condition for a dynamic
        game to be a potential game in that differentiable setting. That
        would not cover the finite games of the Setup and would not change
        the verdict; it could add a second necessity result beside Macua et
        al. to the comparison, which would not raise the grade. Confidence
        that it does not contain the claim: high.

## Source records

none

SIGNIFICANCE: INCREMENTAL
VERDICT: APPROVE
