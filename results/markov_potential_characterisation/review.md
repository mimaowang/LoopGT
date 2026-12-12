# Review: markov_potential_characterisation

Reviewer run `20261212T032123Z-reviewer-claude-code-1e65`, round 2. I wrote my
literature search first, in `review_literature.md`. Before that I had read only
`claim.md`, the claim unit
(`domains/algorithmic_collusion/claims/markov_potential_characterisation.json`,
`Claims/MarkovPotentialCharacterisation.lean`) and the sealed Setup. I read
`domains/algorithmic_collusion/frontier.md` only afterwards, and took no
baseline from it.

## Summary of the judgement

The theorem is proved in Lean against the sealed Setup, using the standard
axioms only, and I re-ran the audit myself. The statement says what Definition
2 of the source says. Every hypothesis is satisfiable, and each branch of the
equivalence has an instance. I found no counterexample: not in the Explorer's
report, whose scripts I re-ran, and not in my own exact computations at the
boundaries. The four required changes of round 1 are done, and I checked each
against the files. Every source record I could check against its text is
right. Graded `SUBSTANTIVE`. The claim refutes, at the source's own Prisoners'
dilemma, a lemma published in GEB 2026 on which that paper's convergence route
rests. It also characterises exactly where the lemma holds, which no source I
found does for any finite state structure with action-dependent transitions.

## Soundness

### Verification

I ran `python -m loopgt audit algorithmic_collusion` on the whole domain in
this run. Its output is in my run directory as `audit.txt`, with exit 0.
`LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation.markovPotentialCharacterisation`
is `proved`, with axioms `propext`, `Classical.choice` and `Quot.sound`, and no
literature axiom. All 38 theorems of the domain are `proved`. The audit
reports the unit as a draft, as expected before sealing. There are no
certificates, so `verify` has nothing to check. `python -m loopgt freeze
check` reports "frozen files OK".

I grepped the proof files `Claims/MarkovPotentialCharacterisation/{Sufficiency,
Necessity,Proof}.lean`. They contain no `sorry`, `axiom`, `native_decide`,
`set_option`, `attribute` or `#` command. They import only the claim's
statement file, each other and the domain's `Proofs`.

Between rounds, the only change to the claim unit is two lines of the module
docstring (`git diff 7c58195 0f318cf`). `Stmt_markovPotentialCharacterisation`
and `IdenticalUpToConstants` are unchanged.

### Faithfulness

The statement is about the sealed `algorithmic_collusion` Setup and its
`family`. It uses `Holds` with the `Witness` of the same condition,
`IsPotentialGame`, as a conjunct. I compared the Setup's `IsMarkovPotential`
with Definition 2, equation (22), in the owner's copy of [CCPW26]
(`notes/sources/alvaro2026.pdf`, extracted to text). They agree: the potential
is state-dependent, `Φ_s : θ → ℝ`, and the equality of differences holds "for
all `0 < i ≤ I`, `s ∈ S`, and `θ^i, θ^{i'} ∈ Δ(A^i)^{|S|}`,
`θ^{-i} ∈ Δ(A^i)^{(I-1)×|S|}`". `continuationValue 0` is the closed form
(A.15). `prisonersDilemma` is Appendix B: payoff matrix `1, -g, 1+g, 0`, "with
`g > 0`", and `δ ∈ [0, 1)`. The source's proof of Lemma 1 uses the same stage
payoff in every state, "`u^i = u^i_s = u^i_{s'}`", and refers to "Proposition 4
in Mguni et al. (2021)". "Repeated potential game" is read as an exact
Monderer–Shapley potential, the narrowest reading, so a refutation under it
also refutes under weaker readings.

### My reading of the Lean statement

I read this from the Lean files alone, before comparing it with the text.
`Stmt_markovPotentialCharacterisation` is the conjunction of three parts.

1.  `Witness family (fun G => G.IsPotentialGame)`. Some instance has `I ≥ 2`
    players, `n ≥ 1` actions (the same for every player), `0 ≤ δ < 1` and any
    recall `m`. Its stage game has some `φ : Profile → ℝ` such that
    `u^i(a[i ↦ b]) - u^i(a) = φ(a[i ↦ b]) - φ(a)` for every player `i`,
    profile `a` and action `b`.
2.  `Holds family IsPotentialGame (IsMarkovPotential ↔ (m = 0 ∨ δ = 0 ∨
    IdenticalUpToConstants))`. Take every valid instance whose stage game has
    such a `φ`. For it, the following two conditions are equivalent.
    *   (a) There is a function `Φ : State → StrategyProfile → ℝ` with the
        following property. Take every player `i`, every array `θ` that is a
        strategy profile (a probability vector over actions for each player
        and state), every array `σ` that is a strategy of `i` (a probability
        vector in each state) and every state `s`. Then
        `Φ s θ - Φ s (θ with i's part replaced by σ)` equals
        `V^i_s(θ) - V^i_s(θ with i's part replaced by σ)`. Here
        `V^i(θ) = (Id - δ P_θ)^{-1} u^i(θ)` is the unperturbed continuation
        value on the sliding-window states `A^m`.
    *   (b) `m = 0`, or `δ = 0`, or for all players `i, j` and profiles `a, b`,
        `u^i(a) - u^j(a) = u^i(b) - u^j(b)`.
3.  Take all reals `g` and `δ` and every natural number `m` with `0 < δ`,
    `δ < 1` and `1 ≤ m`. Then the two-player, two-action game
    `prisonersDilemma g δ m` satisfies (a) if and only if `g = -1/2`. There is
    no validity hypothesis here, but `0 < δ < 1` makes the instance valid.

There are no other hypotheses: no bound on the number of players or actions,
and no regularity assumption. Part 3 holds for every real `g`, so it covers the
source's range `g > 0`.

**Comparison with the text.** `claim.md`, the `claim` and `title` fields of
`result.json`, and the heading and statement of `summary.md` all match this
reading. The title, "Repeated potential games with recall, δ>0: Markov
potential iff identical up to constants", is now exact. "With recall" means
`m ≥ 1`. It names `δ > 0` and "up to constants", and its scope, potential stage
games, is the subject of its first words. `claim.md` names `δ = 0` "no weight
on the future". The docstring of the statement file now says "the future has no
weight (`δ = 0`, so only the current stage counts)". I found no place where the
text claims more than the theorem.

### Required changes of round 1

1.  Place of the open question of Zhang, Ren and Li. **Done.** I read the v5
    PDF text myself. The sentence "Nevertheless, identifying sufficient and
    necessary conditions and broadening the applications of MPG are important
    furture directions." comes right after Definition 3, in the Section 4
    paragraph that begins "As shown in the definition, the condition of a MPG
    is admittedly rather strong". The `place` in `sources.json` and the
    citation in `claim.md` both now say Section 4, the paragraph after
    Definition 3.
2.  Record for Mguni et al. (2021). **Done.** The record has the right title,
    arXiv `2103.09284v4` and nine authors in the right order, and its arXiv
    comments say "ICML 2021". Its note names Proposition 4. I had the text
    checked: Proposition 4 is in Appendix H.2, under "Proof of Theorem 1". It
    states `E_{s∼P(·|)}[v_i^π(s) − v_i^{π′}(s)] = E_{s∼P(·|)}[B^π(s) −
    B^{π′}(s)]`, an equality in expectation, as the record and `claim.md` say.
3.  Title. **Done**, as above.
4.  Docstring of the statement file. **Done**, and nothing else in the unit
    changed.

The suggestions of round 1 were also taken up. `claim.md`, `evidence.md` and
`summary.md` now credit the setup review and the sealed calibration theorem
`notMarkovPotential`. Fardno–Zahedi and Guo–Zhang have records, and `claim.md`
has a closing section on what the result leaves for Theorems 2–3.

### Refutation

The Explorer's report of this round (run `20261212T031728Z-explorer-claude-code-2a29`)
found no counterexample. I checked what it gives.

*   **I re-ran its script.** `python3 -I scripts/mpg_exact.py`, run from its
    run directory, gives output byte-identical to its `mpg_exact.out`. That
    output shows the following.
    *   100 PD instances, with none against the claim.
    *   198 necessity cycles and 600 sufficiency checks, with 0 failures.
    *   For `n = 1`, the game is potential and identical up to constants.
*   **Its instance `prisonersDilemma 1 (1/2) 1`.** It is valid, and its exact
    potential is `φ = (0, 1, 1, 2)` on `CC, CD, DC, DD`. In general,
    `φ = (0, g, g, 2g)` is a potential, which I checked in my script. It is
    not identical up to constants: `u^0 - u^1` is `0` at `CC` and `-3` at
    `CD`. The Lean proof uses the same instance for its `Witness`.
*   **Its numbers agree with the closed form.** On the canonical PD cycle the
    cross-difference is `-(1+2g)δ/(1-δ)`.
    *   At `g = 1`, `δ = 1/2` this gives `∓3`, against its "3".
    *   At `g = -499/1000`, `δ = 1/1000` it gives `(1/500)(1/999) = 1/499500`,
        as the report says.
*   **Its general cycle.** The cycle in which `i` switches between constants
    and `j` copies `i`'s last action is the cycle of `evidence.md` and of the
    Lean proof. I checked the cross-difference by hand.
    *   The four paths from `(a, …, a)` are: `a` forever; `a[i→x']` forever;
        `a` forever; and `a[i→x']` once, then `a[i→x', j→b]` forever.
    *   The `d^i` part gives `δ(d^i(a[j→b]) - d^i(a))/(1-δ)`.
    *   The `d^j` part gives `0`, because `d^j` ignores `a^j`.
    *   The `φ` parts cancel between the two players.
*   **Boundary cases it did not reach, and that I tried** (my run directory,
    `scratch/check.py`, output `scratch/check.out`). This is exact rational
    arithmetic: the values of pure stationary profiles are computed from the
    path to its cycle, which equals the closed form on strategy profiles.
    *   54 random potential games with non-constant dummy terms at
        `(I, n, m) ∈ {(5,2,1), (6,2,1), (2,2,4), (4,2,3), (3,3,2), (2,5,1)}`.
        This covers up to six players, recall up to four and five actions.
        `δ` was `10^{-6}`, `1/2` or `1 - 10^{-6}`. In every game
        `C^i - C^j` equals `δ(d^i(a[j→b]) - d^i(a))/(1-δ) ≠ 0`, with 0
        failures.
    *   A dummy term that depends on another player's action only jointly
        with a third's: `I = 3`, `d^0 = a^1 a^2`, `φ = 0`, at `m ∈ {1, 2}`
        and `δ ∈ {1/3, 10^{-9}}`. The cycle is nonzero and equals the formula.
    *   The PD at `g ∈ {-1/2, -1/2 ± 10^{-9}, 10^6}`,
        `δ ∈ {10^{-9}, 1/2, 1 - 10^{-9}}` and `m ∈ {1, 5}`.
        *   At `g = -1/2` the dummy terms are constant.
        *   Otherwise the cycle is exactly `-(1+2g)δ/(1-δ) ≠ 0`, for example
            `-1/499999999500000000` at `g = -1/2 + 10^{-9}`, `δ = 10^{-9}`.
*   The "if" side has explicit potentials (`V^0` in the identical case, and
    the multilinear extension of `φ`, divided by `1-δ`, for `δ = 0` or
    `m = 0`). The Explorer checked them on 600 games and the Lean proof proves
    them, so I did not repeat that.

None of this contradicts the claim.

### Hypotheses

Every hypothesis can hold, and every branch is inhabited.

*   `prisonersDilemma 1 (1/2) 1` is valid and potential, with `m = 1`,
    `δ = 1/2`, not identical up to constants, and not an MPG.
*   `prisonersDilemma 1 (1/2) 0` is the `m = 0` branch.
*   `prisonersDilemma 1 0 1` is the `δ = 0` branch.
*   `prisonersDilemma (-1/2) (1/2) 1` is the identical branch with `m ≥ 1` and
    `δ > 0`.

The binders of part 3 (`0 < δ < 1`, `m ≥ 1`) hold at `δ = 1/2`, `m = 1`. No
part is true only because a hypothesis cannot hold.

### Honest labelling

*   Trust level L1 is right: the whole statement is proved in Lean, with no
    numerical component.
*   The claim is about the unperturbed game `G^∞_m(0)`. `claim.md` and
    `summary.md` say so, and say nothing about `τ > 0`.
*   The known "if" direction is cited, and I checked each citation in the
    texts.
    *   Leonardos et al., Proposition 3.2: C1 is action-independent
        transitions. C2 is a condition on dummy terms. Remark 3, item 2:
        "Condition C2 is (trivially) satisfied when `u^i_s` does not depend on
        the state s nor on the actions of other agents, i.e.,
        `u^i_s(a_{-i}) ≡ c_i`".
    *   Zhang–Ren–Li, Lemma 7: "A stochastic game is a MPG if condition (1) in
        Proposition 2 is satisfied and that `P(s′|s, a) = P(s′|s)`".
*   The cycle test is credited to Zhang–Ren–Li, Lemma 6. They write: "The
    following theorem is a direct generalization of Theorem 2.8 in [68]".
*   The earlier in-project finding at one instance is credited in `claim.md`,
    `evidence.md` and `summary.md`, together with the sealed calibration
    theorem.
*   The claim states plainly that it does not decide whether Mguni et al.'s
    Proposition 4 holds as intended. It also does not decide whether the
    conclusions of the source's Theorems 2–3 hold, only that their route
    through Lemma 1 and Proposition 1 is closed outside the team case up to
    constants. That is accurate. Proposition 1 assumes "a Markov potential
    game" in the sense of Definition 2, which these games are not.

### What the result does with its sources

*   **[CCPW26], `contains_result`, Lemma 1.** Lemma 1 reads "A repeated
    potential game with bounded recall strategies is a Markov potential game."
    Part 2 makes it false at every PD of Appendix B with `g > 0`, `δ > 0` and
    `m ≥ 1`. Part 1 gives exactly where it holds among valid instances. The
    `value` says this. Right.
*   **Chang (2025), `contains_result`, Chapter 4, Lemma 1.** In the ORA PDF
    text, in Chapter 4: "Lemma 1. A repeated potential game with bounded
    memory strategies is a Markov potential game." Its Definition 2 is the
    same as in the article. Right.
*   **Leonardos et al., `contains_result`.** The "if" direction for `m = 0`
    and for identical interests up to constants. This is right, as checked
    above.
*   **Zhang–Ren–Li, `contains_result`.** Proposition 2 and Game 1: two states,
    with "`P(s_{t+1} = 1|(a_{1,t}, a_{2,t}) = (1, 1)) = 1 − ϵ`", "a noisy
    indicator ... of whether both agents cooperated". The proof sets
    `ϵ = 0`. Lemma 7 is as quoted. Right.
*   **Zhang–Ren–Li, `poses_question`, `answered: "part"`.** They ask for
    necessary and sufficient conditions for general stochastic games. The
    claim answers this for one class, stage-potential games whose state is
    the window of the last `m` profiles. "part" is right.
*   No `improved_to` is claimed, and none is needed: the result is a
    characterisation, not a bound.

## Required changes

none

## Source checks

| Source | Text read | Check |
|---|---|---|
| Cartea, Chang, Penalva, Waldon, GEB 157 (2026) 1–21, doi:10.1016/j.geb.2025.11.012 | yes: owner's copy, `notes/sources/alvaro2026.pdf` (header, Definition 2, Lemma 1, Proposition 1, proof of Lemma 1, Appendix B) | right: authors, title, venue, pages and year match the article header. The uses and their places say what the text says. |
| Chang, DPhil thesis, Oxford 2025, doi:10.5287/ora-2zzb1a9gw | yes: ORA record, and Chapter 4 of the open PDF, as text | right: the title page says "Algorithmic Collusion: Theory & Practice, Patrick Chang, ... Doctor of Philosophy, Trinity 2025". The DOI redirects to this ORA record. Lemma 1 of Chapter 4 is as quoted. |
| Leonardos, Overman, Panageas, Piliouras, arXiv:2106.01969v4 | yes: v4 PDF text, the parts used (Proposition 3.2, C1/C2, Remark 3, Examples 1–2) | right: the arXiv page says v4 was revised 23 Sep 2025. The uses are right. |
| Zhang, Ren, Li, arXiv:2106.00198v5 | yes: v5 PDF text, the parts used (Definition 3 and the paragraph after it, Proposition 2 with its proof, Lemmas 6–7, Section 5.1, footnote 1) | right: the round-1 `place` defect is fixed. Footnote 1 reads "our definition of MPG is slightly stronger than the definition in [36]", as the note says. |
| Monderer, Shapley, GEB 14 (1996) 124–143, doi:10.1006/game.1996.0044 | no | the record says `read: none`, which is honest, and the source is in `unverified_sources`. It has no `uses`, and nothing rests on it. |
| Mguni et al., arXiv:2103.09284v4 (ICML 2021) | in part: the supplement's HTML (Definitions 1–2, Theorem 1, statement of Proposition 4 in Appendix H.2), through a fetch | right: authors, title, version and comments are right. The note's account of Proposition 4, an expectation over `s ∼ P`, is right. |
| Fardno, Zahedi, arXiv:2405.08206v1 | yes: HTML v1 in full, through a fetch | right: Fatemeh Fardno and Seyed Majid Zahedi, 13 May 2024. Section 2.3 has "Claim 1 ((Mguni et al., 2021, Theorem 1))". The counterexample has "continuous action and state spaces". |
| Guo, Zhang, arXiv:2310.02259v3 | yes: HTML v3, the parts used, through a fetch | right: Xin Guo and Yufei Zhang, v3 dated 6 Sep 2024. Remark 2.1 says "there are few known examples of MPGs beyond the team Markov game". Proposition 4.8: if every `B_i(t)` has full row rank, "𝒢LQ is an MPG if and only if ... `Q_i=Q_j`, `R_i=R_j` and `G_i=G_j`". |

## Suggestions

These are not required, and the verdict does not depend on them.

*   **Cite and discuss Valcarcel Macua, Zazo and Zazo, arXiv:1802.00899
    (presented at ICLR 2018).** Zhang–Ren–Li cite it as [35], among "efforts
    attempting to identify conditions such that a SG is a MPG". It is the
    closest necessary-and-sufficient result my search found, closer in kind
    than Guo–Zhang. Its Theorem 2 says that "game (8) is an MPG if and only
    if" each reward is a common term plus a term `Θ_k` that depends neither on
    agent `k`'s own state components nor on its own policy parameter, and the
    expected gradient of `Θ_k` with respect to agent `k`'s state components
    vanishes. Its setting is not this one: continuous states and actions,
    `C^2` rewards, smooth deterministic parametric Markov policies and
    agent-specific state components. A finite repeated game with mixed
    stationary strategies on the window state is not an instance. Its
    message, a dummy term that the state lets a player move, is the mechanism
    of the necessity cycle here. Naming it beside Guo–Zhang in "Baseline and
    what is new" would let a referee see why this claim is not a corollary of
    it. The book of González-Sánchez and Hernández-Lerma (2013), which
    Zhang–Ren–Li cite as [34], is in the same differentiable line and worth a
    sentence if it can be read.
*   The sentence "No source found characterises the Markov potential games
    with the state of the Setup" is true. It would be stronger as "for any
    finite state structure with action-dependent transitions", which is what
    my search supports too.
*   A style nit for a later edit of the statement file, if one is ever made
    for another reason: line 12 of its docstring is 121 columns, against the
    100 of `docs/style.md`. Changing the unit now would void this approval,
    so leave it.

## Unverified sources

*   D. Monderer and L. S. Shapley, Potential Games, Games and Economic Behavior 14(1) (1996) 124-143, https://doi.org/10.1006/game.1996.0044
    *   It is cited for the definition of an exact potential and, through
        Zhang–Ren–Li, for the cycle theorem (Theorem 2.8). The claim uses
        neither as an axiom: the Setup defines `IsPotentialGame`, and the
        cycle argument is proved in Lean. Nothing in it could change the
        verdict or the grade. Confidence: high.
*   D. González-Sánchez and O. Hernández-Lerma, Discrete-Time Stochastic Control and Dynamic Potential Games: The Euler-Equation Approach, SpringerBriefs in Mathematics, Springer, 2013, https://doi.org/10.1007/978-3-319-01059-5
    *   It characterises dynamic potential games through inverse optimal
        control and the Euler equation, in discrete-time stochastic control
        with differentiable rewards and continuous states. It could contain a
        necessity result for dynamic potential games. That would bear on the
        grade only if it covered finite action sets with mixed stationary
        strategies on a window state, which its approach does not suggest.
        Confidence that it does not lower the grade: high. I read only its
        publisher listing, through a search.

## Source records

```json
[
  {"authors": ["D. González-Sánchez", "O. Hernández-Lerma"],
   "title": "Discrete-Time Stochastic Control and Dynamic Potential Games: The Euler-Equation Approach",
   "venue": "SpringerBriefs in Mathematics, Springer", "year": 2013,
   "doi": "10.1007/978-3-319-01059-5", "arxiv": null,
   "links": ["https://link.springer.com/doi/10.1007/978-3-319-01059-5"],
   "read": "none",
   "note": "Cited by Zhang, Ren and Li (arXiv:2106.00198v5) as [34] among works that identify conditions for Markov potential games; Euler-equation and inverse-optimal-control characterisation of dynamic potential games with differentiable rewards and continuous states. Might contain a necessity result in that setting; not read.",
   "uses": []}
]
```

## Significance

*   **Novelty (criterion 4).** These are the strongest baselines from my own
    search (`review_literature.md`):
    *   The "if" direction is in Leonardos et al., Proposition 3.2 and
        Remark 3, and in Zhang–Ren–Li, Lemma 7.
    *   "A potential stage game does not give an MPG" is known only from
        single counterexamples in other state structures: Zhang–Ren–Li,
        Proposition 2 and Game 1, and Leonardos et al., Examples 1–2.
    *   Necessary-and-sufficient conditions are known only in differentiable
        models: Valcarcel Macua et al., Theorem 2, for smooth parametric
        policies on continuous states, and Guo–Zhang, Proposition 4.8, for
        continuous-time LQ games.
    *   I found no erratum or published refutation of [CCPW26], Lemma 1.

    The claim meets criterion 4 in two ways.
    *   It is a certified construction that refutes a published statement:
        [CCPW26], Lemma 1, and the same lemma in Chang's thesis, at every
        instance of the source's own Appendix B example.
    *   It is a first answer, for this class, to a question that Zhang–Ren–Li
        pose and leave open. The question has a motivation independent of its
        proof: [CCPW26] needs the MPG property for its Lyapunov route.
*   **Meaningful (criterion 5).** The instances are the source's Prisoners'
    dilemma for every `g > 0`, and every repeated potential game with recall
    and positive discounting. This is not a corner. The result changes how
    the source's Proposition 1 and Theorems 2–3 can be read for every
    non-team repeated potential game.
*   **Not a standard trick (criterion 6).** Sufficiency is standard, and
    `claim.md` says so. Necessity uses the standard cycle test. The content
    is the one cycle that works for every instance: `j` reacts to `i`'s last
    action, so that `i` moves `i`'s own dummy term through the state. It
    alters a conclusion at instances people care about.

**The closest result, and why the claim goes beyond it.** That result is
Valcarcel Macua, Zazo and Zazo (arXiv:1802.00899), Theorem 2. It is an "MPG if
and only if common term plus a dummy term that the agent cannot move through
its state components" for `C^2` games with continuous states and actions and
smooth deterministic parametric policies. It does not apply to finite games
with mixed stationary strategies on a discrete window state. Its condition
(ii), stated on expected gradients over agent-specific state components, has
no direct counterpart when every player's policy reads every component of the
window. The claim proves the finite analogue for this state structure, for
every number of players, actions and recall length. It also proves the
specific consequence that refutes [CCPW26], Lemma 1. Neither follows from
Theorem 2.

**The strongest reason for a lower grade that I considered.** The necessity
proof is one elementary 4-cycle of pure strategies, and "MPGs beyond team
games are rare when transitions depend on actions" is folklore. Guo–Zhang,
Remark 2.1: "few known examples of MPGs beyond the team Markov game". Guo et
al., arXiv:2305.12553: "the difficulty of certifying games as MPGs ... except
in special cases (e.g., state-independent transitions or identical payoffs)".
Two necessary-and-sufficient results exist in differentiable models. The
one-instance refutation of Lemma 1 was also found earlier inside this project.
On these grounds a referee could call the result `INCREMENTAL`.

It fails for four reasons.
*   Folklore is not a theorem. Neither differentiable characterisation covers
    finite repeated games with recall.
*   The in-project finding is not literature, and it covers one instance, not
    the characterisation.
*   The gain is not small. It overturns a lemma published in GEB 2026 that a
    convergence route depends on, at the paper's own example, and it says
    exactly where the lemma survives.
*   Criterion 6 asks whether the argument restates a known one with different
    constants. No source I found contains this cycle or this conclusion.

What would settle it the other way is a published necessity result for
stochastic games with finite actions and deterministic, action-dependent
transitions that covers the window state. One place to look is the
González-Sánchez–Hernández-Lerma book (2013), which I could not read. My search
of the MPG literature did not find one.

**The strongest reason to reject that I considered.** The claim might say less
than "refutes Lemma 1" if the source meant Lemma 1 in the averaged sense of
Mguni et al.'s Proposition 4, an expectation over states. That fails because
the source states Lemma 1 for Definition 2, which quantifies "for all ...
`s ∈ S`". The claim is about Definition 2 exactly as printed, and `claim.md`
says explicitly that it does not decide the averaged statement. The other
candidate is a counterexample at a boundary: one player-action, `δ` near 0 or
1, large `g`, `g` near `-1/2`, three or more players with a joint dummy term,
long recall. I tried all of these exactly, and none appeared. The Lean proof
covers all of them in any case.

SIGNIFICANCE: SUBSTANTIVE
VERDICT: APPROVE
