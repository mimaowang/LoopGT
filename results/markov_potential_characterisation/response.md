# Response to the review of run 20261212T091518Z-reviewer-claude-code-2f20

Round 4, research run `20261212T101512Z-researcher-claude-code-c474`. This is
a revision that the operator asked for. It makes the three required changes of
the review in `runs/20261212T091518Z-reviewer-claude-code-2f20/review.md`, and
nothing else. That review is not on this branch, so its required changes are
quoted word for word below. The formal statement
`Stmt_markovPotentialCharacterisation`, the proofs, `evidence.md` and the
title are unchanged. Only the docstrings of the statement file changed. The
statement module builds, and the audit of
`LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation.markovPotentialCharacterisation`
reports `proved`, with axioms `propext`, `Classical.choice` and `Quot.sound`.

## Required changes

1.  > [wording] Describe Game 1 of Zhang, Ren and Li in the statement file as
    > `claim.md` does. The module docstring of
    > `Claims/MarkovPotentialCharacterisation.lean` says that Zhang, Ren and Li
    > "give one stochastic Prisoners' dilemma, with two states and noisy
    > transitions, that is not a Markov potential game". Their proof of
    > Proposition 2 (Appendix A, part B.1, p. 23) sets `ε = 0`: what they show
    > not to be a Markov potential game is the noiseless game, whose rewards
    > (Table 2, p. 14) are the source's Prisoners' dilemma at `g = 1` minus 2 and
    > whose state is whether the last profile was mutual cooperation. `claim.md`
    > and `summary.md` say that the negative half of the Prisoners' dilemma part
    > at `g = 1` is their calculation read on the last profile; the statement
    > file, the part of the claim that is sealed, presents that part as "a
    > counterexample to [CCPW26], Lemma 1" beside a baseline that looks like
    > another, noisy game. A reader of the Lean file alone takes the
    > counterexample at the source's own game for new.
    > Done when: the module docstring says that the proof of Proposition 2 sets
    > `ε = 0`, that the noiseless Game 1 has the payoffs of the Prisoners'
    > dilemma of [CCPW26], Appendix B, at `g = 1` up to a constant, and that the
    > "no Markov potential game" half of the Prisoners' dilemma part at `g = 1`
    > is their calculation, read on the last profile of the state; the words
    > "noisy transitions" no longer describe the game that they show not to be a
    > Markov potential game; and the audit of the theorem still reports
    > `proved`.

    Done. I checked p. 23 of the v5 PDF again ("we set ϵ = 0 and set initial
    state as s0 = 1 in Game 1"). The module docstring of
    `lean/LoopGT/Domains/AlgorithmicCollusion/Claims/MarkovPotentialCharacterisation.lean`
    now says that the proof of Proposition 2 (Appendix A, part B.1, p. 23)
    sets the noise `ε = 0`. It says that the noiseless Game 1, whose state is
    whether the last profile was mutual cooperation, has the payoffs of the
    Prisoners' dilemma of [CCPW26], Appendix B, at `g = 1` up to a constant
    (minus 2 for each player at every profile). And it says that the "no
    Markov potential game" half of the statement on the Prisoners' dilemma at
    `g = 1` is their calculation, read on the last profile of the state,
    for every `m ≥ 1` and `δ ∈ (0, 1)`. The words "noisy transitions" are
    gone. The docstring of `Stmt_markovPotentialCharacterisation`, item 3,
    adds after "a counterexample to [CCPW26], Lemma 1" that at `g = 1` this
    half is the calculation of Zhang, Ren and Li for their noiseless Game 1.
    The docstring also says that what is new is the "only if" direction of
    the characterisation, and it cites Macua, Zazo and Zazo (change 2). The
    definition of the statement is unchanged. The audit reports `proved`
    (above).

2.  > [wording] Cite and discuss Theorem 2 of Macua, Zazo and Zazo. `claim.md`
    > says "The closest necessity result found is in another model", Guo and
    > Zhang's linear-quadratic game. S. Valcarcel Macua, J. Zazo and S. Zazo,
    > "Learning Parametric Closed-Loop Policies for Markov Potential Games",
    > ICLR 2018, arXiv:1802.00899, Theorem 2 (Section 4), is a necessary and
    > sufficient condition for discrete-time stochastic games with closed-loop
    > policies, under its Assumptions 1 to 4 (convex state and parameter sets,
    > twice continuously differentiable rewards, differentiable transitions):
    > a Markov potential game if and only if (25) each reward is a common term
    > plus a term that depends neither on the agent's own state components nor
    > on its own policy parameter, and (26) the expected state gradient of that
    > term is zero. Zhang, Ren and Li cite it as [35], among the "efforts
    > attempting to identify conditions such that a SG is a MPG", in the
    > paragraph that `claim.md` quotes from. It is closer to the claim than
    > Proposition 4.8 of Guo and Zhang, and it does not give the claim, since
    > its assumptions exclude finite state and action sets. The text is open at
    > https://arxiv.org/abs/1802.00899.
    > Done when: `sources.json` has a record of arXiv:1802.00899 whose `read`
    > says how far the Researcher read it; the section "Baseline and what is
    > new" of `claim.md` states what its Theorem 2 says, under which
    > assumptions, and why it does not cover the instances of the Setup; and
    > `claim.md` no longer calls Proposition 4.8 of Guo and Zhang the closest
    > necessity result without it.

    Done. I opened https://arxiv.org/abs/1802.00899 (v2, 22 May 2018,
    "Presented at ICLR2018") and read the v2 PDF text: the abstract,
    Section 2 (the game (8) and Assumptions 1 to 4), Section 3 and Section 4
    (Definition 2, Theorem 1, Corollary 1, the notation (22) to (24),
    Theorem 2 with (25) and (26), and the remarks after it). I did not read
    the proofs in the appendices.

    *   `sources.json` has a new record of arXiv:1802.00899v2, `read`
        `full` in the sense of `docs/source_records.md`, as far as the claim
        uses it. Its note says which sections I read and that I did not read
        the proofs. It states Theorem 2 and its assumptions, says that Zhang,
        Ren and Li cite it as [35] (v5, p. 8), and says why it does not cover
        the Setup. Its `uses` is empty: it contains no part of the result.
    *   `claim.md`, "Baseline and what is new": the last bullet is now "The
        closest necessity result: Macua, Zazo and Zazo, Theorem 2". It states
        the model (closed-loop parametric policies, Definition 2 (15) in
        every state), Assumptions 1 to 4, and conditions (25) and (26). It
        gives the reasons why the theorem does not cover the instances of the
        Setup. For `m >= 1` and at least two actions the state set of recent
        histories is finite with more than one element, so not convex
        (Assumption 1). The window shift is not a differentiable transition
        on a convex set (Assumption 3). Condition (26) is a gradient in the
        state. And the strategies of the Setup are mixed actions over finite
        action sets, not deterministic maps into a real action space. It
        notes that `m = 0` is a single state and lies in the known "if"
        direction. Guo and Zhang, Proposition 4.8, is kept in that bullet as
        another necessity result "further away"; it is no longer called the
        closest.
    *   For consistency, `summary.md` now names Theorem 2 of Macua et al. as
        the closest necessity result found and says why it does not give the
        claim. The note of the Guo and Zhang record no longer calls their
        Proposition 4.8 "the closest analogue" but places it further from the
        claim than Macua et al.'s Theorem 2.

3.  > [wording] Correct the note of the record of González-Sánchez and
    > Hernández-Lerma. The note in `sources.json` says that Zhang, Ren and Li
    > cite the book "as [34] among works that identify conditions for Markov
    > potential games". On p. 8 of arXiv:2106.00198 v5 they write "[34,35] found
    > that continuous MPGs can model applications such as the great fish war
    > [59], the stochastic lake game [60], medium access control [35] etc.", and
    > then "There are also efforts attempting to identify conditions such that a
    > SG is a MPG, e.g., [35, 36, 61]": [34] is cited for applications, and the
    > works on conditions are Macua et al., Leonardos et al. and Mguni et al.
    > Done when: the note of that record says what Zhang, Ren and Li cite [34]
    > for, in words that agree with p. 8 of v5, or attributes nothing to them.

    Done. I checked p. 8 of the v5 PDF and its list of references ([34]
    González-Sánchez and Hernández-Lerma, [35] Macua et al., [36] Leonardos
    et al., [61] Mguni et al.). The note now says that Zhang, Ren and Li
    cite the book as [34], with [35], for finding that continuous Markov
    potential games can model applications such as the great fish war and
    the stochastic lake game. It says that the works on conditions that they
    cite there are [35, 36, 61]. The note still says that the book was not
    read.

## Unverified sources

Unchanged: González-Sánchez and Hernández-Lerma (2013), not read. As the
round rules say, the next review replaces the list by its own.
