# Recheck of markov_potential_characterisation against full texts

Run: `20261212T135113Z-reviewer-claude-code-a873`. One source was given,
and I read it in full: all 81 pages of the PDF in
`notes/sources/algorithmic_collusion/gonzalez-sanchez-hernandez-lerma-2013.pdf`
(front matter, Chapters 1 to 5, references). As the task asks, I searched
for nothing else and judged nothing else.

## [1] González-Sánchez and Hernández-Lerma, SpringerBriefs in Mathematics, 2013

### Bibliographic record (`sources.json`)

The record gives authors D. González-Sánchez and O. Hernández-Lerma, the title
"Discrete-Time Stochastic Control and Dynamic Potential Games: The
Euler-Equation Approach", the venue SpringerBriefs in Mathematics, Springer,
the year 2013 and DOI 10.1007/978-3-319-01059-5. The copyright page agrees:
"ISBN 978-3-319-01059-5 (eBook)", "DOI 10.1007/978-3-319-01059-5", "©
David González-Sánchez and Onésimo Hernández-Lerma 2013". **Right.** The
record's `read: "none"` and the entry in `unverified_sources` of
`result.json` are now out of date, since the text has been read (bookkeeping,
not a contradiction).

### What the text contains (the parts the unit's statements bear on)

*   **Its notion of a dynamic or Markov potential game is not the one in the
    claim.** Definition 4.2 (p. 54): "A dynamic game is said to be a dynamic
    potential game (DPG) if there exists an OCP such that a solution to the
    OCP is also an equilibrium for the game. A dynamic potential game is
    called a Markov potential game (or open-loop potential game) if only
    Markov (or open-loop, respectively) multi-strategies are considered".
    That is "some optimal control problem has a solution that is a Nash
    equilibrium". It is not Definition 2 of [CCPW26], which asks for an
    equality of value differences in every state for every profile and
    deviation. So the book uses the same name for a weaker, different
    property.
*   **Model.** Chapter 4 (p. 49): n players, state space `X ⊆ R^m`,
    dynamics `x_{t+1} = f_t(x_t, u_t^1, …, u_t^n, ξ_t)`, rewards
    `E Σ r_t^j(x_t, u_t)`.
*   **Section 4.2 (Euler-equation approach, Theorems 4.1 and 4.2).** It assumes
    each control can be recovered from the state transition, (4.5)
    `u_t^j = h_t(x_t, x_{t+1}, u_t^{-j}, ξ_t)`, and (Assumption 4.1)
    differentiable and concave rewards, convex strategy sets, `X_t ⊆ R^m_+`.
    These are sufficient conditions for a Markov–Nash or open-loop Nash
    equilibrium.
*   **Section 4.3.1 (Theorems 4.3 and 4.4).** Assumption 4.3 (p. 54): one state
    component per player, `X_t ⊆ R^n` nonempty, connected and open; player
    `j` chooses `x^j_{t+1}` as a function of `(t, x^j_t, s_t)`; rewards
    `C^2`. Theorem 4.3: under Assumptions 4.3 and 4.4 the game is a DPG, a
    sufficient condition. Theorem 4.4 (pp. 56-57): under Assumption 4.3,
    Assumption 4.4 is equivalent to the Slade-type separation
    `G_t^j = H_t + g_t^j(x^{-j}, y^{-j}, s)`. That is an equivalence
    between two sufficient conditions. It does not say that a DPG must
    satisfy either one.
*   **Section 4.3.2-4.3.3 (Theorem 4.5, Corollary 4.1, Theorem 4.6).** Model
    (4.34) (p. 58): `X_t ⊆ R^m`, `U^j ⊆ R^{n_j}`, **open-loop** strategies
    only. Theorem 4.5: if `r_t^j(x_t, u_t) = H_t(x_t, u_t) + g_t^j(u_t^{-j})`,
    the game is an open-loop potential game, again a sufficient condition.
    Remark 4.3 (p. 58) notes that `g_t^j` "cannot depend on the state
    variable `x_t`" because the state depends on all players' actions,
    player `j`'s included. That is a remark about the proof, not a theorem.
    **Remark 4.4 (p. 60): "differentiability and convexity hypotheses are
    not required in Theorems 4.5 and 4.6 nor in Corollary 4.1"**, and
    neither is (4.5). Nothing in (4.34) rules out finite state or control
    sets.
*   **Applications.** The great fish war of Levhari and Mirman (Section 2.3.4,
    Examples 4.1, 4.2, 4.4) and the stochastic lake game of Dechert and
    O'Donnell (Example 1.2, Section 1.1.3, Example 4.3).
*   **No necessity result for the potential property.** The only "necessary
    conditions" in the book are the Euler equation and transversality
    condition for optimality (Chapter 2) and the conditions for the inverse
    control problem, Theorem 3.1 (`C^1` maps on `R^n`). No theorem says that
    a game that is a DPG, or a potential game in any per-state sense, must
    have a given form. The book never treats repeated games, finite
    stochastic games, or states that record past actions. Chapter 5 does
    not list necessity among its open problems.

### What the unit says of it, statement by statement

1.  **`sources.json` note**, first sentence: Zhang, Ren and Li cite it as [34]
    for continuous MPGs modelling "the great fish war and the stochastic lake
    game". This is a report of what Zhang, Ren and Li say. The book does
    treat both games, so it is **consistent**. (The book shows both to be
    *open-loop* potential games in its own sense, Examples 4.3 and 4.4, not
    Markov potential games, but that concerns Zhang, Ren and Li's wording,
    not the unit's.)
2.  **`sources.json` note**: "Macua et al. … describe it as the standard
    Euler-equation approach to closed-loop dynamic games with differentiable
    rewards and continuous states." This reports Macua et al. It is accurate
    for Sections 4.2 and 4.3.1 and incomplete for Section 4.3.2-4.3.3 (open
    loop, no differentiability). **Not contradicted** as a report.
3.  **`sources.json` note**: "Might contain a necessity result in that
    setting; not read." This was a hedge, and the text settles it: the book
    has **no** necessity result for being a dynamic or Markov potential
    game. Theorem 4.4 is an equivalence between two sufficient conditions.
    So nothing is contradicted, but the note can now say what the book
    contains.
4.  **`review_literature.md`, lines 107-113** ("Not read, further away"):
    "Euler-equation conditions for continuous-state games … they need
    differentiable rewards and invertible dynamics, so they do not cover
    finite games." **Contradicted in part.** It holds for Sections 4.2 and
    4.3.1. But Theorems 4.5 and 4.6 and Corollary 4.1 explicitly need no
    differentiability or convexity (Remark 4.4, p. 60) and no invertibility
    (4.5), and model (4.34) admits any `X_t ⊆ R^m`, finite sets included.
    What it should say: the book's results are sufficient conditions for
    its own notion of a dynamic potential game (Definition 4.2: some
    optimal control problem has a solution that is an equilibrium), not
    Definition 2 of [CCPW26]. The Markov-strategy results (Section 4.2,
    Theorem 4.3) need `C^2` rewards and a state in an open connected subset
    of `R^n` with one component per player. The results free of regularity
    (Theorems 4.5, 4.6, Corollary 4.1) cover open-loop strategies only. None
    gives a necessary condition, so none gives either direction of the
    claim in the sense of Definition 2.
5.  **`review.md`, "What would settle the grade" (lines 322-326) and
    "Unverified sources" (lines 403-412)**: "it treats continuous-state
    models with differentiable rewards, which exclude the Setup", and it
    "might state necessary and sufficient conditions for dynamic potential
    games". **Contradicted in part**, for the same reason as item 4: the
    open-loop results of Section 4.3.2-4.3.3 assume neither continuity nor
    differentiability. What it should say is what item 4 says. The
    conclusion the review drew, "fairly confident (about 90%) that it does
    not contain the 'only if' direction of the claim", is **confirmed**:
    the book has no necessity result of any kind for the potential
    property, and nothing on finite games or states that record past
    actions.
6.  **`review_second.md`, Unverified sources (lines 330-343)**: "it treats
    dynamic games with continuous states through Euler equations" and "might
    contain a necessary and sufficient condition … in that differentiable
    setting". This is incomplete, since Section 4.3.2-4.3.3 uses neither
    Euler equations nor differentiability. It is hedged ("might") and does
    not affect anything. Its conclusion, "Confidence that it does not
    contain the claim: high", is **confirmed**.
7.  **`claim.md`, `summary.md`, `result.json` (title and claim), the Lean
    statement.** None of them says anything about the book beyond listing
    it as unverified. Nothing in the book contradicts the statement, the
    baseline or the novelty argument. The book proves no necessity result
    for any definition of a potential dynamic game, so "No source found
    characterises the Markov potential games with the state of the Setup"
    still holds after reading it. Theorem 4.5 is in fact consistent with the
    claim: with open-loop strategies, a repeated potential game (stage payoff
    `φ(a) + d^j(a^{-j})`, which is of the form (4.35)) is an open-loop
    potential game in the book's sense. The claim's necessity comes from
    stationary recall strategies, which react to past actions. That is the
    situation the book's Remark 4.3 points at informally, and it is outside
    every theorem of the book.

### Effect on the grade and the baseline

None. The SUBSTANTIVE grade of `review.md` rests on the absence of a
necessity result for the Setup's state, and this text has none. The book
adds nothing closer than Macua, Zazo and Zazo, Theorem 2, which the unit
already discusses. A later correction might note the name clash: the book
calls "Markov potential game" a property different from Definition 2 of
[CCPW26]. That would be a clarification, not a correction.

## What is wrong, where, and what it should say

*   `results/markov_potential_characterisation/review_literature.md`, lines
    107-113: replace "they need differentiable rewards and invertible
    dynamics, so they do not cover finite games" with: the book gives
    sufficient conditions for its own notion of a dynamic potential game
    (Definition 4.2, an optimal control problem whose solution is an
    equilibrium). Its Markov-strategy results (Section 4.2, Theorem 4.3) need
    `C^2` rewards and an open connected state space in `R^n`, and its
    regularity-free results (Theorems 4.5, 4.6, Corollary 4.1; Remark 4.4)
    cover open-loop strategies only. It states no necessary condition.
*   `results/markov_potential_characterisation/review.md`, lines 322-326 and
    403-412: the same correction to "it treats continuous-state models with
    differentiable rewards, which exclude the Setup". The confidence
    statement can become a statement of fact: the book does not contain the
    "only if" direction, or any necessity result.
*   `results/markov_potential_characterisation/sources.json`, the record of
    this book: `read` and the last sentence of `note` ("Might contain a
    necessity result in that setting; not read") can now say what the text
    contains. The book should be dropped from `unverified_sources` in
    `result.json` and `summary.md`. This is bookkeeping, not a
    contradiction.

These are prose in review files and a source note. No Lean statement or
definition, no baseline or bound, and not the grade rests on them. The
conclusions they support stand.

READ: 1
FINDING: WORDING
RECHECK: INCONSISTENT
