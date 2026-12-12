# Literature search of the Reviewer (round 4)

Written before I read `evidence.md`, `summary.md`, `response.md`, the previous
review, the proof or `domains/algorithmic_collusion/frontier.md`. I had read only
`claim.md`, the claim unit (`claims/markov_potential_characterisation.json`,
`Claims/MarkovPotentialCharacterisation.lean`) and the sealed Setup.

The question: among finite repeated games with an exact potential stage game,
played with stationary `m`-recall strategies (the state is the sliding window
of the last `m` profiles), which are Markov potential games in the sense of
[CCPW26], Definition 2, an equality of value differences in every state? In
particular, is the "only if" direction of the claim (recall `m ≥ 1`, `δ > 0`,
then identical interests up to constants) in the literature, or does it follow
from a standard argument?

## What I searched

Web searches (standard and extended) for: necessary and sufficient conditions
for Markov potential games; "Markov potential game" "if and only if" with team
games and action-dependent transitions; repeated games with bounded recall or
memory and Markov potential games; dynamic potential games (discrete-time,
Euler-equation approach); Markov α-potential games; works that cite [CCPW26]
(OpenAlex lists 19 citing works on 2026-12-12; I checked the titles and opened
the one on learning in Markov games). I read the texts below in full or at the
cited places (PDFs fetched from arXiv and converted locally; [CCPW26] from the
copy in `notes/sources/alvaro2026.pdf`).

## The source

*   [CCPW26] Á. Cartea, P. Chang, J. Penalva, H. Waldon, Games and Economic
    Behavior 157 (2026) 1-21, doi:10.1016/j.geb.2025.11.012. Read: Section
    4.2, Definition 2 (22), Lemma 1, Lemma 2, Proposition 1, the proof of
    Lemma 1 (Appendix A). Definition 2 asks (22) "for all `0 < i ≤ I`,
    `s ∈ S`, and `θ^i, θ^{i'} ∈ Δ(A^i)^{|S|}`, `θ^{-i}`": pointwise in every
    state, over all stationary strategies. Lemma 1: "A repeated potential game
    with bounded recall strategies is a Markov potential game." Its proof
    observes that the stage potential is the same in every state and says "the
    result follows from Proposition 4 in Mguni et al. (2021)". No erratum or
    corrigendum found.
*   D. Mguni et al., "Learning in Nonzero-Sum Stochastic Games with
    Potentials", ICML 2021, arXiv:2103.09284. Read: Appendix H.2,
    Proposition 4, (22): `E_{s∼P(·|)}[v_i^π(s) − v_i^{π'}(s)] =
    E_{s∼P(·|)}[B^π(s) − B^{π'}(s)]`, an equality of expectations over states,
    not of values in every state. So the lemma's cited support does not give
    Definition 2 as stated.
*   F. Fardno, S. M. Zahedi, arXiv:2405.08206 (2024). Read: abstract,
    Section 3. "We ... present a counterexample to Theorem 1 in [12]" (Mguni
    et al.); state space `S = [0, 1]`, actions `A^1 = A^2 = [0, 1]`.

## Sufficient conditions and non-examples (finite stochastic games)

*   S. Leonardos, W. Overman, I. Panageas, G. Piliouras, "Global convergence
    of multi-agent policy gradient in Markov potential games", ICLR 2022,
    arXiv:2106.01969 (v4). Read: Definition 2, Examples 1 and 2 (games that
    are potential at every state and not MPGs), Proposition 3.2 (C1:
    `P(s'|s,a) = P(s'|s)`; C2: the dummy terms are equal across states and a
    gradient condition on their discounted sum holds), Remark 3, item 2 (C2
    holds "trivially" when the dummy term is a constant `c^i`, which includes
    team Markov games). Sufficient conditions only.
*   R. Zhang, Z. Ren, N. Li, "Gradient play in stochastic games: stationary
    points, convergence, and sample complexity", arXiv:2106.00198 v5. Read:
    Definition 3 and the paragraph after it ("identifying sufficient and
    necessary conditions and broadening the applications of MPG are important
    furture directions"); Section 5.1, Game 1 (two states, a noisy indicator
    with error `ε` of mutual cooperation last period; rewards (-1,-1), (-3,0),
    (0,-3), (-2,-2)); Appendix A: Lemma 6 (closed paths have `I(τ) = 0` in an
    MPG, "a direct generalization of Theorem 2.8 in [68]", Monderer and
    Shapley), Proposition 2 and its proof (B.1, p. 22-23: "we set `ϵ = 0` and
    set initial state as `s0 = 1`", three policies Defect, Coop, Always coop,
    a 4-cycle with `I(τ) > 0`), Lemma 7 (action-independent transitions,
    sufficient, p. 23), Lemma 8 (B.3: local states with transitions
    `∏ P(s'_i|s_i,a_i)` and *localized* policies; rewards `φ + ψ_i(s_{-i},
    a_{-i})` give an MPG "beyond the identical-interest case"). So the
    noiseless Game 1 is, up to the constant shift `-2`, the PD of [CCPW26],
    Appendix B, at `g = 1` with an indicator state; it is not an MPG. This is
    the closest finite non-example. Lemma 8 shows that MPGs beyond identical
    interests do exist when each player's policy sees only its own local
    state; the Setup's strategies see the whole window, so it does not apply.

## Necessary and sufficient conditions (other models)

*   S. Valcarcel Macua, J. Zazo, S. Zazo, "Learning Parametric Closed-Loop
    Policies for Markov Potential Games", ICLR 2018, arXiv:1802.00899 v2.
    Read: Assumptions 1-4 (X and W nonempty and convex; rewards `C^2` in
    `X × W`; transition and constraints `C^1`; proper rewards), Theorem 2:
    under them, the game is an MPG iff (25) rewards split into a common term
    and a term not depending on the agent's own state components and
    parameter, and (26) an expected gradient of that term vanishes. A
    continuous, differentiable model; it does not apply to finite states.
*   X. Guo, Y. Zhang, "Towards an analytical framework for dynamic potential
    games", arXiv:2310.02259 v3 (SIAM J. Control Optim., per the search
    result). Read: Theorem 2.2 (an iff in terms of value functions: a common
    potential plus a residual that depends only on the others' policies),
    Remark 2.1 ("there are few known examples of MPGs beyond the team Markov
    game"), Proposition 4.8 (continuous-time LQ games: under full row rank of
    every `B_i`, an MPG iff all players have identical cost coefficients) and
    Remark 4.5 ("controllability allows players to drive the system ... It
    implies a strong coupling between the players' actions and hence requires
    the homogeneity of cost functions"). This is the closest *necessity*
    result, and it has the same moral as the claim: when each player can move
    the state, only identical interests survive. It is a different model
    (continuous time, linear dynamics, quadratic costs) and gives nothing for
    finite games with recall.

## Not read, further away

*   D. González-Sánchez, O. Hernández-Lerma, "Dynamic potential games: the
    discrete-time stochastic case", Dynamic Games and Applications 4 (2014)
    309-328, doi:10.1007/s13235-014-0105-3, and their SpringerBrief (2013):
    Euler-equation conditions for continuous-state games; abstract only. By
    the abstract and the descriptions in Mguni et al. and Guo-Zhang, they
    need differentiable rewards and invertible dynamics, so they do not cover
    finite games.
*   X. Guo, X. Li, C. Maheshwari, S. Sastry, M. Wu, "Markov α-potential
    games", arXiv:2305.12553: every finite Markov game is α-potential for some
    α; by the abstract, it does not characterise α = 0.
*   H. Wang, M. Wu, "How learning selects equilibria and when it leads to
    collusion", arXiv:2610.36306 (Oct 2026). Cites [CCPW26] as [17] ("learnable
    payoffs under smooth fictitious play in repeated potential games"). I
    searched the converted text: "Markov potential" does not occur, and it does
    not discuss Lemma 1.

## What I conclude before reading the evidence

*   The "if" direction of the claim is known or immediate: C1 of Leonardos et
    al. and Lemma 7 of Zhang-Ren-Li give `m = 0` (one state); Remark 3, item 2
    of Leonardos et al. gives identical interests up to constants; `δ = 0` is
    the stage potential.
*   The failure of Lemma 1 for the PD of Appendix B at `g = 1` is, up to
    reading the indicator off the last slot of the window, the calculation of
    Zhang-Ren-Li for the noiseless Game 1. That it fails for every `g ≠ -1/2`
    is the same cycle with general payoffs.
*   I found no source that states the "only if" direction for finite repeated
    games with recall, or for any finite stochastic game class that contains
    them. The closest necessity results are Macua et al., Theorem 2 (continuous
    and differentiable) and Guo-Zhang, Proposition 4.8 (continuous-time LQ),
    which have the same moral. The tool, the cycle test, is standard (Monderer
    and Shapley, Theorem 2.8; Zhang-Ren-Li, Lemma 6); whether the content is
    more than one well-chosen cycle is a question for the evidence and the
    proof.
*   No follow-up of [CCPW26] that I found notices that Lemma 1 fails.
