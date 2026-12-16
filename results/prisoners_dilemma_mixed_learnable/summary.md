# A mixed equilibrium of the repeated Prisoners' dilemma that is linearly stable

**Statement.** In the repeated Prisoners' dilemma of Cartea, Chang, Penalva and
Waldon (Games and Economic Behavior 2026, Appendix B), with recall 1, gain
`g > 0` and discount factor `δ ∈ [0, 1)` such that
`4g(1-δ) < δ(1 + g(1-δ))`, there is a regular subgame perfect equilibrium that is
not pure and is stable for the learning dynamics (SBRD): for small `τ > 0` there
are rest points arbitrarily near it, and every rest point near it is linearly
stable. Both players play `C` after `CC`, `D` after `DC` and `DD`, and mix after
`CD`. For every `g > 0` the condition holds once `δ` is close enough to 1, and an
equilibrium of this form needs it up to equality.

**Where the question comes from.** The first version of the domain's survey
proposed it, as `prisoners_dilemma_mixed_learnable`. The survey's review had
already sketched the answer, yes, with this equilibrium, and dropped the question,
so it is not on the domain's list of open questions. This result proves that
answer, with the exact condition, its converse and regularity added.

**Trust level.** L1: `prisonersDilemmaMixedLearnable` is proved in Lean against
the sealed Setup, with the standard axioms only.

**Audit.** `python -m loopgt audit algorithmic_collusion --only
LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable.prisonersDilemmaMixedLearnable`:
`proved`; axioms `propext`, `Classical.choice`, `Quot.sound`.

**Review level.** `draft`: the claim unit is not yet sealed or frozen. The
Setup is at level `agent`.

**Why it matters.** In one-shot potential games mixed equilibria are unstable
under this kind of learning (Hofbauer and Hopkins 2005). The source proves that
regular pure equilibria of repeated potential games can be learned, and
conjectures that in regular games mixed ones cannot. In the source's own example,
with patient players, one mixed equilibrium passes the test that the source uses
for pure ones: its rest points are linearly stable. The reason is recall: the
continuation values move with the beliefs and reverse the sign of one player's
incentive.

**Limits.** The equilibrium is regular, but the game is not, at any `g` and `δ` that
satisfy the condition: the condition gives `(1-δ)g < δ`, and then the game has a
continuum of completely mixed equilibria (Bhaskar, Mailath and Morris 2008,
Theorem 1). So the result answers no part of the source's question, which is about
regular games. This remark is argued in `evidence.md` and is not part of the Lean
theorem. The equilibrium mixes only after `CD`, so from `CC` play and payoffs are
those of Nash reversion. The claim is about (SBRD), not about convergence of the
stochastic process (SFP); it gives no size for the basin, and covers recall 1
only. A different mixed equilibrium of this game was known, regular in a game with
two states (Doraszelski and Escobar 2010, Example 2), and not its stability under
learning. Stable mixed equilibria under entropy-regularised learning are known in a
constant-sum stochastic game, by computation (Geng et al., arXiv:2601.07142v2).
Within this project, `mixed_equilibria_unstable_refutation` had one asymmetric game at
`δ = 1/2` with rest points that are not linearly unstable.

## Review record

Written by `auto-research` from the review and the record of its run. The reasons are in [review.md](review.md).

*   Round 2: `SIGNIFICANCE: INCREMENTAL`, `VERDICT: APPROVE`.
*   Review run: `20261216T085658Z-reviewer-claude-code-7456` (backend `claude-code`, model `claude-opus-5-5`).
*   Refutation run: `20261216T083949Z-explorer-claude-code-377b` (backend `claude-code`, model `claude-opus-5-5`): `HYPOTHESES: satisfied`, `REFUTATION: none`, in [review_refutation.md](review_refutation.md).
*   Unverified sources:
    *   P. K. Dutta and P. Siconolfi, Mixed strategy equilibria in repeated games with one-period memory, International Journal of Economic Theory 6 (2010) 167-187, https://doi.org/10.1111/j.1742-7363.2009.00128.x
    *   G. Ellison and D. Fudenberg, Learning Purified Mixed Equilibria, Journal of Economic Theory 90 (2000) 84-115, https://doi.org/10.1006/jeth.1999.2581
