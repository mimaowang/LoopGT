# Near every regular pure equilibrium the learning dynamics (SBRD) have a sink for small τ

**Statement.** In the model of Cartea, Chang, Penalva and Waldon (Games and Economic
Behavior 2026), take any repeated game with finitely many players and actions, any
recall `m` and any `δ ∈ [0, 1)`, with no potential function and no regularity of the
whole game. Around every regular pure equilibrium `θ` of the unperturbed game there
is a ball, of a radius that does not depend on `τ`, in which for every small `τ > 0`
the learning dynamics (SBRD), with their state weights, have exactly one rest point.
It is linearly stable, every solution that starts in the ball converges to it
exponentially fast, and it tends to `θ` as `τ → 0`. A pure profile is a regular
equilibrium if and only if it is strict. The hypothesis is strictly weaker than that
of the source's Theorem 3. In the source's Prisoners' dilemma with recall 1 it holds
for Nash reversion at every `δ ∈ (g/(1+g), 1)`, where the game is not regular.

**Where it comes from.** The operator asked for it: the printed proof of the source's
Theorem 3 uses a lemma that fails for most repeated potential games
(`markov_potential_characterisation`). This is the part of the theorem that is about
(SBRD), proved without that lemma.

**Trust level.** L1: `pureEquilibriaSbrdStable` is proved in Lean against the sealed
Setup, with the standard axioms only.

**Audit.** `python -m loopgt audit algorithmic_collusion --only
LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable.pureEquilibriaSbrdStable`:
`proved`; axioms `propext`, `Classical.choice`, `Quot.sound`.

**Review level.** `draft`: the claim unit is not sealed or frozen. The Setup is at
level `agent`.

**Why it matters.** The source's folk theorem for learning algorithms rests on its
Theorem 3. The claim shows that its statement about the dynamics holds without the
false lemma, and in more games: no potential is needed, and the regularity of the whole
game, which fails in the source's own example where cooperation can be sustained, is
not needed either. The basin does not shrink to a point as `τ → 0`.

**Limits.** Nothing is claimed about the stochastic process (SFP): convergence with
positive probability needs two more facts that are not proved here (`claim.md`,
"Remark"). The claim neither repairs nor refutes the source's Theorem 2. It bounds no
radius, threshold or rate; the rate can be exponentially small in `1/τ`. Parts of it
are known: regular and strict are the same for pure equilibria (Doraszelski and Escobar
2010), the Prisoners' dilemma has a continuum of mixed equilibria (Bhaskar, Mailath and
Morris 2008), strict equilibria of one-shot games are limits of stable logit equilibria
(Cianfanelli and Como, arXiv:2307.03507v2, whose Lemma 3 also gives uniqueness and a
basin of fixed size there), and the source itself has the existence of
the rest point, for regular games its stability without the weights, and that for
small `τ` every rest point is an `ε`-equilibrium (Proposition 2.2).

## Review record

Written by `auto-research` from the review and the record of its run. The reasons are in [review.md](review.md).

*   Round 2: `SIGNIFICANCE: INCREMENTAL`, `VERDICT: APPROVE`.
*   Review run: `20261216T123747Z-reviewer-claude-code-c400` (backend `claude-code`, model `claude-opus-5-5`).
*   Refutation run: `20261216T120257Z-explorer-claude-code-4b5d` (backend `claude-code`, model `claude-opus-5-5`): `HYPOTHESES: satisfied`, `REFUTATION: none`, in [review_refutation.md](review_refutation.md).
*   Unverified sources:
    *   V. S. Borkar, *Asynchronous Schemes*, in: Stochastic Approximation, Hindustan Book Agency, Gurgaon, 2008, pp. 78-87, https://doi.org/10.1007/978-93-86279-38-5_7.
