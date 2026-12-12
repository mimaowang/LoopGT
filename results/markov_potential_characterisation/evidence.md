# Evidence: markov_potential_characterisation

## The proof in words

The Lean proof (`lean/LoopGT/Domains/AlgorithmicCollusion/Claims/MarkovPotentialCharacterisation/`)
follows this argument, with two simplifications noted at the end. Write `V_θ[f]_s` for the discounted value in the state
`s` of a stage reward `f : A → ℝ` when everybody plays the strategy profile
`θ`, the closed form `(Id - δ P_θ)^{-1}` applied to `s ↦ ∑_a θ_s(a) f(a)`. It is
linear in `f`, and `V^i_s(0; θ) = V_θ[u^i]_s`.

**Decomposition.** If `φ` is an exact potential of the stage game, then
`d^i := u^i - φ` does not depend on player `i`'s own action, and
`V^i_s(0; θ) = V_θ[φ]_s + V_θ[d^i]_s`. The first term is common to all
players, so `G^∞_m(0)` is a Markov potential game as soon as each
`V_θ[d^i]_s` does not change when player `i` changes her strategy.

**If.**

*   `δ = 0`: `V_θ[f]_s = ∑_a θ_s(a) f(a)`, and a reward that ignores `a^i` has
    an expectation that does not depend on the mixed action of player `i`.
*   `m = 0`: there is one state, and `V_θ[f] = ∑_a θ(a) f(a) / (1 - δ)`; the
    same argument.
*   Identical interests up to constants: `u^i = u^1 + c_i`, so
    `V^i_s(0; θ) = V^1_s(0; θ) + c_i / (1 - δ)`, and `Φ_s := V^1_s(0; ·)` is a
    Markov potential. This case needs no potential.

**Only if.** Let `m >= 1`, `δ > 0`, and suppose the interests are not
identical up to constants. Then some `d^i` is not constant, so a change of one
coordinate changes it: there are a player `j`, a profile `a` and an action `b`
of `j` with `d^i(a[j → b]) ≠ d^i(a)`, and `j ≠ i`. Pick an action `x' ≠ a^i`
(`b ≠ a^j` shows there are two actions). Let `s_0` be the state that lists `a`
`m` times, and consider four pure stationary profiles: every player `l` plays
`a^l` in every state, except that

*   in `θ^{i'}` player `i` plays `x'` in every state;
*   in `θ^{j'}` player `j` plays `a^j` if player `i`'s action in the last
    profile of the state is `a^i`, and `b` otherwise.

The definition of a Markov potential game, applied around the 4-cycle
`θ → (θ^{i'}, θ^{-i}) → (θ^{i'}, θ^{j'}, ·) → (θ^{j'}, θ^{-j}) → θ` (the test of
Zhang, Ren and Li, Lemma 6), forces the cross-differences
`C^l = V^l(θ) - V^l(θ^{i'}) - V^l(θ^{j'}) + V^l(θ^{i'}, θ^{j'})` at `s_0` to be
equal for `l = i` and `l = j`. The `φ` parts are equal, so
`C^i - C^j` is the cross-difference of `V[d^i] - V[d^j]`. The four paths from
`s_0` are: `a` forever; `a[i → x']` forever; `a` forever (player `j` sees
`a^i`); and `a[i → x']` once, then `a[i → x', j → b]` forever. Since `d^i`
ignores `a^i` and `d^j` ignores `a^j`,

`C^i - C^j = δ (d^i(a[j → b]) - d^i(a)) / (1 - δ) ≠ 0`,

a contradiction. The mechanism: through recall, player `i` moves player `j`'s
future action, and with it `i`'s own dummy term, which no common potential
records.

**The Prisoners' dilemma.** With `u(C,C) = 1`, `u(C,D) = -g`,
`u(D,C) = 1 + g`, `u(D,D) = 0`, `u^1 - u^2` is `0` at `CC` and `DD` and
`∓(1 + 2g)` at `CD` and `DC`, so the interests are identical up to constants
if and only if `g = -1/2`.

## Exact check of the cycle (evidence, not part of the proof)

`runs/20261212T023241Z-researcher-claude-code-6b1b/scratch/cycle.py` (not
committed) computes, in exact rational arithmetic, the four values of the
cycle at `s_0` for random integer potentials and dummy terms, with
`(I, n, m) ∈ {(2, 2, 1), (3, 2, 1), (2, 3, 1), (2, 2, 2)}` and
`δ ∈ {1/4, 1/2, 3/4}`, and compares `C^i - C^j` with the formula above. All six
trials agree exactly, for example `-12 = -12` with three players and
`δ = 3/4`, and `12 = 12` with recall `m = 2`.

The survey review of the domain
(`domains/algorithmic_collusion/frontier_review_agent.md`,
`markov_potential_characterisation`) had conjectured this answer from 3000
random 4-cycles in two-player, two-action games with `m = 1` and `δ = 1/2`, and
`setup_review.md` had found the failure of Lemma 1 at the Prisoners' dilemma
with `g = 1`, `δ = 1/2`, `m = 1`, which the sealed calibration theorem
`LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential.Calibration.notMarkovPotential`
already proves in Lean. The claim extends that one-instance refutation to every
`g ≠ -1/2`, `δ ∈ (0, 1)`, `m ≥ 1`, and to the characterisation.

## Lean

*   `Claims/MarkovPotentialCharacterisation.lean`: `IdenticalUpToConstants` and
    the statement.
*   `MarkovPotentialCharacterisation/Sufficiency.lean`: the "if" direction
    (`isMarkovPotential_of_trivial` for `δ = 0` or `m = 0`, with
    `Φ_s(θ) = E_θ[φ] / (1 - δ)`; `isMarkovPotential_of_identical`).
*   `MarkovPotentialCharacterisation/Necessity.lean`: the values of pure
    profiles on closed sets of states (`playsProfile_continuationValue_of_closed`)
    and the 4-cycle (`invariant_of_isMarkovPotential`).
*   `MarkovPotentialCharacterisation/Proof.lean`: `isMarkovPotential_iff`, the
    Prisoners' dilemma (`pd_identical_iff`) and `markovPotentialCharacterisation`.

Two differences from the argument above: in the "only if" direction the Lean
proof computes the four values from the stage payoffs, without splitting off
`φ` (the cross-difference of player `l` is `δ/(1-δ) (u^l(a'') - u^l(a'))`), and
it proves directly that every `d^i` is invariant under every single change of
another player's action, which with invariance under `i`'s own action makes
each `d^i` constant (`eq_of_invariant`).

Audit, `python -m loopgt audit algorithmic_collusion --only
LoopGT.AlgorithmicCollusion.MarkovPotentialCharacterisation.markovPotentialCharacterisation`:
`proved`, axioms `propext`, `Classical.choice`, `Quot.sound`; no literature
axiom. Review level of the claim unit: `draft` (not yet sealed); the Setup is at
level `agent`.
