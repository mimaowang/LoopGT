module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PrisonersDilemmaMixedLearnable
public import LoopGT.Domains.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential

/-!
# Claim `pure_equilibria_sbrd_stable`

Regular pure equilibria are sinks of the learning dynamics (SBRD), in every repeated game of the
Setup: any number of players and actions, any recall `m`, any `δ ∈ [0, 1)`, no potential function
and no regularity of the whole game. Around every regular pure equilibrium `θ` of the unperturbed
game `G^∞_m(0)` there is a ball whose radius does not depend on `τ` such that, for every small
`τ > 0`, (SBRD) has exactly one rest point in the ball, this rest point is linearly stable, and
every solution of (SBRD) that starts in the ball converges to it exponentially fast. As `τ → 0` the
rest point and its continuation payoffs tend to those of `θ`.

[CCPW26] is Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic collusion and a folk
theorem from learning with bounded rationality*, Games and Economic Behavior 157 (2026) 1–21,
https://doi.org/10.1016/j.geb.2025.11.012. Its Theorem 3 says that in a regular repeated potential
game play from (SFP) converges with positive probability to a rest point near any pure equilibrium.
Its proof takes the asymptotic stability of that rest point for (SBRD) from Lemma 10, which is about
the field `B̃(τ; θ) - θ` without the weights `Γ`, and from Proposition 1 (footnote 23), a Lyapunov
function that needs a Markov potential game and so Lemma 1. Lemma 1 fails for most repeated
potential games (the sealed claim `markov_potential_characterisation` of this domain). The claim
proves the statement about (SBRD) without Proposition 1 and without Lemma 1. It says nothing about
the stochastic process (SFP) itself, which the Setup does not define.

The weaker hypothesis matters in the source's own example. In the Prisoners' dilemma of its
Appendix B with recall `1`, for every `δ > g / (1 + g)`, where Nash reversion sustains cooperation,
the game is not regular, so Theorem 3 does not apply; the claim does. That the game has a continuum
of mixed equilibria there is due to V. Bhaskar, G. J. Mailath and S. Morris, Review of Economic
Dynamics 11 (2008) 515–528, https://doi.org/10.1016/j.red.2007.10.004, Theorem 1.

What is known: for a pure equilibrium, "regular" and "strict" are the same by U. Doraszelski and
J. F. Escobar, Theoretical Economics 5 (2010) 369–402, https://doi.org/10.3982/TE632, Proposition 1.
For the logit dynamics of one-shot population games, whose payoffs do not depend on the noise,
L. Cianfanelli and G. Como, arXiv:2307.03507v2, Theorem 1, show that strict equilibria are limits of
asymptotically stable rest points.

The linear stability is `IsLinearlyStable` of the sealed claim `prisoners_dilemma_mixed_learnable`;
the solutions of (SBRD) are those of the sealed challenge `sbrd_convergence_repeated_potential`.

Definitions and the statement only. The proof is `pureEquilibriaSbrdStable` in
`PureEquilibriaSbrdStable/Proof.lean`, which this file never imports.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable

open LoopGT.AlgorithmicCollusion
open LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable (IsLinearlyStable)
open LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential (IsSbrdSolution)

/-- `θ` is a strict pure profile: in every state `s` every player `i` plays one action `e s i` for
sure, and at `τ = 0` every other action has a strictly lower action value there. The inequality is
asked in every state, also in those that play from `θ` never reaches. -/
def IsStrictPure (G : Instance) (θ : G.StrategyProfile) : Prop :=
  ∃ e : G.State → G.Profile,
    (∀ i s a, θ i s a = if a = e s i then 1 else 0) ∧
      ∀ i s a, a ≠ e s i → G.actionValue 0 θ i s a < G.actionValue 0 θ i s (e s i)

/-- At `τ`, the profile `p` is the sink of (SBRD) in the ball of radius `r` around `θ`:

* `p` is a rest point of (SBRD) in the ball, and the only one there;
* `p` is linearly stable: every eigenvalue of the derivative of the vector field of (SBRD), with its
  weights `Γ`, on the tangent space has a negative real part;
* every solution of (SBRD) that starts in the ball converges to `p` exponentially: its distance from
  `p` at time `t` is at most `exp (-c t)` times the distance at time `0`, for a rate `c > 0` that is
  the same for all these solutions (it may depend on `τ`). -/
def IsSinkOfBall (G : Instance) (τ r : ℝ) (θ p : G.StrategyProfile) : Prop :=
  (G.IsRestPoint τ p ∧ dist p θ < r ∧
    ∀ q : G.StrategyProfile, G.IsRestPoint τ q → dist q θ < r → q = p) ∧
  IsLinearlyStable G τ p ∧
  ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ → G.StrategyProfile, IsSbrdSolution G τ x → dist (x 0) θ < r →
    ∀ t : ℝ, 0 ≤ t → dist (x t) p ≤ Real.exp (-(c * t)) * dist (x 0) p

/-- `θ` attracts (SBRD) for small `τ`: there is a radius `r > 0`, the same for all small `τ`, such
that for every `ε > 0` and all small enough `τ > 0` the ball of radius `r` around `θ` has a sink `p`
of (SBRD), which is within `ε` of `θ`, has continuation payoffs in the unperturbed game within `ε`
of those of `θ`, and is an `m`-recall `ε`-subgame perfect equilibrium of the unperturbed game. The
last three are the properties that [CCPW26], Theorem 3, asserts of the limit of play. -/
def AttractsNear (G : Instance) (θ : G.StrategyProfile) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
    ∃ p : G.StrategyProfile, IsSinkOfBall G τ r θ p ∧ dist p θ < ε ∧
      (∀ i s, |G.continuationValue 0 p i s - G.continuationValue 0 θ i s| < ε) ∧
        G.IsEpsSPE 0 ε p

/-- The condition of the claim: the unperturbed game has a regular equilibrium that is pure. -/
def HasRegularPure : LoopGT.Condition family :=
  fun G => ∃ θ : G.StrategyProfile, G.IsRegularEquilibrium θ ∧ G.IsPure θ

/-- The condition of [CCPW26], Theorem 3: a repeated potential game that is regular (Definition 5:
all its equilibria are regular) and has a pure equilibrium. -/
def IsRegularPotentialWithPure : LoopGT.Condition family :=
  fun G => G.IsPotentialGame ∧ G.IsRegularGame ∧ ∃ θ : G.StrategyProfile, G.IsPureEquilibrium θ

/-- The statement, in words:

1. in every valid instance, a pure strategy profile is a regular equilibrium of the unperturbed game
   ([CCPW26], Definition 4) if and only if it is strict;
2. some valid instance has a regular pure equilibrium, and in every valid instance every regular
   pure equilibrium `θ` attracts (SBRD) for small `τ`: in a ball around `θ` whose radius does not
   depend on `τ` there is exactly one rest point, it is linearly stable, every solution of (SBRD)
   that starts in the ball converges to it, and it tends to `θ` as `τ → 0`;
3. this condition is strictly weaker than that of [CCPW26], Theorem 3, which some valid instance
   satisfies: a regular repeated potential game with a pure equilibrium;
4. in the repeated Prisoners' dilemma of [CCPW26], Appendix B, with recall `1` and any gain `g > 0`,
   for every `δ ∈ (g / (1 + g), 1)` the Nash-reversion profile, which keeps playing `CC` after `CC`,
   is a regular pure equilibrium and attracts (SBRD) for small `τ`, while the game is not
   regular. -/
def Stmt_pureEquilibriaSbrdStable : Prop :=
  (LoopGT.Witness family (fun _ => True) ∧
    LoopGT.Holds family (fun _ => True) (fun G => ∀ θ : G.StrategyProfile, G.IsPure θ →
      (G.IsRegularEquilibrium θ ↔ IsStrictPure G θ))) ∧
  (LoopGT.Witness family HasRegularPure ∧
    LoopGT.Holds family HasRegularPure (fun G => ∀ θ : G.StrategyProfile,
      G.IsRegularEquilibrium θ → G.IsPure θ → AttractsNear G θ)) ∧
  (LoopGT.Witness family IsRegularPotentialWithPure ∧
    LoopGT.StrictlyWeaker family HasRegularPure IsRegularPotentialWithPure) ∧
  ∀ g δ : ℝ, 0 < g → g / (1 + g) < δ → δ < 1 →
    (prisonersDilemma g δ 1).IsRegularEquilibrium
        ((prisonersDilemma g δ 1).nashReversion pdCooperate pdDefect) ∧
      (prisonersDilemma g δ 1).IsPure
        ((prisonersDilemma g δ 1).nashReversion pdCooperate pdDefect) ∧
      AttractsNear (prisonersDilemma g δ 1)
        ((prisonersDilemma g δ 1).nashReversion pdCooperate pdDefect) ∧
      ¬ (prisonersDilemma g δ 1).IsRegularGame

end LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable
