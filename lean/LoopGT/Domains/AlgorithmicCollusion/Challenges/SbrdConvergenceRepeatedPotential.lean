module

public import LoopGT.Domains.AlgorithmicCollusion.Setup

/-!
# Challenge `sbrd_convergence_repeated_potential`

The question (`domains/algorithmic_collusion/questions.json`, Q33): does the state-dependent
smoothed best response dynamics (SBRD) converge in repeated potential games with recall? For
every valid instance whose stage game is an exact potential game, with recall `m ≥ 1`, and for
every perturbation `τ > 0`: does every solution of (SBRD) in the set `G` of strategy profiles
converge to the set of rest points of (SBRD)? A proof answers yes; one instance, one `τ > 0` and
one solution that does not converge to the rest points, such as a periodic orbit, answer no.

It is a yes-or-no question about all these instances at once, so the challenge is a conjecture:
a solution proves `stmt`, the answer yes, or `¬ stmt`, the answer no. It has no baseline.

## Source

[CCPW26] Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic collusion and a folk theorem
from learning with bounded rationality*, Games and Economic Behavior 157 (2026) 1–21,
https://doi.org/10.1016/j.geb.2025.11.012, the source of the sealed Setup:

* (12), (13) and (SBRD), Section 3.4:
  `θ̇^i_s(t) = Γ_{B̃(τ; θ(t))}(s) (B̃^i_s(τ; θ(t)) - θ^i_s(t))` for every player `i` and state `s`,
  where `Γ_{B̃(τ; θ)}` is the stationary distribution of the chain (12) of the states under the
  smoothed best response `B̃(τ; θ)` to the current point `θ`;
* Proposition 1: in a Markov potential game (Definition 2) with `τ > 0`, the perturbed potential
  is a strict Lyapunov function of (SBRD);
* Lemma 1: "A repeated potential game with bounded recall strategies is a Markov potential game";
  Lemma 2: the perturbed game of a Markov potential game is one;
* Theorem 2: "In a repeated potential game, [...] play from (SFP) converges to a connected subset of
  ε-subgame perfect equilibria", proved from Proposition 1 through the rest points of (SBRD).

The source does not pose the question. It asserts the answer yes for `m ≥ 1` through Lemmas 1 and
2 and Proposition 1, and `domains/algorithmic_collusion/findings.md` records that Lemma 1 fails
for the Prisoners' dilemma of Appendix B (exact arithmetic) and Lemma 2 on numerical evidence. For
`m = 0`, where `|S| = 1` and `Γ ≡ 1`, (SBRD) is the smoothed best response dynamics without states
(Section 3.4), which the question leaves out.

## The statement

`stmt` is built from the Setup alone, through named parts, so that the calibration can state facts
about each:

* `instanceClass`: valid instances whose stage game is an exact potential game
  (`Instance.IsPotentialGame`) with recall `m ≥ 1`;
* `perturbations`: the values `τ > 0`;
* `IsSbrdVelocity`: the right-hand side of (SBRD) at a point, with the weight `Γ` a stationary
  distribution of `P_{B̃(τ; θ)}`, the transition matrix (12) of the smoothed best response to that
  point, as in (13). For `τ > 0` and `θ ∈ G` it exists and is unique (the Setup's target
  `Stmt_stationaryUnique`), so the existential picks that one;
* `IsSbrdSolution`: a forward solution of (SBRD) in `G`, a curve `θ : ℝ → StrategyProfile` that lies
  in `G` at every time `t ≥ 0` and has there the derivative that `IsSbrdVelocity` gives, one-sided
  at `t = 0`. Its values before time `0` play no role. The source's solutions `θ̄(h; θ₀)`,
  `h ≥ 0` (Definition 1, Theorem 1), start in `G` and stay in it, since `B̃(τ; θ)` lies in the
  interior of the simplex for `τ > 0`; asking for `θ(t) ∈ G` for all `t ≥ 0` therefore loses none
  of them, and it keeps out arrays off the simplex, where the closed form of `continuationValue`
  may use Lean's inverse `0` of a singular matrix;
* `ConvergesToRestPoints`: for every `ε > 0` the curve is, from some time on, within distance `ε` of
  some rest point (`Instance.IsRestPoint`). For a nonempty set of rest points this is
  "the distance to the set tends to `0`"; unlike `Metric.infDist` to an empty set, it fails when
  there is no rest point. It asks for no limit of `θ(t)`: Theorem 2 claims convergence to a
  connected set of rest points, not to one. The distance is the supremum distance of Mathlib on the
  array `θ`; all norms on it are equivalent.

`stmt` is `Witness` of `instanceClass`, which is true and only keeps the `Holds` part from being
vacuous (`AGENTS.md`, rule 2), and `Holds`: in every valid instance of `instanceClass`, for every
`τ ∈ perturbations`, every solution of (SBRD) converges to the rest points. `¬ stmt` says that
some valid instance of `instanceClass`, some `τ > 0` and some solution do not.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential

open LoopGT.AlgorithmicCollusion

/-- The instances of the question: the stage game is an exact potential game ([CCPW26], Theorem 2,
"a repeated potential game"; `Instance.IsPotentialGame`), and the recall is `m ≥ 1`. `stmt` passes
it to both `Witness` and `Holds`, which add the standing assumptions `Instance.Valid`. -/
def instanceClass : LoopGT.Condition family :=
  fun G => G.IsPotentialGame ∧ 1 ≤ G.recallLength

/-- The perturbations of the question, `τ > 0` ([CCPW26], Proposition 1 and Theorem 1; (8) divides
by `τ`). -/
def perturbations : Set ℝ :=
  Set.Ioi 0

/-- `v` is the right-hand side of (SBRD) ([CCPW26], Section 3.4) at the point `θ`:
`v^i_{a|s} = Γ(s) (B̃^i_{a|s}(τ; θ) - θ^i_{a|s})`, where `Γ` is a stationary distribution of the
transition matrix `P_{B̃(τ; θ)}` (12) of the states when every player plays the smoothed best
response to `θ`, the long-run frequency `Γ_{B̃(τ; θ)}` of (13). -/
def IsSbrdVelocity (G : Instance) (τ : ℝ) (θ v : G.StrategyProfile) : Prop :=
  ∃ Γ : G.State → ℝ,
    G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) Γ ∧
      v = G.sbrdField τ θ Γ

/-- `θ` is a forward solution of (SBRD) in the set of strategy profiles: at every time `t ≥ 0`,
`θ(t) ∈ G` and the curve has at `t`, within `[0, ∞)`, the derivative that (SBRD) gives at `θ(t)`.
At `t > 0` this is the two-sided derivative; at `t = 0` it is the right derivative. -/
def IsSbrdSolution (G : Instance) (τ : ℝ) (θ : ℝ → G.StrategyProfile) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    G.IsStrategyProfile (θ t) ∧
      ∃ v : G.StrategyProfile, IsSbrdVelocity G τ (θ t) v ∧ HasDerivWithinAt θ v (Set.Ici 0) t

/-- The curve `θ` converges to the set of rest points of (SBRD): for every `ε > 0`, from some time
`T` on, `θ(t)` is within distance `ε` of a rest point. It requires no limit of `θ(t)`, and it fails
when there is no rest point. -/
def ConvergesToRestPoints (G : Instance) (τ : ℝ) (θ : ℝ → G.StrategyProfile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
    ∃ p : G.StrategyProfile, G.IsRestPoint τ p ∧ dist (θ t) p < ε

/-- (SBRD) converges at `τ` in the instance `G`: every forward solution of (SBRD) in `G` converges to
the set of rest points. -/
def SbrdConverges (G : Instance) (τ : ℝ) : Prop :=
  ∀ θ : ℝ → G.StrategyProfile, IsSbrdSolution G τ θ → ConvergesToRestPoints G τ θ

/-- The conjecture: in every repeated exact potential game with recall `m ≥ 1`, for every `τ > 0`,
every solution of (SBRD) in the set of strategy profiles converges to the set of its rest points.
Some valid instance is in `instanceClass`; and in every one that is, (SBRD) converges at every
`τ ∈ perturbations`. -/
def stmt : Prop :=
  LoopGT.Witness family instanceClass ∧
    LoopGT.Holds family instanceClass (fun G => ∀ τ ∈ perturbations, SbrdConverges G τ)

end LoopGT.AlgorithmicCollusion.Challenges.SbrdConvergenceRepeatedPotential
