module

public import Mathlib
public import LoopGT.Core

/-!
# Domain `algorithmic_collusion`: Setup

Definitions only: the repeated game with bounded recall and the learning model of Sections 3 to 5
of

  Á. Cartea, P. Chang, J. Penalva and H. Waldon, *Algorithmic collusion and a folk theorem from
  learning with bounded rationality*, Games and Economic Behavior 157 (2026) 1–21,
  https://doi.org/10.1016/j.geb.2025.11.012 (cited below as [CCPW26]),

with its Definitions 2 to 6, the payoff sets of Section 5.1, the condition NEU of its footnote 17,
and the Prisoners' dilemma of its Appendix B.

The model. `I ≥ 2` players play an infinitely repeated stage game with perfect monitoring. Every
player has the same finite set of actions ([CCPW26], Section 3.1: "we assume that `A^i = A^j`")
and a payoff `u^i : A → ℝ` on the action profiles `A = A^1 × ... × A^I`; the future is discounted
by a common `δ ∈ [0, 1)`. With recall `m`, the state of the game is the list of the last `m`
action profiles, `S = A^m`, and it moves as a sliding window. A stationary `m`-recall strategy of
player `i` is a mixed action `θ^i_s ∈ Δ(A^i)` for every state `s`; players randomise
independently.

Solution concept ([CCPW26], Definition 3): an `m`-recall (`ε`-)subgame perfect equilibrium of
the game `G^∞_m(τ)`, in which every player's payoff is perturbed by the entropy `C^i(τ; ·)`: in
every state no player gains (more than `ε`) by switching to another stationary `m`-recall
strategy, mixed or pure, while the others keep theirs. It is a notion of complete information
about the game; deviations range over stationary `m`-recall strategies only, as in the source.
The unperturbed game is `τ = 0`.

The learning model, state-dependent smooth fictitious play (Section 3.3), is uncoupled: player
`i` uses her own payoff `u^i` and the common belief `θ`, the empirical frequency of play (6),
never the payoffs of the others. Its belief update (9) and learning rate (10) are defined below on
a path of play; the probability measure on infinite paths and the limit statements of Theorems 1
to 5 are not (`domains/algorithmic_collusion/setup_review.md`).

The continuation payoff is defined by its closed form (A.15), which the source also uses to extend
it beyond the simplex (Appendix A.2); its definition (3) as a discounted sum is the target
`Stmt_continuationSeries`.

Indexing. Players are `Fin I` and actions `Fin n`, both numbered from `0`, where the source
numbers players `1, ..., I`. A state `s : Fin m → A` lists the profiles oldest first:
`s 0 = a_{n-m}`, ..., `s (m-1) = a_{n-1}`, as in [CCPW26], Section 3.1, "Illustration". A path of
play starts in a given state at its period `0`: period `k` of a path is period `n₀ + k` of the
source's repeated game, for the period `n₀ ≥ m` in which the path starts.

Degenerate instances that `Instance.Valid` excludes, because the model of [CCPW26] does not have
them (`domains/algorithmic_collusion/setup_review.md`):

* fewer than two players: "played by `I ≥ 2` players";
* a player without actions: `A^i` is a nonempty finite set of actions, since a mixed action
  `θ^i_s ∈ Δ(A^i)` exists in every state;
* a discount factor outside `[0, 1)`: "`δ ∈ [0, 1)` is the common parameter".

DRAFT until the review in `domains/algorithmic_collusion/setup_review.md` is complete. After the
review this file is sealed or listed in `FROZEN`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion

open Matrix

/-! ## Instances -/

/-- An instance of [CCPW26], Section 3.1: the stage game, the common discount factor and the
common length of recall. It is the repeated game `G^∞_m` without the perturbation `τ`, which is
an argument of every perturbed quantity below. -/
structure Instance where
  /-- The number `I` of players. -/
  numPlayers : ℕ
  /-- The number of actions `|A^i|`, the same for every player. -/
  numActions : ℕ
  /-- `payoff i a` is the stage payoff `u^i(a)` of player `i` at the action profile `a`. -/
  payoff : Fin numPlayers → (Fin numPlayers → Fin numActions) → ℝ
  /-- The common discount factor `δ`. -/
  discount : ℝ
  /-- The length `m` of recall. -/
  recallLength : ℕ

namespace Instance

/-- The standing assumptions of [CCPW26], Section 3.1. -/
structure Valid (G : Instance) : Prop where
  /-- "`I ≥ 2` players". -/
  two_le_numPlayers : 2 ≤ G.numPlayers
  /-- Every player has at least one action. -/
  numActions_pos : 0 < G.numActions
  /-- `δ ≥ 0`. -/
  discount_nonneg : 0 ≤ G.discount
  /-- `δ < 1`. -/
  discount_lt_one : G.discount < 1

/-- The players `0, ..., I - 1`. -/
abbrev Player (G : Instance) : Type := Fin G.numPlayers

/-- The actions of one player, `A^i`, the same set for all. -/
abbrev Action (G : Instance) : Type := Fin G.numActions

/-- An action profile `a = (a^1, ..., a^I) ∈ A`. -/
abbrev Profile (G : Instance) : Type := G.Player → G.Action

/-- A state `s ∈ S = A^m`: the last `m` action profiles, oldest first ([CCPW26], Section 3.1).
With `m = 0` there is exactly one state, the empty history. -/
abbrev State (G : Instance) : Type := Fin G.recallLength → G.Profile

/-- The state after the profile `a` is played in the state `s`: the oldest profile is dropped and
`a` is appended ([CCPW26], Section 3.1, "Illustration"):
`(a_{n-m}, ..., a_{n-1})` becomes `(a_{n-m+1}, ..., a_{n-1}, a_n)`. -/
def next (G : Instance) (s : G.State) (a : G.Profile) : G.State :=
  fun k => if h : k.val + 1 < G.recallLength then s ⟨k.val + 1, h⟩ else a

/-- The transition function `p(s' | s, a)` ([CCPW26], Section 3.1): `1` if `s'` is the state
after `a` is played in `s`, and `0` otherwise. -/
def transition (G : Instance) (s : G.State) (a : G.Profile) (s' : G.State) : ℝ :=
  if s' = G.next s a then 1 else 0

/-! ## Strategies -/

/-- `y ∈ Δ(A^i)`: a mixed action, a probability vector on the actions. -/
def IsMixed (G : Instance) (y : G.Action → ℝ) : Prop :=
  (∀ a, 0 ≤ y a) ∧ ∑ a, y a = 1

/-- `y ∈ int(Δ(A^i))`: a mixed action that gives every action a positive probability. -/
def IsInteriorMixed (G : Instance) (y : G.Action → ℝ) : Prop :=
  (∀ a, 0 < y a) ∧ ∑ a, y a = 1

/-- A stationary `m`-recall strategy of one player, `θ^i = (θ^i_{a|s})`: `σ s a` is the
probability `θ^i(a | s)` that she plays `a` in the state `s` ([CCPW26], Section 3.1). As a
function it may take any real values; `IsStrategy` says that it is a strategy. -/
abbrev Strategy (G : Instance) : Type := G.State → G.Action → ℝ

/-- A stationary `m`-recall strategy profile `θ = (θ^i)_i`: `θ i s a` is `θ^i(a | s)`. Also the
type of a belief, of the vector field (SBRD) and of the map `M` of (25), whose domain `G_ε`
extends `G` beyond the simplex. -/
abbrev StrategyProfile (G : Instance) : Type := G.Player → G.Strategy

/-- `σ ∈ Δ(A^i)^{|S|}`: a mixed action in every state. -/
def IsStrategy (G : Instance) (σ : G.Strategy) : Prop :=
  ∀ s, G.IsMixed (σ s)

/-- `θ ∈ G = Δ(A^i)^{I × |S|}` ([CCPW26], Section 3.1). -/
def IsStrategyProfile (G : Instance) (θ : G.StrategyProfile) : Prop :=
  ∀ i, G.IsStrategy (θ i)

/-- `θ ∈ G_int = int(Δ(A^i))^{I × |S|}` (Appendix A): every action has positive probability in
every state. -/
def IsInteriorProfile (G : Instance) (θ : G.StrategyProfile) : Prop :=
  ∀ i s, G.IsInteriorMixed (θ i s)

/-- `θ` is a pure strategy profile ([CCPW26], Definition 6): a strategy profile all of whose
probabilities are `0` or `1`. -/
def IsPure (G : Instance) (θ : G.StrategyProfile) : Prop :=
  G.IsStrategyProfile θ ∧ ∀ i s a, θ i s a = 0 ∨ θ i s a = 1

/-! ## Payoffs and values -/

/-- `∏_j θ^j(a^j | s)`: the probability of the profile `a` in the state `s` when the players
randomise independently according to `θ`. -/
def profileProb (G : Instance) (θ : G.StrategyProfile) (s : G.State) (a : G.Profile) : ℝ :=
  ∏ j, θ j s (a j)

/-- The expected stage payoff `u^i(θ_s) = ∑_a ∏_j θ^j(a^j | s) u^i(a)` ([CCPW26], (1)). -/
def expectedPayoff (G : Instance) (θ : G.StrategyProfile) (i : G.Player) (s : G.State) : ℝ :=
  ∑ a, G.profileProb θ s a * G.payoff i a

/-- The entropy perturbation `C^i(τ; y) = τ ∑_a y_a ln y_a` ([CCPW26], (2)). Lean's `Real.log 0 =
0` gives the convention `0 ln 0 = 0`. -/
def entropyCost (G : Instance) (τ : ℝ) (y : G.Action → ℝ) : ℝ :=
  τ * ∑ a, y a * Real.log (y a)

/-- The perturbed one-stage payoff `ũ^i(θ_s) = u^i(θ_s) - C^i(τ; θ^i_s)` ([CCPW26], (1)). -/
def perturbedPayoff (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player)
    (s : G.State) : ℝ :=
  G.expectedPayoff θ i s - G.entropyCost τ (θ i s)

/-- The transition matrix `P_θ(s' | s) = ∑_a p(s' | s, a) ∏_j θ^j(a^j | s)` of the states when
everyone plays `θ` ([CCPW26], (4)); the row is the current state. -/
def transitionMatrix (G : Instance) (θ : G.StrategyProfile) : Matrix G.State G.State ℝ :=
  fun s s' => ∑ a, G.transition s a s' * G.profileProb θ s a

/-- The continuation payoff `V^i_s(τ; θ)` of player `i` in the state `s` of the perturbed game
`G^∞_m(τ)` ([CCPW26], (3)), by its closed form (A.15):
`V^i(τ; θ) = (Id - δ P_θ)^{-1} [u^i(θ) - C^i(τ; θ^i)]`, a vector over the states.

On strategy profiles `Id - δ P_θ` is invertible and this is the discounted sum (3)
(`Stmt_continuationSeries`). Off the simplex the formula is the extension that [CCPW26] uses in
Appendix A.2 for the map `M` of (25); where the matrix is singular, Lean's inverse is `0`. -/
def continuationValue (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player) :
    G.State → ℝ :=
  (1 - G.discount • G.transitionMatrix θ)⁻¹ *ᵥ fun s => G.perturbedPayoff τ θ i s

/-- The normalized continuation payoff `(1 - δ) V^i_s(τ; θ)`, the average payoff of player `i`
in the continuation game from the state `s` ([CCPW26], Section 5.1). -/
def normalizedValue (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player)
    (s : G.State) : ℝ :=
  (1 - G.discount) * G.continuationValue τ θ i s

/-- The probability of the profile `b` in the state `s` when player `i` plays `a` for sure and
every other player `j` plays `θ^j_s`: `∏_{j ≠ i} θ^j(b^j | s)` if `b^i = a`, and `0` otherwise. -/
def deviationProb (G : Instance) (θ : G.StrategyProfile) (i : G.Player) (s : G.State)
    (a : G.Action) (b : G.Profile) : ℝ :=
  if b i = a then ∏ j ∈ Finset.univ.erase i, θ j s (b j) else 0

/-- The action value `V^i_{a|s}(τ; θ)` of the action `a` in the state `s` for player `i`
([CCPW26], (5)), in the form (A.4):
`u^i(a, θ^{-i}_s) - C^i(τ; θ^i_s) + δ ∑_{s'} p_a(s' | s, θ^{-i}_s) V^i_{s'}(τ; θ)`.
Player `i` plays `a` once, in `s`, and everyone follows `θ` afterwards. The perturbation of the
first period is that of `θ^i_s`, as in (A.3) and (A.4). -/
def actionValue (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player) (s : G.State)
    (a : G.Action) : ℝ :=
  ∑ b, G.deviationProb θ i s a b *
      (G.payoff i b + G.discount * ∑ s', G.transition s b s' * G.continuationValue τ θ i s') -
    G.entropyCost τ (θ i s)

/-! ## Equilibrium -/

/-- `θ` is an `m`-recall `ε`-subgame perfect equilibrium of the perturbed game `G^∞_m(τ)`
([CCPW26], Definition 3): a strategy profile such that
`V^i_s(τ; θ^{i'}, θ^{-i}) - V^i_s(τ; θ^i, θ^{-i}) ≤ ε` for every player `i`, every stationary
`m`-recall strategy `θ^{i'}` of hers and every state `s`. The profile `(θ^{i'}, θ^{-i})` is
`Function.update θ i σ`. -/
def IsEpsSPE (G : Instance) (τ ε : ℝ) (θ : G.StrategyProfile) : Prop :=
  G.IsStrategyProfile θ ∧
    ∀ (i : G.Player) (σ : G.Strategy), G.IsStrategy σ → ∀ s,
      G.continuationValue τ (Function.update θ i σ) i s - G.continuationValue τ θ i s ≤ ε

/-- `θ` is an `m`-recall subgame perfect equilibrium of `G^∞_m(τ)` ([CCPW26], Definition 3): the
case `ε = 0`. The unperturbed game is `τ = 0`. -/
def IsSPE (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) : Prop :=
  G.IsEpsSPE τ 0 θ

/-- `θ` is a pure equilibrium ([CCPW26], Definition 6): an `m`-recall subgame perfect
equilibrium of the unperturbed game `G^∞_m(0)` that is a pure strategy profile. -/
def IsPureEquilibrium (G : Instance) (θ : G.StrategyProfile) : Prop :=
  G.IsSPE 0 θ ∧ G.IsPure θ

/-- The map `M` of [CCPW26], (25), for the reference actions `ref i s = a^i_s`:
`M^i_{a|s}(θ) = ∑_{a'} θ^i_{a'|s} - 1` if `a = a^i_s`, and
`θ^i_{a|s} (V^i_{a|s}(0; θ) - V^i_{a^i_s|s}(0; θ))` otherwise. It is defined for every array `θ`,
through the closed form of `continuationValue`. -/
def regularityMap (G : Instance) (ref : G.Player → G.State → G.Action) (θ : G.StrategyProfile) :
    G.StrategyProfile :=
  fun i s a =>
    if a = ref i s then ∑ a', θ i s a' - 1
    else θ i s a * (G.actionValue 0 θ i s a - G.actionValue 0 θ i s (ref i s))

/-- `θ` is a regular equilibrium ([CCPW26], Definition 4): an `m`-recall subgame perfect
equilibrium of the unperturbed game such that, for some reference actions `a^i_s` with
`θ^i_{a^i_s|s} > 0`, the Jacobian of `M` at `θ` has full rank. `M` maps the space of arrays
`θ` to itself, so full rank is an injective derivative. -/
def IsRegularEquilibrium (G : Instance) (θ : G.StrategyProfile) : Prop :=
  G.IsSPE 0 θ ∧
    ∃ ref : G.Player → G.State → G.Action, (∀ i s, 0 < θ i s (ref i s)) ∧
      DifferentiableAt ℝ (G.regularityMap ref) θ ∧
        Function.Injective (fderiv ℝ (G.regularityMap ref) θ)

/-- The game `G^∞_m(0)` is regular ([CCPW26], Definition 5): every `m`-recall subgame perfect
equilibrium of it is regular. -/
def IsRegularGame (G : Instance) : Prop :=
  ∀ θ, G.IsSPE 0 θ → G.IsRegularEquilibrium θ

/-! ## Potential games -/

/-- The stage game is an exact potential game (Monderer and Shapley, 1996, which [CCPW26] cites
for its "repeated potential game"): some `φ : A → ℝ` has
`u^i(b, a^{-i}) - u^i(a) = φ(b, a^{-i}) - φ(a)` for every player `i`, profile `a` and action
`b`. A repeated potential game is an instance whose stage game is one. -/
def IsPotentialGame (G : Instance) : Prop :=
  ∃ φ : G.Profile → ℝ, ∀ (i : G.Player) (a : G.Profile) (b : G.Action),
    G.payoff i (Function.update a i b) - G.payoff i a = φ (Function.update a i b) - φ a

/-- The game `G^∞_m(0)` is a Markov potential game ([CCPW26], Definition 2): some potential
`Φ_s(θ)`, for every state `s`, has
`Φ_s(θ^i, θ^{-i}) - Φ_s(θ^{i'}, θ^{-i}) = V^i_s(0; θ^i, θ^{-i}) - V^i_s(0; θ^{i'}, θ^{-i})` for
every player `i`, every strategy profile `θ` and every strategy `θ^{i'}` of hers. -/
def IsMarkovPotential (G : Instance) : Prop :=
  ∃ Φ : G.State → G.StrategyProfile → ℝ,
    ∀ (i : G.Player) (θ : G.StrategyProfile) (σ : G.Strategy) (s : G.State),
      G.IsStrategyProfile θ → G.IsStrategy σ →
        Φ s θ - Φ s (Function.update θ i σ) =
          G.continuationValue 0 θ i s - G.continuationValue 0 (Function.update θ i σ) i s

/-! ## Smoothed best response and its dynamics -/

/-- The objective `J^i_s(y, θ; τ) = y · V^i_{·|s}(τ; θ) - C^i(τ; y)` of the smoothed best
response ([CCPW26], (7)). -/
def smoothedObjective (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) (i : G.Player)
    (s : G.State) (y : G.Action → ℝ) : ℝ :=
  ∑ a, y a * G.actionValue τ θ i s a - G.entropyCost τ y

/-- The smoothed best response `B̃(τ; θ)` in its logit form ([CCPW26], (8)):
`B̃^i_{a|s}(τ; θ) = exp(V^i_{a|s}(τ; θ) / τ) / ∑_{a'} exp(V^i_{a'|s}(τ; θ) / τ)`.
(7) defines it as the maximiser of `J^i_s` on `int(Δ(A^i))`; that the two agree for `τ > 0` is
the target `Stmt_smoothedBestResponse`. -/
def smoothedBestResponse (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) : G.StrategyProfile :=
  fun i s a =>
    Real.exp (G.actionValue τ θ i s a / τ) / ∑ a', Real.exp (G.actionValue τ θ i s a' / τ)

/-- `Γ` is a stationary distribution of the transition matrix `P` on the states: a probability
vector with `Γ P = Γ`. The long-run frequency `Γ_{B̃(τ; θ)}` of (13) is the stationary
distribution of `P_{B̃(τ; θ)}` (12), which is unique for `τ > 0`
(`Stmt_stationaryUnique`). -/
def IsStationaryDist (G : Instance) (P : Matrix G.State G.State ℝ) (Γ : G.State → ℝ) : Prop :=
  (∀ s, 0 ≤ Γ s) ∧ ∑ s, Γ s = 1 ∧ Γ ᵥ* P = Γ

/-- The right-hand side of (SBRD) ([CCPW26], Section 3.4) for the state frequencies `Γ`:
`Γ(s) (B̃^i_{a|s}(τ; θ) - θ^i_{a|s})`. -/
def sbrdField (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) (Γ : G.State → ℝ) :
    G.StrategyProfile :=
  fun i s a => Γ s * (G.smoothedBestResponse τ θ i s a - θ i s a)

/-- `θ` is a rest point of (SBRD) ([CCPW26], Sections 3.4 and 4.2): a strategy profile at which
the right-hand side of (SBRD) vanishes, with `Γ` the stationary distribution of
`P_{B̃(τ; θ)}`. -/
def IsRestPoint (G : Instance) (τ : ℝ) (θ : G.StrategyProfile) : Prop :=
  G.IsStrategyProfile θ ∧
    ∀ Γ, G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) Γ →
      G.sbrdField τ θ Γ = 0

/-! ## State-dependent smooth fictitious play -/

/-- The states of a path of play that starts in the state `s₀` and on which the profile
`acts k` is played at period `k`: `s_0 = s₀` and `s_{k+1} = next(s_k, a_k)`. -/
def pathState (G : Instance) (s₀ : G.State) (acts : ℕ → G.Profile) : ℕ → G.State
  | 0 => s₀
  | k + 1 => G.next (G.pathState s₀ acts k) (acts k)

/-- `s♯_n = ∑_{k=0}^{n-1} 1{s_k = s}`, the number of periods before `n` in which the state was
`s` ([CCPW26], after (6)). -/
def visitCount (G : Instance) (s₀ : G.State) (acts : ℕ → G.Profile) (n : ℕ) (s : G.State) : ℕ :=
  ((Finset.range n).filter fun k => G.pathState s₀ acts k = s).card

/-- The empirical frequency (6), the common belief at period `n` ([CCPW26], Section 3.3):
`θ^i_n(a | s) = (1 / s♯_n) ∑_{k=0}^{n-1} 1{s_k = s} 1{a^i_k = a}`. Before the state `s` is
visited it is `0`, by Lean's `x / 0 = 0`; the source assumes every state visited
(footnote 7). -/
def empiricalBelief (G : Instance) (s₀ : G.State) (acts : ℕ → G.Profile) (n : ℕ) :
    G.StrategyProfile :=
  fun i s a =>
    (((Finset.range n).filter fun k => G.pathState s₀ acts k = s ∧ acts k i = a).card : ℝ) /
      (G.visitCount s₀ acts n s : ℝ)

/-- The learning rate (10) of the state `s` in the update from period `n` to `n + 1`:
`γ^s_{n+1} = 1{s_n = s} / (s♯_n + 1{s_n = s})`. -/
def learningRate (G : Instance) (s₀ : G.State) (acts : ℕ → G.Profile) (n : ℕ) (s : G.State) :
    ℝ :=
  (if G.pathState s₀ acts n = s then 1 else 0) /
    ((G.visitCount s₀ acts n s : ℝ) + if G.pathState s₀ acts n = s then 1 else 0)

/-- The probability that the profile `a` is played at period `n` of state-dependent smooth
fictitious play, given the path so far ([CCPW26], Section 3.3): every player samples her action
independently from `B̃^i_{s_n}(τ; θ_n)`, the smoothed best response to the belief `θ_n` of (6) in
the current state `s_n`. -/
def sfpStepProb (G : Instance) (τ : ℝ) (s₀ : G.State) (acts : ℕ → G.Profile) (n : ℕ)
    (a : G.Profile) : ℝ :=
  G.profileProb (G.smoothedBestResponse τ (G.empiricalBelief s₀ acts n)) (G.pathState s₀ acts n) a

/-! ## Payoff sets of the folk theorem -/

/-- Pure stage Nash equilibrium: no player gains by changing her own action. -/
def IsStageNash (G : Instance) (e : G.Profile) : Prop :=
  ∀ (i : G.Player) (b : G.Action), G.payoff i (Function.update e i b) ≤ G.payoff i e

/-- The payoff profile `v_a = (u^1(a), ..., u^I(a))` of the action profile `a`. -/
def payoffVector (G : Instance) (a : G.Profile) : G.Player → ℝ :=
  fun i => G.payoff i a

/-- `V^a`, the stage payoffs of the pure action profiles ([CCPW26], Section 5.1). -/
def purePayoffs (G : Instance) : Set (G.Player → ℝ) :=
  Set.range G.payoffVector

/-- `V^e`, the payoffs of the pure stage Nash equilibria ([CCPW26], Section 5.1). -/
def pureNashPayoffs (G : Instance) : Set (G.Player → ℝ) :=
  G.payoffVector '' {e | G.IsStageNash e}

/-- `V = co(V^a)`, the feasible payoffs ([CCPW26], Section 5.1). -/
def feasiblePayoffs (G : Instance) : Set (G.Player → ℝ) :=
  convexHull ℝ G.purePayoffs

/-- The pure-action minmax payoff `v̲^i = min_{a^{-i}} max_{a^i} u^i(a^i, a^{-i})`
([CCPW26], Section 5.1). The minimum runs over whole profiles `a`, whose own action is replaced:
only `a^{-i}` matters. -/
def pureMinmax (G : Instance) (i : G.Player) : ℝ :=
  ⨅ a : G.Profile, ⨆ b : G.Action, G.payoff i (Function.update a i b)

/-- `V^† = {v ∈ co(V^a) : v^i ≥ v̲^i for all i}`, the feasible and individually rational payoff
profiles ([CCPW26], Section 5.1), with the weak inequality of the source. -/
def feasibleRationalPayoffs (G : Instance) : Set (G.Player → ℝ) :=
  {v | v ∈ G.feasiblePayoffs ∧ ∀ i, G.pureMinmax i ≤ v i}

/-- `v` Pareto dominates `w`: every player gets at least as much, and some player more. The
source does not define the term (Section 5.1); this is the usual weak form. -/
def ParetoDominates (G : Instance) (v w : G.Player → ℝ) : Prop :=
  (∀ i, w i ≤ v i) ∧ ∃ i, w i < v i

/-- The nonequivalent utilities condition NEU ([CCPW26], footnote 17, after Abreu, Dutta and
Smith, 1994), read literally: for no two players `i ≠ j` are there constants `c, d > 0` with
`u^i(a) = c + d u^j(a)` for every profile `a`. -/
def NEU (G : Instance) : Prop :=
  ∀ i j : G.Player, i ≠ j →
    ¬ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ a, G.payoff i a = c + d * G.payoff j a

/-- The one-recall Nash-reversion strategy profile for the profile `a` and the stage
equilibrium `e` ([CCPW26], Section 5.1): every player `i` plays `a^i` if the state is `a` and
`e^i` otherwise. The source defines it for `m = 1`, where the state is one profile; here the
state "is `a`" when every profile it lists is `a`. -/
def nashReversion (G : Instance) (a e : G.Profile) : G.StrategyProfile :=
  fun i s b =>
    if ∀ k, s k = a then (if b = a i then 1 else 0) else (if b = e i then 1 else 0)

end Instance

/-! ## The Prisoners' dilemma of Appendix B -/

/-- The stage payoff of a player of the Prisoners' dilemma of [CCPW26], Appendix B, who plays
`x` while the other plays `y`, with action `0` for `C` and `1` for `D`:
`u(C, C) = 1`, `u(C, D) = -g`, `u(D, C) = 1 + g`, `u(D, D) = 0`. -/
def pdStagePayoff (g : ℝ) (x y : Fin 2) : ℝ :=
  ![![1, -g], ![1 + g, 0]] x y

/-- The repeated Prisoners' dilemma of [CCPW26], Appendix B, with gain `g`, discount factor `δ`
and recall `m`: two players, actions `C = 0` and `D = 1`; player `0` is the row player. -/
def prisonersDilemma (g δ : ℝ) (m : ℕ) : Instance where
  numPlayers := 2
  numActions := 2
  payoff := fun i a => if i = 0 then pdStagePayoff g (a 0) (a 1) else pdStagePayoff g (a 1) (a 0)
  discount := δ
  recallLength := m

/-- The profile `CC` of the Prisoners' dilemma: both players cooperate. -/
def pdCooperate : Fin 2 → Fin 2 :=
  fun _ => 0

/-- The profile `DD` of the Prisoners' dilemma: both players defect. -/
def pdDefect : Fin 2 → Fin 2 :=
  fun _ => 1

/-! ## The family -/

/-- The domain as a `LoopGT.Family`: the instances of [CCPW26], Section 3.1, under its standing
assumptions. -/
def family : LoopGT.Family where
  Inst := Instance
  valid := Instance.Valid

end LoopGT.AlgorithmicCollusion
