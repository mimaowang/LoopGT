module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.SbrdConvergenceRepeatedPotentialRefutation
public import LoopGT.Domains.AlgorithmicCollusion.Claims.SbrdConvergenceRepeatedPotentialRefutation.Dynamics
public import LoopGT.Domains.AlgorithmicCollusion.Claims.SbrdConvergenceRepeatedPotentialRefutation.Reduction

/-!
# Solution `sbrd_convergence_repeated_potential_refutation`: proof

The counterexample is `game` (`Reduction`): three players, two actions, recall `1`, `δ = 1/2`,
`τ = 1/2`, and the payoff `log 3` if all agree plus `8 - log 3` if the two others agree. On an
invariant plane (SBRD) is the field `F` (`Planar`), which has an orbit with a cluster point that is
no rest point (`Dynamics`). The smoothed best response is continuous, so the set of rest points is
closed, and the orbit does not converge to it.
-/

@[expose] public section

namespace LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation

open LoopGT.AlgorithmicCollusion Instance Matrix Filter Topology
open Challenges.SbrdConvergenceRepeatedPotential

/-! ## Continuity of the smoothed best response -/

theorem continuous_profileProb (s : game.State) (a : game.Profile) :
    Continuous fun θ : game.StrategyProfile => game.profileProb θ s a := by
  unfold Instance.profileProb
  fun_prop

theorem continuous_entropyCost (τ : ℝ) (i : game.Player) (s : game.State) :
    Continuous fun θ : game.StrategyProfile => game.entropyCost τ (θ i s) := by
  unfold Instance.entropyCost
  refine continuous_const.mul (continuous_finsetSum _ fun a _ => ?_)
  exact Real.continuous_mul_log.comp (by fun_prop : Continuous fun θ : game.StrategyProfile =>
    θ i s a)

theorem continuous_perturbedPayoff (τ : ℝ) (i : game.Player) (s : game.State) :
    Continuous fun θ : game.StrategyProfile => game.perturbedPayoff τ θ i s := by
  unfold Instance.perturbedPayoff Instance.expectedPayoff
  exact (continuous_finsetSum _ fun a _ => (continuous_profileProb s a).mul continuous_const).sub
    (continuous_entropyCost τ i s)

theorem continuous_transitionMatrix :
    Continuous fun θ : game.StrategyProfile => game.transitionMatrix θ := by
  refine continuous_matrix fun s s' => ?_
  unfold Instance.transitionMatrix
  exact continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_profileProb s a)

theorem continuousAt_continuationValue (τ : ℝ) (i : game.Player) (s : game.State)
    {θ : game.StrategyProfile} (hθ : game.IsStrategyProfile θ) :
    ContinuousAt (fun θ : game.StrategyProfile => game.continuationValue τ θ i s) θ := by
  have hN := (neumann (isStochastic_transitionMatrix hθ) game_valid.discount_nonneg
    game_valid.discount_lt_one).2.1
  have hdet : (1 - game.discount • game.transitionMatrix θ).det ≠ 0 :=
    (Matrix.isUnit_det_of_left_inverse hN).ne_zero
  have hM : Continuous fun θ : game.StrategyProfile =>
      1 - game.discount • game.transitionMatrix θ :=
    continuous_const.sub (Continuous.const_smul continuous_transitionMatrix (1 / 2 : ℝ))
  have hinv : ∀ s s', ContinuousAt (fun θ : game.StrategyProfile =>
      (1 - game.discount • game.transitionMatrix θ)⁻¹ s s') θ := by
    intro s s'
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact (hM.matrix_det.continuousAt.inv₀ hdet).mul
      (hM.matrix_adjugate.matrix_elem s s').continuousAt
  unfold Instance.continuationValue
  simp only [mulVec, dotProduct]
  exact tendsto_finsetSum _ fun s' _ =>
    (hinv s s').mul (continuous_perturbedPayoff τ i s').continuousAt

theorem continuousAt_actionValue (τ : ℝ) (i : game.Player) (s : game.State) (a : game.Action)
    {θ : game.StrategyProfile} (hθ : game.IsStrategyProfile θ) :
    ContinuousAt (fun θ : game.StrategyProfile => game.actionValue τ θ i s a) θ := by
  unfold Instance.actionValue
  refine ContinuousAt.sub (tendsto_finsetSum _ fun b _ => ?_)
    (continuous_entropyCost τ i s).continuousAt
  refine ContinuousAt.mul ?_ (continuousAt_const.add (continuousAt_const.mul
    (tendsto_finsetSum _ fun s' _ =>
      continuousAt_const.mul (continuousAt_continuationValue τ i s' hθ))))
  unfold Instance.deviationProb
  split_ifs
  · exact Continuous.continuousAt (by fun_prop)
  · exact continuousAt_const

theorem continuousAt_smoothedBestResponse (τ : ℝ) {θ : game.StrategyProfile}
    (hθ : game.IsStrategyProfile θ) : ContinuousAt (game.smoothedBestResponse τ) θ := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun s => continuousAt_pi.2 fun a => ?_
  have h : ∀ a, ContinuousAt (fun θ : game.StrategyProfile =>
      Real.exp (game.actionValue τ θ i s a / τ)) θ := fun a =>
    ((continuousAt_actionValue τ i s a hθ).div_const τ).rexp
  unfold Instance.smoothedBestResponse
  refine (h a).div (tendsto_finsetSum _ fun a' _ => h a') ?_
  exact (Finset.sum_pos (fun a' _ => Real.exp_pos _) ⟨a, Finset.mem_univ a⟩).ne'

/-- A strategy profile in the closure of the set of rest points is a rest point. -/
theorem isRestPoint_of_mem_closure {τ : ℝ} {θ : game.StrategyProfile}
    (hθ : game.IsStrategyProfile θ) (h : θ ∈ closure {p | game.IsRestPoint τ p}) :
    game.IsRestPoint τ θ := by
  have := mem_closure_iff_nhdsWithin_neBot.1 h
  refine (isRestPoint_iff game_valid τ θ).2 ⟨hθ, ?_⟩
  have h1 : Tendsto (game.smoothedBestResponse τ) (𝓝[{p | game.IsRestPoint τ p}] θ)
      (𝓝 (game.smoothedBestResponse τ θ)) :=
    (continuousAt_smoothedBestResponse τ hθ).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (game.smoothedBestResponse τ) (𝓝[{p | game.IsRestPoint τ p}] θ) (𝓝 θ) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (((isRestPoint_iff game_valid τ p).1 hp).2).symm
  exact tendsto_nhds_unique h1 h2

/-! ## The refutation -/

/-- (SBRD) does not converge in the counterexample at `τ = 1/2`. -/
theorem not_sbrdConverges : ¬ SbrdConverges game (1 / 2) := by
  intro h
  obtain ⟨x, hx, y, hy1, hy2, hy, hny⟩ := exists_planar_orbit
  have hsol : IsSbrdSolution game (1 / 2) fun t => plane (x t) := fun t ht => by
    obtain ⟨h1, h2, hd⟩ := hx t ht
    exact ⟨plane_isStrategyProfile h1 h2, _, isSbrdVelocity_plane h1 h2,
      (hasDerivAt_plane hd).hasDerivWithinAt⟩
  have hconv := h _ hsol
  refine hny (isRest_of_isRestPoint hy1 hy2
    (isRestPoint_of_mem_closure (plane_isStrategyProfile hy1 hy2) ?_))
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨S, hS⟩ := hconv (ε / 2) (half_pos hε)
  have hnear : ∀ᶠ q in 𝓝 y, dist (plane q) (plane y) < ε / 2 :=
    (continuous_plane.tendsto y).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨t, ht, htS⟩ := ((hy.frequently hnear).and_eventually (eventually_ge_atTop S)).exists
  obtain ⟨p, hp, hdist⟩ := hS t htS
  refine ⟨p, hp, ?_⟩
  calc dist (plane y) p ≤ dist (plane y) (plane (x t)) + dist (plane (x t)) p :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_comm]) hdist
    _ = ε := add_halves ε

theorem solution : Stmt_solution := fun h =>
  not_sbrdConverges (h.2 game game_valid ⟨game_isPotentialGame, le_rfl⟩ (1 / 2)
    (by norm_num [perturbations]))

end LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation
