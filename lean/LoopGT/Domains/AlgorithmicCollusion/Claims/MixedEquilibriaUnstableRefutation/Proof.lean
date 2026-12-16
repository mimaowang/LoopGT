module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.MixedEquilibriaUnstableRefutation
public import LoopGT.Domains.AlgorithmicCollusion.Claims.MixedEquilibriaUnstableRefutation.Stability

/-!
# Solution `mixed_equilibria_unstable_refutation`: proof

The counterexample `cg` has two players, two actions, recall `1`, discount factor `1/2` and the
stage payoffs `49, -51, 76, 0` and `0, -18, -6, 0` at the profiles `00, 01, 10, 11`.

* `cg_potential`, `isRegularGame`: the stage game is an exact potential game, and every subgame
  perfect equilibrium is regular (`Algebra.lean`, `Regular.lean`).
* `eqm_isSPE`, `eqm_not_isPure`: `eqm` is an equilibrium in which both players mix after `10`.
* `exists_restSys`: for all small `τ > 0` there is a rest point of (SBRD) near `eqm`
  (`RestPoint.lean`).
* `not_isLinearlyUnstable`: these rest points are not linearly unstable (`Quadratic.lean`,
  `Stability.lean`).
-/

@[expose] public section

namespace LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation

open LoopGT.AlgorithmicCollusion Instance Filter Topology
open LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

/-- Near `z₀` the strategy profile is near the mixed equilibrium. -/
theorem eventually_dist {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 z₀, dist (prof (z 2) (z 3)) eqm < r := by
  have hc : Continuous fun z : Z => prof (z 2) (z 3) := by
    refine continuous_pi fun i => continuous_pi fun s => continuous_pi fun a => ?_
    unfold prof ofProb
    fin_cases i <;> fin_cases a <;> simp <;> fun_prop
  have h0 : prof (z₀ 2) (z₀ 3) = eqm := by
    unfold prof eqm
    congr 1
  have := hc.continuousAt (x := z₀) |>.eventually_mem (Metric.ball_mem_nhds _ hr)
  rw [h0] at this
  exact this

/-- Near the mixed equilibrium some rest points are not linearly unstable. -/
theorem not_unstableNear : ¬ UnstableNear cg eqm := by
  rintro ⟨r, hr, τ₀, hτ₀, H⟩
  have hU := (eventually_dist hr).and eventually_near
  have hlt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < τ₀ :=
    (eventually_lt_nhds hτ₀).filter_mono nhdsWithin_le_nhds
  obtain ⟨τ, ⟨z, ⟨hd, hn⟩, hz⟩, hs, hτ, hpos⟩ :=
    ((exists_restSys hU).and (eventually_small.and (hlt.and self_mem_nhdsWithin))).exists
  exact not_isLinearlyUnstable hpos hs hn hz (H τ hpos hτ _ (hz.isRestPoint hpos) hd)

theorem solution : Stmt_solution := by
  rintro ⟨-, h⟩
  exact not_unstableNear
    (h cg cg_valid ⟨cg_potential, isRegularGame⟩ eqm ⟨eqm_isSPE, eqm_not_isPure⟩)

end LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation
