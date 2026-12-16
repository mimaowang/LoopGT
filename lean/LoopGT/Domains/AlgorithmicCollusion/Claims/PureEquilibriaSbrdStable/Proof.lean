module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PureEquilibriaSbrdStable
public import LoopGT.Domains.AlgorithmicCollusion.Claims.PureEquilibriaSbrdStable.Stability
public import LoopGT.Domains.AlgorithmicCollusion.Claims.PureEquilibriaSbrdStable.Basin
public import LoopGT.Domains.AlgorithmicCollusion.Claims.PureEquilibriaSbrdStable.NotRegular

/-!
# Claim `pure_equilibria_sbrd_stable`: proof

* `isStrictPure_of_regular`, `IsStrictPure.isRegular` (`Regular.lean`): regular and strict are the
  same for pure profiles.
* `exists_contractsNear`, `ContractsNear.exists_restPoint` (`Local.lean`): the contraction in a ball
  whose radius does not depend on `τ`, and the only rest point there.
* `ContractsNear.isLinearlyStable` (`Stability.lean`) and `ContractsNear.solution_bound`
  (`Basin.lean`): its linear stability and its basin of attraction.
* `not_isRegularGame_pd`, `isRegularGame_pd_zero` (`NotRegular.lean`): the Prisoners' dilemmas that
  separate the condition of the claim from that of the source.
-/

@[expose] public section

namespace LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable

open LoopGT.AlgorithmicCollusion Instance

/-- A strict pure profile attracts (SBRD) for small `τ`. -/
theorem IsStrictPure.attractsNear {G : Instance} (hG : G.Valid) {θ : G.StrategyProfile}
    (h : IsStrictPure G θ) : AttractsNear G θ := by
  have hθ := h.isPure.1
  obtain ⟨r, r0, H⟩ := exists_contractsNear hG h
  obtain ⟨K, κ, -, κ0, -, hκ⟩ := exists_core_bound hG
  refine ⟨r / 3, by positivity, fun ε ε0 => ?_⟩
  set k := min (min (1 / 2) (r / 6)) (min (ε / 2) (ε / (2 * κ))) with hk
  have k0 : 0 < k := by positivity
  have k1 : k ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : k ≤ r / 6 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : k ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have k5 : k ≤ ε / (2 * κ) := (min_le_right _ _).trans (min_le_right _ _)
  have k4 : κ * k ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at k5
    linarith
  obtain ⟨τ₀, τ0, H'⟩ := H k k0
  obtain ⟨τ₁, τ1, hε⟩ := restPointApproxSPE.2 G hG trivial ε ε0
  refine ⟨min τ₀ τ₁, lt_min τ0 τ1, fun τ t0 ht => ?_⟩
  obtain ⟨η, hc⟩ := H' τ t0 (ht.trans_le (min_le_left _ _))
  obtain ⟨p, hp, hpη, hd, huniq⟩ := hc.exists_restPoint hG hθ k1 (by linarith) k0
  have hdr : dist p θ < r := by linarith
  obtain ⟨c, c0, hsol⟩ := hc.solution_bound hG k1 hp hdr hpη
  refine ⟨p, ⟨⟨hp, by linarith, fun q hq hqd => huniq q hq (by linarith)⟩,
    hc.isLinearlyStable hG k0.le k1 hp hdr hpη, c, c0, fun x hx hx0 =>
      hsol x hx (by linarith)⟩, by linarith, fun i s => ?_,
    hε τ t0 (ht.trans_le (min_le_right _ _)) p hp⟩
  have := (hκ 0 0 le_rfl zero_le_one p θ hp.1 hθ i 0 (fun s => by simp [entropyCost_zero]) s).1
  have h2 := mul_le_mul_of_nonneg_left hd κ0.le
  rw [add_zero] at this
  linarith

/-- Nash reversion in the Prisoners' dilemma is strict above the threshold of [CCPW26],
Appendix B. -/
theorem isStrictPure_nashReversion {g δ : ℝ} (hg : 0 < g) (h : g / (1 + g) < δ) (h1 : δ < 1) :
    IsStrictPure (prisonersDilemma g δ 1)
      ((prisonersDilemma g δ 1).nashReversion pdCooperate pdDefect) := by
  have h0 : 0 ≤ δ := (div_nonneg hg.le (by linarith)).trans h.le
  have hlt : 1 + g < 1 / (1 - δ) := by
    rw [div_lt_iff₀ (by linarith)] at h
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  rw [pdCooperate_eq, pdDefect_eq]
  refine ⟨pdNRProfile g δ, pd_playsProfile, fun i s a ha => ?_⟩
  by_cases hs : s = pdCCState g δ
  · subst hs
    rw [pdNRProfile_cc] at ha ⊢
    have h' : pdCC g δ 1 i = pdC g δ 1 := rfl
    rw [h'] at ha ⊢
    rcases pd_action_cases g δ 1 a with rfl | rfl
    · exact absurd rfl ha
    · rw [(pd_actionValue_cc h0 h1 i).1, (pd_actionValue_cc h0 h1 i).2]
      exact hlt
  · rw [pdNRProfile_ne hs] at ha ⊢
    have h' : pdDD g δ 1 i = pdD g δ 1 := rfl
    rw [h'] at ha ⊢
    rcases pd_action_cases g δ 1 a with rfl | rfl
    · rw [(pd_actionValue_ne h0 h1 i hs).1, (pd_actionValue_ne h0 h1 i hs).2]
      linarith
    · exact absurd rfl ha

theorem pureEquilibriaSbrdStable : Stmt_pureEquilibriaSbrdStable := by
  have hpd : ∀ g δ : ℝ, 0 < g → g / (1 + g) < δ → δ < 1 → (prisonersDilemma g δ 1).Valid :=
    fun g δ hg h h1 => pd_valid ((div_nonneg hg.le (by linarith)).trans h.le) h1
  have h : (1 : ℝ) / (1 + 1) < 3 / 4 := by norm_num
  have h1 : (3 / 4 : ℝ) < 1 := by norm_num
  have hs := isStrictPure_nashReversion one_pos h h1
  have hG := hpd 1 (3 / 4) one_pos h h1
  have hnew : HasRegularPure (prisonersDilemma 1 (3 / 4) 1) := ⟨_, hs.isRegular hG, hs.isPure⟩
  refine ⟨⟨witness_true, fun G hG _ θ hp => ⟨isStrictPure_of_regular hG hp, fun h =>
    h.isRegular hG⟩⟩, ⟨⟨_, hG, hnew⟩, fun G hG _ θ hreg hp =>
      (isStrictPure_of_regular hG hp hreg).attractsNear hG⟩, ⟨?_, ?_, _, hG, hnew, fun hold =>
        not_isRegularGame_pd one_pos h h1 hold.2.1⟩, fun g δ hg h h1 => ?_⟩
  · have hD := isStrictPure_alwaysDefect one_pos
    have hG0 := (pdPotential 1 0 1 le_rfl zero_lt_one)
    exact ⟨prisonersDilemma 1 0 1, hG0.1, hG0.2, isRegularGame_pd_zero one_pos, _,
      hD.isSPE hG0.1, hD.isPure⟩
  · rintro G - ⟨-, hreg, θ, hspe, hp⟩
    exact ⟨θ, hreg θ hspe, hp⟩
  · have hs := isStrictPure_nashReversion hg h h1
    have hG := hpd g δ hg h h1
    exact ⟨hs.isRegular hG, hs.isPure, hs.attractsNear hG, not_isRegularGame_pd hg h h1⟩

end LoopGT.AlgorithmicCollusion.PureEquilibriaSbrdStable
