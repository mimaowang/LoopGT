module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PrisonersDilemmaMixedLearnable
public import LoopGT.Domains.AlgorithmicCollusion.Claims.PrisonersDilemmaMixedLearnable.Stability

/-!
# Claim `prisoners_dilemma_mixed_learnable`: proof

* `exists_eqSys`, `EqSys.isRegularEquilibrium`, `bound_of_isSPE` (`Equilibrium.lean`): the
  equilibrium that mixes only after `CD`, and the threshold for it.
* `exists_restSys`, `restSys_of_isRestPoint` (`RestPoint.lean`): the rest points near it.
* `exists_stable_nhds` (`Stability.lean`): they are linearly stable for small `τ`.
-/

@[expose] public section

namespace LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable

open LoopGT.AlgorithmicCollusion Instance Filter Topology

variable {g δ a b : ℝ}

theorem exists_of_eventually {P : ℝ → Prop} (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), P τ) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ → P τ := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨u, hu, fun τ h0 h1 => hs ⟨h0, h1⟩⟩

theorem EqSys.stableNear (h : EqSys g δ a b) : StableNear (pd g δ) (prof (eqP a) (eqP b)) := by
  obtain ⟨U, hU, hs⟩ := exists_stable_nhds h
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨τ₀, hτ₀, H⟩ := exists_of_eventually
      ((exists_restSys h (eventually_dist (g := g) (δ := δ) (a := a) (b := b) hr)))
    refine ⟨τ₀, hτ₀, fun τ h0 h1 => ?_⟩
    obtain ⟨z, hd, hz⟩ := H τ h0 h1
    exact ⟨_, hz.isRestPoint h.d0 h.d1 h0, hd⟩
  · obtain ⟨r, hr, hc⟩ := restSys_of_isRestPoint h hU
    obtain ⟨τ₀, hτ₀, H⟩ := exists_of_eventually (hc.and hs)
    refine ⟨r, hr, τ₀, hτ₀, fun τ h0 h1 θ hθ hd => ?_⟩
    obtain ⟨z, hz, hsys, rfl⟩ := (H τ h0 h1).1 θ hθ hd
    exact (H τ h0 h1).2 z hz hsys

/-- The equilibrium with all its properties. -/
theorem exists_mixAfterCD (hg : 0 < g) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (h : 4 * g * (1 - δ) < δ * (1 + g * (1 - δ))) :
    ∃ x y : ℝ, 1 / 2 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      (prisonersDilemma g δ 1).IsRegularEquilibrium (mixAfterCD g δ x y) ∧
        ¬ (prisonersDilemma g δ 1).IsPure (mixAfterCD g δ x y) ∧
          StableNear (prisonersDilemma g δ 1) (mixAfterCD g δ x y) := by
  obtain ⟨a, b, hs⟩ := exists_eqSys hg h0 h1 h
  refine ⟨a, b, hs.a0, hs.a1, hs.b0, hs.b1, ?_⟩
  rw [mixAfterCD_eq]
  exact ⟨hs.isRegularEquilibrium, hs.not_isPure, hs.stableNear⟩

theorem prisonersDilemmaMixedLearnable : Stmt_prisonersDilemmaMixedLearnable := by
  refine ⟨⟨?_, ?_⟩, ?_, fun g δ => exists_mixAfterCD, ?_⟩
  · obtain ⟨δ₀, h0, h1, H⟩ := exists_threshold one_pos
    obtain ⟨δ, hl, hr⟩ := exists_between h1
    exact ⟨prisonersDilemma 1 δ 1, pd_valid (h0.trans hl.le) hr, 1, δ, one_pos, H δ hl hr, rfl⟩
  · rintro G hG ⟨g, δ, hg, h, rfl⟩
    obtain ⟨x, y, -, -, -, -, h1, h2, h3⟩ :=
      exists_mixAfterCD hg hG.discount_nonneg hG.discount_lt_one h
    exact ⟨_, h1, h2, h3⟩
  · intro g hg
    obtain ⟨δ₀, h0, h1, H⟩ := exists_threshold hg
    refine ⟨δ₀, h1, fun δ hl hr => ?_⟩
    obtain ⟨x, y, -, -, -, -, hreg, hpure, hex, r', hr', τ', hτ', hst⟩ :=
      exists_mixAfterCD hg (h0.trans hl.le) hr (H δ hl hr)
    refine ⟨_, hreg.1, hpure, fun r hr0 => ?_⟩
    obtain ⟨τ₀, hτ₀, hE⟩ := hex (min r r') (lt_min hr0 hr')
    refine ⟨min τ₀ τ', lt_min hτ₀ hτ', fun τ t0 t1 => ?_⟩
    obtain ⟨θ', hθ', hd⟩ := hE τ t0 (t1.trans_le (min_le_left _ _))
    exact ⟨θ', hθ', hd.trans_le (min_le_left _ _),
      hst τ t0 (t1.trans_le (min_le_right _ _)) θ' hθ' (hd.trans_le (min_le_right _ _))⟩
  · intro g δ x y hg h0 h1 x0 x1 y0 y1 h
    rw [mixAfterCD_eq] at h
    exact bound_of_isSPE hg h0 h1 x0 x1 y0 y1 h

end LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable
