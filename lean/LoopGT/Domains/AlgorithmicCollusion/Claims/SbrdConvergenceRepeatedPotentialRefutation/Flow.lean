module

public import Mathlib

/-!
# Global solutions of a bounded Lipschitz field

A bounded, globally Lipschitz autonomous field on a Banach space has a solution on all of `ℝ` from
every starting point. The local solutions on `[-(n+1), n+1]` come from the Picard-Lindelöf theorem
and agree by uniqueness.
-/

@[expose] public section

namespace LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation

open Set Metric Filter Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A solution on `(-(n+1), n+1)`. -/
theorem exists_solution_Ioo {f : E → E} {C B : ℝ≥0} (hf : LipschitzWith C f)
    (hB : ∀ x, ‖f x‖ ≤ B) (x₀ : E) (n : ℕ) :
    ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), HasDerivAt α (f (α t)) t := by
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  let t₀ : Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := ⟨0, by constructor <;> linarith⟩
  have hP : IsPicardLindelof (fun _ => f) t₀ x₀ (B * ((n : ℝ≥0) + 1)) 0 B C := by
    refine IsPicardLindelof.of_time_independent (fun x _ => hB x) hf.lipschitzOnWith ?_
    simp [t₀]
  obtain ⟨α, h0, hα⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, h0, fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- A bounded Lipschitz field has a global solution from every point. -/
theorem exists_global_solution {f : E → E} {C B : ℝ≥0} (hf : LipschitzWith C f)
    (hB : ∀ x, ‖f x‖ ≤ B) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (f (x t)) t := by
  choose α h0 hα using exists_solution_Ioo hf hB x₀
  have agree : ∀ (m n : ℕ) (t : ℝ), |t| < (m : ℝ) + 1 → |t| < (n : ℝ) + 1 → α m t = α n t := by
    intro m n t hm hn
    have hmin : |t| < min ((m : ℝ) + 1) ((n : ℝ) + 1) := lt_min hm hn
    set R := min ((m : ℝ) + 1) ((n : ℝ) + 1) with hR
    have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg t) hmin
    have hRm : R ≤ (m : ℝ) + 1 := min_le_left _ _
    have hRn : R ≤ (n : ℝ) + 1 := min_le_right _ _
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ) (K := C)
      (a := -R) (b := R) (t₀ := 0)
      (fun _ _ => hf.lipschitzOnWith) ⟨by linarith, hR0⟩ ?_ ?_ ((h0 m).trans (h0 n).symm)
      (abs_lt.1 hmin)
    · exact fun s hs => ⟨hα m s ⟨by linarith [hs.1], by linarith [hs.2]⟩, trivial⟩
    · exact fun s hs => ⟨hα n s ⟨by linarith [hs.1], by linarith [hs.2]⟩, trivial⟩
  refine ⟨fun t => α ⌈|t|⌉₊ t, by simpa using h0 _, fun t => ?_⟩
  have hlt : ∀ s : ℝ, |s| < (⌈|s|⌉₊ : ℝ) + 1 := fun s => by linarith [Nat.le_ceil |s|]
  have h1 := hα ⌈|t|⌉₊ t (abs_lt.1 (hlt t))
  refine h1.congr_of_eventuallyEq ?_
  have : ∀ᶠ s in 𝓝 t, |s| < (⌈|t|⌉₊ : ℝ) + 1 := continuous_abs.continuousAt.eventually_lt
    continuousAt_const (hlt t)
  filter_upwards [this] with s hs
  exact agree _ _ s (hlt s) hs

end LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation
