module

public import LoopGT.Domains.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration
public import LoopGT.Domains.AlgorithmicCollusion.Proofs

/-!
# Calibration of `mixed_equilibria_unstable`: general facts

Facts that the targets share, for every instance:

* the weight `sbrdWeight` is the stationary distribution of `P_{B̃(τ; θ)}`, and with recall `0`
  it is `1`, so that the vector field is `B̃(τ; θ) - θ`;
* a derivative within the strategy profiles at a point is determined, on a direction along which
  a segment through the point stays in the strategy profiles, by the derivative along that segment;
* with two players, two actions and recall `0`, a linear map that acts on the directions `e_0`,
  `e_1` by the matrix `[[-1, k], [k, -1]]` has an eigenvalue with positive real part on the
  tangent space exactly when `k > 1`: if `|k| ≤ 1` it has none, if `k > 1` it has `k - 1`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration

open LoopGT.AlgorithmicCollusion Instance Matrix

variable {G : Instance}

/-! ## The weight of (SBRD) -/

/-- The weight of (SBRD) is the stationary distribution of `P_{B̃(τ; θ)}`. -/
theorem sbrdWeight_eq (hG : G.Valid) {τ : ℝ} {θ : G.StrategyProfile} {Γ : G.State → ℝ}
    (hΓ : G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) Γ) :
    sbrdWeight G τ θ = Γ := by
  have h : ∃ Γ, G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) Γ :=
    ⟨Γ, hΓ⟩
  unfold sbrdWeight
  split_ifs
  exact (stationary_smoothedBestResponse hG τ θ).1.unique (Exists.choose_spec _) hΓ

/-- With no recall, the constant `1` is a stationary distribution of `P_{B̃(τ; θ)}`. -/
theorem isStationaryDist_one_of_recall_zero (hG : G.Valid) (hm : G.recallLength = 0) (τ : ℝ)
    (θ : G.StrategyProfile) :
    G.IsStationaryDist (G.transitionMatrix (G.smoothedBestResponse τ θ)) fun _ => 1 := by
  have hB := isStrategyProfile_smoothedBestResponse hG τ θ
  have hs : ∀ s t : G.State, s = t := state_eq_of_recallLength_eq_zero hm
  refine ⟨fun _ => zero_le_one, ?_, ?_⟩
  · obtain ⟨s⟩ := hG.nonempty_state
    rw [Finset.sum_eq_single s (fun t _ ht => absurd (hs t s) ht) (by simp)]
  · funext s
    simp only [Matrix.vecMul, dotProduct, one_mul]
    rw [Finset.sum_eq_single s (fun t _ ht => absurd (hs t s) ht) (by simp)]
    have htr : ∀ a, G.transition s a s = 1 := fun a => ite_eq_left (hs _ _)
    simp only [Instance.transitionMatrix, htr, one_mul]
    exact sum_profileProb hB s

/-- With no recall, the weight of (SBRD) is `1`. -/
theorem sbrdWeight_of_recall_zero (hG : G.Valid) (hm : G.recallLength = 0) (τ : ℝ)
    (θ : G.StrategyProfile) : sbrdWeight G τ θ = fun _ => 1 :=
  sbrdWeight_eq hG (isStationaryDist_one_of_recall_zero hG hm τ θ)

/-- With no recall, the vector field of (SBRD) is `B̃(τ; θ) - θ`. -/
theorem sbrdVectorField_of_recall_zero (hG : G.Valid) (hm : G.recallLength = 0) (τ : ℝ)
    (θ : G.StrategyProfile) :
    sbrdVectorField G τ θ = fun i s a => G.smoothedBestResponse τ θ i s a - θ i s a := by
  funext i s a
  simp [sbrdVectorField, sbrdField, sbrdWeight_of_recall_zero hG hm τ θ]

/-! ## Derivatives along a segment -/

/-- A derivative `L` of `f` within `S` at `x` is, on a direction `v` along which the segment
`x + t v`, `|t| < ε`, stays in `S`, the derivative of `t ↦ f (x + t v)` at `0`. -/
theorem apply_eq_of_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F} {S : Set E} {x v : E}
    {d : F} {ε : ℝ} (hL : HasFDerivWithinAt f L S x) (hε : 0 < ε)
    (hseg : ∀ t : ℝ, |t| < ε → x + t • v ∈ S)
    (hd : HasDerivAt (fun t : ℝ => f (x + t • v)) d 0) : L v = d := by
  have hg : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hL' : HasFDerivWithinAt f L S (x + (0 : ℝ) • v) := by simpa using hL
  have hmaps : Set.MapsTo (fun t : ℝ => x + t • v) (Set.Ioo (-ε) ε) S := fun t ht =>
    hseg t (abs_lt.mpr ht)
  have h := hL'.comp_hasDerivWithinAt (0 : ℝ) hg.hasDerivWithinAt hmaps
  have h' := h.hasDerivAt (Ioo_mem_nhds (by linarith) hε)
  exact h'.unique hd

/-! ## Two players, two actions, no recall -/

section TwoByTwo

variable {i₀ i₁ : G.Player} {a₀ a₁ : G.Action}

/-- The direction `e_i`: player `i` moves by `+1` on the action `a₀` and by `-1` on the others,
in every state. -/
def dir (a₀ : G.Action) (i : G.Player) : G.StrategyProfile :=
  fun j _ a => if j = i then (if a = a₀ then 1 else -1) else 0

theorem sum_two_actions (ha : a₀ ≠ a₁) (hA : ∀ a, a = a₀ ∨ a = a₁) (f : G.Action → ℝ) :
    ∑ a, f a = f a₀ + f a₁ := by
  rw [Fintype.sum_eq_add a₀ a₁ ha]
  intro a ⟨h0, h1⟩
  rcases hA a with h | h
  · exact absurd h h0
  · exact absurd h h1

theorem dir_mem (ha : a₀ ≠ a₁) (hA : ∀ a, a = a₀ ∨ a = a₁) (i : G.Player) :
    dir a₀ i ∈ tangentSpace G := by
  intro j s
  rw [sum_two_actions ha hA]
  simp only [dir]
  split_ifs <;> simp_all

/-- With two players, two actions and no recall, every tangent direction is
`u^0_{a₀} e_0 + u^1_{a₀} e_1`. -/
theorem eq_of_mem_tangentSpace (hm : G.recallLength = 0) (hi : i₀ ≠ i₁)
    (hP : ∀ j, j = i₀ ∨ j = i₁) (ha : a₀ ≠ a₁) (hA : ∀ a, a = a₀ ∨ a = a₁) {u : G.StrategyProfile}
    (hu : u ∈ tangentSpace G) (s : G.State) :
    u = u i₀ s a₀ • dir a₀ i₀ + u i₁ s a₀ • dir a₀ i₁ := by
  funext j t a
  have hst : t = s := state_eq_of_recallLength_eq_zero hm t s
  subst hst
  have hsum := hu j t
  rw [sum_two_actions ha hA] at hsum
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir]
  rcases hP j with rfl | rfl <;> rcases hA a with rfl | rfl <;>
    simp [hi, hi.symm, ha.symm] <;> linarith

/-- If a linear map acts on `e_0` and `e_1` by `[[-1, k], [k, -1]]` with `|k| ≤ 1`, it has no
eigenvalue with positive real part on the tangent space. -/
theorem not_hasUnstableEigenvalueOn (hm : G.recallLength = 0) (hi : i₀ ≠ i₁)
    (hP : ∀ j, j = i₀ ∨ j = i₁) (ha : a₀ ≠ a₁) (hA : ∀ a, a = a₀ ∨ a = a₁) {k : ℝ}
    (hk : k ^ 2 ≤ 1) (L : G.StrategyProfile →ₗ[ℝ] G.StrategyProfile)
    (h₀ : L (dir a₀ i₀) = -dir a₀ i₀ + k • dir a₀ i₁)
    (h₁ : L (dir a₀ i₁) = k • dir a₀ i₀ - dir a₀ i₁) :
    ¬ HasUnstableEigenvalueOn L (tangentSpace G) := by
  rintro ⟨x, y, hx, u, hu, w, hw, hne, hLu, hLw⟩
  let s : G.State := fun k => (Fin.cast hm k).elim0
  have hdu := eq_of_mem_tangentSpace hm hi hP ha hA hu s
  have hdw := eq_of_mem_tangentSpace hm hi hP ha hA hw s
  set u0 := u i₀ s a₀
  set u1 := u i₁ s a₀
  set w0 := w i₀ s a₀
  set w1 := w i₁ s a₀
  have key : ∀ (z : G.StrategyProfile) (z0 z1 : ℝ), z = z0 • dir a₀ i₀ + z1 • dir a₀ i₁ →
      L z i₀ s a₀ = -z0 + k * z1 ∧ L z i₁ s a₀ = k * z0 - z1 := by
    intro z z0 z1 hz
    rw [hz, map_add, map_smul, map_smul, h₀, h₁]
    simp [dir, hi, hi.symm]
    constructor <;> ring
  obtain ⟨hu0, hu1⟩ := key u u0 u1 hdu
  obtain ⟨hw0, hw1⟩ := key w w0 w1 hdw
  have e1 := congrFun (congrFun (congrFun hLu i₀) s) a₀
  have e2 := congrFun (congrFun (congrFun hLu i₁) s) a₀
  have e3 := congrFun (congrFun (congrFun hLw i₀) s) a₀
  have e4 := congrFun (congrFun (congrFun hLw i₁) s) a₀
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e3 e4
  rw [hu0] at e1
  rw [hu1] at e2
  rw [hw0] at e3
  rw [hw1] at e4
  have hpos : 0 < u0 ^ 2 + u1 ^ 2 + w0 ^ 2 + w1 ^ 2 := by
    by_contra hc
    have h0 : u0 = 0 ∧ u1 = 0 ∧ w0 = 0 ∧ w1 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg w0, sq_nonneg w1]
    obtain ⟨h0, h1, h2, h3⟩ := h0
    rcases hne with h | h
    · exact h (by rw [hdu, h0, h1]; simp)
    · exact h (by rw [hdw, h2, h3]; simp)
  have hq : ∀ z0 z1 : ℝ, -z0 ^ 2 + 2 * k * z0 * z1 - z1 ^ 2 ≤ 0 := fun z0 z1 => by
    nlinarith [sq_nonneg (z0 - k * z1), mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg z1)]
  have hsum : x * (u0 ^ 2 + u1 ^ 2 + w0 ^ 2 + w1 ^ 2) =
      (-u0 ^ 2 + 2 * k * u0 * u1 - u1 ^ 2) + (-w0 ^ 2 + 2 * k * w0 * w1 - w1 ^ 2) := by
    linear_combination (-u0) * e1 + (-u1) * e2 + (-w0) * e3 + (-w1) * e4
  nlinarith [hq u0 u1, hq w0 w1, mul_pos hx hpos]

/-- If a linear map acts on `e_0` and `e_1` by `[[-1, k], [k, -1]]` with `k > 1`, it has the
eigenvalue `k - 1 > 0` on the tangent direction `e_0 + e_1`. -/
theorem hasUnstableEigenvalueOn (hm : G.recallLength = 0) (hi : i₀ ≠ i₁) (ha : a₀ ≠ a₁)
    (hA : ∀ a, a = a₀ ∨ a = a₁) {k : ℝ} (hk : 1 < k)
    (L : G.StrategyProfile →ₗ[ℝ] G.StrategyProfile)
    (h₀ : L (dir a₀ i₀) = -dir a₀ i₀ + k • dir a₀ i₁)
    (h₁ : L (dir a₀ i₁) = k • dir a₀ i₀ - dir a₀ i₁) :
    HasUnstableEigenvalueOn L (tangentSpace G) := by
  let s : G.State := fun k => (Fin.cast hm k).elim0
  refine ⟨k - 1, 0, by linarith, dir a₀ i₀ + dir a₀ i₁,
    add_mem_tangentSpace (dir_mem ha hA i₀) (dir_mem ha hA i₁), 0, fun _ _ => by simp,
    Or.inl ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun (congrFun h i₀) s) a₀
    simp [dir, hi] at this
  · rw [map_add, h₀, h₁]
    simp only [zero_smul, sub_zero, smul_add]
    module
  · simp
  where
  add_mem_tangentSpace {u v : G.StrategyProfile} (hu : u ∈ tangentSpace G)
      (hv : v ∈ tangentSpace G) : u + v ∈ tangentSpace G := fun j t => by
    simp [Finset.sum_add_distrib, hu j t, hv j t]

/-- A strategy profile all of whose probabilities are at least `ε`, moved by `t e_i` with
`|t| < ε`, is still a strategy profile. -/
theorem add_smul_dir_mem (ha : a₀ ≠ a₁) (hA : ∀ a, a = a₀ ∨ a = a₁) {θ : G.StrategyProfile}
    (hθ : G.IsStrategyProfile θ) {ε : ℝ} (hε : ∀ j s a, ε ≤ θ j s a) (i : G.Player) (t : ℝ)
    (ht : |t| < ε) : θ + t • dir a₀ i ∈ strategyProfiles G := by
  intro j s
  refine ⟨fun a => ?_, ?_⟩
  · have h1 := hε j s a
    have h2 := neg_abs_le t
    have h3 := le_abs_self t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir]
    split_ifs <;> linarith
  · have h := dir_mem ha hA i j s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h, mul_zero, add_zero]
    exact (hθ j s).2

/-- A derivative of the vector field within the strategy profiles at a profile whose
probabilities are at least `ε > 0` is, on `e_i`, the derivative along `t ↦ θ + t e_i`. -/
theorem apply_dir_eq (ha : a₀ ≠ a₁) (hA : ∀ a, a = a₀ ∨ a = a₁) {τ : ℝ}
    {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ∀ j s a, ε ≤ θ j s a) {L : G.StrategyProfile →L[ℝ] G.StrategyProfile}
    (hL : HasFDerivWithinAt (sbrdVectorField G τ) L (strategyProfiles G) θ) (i : G.Player)
    {d : G.StrategyProfile}
    (hd : HasDerivAt (fun t : ℝ => sbrdVectorField G τ (θ + t • dir a₀ i)) d 0) :
    L (dir a₀ i) = d :=
  apply_eq_of_hasDerivAt hL hε0 (add_smul_dir_mem ha hA hθ hε i) hd

end TwoByTwo

/-! ## Distances between arrays -/

theorem abs_sub_le_dist (θ θ' : G.StrategyProfile) (i : G.Player) (s : G.State)
    (a : G.Action) : |θ i s a - θ' i s a| ≤ dist θ θ' :=
  calc |θ i s a - θ' i s a| = dist (θ i s a) (θ' i s a) := (Real.dist_eq _ _).symm
    _ ≤ dist (θ i s) (θ' i s) := dist_le_pi_dist _ _ a
    _ ≤ dist (θ i) (θ' i) := dist_le_pi_dist _ _ s
    _ ≤ dist θ θ' := dist_le_pi_dist _ _ i

theorem dist_le_of_abs_sub_le {θ θ' : G.StrategyProfile} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i s a, |θ i s a - θ' i s a| ≤ r) : dist θ θ' ≤ r :=
  (dist_pi_le_iff hr).2 fun i => (dist_pi_le_iff hr).2 fun s => (dist_pi_le_iff hr).2 fun a => by
    rw [Real.dist_eq]
    exact h i s a

/-- The linear map `v ↦ (-Γ(s) v^i_{a|s})`. -/
def negScale (Γ : G.State → ℝ) : G.StrategyProfile →L[ℝ] G.StrategyProfile :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i s a => -(Γ s * v i s a)
      map_add' := fun u v => by
        funext i s a
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c v => by
        funext i s a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

theorem negScale_apply (Γ : G.State → ℝ) (v : G.StrategyProfile) :
    negScale Γ v = fun i s a => -(Γ s * v i s a) :=
  rfl

end LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable.Calibration
