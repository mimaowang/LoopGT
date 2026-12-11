module

public import LoopGT.Domains.AlgorithmicCollusion.Setup

/-!
# Domain `algorithmic_collusion`: continuation values

For a stochastic matrix `P` and `0 ≤ δ < 1`, the matrix `1 - δ P` is invertible and its inverse
is the Neumann series `∑_k (δ P)^k`, whose entries are nonnegative and whose diagonal is at least
`1`. On strategy profiles this gives the Bellman equation for `continuationValue`, the
representation of a continuation payoff through action values, and the performance difference
identity: when player `i` switches from `θ^i` to `σ`, her value changes by
`∑_{s'} N(s, s') (J_{s'}(σ_{s'}) - J_{s'}(θ^i_{s'}))`, with `N = (1 - δ P_{θ'})^{-1}` and `J` the
objective (7) at `θ`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion

open Matrix

/-! ## Stochastic matrices -/

section Stochastic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix with nonnegative entries and rows that sum to `1`. -/
def IsStochastic (P : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

theorem pow_nonneg_of_nonneg {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : ι) :
    0 ≤ (A ^ k) i j := by
  induction k generalizing j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih l) (hA l j)

section Norm

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem norm_smul_stochastic_lt_one {P : Matrix ι ι ℝ} (hP : IsStochastic P) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) : ‖δ • P‖ < 1 := by
  have hP1 : ‖P‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    show (((Finset.univ.sup fun i => ∑ j, ‖P i j‖₊) : NNReal) : ℝ) ≤ ((1 : NNReal) : ℝ)
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => ?_)
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simp only [coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    rw [← hP.2 i]
    exact le_of_eq (Finset.sum_congr rfl fun j _ => abs_of_nonneg (hP.1 i j))
  calc ‖δ • P‖ ≤ ‖δ‖ * ‖P‖ := norm_smul_le δ P
    _ ≤ δ * 1 := by
        rw [Real.norm_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left hP1 h0
    _ < 1 := by linarith

/-- The Neumann series: for a stochastic `P` and `0 ≤ δ < 1`, `(1 - δ P)^{-1} = ∑_k (δ P)^k`, and
`1 - δ P` is invertible on both sides. -/
theorem neumann {P : Matrix ι ι ℝ} (hP : IsStochastic P) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    HasSum (fun k => (δ • P) ^ k) (1 - δ • P)⁻¹ ∧ (1 - δ • P)⁻¹ * (1 - δ • P) = 1 ∧
      (1 - δ • P) * (1 - δ • P)⁻¹ = 1 := by
  have hn := norm_smul_stochastic_lt_one hP h0 h1
  have hs := summable_geometric_of_norm_lt_one hn
  have hl := geom_series_mul_neg (δ • P) hn
  have hinv : (1 - δ • P)⁻¹ = ∑' k, (δ • P) ^ k := Matrix.inv_eq_left_inv hl
  refine ⟨hinv ▸ hs.hasSum, hinv ▸ hl, ?_⟩
  exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_left_inverse hl)

end Norm

theorem neumann_entry {P : Matrix ι ι ℝ} (hP : IsStochastic P) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (i j : ι) :
    HasSum (fun k => ((δ • P) ^ k) i j) ((1 - δ • P)⁻¹ i j) :=
  Pi.hasSum.mp (Pi.hasSum.mp (neumann hP h0 h1).1 i) j

theorem neumann_nonneg {P : Matrix ι ι ℝ} (hP : IsStochastic P) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (i j : ι) : 0 ≤ (1 - δ • P)⁻¹ i j :=
  (neumann_entry hP h0 h1 i j).nonneg fun k =>
    pow_nonneg_of_nonneg (fun a b => mul_nonneg h0 (hP.1 a b)) k i j

theorem one_le_neumann_diag {P : Matrix ι ι ℝ} (hP : IsStochastic P) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (i : ι) : 1 ≤ (1 - δ • P)⁻¹ i i := by
  have h := le_hasSum (neumann_entry hP h0 h1 i i) 0 fun k _ =>
    pow_nonneg_of_nonneg (fun a b => mul_nonneg h0 (hP.1 a b)) k i i
  simpa using h

/-- The rows of `(1 - δ P)^{-1}` sum to `1 / (1 - δ)`. -/
theorem neumann_row_sum {P : Matrix ι ι ℝ} (hP : IsStochastic P) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (i : ι) : ∑ j, (1 - δ • P)⁻¹ i j = 1 / (1 - δ) := by
  have hP1 : (1 - δ • P) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 - δ := by
    funext k
    simp [mulVec, dotProduct, ← Finset.mul_sum, hP.2 k, Matrix.one_apply]
  have h := congrArg (fun v => ((1 - δ • P)⁻¹ *ᵥ v) i) hP1
  simp only [mulVec_mulVec, (neumann hP h0 h1).2.1, one_mulVec] at h
  have hd : (1 - δ) ≠ 0 := by linarith
  rw [eq_div_iff hd]
  simpa [mulVec, dotProduct, Finset.sum_mul] using h.symm

/-- A vector bounded entrywise between `a` and `b` stays between `a / (1 - δ)` and
`b / (1 - δ)` under `(1 - δ P)^{-1}`. -/
theorem neumann_mulVec_le {P : Matrix ι ι ℝ} (hP : IsStochastic P) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) {w : ι → ℝ} {b : ℝ} (hw : ∀ j, w j ≤ b) (i : ι) :
    ((1 - δ • P)⁻¹ *ᵥ w) i ≤ b / (1 - δ) := by
  calc ((1 - δ • P)⁻¹ *ᵥ w) i = ∑ j, (1 - δ • P)⁻¹ i j * w j := rfl
    _ ≤ ∑ j, (1 - δ • P)⁻¹ i j * b :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (neumann_nonneg hP h0 h1 i j)
    _ = b / (1 - δ) := by rw [← Finset.sum_mul, neumann_row_sum hP h0 h1]; ring

theorem le_neumann_mulVec {P : Matrix ι ι ℝ} (hP : IsStochastic P) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) {w : ι → ℝ} {a : ℝ} (hw : ∀ j, a ≤ w j) (i : ι) :
    a / (1 - δ) ≤ ((1 - δ • P)⁻¹ *ᵥ w) i := by
  calc a / (1 - δ) = ∑ j, (1 - δ • P)⁻¹ i j * a := by
        rw [← Finset.sum_mul, neumann_row_sum hP h0 h1]; ring
    _ ≤ ∑ j, (1 - δ • P)⁻¹ i j * w j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (neumann_nonneg hP h0 h1 i j)
    _ = ((1 - δ • P)⁻¹ *ᵥ w) i := rfl

end Stochastic

namespace Instance

variable {G : Instance}

/-! ## Probabilities of profiles -/

theorem IsMixed.nonneg {y : G.Action → ℝ} (hy : G.IsMixed y) (a : G.Action) : 0 ≤ y a :=
  hy.1 a

theorem IsMixed.le_one {y : G.Action → ℝ} (hy : G.IsMixed y) (a : G.Action) : y a ≤ 1 := by
  rw [← hy.2]
  exact Finset.single_le_sum (fun b _ => hy.1 b) (Finset.mem_univ a)

theorem profileProb_nonneg {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ) (s : G.State)
    (a : G.Profile) : 0 ≤ G.profileProb θ s a :=
  Finset.prod_nonneg fun j _ => (hθ j s).1 (a j)

theorem sum_profileProb {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ) (s : G.State) :
    ∑ a, G.profileProb θ s a = 1 := by
  unfold profileProb
  rw [← Fintype.prod_sum (fun j x => θ j s x)]
  exact Finset.prod_eq_one fun j _ => (hθ j s).2

/-- The probability of a profile when player `i` switches to `σ`. -/
theorem profileProb_update (θ : G.StrategyProfile) (i : G.Player) (σ : G.Strategy)
    (s : G.State) (b : G.Profile) :
    G.profileProb (Function.update θ i σ) s b =
      σ s (b i) * ∏ j ∈ Finset.univ.erase i, θ j s (b j) := by
  unfold profileProb
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem sum_mul_deviationProb (θ : G.StrategyProfile) (i : G.Player) (s : G.State)
    (y : G.Action → ℝ) (b : G.Profile) :
    ∑ a, y a * G.deviationProb θ i s a b = y (b i) * ∏ j ∈ Finset.univ.erase i, θ j s (b j) := by
  simp [deviationProb, mul_ite]

/-- The indicator of one action, as a pure strategy. -/
def pureStrategy (a : G.Action) : G.Strategy :=
  fun _ x => if x = a then 1 else 0

theorem isStrategy_pureStrategy (a : G.Action) : G.IsStrategy (G.pureStrategy a) :=
  fun _ => ⟨fun x => by unfold pureStrategy; split_ifs <;> norm_num, by simp [pureStrategy]⟩

theorem deviationProb_eq (θ : G.StrategyProfile) (i : G.Player) (s : G.State) (a : G.Action)
    (b : G.Profile) :
    G.deviationProb θ i s a b = G.profileProb (Function.update θ i (G.pureStrategy a)) s b := by
  rw [profileProb_update]
  simp [deviationProb, pureStrategy, eq_comm]

theorem deviationProb_nonneg {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ) (i : G.Player)
    (s : G.State) (a : G.Action) (b : G.Profile) : 0 ≤ G.deviationProb θ i s a b := by
  unfold deviationProb
  split_ifs
  · exact Finset.prod_nonneg fun j _ => (hθ j s).1 (b j)
  · exact le_rfl

theorem IsStrategyProfile.update {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ)
    (i : G.Player) {σ : G.Strategy} (hσ : G.IsStrategy σ) :
    G.IsStrategyProfile (Function.update θ i σ) := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hσ
  · rw [Function.update_of_ne h]; exact hθ j

theorem sum_deviationProb {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ) (i : G.Player)
    (s : G.State) (a : G.Action) : ∑ b, G.deviationProb θ i s a b = 1 := by
  simp only [deviationProb_eq]
  exact sum_profileProb (hθ.update i (G.isStrategy_pureStrategy a)) s

/-! ## The transition matrix -/

theorem isStochastic_transitionMatrix {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ) :
    IsStochastic (G.transitionMatrix θ) := by
  refine ⟨fun s s' => Finset.sum_nonneg fun a _ => mul_nonneg ?_ (profileProb_nonneg hθ s a),
    fun s => ?_⟩
  · unfold transition; split_ifs <;> norm_num
  · unfold transitionMatrix transition
    rw [Finset.sum_comm]
    simp [ite_mul, sum_profileProb hθ s]

/-! ## Values -/

/-- The value of a profile in its closed form satisfies the Bellman equation (A.2). -/
theorem continuationValue_bellman {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ)
    (hG : G.Valid) (τ : ℝ) (i : G.Player) (s : G.State) :
    G.continuationValue τ θ i s =
      G.perturbedPayoff τ θ i s +
        G.discount * ∑ s', G.transitionMatrix θ s s' * G.continuationValue τ θ i s' := by
  have hN := (neumann (isStochastic_transitionMatrix hθ) hG.discount_nonneg hG.discount_lt_one).2.2
  have h := congrArg (fun M => (M *ᵥ fun s => G.perturbedPayoff τ θ i s) s) hN
  simp only [← mulVec_mulVec, one_mulVec] at h
  rw [← h]
  simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [continuationValue]
  simp [mulVec, dotProduct]

/-- The one-step lookahead at the values of `θ` when player `i` plays `σ` in the state `s`: the
objective (7) at `θ`, up to the constant `C^i(τ; θ^i_s)`. -/
theorem lookahead_update (θ : G.StrategyProfile) (τ : ℝ) (i : G.Player) (σ : G.Strategy)
    (s : G.State) (hσ : ∑ a, σ s a = 1) :
    G.perturbedPayoff τ (Function.update θ i σ) i s +
        G.discount * ∑ s', G.transitionMatrix (Function.update θ i σ) s s' *
          G.continuationValue τ θ i s' =
      G.smoothedObjective τ θ i s (σ s) + G.entropyCost τ (θ i s) := by
  set V := G.continuationValue τ θ i
  set W : G.Profile → ℝ := fun b => G.payoff i b + G.discount * ∑ s', G.transition s b s' * V s'
  have hp : ∀ b, G.profileProb (Function.update θ i σ) s b =
      ∑ a, σ s a * G.deviationProb θ i s a b := fun b => by
    rw [profileProb_update, sum_mul_deviationProb]
  have h1 : ∑ s', G.transitionMatrix (Function.update θ i σ) s s' * V s' =
      ∑ b, G.profileProb (Function.update θ i σ) s b * ∑ s', G.transition s b s' * V s' := by
    unfold transitionMatrix
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s' _ => by ring
  have h2 : ∑ a, σ s a * G.actionValue τ θ i s a =
      ∑ b, G.profileProb (Function.update θ i σ) s b * W b - G.entropyCost τ (θ i s) := by
    unfold actionValue
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hσ, one_mul, hp, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [W, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, smoothedObjective, h2]
  unfold perturbedPayoff expectedPayoff
  simp only [Function.update_self, W, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h3 : ∀ b, G.discount * (G.profileProb (Function.update θ i σ) s b *
      ∑ s', G.transition s b s' * V s') =
      G.profileProb (Function.update θ i σ) s b * (G.discount * ∑ s', G.transition s b s' * V s') :=
    fun b => by ring
  simp only [Finset.mul_sum] at h3
  simp only [h3]
  ring

/-- The continuation payoff of a state is the `θ^i_s`-average of the action values (end of
Section 3.2), and equals `J^i_s(θ^i_s) + C^i(τ; θ^i_s)`. -/
theorem continuationValue_eq_objective {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ)
    (hG : G.Valid) (τ : ℝ) (i : G.Player) (s : G.State) :
    G.continuationValue τ θ i s = G.smoothedObjective τ θ i s (θ i s) + G.entropyCost τ (θ i s) := by
  have h := G.lookahead_update θ τ i (θ i) s (hθ i s).2
  simp only [Function.update_eq_self] at h
  rw [← h]
  exact continuationValue_bellman hθ hG τ i s

theorem continuationValue_eq_sum_actionValue {θ : G.StrategyProfile}
    (hθ : G.IsStrategyProfile θ) (hG : G.Valid) (τ : ℝ) (i : G.Player) (s : G.State) :
    G.continuationValue τ θ i s = ∑ a, θ i s a * G.actionValue τ θ i s a := by
  rw [continuationValue_eq_objective hθ hG]
  simp [smoothedObjective]

/-- The performance difference identity. -/
theorem continuationValue_update_sub {θ : G.StrategyProfile} (hθ : G.IsStrategyProfile θ)
    (hG : G.Valid) (τ : ℝ) (i : G.Player) {σ : G.Strategy} (hσ : G.IsStrategy σ) (s : G.State) :
    G.continuationValue τ (Function.update θ i σ) i s - G.continuationValue τ θ i s =
      ∑ s', (1 - G.discount • G.transitionMatrix (Function.update θ i σ))⁻¹ s s' *
        (G.smoothedObjective τ θ i s' (σ s') - G.smoothedObjective τ θ i s' (θ i s')) := by
  set θ' := Function.update θ i σ
  set N := (1 - G.discount • G.transitionMatrix θ')⁻¹
  set V := G.continuationValue τ θ i
  have hθ' : G.IsStrategyProfile θ' := hθ.update i hσ
  have hNl : N * (1 - G.discount • G.transitionMatrix θ') = 1 :=
    (neumann (isStochastic_transitionMatrix hθ') hG.discount_nonneg hG.discount_lt_one).2.1
  have hd : (fun s' => G.smoothedObjective τ θ i s' (σ s') -
      G.smoothedObjective τ θ i s' (θ i s')) =
      (fun s' => G.perturbedPayoff τ θ' i s') -
        (1 - G.discount • G.transitionMatrix θ') *ᵥ V := by
    funext s'
    have h1 := G.lookahead_update θ τ i σ s' (hσ s').2
    have h2 := continuationValue_eq_objective hθ hG τ i s'
    simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mulVec, dotProduct] at *
    linarith
  have := congrArg (fun v => v s) (congrArg (fun v => N *ᵥ v) hd)
  simp only [mulVec_sub, mulVec_mulVec, hNl, one_mulVec, Pi.sub_apply] at this
  rw [show (∑ s', N s s' * (G.smoothedObjective τ θ i s' (σ s') -
      G.smoothedObjective τ θ i s' (θ i s'))) = (N *ᵥ fun s' =>
        G.smoothedObjective τ θ i s' (σ s') - G.smoothedObjective τ θ i s' (θ i s')) s from rfl,
    this]
  rfl

/-- At an `m`-recall subgame perfect equilibrium of `G^∞_m(τ)`, no mixed action improves the
objective (7) in any state: no one-shot deviation is profitable. -/
theorem objective_le_of_isSPE {τ : ℝ} {θ : G.StrategyProfile} (hG : G.Valid)
    (h : G.IsEpsSPE τ 0 θ) (i : G.Player) (s : G.State) {y : G.Action → ℝ} (hy : G.IsMixed y) :
    G.smoothedObjective τ θ i s y ≤ G.smoothedObjective τ θ i s (θ i s) := by
  set σ : G.Strategy := Function.update (θ i) s y
  have hσ : G.IsStrategy σ := by
    intro t
    by_cases ht : t = s
    · subst ht; simpa [σ] using hy
    · simpa [σ, Function.update_of_ne ht] using h.1 i t
  have hd := continuationValue_update_sub h.1 hG τ i hσ s
  have hle := h.2 i σ hσ s
  rw [hd, Finset.sum_eq_single s] at hle
  · simp only [σ, Function.update_self] at hle
    have hpos := one_le_neumann_diag (isStochastic_transitionMatrix (h.1.update i hσ))
      hG.discount_nonneg hG.discount_lt_one s
    by_contra hc
    push Not at hc
    have : 0 < (1 - G.discount • G.transitionMatrix (Function.update θ i σ))⁻¹ s s *
        (G.smoothedObjective τ θ i s y - G.smoothedObjective τ θ i s (θ i s)) :=
      mul_pos (by linarith) (by linarith)
    linarith
  · intro t _ ht
    simp [σ, Function.update_of_ne ht]
  · simp

/-- If no mixed action improves the objective (7) in any state, `θ` is an `m`-recall subgame
perfect equilibrium of `G^∞_m(τ)`. -/
theorem isSPE_of_objective_le {τ : ℝ} {θ : G.StrategyProfile} (hG : G.Valid)
    (hθ : G.IsStrategyProfile θ)
    (h : ∀ i s y, G.IsMixed y → G.smoothedObjective τ θ i s y ≤ G.smoothedObjective τ θ i s (θ i s)) :
    G.IsSPE τ θ := by
  refine ⟨hθ, fun i σ hσ s => ?_⟩
  rw [continuationValue_update_sub hθ hG τ i hσ s]
  refine Finset.sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos ?_ ?_
  · exact neumann_nonneg (isStochastic_transitionMatrix (hθ.update i hσ)) hG.discount_nonneg
      hG.discount_lt_one s t
  · linarith [h i t (σ t) (hσ t)]

end Instance

end LoopGT.AlgorithmicCollusion
