module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.MixedEquilibriaUnstableRefutation
public import LoopGT.Domains.AlgorithmicCollusion.Proofs

/-!
# Claim `mixed_equilibria_unstable_refutation`: the counterexample in coordinates

`cg` is the counterexample: two players, two actions, recall `1`, discount factor `1/2`, and the
stage payoffs `49, -51, 76, 0` and `0, -18, -6, 0` at the profiles `00, 01, 10, 11`. The profile
number `k` is `pr k`, and `st k` is the state after it.

The file writes the Bellman equation and the action values of `cg` in these coordinates, at every
array, and their derivatives along a line of arrays.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation

open LoopGT.AlgorithmicCollusion Instance Matrix

/-- The stage payoffs of the counterexample at the profiles `00, 01, 10, 11`. -/
def pay : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  ![![![49, -51], ![76, 0]], ![![0, -18], ![-6, 0]]]

/-- The counterexample. -/
abbrev cg : Instance where
  numPlayers := 2
  numActions := 2
  payoff := fun i a => pay i (a 0) (a 1)
  discount := 1 / 2
  recallLength := 1

/-- The profiles `00, 01, 10, 11`. -/
def pr : Fin 4 → Fin 2 → Fin 2 := ![![0, 0], ![0, 1], ![1, 0], ![1, 1]]

/-- The state after the profile `pr k`. -/
def st (k : Fin 4) : cg.State := fun _ => pr k

theorem cg_valid : cg.Valid :=
  ⟨le_rfl, by norm_num, by norm_num, by norm_num⟩

theorem eq_vec (a : Fin 2 → Fin 2) : a = ![a 0, a 1] := by
  funext j; fin_cases j <;> rfl

theorem cg_potential : cg.IsPotentialGame := by
  refine ⟨fun a => (![![-33, -51], ![-6, 0]] : Fin 2 → Fin 2 → ℝ) (a 0) (a 1), ?_⟩
  intro i a b
  obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1, a = ![a0, a1] := ⟨a 0, a 1, eq_vec a⟩
  fin_cases i <;> fin_cases a0 <;> fin_cases a1 <;> fin_cases b <;>
    simp [pay, Function.update] <;> norm_num

theorem pr_surj (a : Fin 2 → Fin 2) : ∃ k, a = pr k := by
  rw [eq_vec a]
  generalize a 0 = x
  generalize a 1 = y
  fin_cases x <;> fin_cases y
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

theorem st_surj (s : cg.State) : ∃ k, s = st k := by
  obtain ⟨k, hk⟩ := pr_surj (s 0)
  refine ⟨k, funext fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  exact hk

theorem pr_injective : Function.Injective pr := by decide

theorem st_injective : Function.Injective st := fun _ _ h =>
  pr_injective (congrFun h 0)

/-- The numbering of the states. -/
def stEquiv : Fin 4 ≃ cg.State :=
  Equiv.ofBijective st ⟨st_injective, fun s => (st_surj s).imp fun _ h => h.symm⟩

/-- The numbering of the profiles. -/
def prEquiv : Fin 4 ≃ cg.Profile :=
  Equiv.ofBijective pr ⟨pr_injective, fun s => (pr_surj s).imp fun _ h => h.symm⟩

theorem sum_state (f : cg.State → ℝ) : ∑ s, f s = ∑ k, f (st k) :=
  (stEquiv.sum_comp f).symm

theorem sum_profile (f : cg.Profile → ℝ) : ∑ a, f a = ∑ k, f (pr k) :=
  (prEquiv.sum_comp f).symm

theorem next_eq (s : cg.State) (k : Fin 4) : cg.next s (pr k) = st k := by
  funext j
  unfold Instance.next
  simp [st]

theorem sum_transition (s : cg.State) (k : Fin 4) (W : cg.State → ℝ) :
    ∑ s', cg.transition s (pr k) s' * W s' = W (st k) := by
  unfold Instance.transition
  simp [next_eq]

theorem profileProb_eq (θ : cg.StrategyProfile) (s : cg.State) (k : Fin 4) :
    cg.profileProb θ s (pr k) = θ 0 s (pr k 0) * θ 1 s (pr k 1) := by
  unfold Instance.profileProb
  exact Fin.prod_univ_two _

theorem transitionMatrix_eq (θ : cg.StrategyProfile) (s : cg.State) (k : Fin 4) :
    cg.transitionMatrix θ s (st k) = θ 0 s (pr k 0) * θ 1 s (pr k 1) := by
  unfold Instance.transitionMatrix
  rw [sum_profile]
  simp only [profileProb_eq, Instance.transition, next_eq, st_injective.eq_iff]
  simp

/-- The product of two mixes with a vector over the profiles. -/
def mix (a b : Fin 2 → ℝ) (W : Fin 4 → ℝ) : ℝ :=
  a 0 * (b 0 * W 0 + b 1 * W 1) + a 1 * (b 0 * W 2 + b 1 * W 3)

/-- The stage payoff of player `i` at the profile number `k`. -/
def payk (i : Fin 2) (k : Fin 4) : ℝ := pay i (pr k 0) (pr k 1)

/-- One step of the Bellman operator of `cg`, at every array. -/
theorem bellman_rhs (τ : ℝ) (θ : cg.StrategyProfile) (i : cg.Player) (s : cg.State)
    (W : cg.State → ℝ) :
    cg.perturbedPayoff τ θ i s + cg.discount * ∑ s', cg.transitionMatrix θ s s' * W s' =
      mix (θ 0 s) (θ 1 s) (fun k => payk i k + W (st k) / 2) - cg.entropyCost τ (θ i s) := by
  unfold Instance.perturbedPayoff Instance.expectedPayoff
  rw [sum_state, sum_profile]
  simp only [profileProb_eq, transitionMatrix_eq, Fin.sum_univ_four, mix, payk]
  simp only [pr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem erase_zero : (Finset.univ : Finset cg.Player).erase 0 = {1} := by
  ext j; fin_cases j <;> simp

theorem erase_one : (Finset.univ : Finset cg.Player).erase 1 = {0} := by
  ext j; fin_cases j <;> simp

theorem actionValue_zero (τ : ℝ) (θ : cg.StrategyProfile) (s : cg.State) (a : Fin 2) :
    cg.actionValue τ θ 0 s a =
      mix (fun x => if x = a then 1 else 0) (θ 1 s)
        (fun k => payk 0 k + cg.continuationValue τ θ 0 (st k) / 2) -
          cg.entropyCost τ (θ 0 s) := by
  unfold Instance.actionValue Instance.deviationProb
  rw [sum_profile]
  simp only [sum_transition, erase_zero, Finset.prod_singleton, Fin.sum_univ_four, mix, payk]
  fin_cases a <;> simp [pr] <;> ring

theorem actionValue_one (τ : ℝ) (θ : cg.StrategyProfile) (s : cg.State) (a : Fin 2) :
    cg.actionValue τ θ 1 s a =
      mix (θ 0 s) (fun x => if x = a then 1 else 0)
        (fun k => payk 1 k + cg.continuationValue τ θ 1 (st k) / 2) -
          cg.entropyCost τ (θ 1 s) := by
  unfold Instance.actionValue Instance.deviationProb
  rw [sum_profile]
  simp only [sum_transition, erase_one, Finset.prod_singleton, Fin.sum_univ_four, mix, payk]
  fin_cases a <;> simp [pr] <;> ring

/-! ## The Bellman equation off the simplex -/

/-- The matrix `Id - δ P_θ`. -/
def resolvent (θ : cg.StrategyProfile) : Matrix cg.State cg.State ℝ :=
  1 - cg.discount • cg.transitionMatrix θ

theorem det_ne_zero {θ : cg.StrategyProfile} (hθ : cg.IsStrategyProfile θ) :
    (resolvent θ).det ≠ 0 :=
  (Matrix.isUnit_det_of_left_inverse (neumann (isStochastic_transitionMatrix hθ)
    cg_valid.discount_nonneg cg_valid.discount_lt_one).2.1).ne_zero

theorem bellman {θ : cg.StrategyProfile} (hdet : (resolvent θ).det ≠ 0) (τ : ℝ) (i : cg.Player)
    (s : cg.State) :
    cg.continuationValue τ θ i s =
      mix (θ 0 s) (θ 1 s) (fun k => payk i k + cg.continuationValue τ θ i (st k) / 2) -
        cg.entropyCost τ (θ i s) := by
  rw [← bellman_rhs]
  have hN : resolvent θ * (resolvent θ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet.isUnit
  have h := congrArg (fun M => (M *ᵥ fun s => cg.perturbedPayoff τ θ i s) s) hN
  simp only [← mulVec_mulVec, one_mulVec] at h
  rw [← h]
  unfold resolvent
  simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [continuationValue]
  simp [mulVec, dotProduct]

/-! ## Differentiability -/

section Diff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : Type*} [Fintype n]
  [DecidableEq n]

theorem differentiableAt_det {A : E → Matrix n n ℝ} {e : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) e) :
    DifferentiableAt ℝ (fun x => (A x).det) e := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_smul ?_ _
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i x => A x (σ i) i)
    fun i _ => (hA (σ i) i).hasFDerivAt).differentiableAt

theorem differentiableAt_inv_mulVec {A : E → Matrix n n ℝ} {r : E → n → ℝ} {e : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) e)
    (hr : ∀ i, DifferentiableAt ℝ (fun x => r x i) e) (hdet : (A e).det ≠ 0) (i : n) :
    DifferentiableAt ℝ (fun x => ((A x)⁻¹ *ᵥ r x) i) e := by
  have h : (fun x => ((A x)⁻¹ *ᵥ r x) i) =
      fun x => ((A x).det)⁻¹ * ∑ j, (A x).adjugate i j * r x j := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [h]
  refine ((differentiableAt_det hA).inv hdet).mul ?_
  refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.mul ?_ (hr j)
  simp only [Matrix.adjugate_apply]
  refine differentiableAt_det fun a b => ?_
  by_cases hab : a = j
  · subst hab
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne hab]
    exact hA a b

end Diff

theorem differentiable_entry (i : cg.Player) (s : cg.State) (a : cg.Action) :
    Differentiable ℝ (fun θ : cg.StrategyProfile => θ i s a) := by
  fun_prop

theorem differentiableAt_resolvent (θ : cg.StrategyProfile) (s s' : cg.State) :
    DifferentiableAt ℝ (fun θ : cg.StrategyProfile => resolvent θ s s') θ := by
  obtain ⟨k, rfl⟩ := st_surj s'
  simp only [resolvent, Matrix.sub_apply, Matrix.smul_apply, transitionMatrix_eq, smul_eq_mul]
  fun_prop

/-- Where the entropy terms are differentiable, so are the continuation payoffs. -/
theorem differentiableAt_value {τ : ℝ} {θ : cg.StrategyProfile} (hdet : (resolvent θ).det ≠ 0)
    (hE : ∀ i s, DifferentiableAt ℝ (fun θ : cg.StrategyProfile => cg.entropyCost τ (θ i s)) θ)
    (i : cg.Player) (s : cg.State) :
    DifferentiableAt ℝ (fun θ => cg.continuationValue τ θ i s) θ := by
  refine differentiableAt_inv_mulVec (differentiableAt_resolvent θ) (fun s => ?_) hdet s
  unfold Instance.perturbedPayoff Instance.expectedPayoff
  refine DifferentiableAt.sub ?_ (hE i s)
  simp only [sum_profile, profileProb_eq]
  fun_prop

theorem hasDerivAt_line (θ v : cg.StrategyProfile) (i : cg.Player) (s : cg.State)
    (a : cg.Action) : HasDerivAt (fun t : ℝ => (θ + t • v) i s a) (v i s a) 0 := by
  have : HasDerivAt (fun t : ℝ => θ i s a + t * v i s a) (1 * v i s a) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _
  simpa using this

theorem hasDerivAt_mix {a b : ℝ → Fin 2 → ℝ} {W : ℝ → Fin 4 → ℝ} {a' b' : Fin 2 → ℝ}
    {W' : Fin 4 → ℝ} {t : ℝ} (ha : ∀ j, HasDerivAt (fun t => a t j) (a' j) t)
    (hb : ∀ j, HasDerivAt (fun t => b t j) (b' j) t)
    (hW : ∀ j, HasDerivAt (fun t => W t j) (W' j) t) :
    HasDerivAt (fun t => mix (a t) (b t) (W t))
      (mix a' (b t) (W t) + mix (a t) b' (W t) + mix (a t) (b t) W') t := by
  unfold mix
  have h := ((ha 0).mul (((hb 0).mul (hW 0)).add ((hb 1).mul (hW 1)))).add
    ((ha 1).mul (((hb 0).mul (hW 2)).add ((hb 1).mul (hW 3))))
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- The derivatives of the continuation payoffs along a line solve the differentiated Bellman
equation. -/
theorem exists_value_deriv {τ : ℝ} {θ : cg.StrategyProfile} (v : cg.StrategyProfile)
    (hdet : (resolvent θ).det ≠ 0)
    (hE : ∀ i s, DifferentiableAt ℝ (fun θ : cg.StrategyProfile => cg.entropyCost τ (θ i s)) θ)
    {E' : cg.Player → cg.State → ℝ}
    (hE' : ∀ i s, HasDerivAt (fun t : ℝ => cg.entropyCost τ ((θ + t • v) i s)) (E' i s) 0) :
    ∃ V' : cg.Player → Fin 4 → ℝ,
      (∀ i k, HasDerivAt (fun t : ℝ => cg.continuationValue τ (θ + t • v) i (st k)) (V' i k) 0) ∧
      ∀ i k, V' i k =
        mix (v 0 (st k)) (θ 1 (st k)) (fun j => payk i j + cg.continuationValue τ θ i (st j) / 2) +
        mix (θ 0 (st k)) (v 1 (st k)) (fun j => payk i j + cg.continuationValue τ θ i (st j) / 2) +
        mix (θ 0 (st k)) (θ 1 (st k)) (fun j => V' i j / 2) - E' i (st k) := by
  have hline : HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
  have hV : ∀ i k, ∃ d, HasDerivAt
      (fun t : ℝ => cg.continuationValue τ (θ + t • v) i (st k)) d 0 := by
    intro i k
    have h := (differentiableAt_value hdet hE i (st k)).hasFDerivAt
    have h' : HasFDerivAt (fun θ => cg.continuationValue τ θ i (st k))
        (fderiv ℝ (fun θ => cg.continuationValue τ θ i (st k)) θ) (θ + (0 : ℝ) • v) := by
      simpa using h
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => θ + t • v) (0 : ℝ) h' hline
    exact ⟨_, h2⟩
  choose V' hV' using hV
  refine ⟨V', hV', fun i k => ?_⟩
  have hcont : ContinuousAt (fun t : ℝ => (resolvent (θ + t • v)).det) 0 := by
    have h1 : ContinuousAt (fun θ => (resolvent θ).det) (θ + (0 : ℝ) • v) := by
      simpa using (differentiableAt_det (differentiableAt_resolvent θ)).continuousAt
    exact ContinuousAt.comp (f := fun t : ℝ => θ + t • v) h1 hline.continuousAt
  have hev : ∀ᶠ t in nhds (0 : ℝ), (resolvent (θ + t • v)).det ≠ 0 :=
    hcont.eventually_ne (by simpa using hdet)
  have hR : HasDerivAt (fun t : ℝ =>
      mix ((θ + t • v) 0 (st k)) ((θ + t • v) 1 (st k))
        (fun j => payk i j + cg.continuationValue τ (θ + t • v) i (st j) / 2) -
          cg.entropyCost τ ((θ + t • v) i (st k))) _ 0 :=
    (hasDerivAt_mix (fun j => hasDerivAt_line θ v 0 (st k) j)
      (fun j => hasDerivAt_line θ v 1 (st k) j)
      (fun j => ((hV' i j).div_const 2).const_add (payk i j))).sub (hE' i (st k))
  have hL := hR.congr_of_eventuallyEq (hev.mono fun t ht => bellman ht τ i (st k))
  have := (hV' i k).unique hL
  simpa using this

end LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation
