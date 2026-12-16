module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PrisonersDilemmaMixedLearnable.Game

/-!
# Claim `prisoners_dilemma_mixed_learnable`: gains and their derivatives

Strategy profiles are written `prof p q`, with the probabilities `p k`, `q k` of `C` of the two
players in the state `st k`. `cX g δ x` and `cY g δ y` are the payoffs of the profiles
`CC, CD, DC, DD` followed by the continuation payoffs `x`, `y`; `gA` and `gB` are the gains of the
two players from `C` over `D`.

`gain_deriv` is the envelope argument: where a player's own change of the mix has no effect of
first order on the continuation payoffs, the gains of each player move only with the mix of the
other. It is used at the equilibrium (`τ = 0`) and at the rest points (`τ > 0`).
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable

open LoopGT.AlgorithmicCollusion Instance Matrix
open LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

variable {g δ : ℝ}

/-! ## Vectors over the profiles -/

/-- The payoffs of the profiles `CC, CD, DC, DD` for player `0`, with the continuation `x`. -/
def cX (g δ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1 + δ * x 0, -g + δ * x 1, 1 + g + δ * x 2, δ * x 3]

/-- The payoffs of the profiles `CC, CD, DC, DD` for player `1`, with the continuation `y`. -/
def cY (g δ : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1 + δ * y 0, 1 + g + δ * y 1, -g + δ * y 2, δ * y 3]

/-- The value of `D` for player `0` if player `1` plays `C` with probability `q`. -/
def lowA (X : Fin 4 → ℝ) (q : ℝ) : ℝ := q * X 2 + (1 - q) * X 3

/-- The value of `D` for player `1` if player `0` plays `C` with probability `p`. -/
def lowB (Y : Fin 4 → ℝ) (p : ℝ) : ℝ := p * Y 1 + (1 - p) * Y 3

/-- The gain of player `0` from `C` over `D` if player `1` plays `C` with probability `q`. -/
def gA (X : Fin 4 → ℝ) (q : ℝ) : ℝ := q * (X 0 - X 2) + (1 - q) * (X 1 - X 3)

/-- The gain of player `1` from `C` over `D` if player `0` plays `C` with probability `p`. -/
def gB (Y : Fin 4 → ℝ) (p : ℝ) : ℝ := p * (Y 0 - Y 1) + (1 - p) * (Y 2 - Y 3)

/-- The cross difference of a vector over the profiles. -/
def cross (X : Fin 4 → ℝ) : ℝ := X 0 - X 1 - X 2 + X 3

/-- The probabilities of the profiles in the state `k`. -/
def wt (p q : Fin 4 → ℝ) (k : Fin 4) : Fin 4 → ℝ :=
  ![p k * q k, p k * (1 - q k), (1 - p k) * q k, (1 - p k) * (1 - q k)]

/-- The coefficients of the gain of player `0`. -/
def l0 (q : Fin 4 → ℝ) (k : Fin 4) : Fin 4 → ℝ := ![q k, 1 - q k, -q k, -(1 - q k)]

/-- The coefficients of the gain of player `1`. -/
def l1 (p : Fin 4 → ℝ) (k : Fin 4) : Fin 4 → ℝ := ![p k, -p k, 1 - p k, -(1 - p k)]

/-- The effect of the mix of player `1` on the value of player `0` in the state `k`. -/
def e0 (X p : Fin 4 → ℝ) (k : Fin 4) : ℝ := p k * (X 0 - X 1) + (1 - p k) * (X 2 - X 3)

/-- The effect of the mix of player `0` on the value of player `1` in the state `k`. -/
def e1 (Y q : Fin 4 → ℝ) (k : Fin 4) : ℝ := q k * (Y 0 - Y 2) + (1 - q k) * (Y 1 - Y 3)

/-- `∑ j, a j * b j`, written out. -/
def dot (a b : Fin 4 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

/-- The coefficient of the mix of player `1` after `CD` in the gain of player `0` after `CD`. -/
def slope0 (g δ : ℝ) (x p q : Fin 4 → ℝ) : ℝ :=
  cross (cX g δ x) + δ * l0 q 1 1 * e0 (cX g δ x) p 1 / (1 - δ * wt p q 1 1)

/-- The coefficient of the mix of player `0` after `CD` in the gain of player `1` after `CD`. -/
def slope1 (g δ : ℝ) (y p q : Fin 4 → ℝ) : ℝ :=
  cross (cY g δ y) + δ * l1 p 1 1 * e1 (cY g δ y) q 1 / (1 - δ * wt p q 1 1)

/-! ## Strategy profiles -/

theorem sum_action (f : (pd g δ).Action → ℝ) : ∑ a, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

theorem symm_st (k : Fin 4) : (stEquiv (g := g) (δ := δ)).symm (st k) = k :=
  stEquiv.symm_apply_apply k

/-- The strategy profile with the probabilities `p`, `q` of `C`. -/
def prof (p q : Fin 4 → ℝ) : (pd g δ).StrategyProfile := fun i s a =>
  if a = 0 then (if i = 0 then p (stEquiv.symm s) else q (stEquiv.symm s))
  else 1 - (if i = 0 then p (stEquiv.symm s) else q (stEquiv.symm s))

theorem prof_vals (p q : Fin 4 → ℝ) (k : Fin 4) :
    prof (g := g) (δ := δ) p q 0 (st k) 0 = p k ∧
      prof (g := g) (δ := δ) p q 0 (st k) 1 = 1 - p k ∧
        prof (g := g) (δ := δ) p q 1 (st k) 0 = q k ∧
          prof (g := g) (δ := δ) p q 1 (st k) 1 = 1 - q k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [prof, symm_st]

/-- Every strategy profile is a `prof`. -/
theorem eq_prof {θ : (pd g δ).StrategyProfile} (h : (pd g δ).IsStrategyProfile θ) :
    θ = prof (fun k => θ 0 (st k) 0) fun k => θ 1 (st k) 0 := by
  funext i s a
  obtain ⟨k, rfl⟩ := st_surj s
  obtain ⟨a0, a1, a2, a3⟩ := prof_vals (g := g) (δ := δ) (fun k => θ 0 (st k) 0)
    (fun k => θ 1 (st k) 0) k
  have h0 := (h 0 (st k)).2
  have h1 := (h 1 (st k)).2
  rw [sum_action] at h0 h1
  fin_cases i <;> fin_cases a
  · exact a0.symm
  · exact (eq_sub_of_add_eq' h0).trans a1.symm
  · exact a2.symm
  · exact (eq_sub_of_add_eq' h1).trans a3.symm

theorem prof_isStrategyProfile {p q : Fin 4 → ℝ} (p0 : ∀ k, 0 ≤ p k) (p1 : ∀ k, p k ≤ 1)
    (q0 : ∀ k, 0 ≤ q k) (q1 : ∀ k, q k ≤ 1) : (pd g δ).IsStrategyProfile (prof p q) := by
  intro i s
  obtain ⟨k, rfl⟩ := st_surj s
  obtain ⟨a0, a1, a2, a3⟩ := prof_vals (g := g) (δ := δ) p q k
  fin_cases i
  · refine ⟨fun a => ?_, ?_⟩
    · fin_cases a
      · exact (p0 k).trans_eq a0.symm
      · exact (sub_nonneg.2 (p1 k)).trans_eq a1.symm
    · exact (sum_action _).trans ((congrArg₂ (· + ·) a0 a1).trans (by ring))
  · refine ⟨fun a => ?_, ?_⟩
    · fin_cases a
      · exact (q0 k).trans_eq a2.symm
      · exact (sub_nonneg.2 (q1 k)).trans_eq a3.symm
    · exact (sum_action _).trans ((congrArg₂ (· + ·) a2 a3).trans (by ring))

theorem payk_vals (g : ℝ) : payk g 0 0 = 1 ∧ payk g 0 1 = -g ∧ payk g 0 2 = 1 + g ∧
    payk g 0 3 = 0 ∧ payk g 1 0 = 1 ∧ payk g 1 1 = 1 + g ∧ payk g 1 2 = -g ∧ payk g 1 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [payk, pr, pdStagePayoff]

theorem entropy_vals (τ : ℝ) (p q : Fin 4 → ℝ) (k : Fin 4) :
    (pd g δ).entropyCost τ (prof p q 0 (st k)) =
        τ * (p k * Real.log (p k) + (1 - p k) * Real.log (1 - p k)) ∧
      (pd g δ).entropyCost τ (prof p q 1 (st k)) =
        τ * (q k * Real.log (q k) + (1 - q k) * Real.log (1 - q k)) := by
  obtain ⟨a0, a1, a2, a3⟩ := prof_vals (g := g) (δ := δ) p q k
  unfold Instance.entropyCost
  rw [sum_action, sum_action, a0, a1, a2, a3]
  exact ⟨rfl, rfl⟩

/-! ## Values and gains -/

/-- The gain of player `i` from `C` over `D` in the state `st k`. -/
def gain (τ : ℝ) (θ : (pd g δ).StrategyProfile) (i : Fin 2) (k : Fin 4) : ℝ :=
  (pd g δ).actionValue τ θ i (st k) 0 - (pd g δ).actionValue τ θ i (st k) 1

/-- The continuation payoffs of `prof p q` are the solution of the Bellman equation. -/
theorem value_of_bellman (h0 : 0 ≤ δ) (h1 : δ < 1) {τ : ℝ} {p q x y : Fin 4 → ℝ}
    (hθ : (pd g δ).IsStrategyProfile (prof p q))
    (hx : ∀ k, x k = lowA (cX g δ x) (q k) + p k * gA (cX g δ x) (q k) -
      τ * (p k * Real.log (p k) + (1 - p k) * Real.log (1 - p k)))
    (hy : ∀ k, y k = lowB (cY g δ y) (p k) + q k * gB (cY g δ y) (p k) -
      τ * (q k * Real.log (q k) + (1 - q k) * Real.log (1 - q k))) (k : Fin 4) :
    (pd g δ).continuationValue τ (prof p q) 0 (st k) = x k ∧
      (pd g δ).continuationValue τ (prof p q) 1 (st k) = y k := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := payk_vals g
  have v0 : (pd g δ).continuationValue τ (prof p q) 0 = fun s => x (stEquiv.symm s) := by
    refine continuationValue_eq_of_bellman (pd_valid' h0 h1) hθ τ 0 fun s => ?_
    obtain ⟨j, rfl⟩ := st_surj s
    rw [bellman_rhs, (entropy_vals τ p q j).1]
    obtain ⟨c0, c1, c2, c3⟩ := prof_vals (g := g) (δ := δ) p q j
    simp only [mix, c0, c1, c2, c3, symm_st, a0, a1, a2, a3]
    have h := hx j
    simp only [lowA, gA, cX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have v1 : (pd g δ).continuationValue τ (prof p q) 1 = fun s => y (stEquiv.symm s) := by
    refine continuationValue_eq_of_bellman (pd_valid' h0 h1) hθ τ 1 fun s => ?_
    obtain ⟨j, rfl⟩ := st_surj s
    rw [bellman_rhs, (entropy_vals τ p q j).2]
    obtain ⟨c0, c1, c2, c3⟩ := prof_vals (g := g) (δ := δ) p q j
    simp only [mix, c0, c1, c2, c3, symm_st, b0, b1, b2, b3]
    have h := hy j
    simp only [lowB, gB, cY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  rw [v0, v1]
  simp [symm_st]

/-- The continuation payoffs of a strategy profile solve the Bellman equation. -/
theorem bellman_prof (h0 : 0 ≤ δ) (h1 : δ < 1) (τ : ℝ) {p q x y : Fin 4 → ℝ}
    (hθ : (pd g δ).IsStrategyProfile (prof p q))
    (hx : ∀ k, (pd g δ).continuationValue τ (prof p q) 0 (st k) = x k)
    (hy : ∀ k, (pd g δ).continuationValue τ (prof p q) 1 (st k) = y k) (k : Fin 4) :
    x k = lowA (cX g δ x) (q k) + p k * gA (cX g δ x) (q k) -
        τ * (p k * Real.log (p k) + (1 - p k) * Real.log (1 - p k)) ∧
      y k = lowB (cY g δ y) (p k) + q k * gB (cY g δ y) (p k) -
        τ * (q k * Real.log (q k) + (1 - q k) * Real.log (1 - q k)) := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := payk_vals g
  obtain ⟨c0, c1, c2, c3⟩ := prof_vals (g := g) (δ := δ) p q k
  have b := fun i => bellman (det_ne_zero h0 h1 hθ) τ i (st k)
  have b' := b 0
  have b'' := b 1
  rw [(entropy_vals τ p q k).1] at b'
  rw [(entropy_vals τ p q k).2] at b''
  simp only [mix, c0, c1, c2, c3, hx, hy, a0, a1, a2, a3, b0, b1, b2, b3] at b' b''
  simp only [lowA, gA, cX, lowB, gB, cY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor
  · linear_combination b'
  · linear_combination b''

theorem gain_zero (τ : ℝ) (θ : (pd g δ).StrategyProfile) (k : Fin 4) :
    gain τ θ 0 k =
      θ 1 (st k) 0 * (cX g δ (fun j => (pd g δ).continuationValue τ θ 0 (st j)) 0 -
          cX g δ (fun j => (pd g δ).continuationValue τ θ 0 (st j)) 2) +
        θ 1 (st k) 1 * (cX g δ (fun j => (pd g δ).continuationValue τ θ 0 (st j)) 1 -
          cX g δ (fun j => (pd g δ).continuationValue τ θ 0 (st j)) 3) := by
  obtain ⟨a0, a1, a2, a3, -⟩ := payk_vals g
  unfold gain
  rw [actionValue_zero, actionValue_zero]
  simp only [mix, cX, a0, a1, a2, a3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp
  ring

theorem gain_one (τ : ℝ) (θ : (pd g δ).StrategyProfile) (k : Fin 4) :
    gain τ θ 1 k =
      θ 0 (st k) 0 * (cY g δ (fun j => (pd g δ).continuationValue τ θ 1 (st j)) 0 -
          cY g δ (fun j => (pd g δ).continuationValue τ θ 1 (st j)) 1) +
        θ 0 (st k) 1 * (cY g δ (fun j => (pd g δ).continuationValue τ θ 1 (st j)) 2 -
          cY g δ (fun j => (pd g δ).continuationValue τ θ 1 (st j)) 3) := by
  obtain ⟨-, -, -, -, b0, b1, b2, b3⟩ := payk_vals g
  unfold gain
  rw [actionValue_one, actionValue_one]
  simp only [mix, cY, b0, b1, b2, b3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp
  ring

/-- The gains of `prof p q` with the continuation payoffs `x`, `y`. -/
theorem gain_prof {τ : ℝ} {p q x y : Fin 4 → ℝ}
    (hx : ∀ k, (pd g δ).continuationValue τ (prof p q) 0 (st k) = x k)
    (hy : ∀ k, (pd g δ).continuationValue τ (prof p q) 1 (st k) = y k) (k : Fin 4) :
    gain τ (prof (g := g) (δ := δ) p q) 0 k = gA (cX g δ x) (q k) ∧
      gain τ (prof (g := g) (δ := δ) p q) 1 k = gB (cY g δ y) (p k) := by
  obtain ⟨c0, c1, c2, c3⟩ := prof_vals (g := g) (δ := δ) p q k
  rw [gain_zero, gain_one, c0, c1, c2, c3]
  simp only [hx, hy]
  exact ⟨rfl, rfl⟩

/-! ## The envelope argument -/

/-- The derivatives of the gains along a tangent direction `v`, at a strategy profile `prof p q`
with the continuation payoffs `x`, `y` where no player's own change of the mix moves her
continuation payoffs to first order (`o0`, `o1`). -/
theorem gain_deriv (h0 : 0 ≤ δ) (h1 : δ < 1) {τ : ℝ} {p q x y : Fin 4 → ℝ}
    (hθ : (pd g δ).IsStrategyProfile (prof p q))
    (hx : ∀ k, (pd g δ).continuationValue τ (prof p q) 0 (st k) = x k)
    (hy : ∀ k, (pd g δ).continuationValue τ (prof p q) 1 (st k) = y k)
    (hE : ∀ i s, DifferentiableAt ℝ
      (fun θ : (pd g δ).StrategyProfile => (pd g δ).entropyCost τ (θ i s)) (prof p q))
    {v : (pd g δ).StrategyProfile} (hv : v ∈ tangentSpace (pd g δ))
    {E' : (pd g δ).Player → (pd g δ).State → ℝ}
    (hE' : ∀ i s, HasDerivAt
      (fun t : ℝ => (pd g δ).entropyCost τ ((prof (g := g) (δ := δ) p q + t • v) i s)) (E' i s) 0)
    (o0 : ∀ k, v 0 (st k) 0 * gA (cX g δ x) (q k) = E' 0 (st k))
    (o1 : ∀ k, v 1 (st k) 0 * gB (cY g δ y) (p k) = E' 1 (st k)) :
    ∃ dx dy : Fin 4 → ℝ,
      (∀ k, dx k = v 1 (st k) 0 * e0 (cX g δ x) p k + δ * dot (wt p q k) dx) ∧
      (∀ k, dy k = v 0 (st k) 0 * e1 (cY g δ y) q k + δ * dot (wt p q k) dy) ∧
      (∀ k, HasDerivAt (fun t : ℝ => gain τ (prof p q + t • v) 0 k)
        (v 1 (st k) 0 * cross (cX g δ x) + δ * dot (l0 q k) dx) 0) ∧
      (∀ k, HasDerivAt (fun t : ℝ => gain τ (prof p q + t • v) 1 k)
        (v 0 (st k) 0 * cross (cY g δ y) + δ * dot (l1 p k) dy) 0) := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := payk_vals g
  have hv1 : ∀ i k, v i (st k) 1 = -v i (st k) 0 := fun i k => by
    have := hv i (st k)
    rw [sum_action] at this
    linarith
  obtain ⟨V', hV', hVeq⟩ := exists_value_deriv v (det_ne_zero h0 h1 hθ) hE hE'
  refine ⟨V' 0, V' 1, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · obtain ⟨c0, c1, c2, c3⟩ := prof_vals (g := g) (δ := δ) p q k
    have o := o0 k
    rw [hVeq 0 k]
    simp only [mix, hx, hv1, c0, c1, c2, c3, a0, a1, a2, a3]
    simp only [gA, cX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at o
    simp only [e0, wt, cX, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination o
  · obtain ⟨c0, c1, c2, c3⟩ := prof_vals (g := g) (δ := δ) p q k
    have o := o1 k
    rw [hVeq 1 k]
    simp only [mix, hy, hv1, c0, c1, c2, c3, b0, b1, b2, b3]
    simp only [gB, cY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at o
    simp only [e1, wt, cY, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination o
  · obtain ⟨c0, c1, c2, c3⟩ := prof_vals (g := g) (δ := δ) p q k
    have hc : ∀ j, HasDerivAt (fun t : ℝ => cX g δ
        (fun j => (pd g δ).continuationValue τ (prof p q + t • v) 0 (st j)) j)
        (δ * V' 0 j) 0 := by
      intro j
      fin_cases j
      · exact ((hV' 0 0).const_mul δ).const_add 1
      · exact ((hV' 0 1).const_mul δ).const_add (-g)
      · exact ((hV' 0 2).const_mul δ).const_add (1 + g)
      · exact (hV' 0 3).const_mul δ
    have h := ((hasDerivAt_line (prof p q) v 1 (st k) 0).fun_mul ((hc 0).fun_sub (hc 2))).fun_add
      ((hasDerivAt_line (prof p q) v 1 (st k) 1).fun_mul ((hc 1).fun_sub (hc 3)))
    have h' : HasDerivAt (fun t : ℝ => gain τ (prof p q + t • v) 0 k) _ 0 :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => gain_zero τ _ k)
    refine h'.congr_deriv ?_
    simp only [zero_smul, add_zero, hx, hv1, c2, c3]
    simp only [cross, l0, dot, cX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · obtain ⟨c0, c1, c2, c3⟩ := prof_vals (g := g) (δ := δ) p q k
    have hc : ∀ j, HasDerivAt (fun t : ℝ => cY g δ
        (fun j => (pd g δ).continuationValue τ (prof p q + t • v) 1 (st j)) j)
        (δ * V' 1 j) 0 := by
      intro j
      fin_cases j
      · exact ((hV' 1 0).const_mul δ).const_add 1
      · exact ((hV' 1 1).const_mul δ).const_add (1 + g)
      · exact ((hV' 1 2).const_mul δ).const_add (-g)
      · exact (hV' 1 3).const_mul δ
    have h := ((hasDerivAt_line (prof p q) v 0 (st k) 0).fun_mul ((hc 0).fun_sub (hc 1))).fun_add
      ((hasDerivAt_line (prof p q) v 0 (st k) 1).fun_mul ((hc 2).fun_sub (hc 3)))
    have h' : HasDerivAt (fun t : ℝ => gain τ (prof p q + t • v) 1 k) _ 0 :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => gain_one τ _ k)
    refine h'.congr_deriv ?_
    simp only [zero_smul, add_zero, hy, hv1, c0, c1]
    simp only [cross, l1, dot, cY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-! ## Rest points and the equilibrium in coordinates -/

/-- The system of a rest point of (SBRD) at `τ`: `x`, `y` are the continuation payoffs and `p`,
`q` the probabilities of `C`. -/
structure RestSys (g δ τ : ℝ) (x y p q : Fin 4 → ℝ) : Prop where
  p0 : ∀ k, 0 < p k
  p1 : ∀ k, p k < 1
  q0 : ∀ k, 0 < q k
  q1 : ∀ k, q k < 1
  hp : ∀ k, gA (cX g δ x) (q k) = τ * (Real.log (p k) - Real.log (1 - p k))
  hx : ∀ k, x k = lowA (cX g δ x) (q k) - τ * Real.log (1 - p k)
  hq : ∀ k, gB (cY g δ y) (p k) = τ * (Real.log (q k) - Real.log (1 - q k))
  hy : ∀ k, y k = lowB (cY g δ y) (p k) - τ * Real.log (1 - q k)

/-- The probabilities of `C` of player `0` at the equilibrium. -/
def eqP (a : ℝ) : Fin 4 → ℝ := ![1, a, 0, 0]

/-- The continuation payoffs of player `0` at the equilibrium. -/
def eqX (g δ b : ℝ) : Fin 4 → ℝ := ![1 / (1 - δ), b * (1 + g), 0, 0]

/-- The continuation payoffs of player `1` at the equilibrium. -/
def eqY (g δ a : ℝ) : Fin 4 → ℝ := ![1 / (1 - δ), a * (1 / (1 - δ)) - (1 - a) * g, 0, 0]

/-- The probabilities `a`, `b` of `C` after `CD` at the equilibrium: the two equations of
indifference, the strict incentives in the other states, and the signs of the two slopes. -/
structure EqSys (g δ a b : ℝ) : Prop where
  g0 : 0 < g
  d0 : 0 ≤ δ
  d1 : δ < 1
  a0 : 1 / 2 < a
  a1 : a < 1
  b0 : 0 < b
  b1 : b < 1
  /-- Both players are indifferent after `CD`. -/
  indA : gA (cX g δ (eqX g δ b)) b = 0
  indB : gB (cY g δ (eqY g δ a)) a = 0
  /-- `C` is strictly better after `CC`. -/
  ccA : 0 < gA (cX g δ (eqX g δ b)) 1
  ccB : 0 < gB (cY g δ (eqY g δ a)) 1
  /-- `D` is strictly better after `DC` and `DD`. -/
  ddA : gA (cX g δ (eqX g δ b)) 0 < 0
  ddB : gB (cY g δ (eqY g δ a)) 0 < 0
  /-- The two slopes have opposite signs. -/
  sA : 0 < slope0 g δ (eqX g δ b) (eqP a) (eqP b)
  sB : slope1 g δ (eqY g δ a) (eqP a) (eqP b) < 0

end LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable
