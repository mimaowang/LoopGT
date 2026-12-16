module

public import LoopGT.Domains.AlgorithmicCollusion.Claims.PrisonersDilemmaMixedLearnable.Coord

/-!
# Claim `prisoners_dilemma_mixed_learnable`: real inequalities

`lin_bound` bounds the solution of the differentiated Bellman equation: after `CD` (state `1`) the
change of a player's gain is a multiple of the change of the other player's mix, up to a remainder.
`quad_neg` is the weighted quadratic form of the Jacobian, which is negative definite when the two
multiples have opposite signs. `eventually_small` gives its conditions for small `τ`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable

open LoopGT.AlgorithmicCollusion Instance Matrix Filter Topology
open LoopGT.AlgorithmicCollusion.Challenges.MixedEquilibriaUnstable

variable {g δ a b : ℝ}

/-- The size of a change in the three states in which the players do not mix. -/
def off (d : Fin 4 → ℝ) : ℝ := |d 0| + |d 2| + |d 3|

theorem off_nonneg (d : Fin 4 → ℝ) : 0 ≤ off d := by
  unfold off; positivity

theorem abs_le_off {d : Fin 4 → ℝ} {k : Fin 4} (hk : k ≠ 1) : |d k| ≤ off d := by
  unfold off
  have := abs_nonneg (d 0)
  have := abs_nonneg (d 2)
  have := abs_nonneg (d 3)
  fin_cases k <;> simp at hk ⊢ <;> linarith

theorem abs_le_off_add {d : Fin 4 → ℝ} (k : Fin 4) : |d k| ≤ off d + |d 1| := by
  by_cases hk : k = 1
  · subst hk; linarith [off_nonneg d]
  · linarith [abs_le_off (d := d) hk, abs_nonneg (d 1)]

theorem off_sq_le (d : Fin 4 → ℝ) : off d ^ 2 ≤ 3 * (d 0 ^ 2 + d 2 ^ 2 + d 3 ^ 2) := by
  unfold off
  rw [← sq_abs (d 0), ← sq_abs (d 2), ← sq_abs (d 3)]
  nlinarith [sq_nonneg (|d 0| - |d 2|), sq_nonneg (|d 0| - |d 3|), sq_nonneg (|d 2| - |d 3|)]

theorem abs_dot_le (a b : Fin 4 → ℝ) :
    |dot a b| ≤ |a 0| * |b 0| + |a 1| * |b 1| + |a 2| * |b 2| + |a 3| * |b 3| := by
  unfold dot
  rw [← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul]
  refine (abs_add_le _ _).trans ?_
  gcongr
  refine (abs_add_le _ _).trans ?_
  gcongr
  exact abs_add_le _ _

/-- Bounds for the solution `dz` of the differentiated Bellman equation, with
`D = 1 / (1 - δ)`. -/
theorem value_bound {E D : ℝ} (h0 : 0 ≤ δ) (hE : 0 ≤ E) (hD : D * (1 - δ) = 1)
    (hD1 : 1 ≤ D) {dz dm e : Fin 4 → ℝ} {w : Fin 4 → Fin 4 → ℝ} {ε : ℝ}
    (hdz : ∀ k, dz k = dm k * e k + δ * dot (w k) dz) (he : ∀ k, |e k| ≤ E)
    (hw0 : ∀ k j, 0 ≤ w k j) (hw1 : ∀ k, w k 0 + w k 1 + w k 2 + w k 3 = 1)
    (hw2 : ∀ k, k ≠ 1 → w k 1 ≤ ε) (hε0 : 0 ≤ ε) :
    ∃ M : ℝ, 0 ≤ M ∧ M ≤ D ^ 2 * E * (off dm + ε * |dm 1|) ∧ (∀ k, k ≠ 1 → |dz k| ≤ M) ∧
      |dz 1| ≤ D * E * |dm 1| + M := by
  set M := max (max |dz 0| |dz 2|) |dz 3|
  have m0 : |dz 0| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : |dz 2| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : |dz 3| ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans m0
  have hD0 : 0 < D := by linarith
  have key : ∀ k, |dz k| ≤ E * |dm k| + δ * ((1 - w k 1) * M + w k 1 * |dz 1|) := by
    intro k
    have t1 : |dm k * e k| ≤ E * |dm k| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (he k) (abs_nonneg _)
    have s0 := mul_le_mul_of_nonneg_left m0 (hw0 k 0)
    have s2 := mul_le_mul_of_nonneg_left m2 (hw0 k 2)
    have s3 := mul_le_mul_of_nonneg_left m3 (hw0 k 3)
    have t2 : |dot (w k) dz| ≤ (1 - w k 1) * M + w k 1 * |dz 1| := by
      refine (abs_dot_le _ _).trans ?_
      rw [abs_of_nonneg (hw0 k 0), abs_of_nonneg (hw0 k 1), abs_of_nonneg (hw0 k 2),
        abs_of_nonneg (hw0 k 3)]
      have e1 : 1 - w k 1 = w k 0 + w k 2 + w k 3 := by linarith [hw1 k]
      rw [e1]
      linarith
    have h1 : |dz k| ≤ |dm k * e k| + |δ * dot (w k) dz| := by
      conv_lhs => rw [hdz k]
      exact abs_add_le _ _
    rw [abs_mul δ, abs_of_nonneg h0] at h1
    linarith [mul_le_mul_of_nonneg_left t2 h0]
  have hmem : ∀ k, k ≠ 1 → |dz k| ≤ M := by
    intro k hk
    fin_cases k
    · exact m0
    · simp at hk
    · exact m2
    · exact m3
  have hP := abs_nonneg (dm 1)
  have hO := off_nonneg dm
  have hDE : 0 ≤ D * E := by positivity
  -- from a bound by a discounted copy of `x` to a bound for `x`
  have solve : ∀ {x B : ℝ}, x ≤ B + δ * x → x ≤ D * B := by
    intro x B h
    have := mul_le_mul_of_nonneg_left (show x * (1 - δ) ≤ B by linarith) hD0.le
    calc x = D * (x * (1 - δ)) := by linear_combination -x * hD
      _ ≤ _ := this
  have hmax : ∀ {B : ℝ}, (∀ k, k ≠ 1 → |dz k| ≤ B) → M ≤ B := fun h =>
    max_le (max_le (h 0 (by decide)) (h 2 (by decide))) (h 3 (by decide))
  rcases le_total |dz 1| M with hc | hc
  · refine ⟨M, hM0, ?_, hmem, by linarith [mul_nonneg hDE hP]⟩
    have h1 : M ≤ D * (E * off dm) := solve <| hmax fun k hk => by
      have h2 := mul_le_mul_of_nonneg_left hc (hw0 k 1)
      have h3 : δ * ((1 - w k 1) * M + w k 1 * |dz 1|) ≤ δ * M :=
        mul_le_mul_of_nonneg_left (by linarith) h0
      linarith [key k, mul_le_mul_of_nonneg_left (abs_le_off (d := dm) hk) hE]
    have h2 : D * E * off dm ≤ D * (D * E * off dm) :=
      le_mul_of_one_le_left (by positivity) hD1
    have h3 : 0 ≤ D ^ 2 * E * (ε * |dm 1|) := by positivity
    linarith
  · have hw11 : w 1 1 ≤ 1 := by linarith [hw1 1, hw0 1 0, hw0 1 2, hw0 1 3]
    have z1 : |dz 1| ≤ D * (E * |dm 1|) := solve <| by
      have h2 := mul_le_mul_of_nonneg_left hc (sub_nonneg.2 hw11)
      have h3 : δ * ((1 - w 1 1) * M + w 1 1 * |dz 1|) ≤ δ * |dz 1| :=
        mul_le_mul_of_nonneg_left (by linarith) h0
      linarith [key 1]
    refine ⟨M, hM0, ?_, hmem, by linarith⟩
    have h1 : M ≤ D * (E * off dm + ε * (D * (E * |dm 1|))) := solve <| hmax fun k hk => by
      have h2 : w k 1 * |dz 1| ≤ ε * (D * (E * |dm 1|)) :=
        mul_le_mul (hw2 k hk) z1 (abs_nonneg _) hε0
      have h4 : (1 - w k 1) * M ≤ 1 * M :=
        mul_le_mul_of_nonneg_right (by linarith [hw0 k 1]) hM0
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h4 h2) h0
      have h5 : 0 ≤ (1 - δ) * (ε * (D * (E * |dm 1|))) :=
        mul_nonneg (by nlinarith) (by positivity)
      linarith [key k, mul_le_mul_of_nonneg_left (abs_le_off (d := dm) hk) hE]
    have h2 : D * E * off dm ≤ D * (D * E * off dm) :=
      le_mul_of_one_le_left (by positivity) hD1
    linarith

/-- The change of the gain of a player: after `CD` it is a multiple of `dm 1` up to a small
remainder. -/
theorem lin_bound {E : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (hE : 0 ≤ E) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {dz dm e : Fin 4 → ℝ} {w l : Fin 4 → Fin 4 → ℝ} {ε κ : ℝ},
      (∀ k, dz k = dm k * e k + δ * dot (w k) dz) → (∀ k, |e k| ≤ E) → (∀ k j, 0 ≤ w k j) →
      (∀ k, w k 0 + w k 1 + w k 2 + w k 3 = 1) → (∀ k, k ≠ 1 → w k 1 ≤ ε) → 0 ≤ ε → ε ≤ 1 →
      (∀ k j, |l k j| ≤ 1) → |κ| ≤ E →
      |dm 1 * κ + δ * dot (l 1) dz - (κ + δ * l 1 1 * e 1 / (1 - δ * w 1 1)) * dm 1| ≤
          K * (off dm + ε * |dm 1|) ∧
        (∀ k, |dm k * κ + δ * dot (l k) dz| ≤ K * (off dm + |dm 1|)) ∧
          ∀ k, |dz k| ≤ K * (off dm + |dm 1|) := by
  set D := 1 / (1 - δ)
  have hpos : 0 < 1 - δ := by linarith
  have hD : D * (1 - δ) = 1 := one_div_mul_cancel hpos.ne'
  have hD1 : 1 ≤ D := by
    rw [le_div_iff₀ hpos]; linarith
  have d2 : D ≤ D ^ 2 := by nlinarith
  have d3 : D ^ 2 ≤ D ^ 3 := by nlinarith
  refine ⟨1 + 6 * (D ^ 3 * E), by nlinarith [show 0 ≤ D ^ 3 * E by positivity], ?_⟩
  intro dz dm e w l ε κ hdz he hw0 hw1 hw2 hε0 hε1 hl hκ
  obtain ⟨M, hM0, hM, hk, h2⟩ := value_bound h0 hE hD hD1 hdz he hw0 hw1 hw2 hε0
  have hO := off_nonneg dm
  have hP := abs_nonneg (dm 1)
  have hA : 0 ≤ off dm + ε * |dm 1| := by positivity
  have hB : 0 ≤ off dm + |dm 1| := by positivity
  have hAB : off dm + ε * |dm 1| ≤ off dm + |dm 1| := by
    linarith [mul_le_mul_of_nonneg_right hε1 hP]
  have e1 : E ≤ D ^ 3 * E := le_mul_of_one_le_left hE (by linarith)
  have e2 : D * E ≤ D ^ 3 * E := mul_le_mul_of_nonneg_right (by linarith) hE
  have e3 : D ^ 2 * E ≤ D ^ 3 * E := mul_le_mul_of_nonneg_right d3 hE
  have hMB : M ≤ D ^ 3 * E * (off dm + |dm 1|) :=
    hM.trans (mul_le_mul e3 hAB hA (by positivity))
  have hPB : D * E * |dm 1| ≤ D ^ 3 * E * (off dm + |dm 1|) :=
    mul_le_mul e2 (by linarith) hP (by positivity)
  have h0' := hk 0 (by decide)
  have h2' := hk 2 (by decide)
  have h3' := hk 3 (by decide)
  have hlz : ∀ k j {B : ℝ}, |dz j| ≤ B → |l k j| * |dz j| ≤ B := fun k j B hB =>
    (mul_le_of_le_one_left (abs_nonneg _) (hl k j)).trans hB
  have hδabs : ∀ {x B : ℝ}, |x| ≤ B → |δ * x| ≤ B := fun {x B} hx => by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1.le).trans hx
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · have hw11 : w 1 1 ≤ 1 := by linarith [hw1 1, hw0 1 0, hw0 1 2, hw0 1 3]
    have hden : 1 - δ ≤ 1 - δ * w 1 1 := by
      linarith [mul_le_of_le_one_right h0 hw11]
    have hden0 : 0 < 1 - δ * w 1 1 := by linarith
    set R := w 1 0 * dz 0 + w 1 2 * dz 2 + w 1 3 * dz 3
    have hdz1 : dz 1 = (dm 1 * e 1 + δ * R) / (1 - δ * w 1 1) := by
      rw [eq_div_iff hden0.ne']
      have := hdz 1
      unfold dot at this
      linear_combination this
    have hR : |R| ≤ M := by
      have t : ∀ j, |dz j| ≤ M → |w 1 j * dz j| ≤ w 1 j * M := fun j hj => by
        rw [abs_mul, abs_of_nonneg (hw0 1 j)]
        exact mul_le_mul_of_nonneg_left hj (hw0 1 j)
      calc |R| ≤ |w 1 0 * dz 0| + |w 1 2 * dz 2| + |w 1 3 * dz 3| := abs_add_three _ _ _
        _ ≤ w 1 0 * M + w 1 2 * M + w 1 3 * M := by linarith [t 0 h0', t 2 h2', t 3 h3']
        _ = (1 - w 1 1) * M := by rw [← hw1 1]; ring
        _ ≤ M := mul_le_of_le_one_left hM0 (by linarith [hw0 1 1])
    have hq : |δ * R / (1 - δ * w 1 1)| ≤ D * M := by
      rw [abs_div, abs_of_pos hden0, div_le_iff₀ hden0]
      calc |δ * R| ≤ M := hδabs hR
        _ = D * M * (1 - δ) := by linear_combination -M * hD
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
    have eq : dm 1 * κ + δ * dot (l 1) dz - (κ + δ * l 1 1 * e 1 / (1 - δ * w 1 1)) * dm 1 =
        δ * (l 1 0 * dz 0 + l 1 2 * dz 2 + l 1 3 * dz 3 +
          l 1 1 * (δ * R / (1 - δ * w 1 1))) := by
      unfold dot
      rw [hdz1]
      field_simp
      ring
    rw [eq]
    have b1 : |l 1 0 * dz 0 + l 1 2 * dz 2 + l 1 3 * dz 3| ≤ 3 * M := by
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      linarith [hlz 1 0 h0', hlz 1 2 h2', hlz 1 3 h3']
    have b2 : |l 1 1 * (δ * R / (1 - δ * w 1 1))| ≤ D * M := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hl 1 1)).trans hq
    refine (hδabs ((abs_add_le _ _).trans (add_le_add b1 b2))).trans ?_
    have b3 : 3 * M + D * M ≤ 4 * (D * M) := by nlinarith
    have b4 : D * M ≤ D ^ 3 * E * (off dm + ε * |dm 1|) := by
      calc D * M ≤ D * (D ^ 2 * E * (off dm + ε * |dm 1|)) :=
            mul_le_mul_of_nonneg_left hM (by linarith)
        _ = _ := by ring
    have b5 : 0 ≤ D ^ 3 * E * (off dm + ε * |dm 1|) := by positivity
    linarith
  · have b1 : |dm k * κ| ≤ D ^ 3 * E * (off dm + |dm 1|) := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hκ.trans e1) (abs_le_off_add k) (abs_nonneg _) (by positivity)
    have b2 : |δ * dot (l k) dz| ≤ M + (D * E * |dm 1| + M) + M + M := by
      refine hδabs ((abs_dot_le _ _).trans ?_)
      linarith [hlz k 0 h0', hlz k 1 h2, hlz k 2 h2', hlz k 3 h3']
    refine (abs_add_le _ _).trans ?_
    linarith
  · have hz : |dz k| ≤ D * E * |dm 1| + M := by
      by_cases hk1 : k = 1
      · rw [hk1]; exact h2
      · linarith [hk k hk1, show 0 ≤ D * E * |dm 1| by positivity]
    linarith

/-- The scalar inequality behind `quad_neg`. -/
theorem scalar_ineq {P Q S T c w η m ε : ℝ} (hm : 0 < m) (hw : 0 < w) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hη : 0 ≤ η) (hwc : c ^ 2 = m * w / 12) (s1 : c * ε ≤ m / 8)
    (s2 : w * η ≤ m / 4) (s3 : η ≤ 1 / 18) :
    -(m * P ^ 2) - m * Q ^ 2 + c * (P * (S + ε * Q)) + c * (Q * (T + ε * P)) +
      w * (-(T ^ 2 / 3) + η * (T * (S + Q))) + w * (-(S ^ 2 / 3) + η * (S * (T + P))) ≤
        -(m / 2 * (P ^ 2 + Q ^ 2) + w / 6 * (S ^ 2 + T ^ 2)) := by
  have sq1 : ∀ x y : ℝ, c * (x * y) ≤ m / 4 * x ^ 2 + w / 12 * y ^ 2 := by
    intro x y
    have h : 0 ≤ (m * x / 2 - c * y) ^ 2 / m := by positivity
    have e : (m * x / 2 - c * y) ^ 2 / m = m / 4 * x ^ 2 + w / 12 * y ^ 2 - c * (x * y) := by
      have : (m * x / 2 - c * y) ^ 2 = m ^ 2 * x ^ 2 / 4 - m * c * (x * y) + c ^ 2 * y ^ 2 := by
        ring
      rw [this, hwc]
      field_simp
      ring
    linarith
  have h1 := sq1 P S
  have h2 := sq1 Q T
  have h3 : c * ε * (2 * (P * Q)) ≤ m / 8 * (P ^ 2 + Q ^ 2) :=
    mul_le_mul s1 (by nlinarith [sq_nonneg (P - Q)]) (by positivity) (by positivity)
  have hwη : w * η ≤ w * (1 / 18) := mul_le_mul_of_nonneg_left s3 hw.le
  have hwη0 : 0 ≤ w * η := by positivity
  have h4 : ∀ x y : ℝ, w * η * (x * y) ≤ w / 36 * x ^ 2 + m / 8 * y ^ 2 := by
    intro x y
    have a1 := mul_le_mul_of_nonneg_left
      (show x * y ≤ (x ^ 2 + y ^ 2) / 2 by nlinarith [sq_nonneg (x - y)]) hwη0
    have a2 := mul_le_mul_of_nonneg_right hwη (sq_nonneg x)
    have a3 := mul_le_mul_of_nonneg_right s2 (sq_nonneg y)
    linarith
  have h5 : w * η * (2 * (S * T)) ≤ w * (1 / 18) * (S ^ 2 + T ^ 2) :=
    mul_le_mul hwη (by nlinarith [sq_nonneg (S - T)]) (by positivity) (by positivity)
  linarith [h4 T Q, h4 S P]

/-- The weighted quadratic form of the Jacobian is negative. `dp`, `dq` are the changes of the two
mixes, `G`, `H` those of the gains, `r k = p k (1 - p k)` and `s k = q k (1 - q k)`. -/
theorem quad_neg {dp dq G H r s : Fin 4 → ℝ} {α β ε τ m K : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hm : 0 < m) (hK : 1 ≤ K) (hα : α ≤ K) (hβ : -K ≤ β) (hαr : m ≤ α * r 1)
    (hβs : m ≤ -β * s 1) (hr0 : ∀ k, 0 ≤ r k) (hs0 : ∀ k, 0 ≤ s k) (hr1 : ∀ k, r k ≤ 1)
    (hs1 : ∀ k, s k ≤ 1) (hre : ∀ k, k ≠ 1 → r k ≤ ε) (hse : ∀ k, k ≠ 1 → s k ≤ ε)
    (hG1 : |G 1 - α * dq 1| ≤ K * (off dq + ε * |dq 1|))
    (hG : ∀ k, |G k| ≤ K * (off dq + |dq 1|))
    (hH1 : |H 1 - β * dp 1| ≤ K * (off dp + ε * |dp 1|))
    (hH : ∀ k, |H k| ≤ K * (off dp + |dp 1|))
    (s1 : K ^ 2 / τ * ε ≤ m / 8) (s2 : 12 * (K ^ 2 / τ) ^ 2 / m * (K * ε / τ) ≤ m / 4)
    (s3 : K * ε / τ ≤ 1 / 18) (hne : dp ≠ 0 ∨ dq ≠ 0) :
    -β * s 1 * (dp 1 * (-dp 1 + r 1 / τ * G 1)) + α * r 1 * (dq 1 * (-dq 1 + s 1 / τ * H 1)) +
      12 * (K ^ 2 / τ) ^ 2 / m * (dp 0 * (-dp 0 + r 0 / τ * G 0) +
        dp 2 * (-dp 2 + r 2 / τ * G 2) + dp 3 * (-dp 3 + r 3 / τ * G 3)) +
      12 * (K ^ 2 / τ) ^ 2 / m * (dq 0 * (-dq 0 + s 0 / τ * H 0) +
        dq 2 * (-dq 2 + s 2 / τ * H 2) + dq 3 * (-dq 3 + s 3 / τ * H 3)) < 0 := by
  set c := K ^ 2 / τ
  set w := 12 * c ^ 2 / m
  set η := K * ε / τ
  have hK0 : 0 < K := by linarith
  have hc : 0 < c := by positivity
  have hw : 0 < w := by positivity
  have hη : 0 ≤ η := by positivity
  have hα0 : 0 ≤ α := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonpos_of_nonneg h.le (hr0 1)]
  have hβ0 : 0 ≤ -β := by
    by_contra h
    push Not at h
    linarith [mul_nonpos_of_nonpos_of_nonneg h.le (hs0 1)]
  -- the states in which the players do not mix
  have pure_term : ∀ {u G ρ B : ℝ}, 0 ≤ ρ → ρ ≤ ε → |G| ≤ K * B →
      u * (-u + ρ / τ * G) ≤ -u ^ 2 + η * (|u| * B) := by
    intro u G ρ B h0 h1 hG
    have t1 : ρ / τ * |G| ≤ ε / τ * (K * B) :=
      mul_le_mul (div_le_div_of_nonneg_right h1 hτ.le) hG (abs_nonneg _) (by positivity)
    have t2 : u * (ρ / τ * G) ≤ |u| * (ρ / τ * |G|) := by
      refine (le_abs_self _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg h0 hτ.le)]
    have t3 := mul_le_mul_of_nonneg_left t1 (abs_nonneg u)
    have t4 : |u| * (ε / τ * (K * B)) = η * (|u| * B) := by
      simp only [η]; ring
    linarith
  have sum_le : ∀ {d G ρ : Fin 4 → ℝ} {B : ℝ}, (∀ k, 0 ≤ ρ k) → (∀ k, k ≠ 1 → ρ k ≤ ε) →
      (∀ k, |G k| ≤ K * B) → d 0 * (-d 0 + ρ 0 / τ * G 0) + d 2 * (-d 2 + ρ 2 / τ * G 2) +
        d 3 * (-d 3 + ρ 3 / τ * G 3) ≤ -(off d ^ 2 / 3) + η * (off d * B) := by
    intro d G ρ B h0 h1 hG
    have t0 := pure_term (u := d 0) (h0 0) (h1 0 (by decide)) (hG 0)
    have t2 := pure_term (u := d 2) (h0 2) (h1 2 (by decide)) (hG 2)
    have t3 := pure_term (u := d 3) (h0 3) (h1 3 (by decide)) (hG 3)
    have h := off_sq_le d
    have e1 : off d * B = |d 0| * B + |d 2| * B + |d 3| * B := by
      rw [off]; ring
    rw [e1]
    linarith
  have wp := mul_le_mul_of_nonneg_left (sum_le (d := dp) hr0 hre hG) hw.le
  have wq := mul_le_mul_of_nonneg_left (sum_le (d := dq) hs0 hse hH) hw.le
  -- the state in which they mix
  have rem : ∀ {a u R B : ℝ}, 0 ≤ a → a ≤ K → |R| ≤ K * B →
      a * (r 1 * s 1) / τ * (u * R) ≤ c * (|u| * B) := by
    intro a u R B h0 h1 hR
    have t0 : a * (r 1 * s 1) ≤ K * 1 :=
      mul_le_mul h1 ((mul_le_of_le_one_left (hs0 1) (hr1 1)).trans (hs1 1))
        (mul_nonneg (hr0 1) (hs0 1)) hK0.le
    have t1 : u * R ≤ |u| * |R| := (le_abs_self _).trans (abs_mul _ _).le
    have t2 := mul_le_mul_of_nonneg_left hR (abs_nonneg u)
    have t3 : 0 ≤ a * (r 1 * s 1) / τ :=
      div_nonneg (mul_nonneg h0 (mul_nonneg (hr0 1) (hs0 1))) hτ.le
    calc a * (r 1 * s 1) / τ * (u * R) ≤ a * (r 1 * s 1) / τ * (|u| * |R|) :=
          mul_le_mul_of_nonneg_left t1 t3
      _ ≤ K * 1 / τ * (|u| * (K * B)) :=
          mul_le_mul (div_le_div_of_nonneg_right t0 hτ.le) t2 (by positivity) (by positivity)
      _ = c * (|u| * B) := by simp only [c]; ring
  have k1 := rem (u := dp 1) hβ0 (by linarith) hG1
  have k2 := rem (u := dq 1) hα0 hα hH1
  have mix_eq : -β * s 1 * (dp 1 * (-dp 1 + r 1 / τ * G 1)) +
      α * r 1 * (dq 1 * (-dq 1 + s 1 / τ * H 1)) =
        -(-β * s 1 * dp 1 ^ 2) - α * r 1 * dq 1 ^ 2 +
          (-β * (r 1 * s 1) / τ * (dp 1 * (G 1 - α * dq 1)) +
            α * (r 1 * s 1) / τ * (dq 1 * (H 1 - β * dp 1))) := by ring
  have c1 := mul_le_mul_of_nonneg_right hβs (sq_nonneg (dp 1))
  have c2 := mul_le_mul_of_nonneg_right hαr (sq_nonneg (dq 1))
  have hP := abs_nonneg (dp 1)
  have hQ := abs_nonneg (dq 1)
  have hS := off_nonneg dq
  have hT := off_nonneg dp
  have hwc : c ^ 2 = m * w / 12 := by simp only [w]; field_simp
  have fin := scalar_ineq hm hw hP hQ hS hT hη hwc s1 s2 s3
  have hpos : 0 < m / 2 * (|dp 1| ^ 2 + |dq 1| ^ 2) + w / 6 * (off dq ^ 2 + off dp ^ 2) := by
    have hz : ∀ d : Fin 4 → ℝ, d ≠ 0 → 0 < |d 1| ∨ 0 < off d := by
      intro d hd
      by_contra h
      push Not at h
      refine hd (funext fun k => abs_nonpos_iff.1 ((abs_le_off_add k).trans ?_))
      linarith [h.1, h.2]
    rcases hne with h | h <;> rcases hz _ h with h | h <;> positivity
  rw [sq_abs, sq_abs] at fin hpos
  rw [mix_eq]
  clear pure_term sum_le rem mix_eq
  linarith

theorem eventually_small {c m K : ℝ} (hc : 0 < c) (hm : 0 < m) (hK : 1 ≤ K) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), Real.exp (-(c / τ)) ≤ 1 ∧
      K ^ 2 / τ * Real.exp (-(c / τ)) ≤ m / 8 ∧
        12 * (K ^ 2 / τ) ^ 2 / m * (K * Real.exp (-(c / τ)) / τ) ≤ m / 4 ∧
          K * Real.exp (-(c / τ)) / τ ≤ 1 / 18 := by
  have hinv : Tendsto (fun τ : ℝ => c * τ⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have T := fun (n : ℕ) (C : ℝ) =>
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hinv).const_mul C
  have t1 := (T 1 (K ^ 2 / c)).eventually_le_const (u := m / 8) (by simpa using hm)
  have t2 := (T 3 (12 * K ^ 5 / (m * c ^ 3))).eventually_le_const (u := m / 4) (by simpa using hm)
  have t3 := (T 1 (K / c)).eventually_le_const (u := 1 / 18) (by simp)
  filter_upwards [t1, t2, t3, self_mem_nhdsWithin] with τ h1 h2 h3 h4
  have hτ : (0 : ℝ) < τ := h4
  simp only [Function.comp, pow_one, ← div_eq_mul_inv] at h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.exp_le_one_iff, neg_nonpos]
    positivity
  · refine le_trans (le_of_eq ?_) h1
    field_simp
  · refine le_trans (le_of_eq ?_) h2
    field_simp
  · refine le_trans (le_of_eq ?_) h3
    field_simp

end LoopGT.AlgorithmicCollusion.PrisonersDilemmaMixedLearnable
