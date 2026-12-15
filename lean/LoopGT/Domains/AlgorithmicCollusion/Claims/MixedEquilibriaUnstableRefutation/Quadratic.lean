module

public import Mathlib

/-!
# Claim `mixed_equilibria_unstable_refutation`: the quadratic form

Real inequalities for the Jacobian of (SBRD) at a rest point near the mixed equilibrium. The
states are numbered `0, 1, 2, 3`, and only in the state `2` do the players mix. For one player,
`dm k` is the change of the other player's mix in the state `k` and `dz k` that of her own
continuation payoff. `lin_bound` splits the change of her gain in the state `2` into a multiple of
`dm 2` and a remainder. With opposite signs of the two multiples, weights cancel the two main
terms, and `quad_nonpos` bounds the rest.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation

/-- The size of a change in the three states in which the players do not mix. -/
def off (d : Fin 4 → ℝ) : ℝ := |d 0| + |d 1| + |d 3|

theorem off_nonneg (d : Fin 4 → ℝ) : 0 ≤ off d := by
  unfold off; positivity

theorem abs_le_off {d : Fin 4 → ℝ} {k : Fin 4} (hk : k ≠ 2) : |d k| ≤ off d := by
  unfold off
  have := abs_nonneg (d 0)
  have := abs_nonneg (d 1)
  have := abs_nonneg (d 3)
  fin_cases k <;> simp at hk ⊢ <;> linarith

theorem abs_le_off_add {d : Fin 4 → ℝ} (k : Fin 4) : |d k| ≤ off d + |d 2| := by
  by_cases hk : k = 2
  · subst hk; linarith [off_nonneg d]
  · linarith [abs_le_off (d := d) hk, abs_nonneg (d 2)]

/-- Bounds for the solution `dz` of the differentiated Bellman equation. -/
theorem value_bound {dz dm e : Fin 4 → ℝ} {w : Fin 4 → Fin 4 → ℝ} {ε : ℝ}
    (hdz : ∀ k, dz k = dm k * e k +
      (w k 0 * dz 0 + w k 1 * dz 1 + w k 2 * dz 2 + w k 3 * dz 3) / 2)
    (he : ∀ k, |e k| ≤ 200) (hw0 : ∀ k j, 0 ≤ w k j)
    (hw1 : ∀ k, w k 0 + w k 1 + w k 2 + w k 3 = 1) (hw2 : ∀ k, k ≠ 2 → w k 2 ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    ∃ M : ℝ, 0 ≤ M ∧ M ≤ 800 * (off dm + ε * |dm 2|) ∧ (∀ k, k ≠ 2 → |dz k| ≤ M) ∧
      |dz 2| ≤ 400 * |dm 2| + M := by
  set M := max (max |dz 0| |dz 1|) |dz 3|
  have m0 : |dz 0| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have m1 : |dz 1| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : |dz 3| ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans m0
  have key : ∀ k, |dz k| ≤ 200 * |dm k| + ((1 - w k 2) * M + w k 2 * |dz 2|) / 2 := by
    intro k
    have t : ∀ j, |w k j * dz j| = w k j * |dz j| := fun j => by
      rw [abs_mul, abs_of_nonneg (hw0 k j)]
    have t1 : |dm k * e k| ≤ 200 * |dm k| := by
      rw [abs_mul]
      nlinarith [he k, abs_nonneg (dm k)]
    have s0 := mul_le_mul_of_nonneg_left m0 (hw0 k 0)
    have s1 := mul_le_mul_of_nonneg_left m1 (hw0 k 1)
    have s3 := mul_le_mul_of_nonneg_left m3 (hw0 k 3)
    have t2 : |w k 0 * dz 0 + w k 1 * dz 1 + w k 2 * dz 2 + w k 3 * dz 3| ≤
        (1 - w k 2) * M + w k 2 * |dz 2| := by
      calc _ ≤ |w k 0 * dz 0| + |w k 1 * dz 1| + |w k 2 * dz 2| + |w k 3 * dz 3| := by
            refine (abs_add_le _ _).trans ?_
            gcongr
            refine (abs_add_le _ _).trans ?_
            gcongr
            exact abs_add_le _ _
        _ = w k 0 * |dz 0| + w k 1 * |dz 1| + w k 2 * |dz 2| + w k 3 * |dz 3| := by
            rw [t, t, t, t]
        _ ≤ _ := by
            have := hw1 k
            have e1 : 1 - w k 2 = w k 0 + w k 1 + w k 3 := by linarith
            rw [e1]
            linarith
    have h1 : |dz k| ≤ |dm k * e k| +
        |(w k 0 * dz 0 + w k 1 * dz 1 + w k 2 * dz 2 + w k 3 * dz 3) / 2| := by
      conv_lhs => rw [hdz k]
      exact abs_add_le _ _
    rw [abs_div, abs_two] at h1
    linarith
  have hw21 : w 2 2 ≤ 1 := by linarith [hw1 2, hw0 2 0, hw0 2 1, hw0 2 3]
  have z2 : |dz 2| ≤ 400 * |dm 2| + M := by
    have h := key 2
    have h1 : w 2 2 * |dz 2| ≤ 1 * |dz 2| :=
      mul_le_mul_of_nonneg_right hw21 (abs_nonneg _)
    by_cases hc : |dz 2| ≤ M
    · linarith [abs_nonneg (dm 2)]
    · push Not at hc
      nlinarith [hw0 2 2, abs_nonneg (dm 2)]
  have hk : ∀ k, k ≠ 2 → |dz k| ≤ 200 * off dm + M / 2 + ε * (400 * |dm 2| + M) / 2 := by
    intro k hk
    have h := key k
    have h1 : w k 2 * |dz 2| ≤ ε * (400 * |dm 2| + M) :=
      mul_le_mul (hw2 k hk) z2 (abs_nonneg _) hε0
    have h2 : (1 - w k 2) * M ≤ 1 * M :=
      mul_le_mul_of_nonneg_right (by linarith [hw0 k 2]) hM0
    have h3 := abs_le_off (d := dm) hk
    linarith
  have hM : M ≤ 200 * off dm + M / 2 + ε * (400 * |dm 2| + M) / 2 :=
    max_le (max_le (hk 0 (by decide)) (hk 1 (by decide))) (hk 3 (by decide))
  refine ⟨M, hM0, ?_, ?_, z2⟩
  · have : ε * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right hε1 hM0
    nlinarith
  · intro k hk
    fin_cases k
    · exact m0
    · exact m1
    · simp at hk
    · exact m3

/-- The change of the gain of a player: in the state `2` it is a multiple of `dm 2` up to a small
remainder. -/
theorem lin_bound {dz dm e : Fin 4 → ℝ} {w l : Fin 4 → Fin 4 → ℝ} {ε κ : ℝ}
    (hdz : ∀ k, dz k = dm k * e k +
      (w k 0 * dz 0 + w k 1 * dz 1 + w k 2 * dz 2 + w k 3 * dz 3) / 2)
    (he : ∀ k, |e k| ≤ 200) (hw0 : ∀ k j, 0 ≤ w k j)
    (hw1 : ∀ k, w k 0 + w k 1 + w k 2 + w k 3 = 1) (hw2 : ∀ k, k ≠ 2 → w k 2 ≤ ε)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hl : ∀ k j, |l k j| ≤ 1) (hκ : |κ| ≤ 200) :
    (∃ R, dm 2 * κ + (l 2 0 * dz 0 + l 2 1 * dz 1 + l 2 2 * dz 2 + l 2 3 * dz 3) / 2 =
        (κ + l 2 2 * e 2 / (2 - w 2 2)) * dm 2 + R ∧ |R| ≤ 2000 * (off dm + ε * |dm 2|)) ∧
      ∀ k, |dm k * κ + (l k 0 * dz 0 + l k 1 * dz 1 + l k 2 * dz 2 + l k 3 * dz 3) / 2| ≤
        2000 * (off dm + |dm 2|) := by
  obtain ⟨M, hM0, hM, hk, h2⟩ := value_bound hdz he hw0 hw1 hw2 hε0 hε1
  have hlz : ∀ k j {B : ℝ}, |dz j| ≤ B → |l k j * dz j| ≤ B := by
    intro k j B hB
    rw [abs_mul]
    calc |l k j| * |dz j| ≤ 1 * |dz j| := mul_le_mul_of_nonneg_right (hl k j) (abs_nonneg _)
      _ ≤ B := by linarith
  have hw21 : w 2 2 ≤ 1 := by linarith [hw1 2, hw0 2 0, hw0 2 1, hw0 2 3]
  have hpos : 0 < 2 - w 2 2 := by linarith
  have h0 := hk 0 (by decide)
  have h1 := hk 1 (by decide)
  have h3 := hk 3 (by decide)
  constructor
  · refine ⟨(l 2 0 * dz 0 + l 2 1 * dz 1 + l 2 3 * dz 3) / 2 +
      l 2 2 / 2 * ((w 2 0 * dz 0 + w 2 1 * dz 1 + w 2 3 * dz 3) / (2 - w 2 2)), ?_, ?_⟩
    · have e2 := hdz 2
      have : dz 2 = (2 * (dm 2 * e 2) + (w 2 0 * dz 0 + w 2 1 * dz 1 + w 2 3 * dz 3)) /
          (2 - w 2 2) := by
        rw [eq_div_iff hpos.ne']
        linarith
      rw [this]
      field_simp
      ring
    · have b1 : |(w 2 0 * dz 0 + w 2 1 * dz 1 + w 2 3 * dz 3) / (2 - w 2 2)| ≤ M := by
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        have t : ∀ j, |dz j| ≤ M → |w 2 j * dz j| ≤ w 2 j * M := fun j hj => by
          rw [abs_mul, abs_of_nonneg (hw0 2 j)]
          exact mul_le_mul_of_nonneg_left hj (hw0 2 j)
        calc _ ≤ |w 2 0 * dz 0| + |w 2 1 * dz 1| + |w 2 3 * dz 3| := by
              refine (abs_add_le _ _).trans ?_
              gcongr
              exact abs_add_le _ _
          _ ≤ w 2 0 * M + w 2 1 * M + w 2 3 * M := by
              linarith [t 0 h0, t 1 h1, t 3 h3]
          _ = (1 - w 2 2) * M := by rw [← hw1 2]; ring
          _ ≤ M * (2 - w 2 2) := by nlinarith
      have b2 : |l 2 2 / 2 * ((w 2 0 * dz 0 + w 2 1 * dz 1 + w 2 3 * dz 3) / (2 - w 2 2))| ≤
          M / 2 := by
        rw [abs_mul, abs_div, abs_two]
        have := mul_le_mul (hl 2 2) b1 (abs_nonneg _) zero_le_one
        linarith
      have b3 : |(l 2 0 * dz 0 + l 2 1 * dz 1 + l 2 3 * dz 3) / 2| ≤ 3 * M / 2 := by
        rw [abs_div, abs_two]
        have : |l 2 0 * dz 0 + l 2 1 * dz 1 + l 2 3 * dz 3| ≤ M + M + M := by
          refine (abs_add_le _ _).trans ?_
          refine add_le_add ((abs_add_le _ _).trans ?_) (hlz 2 3 h3)
          exact add_le_add (hlz 2 0 h0) (hlz 2 1 h1)
        linarith
      have hS : 0 ≤ off dm + ε * |dm 2| :=
        add_nonneg (off_nonneg _) (mul_nonneg hε0 (abs_nonneg _))
      refine (abs_add_le _ _).trans ?_
      linarith
  · intro k
    have b1 : |dm k * κ| ≤ 200 * (off dm + |dm 2|) := by
      rw [abs_mul]
      calc |dm k| * |κ| ≤ (off dm + |dm 2|) * 200 :=
            mul_le_mul (abs_le_off_add k) hκ (abs_nonneg _)
              (add_nonneg (off_nonneg _) (abs_nonneg _))
        _ = _ := by ring
    have b2 : |(l k 0 * dz 0 + l k 1 * dz 1 + l k 2 * dz 2 + l k 3 * dz 3) / 2| ≤
        (4 * M + 400 * |dm 2|) / 2 := by
      rw [abs_div, abs_two]
      have : |l k 0 * dz 0 + l k 1 * dz 1 + l k 2 * dz 2 + l k 3 * dz 3| ≤
          M + M + (400 * |dm 2| + M) + M := by
        refine (abs_add_le _ _).trans (add_le_add ?_ (hlz k 3 h3))
        refine (abs_add_le _ _).trans (add_le_add ?_ (hlz k 2 h2))
        exact (abs_add_le _ _).trans (add_le_add (hlz k 0 h0) (hlz k 1 h1))
      linarith
    have b3 : ε * |dm 2| ≤ 1 / 2 * |dm 2| := mul_le_mul_of_nonneg_right hε1 (abs_nonneg _)
    refine (abs_add_le _ _).trans ?_
    linarith [off_nonneg dm, abs_nonneg (dm 2)]

theorem off_sq_le (d : Fin 4 → ℝ) : off d ^ 2 ≤ 3 * (d 0 ^ 2 + d 1 ^ 2 + d 3 ^ 2) := by
  unfold off
  rw [← sq_abs (d 0), ← sq_abs (d 1), ← sq_abs (d 3)]
  nlinarith [sq_nonneg (|d 0| - |d 1|), sq_nonneg (|d 0| - |d 3|), sq_nonneg (|d 1| - |d 3|)]

/-- The scalar inequality behind `quad_nonpos`. -/
theorem scalar_ineq {P Q S T c d w δ : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hw : w = c ^ 2) (hd : d ≤ 1 / 2) (hδ : δ ≤ 1 / 2)
    (hw' : 12 ≤ w) :
    -3 * (P ^ 2 + Q ^ 2) - w / 3 * (S ^ 2 + T ^ 2) + c * (P * S + Q * T) + 2 * δ * (P * Q) +
      d * (2 * S * T + T * Q + S * P) ≤ 0 := by
  have h1 : c * (P * S) ≤ P ^ 2 + w * S ^ 2 / 4 := by
    rw [hw]; nlinarith [sq_nonneg (P - c * S / 2)]
  have h2 : c * (Q * T) ≤ Q ^ 2 + w * T ^ 2 / 4 := by
    rw [hw]; nlinarith [sq_nonneg (Q - c * T / 2)]
  have h3 : 2 * δ * (P * Q) ≤ 1 * (P * Q) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hP hQ)
  have h4 : d * (2 * S * T + T * Q + S * P) ≤ 1 / 2 * (2 * S * T + T * Q + S * P) :=
    mul_le_mul_of_nonneg_right hd (by positivity)
  have h5 : 12 * (S ^ 2 + T ^ 2) ≤ w * (S ^ 2 + T ^ 2) :=
    mul_le_mul_of_nonneg_right hw' (by positivity)
  nlinarith [sq_nonneg (P - Q), sq_nonneg (S - T), sq_nonneg (T - Q), sq_nonneg (S - P)]

set_option maxHeartbeats 1000000 in
/-- The weighted quadratic form of the Jacobian is nonpositive. `dp`, `dq` are the changes of the
two mixes, `G`, `H` those of the gains of the two players, `r k = p k (1 - p k)` and
`s k = q k (1 - q k)`. The weights are `b s₂` and `-a r₂` in the state `2` and `w` elsewhere. -/
theorem quad_nonpos {dp dq G H r s : Fin 4 → ℝ} {a b R R' ε τ w : ℝ} (hτ : 0 < τ)
    (hε0 : 0 ≤ ε) (ha : -20 ≤ a) (ha' : a ≤ -15) (hb : 20 ≤ b) (hb' : b ≤ 30)
    (hr : 1 / 5 ≤ r 2) (hr' : r 2 ≤ 1 / 4) (hs : 1 / 5 ≤ s 2) (hs' : s 2 ≤ 1 / 4)
    (hr0 : ∀ k, 0 ≤ r k) (hs0 : ∀ k, 0 ≤ s k)
    (hre : ∀ k, k ≠ 2 → r k ≤ ε) (hse : ∀ k, k ≠ 2 → s k ≤ ε)
    (hG2 : G 2 = a * dq 2 + R) (hR : |R| ≤ 2000 * (off dq + ε * |dq 2|))
    (hG : ∀ k, |G k| ≤ 2000 * (off dq + |dq 2|))
    (hH2 : H 2 = b * dp 2 + R') (hR' : |R'| ≤ 2000 * (off dp + ε * |dp 2|))
    (hH : ∀ k, |H k| ≤ 2000 * (off dp + |dp 2|))
    (hw : w = (4000 / τ) ^ 2) (hw' : 12 ≤ w) (hδ : 4000 / τ * ε ≤ 1 / 2)
    (hd : w * (ε / τ * 2000) ≤ 1 / 2) :
    b * s 2 * (dp 2 * (-dp 2 + r 2 / τ * G 2)) + -a * r 2 * (dq 2 * (-dq 2 + s 2 / τ * H 2)) +
      w * (dp 0 * (-dp 0 + r 0 / τ * G 0) + dp 1 * (-dp 1 + r 1 / τ * G 1) +
        dp 3 * (-dp 3 + r 3 / τ * G 3)) +
      w * (dq 0 * (-dq 0 + s 0 / τ * H 0) + dq 1 * (-dq 1 + s 1 / τ * H 1) +
        dq 3 * (-dq 3 + s 3 / τ * H 3)) ≤ 0 := by
  have hw0 : 0 ≤ w := by linarith
  have hετ : 0 ≤ ε / τ := div_nonneg hε0 hτ.le
  -- the states in which the players do not mix
  have pure_term : ∀ {u g ρ B : ℝ}, 0 ≤ ρ → ρ ≤ ε → |g| ≤ 2000 * B →
      u * (-u + ρ / τ * g) ≤ -u ^ 2 + ε / τ * 2000 * (|u| * B) := by
    intro u g ρ B h0 h1 hg
    have t1 : ρ / τ * |g| ≤ ε / τ * (2000 * B) :=
      mul_le_mul (div_le_div_of_nonneg_right h1 hτ.le) hg (abs_nonneg _) hετ
    have t2 : u * (ρ / τ * g) ≤ |u| * (ρ / τ * |g|) := by
      refine (le_abs_self _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg h0 hτ.le)]
    have t3 := mul_le_mul_of_nonneg_left t1 (abs_nonneg u)
    nlinarith
  have sum_p : dp 0 * (-dp 0 + r 0 / τ * G 0) + dp 1 * (-dp 1 + r 1 / τ * G 1) +
      dp 3 * (-dp 3 + r 3 / τ * G 3) ≤
        -(off dp ^ 2 / 3) + ε / τ * 2000 * (off dp * (off dq + |dq 2|)) := by
    have h0 := pure_term (u := dp 0) (hr0 0) (hre 0 (by decide)) (hG 0)
    have h1 := pure_term (u := dp 1) (hr0 1) (hre 1 (by decide)) (hG 1)
    have h3 := pure_term (u := dp 3) (hr0 3) (hre 3 (by decide)) (hG 3)
    have h := off_sq_le dp
    have e1 : off dp * (off dq + |dq 2|) = |dp 0| * (off dq + |dq 2|) +
        |dp 1| * (off dq + |dq 2|) + |dp 3| * (off dq + |dq 2|) := by
      conv_lhs => rw [off]
      ring
    rw [e1]
    linarith
  have sum_q : dq 0 * (-dq 0 + s 0 / τ * H 0) + dq 1 * (-dq 1 + s 1 / τ * H 1) +
      dq 3 * (-dq 3 + s 3 / τ * H 3) ≤
        -(off dq ^ 2 / 3) + ε / τ * 2000 * (off dq * (off dp + |dp 2|)) := by
    have h0 := pure_term (u := dq 0) (hs0 0) (hse 0 (by decide)) (hH 0)
    have h1 := pure_term (u := dq 1) (hs0 1) (hse 1 (by decide)) (hH 1)
    have h3 := pure_term (u := dq 3) (hs0 3) (hse 3 (by decide)) (hH 3)
    have h := off_sq_le dq
    have e1 : off dq * (off dp + |dp 2|) = |dq 0| * (off dp + |dp 2|) +
        |dq 1| * (off dp + |dp 2|) + |dq 3| * (off dp + |dp 2|) := by
      conv_lhs => rw [off]
      ring
    rw [e1]
    linarith
  -- the state in which they mix
  have hrs : r 2 * s 2 ≤ 1 / 16 := by nlinarith
  have hrs0 : 0 ≤ r 2 * s 2 := by positivity
  have mix_eq : b * s 2 * (dp 2 * (-dp 2 + r 2 / τ * G 2)) +
      -a * r 2 * (dq 2 * (-dq 2 + s 2 / τ * H 2)) =
        -(b * s 2) * dp 2 ^ 2 - -a * r 2 * dq 2 ^ 2 +
          1 / τ * (b * (r 2 * s 2) * (dp 2 * R) + -a * (r 2 * s 2) * (dq 2 * R')) := by
    rw [hG2, hH2]
    ring
  have c1 : 3 * dp 2 ^ 2 ≤ b * s 2 * dp 2 ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have c2 : 3 * dq 2 ^ 2 ≤ -a * r 2 * dq 2 ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have cross : ∀ {c u R B : ℝ}, 0 ≤ c → c ≤ 30 → |R| ≤ 2000 * B →
      c * (r 2 * s 2) * (u * R) ≤ 4000 * (|u| * B) := by
    intro c u R B h0 h1 hR
    have t0 : c * (r 2 * s 2) ≤ 2 := by nlinarith
    have t1 : u * R ≤ |u| * |R| := (le_abs_self _).trans (abs_mul _ _).le
    have t2 := mul_le_mul_of_nonneg_left hR (abs_nonneg u)
    have t3 : 0 ≤ |u| * |R| := by positivity
    have t4 : 0 ≤ c * (r 2 * s 2) := by positivity
    calc c * (r 2 * s 2) * (u * R) ≤ c * (r 2 * s 2) * (|u| * |R|) :=
          mul_le_mul_of_nonneg_left t1 t4
      _ ≤ 2 * (|u| * |R|) := mul_le_mul_of_nonneg_right t0 t3
      _ ≤ _ := by linarith
  have k1 := cross (c := b) (u := dp 2) (by linarith) hb' hR
  have k2 := cross (c := -a) (u := dq 2) (by linarith) (by linarith) hR'
  have k3 : 1 / τ * (b * (r 2 * s 2) * (dp 2 * R) + -a * (r 2 * s 2) * (dq 2 * R')) ≤
      1 / τ * (4000 * (|dp 2| * (off dq + ε * |dq 2|)) +
        4000 * (|dq 2| * (off dp + ε * |dp 2|))) :=
    mul_le_mul_of_nonneg_left (add_le_add k1 k2) (by positivity)
  have fin := scalar_ineq (P := |dp 2|) (Q := |dq 2|) (S := off dq) (T := off dp)
    (c := 4000 / τ) (d := w * (ε / τ * 2000)) (w := w) (δ := 4000 / τ * ε)
    (abs_nonneg _) (abs_nonneg _) (off_nonneg _) (off_nonneg _) hw hd hδ hw'
  rw [sq_abs, sq_abs] at fin
  have wp := mul_le_mul_of_nonneg_left sum_p hw0
  have wq := mul_le_mul_of_nonneg_left sum_q hw0
  have e3 : 1 / τ * (4000 * (|dp 2| * (off dq + ε * |dq 2|)) +
      4000 * (|dq 2| * (off dp + ε * |dp 2|))) =
        4000 / τ * (|dp 2| * off dq + |dq 2| * off dp) +
          2 * (4000 / τ * ε) * (|dp 2| * |dq 2|) := by ring
  have e4 : w * (-(off dp ^ 2 / 3) + ε / τ * 2000 * (off dp * (off dq + |dq 2|))) +
      w * (-(off dq ^ 2 / 3) + ε / τ * 2000 * (off dq * (off dp + |dp 2|))) =
        -(w / 3 * (off dq ^ 2 + off dp ^ 2)) + w * (ε / τ * 2000) *
          (2 * off dq * off dp + off dp * |dq 2| + off dq * |dp 2|) := by ring
  rw [mix_eq]
  rw [e3] at k3
  clear pure_term cross sum_p sum_q mix_eq
  linarith

end LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation
