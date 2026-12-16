module

public import Mathlib

/-!
# Claim `mixed_equilibria_unstable_refutation`: the equilibrium system

The real system that the subgame perfect equilibria of the counterexample solve. The states and
the profiles `00, 01, 10, 11` are numbered `0, 1, 2, 3`; `p s` and `q s` are the probabilities of
action `0` of the two players in the state `s`, `x s` and `y s` their continuation payoffs. The
stage payoffs are `49, -51, 76, 0` and `0, -18, -6, 0`, and the discount factor is `1/2`.

`EqSystem.nondegenerate` says that an indifferent player mixes in the interior, and
`EqSystem.kernel` that the linearised system has only the solution `0`: every equilibrium of the
game is regular.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation

/-- The value of action `0` of player `0` against the mix `q` at the continuation payoffs `x`. -/
def valA (x : Fin 4 → ℝ) (q : ℝ) : ℝ := q * (49 + x 0 / 2) + (1 - q) * (-51 + x 1 / 2)

/-- The value of action `1` of player `0` against the mix `q`. -/
def valB (x : Fin 4 → ℝ) (q : ℝ) : ℝ := q * (76 + x 2 / 2) + (1 - q) * (x 3 / 2)

/-- The value of action `0` of player `1` against the mix `p`. -/
def valC (y : Fin 4 → ℝ) (p : ℝ) : ℝ := p * (y 0 / 2) + (1 - p) * (-6 + y 2 / 2)

/-- The value of action `1` of player `1` against the mix `p`. -/
def valD (y : Fin 4 → ℝ) (p : ℝ) : ℝ := p * (-18 + y 1 / 2) + (1 - p) * (y 3 / 2)

/-- The system of the subgame perfect equilibria. -/
structure EqSystem (p q x y : Fin 4 → ℝ) : Prop where
  p0 : ∀ s, 0 ≤ p s
  p1 : ∀ s, p s ≤ 1
  q0 : ∀ s, 0 ≤ q s
  q1 : ∀ s, q s ≤ 1
  hx : ∀ s, x s = p s * valA x (q s) + (1 - p s) * valB x (q s)
  hA : ∀ s, valA x (q s) ≤ x s
  hB : ∀ s, valB x (q s) ≤ x s
  hy : ∀ s, y s = q s * valC y (p s) + (1 - q s) * valD y (p s)
  hC : ∀ s, valC y (p s) ≤ y s
  hD : ∀ s, valD y (p s) ≤ y s

namespace EqSystem

variable {p q x y : Fin 4 → ℝ}

theorem y_nonpos (h : EqSystem p q x y) (s : Fin 4) : y s ≤ 0 := by
  obtain ⟨m, hm⟩ := Finite.exists_max y
  have h1 : valC y (p m) ≤ y m / 2 := by
    unfold valC
    nlinarith [h.p0 m, h.p1 m, mul_nonneg (h.p0 m) (sub_nonneg.2 (hm 0)),
      mul_nonneg (sub_nonneg.2 (h.p1 m)) (sub_nonneg.2 (hm 2))]
  have h2 : valD y (p m) ≤ y m / 2 := by
    unfold valD
    nlinarith [h.p0 m, h.p1 m, mul_nonneg (h.p0 m) (sub_nonneg.2 (hm 1)),
      mul_nonneg (sub_nonneg.2 (h.p1 m)) (sub_nonneg.2 (hm 3))]
  have h3 := h.hy m
  have := hm s
  nlinarith [mul_nonneg (h.q0 m) (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 (h.q1 m)) (sub_nonneg.2 h2)]

theorem neg_nine_le_y (h : EqSystem p q x y) (s : Fin 4) : -9 ≤ y s := by
  obtain ⟨m, hm⟩ := Finite.exists_min y
  have h1 := h.hC m
  have h2 := h.hD m
  unfold valC at h1
  unfold valD at h2
  have := hm s
  nlinarith [h.p0 m, h.p1 m, mul_nonneg (h.p0 m) (sub_nonneg.2 (hm 0)),
    mul_nonneg (sub_nonneg.2 (h.p1 m)) (sub_nonneg.2 (hm 2)),
    mul_nonneg (h.p0 m) (sub_nonneg.2 (hm 1)),
    mul_nonneg (sub_nonneg.2 (h.p1 m)) (sub_nonneg.2 (hm 3))]

/-- Player `1` strictly prefers to match action `0`. -/
theorem d2_pos (h : EqSystem p q x y) : 0 < y 0 / 2 - (-18 + y 1 / 2) := by
  linarith [h.y_nonpos 1, h.neg_nine_le_y 0]

/-- Player `1` strictly prefers to match action `1`. -/
theorem d2'_neg (h : EqSystem p q x y) : (-6 + y 2 / 2) - y 3 / 2 < 0 := by
  linarith [h.y_nonpos 2, h.neg_nine_le_y 3]

theorem q_eq_zero (h : EqSystem p q x y) {s : Fin 4} (hlt : valC y (p s) < valD y (p s)) :
    q s = 0 := by
  have h1 := h.hy s
  have h2 := h.hD s
  have h3 := h.q0 s
  by_contra hne
  have : 0 < q s := lt_of_le_of_ne h3 (Ne.symm hne)
  nlinarith

theorem q_eq_one (h : EqSystem p q x y) {s : Fin 4} (hlt : valD y (p s) < valC y (p s)) :
    q s = 1 := by
  have h1 := h.hy s
  have h2 := h.hC s
  have h3 := h.q1 s
  by_contra hne
  have : q s < 1 := lt_of_le_of_ne h3 hne
  nlinarith

theorem p_eq_zero (h : EqSystem p q x y) {s : Fin 4} (hlt : valA x (q s) < valB x (q s)) :
    p s = 0 := by
  have h1 := h.hx s
  have h2 := h.hB s
  have h3 := h.p0 s
  by_contra hne
  have : 0 < p s := lt_of_le_of_ne h3 (Ne.symm hne)
  nlinarith

theorem p_eq_one (h : EqSystem p q x y) {s : Fin 4} (hlt : valB x (q s) < valA x (q s)) :
    p s = 1 := by
  have h1 := h.hx s
  have h2 := h.hA s
  have h3 := h.p1 s
  by_contra hne
  have : p s < 1 := lt_of_le_of_ne h3 hne
  nlinarith

theorem q_of_p_zero (h : EqSystem p q x y) {s : Fin 4} (hp : p s = 0) : q s = 0 := by
  apply h.q_eq_zero
  have := h.d2'_neg
  unfold valC valD
  rw [hp]
  linarith

theorem q_of_p_one (h : EqSystem p q x y) {s : Fin 4} (hp : p s = 1) : q s = 1 := by
  apply h.q_eq_one
  have := h.d2_pos
  unfold valC valD
  rw [hp]
  linarith

theorem x_nonneg (h : EqSystem p q x y) (s : Fin 4) : 0 ≤ x s := by
  obtain ⟨m, hm⟩ := Finite.exists_min x
  have h1 := h.hB m
  unfold valB at h1
  have := hm s
  nlinarith [h.q0 m, h.q1 m, mul_nonneg (h.q0 m) (sub_nonneg.2 (hm 2)),
    mul_nonneg (sub_nonneg.2 (h.q1 m)) (sub_nonneg.2 (hm 3))]

theorem x_le (h : EqSystem p q x y) (s : Fin 4) : x s ≤ 98 := by
  obtain ⟨m, hm⟩ := Finite.exists_max x
  have hs := hm s
  suffices x m ≤ 49 + x m / 2 by linarith
  rcases (h.p0 m).eq_or_lt with hp | hp
  · have hq := h.q_of_p_zero hp.symm
    have h1 := h.hx m
    rw [← hp, hq] at h1
    unfold valA valB at h1
    linarith [hm 3]
  · have hAB : valB x (q m) ≤ valA x (q m) := by
      by_contra hc
      push Not at hc
      exact hp.ne' (h.p_eq_zero hc)
    have h1 := h.hx m
    have h2 : x m ≤ valA x (q m) := by nlinarith [h.p0 m, h.p1 m]
    unfold valA at h2
    nlinarith [h.q0 m, h.q1 m, mul_nonneg (h.q0 m) (sub_nonneg.2 (hm 0)),
      mul_nonneg (sub_nonneg.2 (h.q1 m)) (sub_nonneg.2 (hm 1))]

theorem d1'_neg (h : EqSystem p q x y) : (-51 + x 1 / 2) - x 3 / 2 < 0 := by
  linarith [h.x_le 1, h.x_nonneg 3]

theorem d1_ne_zero (h : EqSystem p q x y) : (49 + x 0 / 2) - (76 + x 2 / 2) ≠ 0 := by
  intro h0
  have hd := h.d1'_neg
  have key : ∀ s, x s = 49 + x 0 / 2 ∨ x s = x 3 / 2 := by
    intro s
    rcases (h.q1 s).eq_or_lt with hq | hq
    · left
      have h1 := h.hx s
      unfold valA valB at h1
      rw [hq] at h1
      linear_combination h1 - (1 - p s) * h0
    · right
      have hp : p s = 0 := by
        apply h.p_eq_zero
        unfold valA valB
        nlinarith
      have h1 := h.hx s
      rw [hp, h.q_of_p_zero hp] at h1
      unfold valA valB at h1
      linarith
  have b0 := h.x_nonneg 0
  have b3 := h.x_nonneg 3
  have b3' := h.x_le 3
  rcases key 0 with h1 | h1 <;> rcases key 2 with h2 | h2 <;> rcases key 3 with h3 | h3 <;>
    linarith

/-- In every state both players play `0`, both play `1`, or both mix in the interior and are
indifferent. -/
theorem trichotomy (h : EqSystem p q x y) (s : Fin 4) :
    (p s = 1 ∧ q s = 1 ∧ x s = 49 + x 0 / 2 ∧ y s = y 0 / 2) ∨
      (p s = 0 ∧ q s = 0 ∧ x s = x 3 / 2 ∧ y s = y 3 / 2) ∨
      (0 < p s ∧ p s < 1 ∧ 0 < q s ∧ q s < 1 ∧ valA x (q s) = x s ∧ valB x (q s) = x s ∧
        valC y (p s) = y s ∧ valD y (p s) = y s) := by
  have hd := h.d1'_neg
  have hd1 := h.d1_ne_zero
  rcases (h.p0 s).eq_or_lt with hp | hp
  · right; left
    have hq := h.q_of_p_zero hp.symm
    have h1 := h.hx s
    have h2 := h.hy s
    rw [← hp, hq] at h1 h2
    unfold valA valB at h1
    unfold valC valD at h2
    exact ⟨hp.symm, hq, by linarith, by linarith⟩
  rcases (h.p1 s).eq_or_lt with hp' | hp'
  · left
    have hq := h.q_of_p_one hp'
    have h1 := h.hx s
    have h2 := h.hy s
    rw [hp', hq] at h1 h2
    unfold valA valB at h1
    unfold valC valD at h2
    exact ⟨hp', hq, by linarith, by linarith⟩
  right; right
  have hAB : valA x (q s) = valB x (q s) := by
    rcases lt_trichotomy (valA x (q s)) (valB x (q s)) with hc | hc | hc
    · exact absurd (h.p_eq_zero hc) hp.ne'
    · exact hc
    · exact absurd (h.p_eq_one hc) hp'.ne
  have hq : 0 < q s := by
    rcases (h.q0 s).eq_or_lt with hq | hq
    · rw [← hq] at hAB
      unfold valA valB at hAB
      linarith
    · exact hq
  have hq' : q s < 1 := by
    rcases (h.q1 s).eq_or_lt with hq | hq
    · rw [hq] at hAB
      unfold valA valB at hAB
      exact absurd (by linarith) hd1
    · exact hq
  have hCD : valC y (p s) = valD y (p s) := by
    rcases lt_trichotomy (valC y (p s)) (valD y (p s)) with hc | hc | hc
    · exact absurd (h.q_eq_zero hc) hq.ne'
    · exact hc
    · exact absurd (h.q_eq_one hc) hq'.ne
  have h1 := h.hx s
  have h2 := h.hy s
  rw [hAB] at h1
  rw [hCD] at h2
  have h1' : valB x (q s) = x s := by linarith
  have h2' : valD y (p s) = y s := by linarith
  exact ⟨hp, hp', hq, hq', hAB.trans h1', h1', hCD.trans h2', h2'⟩

/-- An indifferent player mixes in the interior. -/
theorem nondegenerate (h : EqSystem p q x y) (s : Fin 4) :
    (valA x (q s) = valB x (q s) → 0 < p s ∧ p s < 1) ∧
      (valC y (p s) = valD y (p s) → 0 < q s ∧ q s < 1) := by
  have hd := h.d1'_neg
  have hd1 := h.d1_ne_zero
  have hd2 := h.d2_pos
  have hd2' := h.d2'_neg
  rcases h.trichotomy s with ⟨hp, hq, -, -⟩ | ⟨hp, hq, -, -⟩ | ⟨h1, h2, h3, h4, -⟩
  · rw [hp, hq]
    unfold valA valB valC valD
    exact ⟨fun h0 => absurd (by linarith) hd1, fun h0 => by linarith⟩
  · rw [hp, hq]
    unfold valA valB valC valD
    exact ⟨fun h0 => by linarith, fun h0 => by linarith⟩
  · exact ⟨fun _ => ⟨h1, h2⟩, fun _ => ⟨h3, h4⟩⟩

/-- If action `0` is worse for player `0` against action `0`, everybody plays `1`. -/
theorem all_one (h : EqSystem p q x y) (hd1 : (49 + x 0 / 2) - (76 + x 2 / 2) < 0) (s : Fin 4) :
    p s = 0 ∧ q s = 0 := by
  have hd := h.d1'_neg
  have hp : p s = 0 := by
    apply h.p_eq_zero
    unfold valA valB
    rcases (h.q0 s).eq_or_lt with hq | hq
    · rw [← hq]; linarith
    · nlinarith [h.q1 s, mul_pos hq (neg_pos.2 hd1)]
  exact ⟨hp, h.q_of_p_zero hp⟩

/-- If action `0` is better for player `0` against action `0`, both play `1` in the state `11`. -/
theorem state_three (h : EqSystem p q x y) (hd1 : 0 < (49 + x 0 / 2) - (76 + x 2 / 2)) :
    p 3 = 0 ∧ q 3 = 0 ∧ x 3 = 0 ∧ y 3 = 0 := by
  have b0 := h.x_le 0
  have b1 := h.x_le 1
  have b3' := h.x_le 3
  have b2 := h.x_nonneg 2
  have h2 : x 3 / 2 ≤ x 2 := by
    have := h.hB 2
    unfold valB at this
    nlinarith [h.q0 2, h.q1 2]
  rcases h.trichotomy 3 with ⟨hp, hq, h3, h4⟩ | ⟨hp, hq, h3, h4⟩ | ⟨-, -, h3, h4, h5, h6, -⟩
  · linarith
  · exact ⟨hp, hq, by linarith, by linarith⟩
  · exfalso
    unfold valA at h5
    unfold valB at h6
    have e1 : x 3 ≤ q 3 * 98 := by nlinarith
    have e2 : q 3 * (76 + x 3 / 4) ≤ x 3 * (1 + q 3) / 2 := by nlinarith
    have e3 : q 3 * 76 ≤ x 3 * (2 + q 3) / 4 := by linarith
    have e4 : x 3 * (2 + q 3) / 4 ≤ q 3 * 98 * (2 + q 3) / 4 := by nlinarith
    nlinarith

end EqSystem

/-! ## The linearised system -/

/-- The differential of `valA`. -/
def dvalA (x dx : Fin 4 → ℝ) (q dq : ℝ) : ℝ :=
  dq * ((49 + x 0 / 2) - (-51 + x 1 / 2)) + (q * dx 0 + (1 - q) * dx 1) / 2

/-- The differential of `valB`. -/
def dvalB (x dx : Fin 4 → ℝ) (q dq : ℝ) : ℝ :=
  dq * ((76 + x 2 / 2) - x 3 / 2) + (q * dx 2 + (1 - q) * dx 3) / 2

/-- The differential of `valC`. -/
def dvalC (y dy : Fin 4 → ℝ) (p dp : ℝ) : ℝ :=
  dp * (y 0 / 2 - (-6 + y 2 / 2)) + (p * dy 0 + (1 - p) * dy 2) / 2

/-- The differential of `valD`. -/
def dvalD (y dy : Fin 4 → ℝ) (p dp : ℝ) : ℝ :=
  dp * ((-18 + y 1 / 2) - y 3 / 2) + (p * dy 1 + (1 - p) * dy 3) / 2

/-- The linearised system at a solution of `EqSystem`. -/
structure LinSystem (p q x y dp dq dx dy : Fin 4 → ℝ) : Prop where
  hx : ∀ s, dx s = dp s * (valA x (q s) - valB x (q s)) +
    p s * dvalA x dx (q s) (dq s) + (1 - p s) * dvalB x dx (q s) (dq s)
  hy : ∀ s, dy s = dq s * (valC y (p s) - valD y (p s)) +
    q s * dvalC y dy (p s) (dp s) + (1 - q s) * dvalD y dy (p s) (dp s)
  hp : ∀ s, valA x (q s) ≠ valB x (q s) → dp s = 0
  hp' : ∀ s, valA x (q s) = valB x (q s) → dvalA x dx (q s) (dq s) = dvalB x dx (q s) (dq s)
  hq : ∀ s, valC y (p s) ≠ valD y (p s) → dq s = 0
  hq' : ∀ s, valC y (p s) = valD y (p s) → dvalC y dy (p s) (dp s) = dvalD y dy (p s) (dp s)

namespace EqSystem

variable {p q x y dp dq dx dy : Fin 4 → ℝ}

theorem lin_one (h : EqSystem p q x y) (l : LinSystem p q x y dp dq dx dy) {s : Fin 4}
    (hp : p s = 1) : dp s = 0 ∧ dq s = 0 ∧ dx s = dx 0 / 2 ∧ dy s = dy 0 / 2 := by
  have hq := h.q_of_p_one hp
  have n := h.nondegenerate s
  have hdp := l.hp s fun hc => by linarith [(n.1 hc).2]
  have hdq := l.hq s fun hc => by linarith [(n.2 hc).2]
  have h1 := l.hx s
  have h2 := l.hy s
  rw [hdp, hdq, hp, hq] at h1 h2
  unfold dvalA dvalB at h1
  unfold dvalC dvalD at h2
  exact ⟨hdp, hdq, by linarith, by linarith⟩

theorem lin_zero (h : EqSystem p q x y) (l : LinSystem p q x y dp dq dx dy) {s : Fin 4}
    (hp : p s = 0) : dp s = 0 ∧ dq s = 0 ∧ dx s = dx 3 / 2 ∧ dy s = dy 3 / 2 := by
  have hq := h.q_of_p_zero hp
  have n := h.nondegenerate s
  have hdp := l.hp s fun hc => by linarith [(n.1 hc).1]
  have hdq := l.hq s fun hc => by linarith [(n.2 hc).1]
  have h1 := l.hx s
  have h2 := l.hy s
  rw [hdp, hdq, hp, hq] at h1 h2
  unfold dvalA dvalB at h1
  unfold dvalC dvalD at h2
  exact ⟨hdp, hdq, by linarith, by linarith⟩

theorem lin_mix (l : LinSystem p q x y dp dq dx dy) {s : Fin 4}
    (h1 : valA x (q s) = x s) (h2 : valB x (q s) = x s) (h3 : valC y (p s) = y s)
    (h4 : valD y (p s) = y s) :
    dvalA x dx (q s) (dq s) = dx s ∧ dvalB x dx (q s) (dq s) = dx s ∧
      dvalC y dy (p s) (dp s) = dy s ∧ dvalD y dy (p s) (dp s) = dy s := by
  have e1 := l.hp' s (h1.trans h2.symm)
  have e2 := l.hq' s (h3.trans h4.symm)
  have e3 := l.hx s
  have e4 := l.hy s
  rw [h1, h2, e1] at e3
  rw [h3, h4, e2] at e4
  have e3' : dvalB x dx (q s) (dq s) = dx s := by linarith
  have e4' : dvalD y dy (p s) (dp s) = dy s := by linarith
  exact ⟨e1.trans e3', e3', e2.trans e4', e4'⟩

theorem mul_eq_zero_left {a b : ℝ} (h : a * b = 0) (hb : b ≠ 0) : a = 0 :=
  (mul_eq_zero.1 h).resolve_right hb

/-- Two states in which both players mix have the same mix. -/
theorem mix_unique (h : EqSystem p q x y) {s t : Fin 4}
    (h1 : valA x (q s) = valB x (q s)) (h2 : valC y (p s) = valD y (p s))
    (h1' : valA x (q t) = valB x (q t)) (h2' : valC y (p t) = valD y (p t))
    (hd1 : 0 < (49 + x 0 / 2) - (76 + x 2 / 2)) : q s = q t ∧ p s = p t := by
  have a := h.d1'_neg
  have b := h.d2_pos
  have c := h.d2'_neg
  unfold valA valB at h1 h1'
  unfold valC valD at h2 h2'
  constructor
  · refine sub_eq_zero.1 (mul_eq_zero_left (b := ((49 + x 0 / 2) - (76 + x 2 / 2)) -
      ((-51 + x 1 / 2) - x 3 / 2)) ?_ (by linarith))
    linear_combination h1 - h1'
  · refine sub_eq_zero.1 (mul_eq_zero_left (b := (y 0 / 2 - (-18 + y 1 / 2)) -
      ((-6 + y 2 / 2) - y 3 / 2)) ?_ (by linarith))
    linear_combination h2 - h2'

theorem kernel_a (h : EqSystem p q x y) (l : LinSystem p q x y dp dq dx dy)
    (hx3 : x 3 = 0) (hy3 : y 3 = 0)
    (hdx3 : dx 3 = 0) (hdy3 : dy 3 = 0)
    (ex0 : x 0 = 98) (ey0 : y 0 = 0) (hp0 : p 0 = 1) (ex1 : x 1 = 49 + x 0 / 2)
    (ey1 : y 1 = y 0 / 2) (hp1 : p 1 = 1)
    (m : 0 < p 2 ∧ p 2 < 1 ∧ 0 < q 2 ∧ q 2 < 1 ∧ valA x (q 2) = x 2 ∧ valB x (q 2) = x 2 ∧
      valC y (p 2) = y 2 ∧ valD y (p 2) = y 2) :
    dp 2 = 0 ∧ dq 2 = 0 := by
  obtain ⟨-, -, hdx0, hdy0⟩ := h.lin_one l hp0
  obtain ⟨-, -, hdx1, hdy1⟩ := h.lin_one l hp1
  have hdx0 : dx 0 = 0 := by linarith
  have hdy0 : dy 0 = 0 := by linarith
  have ex1 : x 1 = 98 := by linarith
  have ey1 : y 1 = 0 := by linarith
  obtain ⟨p0, p1, q0, q1, mA, mB, mC, mD⟩ := m
  obtain ⟨lA, lB, lC, lD⟩ := lin_mix l mA mB mC mD
  unfold valA at mA
  unfold valB at mB
  unfold valC at mC
  unfold valD at mD
  unfold dvalA at lA
  unfold dvalB at lB
  unfold dvalC at lC
  unfold dvalD at lD
  simp only [hx3, hy3, hdx3, hdy3, ex0, ey0, ex1, ey1, hdx0, hdy0, hdx1, hdy1] at *
  constructor
  · refine mul_eq_zero_left (b := 15 + 18 * p 2) ?_ (by linarith)
    linear_combination lC - (1 + p 2) / 2 * lD - dp 2 / 2 * mD
  · refine mul_eq_zero_left (b := 100 * q 2 - 25) ?_ ?_
    · linear_combination lB - (1 - q 2 / 2) * lA + dq 2 / 2 * mA
    · intro hc
      have e : q 2 = 1 / 4 := by linarith
      rw [e] at mA mB
      linarith

theorem kernel_b (h : EqSystem p q x y) (l : LinSystem p q x y dp dq dx dy)
    (hx3 : x 3 = 0) (hy3 : y 3 = 0)
    (hdx3 : dx 3 = 0) (hdy3 : dy 3 = 0)
    (ex2 : x 2 = 0) (ey2 : y 2 = 0) (hdx2 : dx 2 = 0)
    (hdy2 : dy 2 = 0) (ex0 : x 0 = 49 + x 0 / 2) (ey0 : y 0 = y 0 / 2) (hp0 : p 0 = 1)
    (m : 0 < p 1 ∧ p 1 < 1 ∧ 0 < q 1 ∧ q 1 < 1 ∧ valA x (q 1) = x 1 ∧ valB x (q 1) = x 1 ∧
      valC y (p 1) = y 1 ∧ valD y (p 1) = y 1) :
    dp 1 = 0 ∧ dq 1 = 0 := by
  obtain ⟨-, -, hdx0, hdy0⟩ := h.lin_one l hp0
  have hdx0 : dx 0 = 0 := by linarith
  have hdy0 : dy 0 = 0 := by linarith
  have ex0 : x 0 = 98 := by linarith
  have ey0 : y 0 = 0 := by linarith
  have hy1 := h.y_nonpos 1
  obtain ⟨p0, p1, q0, q1, mA, mB, mC, mD⟩ := m
  obtain ⟨lA, lB, lC, lD⟩ := lin_mix l mA mB mC mD
  unfold valA at mA
  unfold valB at mB
  unfold valC at mC
  unfold valD at mD
  unfold dvalA at lA
  unfold dvalB at lB
  unfold dvalC at lC
  unfold dvalD at lD
  simp only [hx3, hy3, hdx3, hdy3, ex0, ey0, ex2, ey2, hdx0, hdy0, hdx2, hdy2] at *
  constructor
  · refine mul_eq_zero_left (b := -24 + y 1 / 2 + 3 * p 1) ?_ (by linarith)
    linear_combination lD - (1 - p 1 / 2) * lC
  · refine mul_eq_zero_left (b := 111 - 76 * q 1) ?_ (by linarith)
    linear_combination lA - (1 + q 1) / 2 * lB - dq 1 / 2 * mB

theorem kernel_c (h : EqSystem p q x y) (l : LinSystem p q x y dp dq dx dy)
    (hx3 : x 3 = 0) (hy3 : y 3 = 0)
    (hdx3 : dx 3 = 0) (hdy3 : dy 3 = 0)
    (ex2 : x 2 = 0) (ey2 : y 2 = 0) (hdx2 : dx 2 = 0)
    (hdy2 : dy 2 = 0) (ex1 : x 1 = 49 + x 0 / 2) (ey1 : y 1 = y 0 / 2) (hp1 : p 1 = 1)
    (m : 0 < p 0 ∧ p 0 < 1 ∧ 0 < q 0 ∧ q 0 < 1 ∧ valA x (q 0) = x 0 ∧ valB x (q 0) = x 0 ∧
      valC y (p 0) = y 0 ∧ valD y (p 0) = y 0) :
    dp 0 = 0 ∧ dq 0 = 0 := by
  obtain ⟨-, -, hdx1, hdy1⟩ := h.lin_one l hp1
  have hx0 := h.x_nonneg 0
  have hy0 := h.neg_nine_le_y 0
  obtain ⟨p0, p1, q0, q1, mA, mB, mC, mD⟩ := m
  obtain ⟨lA, lB, lC, lD⟩ := lin_mix l mA mB mC mD
  unfold valA at mA
  unfold valB at mB
  unfold valC at mC
  unfold valD at mD
  unfold dvalA at lA
  unfold dvalB at lB
  unfold dvalC at lC
  unfold dvalD at lD
  simp only [hx3, hy3, hdx3, hdy3, ex1, ey1, ex2, ey2, hdx1, hdy1, hdx2, hdy2] at *
  constructor
  · refine mul_eq_zero_left (b := 24 - 21 / 2 * p 0 + y 0 / 4) ?_ (by linarith)
    linear_combination (1 - p 0 / 4) * lC - (1 - p 0 / 2) * lD
  · refine mul_eq_zero_left (b := 37 / 2 + x 0 / 4 + 19 * q 0) ?_ (by linarith)
    linear_combination lA - (3 / 4 - q 0 / 4) * lB

theorem kernel_d (h : EqSystem p q x y) (l : LinSystem p q x y dp dq dx dy)
    (hx3 : x 3 = 0) (hy3 : y 3 = 0)
    (hdx3 : dx 3 = 0) (hdy3 : dy 3 = 0)
    (ex2 : x 2 = 0) (ey2 : y 2 = 0) (hdx2 : dx 2 = 0)
    (hdy2 : dy 2 = 0) (ex1 : x 1 = x 3 / 2) (ey1 : y 1 = y 3 / 2) (hp1 : p 1 = 0)
    (m : 0 < p 0 ∧ p 0 < 1 ∧ 0 < q 0 ∧ q 0 < 1 ∧ valA x (q 0) = x 0 ∧ valB x (q 0) = x 0 ∧
      valC y (p 0) = y 0 ∧ valD y (p 0) = y 0) :
    dp 0 = 0 ∧ dq 0 = 0 := by
  obtain ⟨-, -, hdx1, hdy1⟩ := h.lin_zero l hp1
  have hx0 := h.x_nonneg 0
  have hy0 := h.neg_nine_le_y 0
  obtain ⟨p0, p1, q0, q1, mA, mB, mC, mD⟩ := m
  obtain ⟨lA, lB, lC, lD⟩ := lin_mix l mA mB mC mD
  unfold valA at mA
  unfold valB at mB
  unfold valC at mC
  unfold valD at mD
  unfold dvalA at lA
  unfold dvalB at lB
  unfold dvalC at lC
  unfold dvalD at lD
  simp only [hx3, hy3, hdx3, hdy3, ex1, ey1, ex2, ey2, hdx1, hdy1, hdx2, hdy2] at *
  constructor
  · refine mul_eq_zero_left (b := y 0 / 2 + 24 - 9 * p 0) ?_ (by linarith)
    linear_combination lC - (1 - p 0 / 2) * lD
  · refine mul_eq_zero_left (b := 24 + x 0 / 2 + 38 * q 0) ?_ (by linarith)
    linear_combination lA - (1 - q 0 / 2) * lB

theorem kernel_e (h : EqSystem p q x y) (l : LinSystem p q x y dp dq dx dy)
    (hd1 : 0 < (49 + x 0 / 2) - (76 + x 2 / 2)) (hx3 : x 3 = 0) (hy3 : y 3 = 0)
    (hdx3 : dx 3 = 0) (hdy3 : dy 3 = 0)
    (ex2 : x 2 = 0) (ey2 : y 2 = 0) (hdx2 : dx 2 = 0)
    (hdy2 : dy 2 = 0)
    (m : 0 < p 0 ∧ p 0 < 1 ∧ 0 < q 0 ∧ q 0 < 1 ∧ valA x (q 0) = x 0 ∧ valB x (q 0) = x 0 ∧
      valC y (p 0) = y 0 ∧ valD y (p 0) = y 0)
    (m1 : 0 < p 1 ∧ p 1 < 1 ∧ 0 < q 1 ∧ q 1 < 1 ∧ valA x (q 1) = x 1 ∧ valB x (q 1) = x 1 ∧
      valC y (p 1) = y 1 ∧ valD y (p 1) = y 1) :
    (dp 0 = 0 ∧ dq 0 = 0) ∧ (dp 1 = 0 ∧ dq 1 = 0) := by
  obtain ⟨p0, p1, q0, q1, mA, mB, mC, mD⟩ := m
  obtain ⟨-, -, -, -, mA1, mB1, mC1, mD1⟩ := m1
  obtain ⟨hqe, hpe⟩ := h.mix_unique (mA.trans mB.symm) (mC.trans mD.symm)
    (mA1.trans mB1.symm) (mC1.trans mD1.symm) hd1
  have hxe : x 0 = x 1 := by rw [← mA, ← mA1, hqe]
  have hye : y 0 = y 1 := by rw [← mC, ← mC1, hpe]
  obtain ⟨lA, lB, lC, lD⟩ := lin_mix l mA mB mC mD
  obtain ⟨lA1, lB1, lC1, lD1⟩ := lin_mix l mA1 mB1 mC1 mD1
  clear mA mB mC mD mA1 mB1 mC1 mD1
  rw [← hqe] at lA1 lB1
  rw [← hpe] at lC1 lD1
  unfold dvalA at lA lA1
  unfold dvalB at lB lB1
  unfold dvalC at lC lC1
  unfold dvalD at lD lD1
  simp only [hx3, hy3, hdx3, hdy3, ex2, ey2, hdx2, hdy2, ← hxe, ← hye] at *
  have eq01 : dq 0 = dq 1 := by linarith
  have ep01 : dp 0 = dp 1 := by linarith
  have eg : dy 0 = dy 1 := by
    rw [← lC, ← lC1, ep01]
  have r1 : dq 0 = 0 := by
    rw [← eq01] at lB1 lA1
    have : dx 0 = dx 1 := by linarith
    rw [← this] at lA
    linarith
  have r2 : dp 0 = 0 := by
    rw [← eg] at lD
    linarith
  exact ⟨⟨r2, r1⟩, ⟨by linarith, by linarith⟩⟩

/-- The linearised system has only the solution `0`. -/
theorem kernel (h : EqSystem p q x y) (l : LinSystem p q x y dp dq dx dy) (s : Fin 4) :
    dp s = 0 ∧ dq s = 0 := by
  rcases lt_or_gt_of_ne h.d1_ne_zero with hd1 | hd1
  · have := h.lin_zero l (h.all_one hd1 s).1
    exact ⟨this.1, this.2.1⟩
  obtain ⟨hp3, hq3, hx3, hy3⟩ := h.state_three hd1
  obtain ⟨hdp3, hdq3, hdx3, hdy3⟩ := h.lin_zero l hp3
  have hdx3 : dx 3 = 0 := by linarith
  have hdy3 : dy 3 = 0 := by linarith
  have hd1' := h.d1'_neg
  have bx0 := h.x_le 0
  have by0 := h.neg_nine_le_y 0
  have by0' := h.y_nonpos 0
  have by1 := h.neg_nine_le_y 1
  have by1' := h.y_nonpos 1
  have by2 := h.neg_nine_le_y 2
  have by2' := h.y_nonpos 2
  have bx0' := h.x_nonneg 0
  have bx1' := h.x_nonneg 1
  have bx2' := h.x_nonneg 2
  suffices H : (dp 0 = 0 ∧ dq 0 = 0) ∧ (dp 1 = 0 ∧ dq 1 = 0) ∧ (dp 2 = 0 ∧ dq 2 = 0) by
    fin_cases s
    · exact H.1
    · exact H.2.1
    · exact H.2.2
    · exact ⟨hdp3, hdq3⟩
  have t0 := h.trichotomy 0
  have t1 := h.trichotomy 1
  have t2 := h.trichotomy 2
  rcases t2 with ⟨hp2, hq2, ex2, ey2⟩ | ⟨hp2, hq2, ex2, ey2⟩ |
    ⟨hp2, hp2', hq2, hq2', mA2, mB2, mC2, mD2⟩
  · exfalso
    linarith
  · -- the state `10` plays `11`
    obtain ⟨hdp2, hdq2, hdx2, hdy2⟩ := h.lin_zero l hp2
    refine ⟨?_, ?_, hdp2, hdq2⟩ <;> clear hp2 hq2 hdp2 hdq2 <;>
    rw [hx3] at ex2 <;> rw [hy3] at ey2 <;> rw [hdx3] at hdx2 <;> rw [hdy3] at hdy2 <;>
    norm_num at ex2 ey2 hdx2 hdy2
    all_goals
      rcases t0 with ⟨hp0, hq0, ex0, ey0⟩ | ⟨hp0, hq0, ex0, ey0⟩ |
        ⟨hp0, hp0', hq0, hq0', mA0, mB0, mC0, mD0⟩
    all_goals try (exfalso; linarith)
    all_goals
      rcases t1 with ⟨hp1, hq1, ex1, ey1⟩ | ⟨hp1, hq1, ex1, ey1⟩ |
        ⟨hp1, hp1', hq1, hq1', mA1, mB1, mC1, mD1⟩
    all_goals first
      | exact ⟨(h.lin_one l hp0).1, (h.lin_one l hp0).2.1⟩
      | exact ⟨(h.lin_one l hp1).1, (h.lin_one l hp1).2.1⟩
      | exact ⟨(h.lin_zero l hp1).1, (h.lin_zero l hp1).2.1⟩
      | skip
    · exact (kernel_c h l hx3 hy3 hdx3 hdy3 ex2 ey2 hdx2 hdy2 ex1 ey1 hp1
        ⟨hp0, hp0', hq0, hq0', mA0, mB0, mC0, mD0⟩)
    · exact (kernel_d h l hx3 hy3 hdx3 hdy3 ex2 ey2 hdx2 hdy2 ex1 ey1 hp1
        ⟨hp0, hp0', hq0, hq0', mA0, mB0, mC0, mD0⟩)
    · exact (kernel_e h l hd1 hx3 hy3 hdx3 hdy3 ex2 ey2 hdx2 hdy2
        ⟨hp0, hp0', hq0, hq0', mA0, mB0, mC0, mD0⟩
        ⟨hp1, hp1', hq1, hq1', mA1, mB1, mC1, mD1⟩).1
    · exact (kernel_b h l hx3 hy3 hdx3 hdy3 ex2 ey2 hdx2 hdy2 ex0 ey0 hp0
        ⟨hp1, hp1', hq1, hq1', mA1, mB1, mC1, mD1⟩)
    · exact (kernel_e h l hd1 hx3 hy3 hdx3 hdy3 ex2 ey2 hdx2 hdy2
        ⟨hp0, hp0', hq0, hq0', mA0, mB0, mC0, mD0⟩
        ⟨hp1, hp1', hq1, hq1', mA1, mB1, mC1, mD1⟩).2
  · -- the state `10` mixes
    rcases t0 with ⟨hp0, hq0, ex0, ey0⟩ | ⟨hp0, hq0, ex0, ey0⟩ |
      ⟨hp0, hp0', hq0, hq0', mA0, mB0, mC0, mD0⟩
    · have ex0' : x 0 = 98 := by linarith
      have ey0' : y 0 = 0 := by linarith
      rcases t1 with ⟨hp1, hq1, ex1, ey1⟩ | ⟨hp1, hq1, ex1, ey1⟩ |
        ⟨hp1, hp1', hq1, hq1', mA1, mB1, mC1, mD1⟩
      · exact ⟨⟨(h.lin_one l hp0).1, (h.lin_one l hp0).2.1⟩,
          ⟨(h.lin_one l hp1).1, (h.lin_one l hp1).2.1⟩,
          kernel_a h l hx3 hy3 hdx3 hdy3 ex0' ey0' hp0 ex1 ey1 hp1
            ⟨hp2, hp2', hq2, hq2', mA2, mB2, mC2, mD2⟩⟩
      · exfalso
        unfold valA at mA2
        unfold valB at mB2
        rw [ex1, hx3, ex0'] at mA2
        rw [hx3] at mB2
        have : 149 * q 2 ^ 2 - 197 * q 2 + 102 = 0 := by
          linear_combination (-(2 - q 2)) * mA2 + 2 * mB2
        nlinarith [sq_nonneg (q 2 - 197 / 298)]
      · exfalso
        have hq12 := (h.mix_unique (mA1.trans mB1.symm) (mC1.trans mD1.symm)
          (mA2.trans mB2.symm) (mC2.trans mD2.symm) hd1).1
        have hx12 : x 1 = x 2 := by rw [← mA1, ← mA2, hq12]
        unfold valA at mA2
        unfold valB at mB2
        rw [hx12, ex0'] at mA2
        rw [hx3] at mB2
        have : 225 * q 2 ^ 2 - 273 * q 2 + 102 = 0 := by
          linear_combination (-(2 - q 2)) * mA2 + (1 + q 2) * mB2
        nlinarith [sq_nonneg (q 2 - 273 / 450)]
    · exfalso
      linarith
    · exfalso
      have hq02 := (h.mix_unique (mA0.trans mB0.symm) (mC0.trans mD0.symm)
        (mA2.trans mB2.symm) (mC2.trans mD2.symm) hd1).1
      have hx02 : x 0 = x 2 := by rw [← mA0, ← mA2, hq02]
      linarith

end EqSystem

end LoopGT.AlgorithmicCollusion.MixedEquilibriaUnstableRefutation
