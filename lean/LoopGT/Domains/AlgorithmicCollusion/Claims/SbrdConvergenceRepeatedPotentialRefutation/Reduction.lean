module

public import LoopGT.Domains.AlgorithmicCollusion.Proofs
public import LoopGT.Domains.AlgorithmicCollusion.Claims.SbrdConvergenceRepeatedPotentialRefutation
public import LoopGT.Domains.AlgorithmicCollusion.Claims.SbrdConvergenceRepeatedPotentialRefutation.Planar

/-!
# The counterexample and its invariant plane

Three players, two actions, recall `1`, `δ = 1/2` and `τ = 1/2`. Every player gets `log 3` if all
three play the same action, and `8 - log 3` if the two others do. The first term is an exact
potential and the second depends on the others' actions alone.

On the profiles `plane q` every player plays the majority action of the last profile with
probability `(1 + X) / 2` if that profile was unanimous and `(1 + Z) / 2` if it was not. The
smoothed best response to `plane q` is `plane (T (K q * X), T (K q * Z))`, and (SBRD) is the
planar field `F`.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation

open LoopGT.AlgorithmicCollusion Instance Matrix Real

/-- The stage payoff: `log 3` if all agree, and `8 - log 3` if the two other players agree. -/
def stage (i : Fin 3) (a : Fin 3 → Fin 2) : ℝ :=
  (if a 0 = a 1 ∧ a 1 = a 2 then log 3 else 0) +
    (if a (i + 1) = a (i + 2) then 8 - log 3 else 0)

/-- The counterexample. -/
abbrev game : Instance where
  numPlayers := 3
  numActions := 2
  payoff := stage
  discount := 1 / 2
  recallLength := 1

theorem game_valid : game.Valid :=
  ⟨by norm_num, by norm_num, by norm_num [game], by norm_num [game]⟩

theorem game_isPotentialGame : game.IsPotentialGame := by
  refine ⟨fun a => if a 0 = a 1 ∧ a 1 = a 2 then log 3 else 0, fun i a b => ?_⟩
  change stage i (Function.update a i b) - stage i a = _
  have h : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i := by decide
  unfold stage
  rw [Function.update_of_ne (h i).1, Function.update_of_ne (h i).2]
  ring

/-- The last profile was unanimous. -/
def Unan (a : Fin 3 → Fin 2) : Prop := a 0 = a 1 ∧ a 1 = a 2

instance : DecidablePred Unan := fun a => inferInstanceAs (Decidable (a 0 = a 1 ∧ a 1 = a 2))

/-- The majority action of a profile. -/
def maj (a : Fin 3 → Fin 2) : Fin 2 := if a 0 = a 1 then a 0 else a 2

/-- The coordinate of `q` that a profile selects. -/
def coord (q : ℝ × ℝ) (a : Fin 3 → Fin 2) : ℝ := if Unan a then q.1 else q.2

/-- The strategy profile with the coordinates `q`. -/
def plane (q : ℝ × ℝ) : game.StrategyProfile :=
  fun _ s b => if b = maj (s 0) then (1 + coord q (s 0)) / 2 else (1 - coord q (s 0)) / 2

/-- The tangent vector with the coordinates `v`. -/
def tangent (v : ℝ × ℝ) : game.StrategyProfile :=
  fun _ s b => if b = maj (s 0) then coord v (s 0) / 2 else -(coord v (s 0) / 2)

/-! ## Finite sums -/

theorem sum_profile (f : (Fin 3 → Fin 2) → ℝ) : ∑ a, f a =
    f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  have h : (Finset.univ : Finset (Fin 3 → Fin 2)) =
      {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0],
        ![1, 1, 1]} := by decide
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- The states are the profiles. -/
def stateEquiv : game.State ≃ (Fin 3 → Fin 2) := Equiv.funUnique (Fin 1) _

theorem sum_state (f : game.State → ℝ) : ∑ s, f s = ∑ a : Fin 3 → Fin 2, f fun _ => a :=
  (Equiv.sum_comp stateEquiv.symm f).symm

theorem profile_cases (P : (Fin 3 → Fin 2) → Prop)
    (h : ∀ x y z : Fin 2, P ![x, y, z]) (a : Fin 3 → Fin 2) : P a := by
  have : a = ![a 0, a 1, a 2] := by
    funext j; fin_cases j <;> rfl
  rw [this]; exact h _ _ _

theorem state_cases (P : game.State → Prop) (h : ∀ x y z : Fin 2, P fun _ => ![x, y, z])
    (s : game.State) : P s := by
  have : s = fun _ => s 0 := by funext k; rw [Subsingleton.elim k 0]
  rw [this]; exact profile_cases (fun a => P fun _ => a) h _

theorem next_eq (s : game.State) (a : game.Profile) : game.next s a = fun _ => a := by
  funext k
  simp [Instance.next]

theorem sum_transition (s : game.State) (a : game.Profile) (f : game.State → ℝ) :
    ∑ s', game.transition s a s' * f s' = f fun _ => a := by
  simp [Instance.transition, next_eq]

theorem transitionMatrix_eq (θ : game.StrategyProfile) (s s' : game.State) :
    game.transitionMatrix θ s s' = game.profileProb θ s (s' 0) := by
  unfold Instance.transitionMatrix Instance.transition
  rw [Finset.sum_eq_single (s' 0)]
  · rw [next_eq, ite_eq_left, one_mul]
    funext k; rw [Subsingleton.elim k 0]
  · intro b _ hb
    rw [next_eq, ite_eq_right, zero_mul]
    intro h; exact hb (by rw [h])
  · simp

theorem profileProb_eq (θ : game.StrategyProfile) (s : game.State) (a : Fin 3 → Fin 2) :
    game.profileProb θ s a = θ (0 : Fin 3) s (a 0) * θ (1 : Fin 3) s (a 1) *
      θ (2 : Fin 3) s (a 2) := by
  unfold Instance.profileProb
  exact Fin.prod_univ_three _

/-! ## The plane -/

theorem coord_mem {q : ℝ × ℝ} (h1 : q.1 ∈ Set.Ico (0 : ℝ) 1) (h2 : q.2 ∈ Set.Ico (0 : ℝ) 1)
    (a : Fin 3 → Fin 2) : 0 ≤ coord q a ∧ coord q a < 1 := by
  unfold coord; split_ifs
  exacts [h1, h2]

theorem plane_isStrategyProfile {q : ℝ × ℝ} (h1 : q.1 ∈ Set.Ico (0 : ℝ) 1)
    (h2 : q.2 ∈ Set.Ico (0 : ℝ) 1) : game.IsStrategyProfile (plane q) := by
  intro i s
  obtain ⟨h3, h4⟩ := coord_mem h1 h2 (s 0)
  refine ⟨fun a => ?_, ?_⟩
  · unfold plane; split_ifs <;> linarith
  · change ∑ a : Fin 2, plane q i s a = 1
    rw [Fin.sum_univ_two]
    unfold plane
    generalize maj (s 0) = m
    fin_cases m <;> simp <;> ring

/-! ## Values -/

/-- A solution of the Bellman equation is the continuation payoff. -/
theorem continuationValue_eq {θ : game.StrategyProfile} (hθ : game.IsStrategyProfile θ)
    (τ : ℝ) (i : game.Player) (v : game.State → ℝ)
    (h : ∀ s, v s = game.perturbedPayoff τ θ i s +
      game.discount * ∑ s', game.transitionMatrix θ s s' * v s') :
    game.continuationValue τ θ i = v := by
  have hN := (neumann (isStochastic_transitionMatrix hθ) game_valid.discount_nonneg
    game_valid.discount_lt_one).2.1
  have hr : (fun s => game.perturbedPayoff τ θ i s) =
      (1 - game.discount • game.transitionMatrix θ) *ᵥ v := by
    funext s
    simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := h s
    simp only [mulVec, dotProduct] at this ⊢
    linarith
  rw [continuationValue, hr, mulVec_mulVec, hN, one_mulVec]

theorem sum_transitionMatrix (θ : game.StrategyProfile) (s : game.State)
    (v : (Fin 3 → Fin 2) → ℝ) :
    ∑ s', game.transitionMatrix θ s s' * v (s' 0) = ∑ a, game.profileProb θ s a * v a := by
  rw [sum_state]
  simp only [transitionMatrix_eq]

/-- The sum over profiles when every player plays `m` with probability `P` and the other action
with probability `Q`. -/
theorem sum_prob (m : Fin 2) (P Q A D R : ℝ) (i : Fin 3) :
    ∑ a : Fin 3 → Fin 2, (if a 0 = m then P else Q) * (if a 1 = m then P else Q) *
        (if a 2 = m then P else Q) *
        ((if Unan a then A else 0) + (if a (i + 1) = a (i + 2) then D else 0) + R) =
      A * (P ^ 3 + Q ^ 3) + D * ((P ^ 2 + Q ^ 2) * (P + Q)) + R * (P + Q) ^ 3 := by
  rw [sum_profile]
  fin_cases m <;> fin_cases i <;> simp [Unan] <;> ring

/-- The constant part of the value. -/
def base (q : ℝ × ℝ) : ℝ := 2 * (4 - log 3 / 4 + gain q.2) + pu q.2 * (2 * (K q - log 3))

/-- The continuation payoff on the plane. -/
def val (q : ℝ × ℝ) (a : Fin 3 → Fin 2) : ℝ :=
  (if Unan a then 2 * (K q - log 3) else 0) + base q

theorem profileProb_plane (q : ℝ × ℝ) (s : game.State) (a : Fin 3 → Fin 2) :
    game.profileProb (plane q) s a =
      (if a 0 = maj (s 0) then (1 + coord q (s 0)) / 2 else (1 - coord q (s 0)) / 2) *
      (if a 1 = maj (s 0) then (1 + coord q (s 0)) / 2 else (1 - coord q (s 0)) / 2) *
      (if a 2 = maj (s 0) then (1 + coord q (s 0)) / 2 else (1 - coord q (s 0)) / 2) := by
  rw [profileProb_eq]; rfl

theorem entropyCost_plane (q : ℝ × ℝ) (i : game.Player) (s : game.State) :
    game.entropyCost (1 / 2) (plane q i s) = -(ent (coord q (s 0)) / 2) := by
  unfold Instance.entropyCost
  change 1 / 2 * ∑ a : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  unfold plane ent
  generalize maj (s 0) = m
  fin_cases m <;> simp <;> ring

theorem perturbedPayoff_plane (q : ℝ × ℝ) (i : game.Player) (s : game.State) :
    game.perturbedPayoff (1 / 2) (plane q) i s = 4 - log 3 / 4 + gain (coord q (s 0)) := by
  unfold Instance.perturbedPayoff Instance.expectedPayoff
  rw [entropyCost_plane]
  have h := sum_prob (maj (s 0)) ((1 + coord q (s 0)) / 2) ((1 - coord q (s 0)) / 2) (log 3)
    (8 - log 3) 0 i
  have e : ∑ a, game.profileProb (plane q) s a * game.payoff i a = _ :=
    (Finset.sum_congr rfl fun a _ => by
      rw [profileProb_plane, add_zero]; rfl).trans h
  rw [e]
  unfold gain
  ring

theorem bellman_gap {q : ℝ × ℝ} (hq : q ∈ square) :
    2 * (K q - log 3) * (1 - 3 / 8 * (q.1 ^ 2 - q.2 ^ 2)) = gain q.1 - gain q.2 := by
  have hd := (den_pos hq).ne'
  have e : K q - log 3 =
      (1 - 3 / 8 * (q.1 ^ 2 - q.2 ^ 2))⁻¹ * ((gain q.1 - gain q.2) / 2) := by
    unfold K; ring
  rw [e]
  generalize 1 - 3 / 8 * (q.1 ^ 2 - q.2 ^ 2) = d at *
  field_simp

theorem mem_square {q : ℝ × ℝ} (h1 : q.1 ∈ Set.Ico (0 : ℝ) 1) (h2 : q.2 ∈ Set.Ico (0 : ℝ) 1) :
    q ∈ square :=
  ⟨⟨by linarith [h1.1], h1.2⟩, ⟨by linarith [h2.1], h2.2⟩⟩

theorem continuationValue_plane {q : ℝ × ℝ} (h1 : q.1 ∈ Set.Ico (0 : ℝ) 1)
    (h2 : q.2 ∈ Set.Ico (0 : ℝ) 1) (i : game.Player) :
    game.continuationValue (1 / 2) (plane q) i = fun s => val q (s 0) := by
  refine continuationValue_eq (plane_isStrategyProfile h1 h2) _ _ _ fun s => ?_
  rw [perturbedPayoff_plane, sum_transitionMatrix]
  have h := sum_prob (maj (s 0)) ((1 + coord q (s 0)) / 2) ((1 - coord q (s 0)) / 2)
    (2 * (K q - log 3)) 0 (base q) 0
  have e : ∑ a, game.profileProb (plane q) s a * val q a = _ :=
    (Finset.sum_congr rfl fun a _ => by
      rw [profileProb_plane, val]; simp only [ite_self, add_zero]).trans h
  rw [e]
  have hg := bellman_gap (mem_square h1 h2)
  change val q (s 0) = _ + 1 / 2 * _
  unfold val base coord pu
  split_ifs
  · linear_combination hg
  · ring

/-! ## The smoothed best response -/

theorem deviationProb_plane (q : ℝ × ℝ) (i : Fin 3) (s : game.State) (a : Fin 2)
    (b : Fin 3 → Fin 2) :
    game.deviationProb (plane q) i s a b = if b i = a then
      (if b (i + 1) = maj (s 0) then (1 + coord q (s 0)) / 2 else (1 - coord q (s 0)) / 2) *
      (if b (i + 2) = maj (s 0) then (1 + coord q (s 0)) / 2 else (1 - coord q (s 0)) / 2)
      else 0 := by
  have h : ∀ i : Fin 3, (Finset.univ.erase i) = {i + 1, i + 2} := by decide
  have h' : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
  unfold Instance.deviationProb
  have e : ∏ j ∈ (Finset.univ : Finset (Fin 3)).erase i, plane q j s (b j) =
      plane q (i + 1) s (b (i + 1)) * plane q (i + 2) s (b (i + 2)) := by
    rw [h i, Finset.prod_pair (h' i)]
  exact congrArg (fun x => if b i = a then x else 0) e

theorem sum_dev (m a : Fin 2) (P Q A D R : ℝ) (i : Fin 3) :
    ∑ b : Fin 3 → Fin 2, (if b i = a then (if b (i + 1) = m then P else Q) *
        (if b (i + 2) = m then P else Q) else 0) *
        ((if Unan b then A else 0) + (if b (i + 1) = b (i + 2) then D else 0) + R) =
      (if a = m then A * P ^ 2 else A * Q ^ 2) + (D * (P ^ 2 + Q ^ 2) + R * (P + Q) ^ 2) := by
  rw [sum_profile]
  fin_cases m <;> fin_cases a <;> fin_cases i <;> simp [Unan] <;> ring

/-- The part of the action values on the plane that does not depend on the action. -/
def rest (q : ℝ × ℝ) (a : Fin 3 → Fin 2) : ℝ :=
  (8 - log 3) * (((1 + coord q a) / 2) ^ 2 + ((1 - coord q a) / 2) ^ 2) +
    base q / 2 * ((1 + coord q a) / 2 + (1 - coord q a) / 2) ^ 2 + ent (coord q a) / 2

theorem stage_add_val (q : ℝ × ℝ) (i : Fin 3) (b : Fin 3 → Fin 2) :
    stage i b + 1 / 2 * val q b = (if Unan b then K q else 0) +
      (if b (i + 1) = b (i + 2) then 8 - log 3 else 0) + base q / 2 := by
  have e : stage i b = (if Unan b then log 3 else 0) +
      (if b (i + 1) = b (i + 2) then 8 - log 3 else 0) := rfl
  rw [e, val]
  split_ifs <;> ring

theorem actionValue_plane {q : ℝ × ℝ} (h1 : q.1 ∈ Set.Ico (0 : ℝ) 1)
    (h2 : q.2 ∈ Set.Ico (0 : ℝ) 1) (i : game.Player) (s : game.State) (a : game.Action) :
    game.actionValue (1 / 2) (plane q) i s a =
      (if a = maj (s 0) then K q * ((1 + coord q (s 0)) / 2) ^ 2
        else K q * ((1 - coord q (s 0)) / 2) ^ 2) + rest q (s 0) := by
  have h := sum_dev (maj (s 0)) a ((1 + coord q (s 0)) / 2) ((1 - coord q (s 0)) / 2) (K q)
    (8 - log 3) (base q / 2) i
  unfold Instance.actionValue
  rw [entropyCost_plane, continuationValue_plane h1 h2]
  have e : ∑ b, game.deviationProb (plane q) i s a b * (game.payoff i b + game.discount *
      ∑ s', game.transition s b s' * val q (s' 0)) = _ :=
    (Finset.sum_congr rfl fun b _ => by
      rw [deviationProb_plane, sum_transition s b fun s' => val q (s' 0)]
      congr 1
      exact stage_add_val q i b).trans h
  rw [e]
  unfold rest
  ring

theorem logit_T (k x R : ℝ) :
    exp ((k * ((1 + x) / 2) ^ 2 + R) / (1 / 2)) /
        (exp ((k * ((1 + x) / 2) ^ 2 + R) / (1 / 2)) +
          exp ((k * ((1 - x) / 2) ^ 2 + R) / (1 / 2))) = (1 + T (k * x)) / 2 ∧
      exp ((k * ((1 - x) / 2) ^ 2 + R) / (1 / 2)) /
        (exp ((k * ((1 + x) / 2) ^ 2 + R) / (1 / 2)) +
          exp ((k * ((1 - x) / 2) ^ 2 + R) / (1 / 2))) = (1 - T (k * x)) / 2 := by
  have e : exp ((k * ((1 + x) / 2) ^ 2 + R) / (1 / 2)) =
      exp (2 * (k * x)) * exp ((k * ((1 - x) / 2) ^ 2 + R) / (1 / 2)) := by
    rw [← exp_add]; congr 1; ring
  rw [e]
  have h1 := exp_pos (2 * (k * x))
  have h2 := exp_pos ((k * ((1 - x) / 2) ^ 2 + R) / (1 / 2))
  generalize hy : exp (2 * (k * x)) = y at *
  generalize exp ((k * ((1 - x) / 2) ^ 2 + R) / (1 / 2)) = z at *
  have e2 : T (k * x) = 1 - 2 / (y + 1) := by subst_vars; rfl
  constructor
  all_goals
    rw [e2]
    field_simp
    ring

/-- A logit with two actions, read off at each action. -/
theorem ite_div (m a : Fin 2) {A B P Q : ℝ} (hP : A / (A + B) = P) (hQ : B / (A + B) = Q) :
    (if a = m then A else B) / ((if (0 : Fin 2) = m then A else B) +
      (if (1 : Fin 2) = m then A else B)) = if a = m then P else Q := by
  subst hP hQ
  fin_cases m <;> fin_cases a <;> simp [add_comm]

/-- The image of `q` under the smoothed best response. -/
def image (q : ℝ × ℝ) : ℝ × ℝ := (T (K q * q.1), T (K q * q.2))

theorem coord_image (q : ℝ × ℝ) (a : Fin 3 → Fin 2) : coord (image q) a = T (K q * coord q a) := by
  unfold coord image; split_ifs <;> rfl

/-- The plane is invariant under the smoothed best response. -/
theorem smoothedBestResponse_plane {q : ℝ × ℝ} (h1 : q.1 ∈ Set.Ico (0 : ℝ) 1)
    (h2 : q.2 ∈ Set.Ico (0 : ℝ) 1) :
    game.smoothedBestResponse (1 / 2) (plane q) = plane (image q) := by
  funext i s a
  obtain ⟨hP, hQ⟩ := logit_T (K q) (coord q (s 0)) (rest q (s 0))
  have e : ∀ a : Fin 2, exp (game.actionValue (1 / 2) (plane q) i s a / (1 / 2)) =
      if a = maj (s 0) then exp ((K q * ((1 + coord q (s 0)) / 2) ^ 2 + rest q (s 0)) / (1 / 2))
      else exp ((K q * ((1 - coord q (s 0)) / 2) ^ 2 + rest q (s 0)) / (1 / 2)) := by
    intro a
    rw [actionValue_plane h1 h2]
    split_ifs <;> rfl
  change exp (game.actionValue (1 / 2) (plane q) i s a / (1 / 2)) /
    ∑ a' : Fin 2, exp (game.actionValue (1 / 2) (plane q) i s a' / (1 / 2)) = _
  rw [Fin.sum_univ_two, e, e, e, ite_div (maj (s 0)) a hP hQ]
  unfold plane
  rw [coord_image]

/-! ## The stationary distribution and the velocity -/

/-- The stationary distribution of the states under `plane (b, c)`. -/
def freqs (b c : ℝ) (s : game.State) : ℝ :=
  if Unan (s 0) then freq b c / 2 else (1 - freq b c) / 6

theorem freqs_isStationary {b c : ℝ} (hb : b ^ 2 < 1) :
    game.IsStationaryDist (game.transitionMatrix (plane (b, c))) (freqs b c) := by
  have h0 := freq_pos c hb
  have h1 := freq_lt_one c hb
  have hf : freq b c * (1 - pu b + pu c) = pu c := by
    have : 1 - pu b + pu c ≠ 0 := by linarith [pu_lt_one hb, pu_pos c]
    unfold freq; field_simp
  refine ⟨fun s => ?_, ?_, ?_⟩
  · unfold freqs; split_ifs <;> linarith
  · rw [sum_state, sum_profile]
    simp [freqs, Unan]
    ring
  · funext s'
    simp only [vecMul, dotProduct, transitionMatrix_eq, profileProb_plane]
    rw [sum_state, sum_profile]
    unfold pu at hf
    revert s'
    refine state_cases _ fun x y z => ?_
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [freqs, Unan, maj, coord] <;>
      first
        | linear_combination (-1 / 2) * hf
        | linear_combination (1 / 6) * hf

theorem isSbrdVelocity_plane {q : ℝ × ℝ} (h1 : q.1 ∈ Set.Ico (0 : ℝ) 1)
    (h2 : q.2 ∈ Set.Ico (0 : ℝ) 1) :
    Challenges.SbrdConvergenceRepeatedPotential.IsSbrdVelocity game (1 / 2) (plane q)
      (tangent (F q)) := by
  refine ⟨freqs (T (K q * q.1)) (T (K q * q.2)), ?_, ?_⟩
  · rw [smoothedBestResponse_plane h1 h2]
    exact freqs_isStationary (T_sq_lt_one _)
  · funext i s a
    unfold Instance.sbrdField
    rw [smoothedBestResponse_plane h1 h2]
    unfold tangent plane freqs coord F image
    split_ifs <;> ring

theorem hasDerivAt_plane {x : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun t => plane (x t)) (tangent v) t := by
  have h1 : HasDerivAt (fun t => (x t).1) v.1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t hx
  have h2 : HasDerivAt (fun t => (x t).2) v.2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivAt t hx
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun s => hasDerivAt_pi.2 fun a => ?_
  unfold plane tangent coord
  split_ifs
  · exact (h1.const_add 1).div_const 2
  · exact (h2.const_add 1).div_const 2
  · exact ((h1.const_sub 1).div_const 2).congr_deriv (by ring)
  · exact ((h2.const_sub 1).div_const 2).congr_deriv (by ring)

theorem continuous_plane : Continuous plane := by
  refine continuous_pi fun i => continuous_pi fun s => continuous_pi fun a => ?_
  unfold plane coord
  split_ifs <;> fun_prop

/-- A rest point of (SBRD) in the plane is a rest point of the planar field. -/
theorem isRest_of_isRestPoint {q : ℝ × ℝ} (h1 : q.1 ∈ Set.Ico (0 : ℝ) 1)
    (h2 : q.2 ∈ Set.Ico (0 : ℝ) 1) (h : game.IsRestPoint (1 / 2) (plane q)) : IsRest q := by
  have e := ((isRestPoint_iff game_valid _ _).1 h).2
  rw [smoothedBestResponse_plane h1 h2] at e
  have e1 := congrFun (congrFun (congrFun e (0 : Fin 3)) fun _ => ![0, 0, 0]) (0 : Fin 2)
  have e2 := congrFun (congrFun (congrFun e (0 : Fin 3)) fun _ => ![0, 0, 1]) (0 : Fin 2)
  simp [plane, maj, coord, Unan, image] at e1 e2
  exact ⟨by linarith, by linarith⟩

end LoopGT.AlgorithmicCollusion.SbrdConvergenceRepeatedPotentialRefutation
