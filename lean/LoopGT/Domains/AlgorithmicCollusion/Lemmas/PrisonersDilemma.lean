module

public import LoopGT.Domains.AlgorithmicCollusion.Lemmas.Pure

/-!
# Domain `algorithmic_collusion`: the Prisoners' dilemma and Nash reversion

The repeated Prisoners' dilemma of [CCPW26], Appendix B. Its stage game has the unique pure
equilibrium `DD`, and the pure minmax payoff of each player is `0`. With recall `m = 1` the state
is the last profile and moves to the profile just played. The one-recall Nash-reversion profile
plays `CC` in the state `CC` and `DD` elsewhere; its value is `1 / (1 - δ)` in `CC` and `0`
elsewhere. From `CC` the best deviation earns `1 + g` against `1 / (1 - δ)`; elsewhere
cooperating earns `-g` against `0`. So the profile is an equilibrium of the unperturbed game
exactly when `1 + g ≤ 1 / (1 - δ)`.

The actions, players and profiles below are typed by the instance, `pdC`, `pdD`, `pdCC`, `pdDD`;
they are definitionally `0`, `1`, `pdCooperate` and `pdDefect`. Facts about stage payoffs are
proved on `Fin 2` and transferred by definitional unfolding.
-/

@[expose] public section

noncomputable section

namespace LoopGT.AlgorithmicCollusion

open Instance

theorem fin_two_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-! ## Stage game -/

section Stage

variable (g δ : ℝ) (m : ℕ)

/-- The action `C`. -/
def pdC : (prisonersDilemma g δ m).Action := ⟨0, by simp [prisonersDilemma]⟩

/-- The action `D`. -/
def pdD : (prisonersDilemma g δ m).Action := ⟨1, by simp [prisonersDilemma]⟩

/-- The row player. -/
def pdRow : (prisonersDilemma g δ m).Player := ⟨0, by simp [prisonersDilemma]⟩

/-- The profile `CC`. -/
def pdCC : (prisonersDilemma g δ m).Profile := fun _ => pdC g δ m

/-- The profile `DD`. -/
def pdDD : (prisonersDilemma g δ m).Profile := fun _ => pdD g δ m

theorem pdCooperate_eq : (pdCooperate : (prisonersDilemma g δ m).Profile) = pdCC g δ m := rfl

theorem pdDefect_eq : (pdDefect : (prisonersDilemma g δ m).Profile) = pdDD g δ m := rfl

theorem pd_action_cases (a : (prisonersDilemma g δ m).Action) : a = pdC g δ m ∨ a = pdD g δ m := by
  rcases a with ⟨_ | _ | v, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp [prisonersDilemma] at h

theorem pd_payoff_cc (i : (prisonersDilemma g δ m).Player) :
    (prisonersDilemma g δ m).payoff i (pdCC g δ m) = 1 := by
  have h : ∀ i : Fin 2, (if i = 0 then pdStagePayoff g (pdCooperate 0) (pdCooperate 1)
      else pdStagePayoff g (pdCooperate 1) (pdCooperate 0)) = 1 := fun i => by
    split_ifs <;> simp [pdStagePayoff, pdCooperate]
  exact h i

theorem pd_payoff_dd (i : (prisonersDilemma g δ m).Player) :
    (prisonersDilemma g δ m).payoff i (pdDD g δ m) = 0 := by
  have h : ∀ i : Fin 2, (if i = 0 then pdStagePayoff g (pdDefect 0) (pdDefect 1)
      else pdStagePayoff g (pdDefect 1) (pdDefect 0)) = 0 := fun i => by
    split_ifs <;> simp [pdStagePayoff, pdDefect]
  exact h i

/-- Defecting against a cooperator earns `1 + g`. -/
theorem pd_payoff_update_cc (i : (prisonersDilemma g δ m).Player) :
    (prisonersDilemma g δ m).payoff i (Function.update (pdCC g δ m) i (pdD g δ m)) = 1 + g := by
  have h : ∀ i : Fin 2, (if i = 0 then pdStagePayoff g (Function.update pdCooperate i 1 0)
      (Function.update pdCooperate i 1 1) else pdStagePayoff g (Function.update pdCooperate i 1 1)
      (Function.update pdCooperate i 1 0)) = 1 + g := fun i => by
    rcases fin_two_eq i with rfl | rfl <;> simp [pdStagePayoff, pdCooperate]
  exact h i

/-- Cooperating against a defector earns `-g`. -/
theorem pd_payoff_update_dd (i : (prisonersDilemma g δ m).Player) :
    (prisonersDilemma g δ m).payoff i (Function.update (pdDD g δ m) i (pdC g δ m)) = -g := by
  have h : ∀ i : Fin 2, (if i = 0 then pdStagePayoff g (Function.update pdDefect i 0 0)
      (Function.update pdDefect i 0 1) else pdStagePayoff g (Function.update pdDefect i 0 1)
      (Function.update pdDefect i 0 0)) = -g := fun i => by
    rcases fin_two_eq i with rfl | rfl <;> simp [pdStagePayoff, pdDefect]
  exact h i

theorem pd_update_cc_ne (i : (prisonersDilemma g δ m).Player) :
    Function.update (pdCC g δ m) i (pdD g δ m) ≠ pdCC g δ m := by
  have h : ∀ i : Fin 2, Function.update pdCooperate i 1 ≠ pdCooperate := fun i h => by
    have := congrFun h i
    simp [pdCooperate] at this
  exact h i

theorem pd_update_dd_ne (i : (prisonersDilemma g δ m).Player) :
    Function.update (pdDD g δ m) i (pdC g δ m) ≠ pdCC g δ m := by
  have h : ∀ i : Fin 2, Function.update pdDefect i 0 ≠ pdCooperate := fun i h => by
    rcases fin_two_eq i with rfl | rfl
    · have := congrFun h 1; simp [pdDefect, pdCooperate] at this
    · have := congrFun h 0; simp [pdDefect, pdCooperate] at this
  exact h i

theorem pd_dd_ne : pdDD g δ m ≠ pdCC g δ m := by
  have h : pdDefect ≠ pdCooperate := fun h => by
    have := congrFun h 0
    simp [pdDefect, pdCooperate] at this
  exact h

/-- `DD` is the only pure stage Nash equilibrium of the Prisoners' dilemma, for `g > 0`. -/
theorem pd_isStageNash_iff {g : ℝ} (hg : 0 < g) (e : (prisonersDilemma g δ m).Profile) :
    (prisonersDilemma g δ m).IsStageNash e ↔ e = pdDD g δ m := by
  have h : ∀ e : Fin 2 → Fin 2, (∀ (i b : Fin 2),
      (if i = 0 then pdStagePayoff g (Function.update e i b 0) (Function.update e i b 1)
        else pdStagePayoff g (Function.update e i b 1) (Function.update e i b 0)) ≤
      (if i = 0 then pdStagePayoff g (e 0) (e 1) else pdStagePayoff g (e 1) (e 0))) ↔
      e = pdDefect := fun e => by
    constructor
    · intro h
      rcases fin_two_eq (e 0) with h0 | h0 <;> rcases fin_two_eq (e 1) with h1 | h1
      · have := h 0 1; simp [pdStagePayoff, h0, h1] at this; linarith
      · have := h 0 1; simp [pdStagePayoff, h0, h1] at this; linarith
      · have := h 1 1; simp [pdStagePayoff, h0, h1] at this; linarith
      · funext j
        rcases fin_two_eq j with rfl | rfl
        · simp [pdDefect, h0]
        · simp [pdDefect, h1]
    · rintro rfl i b
      rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq b with rfl | rfl <;>
        simp [pdStagePayoff, pdDefect] <;> linarith
  exact h e

/-- The pure minmax payoff of each player of the Prisoners' dilemma is `0`, for `g ≥ 0`. -/
theorem pd_pureMinmax {g : ℝ} (hg : 0 ≤ g) (i : (prisonersDilemma g δ m).Player) :
    (prisonersDilemma g δ m).pureMinmax i = 0 := by
  have hD : ∀ a : (prisonersDilemma g δ m).Profile,
      0 ≤ (prisonersDilemma g δ m).payoff i (Function.update a i (pdD g δ m)) := by
    have h : ∀ (i : Fin 2) (a : Fin 2 → Fin 2), 0 ≤
        (if i = 0 then pdStagePayoff g (Function.update a i 1 0) (Function.update a i 1 1)
          else pdStagePayoff g (Function.update a i 1 1) (Function.update a i 1 0)) := by
      intro i a
      rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq (a 0) with h0 | h0 <;>
        rcases fin_two_eq (a 1) with h1 | h1 <;>
        simp [pdStagePayoff, h0, h1] <;> linarith
    exact fun a => h i a
  have hDD : ∀ b : (prisonersDilemma g δ m).Action,
      (prisonersDilemma g δ m).payoff i (Function.update (pdDD g δ m) i b) ≤ 0 := by
    have h : ∀ (i b : Fin 2),
        (if i = 0 then pdStagePayoff g (Function.update pdDefect i b 0)
            (Function.update pdDefect i b 1)
          else pdStagePayoff g (Function.update pdDefect i b 1)
            (Function.update pdDefect i b 0)) ≤ 0 := by
      intro i b
      rcases fin_two_eq i with rfl | rfl <;> rcases fin_two_eq b with rfl | rfl <;>
        simp [pdStagePayoff, pdDefect] <;> linarith
    exact fun b => h i b
  have hne : Nonempty (prisonersDilemma g δ m).Action := ⟨pdC g δ m⟩
  have hbdd : ∀ a : (prisonersDilemma g δ m).Profile, BddAbove (Set.range fun b =>
      (prisonersDilemma g δ m).payoff i (Function.update a i b)) :=
    fun a => (Set.finite_range _).bddAbove
  unfold pureMinmax
  apply le_antisymm
  · refine (ciInf_le (Set.finite_range _).bddBelow (pdDD g δ m)).trans ?_
    exact ciSup_le hDD
  · exact le_ciInf fun a => le_ciSup_of_le (hbdd a) (pdD g δ m) (hD a)

end Stage

/-! ## Nash reversion with recall one -/

section NashReversion

variable {g δ : ℝ}

/-- The profile that Nash reversion plays in the state `s`: `CC` in the state `CC`, `DD`
elsewhere. -/
def pdNRProfile (g δ : ℝ) (s : (prisonersDilemma g δ 1).State) :
    (prisonersDilemma g δ 1).Profile :=
  haveI := Classical.propDecidable
  if ∀ k, s k = pdCC g δ 1 then pdCC g δ 1 else pdDD g δ 1

/-- The state `CC`. -/
def pdCCState (g δ : ℝ) : (prisonersDilemma g δ 1).State :=
  fun _ => pdCC g δ 1

theorem pd_playsProfile :
    PlaysProfile ((prisonersDilemma g δ 1).nashReversion (pdCC g δ 1) (pdDD g δ 1))
      (pdNRProfile g δ) := by
  intro j s x
  by_cases h : ∀ k, s k = pdCC g δ 1 <;> simp [nashReversion, pdNRProfile, h]

theorem pd_next (s : (prisonersDilemma g δ 1).State) (a : (prisonersDilemma g δ 1).Profile) :
    (prisonersDilemma g δ 1).next s a = fun _ => a := by
  funext k
  have hk : ¬ (k.val + 1 < (prisonersDilemma g δ 1).recallLength) := by
    have := k.isLt; simp only [prisonersDilemma] at this ⊢; omega
  unfold next
  simp [hk]

theorem pd_forall_iff (s : (prisonersDilemma g δ 1).State) :
    (∀ k, s k = pdCC g δ 1) ↔ s = pdCCState g δ :=
  ⟨fun h => funext h, fun h k => by rw [h]; rfl⟩

theorem pd_const_eq_iff (b : (prisonersDilemma g δ 1).Profile) :
    ((fun _ => b : (prisonersDilemma g δ 1).State) = pdCCState g δ) ↔ b = pdCC g δ 1 := by
  constructor
  · intro h
    exact congrFun h ⟨0, by simp [prisonersDilemma]⟩
  · rintro rfl
    rfl

theorem pdNRProfile_cc : pdNRProfile g δ (pdCCState g δ) = pdCC g δ 1 := by
  simp [pdNRProfile, (pd_forall_iff _).mpr rfl]

theorem pdNRProfile_ne {s : (prisonersDilemma g δ 1).State} (hs : s ≠ pdCCState g δ) :
    pdNRProfile g δ s = pdDD g δ 1 := by
  simp only [pdNRProfile, mt (pd_forall_iff s).mp hs, ite_false]

/-- The value of Nash reversion: `1 / (1 - δ)` in the state `CC` and `0` elsewhere. -/
def pdNRValue (g δ : ℝ) (s : (prisonersDilemma g δ 1).State) : ℝ :=
  haveI := Classical.propDecidable
  if s = pdCCState g δ then 1 / (1 - δ) else 0

theorem pdNRValue_cc : pdNRValue g δ (pdCCState g δ) = 1 / (1 - δ) := by
  simp [pdNRValue]

theorem pdNRValue_ne {s : (prisonersDilemma g δ 1).State} (hs : s ≠ pdCCState g δ) :
    pdNRValue g δ s = 0 := by
  simp [pdNRValue, hs]

theorem pdNRValue_const_ne {b : (prisonersDilemma g δ 1).Profile} (hb : b ≠ pdCC g δ 1) :
    pdNRValue g δ (fun _ => b) = 0 :=
  pdNRValue_ne (mt (pd_const_eq_iff b).mp hb)

theorem pd_valid (h0 : 0 ≤ δ) (h1 : δ < 1) : (prisonersDilemma g δ 1).Valid :=
  ⟨le_rfl, by simp [prisonersDilemma], h0, h1⟩

theorem pd_continuationValue (h0 : 0 ≤ δ) (h1 : δ < 1) (i : (prisonersDilemma g δ 1).Player) :
    (prisonersDilemma g δ 1).continuationValue 0
      ((prisonersDilemma g δ 1).nashReversion (pdCC g δ 1) (pdDD g δ 1)) i = pdNRValue g δ := by
  refine pd_playsProfile.continuationValue_eq (pd_valid h0 h1) i fun s => ?_
  have hδ : (1 - δ) ≠ 0 := by linarith
  by_cases hs : s = pdCCState g δ
  · subst hs
    rw [pdNRProfile_cc, pd_next, pdNRValue_cc, pd_payoff_cc]
    change 1 / (1 - δ) = 1 + δ * pdNRValue g δ (pdCCState g δ)
    rw [pdNRValue_cc]
    field_simp
    ring
  · rw [pdNRProfile_ne hs, pd_next, pdNRValue_ne hs, pd_payoff_dd,
      pdNRValue_const_ne (pd_dd_ne g δ 1)]
    change (0 : ℝ) = 0 + δ * 0
    ring

/-- The action value of `a` at Nash reversion in the unperturbed game. -/
theorem pd_actionValue (h0 : 0 ≤ δ) (h1 : δ < 1) (i : (prisonersDilemma g δ 1).Player)
    (s : (prisonersDilemma g δ 1).State) (a : (prisonersDilemma g δ 1).Action) :
    (prisonersDilemma g δ 1).actionValue 0
      ((prisonersDilemma g δ 1).nashReversion (pdCC g δ 1) (pdDD g δ 1)) i s a =
      (prisonersDilemma g δ 1).payoff i (Function.update (pdNRProfile g δ s) i a) +
        δ * pdNRValue g δ (fun _ => Function.update (pdNRProfile g δ s) i a) := by
  rw [pd_playsProfile.actionValue, pd_continuationValue h0 h1, pd_next]
  rfl

/-- The action values of Nash reversion in the state `CC`. -/
theorem pd_actionValue_cc (h0 : 0 ≤ δ) (h1 : δ < 1) (i : (prisonersDilemma g δ 1).Player) :
    (prisonersDilemma g δ 1).actionValue 0
        ((prisonersDilemma g δ 1).nashReversion (pdCC g δ 1) (pdDD g δ 1)) i (pdCCState g δ)
        (pdC g δ 1) = 1 / (1 - δ) ∧
      (prisonersDilemma g δ 1).actionValue 0
        ((prisonersDilemma g δ 1).nashReversion (pdCC g δ 1) (pdDD g δ 1)) i (pdCCState g δ)
        (pdD g δ 1) = 1 + g := by
  have hδ : (1 - δ) ≠ 0 := by linarith
  rw [pd_actionValue h0 h1, pd_actionValue h0 h1, pdNRProfile_cc]
  have hC : Function.update (pdCC g δ 1) i (pdC g δ 1) = pdCC g δ 1 :=
    Function.update_eq_self i _
  rw [hC, pd_payoff_cc, pd_payoff_update_cc, pdNRValue_const_ne (pd_update_cc_ne g δ 1 i)]
  constructor
  · change 1 + δ * pdNRValue g δ (pdCCState g δ) = 1 / (1 - δ)
    rw [pdNRValue_cc]
    field_simp
    ring
  · ring

/-- The action values of Nash reversion outside the state `CC`. -/
theorem pd_actionValue_ne (h0 : 0 ≤ δ) (h1 : δ < 1) (i : (prisonersDilemma g δ 1).Player)
    {s : (prisonersDilemma g δ 1).State} (hs : s ≠ pdCCState g δ) :
    (prisonersDilemma g δ 1).actionValue 0
        ((prisonersDilemma g δ 1).nashReversion (pdCC g δ 1) (pdDD g δ 1)) i s (pdC g δ 1) =
        -g ∧
      (prisonersDilemma g δ 1).actionValue 0
        ((prisonersDilemma g δ 1).nashReversion (pdCC g δ 1) (pdDD g δ 1)) i s (pdD g δ 1) =
        0 := by
  rw [pd_actionValue h0 h1, pd_actionValue h0 h1, pdNRProfile_ne hs]
  have hD : Function.update (pdDD g δ 1) i (pdD g δ 1) = pdDD g δ 1 :=
    Function.update_eq_self i _
  rw [hD, pd_payoff_dd, pd_payoff_update_dd, pdNRValue_const_ne (pd_update_dd_ne g δ 1 i),
    pdNRValue_const_ne (pd_dd_ne g δ 1)]
  constructor <;> ring

/-- Nash reversion is an `m`-recall subgame perfect equilibrium of the unperturbed game if and
only if `1 + g ≤ 1 / (1 - δ)`, for `g ≥ 0`. -/
theorem pd_isSPE_iff (hg : 0 ≤ g) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    (prisonersDilemma g δ 1).IsSPE 0
        ((prisonersDilemma g δ 1).nashReversion (pdCC g δ 1) (pdDD g δ 1)) ↔
      1 + g ≤ 1 / (1 - δ) := by
  rw [pd_playsProfile.isSPE_iff (pd_valid h0 h1)]
  constructor
  · intro h
    have := h (pdRow g δ 1) (pdCCState g δ) (pdD g δ 1)
    rw [pdNRProfile_cc, (pd_actionValue_cc h0 h1 _).2] at this
    have h' : pdCC g δ 1 (pdRow g δ 1) = pdC g δ 1 := rfl
    rw [h', (pd_actionValue_cc h0 h1 _).1] at this
    exact this
  · intro hle i s a
    by_cases hs : s = pdCCState g δ
    · subst hs
      rw [pdNRProfile_cc]
      have h' : pdCC g δ 1 i = pdC g δ 1 := rfl
      rw [h', (pd_actionValue_cc h0 h1 i).1]
      rcases pd_action_cases g δ 1 a with rfl | rfl
      · rw [(pd_actionValue_cc h0 h1 i).1]
      · rw [(pd_actionValue_cc h0 h1 i).2]; exact hle
    · rw [pdNRProfile_ne hs]
      have h' : pdDD g δ 1 i = pdD g δ 1 := rfl
      rw [h', (pd_actionValue_ne h0 h1 i hs).2]
      rcases pd_action_cases g δ 1 a with rfl | rfl
      · rw [(pd_actionValue_ne h0 h1 i hs).1]; linarith
      · rw [(pd_actionValue_ne h0 h1 i hs).2]

end NashReversion

end LoopGT.AlgorithmicCollusion
