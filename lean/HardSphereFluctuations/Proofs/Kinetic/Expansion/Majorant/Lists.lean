-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.LayerBound

@[expose] public section

/-!
# The outputs along a list of contacts are measurable

For a fixed list of contacts the history exists on a measurable set of starts, and its times, its final flights, the
largest speeds and the collision marks are measurable functions of the start.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.MajorantAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Vectors -/

section Vectors

variable {α : Type*} [MeasurableSpace α]

theorem measurable_dot3 {f g : α → Vec3} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => dot3 (f x) (g x) := by
  unfold dot3
  fun_prop

theorem measurable_normSq3 {f : α → Vec3} (hf : Measurable f) : Measurable fun x => normSq3 (f x) :=
  measurable_dot3 hf hf

theorem measurable_speed {f : α → Vec3} (hf : Measurable f) : Measurable fun x => norm3 (f x) :=
  (measurable_normSq3 hf).sqrt

theorem measurable_sub3 {f g : α → Vec3} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => sub3 (f x) (g x) := by
  unfold sub3
  fun_prop

theorem measurable_smul3 (c : ℝ) {f : α → Vec3} (hf : Measurable f) : Measurable fun x => smul3 c (f x) := by
  unfold smul3
  fun_prop

theorem measurable_postV {f g k : α → Vec3} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    Measurable fun x => postCollisionV (f x) (g x) (k x) := by
  have h := measurable_dot3 (measurable_sub3 hf hg) hk
  unfold postCollisionV
  fun_prop

theorem measurable_postVStar {f g k : α → Vec3} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    Measurable fun x => postCollisionVStar (f x) (g x) (k x) := by
  have h := measurable_dot3 (measurable_sub3 hf hg) hk
  unfold postCollisionVStar
  fun_prop

theorem measurable_crossingDisc (ε : ℝ) {f g : α → Vec3} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => crossingDisc ε (f x) (g x) := by
  have h := measurable_dot3 hf hg
  have h' := measurable_normSq3 hf
  have h'' := measurable_normSq3 hg
  unfold crossingDisc
  fun_prop

theorem measurable_crossingTime (ε : ℝ) {f g : α → Phase} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => crossingTime ε (f x) (g x) := by
  have hx := measurable_sub3 hf.fst hg.fst
  have hv := measurable_sub3 hf.snd hg.snd
  exact ((measurable_dot3 hx hv).neg.sub (measurable_crossingDisc ε hx hv).sqrt).div (measurable_normSq3 hv)

theorem measurable_flightThrough {t : α → ℝ} {y v : α → Vec3} (ht : Measurable t) (hy : Measurable y)
    (hv : Measurable v) : Measurable fun x => flightThrough (t x) (y x) (v x) := by
  unfold flightThrough
  fun_prop

theorem measurable_flightAt (t : ℝ) {f : α → Phase} (hf : Measurable f) : Measurable fun x => flightAt t (f x) := by
  unfold flightAt
  fun_prop

end Vectors

/-! ### One contact -/

section Steps

variable {W : Type} [DecidableEq W]

/-- The set where a contact step has a value. -/
def stepSet (ε : ℝ) (c : W × W × Bool) : Set (W → Phase) :=
  {F | 0 < crossingDisc ε (sub3 (F c.1).1 (F c.2.1).1) (sub3 (F c.1).2 (F c.2.1).2) ∧
    0 < normSq3 (sub3 (F c.1).2 (F c.2.1).2)}

omit [DecidableEq W] in
theorem measurableSet_stepSet (ε : ℝ) (c : W × W × Bool) : MeasurableSet (stepSet ε c) := by
  have ha : Measurable fun F : W → Phase => F c.1 := measurable_pi_apply _
  have hb : Measurable fun F : W → Phase => F c.2.1 := measurable_pi_apply _
  exact (measurableSet_lt measurable_const (measurable_crossingDisc ε (measurable_sub3 ha.fst hb.fst)
    (measurable_sub3 ha.snd hb.snd))).inter
    (measurableSet_lt measurable_const (measurable_normSq3 (measurable_sub3 ha.snd hb.snd)))

/-- The new flights after a contact. -/
noncomputable def stepFlights (ε : ℝ) (c : W × W × Bool) (F : W → Phase) : W → Phase :=
  if c.2.2 then
    Function.update (Function.update F c.1 (flightThrough (crossingTime ε (F c.1) (F c.2.1))
      ((F c.1).1 + crossingTime ε (F c.1) (F c.2.1) • (F c.1).2)
      (postCollisionV (F c.1).2 (F c.2.1).2 (smul3 ε⁻¹ (sub3
        ((F c.1).1 + crossingTime ε (F c.1) (F c.2.1) • (F c.1).2)
        ((F c.2.1).1 + crossingTime ε (F c.1) (F c.2.1) • (F c.2.1).2)))))) c.2.1
      (flightThrough (crossingTime ε (F c.1) (F c.2.1))
        ((F c.2.1).1 + crossingTime ε (F c.1) (F c.2.1) • (F c.2.1).2)
        (postCollisionVStar (F c.1).2 (F c.2.1).2 (smul3 ε⁻¹ (sub3
          ((F c.1).1 + crossingTime ε (F c.1) (F c.2.1) • (F c.1).2)
          ((F c.2.1).1 + crossingTime ε (F c.1) (F c.2.1) • (F c.2.1).2)))))
  else F

theorem contactStep_of_mem {ε : ℝ} {c : W × W × Bool} {F : W → Phase} (hF : F ∈ stepSet ε c) :
    contactStep ε c F = some (crossingTime ε (F c.1) (F c.2.1), stepFlights ε c F) := ite_eq_left hF

theorem contactStep_of_notMem {ε : ℝ} {c : W × W × Bool} {F : W → Phase} (hF : F ∉ stepSet ε c) :
    contactStep ε c F = none := ite_eq_right hF

theorem measurable_stepFlights (ε : ℝ) (c : W × W × Bool) : Measurable (stepFlights (W := W) ε c) := by
  have ha : Measurable fun F : W → Phase => F c.1 := measurable_pi_apply _
  have hb : Measurable fun F : W → Phase => F c.2.1 := measurable_pi_apply _
  have ht := measurable_crossingTime ε ha hb
  have hy : Measurable fun F : W → Phase => (F c.1).1 + crossingTime ε (F c.1) (F c.2.1) • (F c.1).2 :=
    ha.fst.add (ht.smul ha.snd)
  have hy' : Measurable fun F : W → Phase => (F c.2.1).1 + crossingTime ε (F c.1) (F c.2.1) • (F c.2.1).2 :=
    hb.fst.add (ht.smul hb.snd)
  have hk := measurable_smul3 ε⁻¹ (measurable_sub3 hy hy')
  have h1 := measurable_flightThrough ht hy (measurable_postV ha.snd hb.snd hk)
  have h2 := measurable_flightThrough ht hy' (measurable_postVStar ha.snd hb.snd hk)
  unfold stepFlights
  split_ifs
  · refine Measurable.of_eval fun l => ?_
    by_cases hl : l = c.2.1
    · subst hl
      simpa only [Function.update_self] using h2
    · by_cases hl' : l = c.1
      · subst hl'
        simpa only [Function.update_of_ne hl, Function.update_self] using h1
      · simpa only [Function.update_of_ne hl, Function.update_of_ne hl'] using measurable_pi_apply l
  · exact measurable_id

/-! ### A list of contacts -/

/-- The times and the final flights of the history of a fixed list are measurable functions on a measurable set. -/
theorem exists_run (ε : ℝ) (ℓ : List (W × W × Bool)) :
    ∃ (D : Set (W → Phase)) (t : Fin ℓ.length → (W → Phase) → ℝ) (E : (W → Phase) → W → Phase),
      MeasurableSet D ∧ (∀ k, Measurable (t k)) ∧ Measurable E ∧
        (∀ X ∈ D, runHistory ε ℓ X = some (List.ofFn fun k => t k X, E X)) ∧ ∀ X ∉ D, runHistory ε ℓ X = none := by
  induction ℓ with
  | nil => exact ⟨univ, fun _ _ => 0, id, .univ, fun _ => measurable_const, measurable_id, fun X _ => by
      simp [runHistory], fun X hX => absurd (mem_univ X) hX⟩
  | cons c cs ih =>
    obtain ⟨D, t, E, hD, ht, hE, hsome, hnone⟩ := ih
    have hS := measurable_stepFlights (W := W) ε c
    refine ⟨stepSet ε c ∩ stepFlights ε c ⁻¹' D,
      Fin.cons (fun X => crossingTime ε (X c.1) (X c.2.1)) fun k X => t k (stepFlights ε c X),
      fun X => E (stepFlights ε c X), (measurableSet_stepSet ε c).inter (hS hD), fun k => ?_, hE.comp hS,
      fun X hX => ?_, fun X hX => ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) k
      · exact measurable_crossingTime ε (measurable_pi_apply _) (measurable_pi_apply _)
      · exact (ht k).comp hS
    · rw [runHistory, contactStep_of_mem hX.1, Option.bind_some, hsome _ hX.2, Option.map_some]
      congr 2
      simp only [List.length_cons, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    · rw [runHistory]
      by_cases h : X ∈ stepSet ε c
      · rw [contactStep_of_mem h, Option.bind_some, hnone _ fun h' => hX ⟨h, h'⟩, Option.map_none]
      · rw [contactStep_of_notMem h, Option.bind_none]

theorem measurable_historySpeed (ε : ℝ) (ℓ : List (W × W × Bool)) (l : W) :
    Measurable fun X : W → Phase => historySpeed ε ℓ X l := by
  classical
  induction ℓ with
  | nil => exact measurable_speed (measurable_pi_apply l).snd
  | cons c cs ih =>
    have h : (fun X : W → Phase => historySpeed ε (c :: cs) X l) = fun X => max (norm3 (X l).2)
        (if X ∈ stepSet ε c then historySpeed ε cs (stepFlights ε c X) l else 0) := by
      funext X
      rw [historySpeed]
      split_ifs with hX
      · rw [contactStep_of_mem hX, Option.map_some, Option.getD_some]
      · rw [contactStep_of_notMem hX, Option.map_none, Option.getD_none]
    rw [h]
    exact (measurable_speed (measurable_pi_apply l).snd).max (Measurable.ite (measurableSet_stepSet ε c)
      (ih.comp (measurable_stepFlights ε c)) measurable_const)

theorem measurableSet_passes (ε τ : ℝ) (ℓ : List (W × W × Bool)) :
    MeasurableSet {X : W → Phase | ∃ ts F, Passes ε τ ℓ X ts F} := by
  obtain ⟨D, t, E, hD, ht, hE, hsome, hnone⟩ := exists_run ε ℓ
  have h : {X : W → Phase | ∃ ts F, Passes ε τ ℓ X ts F} =
      D ∩ ((⋂ i, ⋂ j, ⋂ _ : i < j, {X | t i X < t j X}) ∩ ⋂ i, {X | t i X ∈ Ioo 0 τ}) := by
    ext X
    by_cases hX : X ∈ D
    · simp only [Passes, hsome X hX, Option.some.injEq, Prod.mk.injEq, mem_ofPred_eq, mem_inter_iff, hX, true_and,
        mem_iInter]
      constructor
      · rintro ⟨ts, F, ⟨rfl, rfl⟩, h1, h2⟩
        exact ⟨List.pairwise_ofFn.1 h1, fun i => h2 _ (List.mem_ofFn.2 ⟨i, rfl⟩)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨_, _, ⟨rfl, rfl⟩, List.pairwise_ofFn.2 h1, fun s hs => ?_⟩
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hs
        exact h2 i
    · simp [Passes, hnone X hX, hX]
  rw [h]
  exact hD.inter ((MeasurableSet.iInter fun i => .iInter fun j => .iInter fun _ => measurableSet_lt (ht i) (ht j)).inter
    (.iInter fun i => (ht i) measurableSet_Ioo))

end Steps

/-- The mark of a collision of `l` in `(u, w]` along a zipped list of times and contacts. -/
theorem exists_mem_zip_ofFn {α β : Type*} (ℓ : List β) (t : Fin ℓ.length → α) (P : α → β → Prop) :
    (∃ e ∈ (List.ofFn t).zip ℓ, P e.1 e.2) ↔ ∃ k : Fin ℓ.length, P (t k) (ℓ.get k) := by
  constructor
  · rintro ⟨e, he, hP⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    have hk' : k < ℓ.length := by
      rw [List.length_zip] at hk
      exact hk.trans_le (min_le_right _ _)
    refine ⟨⟨k, hk'⟩, ?_⟩
    simpa [List.getElem_zip] using hP
  · rintro ⟨k, hP⟩
    refine ⟨(t k, ℓ.get k), List.mem_iff_getElem.2 ⟨k, ?_, ?_⟩, hP⟩
    · simp
    · simp

theorem measurable_listOutput {W : Type} (ε τ u w : ℝ) (ℓ : List (W × W × Bool)) (l : W) :
    Measurable fun X : W → Phase => listOutput ε τ u w ℓ X l := by
  classical
  let _ : DecidableEq W := fun a b => Classical.propDecidable (a = b)
  obtain ⟨D, t, E, hD, ht, hE, hsome, hnone⟩ := exists_run ε ℓ
  have h : (fun X : W → Phase => listOutput ε τ u w ℓ X l) = fun X => if X ∈ D then
      (flightAt τ (E X l), historySpeed ε ℓ X l, if ∃ k : Fin ℓ.length, t k X ∈ Ioc u w ∧ (ℓ.get k).2.2 = true ∧
        ((ℓ.get k).1 = l ∨ (ℓ.get k).2.1 = l) then (1 : ℝ) else 0) else (X l, 0, 0) := by
    funext X
    unfold listOutput
    by_cases hX : X ∈ D
    · rw [hsome X hX, ite_eq_left hX]
      simp only [exists_mem_zip_ofFn ℓ (fun k => t k X)
        fun s c => s ∈ Ioc u w ∧ c.2.2 = true ∧ (c.1 = l ∨ c.2.1 = l)]
    · rw [hnone X hX, ite_eq_right hX]
  rw [h]
  refine Measurable.ite hD ?_ ((measurable_pi_apply l).prodMk measurable_const)
  refine (measurable_flightAt τ ((measurable_pi_apply l).comp hE)).prodMk
    ((measurable_historySpeed ε ℓ l).prodMk (Measurable.ite ?_ measurable_const measurable_const))
  simp only [ofPred_exists]
  exact .iUnion fun k => ((ht k) measurableSet_Ioc).inter (.const _)

end HardSphereFluctuations.Proofs.Kinetic.MajorantAux
