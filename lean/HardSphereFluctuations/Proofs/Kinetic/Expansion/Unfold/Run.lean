-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Majorant
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Contact

@[expose] public section

/-!
# Histories as total functions of the flights

The contact times and the final flights of a prescribed history are written as total functions, together with the
condition that all contacts exist. In this form a history can be cut into two parts, its labels can be embedded into a
larger set of labels, and everything is measurable.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.UnfoldAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

section Total

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The contact `c` exists for the flights `F`. -/
def StepOk (ε : ℝ) (c : ι × ι × Bool) (F : ι → Phase) : Prop :=
  0 < crossingDisc ε (sub3 (F c.1).1 (F c.2.1).1) (sub3 (F c.1).2 (F c.2.1).2) ∧
    0 < normSq3 (sub3 (F c.1).2 (F c.2.1).2)

/-- The time of the contact `c`. -/
noncomputable def stepTime (ε : ℝ) (c : ι × ι × Bool) (F : ι → Phase) : ℝ := crossingTime ε (F c.1) (F c.2.1)

/-- The place of the line `l` at the contact `c`. -/
noncomputable def stepPlace (ε : ℝ) (c : ι × ι × Bool) (F : ι → Phase) (l : ι) : Vec3 :=
  (F l).1 + stepTime ε c F • (F l).2

/-- The direction of the contact `c`. -/
noncomputable def stepNormal (ε : ℝ) (c : ι × ι × Bool) (F : ι → Phase) : Vec3 :=
  smul3 ε⁻¹ (sub3 (stepPlace ε c F c.1) (stepPlace ε c F c.2.1))

/-- The flights after the contact `c`. -/
noncomputable def stepFlights (ε : ℝ) (c : ι × ι × Bool) (F : ι → Phase) : ι → Phase :=
  if c.2.2 then
    Function.update (Function.update F c.1 (flightThrough (stepTime ε c F) (stepPlace ε c F c.1)
      (postCollisionV (F c.1).2 (F c.2.1).2 (stepNormal ε c F)))) c.2.1
      (flightThrough (stepTime ε c F) (stepPlace ε c F c.2.1)
        (postCollisionVStar (F c.1).2 (F c.2.1).2 (stepNormal ε c F)))
  else F

theorem contactStep_of_ok {ε : ℝ} {c : ι × ι × Bool} {F : ι → Phase} (h : StepOk ε c F) :
    contactStep ε c F = some (stepTime ε c F, stepFlights ε c F) := by
  unfold contactStep
  exact ite_eq_left h

theorem contactStep_of_not {ε : ℝ} {c : ι × ι × Bool} {F : ι → Phase} (h : ¬ StepOk ε c F) :
    contactStep ε c F = none := by
  unfold contactStep
  exact ite_eq_right h

/-- All contacts of the history exist. -/
def RunOk (ε : ℝ) : List (ι × ι × Bool) → (ι → Phase) → Prop
  | [], _ => True
  | c :: cs, F => StepOk ε c F ∧ RunOk ε cs (stepFlights ε c F)

/-- The contact times of the history. -/
noncomputable def runTimes (ε : ℝ) : List (ι × ι × Bool) → (ι → Phase) → List ℝ
  | [], _ => []
  | c :: cs, F => stepTime ε c F :: runTimes ε cs (stepFlights ε c F)

/-- The flights after the history. -/
noncomputable def runEnd (ε : ℝ) : List (ι × ι × Bool) → (ι → Phase) → ι → Phase
  | [], F => F
  | c :: cs, F => runEnd ε cs (stepFlights ε c F)

theorem runHistory_of_ok {ε : ℝ} (cs : List (ι × ι × Bool)) {F : ι → Phase} (h : RunOk ε cs F) :
    runHistory ε cs F = some (runTimes ε cs F, runEnd ε cs F) := by
  induction cs generalizing F with
  | nil => rfl
  | cons c cs ih =>
    simp only [runHistory, contactStep_of_ok h.1, Option.bind_some, ih h.2, Option.map_some]
    rfl

theorem runHistory_of_not {ε : ℝ} (cs : List (ι × ι × Bool)) {F : ι → Phase} (h : ¬ RunOk ε cs F) :
    runHistory ε cs F = none := by
  induction cs generalizing F with
  | nil => exact absurd trivial h
  | cons c cs ih =>
    by_cases h1 : StepOk ε c F
    · have h2 : ¬ RunOk ε cs (stepFlights ε c F) := fun h2 => h ⟨h1, h2⟩
      simp only [runHistory, contactStep_of_ok h1, Option.bind_some, ih h2, Option.map_none]
    · simp only [runHistory, contactStep_of_not h1, Option.bind_none]

theorem runHistory_eq_some_iff {ε : ℝ} {cs : List (ι × ι × Bool)} {F : ι → Phase} {ts : List ℝ} {G : ι → Phase} :
    runHistory ε cs F = some (ts, G) ↔ RunOk ε cs F ∧ runTimes ε cs F = ts ∧ runEnd ε cs F = G := by
  by_cases h : RunOk ε cs F
  · simp [runHistory_of_ok cs h, h]
  · simp [runHistory_of_not cs h, h]

theorem historySpeed_cons_of_ok {ε : ℝ} {c : ι × ι × Bool} (cs : List (ι × ι × Bool)) {F : ι → Phase}
    (h : StepOk ε c F) (l : ι) :
    historySpeed ε (c :: cs) F l = max (norm3 (F l).2) (historySpeed ε cs (stepFlights ε c F) l) := by
  simp only [historySpeed, contactStep_of_ok h, Option.map_some, Option.getD_some]

theorem historySpeed_cons_of_not {ε : ℝ} {c : ι × ι × Bool} (cs : List (ι × ι × Bool)) {F : ι → Phase}
    (h : ¬ StepOk ε c F) (l : ι) : historySpeed ε (c :: cs) F l = max (norm3 (F l).2) 0 := by
  simp only [historySpeed, contactStep_of_not h, Option.map_none, Option.getD_none]

theorem speed_le_historySpeed (ε : ℝ) (cs : List (ι × ι × Bool)) (F : ι → Phase) (l : ι) :
    norm3 (F l).2 ≤ historySpeed ε cs F l := by
  cases cs with
  | nil => exact le_rfl
  | cons c cs => exact le_max_left _ _

theorem runTimes_length (ε : ℝ) (cs : List (ι × ι × Bool)) (F : ι → Phase) :
    (runTimes ε cs F).length = cs.length := by
  induction cs generalizing F with
  | nil => rfl
  | cons c cs ih => simp [runTimes, ih]

/-! ### Two histories one after the other -/

theorem runOk_append (ε : ℝ) (as bs : List (ι × ι × Bool)) (F : ι → Phase) :
    RunOk ε (as ++ bs) F ↔ RunOk ε as F ∧ RunOk ε bs (runEnd ε as F) := by
  induction as generalizing F with
  | nil => simp [RunOk, runEnd]
  | cons c as ih => simp only [List.cons_append, RunOk, runEnd, ih, and_assoc]

theorem runTimes_append (ε : ℝ) (as bs : List (ι × ι × Bool)) (F : ι → Phase) :
    runTimes ε (as ++ bs) F = runTimes ε as F ++ runTimes ε bs (runEnd ε as F) := by
  induction as generalizing F with
  | nil => rfl
  | cons c as ih => simp only [List.cons_append, runTimes, runEnd, ih]

theorem runEnd_append (ε : ℝ) (as bs : List (ι × ι × Bool)) (F : ι → Phase) :
    runEnd ε (as ++ bs) F = runEnd ε bs (runEnd ε as F) := by
  induction as generalizing F with
  | nil => rfl
  | cons c as ih => simp only [List.cons_append, runEnd, ih]

theorem historySpeed_append {ε : ℝ} (as bs : List (ι × ι × Bool)) {F : ι → Phase} (h : RunOk ε as F) (l : ι) :
    historySpeed ε (as ++ bs) F l = max (historySpeed ε as F l) (historySpeed ε bs (runEnd ε as F) l) := by
  induction as generalizing F with
  | nil => exact (max_eq_right (speed_le_historySpeed ε bs F l)).symm
  | cons c as ih =>
    rw [List.cons_append, historySpeed_cons_of_ok _ h.1, historySpeed_cons_of_ok _ h.1, ih h.2, max_assoc]
    rfl

/-! ### Embedding of the labels -/

/-- The contact `c` with renamed labels. -/
def mapC {ι κ : Type*} (e : ι → κ) (c : ι × ι × Bool) : κ × κ × Bool := (e c.1, e c.2.1, c.2.2)

theorem mapC_injective {ι κ : Type*} {e : ι → κ} (he : Function.Injective e) : Function.Injective (mapC e) := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [mapC, Prod.mk.injEq] at h
  rw [he h.1, he h.2.1, h.2.2]

theorem stepFlights_map {e : ι → κ} (he : Function.Injective e) (ε : ℝ) (c : ι × ι × Bool) (F : κ → Phase) :
    (fun l => stepFlights ε (mapC e c) F (e l)) = stepFlights ε c fun l => F (e l) := by
  funext l
  unfold stepFlights
  by_cases hs : c.2.2 = true
  · rw [ite_eq_left hs, ite_eq_left (show (mapC e c).2.2 = true from hs)]
    by_cases h2 : l = c.2.1
    · subst h2
      rw [Function.update_self]
      exact Function.update_self ..
    · have h2' : e l ≠ (mapC e c).2.1 := fun h => h2 (he h)
      rw [Function.update_of_ne h2, Function.update_of_ne h2']
      by_cases h1 : l = c.1
      · subst h1
        rw [Function.update_self]
        exact Function.update_self ..
      · have h1' : e l ≠ (mapC e c).1 := fun h => h1 (he h)
        rw [Function.update_of_ne h1, Function.update_of_ne h1']
  · rw [ite_eq_right hs, ite_eq_right (show ¬ (mapC e c).2.2 = true from hs)]

omit [DecidableEq ι] in
theorem stepFlights_of_notMem {e : ι → κ} (ε : ℝ) (c : ι × ι × Bool) (F : κ → Phase) {l : κ} (hl : l ∉ range e) :
    stepFlights ε (mapC e c) F l = F l := by
  unfold stepFlights
  split_ifs
  · rw [Function.update_of_ne, Function.update_of_ne]
    · exact fun h => hl ⟨_, h.symm⟩
    · exact fun h => hl ⟨_, h.symm⟩
  · rfl

theorem runOk_map {e : ι → κ} (he : Function.Injective e) (ε : ℝ) (cs : List (ι × ι × Bool)) (F : κ → Phase) :
    RunOk ε (cs.map (mapC e)) F ↔ RunOk ε cs fun l => F (e l) := by
  induction cs generalizing F with
  | nil => exact Iff.rfl
  | cons c cs ih =>
    simp only [List.map_cons, RunOk, ih, stepFlights_map he]
    exact Iff.rfl

theorem runTimes_map {e : ι → κ} (he : Function.Injective e) (ε : ℝ) (cs : List (ι × ι × Bool)) (F : κ → Phase) :
    runTimes ε (cs.map (mapC e)) F = runTimes ε cs fun l => F (e l) := by
  induction cs generalizing F with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, runTimes, ih, stepFlights_map he]
    rfl

theorem runEnd_map {e : ι → κ} (he : Function.Injective e) (ε : ℝ) (cs : List (ι × ι × Bool)) (F : κ → Phase) (l : ι) :
    runEnd ε (cs.map (mapC e)) F (e l) = runEnd ε cs (fun l => F (e l)) l := by
  induction cs generalizing F with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, runEnd, ih, stepFlights_map he]

omit [DecidableEq ι] in
theorem runEnd_of_notMem {e : ι → κ} (ε : ℝ) (cs : List (ι × ι × Bool)) (F : κ → Phase) {l : κ} (hl : l ∉ range e) :
    runEnd ε (cs.map (mapC e)) F l = F l := by
  induction cs generalizing F with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, runEnd, ih, stepFlights_of_notMem ε c F hl]

theorem historySpeed_map {e : ι → κ} (he : Function.Injective e) (ε : ℝ) (cs : List (ι × ι × Bool)) (F : κ → Phase)
    (l : ι) : historySpeed ε (cs.map (mapC e)) F (e l) = historySpeed ε cs (fun l => F (e l)) l := by
  induction cs generalizing F with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : StepOk ε c fun l => F (e l)
    · have h' : StepOk ε (mapC e c) F := h
      rw [List.map_cons, historySpeed_cons_of_ok _ h', historySpeed_cons_of_ok _ h, ih, stepFlights_map he]
    · have h' : ¬ StepOk ε (mapC e c) F := h
      rw [List.map_cons, historySpeed_cons_of_not _ h', historySpeed_cons_of_not _ h]

/-! ### Translation in time -/

theorem runOk_delay (ε s : ℝ) {cs : List (ι × ι × Bool)} {F : ι → Phase} (h : RunOk ε cs F) :
    RunOk ε cs (fun l => delay s (F l)) ∧
      runTimes ε cs (fun l => delay s (F l)) = (runTimes ε cs F).map (· + s) ∧
      runEnd ε cs (fun l => delay s (F l)) = fun l => delay s (runEnd ε cs F l) := by
  refine runHistory_eq_some_iff.1 ?_
  rw [runHistory_delay, runHistory_of_ok cs h, Option.map_some]

theorem historySpeed_delay (ε s : ℝ) (cs : List (ι × ι × Bool)) (F : ι → Phase) (l : ι) :
    historySpeed ε cs (fun l => delay s (F l)) l = historySpeed ε cs F l := by
  induction cs generalizing F with
  | nil => rfl
  | cons c cs ih =>
    simp only [historySpeed, contactStep_delay]
    cases contactStep ε c F with
    | none => rfl
    | some p => simp only [Option.map_some, ih]; rfl

/-! ### Measurability -/

omit [DecidableEq ι] in
theorem measurable_stepDisc (ε : ℝ) (c : ι × ι × Bool) : Measurable fun F : ι → Phase =>
    crossingDisc ε (sub3 (F c.1).1 (F c.2.1).1) (sub3 (F c.1).2 (F c.2.1).2) := by
  unfold crossingDisc normSq3 dot3 sub3; fun_prop

omit [DecidableEq ι] in
theorem measurable_stepSpeed (c : ι × ι × Bool) :
    Measurable fun F : ι → Phase => normSq3 (sub3 (F c.1).2 (F c.2.1).2) := by
  unfold normSq3 dot3 sub3; fun_prop

omit [DecidableEq ι] in
theorem measurableSet_stepOk (ε : ℝ) (c : ι × ι × Bool) : MeasurableSet {F : ι → Phase | StepOk ε c F} :=
  (measurableSet_lt measurable_const (measurable_stepDisc ε c)).inter
    (measurableSet_lt measurable_const (measurable_stepSpeed c))

omit [DecidableEq ι] in
theorem measurable_stepTime (ε : ℝ) (c : ι × ι × Bool) : Measurable (stepTime ε c) := by
  unfold stepTime crossingTime
  refine Measurable.div (Measurable.sub (Measurable.neg ?_) (measurable_stepDisc ε c).sqrt) (measurable_stepSpeed c)
  unfold dot3 sub3; fun_prop

omit [DecidableEq ι] in
theorem measurable_stepPlace (ε : ℝ) (c : ι × ι × Bool) (l : ι) : Measurable fun F => stepPlace ε c F l :=
  (measurable_pi_apply l).fst.add ((measurable_stepTime ε c).smul (measurable_pi_apply l).snd)

omit [DecidableEq ι] in
theorem measurable_stepNormal (ε : ℝ) (c : ι × ι × Bool) : Measurable (stepNormal ε c) :=
  (measurable_smul3_sub3 ε⁻¹).comp ((measurable_stepPlace ε c c.1).prodMk (measurable_stepPlace ε c c.2.1))

theorem measurable_stepFlights (ε : ℝ) (c : ι × ι × Bool) : Measurable (stepFlights ε c) := by
  have hv : ∀ l, Measurable fun F : ι → Phase => (F l).2 := fun l => (measurable_pi_apply l).snd
  have hA := measurable_flightThrough.comp ((measurable_stepTime ε c).prodMk ((measurable_stepPlace ε c c.1).prodMk
    (measurable_postCollisionV.comp ((hv c.1).prodMk ((hv c.2.1).prodMk (measurable_stepNormal ε c))))))
  have hB := measurable_flightThrough.comp ((measurable_stepTime ε c).prodMk ((measurable_stepPlace ε c c.2.1).prodMk
    (measurable_postCollisionVStar.comp ((hv c.1).prodMk ((hv c.2.1).prodMk (measurable_stepNormal ε c))))))
  unfold stepFlights
  by_cases hs : c.2.2 = true
  · simp only [ite_eq_left hs]
    refine measurable_pi_iff.2 fun l => ?_
    by_cases h2 : l = c.2.1
    · subst h2
      simp only [Function.update_self]
      exact hB
    · by_cases h1 : l = c.1
      · subst h1
        simp only [Function.update_of_ne h2, Function.update_self]
        exact hA
      · simp only [Function.update_of_ne h2, Function.update_of_ne h1]
        exact measurable_pi_apply l
  · simp only [ite_eq_right hs]
    exact measurable_id

theorem measurableSet_runOk (ε : ℝ) (cs : List (ι × ι × Bool)) : MeasurableSet {F : ι → Phase | RunOk ε cs F} := by
  induction cs with
  | nil => exact MeasurableSet.univ
  | cons c cs ih => exact (measurableSet_stepOk ε c).inter (measurable_stepFlights ε c ih)

theorem measurable_runEnd (ε : ℝ) (cs : List (ι × ι × Bool)) : Measurable (runEnd ε cs : (ι → Phase) → ι → Phase) := by
  induction cs with
  | nil => exact measurable_id
  | cons c cs ih => exact ih.comp (measurable_stepFlights ε c)

theorem measurable_historySpeed (ε : ℝ) (cs : List (ι × ι × Bool)) (l : ι) :
    Measurable fun F : ι → Phase => historySpeed ε cs F l := by
  classical
  have h0 : Measurable fun F : ι → Phase => norm3 (F l).2 := by
    unfold norm3 normSq3 dot3; fun_prop
  induction cs with
  | nil => exact h0
  | cons c cs ih =>
    have h : (fun F : ι → Phase => historySpeed ε (c :: cs) F l) = fun F =>
        max (norm3 (F l).2) (if StepOk ε c F then historySpeed ε cs (stepFlights ε c F) l else 0) := by
      funext F
      by_cases h : StepOk ε c F
      · rw [historySpeed_cons_of_ok cs h, ite_eq_left h]
      · rw [historySpeed_cons_of_not cs h, ite_eq_right h]
    rw [h]
    exact h0.max (Measurable.ite (measurableSet_stepOk ε c) (ih.comp (measurable_stepFlights ε c)) measurable_const)

theorem measurableSet_forall_lt (ε : ℝ) (cs : List (ι × ι × Bool)) {s : (ι → Phase) → ℝ} (hs : Measurable s)
    {G : (ι → Phase) → ι → Phase} (hG : Measurable G) :
    MeasurableSet {F : ι → Phase | ∀ t ∈ runTimes ε cs (G F), s F < t} := by
  induction cs generalizing G with
  | nil => simp [runTimes]
  | cons c cs ih =>
    simp only [runTimes, List.forall_mem_cons]
    exact (measurableSet_lt hs ((measurable_stepTime ε c).comp hG)).inter (ih ((measurable_stepFlights ε c).comp hG))

theorem measurableSet_pairwise (ε : ℝ) (cs : List (ι × ι × Bool)) :
    MeasurableSet {F : ι → Phase | (runTimes ε cs F).Pairwise (· < ·)} := by
  induction cs with
  | nil => simp [runTimes]
  | cons c cs ih =>
    simp only [runTimes, List.pairwise_cons]
    exact (measurableSet_forall_lt ε cs (measurable_stepTime ε c) (measurable_stepFlights ε c)).inter
      (measurable_stepFlights ε c ih)

theorem measurableSet_forall₂ (ε : ℝ) {β : Type*} (f : β → ι × ι × Bool) (bs : List β) {R : ℝ → β → Prop}
    (hR : ∀ b, MeasurableSet {t | R t b}) :
    MeasurableSet {F : ι → Phase | List.Forall₂ R (runTimes ε (bs.map f) F) bs} := by
  induction bs with
  | nil => simp [runTimes]
  | cons b bs ih =>
    simp only [List.map_cons, runTimes, List.forall₂_cons]
    exact (measurable_stepTime ε (f b) (hR b)).inter (measurable_stepFlights ε (f b) ih)

theorem measurableSet_exists_zip (ε : ℝ) {β : Type*} (f : β → ι × ι × Bool) (bs : List β) {R : ℝ → β → Prop}
    (hR : ∀ b, MeasurableSet {t | R t b}) :
    MeasurableSet {F : ι → Phase | ∃ p ∈ (runTimes ε (bs.map f) F).zip bs, R p.1 p.2} := by
  induction bs with
  | nil => simp [runTimes]
  | cons b bs ih =>
    simp only [List.map_cons, runTimes, List.zip_cons_cons, List.exists_mem_cons_iff]
    exact (measurable_stepTime ε (f b) (hR b)).union (measurable_stepFlights ε (f b) ih)

end Total

end HardSphereFluctuations.Proofs.Kinetic.UnfoldAux
