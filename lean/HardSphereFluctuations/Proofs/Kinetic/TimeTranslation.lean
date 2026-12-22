-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CollisionDiagram

@[expose] public section

/-!
# The common time translation of a prescribed collision history

A straight flight `t ↦ x + t v` is stored as `(x, v)`. A prescribed history is a list of contacts `(i, j, scatter)` in
a prescribed order. The recursion computes each contact time from the current flights of the pair, as the incoming
crossing of the sphere of radius `ε`, and updates the velocities at a scattering contact. It ignores all time windows. If
a crossing does not exist, the history has no value.

Moving every flight `(x, v)` to `(x - s v, v)` moves all contact times by `s` and changes no velocity. This holds for
contacts that merge two components and for contacts inside one component alike.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators

/-- The flight delayed by `s`: at time `t + s` it is where the old flight was at time `t`. -/
def delay (s : ℝ) (a : Phase) : Phase := (a.1 - s • a.2, a.2)

lemma sub3_delay (s : ℝ) (a b : Phase) :
    sub3 (delay s a).1 (delay s b).1 = sub3 a.1 b.1 - s • sub3 a.2 b.2 := by
  funext i; simp [delay, sub3]; ring

lemma crossingDisc_shift (ε s : ℝ) (d u : Vec3) : crossingDisc ε (d - s • u) u = crossingDisc ε d u := by
  simp only [crossingDisc, normSq3, dot3, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma crossingTime_delay (ε s : ℝ) (a b : Phase) (hu : 0 < normSq3 (sub3 a.2 b.2)) :
    crossingTime ε (delay s a) (delay s b) = crossingTime ε a b + s := by
  unfold crossingTime
  rw [sub3_delay]
  change (-dot3 (sub3 a.1 b.1 - s • sub3 a.2 b.2) (sub3 a.2 b.2) -
    Real.sqrt (crossingDisc ε (sub3 a.1 b.1 - s • sub3 a.2 b.2) (sub3 a.2 b.2))) / normSq3 (sub3 a.2 b.2) = _
  rw [crossingDisc_shift, div_add' _ _ _ hu.ne']
  congr 1
  simp only [normSq3, dot3, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma delay_position (s t : ℝ) (a : Phase) :
    (delay s a).1 + (t + s) • (delay s a).2 = a.1 + t • a.2 := by
  funext i; simp [delay]; ring

lemma flightThrough_delay (s t : ℝ) (y v : Vec3) :
    flightThrough (t + s) y v = delay s (flightThrough t y v) := by
  refine Prod.ext ?_ rfl
  funext i; simp [delay, flightThrough]; ring

lemma contactStep_delay {ι : Type*} [DecidableEq ι] (ε s : ℝ) (c : ι × ι × Bool) (F : ι → Phase) :
    contactStep ε c (fun i => delay s (F i)) =
      (contactStep ε c F).map fun p => (p.1 + s, fun i => delay s (p.2 i)) := by
  unfold contactStep
  have hv : ∀ i, (delay s (F i)).2 = (F i).2 := fun _ => rfl
  by_cases h : 0 < crossingDisc ε (sub3 (F c.1).1 (F c.2.1).1) (sub3 (F c.1).2 (F c.2.1).2) ∧
      0 < normSq3 (sub3 (F c.1).2 (F c.2.1).2)
  · have h' : 0 < crossingDisc ε (sub3 (delay s (F c.1)).1 (delay s (F c.2.1)).1)
        (sub3 (delay s (F c.1)).2 (delay s (F c.2.1)).2) ∧
        0 < normSq3 (sub3 (delay s (F c.1)).2 (delay s (F c.2.1)).2) := by
      rw [sub3_delay, hv, hv, crossingDisc_shift]; exact h
    rw [ite_eq_left h, ite_eq_left h', Option.map_some]
    simp only [crossingTime_delay ε s _ _ h.2, delay_position]
    refine congrArg some (Prod.ext rfl ?_)
    simp only [flightThrough_delay, hv]
    split_ifs with hc
    · funext i
      by_cases h2 : i = c.2.1
      · subst h2; simp
      · by_cases h1 : i = c.1
        · subst h1; simp [Function.update_of_ne h2]
        · simp [Function.update_of_ne h2, Function.update_of_ne h1]
    · rfl
  · have h' : ¬ (0 < crossingDisc ε (sub3 (delay s (F c.1)).1 (delay s (F c.2.1)).1)
        (sub3 (delay s (F c.1)).2 (delay s (F c.2.1)).2) ∧
        0 < normSq3 (sub3 (delay s (F c.1)).2 (delay s (F c.2.1)).2)) := by
      rw [sub3_delay, hv, hv, crossingDisc_shift]; exact h
    rw [ite_eq_right h, ite_eq_right h', Option.map_none]

/-- **The common time translation.** Delaying all flights by `s` moves every contact time by `s`, at mergers and at
redundant contacts, and delays all later flights by `s`. -/
theorem runHistory_delay {ι : Type*} [DecidableEq ι] (ε s : ℝ) (cs : List (ι × ι × Bool)) (F : ι → Phase) :
    runHistory ε cs (fun i => delay s (F i)) =
      (runHistory ε cs F).map fun p => (p.1.map (· + s), fun i => delay s (p.2 i)) := by
  induction cs generalizing F with
  | nil => rfl
  | cons c cs ih =>
    simp only [runHistory, contactStep_delay]
    cases contactStep ε c F with
    | none => rfl
    | some p =>
      simp only [Option.map_some, Option.bind_some, ih]
      cases runHistory ε cs p.2 with
      | none => rfl
      | some q => rfl

end HardSphereFluctuations.Proofs.Kinetic
