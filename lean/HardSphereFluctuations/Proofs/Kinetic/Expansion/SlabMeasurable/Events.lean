-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabMeasurable.Paths

@[expose] public section

/-!
# Contact events are measurable

Let `W ω` be paths with finitely many kinks such that the state at each fixed time is measurable in `ω`. Then the events
"the pair collides" and "the pair has a contact that the rule of the slab accepts" are measurable.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.SlabMeasurableAux

open scoped BigOperators Topology
open MeasureTheory Set Filter TrajectoryAux

section Countable

variable {Ω : Type*} [MeasurableSpace Ω] {T : Set ℝ} {P : ℝ → Ω → Prop}

theorem measurable_ball (hT : T.Countable) (h : ∀ r ∈ T, Measurable (P r)) : Measurable fun ω => ∀ r ∈ T, P r ω := by
  have := hT.to_subtype
  have h1 : Measurable fun ω => ∀ r : T, P r ω := Measurable.forall fun r => h r r.2
  have h2 : (fun ω => ∀ r : T, P r ω) = fun ω => ∀ r ∈ T, P r ω := funext fun ω => propext SetCoe.forall
  rwa [h2] at h1

theorem measurable_bex (hT : T.Countable) (h : ∀ r ∈ T, Measurable (P r)) : Measurable fun ω => ∃ r ∈ T, P r ω := by
  have := hT.to_subtype
  have h1 : Measurable fun ω => ∃ r : T, P r ω := Measurable.exists fun r => h r r.2
  have h2 : (fun ω => ∃ r : T, P r ω) = fun ω => ∃ r ∈ T, P r ω := funext fun ω => propext
    ⟨fun ⟨r, hr⟩ => ⟨r, r.2, hr⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩
  rwa [h2] at h1

end Countable

theorem measurable_disc (ε : ℝ) :
    Measurable fun p : Phase × Phase => crossingDisc ε (sub3 p.1.1 p.2.1) (sub3 p.1.2 p.2.2) := by
  unfold crossingDisc normSq3 dot3 sub3; fun_prop

theorem measurable_relativeSpeed : Measurable fun p : Phase × Phase => normSq3 (sub3 p.1.2 p.2.2) := by
  unfold normSq3 dot3 sub3; fun_prop

theorem measurable_crossingTime (ε : ℝ) : Measurable fun p : Phase × Phase => crossingTime ε p.1 p.2 := by
  unfold crossingTime
  refine Measurable.div (Measurable.sub (Measurable.neg ?_) (measurable_disc ε).sqrt) measurable_relativeSpeed
  unfold dot3 sub3; fun_prop

theorem measurable_drift (s : ℝ) : Measurable (drift s) := by
  unfold drift; fun_prop

section Events

variable {Ω : Type*} [MeasurableSpace Ω] {ε τ : ℝ} {N : ℕ} {W : Ω → ℝ → Fin N → Phase}

theorem measurable_state (hW : ∀ t ∈ Icc 0 τ, Measurable fun ω => W ω t) {q : ℝ} (hq : q ∈ Icc 0 τ) (l : Fin N) :
    Measurable fun ω => W ω q l := (measurable_pi_apply l).comp (hW q hq)

theorem measurable_arrival (hW : ∀ t ∈ Icc 0 τ, Measurable fun ω => W ω t) {q : ℝ} (hq : q ∈ Icc 0 τ) (i j : Fin N) :
    Measurable fun ω => arrival ε (W ω) q i j := by
  have hp : Measurable fun ω => ((W ω q i, W ω q j) : Phase × Phase) :=
    (measurable_state hW hq i).prodMk (measurable_state hW hq j)
  have h := ((measurable_crossingTime ε).comp hp).const_add q
  simp only [Function.comp_apply] at h
  unfold arrival
  exact h

theorem measurable_meeting (hW : ∀ t ∈ Icc 0 τ, Measurable fun ω => W ω t) {q : ℝ} (hq : q ∈ Icc 0 τ) (i j : Fin N) :
    Measurable fun ω => Meeting ε (W ω) q i j := by
  have hp := (measurable_state hW hq i).prodMk (measurable_state hW hq j)
  exact (measurableSet_setOfPred.1 (measurableSet_lt measurable_const ((measurable_disc ε).comp hp))).and
    (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (measurable_relativeSpeed.comp hp)))

theorem measurable_quiet (hW : ∀ t ∈ Icc 0 τ, Measurable fun ω => W ω t) {q : ℝ} (hq : q ∈ Icc 0 τ) {a : Ω → ℝ}
    (ha : Measurable a) : Measurable fun ω => Quiet τ (W ω) q (a ω) := by
  refine measurable_ball (countable_testTimes 0 τ) fun r hr => measurable_const.imp ?_
  refine (measurableSet_setOfPred.1 (measurableSet_lt measurable_const ha)).imp (Measurable.forall fun l => ?_)
  exact measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_state hW hr.1 l)
    ((measurable_drift _).comp (measurable_state hW hq l)))

theorem measurable_jumps (hW : ∀ t ∈ Icc 0 τ, Measurable fun ω => W ω t) {a : Ω → ℝ} (ha : Measurable a)
    {v : Ω → Vec3} (hv : Measurable v) (l : Fin N) : Measurable fun ω => Jumps τ (W ω) (a ω) (v ω) l := by
  refine Measurable.exists fun m => measurable_ball (countable_testTimes 0 τ) fun r hr => ?_
  refine (measurableSet_setOfPred.1 (measurableSet_le ha measurable_const)).imp
    ((measurableSet_setOfPred.1 (measurableSet_lt measurable_const (ha.add_const _))).imp ?_)
  exact (measurableSet_setOfPred.1 (measurableSet_eq_fun (measurable_state hW hr.1 l).snd hv)).not

theorem measurable_arrives (hW : ∀ t ∈ Icc 0 τ, Measurable fun ω => W ω t) {q : ℝ} (hq : q ∈ Icc 0 τ) (p : ℝ)
    (i j : Fin N) : Measurable fun ω => Arrives ε τ (W ω) q p i j := by
  have ha := measurable_arrival (ε := ε) hW hq i j
  exact (measurable_meeting hW hq i j).and ((measurableSet_setOfPred.1 (measurableSet_lt measurable_const ha)).and
    ((measurableSet_setOfPred.1 (measurableSet_le ha measurable_const)).and (measurable_quiet hW hq ha)))

variable (hε : 0 < ε) (hW : ∀ t ∈ Icc 0 τ, Measurable fun ω => W ω t) (hK : ∀ ω, ∃ J, HasKinks τ J (W ω))
include hε hW hK

/-- The event of a collision in a time interval. -/
theorem measurable_collision {r p : ℝ} (hr : 0 ≤ r) (hp : p ≤ τ) (i j : Fin N) :
    Measurable fun ω => ∃ s ∈ Ioc r p, IsCollision ε (W ω) s i j := by
  have h : Measurable fun ω => ∃ q ∈ testTimes 0 τ, r ≤ q ∧ Arrives ε τ (W ω) q p i j ∧
      Jumps τ (W ω) (arrival ε (W ω) q i j) (W ω q i).2 i :=
    measurable_bex (countable_testTimes 0 τ) fun q hq => measurable_const.and ((measurable_arrives hW hq.1 p i j).and
      (measurable_jumps hW (measurable_arrival hW hq.1 i j) (measurable_state hW hq.1 i).snd i))
  refine (congrArg Measurable (funext fun ω => propext ?_)).mp h
  obtain ⟨J, hJ⟩ := hK ω
  exact (collision_iff hε hJ hr hp i j).symm

/-- The number of collisions of a pair is measurable. -/
theorem measurable_tally {p : ℝ} (hp : p ∈ testTimes 0 τ) (i j : Fin N) :
    Measurable fun ω => tally ε (W ω) p i j := by
  have h : ∀ k : ℕ, ∀ p ∈ testTimes 0 τ, Measurable fun ω => k ≤ tally ε (W ω) p i j := by
    intro k
    induction k with
    | zero => exact fun p _ => by simp only [Nat.zero_le]; exact measurable_const
    | succ k ih =>
      intro p hp
      have h1 : Measurable fun ω => ∃ r ∈ testTimes 0 τ, r ≤ p ∧ k ≤ tally ε (W ω) r i j ∧
          ∃ s ∈ Ioc r p, IsCollision ε (W ω) s i j :=
        measurable_bex (countable_testTimes 0 τ) fun r hr => measurable_const.and ((ih r hr).and
          (measurable_collision hε hW hK hr.1.1 hp.1.2 i j))
      refine (congrArg Measurable (funext fun ω => propext ?_)).mp h1
      obtain ⟨J, hJ⟩ := hK ω
      exact (succ_le_ncard_iff hJ hp.1.2 i j k).symm
  exact measurable_of_Ici fun k => measurableSet_setOfPred.2 (h k p hp)

/-- The event that the pair has a contact that the rule of the slab accepts. -/
theorem measurable_accepted (Λ Γ : ℕ) (i j : Fin N) :
    Measurable fun ω => ∃ t ∈ Ioc 0 τ, IsIncomingContact ε (W ω) t i j ∧ slabRule ε τ Λ Γ N (W ω) t i j := by
  have h : Measurable fun ω => ∃ q ∈ testTimes 0 τ, Arrives ε τ (W ω) q τ i j ∧ Allowed Λ Γ (tally ε (W ω) q) i j := by
    refine measurable_bex (countable_testTimes 0 τ) fun q hq => (measurable_arrives hW hq.1 τ i j).and ?_
    have h1 : Measurable fun ω => tally ε (W ω) q :=
      measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => measurable_tally hε hW hK hq a b
    exact (measurable_of_countable fun n : Fin N → Fin N → ℕ => Allowed Λ Γ n i j).comp h1
  refine (congrArg Measurable (funext fun ω => propext ?_)).mp h
  obtain ⟨J, hJ⟩ := hK ω
  exact (accepted_iff hε hJ Λ Γ i j).symm

end Events

/-! ### Null measurable versions -/

section Null

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ε τ : ℝ} {N : ℕ} {W : α → ℝ → Fin N → Phase}

theorem nullMeasurableSet_collision (hε : 0 < ε) (hW : ∀ t ∈ Icc 0 τ, AEMeasurable (fun x => W x t) μ)
    (hK : ∀ x, ∃ J, HasKinks τ J (W x)) (i j : Fin N) :
    NullMeasurableSet {x | ∃ s ∈ Ioc 0 τ, IsCollision ε (W x) s i j} μ :=
  measurableSet_setOfPred.2 (measurable_collision (Ω := NullMeasurableSpace α μ) hε
    (fun t ht => (hW t ht).nullMeasurable) hK le_rfl le_rfl i j)

theorem nullMeasurableSet_accepted (hε : 0 < ε) (hW : ∀ t ∈ Icc 0 τ, AEMeasurable (fun x => W x t) μ)
    (hK : ∀ x, ∃ J, HasKinks τ J (W x)) (Λ Γ : ℕ) (i j : Fin N) :
    NullMeasurableSet {x | ∃ t ∈ Ioc 0 τ, IsIncomingContact ε (W x) t i j ∧ slabRule ε τ Λ Γ N (W x) t i j} μ :=
  measurableSet_setOfPred.2 (measurable_accepted (Ω := NullMeasurableSpace α μ) hε
    (fun t ht => (hW t ht).nullMeasurable) hK Λ Γ i j)

theorem nullMeasurableSet_of_prop {P : α → Prop} (h : NullMeasurable P μ) : NullMeasurableSet {x | P x} μ := by
  have h' : @Measurable (NullMeasurableSpace α μ) Prop _ _ P := h
  exact measurableSet_setOfPred.2 h'

/-- A function of finitely many null measurable events is null measurable. -/
theorem nullMeasurable_of_events {β κ : Type*} [Finite κ] [MeasurableSpace β] {R : κ → α → Prop}
    (hR : ∀ k, NullMeasurableSet {x | R k x} μ) (F : (κ → Prop) → β) : NullMeasurable (fun x => F fun k => R k x) μ := by
  have h : @Measurable (NullMeasurableSpace α μ) (κ → Prop) _ _ fun x k => R k x :=
    measurable_pi_iff.2 fun k => measurableSet_setOfPred.1 (hR k)
  exact (measurable_of_finite F).comp h

end Null

end HardSphereFluctuations.Proofs.Kinetic.SlabMeasurableAux
