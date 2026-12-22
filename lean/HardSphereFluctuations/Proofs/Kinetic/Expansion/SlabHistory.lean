-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked
public import HardSphereFluctuations.Proofs.Kinetic.Trajectory
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabHistory.Step
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabHistory.NullSets

@[expose] public section

/-!
# The history of one slab as an explicit list of contacts

For almost every start the truncated evolution of finitely many labels on `[0, τ]` is given by the finite list of all its
incoming contacts, in the order of time, each with the flag "accepted". Along such a list the flights are explicit
functions of the start (`runHistory`). All measurability statements and the bound by contact lists rest on this.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

theorem slabRule_fair (ε τ : ℝ) (Λ Γ : ℕ) : IsFairRule (slabRule ε τ Λ Γ) :=
  SlabHistoryAux.slabRule_isFair ε τ Λ Γ

/-- The state at time `t` of a flight. -/
def flightAt (t : ℝ) (a : Phase) : Phase := (a.1 + t • a.2, a.2)

section Lists

variable {V : Type} [DecidableEq V]

/-- The list `ℓ` runs from the flights `X` through the contact times `ts`, all in `(0, τ)`, to the flights `F`. -/
def Passes (ε τ : ℝ) (ℓ : List (V × V × Bool)) (X : V → Phase) (ts : List ℝ) (F : V → Phase) : Prop :=
  runHistory ε ℓ X = some (ts, F) ∧ ts.Pairwise (· < ·) ∧ ∀ t ∈ ts, t ∈ Ioo 0 τ

open Classical in
/-- The state at time `t` along a list of contacts; the velocities at a contact time are the outgoing ones. -/
noncomputable def stateAlong (ε : ℝ) : List (V × V × Bool) → (V → Phase) → ℝ → V → Phase
  | [], F, t, l => flightAt t (F l)
  | c :: cs, F, t, l => match contactStep ε c F with
    | none => flightAt t (F l)
    | some p => if t < p.1 then flightAt t (F l) else stateAlong ε cs p.2 t l

/-- `ℓ` is the complete list of the incoming contacts of the truncated evolution from `X`, with the accepted ones
flagged. -/
structure IsSlabHistory [Finite V] (Q : Slab) (ℓ : List (V × V × Bool)) (X : V → Phase) (ts : List ℝ)
    (F : V → Phase) : Prop where
  passes : Passes Q.ε Q.τ ℓ X ts F
  follows : ∀ t ∈ Icc 0 Q.τ, ∀ l, Q.flow X t l = stateAlong Q.ε ℓ X t l
  contacts : ∀ t ∈ Ioc 0 Q.τ, ∀ a b, Meets Q.ε (Q.flow X) t a b ↔
    ∃ p ∈ ts.zip ℓ, p.1 = t ∧ ((p.2.1 = a ∧ p.2.2.1 = b) ∨ (p.2.1 = b ∧ p.2.2.1 = a))
  accepted : ∀ p ∈ ts.zip ℓ, (p.2.2.2 = true ↔ Q.Accepts (Q.flow X) p.1 p.2.1 p.2.2.1)

namespace SlabHistoryAux

open TrajectoryAux

/-! ### The history of a motion after a time `s` -/

section Induction

variable {ε τ : ℝ} {rule : CollisionRule} {N : ℕ} {z : Fin N → Phase} {Y : ℝ → Fin N → Phase}

/-- The times of the incoming contacts in `(s, τ]`. -/
def contactTimes (ε τ : ℝ) {N : ℕ} (Y : ℝ → Fin N → Phase) (s : ℝ) : Set ℝ :=
  {t | t ∈ Ioc s τ ∧ ∃ i j, IsIncomingContact ε Y t i j}

/-- The list `ℓ` with the contact times `ts` describes the motion `Y` on `[s, τ]`, where `F` are the flights at `s`. -/
structure Describes (ε τ : ℝ) (rule : CollisionRule) (Y : ℝ → Fin N → Phase) (e : V ≃ Fin N) (s : ℝ)
    (F : V → Phase) (ts : List ℝ) (ℓ : List (V × V × Bool)) : Prop where
  run : ∃ F', runHistory ε ℓ F = some (ts, F')
  state : ∀ t ∈ Icc s τ, ∀ l, Y t (e l) = stateAlong ε ℓ F t l
  covers : ∀ t ∈ ts, ∃ p ∈ ts.zip ℓ, p.1 = t
  contact : ∀ p ∈ ts.zip ℓ, IsIncomingContact ε Y p.1 (e p.2.1) (e p.2.2.1) ∧
    (p.2.2.2 = true ↔ rule N Y p.1 (e p.2.1) (e p.2.2.1))

/-- No contacts after `s`: free flight. -/
theorem describes_nil (hY : IsSphereMotion ε τ rule z Y) (e : V ≃ Fin N) {s : ℝ} (hs : 0 ≤ s) {F : V → Phase}
    (hF : ∀ l, Y s (e l) = flightAt s (F l)) (hno : contactTimes ε τ Y s = ∅) :
    Describes ε τ rule Y e s F [] [] where
  run := ⟨F, rfl⟩
  state t ht l := flight_of_quiet hY hs ht.1 ht.2 (hF l) fun r hr j hj =>
    absurd (show r ∈ contactTimes ε τ Y s from ⟨⟨hr.1, hr.2.trans ht.2⟩, _, j, hj⟩) (by simp [hno])
  covers t ht := absurd ht List.not_mem_nil
  contact p hp := absurd hp List.not_mem_nil

/-- One more contact at the beginning. -/
theorem Describes.cons (hY : IsSphereMotion ε τ rule z Y) {e : V ≃ Fin N} {s t₁ : ℝ} (hs : 0 ≤ s) (ht₁ : t₁ ≤ τ)
    {F F₁ : V → Phase} (hF : ∀ l, Y s (e l) = flightAt s (F l))
    (hq : ∀ r ∈ Ioo s t₁, ∀ i j, ¬ IsIncomingContact ε Y r i j) {c : V × V × Bool}
    (hstep : contactStep ε c F = some (t₁, F₁)) (hc : IsIncomingContact ε Y t₁ (e c.1) (e c.2.1))
    (hflag : c.2.2 = true ↔ rule N Y t₁ (e c.1) (e c.2.1)) {ts : List ℝ} {ℓ : List (V × V × Bool)}
    (h : Describes ε τ rule Y e t₁ F₁ ts ℓ) : Describes ε τ rule Y e s F (t₁ :: ts) (c :: ℓ) where
  run := by
    obtain ⟨F', hF'⟩ := h.run
    exact ⟨F', by simp only [runHistory, hstep, Option.bind_some, hF', Option.map_some]⟩
  state t ht l := by
    by_cases hlt : t < t₁
    · simp only [stateAlong, hstep, hlt, ite_true]
      exact flight_of_quiet hY hs ht.1 ht.2 (hF l) fun r hr j hj => absurd hj (hq r ⟨hr.1, hr.2.trans_lt hlt⟩ _ j)
    · simp only [stateAlong, hstep, hlt, ite_false]
      exact h.state t ⟨not_lt.1 hlt, ht.2⟩ l
  covers t ht := by
    rw [List.zip_cons_cons]
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨p, hp, hpt⟩ := h.covers t ht
      exact ⟨p, List.mem_cons_of_mem _ hp, hpt⟩
  contact p hp := by
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨hc, hflag⟩
    · exact h.contact p hp

/-- The contact times after the first one. -/
theorem contactTimes_tail {s t₁ : ℝ} {ts : List ℝ} (hsorted : (t₁ :: ts).Pairwise (· < ·))
    (hts : ∀ t, t ∈ t₁ :: ts ↔ t ∈ contactTimes ε τ Y s) (t : ℝ) : t ∈ ts ↔ t ∈ contactTimes ε τ Y t₁ := by
  have hfirst : t₁ ∈ contactTimes ε τ Y s := (hts t₁).1 List.mem_cons_self
  constructor
  · intro ht
    have hmem := (hts t).1 (List.mem_cons_of_mem _ ht)
    exact ⟨⟨(List.pairwise_cons.1 hsorted).1 t ht, hmem.1.2⟩, hmem.2⟩
  · rintro ⟨ht, hc⟩
    exact (List.mem_cons.1 ((hts t).2 ⟨⟨hfirst.1.1.trans ht.1, ht.2⟩, hc⟩)).resolve_left ht.1.ne'

/-- No contact happens before the first contact time. -/
theorem quiet_before_first {s t₁ : ℝ} {ts : List ℝ} (hsorted : (t₁ :: ts).Pairwise (· < ·))
    (hts : ∀ t, t ∈ t₁ :: ts ↔ t ∈ contactTimes ε τ Y s) :
    ∀ r ∈ Ioo s t₁, ∀ i j, ¬ IsIncomingContact ε Y r i j := by
  intro r hr i j hj
  have hfirst : t₁ ∈ contactTimes ε τ Y s := (hts t₁).1 List.mem_cons_self
  rcases List.mem_cons.1 ((hts r).2 ⟨⟨hr.1, hr.2.le.trans hfirst.1.2⟩, i, j, hj⟩) with h | h
  · exact hr.2.ne h
  · exact lt_asymm hr.2 ((List.pairwise_cons.1 hsorted).1 r h)

/-- Along the sorted contact times there is a list of contacts that describes the motion. -/
theorem exists_describes (hrule : IsFairRule rule) (hY : IsSphereMotion ε τ rule z Y) (hties : NoTies ε τ Y)
    (e : V ≃ Fin N) (ts : List ℝ) : ∀ (s : ℝ) (F : V → Phase), 0 ≤ s → (∀ l, Y s (e l) = flightAt s (F l)) →
      ts.Pairwise (· < ·) → (∀ t, t ∈ ts ↔ t ∈ contactTimes ε τ Y s) → ∃ ℓ, Describes ε τ rule Y e s F ts ℓ := by
  classical
  induction ts with
  | nil =>
    intro s F hs hF _ hts
    exact ⟨[], describes_nil hY e hs hF (eq_empty_of_forall_notMem fun t ht => List.not_mem_nil ((hts t).2 ht))⟩
  | cons t₁ ts ih =>
    intro s F hs hF hsorted hts
    obtain ⟨ht₁, i, j, hij⟩ := (hts t₁).1 List.mem_cons_self
    obtain ⟨a, rfl⟩ := e.surjective i
    obtain ⟨b, rfl⟩ := e.surjective j
    have h0 : 0 < t₁ := hs.trans_lt ht₁.1
    have hq := quiet_before_first hsorted hts
    have hflag : decide (rule N Y t₁ (e a) (e b)) = true ↔ rule N Y t₁ (e a) (e b) := decide_eq_true_iff
    obtain ⟨F₁, hstep, hF₁⟩ := step_at_contact hrule hY e hs ht₁.1 ht₁.2 hF hq hij
      (fun k l hkl => hties t₁ ⟨h0.le, ht₁.2⟩ _ _ k l hij hkl) hflag
    obtain ⟨ℓ, hℓ⟩ := ih t₁ F₁ h0.le hF₁ (List.pairwise_cons.1 hsorted).2 (contactTimes_tail hsorted hts)
    exact ⟨_, hℓ.cons hY hs ht₁.2 hF hq hstep hij hflag⟩

/-- The contact times of a motion as a sorted list. -/
theorem exists_sorted_contactTimes (hY : IsSphereMotion ε τ rule z Y) :
    ∃ ts : List ℝ, ts.Pairwise (· < ·) ∧ ∀ t, t ∈ ts ↔ t ∈ contactTimes ε τ Y 0 := by
  have hfin : (contactTimes ε τ Y 0).Finite :=
    (contactTimes_finite hY).subset fun t ht => ⟨⟨ht.1.1.le, ht.1.2⟩, ht.2⟩
  exact ⟨hfin.toFinset.sort, (Finset.sortedLT_sort _).pairwise, fun t => by
    rw [Finset.mem_sort, hfin.mem_toFinset]⟩

end Induction

/-! ### From the particles to the labels -/

section Labels

variable [Finite V]

omit [DecidableEq V] in
theorem onFin_flow (Q : Slab) (X : V → Phase) : onFin (Q.flow X) =
    sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V) fun k => X ((Finite.equivFin V).symm k) := by
  funext t k
  simp only [onFin, Slab.flow, Equiv.apply_symm_apply]

/-- A good start has a slab history. -/
theorem exists_history_of_good {Q : Slab} {X : V → Phase}
    (h : IsGoodStart Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) fun k => X ((Finite.equivFin V).symm k)) :
    ∃ ℓ ts F, IsSlabHistory Q ℓ X ts F := by
  obtain ⟨ts, hsorted, hts⟩ := exists_sorted_contactTimes h.motion
  obtain ⟨ℓ, hℓ⟩ := exists_describes (slabRule_isFair Q.ε Q.τ Q.Λ Q.Γ) h.motion h.noTies (Finite.equivFin V) ts 0 X
    le_rfl (fun l => by simp [h.motion.initial, flightAt]) hsorted hts
  obtain ⟨F, hF⟩ := hℓ.run
  refine ⟨ℓ, ts, F, ⟨hF, hsorted, fun t ht => ?_⟩, hℓ.state, fun t ht a b => ?_, fun p hp => ?_⟩
  · obtain ⟨htI, i, j, hij⟩ := (hts t).1 ht
    exact ⟨htI.1, htI.2.lt_of_ne fun heq => h.no_end i j (heq ▸ hij)⟩
  · rw [Meets, onFin_flow]
    constructor
    · intro hab
      obtain ⟨p, hp, rfl⟩ := hℓ.covers t ((hts t).2 ⟨ht, _, _, hab⟩)
      refine ⟨p, hp, rfl, ?_⟩
      rcases h.noTies p.1 ⟨ht.1.le, ht.2⟩ _ _ _ _ hab (hℓ.contact p hp).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(Finite.equivFin V).injective h1, (Finite.equivFin V).injective h2⟩
      · exact Or.inr ⟨(Finite.equivFin V).injective h1, (Finite.equivFin V).injective h2⟩
    · rintro ⟨p, hp, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hℓ.contact p hp).1
      · exact contact_symm (hℓ.contact p hp).1
  · rw [Slab.Accepts, onFin_flow]
    exact (hℓ.contact p hp).2

end Labels

end SlabHistoryAux

/-- **The explicit history of a slab.** -/
theorem exists_slabHistory (hTR : TruncatedFlowRegular) [Finite V] {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) :
    ∀ᵐ X ∂(phaseVolume V), ∃ ℓ ts F, IsSlabHistory Q ℓ X ts F := by
  filter_upwards [SlabHistoryAux.ae_phaseVolume (V := V)
    (SlabHistoryAux.ae_isGoodStart hTR hε hτ Q.Λ Q.Γ (Nat.card V))] with X hX
  exact SlabHistoryAux.exists_history_of_good hX

end Lists

end HardSphereFluctuations.Proofs.Kinetic
