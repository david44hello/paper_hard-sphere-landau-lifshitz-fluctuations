-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.ExpansionInputs
public import HardSphereFluctuations.Proofs.Kinetic.Diagram

@[expose] public section

/-!
# Marked hierarchies: definitions

A particle carries its phase point and a record: the phase points at the observation times, the largest speed so far,
and the mark of a collision in `(u, w]`. In one slab the record of a label is updated by a function of the autonomous
history of its own cluster (`Slab.evolve`). A label without the flag `mk` has the constant record `(0, 0, 0)`.

* `actual`: the factorial measures of the pasted dynamics at the interfaces, with records.
* `markedRetained`: the hierarchy [O, (4.17)] with records.
* `Charge`: a signed measure, written as a positive measure with an extra sign coordinate. Sums, products and images of
  charges are sums, products and images of positive measures.
* `dependent`: the part of the retained hierarchy with a given partition into connected components, none of which is an
  independent factor. It is defined by a recursion over the slabs, in which one-root histories are already summed.
* `blockSum`: the positive sum over layered diagrams with the absolute initial cumulants as weights.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter Finset

/-! ### Records and their update in one slab -/

/-- Phase points at `m` times, largest speed, collision mark. -/
abbrev Rec (m : ℕ) : Type := (Fin m → Phase) × ℝ × ℝ

/-- A phase point with a record. -/
abbrev Marked (m : ℕ) : Type := Phase × Rec m

/-- The interval `(u, w]` and the observation times. -/
structure Observation (m : ℕ) where
  /-- The left end `u`. -/
  start : ℝ
  /-- The right end `w`. -/
  stop : ℝ
  /-- The observation times. -/
  times : Fin m → ℝ

/-- All times lie in `[0, T]`. -/
structure Observation.IsIn {m : ℕ} (O : Observation m) (T : ℝ) : Prop where
  start_nonneg : 0 ≤ O.start
  start_le : O.start ≤ O.stop
  stop_le : O.stop ≤ T
  times_mem : ∀ k, O.times k ∈ Icc 0 T

/-- The record at time zero. -/
noncomputable def firstRecord {m : ℕ} (z : Phase) : Rec m := (fun _ => z, norm3 z.2, 0)

/-- The time `t` on the clock of slab `i`, cut to `[0, τ]`. -/
noncomputable def localTime (τ : ℝ) (i : ℕ) (t : ℝ) : ℝ := max 0 (min τ (t - i * τ))

/-- The new record from the old one and the record of slab `i`. -/
noncomputable def mergeRecord {m : ℕ} (τ : ℝ) (O : Observation m) (i : ℕ) (old new : Rec m) : Rec m :=
  (fun k => open Classical in if i * τ < O.times k ∧ O.times k ≤ (i + 1) * τ then new.1 k else old.1 k,
    max old.2.1 new.2.1, max old.2.2 new.2.2)

section Slabs

variable {V : Type} [Finite V] {m : ℕ} (Q : Slab) (O : Observation m) (i : ℕ)

/-- The record of the label `l` along the autonomous evolution of `V` in slab `i`. -/
noncomputable def slabRecord (X : V → Phase) (l : V) : Rec m :=
  markedRecord Q.ε Q.τ (sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ)) (localTime Q.τ i O.start)
    (localTime Q.τ i O.stop) (fun k => localTime Q.τ i (O.times k)) (Nat.card V)
    (fun k => X ((Finite.equivFin V).symm k)) (Finite.equivFin V l)

/-- The autonomous evolution of `V` over slab `i`, with the update of the records. -/
noncomputable def evolve (X : V → Marked m) (l : V) : Marked m :=
  (Q.flow (fun k => (X k).1) Q.τ l, mergeRecord Q.τ O i (X l).2 (slabRecord Q O i (fun k => (X k).1) l))

/-- Each class of `𝒞` evolves on its own. -/
noncomputable def clusterEvolve (𝒞 : Setoid V) (X : V → Marked m) (l : V) : Marked m :=
  evolve Q O i (V := ClassOf 𝒞 (Quotient.mk 𝒞 l)) (fun k => X k) ⟨l, rfl⟩

/-- The evolution of a layer with records. -/
noncomputable def layerEvolve (y : Layer V) (X : V → Marked m) (l : V) : Marked m :=
  clusterEvolve Q O i (y.2 (Quotient.mk y.1 l)) (fun k => X k) ⟨l, rfl⟩

omit [Finite V] in
/-- Labels without a flag lose their record. -/
noncomputable def dropRecords (mk : V → Bool) (X : V → Marked m) (l : V) : Marked m := if mk l then X l else ((X l).1, 0)

open Classical in
/-- The kernel (4.9) with records, applied to a test function of the marked roots. -/
noncomputable def markedKernel (S J : Type) [Finite S] [Finite J] (mk : S → Bool) (φ : (S → Marked m) → ℝ)
    (X : S ⊕ J → Marked m) : ℝ :=
  ∑ᶠ y : Layer (S ⊕ J), if y.IsRooted then
    (Q.layerWeight y (fun l => (X l).1) : ℝ) * φ (dropRecords mk fun a => layerEvolve Q O i y X (.inl a)) else 0

end Slabs

/-- The flags of the roots and of the fresh labels, which carry no record. -/
def freshMark {S J : Type} (mk : S → Bool) : S ⊕ J → Bool := Sum.elim mk fun _ => false

/-! ### The actual and the retained hierarchy -/

section Hierarchies

variable {m : ℕ} (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) (O : Observation m)

/-- The phase points and the records at the interface `i` of the pasted dynamics. -/
noncomputable def stateRecord : ℕ → RecordRule (Marked m)
  | 0 => fun _ z k => (z k, firstRecord (z k))
  | i + 1 => fun N z => evolve (slabOf ε T Γ L i) O i (stateRecord i N z)

/-- The factorial measures of the pasted dynamics at the interface `i`, as functionals. -/
noncomputable def actual (i : ℕ) (V : Type) [Finite V] (mk : V → Bool) (φ : (V → Marked m) → ℝ) : ℝ :=
  ∫ y, φ (dropRecords mk fun l => y (Finite.equivFin V l))
    ∂(factorialMeasure ε f₀ (stateRecord ε T Γ L O i) (Nat.card V))

/-- The retained hierarchy (4.17) with records on the labels with a flag. -/
noncomputable def markedRetained : ℕ → ∀ (V : Type) [Finite V], (V → Bool) → ((V → Marked m) → ℝ) → ℝ
  | 0, V, _, fl, φ => initialIntegral ε f₀ V fun z => φ (dropRecords fl fun l => (z l, firstRecord (z l)))
  | i + 1, V, _, fl, φ => ∑ j ∈ range ((slabOf ε T Γ L i).freshBound (Nat.card V) + 1),
      activity ε ^ j / j.factorial *
        markedRetained i (V ⊕ Fin j) (freshMark fl) (markedKernel (slabOf ε T Γ L i) O i V (Fin j) fl φ)

end Hierarchies

/-- A bounded function that agrees with a measurable function for almost all phase points and all records. -/
def IsTest {V : Type} [Finite V] {m : ℕ} (φ : (V → Marked m) → ℝ) : Prop :=
  (∃ C, ∀ X, |φ X| ≤ C) ∧ ∃ φ' : (V → Marked m) → ℝ, Measurable φ' ∧
    ∀ᵐ x ∂(phaseVolume V), ∀ ρ : V → Rec m, φ (fun l => (x l, ρ l)) = φ' fun l => (x l, ρ l)

/-! ### Charges -/

/-- A signed measure on `α`, written as a positive measure on `α × {1, -1}`. -/
abbrev Charge (α : Type) [MeasurableSpace α] : Type := Measure (α × ℤˣ)

namespace Charge

variable {α β V V₁ V₂ : Type} [MeasurableSpace α] [MeasurableSpace β]

/-- The integral of a function against the signed measure. -/
noncomputable def pair (ν : Charge α) (φ : α → ℝ) : ℝ := ∫ p, ((p.2 : ℤ) : ℝ) * φ p.1 ∂ν

/-- The sign of a real number, `1` at zero. -/
noncomputable def signOf (x : ℝ) : ℤˣ := open Classical in if x < 0 then -1 else 1

/-- Multiplication with the real weight `w`, then the image under `f`. -/
noncomputable def push (ν : Charge α) (w : α → ℝ) (f : α → β) : Charge β :=
  (ν.withDensity fun p => ENNReal.ofReal |w p.1|).map fun p => (f p.1, signOf (w p.1) * p.2)

/-- The product of two charges on disjoint sets of labels. -/
noncomputable def join (ν₁ : Charge (V₁ → α)) (ν₂ : Charge (V₂ → α)) : Charge (V₁ ⊕ V₂ → α) :=
  (ν₁.prod ν₂).map fun p => (Sum.elim p.1.1 p.2.1, p.1.2 * p.2.2)

/-- Renaming of the labels. -/
noncomputable def relabel (e : V₁ ≃ V₂) (ν : Charge (V₁ → α)) : Charge (V₂ → α) := ν.map fun p => (p.1 ∘ e.symm, p.2)

/-- The product of charges on the classes of a partition. -/
noncomputable def glue [Finite V] (π : Setoid V) (ν : ∀ q : Quotient π, Charge (ClassOf π q → α)) : Charge (V → α) :=
  letI := Fintype.ofFinite (Quotient π)
  (Measure.pi ν).map fun p => (fun l => (p (Quotient.mk π l)).1 ⟨l, rfl⟩, ∏ q, (p q).2)

end Charge

/-! ### Independent and dependent labels -/

section Recursion

variable {m : ℕ}

/-- A label that is alone in its class. -/
def IsAlone {V : Type} (π : Setoid V) (l : V) : Prop := ∀ k, π l k → k = l

open Classical in
/-- `∏_q c_{|q|}(z_q)` over the classes of `π`, with `g` for the classes with one label. -/
noncomputable def blockDensity {V : Type} [Finite V] (g : V → Phase → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ)
    (π : Setoid V) (z : V → Phase) : ℝ :=
  ∏ᶠ q : Quotient π, if Subsingleton (ClassOf π q) then ∏ᶠ l : ClassOf π q, g l (z l)
    else onLabels c fun l : ClassOf π q => z l

open Classical in
/-- The dependent part at time zero: zero if a label without a flag is alone in its class. -/
noncomputable def initialCharge (g : Phase → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (V : Type) [Finite V] (mk : V → Bool)
    (π : Setoid V) : Charge (V → Marked m) :=
  if ∃ l, mk l = false ∧ IsAlone π l then 0 else
    ((phaseVolume V).withDensity fun z => ENNReal.ofReal |blockDensity (fun _ => g) c π z|).map fun z =>
      (dropRecords mk fun l => (z l, firstRecord (z l)), Charge.signOf (blockDensity (fun _ => g) c π z))

/-- A family of charges indexed by labels with flags and a partition into components. -/
abbrev Family (m : ℕ) : Type 1 := ∀ (V : Type) [Finite V], (V → Bool) → Setoid V → Charge (V → Marked m)

/-- A family of charges indexed by labels with flags, a partition, and the set of the independent labels. -/
abbrev TypedFamily (m : ℕ) : Type 1 := ∀ (V : Type) [Finite V], (V → Bool) → Setoid V → Set V → Charge (V → Marked m)

open Classical in
/-- `g^{⊗I} ⊗ ν_{V∖I}`. The labels in `I` must be alone in their classes and without a flag; otherwise it is zero. -/
noncomputable def typedCharge (g : Phase → ℝ) (ν : Family m) : TypedFamily m := fun _ _ mk π I =>
  if ∀ l ∈ I, mk l = false ∧ IsAlone π l then
    (((phaseVolume I).withDensity fun z => ENNReal.ofReal |∏ᶠ l, g (z l)|).prod
      (ν {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val))).map fun p =>
        (fun l => if h : l ∈ I then (p.1 ⟨l, h⟩, 0) else p.2.1 ⟨l, h⟩, Charge.signOf (∏ᶠ l, g (p.1 l)) * p.2.2)
  else 0

/-- The root `a` is the only root in its class of `ρ`, and all labels of this class are independent. -/
def IsFree {S J : Type} (I : Set (S ⊕ J)) (ρ : Setoid (S ⊕ J)) (a : S) : Prop :=
  ∀ l, ρ (.inl a) l → l ∈ I ∧ ∀ b, l = .inl b → b = a

open Classical in
/-- One slab: the part of the output whose components are the classes of `π'` and whose free roots are `I'`. -/
noncomputable def stepCharge (Q : Slab) (O : Observation m) (i : ℕ) (ν : TypedFamily m) : TypedFamily m :=
  fun V _ mk π' I' => ∑ j ∈ range (Q.freshBound (Nat.card V) + 1), ENNReal.ofReal (activity Q.ε ^ j / j.factorial) •
    Measure.sum fun x : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j) × Layer (V ⊕ Fin j) =>
      if x.2.2.IsRooted ∧ (x.1 ⊔ x.2.2.1).comap Sum.inl = π' ∧ {a | IsFree x.2.1 (x.1 ⊔ x.2.2.1) a} = I' then
        (ν (V ⊕ Fin j) (freshMark mk) x.1 x.2.1).push (fun X => (Q.layerWeight x.2.2 fun l => (X l).1 : ℝ))
          fun X => dropRecords mk fun a => layerEvolve Q O i x.2.2 X (.inl a)
      else 0

/-- The dependent part of the retained hierarchy at the interface `i` with the components `π`. -/
noncomputable def dependent (ε T : ℝ) (Γ L : ℕ) (O : Observation m) (g : ℕ → Phase → ℝ)
    (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) : ℕ → Family m
  | 0 => initialCharge (g 0) c
  | i + 1 => fun V _ mk π => stepCharge (slabOf ε T Γ L i) O i (typedCharge (g i) (dependent ε T Γ L O g c i)) V mk π ∅

end Recursion

/-! ### The standing assumptions -/

/-- The independent factors and the initial cumulants for one small `ε`. -/
structure IsExpansionData (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) (g : ℕ → Phase → ℝ)
    (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) : Prop where
  eps_pos : 0 < ε
  time_pos : 0 < T
  slabs_pos : 0 < L
  /-- `|log ε| > 1`, so that all caps are at least two. -/
  log_large : 2 ≤ ⌈|Real.log ε|⌉₊
  independent : IsIndependentFamily ε T f₀ Γ L g
  cumulant : IsInitialCumulant ε f₀ c
  integrable_factor : ∀ i ≤ L, Integrable (g i)
  integrable_cumulant : ∀ h, Integrable (c h)

/-! ### The positive sum over layered diagrams -/

/-- A line that shares its initial block with another line. -/
def IsTied {Λ : Type} (P : Setoid Λ) (l : Λ) : Prop := ¬ IsAlone P l

namespace Diagram

variable {L r : ℕ} (G : Diagram L r)

/-- The conditions for a diagram without links and with the initial blocks `P`. -/
structure IsBlockDiagram (ε : ℝ) (Γ : ℕ) (P : Setoid G.Line) : Prop where
  no_links : G.links = []
  layered : G.IsLayered ε Γ (IsTied P)
  tied_birth : ∀ l, IsTied P l → (G.birth l : ℕ) = 0
  connected : ∀ l l' : G.Line, Relation.EqvGen (fun a b => P a b ∨ ∃ i, G.Touches i a b) l l'

/-- The positive integral with the absolute initial cumulants. -/
noncomputable def blockIntegral (ε τ : ℝ) (g : ℕ → Phase → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (P : Setoid G.Line)
    (H : (G.Line → Phase) → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (activity ε ^ (∑ i, G.fresh i)) *
    ∫⁻ z in {z | ∃ ts, G.Realizes ε τ z ts}, ENNReal.ofReal |blockDensity (fun l => g (G.birth l)) c P z| * H z

end Diagram

open Classical in
/-- The sum over all connected layered diagrams with initial blocks. -/
noncomputable def blockSum (ε T : ℝ) (Γ L r : ℕ) (g : ℕ → Phase → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (u w : ℝ)
    (H : (Fin r → ℝ × ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' G : Diagram L r, ∑' P : Setoid G.Line, if G.IsBlockDiagram ε Γ P then
    (∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ * G.blockIntegral ε (T / L) g c P fun z => H (G.marks ε (T / L) u w z)
  else 0

/-- The positive integral of a diagram with the weight `1{|x - x'| ≤ ε} + ε^{1/81}` of [O, (2.5)] for each initial link. -/
noncomputable def Diagram.coarseIntegral {L r : ℕ} (G : Diagram L r) (ε τ : ℝ) (g : Fin L → Phase → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (activity ε ^ (∑ i, G.fresh i)) *
    ∫⁻ z in {z | ∃ ts, G.Realizes ε τ z ts}, (∏ l, g (G.birth l) (z l)) *
      (G.links.map fun e => ENNReal.ofReal (linkKernel ε (ε ^ (1 / 81 : ℝ)) (z e.1) (z e.2))).prod

open Classical in
/-- The sum of the positive integrals of the layered diagrams with `r` designated roots and complexity `ρ > K`. Each has
the factorials of the fresh lines and the factor `(C h)^{C h}` of [O, (2.5)] for its `h` lines with an initial link. -/
noncomputable def coarseSum (ε T : ℝ) (Γ L r C K : ℕ) (g : Fin L → Phase → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' G : Diagram L r, if G.IsLayered ε Γ G.IsLinked ∧ G.HasForestLinks ∧ K < G.complexity G.IsLinked then
    ((C * Nat.card {l // G.IsLinked l} : ℕ) : ℝ≥0∞) ^ (C * Nat.card {l // G.IsLinked l}) *
      (∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ * G.coarseIntegral ε (T / L) g else 0

/-- The starting densities of the diagrams: `f₀` at time zero and `|g_i|` at the later interfaces. -/
noncomputable def births {L : ℕ} (f₀ : Vec3 → Vec3 → ℝ) (g : ℕ → Phase → ℝ) : Fin L → Phase → ℝ≥0∞ := fun i z =>
  if (i : ℕ) = 0 then ENNReal.ofReal (f₀ z.1 z.2) else ENNReal.ofReal |g i z|

end HardSphereFluctuations.Proofs.Kinetic
