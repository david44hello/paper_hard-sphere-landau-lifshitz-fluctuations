-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Diagram
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section

/-!
# Definitions for the estimate of the collision diagrams

The lines form a finite type `ι`, and `F : ι → Phase` are their flights. The components of the diagram are named by a
function `comp : ι → ι`: two lines are in one component if `comp` has the same value on them. The unknowns are one
translation `X k` for each name `k`. The component of the base line `l₀` is held fixed, and all other translations are
integrated.

A history is integrated one contact at a time, in chronological order. A contact between two components is a merger. It
integrates one relative translation, and the measure of the translations whose crossing time lies in a set `J` is at most
`64 ε² |u| |J|`. A contact inside a component has a time that no translation changes. This recursion needs neither
the direction of the contact nor a global change of variables.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- A slot for a contact: the lines that may take part and the allowed times. -/
structure Slot (ι : Type*) where
  /-- The lines that are present. -/
  lines : Finset ι
  /-- The allowed times. -/
  window : Set ℝ

/-- The same slot with fewer allowed times. -/
def Slot.restrict {ι : Type*} (σ : Slot ι) (I : Set ℝ) : Slot ι := ⟨σ.lines, σ.window ∩ I⟩

section

variable {ι : Type*} [DecidableEq ι]

/-! ### Histories -/

open Classical in
/-- The value of `Φ` after the contact `c`, if it exists, happens after the time `t` and lies in the window of the
slot. Otherwise zero. -/
noncomputable def afterContact (ε : ℝ) (σ : Slot ι) (c : ι × ι × Bool) (Φ : ℝ → (ι → Phase) → ℝ≥0∞) (t : ℝ)
    (F : ι → Phase) : ℝ≥0∞ :=
  (contactStep ε c F).elim 0 fun p => if t < p.1 ∧ p.1 ∈ σ.window then Φ p.1 p.2 else 0

/-- The indicator that the flights realize the prescribed contacts one after the other, after the time `t` and each in
its window. -/
noncomputable def historyWeight (ε : ℝ) : List (Slot ι × ι × ι × Bool) → ℝ → (ι → Phase) → ℝ≥0∞
  | [], _, _ => 1
  | c :: cs, t, F => afterContact ε c.1 c.2 (historyWeight ε cs) t F

/-! ### Components -/

/-- The component that disappears when the components of `a` and `b` merge. The component of `l₀` never does. -/
def removedComp (l₀ : ι) (comp : ι → ι) (a b : ι) : ι := if comp b = comp l₀ then comp a else comp b

/-- The component that stays when the components of `a` and `b` merge. -/
def keptComp (l₀ : ι) (comp : ι → ι) (a b : ι) : ι := if comp b = comp l₀ then comp b else comp a

/-- The components after a contact or a link between `a` and `b`. -/
def mergeComp (l₀ : ι) (comp : ι → ι) (a b : ι) : ι → ι :=
  fun l => if comp l = removedComp l₀ comp a b then keptComp l₀ comp a b else comp l

/-- The components that have a free translation: all except the one of `l₀`. -/
def freeComps [Fintype ι] (l₀ : ι) (comp : ι → ι) : Finset ι := (Finset.univ.image comp).erase (comp l₀)

/-- The flights with the component `k` translated by `X k`. -/
def translateBy (comp : ι → ι) (X : ι → Vec3) (F : ι → Phase) : ι → Phase :=
  fun l => ((F l).1 + X (comp l), (F l).2)

/-- The flights with the single component `k` translated by `y`. -/
def shiftComp (comp : ι → ι) (k : ι) (y : Vec3) (F : ι → Phase) : ι → Phase :=
  fun l => if comp l = k then ((F l).1 + y, (F l).2) else F l

/-- The integral over the translations of all components except the one of `l₀`. -/
noncomputable def compIntegral [Fintype ι] (l₀ : ι) (comp : ι → ι) (Φ : (ι → Phase) → ℝ≥0∞) (F : ι → Phase) :
    (ι → Vec3) → ℝ≥0∞ :=
  ∫⋯∫⁻_freeComps l₀ comp, (fun X => Φ (translateBy comp X F)) ∂fun _ => (volume : Measure Vec3)

/-- The sum of `historyWeight` over all choices of the contacts for a list of slots such that at the end all lines are in
one component. -/
noncomputable def historySum [Fintype ι] (ε : ℝ) (l₀ : ι) :
    List (Slot ι) → (ι → ι) → ℝ → (ι → Phase) → ℝ≥0∞
  | [], comp, _, _ => if ∀ l, comp l = comp l₀ then 1 else 0
  | σ :: w, comp, t, F => ∑ c ∈ σ.lines ×ˢ σ.lines ×ˢ (Finset.univ : Finset Bool),
      afterContact ε σ c (historySum ε l₀ w (mergeComp l₀ comp c.1 c.2.1)) t F

/-- The bound for the integral of `historySum` with `s` free components. A redundant contact costs the number
`2 n²` of its choices. A merger costs `κ n^{3/2}` and one integral over its time. -/
noncomputable def slotBound (κ : ℝ) : List (Slot ι) → ℕ → ℝ → ℝ≥0∞
  | [], 0, _ => 1
  | [], _ + 1, _ => 0
  | σ :: w, 0, t => ENNReal.ofReal (2 * (σ.lines.card : ℝ) ^ 2) * slotBound κ w 0 t
  | σ :: w, s + 1, t => ENNReal.ofReal (2 * (σ.lines.card : ℝ) ^ 2) * slotBound κ w (s + 1) t +
      ENNReal.ofReal (κ * (σ.lines.card * √σ.lines.card)) * ∫⁻ t' in Ioi t ∩ σ.window, slotBound κ w s t'

/-! ### Links -/

/-- A link with a weight: two lines and a function of their relative position. -/
abbrev WLink (ι : Type*) := ι × ι × (Vec3 → ℝ≥0∞)

/-- The product of the weights of the links. -/
noncomputable def linkProd (ls : List (WLink ι)) (F : ι → Phase) : ℝ≥0∞ :=
  (ls.map fun e => e.2.2 ((F e.1).1 - (F e.2.1).1)).prod

/-- The components after all links. -/
def linkComp (l₀ : ι) : List (ι × ι) → (ι → ι) → ι → ι
  | [], comp => comp
  | e :: ls, comp => linkComp l₀ ls (mergeComp l₀ comp e.1 e.2)

/-- Each link joins two different components. -/
def IsLinkForest (l₀ : ι) : List (ι × ι) → (ι → ι) → Prop
  | [], _ => True
  | e :: ls, comp => comp e.1 ≠ comp e.2 ∧ IsLinkForest l₀ ls (mergeComp l₀ comp e.1 e.2)

/-! ### The energy -/

/-- The sum of the squared speeds. -/
def energy [Fintype ι] (v : ι → Vec3) : ℝ := ∑ l, normSq3 (v l)

/-- The flights with the positions `x`, the offsets `y` and the velocities `v`. -/
def place (v y x : ι → Vec3) : ι → Phase := fun l => (x l + y l, v l)

end

/-! ### Diagrams with a given shape -/

/-- The word of slots with `e i` slots of the kind `σ i`. -/
def blockWord {ι : Type*} {L : ℕ} (σ : Fin L → Slot ι) (e : Fin L → ℕ) : List (Slot ι) :=
  (List.finRange L).flatMap fun i => List.replicate (e i) (σ i)

/-- The sum over the numbers `e i` of contacts and `a i` of mergers in the slabs. Slab `i` has `n i` lines and at most
`n i + K` contacts, there are `s` mergers, and `ℓ` is the length of a slab. -/
noncomputable def mergerSum {L : ℕ} (n : Fin L → ℕ) (K s : ℕ) (ℓ : ℝ) : ℝ :=
  ∑ e ∈ Fintype.piFinset fun i => Finset.range (n i + K + 1),
    ∑ a ∈ (Fintype.piFinset fun i => Finset.range (e i + 1)) with ∑ i, a i = s,
      ∏ i, ((e i).choose (a i) : ℝ) * (2 * (n i : ℝ) ^ 2) ^ (e i - a i) * ((n i * √(n i)) * ℓ) ^ a i / (a i).factorial

namespace Diagram

variable {L r : ℕ} (G : Diagram L r)

/-- The contacts of a diagram with the lines of `G`. -/
abbrev Contacts : Type := Fin L → List (G.Line × G.Line × Bool)

/-- The diagram with the lines and links of `G` and the contacts `c`. -/
abbrev withContacts (c : G.Contacts) : Diagram L r := ⟨G.fresh, G.birth, c, G.links⟩

lemma isPresent_withContacts (c : G.Contacts) (i : Fin L) (l : G.Line) :
    (G.withContacts c).IsPresent i l ↔ G.IsPresent i l := by
  cases l <;> rfl

/-- The numbers of the lines do not depend on the contacts. -/
lemma lineCount_withContacts (c : G.Contacts) (i : Fin L) : (G.withContacts c).lineCount i = G.lineCount i :=
  Nat.card_congr (Equiv.subtypeEquivRight (G.isPresent_withContacts c i))

lemma size_withContacts (c : G.Contacts) : (G.withContacts c).size = G.size :=
  Finset.sum_congr rfl fun i _ => G.lineCount_withContacts c i

open Classical in
/-- The slots of a diagram: in slab `i` the lines that are present and the times `W i`. -/
noncomputable def slot (W : Fin L → Set ℝ) (i : Fin L) : Slot G.Line :=
  ⟨Finset.univ.filter (G.IsPresent i), W i⟩

/-- The contacts of a diagram with their slots. -/
noncomputable def slotted (W : Fin L → Set ℝ) : List (Slot G.Line × G.Line × G.Line × Bool) :=
  G.timeline.map fun c => (G.slot W c.1, c.2)

/-- The shifts between the positions at the starting times and the positions at time zero. -/
def offsets (τ : ℝ) (v : G.Line → Vec3) : G.Line → Vec3 := fun l => -(((G.birth l : ℕ) * τ) • v l)

end Diagram

/-- The open slab `i` of length `τ`. -/
def slabWindow (τ : ℝ) {L : ℕ} (i : Fin L) : Set ℝ := Ioo (((i : ℕ) : ℝ) * τ) ((((i : ℕ) : ℝ) + 1) * τ)

/-- The slab `i` with the slab below it. A time translation by at most `τ` moves these times into the slab. -/
def wideWindow (τ : ℝ) {L : ℕ} (i : Fin L) : Set ℝ := Ioo ((((i : ℕ) : ℝ) - 1) * τ) ((((i : ℕ) : ℝ) + 1) * τ)

end HardSphereFluctuations.Proofs.Kinetic
