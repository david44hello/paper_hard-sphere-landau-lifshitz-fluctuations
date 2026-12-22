-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.KineticSpace
public import HardSphereFluctuations.Defs.HardSphereInputs

@[expose] public section

/-!
# Prescribed collision histories and collision diagrams

A straight flight `t ↦ x + t v` is stored as `(x, v)`. A prescribed history is a list of contacts `(a, b, scatter)` in
a prescribed order. The recursion `runHistory` computes each contact time from the current flights of the pair, as the
incoming crossing of the sphere of radius `ε`, and updates the velocities at a scattering contact.

`[0, T]` is cut into `L` slabs of length `τ`. Slab `i = 0, ..., L - 1` is the time interval `(i τ, (i + 1) τ)`.
A diagram has `r` root lines, which live on `[0, T]`, and `fresh i` lines whose last slab is `i`. A line starts at the
lower end of its first slab `birth`. In every slab there is a list of contacts in a prescribed order, and
`Realizes` asks that it is the order in time. A contact
`(a, b, true)` is an elastic collision, `(a, b, false)` is an encounter without a change of the velocities. Initial links join
lines that start at time zero. These are the histories of [O, Definition 3.2] with ordered contacts and labelled lines.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- Discriminant of the equation `|d + t u|² = ε²`. -/
def crossingDisc (ε : ℝ) (d u : Vec3) : ℝ := dot3 d u ^ 2 - normSq3 u * (normSq3 d - ε ^ 2)

/-- The time of the incoming crossing of two flights, the smaller root of `|d + t u|² = ε²`. -/
noncomputable def crossingTime (ε : ℝ) (a b : Phase) : ℝ :=
  (-dot3 (sub3 a.1 b.1) (sub3 a.2 b.2) - Real.sqrt (crossingDisc ε (sub3 a.1 b.1) (sub3 a.2 b.2))) /
    normSq3 (sub3 a.2 b.2)

/-- The flight that passes through `y` at time `t` with velocity `v`. -/
def flightThrough (t : ℝ) (y v : Vec3) : Phase := (y - t • v, v)

open Classical in
/-- One contact `(i, j, scatter)`: its time and the new flights, or nothing if there is no transversal incoming
crossing. -/
noncomputable def contactStep {ι : Type*} [DecidableEq ι] (ε : ℝ) (c : ι × ι × Bool) (F : ι → Phase) :
    Option (ℝ × (ι → Phase)) :=
  if 0 < crossingDisc ε (sub3 (F c.1).1 (F c.2.1).1) (sub3 (F c.1).2 (F c.2.1).2) ∧
      0 < normSq3 (sub3 (F c.1).2 (F c.2.1).2) then
    let t := crossingTime ε (F c.1) (F c.2.1)
    let y := (F c.1).1 + t • (F c.1).2
    let y' := (F c.2.1).1 + t • (F c.2.1).2
    let k := smul3 ε⁻¹ (sub3 y y')
    some (t, if c.2.2 then
      Function.update (Function.update F c.1 (flightThrough t y (postCollisionV (F c.1).2 (F c.2.1).2 k))) c.2.1
        (flightThrough t y' (postCollisionVStar (F c.1).2 (F c.2.1).2 k))
      else F)
  else none

/-- The recursion over a prescribed history: the list of the contact times and the final flights. -/
noncomputable def runHistory {ι : Type*} [DecidableEq ι] (ε : ℝ) :
    List (ι × ι × Bool) → (ι → Phase) → Option (List ℝ × (ι → Phase))
  | [], F => some ([], F)
  | c :: cs, F => (contactStep ε c F).bind fun p => (runHistory ε cs p.2).map fun q => (p.1 :: q.1, q.2)

/-- The combinatorial data of a diagram with `L` slabs and `r` roots. -/
structure Diagram (L r : ℕ) where
  /-- The number of the lines, other than roots, whose last slab is `i`. -/
  fresh : Fin L → ℕ
  /-- The first slab of each line. -/
  birth : Fin r ⊕ (Σ i : Fin L, Fin (fresh i)) → Fin L
  /-- The contacts in each slab in a prescribed order. `Realizes` asks that it is the order in time. -/
  contacts : Fin L →
    List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × Bool)
  /-- The initial links. -/
  links : List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)))

namespace Diagram

variable {L r : ℕ} (G : Diagram L r)

/-- The lines of a diagram: the roots and the fresh lines. -/
abbrev Line : Type := Fin r ⊕ Σ i : Fin L, Fin (G.fresh i)

/-- The line `l` is present in slab `i`. -/
def IsPresent (i : Fin L) : G.Line → Prop
  | .inl a => G.birth (.inl a) ≤ i
  | .inr p => G.birth (.inr p) ≤ i ∧ i ≤ p.1

/-- The line `l` is present in slab `i` and continues above it, or it is a root in the last slab. -/
def IsTop (i : Fin L) : G.Line → Prop
  | .inl a => G.birth (.inl a) ≤ i
  | .inr p => G.birth (.inr p) ≤ i ∧ i < p.1

/-- The number of lines in slab `i`. -/
noncomputable def lineCount (i : Fin L) : ℕ := Nat.card {l : G.Line // G.IsPresent i l}

/-- The size `n = ∑_i n_i` of the diagram. -/
noncomputable def size : ℕ := ∑ i, G.lineCount i

/-- Two lines have a contact in slab `i`. -/
def Touches (i : Fin L) (a b : G.Line) : Prop := ∃ s, (a, b, s) ∈ G.contacts i

/-- All contacts in the prescribed order, each with its slab. -/
def timeline : List (Fin L × G.Line × G.Line × Bool) :=
  (List.finRange L).flatMap fun i => (G.contacts i).map fun c => (i, c)

/-- The free flights of the lines, from their states `z` at their starting times. -/
def startFlights (τ : ℝ) (z : G.Line → Phase) : G.Line → Phase :=
  fun l => flightThrough ((G.birth l : ℕ) * τ) (z l).1 (z l).2

/-- The starting states `z` realize the contacts of the diagram at the times `ts`: they happen one after the other,
each in its slab. -/
def Realizes (ε τ : ℝ) (z : G.Line → Phase) (ts : List ℝ) : Prop :=
  (runHistory ε (G.timeline.map Prod.snd) (G.startFlights τ z)).map Prod.fst = some ts ∧
    ts.Pairwise (· < ·) ∧
    List.Forall₂ (fun t c => ((c.1 : ℕ) : ℝ) * τ < t ∧ t < ((c.1 : ℕ) + 1 : ℝ) * τ) ts G.timeline

end Diagram

/-- The starting densities have the Gaussian bound `∑_a sup_{|x - a| ≤ 1, v} e^{b|v|²} g_i(x, v) ≤ B` of [O, (4.16)]. -/
def IsBirthFamily {L : ℕ} (b B : ℝ) (g : Fin L → Phase → ℝ≥0∞) : Prop :=
  ∀ i, Measurable (g i) ∧ ∃ S : (Fin 3 → ℤ) → ℝ, (∀ a, 0 ≤ S a) ∧ HasSum S B ∧
    ∀ (a : Fin 3 → ℤ) (x v : Vec3), norm3 (sub3 x fun k => (a k : ℝ)) ≤ 1 →
      g i (x, v) ≤ ENNReal.ofReal (S a * Real.exp (-(b * normSq3 v)))

end HardSphereFluctuations.Proofs.Kinetic
