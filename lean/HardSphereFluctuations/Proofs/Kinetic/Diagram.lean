-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Setting
public import HardSphereFluctuations.Proofs.Kinetic.TimeTranslation

@[expose] public section

/-!
# Collision diagrams of bounded complexity

`[0, T]` is cut into `L` slabs of length `τ`. Slab `i = 0, ..., L - 1` is the time interval `(i τ, (i + 1) τ)`.
A diagram has `r` root lines, which live on `[0, T]`, and `fresh i` lines whose last slab is `i`. A line starts at the
lower end of its first slab `birth`. In every slab there is a list of contacts in a prescribed order; a contact
`(a, b, true)` is an elastic collision, `(a, b, false)` is an encounter without a change of the velocities. Initial links join
lines that start at time zero.

These are the retained diagrams of [O, Section 4.4 and Section 5.2] in which every root carries a record.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace Diagram

variable {L r : ℕ} (G : Diagram L r)

/-- The diagrams with complexity bounded by `K`, connected, with all roots continued to time zero. -/
structure IsRetained (K : ℕ) : Prop where
  /-- Every root starts at time zero. -/
  root_birth : ∀ a : Fin r, (G.birth (.inl a) : ℕ) = 0
  /-- A line starts before it ends. -/
  birth_le : ∀ p : (Σ i : Fin L, Fin (G.fresh i)), G.birth (.inr p) ≤ p.1
  /-- Contacts are between two different lines of the slab. -/
  contacts_present : ∀ i, ∀ c ∈ G.contacts i, G.IsPresent i c.1 ∧ G.IsPresent i c.2.1 ∧ c.1 ≠ c.2.1
  /-- In every slab each line is connected by contacts with a line that continues above the slab. -/
  rooted : ∀ i l, G.IsPresent i l → ∃ l', G.IsTop i l' ∧ Relation.EqvGen (G.Touches i) l l'
  /-- At most `K` lines continue through the upper end of a slab. -/
  top_le : ∀ i, Nat.card {l : G.Line // G.IsTop i l} ≤ K
  /-- The number of contacts exceeds the number of lines by at most `K`. -/
  contacts_le : ∀ i, (G.contacts i).length ≤ G.lineCount i + K
  /-- Links join lines that start at time zero. -/
  links_birth : ∀ e ∈ G.links, (G.birth e.1 : ℕ) = 0 ∧ (G.birth e.2 : ℕ) = 0
  /-- There are at most `K` links. -/
  links_le : G.links.length ≤ K
  /-- The links form a forest: each link joins two lines that the earlier links do not connect. -/
  links_forest : ∀ (before after : List (G.Line × G.Line)) (e : G.Line × G.Line), G.links = before ++ e :: after →
    ¬ Relation.EqvGen (fun a b => (a, b) ∈ before) e.1 e.2
  /-- Contacts and links together connect all lines. -/
  connected : ∀ l l' : G.Line, Relation.EqvGen (fun a b => (a, b) ∈ G.links ∨ ∃ i, G.Touches i a b) l l'

end Diagram

/-- The largest speed of the line `l` along a prescribed history. -/
noncomputable def historySpeed {ι : Type*} [DecidableEq ι] (ε : ℝ) :
    List (ι × ι × Bool) → (ι → Phase) → ι → ℝ
  | [], F, l => norm3 (F l).2
  | c :: cs, F, l => max (norm3 (F l).2) (((contactStep ε c F).map fun p => historySpeed ε cs p.2 l).getD 0)

namespace Diagram

variable {L r : ℕ} (G : Diagram L r)

open Classical in
/-- The records of the roots along a realized history: the largest speed, and the indicator of a collision of this
root at a time in `(u, w]`. -/
noncomputable def marks (ε τ u w : ℝ) (z : G.Line → Phase) (a : Fin r) : ℝ × ℝ :=
  (historySpeed ε (G.timeline.map Prod.snd) (G.startFlights τ z) (.inl a),
    if ∃ ts, G.Realizes ε τ z ts ∧ ∃ p ∈ ts.zip G.timeline, p.1 ∈ Ioc u w ∧ p.2.2.2.2 = true ∧
      (p.2.2.1 = .inl a ∨ p.2.2.2.1 = .inl a) then 1 else 0)

open Classical in
/-- The weight of the initial links: `1{|x_a - x_b| ≤ R ε} + ε^D` for each link. -/
noncomputable def linkWeight (ε R : ℝ) (D : ℕ) (z : G.Line → Phase) : ℝ≥0∞ :=
  (G.links.map fun e =>
    (if norm3 (sub3 (z e.1).1 (z e.2).1) ≤ R * ε then 1 else 0) + ENNReal.ofReal (ε ^ D)).prod

/-- The integral of `H` over the histories of a diagram. A line that starts in slab `i` has the density `g i`, each line
has the activity `μ` and each root the factor `μ⁻¹`. The contacts are conditions on the starting states, so no surface
measure occurs. -/
noncomputable def integral (ε τ R : ℝ) (D : ℕ) (g : Fin L → Phase → ℝ≥0∞) (H : (G.Line → Phase) → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (activity ε ^ (∑ i, G.fresh i)) *
    ∫⁻ z in {z | ∃ ts, G.Realizes ε τ z ts}, (∏ l, g (G.birth l) (z l)) * G.linkWeight ε R D z * H z

end Diagram

/-- The sum over all retained diagrams of complexity at most `K` with the factorials of the fresh lines and a polynomial
weight in the size. `H` is a function of the records of the roots. -/
noncomputable def diagramSum (L r K q D : ℕ) (ε τ R u w : ℝ) (g : Fin L → Phase → ℝ≥0∞)
    (H : (Fin r → ℝ × ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' G : {G : Diagram L r // G.IsRetained K},
    (1 + G.1.size : ℝ≥0∞) ^ q * (∏ i, ((G.1.fresh i).factorial : ℝ≥0∞))⁻¹ *
      G.1.integral ε τ R D g fun z => H (G.1.marks ε τ u w z)

/-- The records of a tuple without the phase points at the observation times. -/
def forgetPoints {r m : ℕ} (q : Fin r → (Fin m → Phase) × ℝ × ℝ) : Fin r → ℝ × ℝ := fun j => (q j).2

/-- **First half of Lemma 2.2: the marked expansion.** The variation of the marked cumulant is at most a sum over
retained diagrams of bounded complexity, up to an arbitrary power of `ε`. The constants depend on neither the
interval `(u, w]` nor the observation times. `b` and `B` do not depend on `Γ`, `L`. -/
def MarkedExpansion (T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) : Prop :=
  ∃ b B : ℝ, 0 < b ∧ ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
    ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∀ (m : ℕ) (P : ℝ), ∃ K q : ℕ, ∀ D : ℕ, ∃ C R ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      ∃ g : Fin L → Phase → ℝ≥0∞, IsBirthFamily b B g ∧
        ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ T → ∀ obs : Fin m → ℝ, (∀ k, obs k ∈ Icc 0 T) →
          ∀ H : (Fin r → ℝ × ℝ) → ℝ≥0∞, Measurable H → (∀ y, H y ≤ 1) →
            ∫⁻ y, H (forgetPoints y)
                ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤
              ENNReal.ofReal C * diagramSum L r K q D ε (T / L) R u w g H + ENNReal.ofReal (C * ε ^ P)

/-- The weight `W_d = ∏_j (1 + V_j)^d` as a function of the records of the roots. -/
noncomputable def rootWeight (d : ℝ) {r : ℕ} (y : Fin r → ℝ × ℝ) : ℝ≥0∞ := ∏ j, ENNReal.ofReal ((1 + (y j).1) ^ d)

end HardSphereFluctuations.Proofs.Kinetic
