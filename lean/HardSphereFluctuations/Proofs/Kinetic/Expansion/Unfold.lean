-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Majorant
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Unfold.Top

@[expose] public section

/-!
# The majorant as a sum over diagrams

The nested sums and integrals of the majorant are one sum over diagrams with initial blocks. No labels have to be
distributed: the fresh labels of slab `i` are the lines of the diagram whose last slab is `i`, with the factor
`μ^j / j!`. A label that is independent at the interface `i` is a line that starts there. This part contains neither the
dynamics nor null sets.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- **Unfolding.** At the last interface, with records on all `r` roots and one component. -/
theorem majorant_le_blockSum {ε T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L : ℕ} {g : ℕ → Phase → ℝ}
    {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} (hD : IsExpansionData ε T f₀ Γ L g c) {r : ℕ} (hr : 1 ≤ r)
    (hrA : 2 * r ≤ ⌈|Real.log ε|⌉₊) {u w : ℝ} (huw : u ≤ w) {H : (Fin r → ℝ × ℝ) → ℝ≥0∞} (hH : Measurable H) :
    majorant ε T Γ L u w g c L (Fin r) (fun _ => true) ⊤ (fun X => H fun a => (X a).2) ≤
      blockSum ε T Γ L r g c u w H := by
  have hcap : Nat.card (Fin r) + r ≤ rootCap ε L L := by
    simp only [rootCap, Nat.sub_self, pow_zero, pow_one, Nat.card_fin]
    omega
  have hψ : Measurable fun X : Fin r → Phase × ℝ × ℝ => H fun a => (X a).2 :=
    hH.comp (measurable_pi_iff.2 fun a => (measurable_pi_apply a).snd)
  exact (UnfoldAux.stepBound hD hr le_rfl (Fin r) (fun _ => true) ⊤ hcap _ hψ).trans
    (UnfoldAux.chronSum_le_blockSum hD.slabs_pos T u w g c H)

end HardSphereFluctuations.Proofs.Kinetic
