-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.WeakToForm.Extension

@[expose] public section

/-!
# The equation in `H_M^1` from the equation of order zero
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.QProjection HardSphereFluctuations.Lemma62.CompletedTools

section extension
variable {G κ t : ℝ} {γ : ℝ → Vec3 → Vec3 → ℝ} (hG0 : ∀ r, GB G (γ r))
  (hGj : ∀ r j, GB G (gradX (γ r) j))

/-- The equation in `H_M^1` for all tests in `V_M^1`. -/
theorem sobolev_all (hκ : 0 < κ) (hm : Measurable fun q : ℝ × (Vec3 × Vec3) => γ q.1 q.2.1 q.2.2)
    (hmj : ∀ j, Measurable fun q : ℝ × (Vec3 × Vec3) => gradX (γ q.1) j q.2.1 q.2.2)
    (hgC : ∀ r v, ContDiff ℝ 1 (fun x : Vec3 => γ r x v))
    {u : ℝ → VM1} (hu : MemLp u 2 (timeVol t)) {ξ : ℝ → VMDual1} (hξ : MemLp ξ 2 (timeVol t))
    (y₁ y₂ : HM1) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h2 : τ₂ ≤ t)
    (hzero : ∀ w : V0, inner ℝ (c0 continuous_unitMaxwellian y₂) (ιV w) -
      inner ℝ (c0 continuous_unitMaxwellian y₁) (ιV w) +
      ∫ r in Set.Icc τ₁ τ₂, a00 κ (hG0 r) (-r / κ) (c0 continuous_freq_mul_unitMaxwellian (u r)) w =
      ∫ r in Set.Icc τ₁ τ₂, pair0 (c0 continuous_unitMaxwellian_div_freq (ξ r)) w) (w : VM1) :
    inner ℝ y₂ (ι_M w) - inner ℝ y₁ (ι_M w) +
      ∫ r in Set.Icc τ₁ τ₂, aW collW_M κ (hG0 r) (hGj r) (-r / κ) (u r) w =
      ∫ r in Set.Icc τ₁ τ₂, dualPairVM1 (ξ r) w := by
  have hsc := secondCountable_VM1
  have e1 := weak_of_total (E := VM1) (H := HM1) (D := VMDual1) ι_M coreSet1 coreSet1_total (t := t)
    (M := Mk G κ)
  have e2 := e1 (fun r => aW collW_M κ (hG0 r) (hGj r) (-r / κ))
  have e3 := e2 (aW_measurable hG0 hGj hm hmj) (Mk_parts (hG0 0).nn hκ).2.2
    (fun r => aW_bdd collW_M hκ (hG0 r) (hGj r) (-r / κ))
  have e4 := e3 dualPairVM1 hξ hu y₁ y₂ h1 h2
  refine e4 ?_ w
  rintro _ ⟨f, hf, rfl⟩
  simp only [inner_ι_sE _ f hf, aW_sE κ _ _ (hgC _) _ _ f hf, dualPairVM1_sE _ f hf]
  exact hzero _

end extension

end HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormAux
