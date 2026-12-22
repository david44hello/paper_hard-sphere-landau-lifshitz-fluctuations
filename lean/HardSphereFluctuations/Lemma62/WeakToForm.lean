-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MovingTests
import HardSphereFluctuations.Lemma62.AdjointQProjection_Pair
import HardSphereFluctuations.Lemma62.WeakToForm.Core
import HardSphereFluctuations.Lemma62.WeakToForm.Curve
import HardSphereFluctuations.Lemma62.WeakToForm.Extension
import HardSphereFluctuations.Lemma62.WeakToForm.Sobolev
import HardSphereFluctuations.Lemma62.WeakToForm.Source

@[expose] public section

/-!
# Energy solutions are curve solutions

This is the direction used for uniqueness: an energy solution, given as a function with the
distributional equation, satisfies both weak equations in the weighted spaces.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance HardSphereFluctuations.Lemma62.CompletedTools

open WeakToFormAux

/-- An energy solution is a continuous curve in `X` with square integrable dissipation. -/
theorem exists_curve_of_solution {κ t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    {F R h : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ} (hh : IsEnergySolution κ t δ F f R h) :
    ∃ (hM : ℝ → HM1) (hq : ℝ → Hvarpi) (dM : ℝ → VM1) (dq : ℝ → Vvarpi),
      RepresentsCurve t δ h hM hq dM dq ∧ ContinuousOn hM (Set.Icc (0 : ℝ) t) ∧
      ContinuousOn hq (Set.Icc (0 : ℝ) t) ∧ MemLp dM 2 (timeVol t) ∧ MemLp dq 2 (timeVol t) := by
  obtain ⟨hM, hq, H⟩ := exists_classes hδ hh
  obtain ⟨hcM, hcq⟩ := classes_continuous hδ hh H
  obtain ⟨dM, hdM, hrM⟩ := exists_dissM hh
  obtain ⟨dq, hdq, hrq⟩ := exists_dissq hδ hh
  exact ⟨hM, hq, dM, dq, ⟨fun τ hτ => (H τ hτ).1, fun τ hτ => (H τ hτ).2, hrM, hrq⟩, hcM, hcq,
    hdM, hdq⟩

/-- The equation in `H_M^1`. -/
theorem weakM_of_solution {T G C_F κ t δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (ht : 0 < t) (htT : t ≤ T)
    {F g : ℝ → Vec3 → Vec3 → ℝ} (hBG : Assembly.IsTheorem41Background T G C_F κ F g)
    (hG0 : ∀ τ, GB G (g (clampT t (t - τ)))) (hGj : ∀ τ j, GB G (gradX (g (clampT t (t - τ))) j))
    {d : AdjointDataSpace κ t δ} {f : Vec3 → Vec3 → ℝ} {R h : ℝ → Vec3 → Vec3 → ℝ}
    {hM : ℝ → HM1} {hq : ℝ → Hvarpi} {dM : ℝ → VM1} {dq : ℝ → Vvarpi}
    (hR : IsMeasurableOn t R) (hcost : adjointSourceCost κ t R < ⊤) (hd : RepresentsData f R d)
    (hh : IsEnergySolution κ t δ F f R h) (hr : RepresentsCurve t δ h hM hq dM dq)
    (hcM : ContinuousOn hM (Set.Icc (0 : ℝ) t)) (hdM : MemLp dM 2 (timeVol t))
    (w : VM1) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) :
    inner ℝ (sh1L continuous_unitMaxwellian (τ₂ / κ) (hM τ₂)) (ι_M w) -
      inner ℝ (sh1L continuous_unitMaxwellian (τ₁ / κ) (hM τ₁)) (ι_M w) +
      ∫ r in Set.Icc τ₁ τ₂, form0 collW_M κ (hG0 r) (hGj r) (dM r)
        (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) =
      ∫ r in Set.Icc τ₁ τ₂,
        (inner ℝ ((dataPR d : ℝ → HM1) r) (sh1L continuous_unitMaxwellian (-r / κ) (ι_M w)) +
          κ⁻¹ * dualPairVM1 ((dataQM d : ℝ → VMDual1) r)
            (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w)) := by
  have hgc := hBG.2.2.2.1
  have hgC := hBG.2.2.2.2.1
  have hgj := hBG.2.2.2.2.2.1
  have hm := measurable_clamped t hgc
  have hmj := fun j => measurable_clamped (g := fun s => gradX (g s) j) t (hgj j)
  have hcκ : Continuous fun r : ℝ => r / κ := by fun_prop
  have hu := QProjection.memLp_sh1L continuous_freq_mul_unitMaxwellian hcκ hdM
  have hξ := QProjection.memLp_sh1L continuous_unitMaxwellian_div_freq hcκ (srcS_memLp d)
  have hu0 := (c0 continuous_freq_mul_unitMaxwellian).comp_memLp' hu
  have hξ0 := (c0 continuous_unitMaxwellian_div_freq).comp_memLp' hξ
  have e0 := zero_all hG0 hκ hm hu0 hξ0 _ _ h1 h2 fun ψ _ =>
    core_equation hκ hδ ht htT hBG hG0 hR hcost hh hr.repM hr.repdM (srcS_rep hκ hd) hm hu0 hξ0 ψ
      h1 h12 h2
  have e1 := sobolev_all hG0 hGj hκ hm hmj (fun r => hgC _) hu hξ _ _ h1 h2 e0 w
  have e2 : ∀ r : ℝ, aW collW_M κ (hG0 r) (hGj r) (-r / κ)
      (sh1L continuous_freq_mul_unitMaxwellian (r / κ) (dM r)) w =
      form0 collW_M κ (hG0 r) (hGj r) (dM r) (sh1L continuous_freq_mul_unitMaxwellian (-r / κ) w) :=
    fun r => by rw [aW_apply, neg_div, sh1L_neg_cancel]
  simp only [e2, srcS_pair, ← neg_div] at e1
  exact e1

end HardSphereFluctuations.Lemma62.FunctionSolutions
