-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MildEstimates.Collision
import Mathlib.Tactic

@[expose] public section

/-!
# One collision keeps Gaussian growth
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62

/-- The background at one time: continuous together with its gradient in `x`, both at most
`A √M(v)`. -/
structure BackgroundAt (A : ℝ) (F : Vec3 → Vec3 → ℝ) : Prop where
  hA : 0 ≤ A
  cont : Continuous (Function.uncurry F)
  contDiff : ∀ v, ContDiff ℝ 1 fun x : Vec3 => F x v
  cont_grad : ∀ j, Continuous (Function.uncurry (gradX F j))
  bound : ∀ x v, |F x v| ≤ A * halfMaxwellian v
  bound_grad : ∀ j x v, |gradX F j x v| ≤ A * halfMaxwellian v

section Hyp

variable {A b B : ℝ} {F h : Vec3 → Vec3 → ℝ}

lemma colHyp_base (hF : BackgroundAt A F) (hb : 0 ≤ b) (hb8 : b ≤ 1 / 8)
    (hh : HasGaussianGrowth b B h) : ColHyp A b B F h :=
  ⟨hF.hA, hb, hb8, growth_nonneg hh, hF.cont, hh.continuous, hF.bound, hh.bound⟩

lemma colHyp_gradF (hF : BackgroundAt A F) (hb : 0 ≤ b) (hb8 : b ≤ 1 / 8)
    (hh : HasGaussianGrowth b B h) (j : Fin 3) : ColHyp A b B (gradX F j) h :=
  ⟨hF.hA, hb, hb8, growth_nonneg hh, hF.cont_grad j, hh.continuous, hF.bound_grad j, hh.bound⟩

lemma colHyp_gradh (hF : BackgroundAt A F) (hb : 0 ≤ b) (hb8 : b ≤ 1 / 8)
    (hh : HasGaussianGrowth b B h) (j : Fin 3) : ColHyp A b B F (gradX h j) :=
  ⟨hF.hA, hb, hb8, growth_nonneg hh, hF.cont, hh.continuous_grad j, hF.bound, hh.bound_grad j⟩

lemma gradX_collision_of_growth (hF : BackgroundAt A F) (hb : 0 ≤ b) (hb8 : b ≤ 1 / 8)
    (hh : HasGaussianGrowth b B h) (j : Fin 3) (x v : Vec3) :
    gradX (adjointCollision F h) j x v =
      adjointCollision (gradX F j) h x v + adjointCollision F (gradX h j) x v :=
  gradX_adjointCollision (colHyp_base hF hb hb8 hh) hF.contDiff hh.contDiff
    (colHyp_gradF hF hb hb8 hh) (colHyp_gradh hF hb hb8 hh) j x v

end Hyp

/-- The numerical constant in the pointwise bound of one collision. -/
noncomputable def pointConst : ℝ := 8 * Real.pi * ∫ w, speedGauss w

lemma pointConst_nonneg : 0 ≤ pointConst :=
  mul_nonneg (by have := Real.pi_pos; positivity) (integral_nonneg speedGauss_nonneg)

lemma abs_collision_le_growth {A b B Δ : ℝ} {F h : Vec3 → Vec3 → ℝ} (hΔ : 0 < Δ)
    (H : ColHyp A b B F h) (x v : Vec3) :
    |adjointCollision F h x v| ≤
      pointConst * A * (1 + (Real.sqrt Δ)⁻¹) * B * Real.exp ((b + Δ) * normSq3 v) := by
  have hA := H.hA
  have hB := H.hM
  have hP := pointConst_nonneg
  refine (abs_adjointCollision_le H x v).trans ?_
  calc colN A b B v * ∫ w, speedGauss w
      = pointConst * A * B * Real.exp (b * normSq3 v) * (1 + norm3 v) := by
        unfold colN pointConst
        ring
    _ ≤ pointConst * A * B * Real.exp (b * normSq3 v) *
        ((1 + (Real.sqrt Δ)⁻¹) * Real.exp (Δ * normSq3 v)) :=
        mul_le_mul_of_nonneg_left (one_add_nrm_le hΔ v) (by positivity)
    _ = _ := by
        rw [add_mul b Δ, Real.exp_add]
        ring

lemma rpow_two_mul_le {Δ : ℝ} (hΔ : 0 < Δ) : (2 * Δ) ^ (-(1 : ℝ) / 2) ≤ (Real.sqrt Δ)⁻¹ := by
  rw [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  exact inv_anti₀ (Real.sqrt_pos.mpr hΔ) (Real.sqrt_le_sqrt (by linarith))

/-- One collision keeps the class of functions with Gaussian growth. -/
theorem exists_collision_growth :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (b Δ A B : ℝ), 0 ≤ b → 0 < Δ → b + Δ < 1 / 8 →
      ∀ F h : Vec3 → Vec3 → ℝ, BackgroundAt A F → HasGaussianGrowth b B h →
        HasGaussianGrowth (b + Δ) (C₀ * A * (1 + (Real.sqrt Δ)⁻¹) * B) (adjointCollision F h) := by
  obtain ⟨C, hC, hstep⟩ := MildSeries.spatial_collision_step_H1x_gaussian_bound
  have hP := pointConst_nonneg
  refine ⟨C + 2 * pointConst, by positivity, fun b Δ A B hb hΔ hbΔ F h hF hh => ?_⟩
  have hb8 : b ≤ 1 / 8 := by linarith
  have hA := hF.hA
  have hB := growth_nonneg hh
  have hD : 0 ≤ (Real.sqrt Δ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have H0 := colHyp_base hF hb hb8 hh
  have H1 := colHyp_gradF hF hb hb8 hh
  have H2 := colHyp_gradh hF hb hb8 hh
  have hgrad := gradX_collision_of_growth hF hb hb8 hh
  have hABD : 0 ≤ A * (1 + (Real.sqrt Δ)⁻¹) * B := by positivity
  have hle : ∀ (c : ℝ) (v : Vec3), c ≤ C + 2 * pointConst →
      c * A * (1 + (Real.sqrt Δ)⁻¹) * B * Real.exp ((b + Δ) * normSq3 v) ≤
        (C + 2 * pointConst) * A * (1 + (Real.sqrt Δ)⁻¹) * B *
          Real.exp ((b + Δ) * normSq3 v) := fun c v hc => by
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right hc hABD]
  have hcG : ∀ j, Continuous (Function.uncurry (gradX (adjointCollision F h) j)) := fun j => by
    have h1 : Function.uncurry (gradX (adjointCollision F h) j) = fun q : Vec3 × Vec3 =>
        Function.uncurry (adjointCollision (gradX F j) h) q +
          Function.uncurry (adjointCollision F (gradX h j)) q := funext fun q => hgrad j q.1 q.2
    rw [h1]
    exact (continuous_adjointCollision (H1 j)).add (continuous_adjointCollision (H2 j))
  have hsqrt : ∀ v : Vec3, Real.sqrt (MildSeries.spatialH1NormSqAt h v) ≤
      B * Real.exp (b * normSq3 v) := fun v =>
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hB (Real.exp_pos _).le, hh.bound_sq v⟩
  have hL2 := hstep b Δ A B hb hΔ hbΔ hA hB F h hF.cont.measurable hh.continuous.measurable
    (fun j => ⟨(hF.cont_grad j).measurable, (hh.continuous_grad j).measurable⟩) hF.bound
    hF.bound_grad hgrad (fun v => ⟨hh.integrable_sq v, fun j => hh.integrable_sq_grad j v⟩) hsqrt
  refine ⟨continuous_adjointCollision H0, fun v => ?_, hcG, fun x v => ?_, fun j x v => ?_,
    fun v => (hL2 v).1, fun j v => (hL2 v).2.1 j, fun v => ?_⟩
  · exact contDiff_of_hasFDerivAt (hasFDerivAt_adjointCollision H0 hF.contDiff hh.contDiff H1 H2 v)
      fun j => ((continuous_adjointCollision (H1 j)).add (continuous_adjointCollision (H2 j))).comp
        (continuous_id.prodMk continuous_const)
  · exact (abs_collision_le_growth hΔ H0 x v).trans (hle _ v (by linarith))
  · rw [hgrad]
    have h1 := abs_collision_le_growth hΔ (H1 j) x v
    have h2 := abs_collision_le_growth hΔ (H2 j) x v
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * pointConst * A * (1 + (Real.sqrt Δ)⁻¹) * B * Real.exp ((b + Δ) * normSq3 v) := by
          linarith
      _ ≤ _ := hle _ v (by linarith)
  · have h1 := (hL2 v).2.2
    have h2 : C * A * (1 + (2 * Δ) ^ (-(1 : ℝ) / 2)) * B * Real.exp ((b + Δ) * normSq3 v) ≤
        (C + 2 * pointConst) * A * (1 + (Real.sqrt Δ)⁻¹) * B * Real.exp ((b + Δ) * normSq3 v) := by
      refine le_trans ?_ (hle C v (by linarith))
      have h3 := rpow_two_mul_le hΔ
      have hE := (Real.exp_pos ((b + Δ) * normSq3 v)).le
      gcongr
    exact (Real.sqrt_le_iff.mp (h1.trans h2)).2

end HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
