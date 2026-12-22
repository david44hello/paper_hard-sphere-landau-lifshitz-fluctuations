-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
public import HardSphereFluctuations.Defs.FluctuatingFluid
public import HardSphereFluctuations.Defs.RestFluid
import HardSphereFluctuations.Proofs.BulkField.Covariance
import HardSphereFluctuations.Proofs.BulkField.Growth.Variance
import HardSphereFluctuations.Proofs.Fluctuation.FluidRest

@[expose] public section

/-!
# The thermal variance at equilibrium

For `u = 0` and `θ = 0` the covariance is the one of Theorem 7.1 for the gradient `0`. The backward velocity test is zero and
the backward temperature test is `e^{D (t - s) Δ} φ`. The initial term and the noise term of the covariance add up to
`(1/c) ∫ φ²`, and `1/c = 2/5`.
-/

namespace HardSphereFluctuations.Proofs.FluidLimit

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

namespace EquilibriumAux

/-! ### The zero fields are a strong solution -/

lemma hs_eval_zero (n : ℕ) (x : Vec3) : (0 : Hs n).eval x = 0 := by
  have h : (0 : Hs n).symbol =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 (volume : Measure Vec3)
  have h1 : (∫ k : Vec3, Complex.exp (Complex.I * (dot3 k x : ℂ)) *
      (((1 + normSq3 k) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * (0 : Hs n).symbol k) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with k hk
    rw [hk, Pi.zero_apply, mul_zero]
  rw [Hs.eval, h1, Complex.zero_re, mul_zero]

lemma isSobolevCurve_zero (T : ℝ) : IsSobolevCurve T (fun _ _ => 0) := fun n =>
  ⟨fun _ => 0, contDiffOn_const, fun _ _ x => hs_eval_zero n x⟩

lemma gradScalar3D_zero (x : Vec3) (i : Fin 3) : gradScalar3D (fun _ => (0 : ℝ)) x i = 0 := by
  simp [gradScalar3D]

lemma laplacian3D_zero (x : Vec3) : laplacian3D (fun _ => (0 : ℝ)) x = 0 := by
  simp [laplacian3D, gradScalar3D_zero]

lemma isStrongFluidSolution_zero (ν D T : ℝ) :
    IsStrongFluidSolution ν D T (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  smooth_velocity := contDiff_const
  compact_velocity := HasCompactSupport.zero
  smooth_temperature := contDiff_const
  compact_temperature := HasCompactSupport.zero
  sobolev_velocity := fun _ => isSobolevCurve_zero T
  sobolev_temperature := isSobolevCurve_zero T
  sobolev_pressure := isSobolevCurve_zero T
  divergence_free := fun _ _ x => Finset.sum_eq_zero fun i _ => gradScalar3D_zero x i
  momentum := fun t _ x i => by
    have h : ν * laplacian3D (fun _ : Vec3 => (0 : ℝ)) x -
        dot3 (0 : Vec3) (gradScalar3D (fun _ => (0 : ℝ)) x) - gradScalar3D (fun _ => (0 : ℝ)) x i = 0 := by
      simp [laplacian3D_zero, gradScalar3D_zero, dot3]
    exact (hasDerivWithinAt_const t _ (0 : ℝ)).congr_deriv h.symm
  heat := fun t _ x => by
    have h : D * laplacian3D (fun _ : Vec3 => (0 : ℝ)) x -
        dot3 (0 : Vec3) (gradScalar3D (fun _ => (0 : ℝ)) x) = 0 := by
      simp [laplacian3D_zero, dot3]
    exact (hasDerivWithinAt_const t _ (0 : ℝ)).congr_deriv h.symm

/-! ### The background of Section 7 for the initial temperature zero -/

lemma restTemperature_zero (D : ℝ) : restTemperature D (fun _ => 0) 1 = fun _ _ => 0 := by
  funext s x
  unfold restTemperature heatEvol
  split_ifs <;> simp [heatConv3D]

private lemma restGrad_zero (D : ℝ) : BulkField.restGrad D (fun _ => 0) 1 = fun _ _ => 0 := by
  have h : gradScalar3D (fun _ : Vec3 => (0 : ℝ)) = fun _ => 0 := by
    funext x i
    exact gradScalar3D_zero x i
  funext s x i
  rw [BulkField.restGrad, h, heatEvolvedGradAt]
  split_ifs <;> simp

/-- At equilibrium the covariance of Section 7 is the one of Theorem 7.1 for the gradient `0`. -/
lemma restFluidCov_zero {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) {p q : ℝ × FluidTest} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    restFluidCov D ν (fun _ _ => 0) p q = transientCov D ν 0 p q := by
  have hb : IsSmoothScalar3D (fun _ => 0) := contDiff_const
  have h := BulkField.fluidG_restGrad_inner hD hν hb HasCompactSupport.zero one_pos hp hq
  rw [restGrad_zero, restTemperature_zero] at h
  exact h.symm.trans (BulkField.fluidG_const_inner hD hν 0 hp hq)

/-- The covariance of the limit field at equilibrium. -/
lemma fluidCov_zero {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) {p q : ℝ × FluidTest} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    fluidCov ν D (fun _ _ => 0) (fun _ _ => 0) p q = transientCov D ν 0 p q :=
  (Fluctuation.fluidCov_rest_proof hν hD (isStrongFluidSolution_zero ν D (max p.1 q.1)) ⟨hp, le_max_left _ _⟩
    ⟨hq, le_max_right _ _⟩).trans (restFluidCov_zero hν hD hp hq)

/-- The variance `(1/c) (2π)⁻³ ∫ |φ̂|²` in `x`. -/
lemma eqVarianceFourier_schwartz (φ : SchwartzMap Vec3 ℝ) :
    eqVarianceFourier (fun k => ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) = 2 / 5 * ∫ x : Vec3, φ x ^ 2 := by
  have h := BulkField.FeatureAux.ft_plancherel (f := fun x => φ x) φ.integrable (φ.memLp 2)
  rw [eqVarianceFourier, integral3D, mul_assoc, h, thermalHeatCapacity]
  norm_num

end EquilibriumAux

open EquilibriumAux in
/-- The variance `(2/5) ∫ φ²` of the limit temperature at equilibrium. -/
theorem equilibrium_thermal_variance_proof {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) {t : ℝ} (ht : 0 ≤ t)
    (φ : SchwartzMap Vec3 ℝ) :
    fluidCov ν D (fun _ _ => 0) (fun _ _ => 0) (t, FluidTest.ofTemp φ) (t, FluidTest.ofTemp φ) =
      2 / 5 * ∫ x : Vec3, φ x ^ 2 := by
  rw [fluidCov_zero hν hD ht ht, BulkField.Growth.transientCov_ofTemp, BulkField.FeatureAux.excessCrossCov_zero_grad,
    add_zero, BulkField.Growth.testPairHat_self, BulkField.Growth.eqCrossCovFourier_diag, eqVarianceFourier_schwartz]

end HardSphereFluctuations.Proofs.FluidLimit
