-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Covariance.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The covariance of the Gaussian solution by the fluctuation-dissipation identity

The integrands of the initial and of the noise covariance are those of the abstract identity `fdt_real`
for two sources: the transverse source with the rate `ν |k|²` and the temperature test with the rate
`D |k|²`.
-/

namespace HardSphereFluctuations.Proofs.BulkField.Cov

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology Set

section Integrands

variable {D ν : ℝ} {b : Vec3 → ℝ} {R : ℝ}

/-- The velocity part of the initial covariance. -/
noncomputable def initVel (D ν : ℝ) (b : Vec3 → ℝ) (R : ℝ) (p q : ℝ × FluidTest) : Vec3 → ℝ :=
  initR (rate ν) (timeMeas p.1) (timeMeas q.1) (srcHat D (restGrad D b R) p.1 p.2)
    (srcHat D (restGrad D b R) q.1 q.2)

/-- The velocity part of the noise covariance. -/
noncomputable def noiseVel (D ν : ℝ) (b : Vec3 → ℝ) (R : ℝ) (p q : ℝ × FluidTest) : ℝ × Vec3 → ℝ :=
  noiseR (rate ν) (timeMeas p.1) (timeMeas q.1) (srcHat D (restGrad D b R) p.1 p.2)
    (srcHat D (restGrad D b R) q.1 q.2)

/-- The temperature part of the initial covariance, without the factor `1 / c`. -/
noncomputable def initTemperature (D : ℝ) (p q : ℝ × FluidTest) : Vec3 → ℝ :=
  initR (rate D) (Measure.dirac p.1) (Measure.dirac q.1) (tempHat p.2.φ) (tempHat q.2.φ)

/-- The temperature part of the noise covariance, without the factor `1 / c`. -/
noncomputable def noiseTemperature (D : ℝ) (p q : ℝ × FluidTest) : ℝ × Vec3 → ℝ :=
  noiseR (rate D) (Measure.dirac p.1) (Measure.dirac q.1) (tempHat p.2.φ) (tempHat q.2.φ)

/-- The wave vectors at which the source is integrable in time. -/
lemma ae_good (hD : 0 < D) (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) (hR : 0 < R)
    {p : ℝ × FluidTest} (hp : 0 ≤ p.1) : ∀ᵐ k : Vec3, ∀ i : Fin 3,
      Integrable (fun r => srcHat D (restGrad D b R) p.1 p.2 i (r, k)) (timeMeas p.1) :=
  ae_all_iff.mpr fun i => memLp_ae_integrable (srcHat_measurable D b R p.1 p.2 i)
    (srcHat_memLp hD hb hbc hR hp p.2 i)

lemma restInitialIntegrand_ae (hD : 0 < D) (hν : 0 < ν) (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) (hR : 0 < R) {p q : ℝ × FluidTest} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    restInitialIntegrand D ν (restTemperature D b R) p q =ᵐ[volume]
      fun k => initVel D ν b R p q k + (1 / thermalHeatCapacity) * initTemperature D p q k := by
  filter_upwards [ae_ne_zero, ae_good hD hb hbc hR hp, ae_good hD hb hbc hR hq] with k hk h1 h2
  have hu := fun i => backwardVelHat_eq_bwd hD hν hb hbc hR p.2 hk i (h1 i) le_rfl hp
  have hv := fun i => backwardVelHat_eq_bwd hD hν hb hbc hR q.2 hk i (h2 i) le_rfl hq
  have hT : fourierTransform3D (backwardTemp D p.1 p.2.φ 0) k =
      bwd (rate D) (Measure.dirac p.1) (tempHat p.2.φ ()) 0 k :=
    backwardTemp_eq_bwd hD p.2.temp hp k ()
  have hT' : fourierTransform3D (backwardTemp D q.1 q.2.φ 0) k =
      bwd (rate D) (Measure.dirac q.1) (tempHat q.2.φ ()) 0 k :=
    backwardTemp_eq_bwd hD q.2.temp hq k ()
  unfold restInitialIntegrand initVel initTemperature initR
  simp_rw [hu, hv]
  rw [hT, hT']
  simp only [Finset.univ_unique, Finset.sum_singleton]

lemma restNoiseIntegrand_ae (hD : 0 < D) (hν : 0 < ν) (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) (hR : 0 < R) {p q : ℝ × FluidTest} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    ∀ᵐ k : Vec3, ∀ s ∈ Ioo 0 (min p.1 q.1),
      restNoiseIntegrand D ν (restTemperature D b R) p q s k =
        noiseVel D ν b R p q (s, k) + (1 / thermalHeatCapacity) * noiseTemperature D p q (s, k) := by
  filter_upwards [ae_ne_zero, ae_good hD hb hbc hR hp, ae_good hD hb hbc hR hq] with k hk h1 h2
  intro s hs
  have hsp : s ≤ p.1 := hs.2.le.trans (min_le_left _ _)
  have hsq : s ≤ q.1 := hs.2.le.trans (min_le_right _ _)
  have hu := fun i => backwardVelHat_eq_bwd hD hν hb hbc hR p.2 hk i (h1 i) hs.1.le hsp
  have hv := fun i => backwardVelHat_eq_bwd hD hν hb hbc hR q.2 hk i (h2 i) hs.1.le hsq
  have hT : fourierTransform3D (backwardTemp D p.1 p.2.φ s) k =
      bwd (rate D) (Measure.dirac p.1) (tempHat p.2.φ ()) s k :=
    backwardTemp_eq_bwd hD p.2.temp hsp k ()
  have hT' : fourierTransform3D (backwardTemp D q.1 q.2.φ s) k =
      bwd (rate D) (Measure.dirac q.1) (tempHat q.2.φ ()) s k :=
    backwardTemp_eq_bwd hD q.2.temp hsq k ()
  unfold restNoiseIntegrand noiseVel noiseTemperature noiseR
  simp_rw [hu, hv]
  rw [hT, hT', stress_contraction ν k _ _ (dot_bwd hν hk h1 s), heatFlux_contraction,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [mul_assoc (1 / thermalHeatCapacity)]

/-! ### Integrability -/

lemma initVel_integrable (hD : 0 < D) (hν : 0 < ν) (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) (hR : 0 < R) {p q : ℝ × FluidTest} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    Integrable (initVel D ν b R p q) :=
  initR_integrable (rate_measurable ν) (rate_nonneg hν) (srcHat_memLp hD hb hbc hR hp p.2)
    (srcHat_memLp hD hb hbc hR hq q.2)

lemma initTemperature_integrable (hD : 0 < D) (p q : ℝ × FluidTest) :
    Integrable (initTemperature D p q) :=
  initR_integrable (rate_measurable D) (rate_nonneg hD) (tempHat_memLp p.2.temp p.1)
    (tempHat_memLp q.2.temp q.1)

lemma noiseVel_integrable (hD : 0 < D) (hν : 0 < ν) (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) (hR : 0 < R) {p q : ℝ × FluidTest} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    Integrable (noiseVel D ν b R p q)
      ((volume.restrict (Ioo 0 (min p.1 q.1))).prod (volume : Measure Vec3)) :=
  noiseR_integrable (rate_measurable ν) (rate_nonneg hν) (srcHat_memLp hD hb hbc hR hp p.2)
    (srcHat_memLp hD hb hbc hR hq q.2) (timeMeas_ae hp) (timeMeas_ae hq)

lemma noiseTemperature_integrable (hD : 0 < D) {p q : ℝ × FluidTest} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    Integrable (noiseTemperature D p q)
      ((volume.restrict (Ioo 0 (min p.1 q.1))).prod (volume : Measure Vec3)) :=
  noiseR_integrable (rate_measurable D) (rate_nonneg hD) (tempHat_memLp p.2.temp p.1)
    (tempHat_memLp q.2.temp q.1) (dirac_ae hp) (dirac_ae hq)

/-- The noise covariance density on the time interval. -/
lemma restNoiseDensity_eq (hD : 0 < D) (hν : 0 < ν) (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) (hR : 0 < R) {p q : ℝ × FluidTest} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1)
    {s : ℝ} (hs : s ∈ Ioo 0 (min p.1 q.1)) :
    restNoiseDensity D ν (restTemperature D b R) p q s = (2 * Real.pi) ^ (-(3 : ℝ)) *
      ∫ k : Vec3, (noiseVel D ν b R p q (s, k) +
        (1 / thermalHeatCapacity) * noiseTemperature D p q (s, k)) := by
  unfold restNoiseDensity
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [restNoiseIntegrand_ae hD hν hb hbc hR hp hq] with k hk using hk s hs

theorem rest_fluid_cov_integrable' (hD : 0 < D) (hν : 0 < ν)
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) (hR : 0 < R) {p q : ℝ × FluidTest}
    (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    Integrable (restInitialIntegrand D ν (restTemperature D b R) p q) ∧
    (∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) (min p.1 q.1))),
      Integrable (restNoiseIntegrand D ν (restTemperature D b R) p q s)) ∧
    IntegrableOn (restNoiseDensity D ν (restTemperature D b R) p q)
      (Ioo (0 : ℝ) (min p.1 q.1)) := by
  have hN := (noiseVel_integrable hD hν hb hbc hR hp hq).add
    ((noiseTemperature_integrable hD hp hq).const_mul (1 / thermalHeatCapacity))
  refine ⟨?_, ?_, ?_⟩
  · exact ((initVel_integrable hD hν hb hbc hR hp hq).add
      ((initTemperature_integrable hD p q).const_mul _)).congr
      (restInitialIntegrand_ae hD hν hb hbc hR hp hq).symm
  · filter_upwards [hN.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with s h1 hs
    refine h1.congr ?_
    filter_upwards [restNoiseIntegrand_ae hD hν hb hbc hR hp hq] with k hk using (hk s hs).symm
  · refine (hN.integral_prod_left.const_mul ((2 * Real.pi) ^ (-(3 : ℝ)))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (restNoiseDensity_eq hD hν hb hbc hR hp hq hs).symm

/-! ### The value of the covariance -/

/-- The temperature part of the stationary integrand. -/
lemma statR_temperature (p q : ℝ × FluidTest) :
    ∫ x, (∫ k : Vec3, statR (rate D) (tempHat p.2.φ) (tempHat q.2.φ) (x, k))
        ∂((Measure.dirac p.1).prod (Measure.dirac q.1)) =
      ∫ k : Vec3, testPairHat p.2.φ q.2.φ k * Real.exp (-(D * normSq3 k * |p.1 - q.1|)) := by
  rw [Measure.dirac_prod_dirac, integral_dirac]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  simp only [statR, Finset.univ_unique, Finset.sum_singleton]
  rfl

theorem restFluidCov_eq (hD : 0 < D) (hν : 0 < ν)
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) (hR : 0 < R) {p q : ℝ × FluidTest}
    (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    restFluidCov D ν (restTemperature D b R) p q = (2 * Real.pi) ^ (-(3 : ℝ)) *
      ((∫ x, (∫ k : Vec3, statR (rate ν) (srcHat D (restGrad D b R) p.1 p.2)
          (srcHat D (restGrad D b R) q.1 q.2) (x, k)) ∂((timeMeas p.1).prod (timeMeas q.1))) +
        (1 / thermalHeatCapacity) * ∫ k : Vec3, testPairHat p.2.φ q.2.φ k *
          Real.exp (-(D * normSq3 k * |p.1 - q.1|))) := by
  have hIv := initVel_integrable (R := R) hD hν hb hbc hR hp hq
  have hIt := (initTemperature_integrable hD p q).const_mul (1 / thermalHeatCapacity)
  have hNv := noiseVel_integrable (R := R) hD hν hb hbc hR hp hq
  have hNt := (noiseTemperature_integrable hD hp hq).const_mul (1 / thermalHeatCapacity)
  have hinit : restInitialCov D ν (restTemperature D b R) p q = (2 * Real.pi) ^ (-(3 : ℝ)) *
      ((∫ k, initVel D ν b R p q k) +
        (1 / thermalHeatCapacity) * ∫ k, initTemperature D p q k) := by
    unfold restInitialCov
    rw [integral_congr_ae (restInitialIntegrand_ae hD hν hb hbc hR hp hq), integral_add hIv hIt,
      integral_const_mul]
  have hnoise : ∫ s in Ioo (0 : ℝ) (min p.1 q.1),
      restNoiseDensity D ν (restTemperature D b R) p q s = (2 * Real.pi) ^ (-(3 : ℝ)) *
      ((∫ s in Ioo (0 : ℝ) (min p.1 q.1), ∫ k, noiseVel D ν b R p q (s, k)) +
        (1 / thermalHeatCapacity) *
          ∫ s in Ioo (0 : ℝ) (min p.1 q.1), ∫ k, noiseTemperature D p q (s, k)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo
      (fun s hs => restNoiseDensity_eq hD hν hb hbc hR hp hq hs), integral_const_mul]
    congr 1
    have h1 := integral_prod _ (hNv.add hNt)
    simp only [Pi.add_apply] at h1
    rw [← h1, integral_add hNv hNt, integral_const_mul, integral_prod _ hNv,
      integral_prod _ (noiseTemperature_integrable hD hp hq)]
  have hfv := fdt_real (κ := (volume : Measure Vec3)) (rate_measurable ν) (rate_nonneg hν)
    (srcHat_memLp hD hb hbc hR hp p.2) (srcHat_memLp hD hb hbc hR hq q.2) (timeMeas_ae hp)
    (timeMeas_ae hq)
  have hft := fdt_real (κ := (volume : Measure Vec3)) (rate_measurable D) (rate_nonneg hD)
    (tempHat_memLp p.2.temp p.1) (tempHat_memLp q.2.temp q.1) (dirac_ae hp) (dirac_ae hq)
  have hft' := hft.trans (statR_temperature p q)
  unfold restFluidCov
  rw [hinit, hnoise, ← hfv, ← hft']
  simp only [initVel, noiseVel, initTemperature, noiseTemperature]
  have hφ : ∀ f : FluidTest, f.φ = fun x => f.temp x := fun _ => rfl
  simp only [hφ]
  ring

end Integrands

end HardSphereFluctuations.Proofs.BulkField.Cov
