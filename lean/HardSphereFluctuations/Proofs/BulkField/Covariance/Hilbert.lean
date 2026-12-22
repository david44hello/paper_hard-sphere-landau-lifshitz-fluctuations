-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Covariance.Source
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The inner product of the features as a stationary covariance of the source

The velocity together with the response is one Bochner integral of the stationary velocity against the
source on `[0, t]` with the measure `dr + δ_t`.
-/

namespace HardSphereFluctuations.Proofs.BulkField.Cov

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology Set

/-- The stationary velocity at time `r`, tested with the source. -/
noncomputable def srcVel (D ν : ℝ) (G : ℝ → Vec3 → Vec3) (t : ℝ) (f : FluidTest) (r : ℝ) : GL2 :=
  srcSign t r • velG ν (srcProbe D G t f r) r

lemma srcVel_of_lt {D ν : ℝ} {G : ℝ → Vec3 → Vec3} {t : ℝ} {f : FluidTest} {r : ℝ} (hr : r < t) :
    srcVel D ν G t f r = -velG ν (gradProbe (G r) (D * (t - r)) f.φ) r := by
  unfold srcVel srcSign srcProbe
  rw [ite_eq_left hr, ite_eq_left hr, neg_one_smul]

lemma srcVel_self (D ν : ℝ) (G : ℝ → Vec3 → Vec3) (t : ℝ) (f : FluidTest) :
    srcVel D ν G t f t = velG ν f.w t := by
  simp [srcVel, srcSign, srcProbe]

section Response

variable {D ν M : ℝ} {G : ℝ → Vec3 → Vec3}

/-- The integrand of the response as a function of the time `r` of the gradient. -/
lemma response_continuousOn (hD : 0 < D) (hν : 0 < ν) (hG : IsGradField M G) (t : ℝ) (f : FluidTest) :
    ContinuousOn (fun r : ℝ => velG ν (gradProbe (G r) (D * (t - r)) f.φ) r) (Icc 0 t) := by
  have h := driftG_integrand_continuousOn hD hν hG f.temp t t
  have hmaps : MapsTo (fun r : ℝ => t - r) (Icc 0 t) (Icc 0 t) := fun r hr =>
    ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
  have hc : ContinuousOn (fun r : ℝ => t - r) (Icc 0 t) := by fun_prop
  refine (h.comp hc hmaps).congr fun r _ => ?_
  simp only [Function.comp_apply, sub_sub_cancel]
  rfl

lemma srcVel_integrableOn (hD : 0 < D) (hν : 0 < ν) (hG : IsGradField M G) (t : ℝ) (f : FluidTest) :
    IntegrableOn (srcVel D ν G t f) (Ioo 0 t) := by
  have h := (((response_continuousOn hD hν hG t f).integrableOn_Icc (μ := volume)).mono_set
    Ioo_subset_Icc_self).neg
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (srcVel_of_lt hr.2).symm

/-- The response as an integral over the time of the gradient. -/
lemma driftG_eq (φ : Vec3 → ℝ) (t : ℝ) :
    driftG D ν G φ 0 t = -∫ r in Ioo 0 t, velG ν (gradProbe (G r) (D * (t - r)) φ) r := by
  unfold driftG
  congr 1
  rw [zero_add, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_sub_left_eq_self _ volume t]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  by_cases hr : r ∈ Ioo 0 t
  · have hr' : t - r ∈ Ioo 0 t := ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩
    rw [indicator_of_mem hr, indicator_of_mem hr']
    simp only [sub_sub_cancel]
  · have hr' : t - r ∉ Ioo 0 t := fun h => hr ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [indicator_of_notMem hr, indicator_of_notMem hr']

/-- Velocity plus response is one Bochner integral. -/
lemma velG_add_driftG (hD : 0 < D) (hν : 0 < ν) (hG : IsGradField M G) (t : ℝ) (f : FluidTest) :
    velG ν f.w t + driftG D ν G f.φ 0 t = ∫ r, srcVel D ν G t f r ∂(timeMeas t) := by
  rw [timeMeas_integral (srcVel_integrableOn hD hν hG t f), srcVel_self, driftG_eq, add_comm]
  congr 1
  rw [← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr => (srcVel_of_lt hr.2).symm

lemma srcProbe_admissible (hG : IsGradField M G) (t : ℝ) (f : FluidTest) {r : ℝ} (hr : 0 ≤ r) :
    AdmissibleVecProbe (srcProbe D G t f r) := by
  unfold srcProbe
  split_ifs with h
  · have hGc : Continuous (G r) := by
      have h := hG.cont.comp (f := fun x : Vec3 => (r, x)) (s := univ) (by fun_prop)
        (fun x _ => ⟨hr, mem_univ _⟩)
      exact continuousOn_univ.mp h
    exact gradProbe_admissible hGc (hG.bound r hr) (D * (t - r)) f.temp
  · exact FluidTest_w_admissible f

/-- Inner products of the sourced velocity. -/
lemma srcVel_inner (hν : 0 < ν) (hG : IsGradField M G) (p q : ℝ × FluidTest) {r r' : ℝ} (hr : 0 ≤ r)
    (hr' : 0 ≤ r') :
    inner ℝ (srcVel D ν G p.1 p.2 r) (srcVel D ν G q.1 q.2 r') = (2 * Real.pi) ^ (-(3 : ℝ)) *
      ∫ k : Vec3, statR (rate ν) (srcHat D G p.1 p.2) (srcHat D G q.1 q.2) ((r, r'), k) := by
  unfold srcVel
  rw [real_inner_smul_left, real_inner_smul_right, velG_inner hν (srcProbe_admissible hG p.1 p.2 hr)
    (srcProbe_admissible hG q.1 q.2 hr')]
  unfold solenoidalVelCrossCov integral3D
  rw [mul_left_comm (srcSign q.1 r'), mul_left_comm (srcSign p.1 r), ← integral_const_mul,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have h : ∑ a : Fin 3, srcHat D G p.1 p.2 a (r, k) * starRingEnd ℂ (srcHat D G q.1 q.2 a (r', k)) =
      ((srcSign p.1 r * srcSign q.1 r' : ℝ) : ℂ) *
        ∑ a : Fin 3, transverseProjC k (vecFourierTransform3D (srcProbe D G p.1 p.2 r) k) a *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D (srcProbe D G q.1 q.2 r') k) a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold srcHat
    rw [map_mul, Complex.conj_ofReal]
    push_cast; ring
  unfold statR
  dsimp only
  rw [h, Complex.re_ofReal_mul]
  unfold rate
  ring

end Response

/-- The inner product of the velocity parts. -/
lemma velocity_inner {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {M : ℝ} (hG : IsGradField M (restGrad D b R))
    {p q : ℝ × FluidTest} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    inner ℝ (velG ν p.2.w p.1 + driftG D ν (restGrad D b R) p.2.φ 0 p.1)
        (velG ν q.2.w q.1 + driftG D ν (restGrad D b R) q.2.φ 0 q.1) = (2 * Real.pi) ^ (-(3 : ℝ)) *
      ∫ x, (∫ k : Vec3, statR (rate ν) (srcHat D (restGrad D b R) p.1 p.2)
          (srcHat D (restGrad D b R) q.1 q.2) (x, k)) ∂((timeMeas p.1).prod (timeMeas q.1)) := by
  have hZ := timeMeas_integrable (srcVel_integrableOn hD hν hG p.1 p.2)
  have hZ' := timeMeas_integrable (srcVel_integrableOn hD hν hG q.1 q.2)
  have hS := (statR_integrable (κ := (volume : Measure Vec3)) (rate_measurable ν) (rate_nonneg hν)
    (srcHat_memLp hD hb hbc hR hp p.2) (srcHat_memLp hD hb hbc hR hq q.2)).integral_prod_left
  rw [velG_add_driftG hD hν hG, velG_add_driftG hD hν hG, integral_prod _ hS, ← integral_const_mul,
    real_inner_comm, ← integral_inner hZ]
  refine integral_congr_ae ?_
  filter_upwards [timeMeas_ae hp] with r hr
  rw [real_inner_comm, ← integral_inner hZ', ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [timeMeas_ae hq] with r' hr'
  exact srcVel_inner hν hG p q hr.1 hr'.1

/-- The inner product of the features: velocity with response, and equilibrium temperature. -/
theorem fluidG_inner_eq {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {M : ℝ} (hG : IsGradField M (restGrad D b R))
    {p q : ℝ × FluidTest} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    inner ℝ (fluidG D ν (restGrad D b R) 0 p) (fluidG D ν (restGrad D b R) 0 q) =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
      ((∫ x, (∫ k : Vec3, statR (rate ν) (srcHat D (restGrad D b R) p.1 p.2)
          (srcHat D (restGrad D b R) q.1 q.2) (x, k)) ∂((timeMeas p.1).prod (timeMeas q.1))) +
        (1 / thermalHeatCapacity) * ∫ k : Vec3, testPairHat p.2.φ q.2.φ k *
          Real.exp (-(D * normSq3 k * |p.1 - q.1|))) := by
  have hsplit : ∀ v e d v' e' d' : GL2, inner ℝ e v' = 0 → inner ℝ e d' = 0 → inner ℝ e' v = 0 →
      inner ℝ e' d = 0 →
      inner ℝ (v + e + d) (v' + e' + d') = inner ℝ (v + d) (v' + d') + inner ℝ e e' := by
    intro v e d v' e' d' h1 h2 h3 h4
    rw [real_inner_comm] at h3 h4
    simp only [inner_add_left, inner_add_right, h1, h2, h3, h4]
    ring
  have hE : inner ℝ (eqTempG D p.2.φ p.1) (eqTempG D q.2.φ q.1) =
      eqCrossCovFourier D (testPairHat p.2.φ q.2.φ) p.1 q.1 :=
    eqTempG_inner hD (schwartz_admissible p.2.temp) (schwartz_admissible q.2.temp) _ _
  unfold fluidG
  rw [hsplit _ _ _ _ _ _ (eqTempG_inner_velG D ν _ _ _ _) (eqTempG_inner_driftG D ν _ _ _ _ _ _)
    (eqTempG_inner_velG D ν _ _ _ _) (eqTempG_inner_driftG D ν _ _ _ _ _ _),
    velocity_inner hD hν hb hbc hR hG hp hq, hE]
  unfold eqCrossCovFourier integral3D
  ring

end HardSphereFluctuations.Proofs.BulkField.Cov
