-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
import HardSphereFluctuations.Proofs.BulkSpectra
import HardSphereFluctuations.Proofs.BulkField.Stationary.Density
import HardSphereFluctuations.Proofs.BulkField.Stationary.Kernel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The stationary field and the spectral densities (7.2)
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

/-- For `q > 0` the double age integral at the time lag `τ` is the inverse time Fourier transform of the
space-time density. -/
theorem stationary_kernel_eq {D ν q : ℝ} (hD : 0 < D) (hν : 0 < ν) (hq : 0 < q) (τ : ℝ) :
    ∫ r in Ioi (0 : ℝ), ∫ r' in Ioi (0 : ℝ),
        Real.exp (-(D * q * (r + r') + ν * q * |(τ - r) + r'|)) =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, Real.cos (ω * τ) *
        (2 * ν * q / ((ω ^ 2 + (ν * q) ^ 2) * (ω ^ 2 + (D * q) ^ 2))) := by
  rw [Stat.integral_age_exp_abs (mul_pos hν hq) (mul_pos hD hq) τ]
  simp_rw [mul_assoc 2 ν q]

namespace Stat

/-! ### The probes in the response -/

/-- The transform of the probe `(e^{a Δ} φ) g`. -/
lemma vecFourierTransform3D_gradProbe_const {a : ℝ} (ha : 0 < a) {φ : Vec3 → ℝ} (hφ : Integrable φ)
    (g k : Vec3) :
    vecFourierTransform3D (gradProbe (fun _ => g) a φ) k =
      fun i => fourierTransform3D φ k * ((Real.exp (-(a * normSq3 k)) : ℝ) : ℂ) * (g i : ℂ) := by
  funext i
  rw [← (BulkVelHeat.fourierTransform3D_heatConv3D ha φ hφ k).2]
  unfold vecFourierTransform3D gradProbe heatEvol fourierTransform3D
  rw [ite_eq_right (not_le.mpr ha), ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  push_cast; ring

lemma transverseProjC_gradProbe_const {a : ℝ} (ha : 0 < a) {φ : Vec3 → ℝ} (hφ : Integrable φ)
    (g k : Vec3) (i : Fin 3) :
    transverseProjC k (vecFourierTransform3D (gradProbe (fun _ => g) a φ) k) i =
      fourierTransform3D φ k * ((Real.exp (-(a * normSq3 k)) : ℝ) : ℂ) *
        (transverseProj k g i : ℂ) := by
  rw [vecFourierTransform3D_gradProbe_const ha hφ, BulkVelHeat.transverseProjC_scale_vec]

lemma gradProbe_const_admissible (g : Vec3) (a : ℝ) (f : FluidTest) :
    AdmissibleVecProbe (gradProbe (fun _ => g) a f.φ) :=
  gradProbe_admissible continuous_const
    (fun x i => (isGradField_const g).bound 0 le_rfl x i) a f.temp

lemma driftInfG_integrable {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) {f : FluidTest}
    (hf : f.MeanZero) (t : ℝ) :
    IntegrableOn (fun r : ℝ => velG ν (gradProbe (fun _ => g) (D * r) f.φ) (t - r)) (Ioi (0 : ℝ)) :=
  driftInfG_integrand_integrable hD hν g f.temp hf t

/-! ### The response and the velocity -/

/-- The amplitude of the covariance of the response and the velocity. -/
noncomputable def mixedAmp (g : Vec3) (φ : Vec3 → ℝ) (w : Vec3 → Vec3) (k : Vec3) : ℝ :=
  (fourierTransform3D φ k * ∑ a : Fin 3, (transverseProj k g a : ℂ) *
    starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) a)).re

lemma velG_gradProbe_inner_velG {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) (f : FluidTest)
    {w : Vec3 → Vec3} (hw : AdmissibleVecProbe w) (t s : ℝ) {r : ℝ} (hr : 0 < r) :
    inner ℝ (velG ν (gradProbe (fun _ => g) (D * r) f.φ) (t - r)) (velG ν w s) =
      (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, mixedAmp g f.φ w k *
        Real.exp (-(D * normSq3 k * r + ν * normSq3 k * |(t - s) - r|)) := by
  rw [velG_inner hν (gradProbe_const_admissible g _ f) hw, solenoidalVelCrossCov, integral3D]
  congr 1
  refine integral_congr_ae (.of_forall fun k => ?_)
  dsimp only [mixedAmp]
  simp_rw [transverseProjC_gradProbe_const (mul_pos hD hr) (fluidTest_φ_integrable f)]
  have hsum : ∑ a : Fin 3, fourierTransform3D f.φ k *
        ((Real.exp (-(D * r * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g a : ℂ) *
        starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) a) =
      ((Real.exp (-(D * r * normSq3 k)) : ℝ) : ℂ) * (fourierTransform3D f.φ k *
        ∑ a : Fin 3, (transverseProj k g a : ℂ) *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) a)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsum, Complex.re_ofReal_mul, neg_add, Real.exp_add,
    show t - r - s = t - s - r by ring, show D * r * normSq3 k = D * normSq3 k * r by ring]
  ring

lemma measurable_transverseProjC_ft {w : Vec3 → Vec3} (hw : AdmissibleVecProbe w) (a : Fin 3) :
    Measurable fun k : Vec3 => transverseProjC k (vecFourierTransform3D w k) a := by
  have hv : ∀ j : Fin 3, Measurable fun k : Vec3 => vecFourierTransform3D w k j := fun j =>
    (fourierTransform3D_continuous_bf (hw j).1).measurable
  have hk : ∀ j : Fin 3, Measurable fun k : Vec3 => (k j : ℂ) := fun j =>
    Complex.measurable_ofReal.comp (measurable_pi_apply j)
  unfold transverseProjC
  exact (hv a).sub (((Finset.measurable_sum _ fun j _ => (hk j).mul (hv j)).div
    (Complex.measurable_ofReal.comp continuous_normSq3_bf.measurable)).mul (hk a))

lemma measurable_mixedAmp (g : Vec3) (f : FluidTest) {w : Vec3 → Vec3} (hw : AdmissibleVecProbe w) :
    Measurable (mixedAmp g f.φ w) := by
  unfold mixedAmp
  refine Complex.measurable_re.comp
    ((fourierTransform3D_continuous_bf (fluidTest_φ_integrable f)).measurable.mul ?_)
  exact Finset.measurable_sum _ fun a _ =>
    (Complex.measurable_ofReal.comp (measurable_transverseProj g a)).mul
      (Complex.continuous_conj.measurable.comp (measurable_transverseProjC_ft hw a))

lemma sq_transverseProj_le (k g : Vec3) (a : Fin 3) : (transverseProj k g a) ^ 2 ≤ normSq3 g := by
  refine le_trans ?_ (normSq3_transverseProj_le k g)
  rw [normSq3_eq_sum_sq]
  exact Finset.single_le_sum (f := fun i => (transverseProj k g i) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ a)

lemma abs_mixedAmp_div_le (g : Vec3) (φ : Vec3 → ℝ) (w : Vec3 → Vec3) (k : Vec3) :
    |mixedAmp g φ w k / normSq3 k| ≤ 3 * (‖fourierTransform3D φ k‖ ^ 2 / normSq3 k ^ 2) +
      normSq3 g * ∑ a : Fin 3, ‖fourierTransform3D (fun x => w x a) k‖ ^ 2 := by
  have hq := normSq3_nonneg_bf k
  have hg := normSq3_nonneg_bf g
  set v : Fin 3 → ℂ := transverseProjC k (vecFourierTransform3D w k) with hv
  have h1 : |mixedAmp g φ w k| ≤
      ∑ a : Fin 3, ‖fourierTransform3D φ k‖ * (|transverseProj k g a| * ‖v a‖) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (norm_nonneg _)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ∑ a : Fin 3, ‖v a‖ ^ 2 ≤
      ∑ a : Fin 3, ‖fourierTransform3D (fun x => w x a) k‖ ^ 2 :=
    BulkVelHeat.transverseProjC_norm_sq_le k _
  have h3 : ∀ a : Fin 3, ‖fourierTransform3D φ k‖ * (|transverseProj k g a| * ‖v a‖) / normSq3 k ≤
      ‖fourierTransform3D φ k‖ ^ 2 / normSq3 k ^ 2 + normSq3 g * ‖v a‖ ^ 2 := by
    intro a
    have h4 : (|transverseProj k g a| * ‖v a‖) ^ 2 ≤ normSq3 g * ‖v a‖ ^ 2 := by
      rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right (sq_transverseProj_le k g a) (sq_nonneg _)
    rw [← div_pow, mul_div_right_comm]
    nlinarith [sq_nonneg (‖fourierTransform3D φ k‖ / normSq3 k - |transverseProj k g a| * ‖v a‖),
      sq_nonneg (‖fourierTransform3D φ k‖ / normSq3 k), sq_nonneg (|transverseProj k g a| * ‖v a‖)]
  calc |mixedAmp g φ w k / normSq3 k| = |mixedAmp g φ w k| / normSq3 k := by
        rw [abs_div, abs_of_nonneg hq]
    _ ≤ (∑ a : Fin 3, ‖fourierTransform3D φ k‖ * (|transverseProj k g a| * ‖v a‖)) / normSq3 k :=
        div_le_div_of_nonneg_right h1 hq
    _ ≤ ∑ a : Fin 3, (‖fourierTransform3D φ k‖ ^ 2 / normSq3 k ^ 2 + normSq3 g * ‖v a‖ ^ 2) := by
        rw [Finset.sum_div]; exact Finset.sum_le_sum fun a _ => h3 a
    _ = 3 * (‖fourierTransform3D φ k‖ ^ 2 / normSq3 k ^ 2) + normSq3 g * ∑ a : Fin 3, ‖v a‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h2 hg]

lemma integrable_mixedAmp_div (g : Vec3) {f : FluidTest} (hf : f.MeanZero) {w : Vec3 → Vec3}
    (hw : AdmissibleVecProbe w) :
    Integrable fun k : Vec3 => mixedAmp g f.φ w k / normSq3 k := by
  refine (((meanZero_integrable_ft_sq_div hf).const_mul 3).add
    ((integrable_finsetSum Finset.univ fun a _ => (hw a).2).const_mul (normSq3 g))).mono'
    ((measurable_mixedAmp g f hw).div continuous_normSq3_bf.measurable).aestronglyMeasurable
    (.of_forall fun k => ?_)
  exact abs_mixedAmp_div_le g f.φ w k

/-- The covariance of the stationary response and the velocity. -/
lemma driftInfG_inner_velG {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) {f : FluidTest}
    (hf : f.MeanZero) {w : Vec3 → Vec3} (hw : AdmissibleVecProbe w) (t s : ℝ) :
    inner ℝ (driftInfG D ν g f.φ t) (velG ν w s) = -stationaryMixedCov D ν g f.φ w (t - s) := by
  rw [driftInfG, inner_neg_left, real_inner_comm, ← integral_inner (driftInfG_integrable hD hν g hf t)]
  congr 1
  have h1 : ∫ r in Ioi (0 : ℝ), inner ℝ (velG ν w s)
        (velG ν (gradProbe (fun _ => g) (D * r) f.φ) (t - r)) =
      ∫ r in Ioi (0 : ℝ), (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, mixedAmp g f.φ w k *
        Real.exp (-(D * normSq3 k * r + ν * normSq3 k * |(t - s) - r|)) :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr => by
      rw [real_inner_comm, velG_gradProbe_inner_velG hD hν g f hw t s hr]
  rw [h1, integral_const_mul, integral_age_swap hD hν (measurable_mixedAmp g f hw)
    (integrable_mixedAmp_div g hf hw)]
  rfl

/-! ### The response with itself -/

lemma velG_gradProbe_inner_gradProbe {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3)
    (f₁ f₂ : FluidTest) (t s : ℝ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    inner ℝ (velG ν (gradProbe (fun _ => g) (D * r) f₁.φ) (t - r))
        (velG ν (gradProbe (fun _ => g) (D * r') f₂.φ) (s - r')) =
      (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3,
        testPairHat f₁.φ f₂.φ k * normSq3 (transverseProj k g) *
          Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |((t - s) - r) + r'|)) := by
  rw [velG_inner hν (gradProbe_const_admissible g _ f₁) (gradProbe_const_admissible g _ f₂),
    solenoidalVelCrossCov, integral3D]
  congr 1
  refine integral_congr_ae (.of_forall fun k => ?_)
  dsimp only [testPairHat]
  simp_rw [transverseProjC_gradProbe_const (mul_pos hD hr) (fluidTest_φ_integrable f₁),
    transverseProjC_gradProbe_const (mul_pos hD hr') (fluidTest_φ_integrable f₂)]
  have hsum : ∑ a : Fin 3, fourierTransform3D f₁.φ k *
        ((Real.exp (-(D * r * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g a : ℂ) *
        starRingEnd ℂ (fourierTransform3D f₂.φ k *
          ((Real.exp (-(D * r' * normSq3 k)) : ℝ) : ℂ) * (transverseProj k g a : ℂ)) =
      ((Real.exp (-(D * r * normSq3 k)) * Real.exp (-(D * r' * normSq3 k)) *
        normSq3 (transverseProj k g) : ℝ) : ℂ) *
        (fourierTransform3D f₁.φ k * starRingEnd ℂ (fourierTransform3D f₂.φ k)) := by
    simp only [map_mul, Complex.conj_ofReal, normSq3_eq_sum_sq (transverseProj k g)]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hsum, Complex.re_ofReal_mul, neg_add, Real.exp_add,
    show t - r - (s - r') = t - s - r + r' by ring,
    show -(D * normSq3 k * (r + r')) = -(D * r * normSq3 k) + -(D * r' * normSq3 k) by ring,
    Real.exp_add]
  ring

/-- The covariance of the stationary response. -/
lemma driftInfG_inner_driftInfG {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) {f₁ f₂ : FluidTest}
    (h₁ : f₁.MeanZero) (h₂ : f₂.MeanZero) (t s : ℝ) :
    inner ℝ (driftInfG D ν g f₁.φ t) (driftInfG D ν g f₂.φ s) =
      stationaryExcessCov D ν g f₁.φ f₂.φ (t - s) := by
  have hi₁ := driftInfG_integrable hD hν g h₁ t
  have hi₂ := driftInfG_integrable hD hν g h₂ s
  rw [driftInfG, driftInfG, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm,
    ← integral_inner hi₁]
  have h1 : ∫ r in Ioi (0 : ℝ), inner ℝ
        (∫ r' in Ioi (0 : ℝ), velG ν (gradProbe (fun _ => g) (D * r') f₂.φ) (s - r'))
        (velG ν (gradProbe (fun _ => g) (D * r) f₁.φ) (t - r)) =
      ∫ r in Ioi (0 : ℝ), (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ r' in Ioi (0 : ℝ), ∫ k : Vec3,
        testPairHat f₁.φ f₂.φ k * normSq3 (transverseProj k g) *
          Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |((t - s) - r) + r'|)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [real_inner_comm, ← integral_inner hi₂, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r' hr' =>
      velG_gradProbe_inner_gradProbe hD hν g f₁ f₂ t s hr hr'
  have hA : Measurable fun k : Vec3 => testPairHat f₁.φ f₂.φ k * normSq3 (transverseProj k g) :=
    (continuous_testPairHat (fluidTest_φ_integrable f₁) (fluidTest_φ_integrable f₂)).measurable.mul
      (measurable_normSq3_transverseProj g)
  rw [h1, integral_const_mul,
    integral_age_age_swap hD hν hA (integrable_testPairHat_proj_div h₁ h₂ g), stationaryExcessCov]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_vec3] with k hk
  rw [stationary_kernel_eq hD hν (normSq3_pos_bf hk), mul_assoc, mul_left_comm (normSq3 _),
    ← integral_const_mul]
  congr 2
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only [dynamicExcessSpectrum]
  ring

/-! ### The spectral densities (7.2) -/

lemma integrable_dynamicExcessSpectrum {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) {k : Vec3}
    (hk : k ≠ 0) : Integrable (fun ω : ℝ => dynamicExcessSpectrum D ν k g ω) := by
  have hq := normSq3_pos_bf hk
  have hP := normSq3_nonneg_bf (transverseProj k g)
  have ha : 0 < ν * normSq3 k := mul_pos hν hq
  have hd : 0 < D * normSq3 k := mul_pos hD hq
  refine ((integrable_lorentzian ha).const_mul
    (2 * normSq3 (transverseProj k g) / (D * normSq3 k) ^ 2)).mono' ?_ (.of_forall fun ω => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    unfold dynamicExcessSpectrum
    exact continuous_const.div (by fun_prop) fun ω => by positivity
  · unfold dynamicExcessSpectrum
    rw [Real.norm_of_nonneg (by positivity), div_mul_div_comm]
    rw [show 2 * ν * normSq3 k * normSq3 (transverseProj k g) =
      2 * normSq3 (transverseProj k g) * (ν * normSq3 k) by ring, mul_comm (ω ^ 2 + (ν * _) ^ 2)]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ω]) (by positivity)

lemma integral_dynamicExcessSpectrum {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g k : Vec3) :
    (2 * Real.pi)⁻¹ * ∫ ω : ℝ, dynamicExcessSpectrum D ν k g ω = stationaryExcessSpectrum D ν k g := by
  by_cases hk : normSq3 k = 0
  · simp [dynamicExcessSpectrum, stationaryExcessSpectrum, hk]
  · exact bulk_dynamic_to_static_integral_proof D ν k g hD hν hk

end Stat

/-- The covariance of the stationary field on temperature tests of integral zero. -/
theorem statG_inner {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) {p q : ℝ × FluidTest}
    (hp : p.2.MeanZero) (hq : q.2.MeanZero) :
    inner ℝ (statG D ν g p) (statG D ν g q) = stationaryCov D ν g p q := by
  have hwp := FluidTest_w_admissible p.2
  have hwq := FluidTest_w_admissible q.2
  have hφp : AdmissibleScalarProbe p.2.φ := schwartz_admissible p.2.temp
  have hφq : AdmissibleScalarProbe q.2.φ := schwartz_admissible q.2.temp
  simp only [statG, inner_add_left, inner_add_right]
  rw [velG_inner hν hwp hwq, eqTempG_inner hD hφp hφq, eqTempG_inner_velG, eqTempG_inner_driftInfG,
    Stat.driftInfG_inner_velG hD hν g hp hwq, Stat.driftInfG_inner_driftInfG hD hν g hp hq,
    real_inner_comm (eqTempG D q.2.φ q.1) (velG ν p.2.w p.1), eqTempG_inner_velG,
    real_inner_comm (driftInfG D ν g q.2.φ q.1) (velG ν p.2.w p.1),
    Stat.driftInfG_inner_velG hD hν g hq hwp,
    real_inner_comm (eqTempG D q.2.φ q.1) (driftInfG D ν g p.2.φ p.1), eqTempG_inner_driftInfG,
    stationaryCov]
  ring

theorem bulk_stationary_densities_proof {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) :
    (∀ k : Vec3, k ≠ 0 →
      Integrable (fun ω : ℝ => dynamicExcessSpectrum D ν k g ω) ∧
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, dynamicExcessSpectrum D ν k g ω = stationaryExcessSpectrum D ν k g) ∧
    (∀ f₁ f₂ : FluidTest, f₁.MeanZero → f₂.MeanZero →
      Integrable (fun k : Vec3 => testPairHat f₁.φ f₂.φ k * stationaryExcessSpectrum D ν k g) ∧
      stationaryExcessCov D ν g f₁.φ f₂.φ 0 =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, testPairHat f₁.φ f₂.φ k * stationaryExcessSpectrum D ν k g) := by
  refine ⟨fun k hk => ⟨Stat.integrable_dynamicExcessSpectrum hD hν g hk,
    Stat.integral_dynamicExcessSpectrum hD hν g k⟩, fun f₁ f₂ h₁ h₂ => ⟨?_, ?_⟩⟩
  · refine ((Stat.integrable_testPairHat_proj_div h₁ h₂ g).const_mul (D * (D + ν))⁻¹).congr
      (.of_forall fun k => ?_)
    dsimp only [stationaryExcessSpectrum]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv (D * (D + ν))]
    ring
  · unfold stationaryExcessCov
    simp_rw [mul_zero, Real.cos_zero, one_mul, Stat.integral_dynamicExcessSpectrum hD hν g]

end HardSphereFluctuations.Proofs.BulkField
