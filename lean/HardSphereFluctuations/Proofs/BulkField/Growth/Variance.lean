-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
public import HardSphereFluctuations.Proofs.BulkField.Growth.GaussClosure
import HardSphereFluctuations.Proofs.BulkSpectra
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The variance of the temperature for the constant gradient

On tests `(0, φ)` the covariance of the transient field reduces to its two temperature parts. Its
diagonal grows as `√t`, and a centered Gaussian variable with growing variance leaves bounded sets.
-/

namespace HardSphereFluctuations.Proofs.BulkField.Growth

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

lemma normSq3_ne_zero_of_ne_zero {g : Vec3} (hg : g ≠ 0) : normSq3 g ≠ 0 := by
  intro h
  apply hg
  simp only [normSq3, dot3, Fin.sum_univ_three] at h
  have h0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
  have h1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
  have h2 : g 2 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
  funext i
  fin_cases i <;> simpa

/-! ### Tests that see the temperature only -/

lemma transverseProjC_vecFourier_zero (k : Vec3) (a : Fin 3) :
    transverseProjC k (vecFourierTransform3D (fun _ _ => 0) k) a = 0 := by
  simp [transverseProjC, vecFourierTransform3D, fourierTransform3D]

lemma ofTemp_w (φ : SchwartzMap Vec3 ℝ) : (FluidTest.ofTemp φ).w = fun _ _ => 0 := by
  funext x a
  simp [FluidTest.ofTemp, FluidTest.w]

lemma ofTemp_φ (φ : SchwartzMap Vec3 ℝ) : (FluidTest.ofTemp φ).φ = fun x => φ x := rfl

lemma solenoidalVelCrossCov_zero_left (ν : ℝ) (w : Vec3 → Vec3) (t s : ℝ) :
    solenoidalVelCrossCov ν (fun _ _ => 0) w t s = 0 := by
  unfold solenoidalVelCrossCov integral3D
  simp [transverseProjC_vecFourier_zero]

lemma velTempMixedCrossCov_zero_right (D ν : ℝ) (g : Vec3) (φ : Vec3 → ℝ) (t s : ℝ) :
    velTempMixedCrossCov D ν g φ (fun _ _ => 0) t s = 0 := by
  unfold velTempMixedCrossCov integral3D
  simp [transverseProjC_vecFourier_zero]

/-- On temperature tests only the two temperature parts of the covariance remain. -/
lemma transientCov_ofTemp (D ν : ℝ) (g : Vec3) (φ ψ : SchwartzMap Vec3 ℝ) (t s : ℝ) :
    transientCov D ν g (t, FluidTest.ofTemp φ) (s, FluidTest.ofTemp ψ) =
      eqCrossCovFourier D (testPairHat (fun x => φ x) fun x => ψ x) t s +
        excessCrossCovFourier D ν g (testPairHat (fun x => φ x) fun x => ψ x) t s := by
  unfold transientCov
  simp only [ofTemp_w, ofTemp_φ, solenoidalVelCrossCov_zero_left, velTempMixedCrossCov_zero_right]
  ring

lemma testPairHat_self (φ : Vec3 → ℝ) :
    testPairHat φ φ = fun k => ‖fourierTransform3D φ k‖ ^ 2 := by
  funext k
  unfold testPairHat
  rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma eqCrossCovFourier_diag (D : ℝ) (h : Vec3 → ℝ) (t : ℝ) :
    eqCrossCovFourier D h t t = eqVarianceFourier h := by
  unfold eqCrossCovFourier eqVarianceFourier integral3D
  simp

lemma transientCov_ofTemp_self (D ν : ℝ) (g : Vec3) (φ : SchwartzMap Vec3 ℝ) (t : ℝ) :
    transientCov D ν g (t, FluidTest.ofTemp φ) (t, FluidTest.ofTemp φ) =
      eqVarianceFourier (fun k => ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) +
        excessVarianceFourier D ν g (fun k => ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) t := by
  rw [transientCov_ofTemp, testPairHat_self, eqCrossCovFourier_diag]
  rfl

/-! ### The Fourier transform of an integrable test -/

lemma norm_fourierTransform3D_integrand (φ : Vec3 → ℝ) (k x : Vec3) :
    ‖Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)‖ = |φ x| := by
  rw [norm_mul, show -(Complex.I * (dot3 k x : ℂ)) = ((-dot3 k x : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma norm_fourierTransform3D_le (φ : Vec3 → ℝ) (k : Vec3) :
    ‖fourierTransform3D φ k‖ ≤ ∫ x : Vec3, |φ x| := by
  unfold fourierTransform3D
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_fourierTransform3D_integrand]

lemma continuous_fourierTransform3D {φ : Vec3 → ℝ} (hφ : Integrable φ) :
    Continuous (fourierTransform3D φ) := by
  unfold fourierTransform3D
  refine continuous_of_dominated (bound := fun x : Vec3 => |φ x|) ?_ ?_ hφ.norm ?_
  · intro k
    have hdot : Continuous (fun x : Vec3 => dot3 k x) := by
      unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hdot)).neg).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable)
  · intro k
    exact ae_of_all _ fun x => (norm_fourierTransform3D_integrand φ k x).le
  · refine ae_of_all _ fun x => ?_
    have hdot : Continuous (fun k : Vec3 => dot3 k x) := by
      unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hdot)).neg).mul continuous_const

lemma fourierTransform3D_at_zero (φ : Vec3 → ℝ) :
    fourierTransform3D φ 0 = ((∫ x : Vec3, φ x : ℝ) : ℂ) := by
  unfold fourierTransform3D
  have hdot : ∀ x : Vec3, dot3 0 x = 0 := fun x => by unfold dot3; simp
  simp_rw [hdot, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
  exact integral_ofReal

/-! ### Growth of the variance -/

lemma tendsto_real_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x =>
    (Real.sqrt_eq_rpow x).symm

lemma transientCov_ofTemp_div_sqrt_tendsto {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3}
    (hg : g ≠ 0) (φ : SchwartzMap Vec3 ℝ) :
    Tendsto (fun t : ℝ => transientCov D ν g (t, FluidTest.ofTemp φ) (t, FluidTest.ofTemp φ) /
      Real.sqrt t) atTop (𝓝 (bulkVarianceConstant D ν g * (∫ x : Vec3, φ x) ^ 2)) := by
  have hφ : Integrable (fun x : Vec3 => φ x) := φ.integrable
  have hcont : Continuous (fun k : Vec3 => ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) :=
    (continuous_fourierTransform3D hφ).norm.pow 2
  have hex := bulk_excess_variance_scaling_limit_proof D ν g hD hν (normSq3_ne_zero_of_ne_zero hg)
    (fun k => ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) (fun _ => sq_nonneg _) hcont.measurable
    ⟨(∫ x : Vec3, |φ x|) ^ 2, sq_nonneg _, fun k =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_fourierTransform3D_le _ k) 2⟩ hcont.continuousAt
  have h0 : ‖fourierTransform3D (fun x => φ x) 0‖ ^ 2 = (∫ x : Vec3, φ x) ^ 2 := by
    rw [fourierTransform3D_at_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have heq : Tendsto (fun t : ℝ =>
      eqVarianceFourier (fun k => ‖fourierTransform3D (fun x => φ x) k‖ ^ 2) / Real.sqrt t) atTop
      (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_real_sqrt_atTop
  have hsum := heq.add hex
  rw [zero_add] at hsum
  rw [h0] at hsum
  refine hsum.congr fun t => ?_
  rw [transientCov_ofTemp_self, add_div]

lemma transientCov_ofTemp_tendsto_atTop {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3}
    (hg : g ≠ 0) (φ : SchwartzMap Vec3 ℝ) (hφ : (∫ x : Vec3, φ x) ≠ 0) :
    Tendsto (fun t : ℝ => transientCov D ν g (t, FluidTest.ofTemp φ) (t, FluidTest.ofTemp φ))
      atTop atTop := by
  have hC := (bulk_variance_constant_pos_and_finite_proof D ν g hD hν
    (normSq3_ne_zero_of_ne_zero hg)).2
  have hpos : 0 < bulkVarianceConstant D ν g * (∫ x : Vec3, φ x) ^ 2 := by positivity
  have h := (transientCov_ofTemp_div_sqrt_tendsto hD hν hg φ).pos_mul_atTop hpos
    tendsto_real_sqrt_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht).ne'

/-- The probability of a bounded interval under `N(0, v)`. -/
lemma gaussianReal_real_abs_le {v : ℝ≥0} (hv : v ≠ 0) (M : ℝ) :
    (gaussianReal 0 v).real {x : ℝ | |x| ≤ M} = centeredGaussianBallProb v M := by
  have hset : {x : ℝ | |x| ≤ M} = Icc (-M) M := by
    ext x; simp [abs_le]
  have hv0 : (0 : ℝ) < v := by positivity
  rw [hset, measureReal_def, gaussianReal_apply_eq_integral 0 hv, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg 0 v x)]
  unfold centeredGaussianBallProb
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gaussianPDFReal, sub_zero]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  norm_num

end HardSphereFluctuations.Proofs.BulkField.Growth
