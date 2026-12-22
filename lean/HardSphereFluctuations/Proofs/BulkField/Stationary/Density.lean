-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
import HardSphereFluctuations.Proofs.BulkHeatAndPath
import HardSphereFluctuations.Proofs.BulkSpectra
import HardSphereFluctuations.Proofs.BulkField.Stationary.Kernel
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrability in wave-number space for tests of integral zero

A Schwartz test of integral zero satisfies `|φ̂(k)|² (1 + |k|²) ≤ K |k|²`, and the weight
`1 / (|k|² (1 + |k|²))` is integrable in dimension three. This gives all the integrals over `k` in the
stationary covariance and the exchange of the integrals over `k` and the ages.
-/

namespace HardSphereFluctuations.Proofs.BulkField.Stat

open MeasureTheory Filter Topology Set

/-! ### The Euclidean square and the weight -/

lemma normSq3_eq_sum_sq (k : Vec3) : normSq3 k = ∑ i : Fin 3, (k i) ^ 2 := by
  simp only [normSq3, dot3]
  exact Finset.sum_congr rfl fun i _ => (sq (k i)).symm

lemma normSq3_nonneg_bf (k : Vec3) : 0 ≤ normSq3 k := by
  rw [normSq3_eq_sum_sq]; positivity

lemma sq_norm_le_normSq3 (k : Vec3) : ‖k‖ ^ 2 ≤ normSq3 k := by
  rw [normSq3_eq_sum_sq]
  have h : ‖k‖ ≤ Real.sqrt (∑ i : Fin 3, (k i) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun i => (k i) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖k‖ ^ 2 ≤ Real.sqrt (∑ i : Fin 3, (k i) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (by positivity)

lemma normSq3_le_sq_norm (k : Vec3) : normSq3 k ≤ 3 * ‖k‖ ^ 2 := by
  rw [normSq3_eq_sum_sq]
  calc ∑ i : Fin 3, (k i) ^ 2 ≤ ∑ _i : Fin 3, ‖k‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm k i) 2
    _ = 3 * ‖k‖ ^ 2 := by simp

lemma normSq3_pos_bf {k : Vec3} (hk : k ≠ 0) : 0 < normSq3 k :=
  lt_of_lt_of_le (by have := norm_pos_iff.mpr hk; positivity) (sq_norm_le_normSq3 k)

lemma continuous_normSq3_bf : Continuous (fun k : Vec3 => normSq3 k) := by
  simp_rw [normSq3_eq_sum_sq]; fun_prop

lemma ae_ne_zero_vec3 : ∀ᵐ k : Vec3, k ≠ 0 := by
  have h : (volume : Measure Vec3) {0} = 0 := measure_singleton 0
  exact measure_eq_zero_iff_ae_notMem.mp h

/-- The weight `1 / (|k|² (1 + |k|²))` is integrable on `ℝ³`. -/
lemma integrable_weight : Integrable (fun k : Vec3 => (normSq3 k * (1 + normSq3 k))⁻¹) := by
  have hrad : Integrable (fun k : Vec3 => (‖k‖ ^ 2 * (1 + ‖k‖ ^ 2))⁻¹) := by
    rw [integrable_fun_norm_addHaar (volume : Measure Vec3)
      (f := fun y : ℝ => (y ^ 2 * (1 + y ^ 2))⁻¹)]
    refine integrable_inv_one_add_sq.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : (y : ℝ) ≠ 0 := ne_of_gt hy
    simp only [Module.finrank_fin_fun, smul_eq_mul, Nat.add_one_sub_one]
    rw [mul_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 hy0)]
  refine hrad.mono' ?_ ?_
  · exact ((continuous_normSq3_bf.measurable.mul
      (continuous_const.add continuous_normSq3_bf).measurable).inv).aestronglyMeasurable
  · filter_upwards [ae_ne_zero_vec3] with k hk
    have h1 : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have h2 := sq_norm_le_normSq3 k
    have h3 : 0 ≤ normSq3 k := normSq3_nonneg_bf k
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (mul_le_mul h2 (by linarith) (by positivity) h3)

/-! ### Fourier transforms of tests -/

lemma norm_cexp_phase (θ : ℝ) : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_dot3_right (k : Vec3) : Continuous fun x : Vec3 => dot3 k x := by
  unfold dot3; fun_prop

lemma continuous_dot3_left (x : Vec3) : Continuous fun k : Vec3 => dot3 k x := by
  unfold dot3; fun_prop

lemma fourierTransform3D_norm_le (φ : Vec3 → ℝ) (k : Vec3) :
    ‖fourierTransform3D φ k‖ ≤ ∫ x : Vec3, |φ x| := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun x => ?_))
  dsimp only
  rw [norm_mul, norm_cexp_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma fourierTransform3D_continuous_bf {φ : Vec3 → ℝ} (hφ : Integrable φ) :
    Continuous (fourierTransform3D φ) := by
  refine continuous_of_dominated (bound := fun x => |φ x|) (fun k => ?_) (fun k => ?_) hφ.abs ?_
  · exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_dot3_right k))).neg).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable)
  · refine .of_forall fun x => ?_
    rw [norm_mul, norm_cexp_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
  · refine .of_forall fun x => ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_dot3_left x))).neg).mul continuous_const

lemma fluidTest_φ_integrable (f : FluidTest) : Integrable f.φ := f.temp.integrable

lemma schwartz_first_moment (φ : SchwartzMap Vec3 ℝ) :
    Integrable (fun x : Vec3 => norm3 x * |φ x|) := by
  have h := (φ.integrable_pow_mul volume 1).const_mul (Real.sqrt 3)
  refine h.mono' ?_ (.of_forall fun x => ?_)
  · exact ((Real.continuous_sqrt.comp continuous_normSq3_bf).mul
      φ.continuous.abs).aestronglyMeasurable
  · have h3 : norm3 x ≤ Real.sqrt 3 * ‖x‖ := by
      unfold norm3
      calc Real.sqrt (normSq3 x) ≤ Real.sqrt (3 * ‖x‖ ^ 2) := Real.sqrt_le_sqrt (normSq3_le_sq_norm x)
        _ = Real.sqrt 3 * ‖x‖ := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg x)]
    have h0 : 0 ≤ norm3 x := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (by positivity), pow_one, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

/-- On tests of integral zero `|φ̂(k)|² (1 + |k|²) ≤ K |k|²`. -/
lemma meanZero_ft_bound {f : FluidTest} (hf : f.MeanZero) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : Vec3,
      ‖fourierTransform3D f.φ k‖ ^ 2 * (1 + normSq3 k) ≤ K * normSq3 k := by
  refine ⟨(∫ x : Vec3, norm3 x * |f.φ x|) ^ 2 + (∫ x : Vec3, |f.φ x|) ^ 2, by positivity,
    fun k => ?_⟩
  have h1 : ‖fourierTransform3D f.φ k‖ ^ 2 ≤ (∫ x : Vec3, norm3 x * |f.φ x|) ^ 2 * normSq3 k :=
    mean_zero_fourier_first_moment_bound f.φ (fluidTest_φ_integrable f) hf
      (schwartz_first_moment f.temp) k
  have h2 : ‖fourierTransform3D f.φ k‖ ^ 2 ≤ (∫ x : Vec3, |f.φ x|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (fourierTransform3D_norm_le f.φ k) 2
  have h3 := mul_le_mul_of_nonneg_right h2 (normSq3_nonneg_bf k)
  linarith

/-- `|φ̂(k)|² / |k|⁴` is integrable on tests of integral zero. -/
lemma meanZero_integrable_ft_sq_div {f : FluidTest} (hf : f.MeanZero) :
    Integrable (fun k : Vec3 => ‖fourierTransform3D f.φ k‖ ^ 2 / normSq3 k ^ 2) := by
  obtain ⟨K, hK, hb⟩ := meanZero_ft_bound hf
  refine (integrable_weight.const_mul K).mono' ?_ ?_
  · exact (((fourierTransform3D_continuous_bf (fluidTest_φ_integrable f)).norm.pow 2).measurable.div
      (continuous_normSq3_bf.pow 2).measurable).aestronglyMeasurable
  · filter_upwards [ae_ne_zero_vec3] with k hk
    have hq := normSq3_pos_bf hk
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
      (by positivity)]
    have := mul_le_mul_of_nonneg_right (hb k) hq.le
    nlinarith

lemma abs_testPairHat_le (φ ψ : Vec3 → ℝ) (k : Vec3) :
    |testPairHat φ ψ k| ≤ ‖fourierTransform3D φ k‖ ^ 2 + ‖fourierTransform3D ψ k‖ ^ 2 := by
  have h1 : |testPairHat φ ψ k| ≤ ‖fourierTransform3D φ k‖ * ‖fourierTransform3D ψ k‖ := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖fourierTransform3D φ k‖ - ‖fourierTransform3D ψ k‖),
    sq_nonneg ‖fourierTransform3D φ k‖, sq_nonneg ‖fourierTransform3D ψ k‖]

lemma continuous_testPairHat {φ ψ : Vec3 → ℝ} (hφ : Integrable φ) (hψ : Integrable ψ) :
    Continuous (testPairHat φ ψ) :=
  Complex.continuous_re.comp ((fourierTransform3D_continuous_bf hφ).mul
    (Complex.continuous_conj.comp (fourierTransform3D_continuous_bf hψ)))

lemma integrable_testPairHat_div {f₁ f₂ : FluidTest} (h₁ : f₁.MeanZero) (h₂ : f₂.MeanZero) :
    Integrable (fun k : Vec3 => testPairHat f₁.φ f₂.φ k / normSq3 k ^ 2) := by
  refine ((meanZero_integrable_ft_sq_div h₁).add (meanZero_integrable_ft_sq_div h₂)).mono' ?_
    (.of_forall fun k => ?_)
  · exact ((continuous_testPairHat (fluidTest_φ_integrable f₁) (fluidTest_φ_integrable f₂)).measurable.div
      (continuous_normSq3_bf.pow 2).measurable).aestronglyMeasurable
  · rw [Pi.add_apply, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (normSq3 k)), ← add_div]
    exact div_le_div_of_nonneg_right (abs_testPairHat_le _ _ k) (sq_nonneg _)

/-! ### The projected gradient -/

lemma measurable_transverseProj (g : Vec3) (i : Fin 3) :
    Measurable fun k : Vec3 => transverseProj k g i := by
  unfold transverseProj
  exact measurable_const.sub (((continuous_dot3_left g).measurable.div
    continuous_normSq3_bf.measurable).mul (measurable_pi_apply i))

lemma measurable_normSq3_transverseProj (g : Vec3) :
    Measurable fun k : Vec3 => normSq3 (transverseProj k g) := by
  simp_rw [normSq3_eq_sum_sq]
  exact Finset.measurable_sum _ fun i _ => (measurable_transverseProj g i).pow_const 2

lemma normSq3_transverseProj_le (k g : Vec3) : normSq3 (transverseProj k g) ≤ normSq3 g := by
  by_cases hk : normSq3 k = 0
  · have h0 : transverseProj k g = g := by funext i; simp [transverseProj, hk]
    rw [h0]
  · have h := (bulk_angular_and_wavelength_scaling_proof 1 1 k g one_pos one_pos hk).1
    have h2 : 0 ≤ (dot3 k g) ^ 2 / normSq3 k := div_nonneg (sq_nonneg _) (normSq3_nonneg_bf k)
    linarith

/-- `Re(φ̂ conj ψ̂) |P_k g|² / |k|⁴` is integrable. -/
lemma integrable_testPairHat_proj_div {f₁ f₂ : FluidTest} (h₁ : f₁.MeanZero) (h₂ : f₂.MeanZero)
    (g : Vec3) :
    Integrable (fun k : Vec3 =>
      testPairHat f₁.φ f₂.φ k * normSq3 (transverseProj k g) / normSq3 k ^ 2) := by
  refine ((integrable_testPairHat_div h₁ h₂).abs.const_mul (normSq3 g)).mono' ?_
    (.of_forall fun k => ?_)
  · exact (((continuous_testPairHat (fluidTest_φ_integrable f₁)
      (fluidTest_φ_integrable f₂)).measurable.mul (measurable_normSq3_transverseProj g)).div
      (continuous_normSq3_bf.pow 2).measurable).aestronglyMeasurable
  · have h0 := normSq3_nonneg_bf (transverseProj k g)
    rw [Real.norm_eq_abs, mul_div_right_comm, abs_mul, abs_of_nonneg h0, mul_comm]
    exact mul_le_mul_of_nonneg_right (normSq3_transverseProj_le k g) (abs_nonneg _)

/-! ### Exchange of the integrals over the wave number and the ages -/

/-- Fubini's theorem for a weight `A(k)` and a kernel dominated by `G`. -/
lemma integrable_weight_mul_kernel {α : Type*} [MeasurableSpace α] {m : Measure α} [SFinite m]
    {A : Vec3 → ℝ} {E G : α → Vec3 → ℝ} (hA : Measurable A)
    (hE : Measurable (Function.uncurry E)) (hG : Measurable (Function.uncurry G))
    (hE0 : ∀ p k, 0 ≤ E p k) (hEG : ∀ p k, E p k ≤ G p k)
    (hGi : ∀ᵐ k : Vec3, Integrable (fun p => G p k) m)
    (hc : Integrable (fun k : Vec3 => A k * ∫ p, G p k ∂m)) :
    Integrable (Function.uncurry fun p k => A k * E p k) (m.prod volume) := by
  have hAG : Integrable (Function.uncurry fun p k => A k * G p k) (m.prod volume) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun p k => A k * G p k) (m.prod volume) :=
      ((hA.comp measurable_snd).mul hG).aestronglyMeasurable
    rw [integrable_prod_iff' hm]
    refine ⟨?_, ?_⟩
    · filter_upwards [hGi] with k hk
      exact hk.const_mul (A k)
    · refine hc.abs.congr (.of_forall fun k => ?_)
      have hG0 : ∀ p, 0 ≤ G p k := fun p => (hE0 p k).trans (hEG p k)
      dsimp only [Function.uncurry_apply_pair]
      simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hG0 _)]
      rw [integral_const_mul, abs_mul, abs_of_nonneg (integral_nonneg hG0)]
  refine hAG.mono ((hA.comp measurable_snd).mul hE).aestronglyMeasurable (.of_forall fun z => ?_)
  dsimp only [Function.uncurry_def]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (hE0 _ _),
    Real.norm_of_nonneg ((hE0 z.1 z.2).trans (hEG z.1 z.2))]
  exact mul_le_mul_of_nonneg_left (hEG _ _) (norm_nonneg _)

/-- One age integral: the exchange with the integral over `k`. -/
lemma integral_age_swap {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {A : Vec3 → ℝ} (hA : Measurable A)
    (hAi : Integrable fun k : Vec3 => A k / normSq3 k) (τ : ℝ) :
    ∫ r in Ioi (0 : ℝ), ∫ k : Vec3,
        A k * Real.exp (-(D * normSq3 k * r + ν * normSq3 k * |τ - r|)) =
      ∫ k : Vec3, A k *
        ∫ r in Ioi (0 : ℝ), Real.exp (-(D * normSq3 k * r + ν * normSq3 k * |τ - r|)) := by
  have hq := continuous_normSq3_bf
  have h := integrable_weight_mul_kernel (m := volume.restrict (Ioi (0 : ℝ))) (A := A)
    (E := fun r k => Real.exp (-(D * normSq3 k * r + ν * normSq3 k * |τ - r|)))
    (G := fun r k => Real.exp (-(D * normSq3 k * r))) hA
    (Continuous.measurable (by dsimp only [Function.uncurry_def]; fun_prop))
    (Continuous.measurable (by dsimp only [Function.uncurry_def]; fun_prop))
    (fun _ _ => (Real.exp_pos _).le)
    (fun r k => by
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ ν * normSq3 k * |τ - r| :=
        mul_nonneg (mul_nonneg hν.le (normSq3_nonneg_bf k)) (abs_nonneg _)
      linarith)
    (by
      filter_upwards [ae_ne_zero_vec3] with k hk
      exact integrableOn_exp_neg_Ioi (mul_pos hD (normSq3_pos_bf hk)))
    (by
      refine (hAi.const_mul D⁻¹).congr ?_
      filter_upwards [ae_ne_zero_vec3] with k hk
      rw [integral_exp_neg_Ioi (mul_pos hD (normSq3_pos_bf hk)), mul_inv]
      ring)
  rw [integral_integral_swap h]
  refine integral_congr_ae (.of_forall fun k => ?_)
  exact integral_const_mul _ _

/-- Two age integrals: the exchange with the integral over `k`. -/
lemma integral_age_age_swap {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {A : Vec3 → ℝ} (hA : Measurable A)
    (hAi : Integrable fun k : Vec3 => A k / normSq3 k ^ 2) (τ : ℝ) :
    ∫ r in Ioi (0 : ℝ), ∫ r' in Ioi (0 : ℝ), ∫ k : Vec3,
        A k * Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |(τ - r) + r'|)) =
      ∫ k : Vec3, A k * ∫ r in Ioi (0 : ℝ), ∫ r' in Ioi (0 : ℝ),
        Real.exp (-(D * normSq3 k * (r + r') + ν * normSq3 k * |(τ - r) + r'|)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hq := continuous_normSq3_bf
  have hE : ∀ k : Vec3, k ≠ 0 → Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(D * normSq3 k * p.1)) * Real.exp (-(D * normSq3 k * p.2))) (μ.prod μ) := by
    intro k hk
    have h1 := integrableOn_exp_neg_Ioi (mul_pos hD (normSq3_pos_bf hk))
    exact Integrable.mul_prod h1 h1
  have hle : ∀ (p : ℝ × ℝ) (k : Vec3),
      Real.exp (-(D * normSq3 k * (p.1 + p.2) + ν * normSq3 k * |(τ - p.1) + p.2|)) ≤
      Real.exp (-(D * normSq3 k * p.1)) * Real.exp (-(D * normSq3 k * p.2)) := by
    intro p k
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ ν * normSq3 k * |(τ - p.1) + p.2| :=
      mul_nonneg (mul_nonneg hν.le (normSq3_nonneg_bf k)) (abs_nonneg _)
    linarith
  have h := integrable_weight_mul_kernel (m := μ.prod μ) (A := A)
    (E := fun p k => Real.exp (-(D * normSq3 k * (p.1 + p.2) + ν * normSq3 k * |(τ - p.1) + p.2|)))
    (G := fun p k => Real.exp (-(D * normSq3 k * p.1)) * Real.exp (-(D * normSq3 k * p.2))) hA
    (Continuous.measurable (by dsimp only [Function.uncurry_def]; fun_prop))
    (Continuous.measurable (by dsimp only [Function.uncurry_def]; fun_prop))
    (fun _ _ => (Real.exp_pos _).le) hle
    (by filter_upwards [ae_ne_zero_vec3] with k hk using hE k hk)
    (by
      refine (hAi.const_mul (D⁻¹ * D⁻¹)).congr ?_
      filter_upwards [ae_ne_zero_vec3] with k hk
      rw [integral_prod_mul (μ := μ) (ν := μ) (fun r => Real.exp (-(D * normSq3 k * r)))
        (fun r => Real.exp (-(D * normSq3 k * r))),
        integral_exp_neg_Ioi (mul_pos hD (normSq3_pos_bf hk)), mul_inv]
      ring)
  have hs := integral_integral_swap h
  have hs' := integral_prod _ h.integral_prod_left
  dsimp only [Function.uncurry_apply_pair] at hs'
  rw [hs'] at hs
  refine hs.trans (integral_congr_ae ?_)
  filter_upwards [ae_ne_zero_vec3] with k hk
  rw [integral_const_mul]
  congr 1
  refine integral_prod _ ((hE k hk).mono' ?_ (.of_forall fun p => ?_))
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle p k

end HardSphereFluctuations.Proofs.BulkField.Stat
