-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.FluidRest.Heat
public import HardSphereFluctuations.Defs.RestFluid
import HardSphereFluctuations.Proofs.BulkSpatialFourier
import HardSphereFluctuations.Proofs.BulkVelocityHeatIntegral
import HardSphereFluctuations.Proofs.BulkField.Features.Analysis

@[expose] public section

/-!
# The transform of an element of `H^n(ℝ³)` with integrable values

The heat flow on `H^n` is the convolution with the heat kernel. If the values are integrable, then the transform is
`(2π)^{-3/2} ∫ e^{-i k·x} f(x) dx` for almost every `k`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

lemma expInt_hatFn {n : ℕ} (f : Hs n) (x : Vec3) : expInt (hatFn f) x = ((cF⁻¹ * f.eval x : ℝ) : ℂ) := by
  rw [← expInt_hatFn_re, eval_eq, inv_mul_cancel_left₀ cF_pos.ne']

lemma cF_sq : cF ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
  rw [cF, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-! ### The heat flow is a convolution -/

lemma heatKernel_shift_integrable {a : ℝ} (ha : 0 < a) (x : Vec3) :
    Integrable fun y : Vec3 => heatKernel3D a (x - y) :=
  (BulkVelHeat.heatKernel3D_integrable_vh ha).comp_sub_left x

lemma integral_heatKernel_exp {a : ℝ} (ha : 0 < a) (x k : Vec3) :
    ∫ y : Vec3, ((heatKernel3D a (x - y) : ℝ) : ℂ) * Complex.exp (Complex.I * (dot3 k y : ℂ)) =
      Complex.exp (Complex.I * (dot3 k x : ℂ)) * ((Real.exp (-(a * normSq3 k)) : ℝ) : ℂ) := by
  rw [← BulkVelHeat.fourierTransform3D_heatKernel3D ha k, fourierTransform3D, ← integral_const_mul,
    ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [sub_sub_cancel, dot3_sub_right, ← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  ring

/-- The integrand `p_a(x - y) e^{i k·y} h(k)` is integrable in `(y, k)`. -/
lemma integrable_heat_exp {a : ℝ} (ha : 0 < a) {h : Vec3 → ℂ} (hh : Integrable h) (x : Vec3) :
    Integrable (Function.uncurry fun (y k : Vec3) => ((heatKernel3D a (x - y) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (dot3 k y : ℂ)) * h k)) ((volume : Measure Vec3).prod volume) := by
  have h1 : Integrable (fun q : Vec3 × Vec3 => ((heatKernel3D a (x - q.1) : ℝ) : ℂ) * h q.2)
      ((volume : Measure Vec3).prod volume) := (heatKernel_shift_integrable ha x).ofReal.mul_prod hh
  have he : Continuous fun q : Vec3 × Vec3 => Complex.exp (Complex.I * (dot3 q.2 q.1 : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_dot3_sa.comp continuous_swap)))
  refine (h1.bdd_mul he.aestronglyMeasurable (c := 1) (ae_of_all _ fun q => ?_)).congr (ae_of_all _ fun q => ?_)
  · exact (norm_exp_dot q.2 q.1).le
  · simp only [Function.uncurry]
    ring

lemma heatConv_re {a : ℝ} (ha : 0 < a) {h : Vec3 → ℂ} (hh : Integrable h) (x : Vec3) :
    ∫ y : Vec3, ((heatKernel3D a (x - y) : ℝ) : ℂ) * expInt h y =
      expInt (fun k => ((Real.exp (-(a * normSq3 k)) : ℝ) : ℂ) * h k) x := by
  have h1 : ∀ y : Vec3, ((heatKernel3D a (x - y) : ℝ) : ℂ) * expInt h y =
      ∫ k : Vec3, ((heatKernel3D a (x - y) : ℝ) : ℂ) * (Complex.exp (Complex.I * (dot3 k y : ℂ)) * h k) := fun y => by
    rw [expInt, integral_const_mul]
  simp only [h1]
  rw [integral_integral_swap (integrable_heat_exp ha hh x), expInt]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [← mul_assoc (Complex.exp _), ← integral_heatKernel_exp ha x k, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; ring)

/-- The heat flow on `H^n` is the convolution with the heat kernel. -/
theorem eval_heatS {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (ha : 0 < c * r) (f : Hs n)
    (x : Vec3) : (heatS hc n r f).eval x = heatConv3D (c * r) f.eval x := by
  have h1 : hatFn (heatS hc n r f) =ᵐ[volume]
      fun k => ((Real.exp (-(c * r * normSq3 k)) : ℝ) : ℂ) * hatFn f k := by
    filter_upwards [hatFn_heatS hc r f] with k hk
    rw [hk, heatM_of_nonneg hr]
    congr 4
    ring
  have h2 : ((heatConv3D (c * r) f.eval x : ℝ) : ℂ) =
      (cF : ℂ) * ∫ y : Vec3, ((heatKernel3D (c * r) (x - y) : ℝ) : ℂ) * expInt (hatFn f) y := by
    rw [heatConv3D, ← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have h3 : (cF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cF_pos.ne'
    have h4 : sub3 x y = x - y := rfl
    rw [expInt_hatFn, h4]
    push_cast
    field_simp
  rw [heatConv_re ha (hatFn_integrable hn f), ← expInt_congr h1, expInt_hatFn] at h2
  have h5 := Complex.ofReal_injective ((Complex.ofReal_mul _ _).trans h2.symm)
  rw [← h5, mul_inv_cancel_left₀ cF_pos.ne']

/-! ### Fourier inversion with a Gaussian factor -/

lemma integrable_gauss {a : ℝ} (ha : 0 < a) : Integrable fun k : Vec3 => Real.exp (-(a * normSq3 k)) := by
  have h : (0 : ℝ) < 1 / (4 * a) := by positivity
  have h1 := (BulkVelHeat.heatKernel3D_integrable_vh h).const_mul ((4 * Real.pi * (1 / (4 * a))) ^ (-((3 : ℝ) / 2)))⁻¹
  refine h1.congr (ae_of_all _ fun k => ?_)
  have h2 : (4 * Real.pi * (1 / (4 * a))) ^ (-((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  dsimp only
  rw [heatKernel3D, inv_mul_cancel_left₀ h2]
  congr 1
  field_simp

lemma expInt_gauss {a : ℝ} (ha : 0 < a) (z : Vec3) :
    expInt (fun k => ((Real.exp (-(a * normSq3 k)) : ℝ) : ℂ)) z =
      (((2 * Real.pi) ^ (3 : ℝ) * heatKernel3D a z : ℝ) : ℂ) := by
  have h1 := heatKernel3D_eq_fourier_inversion ha (-z)
  have h2 : heatKernel3D a (-z) = heatKernel3D a z := by rw [heatKernel3D, heatKernel3D, normSq3_neg_sa]
  have h3 : expInt (fun k => ((Real.exp (-(a * normSq3 k)) : ℝ) : ℂ)) z =
      ∫ k : Vec3, (Real.exp (-(a * normSq3 k)) : ℂ) * Complex.exp (-(Complex.I * (dot3 k (-z) : ℂ))) := by
    rw [expInt]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    have h4 : dot3 k (-z) = -dot3 k z := by simp [dot3]
    rw [h4, mul_comm]
    push_cast
    ring_nf
  have h5 : (2 * Real.pi) ^ (3 : ℝ) * (2 * Real.pi) ^ (-(3 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  rw [h2, ← h3] at h1
  rw [Complex.ofReal_mul, h1, ← mul_assoc, ← Complex.ofReal_mul, h5, Complex.ofReal_one, one_mul]

lemma integrable_ft_gauss {a : ℝ} (ha : 0 < a) {F : Vec3 → ℝ} (hF : Integrable F) :
    Integrable fun k : Vec3 => ((Real.exp (-(a * normSq3 k)) : ℝ) : ℂ) * fourierTransform3D F k := by
  refine ((integrable_gauss ha).ofReal.mul_bdd (c := ∫ y : Vec3, |F y|)
    (BulkField.FeatureAux.ft_continuous hF).aestronglyMeasurable (ae_of_all _ fun k => ?_))
  rw [fourierTransform3D]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  rw [norm_mul, BulkField.FeatureAux.fourierKernel_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The inverse transform of `e^{-a |k|²} F̂` is the convolution of `F` with the heat kernel. -/
lemma expInt_ft_gauss {a : ℝ} (ha : 0 < a) {F : Vec3 → ℝ} (hF : Integrable F) (x : Vec3) :
    expInt (fun k => ((Real.exp (-(a * normSq3 k)) : ℝ) : ℂ) * fourierTransform3D F k) x =
      (((2 * Real.pi) ^ (3 : ℝ) * heatConv3D a F x : ℝ) : ℂ) := by
  set g : Vec3 → ℂ := fun k => ((Real.exp (-(a * normSq3 k)) : ℝ) : ℂ) with hg
  have h1 : Integrable (Function.uncurry fun (k y : Vec3) => Complex.exp (Complex.I * (dot3 k (x - y) : ℂ)) *
      (g k * (F y : ℂ))) ((volume : Measure Vec3).prod volume) := by
    have h2 : Integrable (fun q : Vec3 × Vec3 => g q.1 * (F q.2 : ℂ)) ((volume : Measure Vec3).prod volume) :=
      (integrable_gauss ha).ofReal.mul_prod hF.ofReal
    have he : Continuous fun q : Vec3 × Vec3 => Complex.exp (Complex.I * (dot3 q.1 (x - q.2) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_dot3_sa.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)))))
    exact h2.bdd_mul he.aestronglyMeasurable (c := 1) (ae_of_all _ fun q => (norm_exp_dot q.1 (x - q.2)).le)
  have h3 : expInt (fun k => g k * fourierTransform3D F k) x =
      ∫ k : Vec3, ∫ y : Vec3, Complex.exp (Complex.I * (dot3 k (x - y) : ℂ)) * (g k * (F y : ℂ)) := by
    rw [expInt]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [fourierTransform3D, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have h4 : Complex.exp (Complex.I * (dot3 k (x - y) : ℂ)) =
        Complex.exp (Complex.I * (dot3 k x : ℂ)) * Complex.exp (-(Complex.I * (dot3 k y : ℂ))) := by
      rw [← Complex.exp_add, dot3_sub_right]
      push_cast
      ring_nf
    rw [h4]
    ring
  rw [h3, integral_integral_swap h1, heatConv3D, ← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h5 := expInt_gauss ha (x - y)
  have h6 : sub3 x y = x - y := rfl
  dsimp only
  rw [h6, ← mul_assoc, Complex.ofReal_mul, ← h5, expInt, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun k => by dsimp only; ring)

/-! ### The transform of integrable values -/

/-- If the values are integrable, then the transform is the Fourier integral. -/
theorem hatFn_eq_ft {n : ℕ} (hn : 2 ≤ n) (f : Hs n) (hf : Integrable f.eval) :
    hatFn f =ᵐ[volume] fun k => (cF : ℂ) * fourierTransform3D f.eval k := by
  have h1 := integrable_ft_gauss one_pos hf
  set e : Vec3 → ℂ := fun k => ((Real.exp (-(1 * normSq3 k)) : ℝ) : ℂ) with he
  have hm : Measurable fun k => hatFn (heatS (c := 1) zero_le_one n 1 f) k + -(cF : ℂ) * (e k * fourierTransform3D f.eval k) :=
    (hatFn_measurable _).add (measurable_const.mul ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_normSq3_sa).neg)).measurable.mul
      (BulkField.FeatureAux.ft_continuous hf).measurable))
  have hi1 := hatFn_integrable hn (heatS (c := 1) zero_le_one n 1 f)
  have hi2 : Integrable fun k => -(cF : ℂ) * (e k * fourierTransform3D f.eval k) := h1.const_mul _
  have h2 := ae_zero_of_expInt hm (hi1.add hi2) fun x => by
    rw [expInt_add hi1 hi2, expInt_const_mul, expInt_ft_gauss one_pos hf, expInt_hatFn,
      eval_heatS zero_le_one hn zero_le_one (by norm_num) f x, mul_one, neg_mul, ← Complex.ofReal_mul,
      ← sub_eq_add_neg, ← Complex.ofReal_sub, ← Complex.ofReal_zero]
    congr 1
    have h3 : cF * (2 * Real.pi) ^ (3 : ℝ) = cF⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      calc cF * (2 * Real.pi) ^ (3 : ℝ) * cF = cF ^ 2 * (2 * Real.pi) ^ (3 : ℝ) := by ring
        _ = 1 := by rw [cF_sq, ← Real.rpow_add (by positivity)]; norm_num
    rw [← mul_assoc, h3, sub_self]
  filter_upwards [h2, hatFn_heatS (c := 1) zero_le_one 1 f] with k hk hk'
  have h4 : e k ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have h5 : heatM 1 1 k = e k := by rw [heatM_of_nonneg zero_le_one, mul_one]
  rw [hk', h5] at hk
  have h6 : e k * (hatFn f k - (cF : ℂ) * fourierTransform3D f.eval k) = 0 := by
    have hk0 : e k * hatFn f k + -(cF : ℂ) * (e k * fourierTransform3D f.eval k) = 0 := hk
    linear_combination hk0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left h4)

/-- The heat evolution on `H^n`. -/
theorem eval_heatS_eq_heatEvol {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 ≤ r) (f : Hs n) :
    (heatS hc.le n r f).eval = heatEvol (c * r) f.eval := by
  funext x
  rcases hr.eq_or_lt with rfl | hr'
  · rw [heatS_zero, heatEvol, ite_eq_left (by simp)]
  · have h := mul_pos hc hr'
    rw [heatEvol, ite_eq_right (not_le.mpr h), eval_heatS hc.le hn hr h f x]

end HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux
