-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MildEstimates.Gradient
import Mathlib.Tactic

@[expose] public section

/-!
# Averages of functions with Gaussian growth

Minkowski's inequality for integrals in `L²`, and the resulting rule: the integral over a parameter of
functions with growth constants `m a` has growth constant `2 ∫ m`. It is used for the time integral
and, with the counting measure, for the sum of the series.
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62

section Minkowski

variable {α X : Type*} [MeasurableSpace α] [MeasurableSpace X] {ν : Measure α} {μ : Measure X}

lemma lintegral_mul_le_of_sq {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {a b : ℝ≥0∞}
    (ha : ∫⁻ x, f x ^ 2 ∂μ ≤ a ^ 2) (hb : ∫⁻ x, g x ^ 2 ∂μ ≤ b ^ 2) :
    ∫⁻ x, f x * g x ∂μ ≤ a * b := by
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  have hroot : ∀ y : ℝ≥0∞, (y ^ 2) ^ (1 / (2 : ℝ)) = y := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hH
  refine hH.trans (mul_le_mul' ?_ ?_)
  · exact (ENNReal.rpow_le_rpow ha (by norm_num)).trans (hroot a).le
  · exact (ENNReal.rpow_le_rpow hb (by norm_num)).trans (hroot b).le

/-- Minkowski's inequality for integrals in `L²`. -/
lemma lintegral_sq_lintegral_le [SFinite ν] [SFinite μ] {φ : α → X → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) {m : α → ℝ≥0∞} (hm : Measurable m)
    (hsq : ∀ a, ∫⁻ x, φ a x ^ 2 ∂μ ≤ m a ^ 2) :
    ∫⁻ x, (∫⁻ a, φ a x ∂ν) ^ 2 ∂μ ≤ (∫⁻ a, m a ∂ν) ^ 2 := by
  have hφa : ∀ a, Measurable (φ a) := fun a => hφ.comp (measurable_const.prodMk measurable_id)
  have hφx : ∀ x, Measurable fun a => φ a x := fun x =>
    hφ.comp (measurable_id.prodMk measurable_const)
  have h1 : ∀ x, (∫⁻ a, φ a x ∂ν) ^ 2 = ∫⁻ a, ∫⁻ c, φ a x * φ c x ∂ν ∂ν := fun x => by
    rw [sq, ← lintegral_mul_const _ (hφx x)]
    exact lintegral_congr fun a => (lintegral_const_mul _ (hφx x)).symm
  have hprod : Measurable fun z : (X × α) × α => φ z.1.2 z.1.1 * φ z.2 z.1.1 :=
    (hφ.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))).mul
      (hφ.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
  have hinner : Measurable (Function.uncurry fun (x : X) (a : α) => ∫⁻ c, φ a x * φ c x ∂ν) :=
    hprod.lintegral_prod_right'
  have hin2 : ∀ a, Measurable (Function.uncurry fun (x : X) (c : α) => φ a x * φ c x) := fun a =>
    ((hφa a).comp measurable_fst).mul (hφ.comp measurable_swap)
  simp only [h1]
  rw [lintegral_lintegral_swap hinner.aemeasurable]
  calc ∫⁻ a, ∫⁻ x, ∫⁻ c, φ a x * φ c x ∂ν ∂μ ∂ν
      ≤ ∫⁻ a, ∫⁻ c, m a * m c ∂ν ∂ν := by
        refine lintegral_mono fun a => ?_
        rw [lintegral_lintegral_swap (hin2 a).aemeasurable]
        exact lintegral_mono fun c => lintegral_mul_le_of_sq (hφa a) (hφa c) (hsq a) (hsq c)
    _ = _ := by
        rw [sq, ← lintegral_mul_const _ hm]
        exact lintegral_congr fun a => lintegral_const_mul _ hm

/-- Minkowski's inequality for integrals of real functions, with integrability. -/
lemma integrable_sq_integral [SFinite ν] [SFinite μ] {φ : α → X → ℝ}
    (hφ : Measurable (Function.uncurry φ)) {m : α → ℝ} (hm0 : ∀ a, 0 ≤ m a) (hm : Measurable m)
    (hmi : Integrable m ν) (hI : ∀ a, Integrable (fun x => φ a x ^ 2) μ)
    (hsq : ∀ a, ∫ x, φ a x ^ 2 ∂μ ≤ m a ^ 2) :
    Integrable (fun x => (∫ a, φ a x ∂ν) ^ 2) μ ∧
      ∫ x, (∫ a, φ a x ∂ν) ^ 2 ∂μ ≤ (∫ a, m a ∂ν) ^ 2 := by
  have hofsq : ∀ y : ℝ, ENNReal.ofReal (y ^ 2) = ‖y‖ₑ ^ 2 := fun y => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hM0 : 0 ≤ ∫ a, m a ∂ν := integral_nonneg hm0
  have hen : Measurable (Function.uncurry fun (a : α) (x : X) => ‖φ a x‖ₑ) := hφ.enorm
  have hkey : ∫⁻ x, (∫⁻ a, ‖φ a x‖ₑ ∂ν) ^ 2 ∂μ ≤ (∫⁻ a, ENNReal.ofReal (m a) ∂ν) ^ 2 := by
    refine lintegral_sq_lintegral_le hen hm.ennreal_ofReal fun a => ?_
    simp only [← hofsq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hI a) (ae_of_all _ fun x => sq_nonneg _),
      ← ENNReal.ofReal_pow (hm0 a)]
    exact ENNReal.ofReal_le_ofReal (hsq a)
  have hbound : ∫⁻ x, ENNReal.ofReal ((∫ a, φ a x ∂ν) ^ 2) ∂μ ≤
      ENNReal.ofReal ((∫ a, m a ∂ν) ^ 2) := by
    rw [ENNReal.ofReal_pow hM0, ofReal_integral_eq_lintegral_ofReal hmi (ae_of_all _ hm0)]
    refine le_trans (lintegral_mono fun x => ?_) hkey
    rw [hofsq]
    exact pow_le_pow_left₀ zero_le (enorm_integral_le_lintegral_enorm _) 2
  have hsm : StronglyMeasurable fun x => ∫ a, φ a x ∂ν :=
    (hφ.comp measurable_swap).stronglyMeasurable.integral_prod_right'
  have hint : Integrable (fun x => (∫ a, φ a x ∂ν) ^ 2) μ := by
    refine ⟨(hsm.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hbound

end Minkowski

section Average

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {H : α → Vec3 → Vec3 → ℝ} {m : α → ℝ}
  {b : ℝ}

/-- Continuity in `(x, v)` of an average, under a Gaussian bound. -/
lemma continuous_average (hmi : Integrable m ν)
    (hc : ∀ a, Continuous (Function.uncurry (H a)))
    (hbd : ∀ a x v, |H a x v| ≤ m a * Real.exp (b * normSq3 v))
    (hHm : ∀ x v, Measurable fun a => H a x v) :
    Continuous (Function.uncurry fun x v => ∫ a, H a x v ∂ν) := by
  have hm0 : ∀ a, 0 ≤ m a := fun a =>
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hbd a 0 0)) (Real.exp_pos _)
  have hE : Continuous fun q : Vec3 × Vec3 => Real.exp (b * normSq3 q.2) := by
    unfold normSq3 dot3
    fun_prop
  refine continuous_iff_continuousAt.mpr fun q₀ => ?_
  refine continuousAt_of_dominated (F := fun (q : Vec3 × Vec3) a => H a q.1 q.2)
    (bound := fun a => m a * (Real.exp (b * normSq3 q₀.2) + 1))
    (Eventually.of_forall fun q => (hHm q.1 q.2).aestronglyMeasurable) ?_ (hmi.mul_const _)
    (ae_of_all _ fun a => (hc a).continuousAt)
  filter_upwards [hE.continuousAt.eventually_lt_const (lt_add_one _)] with q hq
  exact ae_of_all _ fun a => (hbd a q.1 q.2).trans (mul_le_mul_of_nonneg_left hq.le (hm0 a))

lemma abs_average_le (hmi : Integrable m ν)
    (hbd : ∀ a x v, |H a x v| ≤ m a * Real.exp (b * normSq3 v)) (x v : Vec3) :
    |∫ a, H a x v ∂ν| ≤ (∫ a, m a ∂ν) * Real.exp (b * normSq3 v) := by
  rw [← integral_mul_const]
  exact abs_integral_le_of_le (hmi.mul_const _) fun a => hbd a x v

/-- The average of functions with growth constants `m a` has growth constant `2 ∫ m`, and its gradient
is the average of the gradients. -/
lemma growth_average [SFinite ν] (hmi : Integrable m ν) (hmm : Measurable m)
    (hH : ∀ a, HasGaussianGrowth b (m a) (H a))
    (hHm : Measurable fun q : α × Vec3 × Vec3 => H q.1 q.2.1 q.2.2)
    (hGm : ∀ j, Measurable fun q : α × Vec3 × Vec3 => gradX (H q.1) j q.2.1 q.2.2) :
    HasGaussianGrowth b (2 * ∫ a, m a ∂ν) (fun x v => ∫ a, H a x v ∂ν) ∧
      ∀ j x v, gradX (fun x v => ∫ a, H a x v ∂ν) j x v = ∫ a, gradX (H a) j x v ∂ν := by
  have hm0 : ∀ a, 0 ≤ m a := fun a => growth_nonneg (hH a)
  have hI0 : 0 ≤ ∫ a, m a ∂ν := integral_nonneg hm0
  have hHx : ∀ x v, Measurable fun a => H a x v := fun x v =>
    hHm.comp (f := fun a : α => (a, x, v)) (by fun_prop)
  have hGx : ∀ j x v, Measurable fun a => gradX (H a) j x v := fun j x v =>
    (hGm j).comp (f := fun a : α => (a, x, v)) (by fun_prop)
  have hHv : ∀ v, Measurable (Function.uncurry fun (a : α) (x : Vec3) => H a x v) := fun v =>
    hHm.comp (f := fun q : α × Vec3 => (q.1, q.2, v)) (by fun_prop)
  have hGv : ∀ j v, Measurable (Function.uncurry fun (a : α) (x : Vec3) => gradX (H a) j x v) :=
    fun j v => (hGm j).comp (f := fun q : α × Vec3 => (q.1, q.2, v)) (by fun_prop)
  have hd : ∀ v x, HasFDerivAt (fun y => ∫ a, H a y v ∂ν)
      (coordForm fun j => ∫ a, gradX (H a) j x v ∂ν) x := fun v x =>
    hasFDerivAt_integral_coordForm (f := fun a y => H a y v) (g := fun j a y => gradX (H a) j y v)
      (hmi.mul_const (Real.exp (b * normSq3 v))) (fun y => (hHx y v).aestronglyMeasurable)
      (fun j y => (hGx j y v).aestronglyMeasurable) (fun a y => (hH a).bound y v)
      (fun j a y => (hH a).bound_grad j y v) (fun a y => hasFDerivAt_gradX ((hH a).contDiff v) y) x
  have hgrad : ∀ j x v, gradX (fun x v => ∫ a, H a x v ∂ν) j x v = ∫ a, gradX (H a) j x v ∂ν :=
    fun j x v => gradX_eq_of_hasFDerivAt (h := fun x v => ∫ a, H a x v ∂ν) (hd v x) j
  have hcG : ∀ j, Continuous (Function.uncurry fun x v => ∫ a, gradX (H a) j x v ∂ν) := fun j =>
    continuous_average (H := fun a => gradX (H a) j) hmi (fun a => (hH a).continuous_grad j)
      (fun a => (hH a).bound_grad j) (hGx j)
  have hle : ∀ v : Vec3, (∫ a, m a ∂ν) * Real.exp (b * normSq3 v) ≤
      2 * (∫ a, m a ∂ν) * Real.exp (b * normSq3 v) := fun v =>
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hsq0 : ∀ φ : Vec3 → ℝ, 0 ≤ ∫ x : Vec3, φ x ^ 2 := fun φ =>
    integral_nonneg fun x => sq_nonneg _
  have hmE : ∀ v : Vec3, Measurable fun a => m a * Real.exp (b * normSq3 v) := fun v =>
    hmm.mul_const _
  have hmE0 : ∀ (v : Vec3) a, 0 ≤ m a * Real.exp (b * normSq3 v) := fun v a =>
    mul_nonneg (hm0 a) (Real.exp_pos _).le
  have hS0 : ∀ v : Vec3, Integrable (fun x => (∫ a, H a x v ∂ν) ^ 2) ∧
      ∫ x : Vec3, (∫ a, H a x v ∂ν) ^ 2 ≤ (∫ a, m a * Real.exp (b * normSq3 v) ∂ν) ^ 2 := fun v =>
    integrable_sq_integral (hHv v) (hmE0 v) (hmE v) (hmi.mul_const _)
      (fun a => (hH a).integrable_sq v) fun a =>
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hsq0 _)).trans ((hH a).bound_sq v)
  have hSj : ∀ (j : Fin 3) (v : Vec3), Integrable (fun x => (∫ a, gradX (H a) j x v ∂ν) ^ 2) ∧
      ∫ x : Vec3, (∫ a, gradX (H a) j x v ∂ν) ^ 2 ≤
        (∫ a, m a * Real.exp (b * normSq3 v) ∂ν) ^ 2 := fun j v =>
    integrable_sq_integral (hGv j v) (hmE0 v) (hmE v) (hmi.mul_const _)
      (fun a => (hH a).integrable_sq_grad j v) fun a =>
        ((Finset.single_le_sum (f := fun j : Fin 3 => ∫ x : Vec3, gradX (H a) j x v ^ 2)
          (fun j _ => hsq0 _) (Finset.mem_univ j)).trans
            (le_add_of_nonneg_left (hsq0 _))).trans ((hH a).bound_sq v)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hgrad⟩
  · exact continuous_average hmi (fun a => (hH a).continuous) (fun a => (hH a).bound) hHx
  · exact fun v => contDiff_of_hasFDerivAt (hd v) fun j =>
      (hcG j).comp (continuous_id.prodMk continuous_const)
  · intro j
    have h1 : Function.uncurry (gradX (fun x v => ∫ a, H a x v ∂ν) j) =
        Function.uncurry fun x v => ∫ a, gradX (H a) j x v ∂ν := funext fun q => hgrad j q.1 q.2
    rw [h1]
    exact hcG j
  · exact fun x v => (abs_average_le hmi (fun a => (hH a).bound) x v).trans (hle v)
  · intro j x v
    rw [hgrad]
    exact (abs_average_le (H := fun a => gradX (H a) j) hmi (fun a => (hH a).bound_grad j) x v).trans
      (hle v)
  · exact fun v => (hS0 v).1
  · intro j v
    simp only [hgrad]
    exact (hSj j v).1
  · intro v
    simp only [hgrad, Fin.sum_univ_three]
    have h0 := (hS0 v).2
    have h1 := (hSj 0 v).2
    have h2 := (hSj 1 v).2
    have h3 := (hSj 2 v).2
    rw [integral_mul_const] at h0 h1 h2 h3
    calc _ ≤ 4 * ((∫ a, m a ∂ν) * Real.exp (b * normSq3 v)) ^ 2 := by linarith
      _ = _ := by ring

end Average

end HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
