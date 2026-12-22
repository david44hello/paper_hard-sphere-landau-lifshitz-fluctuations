-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.KineticField
public import HardSphereFluctuations.Lemma62.AdjointSpaces
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

@[expose] public section

/-!
# Gradients in `x` as coordinate forms

A derivative on `ℝ³` is written as the linear form of its three partial derivatives. This gives one
rule for the gradient of a parametric integral, and the elementary rules for `HasGaussianGrowth`:
monotonicity, translation along the free flight, multiplication by a constant.
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62

/-- The linear form `y ↦ ∑ j, c j * y j`. -/
noncomputable def coordForm : (Fin 3 → ℝ) →L[ℝ] (Vec3 →L[ℝ] ℝ) :=
  ∑ j : Fin 3, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)

lemma coordForm_apply (c : Fin 3 → ℝ) (y : Vec3) : coordForm c y = ∑ j : Fin 3, c j * y j := by
  simp [coordForm]

lemma coordForm_single (c : Fin 3 → ℝ) (j : Fin 3) : coordForm c (Pi.single j (1 : ℝ)) = c j := by
  simp [coordForm_apply, Pi.single_apply]

lemma coordForm_eq (A : Vec3 →L[ℝ] ℝ) :
    coordForm (fun j => A (Pi.single j (1 : ℝ))) = A := by
  ext y
  rw [coordForm_apply]
  conv_rhs => rw [pi_eq_sum_univ' y, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

lemma norm_coordForm_le {c : Fin 3 → ℝ} {m : ℝ} (hc : ∀ j, |c j| ≤ m) : ‖coordForm c‖ ≤ 3 * m := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (hc 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [coordForm_apply]
  calc ‖∑ j : Fin 3, c j * y j‖ ≤ ∑ j : Fin 3, ‖c j * y j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, m * ‖y‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hc j) (norm_le_pi_norm y j) (norm_nonneg _) hm
    _ = 3 * m * ‖y‖ := by simp [mul_assoc]

lemma abs_integral_le_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hg : Integrable g μ) (hfg : ∀ a, |f a| ≤ g a) : |∫ a, f a ∂μ| ≤ ∫ a, g a ∂μ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hg (ae_of_all _ fun a => by
    rw [Real.norm_eq_abs]
    exact hfg a)

/-! ### Gradients and derivatives -/

lemma hasFDerivAt_gradX {h : Vec3 → Vec3 → ℝ} {v : Vec3}
    (hh : ContDiff ℝ 1 fun x : Vec3 => h x v) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => h y v) (coordForm fun j => gradX h j x v) x := by
  have h1 := ((hh.differentiable one_ne_zero) x).hasFDerivAt
  have h2 : (coordForm fun j => gradX h j x v) = fderiv ℝ (fun y : Vec3 => h y v) x :=
    coordForm_eq _
  rwa [h2]

lemma gradX_eq_of_hasFDerivAt {h : Vec3 → Vec3 → ℝ} {v x : Vec3} {c : Fin 3 → ℝ}
    (H : HasFDerivAt (fun y : Vec3 => h y v) (coordForm c) x) (j : Fin 3) :
    gradX h j x v = c j := by
  unfold gradX
  rw [H.fderiv, coordForm_single]

lemma contDiff_of_hasFDerivAt {φ : Vec3 → ℝ} {G : Fin 3 → Vec3 → ℝ}
    (H : ∀ x, HasFDerivAt φ (coordForm fun j => G j x) x) (hG : ∀ j, Continuous (G j)) :
    ContDiff ℝ 1 φ := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (H x).differentiableAt, ?_⟩
  have h1 : fderiv ℝ φ = fun x => coordForm fun j => G j x := funext fun x => (H x).fderiv
  rw [h1]
  exact coordForm.continuous.comp (continuous_pi hG)

/-- The gradient of a parametric integral, under one integrable bound for the integrand and its
partial derivatives. -/
lemma hasFDerivAt_integral_coordForm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → Vec3 → ℝ} {g : Fin 3 → α → Vec3 → ℝ} {bound : α → ℝ} (hbi : Integrable bound μ)
    (hfm : ∀ x, AEStronglyMeasurable (fun a => f a x) μ)
    (hgm : ∀ j x, AEStronglyMeasurable (fun a => g j a x) μ)
    (hfb : ∀ a x, |f a x| ≤ bound a) (hgb : ∀ j a x, |g j a x| ≤ bound a)
    (hd : ∀ a x, HasFDerivAt (f a) (coordForm fun j => g j a x) x) (x : Vec3) :
    HasFDerivAt (fun y => ∫ a, f a y ∂μ) (coordForm fun j => ∫ a, g j a x ∂μ) x := by
  have hgi : ∀ j, Integrable (fun a => g j a x) μ := fun j =>
    hbi.mono' (hgm j x) (ae_of_all _ fun a => hgb j a x)
  have hgI : Integrable (fun a => fun j => g j a x) μ := Integrable.of_eval hgi
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (s := univ)
    (F := fun y a => f a y) (F' := fun y a => coordForm fun j => g j a y) (x₀ := x)
    (bound := fun a => 3 * bound a) univ_mem (Eventually.of_forall fun y => hfm y)
    (hbi.mono' (hfm x) (ae_of_all _ fun a => hfb a x))
    (coordForm.continuous.comp_aestronglyMeasurable hgI.aestronglyMeasurable)
    (ae_of_all _ fun a y _ => norm_coordForm_le fun j => hgb j a y) (hbi.const_mul 3)
    (ae_of_all _ fun a y _ => hd a y)
  have hval : ∫ a, coordForm (fun j => g j a x) ∂μ = coordForm fun j => ∫ a, g j a x ∂μ := by
    rw [ContinuousLinearMap.integral_comp_comm coordForm hgI]
    congr 1
    funext j
    exact eval_integral hgi j
  rwa [hval] at hmain

/-! ### Elementary rules for Gaussian growth -/

section Rules

variable {b b' C C' : ℝ} {f : Vec3 → Vec3 → ℝ}

lemma growth_nonneg (h : HasGaussianGrowth b C f) : 0 ≤ C := by
  have h1 := (abs_nonneg _).trans (h.bound 0 0)
  exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)

lemma growth_mono (h : HasGaussianGrowth b C f) (hb : b ≤ b') (hC : C ≤ C') :
    HasGaussianGrowth b' C' f := by
  have h0 := growth_nonneg h
  have hle : ∀ v : Vec3, C * Real.exp (b * normSq3 v) ≤ C' * Real.exp (b' * normSq3 v) := fun v =>
    mul_le_mul hC (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Spaces.normSq3_nonneg v)))
      (Real.exp_pos _).le (h0.trans hC)
  exact ⟨h.continuous, h.contDiff, h.continuous_grad, fun x v => (h.bound x v).trans (hle v),
    fun j x v => (h.bound_grad j x v).trans (hle v), h.integrable_sq, h.integrable_sq_grad,
    fun v => (h.bound_sq v).trans
      (pow_le_pow_left₀ (mul_nonneg h0 (Real.exp_pos _).le) (hle v) 2)⟩

lemma gradX_shift (f : Vec3 → Vec3 → ℝ) (c : ℝ) (j : Fin 3) (x v : Vec3) :
    gradX (fun y u => f (y + c • u) u) j x v = gradX f j (x + c • v) v := by
  unfold gradX
  rw [fderiv_comp_add_right (f := fun y : Vec3 => f y v) (c • v)]

lemma growth_shift (h : HasGaussianGrowth b C f) (c : ℝ) :
    HasGaussianGrowth b C fun x v => f (x + c • v) v := by
  have hmap : Continuous fun q : Vec3 × Vec3 => (q.1 + c • q.2, q.2) := by fun_prop
  refine ⟨h.continuous.comp hmap, fun v => (h.contDiff v).comp (contDiff_id.add contDiff_const),
    fun j => ?_, fun x v => h.bound _ v, fun j x v => ?_, fun v => ?_, fun j v => ?_, fun v => ?_⟩
  · have h1 : Function.uncurry (gradX (fun x v => f (x + c • v) v) j) =
        fun q : Vec3 × Vec3 => Function.uncurry (gradX f j) (q.1 + c • q.2, q.2) := by
      funext q
      exact gradX_shift f c j q.1 q.2
    rw [h1]
    exact (h.continuous_grad j).comp hmap
  · rw [gradX_shift]
    exact h.bound_grad j _ v
  · exact (h.integrable_sq v).comp_add_right (c • v)
  · simp only [gradX_shift]
    exact (h.integrable_sq_grad j v).comp_add_right (c • v)
  · simp only [gradX_shift]
    rw [integral_add_right_eq_self (fun y : Vec3 => f y v ^ 2) (c • v)]
    rw [Finset.sum_congr rfl fun j _ =>
      integral_add_right_eq_self (fun y : Vec3 => gradX f j y v ^ 2) (c • v)]
    exact h.bound_sq v

lemma gradX_const_mul (hf : ∀ v, ContDiff ℝ 1 fun x : Vec3 => f x v) (c : ℝ) (j : Fin 3)
    (x v : Vec3) : gradX (fun y u => c * f y u) j x v = c * gradX f j x v := by
  unfold gradX
  rw [fderiv_const_mul (((hf v).differentiable one_ne_zero) x)]
  rfl

lemma growth_const_mul (h : HasGaussianGrowth b C f) (c : ℝ) :
    HasGaussianGrowth b (|c| * C) fun x v => c * f x v := by
  have hg := gradX_const_mul h.contDiff c
  refine ⟨continuous_const.mul h.continuous, fun v => contDiff_const.mul (h.contDiff v),
    fun j => ?_, fun x v => ?_, fun j x v => ?_, fun v => ?_, fun j v => ?_, fun v => ?_⟩
  · have h1 : Function.uncurry (gradX (fun x v => c * f x v) j) =
        fun q : Vec3 × Vec3 => c * Function.uncurry (gradX f j) q := funext fun q => hg j q.1 q.2
    rw [h1]
    exact continuous_const.mul (h.continuous_grad j)
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound x v) (abs_nonneg c)
  · rw [hg, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bound_grad j x v) (abs_nonneg c)
  · simp only [mul_pow]
    exact (h.integrable_sq v).const_mul _
  · simp only [hg, mul_pow]
    exact (h.integrable_sq_grad j v).const_mul _
  · simp only [hg, mul_pow, integral_const_mul]
    rw [← Finset.mul_sum, ← mul_add, sq_abs, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (h.bound_sq v) (sq_nonneg c)

end Rules

end HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
