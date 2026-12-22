-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.KernelBounds.Kernel
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Pointwise bounds of `𝒦 f` and `𝒫 f` for `f` in `Y`
-/

namespace HardSphereFluctuations.Proofs.Background.KernelBoundsAux

open scoped BigOperators
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62.H2 (norm3_nn sq_integral_mul_le)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma freq_mul_norm_sq_le {c : ℝ} {v : Vec3}
    (h : collisionFreq v * (weightM v ^ 8)⁻¹ ≤ c * (weightM v ^ 7)⁻¹) (F : VelY H) :
    collisionFreq v * ‖velFn F v‖ ^ 2 ≤ ‖F‖ ^ 2 * c * (weightM v ^ 7)⁻¹ := by
  calc collisionFreq v * ‖velFn F v‖ ^ 2
      ≤ collisionFreq v * (‖F‖ ^ 2 * (weightM v ^ 8)⁻¹) :=
        mul_le_mul_of_nonneg_left (norm_velFn_sq_le F v) (collisionFreq_pos v).le
    _ = ‖F‖ ^ 2 * (collisionFreq v * (weightM v ^ 8)⁻¹) := by ring
    _ ≤ ‖F‖ ^ 2 * (c * (weightM v ^ 7)⁻¹) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = ‖F‖ ^ 2 * c * (weightM v ^ 7)⁻¹ := by ring

/-! ### The operator `𝒦` -/

lemma aestronglyMeasurable_kernel_smul (F : VelY H) (v : Vec3) :
    AEStronglyMeasurable (fun w : Vec3 => carlemanKernel 1 v w • velFn F w) volume :=
  (measurable_kernel_row v).aestronglyMeasurable.smul (continuous_velFn F).aestronglyMeasurable

lemma integrable_kernel_smul {g : Vec3 → ℝ} (hg : Integrable g) (F : VelY H) (v : Vec3)
    (h : ∀ w, |carlemanKernel 1 v w| * ‖velFn F w‖ ≤ g w) :
    Integrable (fun w : Vec3 => carlemanKernel 1 v w • velFn F w) :=
  hg.mono' (aestronglyMeasurable_kernel_smul F v) (ae_of_all _ fun w => by
    rw [norm_smul, Real.norm_eq_abs]; exact h w)

/-- `m(v)⁴ ‖f(w)‖ ≤ (1 + |v - w|)⁴ ‖f‖_Y`. -/
lemma weight_transfer (F : VelY H) (v w : Vec3) :
    weightM v ^ 4 * ‖velFn F w‖ ≤ (1 + norm3 (sub3 v w)) ^ 4 * ‖F‖ := by
  have hr := norm3_nn (sub3 v w)
  calc weightM v ^ 4 * ‖velFn F w‖
      ≤ (weightM w * (1 + norm3 (sub3 v w))) ^ 4 * ‖velFn F w‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (weightM_pos v).le (weightM_le_mul v w) 4) (norm_nonneg _)
    _ = (1 + norm3 (sub3 v w)) ^ 4 * (weightM w ^ 4 * ‖velFn F w‖) := by ring
    _ ≤ (1 + norm3 (sub3 v w)) ^ 4 * ‖F‖ :=
        mul_le_mul_of_nonneg_left (weight_mul_norm_velFn_le F w) (by positivity)

/-- `m(v)⁴ ‖𝒦 f(v)‖ ≤ C ‖f‖_Y / m(v)`. -/
lemma kernelOp_sup_bound : ∃ C : ℝ, 0 < C ∧ ∀ (F : VelY H) (v : Vec3),
    weightM v ^ 4 * ‖kernelOp (velFn F) v‖ ≤ C * ‖F‖ / weightM v := by
  obtain ⟨C, hC, h⟩ := row_weighted 4
  refine ⟨C, hC, fun F v => ?_⟩
  have hm := pow_pos (weightM_pos v) 4
  have hle : ∀ w : Vec3, ‖weightM v ^ 4 • (carlemanKernel 1 v w • velFn F w)‖ ≤
      |carlemanKernel 1 v w| * (1 + norm3 (sub3 v w)) ^ 4 * ‖F‖ := fun w => by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hm.le, Real.norm_eq_abs]
    calc weightM v ^ 4 * (|carlemanKernel 1 v w| * ‖velFn F w‖)
        = |carlemanKernel 1 v w| * (weightM v ^ 4 * ‖velFn F w‖) := by ring
      _ ≤ |carlemanKernel 1 v w| * ((1 + norm3 (sub3 v w)) ^ 4 * ‖F‖) :=
          mul_le_mul_of_nonneg_left (weight_transfer F v w) (abs_nonneg _)
      _ = |carlemanKernel 1 v w| * (1 + norm3 (sub3 v w)) ^ 4 * ‖F‖ := by ring
  calc weightM v ^ 4 * ‖kernelOp (velFn F) v‖
      = ‖∫ w : Vec3, weightM v ^ 4 • (carlemanKernel 1 v w • velFn F w)‖ := by
        rw [integral_smul, norm_smul, Real.norm_of_nonneg hm.le, kernelOp]
    _ ≤ ∫ w : Vec3, |carlemanKernel 1 v w| * (1 + norm3 (sub3 v w)) ^ 4 * ‖F‖ :=
        norm_integral_le_of_norm_le ((h v).1.mul_const _) (ae_of_all _ hle)
    _ = (∫ w : Vec3, |carlemanKernel 1 v w| * (1 + norm3 (sub3 v w)) ^ 4) * ‖F‖ :=
        integral_mul_const _ _
    _ ≤ C / weightM v * ‖F‖ := mul_le_mul_of_nonneg_right (h v).2 (norm_nonneg F)
    _ = C * ‖F‖ / weightM v := by ring

/-- `‖𝒦 f(v)‖ ≤ C ‖f‖_X`, from the row bound in `L²`. -/
lemma kernelOp_L2_bound : ∃ C : ℝ, 0 < C ∧ ∀ (F : VelY H) (v : Vec3),
    ‖kernelOp (velFn F) v‖ ≤ C * Real.sqrt (normXSq (velFn F)) := by
  obtain ⟨-, -, C, hC, hrow, -⟩ :=
    carleman_kernel_schur_and_local_hs_proof 1 zero_lt_one one_lt_two
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun F v => ?_⟩
  have hF2 : Integrable (fun w : Vec3 => ‖velFn F w‖ ^ 2) :=
    (integrable_weightM_inv_pow.const_mul (‖F‖ ^ 2)).mono'
      ((continuous_velFn F).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact (norm_velFn_sq_le F w).trans
          (mul_le_mul_of_nonneg_left (inv_pow_eight_le w) (by positivity)))
  have hX : 0 ≤ normXSq (velFn F) := integral_nonneg fun w => sq_nonneg _
  have hK2 : Integrable (fun w : Vec3 => |carlemanKernel 1 v w| ^ 2) := by
    simpa only [sq_abs] using (hrow v).1
  have hCS := sq_integral_mul_le (measurable_kernel_row v).norm.aestronglyMeasurable
    (continuous_velFn F).norm.aestronglyMeasurable hK2 hF2
  simp only [Real.norm_eq_abs, sq_abs] at hCS
  have h1 : ‖kernelOp (velFn F) v‖ ≤ ∫ w : Vec3, |carlemanKernel 1 v w| * ‖velFn F w‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_smul, Real.norm_eq_abs]
  rw [← Real.sqrt_mul hC.le]
  refine h1.trans (Real.le_sqrt_of_sq_le (hCS.trans ?_))
  exact mul_le_mul_of_nonneg_right (hrow v).2 hX

/-- `𝒦 f` is continuous: in the variable `z = v - w` the integrand is continuous in `v`. -/
lemma continuous_kernelOp (F : VelY H) : Continuous (fun v => kernelOp (velFn F) v) := by
  have h : (fun v => kernelOp (velFn F) v) =
      fun v => ∫ z : Vec3, carlemanKernel 1 v (v - z) • velFn F (v - z) := by
    funext v
    exact (integral_sub_left_eq_self (fun w => carlemanKernel 1 v w • velFn F w) volume v).symm
  have hs : ∀ v : Vec3, Continuous (fun z : Vec3 => v - z) := fun v =>
    continuous_const.sub continuous_id
  rw [h]
  refine continuous_of_dominated (bound := fun z => kerDom z * ‖F‖) (fun v => ?_) (fun v => ?_)
    (integrable_kerDom.mul_const _) (ae_of_all _ fun z => ?_)
  · exact ((measurable_kernel_row v).comp (hs v).measurable).aestronglyMeasurable.smul
      ((continuous_velFn F).comp (hs v)).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_kernel_le_kerDom v z) (norm_velFn_le F _) (norm_nonneg _)
      ((abs_nonneg _).trans (abs_kernel_le_kerDom v z))
  · exact (continuous_kernel_shift z).smul
      ((continuous_velFn F).comp (continuous_id.sub continuous_const))

/-! ### The projection `𝒫` -/

/-- A bound of all components gives a pointwise bound of `𝒫 f`. -/
lemma norm_invProj_le {C A : ℝ} (hC : ∀ (i : Fin 5) (v : Vec3), |invMode i v| ≤ C * gaussTail v)
    (f : Vec3 → H) (hA : ∀ i : Fin 5, ‖∫ w : Vec3, invMode i w • f w‖ ≤ A) (v : Vec3) :
    ‖invProj f v‖ ≤ 5 * (C * gaussTail v * A) := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
      ‖invMode i v • ∫ w : Vec3, invMode i w • f w‖ ≤ C * gaussTail v * A := fun i _ => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hC i v) (hA i) (norm_nonneg _) ((abs_nonneg _).trans (hC i v))
  refine (norm_sum_le_of_le _ h).trans (le_of_eq ?_)
  simp

/-- `m(v)⁴ ‖𝒫 f(v)‖ ≤ C ‖f‖_Y / m(v)`. -/
lemma invProj_sup_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : VelY H) (v : Vec3),
      weightM v ^ 4 * ‖invProj (velFn F) v‖ ≤ C * ‖F‖ / weightM v := by
  obtain ⟨C, hC, h⟩ := abs_invMode_le
  obtain ⟨C', hC', h'⟩ := weightM_pow_mul_gaussTail_le 5
  have hI : 0 ≤ ∫ w : Vec3, gaussTail w := integral_nonneg fun w => (gaussTail_pos w).le
  refine ⟨5 * C * C * C' * (∫ w : Vec3, gaussTail w) + 1, by positivity, fun F v => ?_⟩
  have hm := weightM_pos v
  have hA : ∀ i : Fin 5, ‖∫ w : Vec3, invMode i w • velFn F w‖ ≤
      C * ‖F‖ * ∫ w : Vec3, gaussTail w := fun i => by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_gaussTail.const_mul _) (ae_of_all _ fun w => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |invMode i w| * ‖velFn F w‖ ≤ C * gaussTail w * ‖F‖ :=
          mul_le_mul (h i w) (norm_velFn_le F w) (norm_nonneg _)
            (mul_nonneg hC.le (gaussTail_pos w).le)
      _ = C * ‖F‖ * gaussTail w := by ring
  rw [le_div_iff₀ hm]
  have hB : 0 ≤ 5 * C * C * ‖F‖ * ∫ w : Vec3, gaussTail w := by positivity
  calc weightM v ^ 4 * ‖invProj (velFn F) v‖ * weightM v
      ≤ weightM v ^ 4 * (5 * (C * gaussTail v * (C * ‖F‖ * ∫ w : Vec3, gaussTail w))) *
          weightM v := by
        refine mul_le_mul_of_nonneg_right ?_ hm.le
        exact mul_le_mul_of_nonneg_left (norm_invProj_le h _ hA v) (by positivity)
    _ = 5 * C * C * ‖F‖ * (∫ w : Vec3, gaussTail w) * (weightM v ^ 5 * gaussTail v) := by ring
    _ ≤ 5 * C * C * ‖F‖ * (∫ w : Vec3, gaussTail w) * C' :=
        mul_le_mul_of_nonneg_left (h' v) hB
    _ = 5 * C * C * C' * (∫ w : Vec3, gaussTail w) * ‖F‖ := by ring
    _ ≤ (5 * C * C * C' * (∫ w : Vec3, gaussTail w) + 1) * ‖F‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg F)

/-- `‖𝒫 f(v)‖² ≤ C e^{-|v|²/8} ‖f‖_X²`. -/
lemma invProj_L2_bound (hint : ∀ F : VelY H, Integrable (fun v => ‖velFn F v‖ ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : VelY H) (v : Vec3),
      ‖invProj (velFn F) v‖ ^ 2 ≤ C * gaussTail v * normXSq (velFn F) := by
  obtain ⟨C, hC, h⟩ := abs_invMode_le
  have hI : 0 ≤ ∫ w : Vec3, gaussTail w := integral_nonneg fun w => (gaussTail_pos w).le
  have hsq : ∀ (i : Fin 5) (w : Vec3), |invMode i w| ^ 2 ≤ C ^ 2 * gaussTail w := fun i w => by
    have hg := gaussTail_pos w
    calc |invMode i w| ^ 2 ≤ (C * gaussTail w) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i w) 2
      _ = C ^ 2 * (gaussTail w * gaussTail w) := by ring
      _ ≤ C ^ 2 * gaussTail w := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left hg.le (gaussTail_le_one w)) (by positivity)
  have hdom : Integrable (fun w : Vec3 => C ^ 2 * gaussTail w) := integrable_gaussTail.const_mul _
  have hmode : ∀ i : Fin 5, Integrable (fun w : Vec3 => |invMode i w| ^ 2) := fun i =>
    hdom.mono' ((continuous_invMode i).abs.pow 2).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hsq i w)
  refine ⟨25 * C ^ 4 * (∫ w : Vec3, gaussTail w) + 1, by positivity, fun F v => ?_⟩
  set X := normXSq (velFn F) with hXdef
  have hX : 0 ≤ X := integral_nonneg fun w => sq_nonneg _
  have hg := gaussTail_pos v
  have hA : ∀ i : Fin 5, ‖∫ w : Vec3, invMode i w • velFn F w‖ ≤
      Real.sqrt (C ^ 2 * (∫ w : Vec3, gaussTail w) * X) := fun i => by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : ‖∫ w : Vec3, invMode i w • velFn F w‖ ≤ ∫ w : Vec3, |invMode i w| * ‖velFn F w‖ := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      simp only [norm_smul, Real.norm_eq_abs]
    have h2 := sq_integral_mul_le (continuous_invMode i).abs.aestronglyMeasurable
      (continuous_velFn F).norm.aestronglyMeasurable (hmode i) (hint F)
    have h3 : (∫ w : Vec3, |invMode i w| ^ 2) ≤ C ^ 2 * ∫ w : Vec3, gaussTail w := by
      rw [← integral_const_mul]; exact integral_mono (hmode i) hdom (hsq i)
    exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2).trans
      (mul_le_mul_of_nonneg_right h3 hX)
  calc ‖invProj (velFn F) v‖ ^ 2
      ≤ (5 * (C * gaussTail v * Real.sqrt (C ^ 2 * (∫ w : Vec3, gaussTail w) * X))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_invProj_le h _ hA v) 2
    _ = 25 * C ^ 2 * gaussTail v ^ 2 *
          Real.sqrt (C ^ 2 * (∫ w : Vec3, gaussTail w) * X) ^ 2 := by ring
    _ = 25 * C ^ 4 * (∫ w : Vec3, gaussTail w) * X * (gaussTail v * gaussTail v) := by
        rw [Real.sq_sqrt (by positivity)]; ring
    _ ≤ 25 * C ^ 4 * (∫ w : Vec3, gaussTail w) * X * gaussTail v :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hg.le (gaussTail_le_one v))
          (by positivity)
    _ ≤ (25 * C ^ 4 * (∫ w : Vec3, gaussTail w) + 1) * gaussTail v * X := by
        nlinarith [mul_nonneg hg.le hX]

end HardSphereFluctuations.Proofs.Background.KernelBoundsAux
