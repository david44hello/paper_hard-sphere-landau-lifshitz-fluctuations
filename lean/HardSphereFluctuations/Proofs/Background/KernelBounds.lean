-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.Setting
import HardSphereFluctuations.Proofs.Background.KernelBounds.Kernel
import HardSphereFluctuations.Proofs.Background.KernelBounds.Operators
import HardSphereFluctuations.Proofs.Background.KernelBounds.Weights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The linear collision operator, the invariant projection and the weights: (4.7)
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open KernelBoundsAux

/-- Every `f` in `Y` is in `L²(λ dv)`, since `∫ λ m⁻⁸ dv < ∞`. -/
theorem velFn_sq_integrable (F : VelY H) :
    Integrable (fun v => ‖velFn F v‖ ^ 2) ∧ Integrable (fun v => collisionFreq v * ‖velFn F v‖ ^ 2) := by
  have hcont : Continuous (fun v => ‖velFn F v‖ ^ 2) := (continuous_velFn F).norm.pow 2
  obtain ⟨c, hc, h⟩ := freq_mul_inv_le
  constructor
  · refine (integrable_weightM_inv_pow.const_mul (‖F‖ ^ 2)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (norm_velFn_sq_le F v).trans
      (mul_le_mul_of_nonneg_left (inv_pow_eight_le v) (by positivity))
  · refine (integrable_weightM_inv_pow.const_mul (‖F‖ ^ 2 * c)).mono'
      (continuous_freq.mul hcont).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (collisionFreq_pos v).le (by positivity))]
    exact freq_mul_norm_sq_le (h v) F

/-- `‖f‖_X` and `‖f‖_{X_λ}` are at most a constant times `‖f‖_Y`. -/
theorem norms_le_normY : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : VelY H,
    normXSq (velFn F) ≤ C * ‖F‖ ^ 2 ∧ normXlSq (velFn F) ≤ C * ‖F‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := freq_mul_inv_le
  have hI : 0 ≤ ∫ v : Vec3, (weightM v ^ 7)⁻¹ :=
    integral_nonneg fun v => inv_nonneg.mpr (pow_nonneg (weightM_pos v).le 7)
  refine ⟨(1 + c) * ∫ v : Vec3, (weightM v ^ 7)⁻¹, by positivity, fun F => ?_⟩
  have hF : 0 ≤ ‖F‖ ^ 2 * ∫ v : Vec3, (weightM v ^ 7)⁻¹ := by positivity
  constructor
  · have h1 : normXSq (velFn F) ≤ ∫ v : Vec3, ‖F‖ ^ 2 * (weightM v ^ 7)⁻¹ :=
      integral_mono (velFn_sq_integrable F).1 (integrable_weightM_inv_pow.const_mul _) fun v =>
        (norm_velFn_sq_le F v).trans
          (mul_le_mul_of_nonneg_left (inv_pow_eight_le v) (by positivity))
    rw [integral_const_mul] at h1
    nlinarith
  · have h1 : normXlSq (velFn F) ≤ ∫ v : Vec3, ‖F‖ ^ 2 * c * (weightM v ^ 7)⁻¹ :=
      integral_mono (velFn_sq_integrable F).2 (integrable_weightM_inv_pow.const_mul _) fun v =>
        freq_mul_norm_sq_le (h v) F
    rw [integral_const_mul] at h1
    nlinarith

/-- The integrals that define `𝒦 f` and `Γ(f, g)` converge for `f`, `g` in `Y`. -/
theorem kernelOp_integrable [CompleteSpace H] (F : VelY H) (v : Vec3) :
    Integrable (fun w : Vec3 => carlemanKernel 1 v w • velFn F w) := by
  obtain ⟨C, -, h⟩ := row_weighted 0
  have h1 := (h v).1
  simp only [pow_zero, mul_one] at h1
  exact integrable_kernel_smul (h1.mul_const ‖F‖) F v fun w =>
    mul_le_mul_of_nonneg_left (norm_velFn_le F w) (abs_nonneg _)

/-- The row bound of the kernel (3.3) at `b = 1` with a polynomial weight in `|v - w|`. -/
theorem kernel_row_weighted (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec3,
    Integrable (fun w : Vec3 => |carlemanKernel 1 v w| * (1 + norm3 (sub3 v w)) ^ n) ∧
      (∫ w : Vec3, |carlemanKernel 1 v w| * (1 + norm3 (sub3 v w)) ^ n) ≤ C / weightM v := by
  obtain ⟨C, hC, h⟩ := row_weighted n
  exact ⟨C, hC.le, h⟩

/-- `𝒦` is a bounded operator on `Y`, and for every `δ > 0` its norm is `C_δ ‖f‖_X + δ ‖f‖_Y`. This is
stronger than (4.7), which has the factor `λ⁻¹` on the left. -/
theorem kernelOp_on_Y [CompleteSpace H] : ∃ K : VelY H →L[ℝ] VelY H,
    (∀ (F : VelY H) (v : Vec3), velFn (K F) v = kernelOp (velFn F) v) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ F : VelY H,
      ‖K F‖ ≤ C * Real.sqrt (normXSq (velFn F)) + δ * ‖F‖ := by
  obtain ⟨C, hC, hsup⟩ := kernelOp_sup_bound (H := H)
  obtain ⟨C₂, hC₂, hL2⟩ := kernelOp_L2_bound (H := H)
  obtain ⟨K, hK⟩ := exists_operator_on_Y (fun F v => kernelOp (velFn F) v)
    (fun F G v => by
      simp only [kernelOp, velFn_add, smul_add]
      exact integral_add (kernelOp_integrable F v) (kernelOp_integrable G v))
    (fun c F v => by
      simp only [kernelOp, velFn_smul, smul_comm _ c]
      exact integral_smul c _)
    continuous_kernelOp hC.le hsup
  refine ⟨K, hK, fun δ hδ => ⟨(C / δ) ^ 4 * C₂, by positivity, fun F => ?_⟩⟩
  refine (VelY.norm_le (by positivity)).mpr fun v => ?_
  have hm := weightM_pos v
  rw [← weight_smul_velFn (K F) v, hK, norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases le_total (weightM v) (C / δ) with hv | hv
  · calc weightM v ^ 4 * ‖kernelOp (velFn F) v‖
        ≤ (C / δ) ^ 4 * (C₂ * Real.sqrt (normXSq (velFn F))) :=
          mul_le_mul (pow_le_pow_left₀ hm.le hv 4) (hL2 F v) (norm_nonneg _) (by positivity)
      _ = (C / δ) ^ 4 * C₂ * Real.sqrt (normXSq (velFn F)) := by ring
      _ ≤ (C / δ) ^ 4 * C₂ * Real.sqrt (normXSq (velFn F)) + δ * ‖F‖ :=
          le_add_of_nonneg_right (by positivity)
  · have h1 : C ≤ δ * weightM v := by rwa [div_le_iff₀ hδ, mul_comm] at hv
    calc weightM v ^ 4 * ‖kernelOp (velFn F) v‖ ≤ C * ‖F‖ / weightM v := hsup F v
      _ ≤ δ * ‖F‖ := by
          rw [div_le_iff₀ hm]
          nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg F)]
      _ ≤ (C / δ) ^ 4 * C₂ * Real.sqrt (normXSq (velFn F)) + δ * ‖F‖ :=
          le_add_of_nonneg_left (by positivity)

/-- The components along the invariants converge. -/
theorem invMode_smul_integrable (F : VelY H) (i : Fin 5) :
    Integrable (fun v => invMode i v • velFn F v) ∧
      Integrable (fun v => (invMode i v * collisionFreq v) • velFn F v) := by
  obtain ⟨C, hC, h⟩ := abs_invMode_le
  obtain ⟨c, hc, hfr⟩ := collisionFreq_upper
  have hg := fun v => (gaussTail_pos v).le
  constructor
  · refine (integrable_gaussTail.const_mul (C * ‖F‖)).mono'
      ((continuous_invMode i).smul (continuous_velFn F)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |invMode i v| * ‖velFn F v‖ ≤ C * gaussTail v * ‖F‖ :=
          mul_le_mul (h i v) (norm_velFn_le F v) (norm_nonneg _) (mul_nonneg hC.le (hg v))
      _ = C * ‖F‖ * gaussTail v := by ring
  · refine ((integrable_weightM_gaussTail 1).const_mul (C * c * ‖F‖)).mono'
      (((continuous_invMode i).mul continuous_freq).smul (continuous_velFn F)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (collisionFreq_pos v)]
    have hm := weightM_pos v
    calc |invMode i v| * collisionFreq v * ‖velFn F v‖
        ≤ C * gaussTail v * (c * weightM v) * ‖F‖ :=
          mul_le_mul (mul_le_mul (h i v) (hfr v) (collisionFreq_pos v).le
            (mul_nonneg hC.le (hg v))) (norm_velFn_le F v) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hC.le (hg v)) (by positivity))
      _ = C * c * ‖F‖ * (weightM v ^ 1 * gaussTail v) := by ring

/-- The projection `𝒫` acts on `Y`. -/
theorem invProj_on_Y [CompleteSpace H] : ∃ P : VelY H →L[ℝ] VelY H,
    ∀ (F : VelY H) (v : Vec3), velFn (P F) v = invProj (velFn F) v := by
  obtain ⟨C, hC, h⟩ := invProj_sup_bound (H := H)
  refine exists_operator_on_Y (fun F v => invProj (velFn F) v) (fun F G v => ?_)
    (fun c F v => ?_) (fun F => ?_) hC.le h
  · simp only [invProj, velFn_add, smul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (invMode_smul_integrable F i).1 (invMode_smul_integrable G i).1, smul_add]
  · simp only [invProj, velFn_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_comm _ c]
    rw [integral_smul, smul_comm]
  · exact continuous_finsetSum _ fun i _ => (continuous_invMode i).smul continuous_const

/-- `‖𝒫 f‖_{X_λ} ≤ C ‖f‖_X`. -/
theorem invProj_bound [CompleteSpace H] : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : VelY H,
    normXlSq (invProj (velFn F)) ≤ C * normXSq (velFn F) := by
  obtain ⟨C, hC, h⟩ := invProj_L2_bound (H := H) fun F => (velFn_sq_integrable F).1
  obtain ⟨c, hc, hfr⟩ := collisionFreq_upper
  have hI := integrable_weightM_gaussTail 1
  have hI0 : 0 ≤ ∫ v : Vec3, weightM v ^ 1 * gaussTail v := integral_nonneg fun v =>
    mul_nonneg (pow_nonneg (weightM_pos v).le 1) (gaussTail_pos v).le
  refine ⟨C * c * ∫ v : Vec3, weightM v ^ 1 * gaussTail v, by positivity, fun F => ?_⟩
  have hX : 0 ≤ normXSq (velFn F) := integral_nonneg fun v => sq_nonneg _
  have hle : ∀ v : Vec3, collisionFreq v * ‖invProj (velFn F) v‖ ^ 2 ≤
      C * c * normXSq (velFn F) * (weightM v ^ 1 * gaussTail v) := fun v => by
    have hm := weightM_pos v
    have hg := gaussTail_pos v
    calc collisionFreq v * ‖invProj (velFn F) v‖ ^ 2
        ≤ c * weightM v * (C * gaussTail v * normXSq (velFn F)) :=
          mul_le_mul (hfr v) (h F v) (sq_nonneg _) (by positivity)
      _ = C * c * normXSq (velFn F) * (weightM v ^ 1 * gaussTail v) := by ring
  calc normXlSq (invProj (velFn F))
      ≤ ∫ v : Vec3, C * c * normXSq (velFn F) * (weightM v ^ 1 * gaussTail v) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun v => mul_nonneg (collisionFreq_pos v).le (sq_nonneg _))
          (hI.const_mul _) (ae_of_all _ hle)
    _ = C * c * (∫ v : Vec3, weightM v ^ 1 * gaussTail v) * normXSq (velFn F) := by
        rw [integral_const_mul]; ring

/-- Division by the collision frequency acts on `Y`. -/
theorem invFreq_on_Y : ∃ N : VelY H →L[ℝ] VelY H,
    ∀ (F : VelY H) (v : Vec3), collisionFreq v • velFn (N F) v = velFn F v := by
  obtain ⟨c, hc, h⟩ := collisionFreq_lower
  obtain ⟨N, hN⟩ := exists_operator_on_Y (H := H) (fun F v => (collisionFreq v)⁻¹ • velFn F v)
    (fun F G v => by rw [velFn_add, smul_add]) (fun c F v => by rw [velFn_smul, smul_comm])
    (fun F => (continuous_freq.inv₀ collisionFreq_ne_zero).smul (continuous_velFn F))
    (C := c⁻¹) (by positivity) (fun F v => by
      have hm := weightM_pos v
      have hl := collisionFreq_pos v
      have h1 : (collisionFreq v)⁻¹ ≤ (c * weightM v)⁻¹ := inv_anti₀ (by positivity) (h v)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc weightM v ^ 4 * ((collisionFreq v)⁻¹ * ‖velFn F v‖)
          = (collisionFreq v)⁻¹ * (weightM v ^ 4 * ‖velFn F v‖) := by ring
        _ ≤ (c * weightM v)⁻¹ * ‖F‖ :=
            mul_le_mul h1 (weight_mul_norm_velFn_le F v) (by positivity) (by positivity)
        _ = c⁻¹ * ‖F‖ / weightM v := by rw [mul_inv, div_eq_mul_inv]; ring)
  exact ⟨N, fun F v => by rw [hN, smul_inv_smul₀ (collisionFreq_ne_zero v)]⟩

end HardSphereFluctuations.Proofs.Background
