-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
import HardSphereFluctuations.Proofs.BulkHeatAndPath
import HardSphereFluctuations.Proofs.BulkVelocityHeatIntegral
import HardSphereFluctuations.Proofs.BulkField.Limits.Fourier
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The background gradient as an average

`(e^{D τ Δ} ∇b)(x) = ∫ p₁(u) ∇b(x - √(D τ) u) du` for all `τ ≥ 0`. The right side is jointly continuous in
`(τ, x)`, also at `τ = 0`.
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal
open MeasureTheory Filter Topology Set

lemma heatKernel3D_nonneg_lim {a : ℝ} (ha : 0 < a) (u : Vec3) : 0 ≤ heatKernel3D a u := by
  unfold heatKernel3D
  positivity

lemma heatKernel3D_one_integral_lim : ∫ u : Vec3, heatKernel3D 1 u = 1 := by
  have h := BulkVelHeat.fourierTransform3D_heatKernel3D zero_lt_one (0 : Vec3)
  have h0 : ∀ x : Vec3, dot3 0 x = 0 := fun x => by simp [dot3]
  unfold fourierTransform3D at h
  simp only [h0, normSq3, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
    Real.exp_zero, Complex.ofReal_one] at h
  have h2 : ∫ u : Vec3, ((heatKernel3D 1 u : ℝ) : ℂ) = ((∫ u : Vec3, heatKernel3D 1 u : ℝ) : ℂ) :=
    integral_ofReal
  rw [h2] at h
  exact_mod_cast h

lemma heatKernel3D_scale_lim {a : ℝ} (ha : 0 < a) (u : Vec3) :
    (Real.sqrt a) ^ 3 * heatKernel3D a (Real.sqrt a • u) = heatKernel3D 1 u := by
  have hs3 : (Real.sqrt a) ^ 3 = a ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul ha.le]
    norm_num
  have hns : normSq3 (Real.sqrt a • u) = a * normSq3 u := by
    simp only [normSq3, dot3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    linear_combination (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * Real.mul_self_sqrt ha.le
  have h1 : a ^ ((3 : ℝ) / 2) * a ^ (-((3 : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
  have h2 : -(a * normSq3 u) / (4 * a) = -(normSq3 u) / (4 * 1) := by field_simp
  unfold heatKernel3D
  rw [hns, h2, hs3, Real.mul_rpow (by positivity) ha.le, mul_one (4 * Real.pi)]
  linear_combination ((4 * Real.pi) ^ (-((3 : ℝ) / 2)) * Real.exp (-(normSq3 u) / (4 * 1))) * h1

/-- One formula for all ages, with the age cut at `0`. -/
lemma heatEvolvedGradAt_average {D : ℝ} (hD : 0 < D) (gradB : Vec3 → Vec3) (τ : ℝ) (x : Vec3)
    (i : Fin 3) :
    heatEvolvedGradAt D τ gradB x i =
      ∫ u : Vec3, heatKernel3D 1 u * gradB (x - Real.sqrt (D * max 0 τ) • u) i := by
  unfold heatEvolvedGradAt
  by_cases hτ : τ ≤ 0
  · rw [ite_eq_left hτ, max_eq_left hτ]
    simp [integral_mul_const, heatKernel3D_one_integral_lim]
  · have hτ' : 0 < τ := not_le.mp hτ
    rw [ite_eq_right hτ, max_eq_right hτ'.le]
    have ha : 0 < D * τ := mul_pos hD hτ'
    have hs : 0 < Real.sqrt (D * τ) := Real.sqrt_pos.mpr ha
    have hcomp := Measure.integral_comp_smul (volume : Measure Vec3)
      (fun y : Vec3 => heatKernel3D (D * τ) y * gradB (sub3 x y) i) (Real.sqrt (D * τ))
    simp only [Module.finrank_fin_fun, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hs 3))] at hcomp
    have hEq : (fun u : Vec3 => heatKernel3D 1 u * gradB (x - Real.sqrt (D * τ) • u) i) =
        fun u => (Real.sqrt (D * τ)) ^ 3 * (heatKernel3D (D * τ) (Real.sqrt (D * τ) • u) *
          gradB (sub3 x (Real.sqrt (D * τ) • u)) i) := by
      funext u
      rw [← mul_assoc, heatKernel3D_scale_lim ha]
      rfl
    rw [hEq, integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs 3).ne', one_mul]

lemma heatEvolvedGradAt_continuous_lim {D M : ℝ} (hD : 0 < D) {gradB : Vec3 → Vec3}
    (hc : Continuous gradB) (hM : ∀ y i, |gradB y i| ≤ M) :
    Continuous (fun p : ℝ × Vec3 => heatEvolvedGradAt D p.1 gradB p.2) := by
  refine continuous_pi fun i => ?_
  simp only [heatEvolvedGradAt_average hD]
  have hK : Continuous (heatKernel3D 1) := by
    unfold heatKernel3D
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_normSq3_lim.neg.div_const _))
  refine continuous_of_dominated (bound := fun u => M * heatKernel3D 1 u) (fun p => ?_)
    (fun p => ae_of_all _ fun u => ?_)
    ((BulkVelHeat.heatKernel3D_integrable_vh zero_lt_one).const_mul M) (ae_of_all _ fun u => ?_)
  · exact (hK.mul ((continuous_apply i).comp (hc.comp (by fun_prop)))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (heatKernel3D_nonneg_lim zero_lt_one u), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ i) (heatKernel3D_nonneg_lim zero_lt_one u)
  · exact continuous_const.mul ((continuous_apply i).comp (hc.comp (by fun_prop)))

/-- The gradient of a smooth function of compact support is continuous and bounded. -/
lemma gradScalar3D_continuous_bounded_lim {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) :
    Continuous (gradScalar3D b) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ y i, |gradScalar3D b y i| ≤ M := by
  have hc : Continuous (fderiv ℝ b) := ContDiff.continuous_fderiv hb (by simp)
  refine ⟨continuous_pi fun i => hc.clm_apply continuous_const, ?_⟩
  obtain ⟨M, hM⟩ := (hbc.fderiv ℝ).exists_bound_of_continuous hc
  refine ⟨M, (norm_nonneg _).trans (hM 0), fun y i => ?_⟩
  have h := (fderiv ℝ b y).le_opNorm (Pi.single i (1 : ℝ))
  rw [Pi.norm_single, norm_one, mul_one] at h
  exact h.trans (hM y)

lemma isGradField_restGrad_proof {D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → IsGradField M (restGrad D b R) := by
  obtain ⟨hc, M, hM0, hM⟩ := gradScalar3D_continuous_bounded_lim hb hbc
  refine ⟨M, hM0, fun R _ => ⟨Continuous.continuousOn ?_, fun s hs x i => ?_⟩⟩
  · have hmap : Continuous (fun p : ℝ × Vec3 => (p.1 / R ^ 2, smul3 R⁻¹ p.2)) := by
      unfold smul3
      fun_prop
    exact (heatEvolvedGradAt_continuous_lim hD hc hM).comp hmap
  · exact (bulk_macroscopic_gradient_limit_proof hD hM0 _ hc hM).1 _ (by positivity) _ i

lemma restGrad_tendsto_proof {D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {R t₀ : ι → ℝ}
    (hR : Tendsto R l atTop) {α : ℝ} (hα : 0 ≤ α)
    (hrat : Tendsto (fun i => t₀ i / R i ^ 2) l (𝓝 α)) (u : ℝ) (x : Vec3) (a : Fin 3) :
    Tendsto (fun i => restGrad D b (R i) (t₀ i + u) x a) l
      (𝓝 (heatEvolvedGrad D α (gradScalar3D b) a)) := by
  obtain ⟨hc, M, hM0, hM⟩ := gradScalar3D_continuous_bounded_lim hb hbc
  refine tendsto_of_seq_tendsto fun n hn => ?_
  exact (bulk_macroscopic_gradient_limit_proof hD hM0 _ hc hM).2 α u hα x (R ∘ n) (t₀ ∘ n)
    (hR.comp hn) (hrat.comp hn) a

end HardSphereFluctuations.Proofs.BulkField
