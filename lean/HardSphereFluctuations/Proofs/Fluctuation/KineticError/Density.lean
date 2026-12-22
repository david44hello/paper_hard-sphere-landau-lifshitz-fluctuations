-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
import HardSphereFluctuations.Proofs.FluidAndCoupling

@[expose] public section

/-!
# The square roots of the densities

`F = M + κ √M g` with `|g - √M a| ≤ B κ` gives `|√F - √M| (√F + √M) ≤ κ M |a| + B κ² √M`. The amplitude `a` is a
polynomial in the velocity, so `|a| M^{1/4}` is bounded.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.KineticErrorAux

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

lemma maxwellian_pos (v : Vec3) : 0 < unitMaxwellian v := by
  unfold unitMaxwellian
  positivity

lemma normSq_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma normalization_le_one : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)

lemma maxwellian_le_one (v : Vec3) : unitMaxwellian v ≤ 1 := by
  have h : Real.exp (-(normSq3 v) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [normSq_nonneg v])
  exact (mul_le_of_le_one_left (Real.exp_pos _).le normalization_le_one).trans h

lemma quarter_nonneg (v : Vec3) : 0 ≤ unitMaxwellian v ^ ((1 : ℝ) / 4) :=
  Real.rpow_nonneg (maxwellian_pos v).le _

lemma quarter_le_one (v : Vec3) : unitMaxwellian v ^ ((1 : ℝ) / 4) ≤ 1 :=
  Real.rpow_le_one (maxwellian_pos v).le (maxwellian_le_one v) (by norm_num)

lemma quarter_sq (v : Vec3) :
    unitMaxwellian v ^ ((1 : ℝ) / 4) * unitMaxwellian v ^ ((1 : ℝ) / 4) = halfMaxwellian v := by
  rw [← Real.rpow_add (maxwellian_pos v), halfMaxwellian, Real.sqrt_eq_rpow]
  norm_num

lemma sqrt_halfMaxwellian (v : Vec3) :
    Real.sqrt (halfMaxwellian v) = unitMaxwellian v ^ ((1 : ℝ) / 4) := by
  rw [← quarter_sq, Real.sqrt_mul_self (quarter_nonneg v)]

lemma halfMaxwellian_le_quarter (v : Vec3) :
    halfMaxwellian v ≤ unitMaxwellian v ^ ((1 : ℝ) / 4) := by
  rw [← quarter_sq]
  exact mul_le_of_le_one_right (quarter_nonneg v) (quarter_le_one v)

lemma quarter_le_exp (v : Vec3) :
    unitMaxwellian v ^ ((1 : ℝ) / 4) ≤ Real.exp (-(normSq3 v / 8)) := by
  have h0 : 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by positivity
  have h1 : ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ ((1 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one h0 normalization_le_one (by norm_num)
  have h2 : Real.exp (-(normSq3 v) / 2) ^ ((1 : ℝ) / 4) = Real.exp (-(normSq3 v / 8)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [unitMaxwellian, Real.mul_rpow h0 (Real.exp_pos _).le, h2]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h1

lemma one_add_normSq_mul_quarter_le (v : Vec3) :
    (1 + normSq3 v) * unitMaxwellian v ^ ((1 : ℝ) / 4) ≤ 8 := by
  have hs := normSq_nonneg v
  have h1 : 1 + normSq3 v ≤ 8 * Real.exp (normSq3 v / 8) := by
    linarith [Real.add_one_le_exp (normSq3 v / 8)]
  calc (1 + normSq3 v) * unitMaxwellian v ^ ((1 : ℝ) / 4)
      ≤ (8 * Real.exp (normSq3 v / 8)) * Real.exp (-(normSq3 v / 8)) :=
        mul_le_mul h1 (quarter_le_exp v) (quarter_nonneg v) (by positivity)
    _ = 8 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma abs_amplitude_le {U : ℝ} {u : Vec3} {θ : ℝ} (hu : ∀ i : Fin 3, |u i| ≤ U) (hθ : |θ| ≤ U)
    (v : Vec3) : |hydroAmplitude u θ v| ≤ 4 * U * (1 + normSq3 v) := by
  have hU : 0 ≤ U := (abs_nonneg _).trans hθ
  have hs := normSq_nonneg v
  have hterm : ∀ i : Fin 3, |u i * v i| ≤ U * ((1 + v i * v i) / 2) := fun i => by
    rw [abs_mul]
    refine mul_le_mul (hu i) ?_ (abs_nonneg _) hU
    have h1 : |v i| * |v i| = v i * v i := abs_mul_abs_self (v i)
    linarith [mul_self_nonneg (|v i| - 1)]
  have h1 : |dot3 u v| ≤ U * ((3 + normSq3 v) / 2) := by
    have e : U * ((3 + normSq3 v) / 2) = ∑ i : Fin 3, U * ((1 + v i * v i) / 2) := by
      simp only [normSq3, dot3, Fin.sum_univ_three]
      ring
    rw [e]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
  have h2 : |θ * energyMode v| ≤ U * ((normSq3 v + 5) / 2) := by
    rw [abs_mul]
    refine mul_le_mul hθ ?_ (abs_nonneg _) hU
    unfold energyMode
    rw [abs_le]
    constructor <;> linarith
  have h3 : |hydroAmplitude u θ v| ≤ |dot3 u v| + |θ * energyMode v| := abs_add_le _ _
  have h4 : 0 ≤ U * normSq3 v := mul_nonneg hU hs
  linarith

lemma abs_amplitude_mul_quarter_le {U : ℝ} {u : Vec3} {θ : ℝ} (hu : ∀ i : Fin 3, |u i| ≤ U)
    (hθ : |θ| ≤ U) (v : Vec3) :
    |hydroAmplitude u θ v| * unitMaxwellian v ^ ((1 : ℝ) / 4) ≤ 32 * U := by
  have hU : 0 ≤ U := (abs_nonneg _).trans hθ
  calc |hydroAmplitude u θ v| * unitMaxwellian v ^ ((1 : ℝ) / 4)
      ≤ 4 * U * (1 + normSq3 v) * unitMaxwellian v ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (abs_amplitude_le hu hθ v) (quarter_nonneg v)
    _ = 4 * U * ((1 + normSq3 v) * unitMaxwellian v ^ ((1 : ℝ) / 4)) := by ring
    _ ≤ 4 * U * 8 := mul_le_mul_of_nonneg_left (one_add_normSq_mul_quarter_le v) (by linarith)
    _ = 32 * U := by ring

/-- A weight of at least one can be dropped. -/
lemma abs_le_of_weight {v : Vec3} {y K : ℝ} (h : (1 + norm3 v) ^ 4 * |y| ≤ K) : |y| ≤ K :=
  (le_mul_of_one_le_left (abs_nonneg y)
    (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _)))).trans h

lemma sqrt_diff_mul_sum {f m : ℝ} (hf : 0 ≤ f) (hm : 0 ≤ m) :
    |Real.sqrt f - Real.sqrt m| * (Real.sqrt f + Real.sqrt m) = |f - m| := by
  have hs : 0 ≤ Real.sqrt f + Real.sqrt m := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 := Real.mul_self_sqrt hf
  have h2 := Real.mul_self_sqrt hm
  have e : f - m = (Real.sqrt f - Real.sqrt m) * (Real.sqrt f + Real.sqrt m) := by
    linear_combination h2 - h1
  rw [e, abs_mul, abs_of_nonneg hs]

/-- The hypothesis of the scalar comparison. -/
lemma density_diff_le {κ B f g a : ℝ} (hκ : 0 < κ) {v : Vec3}
    (hf : f = unitMaxwellian v + κ * halfMaxwellian v * g) (hf0 : 0 ≤ f)
    (hg : |g - halfMaxwellian v * a| ≤ B * κ) :
    |Real.sqrt f - Real.sqrt (unitMaxwellian v)| *
        (Real.sqrt f + Real.sqrt (unitMaxwellian v)) ≤
      κ * unitMaxwellian v * |a| + B * κ ^ 2 * Real.sqrt (unitMaxwellian v) := by
  have hh : 0 ≤ halfMaxwellian v := Real.sqrt_nonneg _
  have hhh : halfMaxwellian v * halfMaxwellian v = unitMaxwellian v :=
    Real.mul_self_sqrt (maxwellian_pos v).le
  have h1 : |g| ≤ B * κ + halfMaxwellian v * |a| := by
    have h2 := abs_add_le (g - halfMaxwellian v * a) (halfMaxwellian v * a)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg hh] at h2
    linarith
  rw [sqrt_diff_mul_sum hf0 (maxwellian_pos v).le, hf, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (mul_nonneg hκ.le hh)]
  change _ ≤ κ * unitMaxwellian v * |a| + B * κ ^ 2 * halfMaxwellian v
  calc κ * halfMaxwellian v * |g| ≤ κ * halfMaxwellian v * (B * κ + halfMaxwellian v * |a|) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ.le hh)
    _ = κ * (halfMaxwellian v * halfMaxwellian v) * |a| + B * κ ^ 2 * halfMaxwellian v := by ring
    _ = _ := by rw [hhh]

lemma sqrt_density_le {B f : ℝ} (hB : 0 ≤ B) {v : Vec3} (hf : f ≤ B * halfMaxwellian v) :
    Real.sqrt f ≤ (Real.sqrt B + 1) * unitMaxwellian v ^ ((1 : ℝ) / 4) := by
  calc Real.sqrt f ≤ Real.sqrt (B * halfMaxwellian v) := Real.sqrt_le_sqrt hf
    _ = Real.sqrt B * unitMaxwellian v ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_mul hB, sqrt_halfMaxwellian]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (quarter_nonneg v)

lemma sqrt_maxwellian_le (B : ℝ) (v : Vec3) :
    Real.sqrt (unitMaxwellian v) ≤ (Real.sqrt B + 1) * unitMaxwellian v ^ ((1 : ℝ) / 4) :=
  (halfMaxwellian_le_quarter v).trans
    (le_mul_of_one_le_left (quarter_nonneg v) (by linarith [Real.sqrt_nonneg B]))

/-- The comparison at one time and one point, with explicit constants. -/
lemma sqrt_density_at {κ B U : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) {u : Vec3} {θ : ℝ}
    (hu : ∀ i : Fin 3, |u i| ≤ U) (hθ : |θ| ≤ U) {f g : Vec3 → ℝ}
    (hf : ∀ v, f v = unitMaxwellian v + κ * halfMaxwellian v * g v)
    (hf0 : ∀ v, 0 ≤ f v ∧ f v ≤ B * halfMaxwellian v)
    (hg : ∀ v, |g v - halfMaxwellian v * hydroAmplitude u θ v| ≤ B * κ) (v vStar : Vec3) :
    |Real.sqrt (f v) - Real.sqrt (unitMaxwellian v)| ≤
        (2 * (32 * U) + Real.sqrt (2 * B)) * κ * unitMaxwellian v ^ ((1 : ℝ) / 4) ∧
      |Real.sqrt (f v * f vStar) - Real.sqrt (unitMaxwellian v * unitMaxwellian vStar)| ≤
        2 * (Real.sqrt B + 1) * (2 * (32 * U) + Real.sqrt (2 * B)) * κ *
          (unitMaxwellian v * unitMaxwellian vStar) ^ ((1 : ℝ) / 4) := by
  have hU : 0 ≤ U := (abs_nonneg _).trans hθ
  have key := fun w => sqrt_density_comparison_and_increment_matching_proof (f w) (unitMaxwellian w)
    (hydroAmplitude u θ w) B (32 * U) κ 0 0 (hf0 w).1 (maxwellian_pos w) hB (by linarith) hκ le_rfl
    (density_diff_le hκ (hf w) (hf0 w).1 (hg w)) (abs_amplitude_mul_quarter_le hu hθ w)
  exact ⟨(key v).1, (key v).2.1 (f vStar) (unitMaxwellian vStar) (Real.sqrt B + 1) (hf0 vStar).1
    (maxwellian_pos vStar) (by positivity) (key vStar).1 (sqrt_density_le hB (hf0 v).2)
    (sqrt_maxwellian_le B vStar)⟩

end HardSphereFluctuations.Proofs.Fluctuation.KineticErrorAux
