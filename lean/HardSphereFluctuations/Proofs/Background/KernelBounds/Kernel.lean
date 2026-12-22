-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.KernelBounds.Weights
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The kernel (3.3) at `b = 1`

The gain part `G` satisfies `G(v, w) (1 + |v - w|)ⁿ ≤ C G(v/2, w/2)`, because the exponent controls
`|v - w|²`. So the row bound with a polynomial weight follows from the row bound without a weight. In the
variable `z = v - w` the kernel is continuous in `v` and dominated by an integrable function of `z` alone.
-/

namespace HardSphereFluctuations.Proofs.Background.KernelBoundsAux

open scoped BigOperators
open MeasureTheory Set Filter
open HardSphereFluctuations.Lemma62.H2 (normSq3_nn continuous_normSq3 norm3_nn norm3_sq_eq normSq3_eq
  norm3_sub_pos sub3_self' measurable_carlemanKernel)

/-! ### Gain and loss -/

/-- The factor of the gain kernel: `(2 / (√(2π) |v - w|)) e^{-c ((v·n)² + (w·n)²)}`. -/
noncomputable def gainExp (c : ℝ) (v w : Vec3) : ℝ :=
  2 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w)) *
    Real.exp (-(c * (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) ^ 2 +
      dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) ^ 2)))

/-- The loss kernel `π |v - w| √M(v) √M(w)`. -/
noncomputable def lossKer (v w : Vec3) : ℝ :=
  Real.pi * norm3 (sub3 v w) * (Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian w))

lemma carlemanKernel_eq (v w : Vec3) :
    carlemanKernel 1 v w = gainExp (1 / 4) v w - lossKer v w := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : (2 : ℝ) - 1 = 1 := by norm_num
  unfold carlemanKernel gainExp lossKer
  by_cases hvw : v = w
  · subst hvw
    simp [sub3_self']
  · simp only [hvw, ↓reduceIte, h1, h2, one_mul, ← Real.sqrt_eq_rpow]
    congr 1
    · congr 2; ring
    · ring

lemma gainExp_nonneg (c : ℝ) (v w : Vec3) : 0 ≤ gainExp c v w := by
  have := norm3_nn (sub3 v w)
  unfold gainExp; positivity

lemma lossKer_nonneg (v w : Vec3) : 0 ≤ lossKer v w := by
  have := norm3_nn (sub3 v w)
  unfold lossKer; positivity

lemma abs_kernel_le (v w : Vec3) : |carlemanKernel 1 v w| ≤ gainExp (1 / 4) v w + lossKer v w := by
  rw [carlemanKernel_eq, abs_le]
  constructor <;> linarith [gainExp_nonneg (1 / 4) v w, lossKer_nonneg v w]

/-- The exponent controls the distance: `|v - w|² ≤ 2 ((v·n)² + (w·n)²)`. -/
lemma dist_sq_le (v w : Vec3) : norm3 (sub3 v w) ^ 2 ≤
    2 * (dot3 v (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) ^ 2 +
      dot3 w (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) ^ 2) := by
  by_cases hvw : v = w
  · subst hvw; rw [sub3_self', zero_pow two_ne_zero]; positivity
  have hr := norm3_sub_pos hvw
  have hsq := norm3_sq_eq (sub3 v w)
  set r := norm3 (sub3 v w)
  have hdiff : dot3 v (smul3 r⁻¹ (sub3 v w)) - dot3 w (smul3 r⁻¹ (sub3 v w)) = r := by
    have h1 : dot3 v (smul3 r⁻¹ (sub3 v w)) - dot3 w (smul3 r⁻¹ (sub3 v w)) =
        r⁻¹ * normSq3 (sub3 v w) := by
      simp only [normSq3, dot3, smul3, sub3, Fin.sum_univ_three]; ring
    rw [h1, ← hsq, sq, inv_mul_cancel_left₀ hr.ne']
  nlinarith [sq_nonneg (dot3 v (smul3 r⁻¹ (sub3 v w)) + dot3 w (smul3 r⁻¹ (sub3 v w)))]

lemma sub3_half (v w : Vec3) :
    sub3 ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • w) = (1 / 2 : ℝ) • sub3 v w := by
  funext i; simp only [sub3, Pi.smul_apply, smul_eq_mul]; ring

lemma norm3_half (z : Vec3) : norm3 ((1 / 2 : ℝ) • z) = 1 / 2 * norm3 z := by
  have h : normSq3 ((1 / 2 : ℝ) • z) = (1 / 2) ^ 2 * normSq3 z := by
    simp only [normSq3_eq, Pi.smul_apply, smul_eq_mul]; ring
  unfold norm3
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- Scaling: `G(v/2, w/2)` has the exponent `1/16` in place of `1/4`. -/
lemma gainExp_half (v w : Vec3) :
    gainExp (1 / 4) ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • w) = 2 * gainExp (1 / 16) v w := by
  have hdot : ∀ u : Vec3, dot3 ((1 / 2 : ℝ) • u)
      (smul3 (1 / 2 * norm3 (sub3 v w))⁻¹ ((1 / 2 : ℝ) • sub3 v w)) =
        1 / 2 * dot3 u (smul3 (norm3 (sub3 v w))⁻¹ (sub3 v w)) := fun u => by
    simp only [dot3, smul3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, mul_inv]; ring
  unfold gainExp
  rw [sub3_half, norm3_half, hdot, hdot]
  have h1 : 2 / (Real.sqrt (2 * Real.pi) * (1 / 2 * norm3 (sub3 v w))) =
      2 * (2 / (Real.sqrt (2 * Real.pi) * norm3 (sub3 v w))) := by
    simp only [div_eq_mul_inv, mul_inv, one_mul, inv_inv]; ring
  rw [h1, mul_assoc]
  congr 3; ring_nf

/-- A larger constant in the exponent pays for a Gaussian in `|v - w|`. -/
lemma gainExp_split (v w : Vec3) :
    gainExp (1 / 4) v w ≤ gainExp (1 / 16) v w * Real.exp (-(3 / 32 * norm3 (sub3 v w) ^ 2)) := by
  have hd := dist_sq_le v w
  have hr := norm3_nn (sub3 v w)
  unfold gainExp
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith

/-- `G(v, w) (1 + |v - w|)ⁿ ≤ C G(v/2, w/2)`. -/
lemma gain_weighted_le (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ v w : Vec3,
    gainExp (1 / 4) v w * (1 + norm3 (sub3 v w)) ^ n ≤
      C * gainExp (1 / 4) ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • w) := by
  obtain ⟨C, hC, h⟩ := one_add_pow_le_exp_sq n (show (0 : ℝ) < 3 / 32 by norm_num)
  refine ⟨C / 2, by positivity, fun v w => ?_⟩
  have hr := norm3_nn (sub3 v w)
  have hG := gainExp_nonneg (1 / 16) v w
  rw [gainExp_half]
  calc gainExp (1 / 4) v w * (1 + norm3 (sub3 v w)) ^ n
      ≤ gainExp (1 / 16) v w * Real.exp (-(3 / 32 * norm3 (sub3 v w) ^ 2)) *
          (C * Real.exp (3 / 32 * norm3 (sub3 v w) ^ 2)) :=
        mul_le_mul (gainExp_split v w) (h _ hr) (by positivity)
          (mul_nonneg hG (Real.exp_pos _).le)
    _ = C * gainExp (1 / 16) v w * (Real.exp (-(3 / 32 * norm3 (sub3 v w) ^ 2)) *
          Real.exp (3 / 32 * norm3 (sub3 v w) ^ 2)) := by ring
    _ = C / 2 * (2 * gainExp (1 / 16) v w) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring

lemma dist_sq_le_two (v w : Vec3) :
    norm3 (sub3 v w) ^ 2 ≤ 2 * normSq3 v + 2 * normSq3 w := by
  rw [norm3_sq_eq]
  simp only [normSq3_eq, sub3]
  nlinarith [sq_nonneg (v 0 + w 0), sq_nonneg (v 1 + w 1), sq_nonneg (v 2 + w 2)]

/-- The loss kernel with a polynomial weight is dominated by a product of Gaussians. -/
lemma loss_weighted_le (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ v w : Vec3,
    lossKer v w * (1 + norm3 (sub3 v w)) ^ n ≤ C * (gaussTail v * gaussTail w) := by
  obtain ⟨C, hC, h⟩ := one_add_pow_le_exp_sq (n + 1) (show (0 : ℝ) < 1 / 16 by norm_num)
  refine ⟨Real.pi * C, by positivity, fun v w => ?_⟩
  have hr := norm3_nn (sub3 v w)
  have hd := dist_sq_le_two v w
  have hM : Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian w) ≤
      Real.exp (-(1 / 4 * normSq3 v)) * Real.exp (-(1 / 4 * normSq3 w)) :=
    mul_le_mul (sqrtM_le v) (sqrtM_le w) (sqrtM_nonneg w) (Real.exp_pos _).le
  have hP : norm3 (sub3 v w) * (1 + norm3 (sub3 v w)) ^ n ≤
      C * Real.exp (1 / 16 * norm3 (sub3 v w) ^ 2) := by
    refine le_trans ?_ (h _ hr)
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc lossKer v w * (1 + norm3 (sub3 v w)) ^ n
      = Real.pi * ((norm3 (sub3 v w) * (1 + norm3 (sub3 v w)) ^ n) *
          (Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian w))) := by
        unfold lossKer; ring
    _ ≤ Real.pi * ((C * Real.exp (1 / 16 * norm3 (sub3 v w) ^ 2)) *
          (Real.exp (-(1 / 4 * normSq3 v)) * Real.exp (-(1 / 4 * normSq3 w)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hP hM
          (mul_nonneg (sqrtM_nonneg v) (sqrtM_nonneg w)) (by positivity)) Real.pi_pos.le
    _ = Real.pi * C * Real.exp (1 / 16 * norm3 (sub3 v w) ^ 2 + -(1 / 4 * normSq3 v) +
          -(1 / 4 * normSq3 w)) := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Real.pi * C * (gaussTail v * gaussTail w) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [gaussTail, gaussTail, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)

/-! ### Measurability -/

lemma continuous_sub3_right (v : Vec3) : Continuous (fun w : Vec3 => sub3 v w) :=
  continuous_pi fun i => continuous_const.sub (continuous_apply i)

lemma measurable_kernel_row (v : Vec3) : Measurable (fun w : Vec3 => carlemanKernel 1 v w) :=
  (measurable_carlemanKernel 1).comp (measurable_const.prodMk measurable_id)

lemma continuous_lossKer (v : Vec3) : Continuous (fun w : Vec3 => lossKer v w) :=
  (continuous_const.mul (continuous_norm3.comp (continuous_sub3_right v))).mul
    (continuous_const.mul continuous_sqrtM)

lemma measurable_gain_row (v : Vec3) : Measurable (fun w : Vec3 => gainExp (1 / 4) v w) := by
  have h : (fun w : Vec3 => gainExp (1 / 4) v w) =
      fun w => carlemanKernel 1 v w + lossKer v w := by
    funext w; rw [carlemanKernel_eq, sub_add_cancel]
  rw [h]
  exact (measurable_kernel_row v).add (continuous_lossKer v).measurable

lemma continuous_weight_row (n : ℕ) (v : Vec3) :
    Continuous (fun w : Vec3 => (1 + norm3 (sub3 v w)) ^ n) :=
  (continuous_const.add (continuous_norm3.comp (continuous_sub3_right v))).pow n

/-! ### Row bounds -/

/-- The row bound of the loss kernel with a polynomial weight. -/
lemma loss_row_weighted (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3,
    Integrable (fun w : Vec3 => lossKer v w * (1 + norm3 (sub3 v w)) ^ n) ∧
      (∫ w : Vec3, lossKer v w * (1 + norm3 (sub3 v w)) ^ n) ≤ C / weightM v := by
  obtain ⟨C, hC, h⟩ := loss_weighted_le n
  obtain ⟨C', hC', h'⟩ := gaussTail_le_div 1
  have hI : 0 ≤ ∫ w : Vec3, gaussTail w := integral_nonneg fun w => (gaussTail_pos w).le
  refine ⟨C * C' * (∫ w : Vec3, gaussTail w) + 1, by positivity, fun v => ?_⟩
  have hm := weightM_pos v
  have hdom : Integrable (fun w : Vec3 => C * (gaussTail v * gaussTail w)) :=
    (integrable_gaussTail.const_mul _).const_mul _
  have hint : Integrable (fun w : Vec3 => lossKer v w * (1 + norm3 (sub3 v w)) ^ n) :=
    hdom.mono' ((continuous_lossKer v).mul (continuous_weight_row n v)).aestronglyMeasurable
      (ae_of_all _ fun w => by
        have hr := norm3_nn (sub3 v w)
        rw [Real.norm_of_nonneg (mul_nonneg (lossKer_nonneg v w) (by positivity))]
        exact h v w)
  refine ⟨hint, (integral_mono hint hdom (h v)).trans ?_⟩
  have h1 := h' v
  rw [pow_one] at h1
  rw [integral_const_mul, integral_const_mul]
  calc C * (gaussTail v * ∫ w : Vec3, gaussTail w)
      ≤ C * (C' / weightM v * ∫ w : Vec3, gaussTail w) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hI) hC.le
    _ = C * C' * (∫ w : Vec3, gaussTail w) / weightM v := by ring
    _ ≤ (C * C' * (∫ w : Vec3, gaussTail w) + 1) / weightM v :=
        div_le_div_of_nonneg_right (by linarith) hm.le

/-- The row bound of the gain kernel without a weight. -/
lemma gain_row : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3,
    Integrable (fun w : Vec3 => gainExp (1 / 4) v w) ∧
      (∫ w : Vec3, gainExp (1 / 4) v w) ≤ C / weightM v := by
  obtain ⟨⟨C, hC, hrow, -⟩, -, -⟩ :=
    carleman_kernel_schur_and_local_hs_proof 1 zero_lt_one one_lt_two
  obtain ⟨C', hC', hloss⟩ := loss_row_weighted 0
  simp only [pow_zero, mul_one] at hloss
  refine ⟨C + C', by positivity, fun v => ?_⟩
  have hdom := (hrow v).1.add (hloss v).1
  have hle : ∀ w : Vec3, gainExp (1 / 4) v w ≤ |carlemanKernel 1 v w| + lossKer v w := fun w => by
    have := le_abs_self (carlemanKernel 1 v w)
    have := carlemanKernel_eq v w
    linarith
  have hint : Integrable (fun w : Vec3 => gainExp (1 / 4) v w) :=
    hdom.mono' (measurable_gain_row v).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (gainExp_nonneg _ v w)]; exact hle w)
  refine ⟨hint, (integral_mono hint hdom hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hrow v).1 (hloss v).1, add_div]
  exact add_le_add (hrow v).2 (hloss v).2

lemma weightM_half_ge (v : Vec3) : weightM v / 2 ≤ weightM ((1 / 2 : ℝ) • v) := by
  have h : normSq3 ((1 / 2 : ℝ) • v) = 1 / 4 * normSq3 v := by
    simp only [normSq3_eq, Pi.smul_apply, smul_eq_mul]; ring
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, weightM_sq, h]
  linarith

/-- The row bound of the scaled gain kernel. -/
lemma gain_row_half : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3,
    Integrable (fun w : Vec3 => gainExp (1 / 4) ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • w)) ∧
      (∫ w : Vec3, gainExp (1 / 4) ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • w)) ≤ C / weightM v := by
  obtain ⟨C, hC, h⟩ := gain_row
  refine ⟨16 * C, by positivity, fun v => ?_⟩
  obtain ⟨h1, h2⟩ := h ((1 / 2 : ℝ) • v)
  refine ⟨h1.comp_smul (by norm_num), ?_⟩
  have hm := weightM_pos v
  have hs := Measure.integral_comp_smul (volume : Measure Vec3)
    (fun u : Vec3 => gainExp (1 / 4) ((1 / 2 : ℝ) • v) u) (1 / 2 : ℝ)
  have h8 : |((1 / 2 : ℝ) ^ Module.finrank ℝ Vec3)⁻¹| = 8 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; norm_num
  rw [h8, smul_eq_mul] at hs
  rw [hs]
  calc 8 * ∫ u : Vec3, gainExp (1 / 4) ((1 / 2 : ℝ) • v) u
      ≤ 8 * (C / weightM ((1 / 2 : ℝ) • v)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ 8 * (C / (weightM v / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC.le (by positivity)
          (weightM_half_ge v)) (by norm_num)
    _ = 16 * C / weightM v := by field_simp; ring

/-- The row bound of the gain kernel with a polynomial weight. -/
lemma gain_row_weighted (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3,
    Integrable (fun w : Vec3 => gainExp (1 / 4) v w * (1 + norm3 (sub3 v w)) ^ n) ∧
      (∫ w : Vec3, gainExp (1 / 4) v w * (1 + norm3 (sub3 v w)) ^ n) ≤ C / weightM v := by
  obtain ⟨C, hC, h⟩ := gain_weighted_le n
  obtain ⟨C', hC', h'⟩ := gain_row_half
  refine ⟨C * C', by positivity, fun v => ?_⟩
  have hdom := (h' v).1.const_mul C
  have hint : Integrable (fun w : Vec3 => gainExp (1 / 4) v w * (1 + norm3 (sub3 v w)) ^ n) :=
    hdom.mono' ((measurable_gain_row v).mul
      (continuous_weight_row n v).measurable).aestronglyMeasurable (ae_of_all _ fun w => by
        have hr := norm3_nn (sub3 v w)
        rw [Real.norm_of_nonneg (mul_nonneg (gainExp_nonneg _ v w) (by positivity))]
        exact h v w)
  refine ⟨hint, (integral_mono hint hdom (h v)).trans ?_⟩
  rw [integral_const_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h' v).2 hC.le

/-- The row bound of the whole kernel with a polynomial weight. -/
lemma row_weighted (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3,
    Integrable (fun w : Vec3 => |carlemanKernel 1 v w| * (1 + norm3 (sub3 v w)) ^ n) ∧
      (∫ w : Vec3, |carlemanKernel 1 v w| * (1 + norm3 (sub3 v w)) ^ n) ≤ C / weightM v := by
  obtain ⟨C, hC, h⟩ := gain_row_weighted n
  obtain ⟨C', hC', h'⟩ := loss_row_weighted n
  refine ⟨C + C', by positivity, fun v => ?_⟩
  have hdom := (h v).1.add (h' v).1
  have hle : ∀ w : Vec3, |carlemanKernel 1 v w| * (1 + norm3 (sub3 v w)) ^ n ≤
      gainExp (1 / 4) v w * (1 + norm3 (sub3 v w)) ^ n +
        lossKer v w * (1 + norm3 (sub3 v w)) ^ n := fun w => by
    have hr := norm3_nn (sub3 v w)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_kernel_le v w) (by positivity)
  have hint : Integrable (fun w : Vec3 => |carlemanKernel 1 v w| * (1 + norm3 (sub3 v w)) ^ n) :=
    hdom.mono' ((measurable_kernel_row v).norm.mul
      (continuous_weight_row n v).measurable).aestronglyMeasurable (ae_of_all _ fun w => by
        have hr := norm3_nn (sub3 v w)
        rw [Real.norm_of_nonneg (by positivity)]
        exact hle w)
  refine ⟨hint, (integral_mono hint hdom hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (h v).1 (h' v).1, add_div]
  exact add_le_add (h v).2 (h' v).2

/-! ### The kernel in the variable `z = v - w` -/

/-- An integrable function of `z` that dominates `|k(v, v - z)|` for all `v`. -/
noncomputable def kerDom (z : Vec3) : ℝ :=
  gainExp (1 / 4) ((1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • z) + Real.pi * (weightM z ^ 1 * gaussTail z)

lemma integrable_kerDom : Integrable kerDom := by
  obtain ⟨_, _, h⟩ := gain_row_half
  exact (h 0).1.add ((integrable_weightM_gaussTail 1).const_mul _)

lemma sub3_sub_self (v z : Vec3) : sub3 v (v - z) = z := by
  funext i; simp [sub3]

lemma gain_le_kerDom (v z : Vec3) :
    gainExp (1 / 4) v (v - z) ≤ gainExp (1 / 4) ((1 / 2 : ℝ) • 0) ((1 / 2 : ℝ) • z) := by
  have hr := norm3_nn z
  have hs := norm3_sq_eq z
  have hd := dist_sq_le v (v - z)
  rw [sub3_sub_self] at hd
  have hneg : sub3 0 z = -z := by funext i; simp [sub3]
  have hnorm : norm3 (-z) = norm3 z := by
    unfold norm3; congr 1; simp only [normSq3_eq, Pi.neg_apply]; ring
  have h0 : dot3 0 (smul3 (norm3 z)⁻¹ (-z)) = 0 := by simp [dot3]
  have h1 : dot3 z (smul3 (norm3 z)⁻¹ (-z)) ^ 2 ≤ norm3 z ^ 2 := by
    have h2 : dot3 z (smul3 (norm3 z)⁻¹ (-z)) = -((norm3 z)⁻¹ * norm3 z ^ 2) := by
      rw [hs]; simp only [normSq3, dot3, smul3, Fin.sum_univ_three, Pi.neg_apply]; ring
    rw [h2, neg_sq]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rcases hr.eq_or_lt with h3 | h3
    · rw [← h3]; simp
    · rw [sq, inv_mul_cancel_left₀ h3.ne']
  rw [gainExp_half]
  unfold gainExp
  rw [sub3_sub_self, hneg, hnorm, h0]
  have hc : 0 ≤ 2 / (Real.sqrt (2 * Real.pi) * norm3 z) := by positivity
  have he := Real.exp_le_exp.mpr (show -(1 / 4 * (dot3 v (smul3 (norm3 z)⁻¹ z) ^ 2 +
      dot3 (v - z) (smul3 (norm3 z)⁻¹ z) ^ 2)) ≤
        -(1 / 16 * (0 ^ 2 + dot3 z (smul3 (norm3 z)⁻¹ (-z)) ^ 2)) by nlinarith)
  have hp := mul_nonneg hc (Real.exp_pos (-(1 / 16 * (0 ^ 2 +
    dot3 z (smul3 (norm3 z)⁻¹ (-z)) ^ 2)))).le
  linarith [mul_le_mul_of_nonneg_left he hc]

lemma loss_le_kerDom (v z : Vec3) :
    lossKer v (v - z) ≤ Real.pi * (weightM z ^ 1 * gaussTail z) := by
  have hr := norm3_nn z
  have hd := dist_sq_le_two v (v - z)
  rw [sub3_sub_self, norm3_sq_eq] at hd
  have hM : Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian (v - z)) ≤ gaussTail z := by
    refine (mul_le_mul (sqrtM_le v) (sqrtM_le (v - z)) (sqrtM_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, gaussTail]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold lossKer
  rw [sub3_sub_self, mul_assoc, pow_one]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  exact mul_le_mul (norm3_le_weightM z) hM (mul_nonneg (sqrtM_nonneg _) (sqrtM_nonneg _))
    (weightM_pos z).le

lemma abs_kernel_le_kerDom (v z : Vec3) : |carlemanKernel 1 v (v - z)| ≤ kerDom z :=
  (abs_kernel_le v (v - z)).trans (add_le_add (gain_le_kerDom v z) (loss_le_kerDom v z))

/-- At fixed `z` the kernel `k(v, v - z)` is continuous in `v`. -/
lemma continuous_kernel_shift (z : Vec3) : Continuous (fun v : Vec3 => carlemanKernel 1 v (v - z)) := by
  have h : (fun v : Vec3 => carlemanKernel 1 v (v - z)) = fun v =>
      2 / (Real.sqrt (2 * Real.pi) * norm3 z) *
        Real.exp (-(1 / 4 * (dot3 v (smul3 (norm3 z)⁻¹ z) ^ 2 +
          dot3 (v - z) (smul3 (norm3 z)⁻¹ z) ^ 2))) -
      Real.pi * norm3 z * (Real.sqrt (unitMaxwellian v) * Real.sqrt (unitMaxwellian (v - z))) := by
    funext v
    rw [carlemanKernel_eq, gainExp, lossKer, sub3_sub_self]
  have hdot : ∀ u : Vec3, Continuous (fun v : Vec3 => dot3 v u) := fun u => by
    unfold dot3; fun_prop
  have hs : Continuous (fun v : Vec3 => v - z) := continuous_id.sub continuous_const
  rw [h]
  refine (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
    (((hdot _).pow 2).add (((hdot _).comp hs).pow 2))).neg)).sub ?_
  exact continuous_const.mul (continuous_sqrtM.mul (continuous_sqrtM.comp hs))

end HardSphereFluctuations.Proofs.Background.KernelBoundsAux
