-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import HardSphereFluctuations.Proofs.OperatorAndBackground
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
Maxwellian weights, Gaussian moments, collision-frequency bounds, Cauchy–Schwarz
-/

namespace HardSphereFluctuations.Lemma62.H2

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62 HardSphereFluctuations.Proofs

/-! ### Elementary facts on `|v|²`, `M` and `ϖ` -/

lemma normSq3_eq (v : Vec3) : normSq3 v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  unfold normSq3 dot3; simp only [Fin.sum_univ_three]; ring

lemma normSq3_nn (v : Vec3) : 0 ≤ normSq3 v := by rw [normSq3_eq]; positivity

lemma continuous_normSq3 : Continuous normSq3 := by unfold normSq3 dot3; fun_prop

lemma measurable_norm3 : Measurable norm3 :=
  (Real.continuous_sqrt.comp continuous_normSq3).measurable

lemma norm3_nn (v : Vec3) : 0 ≤ norm3 v := Real.sqrt_nonneg _

lemma norm3_sq_eq (v : Vec3) : norm3 v ^ 2 = normSq3 v := Real.sq_sqrt (normSq3_nn v)

lemma M_pos (v : Vec3) : 0 < unitMaxwellian v := by unfold unitMaxwellian; positivity

lemma continuous_M : Continuous unitMaxwellian :=
  continuous_const.mul (Real.continuous_exp.comp ((continuous_normSq3.neg).div_const 2))

lemma M_le_one (v : Vec3) : unitMaxwellian v ≤ 1 := by
  unfold unitMaxwellian
  have h1 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
  have h2 : Real.exp (-(normSq3 v) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [normSq3_nn v])
  exact (mul_le_of_le_one_left (Real.exp_pos _).le h1).trans h2

lemma hM_pos (v : Vec3) : 0 < halfMaxwellian v := Real.sqrt_pos.mpr (M_pos v)

lemma continuous_hM : Continuous halfMaxwellian := Real.continuous_sqrt.comp continuous_M

lemma hM_sq (v : Vec3) : halfMaxwellian v ^ 2 = unitMaxwellian v := Real.sq_sqrt (M_pos v).le

lemma hM_le_one (v : Vec3) : halfMaxwellian v ≤ 1 := by
  unfold halfMaxwellian; exact Real.sqrt_le_one.mpr (M_le_one v)

lemma M_le_hM (v : Vec3) : unitMaxwellian v ≤ halfMaxwellian v := by
  rw [← hM_sq]; nlinarith [hM_pos v, hM_le_one v]

lemma hM_eq_rpow (v : Vec3) : halfMaxwellian v = unitMaxwellian v ^ ((1 : ℝ) / 2) :=
  Real.sqrt_eq_rpow _

lemma hM_le_exp (v : Vec3) : halfMaxwellian v ≤ Real.exp (-(1 / 4 * normSq3 v)) := by
  unfold halfMaxwellian
  refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le, ?_⟩
  have h1 : (2 * Real.pi) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
  have h2 : Real.exp (-(1 / 4 * normSq3 v)) ^ 2 = Real.exp (-(normSq3 v) / 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [h2]; unfold unitMaxwellian
  exact mul_le_of_le_one_left (Real.exp_pos _).le h1

/-- On `|v| ≤ R` the weight `ϖ` is bounded below, so `ϖ ≤ C_R M` there. -/
lemma hM_ball_comparable (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Vec3, norm3 v ≤ R → halfMaxwellian v ≤ C * unitMaxwellian v := by
  set m : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(R ^ 2) / 2) with hm
  have hm0 : 0 < m := by rw [hm]; positivity
  refine ⟨(Real.sqrt m)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hm0), fun v hv => ?_⟩
  have h1 : normSq3 v ≤ R ^ 2 := by
    rw [← norm3_sq_eq]; exact pow_le_pow_left₀ (norm3_nn v) hv 2
  have h2 : m ≤ unitMaxwellian v := by
    rw [hm]; unfold unitMaxwellian
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have h3 : Real.sqrt m ≤ halfMaxwellian v := Real.sqrt_le_sqrt h2
  rw [← hM_sq v, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hm0), sq]
  exact mul_le_mul_of_nonneg_left h3 (hM_pos v).le

/-! ### Gaussian moments -/

lemma one_add_pow_le_exp (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ m ≤ C * Real.exp (c * x) := by
  refine ⟨(m.factorial : ℝ) / c ^ m * Real.exp c, by positivity, fun x hx => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (c * (1 + x)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  have h2 : Real.exp (c * (1 + x)) = Real.exp c * Real.exp (c * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2] at h1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

lemma integrable_exp_normSq3 {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vec3 => Real.exp (-(a * normSq3 v))) volume := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) volume := integrable_exp_neg_mul_sq ha
  have h3 : Integrable (fun v : Vec3 => ∏ i : Fin 3, Real.exp (-a * v i ^ 2)) volume :=
    Integrable.fintype_prod (fun _ => h1)
  refine h3.congr (ae_of_all _ fun v => ?_)
  simp only [Fin.prod_univ_three, ← Real.exp_add, normSq3_eq]
  congr 1; ring

lemma integrable_poly_exp (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vec3 => (1 + normSq3 v) ^ k * Real.exp (-(a * normSq3 v))) volume := by
  obtain ⟨C, hC, hle⟩ := one_add_pow_le_exp k (half_pos ha)
  refine ((integrable_exp_normSq3 (half_pos ha)).const_mul C).mono' ?_ (ae_of_all _ fun v => ?_)
  · exact (((continuous_const.add continuous_normSq3).pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_normSq3).neg)).aestronglyMeasurable
  · have h0 := normSq3_nn v
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 + normSq3 v) ^ k * Real.exp (-(a * normSq3 v))
        ≤ C * Real.exp (a / 2 * normSq3 v) * Real.exp (-(a * normSq3 v)) :=
          mul_le_mul_of_nonneg_right (hle _ h0) (Real.exp_pos _).le
      _ = C * Real.exp (-(a / 2 * normSq3 v)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- `∫ (1 + |v|²)^k ϖ(v) dv < ∞`. -/
lemma integrable_poly_hM (k : ℕ) :
    Integrable (fun v : Vec3 => (1 + normSq3 v) ^ k * halfMaxwellian v) volume := by
  refine (integrable_poly_exp k (show (0 : ℝ) < 1 / 4 by norm_num)).mono' ?_ (ae_of_all _ fun v => ?_)
  · exact (((continuous_const.add continuous_normSq3).pow k).mul continuous_hM).aestronglyMeasurable
  · have h0 := normSq3_nn v
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hM_pos v).le)]
    exact mul_le_mul_of_nonneg_left (hM_le_exp v) (by positivity)

/-! ### The collision frequency `λ` -/

lemma measurable_freq : Measurable collisionFreq := by
  have h : collisionFreq = fun v =>
      ∫ w : Vec3, Real.pi * norm3 (sub3 v w) * unitMaxwellian w := funext collisionFreq_eq_integral
  rw [h]
  have hsub : Continuous (fun p : Vec3 × Vec3 => sub3 p.1 p.2) :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd)
  have hcont : Continuous (fun p : Vec3 × Vec3 =>
      Real.pi * norm3 (sub3 p.1 p.2) * unitMaxwellian p.2) :=
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_normSq3.comp hsub))).mul
      (continuous_M.comp continuous_snd)
  exact hcont.stronglyMeasurable.integral_prod_right.measurable

/-- `c₁ ≤ λ(v) ≤ c₂ (1 + |v|²)`. -/
lemma freq_bounds : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ v : Vec3, c₁ ≤ collisionFreq v ∧ collisionFreq v ≤ c₂ * (1 + normSq3 v) := by
  obtain ⟨c₁, c₂, h1, h2, h⟩ := collision_freq_comparable_proof
  refine ⟨c₁, c₂, h1, h2, fun v => ?_⟩
  have h0 := normSq3_nn v
  have hw1 : 1 ≤ weightM v := by unfold weightM; exact Real.one_le_sqrt.mpr (by linarith)
  have hw2 : weightM v ≤ 1 + normSq3 v := by
    unfold weightM; exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact ⟨by nlinarith [(h v).1], (h v).2.trans (mul_le_mul_of_nonneg_left hw2 h2.le)⟩

lemma freq_pos (v : Vec3) : 0 < collisionFreq v := by
  obtain ⟨c₁, _, h1, _, h⟩ := freq_bounds
  exact lt_of_lt_of_le h1 (h v).1

/-! ### Real Cauchy–Schwarz -/

lemma integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  refine (hf2.add hg2).mono' (hf.mul hg) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
  constructor <;> nlinarith [sq_nonneg (f x + g x), sq_nonneg (f x - g x), sq_nonneg (f x), sq_nonneg (g x)]

lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hfg := integrable_mul_of_sq hf hg hf2 hg2
  have hq : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + (2 * ∫ x, f x * g x ∂μ) * t +
      ∫ x, g x ^ 2 ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have h1 : (fun x => (t * f x + g x) ^ 2) =
        fun x => ((t * t) * f x ^ 2 + (2 * t) * (f x * g x)) + g x ^ 2 := by funext x; ring
    have i1 : Integrable (fun x => (t * t) * f x ^ 2) μ := hf2.const_mul _
    have i2 : Integrable (fun x => (2 * t) * (f x * g x)) μ := hfg.const_mul _
    have i3 : Integrable (fun x => (t * t) * f x ^ 2 + (2 * t) * (f x * g x)) μ := i1.add i2
    rw [h1, integral_add i3 hg2, integral_add i1 i2, integral_const_mul, integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

/-- The square of a sum of three terms. -/
lemma sq_sum_three_le (a : Fin 3 → ℝ) : (∑ j, a j) ^ 2 ≤ 3 * ∑ j, a j ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 1 - a 2)]

lemma sq_sum_five_le (a : Fin 5 → ℝ) : (∑ j, a j) ^ 2 ≤ 5 * ∑ j, a j ^ 2 := by
  simp only [Fin.sum_univ_five]
  nlinarith [sq_nonneg (a 0 - a 1), sq_nonneg (a 0 - a 2), sq_nonneg (a 0 - a 3), sq_nonneg (a 0 - a 4),
    sq_nonneg (a 1 - a 2), sq_nonneg (a 1 - a 3), sq_nonneg (a 1 - a 4), sq_nonneg (a 2 - a 3),
    sq_nonneg (a 2 - a 4), sq_nonneg (a 3 - a 4)]

/-! ### The invariant projection in the orthonormal basis `invBasis` -/

lemma invBasis_four (v : Vec3) : invBasis 4 v = invBasisE v := by
  change Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1) = (normSq3 v - 3) / Real.sqrt 6
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h : Real.sqrt (2 / 3 : ℝ) * Real.sqrt 6 = 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 / 3 : ℝ) * 6 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [eq_div_iff h6]
  unfold energyMode
  linear_combination ((normSq3 v - 3) / 2) * h

lemma continuous_invBasis (i : Fin 5) : Continuous (invBasis i) := by
  fin_cases i
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact continuous_const.mul (((continuous_normSq3.sub continuous_const).div_const 2).add continuous_const)

lemma coord_sq_le (v : Vec3) (j : Fin 3) : v j ^ 2 ≤ normSq3 v := by
  rw [normSq3_eq]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

lemma invBasis_sq_le (i : Fin 5) (v : Vec3) : invBasis i v ^ 2 ≤ 9 * (1 + normSq3 v) ^ 2 := by
  have h0 := normSq3_nn v
  have hc : ∀ j : Fin 3, v j ^ 2 ≤ 9 * (1 + normSq3 v) ^ 2 := fun j => by
    nlinarith [coord_sq_le v j]
  fin_cases i
  · change (1 : ℝ) ^ 2 ≤ _; nlinarith
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · change invBasis 4 v ^ 2 ≤ _
    rw [invBasis_four]; unfold invBasisE
    rw [div_pow, Real.sq_sqrt (by norm_num), div_le_iff₀ (by norm_num)]
    nlinarith

/-- `P f = ∑ᵢ ⟨f, eᵢ⟩_M eᵢ`. -/
lemma projInvariants_eq (f : Vec3 → ℝ) (v : Vec3) :
    projInvariants f v = ∑ i : Fin 5, (∫ u, f u * (invBasis i u * unitMaxwellian u)) * invBasis i v := by
  unfold projInvariants
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, invBasis_four]
  have e0 : ∀ u : Vec3, invBasis 0 u = 1 := fun _ => rfl
  have e1 : ∀ u : Vec3, invBasis 1 u = u 0 := fun _ => rfl
  have e2 : ∀ u : Vec3, invBasis 2 u = u 1 := fun _ => rfl
  have e3 : ∀ u : Vec3, invBasis 3 u = u 2 := fun _ => rfl
  simp only [e0, e1, e2, e3, one_mul, mul_one, mul_assoc]
  ring

/-- `P f ≡ 0` forces all five coefficients to vanish. -/
lemma coeff_eq_zero_of_proj {f : Vec3 → ℝ} (h : ∀ v, projInvariants f v = 0) (i : Fin 5) :
    ∫ u, f u * (invBasis i u * unitMaxwellian u) = 0 := by
  set c : Fin 5 → ℝ := fun i => ∫ u, f u * (invBasis i u * unitMaxwellian u) with hc
  have h6 : (0 : ℝ) < (Real.sqrt 6)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have key : ∀ v : Vec3, c 0 + c 1 * v 0 + c 2 * v 1 + c 3 * v 2 +
      c 4 * ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - 3) * (Real.sqrt 6)⁻¹) = 0 := fun v => by
    have h1 := h v
    rw [projInvariants_eq] at h1
    simp only [Fin.sum_univ_five, invBasis_four] at h1
    unfold invBasisE at h1
    rw [normSq3_eq, div_eq_mul_inv] at h1
    have e0 : invBasis 0 v = 1 := rfl
    have e1 : invBasis 1 v = v 0 := rfl
    have e2 : invBasis 2 v = v 1 := rfl
    have e3 : invBasis 3 v = v 2 := rfl
    rw [e0, e1, e2, e3, mul_one] at h1
    simpa [hc, invBasis_four, invBasisE, normSq3_eq, div_eq_mul_inv] using h1
  have k0 := key ![0, 0, 0]
  have k1 := key ![1, 0, 0]
  have k1' := key ![-1, 0, 0]
  have k2 := key ![0, 1, 0]
  have k2' := key ![0, -1, 0]
  have k3 := key ![0, 0, 1]
  have k3' := key ![0, 0, -1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at k0 k1 k1' k2 k2' k3 k3'
  have c4 : c 4 = 0 := by
    have : c 4 * (Real.sqrt 6)⁻¹ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right h6.ne'
  rw [c4] at k0 k1 k1' k2 k2' k3 k3'
  change c i = 0
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith
  · change c 3 = 0; linarith
  · exact c4

end HardSphereFluctuations.Lemma62.H2
