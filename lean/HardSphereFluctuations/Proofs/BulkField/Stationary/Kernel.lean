-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import HardSphereFluctuations.Proofs.BulkSpectra
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The double age integral as an inverse time Fourier transform

The function `e^{-a |x|}` is written as `π⁻¹ ∫ cos(ω x) a / (ω² + a²) dω` by Fourier inversion. The
integrals over the two ages are then elementary, and Fubini's theorem gives the formula for all
positive decay rates, equal or not.
-/

namespace HardSphereFluctuations.Proofs.BulkField.Stat

open MeasureTheory Filter Topology Set
open scoped FourierTransform

/-! ### Fourier inversion for `e^{-a |x|}` -/

lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-(a * |x|))) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    dsimp only
    rw [abs_of_nonpos hx]; congr 1; ring
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun (fun x hx => ?_)
      measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hx]; congr 1; ring

/-- The Fourier transform of `e^{-a |x|}`. -/
lemma integral_cexp_mul_exp_neg_abs {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (((-(ω * x) : ℝ) : ℂ) * Complex.I) * ((Real.exp (-(a * |x|)) : ℝ) : ℂ) =
      ((2 * a / (ω ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have hre1 : 0 < ((a : ℂ) - ω * Complex.I).re := by simpa using ha
  have hre2 : (-(a : ℂ) - ω * Complex.I).re < 0 := by simpa using ha
  have hL : EqOn (fun x : ℝ => Complex.exp (((-(ω * x) : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-(a * |x|)) : ℝ) : ℂ))
      (fun x : ℝ => Complex.exp (((a : ℂ) - ω * Complex.I) * x)) (Iic 0) := by
    intro x hx
    dsimp only
    rw [abs_of_nonpos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hR : EqOn (fun x : ℝ => Complex.exp (((-(ω * x) : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-(a * |x|)) : ℝ) : ℂ))
      (fun x : ℝ => Complex.exp ((-(a : ℂ) - ω * Complex.I) * x)) (Ioi 0) := by
    intro x hx
    dsimp only
    rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hIL := (integrableOn_exp_mul_complex_Iic hre1 0).congr_fun hL.symm measurableSet_Iic
  have hIR := (integrableOn_exp_mul_complex_Ioi hre2 0).congr_fun hR.symm measurableSet_Ioi
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIL hIR,
    setIntegral_congr_fun measurableSet_Iic hL, setIntegral_congr_fun measurableSet_Ioi hR,
    integral_exp_mul_complex_Iic hre1, integral_exp_mul_complex_Ioi hre2]
  have h1 : (a : ℂ) - ω * Complex.I ≠ 0 := fun h => hre1.ne' (by rw [h]; rfl)
  have h2 : -(a : ℂ) - ω * Complex.I ≠ 0 := fun h => hre2.ne (by rw [h]; rfl)
  have h3 : ((ω : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (ω ^ 2 + a ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hprod : ((a : ℂ) - ω * Complex.I) * (-(a : ℂ) - ω * Complex.I) =
      -((ω : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    linear_combination ((ω : ℂ) ^ 2) * Complex.I_sq
  push_cast
  simp only [mul_zero, Complex.exp_zero]
  rw [div_add_div _ _ h1 h2, hprod, div_eq_div_iff (neg_ne_zero.mpr h3) h3]
  ring

lemma integrable_lorentzian {a : ℝ} (ha : 0 < a) :
    Integrable (fun ω : ℝ => a / (ω ^ 2 + a ^ 2)) := by
  refine ((integrable_inv_one_add_sq.comp_div ha.ne').const_mul (1 / a)).congr
    (.of_forall fun ω => ?_)
  dsimp only
  have h1 : ω ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h2 : 1 + (ω / a) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Fourier inversion for `e^{-a |x|}`. -/
lemma exp_neg_abs_eq_integral_cos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Real.exp (-(a * |x|)) = Real.pi⁻¹ * ∫ ω : ℝ, Real.cos (ω * x) * (a / (ω ^ 2 + a ^ 2)) := by
  let f : ℝ → ℂ := fun x => ((Real.exp (-(a * |x|)) : ℝ) : ℂ)
  have hfc : Continuous f := by dsimp only [f]; fun_prop
  have hfi : Integrable f := (integrable_exp_neg_mul_abs ha).ofReal
  have hF : 𝓕 f = fun ξ : ℝ => ((2 * a / ((2 * Real.pi * ξ) ^ 2 + a ^ 2) : ℝ) : ℂ) := by
    funext ξ
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_cexp_mul_exp_neg_abs ha]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [f]
    rw [smul_eq_mul]
    congr 2
    push_cast; ring
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hFi : Integrable (𝓕 f) := by
    rw [hF]
    refine Integrable.ofReal ?_
    refine (((integrable_lorentzian ha).comp_mul_left' hpi).const_mul 2).congr
      (.of_forall fun ξ => ?_)
    change 2 * (a / ((2 * Real.pi * ξ) ^ 2 + a ^ 2)) = 2 * a / ((2 * Real.pi * ξ) ^ 2 + a ^ 2)
    ring
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfi hFi) x
  rw [hF, Real.fourierInv_eq'] at hinv
  have hre := congrArg Complex.re hinv
  have hint : Integrable (fun v : ℝ => Complex.exp (((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * Complex.I) •
      ((2 * a / ((2 * Real.pi * v) ^ 2 + a ^ 2) : ℝ) : ℂ)) := by
    rw [hF] at hFi
    refine hFi.norm.mono' ?_ (.of_forall fun v => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have hne : ∀ v : ℝ, (2 * Real.pi * v) ^ 2 + a ^ 2 ≠ 0 := fun v => by positivity
      have hc1 : Continuous fun v : ℝ =>
          Complex.exp (((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * Complex.I) := by
        have : Continuous fun v : ℝ => 2 * Real.pi * inner ℝ v x :=
          continuous_const.mul (continuous_id.inner continuous_const)
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp this).mul continuous_const)
      have hc2 : Continuous fun v : ℝ => 2 * a / ((2 * Real.pi * v) ^ 2 + a ^ 2) :=
        continuous_const.div (by fun_prop) hne
      exact hc1.smul (Complex.continuous_ofReal.comp hc2)
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre2 := integral_re hint
  simp only [RCLike.re_to_complex] at hre2
  rw [← hre2] at hre
  have hpt : ∀ v : ℝ, (Complex.exp (((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * Complex.I) •
      ((2 * a / ((2 * Real.pi * v) ^ 2 + a ^ 2) : ℝ) : ℂ)).re =
      2 * (Real.cos ((2 * Real.pi * v) * x) * (a / ((2 * Real.pi * v) ^ 2 + a ^ 2))) := by
    intro v
    rw [smul_eq_mul, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re,
      show inner ℝ v x = x * v from rfl]
    rw [show 2 * Real.pi * (x * v) = 2 * Real.pi * v * x by ring]
    ring
  simp_rw [hpt] at hre
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun ω : ℝ => Real.cos (ω * x) * (a / (ω ^ 2 + a ^ 2))) (2 * Real.pi)] at hre
  have hfx : (f x).re = Real.exp (-(a * |x|)) := Complex.ofReal_re _
  rw [hfx, abs_of_pos (by positivity), smul_eq_mul] at hre
  rw [← hre, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

/-! ### The age integrals at a fixed frequency -/

lemma integrableOn_exp_neg_Ioi {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun r : ℝ => Real.exp (-(d * r))) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [neg_mul]

lemma integral_exp_neg_Ioi {d : ℝ} (hd : 0 < d) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(d * r)) = d⁻¹ := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hd) 0
  simp only [neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at h
  exact h

private lemma integrableOn_exp_mul_bdd {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ r, |f r| ≤ 1) : IntegrableOn (fun r : ℝ => Real.exp (-(d * r)) * f r) (Ioi 0) := by
  refine (integrableOn_exp_neg_Ioi hd).mono' ?_ (.of_forall fun r => ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hb r)

private lemma cos_sin_sq {d : ℝ} (hd : 0 < d) (ω : ℝ) :
    (∫ r in Ioi (0 : ℝ), Real.exp (-(d * r)) * Real.cos (ω * r)) ^ 2 +
      (∫ r in Ioi (0 : ℝ), Real.exp (-(d * r)) * Real.sin (ω * r)) ^ 2 = (ω ^ 2 + d ^ 2)⁻¹ := by
  have hk : normSq3 (fun i : Fin 3 => if i = 0 then 1 else 0) = 1 := by
    simp [normSq3, dot3]
  have h := (bulk_time_fourier_and_heat_multipliers_proof d 1
    (fun i : Fin 3 => if i = 0 then 1 else 0) 0 ω hd one_pos (by rw [hk]; exact one_ne_zero)).2.1
  simpa only [hk, mul_one] using h

/-- The two age integrals of a cosine wave. -/
lemma integral_age_cos {d : ℝ} (hd : 0 < d) (ω τ : ℝ) :
    ∫ r in Ioi (0 : ℝ), ∫ r' in Ioi (0 : ℝ),
        Real.exp (-(d * r)) * Real.exp (-(d * r')) * Real.cos (ω * ((τ - r) + r')) =
      Real.cos (ω * τ) * (ω ^ 2 + d ^ 2)⁻¹ := by
  set C : ℝ := ∫ r in Ioi (0 : ℝ), Real.exp (-(d * r)) * Real.cos (ω * r) with hC
  set S : ℝ := ∫ r in Ioi (0 : ℝ), Real.exp (-(d * r)) * Real.sin (ω * r) with hS
  have hCi : IntegrableOn (fun r : ℝ => Real.exp (-(d * r)) * Real.cos (ω * r)) (Ioi 0) :=
    integrableOn_exp_mul_bdd hd (by fun_prop) fun _ => Real.abs_cos_le_one _
  have hSi : IntegrableOn (fun r : ℝ => Real.exp (-(d * r)) * Real.sin (ω * r)) (Ioi 0) :=
    integrableOn_exp_mul_bdd hd (by fun_prop) fun _ => Real.abs_sin_le_one _
  have hinner : ∀ r : ℝ, ∫ r' in Ioi (0 : ℝ),
        Real.exp (-(d * r)) * Real.exp (-(d * r')) * Real.cos (ω * ((τ - r) + r')) =
      (Real.cos (ω * τ) * C - Real.sin (ω * τ) * S) * (Real.exp (-(d * r)) * Real.cos (ω * r)) +
        (Real.sin (ω * τ) * C + Real.cos (ω * τ) * S) * (Real.exp (-(d * r)) * Real.sin (ω * r)) := by
    intro r
    have hpt : ∀ r' : ℝ,
        Real.exp (-(d * r)) * Real.exp (-(d * r')) * Real.cos (ω * ((τ - r) + r')) =
        (Real.exp (-(d * r)) * Real.cos (ω * (τ - r))) * (Real.exp (-(d * r')) * Real.cos (ω * r')) -
        (Real.exp (-(d * r)) * Real.sin (ω * (τ - r))) *
          (Real.exp (-(d * r')) * Real.sin (ω * r')) := by
      intro r'; rw [mul_add ω, Real.cos_add]; ring
    simp_rw [hpt]
    rw [integral_sub (hCi.const_mul _) (hSi.const_mul _), integral_const_mul, integral_const_mul,
      ← hC, ← hS, mul_sub ω, Real.cos_sub, Real.sin_sub]
    ring
  simp_rw [hinner]
  rw [integral_add (hCi.const_mul _) (hSi.const_mul _), integral_const_mul, integral_const_mul,
    ← hC, ← hS, ← cos_sin_sq hd ω, ← hC, ← hS]
  ring

/-! ### The double age integral -/

/-- The double age integral with the decay rates `d` of the test and `a` of the velocity. -/
theorem integral_age_exp_abs {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (τ : ℝ) :
    ∫ r in Ioi (0 : ℝ), ∫ r' in Ioi (0 : ℝ),
        Real.exp (-(d * (r + r') + a * |(τ - r) + r'|)) =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, Real.cos (ω * τ) *
        (2 * a / ((ω ^ 2 + a ^ 2) * (ω ^ 2 + d ^ 2))) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p ω =>
    Real.exp (-(d * p.1)) * Real.exp (-(d * p.2)) * Real.cos (ω * ((τ - p.1) + p.2)) *
      (a / (ω ^ 2 + a ^ 2))
  have hE : Integrable (fun p : ℝ × ℝ => Real.exp (-(d * p.1)) * Real.exp (-(d * p.2)))
      (μ.prod μ) := (integrableOn_exp_neg_Ioi hd).mul_prod (integrableOn_exp_neg_Ioi hd)
  have hne : ∀ ω : ℝ, ω ^ 2 + a ^ 2 ≠ 0 := fun ω => by positivity
  have hFi : Integrable (Function.uncurry F) ((μ.prod μ).prod volume) := by
    refine (hE.mul_prod (integrable_lorentzian ha)).mono' ?_ (.of_forall fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      dsimp only [F, Function.uncurry_def]
      refine Continuous.mul (by fun_prop) (continuous_const.div (by fun_prop) fun z => hne _)
    · dsimp only [F, Function.uncurry_def]
      have h1 : 0 ≤ a / (z.2 ^ 2 + a ^ 2) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) h1
  have hswap := integral_integral_swap hFi
  have hleft : ∀ p : ℝ × ℝ, ∫ ω : ℝ, F p ω =
      Real.pi * Real.exp (-(d * (p.1 + p.2) + a * |(τ - p.1) + p.2|)) := by
    intro p
    dsimp only [F]
    simp_rw [mul_assoc (Real.exp (-(d * p.1)) * Real.exp (-(d * p.2)))]
    rw [integral_const_mul, neg_add, Real.exp_add, exp_neg_abs_eq_integral_cos ha, mul_add, neg_add,
      Real.exp_add]
    have hpi := Real.pi_ne_zero
    rw [mul_left_comm Real.pi, mul_inv_cancel_left₀ hpi]
  have hright : ∀ ω : ℝ, ∫ p : ℝ × ℝ, F p ω ∂(μ.prod μ) =
      (1 / 2) * (Real.cos (ω * τ) * (2 * a / ((ω ^ 2 + a ^ 2) * (ω ^ 2 + d ^ 2)))) := by
    intro ω
    dsimp only [F]
    rw [integral_mul_const]
    have hi : Integrable (fun p : ℝ × ℝ => Real.exp (-(d * p.1)) * Real.exp (-(d * p.2)) *
        Real.cos (ω * ((τ - p.1) + p.2))) (μ.prod μ) := by
      refine hE.mono' (by fun_prop) (.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    rw [integral_prod _ hi]
    dsimp only
    rw [integral_age_cos hd ω τ]
    have h1 := hne ω
    have h2 : ω ^ 2 + d ^ 2 ≠ 0 := by positivity
    field_simp
  simp_rw [hleft, hright] at hswap
  rw [integral_const_mul, integral_const_mul] at hswap
  have hLi : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(d * (p.1 + p.2) + a * |(τ - p.1) + p.2|))) (μ.prod μ) := by
    refine hE.mono' (by fun_prop) (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ a * |(τ - p.1) + p.2| := by positivity
    linarith
  rw [integral_prod _ hLi] at hswap
  have hpi := Real.pi_ne_zero
  rw [mul_inv, mul_assoc, ← one_div (2 : ℝ), mul_left_comm, ← hswap, ← mul_assoc, inv_mul_cancel₀ hpi,
    one_mul]

end HardSphereFluctuations.Proofs.BulkField.Stat
