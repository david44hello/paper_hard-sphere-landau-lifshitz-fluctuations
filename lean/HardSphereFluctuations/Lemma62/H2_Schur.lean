-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
Quadratic-form Schur test with variable row/column bounds, applied to `K_{1/2}`
-/

namespace HardSphereFluctuations.Lemma62.H2

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62 HardSphereFluctuations.Proofs

/-- `∫ |K(v,w)| dv ≤ α(w)` gives `∫∫ |K(v,w)| F(w)² ≤ ∫ α F²` with product integrability. -/
lemma schur_half {K : Vec3 → Vec3 → ℝ} (hK : Measurable (fun p : Vec3 × Vec3 => K p.1 p.2))
    {α F : Vec3 → ℝ} (hF : Measurable F) (hαF : Integrable (fun w => α w * F w ^ 2) volume)
    (hcol : ∀ w, Integrable (fun v => |K v w|) volume ∧ (∫ v, |K v w|) ≤ α w) :
    Integrable (fun p : Vec3 × Vec3 => |K p.1 p.2| * F p.2 ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) ∧
    (∫ p : Vec3 × Vec3, |K p.1 p.2| * F p.2 ^ 2
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) ≤ ∫ w, α w * F w ^ 2 := by
  have hm : Measurable (fun p : Vec3 × Vec3 => |K p.1 p.2| * F p.2 ^ 2) :=
    (continuous_abs.measurable.comp hK).mul ((hF.comp measurable_snd).pow_const 2)
  have hle : ∀ w, (∫ v, |K v w| * F w ^ 2) ≤ α w * F w ^ 2 := fun w => by
    rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (hcol w).2 (sq_nonneg _)
  have hnn : ∀ w, 0 ≤ ∫ v, |K v w| * F w ^ 2 := fun w =>
    integral_nonneg fun v => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hInt1 : Integrable (fun w => ∫ v, |K v w| * F w ^ 2) volume := by
    refine hαF.mono' hm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (hnn w)]; exact hle w
  have hInt : Integrable (fun p : Vec3 × Vec3 => |K p.1 p.2| * F p.2 ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun w => (hcol w).1.mul_const (F w ^ 2), hInt1.congr (ae_of_all _ fun w => ?_)⟩
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))).symm
  refine ⟨hInt, ?_⟩
  rw [integral_prod_symm _ hInt]
  exact integral_mono hInt1 hαF hle

/-- Schur test for the quadratic form: `F (K F)` is integrable and `∫ F (K F) ≤ ∫ α F²`. -/
lemma schur_form {K : Vec3 → Vec3 → ℝ} (hK : Measurable (fun p : Vec3 × Vec3 => K p.1 p.2))
    {α F : Vec3 → ℝ} (hF : Measurable F) (hαF : Integrable (fun w => α w * F w ^ 2) volume)
    (hrow : ∀ v, Integrable (fun w => |K v w|) volume ∧ (∫ w, |K v w|) ≤ α v)
    (hcol : ∀ w, Integrable (fun v => |K v w|) volume ∧ (∫ v, |K v w|) ≤ α w) :
    Integrable (fun v => F v * ∫ w, K v w * F w) volume ∧
    (∫ v, F v * ∫ w, K v w * F w) ≤ ∫ v, α v * F v ^ 2 := by
  obtain ⟨i1, b1⟩ := schur_half hK hF hαF hcol
  obtain ⟨i2', b2'⟩ := schur_half (K := fun v w => K w v) (hK.comp measurable_swap) hF hαF hrow
  have i2 : Integrable (fun p : Vec3 × Vec3 => |K p.1 p.2| * F p.1 ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := i2'.swap
  have b2 : (∫ p : Vec3 × Vec3, |K p.1 p.2| * F p.1 ^ 2
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) ≤ ∫ w, α w * F w ^ 2 := by
    refine le_trans (le_of_eq ?_) b2'
    exact (integral_prod_swap (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
      (fun p : Vec3 × Vec3 => |K p.2 p.1| * F p.2 ^ 2))
  have hm : Measurable (fun p : Vec3 × Vec3 => F p.1 * (K p.1 p.2 * F p.2)) :=
    (hF.comp measurable_fst).mul (hK.mul (hF.comp measurable_snd))
  have hpt : ∀ p : Vec3 × Vec3, |F p.1 * (K p.1 p.2 * F p.2)| ≤
      (1 / 2) * (|K p.1 p.2| * F p.1 ^ 2 + |K p.1 p.2| * F p.2 ^ 2) := fun p => by
    rw [abs_mul, abs_mul]
    have h1 : 0 ≤ |K p.1 p.2| * (|F p.1| - |F p.2|) ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
    rw [← sq_abs (F p.1), ← sq_abs (F p.2)]
    linarith
  have i3 : Integrable (fun p : Vec3 × Vec3 => F p.1 * (K p.1 p.2 * F p.2))
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) :=
    ((i2.add i1).const_mul (1 / 2)).mono' hm.aestronglyMeasurable (ae_of_all _ hpt)
  have e : (∫ v, F v * ∫ w, K v w * F w) = ∫ p : Vec3 × Vec3, F p.1 * (K p.1 p.2 * F p.2)
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    rw [integral_prod _ i3]
    exact integral_congr_ae (ae_of_all _ fun v => (integral_const_mul _ _).symm)
  have h4 := integral_mono i3 ((i2.add i1).const_mul (1 / 2)) fun p => (le_abs_self _).trans (hpt p)
  rw [integral_const_mul, integral_add' i2 i1] at h4
  refine ⟨i3.integral_prod_left.congr (ae_of_all _ fun v =>
    integral_const_mul (F v) (fun w => K v w * F w)), ?_⟩
  rw [e]; linarith

/-- Row/column bounds for `K_b` split at radius `R`: `ε + C 1_{|v| ≤ R}` with `ε` as small as desired. -/
lemma carleman_split_bound {b : ℝ} (hb0 : 0 < b) (hb2 : b < 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ R C : ℝ, 0 < C ∧
      (∀ v : Vec3, Integrable (fun w => |carlemanKernel b v w|) volume ∧
        (∫ w, |carlemanKernel b v w|) ≤ ε + if norm3 v ≤ R then C else 0) ∧
      (∀ w : Vec3, Integrable (fun v => |carlemanKernel b v w|) volume ∧
        (∫ v, |carlemanKernel b v w|) ≤ ε + if norm3 w ≤ R then C else 0) := by
  obtain ⟨⟨C, hC, hrow, hcol⟩, ⟨Ct, hCt, htail⟩, _⟩ := carleman_kernel_schur_and_local_hs_proof b hb0 hb2
  set R : ℝ := max 1 (Ct / ε) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : Ct / ε ≤ R := le_max_right _ _
  have hsq : R ≤ Real.sqrt (1 + R ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq0 : 0 < Real.sqrt (1 + R ^ 2) := by positivity
  have htε : Ct / Real.sqrt (1 + R ^ 2) ≤ ε := by
    rw [div_le_iff₀ hsq0]
    rw [div_le_iff₀ hε] at hR2
    nlinarith
  have hw : ∀ v : Vec3, C / weightM v ≤ C := fun v => by
    have hw1 : 1 ≤ weightM v := by
      unfold weightM; exact Real.one_le_sqrt.mpr (by linarith [normSq3_nn v])
    exact div_le_self hC.le hw1
  refine ⟨R, C, hC, fun v => ⟨(hrow v).1, ?_⟩, fun w => ⟨(hcol w).1, ?_⟩⟩
  · by_cases hv : norm3 v ≤ R
    · rw [ite_eq_left hv]; linarith [(hrow v).2, hw v]
    · rw [ite_eq_right hv, add_zero]
      have h1 := ((htail R hR1).1 v).2
      have h2 : ∀ w, carlemanKernelTail b R v w = carlemanKernel b v w := fun w => by
        simp [carlemanKernelTail, carlemanKernelTrunc, hv]
      simp only [h2] at h1
      exact h1.trans htε
  · by_cases hv : norm3 w ≤ R
    · rw [ite_eq_left hv]; linarith [(hcol w).2, hw w]
    · rw [ite_eq_right hv, add_zero]
      have h1 := ((htail R hR1).2 w).2
      have h2 : ∀ v, carlemanKernelTail b R v w = carlemanKernel b v w := fun v => by
        simp [carlemanKernelTail, carlemanKernelTrunc, hv]
      simp only [h2] at h1
      exact h1.trans htε

end HardSphereFluctuations.Lemma62.H2
