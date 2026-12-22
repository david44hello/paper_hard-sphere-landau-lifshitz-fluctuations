-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
import HardSphereFluctuations.Lemma62.H2_Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
Weighted bounds for the invariant projection `P` (velocity and phase space)
-/

namespace HardSphereFluctuations.Lemma62.H2

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62

/-- Weighted bound: `∫ W₁ (P f)² ≤ C ∫ W₂ f²` as soon as `W₁ (1+|v|²)²` and
`M² (1+|v|²)² / W₂` are integrable. -/
lemma proj_weighted_bound {W₁ W₂ : Vec3 → ℝ} (h1m : Measurable W₁) (h2m : Measurable W₂)
    (h1 : ∀ v, 0 ≤ W₁ v) (h2 : ∀ v, 0 < W₂ v)
    (hI1 : Integrable (fun v => (1 + normSq3 v) ^ 2 * W₁ v) volume)
    (hI2 : Integrable (fun v => (1 + normSq3 v) ^ 2 * (unitMaxwellian v ^ 2 / W₂ v)) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec3 → ℝ, Measurable f → Integrable (fun v => W₂ v * f v ^ 2) volume →
      Integrable (fun v => W₁ v * projInvariants f v ^ 2) volume ∧
      (∫ v, W₁ v * projInvariants f v ^ 2) ≤ C * ∫ v, W₂ v * f v ^ 2 := by
  set J1 := ∫ v, (1 + normSq3 v) ^ 2 * W₁ v with hJ1
  set J2 := ∫ v, (1 + normSq3 v) ^ 2 * (unitMaxwellian v ^ 2 / W₂ v) with hJ2
  have hJ1n : 0 ≤ J1 := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (h1 v)
  have hJ2n : 0 ≤ J2 := integral_nonneg fun v =>
    mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (h2 v).le)
  have hns : Measurable normSq3 := continuous_normSq3.measurable
  refine ⟨5 * (5 * (9 * J2) * 9) * J1, by positivity, fun f hf hfI => ?_⟩
  set N := ∫ v, W₂ v * f v ^ 2 with hN
  have hNn : 0 ≤ N := integral_nonneg fun v => mul_nonneg (h2 v).le (sq_nonneg _)
  set c : Fin 5 → ℝ := fun i => ∫ u, f u * (invBasis i u * unitMaxwellian u) with hc
  have hci : ∀ i, c i ^ 2 ≤ N * (9 * J2) := by
    intro i
    have e1 : ∀ u, (Real.sqrt (W₂ u) * f u) ^ 2 = W₂ u * f u ^ 2 := fun u => by
      rw [mul_pow, Real.sq_sqrt (h2 u).le]
    have e2 : ∀ u, (invBasis i u * unitMaxwellian u / Real.sqrt (W₂ u)) ^ 2 =
        invBasis i u ^ 2 * (unitMaxwellian u ^ 2 / W₂ u) := fun u => by
      rw [div_pow, Real.sq_sqrt (h2 u).le, mul_pow, mul_div_assoc]
    have hm1 : AEStronglyMeasurable (fun u => Real.sqrt (W₂ u) * f u) volume :=
      (h2m.sqrt.mul hf).aestronglyMeasurable
    have hm2' : Measurable (fun u => invBasis i u * unitMaxwellian u / Real.sqrt (W₂ u)) :=
      ((continuous_invBasis i).measurable.mul continuous_M.measurable).div h2m.sqrt
    have hle : ∀ u, invBasis i u ^ 2 * (unitMaxwellian u ^ 2 / W₂ u) ≤
        9 * ((1 + normSq3 u) ^ 2 * (unitMaxwellian u ^ 2 / W₂ u)) := fun u => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (invBasis_sq_le i u) (div_nonneg (sq_nonneg _) (h2 u).le)
    have hi2 : Integrable (fun u => (invBasis i u * unitMaxwellian u / Real.sqrt (W₂ u)) ^ 2) volume := by
      refine (hI2.const_mul 9).mono' (hm2'.pow_const 2).aestronglyMeasurable (ae_of_all _ fun u => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), e2]
      exact hle u
    have hcs := sq_integral_mul_le hm1 hm2'.aestronglyMeasurable
      (hfI.congr (ae_of_all _ fun u => (e1 u).symm)) hi2
    have e3 : (∫ u, Real.sqrt (W₂ u) * f u * (invBasis i u * unitMaxwellian u / Real.sqrt (W₂ u))) = c i := by
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      have := (Real.sqrt_pos.mpr (h2 u)).ne'
      simp only
      field_simp
    rw [e3, integral_congr_ae (ae_of_all _ e1)] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ hNn)
    rw [hJ2, ← integral_const_mul]
    refine integral_mono hi2 (hI2.const_mul 9) fun u => ?_
    simp only
    rw [e2]; exact hle u
  have hP : ∀ v, projInvariants f v ^ 2 ≤ 5 * (5 * (9 * J2) * 9) * N * (1 + normSq3 v) ^ 2 := by
    intro v
    rw [projInvariants_eq]
    refine (sq_sum_five_le _).trans ?_
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
        (c i * invBasis i v) ^ 2 ≤ N * (9 * J2) * (9 * (1 + normSq3 v) ^ 2) := fun i _ => by
      rw [mul_pow]
      exact mul_le_mul (hci i) (invBasis_sq_le i v) (sq_nonneg _) (by positivity)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    push_cast at hsum
    linarith
  have hPm : Measurable (projInvariants f) := by
    have : projInvariants f = fun v => ∑ i : Fin 5, c i * invBasis i v := funext (projInvariants_eq f)
    rw [this]
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (continuous_invBasis i).measurable
  have hle : ∀ v, W₁ v * projInvariants f v ^ 2 ≤
      5 * (5 * (9 * J2) * 9) * N * ((1 + normSq3 v) ^ 2 * W₁ v) := fun v => by
    have := mul_le_mul_of_nonneg_left (hP v) (h1 v)
    linarith
  have hInt : Integrable (fun v => W₁ v * projInvariants f v ^ 2) volume := by
    refine (hI1.const_mul (5 * (5 * (9 * J2) * 9) * N)).mono' (h1m.mul (hPm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (h1 v) (sq_nonneg _))]
    exact hle v
  refine ⟨hInt, ?_⟩
  have h3 := integral_mono hInt (hI1.const_mul (5 * (5 * (9 * J2) * 9) * N)) hle
  rw [integral_const_mul] at h3
  linarith

lemma measurable_projInvariantsXV {g : Vec3 → Vec3 → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : Vec3 × Vec3 => projInvariants (g p.1) p.2) := by
  simp only [projInvariants_eq]
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable (fun x : Vec3 => ∫ u, g x u * (invBasis i u * unitMaxwellian u)) := by
    have h2 : Measurable (fun p : Vec3 × Vec3 => g p.1 p.2 * (invBasis i p.2 * unitMaxwellian p.2)) :=
      hg.mul (((continuous_invBasis i).measurable.comp measurable_snd).mul
        (continuous_M.measurable.comp measurable_snd))
    exact h2.stronglyMeasurable.integral_prod_right.measurable
  exact (h1.comp measurable_fst).mul ((continuous_invBasis i).measurable.comp measurable_snd)

/-- Phase-space version: integrate a fibrewise velocity bound in `x`. -/
lemma proj_phase_bound {W₁ W₂ : Vec3 → ℝ} {C : ℝ} (h1m : Measurable W₁) (h1 : ∀ v, 0 ≤ W₁ v)
    (hC : ∀ f : Vec3 → ℝ, Measurable f → Integrable (fun v => W₂ v * f v ^ 2) volume →
      Integrable (fun v => W₁ v * projInvariants f v ^ 2) volume ∧
      (∫ v, W₁ v * projInvariants f v ^ 2) ≤ C * ∫ v, W₂ v * f v ^ 2)
    {g : Vec3 → Vec3 → ℝ} (hg : Measurable (Function.uncurry g))
    (hgI : Integrable (fun p : Vec3 × Vec3 => W₂ p.2 * g p.1 p.2 ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3))) :
    Integrable (fun p : Vec3 × Vec3 => W₁ p.2 * projInvariants (g p.1) p.2 ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) ∧
    (∫ p : Vec3 × Vec3, W₁ p.2 * projInvariants (g p.1) p.2 ^ 2
      ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) ≤
      C * ∫ p : Vec3 × Vec3, W₂ p.2 * g p.1 p.2 ^ 2
        ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
  have hm : Measurable (fun p : Vec3 × Vec3 => W₁ p.2 * projInvariants (g p.1) p.2 ^ 2) :=
    (h1m.comp measurable_snd).mul ((measurable_projInvariantsXV hg).pow_const 2)
  have hgx : ∀ x, Measurable (g x) := fun x => hg.comp (measurable_const.prodMk measurable_id)
  have hfib : ∀ᵐ x ∂(volume : Measure Vec3), Integrable (fun v => W₂ v * g x v ^ 2) volume := hgI.prod_right_ae
  have hInner : Integrable (fun x : Vec3 => ∫ v, W₂ v * g x v ^ 2) volume := hgI.integral_prod_left
  have hInt1 : Integrable (fun x : Vec3 => ∫ v, W₁ v * projInvariants (g x) v ^ 2) volume := by
    refine (hInner.const_mul C).mono' hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards [hfib] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun v => mul_nonneg (h1 v) (sq_nonneg _))]
    exact (hC (g x) (hgx x) hx).2
  have hInt : Integrable (fun p : Vec3 × Vec3 => W₁ p.2 * projInvariants (g p.1) p.2 ^ 2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hfib] with x hx
      exact (hC (g x) (hgx x) hx).1
    · refine hInt1.congr (ae_of_all _ fun x => ?_)
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      exact (Real.norm_of_nonneg (mul_nonneg (h1 v) (sq_nonneg _))).symm
  refine ⟨hInt, ?_⟩
  rw [integral_prod _ hInt, integral_prod _ hgI, ← integral_const_mul]
  refine integral_mono_ae hInt1 (hInner.const_mul C) ?_
  filter_upwards [hfib] with x hx
  exact (hC (g x) (hgx x) hx).2

/-- `∫ W (f - g)² ≤ 2 ∫ W f² + 2 ∫ W g²`. -/
lemma weighted_sub_sq_le {W f g : Vec3 → ℝ} (hW : ∀ v, 0 ≤ W v)
    (hf : Integrable (fun v => W v * f v ^ 2) volume) (hg : Integrable (fun v => W v * g v ^ 2) volume) :
    (∫ v, W v * (f v - g v) ^ 2) ≤ 2 * (∫ v, W v * f v ^ 2) + 2 * ∫ v, W v * g v ^ 2 := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf.const_mul 2) (hg.const_mul 2)]
  refine integral_mono_of_nonneg (ae_of_all _ fun v => mul_nonneg (hW v) (sq_nonneg _))
    ((hf.const_mul 2).add (hg.const_mul 2)) (ae_of_all _ fun v => ?_)
  have h1 : (f v - g v) ^ 2 ≤ 2 * f v ^ 2 + 2 * g v ^ 2 := by nlinarith [sq_nonneg (f v + g v)]
  have h2 := mul_le_mul_of_nonneg_left h1 (hW v)
  simp only
  linarith

/-! ### The weight pairs -/

lemma hM_cube_integrable (k : ℕ) :
    Integrable (fun v : Vec3 => (1 + normSq3 v) ^ k * halfMaxwellian v ^ 3) volume := by
  refine (integrable_poly_hM k).mono'
    (((continuous_const.add continuous_normSq3).pow k).mul (continuous_hM.pow 3)).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have h0 := normSq3_nn v
  have h1 := hM_pos v
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_of_le_one h1.le (hM_le_one v) (by norm_num)

lemma M_poly_integrable (k : ℕ) :
    Integrable (fun v : Vec3 => (1 + normSq3 v) ^ k * unitMaxwellian v) volume := by
  refine (integrable_poly_hM k).mono'
    (((continuous_const.add continuous_normSq3).pow k).mul continuous_M).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have h0 := normSq3_nn v
  have h1 := M_pos v
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (M_le_hM v) (by positivity)

lemma M_sq_div_hM (v : Vec3) : unitMaxwellian v ^ 2 / halfMaxwellian v = halfMaxwellian v ^ 3 := by
  rw [← hM_sq, div_eq_iff (hM_pos v).ne']; ring

/-- `H_ϖ → H_ϖ`. -/
lemma proj_bound_hM : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec3 → ℝ, Measurable f →
    Integrable (fun v => halfMaxwellian v * f v ^ 2) volume →
      Integrable (fun v => halfMaxwellian v * projInvariants f v ^ 2) volume ∧
      (∫ v, halfMaxwellian v * projInvariants f v ^ 2) ≤ C * ∫ v, halfMaxwellian v * f v ^ 2 := by
  refine proj_weighted_bound continuous_hM.measurable continuous_hM.measurable (fun v => (hM_pos v).le)
    hM_pos (integrable_poly_hM 2) ?_
  simp only [M_sq_div_hM]
  exact hM_cube_integrable 2

/-- `V_ϖ' → V_ϖ'`. -/
lemma proj_bound_dual : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec3 → ℝ, Measurable f →
    Integrable (fun v => (halfMaxwellian v / collisionFreq v) * f v ^ 2) volume →
      Integrable (fun v => (halfMaxwellian v / collisionFreq v) * projInvariants f v ^ 2) volume ∧
      (∫ v, (halfMaxwellian v / collisionFreq v) * projInvariants f v ^ 2) ≤
        C * ∫ v, (halfMaxwellian v / collisionFreq v) * f v ^ 2 := by
  obtain ⟨c₁, c₂, hc1, hc2, hF⟩ := freq_bounds
  have hWm : Measurable (fun v => halfMaxwellian v / collisionFreq v) :=
    continuous_hM.measurable.div measurable_freq
  have hns : Measurable normSq3 := continuous_normSq3.measurable
  refine proj_weighted_bound hWm hWm (fun v => (div_pos (hM_pos v) (freq_pos v)).le)
    (fun v => div_pos (hM_pos v) (freq_pos v)) ?_ ?_
  · refine ((integrable_poly_hM 2).const_mul c₁⁻¹).mono'
      (((measurable_const.add hns).pow_const 2).mul hWm).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    have h0 := normSq3_nn v
    have h1 := hM_pos v
    have h2 := freq_pos v
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    have h3 : (collisionFreq v)⁻¹ ≤ c₁⁻¹ := inv_anti₀ hc1 (hF v).1
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (1 + normSq3 v) ^ 2 * halfMaxwellian v by positivity)
    linarith
  · have e : ∀ v, unitMaxwellian v ^ 2 / (halfMaxwellian v / collisionFreq v) =
        halfMaxwellian v ^ 3 * collisionFreq v := fun v => by
      rw [← M_sq_div_hM, div_div_eq_mul_div, div_mul_eq_mul_div]
    simp only [e]
    refine ((hM_cube_integrable 3).const_mul c₂).mono'
      (((measurable_const.add hns).pow_const 2).mul
        ((continuous_hM.measurable.pow_const 3).mul measurable_freq)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    have h0 := normSq3_nn v
    have h1 := hM_pos v
    have h2 := freq_pos v
    rw [Real.norm_of_nonneg (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left (hF v).2
      (show 0 ≤ (1 + normSq3 v) ^ 2 * halfMaxwellian v ^ 3 by positivity)
    calc (1 + normSq3 v) ^ 2 * (halfMaxwellian v ^ 3 * collisionFreq v)
        = (1 + normSq3 v) ^ 2 * halfMaxwellian v ^ 3 * collisionFreq v := by ring
      _ ≤ (1 + normSq3 v) ^ 2 * halfMaxwellian v ^ 3 * (c₂ * (1 + normSq3 v)) := h4
      _ = c₂ * ((1 + normSq3 v) ^ 3 * halfMaxwellian v ^ 3) := by ring

/-- `H_M → H_ϖ` with an extra factor `1 + |v|²` (covers `v_j P`). -/
lemma proj_bound_M_to_hM : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec3 → ℝ, Measurable f →
    Integrable (fun v => unitMaxwellian v * f v ^ 2) volume →
      Integrable (fun v => ((1 + normSq3 v) * halfMaxwellian v) * projInvariants f v ^ 2) volume ∧
      (∫ v, ((1 + normSq3 v) * halfMaxwellian v) * projInvariants f v ^ 2) ≤
        C * ∫ v, unitMaxwellian v * f v ^ 2 := by
  have hns : Measurable normSq3 := continuous_normSq3.measurable
  refine proj_weighted_bound ((measurable_const.add hns).mul continuous_hM.measurable)
    continuous_M.measurable (fun v => mul_nonneg (by linarith [normSq3_nn v]) (hM_pos v).le) M_pos ?_ ?_
  · exact (integrable_poly_hM 3).congr (ae_of_all _ fun v => by simp only; ring)
  · refine (M_poly_integrable 2).congr (ae_of_all _ fun v => ?_)
    have := (M_pos v).ne'
    simp only; field_simp

/-- `H_{M/(1+|v|²)} → H_ϖ` (covers `P (v_j ·)`). -/
lemma proj_bound_Mdiv_to_hM : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec3 → ℝ, Measurable f →
    Integrable (fun v => (unitMaxwellian v / (1 + normSq3 v)) * f v ^ 2) volume →
      Integrable (fun v => halfMaxwellian v * projInvariants f v ^ 2) volume ∧
      (∫ v, halfMaxwellian v * projInvariants f v ^ 2) ≤
        C * ∫ v, (unitMaxwellian v / (1 + normSq3 v)) * f v ^ 2 := by
  have hns : Measurable normSq3 := continuous_normSq3.measurable
  have hp : ∀ v, 0 < 1 + normSq3 v := fun v => by linarith [normSq3_nn v]
  refine proj_weighted_bound continuous_hM.measurable
    (continuous_M.measurable.div (measurable_const.add hns)) (fun v => (hM_pos v).le)
    (fun v => div_pos (M_pos v) (hp v)) (integrable_poly_hM 2) ?_
  refine (M_poly_integrable 3).congr (ae_of_all _ fun v => ?_)
  have h1 := (M_pos v).ne'
  have h2 := (hp v).ne'
  simp only; field_simp

end HardSphereFluctuations.Lemma62.H2
