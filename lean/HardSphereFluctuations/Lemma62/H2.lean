-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.AdjointCommon
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_Gronwall
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Lemma62.H2_Proj
import HardSphereFluctuations.Lemma62.H2_Schur
import HardSphereFluctuations.Proofs.ConcreteCollisionRealization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
Coercivity of `L` in `H_M` and `H_ϖ` (6.11), the commutator of transport with `P`, and the two-weight Gronwall
closure in integral form
-/

namespace HardSphereFluctuations.Lemma62.H2

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62

/-- (6.11a) `H_M` coercivity of `L` on `N^⊥`: `(L q, q)_{H_M} ≥ b ‖q‖_{V_M}²` with `b > 0`. It follows from
`concrete_collision_operator_system_realization_unconditional`. -/
theorem collision_operator_HM_coercive :
    ∃ b : ℝ, 0 < b ∧
      ∀ (q : Vec3 → ℝ),
        Measurable q →
        Integrable (fun v : Vec3 => collisionFreq v * unitMaxwellian v * (q v) ^ 2) volume →
        (∀ v : Vec3, projInvariants q v = 0) →
        b * velVNormSq unitMaxwellian q ≤
          ∫ v : Vec3, unitMaxwellian v * linBoltzOpVel q v * q v := by
  obtain ⟨K_1, P_1, _, sInv, ψ, _, _, _, Q, c₀, hK, hψ, hP, _, hS, hc₀, _, _, hQ, hco, _⟩ :=
    HardSphereFluctuations.Proofs.concrete_collision_operator_system_realization_unconditional_proof
  obtain ⟨c₁, _, hc₁, _, hF⟩ := freq_bounds
  refine ⟨c₀, hc₀, fun q hq hqI hq0 => ?_⟩
  -- `F = √M q` and `G = √λ √M q`
  set F : Vec3 → ℝ := fun v => unitMaxwellian v ^ ((1 : ℝ) / 2) * q v with hFdef
  set G : Vec3 → ℝ := fun v => Real.sqrt (collisionFreq v) * F v with hGdef
  have hFm : Measurable F := (continuous_M.measurable.pow_const _).mul hq
  have hGm : Measurable G := measurable_freq.sqrt.mul hFm
  have hMh : ∀ v, unitMaxwellian v ^ ((1 : ℝ) / 2) * unitMaxwellian v ^ ((1 : ℝ) / 2) = unitMaxwellian v :=
    fun v => by rw [← Real.rpow_add (M_pos v), add_halves, Real.rpow_one]
  have hF2 : ∀ v, F v ^ 2 = unitMaxwellian v * q v ^ 2 := fun v => by
    rw [hFdef]; simp only; rw [mul_pow, sq (unitMaxwellian v ^ ((1 : ℝ) / 2)), hMh]
  have hG2 : ∀ v, G v ^ 2 = collisionFreq v * unitMaxwellian v * q v ^ 2 := fun v => by
    rw [hGdef]; simp only; rw [mul_pow, Real.sq_sqrt (freq_pos v).le, hF2, mul_assoc]
  have hGL : MemLp G 2 volume := (memLp_two_iff_integrable_sq hGm.aestronglyMeasurable).mpr
    (hqI.congr (ae_of_all _ fun v => (hG2 v).symm))
  set w : L2Vec3 := hGL.toLp G with hwdef
  have hw : (w : Vec3 → ℝ) =ᵐ[volume] G := hGL.coeFn_toLp
  set f : L2Vec3 := sInv w with hfdef
  have hf : (f : Vec3 → ℝ) =ᵐ[volume] F := by
    filter_upwards [hS w, hw] with v h1 h2
    rw [h1, h2, hGdef]
    simp only
    rw [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (freq_pos v)).ne']
  -- `P₁ f = 0`, hence `Q w = w`
  have hinner : ∀ i, inner ℝ (ψ i) f = 0 := fun i => by
    rw [L2.inner_def, ← coeff_eq_zero_of_proj hq0 i]
    refine integral_congr_ae ?_
    filter_upwards [hψ i, hf] with v h1 h2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [h1, h2, hFdef]
    simp only
    linear_combination (q v * invBasis i v) * hMh v
  have hPf : P_1 f = 0 := by
    rw [hP, sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hinner i, zero_smul]
  have hQw : Q w = w := by
    have h1 : sInv (Q w) = sInv w := by
      rw [hQ w, sub_apply, ContinuousLinearMap.id_apply, ← hfdef, hPf, sub_zero]
    refine Lp.ext ?_
    have h2 : (sInv (Q w) : Vec3 → ℝ) =ᵐ[volume] (sInv w : Vec3 → ℝ) := by rw [h1]
    filter_upwards [h2, hS (Q w), hS w] with v h3 h4 h5
    rw [h4, h5] at h3
    exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (freq_pos v)).ne') h3
  have hnorm : ‖w‖ ^ 2 = velVNormSq unitMaxwellian q := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw] with v h1
    simp only [RCLike.inner_apply, conj_trivial]
    rw [h1, ← sq, hG2]
  have hform : inner ℝ w (w - sInv (K_1 (sInv w))) =
      ∫ v : Vec3, unitMaxwellian v * linBoltzOpVel q v * q v := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw, Lp.coeFn_sub w (sInv (K_1 f)), hS (K_1 f), hK f] with v h1 h2 h3 h4
    simp only [RCLike.inner_apply, conj_trivial]
    rw [linBoltzOpVel_eq zero_lt_one one_lt_two f hq hf v]
    rw [← hfdef, h2, Pi.sub_apply, h3, h4, h1, hGdef]
    simp only
    have hs := Real.sq_sqrt (freq_pos v).le
    have hs0 := (Real.sqrt_pos.mpr (freq_pos v)).ne'
    set I := ∫ u : Vec3, carlemanKernel 1 v u * (f : Vec3 → ℝ) u
    have hM1 : unitMaxwellian v * unitMaxwellian v ^ (-((1 : ℝ) / 2)) = unitMaxwellian v ^ ((1 : ℝ) / 2) := by
      nth_rewrite 1 [← hMh v]
      rw [mul_assoc, ← Real.rpow_add (M_pos v), add_neg_cancel, Real.rpow_zero, mul_one]
    calc (Real.sqrt (collisionFreq v) * F v - (Real.sqrt (collisionFreq v))⁻¹ * I) *
          (Real.sqrt (collisionFreq v) * F v)
        = Real.sqrt (collisionFreq v) ^ 2 * F v ^ 2 -
            ((Real.sqrt (collisionFreq v))⁻¹ * Real.sqrt (collisionFreq v)) * (I * F v) := by ring
      _ = collisionFreq v * (unitMaxwellian v * q v ^ 2) - I * F v := by
          rw [hs, hF2, inv_mul_cancel₀ hs0, one_mul]
      _ = unitMaxwellian v * (collisionFreq v * q v - unitMaxwellian v ^ (-((1 : ℝ) / 2)) * I) * q v := by
          rw [hFdef]; simp only; rw [← hM1]; ring
  have h := hco w
  rw [hQw, hnorm, hform] at h
  exact h

/-- (6.11b) `H_ϖ` coercivity of `L`: `(L q, q)_{H_ϖ} ≥ (1/2) ‖q‖_{V_ϖ}² - C ‖q‖_{H_M}²`
via compactness of `K_{1/2}` (`carleman_operator_compact_on_L2` at `b = 1/2`), ball truncation,
and weight comparability `ϖ ≤ C_R M` on `|v| ≤ R`. -/
theorem collision_operator_Hvarpi_coercive :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : Vec3 → ℝ),
        Measurable q →
        Integrable (fun v : Vec3 => collisionFreq v * halfMaxwellian v * (q v) ^ 2) volume →
        (1 / 2 : ℝ) * velVNormSq halfMaxwellian q - C * velNormSq unitMaxwellian q ≤
          ∫ v : Vec3, halfMaxwellian v * linBoltzOpVel q v * q v := by
  obtain ⟨c₁, _, hc₁, _, hF⟩ := freq_bounds
  have hb0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hb2 : (1 / 2 : ℝ) < 2 := by norm_num
  obtain ⟨R, C, hC, hrow, hcol⟩ := carleman_split_bound hb0 hb2 (half_pos hc₁)
  obtain ⟨C_R, hCR, hball⟩ := hM_ball_comparable R
  refine ⟨C * C_R, mul_pos hC hCR, fun q hq hqI => ?_⟩
  -- `F = √ϖ q = M^{1/4} q`
  set F : Vec3 → ℝ := fun v => unitMaxwellian v ^ ((1 / 2 : ℝ) / 2) * q v with hFdef
  have hFm : Measurable F := (continuous_M.measurable.pow_const _).mul hq
  have hMh : ∀ v, unitMaxwellian v ^ ((1 / 2 : ℝ) / 2) * unitMaxwellian v ^ ((1 / 2 : ℝ) / 2) =
      halfMaxwellian v := fun v => by
    rw [← Real.rpow_add (M_pos v), add_halves, hM_eq_rpow]
  have hF2 : ∀ v, F v ^ 2 = halfMaxwellian v * q v ^ 2 := fun v => by
    rw [hFdef]; simp only; rw [mul_pow, sq (unitMaxwellian v ^ ((1 / 2 : ℝ) / 2)), hMh]
  have iF2 : Integrable (fun v => F v ^ 2) volume := by
    refine (hqI.const_mul c₁⁻¹).mono' (hFm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), inv_mul_eq_div, le_div_iff₀ hc₁, hF2, mul_assoc]
    have h0 : 0 ≤ halfMaxwellian v * q v ^ 2 := mul_nonneg (hM_pos v).le (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right (hF v).1 h0]
  have iM : Integrable (fun v => unitMaxwellian v * q v ^ 2) volume := by
    refine iF2.mono' (continuous_M.measurable.mul (hq.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (M_pos v).le (sq_nonneg _)), hF2]
    exact mul_le_mul_of_nonneg_right (M_le_hM v) (sq_nonneg _)
  have hFL : MemLp F 2 volume := (memLp_two_iff_integrable_sq hFm.aestronglyMeasurable).mpr iF2
  set f : L2Vec3 := hFL.toLp F with hfdef
  have hf : (f : Vec3 → ℝ) =ᵐ[volume] F := hFL.coeFn_toLp
  set α : Vec3 → ℝ := fun v => c₁ / 2 + if norm3 v ≤ R then C else 0 with hα
  have hαm : Measurable α := measurable_const.add
    (Measurable.ite (measurableSet_le measurable_norm3 measurable_const) measurable_const measurable_const)
  have hα0 : ∀ v, 0 ≤ α v := fun v => by
    rw [hα]; simp only; split_ifs <;> linarith
  have hα1 : ∀ v, α v ≤ c₁ / 2 + C := fun v => by
    rw [hα]; simp only; split_ifs <;> linarith
  have iα : Integrable (fun v => α v * F v ^ 2) volume := by
    refine (iF2.const_mul (c₁ / 2 + C)).mono' (hαm.mul (hFm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hα0 v) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hα1 v) (sq_nonneg _)
  obtain ⟨iKF, hKF⟩ := schur_form (measurable_carlemanKernel (1 / 2)) hFm iα hrow hcol
  have hform : (∫ v : Vec3, halfMaxwellian v * linBoltzOpVel q v * q v) =
      velVNormSq halfMaxwellian q - ∫ v, F v * ∫ w, carlemanKernel (1 / 2) v w * F w := by
    unfold velVNormSq
    rw [← integral_sub hqI iKF]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    have hI : (∫ w, carlemanKernel (1 / 2) v w * (f : Vec3 → ℝ) w) =
        ∫ w, carlemanKernel (1 / 2) v w * F w :=
      integral_congr_ae (by filter_upwards [hf] with w h1; rw [h1])
    rw [linBoltzOpVel_eq hb0 hb2 f hq hf v, hI]
    set I := ∫ w : Vec3, carlemanKernel (1 / 2) v w * F w
    have hM1 : halfMaxwellian v * unitMaxwellian v ^ (-((1 / 2 : ℝ) / 2)) =
        unitMaxwellian v ^ ((1 / 2 : ℝ) / 2) := by
      rw [← hMh v, mul_assoc, ← Real.rpow_add (M_pos v), add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hFdef]; simp only; rw [← hM1]; ring
  have hbound : (∫ v, α v * F v ^ 2) ≤
      (1 / 2 : ℝ) * velVNormSq halfMaxwellian q + C * C_R * velNormSq unitMaxwellian q := by
    unfold velVNormSq velNormSq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hqI.const_mul _) (iM.const_mul _)]
    refine integral_mono iα ((hqI.const_mul _).add (iM.const_mul _)) fun v => ?_
    simp only
    rw [hF2, hα]; simp only
    have h0 : 0 ≤ halfMaxwellian v * q v ^ 2 := mul_nonneg (hM_pos v).le (sq_nonneg _)
    have h1 : c₁ / 2 * (halfMaxwellian v * q v ^ 2) ≤
        1 / 2 * (collisionFreq v * halfMaxwellian v * q v ^ 2) := by
      have := mul_le_mul_of_nonneg_right (hF v).1 h0
      linarith
    have h2 : (if norm3 v ≤ R then C else 0) * (halfMaxwellian v * q v ^ 2) ≤
        C * C_R * (unitMaxwellian v * q v ^ 2) := by
      split_ifs with hv
      · have h3 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hball v hv) (sq_nonneg (q v))) hC.le
        linarith
      · rw [zero_mul]
        have := M_pos v
        positivity
    rw [add_mul]; exact add_le_add h1 h2
  rw [hform]
  linarith

/-- `T_v`–`P` commutator identity, `H_ϖ` commutator bound `≤ C ‖∇_x h‖_{H_M}`, boundedness of `P`
and `Q` on `H_ϖ` and `V_ϖ'`, and control of full `‖h‖_{H_ϖ}²` by `ℰ_δ(h)`. -/
theorem transport_projection_commutator_and_Q_bounds :
    (∀ (h : Vec3 → Vec3 → ℝ) (x v : Vec3),
      (∀ j : Fin 3, gradX (projInvariantsXV h) j x v = projInvariantsXV (gradX h j) x v) →
      (∀ j : Fin 3, gradX (projOrthXV h) j x v = projOrthXV (gradX h j) x v) →
      projOrthXV (freeTransport h) x v =
        freeTransport (projOrthXV h) x v +
        freeTransport (projInvariantsXV h) x v -
        projInvariantsXV (freeTransport h) x v) ∧
    (∃ C : ℝ, 0 < C ∧
      (∀ (h : Vec3 → Vec3 → ℝ),
        (∀ j : Fin 3, Measurable (Function.uncurry (gradX h j)) ∧
          Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * (gradX h j p.1 p.2) ^ 2)
            ((volume : Measure Vec3).prod (volume : Measure Vec3))) →
        (∀ j : Fin 3, ∀ x v : Vec3, gradX (projInvariantsXV h) j x v = projInvariantsXV (gradX h j) x v) →
        phaseNormSq halfMaxwellian (freeTransport (projInvariantsXV h)) +
          phaseNormSq halfMaxwellian (projInvariantsXV (freeTransport h)) ≤
            C ^ 2 * ∑ j : Fin 3, phaseNormSq unitMaxwellian (gradX h j)) ∧
      (∀ (f : Vec3 → ℝ), Measurable f →
        Integrable (fun v : Vec3 => halfMaxwellian v * (f v) ^ 2) volume →
        velNormSq halfMaxwellian (projInvariants f) ≤ C ^ 2 * velNormSq halfMaxwellian f ∧
        velNormSq halfMaxwellian (projOrth f) ≤ C ^ 2 * velNormSq halfMaxwellian f) ∧
      (∀ (f : Vec3 → ℝ), Measurable f →
        Integrable (fun v : Vec3 => (halfMaxwellian v / collisionFreq v) * (f v) ^ 2) volume →
        velVDualNormSq halfMaxwellian (projInvariants f) ≤ C ^ 2 * velVDualNormSq halfMaxwellian f ∧
        velVDualNormSq halfMaxwellian (projOrth f) ≤ C ^ 2 * velVDualNormSq halfMaxwellian f) ∧
      (∀ (δ : ℝ), 0 < δ → ∀ (h : Vec3 → Vec3 → ℝ),
        Measurable (Function.uncurry h) →
        Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * (h p.1 p.2) ^ 2)
          ((volume : Measure Vec3).prod (volume : Measure Vec3)) →
        Integrable (fun p : Vec3 × Vec3 => halfMaxwellian p.2 * (projOrthXV h p.1 p.2) ^ 2)
          ((volume : Measure Vec3).prod (volume : Measure Vec3)) →
        (∀ j : Fin 3, Integrable (fun p : Vec3 × Vec3 => unitMaxwellian p.2 * (gradX h j p.1 p.2) ^ 2)
          ((volume : Measure Vec3).prod (volume : Measure Vec3))) →
        phaseNormSq halfMaxwellian h ≤ C * (1 + δ⁻¹) * twoWeightEnergy δ h)) := by
  refine ⟨fun h x v hP hQ => ?_, ?_⟩
  · have e1 : freeTransport (projOrthXV h) x v =
        ∑ j : Fin 3, v j * (gradX h j x v - projInvariants (gradX h j x) v) := by
      unfold freeTransport
      exact Finset.sum_congr rfl fun j _ => by rw [hQ j]; rfl
    have e2 : freeTransport (projInvariantsXV h) x v =
        ∑ j : Fin 3, v j * projInvariants (gradX h j x) v := by
      unfold freeTransport
      exact Finset.sum_congr rfl fun j _ => by rw [hP j]; rfl
    rw [e1, e2, ← Finset.sum_add_distrib]
    have e3 : (∑ j : Fin 3, (v j * (gradX h j x v - projInvariants (gradX h j x) v) +
        v j * projInvariants (gradX h j x) v)) = freeTransport h x v := by
      unfold freeTransport
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e3]; rfl
  obtain ⟨Ca, hCa, ha⟩ := proj_bound_hM
  obtain ⟨Cb, hCb, hb⟩ := proj_bound_dual
  obtain ⟨Cc, hCc, hc⟩ := proj_bound_M_to_hM
  obtain ⟨Cd, hCd, hd⟩ := proj_bound_Mdiv_to_hM
  have hns : Measurable normSq3 := continuous_normSq3.measurable
  have hp : ∀ v, 0 < 1 + normSq3 v := fun v => by linarith [normSq3_nn v]
  have hWm : Measurable (fun v => (1 + normSq3 v) * halfMaxwellian v) :=
    (measurable_const.add hns).mul continuous_hM.measurable
  have hW0 : ∀ v, 0 ≤ (1 + normSq3 v) * halfMaxwellian v := fun v => mul_nonneg (hp v).le (hM_pos v).le
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 + 2 * Ca + 2 * Cb + 3 * Cc + 3 * Cd := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hCdef]; linarith
  have hCC : C ≤ C ^ 2 := by nlinarith
  refine ⟨C, by linarith, ?_, ?_, ?_, ?_⟩
  · -- commutator bound
    intro h hg hPg
    set N : Fin 3 → ℝ := fun j => phaseNormSq unitMaxwellian (gradX h j) with hN
    have hNn : ∀ j, 0 ≤ N j := fun j => integral_nonneg fun p => mul_nonneg (M_pos p.2).le (sq_nonneg _)
    have hSn : 0 ≤ ∑ j, N j := Finset.sum_nonneg fun j _ => hNn j
    have t1 : phaseNormSq halfMaxwellian (freeTransport (projInvariantsXV h)) ≤ 3 * Cc * ∑ j, N j := by
      have hj := fun j => proj_phase_bound hWm hW0 hc (hg j).1 (hg j).2
      have iS : Integrable (fun p : Vec3 × Vec3 => ∑ j : Fin 3,
          ((1 + normSq3 p.2) * halfMaxwellian p.2) * projInvariants (gradX h j p.1) p.2 ^ 2)
          ((volume : Measure Vec3).prod (volume : Measure Vec3)) :=
        integrable_finsetSum _ fun j _ => (hj j).1
      have h1 : phaseNormSq halfMaxwellian (freeTransport (projInvariantsXV h)) ≤
          ∫ p : Vec3 × Vec3, 3 * ∑ j : Fin 3,
            ((1 + normSq3 p.2) * halfMaxwellian p.2) * projInvariants (gradX h j p.1) p.2 ^ 2
            ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
        refine integral_mono_of_nonneg
          (ae_of_all _ fun p => mul_nonneg (hM_pos p.2).le (sq_nonneg _)) (iS.const_mul 3)
          (ae_of_all _ fun p => ?_)
        have e2 : freeTransport (projInvariantsXV h) p.1 p.2 =
            ∑ j : Fin 3, p.2 j * projInvariants (gradX h j p.1) p.2 := by
          unfold freeTransport
          exact Finset.sum_congr rfl fun j _ => by rw [hPg j]; rfl
        simp only
        rw [e2]
        refine (mul_le_mul_of_nonneg_left (sq_sum_three_le _) (hM_pos p.2).le).trans ?_
        rw [mul_left_comm, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
        rw [mul_pow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith [coord_sq_le p.2 j]) (hM_pos p.2).le
      rw [integral_const_mul, integral_finsetSum _ fun j _ => (hj j).1] at h1
      have h2 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => (hj j).2
      rw [← Finset.mul_sum] at h2
      change _ ≤ Cc * ∑ j, N j at h2
      linarith
    have t2 : phaseNormSq halfMaxwellian (projInvariantsXV (freeTransport h)) ≤ 3 * Cd * ∑ j, N j := by
      have hTm : Measurable (Function.uncurry (freeTransport h)) := by
        have : Function.uncurry (freeTransport h) =
            fun p : Vec3 × Vec3 => ∑ j : Fin 3, p.2 j * Function.uncurry (gradX h j) p := rfl
        rw [this]
        exact Finset.measurable_sum _ fun j _ =>
          ((measurable_pi_apply j).comp measurable_snd).mul (hg j).1
      have iS : Integrable (fun p : Vec3 × Vec3 => ∑ j : Fin 3,
          unitMaxwellian p.2 * gradX h j p.1 p.2 ^ 2)
          ((volume : Measure Vec3).prod (volume : Measure Vec3)) :=
        integrable_finsetSum _ fun j _ => (hg j).2
      have hle : ∀ p : Vec3 × Vec3, (unitMaxwellian p.2 / (1 + normSq3 p.2)) * freeTransport h p.1 p.2 ^ 2 ≤
          3 * ∑ j : Fin 3, unitMaxwellian p.2 * gradX h j p.1 p.2 ^ 2 := fun p => by
        have hq0 : 0 ≤ unitMaxwellian p.2 / (1 + normSq3 p.2) := (div_pos (M_pos _) (hp _)).le
        unfold freeTransport
        refine (mul_le_mul_of_nonneg_left (sq_sum_three_le _) hq0).trans ?_
        rw [mul_left_comm, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
        rw [mul_pow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [div_mul_eq_mul_div, div_le_iff₀ (hp _)]
        exact mul_le_mul_of_nonneg_left (by linarith [coord_sq_le p.2 j]) (M_pos _).le
      have iT : Integrable (fun p : Vec3 × Vec3 =>
          (unitMaxwellian p.2 / (1 + normSq3 p.2)) * freeTransport h p.1 p.2 ^ 2)
          ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
        refine (iS.const_mul 3).mono' ?_ (ae_of_all _ fun p => ?_)
        · exact (((continuous_M.measurable.div (measurable_const.add hns)).comp measurable_snd).mul
            (hTm.pow_const 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (div_pos (M_pos _) (hp _)).le (sq_nonneg _))]
          exact hle p
      have h1 := (proj_phase_bound continuous_hM.measurable (fun v => (hM_pos v).le) hd hTm iT).2
      have h2 := integral_mono iT (iS.const_mul 3) hle
      rw [integral_const_mul, integral_finsetSum _ fun j _ => (hg j).2] at h2
      change _ ≤ 3 * ∑ j, N j at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hCd
      have h4 := h1.trans h3
      change phaseNormSq halfMaxwellian (projInvariantsXV (freeTransport h)) ≤ _ at h4
      linarith
    have h5 : (3 * Cc + 3 * Cd) * ∑ j, N j ≤ C ^ 2 * ∑ j, N j :=
      mul_le_mul_of_nonneg_right (by linarith) hSn
    linarith
  · -- `H_ϖ` bounds
    intro f hf hfI
    obtain ⟨iP, bP⟩ := ha f hf hfI
    have hn : 0 ≤ velNormSq halfMaxwellian f :=
      integral_nonneg fun v => mul_nonneg (hM_pos v).le (sq_nonneg _)
    have bP' : velNormSq halfMaxwellian (projInvariants f) ≤ Ca * velNormSq halfMaxwellian f := bP
    have bQ := weighted_sub_sq_le (fun v => (hM_pos v).le) hfI iP
    change velNormSq halfMaxwellian (projOrth f) ≤ 2 * velNormSq halfMaxwellian f +
      2 * velNormSq halfMaxwellian (projInvariants f) at bQ
    exact ⟨bP'.trans (mul_le_mul_of_nonneg_right (by linarith) hn),
      le_trans (by linarith) (mul_le_mul_of_nonneg_right (show 2 + 2 * Ca ≤ C ^ 2 by linarith) hn)⟩
  · -- `V_ϖ'` bounds
    intro f hf hfI
    obtain ⟨iP, bP⟩ := hb f hf hfI
    have hw0 : ∀ v, 0 ≤ halfMaxwellian v / collisionFreq v := fun v => (div_pos (hM_pos v) (freq_pos v)).le
    have hn : 0 ≤ velVDualNormSq halfMaxwellian f :=
      integral_nonneg fun v => mul_nonneg (hw0 v) (sq_nonneg _)
    have bP' : velVDualNormSq halfMaxwellian (projInvariants f) ≤ Cb * velVDualNormSq halfMaxwellian f := bP
    have bQ := weighted_sub_sq_le hw0 hfI iP
    change velVDualNormSq halfMaxwellian (projOrth f) ≤ 2 * velVDualNormSq halfMaxwellian f +
      2 * velVDualNormSq halfMaxwellian (projInvariants f) at bQ
    exact ⟨bP'.trans (mul_le_mul_of_nonneg_right (by linarith) hn),
      le_trans (by linarith) (mul_le_mul_of_nonneg_right (show 2 + 2 * Cb ≤ C ^ 2 by linarith) hn)⟩
  · -- full `H_ϖ` norm from the two-weight energy
    intro δ hδ h hh hhI hQI _
    obtain ⟨iP, bP⟩ := proj_phase_bound hWm hW0 hc hh hhI
    set X := phaseNormSq unitMaxwellian h with hX
    set Y := phaseNormSq halfMaxwellian (projOrthXV h) with hY
    have hXn : 0 ≤ X := integral_nonneg fun p => mul_nonneg (M_pos p.2).le (sq_nonneg _)
    have hYn : 0 ≤ Y := integral_nonneg fun p => mul_nonneg (hM_pos p.2).le (sq_nonneg _)
    have h1 : phaseNormSq halfMaxwellian h ≤ 2 * (Cc * X) + 2 * Y := by
      refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left bP zero_le_two) _)
      rw [hY]; unfold phaseNormSq
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (iP.const_mul 2) (hQI.const_mul 2)]
      refine integral_mono_of_nonneg
        (ae_of_all _ fun p => mul_nonneg (hM_pos p.2).le (sq_nonneg _))
        ((iP.const_mul 2).add (hQI.const_mul 2)) (ae_of_all _ fun p => ?_)
      simp only
      have e : h p.1 p.2 = projInvariants (h p.1) p.2 + projOrthXV h p.1 p.2 := by
        unfold projOrthXV projOrth; ring
      have h2 : h p.1 p.2 ^ 2 ≤ 2 * projInvariants (h p.1) p.2 ^ 2 + 2 * projOrthXV h p.1 p.2 ^ 2 := by
        rw [e]; nlinarith [sq_nonneg (projInvariants (h p.1) p.2 - projOrthXV h p.1 p.2)]
      have h3 := mul_le_mul_of_nonneg_left h2 (hM_pos p.2).le
      have h4 : 0 ≤ normSq3 p.2 * halfMaxwellian p.2 * projInvariants (h p.1) p.2 ^ 2 :=
        mul_nonneg (mul_nonneg (normSq3_nn _) (hM_pos _).le) (sq_nonneg _)
      linarith
    have hE : X + δ * Y ≤ twoWeightEnergy δ h := by
      unfold twoWeightEnergy phaseH1NormSq
      have : 0 ≤ ∑ j : Fin 3, phaseNormSq unitMaxwellian (gradX h j) :=
        Finset.sum_nonneg fun j _ => integral_nonneg fun p => mul_nonneg (M_pos p.2).le (sq_nonneg _)
      linarith
    have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
    have h5 : X + Y ≤ (1 + δ⁻¹) * (X + δ * Y) := by
      have e : (1 + δ⁻¹) * (X + δ * Y) = X + δ * Y + δ⁻¹ * X + (δ⁻¹ * δ) * Y := by ring
      rw [e, inv_mul_cancel₀ hδ.ne', one_mul]
      have := mul_nonneg hδ.le hYn
      have := mul_nonneg hδi.le hXn
      linarith
    have hC0 : 0 ≤ C := by linarith
    calc phaseNormSq halfMaxwellian h ≤ 2 * (Cc * X) + 2 * Y := h1
      _ ≤ C * (X + Y) := by
          have h6 : 2 * Cc * X ≤ C * X := mul_le_mul_of_nonneg_right (by linarith) hXn
          have h7 : 2 * Y ≤ C * Y := mul_le_mul_of_nonneg_right (by linarith) hYn
          linarith
      _ ≤ C * ((1 + δ⁻¹) * (X + δ * Y)) := mul_le_mul_of_nonneg_left h5 hC0
      _ ≤ C * ((1 + δ⁻¹) * twoWeightEnergy δ h) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by linarith)) hC0
      _ = C * (1 + δ⁻¹) * twoWeightEnergy δ h := by ring

/-- Two-weight Gronwall closure in integral form. It needs only that `eHM1`, `eQHvarpi` are continuous and that the
integral inequalities hold on every `[τ₁, τ₂] ⊆ [0, t]`, as the energy identities in a Hilbert triple give. -/
theorem two_weight_integral_gronwall_closure
    (T b_coer C_coer C_p1 C_p2 C_p3 : ℝ)
    (hT : 0 < T) (hb : 0 < b_coer) (hCcoer : 0 ≤ C_coer)
    (hCp1 : 0 ≤ C_p1) (hCp2 : 0 ≤ C_p2) (hCp3 : 0 ≤ C_p3) :
    ∃ δ C_T κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < κ_e ∧
      ∀ (κ t : ℝ), 0 < κ → κ ≤ κ_e → 0 < t → t ≤ T →
        ∀ (eHM1 eQHvarpi dVM1 dVvarpi srcPR srcQR_VM srcQR_Vvarpi : ℝ → ℝ),
          ContinuousOn eHM1 (Set.Icc 0 t) →
          ContinuousOn eQHvarpi (Set.Icc 0 t) →
          (∀ τ ∈ Set.Icc 0 t,
            0 ≤ eHM1 τ ∧ 0 ≤ eQHvarpi τ ∧ 0 ≤ dVM1 τ ∧ 0 ≤ dVvarpi τ ∧
            0 ≤ srcPR τ ∧ 0 ≤ srcQR_VM τ ∧ 0 ≤ srcQR_Vvarpi τ) →
          IntegrableOn dVM1 (Set.Icc 0 t) →
          IntegrableOn dVvarpi (Set.Icc 0 t) →
          IntegrableOn srcPR (Set.Icc 0 t) →
          IntegrableOn srcQR_VM (Set.Icc 0 t) →
          IntegrableOn srcQR_Vvarpi (Set.Icc 0 t) →
          (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
            (eHM1 τ₂ - eHM1 τ₁) + (2 * b_coer / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, dVM1 r ≤
              ∫ r in Set.Icc τ₁ τ₂,
                ((C_p1 / κ) * (dVM1 r + Real.sqrt (dVM1 r * eHM1 r)) +
                  eHM1 r + srcPR r +
                  (b_coer / (2 * κ ^ 2)) * dVM1 r + (2 * κ ^ 2 / b_coer) * srcQR_VM r) ∧
            (eQHvarpi τ₂ - eQHvarpi τ₁) + (1 / κ ^ 2) * ∫ r in Set.Icc τ₁ τ₂, dVvarpi r ≤
              ∫ r in Set.Icc τ₁ τ₂,
                ((2 * C_coer / κ ^ 2) * dVM1 r +
                  (C_p2 / κ) * Real.sqrt (dVvarpi r * eHM1 r) +
                  (C_p3 / κ) * dVvarpi r +
                  (1 / (4 * κ ^ 2)) * dVvarpi r + 4 * κ ^ 2 * srcQR_Vvarpi r)) →
          (∀ τ ∈ Set.Icc 0 t,
            eHM1 τ + δ * eQHvarpi τ ≤
              C_T * ((eHM1 0 + δ * eQHvarpi 0) +
                (∫ r in Set.Icc 0 t, srcPR r) +
                κ ^ 2 * (∫ r in Set.Icc 0 t, (srcQR_VM r + srcQR_Vvarpi r)))) ∧
          (κ ^ 2)⁻¹ * (∫ r in Set.Icc 0 t, (dVM1 r + δ * dVvarpi r)) ≤
            C_T * ((eHM1 0 + δ * eQHvarpi 0) +
              (∫ r in Set.Icc 0 t, srcPR r) +
              κ ^ 2 * (∫ r in Set.Icc 0 t, (srcQR_VM r + srcQR_Vvarpi r))) := by
  have _hCp2 := hCp2
  exact two_weight_closure_aux T b_coer C_coer C_p1 C_p2 C_p3 hT hb hCcoer hCp1 hCp3

end HardSphereFluctuations.Lemma62.H2
