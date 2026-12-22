-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import HardSphereFluctuations.Proofs.BulkHeatAndPath
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators
open MeasureTheory Set Filter Topology Real

private lemma normSq3_nonneg (v : Vec3) : 0 ≤ normSq3 v := by
  simp only [normSq3, dot3, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private lemma normSq3_pos_of_ne_zero {v : Vec3} (hv : normSq3 v ≠ 0) : 0 < normSq3 v :=
  lt_of_le_of_ne (normSq3_nonneg v) (Ne.symm hv)

private lemma integral_exp_neg_mul_sub_Ioi {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ∫ t in Ioi r, Real.exp (-a * (t - r)) = 1 / a := by
  have hderiv : ∀ x ∈ Ici r,
      HasDerivAt (fun t => -(1 / a) * Real.exp (-a * (t - r))) (Real.exp (-a * (x - r))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -a * (t - r)) (-a) x := by
      simpa using ((hasDerivAt_id x).sub_const r).const_mul (-a)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * (t - r)))
        (Real.exp (-a * (x - r)) * (-a)) x := h1.exp
    convert h2.const_mul (-(1 / a)) using 1
    field_simp [ha.ne']
  have htend : Tendsto (fun t => -(1 / a) * Real.exp (-a * (t - r))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => Real.exp (-a * (t - r))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun t : ℝ => t - r) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have : Tendsto (fun t : ℝ => -a * (t - r)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) hsub
      exact tendsto_exp_atBot.comp this
    simpa [mul_zero] using h0.const_mul (-(1 / a))
  have hint : IntegrableOn (fun t => Real.exp (-a * (t - r))) (Ioi r) := by
    have h1 : IntegrableOn (fun t => Real.exp (-a * t)) (Ioi r) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) r
    have h2 : Integrable (fun t => Real.exp (a * r) * Real.exp (-a * t)) (volume.restrict (Ioi r)) :=
      h1.const_mul (Real.exp (a * r))
    refine h2.congr (.of_forall fun t => ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at heq
  exact heq

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) = 1 / a := by
  simpa only [sub_zero] using integral_exp_neg_mul_sub_Ioi ha 0

/-! ### The double time integral at equal times, and the integral over the frequency -/

theorem bulk_equal_time_double_integral_proof
    (D ν q : ℝ) (hD : 0 < D) (hν : 0 < ν) (hq : 0 < q) :
    stationaryEqualTimeKernel D ν q = (D * (D + ν) * q ^ 2)⁻¹ := by
  unfold stationaryEqualTimeKernel
  have hDq : 0 < D * q := mul_pos hD hq
  have hDνq : 0 < (D + ν) * q := mul_pos (add_pos hD hν) hq
  have h2Dq : 0 < 2 * D * q := by positivity
  let f : ℝ × ℝ → ℝ := fun p => Real.exp (-(D * q * (p.1 + p.2) + ν * q * |p.1 - p.2|))
  have hf_bound : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 →
      f p ≤ Real.exp (-D * q * p.1) * Real.exp (-D * q * p.2) := by
    intro p _ _
    dsimp [f]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hnonneg : 0 ≤ ν * q * |p.1 - p.2| := by positivity
    linarith
  have hf_int : IntegrableOn f (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
    have hdom : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-D * q * p.1) * Real.exp (-D * q * p.2))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
      have h1 : IntegrableOn (fun x : ℝ => Real.exp (-D * q * x)) (Ioi (0 : ℝ)) volume := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hDq) 0
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact h1.mul_prod h1
    refine hdom.mono' ?_ ?_
    · exact (by fun_prop : Continuous f).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hf_bound p (le_of_lt hp.1) (le_of_lt hp.2)
  change ∫ r in Ioi (0 : ℝ), ∫ r' in Ioi (0 : ℝ), f (r, r') = (D * (D + ν) * q ^ 2)⁻¹
  rw [← setIntegral_prod f hf_int]
  let A : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
  let B : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}
  let Diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  have hB_meas : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  have hDiag_zero : (volume.prod volume) Diag = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    simp
  have hA_sub : A ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun p ⟨h1, h2⟩ => ⟨h1, lt_trans h1 h2⟩
  have hB_sub : B ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun p ⟨h1, h2⟩ => ⟨lt_trans h1 h2, h1⟩
  have h_ae_eq : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) =ᵐ[volume.prod volume] (A ∪ B : Set (ℝ × ℝ)) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ hDiag_zero
      intro p ⟨⟨hp1, hp2⟩, hnot⟩
      simp only [mem_union, mem_ofPred_eq, A, B, not_or, not_and, not_lt] at hnot
      exact le_antisymm (hnot.2 hp2) (hnot.1 hp1)
    · have hempty : (A ∪ B) \ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = ∅ :=
        sdiff_eq_empty.mpr (union_subset hA_sub hB_sub)
      rw [hempty, measure_empty]
  rw [setIntegral_congr_set h_ae_eq]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro p h1 h2
    exact lt_asymm h1.2 h2.2
  rw [setIntegral_union hdisj hB_meas (hf_int.mono_set hA_sub) (hf_int.mono_set hB_sub)]
  have hswap : ∫ p in B, f p ∂(volume.prod volume) = ∫ p in A, f p ∂(volume.prod volume) := by
    have hmp : MeasurePreserving Prod.swap (volume.prod volume : Measure (ℝ × ℝ)) (volume.prod volume) :=
      Measure.measurePreserving_swap
    have hpre : Prod.swap ⁻¹' A = B := by ext p; simp [A, B]
    have hcomp : ∀ p, f (Prod.swap p) = f p := by
      intro p; dsimp [f]; rw [add_comm p.2 p.1, abs_sub_comm]
    calc ∫ p in B, f p ∂(volume.prod volume)
        = ∫ p in Prod.swap ⁻¹' A, f (Prod.swap p) ∂(volume.prod volume) := by
            rw [hpre]
            exact setIntegral_congr_fun hB_meas (fun p _ => (hcomp p).symm)
      _ = ∫ p in A, f p ∂(volume.prod volume) :=
            hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding f A
  rw [hswap, ← two_mul]
  have hA_ind : ∫ p in A, f p ∂(volume.prod volume) =
      ∫ r in Ioi (0 : ℝ), ∫ r' in Ioi r, Real.exp (-(D * q * (r + r') + ν * q * (r' - r))) := by
    have h1 : ∫ p in A, f p ∂(volume.prod volume) =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), A.indicator f p ∂(volume.prod volume) := by
      rw [setIntegral_indicator hA_meas, inter_eq_right.mpr hA_sub]
    rw [h1, setIntegral_prod _ (hf_int.indicator hA_meas)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have h2 : ∫ r' in Ioi (0 : ℝ), A.indicator f (r, r') = ∫ r' in Ioi r, f (r, r') := by
      have hsub : Ioi r ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (le_of_lt hr)
      symm
      rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun r' _ => ?_
      by_cases hrr' : r < r'
      · simp [Set.indicator, A, mem_Ioi.mp hr, hrr']
      · simp [Set.indicator, A, hrr']
    rw [h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun r' hr' => ?_
    dsimp [f]
    rw [abs_of_neg (sub_neg.mpr hr'), neg_sub]
  rw [hA_ind]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      ∫ r' in Ioi r, Real.exp (-(D * q * (r + r') + ν * q * (r' - r))) =
        Real.exp (-2 * D * q * r) / ((D + ν) * q) := by
    intro r _
    have hrew : ∀ r' : ℝ,
        Real.exp (-(D * q * (r + r') + ν * q * (r' - r))) =
        Real.exp (-2 * D * q * r) * Real.exp (-((D + ν) * q) * (r' - r)) := by
      intro r'
      rw [← Real.exp_add]
      congr 1; ring
    simp_rw [hrew, integral_const_mul]
    rw [integral_exp_neg_mul_sub_Ioi hDνq r]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  simp_rw [div_eq_mul_inv, integral_mul_const]
  have hout : ∫ r in Ioi (0 : ℝ), Real.exp (-2 * D * q * r) = 1 / (2 * D * q) := by
    have h := integral_exp_neg_mul_Ioi h2Dq
    simpa [neg_mul] using h
  rw [hout]
  field_simp [hD.ne', (add_pos hD hν).ne', hq.ne']

private lemma integrable_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun ω : ℝ => 1 / (ω ^ 2 + a ^ 2)) := by
  have h0 := (integrable_inv_one_add_sq.comp_div ha.ne').const_mul (1 / a ^ 2)
  refine h0.congr (.of_forall fun ω => ?_)
  dsimp only
  have hpos : ω ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hpos2 : 1 + (ω / a) ^ 2 ≠ 0 := by positivity
  field_simp [ha.ne', hpos, hpos2]
  ring

private lemma integral_inv_sq_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ ω : ℝ, 1 / (ω ^ 2 + a ^ 2) = Real.pi / a := by
  have hderiv : ∀ ω : ℝ,
      HasDerivAt (fun x => Real.arctan (x / a) / a) (1 / (ω ^ 2 + a ^ 2)) ω := by
    intro ω
    have h1 : HasDerivAt (fun x : ℝ => x / a) (1 / a) ω := (hasDerivAt_id ω).div_const a
    have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / a)) (1 / (1 + (ω / a) ^ 2) * (1 / a)) ω := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (ω / a)).comp ω h1
    have h3 := h2.div_const a
    have heq : 1 / (1 + (ω / a) ^ 2) * (1 / a) / a = 1 / (ω ^ 2 + a ^ 2) := by
      have hpos : ω ^ 2 + a ^ 2 ≠ 0 := by positivity
      have hpos2 : 1 + (ω / a) ^ 2 ≠ 0 := by positivity
      field_simp [ha.ne', hpos, hpos2]
      ring
    rwa [heq] at h3
  have hbot : Tendsto (fun x : ℝ => Real.arctan (x / a) / a) atBot (𝓝 (-(Real.pi / 2) / a)) := by
    have h1 : Tendsto (fun x : ℝ => x / a) atBot atBot :=
      Tendsto.atBot_div_const ha tendsto_id
    exact ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1).div_const a
  have htop : Tendsto (fun x : ℝ => Real.arctan (x / a) / a) atTop (𝓝 ((Real.pi / 2) / a)) := by
    have h1 : Tendsto (fun x : ℝ => x / a) atTop atTop :=
      Tendsto.atTop_div_const ha tendsto_id
    exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).div_const a
  have h := integral_of_hasDerivAt_of_tendsto hderiv (integrable_inv_sq_add_sq ha) hbot htop
  rw [h]
  ring

private lemma integral_inv_sq_add_sq_sq {a : ℝ} (ha : 0 < a) :
    ∫ ω : ℝ, 1 / (ω ^ 2 + a ^ 2) ^ 2 = Real.pi / (2 * a ^ 3) := by
  let F : ℝ → ℝ := fun x => x / (2 * a ^ 2 * (x ^ 2 + a ^ 2)) + Real.arctan (x / a) / (2 * a ^ 3)
  have hpos : ∀ ω : ℝ, 0 < ω ^ 2 + a ^ 2 := fun ω => by positivity
  have hderiv : ∀ ω : ℝ, HasDerivAt F (1 / (ω ^ 2 + a ^ 2) ^ 2) ω := by
    intro ω
    have hdenom : HasDerivAt (fun x : ℝ => 2 * a ^ 2 * (x ^ 2 + a ^ 2)) (4 * a ^ 2 * ω) ω := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + a ^ 2) (2 * ω) ω := by
        simpa using (hasDerivAt_pow 2 ω).add_const (a ^ 2)
      convert h1.const_mul (2 * a ^ 2) using 1
      ring
    have hterm1 : HasDerivAt (fun x : ℝ => x / (2 * a ^ 2 * (x ^ 2 + a ^ 2)))
        ((1 * (2 * a ^ 2 * (ω ^ 2 + a ^ 2)) - ω * (4 * a ^ 2 * ω)) /
          (2 * a ^ 2 * (ω ^ 2 + a ^ 2)) ^ 2) ω :=
      (hasDerivAt_id ω).div hdenom (by positivity)
    have hterm2 : HasDerivAt (fun x : ℝ => Real.arctan (x / a) / (2 * a ^ 3))
        ((1 / (1 + (ω / a) ^ 2) * (1 / a)) / (2 * a ^ 3)) ω := by
      have h1 : HasDerivAt (fun x : ℝ => x / a) (1 / a) ω := (hasDerivAt_id ω).div_const a
      have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / a)) (1 / (1 + (ω / a) ^ 2) * (1 / a)) ω := by
        simpa [Function.comp_def] using (Real.hasDerivAt_arctan (ω / a)).comp ω h1
      exact h2.div_const (2 * a ^ 3)
    have hsum := hterm1.add hterm2
    have heq :
        (1 * (2 * a ^ 2 * (ω ^ 2 + a ^ 2)) - ω * (4 * a ^ 2 * ω)) /
            (2 * a ^ 2 * (ω ^ 2 + a ^ 2)) ^ 2 +
          1 / (1 + (ω / a) ^ 2) * (1 / a) / (2 * a ^ 3) =
        1 / (ω ^ 2 + a ^ 2) ^ 2 := by
      have hne : ω ^ 2 + a ^ 2 ≠ 0 := (hpos ω).ne'
      have hne2 : 1 + (ω / a) ^ 2 ≠ 0 := by positivity
      field_simp [ha.ne', hne, hne2]
      ring
    rwa [heq] at hsum
  have hzero_top : Tendsto (fun x : ℝ => x / (2 * a ^ 2 * (x ^ 2 + a ^ 2))) atTop (𝓝 0) := by
    have hle : ∀ᶠ x in atTop, ‖x / (2 * a ^ 2 * (x ^ 2 + a ^ 2))‖ ≤ (1 / (2 * a ^ 2)) * x⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : x ^ 2 ≤ x ^ 2 + a ^ 2 := by nlinarith
      have h2 : 2 * a ^ 2 * x ^ 2 ≤ 2 * a ^ 2 * (x ^ 2 + a ^ 2) := by nlinarith
      have h3 : x / (2 * a ^ 2 * (x ^ 2 + a ^ 2)) ≤ x / (2 * a ^ 2 * x ^ 2) :=
        div_le_div_of_nonneg_left hx.le (by positivity) h2
      calc x / (2 * a ^ 2 * (x ^ 2 + a ^ 2))
          ≤ x / (2 * a ^ 2 * x ^ 2) := h3
        _ = (1 / (2 * a ^ 2)) * x⁻¹ := by field_simp [hx.ne', ha.ne']
    have ht : Tendsto (fun x : ℝ => (1 / (2 * a ^ 2)) * x⁻¹) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = (1 / (2 * a ^ 2)) * 0 by ring]
      exact tendsto_inv_atTop_zero.const_mul (1 / (2 * a ^ 2))
    exact squeeze_zero_norm' hle ht
  have hzero_bot : Tendsto (fun x : ℝ => x / (2 * a ^ 2 * (x ^ 2 + a ^ 2))) atBot (𝓝 0) := by
    have h1 := hzero_top.comp tendsto_neg_atBot_atTop
    have h2 : (fun x : ℝ => x / (2 * a ^ 2 * (x ^ 2 + a ^ 2))) =
        fun x => -((-x) / (2 * a ^ 2 * ((-x) ^ 2 + a ^ 2))) := by
      ext x; ring
    rw [h2]
    simpa using h1.neg
  have hbot : Tendsto F atBot (𝓝 (-(Real.pi / 2) / (2 * a ^ 3))) := by
    have h1 : Tendsto (fun x : ℝ => x / a) atBot atBot := Tendsto.atBot_div_const ha tendsto_id
    have h2 := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1).div_const (2 * a ^ 3)
    simpa [F] using hzero_bot.add h2
  have htop : Tendsto F atTop (𝓝 ((Real.pi / 2) / (2 * a ^ 3))) := by
    have h1 : Tendsto (fun x : ℝ => x / a) atTop atTop := Tendsto.atTop_div_const ha tendsto_id
    have h2 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).div_const (2 * a ^ 3)
    simpa [F] using hzero_top.add h2
  have hint : Integrable (fun ω : ℝ => 1 / (ω ^ 2 + a ^ 2) ^ 2) := by
    have hdom : Integrable (fun ω : ℝ => (1 / a ^ 2) * (1 / (ω ^ 2 + a ^ 2))) :=
      (integrable_inv_sq_add_sq ha).const_mul (1 / a ^ 2)
    have hcont : Continuous (fun ω : ℝ => 1 / (ω ^ 2 + a ^ 2) ^ 2) :=
      continuous_const.div (((continuous_pow 2).add continuous_const).pow 2) (fun ω => by positivity)
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : a ^ 2 ≤ ω ^ 2 + a ^ 2 := by nlinarith
    have h2 : a ^ 2 * (ω ^ 2 + a ^ 2) ≤ (ω ^ 2 + a ^ 2) ^ 2 := by nlinarith
    calc 1 / (ω ^ 2 + a ^ 2) ^ 2
        ≤ 1 / (a ^ 2 * (ω ^ 2 + a ^ 2)) := div_le_div_of_nonneg_left zero_le_one (by positivity) h2
      _ = (1 / a ^ 2) * (1 / (ω ^ 2 + a ^ 2)) := by field_simp [ha.ne', (hpos ω).ne']
  have h := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [h]
  ring

private lemma bulk_dynamic_frequency_scalar {D ν q : ℝ}
    (hD : 0 < D) (hν : 0 < ν) (hq : 0 < q) :
    (2 * Real.pi)⁻¹ *
      ∫ ω : ℝ, (2 * ν * q) / ((ω ^ 2 + (ν * q) ^ 2) * (ω ^ 2 + (D * q) ^ 2)) =
      1 / (D * (D + ν) * q ^ 2) := by
  have hDq : 0 < D * q := mul_pos hD hq
  have hνq : 0 < ν * q := mul_pos hν hq
  by_cases hEq : D = ν
  · subst hEq
    have hrew : ∀ ω : ℝ,
        (2 * D * q) / ((ω ^ 2 + (D * q) ^ 2) * (ω ^ 2 + (D * q) ^ 2)) =
        (2 * D * q) * (1 / (ω ^ 2 + (D * q) ^ 2) ^ 2) := by
      intro ω; ring
    simp_rw [hrew, integral_const_mul]
    rw [integral_inv_sq_add_sq_sq hDq]
    field_simp [Real.pi_ne_zero, hD.ne', hq.ne']
    ring
  · have hdiff : D ^ 2 - ν ^ 2 ≠ 0 := by
      have hfac : (D - ν) * (D + ν) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hEq) (add_pos hD hν).ne'
      intro h0
      exact hfac (by nlinarith)
    have hrew : ∀ ω : ℝ,
        (2 * ν * q) / ((ω ^ 2 + (ν * q) ^ 2) * (ω ^ 2 + (D * q) ^ 2)) =
        ((2 * ν * q) / ((D ^ 2 - ν ^ 2) * q ^ 2)) *
          (1 / (ω ^ 2 + (ν * q) ^ 2) - 1 / (ω ^ 2 + (D * q) ^ 2)) := by
      intro ω
      have h1 : ω ^ 2 + (ν * q) ^ 2 ≠ 0 := by positivity
      have h2 : ω ^ 2 + (D * q) ^ 2 ≠ 0 := by positivity
      field_simp [h1, h2, hdiff, hq.ne']
      ring
    simp_rw [hrew, integral_const_mul]
    rw [integral_sub (integrable_inv_sq_add_sq hνq) (integrable_inv_sq_add_sq hDq),
      integral_inv_sq_add_sq hνq, integral_inv_sq_add_sq hDq]
    field_simp [Real.pi_ne_zero, hD.ne', hν.ne', hq.ne', hdiff, (add_pos hD hν).ne']
    ring

theorem bulk_dynamic_to_static_integral_proof
    (D ν : ℝ) (k g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hk : normSq3 k ≠ 0) :
    (2 * Real.pi)⁻¹ * ∫ ω : ℝ, dynamicExcessSpectrum D ν k g ω =
      stationaryExcessSpectrum D ν k g := by
  have hq : 0 < normSq3 k := normSq3_pos_of_ne_zero hk
  unfold dynamicExcessSpectrum stationaryExcessSpectrum
  have hrew : ∀ ω : ℝ,
      2 * ν * normSq3 k * normSq3 (transverseProj k g) /
        ((ω ^ 2 + (ν * normSq3 k) ^ 2) * (ω ^ 2 + (D * normSq3 k) ^ 2)) =
      normSq3 (transverseProj k g) *
        ((2 * ν * normSq3 k) /
          ((ω ^ 2 + (ν * normSq3 k) ^ 2) * (ω ^ 2 + (D * normSq3 k) ^ 2))) := by
    intro ω; ring
  simp_rw [hrew, integral_const_mul]
  rw [mul_left_comm, bulk_dynamic_frequency_scalar hD hν hq]
  ring

/-! ### Fourier transform in time, causal heat multipliers, and convergence for late times -/

private lemma integral_exp_neg_cos_Ioi (a ω : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(a * r)) * Real.cos (ω * r) = a / (ω ^ 2 + a ^ 2) := by
  have hden : 0 < ω ^ 2 + a ^ 2 := by positivity
  have hpos_int : IntegrableOn (fun r : ℝ => Real.exp (-(a * r)) * Real.cos (ω * r)) (Ioi 0) := by
    have hdom : IntegrableOn (fun r : ℝ => Real.exp ((-a) * r)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos : |Real.cos (ω * r)| ≤ 1 := Real.abs_cos_le_one _
    have hexp : Real.exp (-(a * r)) = Real.exp ((-a) * r) := by congr 1; ring
    rw [hexp]; nlinarith [Real.exp_pos ((-a) * r)]
  let F : ℝ → ℝ := fun r =>
    Real.exp (-(a * r)) * (ω * Real.sin (ω * r) - a * Real.cos (ω * r)) / (ω ^ 2 + a ^ 2)
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-(a * r)) * Real.cos (ω * r)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(a * x))) (-a * Real.exp (-(a * r))) r := by
      have hi : HasDerivAt (fun x : ℝ => -(a * x)) (-a) r := by
        convert (((hasDerivAt_id r).const_mul a).neg) using 1
        · ext x; simp
        · ring
      convert hi.exp using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => ω * Real.sin (ω * x) - a * Real.cos (ω * x))
        (ω ^ 2 * Real.cos (ω * r) + a * ω * Real.sin (ω * r)) r := by
      have hωr : HasDerivAt (fun x : ℝ => ω * x) ω r := by
        convert (hasDerivAt_id r).const_mul ω using 1
        · ext x; simp
        · ring
      have hs : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * r) * ω) r := hωr.sin
      have hc : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * r) * ω) r := hωr.cos
      convert (hs.const_mul ω).sub (hc.const_mul a) using 1; ring
    have hprod := (h1.mul h2).div_const (ω ^ 2 + a ^ 2)
    convert hprod using 1
    field_simp [hden.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun r : ℝ => Real.exp (-(a * r))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop ha tendsto_id))
    have hbound : ∀ r : ℝ, |F r| ≤ ((|ω| + a) / (ω ^ 2 + a ^ 2)) * Real.exp (-(a * r)) := by
      intro r
      simp only [F, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
      have htri : |ω * Real.sin (ω * r) - a * Real.cos (ω * r)| ≤ |ω| + a := by
        calc |ω * Real.sin (ω * r) - a * Real.cos (ω * r)|
            ≤ |ω * Real.sin (ω * r)| + |a * Real.cos (ω * r)| := abs_sub _ _
          _ = |ω| * |Real.sin (ω * r)| + a * |Real.cos (ω * r)| := by
              rw [abs_mul, abs_mul, abs_of_pos ha]
          _ ≤ |ω| * 1 + a * 1 := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
          _ = |ω| + a := by ring
      rw [div_mul_eq_mul_div, mul_comm (|ω| + a)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le) hden.le
    refine squeeze_zero_norm (fun r => by simpa [Real.norm_eq_abs] using hbound r) ?_
    simpa [mul_zero] using hexp.const_mul ((|ω| + a) / (ω ^ 2 + a ^ 2))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hpos_int htend
  simp only [F, mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero,
    one_mul, zero_sub, mul_one, neg_div, sub_neg_eq_add, zero_add] at h
  exact h

private lemma integral_exp_neg_sin_Ioi (a ω : ℝ) (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(a * r)) * Real.sin (ω * r) = ω / (ω ^ 2 + a ^ 2) := by
  have hden : 0 < ω ^ 2 + a ^ 2 := by positivity
  have hpos_int : IntegrableOn (fun r : ℝ => Real.exp (-(a * r)) * Real.sin (ω * r)) (Ioi 0) := by
    have hdom : IntegrableOn (fun r : ℝ => Real.exp ((-a) * r)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin (ω * r)| ≤ 1 := Real.abs_sin_le_one _
    have hexp : Real.exp (-(a * r)) = Real.exp ((-a) * r) := by congr 1; ring
    rw [hexp]; nlinarith [Real.exp_pos ((-a) * r)]
  let F : ℝ → ℝ := fun r =>
    Real.exp (-(a * r)) * (-a * Real.sin (ω * r) - ω * Real.cos (ω * r)) / (ω ^ 2 + a ^ 2)
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-(a * r)) * Real.sin (ω * r)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(a * x))) (-a * Real.exp (-(a * r))) r := by
      have hi : HasDerivAt (fun x : ℝ => -(a * x)) (-a) r := by
        convert (((hasDerivAt_id r).const_mul a).neg) using 1
        · ext x; simp
        · ring
      convert hi.exp using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => -a * Real.sin (ω * x) - ω * Real.cos (ω * x))
        (-a * ω * Real.cos (ω * r) + ω ^ 2 * Real.sin (ω * r)) r := by
      have hωr : HasDerivAt (fun x : ℝ => ω * x) ω r := by
        convert (hasDerivAt_id r).const_mul ω using 1
        · ext x; simp
        · ring
      have hs : HasDerivAt (fun x : ℝ => Real.sin (ω * x)) (Real.cos (ω * r) * ω) r := hωr.sin
      have hc : HasDerivAt (fun x : ℝ => Real.cos (ω * x)) (-Real.sin (ω * r) * ω) r := hωr.cos
      convert (hs.const_mul (-a)).sub (hc.const_mul ω) using 1; ring
    have hprod := (h1.mul h2).div_const (ω ^ 2 + a ^ 2)
    convert hprod using 1
    field_simp [hden.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun r : ℝ => Real.exp (-(a * r))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop ha tendsto_id))
    have hbound : ∀ r : ℝ, |F r| ≤ ((a + |ω|) / (ω ^ 2 + a ^ 2)) * Real.exp (-(a * r)) := by
      intro r
      simp only [F, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
      have htri : |-a * Real.sin (ω * r) - ω * Real.cos (ω * r)| ≤ a + |ω| := by
        calc |-a * Real.sin (ω * r) - ω * Real.cos (ω * r)|
            ≤ |-a * Real.sin (ω * r)| + |ω * Real.cos (ω * r)| := abs_sub _ _
          _ = a * |Real.sin (ω * r)| + |ω| * |Real.cos (ω * r)| := by
              rw [abs_mul, abs_neg, abs_of_pos ha, abs_mul]
          _ ≤ a * 1 + |ω| * 1 := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
          _ = a + |ω| := by ring
      rw [div_mul_eq_mul_div, mul_comm (a + |ω|)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le) hden.le
    refine squeeze_zero_norm (fun r => by simpa [Real.norm_eq_abs] using hbound r) ?_
    simpa [mul_zero] using hexp.const_mul ((a + |ω|) / (ω ^ 2 + a ^ 2))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hpos_int htend
  simp only [F, mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero,
    one_mul, zero_sub, mul_one, neg_div, sub_neg_eq_add, zero_add] at h
  exact h

private lemma fourier_exp_neg_abs (a ω : ℝ) (ha : 0 < a) :
    ∫ r : ℝ, Real.exp (-(a * |r|)) * Real.cos (ω * r) = 2 * a / (ω ^ 2 + a ^ 2) := by
  have hpos_int : IntegrableOn (fun r : ℝ => Real.exp (-(a * r)) * Real.cos (ω * r)) (Ioi 0) := by
    have hdom : IntegrableOn (fun r : ℝ => Real.exp ((-a) * r)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcos : |Real.cos (ω * r)| ≤ 1 := Real.abs_cos_le_one _
    have hexp : Real.exp (-(a * r)) = Real.exp ((-a) * r) := by congr 1; ring
    rw [hexp]; nlinarith [Real.exp_pos ((-a) * r)]
  have hIoi_abs : IntegrableOn (fun r : ℝ => Real.exp (-(a * |r|)) * Real.cos (ω * r)) (Ioi 0) :=
    hpos_int.congr_fun (fun r hr => by rw [abs_of_pos hr]) measurableSet_Ioi
  have hIio_abs : IntegrableOn (fun r : ℝ => Real.exp (-(a * |r|)) * Real.cos (ω * r)) (Iio 0) := by
    have hcomp : IntegrableOn (fun r : ℝ => Real.exp (-(a * |-r|)) * Real.cos (ω * (-r)))
        (Neg.neg ⁻¹' Ioi 0) := hIoi_abs.comp_neg
    have hpre_neg : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    rw [hpre_neg] at hcomp
    refine hcomp.congr_fun (fun r _ => ?_) measurableSet_Iio
    simp [abs_neg, mul_neg, Real.cos_neg]
  have hIic_abs : IntegrableOn (fun r : ℝ => Real.exp (-(a * |r|)) * Real.cos (ω * r)) (Iic 0) :=
    hIio_abs.congr_set_ae Iio_ae_eq_Iic.symm
  have hsplit : ∫ r : ℝ, Real.exp (-(a * |r|)) * Real.cos (ω * r) =
      (∫ r in Iic (0 : ℝ), Real.exp (-(a * |r|)) * Real.cos (ω * r)) +
      (∫ r in Ioi (0 : ℝ), Real.exp (-(a * |r|)) * Real.cos (ω * r)) := by
    rw [← setIntegral_univ,
      show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from (Iic_union_Ioi).symm,
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic_abs hIoi_abs]
  have hleft : ∫ r in Iic (0 : ℝ), Real.exp (-(a * |r|)) * Real.cos (ω * r) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-(a * |r|)) * Real.cos (ω * r) := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio,
      ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
    have hneg := integral_neg_eq_self
      (fun r : ℝ => indicator (Iio (0 : ℝ))
        (fun x => Real.exp (-(a * |x|)) * Real.cos (ω * x)) r)
    rw [← hneg]
    congr 1; ext r
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · have hnr : -r ∈ Iio (0 : ℝ) := by simpa using hr
      simp [indicator_of_mem hr, indicator_of_mem hnr, abs_neg, mul_neg, Real.cos_neg]
    · have hnr : -r ∉ Iio (0 : ℝ) := by simpa using hr
      simp [indicator_of_notMem hr, indicator_of_notMem hnr]
  have hright : ∫ r in Ioi (0 : ℝ), Real.exp (-(a * |r|)) * Real.cos (ω * r) =
      a / (ω ^ 2 + a ^ 2) := by
    rw [← integral_exp_neg_cos_Ioi a ω ha]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [abs_of_pos hr]
  rw [hsplit, hleft, hright]; ring

private lemma tendsto_transientExcessKernel_diag (D ν q : ℝ) (hD : 0 < D) (hν : 0 < ν) (hq : 0 < q) :
    Tendsto (fun t : ℝ => transientExcessKernel D ν q t t) atTop
      (𝓝 (stationaryEqualTimeKernel D ν q)) := by
  have hDq : 0 < D * q := mul_pos hD hq
  let f : ℝ × ℝ → ℝ := fun p => Real.exp (-(D * q * (p.1 + p.2) + ν * q * |p.1 - p.2|))
  have hf_int : IntegrableOn f (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
    have hdom : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-D * q * p.1) * Real.exp (-D * q * p.2))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
      have h1 : IntegrableOn (fun x : ℝ => Real.exp (-D * q * x)) (Ioi (0 : ℝ)) volume := by
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hDq) 0
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact h1.mul_prod h1
    refine hdom.mono' (by fun_prop : Continuous f).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hnonneg : 0 ≤ ν * q * |p.1 - p.2| := by positivity
    linarith
  have hprod_stat : stationaryEqualTimeKernel D ν q =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f p ∂(volume.prod volume) := by
    unfold stationaryEqualTimeKernel
    exact (setIntegral_prod f hf_int).symm
  have hprod_trans : ∀ t : ℝ, 0 < t →
      transientExcessKernel D ν q t t =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
          indicator (Ioc (0 : ℝ) t ×ˢ Ioc (0 : ℝ) t) f p ∂(volume.prod volume) := by
    intro t _
    unfold transientExcessKernel
    have hsub : ∀ r r' : ℝ, |(t - r) - (t - r')| = |r - r'| := by
      intro r r'; rw [show (t - r) - (t - r') = -(r - r') by ring, abs_neg]
    simp_rw [hsub, integral_Icc_eq_integral_Ioc]
    have hsub_set : Ioc (0 : ℝ) t ×ˢ Ioc (0 : ℝ) t ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
      prod_mono Ioc_subset_Ioi_self Ioc_subset_Ioi_self
    have hmeas : MeasurableSet (Ioc (0 : ℝ) t ×ˢ Ioc (0 : ℝ) t) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    rw [setIntegral_indicator hmeas, inter_eq_right.mpr hsub_set,
      setIntegral_prod f (hf_int.mono_set hsub_set)]
  rw [hprod_stat]
  have hdct : Tendsto (fun t : ℝ =>
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        indicator (Ioc (0 : ℝ) t ×ˢ Ioc (0 : ℝ) t) f p ∂(volume.prod volume))
      atTop (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f p ∂(volume.prod volume))) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := f) ?_ ?_ hf_int ?_
    · exact Filter.Eventually.of_forall fun t =>
        (hf_int.indicator (measurableSet_Ioc.prod measurableSet_Ioc)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun p => ?_
      by_cases hp : p ∈ Ioc (0 : ℝ) t ×ˢ Ioc (0 : ℝ) t
      · simp [indicator_of_mem hp, Real.norm_of_nonneg (Real.exp_nonneg _), f]
      · simp [indicator_of_notMem hp, f, Real.exp_nonneg]
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max p.1 p.2)] with t ht
      have hmem : p ∈ Ioc (0 : ℝ) t ×ˢ Ioc (0 : ℝ) t :=
        ⟨⟨hp.1, le_trans (le_max_left _ _) ht⟩, ⟨hp.2, le_trans (le_max_right _ _) ht⟩⟩
      simp [indicator_of_mem hmem]
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (hprod_trans t ht).symm

theorem bulk_time_fourier_and_heat_multipliers_proof
    (D ν : ℝ) (k g : Vec3) (ω : ℝ) (hD : 0 < D) (hν : 0 < ν) (hk : normSq3 k ≠ 0) :
    let q := normSq3 k
    (∫ r : ℝ, Real.exp (-(ν * q * |r|)) * Real.cos (ω * r)) =
      2 * ν * q / (ω ^ 2 + (ν * q) ^ 2) ∧
    ((∫ r in Set.Ioi (0 : ℝ), Real.exp (-(D * q * r)) * Real.cos (ω * r)) ^ 2 +
     (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(D * q * r)) * Real.sin (ω * r)) ^ 2) =
      (ω ^ 2 + (D * q) ^ 2)⁻¹ ∧
    (∫ r in Set.Ioi (0 : ℝ), 2 * ν * q * Real.exp (-(2 * ν * q * r))) = 1 ∧
    Tendsto (fun t : ℝ => transientExcessSpectrum D ν k g t t) atTop
      (nhds (stationaryExcessSpectrum D ν k g)) := by
  intro q
  have hq : 0 < q := normSq3_pos_of_ne_zero hk
  have hνq : 0 < ν * q := mul_pos hν hq
  have hDq : 0 < D * q := mul_pos hD hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mul_assoc] using fourier_exp_neg_abs (ν * q) ω hνq
  · rw [integral_exp_neg_cos_Ioi (D * q) ω hDq, integral_exp_neg_sin_Ioi (D * q) ω hDq]
    have hden : ω ^ 2 + (D * q) ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  · have hrew : (fun r : ℝ => 2 * ν * q * Real.exp (-(2 * ν * q * r))) =
        fun r => (2 * ν * q) * Real.exp (-(2 * ν * q) * r) := by
      ext r; congr 2; ring
    rw [hrew, integral_const_mul, integral_exp_neg_mul_Ioi (by positivity : 0 < 2 * ν * q)]
    have hpos : (2 * ν * q) ≠ 0 := by positivity
    field_simp [hpos]
  · unfold transientExcessSpectrum stationaryExcessSpectrum
    have hlim := (tendsto_transientExcessKernel_diag D ν q hD hν hq).const_mul
      (normSq3 (transverseProj k g))
    rw [bulk_equal_time_double_integral_proof D ν q hD hν hq] at hlim
    simpa [div_eq_mul_inv] using hlim

/-! ### Projection on the plane orthogonal to `k`, and scaling in the wavelength (Remark 7.3) -/

private lemma normSq3_transverseProj {k g : Vec3} (hk : normSq3 k ≠ 0) :
    normSq3 (transverseProj k g) = normSq3 g - (dot3 k g) ^ 2 / normSq3 k := by
  have hexp : normSq3 (transverseProj k g) =
      normSq3 g - 2 * (dot3 k g / normSq3 k) * dot3 k g +
        (dot3 k g / normSq3 k) ^ 2 * normSq3 k := by
    simp only [normSq3, dot3, transverseProj, Fin.sum_univ_three]
    ring
  rw [hexp]
  field_simp [hk]
  ring

private lemma transverseProj_smul {k g : Vec3} {c : ℝ} (hc : c ≠ 0) :
    transverseProj (smul3 c k) g = transverseProj k g := by
  funext i
  simp only [transverseProj, smul3, dot3, normSq3, Fin.sum_univ_three]
  have hdot : c * k 0 * g 0 + c * k 1 * g 1 + c * k 2 * g 2 =
      c * (k 0 * g 0 + k 1 * g 1 + k 2 * g 2) := by ring
  have hnorm : c * k 0 * (c * k 0) + c * k 1 * (c * k 1) + c * k 2 * (c * k 2) =
      c ^ 2 * (k 0 * k 0 + k 1 * k 1 + k 2 * k 2) := by ring
  rw [hdot, hnorm]
  by_cases hk : k 0 * k 0 + k 1 * k 1 + k 2 * k 2 = 0
  · simp [hk]
  · field_simp [hc, hk]

private lemma normSq3_transverseProj_parallel {k : Vec3} (hk : normSq3 k ≠ 0) (c : ℝ) :
    normSq3 (transverseProj k (smul3 c k)) = 0 := by
  rw [normSq3_transverseProj hk]
  have hdot : dot3 k (smul3 c k) = c * normSq3 k := by
    simp only [dot3, normSq3, smul3, Fin.sum_univ_three]; ring
  have hnorm : normSq3 (smul3 c k) = c ^ 2 * normSq3 k := by
    simp only [dot3, normSq3, smul3, Fin.sum_univ_three]; ring
  rw [hdot, hnorm]
  field_simp [hk]
  ring

theorem bulk_angular_and_wavelength_scaling_proof
    (D ν : ℝ) (k g : Vec3) (_hD : 0 < D) (_hν : 0 < ν) (hk : normSq3 k ≠ 0) :
    normSq3 (transverseProj k g) = normSq3 g - (dot3 k g) ^ 2 / normSq3 k ∧
    0 ≤ normSq3 (transverseProj k g) ∧
    (∀ c : ℝ, g = smul3 c k → stationaryExcessSpectrum D ν k g = 0) ∧
    (dot3 k g = 0 → normSq3 (transverseProj k g) = normSq3 g) ∧
    stationaryExcessSpectrum D ν (smul3 (1 / 2 : ℝ) k) g =
      16 * stationaryExcessSpectrum D ν k g ∧
    (∀ sinSq : ℝ, normSq3 k * sinSq / (normSq3 k) ^ 3 = sinSq / (normSq3 k) ^ 2) := by
  refine ⟨normSq3_transverseProj hk, normSq3_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro c hg
    subst hg
    unfold stationaryExcessSpectrum
    rw [normSq3_transverseProj_parallel hk c, zero_div]
  · intro hperp
    rw [normSq3_transverseProj hk, hperp]
    simp
  · unfold stationaryExcessSpectrum
    rw [transverseProj_smul (by norm_num)]
    have hq : normSq3 (smul3 (1 / 2 : ℝ) k) = (1 / 4 : ℝ) * normSq3 k := by
      simp only [normSq3, dot3, smul3, Fin.sum_univ_three]; ring
    rw [hq]
    have hden : D * (D + ν) * ((1 / 4 : ℝ) * normSq3 k) ^ 2 =
        (1 / 16 : ℝ) * (D * (D + ν) * (normSq3 k) ^ 2) := by ring
    rw [hden, div_mul_eq_div_div]
    ring
  · intro sinSq
    field_simp [hk]

/-! ### The constant `C_g` is finite and positive, and growth of the excess variance (Corollary 7.2) -/

private lemma integrable_rpow_neg_two_thirds :
    Integrable (fun x : ℝ => ((1 / 3 : ℝ) + x ^ 2) ^ (-(2 : ℝ) / 3)) := by
  have hcont : Continuous (fun x : ℝ => ((1 / 3 : ℝ) + x ^ 2) ^ (-(2 : ℝ) / 3)) := by
    refine Continuous.rpow_const (by fun_prop) fun x => Or.inl ?_
    nlinarith [sq_nonneg x]
  have hIcc : IntegrableOn (fun x : ℝ => ((1 / 3 : ℝ) + x ^ 2) ^ (-(2 : ℝ) / 3)) (Icc (-1) 1) :=
    hcont.continuousOn.integrableOn_Icc
  have hIoi : IntegrableOn (fun x : ℝ => ((1 / 3 : ℝ) + x ^ 2) ^ (-(2 : ℝ) / 3)) (Ioi 1) := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (-(4 : ℝ) / 3)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    calc ((1 / 3 : ℝ) + x ^ 2) ^ (-(2 : ℝ) / 3)
        ≤ (x ^ 2) ^ (-(2 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hxpos 2) (by linarith) (by norm_num)
      _ = x ^ (-(4 : ℝ) / 3) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hxpos.le]; norm_num
  have hIio : IntegrableOn (fun x : ℝ => ((1 / 3 : ℝ) + x ^ 2) ^ (-(2 : ℝ) / 3)) (Iio (-1)) := by
    have hcomp : IntegrableOn (fun x : ℝ => ((1 / 3 : ℝ) + (-x) ^ 2) ^ (-(2 : ℝ) / 3))
        (Neg.neg ⁻¹' Ioi 1) := hIoi.comp_neg
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (1 : ℝ) = Iio (-1) := by
      ext x; simp [lt_neg]
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun x _ => ?_) measurableSet_Iio
    simp
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = Iio (-1) ∪ Icc (-1) 1 ∪ Ioi 1 := by
    ext x; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    by_cases h1 : x < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [huniv]
  exact (hIio.union hIcc).union hIoi

private lemma inv_one_add_normSq3_sq_le (k : Vec3) :
    ((1 + normSq3 k) ^ 2)⁻¹ ≤
      (1 / 9 : ℝ) * ∏ i : Fin 3, ((1 / 3 : ℝ) + (k i) ^ 2) ^ (-(2 : ℝ) / 3) := by
  let a : Fin 3 → ℝ := fun i => (1 / 3 : ℝ) + (k i) ^ 2
  have ha_pos : ∀ i : Fin 3, 0 < a i := fun i => by dsimp only [a]; positivity
  have hsum : a 0 + a 1 + a 2 = 1 + normSq3 k := by
    simp only [a, normSq3, dot3, Fin.sum_univ_three]; ring
  set x := (a 0) ^ ((1 : ℝ) / 3)
  set y := (a 1) ^ ((1 : ℝ) / 3)
  set z := (a 2) ^ ((1 : ℝ) / 3)
  have hx : 0 < x := Real.rpow_pos_of_pos (ha_pos 0) _
  have hy : 0 < y := Real.rpow_pos_of_pos (ha_pos 1) _
  have hz : 0 < z := Real.rpow_pos_of_pos (ha_pos 2) _
  have hx3 : x ^ 3 = a 0 := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (ha_pos 0).le]; norm_num
  have hy3 : y ^ 3 = a 1 := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (ha_pos 1).le]; norm_num
  have hz3 : z ^ 3 = a 2 := by
    dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (ha_pos 2).le]; norm_num
  have hamgm : 3 * (x * y * z) ≤ 1 + normSq3 k := by
    rw [← hsum, ← hx3, ← hy3, ← hz3]
    have hident : x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) =
        (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
      positivity
    linarith
  have hsq : 9 * (x ^ 2 * y ^ 2 * z ^ 2) ≤ (1 + normSq3 k) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hamgm 2
    linarith
  have hinv := inv_anti₀ (by positivity : 0 < 9 * (x ^ 2 * y ^ 2 * z ^ 2)) hsq
  have hprod : (9 * (x ^ 2 * y ^ 2 * z ^ 2))⁻¹ =
      (1 / 9 : ℝ) * ∏ i : Fin 3, (a i) ^ (-(2 : ℝ) / 3) := by
    have hpow : ∀ i : Fin 3, (((a i) ^ ((1 : ℝ) / 3)) ^ 2)⁻¹ = (a i) ^ (-(2 : ℝ) / 3) := by
      intro i
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (ha_pos i).le, ← Real.rpow_neg (ha_pos i).le]
      congr 1; norm_num
    rw [Fin.prod_univ_three, ← hpow 0, ← hpow 1, ← hpow 2]
    change (9 * (x ^ 2 * y ^ 2 * z ^ 2))⁻¹ = (1 / 9 : ℝ) * ((x ^ 2)⁻¹ * (y ^ 2)⁻¹ * (z ^ 2)⁻¹)
    rw [mul_inv, mul_inv, mul_inv]
    ring
  rwa [hprod] at hinv

private lemma integrable_amgm_majorant3D :
    Integrable (fun k : Vec3 => ∏ i : Fin 3, ((1 / 3 : ℝ) + (k i) ^ 2) ^ (-(2 : ℝ) / 3)) :=
  MeasureTheory.Integrable.fintype_prod (fun _ : Fin 3 => integrable_rpow_neg_two_thirds)

private lemma transientExcessKernel_one_le (D ν q : ℝ) (hD : 0 < D) (hν : 0 < ν) (hq : 0 ≤ q) :
    0 ≤ transientExcessKernel D ν q 1 1 ∧
    transientExcessKernel D ν q 1 1 ≤
      (4 * max 1 (D * (D + ν))⁻¹) * ((1 + q) ^ 2)⁻¹ := by
  have hnonneg : 0 ≤ transientExcessKernel D ν q 1 1 := by
    unfold transientExcessKernel
    exact setIntegral_nonneg measurableSet_Icc fun r _ =>
      setIntegral_nonneg measurableSet_Icc fun r' _ => (Real.exp_pos _).le
  have hinner_le1 : ∀ r ∈ Icc (0 : ℝ) 1,
      ∫ r' in Icc (0 : ℝ) 1,
        Real.exp (-(D * q * (r + r') + ν * q * |(1 - r) - (1 - r')|)) ≤ 1 := by
    intro r hr
    calc ∫ r' in Icc (0 : ℝ) 1,
            Real.exp (-(D * q * (r + r') + ν * q * |(1 - r) - (1 - r')|))
        ≤ ∫ _ in Icc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc fun r' hr' => ?_
          · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
          · apply Real.exp_le_one_iff.mpr
            have hrr : 0 ≤ r + r' := by linarith [hr.1, hr'.1]
            have h1 : 0 ≤ D * q * (r + r') := by positivity
            have h2 : 0 ≤ ν * q * |(1 - r) - (1 - r')| := by positivity
            linarith
      _ = 1 := by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]; norm_num
  have hinner_int : IntegrableOn (fun r : ℝ =>
      ∫ r' in Icc (0 : ℝ) 1,
        Real.exp (-(D * q * (r + r') + ν * q * |(1 - r) - (1 - r')|))) (Icc 0 1) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        Real.exp (-(D * q * (p.1 + p.2) + ν * q * |(1 - p.1) - (1 - p.2)|))) := by fun_prop
    have haesm : AEStronglyMeasurable (fun r : ℝ =>
        ∫ r' in Icc (0 : ℝ) 1,
          Real.exp (-(D * q * (r + r') + ν * q * |(1 - r) - (1 - r')|)))
        (volume.restrict (Icc 0 1)) :=
      hcont.aestronglyMeasurable.integral_prod_right'
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun r' _ => (Real.exp_pos _).le)]
    exact hinner_le1 r hr
  have hle1 : transientExcessKernel D ν q 1 1 ≤ 1 := by
    unfold transientExcessKernel
    calc ∫ r in Icc (0 : ℝ) 1, ∫ r' in Icc (0 : ℝ) 1,
            Real.exp (-(D * q * (r + r') + ν * q * |(1 - r) - (1 - r')|))
        ≤ ∫ _ in Icc (0 : ℝ) 1, (1 : ℝ) :=
          setIntegral_mono_on hinner_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc hinner_le1
      _ = 1 := by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]; norm_num
  refine ⟨hnonneg, ?_⟩
  by_cases hq1 : q ≤ 1
  · have hden : (1 + q) ^ 2 ≤ 4 := by nlinarith
    have h4 : (1 : ℝ) ≤ 4 * ((1 + q) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact hden
    have hmax : (1 : ℝ) ≤ max 1 (D * (D + ν))⁻¹ := le_max_left _ _
    have hpos : 0 ≤ ((1 + q) ^ 2)⁻¹ := by positivity
    nlinarith
  · have hqgt : 1 < q := lt_of_not_ge hq1
    have hqpos : 0 < q := lt_trans zero_lt_one hqgt
    have hle_stat : transientExcessKernel D ν q 1 1 ≤ stationaryEqualTimeKernel D ν q := by
      unfold transientExcessKernel stationaryEqualTimeKernel
      have hsub : ∀ r r' : ℝ, |(1 - r) - (1 - r')| = |r - r'| := by
        intro r r'; rw [show (1 - r) - (1 - r') = -(r - r') by ring, abs_neg]
      simp_rw [hsub]
      have hdom_inner : ∀ r : ℝ, 0 ≤ r →
          IntegrableOn (fun r' : ℝ => Real.exp (-(D * q * (r + r') + ν * q * |r - r'|))) (Ioi 0) := by
        intro r hr
        have hdom : IntegrableOn (fun r' : ℝ => Real.exp (-(D * q) * r')) (Ioi 0) :=
          integrableOn_exp_mul_Ioi (by nlinarith) 0
        refine hdom.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r' _
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        have h1 : 0 ≤ D * q * r := by positivity
        have h2 : 0 ≤ ν * q * |r - r'| := by positivity
        linarith
      have houter_dom : IntegrableOn (fun r : ℝ =>
          ∫ r' in Ioi (0 : ℝ), Real.exp (-(D * q * (r + r') + ν * q * |r - r'|))) (Ioi 0) := by
        have hdom : IntegrableOn (fun r : ℝ => (D * q)⁻¹ * Real.exp (-(D * q) * r)) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
        have hcont_p : Continuous (fun p : ℝ × ℝ =>
            Real.exp (-(D * q * (p.1 + p.2) + ν * q * |p.1 - p.2|))) := by fun_prop
        have haesm : AEStronglyMeasurable (fun r : ℝ =>
            ∫ r' in Ioi (0 : ℝ), Real.exp (-(D * q * (r + r') + ν * q * |r - r'|)))
            (volume.restrict (Ioi 0)) :=
          hcont_p.aestronglyMeasurable.integral_prod_right'
        refine hdom.mono' haesm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun r' _ => (Real.exp_pos _).le)]
        calc ∫ r' in Ioi (0 : ℝ), Real.exp (-(D * q * (r + r') + ν * q * |r - r'|))
            ≤ ∫ r' in Ioi (0 : ℝ), Real.exp (-(D * q) * r) * Real.exp (-(D * q) * r') := by
              refine setIntegral_mono_on (hdom_inner r hr.le)
                ((integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _) measurableSet_Ioi fun r' _ => ?_
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have h2 : 0 ≤ ν * q * |r - r'| := by positivity
              linarith
          _ = Real.exp (-(D * q) * r) * ∫ r' in Ioi (0 : ℝ), Real.exp (-(D * q) * r') :=
              integral_const_mul _ _
          _ = (D * q)⁻¹ * Real.exp (-(D * q) * r) := by
              rw [integral_exp_neg_mul_Ioi (mul_pos hD hqpos)]
              ring
      calc ∫ r in Icc (0 : ℝ) 1, ∫ r' in Icc (0 : ℝ) 1,
              Real.exp (-(D * q * (r + r') + ν * q * |r - r'|))
          = ∫ r in Ioc (0 : ℝ) 1, ∫ r' in Ioc (0 : ℝ) 1,
              Real.exp (-(D * q * (r + r') + ν * q * |r - r'|)) := by
            simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
        _ ≤ ∫ r in Ioc (0 : ℝ) 1, ∫ r' in Ioi (0 : ℝ),
              Real.exp (-(D * q * (r + r') + ν * q * |r - r'|)) := by
            refine setIntegral_mono_on ?_ (houter_dom.mono_set Ioc_subset_Ioi_self)
              measurableSet_Ioc fun r hr => ?_
            · have : (fun r => ∫ r' in Ioc (0 : ℝ) 1,
                  Real.exp (-(D * q * (r + r') + ν * q * |r - r'|))) =
                fun r => ∫ r' in Icc (0 : ℝ) 1,
                  Real.exp (-(D * q * (r + r') + ν * q * |(1 - r) - (1 - r')|)) := by
                ext r; simp_rw [hsub, MeasureTheory.integral_Icc_eq_integral_Ioc]
              rw [this]
              exact hinner_int.mono_set Ioc_subset_Icc_self
            · exact setIntegral_mono_set (hdom_inner r hr.1.le)
                (Filter.Eventually.of_forall fun r' => (Real.exp_pos _).le)
                (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
        _ ≤ ∫ r in Ioi (0 : ℝ), ∫ r' in Ioi (0 : ℝ),
              Real.exp (-(D * q * (r + r') + ν * q * |r - r'|)) :=
            setIntegral_mono_set houter_dom
              (Filter.Eventually.of_forall fun r =>
                setIntegral_nonneg measurableSet_Ioi fun r' _ => (Real.exp_pos _).le)
              (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
    rw [bulk_equal_time_double_integral_proof D ν q hD hν hqpos] at hle_stat
    have hden : (1 + q) ^ 2 ≤ 4 * q ^ 2 := by nlinarith
    have h4 : (q ^ 2)⁻¹ ≤ 4 * ((1 + q) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (1 + q) ^ 2)]
      have h2 : (q ^ 2)⁻¹ * (1 + q) ^ 2 ≤ (q ^ 2)⁻¹ * (4 * q ^ 2) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      have h3 : (q ^ 2)⁻¹ * (4 * q ^ 2) = 4 := by field_simp [(pow_pos hqpos 2).ne']
      linarith
    have hsplit : (D * (D + ν) * q ^ 2)⁻¹ = (D * (D + ν))⁻¹ * (q ^ 2)⁻¹ := mul_inv _ _
    have hmax : (D * (D + ν))⁻¹ ≤ max 1 (D * (D + ν))⁻¹ := le_max_right _ _
    have h1 : (D * (D + ν))⁻¹ * (q ^ 2)⁻¹ ≤ (D * (D + ν))⁻¹ * (4 * ((1 + q) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h2 : (D * (D + ν))⁻¹ * (4 * ((1 + q) ^ 2)⁻¹) ≤
        max 1 (D * (D + ν))⁻¹ * (4 * ((1 + q) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_right hmax (by positivity)
    linarith

private lemma continuousOn_transientExcessKernel_one (D ν : ℝ) (hD : 0 < D) (hν : 0 < ν) :
    ContinuousOn (fun q : ℝ => transientExcessKernel D ν q 1 1) (Ici 0) := by
  intro q₀ _
  unfold transientExcessKernel
  have hinner_cont : ∀ r ∈ Icc (0 : ℝ) 1,
      ContinuousWithinAt (fun q : ℝ => ∫ r' in Icc (0 : ℝ) 1,
        Real.exp (-(D * q * (r + r') + ν * q * |(1 - r) - (1 - r')|))) (Ici 0) q₀ := by
    intro r hr
    refine continuousWithinAt_of_dominated
      (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
    · exact Filter.Eventually.of_forall fun q =>
        (Continuous.aestronglyMeasurable (by fun_prop))
    · refine eventually_nhdsWithin_of_forall fun q hq => ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r' hr'
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_one_iff.mpr
      have hq0 : 0 ≤ q := hq
      have hrr : 0 ≤ r + r' := by linarith [hr.1, hr'.1]
      have h1 : 0 ≤ D * q * (r + r') := by positivity
      have h2 : 0 ≤ ν * q * |(1 - r) - (1 - r')| := by positivity
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r' _
      exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt
  refine continuousWithinAt_of_dominated
    (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
  · refine Filter.Eventually.of_forall fun q => ?_
    have hcont_p : Continuous (fun p : ℝ × ℝ =>
        Real.exp (-(D * q * (p.1 + p.2) + ν * q * |(1 - p.1) - (1 - p.2)|))) := by fun_prop
    exact hcont_p.aestronglyMeasurable.integral_prod_right'
  · refine eventually_nhdsWithin_of_forall fun q hq => ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun r' _ => (Real.exp_pos _).le)]
    calc ∫ r' in Icc (0 : ℝ) 1,
            Real.exp (-(D * q * (r + r') + ν * q * |(1 - r) - (1 - r')|))
        ≤ ∫ _ in Icc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun r' hr' => ?_
          apply Real.exp_le_one_iff.mpr
          have hq0 : 0 ≤ q := hq
          have hrr : 0 ≤ r + r' := by linarith [hr.1, hr'.1]
          have h1 : 0 ≤ D * q * (r + r') := by positivity
          have h2 : 0 ≤ ν * q * |(1 - r) - (1 - r')| := by positivity
          linarith
      _ = 1 := by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]; norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hinner_cont r hr

private lemma integrable_transientExcessSpectrum_one (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) :
    Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g 1 1) := by
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => transientExcessSpectrum D ν k g 1 1) volume := by
    unfold transientExcessSpectrum
    have hnorm : Measurable (fun k : Vec3 => normSq3 k) := by
      unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
    have hdot : Measurable (fun k : Vec3 => dot3 k g) := by
      unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
    have hproj : Measurable (fun k : Vec3 => transverseProj k g) := by
      rw [measurable_pi_iff]
      intro i
      unfold transverseProj
      exact measurable_const.sub ((hdot.div hnorm).mul (measurable_pi_apply i))
    have h1 : Measurable (fun k : Vec3 => normSq3 (transverseProj k g)) := hnorm.comp hproj
    have hK_cont : Continuous (fun k : Vec3 => transientExcessKernel D ν (normSq3 k) 1 1) := by
      have hnorm_c : Continuous (fun k : Vec3 => normSq3 k) := by
        unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
      exact (continuousOn_transientExcessKernel_one D ν hD hν).comp_continuous hnorm_c normSq3_nonneg
    exact (h1.mul hK_cont.measurable).aestronglyMeasurable
  set C : ℝ := normSq3 g * (4 * max 1 (D * (D + ν))⁻¹) * (1 / 9 : ℝ)
  refine (integrable_amgm_majorant3D.const_mul C).mono' hmeas (Filter.Eventually.of_forall fun k => ?_)
  have hK := transientExcessKernel_one_le D ν (normSq3 k) hD hν (normSq3_nonneg k)
  have hP : normSq3 (transverseProj k g) ≤ normSq3 g := by
    by_cases hk : normSq3 k = 0
    · have : transverseProj k g = g := by ext i; simp [transverseProj, hk]
      rw [this]
    · have h1 := normSq3_transverseProj (g := g) hk
      have hpos : 0 < normSq3 k := normSq3_pos_of_ne_zero hk
      have hsq : 0 ≤ (dot3 k g) ^ 2 / normSq3 k := div_nonneg (sq_nonneg _) hpos.le
      linarith
  have hnonneg : 0 ≤ transientExcessSpectrum D ν k g 1 1 :=
    mul_nonneg (normSq3_nonneg _) hK.1
  rw [Real.norm_of_nonneg hnonneg]
  unfold transientExcessSpectrum
  have hamgm := inv_one_add_normSq3_sq_le k
  have hmul1 : normSq3 (transverseProj k g) * transientExcessKernel D ν (normSq3 k) 1 1 ≤
      normSq3 g * ((4 * max 1 (D * (D + ν))⁻¹) * ((1 + normSq3 k) ^ 2)⁻¹) :=
    mul_le_mul hP hK.2 hK.1 (normSq3_nonneg g)
  have hC0 : 0 ≤ normSq3 g * (4 * max 1 (D * (D + ν))⁻¹) := by
    have : 0 ≤ normSq3 g := normSq3_nonneg g
    have : 0 ≤ max 1 (D * (D + ν))⁻¹ := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hmul2 := mul_le_mul_of_nonneg_left hamgm hC0
  dsimp only [C]
  linarith

theorem bulk_variance_constant_pos_and_finite_proof
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) :
    Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g 1 1) ∧
    0 < bulkVarianceConstant D ν g := by
  have hint := integrable_transientExcessSpectrum_one D ν g hD hν
  refine ⟨hint, ?_⟩
  unfold bulkVarianceConstant integral3D
  refine mul_pos (by positivity) ?_
  have hex : ∃ k₀ : Vec3, normSq3 k₀ ≠ 0 ∧ dot3 k₀ g = 0 := by
    by_cases h0 : g 0 ≠ 0
    · refine ⟨![-(g 1), g 0, 0], ?_, ?_⟩
      · intro h
        simp only [normSq3, dot3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h
        have : g 0 = 0 := by nlinarith [sq_nonneg (g 1)]
        exact h0 this
      · simp only [dot3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring
    · have h0' : g 0 = 0 := not_ne_iff.mp h0
      by_cases h1 : g 1 ≠ 0
      · refine ⟨![g 1, 0, 0], ?_, ?_⟩
        · intro h
          simp only [normSq3, dot3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at h
          have : g 1 = 0 := by nlinarith
          exact h1 this
        · simp only [dot3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, h0']; ring
      · have h1' : g 1 = 0 := not_ne_iff.mp h1
        have h2 : g 2 ≠ 0 := by
          intro h2; apply hg
          simp only [normSq3, dot3, Fin.sum_univ_three, h0', h1', h2]; ring
        refine ⟨![1, 0, 0], ?_, ?_⟩
        · simp only [normSq3, dot3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; norm_num
        · simp only [dot3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, h0']; ring
  obtain ⟨k₀, hk₀_ne, hk₀_orth⟩ := hex
  have hval_pos : 0 < transientExcessSpectrum D ν k₀ g 1 1 := by
    unfold transientExcessSpectrum
    have hP : normSq3 (transverseProj k₀ g) = normSq3 g := by
      have h1 := normSq3_transverseProj (g := g) hk₀_ne
      rw [hk₀_orth] at h1; simpa using h1
    rw [hP]
    have hg_pos : 0 < normSq3 g := normSq3_pos_of_ne_zero hg
    refine mul_pos hg_pos ?_
    unfold transientExcessKernel
    set c₀ : ℝ := Real.exp (-(D * normSq3 k₀ * 2 + ν * normSq3 k₀ * 1))
    have hc₀ : 0 < c₀ := Real.exp_pos _
    have hlow : c₀ ≤ ∫ r in Icc (0 : ℝ) 1, ∫ r' in Icc (0 : ℝ) 1,
        Real.exp (-(D * normSq3 k₀ * (r + r') + ν * normSq3 k₀ * |(1 - r) - (1 - r')|)) := by
      have hstep : ∀ r ∈ Icc (0 : ℝ) 1,
          c₀ ≤ ∫ r' in Icc (0 : ℝ) 1,
            Real.exp (-(D * normSq3 k₀ * (r + r') + ν * normSq3 k₀ * |(1 - r) - (1 - r')|)) := by
        intro r hr
        calc c₀ = ∫ _ in Icc (0 : ℝ) 1, c₀ := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]; norm_num
          _ ≤ ∫ r' in Icc (0 : ℝ) 1,
                Real.exp (-(D * normSq3 k₀ * (r + r') + ν * normSq3 k₀ * |(1 - r) - (1 - r')|)) := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
                (Continuous.continuousOn (by fun_prop)).integrableOn_Icc measurableSet_Icc fun r' hr' => ?_
              apply Real.exp_le_exp.mpr
              have habs : |(1 - r) - (1 - r')| ≤ 1 := by
                rw [abs_le]
                exact ⟨by linarith [hr.1, hr.2, hr'.1, hr'.2], by linarith [hr.1, hr.2, hr'.1, hr'.2]⟩
              have hq0 : 0 ≤ normSq3 k₀ := normSq3_nonneg k₀
              have h1 : D * normSq3 k₀ * (r + r') ≤ D * normSq3 k₀ * 2 :=
                mul_le_mul_of_nonneg_left (by linarith [hr.2, hr'.2]) (by positivity)
              have h2 : ν * normSq3 k₀ * |(1 - r) - (1 - r')| ≤ ν * normSq3 k₀ * 1 :=
                mul_le_mul_of_nonneg_left habs (by positivity)
              linarith
      calc c₀ = ∫ _ in Icc (0 : ℝ) 1, c₀ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]; norm_num
        _ ≤ _ := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
              measurableSet_Icc hstep
            have hdom : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) :=
              integrableOn_const (hs := measure_Icc_lt_top.ne)
            have hcont_p : Continuous (fun p : ℝ × ℝ =>
                Real.exp (-(D * normSq3 k₀ * (p.1 + p.2) + ν * normSq3 k₀ * |(1 - p.1) - (1 - p.2)|))) := by
              fun_prop
            have haesm : AEStronglyMeasurable (fun r : ℝ =>
                ∫ r' in Icc (0 : ℝ) 1,
                  Real.exp (-(D * normSq3 k₀ * (r + r') + ν * normSq3 k₀ * |(1 - r) - (1 - r')|)))
                (volume.restrict (Icc 0 1)) :=
              hcont_p.aestronglyMeasurable.integral_prod_right'
            refine hdom.mono' haesm ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
            rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun r' _ => (Real.exp_pos _).le)]
            calc ∫ r' in Icc (0 : ℝ) 1,
                    Real.exp (-(D * normSq3 k₀ * (r + r') + ν * normSq3 k₀ * |(1 - r) - (1 - r')|))
                ≤ ∫ _ in Icc (0 : ℝ) 1, (1 : ℝ) := by
                  refine setIntegral_mono_on (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
                    (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun r' hr' => ?_
                  apply Real.exp_le_one_iff.mpr
                  have hq0 : 0 ≤ normSq3 k₀ := normSq3_nonneg k₀
                  have h1 : 0 ≤ D * normSq3 k₀ * (r + r') := by
                    have : 0 ≤ r + r' := by linarith [hr.1, hr'.1]
                    positivity
                  have h2 : 0 ≤ ν * normSq3 k₀ * |(1 - r) - (1 - r')| := by positivity
                  linarith
              _ = 1 := by rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]; norm_num
    linarith
  have hcont_at : ContinuousAt (fun k : Vec3 => transientExcessSpectrum D ν k g 1 1) k₀ := by
    unfold transientExcessSpectrum
    have hnorm : Continuous (fun k : Vec3 => normSq3 k) := by
      unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
    have hdot : Continuous (fun k : Vec3 => dot3 k g) := by
      unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
    have hP_cont : ContinuousAt (fun k : Vec3 => normSq3 (transverseProj k g)) k₀ := by
      have hproj : ContinuousAt (fun k : Vec3 => transverseProj k g) k₀ := by
        rw [continuousAt_pi]
        intro i
        unfold transverseProj
        exact continuousAt_const.sub
          ((hdot.continuousAt.div hnorm.continuousAt hk₀_ne).mul (continuous_apply i).continuousAt)
      exact hnorm.continuousAt.comp hproj
    have hK_cont : ContinuousAt (fun k : Vec3 => transientExcessKernel D ν (normSq3 k) 1 1) k₀ :=
      ((continuousOn_transientExcessKernel_one D ν hD hν).comp_continuous hnorm normSq3_nonneg).continuousAt
    exact hP_cont.mul hK_cont
  have hmem : {k : Vec3 | transientExcessSpectrum D ν k₀ g 1 1 / 2 <
      transientExcessSpectrum D ν k g 1 1} ∈ 𝓝 k₀ :=
    hcont_at.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
  obtain ⟨U, hUsub, hUopen, hk₀U⟩ := mem_nhds_iff.mp hmem
  let V : Set Vec3 := U ∩ Metric.ball k₀ 1
  have hVopen : IsOpen V := hUopen.inter Metric.isOpen_ball
  have hVpos : 0 < volume V := hVopen.measure_pos volume ⟨k₀, hk₀U, Metric.mem_ball_self zero_lt_one⟩
  have hVfin : volume V ≠ ⊤ := ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono inter_subset_right)
  have hVreal : 0 < (volume V).toReal := ENNReal.toReal_pos hVpos.ne' hVfin
  set c := transientExcessSpectrum D ν k₀ g 1 1 / 2
  have hc : 0 < c := by positivity
  have hle : c * (volume V).toReal ≤ ∫ k : Vec3, transientExcessSpectrum D ν k g 1 1 := by
    calc c * (volume V).toReal = ∫ _ in V, c := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      _ ≤ ∫ k in V, transientExcessSpectrum D ν k g 1 1 := by
          refine setIntegral_mono_on (integrableOn_const (hs := hVfin))
            hint.integrableOn hVopen.measurableSet fun k hk => le_of_lt (hUsub hk.1)
      _ ≤ ∫ k : Vec3, transientExcessSpectrum D ν k g 1 1 :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun k =>
            mul_nonneg (normSq3_nonneg _)
              (transientExcessKernel_one_le D ν (normSq3 k) hD hν (normSq3_nonneg k)).1)
  linarith [mul_pos hc hVreal]

private lemma transientExcessKernel_parabolic_scale (D ν q t : ℝ) (ht : 0 < t) :
    transientExcessKernel D ν (q / t) t t = t ^ 2 * transientExcessKernel D ν q 1 1 := by
  unfold transientExcessKernel
  have hscale_inner : ∀ r : ℝ,
      ∫ r' in Icc (0 : ℝ) t,
        Real.exp (-(D * (q / t) * (r + r') + ν * (q / t) * |(t - r) - (t - r')|)) =
      t * ∫ u' in Icc (0 : ℝ) 1,
        Real.exp (-(D * q * (r / t + u') + ν * q * |(1 - r / t) - (1 - u')|)) := by
    intro r
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le zero_le_one]
    have hch := intervalIntegral.integral_comp_mul_left
      (f := fun r' => Real.exp (-(D * (q / t) * (r + r') + ν * (q / t) * |(t - r) - (t - r')|)))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := t) ht.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hch
    rw [show ∫ u' in (0 : ℝ)..1,
          Real.exp (-(D * q * (r / t + u') + ν * q * |(1 - r / t) - (1 - u')|)) =
        ∫ u' in (0 : ℝ)..1,
          Real.exp (-(D * (q / t) * (r + t * u') + ν * (q / t) * |(t - r) - (t - t * u')|)) from by
      refine intervalIntegral.integral_congr fun u' _ => ?_
      congr 2
      have h1 : D * (q / t) * (r + t * u') = D * q * (r / t + u') := by field_simp [ht.ne']
      have h2 : |(t - r) - (t - t * u')| = t * |(1 - r / t) - (1 - u')| := by
        rw [show (t - r) - (t - t * u') = t * ((1 - r / t) - (1 - u')) by field_simp [ht.ne'],
          abs_mul, abs_of_pos ht]
      rw [h1, h2]; field_simp [ht.ne']]
    rw [hch]
    field_simp [ht.ne']
  simp_rw [hscale_inner, integral_const_mul]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le zero_le_one]
  have hch2 := intervalIntegral.integral_comp_mul_left
    (f := fun r => ∫ u' in Icc (0 : ℝ) 1,
      Real.exp (-(D * q * (r / t + u') + ν * q * |(1 - r / t) - (1 - u')|)))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := t) ht.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hch2
  have hsimp : (fun u : ℝ => ∫ u' in Icc (0 : ℝ) 1,
      Real.exp (-(D * q * (t * u / t + u') + ν * q * |(1 - t * u / t) - (1 - u')|))) =
      fun u => ∫ u' in Icc (0 : ℝ) 1,
        Real.exp (-(D * q * (u + u') + ν * q * |(1 - u) - (1 - u')|)) := by
    ext u; simp [mul_div_cancel_left₀ u ht.ne']
  rw [hsimp] at hch2
  rw [hch2]; field_simp [ht.ne']

private lemma tendsto_sqrt_atTop_real : Tendsto Real.sqrt atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨(max 0 M) ^ 2, fun t ht => ?_⟩
  have h1 : max 0 M ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (le_max_left 0 M)]
    exact Real.sqrt_le_sqrt ht
  exact le_trans (le_max_right 0 M) h1

theorem bulk_excess_variance_scaling_limit_proof
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (_hg : normSq3 g ≠ 0)
    (phiHatSq : Vec3 → ℝ)
    (hNonneg : ∀ k : Vec3, 0 ≤ phiHatSq k)
    (hMeas : Measurable phiHatSq)
    (hBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : Vec3, phiHatSq k ≤ M)
    (hCont : ContinuousAt phiHatSq 0) :
    Tendsto (fun t : ℝ => excessVarianceFourier D ν g phiHatSq t / Real.sqrt t) atTop
      (nhds (bulkVarianceConstant D ν g * phiHatSq 0)) := by
  obtain ⟨M, _hM, hPhiLe⟩ := hBound
  have hident : ∀ t : ℝ, 0 < t →
      excessVarianceFourier D ν g phiHatSq t / Real.sqrt t =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ ξ : Vec3, phiHatSq ((Real.sqrt t)⁻¹ • ξ) * transientExcessSpectrum D ν ξ g 1 1 := by
    intro t ht
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hst_ne : Real.sqrt t ≠ 0 := hst.ne'
    have hch := Measure.integral_comp_smul (volume : Measure Vec3)
      (fun k : Vec3 => phiHatSq k * transientExcessSpectrum D ν k g t t)
      (Real.sqrt t)⁻¹
    simp only [Module.finrank_fin_fun, smul_eq_mul, inv_pow, inv_inv,
      abs_of_pos (pow_pos hst 3)] at hch
    have hspec : ∀ ξ : Vec3,
        transientExcessSpectrum D ν ((Real.sqrt t)⁻¹ • ξ) g t t =
          t ^ 2 * transientExcessSpectrum D ν ξ g 1 1 := by
      intro ξ
      unfold transientExcessSpectrum
      have hq : normSq3 ((Real.sqrt t)⁻¹ • ξ) = normSq3 ξ / t := by
        simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
        field_simp [hst_ne, ht.ne']
        nlinarith [hsq]
      have hP : transverseProj ((Real.sqrt t)⁻¹ • ξ) g = transverseProj ξ g := by
        ext i
        unfold transverseProj
        simp only [dot3, normSq3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        by_cases hξ : ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2 = 0
        · have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
          have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
          have h2 : ξ 2 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
          fin_cases i <;> simp [h0, h1, h2]
        · field_simp [hst_ne, hξ]
      rw [hP, hq, transientExcessKernel_parabolic_scale D ν (normSq3 ξ) t ht]
      ring
    have hrew : (∫ ξ : Vec3, phiHatSq ((Real.sqrt t)⁻¹ • ξ) *
          transientExcessSpectrum D ν ((Real.sqrt t)⁻¹ • ξ) g t t) =
        t ^ 2 * ∫ ξ : Vec3, phiHatSq ((Real.sqrt t)⁻¹ • ξ) *
          transientExcessSpectrum D ν ξ g 1 1 := by
      have : (fun ξ : Vec3 => phiHatSq ((Real.sqrt t)⁻¹ • ξ) *
          transientExcessSpectrum D ν ((Real.sqrt t)⁻¹ • ξ) g t t) =
          fun ξ => t ^ 2 * (phiHatSq ((Real.sqrt t)⁻¹ • ξ) *
            transientExcessSpectrum D ν ξ g 1 1) := by
        ext ξ; rw [hspec ξ]; ring
      rw [this, integral_const_mul]
    rw [hrew] at hch
    unfold excessVarianceFourier integral3D
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hint_eq : ∫ k : Vec3, phiHatSq k * transientExcessSpectrum D ν k g t t =
        Real.sqrt t * ∫ ξ : Vec3, phiHatSq ((Real.sqrt t)⁻¹ • ξ) *
          transientExcessSpectrum D ν ξ g 1 1 := by
      have hpow : (Real.sqrt t) ^ 3 = t * Real.sqrt t := by rw [pow_succ, hsq]
      rw [hpow] at hch
      have hmul := congr_arg (fun x => (t * Real.sqrt t)⁻¹ * x) hch
      have h1' : (t * Real.sqrt t)⁻¹ * t ^ 2 = Real.sqrt t := by
        calc (t * Real.sqrt t)⁻¹ * t ^ 2 = t / Real.sqrt t := by field_simp [ht.ne', hst_ne]
          _ = (Real.sqrt t) ^ 2 / Real.sqrt t := by rw [hsq]
          _ = Real.sqrt t := by field_simp [hst_ne]
      have h1 : (t * Real.sqrt t)⁻¹ * (t ^ 2 * ∫ ξ : Vec3, phiHatSq ((Real.sqrt t)⁻¹ • ξ) *
          transientExcessSpectrum D ν ξ g 1 1) =
          Real.sqrt t * ∫ ξ : Vec3, phiHatSq ((Real.sqrt t)⁻¹ • ξ) *
            transientExcessSpectrum D ν ξ g 1 1 := by
        rw [← mul_assoc, h1']
      have h2 : (t * Real.sqrt t)⁻¹ * (t * Real.sqrt t * ∫ x : Vec3, phiHatSq x *
          transientExcessSpectrum D ν x g t t) =
          ∫ x : Vec3, phiHatSq x * transientExcessSpectrum D ν x g t t := by
        field_simp [ht.ne', hst_ne]
      linarith
    rw [hint_eq]
    field_simp [hst_ne]
  have hdct : Tendsto (fun t : ℝ =>
      ∫ ξ : Vec3, phiHatSq ((Real.sqrt t)⁻¹ • ξ) * transientExcessSpectrum D ν ξ g 1 1)
      atTop (𝓝 (∫ ξ : Vec3, phiHatSq 0 * transientExcessSpectrum D ν ξ g 1 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun ξ : Vec3 => M * transientExcessSpectrum D ν ξ g 1 1) ?_ ?_
      ((integrable_transientExcessSpectrum_one D ν g hD hν).const_mul M) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      have hcomp_meas : Measurable (fun ξ : Vec3 => phiHatSq ((Real.sqrt t)⁻¹ • ξ)) :=
        hMeas.comp (continuous_const_smul (Real.sqrt t)⁻¹).measurable
      exact (hcomp_meas.aestronglyMeasurable.mul
        (integrable_transientExcessSpectrum_one D ν g hD hν).aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      refine Filter.Eventually.of_forall fun ξ => ?_
      have hS_nonneg : 0 ≤ transientExcessSpectrum D ν ξ g 1 1 :=
        mul_nonneg (normSq3_nonneg _)
          (transientExcessKernel_one_le D ν (normSq3 ξ) hD hν (normSq3_nonneg ξ)).1
      rw [Real.norm_of_nonneg (mul_nonneg (hNonneg _) hS_nonneg)]
      exact mul_le_mul_of_nonneg_right (hPhiLe _) hS_nonneg
    · refine Filter.Eventually.of_forall fun ξ => ?_
      have hinv0 : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop_real
      have hsmul0 : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹ • ξ) atTop (𝓝 (0 : Vec3)) := by
        simpa using hinv0.smul_const ξ
      exact (hCont.tendsto.comp hsmul0).mul_const _
  have hscaled := hdct.const_mul ((2 * Real.pi) ^ (-(3 : ℝ)))
  rw [integral_const_mul] at hscaled
  have htarget : (2 * Real.pi) ^ (-(3 : ℝ)) *
      (phiHatSq 0 * ∫ ξ : Vec3, transientExcessSpectrum D ν ξ g 1 1) =
      bulkVarianceConstant D ν g * phiHatSq 0 := by
    unfold bulkVarianceConstant integral3D; ring
  rw [htarget] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (hident t ht).symm

/-! ### Decay of the heat kernel, increments, and Gaussian laws that are not tight -/

private lemma integrableOn_one_add_rpow_Ioi (p : ℝ) (hp : 1 < p) :
    IntegrableOn (fun r : ℝ => (1 + r) ^ (-p)) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-p)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hind : Integrable (indicator (Ioi (1 : ℝ)) (fun u : ℝ => u ^ (-p))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h1
  have hcomp := hind.comp_add_left (1 : ℝ)
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hcomp.congr (Filter.Eventually.of_forall fun r => ?_)
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · have h1r : 1 + r ∈ Ioi (1 : ℝ) := by simp only [mem_Ioi] at hr ⊢; linarith
    simp [indicator_of_mem hr, indicator_of_mem h1r]
  · have h1r : 1 + r ∉ Ioi (1 : ℝ) := by simp only [mem_Ioi] at hr ⊢; linarith
    simp [indicator_of_notMem hr, indicator_of_notMem h1r]

theorem bulk_heat_decay_and_parabolic_increments_proof
    (h A₀ : ℝ) (hh : 0 < h) (hA₀ : 0 < A₀) :
    IntegrableOn (fun r : ℝ => (1 + r) ^ (-(5 : ℝ) / 4)) (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn (fun r : ℝ => (1 + r) ^ (-(7 : ℝ) / 4)) (Set.Ioi (0 : ℝ)) ∧
    (∫ r in Set.Ioc (0 : ℝ) h, r ^ (-(3 : ℝ) / 4)) = 4 * h ^ ((1 : ℝ) / 4) ∧
    h * (∫ r in Set.Ioi h, r ^ (-(7 : ℝ) / 4)) = (4 / 3 : ℝ) * h ^ ((1 : ℝ) / 4) ∧
    A₀ ^ (-(1 : ℝ) / 4) * min 1 (Real.sqrt (A₀ * h)) ≤ h ^ ((1 : ℝ) / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [neg_div] using integrableOn_one_add_rpow_Ioi (5 / 4) (by norm_num)
  · simpa [neg_div] using integrableOn_one_add_rpow_Ioi (7 / 4) (by norm_num)
  · rw [← intervalIntegral.integral_of_le hh.le,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 : ℝ) / 4)),
      Real.zero_rpow (by norm_num)]
    norm_num; ring
  · rw [integral_Ioi_rpow_of_lt (by norm_num : -(7 : ℝ) / 4 < -1) hh]
    have h1 : h * (-(h ^ (-(7 : ℝ) / 4 + 1)) / (-(7 : ℝ) / 4 + 1)) =
        (4 / 3 : ℝ) * (h ^ (1 : ℝ) * h ^ (-(3 : ℝ) / 4)) := by
      rw [Real.rpow_one]
      have : -(7 : ℝ) / 4 + 1 = -(3 : ℝ) / 4 := by norm_num
      rw [this]; ring
    rw [h1, ← Real.rpow_add hh]
    norm_num
  · by_cases hle : A₀ * h ≤ 1
    · have hsqrt : Real.sqrt (A₀ * h) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle
      rw [min_eq_right hsqrt, Real.sqrt_eq_rpow, Real.mul_rpow hA₀.le hh.le,
        ← mul_assoc, ← Real.rpow_add hA₀]
      have hpow : (-(1 : ℝ) / 4) + (1 / 2 : ℝ) = 1 / 4 := by norm_num
      rw [hpow]
      have hA_le : (A₀ * h) ^ ((1 : ℝ) / 4) ≤ 1 :=
        Real.rpow_le_one (by positivity) hle (by norm_num)
      have hsplit : A₀ ^ ((1 : ℝ) / 4) * h ^ ((1 : ℝ) / 2) =
          (A₀ * h) ^ ((1 : ℝ) / 4) * h ^ ((1 : ℝ) / 4) := by
        rw [Real.mul_rpow hA₀.le hh.le, mul_assoc, ← Real.rpow_add hh]
        norm_num
      rw [hsplit]
      nlinarith [Real.rpow_nonneg hh.le ((1 : ℝ) / 4)]
    · have hgt : 1 < A₀ * h := lt_of_not_ge hle
      have hsqrt : 1 ≤ Real.sqrt (A₀ * h) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hgt.le
      rw [min_eq_left hsqrt, mul_one]
      have hinv : A₀⁻¹ ≤ h := (inv_le_iff_one_le_mul₀' hA₀).mpr hgt.le
      calc A₀ ^ (-(1 : ℝ) / 4) = (A₀⁻¹) ^ ((1 : ℝ) / 4) := by
            rw [Real.inv_rpow hA₀.le, ← Real.rpow_neg hA₀.le]; norm_num
        _ ≤ h ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (inv_nonneg.mpr hA₀.le) hinv (by norm_num)

theorem gaussian_unbounded_variance_not_tight_proof
    (v : ℝ → ℝ) (hv : Tendsto v atTop atTop) (M : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun t : ℝ => centeredGaussianBallProb (v t) M) atTop (nhds 0) := by
  have hbound : ∀ᶠ t in atTop,
      0 ≤ centeredGaussianBallProb (v t) M ∧
      centeredGaussianBallProb (v t) M ≤
        (2 * M * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) * (Real.sqrt (v t))⁻¹ := by
    filter_upwards [hv.eventually_gt_atTop (0 : ℝ)] with t ht
    unfold centeredGaussianBallProb
    refine ⟨setIntegral_nonneg measurableSet_Icc (fun x _ => by positivity), ?_⟩
    have hle : ∫ x in Icc (-M) M,
          (2 * Real.pi * v t) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / (2 * v t)) ≤
        ∫ _ in Icc (-M) M, (2 * Real.pi * v t) ^ (-(1 : ℝ) / 2) := by
      refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc fun x _ => ?_
      · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
      · have hexp : Real.exp (-(x ^ 2) / (2 * v t)) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have hnum : 0 ≤ x ^ 2 := sq_nonneg x
          have hden : 0 < 2 * v t := by linarith
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden.le
        nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi * v t) (-(1 : ℝ) / 2)]
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)] at hle
    have hfac : (2 * Real.pi * v t) ^ (-(1 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (Real.sqrt (v t))⁻¹ := by
      rw [Real.mul_rpow (by positivity) ht.le, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
      congr 2; norm_num
    have hrhs : (M - -M) * (2 * Real.pi * v t) ^ (-(1 : ℝ) / 2) =
        (2 * M * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) * (Real.sqrt (v t))⁻¹ := by
      rw [hfac]; ring
    linarith
  have hsqrt : Tendsto (fun t : ℝ => Real.sqrt (v t)) atTop atTop :=
    tendsto_sqrt_atTop_real.comp hv
  have hzero : Tendsto (fun t : ℝ =>
      (2 * M * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) * (Real.sqrt (v t))⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_inv_atTop_zero.comp hsqrt).const_mul
      (2 * M * (2 * Real.pi) ^ (-(1 : ℝ) / 2))
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hzero

/-! ### The covariance of the limit process at two times, from (7.1) -/

private lemma transientExcessKernel_nonneg_and_two_bounds
    (D ν q t s : ℝ) (hD : 0 < D) (hν : 0 < ν) (hq : 0 ≤ q) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    0 ≤ transientExcessKernel D ν q t s ∧
    transientExcessKernel D ν q t s ≤ t * s ∧
    (0 < q → transientExcessKernel D ν q t s ≤ (D * q)⁻¹ ^ 2) := by
  have hnonneg : 0 ≤ transientExcessKernel D ν q t s := by
    unfold transientExcessKernel
    exact setIntegral_nonneg measurableSet_Icc fun r _ =>
      setIntegral_nonneg measurableSet_Icc fun r' _ => (Real.exp_pos _).le
  have hinner_le_s : ∀ r ∈ Icc (0 : ℝ) t,
      ∫ r' in Icc (0 : ℝ) s,
        Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|)) ≤ s := by
    intro r hr
    calc ∫ r' in Icc (0 : ℝ) s,
            Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))
        ≤ ∫ _ in Icc (0 : ℝ) s, (1 : ℝ) := by
          refine setIntegral_mono_on (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun r' hr' => ?_
          apply Real.exp_le_one_iff.mpr
          have h1 : 0 ≤ D * q * (r + r') := mul_nonneg (by positivity) (by linarith [hr.1, hr'.1])
          have h2 : 0 ≤ ν * q * |(t - r) - (s - r')| := by positivity
          linarith
      _ = s := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hs, sub_zero, mul_one]
  have hinner_int : IntegrableOn (fun r : ℝ =>
      ∫ r' in Icc (0 : ℝ) s,
        Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))) (Icc 0 t) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        Real.exp (-(D * q * (p.1 + p.2) + ν * q * |(t - p.1) - (s - p.2)|))) := by fun_prop
    refine (integrableOn_const (C := s) (hs := measure_Icc_lt_top.ne)).mono'
      hcont.aestronglyMeasurable.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun r' _ => (Real.exp_pos _).le)]
    exact hinner_le_s r hr
  have hle_ts : transientExcessKernel D ν q t s ≤ t * s := by
    unfold transientExcessKernel
    calc ∫ r in Icc (0 : ℝ) t, ∫ r' in Icc (0 : ℝ) s,
            Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))
        ≤ ∫ _ in Icc (0 : ℝ) t, s :=
          setIntegral_mono_on hinner_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc hinner_le_s
      _ = t * s := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht, sub_zero]
  refine ⟨hnonneg, hle_ts, fun hq_pos => ?_⟩
  have hDq : 0 < D * q := mul_pos hD hq_pos
  have hExpInt : ∀ u : ℝ, 0 ≤ u →
      (∫ r in Icc (0 : ℝ) u, Real.exp (-(D * q) * r)) ≤ (D * q)⁻¹ := by
    intro u hu
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    calc ∫ r in Ioc (0 : ℝ) u, Real.exp (-(D * q) * r)
        ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-(D * q) * r) :=
          setIntegral_mono_set (integrableOn_exp_mul_Ioi (by linarith) 0)
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      _ = 1 / (D * q) := integral_exp_neg_mul_Ioi hDq
      _ = (D * q)⁻¹ := one_div _
  unfold transientExcessKernel
  have h1 : ∀ r ∈ Icc (0 : ℝ) t,
      (∫ r' in Icc (0 : ℝ) s,
        Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))) ≤
      Real.exp (-(D * q) * r) * (D * q)⁻¹ := by
    intro r _
    calc ∫ r' in Icc (0 : ℝ) s,
            Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))
        ≤ ∫ r' in Icc (0 : ℝ) s, Real.exp (-(D * q) * r) * Real.exp (-(D * q) * r') := by
          refine setIntegral_mono_on (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
            ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc) measurableSet_Icc fun r' _ => ?_
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h2 : 0 ≤ ν * q * |(t - r) - (s - r')| := by positivity
          linarith
      _ = Real.exp (-(D * q) * r) * ∫ r' in Icc (0 : ℝ) s, Real.exp (-(D * q) * r') :=
          integral_const_mul _ _
      _ ≤ Real.exp (-(D * q) * r) * (D * q)⁻¹ :=
          mul_le_mul_of_nonneg_left (hExpInt s hs) (Real.exp_pos _).le
  calc ∫ r in Icc (0 : ℝ) t, ∫ r' in Icc (0 : ℝ) s,
          Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))
      ≤ ∫ r in Icc (0 : ℝ) t, Real.exp (-(D * q) * r) * (D * q)⁻¹ :=
        setIntegral_mono_on hinner_int
          ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc) measurableSet_Icc h1
    _ = (∫ r in Icc (0 : ℝ) t, Real.exp (-(D * q) * r)) * (D * q)⁻¹ := integral_mul_const _ _
    _ ≤ (D * q)⁻¹ * (D * q)⁻¹ := mul_le_mul_of_nonneg_right (hExpInt t ht) (by positivity)
    _ = (D * q)⁻¹ ^ 2 := (sq _).symm

private lemma transientExcessKernel_amgm_bound
    (D ν q t s : ℝ) (hD : 0 < D) (hν : 0 < ν) (hq : 0 ≤ q) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    transientExcessKernel D ν q t s ≤
      (4 * max ((max t s) ^ 2) (D ^ 2)⁻¹) * ((1 + q) ^ 2)⁻¹ := by
  have hB := transientExcessKernel_nonneg_and_two_bounds D ν q t s hD hν hq ht hs
  set T₀ : ℝ := max t s
  have hts_le : t * s ≤ T₀ ^ 2 := by
    have h1 : t ≤ T₀ := le_max_left _ _
    have h2 : s ≤ T₀ := le_max_right _ _
    nlinarith [sq_nonneg T₀]
  by_cases hq1 : q ≤ 1
  · have hden : (1 + q) ^ 2 ≤ 4 := by nlinarith
    have h4 : (1 : ℝ) ≤ 4 * ((1 + q) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact hden
    have hmax : T₀ ^ 2 ≤ max (T₀ ^ 2) (D ^ 2)⁻¹ := le_max_left _ _
    have hT0 : 0 ≤ T₀ ^ 2 := sq_nonneg T₀
    have hpos : 0 ≤ ((1 + q) ^ 2)⁻¹ := by positivity
    nlinarith
  · have hqgt : 1 < q := lt_of_not_ge hq1
    have hqpos : 0 < q := lt_trans zero_lt_one hqgt
    have h2 := hB.2.2 hqpos
    have hden : (1 + q) ^ 2 ≤ 4 * q ^ 2 := by nlinarith
    have h4 : (q ^ 2)⁻¹ ≤ 4 * ((1 + q) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (1 + q) ^ 2)]
      have hmul : (q ^ 2)⁻¹ * (1 + q) ^ 2 ≤ (q ^ 2)⁻¹ * (4 * q ^ 2) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      have hsimp : (q ^ 2)⁻¹ * (4 * q ^ 2) = 4 := by field_simp [(pow_pos hqpos 2).ne']
      linarith
    have hsplit : (D * q)⁻¹ ^ 2 = (D ^ 2)⁻¹ * (q ^ 2)⁻¹ := by
      rw [inv_pow, mul_pow, mul_inv]
    have hmax : (D ^ 2)⁻¹ ≤ max (T₀ ^ 2) (D ^ 2)⁻¹ := le_max_right _ _
    have hStep1 : (D ^ 2)⁻¹ * (q ^ 2)⁻¹ ≤ (D ^ 2)⁻¹ * (4 * ((1 + q) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have hStep2 : (D ^ 2)⁻¹ * (4 * ((1 + q) ^ 2)⁻¹) ≤
        max (T₀ ^ 2) (D ^ 2)⁻¹ * (4 * ((1 + q) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_right hmax (by positivity)
    linarith

private lemma continuousOn_transientExcessKernel
    (D ν t s : ℝ) (hD : 0 < D) (hν : 0 < ν) (_ht : 0 ≤ t) (hs : 0 ≤ s) :
    ContinuousOn (fun q : ℝ => transientExcessKernel D ν q t s) (Ici 0) := by
  intro q₀ _
  unfold transientExcessKernel
  have hinner_cont : ∀ r ∈ Icc (0 : ℝ) t,
      ContinuousWithinAt (fun q : ℝ => ∫ r' in Icc (0 : ℝ) s,
        Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))) (Ici 0) q₀ := by
    intro r hr
    refine continuousWithinAt_of_dominated
      (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
    · exact Filter.Eventually.of_forall fun q => (Continuous.aestronglyMeasurable (by fun_prop))
    · refine eventually_nhdsWithin_of_forall fun q hq => ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r' hr'
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_one_iff.mpr
      have hq0 : 0 ≤ q := hq
      have h1 : 0 ≤ D * q * (r + r') := mul_nonneg (by positivity) (by linarith [hr.1, hr'.1])
      have h2 : 0 ≤ ν * q * |(t - r) - (s - r')| := by positivity
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r' _
      exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt
  refine continuousWithinAt_of_dominated
    (bound := fun _ : ℝ => s) ?_ ?_ (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
  · refine Filter.Eventually.of_forall fun q => ?_
    have hcont_p : Continuous (fun p : ℝ × ℝ =>
        Real.exp (-(D * q * (p.1 + p.2) + ν * q * |(t - p.1) - (s - p.2)|))) := by fun_prop
    exact hcont_p.aestronglyMeasurable.integral_prod_right'
  · refine eventually_nhdsWithin_of_forall fun q hq => ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun r' _ => (Real.exp_pos _).le)]
    calc ∫ r' in Icc (0 : ℝ) s,
            Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))
        ≤ ∫ _ in Icc (0 : ℝ) s, (1 : ℝ) := by
          refine setIntegral_mono_on (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun r' hr' => ?_
          apply Real.exp_le_one_iff.mpr
          have hq0 : 0 ≤ q := hq
          have h1 : 0 ≤ D * q * (r + r') := mul_nonneg (by positivity) (by linarith [hr.1, hr'.1])
          have h2 : 0 ≤ ν * q * |(t - r) - (s - r')| := by positivity
          linarith
      _ = s := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hs, sub_zero, mul_one]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hinner_cont r hr

private lemma integrable_transientExcessSpectrum
    (D ν : ℝ) (g : Vec3) (t s : ℝ) (hD : 0 < D) (hν : 0 < ν) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g t s) := by
  have hmeas : AEStronglyMeasurable (fun k : Vec3 => transientExcessSpectrum D ν k g t s) volume := by
    unfold transientExcessSpectrum
    have hnorm : Measurable (fun k : Vec3 => normSq3 k) := by
      unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
    have hdot : Measurable (fun k : Vec3 => dot3 k g) := by
      unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
    have hproj : Measurable (fun k : Vec3 => transverseProj k g) := by
      rw [measurable_pi_iff]; intro i; unfold transverseProj
      exact measurable_const.sub ((hdot.div hnorm).mul (measurable_pi_apply i))
    have h1 : Measurable (fun k : Vec3 => normSq3 (transverseProj k g)) := hnorm.comp hproj
    have hK_cont : Continuous (fun k : Vec3 => transientExcessKernel D ν (normSq3 k) t s) := by
      have hnorm_c : Continuous (fun k : Vec3 => normSq3 k) := by
        unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
      exact (continuousOn_transientExcessKernel D ν t s hD hν ht hs).comp_continuous
        hnorm_c normSq3_nonneg
    exact (h1.mul hK_cont.measurable).aestronglyMeasurable
  set C : ℝ := normSq3 g * (4 * max ((max t s) ^ 2) (D ^ 2)⁻¹) * (1 / 9 : ℝ)
  refine (integrable_amgm_majorant3D.const_mul C).mono' hmeas (Filter.Eventually.of_forall fun k => ?_)
  have hK := transientExcessKernel_nonneg_and_two_bounds D ν (normSq3 k) t s hD hν (normSq3_nonneg k) ht hs
  have hKam := transientExcessKernel_amgm_bound D ν (normSq3 k) t s hD hν (normSq3_nonneg k) ht hs
  have hP : normSq3 (transverseProj k g) ≤ normSq3 g := by
    by_cases hk : normSq3 k = 0
    · have : transverseProj k g = g := by ext i; simp [transverseProj, hk]
      rw [this]
    · have h1 := normSq3_transverseProj (g := g) hk
      have hsq : 0 ≤ (dot3 k g) ^ 2 / normSq3 k := div_nonneg (sq_nonneg _) (normSq3_pos_of_ne_zero hk).le
      linarith
  have hnonneg : 0 ≤ transientExcessSpectrum D ν k g t s := mul_nonneg (normSq3_nonneg _) hK.1
  rw [Real.norm_of_nonneg hnonneg]
  unfold transientExcessSpectrum
  have hamgm := inv_one_add_normSq3_sq_le k
  have hmul1 : normSq3 (transverseProj k g) * transientExcessKernel D ν (normSq3 k) t s ≤
      normSq3 g * ((4 * max ((max t s) ^ 2) (D ^ 2)⁻¹) * ((1 + normSq3 k) ^ 2)⁻¹) :=
    mul_le_mul hP hKam hK.1 (normSq3_nonneg g)
  have hC0 : 0 ≤ normSq3 g * (4 * max ((max t s) ^ 2) (D ^ 2)⁻¹) := by
    have : 0 ≤ normSq3 g := normSq3_nonneg g
    have : 0 ≤ max ((max t s) ^ 2) (D ^ 2)⁻¹ := le_trans (sq_nonneg _) (le_max_left _ _)
    positivity
  have hmul2 := mul_le_mul_of_nonneg_left hamgm hC0
  dsimp only [C]
  linarith

private lemma transientExcessKernel_parabolic_scale_two
    (D ν q A t s : ℝ) (hA : 0 < A) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    transientExcessKernel D ν (q / A) (A * t) (A * s) =
      A ^ 2 * transientExcessKernel D ν q t s := by
  unfold transientExcessKernel
  have hscale_inner : ∀ r : ℝ,
      ∫ r' in Icc (0 : ℝ) (A * s),
        Real.exp (-(D * (q / A) * (r + r') + ν * (q / A) * |(A * t - r) - (A * s - r')|)) =
      A * ∫ u' in Icc (0 : ℝ) s,
        Real.exp (-(D * q * (r / A + u') + ν * q * |(t - r / A) - (s - u')|)) := by
    intro r
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (mul_nonneg hA.le hs),
      ← intervalIntegral.integral_of_le hs]
    have hch := intervalIntegral.integral_comp_mul_left
      (f := fun r' => Real.exp (-(D * (q / A) * (r + r') +
        ν * (q / A) * |(A * t - r) - (A * s - r')|)))
      (a := (0 : ℝ)) (b := s) (c := A) hA.ne'
    simp only [mul_zero, smul_eq_mul] at hch
    rw [show ∫ u' in (0 : ℝ)..s,
          Real.exp (-(D * q * (r / A + u') + ν * q * |(t - r / A) - (s - u')|)) =
        ∫ u' in (0 : ℝ)..s,
          Real.exp (-(D * (q / A) * (r + A * u') +
            ν * (q / A) * |(A * t - r) - (A * s - A * u')|)) from by
      refine intervalIntegral.integral_congr fun u' _ => ?_
      congr 2
      have h1 : D * (q / A) * (r + A * u') = D * q * (r / A + u') := by field_simp [hA.ne']
      have h2 : |(A * t - r) - (A * s - A * u')| = A * |(t - r / A) - (s - u')| := by
        rw [show (A * t - r) - (A * s - A * u') = A * ((t - r / A) - (s - u')) by field_simp [hA.ne'],
          abs_mul, abs_of_pos hA]
      rw [h1, h2]; field_simp [hA.ne']]
    rw [hch]
    field_simp [hA.ne']
  simp_rw [hscale_inner, integral_const_mul]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (mul_nonneg hA.le ht),
    ← intervalIntegral.integral_of_le ht]
  have hch2 := intervalIntegral.integral_comp_mul_left
    (f := fun r => ∫ u' in Icc (0 : ℝ) s,
      Real.exp (-(D * q * (r / A + u') + ν * q * |(t - r / A) - (s - u')|)))
    (a := (0 : ℝ)) (b := t) (c := A) hA.ne'
  simp only [mul_zero, smul_eq_mul] at hch2
  have hsimp : (fun u : ℝ => ∫ u' in Icc (0 : ℝ) s,
      Real.exp (-(D * q * (A * u / A + u') + ν * q * |(t - A * u / A) - (s - u')|))) =
      fun u => ∫ u' in Icc (0 : ℝ) s,
        Real.exp (-(D * q * (u + u') + ν * q * |(t - u) - (s - u')|)) := by
    ext u; simp [mul_div_cancel_left₀ u hA.ne']
  rw [hsimp] at hch2
  rw [hch2]; field_simp [hA.ne']

private lemma transientExcessKernel_symm (D ν q t s : ℝ) :
    transientExcessKernel D ν q t s = transientExcessKernel D ν q s t := by
  unfold transientExcessKernel
  let f : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-(D * q * (p.1 + p.2) + ν * q * |(t - p.1) - (s - p.2)|))
  have hf_int : Integrable (Function.uncurry fun r r' => f (r, r'))
      ((volume.restrict (Icc 0 t)).prod (volume.restrict (Icc 0 s))) := by
    rw [Measure.prod_restrict]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [integral_integral_swap hf_int]
  congr 1; ext r'; congr 1; ext r
  dsimp [f]; rw [add_comm r r', abs_sub_comm]

private lemma bulkTwoTimeCov_symm (D ν : ℝ) (g : Vec3) (t s : ℝ) :
    bulkTwoTimeCov D ν g t s = bulkTwoTimeCov D ν g s t := by
  unfold bulkTwoTimeCov integral3D transientExcessSpectrum
  simp_rw [transientExcessKernel_symm]

private lemma bulkTwoTimeCov_diag (D ν : ℝ) (g : Vec3) (t : ℝ) (ht : 0 ≤ t) :
    bulkTwoTimeCov D ν g t t = bulkVarianceConstant D ν g * Real.sqrt t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · unfold bulkTwoTimeCov integral3D transientExcessSpectrum transientExcessKernel
    simp
  · have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hst_ne : Real.sqrt t ≠ 0 := hst.ne'
    have hch := Measure.integral_comp_smul (volume : Measure Vec3)
      (fun k : Vec3 => transientExcessSpectrum D ν k g t t) (Real.sqrt t)⁻¹
    simp only [Module.finrank_fin_fun, smul_eq_mul, inv_pow, inv_inv,
      abs_of_pos (pow_pos hst 3)] at hch
    have hspec : ∀ ξ : Vec3,
        transientExcessSpectrum D ν ((Real.sqrt t)⁻¹ • ξ) g t t =
          t ^ 2 * transientExcessSpectrum D ν ξ g 1 1 := by
      intro ξ; unfold transientExcessSpectrum
      have hq : normSq3 ((Real.sqrt t)⁻¹ • ξ) = normSq3 ξ / t := by
        simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht_pos.le
        field_simp [hst_ne, ht_pos.ne']; nlinarith [hsq]
      have hP : transverseProj ((Real.sqrt t)⁻¹ • ξ) g = transverseProj ξ g := by
        ext i; unfold transverseProj
        simp only [dot3, normSq3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        by_cases hξ : ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2 = 0
        · have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
          have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
          have h2 : ξ 2 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
          fin_cases i <;> simp [h0, h1, h2]
        · field_simp [hst_ne, hξ]
      rw [hP, hq, transientExcessKernel_parabolic_scale D ν (normSq3 ξ) t ht_pos]; ring
    simp_rw [hspec, integral_const_mul] at hch
    unfold bulkTwoTimeCov bulkVarianceConstant integral3D
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    have hpow : (Real.sqrt t) ^ 3 = t * Real.sqrt t := by rw [pow_succ, hsq]
    rw [hpow] at hch
    have hIntEq : ∫ x : Vec3, transientExcessSpectrum D ν x g t t =
        Real.sqrt t * ∫ ξ : Vec3, transientExcessSpectrum D ν ξ g 1 1 := by
      have hmul := congr_arg (fun z => (t * Real.sqrt t)⁻¹ * z) hch
      have h1' : (t * Real.sqrt t)⁻¹ * t ^ 2 = Real.sqrt t := by
        calc (t * Real.sqrt t)⁻¹ * t ^ 2 = t / Real.sqrt t := by field_simp [ht_pos.ne', hst_ne]
          _ = (Real.sqrt t) ^ 2 / Real.sqrt t := by rw [hsq]
          _ = Real.sqrt t := by field_simp [hst_ne]
      have h1 : (t * Real.sqrt t)⁻¹ * (t ^ 2 * ∫ ξ : Vec3, transientExcessSpectrum D ν ξ g 1 1) =
          Real.sqrt t * ∫ ξ : Vec3, transientExcessSpectrum D ν ξ g 1 1 := by
        rw [← mul_assoc, h1']
      have h2 : (t * Real.sqrt t)⁻¹ * (t * Real.sqrt t * ∫ x : Vec3, transientExcessSpectrum D ν x g t t) =
          ∫ x : Vec3, transientExcessSpectrum D ν x g t t := by field_simp [ht_pos.ne', hst_ne]
      linarith
    rw [hIntEq]; ring

private lemma integral3D_exp_neg_c_normSq3_bs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Vec3 => Real.exp (-(c * normSq3 x))) volume ∧
    (∫ x : Vec3, Real.exp (-(c * normSq3 x))) = (Real.pi / c) ^ ((3 : ℝ) / 2) := by
  have hEq : (fun x : Vec3 => Real.exp (-(c * normSq3 x))) =
      fun x : Vec3 => ∏ i : Fin 3, Real.exp (-(c * (x i) ^ 2)) := by
    funext x
    have hns : normSq3 x = ∑ i : Fin 3, (x i) ^ 2 := by
      simp only [normSq3, dot3]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hns, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have h1D_int : Integrable (fun u : ℝ => Real.exp (-(c * u ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hc
  have h1D_val : (∫ u : ℝ, Real.exp (-(c * u ^ 2))) = Real.sqrt (Real.pi / c) := by
    simpa [neg_mul] using integral_gaussian c
  rw [hEq]
  refine ⟨Integrable.fintype_prod (f := fun (_ : Fin 3) (u : ℝ) => Real.exp (-(c * u ^ 2)))
    (fun _ => h1D_int), ?_⟩
  have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
  rw [hVol, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : Fin 3) (u : ℝ) => Real.exp (-(c * u ^ 2)))]
  simp only [h1D_val, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.pi / c) ^ _) 3,
    ← Real.rpow_mul (by positivity)]
  congr 1; norm_num

private lemma bulkTwoTimeCov_small_time_bound
    (D ν : ℝ) (g : Vec3) (t s : ℝ)
    (hD : 0 < D) (hν : 0 < ν) (ht : 0 ≤ t) (hts : t < s) :
    bulkTwoTimeCov D ν g t s ≤
      normSq3 g * (4 * Real.pi * min D ν * (s - t)) ^ (-((3 : ℝ) / 2)) * (t * s) := by
  set m : ℝ := min D ν
  have hm_pos : 0 < m := lt_min hD hν
  have hs_pos : 0 < s := lt_of_le_of_lt ht hts
  have hst_pos : 0 < s - t := sub_pos.mpr hts
  have hKerLe : ∀ q : ℝ, 0 ≤ q →
      transientExcessKernel D ν q t s ≤ t * s * Real.exp (-(m * (s - t) * q)) := by
    intro q hq
    have hExpPt : ∀ r ∈ Icc (0 : ℝ) t, ∀ r' ∈ Icc (0 : ℝ) s,
        Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|)) ≤
          Real.exp (-(m * (s - t) * q)) := by
      intro r hr r' hr'
      apply Real.exp_le_exp.mpr
      have htri : (s - t) ≤ r + r' + |(t - r) - (s - r')| := by
        have h1 : (s - t) + (r - r') ≤ |(s - t) + (r - r')| := le_abs_self _
        have h2 : |(t - r) - (s - r')| = |(s - t) + (r - r')| := by
          rw [show (t - r) - (s - r') = -((s - t) + (r - r')) by ring, abs_neg]
        linarith [hr.1, hr'.1]
      have h1 : m * (r + r') ≤ D * (r + r') :=
        mul_le_mul_of_nonneg_right (min_le_left D ν) (by linarith [hr.1, hr'.1])
      have h2 : m * |(t - r) - (s - r')| ≤ ν * |(t - r) - (s - r')| :=
        mul_le_mul_of_nonneg_right (min_le_right D ν) (abs_nonneg _)
      have h3 : m * (s - t) ≤ D * (r + r') + ν * |(t - r) - (s - r')| := by nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 hq
      linarith
    have hInLe : ∀ r ∈ Icc (0 : ℝ) t,
        (∫ r' in Icc (0 : ℝ) s,
          Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))) ≤
        s * Real.exp (-(m * (s - t) * q)) := by
      intro r hr
      calc ∫ r' in Icc (0 : ℝ) s,
              Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))
          ≤ ∫ _ in Icc (0 : ℝ) s, Real.exp (-(m * (s - t) * q)) :=
            setIntegral_mono_on (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc (hExpPt r hr)
        _ = s * Real.exp (-(m * (s - t) * q)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hs_pos.le, sub_zero]
    have hInInt : IntegrableOn (fun r : ℝ =>
        ∫ r' in Icc (0 : ℝ) s,
          Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))) (Icc 0 t) := by
      have hcont : Continuous (fun p : ℝ × ℝ =>
          Real.exp (-(D * q * (p.1 + p.2) + ν * q * |(t - p.1) - (s - p.2)|))) := by fun_prop
      refine (integrableOn_const (C := s * Real.exp (-(m * (s - t) * q)))
        (hs := measure_Icc_lt_top.ne)).mono' hcont.aestronglyMeasurable.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun r' _ => (Real.exp_pos _).le)]
      exact hInLe r hr
    unfold transientExcessKernel
    calc ∫ r in Icc (0 : ℝ) t, ∫ r' in Icc (0 : ℝ) s,
            Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))
        ≤ ∫ _ in Icc (0 : ℝ) t, s * Real.exp (-(m * (s - t) * q)) :=
          setIntegral_mono_on hInInt (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc hInLe
      _ = t * s * Real.exp (-(m * (s - t) * q)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht, sub_zero]; ring
  have hGauss := integral3D_exp_neg_c_normSq3_bs (c := m * (s - t)) (mul_pos hm_pos hst_pos)
  have hIntSpec := integrable_transientExcessSpectrum D ν g t s hD hν ht hs_pos.le
  have hPtSpec : ∀ k : Vec3, transientExcessSpectrum D ν k g t s ≤
      (normSq3 g * (t * s)) * Real.exp (-(m * (s - t) * normSq3 k)) := by
    intro k
    unfold transientExcessSpectrum
    have hP : normSq3 (transverseProj k g) ≤ normSq3 g := by
      by_cases hk : normSq3 k = 0
      · have : transverseProj k g = g := by ext i; simp [transverseProj, hk]
        rw [this]
      · have h1 := normSq3_transverseProj (g := g) hk
        have hsq : 0 ≤ (dot3 k g) ^ 2 / normSq3 k := div_nonneg (sq_nonneg _) (normSq3_pos_of_ne_zero hk).le
        linarith
    have hK := hKerLe (normSq3 k) (normSq3_nonneg k)
    have hKnn := (transientExcessKernel_nonneg_and_two_bounds D ν (normSq3 k) t s hD hν
      (normSq3_nonneg k) ht hs_pos.le).1
    calc normSq3 (transverseProj k g) * transientExcessKernel D ν (normSq3 k) t s
        ≤ normSq3 g * (t * s * Real.exp (-(m * (s - t) * normSq3 k))) :=
          mul_le_mul hP hK hKnn (normSq3_nonneg g)
      _ = (normSq3 g * (t * s)) * Real.exp (-(m * (s - t) * normSq3 k)) := by ring
  unfold bulkTwoTimeCov integral3D
  have hIntMono := integral_mono hIntSpec (hGauss.1.const_mul (normSq3 g * (t * s))) hPtSpec
  rw [integral_const_mul, hGauss.2] at hIntMono
  have hConst : (2 * Real.pi) ^ (-(3 : ℝ)) * (Real.pi / (m * (s - t))) ^ ((3 : ℝ) / 2) =
      (4 * Real.pi * m * (s - t)) ^ (-((3 : ℝ) / 2)) := by
    have h1 : (2 * Real.pi) ^ (-(3 : ℝ)) = ((4 * Real.pi ^ 2) ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg (by positivity),
        show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
        ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    rw [h1, Real.div_rpow Real.pi_pos.le (mul_pos hm_pos hst_pos).le,
      Real.rpow_neg (by positivity),
      show 4 * Real.pi * m * (s - t) = (4 * Real.pi) * (m * (s - t)) by ring,
      Real.mul_rpow (by positivity) (mul_pos hm_pos hst_pos).le,
      show 4 * Real.pi ^ 2 = (4 * Real.pi) * Real.pi by ring,
      Real.mul_rpow (by positivity) Real.pi_pos.le]
    have hpi : (Real.pi ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have h4pi : ((4 * Real.pi) ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hms : ((m * (s - t)) ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos (mul_pos hm_pos hst_pos) _).ne'
    field_simp [hpi, h4pi, hms]
  have hMul := mul_le_mul_of_nonneg_left hIntMono (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(3 : ℝ)))
  calc (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, transientExcessSpectrum D ν k g t s
      ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * (normSq3 g * (t * s) * (Real.pi / (m * (s - t))) ^ ((3 : ℝ) / 2)) := hMul
    _ = normSq3 g * ((2 * Real.pi) ^ (-(3 : ℝ)) * (Real.pi / (m * (s - t))) ^ ((3 : ℝ) / 2)) * (t * s) := by ring
    _ = normSq3 g * (4 * Real.pi * m * (s - t)) ^ (-((3 : ℝ) / 2)) * (t * s) := by rw [hConst]

/-- Corollary 7.2, the covariance `C(t, s)` of the limit process (`bulkTwoTimeCov`), for `g ≠ 0` and `t, s ≥ 0`.
1. The density `S^{ex}_{t,s}(k)` of (7.1) is integrable, and `C` is symmetric and nonnegative.
2. `C(t, t) = C_g √t`.
3. The excess covariance of two tests at the times `A t`, `A s`, divided by `√A`, converges to `ρ(0) C(t, s)` as `A → ∞`.
   Here `ρ` stands for `Re (φ̂ conj ψ̂)` and is bounded, measurable and continuous at `0`.
4. `C(t, s) ≤ |g|² (4π min(D, ν) (s - t))^{-3/2} t s` for `t < s`, and `C(t, 1) / √t → 0` as `t ↓ 0`.
5. `C(t, 1) < (1/2) C_g √t` for some `t` in `(0, 1/2)`. So the limit process has not the covariance of `Z t^{1/4}` with one
   Gaussian variable `Z`, nor that of a fractional Brownian motion with `H = 1/4`. -/
theorem bulk_two_time_parabolic_covariance_scaling_proof
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) :
    (∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g t s) volume ∧
      bulkTwoTimeCov D ν g t s = bulkTwoTimeCov D ν g s t ∧
      0 ≤ bulkTwoTimeCov D ν g t s) ∧
    (∀ t : ℝ, 0 ≤ t →
      bulkTwoTimeCov D ν g t t = bulkVarianceConstant D ν g * Real.sqrt t) ∧
    (∀ (t s : ℝ) (phiPsiHatRe : Vec3 → ℝ), 0 ≤ t → 0 ≤ s →
      Measurable phiPsiHatRe →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ k : Vec3, |phiPsiHatRe k| ≤ M) →
      ContinuousAt phiPsiHatRe 0 →
      Tendsto (fun A : ℝ => A ^ (-((1 : ℝ) / 2)) * excessCrossCovFourier D ν g phiPsiHatRe (A * t) (A * s))
        atTop (nhds (phiPsiHatRe 0 * bulkTwoTimeCov D ν g t s))) ∧
    (∀ t s : ℝ, 0 ≤ t → t < s →
      bulkTwoTimeCov D ν g t s ≤
        normSq3 g * (4 * Real.pi * min D ν * (s - t)) ^ (-((3 : ℝ) / 2)) * (t * s)) ∧
    Tendsto (fun t : ℝ => bulkTwoTimeCov D ν g t 1 / Real.sqrt t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    (∃ t ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ),
      bulkTwoTimeCov D ν g t 1 < (1 / 2 : ℝ) * bulkVarianceConstant D ν g * Real.sqrt t) := by
  have hCg_pos : 0 < bulkVarianceConstant D ν g :=
    (bulk_variance_constant_pos_and_finite_proof D ν g hD hν hg).2
  have hNonnegCov : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → 0 ≤ bulkTwoTimeCov D ν g t s := fun t s ht hs => by
    unfold bulkTwoTimeCov integral3D
    refine mul_nonneg (by positivity) (integral_nonneg fun k => ?_)
    exact mul_nonneg (normSq3_nonneg _)
      (transientExcessKernel_nonneg_and_two_bounds D ν (normSq3 k) t s hD hν (normSq3_nonneg k) ht hs).1
  have hSmallLim : Tendsto (fun t : ℝ => bulkTwoTimeCov D ν g t 1 / Real.sqrt t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    set C₀ : ℝ := normSq3 g * (2 * Real.pi * min D ν) ^ (-((3 : ℝ) / 2))
    have hC₀ : 0 ≤ C₀ := mul_nonneg (normSq3_nonneg g) (by positivity)
    have hUpLim : Tendsto (fun t : ℝ => C₀ * Real.sqrt t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 := ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).continuousWithinAt
        (s := Set.Ioi 0)).tendsto.const_mul C₀
      simpa [Real.sqrt_zero, mul_zero] using h1
    refine squeeze_zero' ?_ ?_ hUpLim
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_nonneg (hNonnegCov t 1 (le_of_lt ht) zero_le_one) (Real.sqrt_nonneg t)
    · have hIio : Set.Iio (1 / 2 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [self_mem_nhdsWithin, hIio] with t ht ht12
      have ht_pos : 0 < t := ht
      have ht_lt : t < 1 / 2 := ht12
      have hB := bulkTwoTimeCov_small_time_bound D ν g t 1 hD hν (le_of_lt ht_pos) (by linarith)
      have h1mt : (1 / 2 : ℝ) ≤ 1 - t := by linarith
      have hm_pos : 0 < min D ν := lt_min hD hν
      have hpow : (4 * Real.pi * min D ν * (1 - t)) ^ (-((3 : ℝ) / 2)) ≤
          (2 * Real.pi * min D ν) ^ (-((3 : ℝ) / 2)) := by
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
        have h4m : 0 < 4 * Real.pi * min D ν := by positivity
        nlinarith
      have h1 : bulkTwoTimeCov D ν g t 1 ≤ C₀ * t := by
        have hmul := mul_le_mul_of_nonneg_left hpow (normSq3_nonneg g)
        have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt ht)
        dsimp only [C₀]
        linarith [show t * (1 : ℝ) = t by ring]
      have hdiv := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg t)
      have htsqrt : t / Real.sqrt t = Real.sqrt t := by
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht)
        field_simp [(Real.sqrt_pos.mpr ht).ne']; linarith
      rw [mul_div_assoc, htsqrt] at hdiv
      exact hdiv
  refine ⟨fun t s ht hs => ⟨integrable_transientExcessSpectrum D ν g t s hD hν ht hs,
      bulkTwoTimeCov_symm D ν g t s, hNonnegCov t s ht hs⟩,
    fun t ht => bulkTwoTimeCov_diag D ν g t ht, ?_,
    fun t s ht hts => bulkTwoTimeCov_small_time_bound D ν g t s hD hν ht hts,
    hSmallLim, ?_⟩
  · -- Scaling limit for two tests
    intro t s phiPsiHatRe ht hs hMeas hBound hCont
    obtain ⟨M, _hM, hPhiLe⟩ := hBound
    have hIntSpec := integrable_transientExcessSpectrum D ν g t s hD hν ht hs
    have hident : ∀ A : ℝ, 0 < A →
        A ^ (-((1 : ℝ) / 2)) * excessCrossCovFourier D ν g phiPsiHatRe (A * t) (A * s) =
          (2 * Real.pi) ^ (-(3 : ℝ)) *
            ∫ ξ : Vec3, phiPsiHatRe ((Real.sqrt A)⁻¹ • ξ) * transientExcessSpectrum D ν ξ g t s := by
      intro A hA
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
      have hsA_ne : Real.sqrt A ≠ 0 := hsA.ne'
      have hch := Measure.integral_comp_smul (volume : Measure Vec3)
        (fun k : Vec3 => phiPsiHatRe k * transientExcessSpectrum D ν k g (A * t) (A * s))
        (Real.sqrt A)⁻¹
      simp only [Module.finrank_fin_fun, smul_eq_mul, inv_pow, inv_inv,
        abs_of_pos (pow_pos hsA 3)] at hch
      have hspec : ∀ ξ : Vec3,
          transientExcessSpectrum D ν ((Real.sqrt A)⁻¹ • ξ) g (A * t) (A * s) =
            A ^ 2 * transientExcessSpectrum D ν ξ g t s := by
        intro ξ; unfold transientExcessSpectrum
        have hq : normSq3 ((Real.sqrt A)⁻¹ • ξ) = normSq3 ξ / A := by
          simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
          have hsq : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA.le
          field_simp [hsA_ne, hA.ne']; nlinarith [hsq]
        have hP : transverseProj ((Real.sqrt A)⁻¹ • ξ) g = transverseProj ξ g := by
          ext i; unfold transverseProj
          simp only [dot3, normSq3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
          by_cases hξ : ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2 = 0
          · have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
            have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
            have h2 : ξ 2 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
            fin_cases i <;> simp [h0, h1, h2]
          · field_simp [hsA_ne, hξ]
        rw [hP, hq, transientExcessKernel_parabolic_scale_two D ν (normSq3 ξ) A t s hA ht hs]; ring
      have hrew : (∫ ξ : Vec3, phiPsiHatRe ((Real.sqrt A)⁻¹ • ξ) *
            transientExcessSpectrum D ν ((Real.sqrt A)⁻¹ • ξ) g (A * t) (A * s)) =
          A ^ 2 * ∫ ξ : Vec3, phiPsiHatRe ((Real.sqrt A)⁻¹ • ξ) *
            transientExcessSpectrum D ν ξ g t s := by
        have : (fun ξ : Vec3 => phiPsiHatRe ((Real.sqrt A)⁻¹ • ξ) *
            transientExcessSpectrum D ν ((Real.sqrt A)⁻¹ • ξ) g (A * t) (A * s)) =
            fun ξ => A ^ 2 * (phiPsiHatRe ((Real.sqrt A)⁻¹ • ξ) *
              transientExcessSpectrum D ν ξ g t s) := by
          ext ξ; rw [hspec ξ]; ring
        rw [this, integral_const_mul]
      rw [hrew] at hch
      unfold excessCrossCovFourier integral3D
      have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
      have hpow : (Real.sqrt A) ^ 3 = A * Real.sqrt A := by rw [pow_succ, hsq]
      rw [hpow] at hch
      have hIntEq : ∫ k : Vec3, phiPsiHatRe k * transientExcessSpectrum D ν k g (A * t) (A * s) =
          Real.sqrt A * ∫ ξ : Vec3, phiPsiHatRe ((Real.sqrt A)⁻¹ • ξ) *
            transientExcessSpectrum D ν ξ g t s := by
        have hmul := congr_arg (fun z => (A * Real.sqrt A)⁻¹ * z) hch
        have h1' : (A * Real.sqrt A)⁻¹ * A ^ 2 = Real.sqrt A := by
          calc (A * Real.sqrt A)⁻¹ * A ^ 2 = A / Real.sqrt A := by field_simp [hA.ne', hsA_ne]
            _ = (Real.sqrt A) ^ 2 / Real.sqrt A := by rw [hsq]
            _ = Real.sqrt A := by field_simp [hsA_ne]
        have h1 : (A * Real.sqrt A)⁻¹ * (A ^ 2 * ∫ ξ : Vec3, phiPsiHatRe ((Real.sqrt A)⁻¹ • ξ) *
            transientExcessSpectrum D ν ξ g t s) =
            Real.sqrt A * ∫ ξ : Vec3, phiPsiHatRe ((Real.sqrt A)⁻¹ • ξ) *
              transientExcessSpectrum D ν ξ g t s := by rw [← mul_assoc, h1']
        have h2 : (A * Real.sqrt A)⁻¹ * (A * Real.sqrt A * ∫ k : Vec3, phiPsiHatRe k *
            transientExcessSpectrum D ν k g (A * t) (A * s)) =
            ∫ k : Vec3, phiPsiHatRe k * transientExcessSpectrum D ν k g (A * t) (A * s) := by
          field_simp [hA.ne', hsA_ne]
        linarith
      rw [hIntEq, Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow]
      field_simp [hsA_ne]
    have hdct : Tendsto (fun A : ℝ =>
        ∫ ξ : Vec3, phiPsiHatRe ((Real.sqrt A)⁻¹ • ξ) * transientExcessSpectrum D ν ξ g t s)
        atTop (𝓝 (∫ ξ : Vec3, phiPsiHatRe 0 * transientExcessSpectrum D ν ξ g t s)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun ξ : Vec3 => M * transientExcessSpectrum D ν ξ g t s) ?_ ?_
        (hIntSpec.const_mul M) ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with A _
        have hcomp_meas : Measurable (fun ξ : Vec3 => phiPsiHatRe ((Real.sqrt A)⁻¹ • ξ)) :=
          hMeas.comp (continuous_const_smul (Real.sqrt A)⁻¹).measurable
        exact hcomp_meas.aestronglyMeasurable.mul hIntSpec.aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with A _
        refine Filter.Eventually.of_forall fun ξ => ?_
        have hS_nn : 0 ≤ transientExcessSpectrum D ν ξ g t s :=
          mul_nonneg (normSq3_nonneg _)
            (transientExcessKernel_nonneg_and_two_bounds D ν (normSq3 ξ) t s hD hν
              (normSq3_nonneg ξ) ht hs).1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hS_nn]
        exact mul_le_mul_of_nonneg_right (hPhiLe _) hS_nn
      · refine Filter.Eventually.of_forall fun ξ => ?_
        have hinv0 : Tendsto (fun A : ℝ => (Real.sqrt A)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop_real
        have hsmul0 : Tendsto (fun A : ℝ => (Real.sqrt A)⁻¹ • ξ) atTop (𝓝 (0 : Vec3)) := by
          simpa using hinv0.smul_const ξ
        exact (hCont.tendsto.comp hsmul0).mul_const _
    have hscaled := hdct.const_mul ((2 * Real.pi) ^ (-(3 : ℝ)))
    rw [integral_const_mul] at hscaled
    have htarget : (2 * Real.pi) ^ (-(3 : ℝ)) *
        (phiPsiHatRe 0 * ∫ ξ : Vec3, transientExcessSpectrum D ν ξ g t s) =
        phiPsiHatRe 0 * bulkTwoTimeCov D ν g t s := by
      unfold bulkTwoTimeCov integral3D; ring
    rw [htarget] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    exact (hident A hA).symm
  · -- A small time that excludes the covariances of `Z t^{1/4}` and of fractional Brownian motion with `H = 1/4`
    have hEv1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        bulkTwoTimeCov D ν g t 1 / Real.sqrt t < (1 / 2 : ℝ) * bulkVarianceConstant D ν g :=
      hSmallLim.eventually (Iio_mem_nhds (by linarith))
    have hEv2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht1 ht2
      exact ⟨ht1, ht2⟩
    have hNe : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨t, ht_lt, ht_mem⟩ := (hEv1.and hEv2).exists
    refine ⟨t, ht_mem, ?_⟩
    have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_mem.1
    exact (div_lt_iff₀ hsq).mp ht_lt

end HardSphereFluctuations.Proofs
