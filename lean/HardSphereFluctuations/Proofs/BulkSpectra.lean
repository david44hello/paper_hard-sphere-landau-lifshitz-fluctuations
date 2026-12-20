-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.PaperInterfaces
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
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

private lemma spaceTime_eq_dynamic (B : BulkSystem) (g' k : Vec3) (ω : ℝ) (hk : normSq3 k ≠ 0) :
    B.spaceTimeDensity g' k ω = dynamicExcessSpectrum B.D B.ν k g' ω := by
  obtain ⟨hVel, hHeat, hProd⟩ := B.spaceTimeMultiplierRep g' k ω hk
  rw [hProd, hVel, hHeat]
  unfold dynamicExcessSpectrum
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem bulk_main_transient_proof (B : BulkSystem) :
    (∀ L : List B.Test, B.TransientPathConvergence L) ∧
    (∀ k : Vec3, normSq3 k ≠ 0 → ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      B.transientDensity k t s = transientExcessSpectrum B.D B.ν k B.g t s) ∧
    (∀ k : Vec3, ∀ c t s : ℝ, normSq3 k ≠ 0 → 0 ≤ t → 0 ≤ s →
      B.g = smul3 c k → B.transientDensity k t s = 0) := by
  have hDens : ∀ k : Vec3, normSq3 k ≠ 0 → ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      B.transientDensity k t s = transientExcessSpectrum B.D B.ν k B.g t s := by
    intro k hk t s ht hs
    rw [B.transientFromVelAndHeat k hk t s ht hs]
    unfold transientExcessSpectrum transientExcessKernel
    have hrew : ∀ r r' : ℝ,
        (normSq3 (transverseProj k B.g) * Real.exp (-(B.ν * normSq3 k * |(t - r) - (s - r')|))) *
          (Real.exp (-(B.D * normSq3 k * r)) * Real.exp (-(B.D * normSq3 k * r'))) =
        normSq3 (transverseProj k B.g) *
          Real.exp (-(B.D * normSq3 k * (r + r') + B.ν * normSq3 k * |(t - r) - (s - r')|)) := by
      intro r r'
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    simp_rw [hrew, integral_const_mul]
  refine ⟨fun L => B.transientFromErrAndTight L (fun φ _ => B.transientErrVanishes φ)
      (B.transientTight L), hDens, ?_⟩
  intro k c t s hk ht hs hg
  rw [hDens k hk t s ht hs, hg]
  unfold transientExcessSpectrum
  rw [normSq3_transverseProj_parallel hk c, zero_mul]

theorem bulk_main_stationary_proof (B : BulkSystem) :
    (∀ L : List B.Test, (∀ φ ∈ L, B.testIntegral φ = 0) → B.StationaryLimitMeanZero L) ∧
    (∀ k : Vec3, normSq3 k ≠ 0 →
      B.stationaryDensity B.g k = stationaryExcessSpectrum B.D B.ν k B.g) ∧
    (∀ k : Vec3, ∀ ω : ℝ, normSq3 k ≠ 0 →
      B.spaceTimeDensity B.g k ω = dynamicExcessSpectrum B.D B.ν k B.g ω) ∧
    (∀ k : Vec3, normSq3 k ≠ 0 →
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, B.spaceTimeDensity B.g k ω =
        B.stationaryDensity B.g k) ∧
    (∀ k : Vec3, normSq3 k ≠ 0 →
      B.stationaryDensity B.g (smul3 (1 / 2 : ℝ) k) =
        16 * B.stationaryDensity B.g k) := by
  have hStatLim : ∀ L : List B.Test, (∀ φ ∈ L, B.testIntegral φ = 0) →
      B.StationaryLimitMeanZero L := by
    intro L hL
    have hTrans : B.TransientPathConvergence L :=
      B.transientFromErrAndTight L (fun φ _ => B.transientErrVanishes φ) (B.transientTight L)
    have hDiag0 : B.DiagonalStationaryLimit 0 L :=
      B.diagonalLimitFromErrAndTight 0 le_rfl L hL
        (fun φ hφ Rseq tseq hR ht hRat => B.shiftedErrVanishes φ (hL φ hφ) 0 le_rfl Rseq tseq hR ht hRat)
        (B.shiftedTight L hL)
    exact B.stationaryFromTransientAndDiagonalZero L hL hTrans hDiag0
  have hStatExact : ∀ k : Vec3, normSq3 k ≠ 0 →
      B.stationaryDensity B.g k = stationaryExcessSpectrum B.D B.ν k B.g := by
    intro k hk
    rw [B.stationaryKernelRep B.g k hk,
      bulk_equal_time_double_integral_proof B.D B.ν (normSq3 k) B.hD B.hν
        (normSq3_pos_of_ne_zero hk)]
    unfold stationaryExcessSpectrum
    ring
  have hDyn : ∀ k : Vec3, ∀ ω : ℝ, normSq3 k ≠ 0 →
      B.spaceTimeDensity B.g k ω = dynamicExcessSpectrum B.D B.ν k B.g ω :=
    fun k ω hk => spaceTime_eq_dynamic B B.g k ω hk
  refine ⟨hStatLim, hStatExact, hDyn, ?_, ?_⟩
  · intro k hk
    have hfun : (fun ω : ℝ => B.spaceTimeDensity B.g k ω) =
        fun ω => dynamicExcessSpectrum B.D B.ν k B.g ω := funext fun ω => hDyn k ω hk
    rw [hfun, bulk_dynamic_to_static_integral_proof B.D B.ν k B.g B.hD B.hν hk, hStatExact k hk]
  · intro k hk
    have hkHalf : normSq3 (smul3 (1 / 2 : ℝ) k) ≠ 0 := by
      have hq : normSq3 (smul3 (1 / 2 : ℝ) k) = (1 / 4 : ℝ) * normSq3 k := by
        simp only [normSq3, dot3, smul3, Fin.sum_univ_three]; ring
      rw [hq]
      exact mul_ne_zero (by norm_num) hk
    rw [hStatExact _ hkHalf, hStatExact k hk]
    exact (bulk_angular_and_wavelength_scaling_proof B.D B.ν k B.g B.hD B.hν hk).2.2.2.2.1

theorem bulk_main_diagonal_proof (B : BulkSystem) (α : ℝ) (hα : 0 ≤ α) :
    (∀ L : List B.Test, (∀ φ ∈ L, B.testIntegral φ = 0) → B.DiagonalStationaryLimit α L) ∧
    B.g_alpha 0 = B.g ∧
    (∀ k : Vec3, normSq3 k ≠ 0 →
      B.stationaryDensity (B.g_alpha α) k =
        stationaryExcessSpectrum B.D B.ν k (B.g_alpha α)) ∧
    (∀ k : Vec3, ∀ ω : ℝ, normSq3 k ≠ 0 →
      B.spaceTimeDensity (B.g_alpha α) k ω =
        dynamicExcessSpectrum B.D B.ν k (B.g_alpha α) ω) := by
  refine ⟨?_, B.g_alpha_zero, ?_, fun k ω hk => spaceTime_eq_dynamic B (B.g_alpha α) k ω hk⟩
  · intro L hL
    exact B.diagonalLimitFromErrAndTight α hα L hL
      (fun φ hφ Rseq tseq hR ht hRat => B.shiftedErrVanishes φ (hL φ hφ) α hα Rseq tseq hR ht hRat)
      (B.shiftedTight L hL)
  · intro k hk
    rw [B.stationaryKernelRep (B.g_alpha α) k hk,
      bulk_equal_time_double_integral_proof B.D B.ν (normSq3 k) B.hD B.hν
        (normSq3_pos_of_ne_zero hk)]
    unfold stationaryExcessSpectrum
    ring

private lemma tendsto_sqrt_atTop_real : Tendsto Real.sqrt atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨(max 0 M) ^ 2, fun t ht => ?_⟩
  have h1 : max 0 M ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (le_max_left 0 M)]
    exact Real.sqrt_le_sqrt ht
  exact le_trans (le_max_right 0 M) h1

theorem bulk_growth_proof (B : BulkSystem) :
    0 < B.C_g ∧
    (∀ φ : B.Test,
      Tendsto (fun t : ℝ => B.fullVariance φ t / Real.sqrt t) atTop
        (nhds (B.C_g * (B.testIntegral φ) ^ 2))) ∧
    (∀ φ : B.Test, B.testIntegral φ ≠ 0 →
      Tendsto (B.fullVariance φ) atTop atTop ∧ B.NoStationaryLaw φ) ∧
    (∀ L : List B.Test, B.JointParabolicPathLimit L) := by
  have hAsymp : ∀ φ : B.Test,
      Tendsto (fun t : ℝ => B.fullVariance φ t / Real.sqrt t) atTop
        (nhds (B.C_g * (B.testIntegral φ) ^ 2)) := by
    intro φ
    have hEqZero : Tendsto (fun t : ℝ => B.eqVariance φ / Real.sqrt t) atTop (𝓝 0) := by
      have hInv : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop_real
      simpa [div_eq_mul_inv, mul_zero] using hInv.const_mul (B.eqVariance φ)
    have hSum : Tendsto (fun t : ℝ => B.eqVariance φ / Real.sqrt t +
        B.excessVariance φ t / Real.sqrt t) atTop (𝓝 (0 + B.C_g * (B.testIntegral φ) ^ 2)) :=
      hEqZero.add (B.rescaledExcessVarianceLimit φ)
    rw [zero_add] at hSum
    refine hSum.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [B.hFullVarSplit φ t ht, add_div]
  refine ⟨B.hCg_pos, hAsymp, ?_, fun L => B.parabolicLimitFromFddAndTight L (B.rescaledFdd L) (B.rescaledTight L)⟩
  intro φ hI
  set L : ℝ := B.C_g * (B.testIntegral φ) ^ 2
  have hLpos : 0 < L := mul_pos B.hCg_pos (sq_pos_of_ne_zero hI)
  have hEvRatio : ∀ᶠ t in atTop, L / 2 < B.fullVariance φ t / Real.sqrt t :=
    (hAsymp φ).eventually (Ioi_mem_nhds (by linarith))
  have hEvBound : ∀ᶠ t in atTop, (L / 2) * Real.sqrt t ≤ B.fullVariance φ t := by
    filter_upwards [hEvRatio, eventually_gt_atTop (0 : ℝ)] with t hrat ht
    have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hmul := (lt_div_iff₀ hsq).mp hrat
    linarith
  have hDiv : Tendsto (B.fullVariance φ) atTop atTop := by
    have hLower : Tendsto (fun t : ℝ => (L / 2) * Real.sqrt t) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_sqrt_atTop_real
    exact Filter.tendsto_atTop_mono' atTop hEvBound hLower
  exact ⟨hDiv, B.unboundedVarianceNoStationary φ hDiv⟩

end HardSphereFluctuations.Proofs
