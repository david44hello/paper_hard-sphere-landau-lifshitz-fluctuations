-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import HardSphereFluctuations.Proofs.GaussianCoupling
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### An integral inequality from `HasDerivAt` (Vitali-Carathéodory) -/

private lemma sub_le_setIntegral_of_hasDerivAt_le
    {t : ℝ} (ht : 0 ≤ t) {F g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Icc 0 t))
    (hF : ∀ τ ∈ Set.Icc 0 t, ∃ dF : ℝ, HasDerivAt F dF τ ∧ dF ≤ g τ) :
    F t - F 0 ≤ ∫ τ in Set.Icc 0 t, g τ := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (F t - F 0 - ∫ τ in Set.Icc 0 t, g τ) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hg_int : Integrable g (volume.restrict (Set.Icc 0 t)) := hg
  obtain ⟨h, hgt, hlsc, hint, hfin, hint_lt⟩ :=
    MeasureTheory.exists_lt_lowerSemicontinuous_integral_lt g hg_int hε
  let hR : ℝ → ℝ := fun x => (h x).toReal
  have hint_R : IntegrableOn hR (Set.Icc 0 t) := hint
  have hint_ivl : IntervalIntegrable hR volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact hint_R
  let H : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, hR x
  let Φ : ℝ → ℝ := fun u => F u - F 0 - H u
  have hF_cont : ContinuousOn F (Set.Icc 0 t) := by
    intro τ hτ
    obtain ⟨dF, hdF, _⟩ := hF τ hτ
    exact hdF.continuousAt.continuousWithinAt
  have hH_cont : ContinuousOn H (Set.Icc 0 t) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := t)
      (by rwa [Set.uIcc_of_le ht])
    simpa [Set.uIcc_of_le ht, H] using hcont
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t) :=
    (hF_cont.sub continuousOn_const).sub hH_cont
  have hΦ0 : Φ 0 = 0 := by simp [Φ, H]
  let S : Set ℝ := {u ∈ Set.Icc 0 t | ∀ v ∈ Set.Icc 0 u, Φ v ≤ 0}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, ht⟩, ?_⟩
    intro v hv
    have hv0 : v = 0 := le_antisymm hv.2 hv.1
    rw [hv0, hΦ0]
  have hSbdd : BddAbove S := ⟨t, fun u hu => hu.1.2⟩
  set s := sSup S
  have hs0 : 0 ≤ s := le_csSup hSbdd h0S
  have hst : s ≤ t := csSup_le ⟨0, h0S⟩ (fun u hu => hu.1.2)
  have hs_le : ∀ v ∈ Set.Icc 0 s, Φ v ≤ 0 := by
    intro v hv
    by_cases hvs : v < s
    · obtain ⟨u, huS, hvu⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hvs
      exact huS.2 v ⟨hv.1, le_of_lt hvu⟩
    · have hveq : v = s := le_antisymm hv.2 (not_lt.mp hvs)
      rw [hveq]
      by_contra hpos
      push Not at hpos
      have hcont_s := hΦ_cont s ⟨hs0, hst⟩
      rw [Metric.continuousWithinAt_iff] at hcont_s
      obtain ⟨δ, hδ, hclose⟩ := hcont_s (Φ s / 2) (by linarith)
      by_cases hs_zero : s = 0
      · rw [hs_zero, hΦ0] at hpos; linarith
      have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      have hlt_s : max 0 (s - δ / 2) < s := max_lt hs_pos (by linarith)
      obtain ⟨u, huS, hlu⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt_s
      have hu_mem : u ∈ Set.Icc 0 t := huS.1
      have hu_le_s : u ≤ s := le_csSup hSbdd huS
      have hdist : dist u s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_le_s)]
        linarith [le_max_right (0 : ℝ) (s - δ / 2)]
      have hΦu_close := hclose hu_mem hdist
      rw [Real.dist_eq] at hΦu_close
      have hΦu_le : Φ u ≤ 0 := huS.2 u ⟨hu_mem.1, le_rfl⟩
      linarith [(abs_lt.mp hΦu_close).1]
  have hs_eq_t : s = t := by
    by_contra hne
    have hlt_st : s < t := lt_of_le_of_ne hst hne
    obtain ⟨dF, hdF, hdFle⟩ := hF s ⟨hs0, hst⟩
    have hlt_hs : (dF : EReal) < h s := lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hdFle) (hgt s)
    obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, dF < c ∧ (c : EReal) < h s := by
      cases hhs : h s with
      | bot => rw [hhs] at hlt_hs; exact absurd hlt_hs (not_lt_bot)
      | top => exact ⟨dF + 1, by linarith, EReal.coe_lt_top _⟩
      | coe r =>
        rw [hhs, EReal.coe_lt_coe_iff] at hlt_hs
        exact ⟨(dF + r) / 2, by linarith, by rw [EReal.coe_lt_coe_iff]; linarith⟩
    have hlsc_s := hlsc s (c : EReal) hc2
    rw [Metric.eventually_nhds_iff] at hlsc_s
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hlsc_s
    have hdF_ev : ∃ δ₂ > 0, ∀ u : ℝ, dist u s < δ₂ → s < u → (F u - F s) / (u - s) < c := by
      have htend := hdF.tendsto_slope_zero_right
      have hlt_nhds : Set.Iio c ∈ nhds dF := Iio_mem_nhds hc1
      have h1 := eventually_nhdsWithin_iff.mp (htend.eventually hlt_nhds)
      rw [Metric.eventually_nhds_iff] at h1
      obtain ⟨δ', hδ', hspec'⟩ := h1
      refine ⟨δ', hδ', ?_⟩
      intro u hu_dist hu_gt
      have hpos_diff : 0 < u - s := sub_pos.mpr hu_gt
      have hspec := hspec' (y := u - s) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos_diff]
        rw [Real.dist_eq, abs_of_pos hpos_diff] at hu_dist
        exact hu_dist) hpos_diff
      simpa [smul_eq_mul, div_eq_inv_mul, add_sub_cancel] using hspec
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := hdF_ev
    set u₀ := min t (s + min δ₁ δ₂ / 2)
    have hs_lt_u₀ : s < u₀ := lt_min hlt_st (by linarith [lt_min hδ₁ hδ₂])
    have hu₀_le_t : u₀ ≤ t := min_le_left _ _
    have hu₀_S : u₀ ∈ S := by
      refine ⟨⟨le_trans hs0 (le_of_lt hs_lt_u₀), hu₀_le_t⟩, ?_⟩
      intro v hv
      by_cases hvs : v ≤ s
      · exact hs_le v ⟨hv.1, hvs⟩
      have hsv : s < v := not_le.mp hvs
      have hvt : v ≤ t := le_trans hv.2 hu₀_le_t
      have hvs_lt_δ₁ : v - s < δ₁ := by
        have : v ≤ s + min δ₁ δ₂ / 2 := le_trans hv.2 (min_le_right _ _)
        linarith [min_le_left δ₁ δ₂]
      have hvs_lt_δ₂ : v - s < δ₂ := by
        have : v ≤ s + min δ₁ δ₂ / 2 := le_trans hv.2 (min_le_right _ _)
        linarith [min_le_right δ₁ δ₂]
      have hF_step : F v - F s < c * (v - s) := by
        have hdist : dist v s < δ₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsv)]; exact hvs_lt_δ₂
        have hslope := hδ₂_spec v hdist hsv
        exact (div_lt_iff₀ (sub_pos.mpr hsv)).mp hslope
      have hint_sv : IntervalIntegrable hR volume s v :=
        hint_ivl.mono_set (Set.uIcc_subset_uIcc (by simp [Set.uIcc_of_le ht, hs0, hst])
          (by simp [Set.uIcc_of_le ht, hv.1, hvt]))
      have hH_split : H v - H s = ∫ x in s..v, hR x := by
        dsimp [H]
        have h0s : IntervalIntegrable hR volume 0 s :=
          hint_ivl.mono_set (Set.uIcc_subset_uIcc (by simp [ht])
            (by simp [Set.uIcc_of_le ht, hs0, hst]))
        linarith [intervalIntegral.integral_add_adjacent_intervals h0s hint_sv]
      have hH_ge : c * (v - s) ≤ H v - H s := by
        rw [hH_split, intervalIntegral.integral_of_le (le_of_lt hsv)]
        have hae_ge : ∀ᵐ x ∂(volume.restrict (Set.Ioc s v)), c ≤ hR x := by
          have hsub : Set.Ioc s v ⊆ Set.Icc 0 t := fun x hx =>
            ⟨le_trans hs0 (le_of_lt hx.1), le_trans hx.2 hvt⟩
          have hfin_sv : ∀ᵐ x ∂(volume.restrict (Set.Ioc s v)), h x < ⊤ :=
            ae_restrict_of_ae_restrict_of_subset hsub hfin
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hfin_sv] with x hx hxt
          have hx_dist : dist x s < δ₁ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
            linarith [hx.2, hvs_lt_δ₁]
          have hcx : (c : EReal) < h x := hδ₁_spec hx_dist
          have hne_bot : h x ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hcx)
          have hcoe : ((h x).toReal : EReal) = h x := EReal.coe_toReal hxt.ne hne_bot
          rw [← hcoe, EReal.coe_lt_coe_iff] at hcx
          exact le_of_lt hcx
        have hint_c : IntegrableOn (fun _ : ℝ => c) (Set.Ioc s v) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hint_hR : IntegrableOn hR (Set.Ioc s v) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hsv)).mp hint_sv
        have hmono := integral_mono_ae hint_c hint_hR hae_ge
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (le_of_lt hsv), mul_comm] at hmono
        exact hmono
      have hΦs : Φ s ≤ 0 := hs_le s ⟨hs0, le_rfl⟩
      have hΦ_eq : Φ v = Φ s + (F v - F s) - (H v - H s) := by dsimp [Φ]; ring
      linarith
    have hu₀_le_s : u₀ ≤ s := le_csSup hSbdd hu₀_S
    linarith
  have hΦt : Φ t ≤ 0 := hs_le t ⟨ht, le_of_eq hs_eq_t.symm⟩
  have hHt : H t = ∫ x in Set.Icc 0 t, hR x := by
    dsimp [H]
    rw [intervalIntegral.integral_of_le ht, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hF_le : F t - F 0 ≤ ∫ x in Set.Icc 0 t, hR x := by
    dsimp [Φ] at hΦt; linarith
  have hint_lt' : (∫ x in Set.Icc 0 t, hR x) < (∫ x in Set.Icc 0 t, g x) + ε := hint_lt
  dsimp [ε] at hint_lt'
  linarith

/-! ### The energy estimate with two weights for Lemma 6.2 (`two_weight_energy_gronwall_closure`) -/

private lemma young_sqrt_mul (a b α : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) :
    Real.sqrt (a * b) ≤ (α / 2) * a + (1 / (2 * α)) * b := by
  have hsq : 0 ≤ (Real.sqrt (α * a) - Real.sqrt (b / α)) ^ 2 := sq_nonneg _
  have h1 : (Real.sqrt (α * a)) ^ 2 = α * a := Real.sq_sqrt (by positivity)
  have h2 : (Real.sqrt (b / α)) ^ 2 = b / α := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (α * a) * Real.sqrt (b / α) = Real.sqrt (a * b) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [ne_of_gt hα]
  have hexp : (Real.sqrt (α * a) - Real.sqrt (b / α)) ^ 2 =
      α * a - 2 * Real.sqrt (a * b) + b / α := by
    rw [sub_sq, h1, h2, mul_assoc, h3]
  have hdiv : b / α = 2 * (1 / (2 * α) * b) := by field_simp [ne_of_gt hα]
  linarith

private lemma gronwall_abstract_closure
    {T M c_d C_q κ t : ℝ} (hM_pos : 0 < M) (hcd_pos : 0 < c_d) (hCq_pos : 0 < C_q)
    (_hκ : 0 < κ) (ht : 0 < t) (htT : t ≤ T)
    {E D sP sQ : ℝ → ℝ}
    (hE_nn : ∀ τ ∈ Set.Icc 0 t, 0 ≤ E τ)
    (hD_nn : ∀ τ ∈ Set.Icc 0 t, 0 ≤ D τ)
    (hsP_nn : ∀ τ ∈ Set.Icc 0 t, 0 ≤ sP τ)
    (hsQ_nn : ∀ τ ∈ Set.Icc 0 t, 0 ≤ sQ τ)
    (hD_int : IntegrableOn D (Set.Icc 0 t))
    (hsP_int : IntegrableOn sP (Set.Icc 0 t))
    (hsQ_int : IntegrableOn sQ (Set.Icc 0 t))
    (hstep : ∀ τ ∈ Set.Icc 0 t,
      ∃ dE : ℝ, HasDerivAt E dE τ ∧
        dE + (c_d / κ ^ 2) * D τ ≤ M * E τ + (sP τ + C_q * κ ^ 2 * sQ τ)) :
    let C_E := Real.exp (M * T) * max 1 C_q
    let C_T := max C_E ((1 + M * T * C_E + max 1 C_q) / c_d)
    let RHS := E 0 + (∫ s in Set.Icc 0 t, sP s) + κ ^ 2 * (∫ s in Set.Icc 0 t, sQ s)
    (∀ τ ∈ Set.Icc 0 t, E τ ≤ C_T * RHS) ∧
    (κ ^ 2)⁻¹ * (∫ s in Set.Icc 0 t, D s) ≤ C_T * RHS := by
  dsimp only
  set C_E : ℝ := Real.exp (M * T) * max 1 C_q
  have hCE_pos : 0 < C_E := mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  set RHS : ℝ := E 0 + (∫ s in Set.Icc 0 t, sP s) + κ ^ 2 * (∫ s in Set.Icc 0 t, sQ s)
  let S : ℝ → ℝ := fun τ => sP τ + C_q * κ ^ 2 * sQ τ
  have hS_int : IntegrableOn S (Set.Icc 0 t) :=
    hsP_int.add (hsQ_int.const_mul (C_q * κ ^ 2))
  have hI1_nn : 0 ≤ ∫ s in Set.Icc 0 t, sP s :=
    setIntegral_nonneg measurableSet_Icc (fun s hs => hsP_nn s hs)
  have hI2_nn : 0 ≤ ∫ s in Set.Icc 0 t, sQ s :=
    setIntegral_nonneg measurableSet_Icc (fun s hs => hsQ_nn s hs)
  have hE0_nn : 0 ≤ E 0 := hE_nn 0 ⟨le_rfl, le_of_lt ht⟩
  have hRHS_nn : 0 ≤ RHS := add_nonneg (add_nonneg hE0_nn hI1_nn) (mul_nonneg (sq_nonneg κ) hI2_nn)
  have hmax_ge1 : 1 ≤ max 1 C_q := le_max_left _ _
  have hmax_nn : 0 ≤ max 1 C_q := le_trans zero_le_one hmax_ge1
  have hIntS_le : (∫ s in Set.Icc 0 t, S s) ≤
      max 1 C_q * ((∫ s in Set.Icc 0 t, sP s) + κ ^ 2 * (∫ s in Set.Icc 0 t, sQ s)) := by
    have heq : (∫ s in Set.Icc 0 t, S s) =
        (∫ s in Set.Icc 0 t, sP s) + C_q * (κ ^ 2 * (∫ s in Set.Icc 0 t, sQ s)) := by
      dsimp [S]
      rw [integral_add hsP_int (hsQ_int.const_mul (C_q * κ ^ 2)), integral_const_mul]
      ring
    rw [heq]
    have h1 : (∫ s in Set.Icc 0 t, sP s) ≤ max 1 C_q * (∫ s in Set.Icc 0 t, sP s) :=
      le_mul_of_one_le_left hI1_nn hmax_ge1
    have h2 : C_q * (κ ^ 2 * (∫ s in Set.Icc 0 t, sQ s)) ≤
        max 1 C_q * (κ ^ 2 * (∫ s in Set.Icc 0 t, sQ s)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (sq_nonneg κ) hI2_nn)
    linarith
  have hE_bound : ∀ τ ∈ Set.Icc 0 t, E τ ≤ C_E * RHS := by
    intro τ hτ
    have hS_sub : IntegrableOn S (Set.Icc 0 τ) :=
      hS_int.mono_set (Set.Icc_subset_Icc_right hτ.2)
    have hderiv_exp : ∀ s ∈ Set.Icc 0 τ,
        ∃ dG : ℝ, HasDerivAt (fun u => Real.exp (-(M * u)) * E u) dG s ∧ dG ≤ S s := by
      intro s hs
      have hs_t : s ∈ Set.Icc 0 t := ⟨hs.1, le_trans hs.2 hτ.2⟩
      obtain ⟨dE, hdE, hineq⟩ := hstep s hs_t
      have hExp : HasDerivAt (fun u => Real.exp (-(M * u))) (Real.exp (-(M * s)) * (-M)) s := by
        have h1 : HasDerivAt (fun u : ℝ => (-M) * u) ((-M) * 1) s :=
          (hasDerivAt_id s).const_mul (-M)
        have hfun : (fun u : ℝ => -(M * u)) = (fun u : ℝ => (-M) * u) := by funext u; ring
        have hlin : HasDerivAt (fun u => -(M * u)) (-M) s := by rw [hfun]; simpa using h1
        exact hlin.exp
      refine ⟨Real.exp (-(M * s)) * (-M) * E s + Real.exp (-(M * s)) * dE, hExp.mul hdE, ?_⟩
      have hDnn : 0 ≤ (c_d / κ ^ 2) * D s :=
        mul_nonneg (div_nonneg (le_of_lt hcd_pos) (sq_nonneg κ)) (hD_nn s hs_t)
      have hdE_le : dE - M * E s ≤ S s := by dsimp [S]; linarith
      have hexp_le1 : Real.exp (-(M * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_of_lt hM_pos) hs.1))
      have hSnn : 0 ≤ S s :=
        add_nonneg (hsP_nn s hs_t) (mul_nonneg (mul_nonneg (le_of_lt hCq_pos) (sq_nonneg κ)) (hsQ_nn s hs_t))
      calc Real.exp (-(M * s)) * (-M) * E s + Real.exp (-(M * s)) * dE
          = Real.exp (-(M * s)) * (dE - M * E s) := by ring
        _ ≤ Real.exp (-(M * s)) * S s := mul_le_mul_of_nonneg_left hdE_le (le_of_lt (Real.exp_pos _))
        _ ≤ 1 * S s := mul_le_mul_of_nonneg_right hexp_le1 hSnn
        _ = S s := one_mul _
    have hftc := sub_le_setIntegral_of_hasDerivAt_le hτ.1 hS_sub hderiv_exp
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hftc
    have hS_mono : (∫ s in Set.Icc 0 τ, S s) ≤ ∫ s in Set.Icc 0 t, S s := by
      apply setIntegral_mono_set hS_int
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact add_nonneg (hsP_nn s hs)
          (mul_nonneg (mul_nonneg (le_of_lt hCq_pos) (sq_nonneg κ)) (hsQ_nn s hs))
      · exact Eventually.of_forall (Set.Icc_subset_Icc_right hτ.2)
    have hE0_le : E 0 + ∫ s in Set.Icc 0 t, S s ≤ max 1 C_q * RHS := by
      have hE0_mul : E 0 ≤ max 1 C_q * E 0 := le_mul_of_one_le_left hE0_nn hmax_ge1
      have hRHS_eq : max 1 C_q * RHS = max 1 C_q * E 0 +
          max 1 C_q * ((∫ s in Set.Icc 0 t, sP s) + κ ^ 2 * (∫ s in Set.Icc 0 t, sQ s)) := by
        dsimp only [RHS]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.exp (-(M * τ)) * E τ ≤ max 1 C_q * RHS)
      (le_of_lt (Real.exp_pos (M * τ)))
    have hcancel : Real.exp (M * τ) * (Real.exp (-(M * τ)) * E τ) = E τ := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hexp_T : Real.exp (M * τ) ≤ Real.exp (M * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans hτ.2 htT) (le_of_lt hM_pos))
    calc E τ ≤ Real.exp (M * τ) * (max 1 C_q * RHS) := by linarith
      _ ≤ Real.exp (M * T) * (max 1 C_q * RHS) :=
          mul_le_mul_of_nonneg_right hexp_T (mul_nonneg hmax_nn hRHS_nn)
      _ = C_E * RHS := (mul_assoc (Real.exp (M * T)) (max 1 C_q) RHS).symm
  have hE_cont : ContinuousOn E (Set.Icc 0 t) := by
    intro τ hτ
    obtain ⟨dE, hdE, _⟩ := hstep τ hτ
    exact hdE.continuousAt.continuousWithinAt
  have hE_int : IntegrableOn E (Set.Icc 0 t) := hE_cont.integrableOn_Icc
  have hG_int : IntegrableOn (fun τ => M * E τ + S τ - (c_d / κ ^ 2) * D τ) (Set.Icc 0 t) :=
    ((hE_int.const_mul M).add hS_int).sub (hD_int.const_mul (c_d / κ ^ 2))
  have hftc_D := sub_le_setIntegral_of_hasDerivAt_le (le_of_lt ht) hG_int (fun τ hτ => by
    obtain ⟨dE, hdE, hineq⟩ := hstep τ hτ
    exact ⟨dE, hdE, by dsimp [S]; linarith⟩)
  have hsplit_int : (∫ τ in Set.Icc 0 t, (M * E τ + S τ - (c_d / κ ^ 2) * D τ)) =
      M * (∫ τ in Set.Icc 0 t, E τ) + (∫ τ in Set.Icc 0 t, S τ) -
      (c_d / κ ^ 2) * (∫ τ in Set.Icc 0 t, D τ) := by
    have h1 : IntegrableOn (fun τ => M * E τ) (Set.Icc 0 t) := hE_int.const_mul M
    have h2 : IntegrableOn (fun τ => (c_d / κ ^ 2) * D τ) (Set.Icc 0 t) := hD_int.const_mul (c_d / κ ^ 2)
    have h12 : IntegrableOn (fun τ => M * E τ + S τ) (Set.Icc 0 t) := h1.add hS_int
    rw [integral_sub h12 h2, integral_add h1 hS_int, integral_const_mul, integral_const_mul]
  rw [hsplit_int] at hftc_D
  have hEt_nn : 0 ≤ E t := hE_nn t ⟨le_of_lt ht, le_rfl⟩
  have hIntE_le : (∫ τ in Set.Icc 0 t, E τ) ≤ T * (C_E * RHS) := by
    have h1 : (∫ τ in Set.Icc 0 t, E τ) ≤ ∫ _τ in Set.Icc 0 t, (C_E * RHS) :=
      setIntegral_mono_on hE_int (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hE_bound
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (le_of_lt ht), sub_zero] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right htT (mul_nonneg (le_of_lt hCE_pos) hRHS_nn))
  have hE0_le_RHS : E 0 ≤ RHS := by
    dsimp only [RHS]; linarith [mul_nonneg (sq_nonneg κ) hI2_nn]
  have hIntS_le_RHS : (∫ s in Set.Icc 0 t, S s) ≤ max 1 C_q * RHS := by
    have hRHS_eq : max 1 C_q * RHS = max 1 C_q * E 0 +
        max 1 C_q * ((∫ s in Set.Icc 0 t, sP s) + κ ^ 2 * (∫ s in Set.Icc 0 t, sQ s)) := by
      dsimp only [RHS]; ring
    linarith [mul_nonneg hmax_nn hE0_nn]
  have hM_IntE : M * (∫ τ in Set.Icc 0 t, E τ) ≤ M * T * C_E * RHS := by
    have hmul := mul_le_mul_of_nonneg_left hIntE_le (le_of_lt hM_pos)
    linarith [show M * (T * (C_E * RHS)) = M * T * C_E * RHS by ring]
  have hD_bound : c_d * ((κ ^ 2)⁻¹ * ∫ s in Set.Icc 0 t, D s) ≤ (1 + M * T * C_E + max 1 C_q) * RHS := by
    have heq_cd : (c_d / κ ^ 2) * (∫ s in Set.Icc 0 t, D s) =
        c_d * ((κ ^ 2)⁻¹ * ∫ s in Set.Icc 0 t, D s) := by ring
    have hcomb : (1 + M * T * C_E + max 1 C_q) * RHS =
        RHS + M * T * C_E * RHS + max 1 C_q * RHS := by ring
    linarith
  constructor
  · intro τ hτ
    exact le_trans (hE_bound τ hτ) (mul_le_mul_of_nonneg_right (le_max_left _ _) hRHS_nn)
  · have hdiv : (κ ^ 2)⁻¹ * ∫ s in Set.Icc 0 t, D s ≤ ((1 + M * T * C_E + max 1 C_q) / c_d) * RHS := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcd_pos]
      linarith
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (le_max_right _ _) hRHS_nn)

theorem two_weight_energy_gronwall_closure_proof
    (T b_coer C_coer C_p1 C_p2 C_p3 : ℝ)
    (_hT : 0 < T) (hb : 0 < b_coer) (hCcoer : 0 ≤ C_coer)
    (hCp1 : 0 ≤ C_p1) (hCp2 : 0 ≤ C_p2) (hCp3 : 0 ≤ C_p3) :
    ∃ δ C_T κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < κ_e ∧
      ∀ (κ t : ℝ) (e1 e2 d1 d2 sP sQ1 sQ2 : ℝ → ℝ),
        0 < κ → κ ≤ κ_e → 0 < t → t ≤ T →
        (∀ τ ∈ Set.Icc 0 t,
          0 ≤ e1 τ ∧ 0 ≤ e2 τ ∧ 0 ≤ d1 τ ∧ 0 ≤ d2 τ ∧ 0 ≤ sP τ ∧ 0 ≤ sQ1 τ ∧ 0 ≤ sQ2 τ) →
        IntegrableOn d1 (Set.Icc 0 t) →
        IntegrableOn d2 (Set.Icc 0 t) →
        IntegrableOn sP (Set.Icc 0 t) →
        IntegrableOn (fun τ => sQ1 τ + sQ2 τ) (Set.Icc 0 t) →
        (∀ τ ∈ Set.Icc 0 t,
          ∃ de1 de2 : ℝ,
            HasDerivAt e1 de1 τ ∧
            HasDerivAt e2 de2 τ ∧
            de1 + (2 * b_coer / κ ^ 2) * d1 τ ≤
              (C_p1 / κ) * (d1 τ + Real.sqrt (d1 τ * e1 τ)) +
              e1 τ + sP τ +
              (b_coer / (2 * κ ^ 2)) * d1 τ + (2 * κ ^ 2 / b_coer) * sQ1 τ ∧
            de2 + (1 / κ ^ 2) * d2 τ ≤
              (2 * C_coer / κ ^ 2) * d1 τ +
              (C_p2 / κ) * Real.sqrt (d2 τ * e1 τ) +
              (C_p3 / κ) * d2 τ +
              (1 / (4 * κ ^ 2)) * d2 τ + 4 * κ ^ 2 * sQ2 τ) →
        (∀ τ ∈ Set.Icc 0 t,
          e1 τ + δ * e2 τ ≤
            C_T * ((e1 0 + δ * e2 0) +
              (∫ s in Set.Icc 0 t, sP s) +
              κ ^ 2 * (∫ s in Set.Icc 0 t, (sQ1 s + sQ2 s)))) ∧
        (κ ^ 2)⁻¹ * (∫ s in Set.Icc 0 t, (d1 s + δ * d2 s)) ≤
          C_T * ((e1 0 + δ * e2 0) +
            (∫ s in Set.Icc 0 t, sP s) +
            κ ^ 2 * (∫ s in Set.Icc 0 t, (sQ1 s + sQ2 s))) := by
  set δ : ℝ := min 1 (b_coer / (4 * (C_coer + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hb (by linarith))
  have hδ_abs : 2 * δ * C_coer ≤ b_coer / 2 := by
    have hle : δ ≤ b_coer / (4 * (C_coer + 1)) := min_le_right _ _
    have h1 : 2 * (b_coer / (4 * (C_coer + 1))) * (C_coer + 1) = b_coer / 2 := by
      field_simp [show C_coer + 1 ≠ 0 by linarith]; ring
    nlinarith [hδ_pos]
  set κ_e : ℝ := min 1 (min (b_coer / (4 * (C_p1 + 1))) (1 / (4 * (C_p3 + 1))))
  have hκe_pos : 0 < κ_e :=
    lt_min zero_lt_one (lt_min (div_pos hb (by linarith)) (div_pos zero_lt_one (by linarith)))
  set M : ℝ := 1 + C_p1 ^ 2 / b_coer + δ * C_p2 ^ 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set c_d : ℝ := min (b_coer / 2) (1 / 4)
  have hcd_pos : 0 < c_d := lt_min (by linarith) (by norm_num)
  set C_q : ℝ := max (2 / b_coer) (4 * δ)
  have hCq_pos : 0 < C_q := lt_of_lt_of_le (div_pos zero_lt_two hb) (le_max_left _ _)
  set C_E : ℝ := Real.exp (M * T) * max 1 C_q
  have hCE_pos : 0 < C_E := mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  set C_T : ℝ := max C_E ((1 + M * T * C_E + max 1 C_q) / c_d)
  have hCT_pos : 0 < C_T := lt_of_lt_of_le hCE_pos (le_max_left _ _)
  refine ⟨δ, C_T, κ_e, hδ_pos, hCT_pos, hκe_pos, ?_⟩
  intro κ t e1 e2 d1 d2 sP sQ1 sQ2 hκ hκle ht htT hnn hd1_int hd2_int hsP_int hsQ_int hdiff
  have hκ_p1 : C_p1 / κ ≤ b_coer / (4 * κ ^ 2) := by
    have hle : κ ≤ b_coer / (4 * (C_p1 + 1)) :=
      le_trans hκle (le_trans (min_le_right _ _) (min_le_left _ _))
    have h1 : 4 * (C_p1 + 1) * κ ≤ b_coer := by
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 * (C_p1 + 1))
      have hr : 4 * (C_p1 + 1) * (b_coer / (4 * (C_p1 + 1))) = b_coer := by
        field_simp [show C_p1 + 1 ≠ 0 by linarith]
      linarith
    rw [div_le_div_iff₀ hκ (by positivity : 0 < 4 * κ ^ 2)]
    nlinarith [sq_nonneg κ]
  have hκ_p3 : C_p3 / κ ≤ 1 / (4 * κ ^ 2) := by
    have hle : κ ≤ 1 / (4 * (C_p3 + 1)) :=
      le_trans hκle (le_trans (min_le_right _ _) (min_le_right _ _))
    have h1 : 4 * (C_p3 + 1) * κ ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 * (C_p3 + 1))
      have hr : 4 * (C_p3 + 1) * (1 / (4 * (C_p3 + 1))) = 1 := by
        field_simp [show C_p3 + 1 ≠ 0 by linarith]
      linarith
    rw [div_le_div_iff₀ hκ (by positivity : 0 < 4 * κ ^ 2)]
    nlinarith [sq_nonneg κ]
  have hstep : ∀ τ ∈ Set.Icc 0 t,
      ∃ dE : ℝ, HasDerivAt (fun u => e1 u + δ * e2 u) dE τ ∧
        dE + (c_d / κ ^ 2) * (d1 τ + δ * d2 τ) ≤
          M * (e1 τ + δ * e2 τ) + (sP τ + C_q * κ ^ 2 * (sQ1 τ + sQ2 τ)) := by
    intro τ hτ
    obtain ⟨he1, he2, hd1, hd2, hsP, hsQ1, hsQ2⟩ := hnn τ hτ
    obtain ⟨de1, de2, hde1, hde2, hineq1, hineq2⟩ := hdiff τ hτ
    refine ⟨de1 + δ * de2, hde1.add (hde2.const_mul δ), ?_⟩
    have hy1 : (C_p1 / κ) * Real.sqrt (d1 τ * e1 τ) ≤
        (b_coer / (4 * κ ^ 2)) * d1 τ + (C_p1 ^ 2 / b_coer) * e1 τ := by
      by_cases hCp10 : C_p1 = 0
      · subst hCp10; simp; positivity
      have hCp1p : 0 < C_p1 := lt_of_le_of_ne hCp1 (Ne.symm hCp10)
      have hα : 0 < b_coer / (2 * C_p1 * κ) := by positivity
      have hy := young_sqrt_mul (d1 τ) (e1 τ) (b_coer / (2 * C_p1 * κ)) hd1 he1 hα
      have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg hCp1 (le_of_lt hκ))
      have hl : (C_p1 / κ) * (b_coer / (2 * C_p1 * κ) / 2 * d1 τ +
          1 / (2 * (b_coer / (2 * C_p1 * κ))) * e1 τ) =
          (b_coer / (4 * κ ^ 2)) * d1 τ + (C_p1 ^ 2 / b_coer) * e1 τ := by
        field_simp [ne_of_gt hCp1p, ne_of_gt hb, ne_of_gt hκ]; ring
      linarith
    have hy2 : (C_p2 / κ) * Real.sqrt (d2 τ * e1 τ) ≤
        (1 / (4 * κ ^ 2)) * d2 τ + C_p2 ^ 2 * e1 τ := by
      by_cases hCp20 : C_p2 = 0
      · subst hCp20; simp; positivity
      have hCp2p : 0 < C_p2 := lt_of_le_of_ne hCp2 (Ne.symm hCp20)
      have hα : 0 < 1 / (2 * C_p2 * κ) := by positivity
      have hy := young_sqrt_mul (d2 τ) (e1 τ) (1 / (2 * C_p2 * κ)) hd2 he1 hα
      have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg hCp2 (le_of_lt hκ))
      have hl : (C_p2 / κ) * (1 / (2 * C_p2 * κ) / 2 * d2 τ +
          1 / (2 * (1 / (2 * C_p2 * κ))) * e1 τ) =
          (1 / (4 * κ ^ 2)) * d2 τ + C_p2 ^ 2 * e1 τ := by
        field_simp [ne_of_gt hCp2p, ne_of_gt hκ]; ring
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hineq2 (le_of_lt hδ_pos)
    have hcd1 : (c_d / κ ^ 2) * d1 τ ≤ (b_coer / (2 * κ ^ 2)) * d1 τ := by
      have h1 : c_d ≤ b_coer / 2 := min_le_left _ _
      have h2 : c_d / κ ^ 2 ≤ (b_coer / 2) / κ ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
      have h3 : (b_coer / 2) / κ ^ 2 = b_coer / (2 * κ ^ 2) := by ring
      exact mul_le_mul_of_nonneg_right (h3 ▸ h2) hd1
    have hcd2 : (c_d / κ ^ 2) * (δ * d2 τ) ≤ (δ / (4 * κ ^ 2)) * d2 τ := by
      have h1 : c_d ≤ 1 / 4 := min_le_right _ _
      have h2 : c_d / κ ^ 2 ≤ (1 / 4) / κ ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
      have h3 : (c_d / κ ^ 2) * (δ * d2 τ) ≤ ((1 / 4) / κ ^ 2) * (δ * d2 τ) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (le_of_lt hδ_pos) hd2)
      have h4 : ((1 / 4) / κ ^ 2) * (δ * d2 τ) = (δ / (4 * κ ^ 2)) * d2 τ := by ring
      linarith
    have habs_d1 : δ * ((2 * C_coer / κ ^ 2) * d1 τ) ≤ (b_coer / (2 * κ ^ 2)) * d1 τ := by
      have h1 : (2 * δ * C_coer) / κ ^ 2 ≤ (b_coer / 2) / κ ^ 2 :=
        div_le_div_of_nonneg_right hδ_abs (by positivity)
      have h2 : δ * ((2 * C_coer / κ ^ 2) * d1 τ) = ((2 * δ * C_coer) / κ ^ 2) * d1 τ := by ring
      have h3 : (b_coer / 2) / κ ^ 2 = b_coer / (2 * κ ^ 2) := by ring
      rw [h2, ← h3]; exact mul_le_mul_of_nonneg_right h1 hd1
    have hp1_d1 : (C_p1 / κ) * d1 τ ≤ (b_coer / (4 * κ ^ 2)) * d1 τ :=
      mul_le_mul_of_nonneg_right hκ_p1 hd1
    have hp3_d2 : δ * ((C_p3 / κ) * d2 τ) ≤ (δ / (4 * κ ^ 2)) * d2 τ := by
      have h1 := mul_le_mul_of_nonneg_right hκ_p3 hd2
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
      have h3 : δ * ((1 / (4 * κ ^ 2)) * d2 τ) = (δ / (4 * κ ^ 2)) * d2 τ := by ring
      linarith
    have hq1 : (2 * κ ^ 2 / b_coer) * sQ1 τ ≤ C_q * κ ^ 2 * sQ1 τ := by
      have h1 : 2 / b_coer ≤ C_q := le_max_left _ _
      have h2 : (2 / b_coer) * (κ ^ 2 * sQ1 τ) ≤ C_q * (κ ^ 2 * sQ1 τ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith [show (2 * κ ^ 2 / b_coer) * sQ1 τ = (2 / b_coer) * (κ ^ 2 * sQ1 τ) by ring,
                show C_q * κ ^ 2 * sQ1 τ = C_q * (κ ^ 2 * sQ1 τ) by ring]
    have hq2 : δ * (4 * κ ^ 2 * sQ2 τ) ≤ C_q * κ ^ 2 * sQ2 τ := by
      have h1 : 4 * δ ≤ C_q := le_max_right _ _
      have h2 : (4 * δ) * (κ ^ 2 * sQ2 τ) ≤ C_q * (κ ^ 2 * sQ2 τ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith [show δ * (4 * κ ^ 2 * sQ2 τ) = (4 * δ) * (κ ^ 2 * sQ2 τ) by ring,
                show C_q * κ ^ 2 * sQ2 τ = C_q * (κ ^ 2 * sQ2 τ) by ring]
    have hE_ge_e1 : e1 τ ≤ e1 τ + δ * e2 τ := by nlinarith [hδ_pos, he2]
    have hM_e1 : M * e1 τ ≤ M * (e1 τ + δ * e2 τ) := mul_le_mul_of_nonneg_left hE_ge_e1 (le_of_lt hM_pos)
    have hhy2_mul : δ * ((C_p2 / κ) * Real.sqrt (d2 τ * e1 τ)) ≤
        (δ / (4 * κ ^ 2)) * d2 τ + (δ * C_p2 ^ 2) * e1 τ := by
      have h1 := mul_le_mul_of_nonneg_left hy2 (le_of_lt hδ_pos)
      linarith [show δ * ((1 / (4 * κ ^ 2)) * d2 τ + C_p2 ^ 2 * e1 τ) =
          (δ / (4 * κ ^ 2)) * d2 τ + (δ * C_p2 ^ 2) * e1 τ by ring]
    have hlin_alg :
        (2 * b_coer / κ ^ 2) * d1 τ - (b_coer / (2 * κ ^ 2)) * d1 τ -
        (b_coer / (2 * κ ^ 2)) * d1 τ - (b_coer / (4 * κ ^ 2)) * d1 τ -
        (b_coer / (4 * κ ^ 2)) * d1 τ = (b_coer / (2 * κ ^ 2)) * d1 τ := by ring
    have hlin_alg2 :
        δ * ((1 / κ ^ 2) * d2 τ) - δ * ((1 / (4 * κ ^ 2)) * d2 τ) -
        (δ / (4 * κ ^ 2)) * d2 τ - (δ / (4 * κ ^ 2)) * d2 τ = (δ / (4 * κ ^ 2)) * d2 τ := by ring
    have hD_split : (c_d / κ ^ 2) * (d1 τ + δ * d2 τ) = (c_d / κ ^ 2) * d1 τ + (c_d / κ ^ 2) * (δ * d2 τ) := by ring
    have hM_expand : M * e1 τ = e1 τ + (C_p1 ^ 2 / b_coer) * e1 τ + (δ * C_p2 ^ 2) * e1 τ := by
      dsimp [M]; ring
    have hS_expand : sP τ + C_q * κ ^ 2 * (sQ1 τ + sQ2 τ) =
        sP τ + C_q * κ ^ 2 * sQ1 τ + C_q * κ ^ 2 * sQ2 τ := by ring
    linarith [show (C_p1 / κ) * (d1 τ + Real.sqrt (d1 τ * e1 τ)) =
        (C_p1 / κ) * d1 τ + (C_p1 / κ) * Real.sqrt (d1 τ * e1 τ) by ring]
  exact gronwall_abstract_closure hM_pos hcd_pos hCq_pos hκ ht htT
    (fun τ hτ => add_nonneg (hnn τ hτ).1 (mul_nonneg (le_of_lt hδ_pos) (hnn τ hτ).2.1))
    (fun τ hτ => add_nonneg (hnn τ hτ).2.2.1 (mul_nonneg (le_of_lt hδ_pos) (hnn τ hτ).2.2.2.1))
    (fun τ hτ => (hnn τ hτ).2.2.2.2.1)
    (fun τ hτ => add_nonneg (hnn τ hτ).2.2.2.2.2.1 (hnn τ hτ).2.2.2.2.2.2)
    (hd1_int.add (hd2_int.const_mul δ)) hsP_int hsQ_int hstep

/-! ### Sections 6.2 to 6.5: algebra, densities, the Hermite sum, and the chaining sum -/

theorem adjoint_flux_and_limiting_bracket_proof
    (r rStar r' rStar' a aStar a' aStar' dχ : ℝ)
    (hr : r' + rStar' = r + rStar) (ha : a' + aStar' = a + aStar)
    (ν D : ℝ) (G1 G2 : Fin 3 → Fin 3 → ℝ) (ψ1 ψ2 : Vec3)
    (hDiv1 : ∑ i : Fin 3, G1 i i = 0) (_hDiv2 : ∑ i : Fin 3, G2 i i = 0) :
    ((r + rStar) * (a + aStar) * dχ - (r' + rStar') * (a' + aStar') * dχ = 0) ∧
    (r * aStar + rStar * a = (r + rStar) * (a + aStar) - (r * a + rStar * aStar)) ∧
    (2 * (ν * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        G1 i j * G2 k l * isotropicRank4 i j k l) +
      (D / thermalHeatCapacity) * (∑ i : Fin 3, ∑ j : Fin 3,
        ψ1 i * ψ2 j * kroneckerDelta i j)) =
      2 * ν * (∑ i : Fin 3, ∑ j : Fin 3, (G1 i j * G2 i j + G1 i j * G2 j i)) +
      (2 * D / thermalHeatCapacity) * dot3 ψ1 ψ2) := by
  refine ⟨by rw [hr, ha]; ring, by ring, ?_⟩
  have hstress :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        G1 i j * G2 k l * isotropicRank4 i j k l) =
      ∑ i : Fin 3, ∑ j : Fin 3, (G1 i j * G2 i j + G1 i j * G2 j i) := by
    simp only [isotropicRank4, kroneckerDelta, Fin.sum_univ_three] at hDiv1 ⊢
    norm_num
    linear_combination -(2 / 3 : ℝ) * (G2 0 0 + G2 1 1 + G2 2 2) * hDiv1
  have hheat :
      (∑ i : Fin 3, ∑ j : Fin 3, ψ1 i * ψ2 j * kroneckerDelta i j) = dot3 ψ1 ψ2 := by
    simp only [dot3, kroneckerDelta, Fin.sum_univ_three]
    norm_num
  rw [hstress, hheat]
  ring

theorem sqrt_density_comparison_and_increment_matching_proof
    (F M a C K κ ℓ T : ℝ)
    (hF : 0 ≤ F) (hM : 0 < M) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hκ : 0 < κ) (_hT : 0 ≤ T)
    (hDiff : |Real.sqrt F - Real.sqrt M| * (Real.sqrt F + Real.sqrt M) ≤
      κ * M * |a| + C * κ ^ 2 * Real.sqrt M)
    (hPoly : |a| * M ^ (1 / 4 : ℝ) ≤ K) :
    |Real.sqrt F - Real.sqrt M| ≤ (2 * K + Real.sqrt (2 * C)) * κ * M ^ (1 / 4 : ℝ) ∧
    (∀ F₂ M₂ C_M : ℝ, 0 ≤ F₂ → 0 < M₂ → 0 ≤ C_M →
      |Real.sqrt F₂ - Real.sqrt M₂| ≤ (2 * K + Real.sqrt (2 * C)) * κ * M₂ ^ (1 / 4 : ℝ) →
      Real.sqrt F ≤ C_M * M ^ (1 / 4 : ℝ) →
      Real.sqrt M₂ ≤ C_M * M₂ ^ (1 / 4 : ℝ) →
      |Real.sqrt (F * F₂) - Real.sqrt (M * M₂)| ≤
        2 * C_M * (2 * K + Real.sqrt (2 * C)) * κ * (M * M₂) ^ (1 / 4 : ℝ)) ∧
    (0 ≤ ℓ → ℓ ≤ κ ^ 2 → ℓ / κ ≤ Real.sqrt ℓ) ∧
    (κ ^ 2 ≤ ℓ → ℓ ≤ T → ℓ + Real.sqrt ℓ + κ ≤ (2 + Real.sqrt T) * Real.sqrt ℓ) := by
  have hM14_pos : 0 < M ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hM _
  have hM14_sq : (M ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt M := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (M ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hM)]
    congr 1; norm_num
  have hM_eq : M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt (le_of_lt hM)).symm
  have hd_bound : |Real.sqrt F - Real.sqrt M| ≤ (2 * K + Real.sqrt (2 * C)) * κ * M ^ (1 / 4 : ℝ) := by
    set d := |Real.sqrt F - Real.sqrt M|
    have hd0 : 0 ≤ d := abs_nonneg _
    have hsum_ge_M : Real.sqrt M ≤ Real.sqrt F + Real.sqrt M := by
      linarith [Real.sqrt_nonneg F]
    have hsum_ge_d : d ≤ Real.sqrt F + Real.sqrt M := by
      dsimp only [d]
      rw [abs_le]
      constructor <;> linarith [Real.sqrt_nonneg F, Real.sqrt_nonneg M]
    by_cases hcase : C * κ ^ 2 * Real.sqrt M ≤ κ * M * |a|
    · have h1 : d * Real.sqrt M ≤ 2 * κ * M * |a| := by
        calc d * Real.sqrt M ≤ d * (Real.sqrt F + Real.sqrt M) :=
              mul_le_mul_of_nonneg_left hsum_ge_M hd0
          _ ≤ κ * M * |a| + C * κ ^ 2 * Real.sqrt M := hDiff
          _ ≤ 2 * κ * M * |a| := by linarith
      have h2 : d ≤ 2 * κ * Real.sqrt M * |a| := by
        have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
        nlinarith [hM_eq]
      have h3 : Real.sqrt M * |a| ≤ K * M ^ (1 / 4 : ℝ) := by
        calc Real.sqrt M * |a| = (M ^ (1 / 4 : ℝ)) ^ 2 * |a| := by rw [hM14_sq]
          _ = (|a| * M ^ (1 / 4 : ℝ)) * M ^ (1 / 4 : ℝ) := by ring
          _ ≤ K * M ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hPoly (le_of_lt hM14_pos)
      calc d ≤ 2 * κ * (Real.sqrt M * |a|) := by linarith
        _ ≤ 2 * κ * (K * M ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * K * κ * M ^ (1 / 4 : ℝ) := by ring
        _ ≤ (2 * K + Real.sqrt (2 * C)) * κ * M ^ (1 / 4 : ℝ) := by
            have : 0 ≤ Real.sqrt (2 * C) * κ * M ^ (1 / 4 : ℝ) := by positivity
            linarith
    · have hcase' : κ * M * |a| < C * κ ^ 2 * Real.sqrt M := lt_of_not_ge hcase
      have hsq : d ^ 2 ≤ (Real.sqrt (2 * C) * κ * M ^ (1 / 4 : ℝ)) ^ 2 := by
        calc d ^ 2 = d * d := sq d
          _ ≤ d * (Real.sqrt F + Real.sqrt M) := mul_le_mul_of_nonneg_left hsum_ge_d hd0
          _ ≤ κ * M * |a| + C * κ ^ 2 * Real.sqrt M := hDiff
          _ ≤ 2 * C * κ ^ 2 * Real.sqrt M := by linarith
          _ = (Real.sqrt (2 * C)) ^ 2 * κ ^ 2 * (M ^ (1 / 4 : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity), hM14_sq]
          _ = (Real.sqrt (2 * C) * κ * M ^ (1 / 4 : ℝ)) ^ 2 := by ring
      have hle : d ≤ Real.sqrt (2 * C) * κ * M ^ (1 / 4 : ℝ) :=
        (le_abs_self d).trans (abs_le_of_sq_le_sq hsq (by positivity))
      have : 0 ≤ 2 * K * κ * M ^ (1 / 4 : ℝ) := by positivity
      linarith
  refine ⟨hd_bound, ?_, ?_, ?_⟩
  · intro F₂ M₂ C_M _hF₂ hM₂ hCM hd2 hF_le hM₂_le
    rw [Real.sqrt_mul hF, Real.sqrt_mul (le_of_lt hM),
        Real.mul_rpow (le_of_lt hM) (le_of_lt hM₂)]
    have hsplit : Real.sqrt F * Real.sqrt F₂ - Real.sqrt M * Real.sqrt M₂ =
        Real.sqrt F * (Real.sqrt F₂ - Real.sqrt M₂) +
        (Real.sqrt F - Real.sqrt M) * Real.sqrt M₂ := by ring
    rw [hsplit]
    have h1 := abs_add_le (Real.sqrt F * (Real.sqrt F₂ - Real.sqrt M₂))
      ((Real.sqrt F - Real.sqrt M) * Real.sqrt M₂)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg F),
        abs_of_nonneg (Real.sqrt_nonneg M₂)] at h1
    have hterm1 : Real.sqrt F * |Real.sqrt F₂ - Real.sqrt M₂| ≤
        C_M * (2 * K + Real.sqrt (2 * C)) * κ * (M ^ (1 / 4 : ℝ) * M₂ ^ (1 / 4 : ℝ)) := by
      have hmul := mul_le_mul hF_le hd2 (abs_nonneg _) (by positivity)
      linarith [show C_M * M ^ (1 / 4 : ℝ) * ((2 * K + Real.sqrt (2 * C)) * κ * M₂ ^ (1 / 4 : ℝ)) =
          C_M * (2 * K + Real.sqrt (2 * C)) * κ * (M ^ (1 / 4 : ℝ) * M₂ ^ (1 / 4 : ℝ)) by ring]
    have hterm2 : |Real.sqrt F - Real.sqrt M| * Real.sqrt M₂ ≤
        C_M * (2 * K + Real.sqrt (2 * C)) * κ * (M ^ (1 / 4 : ℝ) * M₂ ^ (1 / 4 : ℝ)) := by
      have hmul := mul_le_mul hd_bound hM₂_le (Real.sqrt_nonneg M₂) (by positivity)
      linarith [show (2 * K + Real.sqrt (2 * C)) * κ * M ^ (1 / 4 : ℝ) * (C_M * M₂ ^ (1 / 4 : ℝ)) =
          C_M * (2 * K + Real.sqrt (2 * C)) * κ * (M ^ (1 / 4 : ℝ) * M₂ ^ (1 / 4 : ℝ)) by ring]
    linarith
  · intro hℓ0 hℓk
    have hsqrt : Real.sqrt ℓ ≤ κ := by
      calc Real.sqrt ℓ ≤ Real.sqrt (κ ^ 2) := Real.sqrt_le_sqrt hℓk
        _ = κ := Real.sqrt_sq (le_of_lt hκ)
    rw [div_le_iff₀ hκ]
    calc ℓ = Real.sqrt ℓ * Real.sqrt ℓ := (Real.mul_self_sqrt hℓ0).symm
      _ ≤ Real.sqrt ℓ * κ := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg ℓ)
  · intro hkℓ hℓT
    have hℓ0 : 0 ≤ ℓ := le_trans (sq_nonneg κ) hkℓ
    have hk_le : κ ≤ Real.sqrt ℓ := by
      calc κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq (le_of_lt hκ)).symm
        _ ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt hkℓ
    have hℓ_le : ℓ ≤ Real.sqrt T * Real.sqrt ℓ := by
      calc ℓ = Real.sqrt ℓ * Real.sqrt ℓ := (Real.mul_self_sqrt hℓ0).symm
        _ ≤ Real.sqrt T * Real.sqrt ℓ :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hℓT) (Real.sqrt_nonneg ℓ)
    linarith

theorem hermite_series_summable_proof :
    Summable (fun j : Fin 3 → ℕ =>
      hermiteWeight10 j * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ))) := by
  let g : (Σ m : ℕ, Fin (m + 1) × Fin (m + 1)) → ℝ :=
    fun p => ((1 + (p.1 : ℝ)) ^ (5 : ℕ))⁻¹
  have hg_nn : ∀ p, 0 ≤ g p := fun p => by
    dsimp [g]; positivity
  have hfiber_sum : ∀ m : ℕ, (∑' _ : Fin (m + 1) × Fin (m + 1), ((1 + (m : ℝ)) ^ (5 : ℕ))⁻¹) =
      ((1 + (m : ℝ)) ^ (3 : ℕ))⁻¹ := by
    intro m
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    have hm : (0 : ℝ) < 1 + (m : ℝ) := by positivity
    push_cast
    field_simp [ne_of_gt hm]
    ring
  have hcube : Summable (fun m : ℕ => ((1 + (m : ℝ)) ^ (3 : ℕ))⁻¹) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (3 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)
    have hshift : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ (3 : ℕ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hbase
    refine hshift.congr (fun m => ?_)
    have hcast : ((m + 1 : ℕ) : ℝ) = 1 + (m : ℝ) := by push_cast; ring
    rw [hcast]
  have hsig : Summable g :=
    (summable_sigma_of_nonneg hg_nn).mpr
      ⟨fun m => (hasSum_fintype _).summable, hcube.congr (fun m => (hfiber_sum m).symm)⟩
  let emb : (Fin 3 → ℕ) → (Σ m : ℕ, Fin (m + 1) × Fin (m + 1)) :=
    fun j => ⟨j 0 + j 1 + j 2,
      (⟨j 0, Nat.lt_succ_of_le (by omega)⟩, ⟨j 1, Nat.lt_succ_of_le (by omega)⟩)⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    have hm : a 0 + a 1 + a 2 = b 0 + b 1 + b 2 := congrArg Sigma.fst h
    have h0 : a 0 = b 0 := congrArg (fun p : (Σ m : ℕ, Fin (m + 1) × Fin (m + 1)) => p.2.1.val) h
    have h1 : a 1 = b 1 := congrArg (fun p : (Σ m : ℕ, Fin (m + 1) × Fin (m + 1)) => p.2.2.val) h
    have h2 : a 2 = b 2 := by omega
    funext i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
  have hcomp : Summable (g ∘ emb) := hsig.comp_injective hemb_inj
  refine hcomp.congr (fun j => ?_)
  dsimp only [Function.comp_apply, g, emb, hermiteWeight10]
  set s : ℝ := 1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hpow : s ^ (10 : ℕ) = s ^ (5 : ℕ) * s ^ (5 : ℕ) := by ring
  rw [hpow, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 5 (ne_of_gt hs)), mul_one]

/-! ### Lower bounds for the maximum of independent Gaussians and for the coupling error -/

private lemma iid_gaussian_max_lower_bound
    (c_tail : ℝ) (hctail : 0 < c_tail)
    (bmUnitMax : ℕ → ℝ)
    (hMarkov : ∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 1 ≤ t →
      let p : ℝ := min 1 (c_tail * t⁻¹ * Real.exp (-(t ^ 2) / 2))
      (1 - (1 - p) ^ m) * t ≤ bmUnitMax m) :
    ∃ m_min : ℕ, 2 ≤ m_min ∧ ∀ m : ℕ, m_min ≤ m →
      (1 / 2 : ℝ) * Real.sqrt (Real.log (m : ℝ)) ≤ bmUnitMax m := by
  -- Take t = sqrt(log m). Then exp(-t^2/2) = m^{-1/2}, so m * p(t) >= c_tail * m^{1/2} / sqrt(log m) >= 1 for large m.
  -- Since log m <= m^{1/2} for m >= 16, m^{1/2} / sqrt(log m) >= m^{1/4}.
  set M₀ : ℕ := max 16 (Nat.ceil ((2 / c_tail) ^ 4))
  refine ⟨M₀, le_trans (by norm_num : 2 ≤ 16) (le_max_left _ _), ?_⟩
  intro m hm
  have hm16 : 16 ≤ m := le_trans (le_max_left _ _) hm
  have hm_real : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have he : Real.exp 1 ≤ (m : ℝ) := by
      have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  set t : ℝ := Real.sqrt (Real.log (m : ℝ))
  have ht_ge1 : 1 ≤ t := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog_ge1
  have ht_sq : t ^ 2 = Real.log (m : ℝ) := Real.sq_sqrt (by linarith)
  have hexp_t : Real.exp (-(t ^ 2) / 2) = ((m : ℝ) ^ (-(1 : ℝ) / 2)) := by
    rw [ht_sq, Real.rpow_def_of_pos hm_pos]
    congr 1; ring
  have hlog_le_sqrt : Real.log (m : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have h1 : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm_pos)
    have h2 : Real.log (Real.sqrt (m : ℝ)) = Real.log (m : ℝ) / 2 := by
      rw [Real.log_sqrt (le_of_lt hm_pos)]
    have h3 : 4 ≤ Real.sqrt (m : ℝ) := by
      calc (4 : ℝ) = Real.sqrt 16 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm_real
    -- log(m^{1/4}) <= m^{1/4} - 1 gives log m <= m^{1/2}
    have h4 : Real.log ((m : ℝ) ^ (1 / 4 : ℝ)) ≤ (m : ℝ) ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos _)
    rw [Real.log_rpow hm_pos] at h4
    have h4sq : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hm_pos)]
      congr 1; norm_num
    have h4ge2 : (2 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hm_real (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hl : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [← h16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      linarith
    nlinarith [h4sq]
  have ht_le_m14 : t ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hlog_le_sqrt
    have h2 : Real.sqrt (Real.sqrt (m : ℝ)) = (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hm_pos)]
      congr 1; norm_num
    rwa [h2] at h1
  have hm14_ge : 2 / c_tail ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hceil : (2 / c_tail) ^ 4 ≤ (m : ℝ) := by
      have h1 : Nat.ceil ((2 / c_tail) ^ 4) ≤ m := le_trans (le_max_right _ _) hm
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hpow := Real.rpow_le_rpow (by positivity) hceil (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hl : ((2 / c_tail) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 2 / c_tail := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hl] at hpow
  set p : ℝ := min 1 (c_tail * t⁻¹ * Real.exp (-(t ^ 2) / 2))
  have hp_nn : 0 ≤ p := le_min zero_le_one (by positivity)
  have hp_le1 : p ≤ 1 := min_le_left _ _
  have hmp_ge1 : (1 : ℝ) ≤ (m : ℝ) * p := by
    by_cases hmin : c_tail * t⁻¹ * Real.exp (-(t ^ 2) / 2) ≤ 1
    · have hp_eq : p = c_tail * t⁻¹ * Real.exp (-(t ^ 2) / 2) := min_eq_right hmin
      rw [hp_eq, hexp_t]
      have hdiv : (m : ℝ) * (c_tail * t⁻¹ * (m : ℝ) ^ (-(1 : ℝ) / 2)) =
          c_tail * ((m : ℝ) ^ (1 / 2 : ℝ) / t) := by
        have h1 : (m : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 2) = (m : ℝ) ^ (1 / 2 : ℝ) := by
          have h1' : (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 2) = (m : ℝ) ^ (1 + (-(1 : ℝ) / 2)) :=
            (Real.rpow_add hm_pos 1 (-(1 : ℝ) / 2)).symm
          rw [Real.rpow_one] at h1'
          rw [h1']; congr 1; norm_num
        calc (m : ℝ) * (c_tail * t⁻¹ * (m : ℝ) ^ (-(1 : ℝ) / 2))
            = c_tail * (((m : ℝ) * (m : ℝ) ^ (-(1 : ℝ) / 2)) / t) := by ring
          _ = c_tail * ((m : ℝ) ^ (1 / 2 : ℝ) / t) := by rw [h1]
      rw [hdiv]
      have hm12 : (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hm_pos]; congr 1; norm_num
      have hquot : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) / t := by
        rw [le_div_iff₀ (by linarith : 0 < t), hm12]
        exact mul_le_mul_of_nonneg_left ht_le_m14 (by positivity)
      have hge2 : (2 : ℝ) ≤ c_tail * (m : ℝ) ^ (1 / 4 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hm14_ge (le_of_lt hctail)
        have hl : c_tail * (2 / c_tail) = 2 := mul_div_cancel₀ 2 (ne_of_gt hctail)
        linarith
      linarith [mul_le_mul_of_nonneg_left hquot (le_of_lt hctail)]
    · have hp_eq : p = 1 := min_eq_left (le_of_not_ge hmin)
      rw [hp_eq, mul_one]; linarith
  have h1mp : (1 - p) ^ m ≤ 1 / 2 := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have h2 : (1 - p) ^ m ≤ Real.exp (-((m : ℝ) * p)) := by
      calc (1 - p) ^ m ≤ (Real.exp (-p)) ^ m := pow_le_pow_left₀ (by linarith) h1 m
        _ = Real.exp ((m : ℝ) * (-p)) := (Real.exp_nat_mul (-p) m).symm
        _ = Real.exp (-((m : ℝ) * p)) := by ring_nf
    have h3 : Real.exp (-((m : ℝ) * p)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    exact le_trans h2 (le_trans h3 h4)
  have hmk := hMarkov m (by omega) t ht_ge1
  have hhalf : (1 / 2 : ℝ) * t ≤ (1 - (1 - p) ^ m) * t :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact le_trans hhalf hmk

private lemma eSupBoundsGround_of_isIncrementCoupling
    {T κ : ℝ} {ED_fl : ℝ → ℝ} {ED_kin : ℝ → ℝ → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X_kin X_fl : Ω → HermitePath4} {E_sup : Ω → ℝ}
    (hc : IsIncrementCoupling T κ ED_fl ED_kin Ω μ X_kin X_fl E_sup)
    (ω : Ω) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    |X_kin ω t 0 tempCoord - X_fl ω t 0 tempCoord| ≤ E_sup ω := by
  have hfin := hc.eSupBoundsFinset ω t ht0 htT {(0 : Fin 3 → ℕ)}
  simp only [Finset.sum_singleton] at hfin
  have hw0 : hermiteWeight10 (0 : Fin 3 → ℕ) = 1 := by
    simp [hermiteWeight10]
  rw [hw0, one_mul] at hfin
  have hle_sum : (X_kin ω t 0 tempCoord - X_fl ω t 0 tempCoord) ^ 2 ≤
      ∑ c : Fin 4, (X_kin ω t 0 c - X_fl ω t 0 c) ^ 2 :=
    Finset.single_le_sum (f := fun c : Fin 4 => (X_kin ω t 0 c - X_fl ω t 0 c) ^ 2)
      (fun c _ => sq_nonneg _) (Finset.mem_univ tempCoord)
  calc |X_kin ω t 0 tempCoord - X_fl ω t 0 tempCoord|
      = Real.sqrt ((X_kin ω t 0 tempCoord - X_fl ω t 0 tempCoord) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∑ c : Fin 4, (X_kin ω t 0 c - X_fl ω t 0 c) ^ 2) := Real.sqrt_le_sqrt hle_sum
    _ ≤ E_sup ω := hfin

private lemma marginal_to_coupling_of_isIncrementCoupling
    {T κ ℓ : ℝ} {ED_fl : ℝ → ℝ} {ED_kin : ℝ → ℝ → ℝ}
    (hℓ : 0 < ℓ) (hℓT : ℓ ≤ T)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X_kin X_fl : Ω → HermitePath4} {E_sup : Ω → ℝ}
    (hc : IsIncrementCoupling T κ ED_fl ED_kin Ω μ X_kin X_fl E_sup) :
    ED_fl ℓ - ED_kin κ ℓ ≤ 2 * Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ) := by
  have := hc.isProb
  have hpt : ∀ ω : Ω,
      maxAbsInc T ℓ (fun t => X_fl ω t 0 tempCoord) - maxAbsInc T ℓ (fun t => X_kin ω t 0 tempCoord) ≤ 2 * E_sup ω := by
    intro ω
    unfold maxAbsInc
    split_ifs with hm
    · have hne : (Finset.range (Nat.floor (T / ℓ))).Nonempty :=
        Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm)
      have hle_sup : (Finset.range (Nat.floor (T / ℓ))).sup' hne
          (fun k => |X_fl ω (((k : ℝ) + 1) * ℓ) 0 tempCoord - X_fl ω ((k : ℝ) * ℓ) 0 tempCoord|) ≤
          (Finset.range (Nat.floor (T / ℓ))).sup' hne
            (fun k => |X_kin ω (((k : ℝ) + 1) * ℓ) 0 tempCoord - X_kin ω ((k : ℝ) * ℓ) 0 tempCoord|) +
          2 * E_sup ω := by
        refine Finset.sup'_le hne _ (fun k hk => ?_)
        have hk_lt : k < Nat.floor (T / ℓ) := Finset.mem_range.mp hk
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ T / ℓ :=
          le_trans (Nat.cast_le.mpr (Nat.succ_le_of_lt hk_lt))
            (Nat.floor_le (div_nonneg (le_trans (le_of_lt hℓ) hℓT) (le_of_lt hℓ)))
        have ht1_nn : 0 ≤ (k : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hℓ)
        have ht2_nn : 0 ≤ ((k : ℝ) + 1) * ℓ := mul_nonneg (by positivity) (le_of_lt hℓ)
        have ht2_le : ((k : ℝ) + 1) * ℓ ≤ T := by
          have h1 : ((k : ℝ) + 1) ≤ T / ℓ := by push_cast at hk1_le; exact hk1_le
          exact (le_div_iff₀ hℓ).mp h1
        have ht1_le : (k : ℝ) * ℓ ≤ T := by nlinarith
        have hb1 := eSupBoundsGround_of_isIncrementCoupling hc ω ht1_nn ht1_le
        have hb2 := eSupBoundsGround_of_isIncrementCoupling hc ω ht2_nn ht2_le
        have htri : |X_fl ω (((k : ℝ) + 1) * ℓ) 0 tempCoord - X_fl ω ((k : ℝ) * ℓ) 0 tempCoord| ≤
            |X_kin ω (((k : ℝ) + 1) * ℓ) 0 tempCoord - X_kin ω ((k : ℝ) * ℓ) 0 tempCoord| + 2 * E_sup ω := by
          have hrew : X_fl ω (((k : ℝ) + 1) * ℓ) 0 tempCoord - X_fl ω ((k : ℝ) * ℓ) 0 tempCoord =
              (X_kin ω (((k : ℝ) + 1) * ℓ) 0 tempCoord - X_kin ω ((k : ℝ) * ℓ) 0 tempCoord) +
              ((X_fl ω (((k : ℝ) + 1) * ℓ) 0 tempCoord - X_kin ω (((k : ℝ) + 1) * ℓ) 0 tempCoord) +
               (X_kin ω ((k : ℝ) * ℓ) 0 tempCoord - X_fl ω ((k : ℝ) * ℓ) 0 tempCoord)) := by ring
          have h1 := abs_add_le (X_kin ω (((k : ℝ) + 1) * ℓ) 0 tempCoord - X_kin ω ((k : ℝ) * ℓ) 0 tempCoord)
            ((X_fl ω (((k : ℝ) + 1) * ℓ) 0 tempCoord - X_kin ω (((k : ℝ) + 1) * ℓ) 0 tempCoord) +
             (X_kin ω ((k : ℝ) * ℓ) 0 tempCoord - X_fl ω ((k : ℝ) * ℓ) 0 tempCoord))
          have h2 := abs_add_le
            (X_fl ω (((k : ℝ) + 1) * ℓ) 0 tempCoord - X_kin ω (((k : ℝ) + 1) * ℓ) 0 tempCoord)
            (X_kin ω ((k : ℝ) * ℓ) 0 tempCoord - X_fl ω ((k : ℝ) * ℓ) 0 tempCoord)
          rw [abs_sub_comm (X_fl ω (((k : ℝ) + 1) * ℓ) 0 tempCoord) (X_kin ω (((k : ℝ) + 1) * ℓ) 0 tempCoord)] at h2
          rw [hrew]; linarith
        have hsup_ge : |X_kin ω (((k : ℝ) + 1) * ℓ) 0 tempCoord - X_kin ω ((k : ℝ) * ℓ) 0 tempCoord| ≤
            (Finset.range (Nat.floor (T / ℓ))).sup' hne
              (fun j : ℕ => |X_kin ω (((j : ℝ) + 1) * ℓ) 0 tempCoord - X_kin ω ((j : ℝ) * ℓ) 0 tempCoord|) :=
          Finset.le_sup' (f := fun j : ℕ => |X_kin ω (((j : ℝ) + 1) * ℓ) 0 tempCoord - X_kin ω ((j : ℝ) * ℓ) 0 tempCoord|) hk
        linarith
      linarith
    · linarith [hc.eSupNonneg ω]
  have hint_le : ED_fl ℓ - ED_kin κ ℓ ≤ 2 * ∫ ω, E_sup ω ∂μ := by
    rw [← hc.flMarginalMatch ℓ hℓ hℓT, ← hc.kinMarginalMatch ℓ hℓ hℓT,
        ← integral_sub (hc.flIncIntegrable ℓ hℓ hℓT) (hc.kinIncIntegrable ℓ hℓ hℓT),
        ← integral_const_mul]
    exact integral_mono ((hc.flIncIntegrable ℓ hℓ hℓT).sub (hc.kinIncIntegrable ℓ hℓ hℓT))
      (hc.eSupIntegrable.const_mul 2) hpt
  have hcs : ∫ ω, E_sup ω ∂μ ≤ Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ) := by
    set m := ∫ ω, E_sup ω ∂μ
    have hm_nn : 0 ≤ m := integral_nonneg hc.eSupNonneg
    have hvar_nn : 0 ≤ ∫ ω, (E_sup ω - m) ^ 2 ∂μ := integral_nonneg (fun ω => sq_nonneg _)
    have hexp : (fun ω => (E_sup ω - m) ^ 2) =
        fun ω => (E_sup ω) ^ 2 - (2 * m) * E_sup ω + m ^ 2 := by funext ω; ring
    have h1 : Integrable (fun ω => (E_sup ω) ^ 2) μ := hc.eSupSqIntegrable
    have h2 : Integrable (fun ω => (2 * m) * E_sup ω) μ := hc.eSupIntegrable.const_mul (2 * m)
    have h12 : Integrable (fun ω => (E_sup ω) ^ 2 - (2 * m) * E_sup ω) μ := h1.sub h2
    rw [hexp, integral_add h12 (integrable_const (m ^ 2)), integral_sub h1 h2,
        integral_const_mul, integral_const, probReal_univ, one_smul] at hvar_nn
    have hsq_le : m ^ 2 ≤ ∫ ω, (E_sup ω) ^ 2 ∂μ := by linarith
    calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm_nn).symm
      _ ≤ Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ) := Real.sqrt_le_sqrt hsq_le
  linarith

theorem coupling_lower_bound_core_proof
    (T κ₁ σ_bm C_rem C_kin c_tail : ℝ)
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hσ : 0 < σ_bm) (hCrem : 0 ≤ C_rem) (hCkin : 0 ≤ C_kin)
    (hctail : 0 < c_tail)
    (ED_fl : ℝ → ℝ) (ED_kin : ℝ → ℝ → ℝ) (bmUnitMax : ℕ → ℝ) (remMaxInc : ℝ → ℝ)
    (hMarkov : ∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 1 ≤ t →
      let p : ℝ := min 1 (c_tail * t⁻¹ * Real.exp (-(t ^ 2) / 2))
      (1 - (1 - p) ^ m) * t ≤ bmUnitMax m)
    (hDecomp : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
      let m₀ : ℕ := Nat.floor (T / ℓ)
      ED_fl ℓ ≥ σ_bm * Real.sqrt ℓ * bmUnitMax m₀ - remMaxInc ℓ ∧
      remMaxInc ℓ ≤ C_rem * ℓ * Real.sqrt (Real.log (m₀ : ℝ)) ∧
      ED_kin κ ℓ ≤ C_kin * (ℓ / κ) * Real.sqrt (Real.log (m₀ : ℝ))) :
    (∃ m_min : ℕ, 2 ≤ m_min ∧ ∀ m : ℕ, m_min ≤ m →
      (1 / 2 : ℝ) * Real.sqrt (Real.log (m : ℝ)) ≤ bmUnitMax m) ∧
    (∃ c_T κ_star : ℝ, 0 < c_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsIncrementCoupling T κ ED_fl ED_kin Ω μ X_kin X_fl E_sup →
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ)) := by
  obtain ⟨m_min, hm_min2, hm_bound⟩ := iid_gaussian_max_lower_bound c_tail hctail bmUnitMax hMarkov
  refine ⟨⟨m_min, hm_min2, hm_bound⟩, ?_⟩
  set c_bm : ℝ := σ_bm / 2
  have hcbm : 0 < c_bm := by dsimp [c_bm]; positivity
  set α : ℝ := min 1 ((c_bm / (4 * (C_kin + 1))) ^ 2)
  have hα_pos : 0 < α := lt_min zero_lt_one (by positivity)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hsqrtα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hsqrtα_bound : Real.sqrt α ≤ c_bm / (4 * (C_kin + 1)) := by
    calc Real.sqrt α ≤ Real.sqrt ((c_bm / (4 * (C_kin + 1))) ^ 2) :=
          Real.sqrt_le_sqrt (min_le_right _ _)
      _ = c_bm / (4 * (C_kin + 1)) := Real.sqrt_sq (by positivity)
  set κ_mmin : ℝ := Real.sqrt (T / (2 * α * (m_min : ℝ)))
  have hκmmin_pos : 0 < κ_mmin := Real.sqrt_pos.mpr (by
    have : (0 : ℝ) < (m_min : ℝ) := by exact_mod_cast (by omega : 0 < m_min)
    positivity)
  set κ_star : ℝ :=
    min κ₁ (min (min (min (1 / 2) (Real.sqrt (T / (4 * α)))) κ_mmin)
      (min (T / (2 * α)) (c_bm / (4 * (C_rem + 1) * Real.sqrt α))))
  have hκs_pos : 0 < κ_star := by
    dsimp [κ_star]
    exact lt_min hκ₁ (lt_min (lt_min (lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))) hκmmin_pos)
      (lt_min (by positivity) (by positivity)))
  have hκs_le1 : κ_star ≤ κ₁ := min_le_left _ _
  refine ⟨c_bm * Real.sqrt α / 4, κ_star, by positivity, hκs_pos, hκs_le1, ?_⟩
  intro κ hκ hκle Ω _ μ X_kin X_fl E_sup hc
  have hκ_le_κ₁ : κ ≤ κ₁ := le_trans hκle hκs_le1
  have hκ_le_sqrt : κ ≤ Real.sqrt (T / (4 * α)) :=
    le_trans hκle (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
  have hκ_le_mmin : κ ≤ κ_mmin :=
    le_trans hκle (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hκ_le_T2α : κ ≤ T / (2 * α) :=
    le_trans hκle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hκ_le_rem : κ ≤ c_bm / (4 * (C_rem + 1) * Real.sqrt α) :=
    le_trans hκle (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  set ℓ : ℝ := α * κ ^ 2
  have hℓ_pos : 0 < ℓ := by dsimp [ℓ]; positivity
  have hℓ_le_κ2 : ℓ ≤ κ ^ 2 := by dsimp [ℓ]; nlinarith [sq_nonneg κ]
  have h4ℓ_le_T : 4 * ℓ ≤ T := by
    have hsq : κ ^ 2 ≤ T / (4 * α) := by
      calc κ ^ 2 ≤ (Real.sqrt (T / (4 * α))) ^ 2 :=
            pow_le_pow_left₀ (le_of_lt hκ) hκ_le_sqrt 2
        _ = T / (4 * α) := Real.sq_sqrt (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * α)
    have hrhs : 4 * α * (T / (4 * α)) = T := mul_div_cancel₀ T (by positivity)
    dsimp [ℓ]; linarith
  have hℓ_le_T : ℓ ≤ T := by linarith
  have htri := marginal_to_coupling_of_isIncrementCoupling hℓ_pos hℓ_le_T hc
  have hdec := hDecomp κ ℓ hκ hκ_le_κ₁ hℓ_pos hℓ_le_κ2 h4ℓ_le_T
  set m₀_nat : ℕ := Nat.floor (T / ℓ)
  set m₀ : ℝ := (m₀_nat : ℝ)
  have hTdiv_ge4 : 4 ≤ T / ℓ := by rw [le_div_iff₀ hℓ_pos]; linarith
  have hm₀_ge_half : T / (2 * ℓ) ≤ m₀ := by
    have hfl : T / ℓ - 1 < m₀ := Nat.sub_one_lt_floor (T / ℓ)
    have h2 : T / (2 * ℓ) ≤ T / ℓ - 1 := by
      have : T / (2 * ℓ) = (T / ℓ) / 2 := by ring
      linarith
    linarith
  have hm₀_ge_mmin : m_min ≤ m₀_nat := by
    have hsq : κ ^ 2 ≤ T / (2 * α * (m_min : ℝ)) := by
      calc κ ^ 2 ≤ κ_mmin ^ 2 := pow_le_pow_left₀ (le_of_lt hκ) hκ_le_mmin 2
        _ = T / (2 * α * (m_min : ℝ)) := Real.sq_sqrt (by
            have : (0 : ℝ) < (m_min : ℝ) := by exact_mod_cast (by omega : 0 < m_min)
            positivity)
    have hm_pos' : (0 : ℝ) < (m_min : ℝ) := by exact_mod_cast (by omega : 0 < m_min)
    have hmul : 2 * ℓ * (m_min : ℝ) ≤ T := by
      have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * α * (m_min : ℝ))
      have hr : 2 * α * (m_min : ℝ) * (T / (2 * α * (m_min : ℝ))) = T :=
        mul_div_cancel₀ T (by positivity)
      dsimp [ℓ]; linarith
    have hge : (m_min : ℝ) ≤ T / (2 * ℓ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact Nat.cast_le.mp (le_trans hge hm₀_ge_half)
  have hbm_ge : (1 / 2 : ℝ) * Real.sqrt (Real.log m₀) ≤ bmUnitMax m₀_nat :=
    hm_bound m₀_nat hm₀_ge_mmin
  have hfl_ge : (c_bm * Real.sqrt ℓ - C_rem * ℓ) * Real.sqrt (Real.log m₀) ≤ ED_fl ℓ := by
    have h1 : c_bm * Real.sqrt ℓ * Real.sqrt (Real.log m₀) ≤ σ_bm * Real.sqrt ℓ * bmUnitMax m₀_nat := by
      have hmul := mul_le_mul_of_nonneg_left hbm_ge (by positivity : 0 ≤ σ_bm * Real.sqrt ℓ)
      have hl : σ_bm * Real.sqrt ℓ * ((1 / 2 : ℝ) * Real.sqrt (Real.log m₀)) =
          c_bm * Real.sqrt ℓ * Real.sqrt (Real.log m₀) := by dsimp [c_bm]; ring
      linarith
    linarith [hdec.1, hdec.2.1]
  have h1div_le_m₀ : 1 / κ ≤ m₀ := by
    have hstep : 1 / κ ≤ T / (2 * ℓ) := by
      have hcalc : T / (2 * ℓ) = (T / (2 * α)) / κ * (1 / κ) := by
        dsimp [ℓ]; field_simp [ne_of_gt hα_pos, ne_of_gt hκ]
      have hge1 : 1 ≤ (T / (2 * α)) / κ := by rw [one_le_div hκ]; exact hκ_le_T2α
      calc 1 / κ = 1 * (1 / κ) := (one_mul _).symm
        _ ≤ (T / (2 * α)) / κ * (1 / κ) := mul_le_mul_of_nonneg_right hge1 (by positivity)
        _ = T / (2 * ℓ) := hcalc.symm
    exact le_trans hstep hm₀_ge_half
  have hsqrt_log_le : Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (Real.log m₀) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) h1div_le_m₀)
  have hsqrt_ℓ : Real.sqrt ℓ = Real.sqrt α * κ := by
    dsimp [ℓ]; rw [Real.sqrt_mul (le_of_lt hα_pos), Real.sqrt_sq (le_of_lt hκ)]
  have hkin_term : C_kin * α ≤ (c_bm / 4) * Real.sqrt α := by
    have h1 : (C_kin + 1) * Real.sqrt α ≤ c_bm / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hsqrtα_bound (by positivity : (0 : ℝ) ≤ C_kin + 1)
      have hr : (C_kin + 1) * (c_bm / (4 * (C_kin + 1))) = c_bm / 4 := by
        field_simp [show C_kin + 1 ≠ 0 by linarith]
      linarith
    have h2 : C_kin * Real.sqrt α ≤ c_bm / 4 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hsqrtα_pos)
    have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt (le_of_lt hα_pos)
    nlinarith
  have hrem_term : C_rem * α * κ ≤ (c_bm / 4) * Real.sqrt α := by
    have h1 : (C_rem + 1) * Real.sqrt α * κ ≤ c_bm / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hκ_le_rem
        (by positivity : (0 : ℝ) ≤ (C_rem + 1) * Real.sqrt α)
      have hr : (C_rem + 1) * Real.sqrt α * (c_bm / (4 * (C_rem + 1) * Real.sqrt α)) = c_bm / 4 := by
        field_simp [show C_rem + 1 ≠ 0 by linarith, ne_of_gt hsqrtα_pos]
      linarith
    have h2 : C_rem * Real.sqrt α * κ ≤ c_bm / 4 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hsqrtα_pos)
    have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt (le_of_lt hα_pos)
    nlinarith
  have hcoeff_ge : (c_bm * Real.sqrt α / 2) * κ ≤
      c_bm * Real.sqrt ℓ - C_rem * ℓ - C_kin * (ℓ / κ) := by
    have hℓ_div : ℓ / κ = α * κ := by dsimp [ℓ]; field_simp [ne_of_gt hκ]
    rw [hsqrt_ℓ, hℓ_div]
    have hdiff : c_bm * (Real.sqrt α * κ) - C_rem * (α * κ ^ 2) - C_kin * (α * κ) =
        (c_bm * Real.sqrt α - C_rem * α * κ - C_kin * α) * κ := by ring
    change (c_bm * Real.sqrt α / 2) * κ ≤
      c_bm * (Real.sqrt α * κ) - C_rem * (α * κ ^ 2) - C_kin * (α * κ)
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hκ)
  have hdiff_ge : (c_bm * Real.sqrt α / 2) * κ * Real.sqrt (Real.log (1 / κ)) ≤
      ED_fl ℓ - ED_kin κ ℓ := by
    have h1 : (c_bm * Real.sqrt ℓ - C_rem * ℓ - C_kin * (ℓ / κ)) * Real.sqrt (Real.log m₀) ≤
        ED_fl ℓ - ED_kin κ ℓ := by linarith [hfl_ge, hdec.2.2]
    have h2 : (c_bm * Real.sqrt α / 2) * κ * Real.sqrt (Real.log (1 / κ)) ≤
        (c_bm * Real.sqrt α / 2) * κ * Real.sqrt (Real.log m₀) :=
      mul_le_mul_of_nonneg_left hsqrt_log_le (by positivity)
    have h3 : (c_bm * Real.sqrt α / 2) * κ * Real.sqrt (Real.log m₀) ≤
        (c_bm * Real.sqrt ℓ - C_rem * ℓ - C_kin * (ℓ / κ)) * Real.sqrt (Real.log m₀) :=
      mul_le_mul_of_nonneg_right hcoeff_ge (Real.sqrt_nonneg _)
    exact le_trans h2 (le_trans h3 h1)
  linarith

/-! ### Lemma 6.2 and Theorem 6.1 for a record `FluidSystem` -/

theorem flu_energy_proof (F : FluidSystem) :
    ∃ δ C_T C_br κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < C_br ∧ 0 < κ_e ∧ κ_e ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_e →
        (∀ d : F.AdjointData,
          F.HasUniqueEnergySol δ κ d ∧
          (∀ τ : ℝ, 0 ≤ τ → τ ≤ F.adjTime d →
            F.eHM1 κ d τ + δ * F.eQHvarpi κ d τ ≤
              C_T * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) +
                F.intSourcePR d + κ ^ 2 * F.intSourceQR d)) ∧
          (κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 (F.adjTime d), (F.dVM1 κ d τ + δ * F.dVvarpi κ d τ) ≤
            C_T * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) +
              F.intSourcePR d + κ ^ 2 * F.intSourceQR d)) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ F.T → ∀ h : F.BracketTest,
          F.bracketVal κ s h ≤ C_br * (κ ^ 2)⁻¹ * F.qVvarpiSq h) ∧
        (∀ f : F.EnergyTest, F.fieldVarSup κ f ≤ C_T * (F.testHM1Sq f + δ * F.testQHvarpiSq f)) := by
  obtain ⟨δ, C_E, κ_0, hδ, hCE, hκ0, hclose⟩ :=
    two_weight_energy_gronwall_closure_proof F.T F.b_coer F.C_coer F.C_p1 F.C_p2 F.C_p3
      F.hT F.hb_coer F.hC_coer F.hC_p1 F.hC_p2 F.hC_p3
  obtain ⟨C_br, hCbr, hbr⟩ := F.bracketBound
  obtain ⟨C_cov, hCcov, hcov⟩ := F.fieldVarFromMildCov
  set C_T : ℝ := max (max C_E (C_cov * (1 + 2 / δ) * C_E)) (C_cov * (1 + 1 / δ))
  have hCT_pos : 0 < C_T := lt_of_lt_of_le hCE (le_trans (le_max_left _ _) (le_max_left _ _))
  set κ_e : ℝ := min F.κ₁ κ_0
  have hκe_pos : 0 < κ_e := lt_min F.hκ₁ hκ0
  refine ⟨δ, C_T, C_br, κ_e, hδ, hCT_pos, hCbr, hκe_pos, min_le_left _ _, ?_⟩
  intro κ hκ hκle
  have hκ1 : κ ≤ F.κ₁ := le_trans hκle (min_le_left _ _)
  have hκ0' : κ ≤ κ_0 := le_trans hκle (min_le_right _ _)
  have hAdjointSmooth : ∀ d : F.AdjointData, F.IsSmoothData d →
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ F.adjTime d →
        F.eHM1 κ d τ + δ * F.eQHvarpi κ d τ ≤
          C_E * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) +
            F.intSourcePR d + κ ^ 2 * F.intSourceQR d)) ∧
      (κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 (F.adjTime d), (F.dVM1 κ d τ + δ * F.dVvarpi κ d τ) ≤
        C_E * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) +
          F.intSourcePR d + κ ^ 2 * F.intSourceQR d) := by
    intro d hsm
    obtain ⟨he0, hq0, hnn, hd1i, hd2i, hsPi, hsQi, hsPeq, hsQeq, hdiff⟩ :=
      F.energyDiffSystem κ hκ hκ1 d hsm
    have hcl := hclose κ (F.adjTime d) (F.eHM1 κ d) (F.eQHvarpi κ d) (F.dVM1 κ d) (F.dVvarpi κ d)
      (F.srcPR d) (F.srcQR_VM d) (F.srcQR_Vvarpi d) hκ hκ0' (F.hAdjTimePos d) (F.hAdjTimeLe d)
      (fun τ hτ => hnn τ hτ.1 hτ.2) hd1i hd2i hsPi hsQi (fun τ hτ => hdiff τ hτ.1 hτ.2)
    rw [he0, hq0, hsPeq, hsQeq] at hcl
    exact ⟨fun τ h0 hle => hcl.1 τ ⟨h0, hle⟩, hcl.2⟩
  have hComp := F.completionFromSmoothData δ C_E κ hδ hCE hκ hκ1 F.isSmoothData_dense hAdjointSmooth
  refine ⟨?_, ?_, ?_⟩
  · intro d
    have hCE_le_CT : C_E ≤ C_T := le_trans (le_max_left _ _) (le_max_left _ _)
    obtain ⟨hsol, hnn, _, _, ht1nn, ht2nn, hE_all, hD_all⟩ := hComp d
    have hRHS_nn : 0 ≤ (F.termHM1Sq d + δ * F.termQHvarpiSq d) +
        F.intSourcePR d + κ ^ 2 * F.intSourceQR d := by
      have h0 := hE_all 0 le_rfl (le_of_lt (F.hAdjTimePos d))
      have hE0_nn : 0 ≤ F.eHM1 κ d 0 + δ * F.eQHvarpi κ d 0 :=
        add_nonneg (hnn 0 le_rfl (le_of_lt (F.hAdjTimePos d))).1
          (mul_nonneg (le_of_lt hδ) (hnn 0 le_rfl (le_of_lt (F.hAdjTimePos d))).2.1)
      have : 0 ≤ C_E * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) +
          F.intSourcePR d + κ ^ 2 * F.intSourceQR d) := le_trans hE0_nn h0
      exact nonneg_of_mul_nonneg_right this hCE
    have h1 : ∀ τ : ℝ, 0 ≤ τ → τ ≤ F.adjTime d →
        F.eHM1 κ d τ + δ * F.eQHvarpi κ d τ ≤
          C_T * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) +
            F.intSourcePR d + κ ^ 2 * F.intSourceQR d) :=
      fun τ h0 hle => le_trans (hE_all τ h0 hle) (mul_le_mul_of_nonneg_right hCE_le_CT hRHS_nn)
    have h2 : (κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 (F.adjTime d), (F.dVM1 κ d τ + δ * F.dVvarpi κ d τ) ≤
        C_T * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) +
          F.intSourcePR d + κ ^ 2 * F.intSourceQR d) :=
      le_trans hD_all (mul_le_mul_of_nonneg_right hCE_le_CT hRHS_nn)
    exact ⟨hsol, h1, h2⟩
  · intro s hs hsT h
    exact hbr κ hκ hκ1 s hs hsT h
  · intro f
    apply F.fieldVarSup_le_of_bound κ hκ hκ1 f
    intro t ht0 htT
    obtain ⟨hfv0, hfv_pos⟩ := hcov κ hκ hκ1 f
    by_cases htzero : t = 0
    · subst htzero
      obtain ⟨_, _, _, _, ht1nn, ht2nn, _, _⟩ := hComp (F.homAdjoint F.T f)
      obtain ⟨_, ht1, ht2, _, _⟩ := F.homAdjointData F.T F.hT le_rfl f
      rw [ht1] at ht1nn
      rw [ht2] at ht2nn
      have h1 : F.testHM1Sq f + F.testQHvarpiSq f ≤ (1 + 1 / δ) * (F.testHM1Sq f + δ * F.testQHvarpiSq f) := by
        have hδinv : (1 / δ) * (δ * F.testQHvarpiSq f) = F.testQHvarpiSq f := by
          field_simp [ne_of_gt hδ]
        have h1' : (1 + 1 / δ) * (F.testHM1Sq f + δ * F.testQHvarpiSq f) =
            F.testHM1Sq f + (1 / δ) * F.testHM1Sq f + δ * F.testQHvarpiSq f + F.testQHvarpiSq f := by
          have : (1 + 1 / δ) * (F.testHM1Sq f + δ * F.testQHvarpiSq f) =
              F.testHM1Sq f + (1 / δ) * F.testHM1Sq f + δ * F.testQHvarpiSq f +
              (1 / δ) * (δ * F.testQHvarpiSq f) := by ring
          rw [this, hδinv]
        have hnn1 : 0 ≤ (1 / δ) * F.testHM1Sq f := mul_nonneg (div_nonneg zero_le_one (le_of_lt hδ)) ht1nn
        have hnn2 : 0 ≤ δ * F.testQHvarpiSq f := mul_nonneg (le_of_lt hδ) ht2nn
        linarith
      have htest_nn : 0 ≤ F.testHM1Sq f + δ * F.testQHvarpiSq f :=
        add_nonneg ht1nn (mul_nonneg (le_of_lt hδ) ht2nn)
      calc F.fieldVarAt κ 0 f
          ≤ C_cov * (F.testHM1Sq f + F.testQHvarpiSq f) := hfv0
        _ ≤ C_cov * ((1 + 1 / δ) * (F.testHM1Sq f + δ * F.testQHvarpiSq f)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hCcov)
        _ = (C_cov * (1 + 1 / δ)) * (F.testHM1Sq f + δ * F.testQHvarpiSq f) := by ring
        _ ≤ C_T * (F.testHM1Sq f + δ * F.testQHvarpiSq f) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) htest_nn
    have ht : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
    set d := F.homAdjoint t f
    obtain ⟨htadj, ht1, ht2, hsp0, hsq0⟩ := F.homAdjointData t ht htT f
    obtain ⟨_, hnn, hd1i, hd2i, ht1nn, ht2nn, hE_all, hD_all⟩ := hComp d
    rw [htadj] at hnn hd1i hd2i hE_all hD_all
    rw [ht1, ht2, hsp0, hsq0, add_zero, mul_zero, add_zero] at hE_all hD_all
    have hE_t := hE_all t (le_of_lt ht) le_rfl
    have hnn_t := hnn t (le_of_lt ht) le_rfl
    have he1_le : F.eHM1 κ d t ≤ C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) := by
      nlinarith [hδ, hnn_t.2.1]
    have he2_le : F.eQHvarpi κ d t ≤
        (1 / δ) * C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) := by
      have h1 : δ * F.eQHvarpi κ d t ≤ C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) := by
        linarith [hnn_t.1]
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hδ))
      have hl : δ⁻¹ * (δ * F.eQHvarpi κ d t) = F.eQHvarpi κ d t := by
        field_simp [ne_of_gt hδ]
      linarith [show δ⁻¹ * (C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f)) =
          (1 / δ) * C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) by ring]
    have hd2_le : (κ ^ 2)⁻¹ * (∫ τ in Set.Icc 0 t, F.dVvarpi κ d τ) ≤
        (1 / δ) * C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) := by
      have hsplit : (∫ τ in Set.Icc 0 t, (F.dVM1 κ d τ + δ * F.dVvarpi κ d τ)) =
          (∫ τ in Set.Icc 0 t, F.dVM1 κ d τ) +
          δ * (∫ τ in Set.Icc 0 t, F.dVvarpi κ d τ) := by
        rw [integral_add hd1i (hd2i.const_mul δ), integral_const_mul]
      have hI1_nn : 0 ≤ ∫ τ in Set.Icc 0 t, F.dVM1 κ d τ :=
        setIntegral_nonneg measurableSet_Icc (fun τ hτ => (hnn τ hτ.1 hτ.2).2.2.1)
      have h1 : δ * ((κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 t, F.dVvarpi κ d τ) ≤
          C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) := by
        rw [hsplit] at hD_all
        nlinarith [inv_nonneg.mpr (sq_nonneg κ), hD_all]
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hδ))
      have hl : δ⁻¹ * (δ * ((κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 t, F.dVvarpi κ d τ)) =
          (κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 t, F.dVvarpi κ d τ := by
        field_simp [ne_of_gt hδ]
      linarith [show δ⁻¹ * (C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f)) =
          (1 / δ) * C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) by ring]
    have hfv := hfv_pos t ht htT
    dsimp only at hfv
    have hsum : F.eHM1 κ d t + F.eQHvarpi κ d t +
        (κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 t, F.dVvarpi κ d τ ≤
        (1 + 2 / δ) * C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) := by
      have h12 : (1 + 2 / δ) * C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) =
          C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) +
          (1 / δ) * C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) +
          (1 / δ) * C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f) := by ring
      linarith
    have htest_nn : 0 ≤ F.testHM1Sq f + δ * F.testQHvarpiSq f := by
      rw [← ht1, ← ht2]
      exact add_nonneg ht1nn (mul_nonneg (le_of_lt hδ) ht2nn)
    calc F.fieldVarAt κ t f
        ≤ C_cov * ((1 + 2 / δ) * C_E * (F.testHM1Sq f + δ * F.testQHvarpiSq f)) :=
          le_trans hfv (mul_le_mul_of_nonneg_left hsum (le_of_lt hCcov))
      _ = (C_cov * (1 + 2 / δ) * C_E) * (F.testHM1Sq f + δ * F.testQHvarpiSq f) := by ring
      _ ≤ C_T * (F.testHM1Sq f + δ * F.testQHvarpiSq f) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) htest_nn

theorem flu_main_convergence_proof (F : FluidSystem) :
    F.ConvergesInCH10ToNSF ∧
    (∀ L : F.SchwartzTestList, F.JointSchwartzConvergence L) ∧
    F.InitialAndFluxNoisesIndependent ∧
    F.limitInitVelIntensity = 1 ∧
    F.limitInitTempIntensity = 2 / 5 ∧
    (∀ i j k l : Fin 3, F.limitStressNoiseCov i j k l = 2 * F.ν * isotropicRank4 i j k l) ∧
    (∀ i j : Fin 3, F.limitHeatFluxNoiseCov i j = (4 * F.D / 5) * kroneckerDelta i j) := by
  obtain ⟨δ, C_T, C_br, κ_e, hδ, hCT, hCbr, hκe, _hκe1, henergy⟩ := flu_energy_proof F
  have hint : 1 / thermalHeatCapacity = 2 / 5 ∧ 2 * F.D / thermalHeatCapacity = 4 * F.D / 5 := by
    simp only [thermalHeatCapacity]; constructor <;> ring
  have hinc_short : ∀ κ ℓ : ℝ, 0 < κ → 0 ≤ ℓ → ℓ ≤ κ ^ 2 → ℓ / κ ≤ Real.sqrt ℓ := by
    intro κ ℓ hκ hℓ0 hℓk
    exact (sqrt_density_comparison_and_increment_matching_proof 1 1 0 0 0 κ ℓ F.T
      zero_le_one zero_lt_one le_rfl le_rfl hκ (le_of_lt F.hT)
      (by simp) (by simp)).2.2.1 hℓ0 hℓk
  have hinc_long : ∀ κ ℓ : ℝ, 0 < κ → κ ^ 2 ≤ ℓ → ℓ ≤ F.T →
      ℓ + Real.sqrt ℓ + κ ≤ (2 + Real.sqrt F.T) * Real.sqrt ℓ := by
    intro κ ℓ hκ hkℓ hℓT
    exact (sqrt_density_comparison_and_increment_matching_proof 1 1 0 0 0 κ ℓ F.T
      zero_le_one zero_lt_one le_rfl le_rfl hκ (le_of_lt F.hT)
      (by simp) (by simp)).2.2.2 hkℓ hℓT
  obtain ⟨hconv, hsch, hind, hv, ht, hS, hJ⟩ :=
    F.convergenceFromEnergyAndTightness ⟨δ, C_T, C_br, κ_e, hδ, hCT, hCbr, hκe, henergy⟩
      hint hinc_short hinc_long
  refine ⟨hconv, hsch, hind, hv, ?_, hS, ?_⟩
  · rw [ht, hint.1]
  · intro i j; rw [hJ i j, hint.2]

/-- Section 6.5. For large `m` the expected maximum of `|Z_1|, ..., |Z_m|`, for independent standard normal variables, is at
least `(1/2) √(log m)`. -/
theorem stdNormalMaxExpect_sqrt_log_lower_bound :
    ∃ m_min : ℕ, 2 ≤ m_min ∧
      ∀ m : ℕ, m_min ≤ m →
        (1 / 2 : ℝ) * Real.sqrt (Real.log (m : ℝ)) ≤ stdNormalMaxExpect m := by
  have hCore := coupling_lower_bound_core_proof 1 1 1 0 0 stdNormalTailConst
    zero_lt_one zero_lt_one zero_lt_one le_rfl le_rfl stdNormalTailConst_pos
    (fun ℓ => Real.sqrt ℓ * stdNormalMaxExpect (Nat.floor (1 / ℓ)))
    (fun _ _ => 0) stdNormalMaxExpect (fun _ => 0)
    stdNormalMaxExpect_markov_lower_bound
    (fun _ _ _ _ _ _ _ => ⟨by simp, by norm_num, by norm_num⟩)
  exact hCore.1

/-- Section 6.5, the upper bound in (6.5) from bounds of the coefficients. Let two random paths be continuous in the norm
(6.2). Let the difference of their coefficients with index `(j, c)` be centered Gaussian with standard deviation at most
`C (1 + |j|)^{5/2} κ`, with increments that are centered Gaussian with standard deviation at most
`C (1 + |j|)^{5/2} |t - s|^{1/2}`. Then the root mean square of `sup_{t ≤ T} ‖X_kin(t) - X_fl(t)‖_{-10}` is at most
`C_T κ √(log(1/κ))`, with `C_T` depending only on `T` and `C`. -/
theorem flu_main_coupling_rate_from_actual_gaussian_modes_proof
    {T C_chain : ℝ} (hT : 0 < T) (hCc : 0 < C_chain) :
    ∃ C_T : ℝ, 0 < C_T ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {κ : ℝ}, 0 < κ → κ ≤ (2 : ℝ)⁻¹ →
        ∀ (X_kin X_fl : Ω → HermitePath4),
          Measurable X_kin → Measurable X_fl →
          (∀ ω : Ω, ContinuousOnH10 T (X_kin ω)) →
          (∀ ω : Ω, ContinuousOnH10 T (X_fl ω)) →
          (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc 0 T,
            let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
            ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5 * κ) ^ 2 ∧
              ProbabilityTheory.HasLaw (fun ω => X_kin ω t j c - X_fl ω t j c)
                (ProbabilityTheory.gaussianReal 0 v) μ) →
          (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
            let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
            ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5) ^ 2 * |t - s| ∧
              ProbabilityTheory.HasLaw
                (fun ω => (X_kin ω t j c - X_fl ω t j c) - (X_kin ω s j c - X_fl ω s j c))
                (ProbabilityTheory.gaussianReal 0 v) μ) →
          Integrable (fun ω => (exactH10Sup T X_kin X_fl ω) ^ 2) μ ∧
          Real.sqrt (∫ ω, (exactH10Sup T X_kin X_fl ω) ^ 2 ∂μ) ≤
            C_T * κ * Real.sqrt (Real.log (1 / κ)) := by
  obtain ⟨C_ch, hCch, hChain⟩ := gaussian_process_dyadic_chaining_L2_proof
  have hsum : Summable (fun j : Fin 3 → ℕ =>
      hermiteWeight10 j * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ))) :=
    hermite_series_summable_proof
  set S_H : ℝ := ∑' j : Fin 3 → ℕ,
      hermiteWeight10 j * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ))
  have hSH_nn : 0 ≤ S_H := tsum_nonneg fun j => by simp only [hermiteWeight10]; positivity
  set C_mode : ℝ := C_ch * C_chain * (1 + Real.sqrt T)
  have hCmode : 0 < C_mode := mul_pos (mul_pos hCch hCc) (by linarith [Real.sqrt_nonneg T])
  set C_T : ℝ := 2 * C_mode * Real.sqrt (S_H + 1)
  have hCT : 0 < C_T := mul_pos (mul_pos two_pos hCmode) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨C_T, hCT, ?_⟩
  intro Ω _ μ _ κ hκ hκhalf X_kin X_fl hKm hFm hKcont hFcont hMargin hInc
  have hlog_nn : 0 ≤ Real.log (1 / κ) := by
    apply Real.log_nonneg; rw [one_le_div hκ]; linarith
  -- Per-mode, per-component L² supremum bound via gaussian_process_dyadic_chaining_L2_proof
  let S_jc : (Fin 3 → ℕ) → Fin 4 → Ω → ℝ := fun j c ω =>
    sSup ((fun t => |X_kin ω t j c - X_fl ω t j c|) '' Set.Icc 0 T)
  have hCoordBound : ∀ (j : Fin 3 → ℕ) (c : Fin 4),
      Integrable (fun ω => (S_jc j c ω) ^ 2) μ ∧
      (∫ ω, (S_jc j c ω) ^ 2 ∂μ) ≤
        C_mode ^ 2 * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ)) * κ ^ 2 * Real.log (1 / κ) := by
    intro j c
    set s : ℝ := 1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)
    have hs_pos : 0 < s := by dsimp [s]; positivity
    set A_j : ℝ := C_chain * s ^ ((5 : ℝ) / 2)
    have hAj_pos : 0 < A_j := mul_pos hCc (Real.rpow_pos_of_pos hs_pos _)
    have hCont_jc : ∀ ω, ContinuousOn (fun t => X_kin ω t j c - X_fl ω t j c) (Set.Icc 0 T) :=
      fun ω => (continuousOn_coord_of_continuousOnH10 (hKcont ω) j c).sub
        (continuousOn_coord_of_continuousOnH10 (hFcont ω) j c)
    have hCh := hChain μ T A_j κ hT hAj_pos hκ hκhalf
      (fun t ω => X_kin ω t j c - X_fl ω t j c) hCont_jc (hMargin j c) (hInc j c)
    refine ⟨hCh.1, ?_⟩
    have hRoot_le : Real.sqrt (∫ ω, (S_jc j c ω) ^ 2 ∂μ) ≤
        C_mode * s ^ ((5 : ℝ) / 2) * κ * Real.sqrt (Real.log (1 / κ)) := by
      have hEq : C_ch * A_j * (1 + Real.sqrt T) * κ * Real.sqrt (Real.log (1 / κ)) =
          C_mode * s ^ ((5 : ℝ) / 2) * κ * Real.sqrt (Real.log (1 / κ)) := by
        dsimp only [C_mode, A_j]; ring
      linarith [hCh.2]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hRoot_le 2
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
    have hrhs : (C_mode * s ^ ((5 : ℝ) / 2) * κ * Real.sqrt (Real.log (1 / κ))) ^ 2 =
        C_mode ^ 2 * s ^ (5 : ℕ) * κ ^ 2 * Real.log (1 / κ) := by
      have hs5 : (s ^ ((5 : ℝ) / 2)) ^ 2 = s ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le]
        have : ((5 : ℝ) / 2) * (2 : ℕ) = (5 : ℕ) := by norm_num
        rw [this, Real.rpow_natCast]
      rw [mul_pow, mul_pow, mul_pow, hs5, Real.sq_sqrt hlog_nn]
    linarith
  -- Pointwise domination in ℝ≥0∞: ofReal ((exactH10Sup T X_kin X_fl ω)²) ≤ ∑' j, ofReal (w_j ∑ c, (S_jc j c ω)²)
  have hPtENN : ∀ ω : Ω,
      ENNReal.ofReal ((exactH10Sup T X_kin X_fl ω) ^ 2) ≤
        ∑' j : Fin 3 → ℕ, ENNReal.ofReal (hermiteWeight10 j * ∑ c : Fin 4, (S_jc j c ω) ^ 2) := by
    intro ω
    have hDiffH10 := continuousOnH10_sub_and_dist (hKcont ω) (hFcont ω)
    have hSupSq : ENNReal.ofReal ((exactH10Sup T X_kin X_fl ω) ^ 2) =
        ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal (hermiteNormNeg10Sq (fun j c => X_kin ω t j c - X_fl ω t j c)) := by
      have hne : ((fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) '' Set.Icc 0 T).Nonempty :=
        ⟨hermiteDistNeg10 (X_kin ω 0) (X_fl ω 0), 0, ⟨le_rfl, hT.le⟩, rfl⟩
      have hBdd : BddAbove ((fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) '' Set.Icc 0 T) :=
        (isCompact_Icc.image_of_continuousOn hDiffH10.2).bddAbove
      have hSupNN : 0 ≤ exactH10Sup T X_kin X_fl ω :=
        le_trans (Real.sqrt_nonneg _) (le_csSup hBdd ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
      apply le_antisymm
      · -- By compactness exactH10Sup is attained at some t₀ ∈ [0, T]
        obtain ⟨t₀, ht₀, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT.le⟩ hDiffH10.2
        have hEqSup : exactH10Sup T X_kin X_fl ω = hermiteDistNeg10 (X_kin ω t₀) (X_fl ω t₀) := by
          apply le_antisymm
          · exact csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact hMax ht)
          · exact le_csSup hBdd ⟨t₀, ht₀, rfl⟩
        rw [hEqSup]
        have hsq : (hermiteDistNeg10 (X_kin ω t₀) (X_fl ω t₀)) ^ 2 =
            hermiteNormNeg10Sq (fun j c => X_kin ω t₀ j c - X_fl ω t₀ j c) := by
          unfold hermiteDistNeg10
          exact Real.sq_sqrt (tsum_nonneg fun j =>
            mul_nonneg (by unfold hermiteWeight10; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        rw [hsq]
        exact le_iSup (fun t : Set.Icc (0 : ℝ) T =>
          ENNReal.ofReal (hermiteNormNeg10Sq (fun j c => X_kin ω t j c - X_fl ω t j c))) ⟨t₀, ht₀⟩
      · refine iSup_le fun t => ?_
        have hle : hermiteDistNeg10 (X_kin ω t) (X_fl ω t) ≤ exactH10Sup T X_kin X_fl ω :=
          le_csSup hBdd ⟨t.1, t.2, rfl⟩
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
        have hsq' : Real.sqrt (hermiteNormNeg10Sq (fun j c => X_kin ω t j c - X_fl ω t j c)) ^ 2 =
            hermiteNormNeg10Sq (fun j c => X_kin ω t j c - X_fl ω t j c) :=
          Real.sq_sqrt (tsum_nonneg fun j =>
            mul_nonneg (by unfold hermiteWeight10; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        rw [hsq'] at hsq
        exact ENNReal.ofReal_le_ofReal hsq
    rw [hSupSq]
    refine iSup_le fun t => ?_
    have hSumT := hDiffH10.1.1 t.1 t.2
    unfold hermiteNormNeg10Sq
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j =>
      mul_nonneg (by unfold hermiteWeight10; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hSumT]
    refine ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by unfold hermiteWeight10; positivity)
    have hBddC : BddAbove ((fun u => |X_kin ω u j c - X_fl ω u j c|) '' Set.Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn
        (continuous_abs.comp_continuousOn
          ((continuousOn_coord_of_continuousOnH10 (hKcont ω) j c).sub
            (continuousOn_coord_of_continuousOnH10 (hFcont ω) j c)))).bddAbove
    have hle : |X_kin ω t j c - X_fl ω t j c| ≤ S_jc j c ω := le_csSup hBddC ⟨t.1, t.2, rfl⟩
    rw [← sq_abs (X_kin ω t j c - X_fl ω t j c)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  -- Measurability of exactH10Sup, as in the proof of isPathCoupling_exact_sup (finite sets of modes and dyadic times)
  have hSupMeas : AEMeasurable (exactH10Sup T X_kin X_fl) μ := by
    have hDistMeas : ∀ t ∈ Set.Icc 0 T,
        Measurable (fun ω : Ω => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) := by
      intro t ht
      unfold hermiteDistNeg10 hermiteNormNeg10Sq
      refine Real.continuous_sqrt.measurable.comp ?_
      let cube : ℕ → Finset (Fin 3 → ℕ) := fun N => Fintype.piFinset fun _ : Fin 3 => Finset.range (N + 1)
      refine measurable_of_tendsto_metrizable (f := fun (N : ℕ) (ω : Ω) =>
        ∑ j ∈ cube N, hermiteWeight10 j * ∑ c : Fin 4, (X_kin ω t j c - X_fl ω t j c) ^ 2) ?_ ?_
      · intro N
        refine Finset.measurable_sum (cube N) fun j _ => measurable_const.mul
          (Finset.measurable_sum Finset.univ fun c _ => ?_)
        have hk : Measurable (fun ω => X_kin ω t j c) :=
          (measurable_pi_apply c).comp ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp hKm))
        have hf : Measurable (fun ω => X_fl ω t j c) :=
          (measurable_pi_apply c).comp ((measurable_pi_apply j).comp ((measurable_pi_apply t).comp hFm))
        exact (hk.sub hf).pow_const 2
      · rw [tendsto_pi_nhds]; intro ω
        have hSum := (continuousOnH10_sub_and_dist (hKcont ω) (hFcont ω)).1.1 t ht
        have hHas := hSum.hasSum
        rw [HasSum] at hHas
        refine hHas.comp ?_
        change Tendsto cube atTop atTop
        rw [Filter.tendsto_atTop_atTop]
        intro F
        refine ⟨F.sup (fun j => max (j 0) (max (j 1) (j 2))), fun N hN j hj => ?_⟩
        have hj_le := le_trans (Finset.le_sup (f := fun j : Fin 3 → ℕ => max (j 0) (max (j 1) (j 2))) hj) hN
        rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_range]
        fin_cases i
        · exact Nat.lt_succ_of_le (le_trans (le_max_left _ _) hj_le)
        · exact Nat.lt_succ_of_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj_le)
        · exact Nat.lt_succ_of_le (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj_le)
    let dyPt : ℕ → ℕ → ℝ := fun N j => (j : ℝ) * T / (2 : ℝ) ^ N
    have hDyMem : ∀ N j, j ≤ 2 ^ N → dyPt N j ∈ Set.Icc 0 T := fun N j hj =>
      ⟨by positivity, by
        rw [div_le_iff₀ (by positivity)]
        have : (j : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hj
        nlinarith⟩
    have hGridMeas : ∀ N : ℕ, Measurable (fun ω : Ω =>
        (Finset.range (2 ^ N + 1)).sup' (by simp)
          (fun j => hermiteDistNeg10 (X_kin ω (dyPt N j)) (X_fl ω (dyPt N j)))) := by
      intro N
      have hsup : ∀ (u : Finset ℕ) (hu : u.Nonempty), (∀ j ∈ u, j ≤ 2 ^ N) →
          Measurable (fun ω : Ω => u.sup' hu
            (fun j => hermiteDistNeg10 (X_kin ω (dyPt N j)) (X_fl ω (dyPt N j)))) := by
        intro u hu hle
        induction hu using Finset.Nonempty.cons_induction with
        | singleton a =>
          simpa [Finset.sup'_singleton] using hDistMeas _ (hDyMem N a (hle a (Finset.mem_singleton_self a)))
        | cons a u ha hu ih =>
          have h1 := hDistMeas _ (hDyMem N a (hle a (Finset.mem_cons_self a u)))
          have h2 := ih (fun j hj => hle j (Finset.mem_cons_of_mem hj))
          have hEq : (fun ω : Ω => (Finset.cons a u ha).sup' (Finset.cons_nonempty ha)
              (fun j => hermiteDistNeg10 (X_kin ω (dyPt N j)) (X_fl ω (dyPt N j)))) =
              fun ω => max (hermiteDistNeg10 (X_kin ω (dyPt N a)) (X_fl ω (dyPt N a)))
                (u.sup' hu (fun j => hermiteDistNeg10 (X_kin ω (dyPt N j)) (X_fl ω (dyPt N j)))) := by
            funext ω; rw [Finset.sup'_cons (H := hu)]
          rw [hEq]; exact h1.max h2
      exact hsup (Finset.range (2 ^ N + 1)) (by simp) fun j hj => Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (measurable_of_tendsto_metrizable hGridMeas ?_).aemeasurable
    rw [tendsto_pi_nhds]; intro ω
    have hContD := (continuousOnH10_sub_and_dist (hKcont ω) (hFcont ω)).2
    have hImg_ne : ((fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) '' Set.Icc 0 T).Nonempty :=
      ⟨hermiteDistNeg10 (X_kin ω 0) (X_fl ω 0), 0, ⟨le_rfl, hT.le⟩, rfl⟩
    have hImg_bdd : BddAbove ((fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) '' Set.Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn hContD).bddAbove
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hS_lt⟩ := exists_lt_of_lt_csSup hImg_ne
      (by linarith : exactH10Sup T X_kin X_fl ω - ε / 2 < exactH10Sup T X_kin X_fl ω)
    obtain ⟨δ, hδ, hBall⟩ := Metric.continuousWithinAt_iff.mp (hContD t₀ ht₀) (ε / 2) (by linarith)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / δ)
    refine ⟨N₀, fun N hN => ?_⟩
    have h2pow : T / δ < (2 : ℝ) ^ N := by
      have h1 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
      linarith
    set j : ℕ := Nat.floor (t₀ * (2 : ℝ) ^ N / T)
    have hj_le : j ≤ 2 ^ N := by
      apply Nat.floor_le_of_le; push_cast; rw [div_le_iff₀ hT]
      nlinarith [ht₀.2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]
    have hj_mem : j ∈ Finset.range (2 ^ N + 1) := by rw [Finset.mem_range]; omega
    have hdist : dist (dyPt N j) t₀ < δ := by
      rw [Real.dist_eq]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      have hfl_le : (j : ℝ) ≤ t₀ * (2 : ℝ) ^ N / T := Nat.floor_le (by have := ht₀.1; positivity)
      have hfl_gt : t₀ * (2 : ℝ) ^ N / T - 1 < (j : ℝ) := Nat.sub_one_lt_floor _
      have hstep : T / (2 : ℝ) ^ N < δ := by rw [div_lt_iff₀ hpos]; linarith [(div_lt_iff₀ hδ).mp h2pow]
      have hle1 : dyPt N j ≤ t₀ := by dsimp [dyPt]; rw [div_le_iff₀ hpos]; linarith [(le_div_iff₀ hT).mp hfl_le]
      have hgt1 : t₀ - T / (2 : ℝ) ^ N < dyPt N j := by
        dsimp [dyPt]
        have h1 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hfl_gt hT) hpos
        have h2 : (t₀ * (2 : ℝ) ^ N / T - 1) * T / (2 : ℝ) ^ N = t₀ - T / (2 : ℝ) ^ N := by
          field_simp [hT.ne', hpos.ne']
        linarith
      rw [abs_of_nonpos (by linarith)]; linarith
    have hclose := hBall (hDyMem N j hj_le) hdist
    rw [Real.dist_eq] at hclose
    have hgrid_ge : hermiteDistNeg10 (X_kin ω (dyPt N j)) (X_fl ω (dyPt N j)) ≤
        (Finset.range (2 ^ N + 1)).sup' (by simp)
          (fun k => hermiteDistNeg10 (X_kin ω (dyPt N k)) (X_fl ω (dyPt N k))) :=
      Finset.le_sup' (f := fun k => hermiteDistNeg10 (X_kin ω (dyPt N k)) (X_fl ω (dyPt N k))) hj_mem
    have hgrid_le : (Finset.range (2 ^ N + 1)).sup' (by simp)
        (fun k => hermiteDistNeg10 (X_kin ω (dyPt N k)) (X_fl ω (dyPt N k))) ≤
        exactH10Sup T X_kin X_fl ω :=
      Finset.sup'_le _ _ fun k hk =>
        le_csSup hImg_bdd ⟨dyPt N k, hDyMem N k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), rfl⟩
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith [(abs_lt.mp hclose).1]
  -- Integrate with lintegral_tsum
  have hLintLe : (∫⁻ ω, ENNReal.ofReal ((exactH10Sup T X_kin X_fl ω) ^ 2) ∂μ) ≤
      ENNReal.ofReal ((C_T * κ * Real.sqrt (Real.log (1 / κ))) ^ 2) := by
    have hModeInt : ∀ j : Fin 3 → ℕ,
        Integrable (fun ω => hermiteWeight10 j * ∑ c : Fin 4, (S_jc j c ω) ^ 2) μ := fun j =>
      (integrable_finsetSum Finset.univ fun c _ => (hCoordBound j c).1).const_mul _
    have hModeAEM : ∀ j : Fin 3 → ℕ,
        AEMeasurable (fun ω => ENNReal.ofReal (hermiteWeight10 j * ∑ c : Fin 4, (S_jc j c ω) ^ 2)) μ :=
      fun j => ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hModeInt j).aemeasurable
    calc (∫⁻ ω, ENNReal.ofReal ((exactH10Sup T X_kin X_fl ω) ^ 2) ∂μ)
        ≤ ∫⁻ ω, ∑' j : Fin 3 → ℕ, ENNReal.ofReal (hermiteWeight10 j * ∑ c : Fin 4, (S_jc j c ω) ^ 2) ∂μ :=
          lintegral_mono hPtENN
      _ = ∑' j : Fin 3 → ℕ, ∫⁻ ω, ENNReal.ofReal (hermiteWeight10 j * ∑ c : Fin 4, (S_jc j c ω) ^ 2) ∂μ :=
          lintegral_tsum hModeAEM
      _ ≤ ∑' j : Fin 3 → ℕ, ENNReal.ofReal (hermiteWeight10 j *
            (4 * C_mode ^ 2 * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ)) * κ ^ 2 * Real.log (1 / κ))) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hModeInt j)
            (ae_of_all _ fun ω => mul_nonneg (by unfold hermiteWeight10; positivity)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_finsetSum Finset.univ fun c _ => (hCoordBound j c).1]
          refine mul_le_mul_of_nonneg_left ?_ (by unfold hermiteWeight10; positivity)
          have h4 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun c _ => (hCoordBound j c).2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
          have h4' : (4 : ℕ) * (C_mode ^ 2 * (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ 5 * κ ^ 2 * Real.log (1 / κ)) =
              4 * C_mode ^ 2 * (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ 5 * κ ^ 2 * Real.log (1 / κ) := by
            norm_num; ring
          linarith
      _ = ENNReal.ofReal (∑' j : Fin 3 → ℕ, hermiteWeight10 j *
            (4 * C_mode ^ 2 * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ)) * κ ^ 2 * Real.log (1 / κ))) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by unfold hermiteWeight10; positivity)
            ((hsum.mul_right (4 * C_mode ^ 2 * κ ^ 2 * Real.log (1 / κ))).congr fun j => by ring)]
      _ ≤ ENNReal.ofReal ((C_T * κ * Real.sqrt (Real.log (1 / κ))) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have htsum_eq : (∑' j : Fin 3 → ℕ, hermiteWeight10 j *
              (4 * C_mode ^ 2 * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ)) * κ ^ 2 * Real.log (1 / κ))) =
              S_H * (4 * C_mode ^ 2 * κ ^ 2 * Real.log (1 / κ)) := by
            rw [← tsum_mul_right]; congr 1; funext j; ring
          rw [htsum_eq]
          have hRHS : (C_T * κ * Real.sqrt (Real.log (1 / κ))) ^ 2 =
              (S_H + 1) * (4 * C_mode ^ 2 * κ ^ 2 * Real.log (1 / κ)) := by
            dsimp only [C_T]
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog_nn,
              Real.sq_sqrt (by linarith : (0 : ℝ) ≤ S_H + 1)]
            ring
          rw [hRHS]
          have hfac_nn : 0 ≤ 4 * C_mode ^ 2 * κ ^ 2 * Real.log (1 / κ) := by positivity
          nlinarith
  have hSup2_int : Integrable (fun ω => (exactH10Sup T X_kin X_fl ω) ^ 2) μ := by
    refine ⟨(hSupMeas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt hLintLe ENNReal.ofReal_lt_top
  have hInt_le : (∫ ω, (exactH10Sup T X_kin X_fl ω) ^ 2 ∂μ) ≤
      (C_T * κ * Real.sqrt (Real.log (1 / κ))) ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hSup2_int (ae_of_all _ fun _ => sq_nonneg _)]
    exact hLintLe
  refine ⟨hSup2_int, ?_⟩
  calc Real.sqrt (∫ ω, (exactH10Sup T X_kin X_fl ω) ^ 2 ∂μ)
      ≤ Real.sqrt ((C_T * κ * Real.sqrt (Real.log (1 / κ))) ^ 2) := Real.sqrt_le_sqrt hInt_le
    _ = C_T * κ * Real.sqrt (Real.log (1 / κ)) := Real.sqrt_sq (by positivity)

/-- Section 6.5, short times (6.21). Let the increments of `X_fl` over `m₀ = ⌊T/ℓ⌋` intervals of length `ℓ` be `B k + R k`, with
independent `B k` of law `N(0, σ² ℓ)` and centered Gaussian `R k` of standard deviation at most `C_r ℓ`. Let the
increments of `X_kin` be centered Gaussian with standard deviation at most `C_k ℓ/κ`. Then the expected largest increment
of `X_fl` is at least `σ √ℓ` times `E max |Z_i|` over `m₀` independent standard normal variables, minus
`E max |R k|`. The last term is at most `2 C_r ℓ √(log m₀)`, and the expected largest increment of `X_kin` is at most
`2 C_k (ℓ/κ) √(log m₀)`. -/
theorem short_time_inc_decomp_from_gaussian_increments_proof
    {Ω_fl Ω_kin : Type} [MeasurableSpace Ω_fl] [MeasurableSpace Ω_kin]
    (μ_fl : Measure Ω_fl) [IsProbabilityMeasure μ_fl]
    (μ_kin : Measure Ω_kin) [IsProbabilityMeasure μ_kin]
    {T κ ℓ σ_bm C_r C_k : ℝ}
    (_hT : 0 < T) (hκ : 0 < κ) (hℓ : 0 < ℓ) (h4ℓ : 4 * ℓ ≤ T)
    (hσ : 0 < σ_bm) (hCr : 0 < C_r) (hCk : 0 < C_k)
    (X_fl : Ω_fl → ℝ → ℝ) (X_kin : Ω_kin → ℝ → ℝ)
    (B R : Fin (Nat.floor (T / ℓ)) → Ω_fl → ℝ)
    (hDecomp : ∀ ω : Ω_fl, ∀ k : Fin (Nat.floor (T / ℓ)),
      X_fl ω (((k : ℕ) : ℝ) * ℓ + ℓ) - X_fl ω (((k : ℕ) : ℝ) * ℓ) = B k ω + R k ω)
    (hB_indep : ProbabilityTheory.iIndepFun B μ_fl)
    (hB_law : ∀ k : Fin (Nat.floor (T / ℓ)),
      ProbabilityTheory.HasLaw (B k)
        (ProbabilityTheory.gaussianReal 0 ⟨σ_bm ^ 2 * ℓ, by positivity⟩) μ_fl)
    (hR_law : ∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_r * ℓ) ^ 2 ∧
      ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) μ_fl)
    (hK_law : ∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_k * (ℓ / κ)) ^ 2 ∧
      ProbabilityTheory.HasLaw
        (fun ω => X_kin ω ((((k : ℕ) : ℝ) + 1) * ℓ) - X_kin ω (((k : ℕ) : ℝ) * ℓ))
        (ProbabilityTheory.gaussianReal 0 v) μ_kin) :
    let m₀ : ℕ := Nat.floor (T / ℓ)
    let hne : (Finset.univ : Finset (Fin m₀)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.floor_pos.mpr
        (by rw [one_le_div hℓ]; linarith)))
    let remMax : ℝ := ∫ ω, (Finset.univ : Finset (Fin m₀)).sup' hne (fun k => |R k ω|) ∂μ_fl
    (∫ ω, maxAbsInc T ℓ (X_fl ω) ∂μ_fl) ≥ σ_bm * Real.sqrt ℓ * stdNormalMaxExpect m₀ - remMax ∧
    remMax ≤ (2 * C_r) * ℓ * Real.sqrt (Real.log (m₀ : ℝ)) ∧
    (∫ ω, maxAbsInc T ℓ (X_kin ω) ∂μ_kin) ≤ (2 * C_k) * (ℓ / κ) * Real.sqrt (Real.log (m₀ : ℝ)) := by
  intro m₀ hne remMax
  have hm₀_ge4 : 4 ≤ m₀ := Nat.le_floor (by rw [le_div_iff₀ hℓ]; norm_num; linarith)
  have hm₀_pos : 0 < m₀ := by omega
  have hm₀_r_ge4 : (4 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge4
  have hlog_bound : Real.sqrt (2 * Real.log (2 * (m₀ : ℝ))) ≤ 2 * Real.sqrt (Real.log (m₀ : ℝ)) := by
    have h2m_le : 2 * (m₀ : ℝ) ≤ (m₀ : ℝ) ^ 2 := by nlinarith
    have hlog_le : Real.log (2 * (m₀ : ℝ)) ≤ 2 * Real.log (m₀ : ℝ) := by
      have h1 := Real.log_le_log (by positivity) h2m_le
      rw [Real.log_pow] at h1; simpa using h1
    calc Real.sqrt (2 * Real.log (2 * (m₀ : ℝ)))
        ≤ Real.sqrt (4 * Real.log (m₀ : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 4 * Real.sqrt (Real.log (m₀ : ℝ)) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (Real.log (m₀ : ℝ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hMaxEq : ∀ f : ℝ → ℝ, maxAbsInc T ℓ f =
      (Finset.univ : Finset (Fin m₀)).sup' hne
        (fun k => |f ((((k : ℕ) : ℝ) + 1) * ℓ) - f (((k : ℕ) : ℝ) * ℓ)|) := by
    intro f
    unfold maxAbsInc
    rw [dite_eq_left hm₀_pos]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k hk => ?_
      have hk_lt : k < m₀ := Finset.mem_range.mp hk
      exact Finset.le_sup' (f := fun j : Fin m₀ =>
        |f ((((j : ℕ) : ℝ) + 1) * ℓ) - f (((j : ℕ) : ℝ) * ℓ)|) (Finset.mem_univ (⟨k, hk_lt⟩ : Fin m₀))
    · refine Finset.sup'_le _ _ fun k _ => ?_
      exact Finset.le_sup' (f := fun j : ℕ => |f (((j : ℝ) + 1) * ℓ) - f ((j : ℝ) * ℓ)|)
        (Finset.mem_range.mpr k.2)
  set s : ℝ := σ_bm * Real.sqrt ℓ
  have hs_pos : 0 < s := mul_pos hσ (Real.sqrt_pos.mpr hℓ)
  let Z : Fin m₀ → Ω_fl → ℝ := fun k ω => s⁻¹ * B k ω
  have hZ_law : ∀ k : Fin m₀, ProbabilityTheory.HasLaw (Z k) (ProbabilityTheory.gaussianReal 0 1) μ_fl := by
    intro k
    have hMul := ProbabilityTheory.gaussianReal_const_mul (hB_law k) s⁻¹
    have hEq : ProbabilityTheory.gaussianReal (s⁻¹ * 0)
        (⟨(s⁻¹) ^ 2, sq_nonneg _⟩ * ⟨σ_bm ^ 2 * ℓ, by positivity⟩) =
        ProbabilityTheory.gaussianReal 0 1 := by
      congr 1
      · ring
      · ext; change (s⁻¹) ^ 2 * (σ_bm ^ 2 * ℓ) = 1
        dsimp only [s]
        rw [inv_pow, mul_pow, Real.sq_sqrt hℓ.le]
        field_simp [hσ.ne', hℓ.ne']
    exact hEq ▸ hMul
  have hZ_indep : ProbabilityTheory.iIndepFun Z μ_fl :=
    hB_indep.comp (fun _ x => s⁻¹ * x) (fun _ => measurable_const.mul measurable_id)
  have hMapPi : Measure.map (fun ω (k : Fin m₀) => Z k ω) μ_fl =
      Measure.pi (fun _ : Fin m₀ => ProbabilityTheory.gaussianReal 0 1) := by
    have hEqPi := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun k => (hZ_law k).aemeasurable)).mp hZ_indep
    rw [hEqPi]
    congr 1; funext k; exact (hZ_law k).map_eq
  have hSupCont : Continuous (fun x : Fin m₀ → ℝ =>
      (Finset.univ : Finset (Fin m₀)).sup' hne (fun k => |x k|)) := by
    have hgen : ∀ (u : Finset (Fin m₀)) (hu : u.Nonempty),
        Continuous (fun x : Fin m₀ → ℝ => u.sup' hu (fun k => |x k|)) := by
      intro u hu
      induction hu using Finset.Nonempty.cons_induction with
      | singleton a =>
          have h1 : (fun x : Fin m₀ → ℝ => ({a} : Finset (Fin m₀)).sup' (Finset.singleton_nonempty a) (fun k => |x k|)) =
              fun x => |x a| := by funext x; simp
          rw [h1]; exact continuous_abs.comp (continuous_apply a)
      | cons a u ha hu ih =>
        have hEq : (fun x : Fin m₀ → ℝ => (Finset.cons a u ha).sup' (Finset.cons_nonempty ha) (fun k => |x k|)) =
            fun x => max |x a| (u.sup' hu (fun k => |x k|)) := by
          funext x; exact Finset.sup'_cons hu (fun k => |x k|)
        rw [hEq]; exact (continuous_abs.comp (continuous_apply a)).max ih
    exact hgen Finset.univ hne
  have hZ_vec_aem : AEMeasurable (fun ω (k : Fin m₀) => Z k ω) μ_fl :=
    AEMeasurable.of_eval (fun k => (hZ_law k).aemeasurable)
  have hB_exp : (∫ ω, (Finset.univ : Finset (Fin m₀)).sup' hne (fun k => |B k ω|) ∂μ_fl) =
      s * stdNormalMaxExpect m₀ := by
    have hPull : (fun ω => (Finset.univ : Finset (Fin m₀)).sup' hne (fun k => |B k ω|)) =
        fun ω => s * (Finset.univ : Finset (Fin m₀)).sup' hne (fun k => |Z k ω|) := by
      funext ω
      have hEach : ∀ k : Fin m₀, |B k ω| = s * |Z k ω| := fun k => by
        dsimp only [Z]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hs_pos), ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      simp_rw [hEach]
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne (fun k => s * |Z k ω|)
      obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_eq_sup' hne (fun k => |Z k ω|)
      apply le_antisymm
      · rw [hk₀]; exact mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun k => |Z k ω|) (Finset.mem_univ k₀)) hs_pos.le
      · rw [hk₁]; exact Finset.le_sup' (f := fun k => s * |Z k ω|) (Finset.mem_univ k₁)
    rw [hPull, integral_const_mul]
    congr 1
    unfold stdNormalMaxExpect
    rw [dite_eq_left hm₀_pos, ← hMapPi,
      integral_map hZ_vec_aem hSupCont.aestronglyMeasurable]
  let vR : Fin m₀ → NNReal := fun k => Classical.choose (hR_law k)
  have hvR_le : ∀ k ∈ (Finset.univ : Finset (Fin m₀)), (vR k : ℝ) ≤ (C_r * ℓ) ^ 2 :=
    fun k _ => (Classical.choose_spec (hR_law k)).1
  have hvR_law : ∀ k ∈ (Finset.univ : Finset (Fin m₀)),
      ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 (vR k)) μ_fl :=
    fun k _ => (Classical.choose_spec (hR_law k)).2
  have hUpR := finite_gaussian_max_upper_bound_proof μ_fl Finset.univ hne (C_r * ℓ)
    (mul_pos hCr hℓ) vR hvR_le R hvR_law
  have hRemBound : remMax ≤ (2 * C_r) * ℓ * Real.sqrt (Real.log (m₀ : ℝ)) := by
    have h1 := hUpR.2.1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := mul_le_mul_of_nonneg_left hlog_bound (mul_pos hCr hℓ).le
    dsimp only [remMax]; linarith
  have hUpB := finite_gaussian_max_upper_bound_proof μ_fl Finset.univ hne s hs_pos
    (fun _ => ⟨σ_bm ^ 2 * ℓ, by positivity⟩)
    (fun _ _ => by dsimp [s]; rw [mul_pow, Real.sq_sqrt hℓ.le]; rfl)
    B (fun k _ => hB_law k)
  have hFl_int : Integrable (fun ω => maxAbsInc T ℓ (X_fl ω)) μ_fl := by
    have hAEM_fl : AEMeasurable (fun ω => maxAbsInc T ℓ (X_fl ω)) μ_fl := by
      have hEq : (fun ω => maxAbsInc T ℓ (X_fl ω)) =
          fun ω => (Finset.univ : Finset (Fin m₀)).sup' hne (fun k => |B k ω + R k ω|) := by
        funext ω; rw [hMaxEq (X_fl ω)]
        congr 1; funext k
        have h1 : (((k : ℕ) : ℝ) + 1) * ℓ = ((k : ℕ) : ℝ) * ℓ + ℓ := by ring
        rw [h1, hDecomp ω k]
      rw [hEq]
      have hVec : AEMeasurable (fun ω (k : Fin m₀) => B k ω + R k ω) μ_fl :=
        AEMeasurable.of_eval fun k => (hB_law k).aemeasurable.add (hvR_law k (Finset.mem_univ k)).aemeasurable
      exact hSupCont.measurable.comp_aemeasurable hVec
    refine Integrable.mono' (hUpB.1.add hUpR.1) hAEM_fl.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [hMaxEq (X_fl ω)]
    have hnn : 0 ≤ (Finset.univ : Finset (Fin m₀)).sup' hne
        (fun k => |X_fl ω ((((k : ℕ) : ℝ) + 1) * ℓ) - X_fl ω (((k : ℕ) : ℝ) * ℓ)|) := by
      obtain ⟨k₀, hk₀⟩ := hne
      exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun k : Fin m₀ =>
        |X_fl ω ((((k : ℕ) : ℝ) + 1) * ℓ) - X_fl ω (((k : ℕ) : ℝ) * ℓ)|) hk₀)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    refine Finset.sup'_le _ _ fun k _ => ?_
    have h1 : (((k : ℕ) : ℝ) + 1) * ℓ = ((k : ℕ) : ℝ) * ℓ + ℓ := by ring
    rw [h1, hDecomp ω k]
    calc |B k ω + R k ω| ≤ |B k ω| + |R k ω| := abs_add_le _ _
      _ ≤ (Finset.univ : Finset (Fin m₀)).sup' hne (fun j => |B j ω|) +
          (Finset.univ : Finset (Fin m₀)).sup' hne (fun j => |R j ω|) :=
          add_le_add (Finset.le_sup' (f := fun j => |B j ω|) (Finset.mem_univ k))
            (Finset.le_sup' (f := fun j => |R j ω|) (Finset.mem_univ k))
  have hFl_lower : s * stdNormalMaxExpect m₀ - remMax ≤ ∫ ω, maxAbsInc T ℓ (X_fl ω) ∂μ_fl := by
    have hPt : ∀ ω : Ω_fl,
        (Finset.univ : Finset (Fin m₀)).sup' hne (fun k => |B k ω|) ≤
          maxAbsInc T ℓ (X_fl ω) + (Finset.univ : Finset (Fin m₀)).sup' hne (fun k => |R k ω|) := by
      intro ω
      rw [hMaxEq (X_fl ω)]
      refine Finset.sup'_le _ _ fun k _ => ?_
      have h1 : (((k : ℕ) : ℝ) + 1) * ℓ = ((k : ℕ) : ℝ) * ℓ + ℓ := by ring
      have htri : |B k ω| ≤ |B k ω + R k ω| + |R k ω| := by
        have := abs_add_le (B k ω + R k ω) (-R k ω)
        simpa [abs_neg] using this
      rw [← hDecomp ω k, ← h1] at htri
      exact le_trans htri (add_le_add
        (Finset.le_sup' (f := fun j : Fin m₀ =>
          |X_fl ω ((((j : ℕ) : ℝ) + 1) * ℓ) - X_fl ω (((j : ℕ) : ℝ) * ℓ)|) (Finset.mem_univ k))
        (Finset.le_sup' (f := fun j => |R j ω|) (Finset.mem_univ k)))
    have hSumInt : Integrable (fun ω => maxAbsInc T ℓ (X_fl ω) +
        (Finset.univ : Finset (Fin m₀)).sup' hne (fun k => |R k ω|)) μ_fl := hFl_int.add hUpR.1
    have hMono := integral_mono hUpB.1 hSumInt hPt
    rw [hB_exp, integral_add hFl_int hUpR.1] at hMono
    dsimp only [remMax]; linarith
  let vK : Fin m₀ → NNReal := fun k => Classical.choose (hK_law k)
  have hvK_le : ∀ k ∈ (Finset.univ : Finset (Fin m₀)), (vK k : ℝ) ≤ (C_k * (ℓ / κ)) ^ 2 :=
    fun k _ => (Classical.choose_spec (hK_law k)).1
  have hvK_law : ∀ k ∈ (Finset.univ : Finset (Fin m₀)),
      ProbabilityTheory.HasLaw
        (fun ω => X_kin ω ((((k : ℕ) : ℝ) + 1) * ℓ) - X_kin ω (((k : ℕ) : ℝ) * ℓ))
        (ProbabilityTheory.gaussianReal 0 (vK k)) μ_kin :=
    fun k _ => (Classical.choose_spec (hK_law k)).2
  have hUpK := finite_gaussian_max_upper_bound_proof μ_kin Finset.univ hne (C_k * (ℓ / κ))
    (mul_pos hCk (div_pos hℓ hκ)) vK hvK_le
    (fun k ω => X_kin ω ((((k : ℕ) : ℝ) + 1) * ℓ) - X_kin ω (((k : ℕ) : ℝ) * ℓ)) hvK_law
  have hKinUpper : (∫ ω, maxAbsInc T ℓ (X_kin ω) ∂μ_kin) ≤
      (2 * C_k) * (ℓ / κ) * Real.sqrt (Real.log (m₀ : ℝ)) := by
    have hEq : (fun ω => maxAbsInc T ℓ (X_kin ω)) =
        fun ω => (Finset.univ : Finset (Fin m₀)).sup' hne
          (fun k => |X_kin ω ((((k : ℕ) : ℝ) + 1) * ℓ) - X_kin ω (((k : ℕ) : ℝ) * ℓ)|) :=
      funext fun ω => hMaxEq (X_kin ω)
    rw [hEq]
    have h1 := hUpK.2.1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := mul_le_mul_of_nonneg_left hlog_bound (mul_pos hCk (div_pos hℓ hκ)).le
    linarith
  exact ⟨hFl_lower, hRemBound, hKinUpper⟩

/-- Section 6.5, both bounds of (6.5) from hypotheses on one pair of paths for each `κ`. The pair has the given path laws and
paths that are continuous in the norm (6.2). The differences of the coefficients satisfy the Gaussian bounds of
`flu_main_coupling_rate_from_actual_gaussian_modes_proof`, and the increments of the ground temperature mode split as in
`short_time_inc_decomp_from_gaussian_increments_proof`. The pair need not be jointly Gaussian. Then for small `κ` the error of
this pair is at most `C_T κ √(log(1/κ))`, and the error of every `IsPathCoupling` of the same path laws is at least
`c_T κ √(log(1/κ))`. -/
theorem flu_main_coupling_rate_from_literal_gaussian_paths_proof
    {T κ₁ C_chain σ_bm C_r C_k : ℝ}
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hCc : 0 < C_chain)
    (hσ : 0 < σ_bm) (hCr : 0 < C_r) (hCk : 0 < C_k)
    (flPathLaw : Measure HermitePath4) (kinPathLaw : ℝ → Measure HermitePath4)
    (Ω₀ : ℝ → Type) (mΩ₀ : ∀ κ : ℝ, MeasurableSpace (Ω₀ κ))
    (μ₀ : ∀ κ : ℝ, @Measure (Ω₀ κ) (mΩ₀ κ))
    (hProb₀ : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @IsProbabilityMeasure (Ω₀ κ) (mΩ₀ κ) (μ₀ κ))
    (X_kin X_fl : ∀ κ : ℝ, Ω₀ κ → HermitePath4)
    (hKinMeas : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @Measurable (Ω₀ κ) HermitePath4 (mΩ₀ κ) _ (X_kin κ))
    (hFlMeas : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @Measurable (Ω₀ κ) HermitePath4 (mΩ₀ κ) _ (X_fl κ))
    (hKinLaw : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → Measure.map (X_kin κ) (μ₀ κ) = kinPathLaw κ)
    (hFlLaw : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → Measure.map (X_fl κ) (μ₀ κ) = flPathLaw)
    (hKinCont : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ ω : Ω₀ κ, ContinuousOnH10 T (X_kin κ ω))
    (hFlCont : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ ω : Ω₀ κ, ContinuousOnH10 T (X_fl κ ω))
    (hDiffMargin : ∀ κ : ℝ, 0 < κ → κ ≤ min κ₁ (2 : ℝ)⁻¹ →
      ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc 0 T,
        let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5 * κ) ^ 2 ∧
          ProbabilityTheory.HasLaw (fun ω => X_kin κ ω t j c - X_fl κ ω t j c)
            (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ))
    (hDiffInc : ∀ κ : ℝ, 0 < κ → κ ≤ min κ₁ (2 : ℝ)⁻¹ →
      ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5) ^ 2 * |t - s| ∧
          ProbabilityTheory.HasLaw
            (fun ω => (X_kin κ ω t j c - X_fl κ ω t j c) - (X_kin κ ω s j c - X_fl κ ω s j c))
            (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ))
    (hShortTimeBlocks : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → (hℓ : 0 < ℓ) → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
      let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
      ∃ (B R : Fin (Nat.floor (T / ℓ)) → Ω₀ κ → ℝ),
        (∀ ω : Ω₀ κ, ∀ k : Fin (Nat.floor (T / ℓ)),
          X_fl κ ω (((k : ℕ) : ℝ) * ℓ + ℓ) 0 tempCoord - X_fl κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord =
            B k ω + R k ω) ∧
        ProbabilityTheory.iIndepFun B (μ₀ κ) ∧
        (∀ k : Fin (Nat.floor (T / ℓ)),
          ProbabilityTheory.HasLaw (B k)
            (ProbabilityTheory.gaussianReal 0 ⟨σ_bm ^ 2 * ℓ, mul_nonneg (sq_nonneg _) hℓ.le⟩) (μ₀ κ)) ∧
        (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_r * ℓ) ^ 2 ∧
          ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ)) ∧
        (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_k * (ℓ / κ)) ^ 2 ∧
          ProbabilityTheory.HasLaw
            (fun ω => X_kin κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) 0 tempCoord -
              X_kin κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord)
            (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ))) :
    let fluidMax : ℝ → ℝ := fun ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂flPathLaw
    let kinMax : ℝ → ℝ → ℝ := fun κ ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂(kinPathLaw κ)
    ∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
        (Integrable (fun ω => (exactH10Sup T (X_kin κ) (X_fl κ) ω) ^ 2) (μ₀ κ) ∧
         Real.sqrt (∫ ω, (exactH10Sup T (X_kin κ) (X_fl κ) ω) ^ 2 ∂(μ₀ κ)) ≤
           C_T * κ * Real.sqrt (Real.log (1 / κ))) ∧
        (∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (Y_kin Y_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax Ω μ Y_kin Y_fl E_sup →
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤
            Real.sqrt (∫ ω, (exactH10Sup T Y_kin Y_fl ω) ^ 2 ∂μ)) := by
  intro fluidMax kinMax
  have hMeasMax : ∀ ℓ : ℝ, Measurable (fun p : HermitePath4 => maxAbsInc T ℓ (fun t => p t 0 tempCoord)) := by
    intro ℓ; unfold maxAbsInc
    split_ifs with h
    · have hcoord : ∀ t : ℝ, Measurable (fun p : HermitePath4 => p t 0 tempCoord) := fun t =>
        (measurable_pi_apply tempCoord).comp
          ((measurable_pi_apply (0 : Fin 3 → ℕ)).comp (measurable_pi_apply t))
      have hterm : ∀ k : ℕ, Measurable (fun p : HermitePath4 =>
          |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|) := fun k =>
        continuous_abs.measurable.comp ((hcoord (((k : ℝ) + 1) * ℓ)).sub (hcoord ((k : ℝ) * ℓ)))
      have hsup : ∀ (s : Finset ℕ) (hs : s.Nonempty),
          Measurable (fun p : HermitePath4 =>
            s.sup' hs (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a =>
            have h1 : (fun p : HermitePath4 => ({a} : Finset ℕ).sup' (Finset.singleton_nonempty a)
                (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) =
                fun p => |p (((a : ℝ) + 1) * ℓ) 0 tempCoord - p ((a : ℝ) * ℓ) 0 tempCoord| := by
              funext p; simp
            rw [h1]; exact hterm a
        | cons a s ha hs ih =>
          have hEq : (fun p : HermitePath4 =>
              (Finset.cons a s ha).sup' (Finset.cons_nonempty ha)
                (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) =
              fun p => max |p (((a : ℝ) + 1) * ℓ) 0 tempCoord - p ((a : ℝ) * ℓ) 0 tempCoord|
                (s.sup' hs (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) := by
            funext p; exact Finset.sup'_cons hs _
          rw [hEq]; exact (hterm a).max ih
      exact hsup _ _
    · exact measurable_const
  let remMaxInc : ℝ → ℝ := fun ℓ =>
    if 0 < ℓ ∧ 4 * ℓ ≤ T then (2 * C_r) * ℓ * Real.sqrt (Real.log ((Nat.floor (T / ℓ) : ℕ) : ℝ)) else 0
  have hDecompCore : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
      let m₀ : ℕ := Nat.floor (T / ℓ)
      fluidMax ℓ ≥ σ_bm * Real.sqrt ℓ * stdNormalMaxExpect m₀ - remMaxInc ℓ ∧
      remMaxInc ℓ ≤ (2 * C_r) * ℓ * Real.sqrt (Real.log (m₀ : ℝ)) ∧
      kinMax κ ℓ ≤ (2 * C_k) * (ℓ / κ) * Real.sqrt (Real.log (m₀ : ℝ)) := by
    intro κ ℓ hκ hκle hℓ hℓk h4ℓ
    let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
    have _ : IsProbabilityMeasure (μ₀ κ) := hProb₀ κ hκ hκle
    obtain ⟨B, R, hDec, hBind, hBlaw, hRlaw, hKlaw⟩ := hShortTimeBlocks κ ℓ hκ hκle hℓ hℓk h4ℓ
    have hST := short_time_inc_decomp_from_gaussian_increments_proof (μ₀ κ) (μ₀ κ)
      hT hκ hℓ h4ℓ hσ hCr hCk
      (fun ω t => X_fl κ ω t 0 tempCoord) (fun ω t => X_kin κ ω t 0 tempCoord)
      B R hDec hBind hBlaw hRlaw hKlaw
    have hFlEq : fluidMax ℓ = ∫ ω, maxAbsInc T ℓ (fun t => X_fl κ ω t 0 tempCoord) ∂(μ₀ κ) := by
      dsimp only [fluidMax]
      rw [← hFlLaw κ hκ hκle, integral_map (hFlMeas κ hκ hκle).aemeasurable
        (hMeasMax ℓ).aestronglyMeasurable]
    have hKinEq : kinMax κ ℓ = ∫ ω, maxAbsInc T ℓ (fun t => X_kin κ ω t 0 tempCoord) ∂(μ₀ κ) := by
      dsimp only [kinMax]
      rw [← hKinLaw κ hκ hκle, integral_map (hKinMeas κ hκ hκle).aemeasurable
        (hMeasMax ℓ).aestronglyMeasurable]
    have hRemEq : remMaxInc ℓ = (2 * C_r) * ℓ * Real.sqrt (Real.log ((Nat.floor (T / ℓ) : ℕ) : ℝ)) := by
      dsimp only [remMaxInc]; rw [ite_eq_left ⟨hℓ, h4ℓ⟩]
    rw [hFlEq, hKinEq, hRemEq]
    exact ⟨by linarith [hST.1, hST.2.1], le_rfl, hST.2.2⟩
  obtain ⟨_, c_T, κ_lo, hcT, hκlo, hκlo1, hLow⟩ :=
    coupling_lower_bound_core_proof T κ₁ σ_bm (2 * C_r) (2 * C_k) stdNormalTailConst
      hT hκ₁ hσ (by positivity) (by positivity) stdNormalTailConst_pos
      fluidMax kinMax stdNormalMaxExpect remMaxInc
      stdNormalMaxExpect_markov_lower_bound hDecompCore
  obtain ⟨C_T, hCT, hUp⟩ := flu_main_coupling_rate_from_actual_gaussian_modes_proof hT hCc
  set κ_star : ℝ := min κ_lo (2 : ℝ)⁻¹
  refine ⟨c_T, C_T, κ_star, hcT, hCT, lt_min hκlo (by norm_num),
    le_trans (min_le_left _ _) hκlo1, ?_⟩
  intro κ hκ hκle
  have hκ_lo : κ ≤ κ_lo := le_trans hκle (min_le_left _ _)
  have hκ_half : κ ≤ (2 : ℝ)⁻¹ := le_trans hκle (min_le_right _ _)
  have hκ_κ₁ : κ ≤ κ₁ := le_trans hκ_lo hκlo1
  have hκ_min : κ ≤ min κ₁ (2 : ℝ)⁻¹ := le_min hκ_κ₁ hκ_half
  let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
  have _ : IsProbabilityMeasure (μ₀ κ) := hProb₀ κ hκ hκ_κ₁
  refine ⟨hUp (μ₀ κ) hκ hκ_half (X_kin κ) (X_fl κ)
      (hKinMeas κ hκ hκ_κ₁) (hFlMeas κ hκ hκ_κ₁) (hKinCont κ hκ hκ_κ₁) (hFlCont κ hκ hκ_κ₁)
      (hDiffMargin κ hκ hκ_min) (hDiffInc κ hκ hκ_min), ?_⟩
  intro Ω mΩ μ Y_kin Y_fl E_sup hc
  have hEx := isPathCoupling_exact_sup hT hc
  exact hLow κ hκ hκ_lo Ω mΩ μ Y_kin Y_fl (exactH10Sup T Y_kin Y_fl) hEx.2.2.2.2.toIsIncrementCoupling

/-- Abstract form of the coupling error (6.5) in Theorem 6.1 for a record `F`. For small `κ`, every coupling of the two path
laws of the record (`IsPathCoupling`), Gaussian or not, has an error bound `E_sup` with root mean square at least
`c_T κ √(log(1/κ))`, and some coupling has one with root mean square at most `C_T κ √(log(1/κ))`. The theorem for the
kinetic field is `fluctuation_coupling_rate` in `Paper/FluctuationTheorem.lean`. -/
theorem flu_main_coupling_rate_proof (F : FluidSystem) :
    ∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        (∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling F.T κ F.flPathLaw F.kinPathLaw F.fluidMaxInc F.kineticMaxInc
            Ω μ X_kin X_fl E_sup →
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ)) ∧
        (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling F.T κ F.flPathLaw F.kinPathLaw F.fluidMaxInc F.kineticMaxInc
            Ω μ X_kin X_fl E_sup ∧
          Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ) ≤ C_T * κ * Real.sqrt (Real.log (1 / κ))) := by
  obtain ⟨c_T, C_T, κ_star, hcT, hCT, hκs, hκs_le, hMain⟩ :=
    flu_main_coupling_rate_from_literal_gaussian_paths_proof F.hT F.hκ₁ F.hC_chain
      F.hσ_bm F.hC_rem F.hC_kin F.flPathLaw F.kinPathLaw
      F.isoΩ F.isoMeas F.isoLaw F.hIsoProb F.isoKin F.isoFl
      F.hIsoKinMeas F.hIsoFlMeas F.hIsoKinLaw F.hIsoFlLaw
      F.hIsoKinCont F.hIsoFlCont F.hIsoDiffMargin F.hIsoDiffInc F.hIsoShortTimeBlocks
  have hMeasMax : ∀ ℓ : ℝ, Measurable (fun p : HermitePath4 => maxAbsInc F.T ℓ (fun t => p t 0 tempCoord)) := by
    intro ℓ; unfold maxAbsInc
    split_ifs with h
    · have hcoord : ∀ t : ℝ, Measurable (fun p : HermitePath4 => p t 0 tempCoord) := fun t =>
        (measurable_pi_apply tempCoord).comp
          ((measurable_pi_apply (0 : Fin 3 → ℕ)).comp (measurable_pi_apply t))
      have hterm : ∀ k : ℕ, Measurable (fun p : HermitePath4 =>
          |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|) := fun k =>
        continuous_abs.measurable.comp ((hcoord (((k : ℝ) + 1) * ℓ)).sub (hcoord ((k : ℝ) * ℓ)))
      have hsup : ∀ (s : Finset ℕ) (hs : s.Nonempty),
          Measurable (fun p : HermitePath4 =>
            s.sup' hs (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a =>
          have h1 : (fun p : HermitePath4 => ({a} : Finset ℕ).sup' (Finset.singleton_nonempty a)
              (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) =
              fun p => |p (((a : ℝ) + 1) * ℓ) 0 tempCoord - p ((a : ℝ) * ℓ) 0 tempCoord| := by
            funext p; simp
          rw [h1]; exact hterm a
        | cons a s ha hs ih =>
          have hEq : (fun p : HermitePath4 =>
              (Finset.cons a s ha).sup' (Finset.cons_nonempty ha)
                (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) =
              fun p => max |p (((a : ℝ) + 1) * ℓ) 0 tempCoord - p ((a : ℝ) * ℓ) 0 tempCoord|
                (s.sup' hs (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) := by
            funext p; exact Finset.sup'_cons hs _
          rw [hEq]; exact (hterm a).max ih
      exact hsup _ _
    · exact measurable_const
  refine ⟨c_T, C_T, κ_star, hcT, hCT, hκs, hκs_le, fun κ hκ hκle => ?_⟩
  have hκ_κ₁ : κ ≤ F.κ₁ := le_trans hκle hκs_le
  obtain ⟨⟨hSupSqInt, hSupUp⟩, hLow⟩ := hMain κ hκ hκle
  refine ⟨fun Ω mΩ μ X_kin X_fl E_sup hc => ?_, ?_⟩
  · have hEx := isPathCoupling_exact_sup F.hT hc
    have hLowEx := hLow Ω mΩ μ X_kin X_fl E_sup hc
    have hLeInt : (∫ ω, (exactH10Sup F.T X_kin X_fl ω) ^ 2 ∂μ) ≤ ∫ ω, (E_sup ω) ^ 2 ∂μ :=
      integral_mono hEx.2.2.2.1 hc.eSupSqIntegrable fun ω =>
        pow_le_pow_left₀ (hEx.2.1 ω).1 (hEx.2.1 ω).2 2
    exact le_trans hLowEx (Real.sqrt_le_sqrt hLeInt)
  · let _ : MeasurableSpace (F.isoΩ κ) := F.isoMeas κ
    have _ : IsProbabilityMeasure (F.isoLaw κ) := F.hIsoProb κ hκ hκ_κ₁
    have hKinMeas := F.hIsoKinMeas κ hκ hκ_κ₁
    have hFlMeas := F.hIsoFlMeas κ hκ hκ_κ₁
    have hKinCont := F.hIsoKinCont κ hκ hκ_κ₁
    have hFlCont := F.hIsoFlCont κ hκ hκ_κ₁
    have hSupNN : ∀ ω, 0 ≤ exactH10Sup F.T (F.isoKin κ) (F.isoFl κ) ω := fun ω => by
      have hBdd : BddAbove ((fun t => hermiteDistNeg10 (F.isoKin κ ω t) (F.isoFl κ ω t)) '' Set.Icc 0 F.T) :=
        (isCompact_Icc.image_of_continuousOn
          (continuousOnH10_sub_and_dist (hKinCont ω) (hFlCont ω)).2).bddAbove
      exact le_trans (Real.sqrt_nonneg _)
        (le_csSup hBdd ⟨0, ⟨le_rfl, F.hT.le⟩, rfl⟩)
    have hSupAEM : AEStronglyMeasurable (exactH10Sup F.T (F.isoKin κ) (F.isoFl κ)) (F.isoLaw κ) := by
      have hEq : exactH10Sup F.T (F.isoKin κ) (F.isoFl κ) =
          fun ω => Real.sqrt ((exactH10Sup F.T (F.isoKin κ) (F.isoFl κ) ω) ^ 2) := by
        funext ω; exact (Real.sqrt_sq (hSupNN ω)).symm
      rw [hEq]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hSupSqInt.aestronglyMeasurable
    have hSupInt : Integrable (exactH10Sup F.T (F.isoKin κ) (F.isoFl κ)) (F.isoLaw κ) :=
      ((integrable_const (1 : ℝ)).add hSupSqInt).mono hSupAEM
        (Eventually.of_forall fun ω => by
          simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (hSupNN ω)]
          rw [abs_of_nonneg (by positivity)]
          nlinarith [sq_nonneg (exactH10Sup F.T (F.isoKin κ) (F.isoFl κ) ω - 1)])
    have hCoupling : IsPathCoupling F.T κ F.flPathLaw F.kinPathLaw F.fluidMaxInc F.kineticMaxInc
        (F.isoΩ κ) (F.isoLaw κ) (F.isoKin κ) (F.isoFl κ)
        (exactH10Sup F.T (F.isoKin κ) (F.isoFl κ)) :=
      { isProb := inferInstance
        eSupNonneg := hSupNN
        eSupSqIntegrable := hSupSqInt
        eSupIntegrable := hSupInt
        diffSummable := fun ω t ht0 ht1 =>
          (continuousOnH10_sub_and_dist (hKinCont ω) (hFlCont ω)).1.1 t ⟨ht0, ht1⟩
        eSupBoundsFinset := fun ω t ht0 ht1 S => by
          have hDiffS := (continuousOnH10_sub_and_dist (hKinCont ω) (hFlCont ω)).1.1 t ⟨ht0, ht1⟩
          have hBdd : BddAbove ((fun s => hermiteDistNeg10 (F.isoKin κ ω s) (F.isoFl κ ω s)) '' Set.Icc 0 F.T) :=
            (isCompact_Icc.image_of_continuousOn
              (continuousOnH10_sub_and_dist (hKinCont ω) (hFlCont ω)).2).bddAbove
          have hLeDist : Real.sqrt (∑ j ∈ S, hermiteWeight10 j *
              ∑ c : Fin 4, (F.isoKin κ ω t j c - F.isoFl κ ω t j c) ^ 2) ≤
              hermiteDistNeg10 (F.isoKin κ ω t) (F.isoFl κ ω t) := by
            unfold hermiteDistNeg10 hermiteNormNeg10Sq
            exact Real.sqrt_le_sqrt (hDiffS.sum_le_tsum S fun j _ =>
              mul_nonneg (by unfold hermiteWeight10; positivity)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          exact le_trans hLeDist (le_csSup hBdd ⟨t, ⟨ht0, ht1⟩, rfl⟩)
        eSupBoundsNorm := fun ω t ht0 ht1 => by
          have hBdd : BddAbove ((fun s => hermiteDistNeg10 (F.isoKin κ ω s) (F.isoFl κ ω s)) '' Set.Icc 0 F.T) :=
            (isCompact_Icc.image_of_continuousOn
              (continuousOnH10_sub_and_dist (hKinCont ω) (hFlCont ω)).2).bddAbove
          exact le_csSup hBdd ⟨t, ⟨ht0, ht1⟩, rfl⟩
        flIncIntegrable := fun ℓ hℓ hℓT => F.hIsoFlIncInt κ ℓ hκ hκ_κ₁ hℓ hℓT
        kinIncIntegrable := fun ℓ hℓ hℓT => F.hIsoKinIncInt κ ℓ hκ hκ_κ₁ hℓ hℓT
        flMarginalMatch := fun ℓ _ _ => by
          unfold FluidSystem.fluidMaxInc
          rw [← F.hIsoFlLaw κ hκ hκ_κ₁,
            integral_map hFlMeas.aemeasurable (hMeasMax ℓ).aestronglyMeasurable]
        kinMarginalMatch := fun ℓ _ _ => by
          unfold FluidSystem.kineticMaxInc
          rw [← F.hIsoKinLaw κ hκ hκ_κ₁,
            integral_map hKinMeas.aemeasurable (hMeasMax ℓ).aestronglyMeasurable]
        kinMeas := hKinMeas
        flMeas := hFlMeas
        kinLawEq := F.hIsoKinLaw κ hκ hκ_κ₁
        flLawEq := F.hIsoFlLaw κ hκ hκ_κ₁
        kinContH10 := hKinCont
        flContH10 := hFlCont
        eSupBoundsSup := fun _ => le_rfl }
    exact ⟨F.isoΩ κ, F.isoMeas κ, F.isoLaw κ, F.isoKin κ, F.isoFl κ,
      exactH10Sup F.T (F.isoKin κ) (F.isoFl κ), hCoupling, hSupUp⟩

/-- Abstract form of the lower bound in (6.5) for the supremum itself. For every `IsPathCoupling` of the path laws of a record
`F` and small `κ`, the random variable `sup_{t ≤ T} ‖X_kin(t) - X_fl(t)‖_{-10}` is measurable and square integrable, and
its root mean square is at least `c_T κ √(log(1/κ))`. -/
theorem flu_main_coupling_rate_exact_sup_proof (F : FluidSystem) :
    ∃ c_T κ_star : ℝ, 0 < c_T ∧ 0 < κ_star ∧ κ_star ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling F.T κ F.flPathLaw F.kinPathLaw F.fluidMaxInc F.kineticMaxInc
            Ω μ X_kin X_fl E_sup →
          Measurable (exactH10Sup F.T X_kin X_fl) ∧
          Integrable (fun ω => (exactH10Sup F.T X_kin X_fl ω) ^ 2) μ ∧
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤
            Real.sqrt (∫ ω, (exactH10Sup F.T X_kin X_fl ω) ^ 2 ∂μ) := by
  obtain ⟨c_T, _C_T, κ_star, hcT, _hCT, hκs, hκs_le, hMain⟩ := flu_main_coupling_rate_proof F
  refine ⟨c_T, κ_star, hcT, hκs, hκs_le, ?_⟩
  intro κ hκ hκle Ω _ μ X_kin X_fl E_sup hc
  have hEx := isPathCoupling_exact_sup F.hT hc
  exact ⟨hEx.1, hEx.2.2.2.1, (hMain κ hκ hκle).1 Ω _ μ X_kin X_fl (exactH10Sup F.T X_kin X_fl) hEx.2.2.2.2⟩

end HardSphereFluctuations.Proofs
