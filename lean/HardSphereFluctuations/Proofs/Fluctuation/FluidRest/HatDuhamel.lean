-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.FluidRest.Projection

@[expose] public section

/-!
# The transform of the Duhamel integral

If `X = S_{t-s} X₀ + ∫_s^t S_{r-s} H(r) dr` in `H^n(ℝ³)`, then the transform of `X` at almost every `k` is the integral in `r`
of the transforms, for every jointly measurable choice of the transforms of `H(r)`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

section

variable {c : ℝ} (hc : 0 ≤ c) {n : ℕ} {s t : ℝ}

/-- The integrand `e^{-c |k|² (r - s)} g(r, k)`. -/
noncomputable def duhamelKer (c s : ℝ) (g : ℝ → Vec3 → ℂ) (r : ℝ) (k : Vec3) : ℂ :=
  (Real.exp (-(c * normSq3 k * (r - s))) : ℂ) * g r k

lemma duhamelKer_ae {H : ℝ → Hs n} {g : ℝ → Vec3 → ℂ} {r : ℝ} (hr : s ≤ r) (hg : hatFn (H r) =ᵐ[volume] g r) :
    hatFn (heatS hc n (r - s) (H r)) =ᵐ[volume] duhamelKer c s g r := by
  filter_upwards [hatFn_heatS hc (r - s) (H r), hg] with k h1 h2
  rw [h1, h2, heatM_of_nonneg (sub_nonneg.mpr hr), duhamelKer]

lemma duhamelKer_aesm {g : ℝ → Vec3 → ℂ} {μ : Measure (ℝ × Vec3)}
    (hgm : AEStronglyMeasurable (Function.uncurry g) μ) :
    AEStronglyMeasurable (Function.uncurry (duhamelKer c s g)) μ := by
  have h : Continuous fun q : ℝ × Vec3 => ((Real.exp (-(c * normSq3 q.2 * (q.1 - s))) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_const.mul
      (continuous_normSq3_sa.comp continuous_snd)).mul (continuous_fst.sub continuous_const)).neg)
  exact h.aestronglyMeasurable.mul hgm

include hc in
lemma duhamelKer_integrable (hn : 2 ≤ n) {H : ℝ → Hs n} (hH : ContinuousOn H (Icc s t)) {g : ℝ → Vec3 → ℂ}
    (hg : ∀ r ∈ Icc s t, hatFn (H r) =ᵐ[volume] g r)
    (hgm : AEStronglyMeasurable (Function.uncurry g) ((volume.restrict (Ioo s t)).prod volume)) :
    Integrable (Function.uncurry (duhamelKer c s g)) ((volume.restrict (Ioo s t)).prod volume) := by
  have hm := duhamelKer_aesm (c := c) (s := s) hgm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  have hae : ∀ r ∈ Ioo s t, hatFn (heatS hc n (r - s) (H r)) =ᵐ[volume] duhamelKer c s g r := fun r hr =>
    duhamelKer_ae hc hr.1.le (hg r ⟨hr.1.le, hr.2.le⟩)
  refine (integrable_prod_iff hm).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hatFn_integrable hn _).congr (hae r hr)
  · refine (integrable_const (wtNorm n * C)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h1 : ∫ k : Vec3, ‖Function.uncurry (duhamelKer c s g) (r, k)‖ =
        ∫ k : Vec3, ‖hatFn (heatS hc n (r - s) (H r)) k‖ := by
      refine integral_congr_ae ?_
      filter_upwards [hae r hr] with k hk
      rw [hk]
      rfl
    rw [h1]
    refine (integral_norm_hatFn_le hn _).trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    exact (norm_heatS_le hc _ _).trans (hC r ⟨hr.1.le, hr.2.le⟩)

/-- The Fourier integral of an integral in `r`. -/
lemma expInt_integral {K : ℝ → Vec3 → ℂ} {μ : Measure ℝ} [SFinite μ]
    (hK : Integrable (Function.uncurry K) (μ.prod volume)) (x : Vec3) :
    expInt (fun k => ∫ r, K r k ∂μ) x = ∫ r, expInt (K r) x ∂μ := by
  have he : Continuous fun q : Vec3 × ℝ => Complex.exp (Complex.I * (dot3 q.1 x : ℂ)) :=
    (continuous_exp_dot x).comp continuous_fst
  have h1 : Integrable (Function.uncurry fun (k : Vec3) (r : ℝ) => Complex.exp (Complex.I * (dot3 k x : ℂ)) * K r k)
      ((volume : Measure Vec3).prod μ) :=
    hK.swap.bdd_mul he.aestronglyMeasurable (c := 1) (ae_of_all _ fun q => (norm_exp_dot q.1 x).le)
  rw [expInt]
  exact (integral_congr_ae (ae_of_all _ fun k => (integral_const_mul _ _).symm)).trans (integral_integral_swap h1)

/-- A bounded linear form of an integral over an interval. -/
lemma clm_add_integral {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (L : Y →L[ℝ] ℝ)
    (hst : s ≤ t) (y : Y) {G : ℝ → Y} (hG : ContinuousOn G (Icc s t)) :
    L (y + ∫ r in s..t, G r) = L y + ∫ r in Ioo s t, L (G r) := by
  rw [map_add, ← L.intervalIntegral_comp_comm (hG.intervalIntegrable_of_Icc hst),
    intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]

lemma flow_continuousOn {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : ℝ → Y →L[ℝ] Y}
    (hS : Continuous fun q : ℝ × Y => S q.1 q.2) {G : ℝ → Y} {A : Set ℝ} (hG : ContinuousOn G A) (s : ℝ) :
    ContinuousOn (fun r => S (r - s) (G r)) A :=
  hS.comp_continuousOn ((continuous_sub_right s).continuousOn.prodMk hG)

lemma heatS_continuousOn {G : ℝ → Hs n} {A : Set ℝ} (hG : ContinuousOn G A) (s : ℝ) :
    ContinuousOn (fun r => heatS hc n (r - s) (G r)) A :=
  flow_continuousOn (S := heatS hc n) (continuous_heatS hc) hG s

lemma eval_duhamel (hn : 2 ≤ n) (hst : s ≤ t) {X X₀ : Hs n} {H : ℝ → Hs n} (hH : ContinuousOn H (Icc s t))
    (hX : X = heatS hc n (t - s) X₀ + ∫ r in s..t, heatS hc n (r - s) (H r)) (x : Vec3) :
    X.eval x = (heatS hc n (t - s) X₀).eval x + ∫ r in Ioo s t, (heatS hc n (r - s) (H r)).eval x := by
  rw [hX]
  exact clm_add_integral (evalL hn x) hst _ (heatS_continuousOn hc hH s)

lemma expInt_duhamelKer {H : ℝ → Hs n} {g : ℝ → Vec3 → ℂ} (hg : ∀ r ∈ Icc s t, hatFn (H r) =ᵐ[volume] g r)
    (x : Vec3) : ∫ r in Ioo s t, expInt (duhamelKer c s g r) x =
      ((cF⁻¹ * ∫ r in Ioo s t, (heatS hc n (r - s) (H r)).eval x : ℝ) : ℂ) := by
  rw [← integral_const_mul, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [← expInt_hatFn]
  exact (expInt_congr (duhamelKer_ae hc hr.1.le (hg r ⟨hr.1.le, hr.2.le⟩)) x).symm

theorem hatFn_duhamel (hn : 2 ≤ n) (hst : s ≤ t) {X X₀ : Hs n} {H : ℝ → Hs n} (hH : ContinuousOn H (Icc s t))
    (hX : X = heatS hc n (t - s) X₀ + ∫ r in s..t, heatS hc n (r - s) (H r)) {g : ℝ → Vec3 → ℂ}
    (hg : ∀ r ∈ Icc s t, hatFn (H r) =ᵐ[volume] g r)
    (hgm : AEStronglyMeasurable (Function.uncurry g) ((volume.restrict (Ioo s t)).prod volume)) :
    hatFn X =ᵐ[volume] fun k => (Real.exp (-(c * normSq3 k * (t - s))) : ℂ) * hatFn X₀ k +
      ∫ r in Ioo s t, (Real.exp (-(c * normSq3 k * (r - s))) : ℂ) * g r k := by
  have hK := duhamelKer_integrable hc hn hH hg hgm
  have hI : Integrable fun k : Vec3 => ∫ r in Ioo s t, duhamelKer c s g r k := hK.integral_prod_right
  have h0 : hatFn (heatS hc n (t - s) X₀) =ᵐ[volume]
      fun k => (Real.exp (-(c * normSq3 k * (t - s))) : ℂ) * hatFn X₀ k := by
    filter_upwards [hatFn_heatS hc (t - s) X₀] with k hk
    rw [hk, heatM_of_nonneg (sub_nonneg.mpr hst)]
  have hi0 := (hatFn_integrable hn (heatS hc n (t - s) X₀)).congr h0
  refine ae_eq_of_expInt (hatFn_integrable hn X) (hi0.add hI) fun x => ?_
  refine Eq.trans ?_ (expInt_add hi0 hI x).symm
  rw [expInt_integral hK x, expInt_duhamelKer hc hg x, ← expInt_congr h0, expInt_hatFn, expInt_hatFn,
    eval_duhamel hc hn hst hH hX x, ← Complex.ofReal_add, mul_add]

end

end HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux
