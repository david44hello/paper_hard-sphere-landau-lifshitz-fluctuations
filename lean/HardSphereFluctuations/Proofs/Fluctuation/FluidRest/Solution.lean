-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.FluidRest.Covariance
public import HardSphereFluctuations.Proofs.Fluctuation.FluidRest.HatDuhamel
public import HardSphereFluctuations.Proofs.Fluctuation.Tests
import HardSphereFluctuations.Proofs.BulkField.Covariance.Source
import HardSphereFluctuations.Proofs.BulkField.Features.Analysis

@[expose] public section

/-!
# The backward equations for the fluid at rest

For `u = 0` the temperature is the heat evolution of its terminal value. The velocity satisfies `-∂_s w = ν Δ w + P(θ ∇φ)`, and its
transform is the integral of Section 7.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-! ### Terminal values -/

/-- The transform of a Schwartz function is integrable. -/
lemma schwartz_ft_integrable (φ : SchwartzMap Vec3 ℝ) : Integrable (fourierTransform3D fun x => φ x) := by
  obtain ⟨C, _, r, hr, _⟩ := (lerayField_smooth (FluidTest.ofTemp φ)).1 2
  have hr' : r.eval = fun x => φ x := funext hr
  have h1 := hatFn_eq_ft le_rfl r (by rw [hr']; exact φ.integrable)
  rw [hr'] at h1
  refine (((hatFn_integrable le_rfl r).congr h1).const_mul ((cF : ℂ)⁻¹)).congr (ae_of_all _ fun k => ?_)
  exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr cF_pos.ne') _

lemma lerayHat_integrable (f : FluidTest) (l : Fin 3) :
    Integrable fun k : Vec3 => transverseProjC k (vecFourierTransform3D f.w k) l := by
  simp only [transverseProjC_eq_sum]
  exact integrable_finsetSum _ fun i _ => (schwartz_ft_integrable (f.vel i)).bdd_mul
    (lerayM_isMultiplier l i).meas.aestronglyMeasurable (ae_of_all _ (lerayM_isMultiplier l i).bound)

lemma lerayHat_neg (w : Vec3 → Vec3) (l : Fin 3) (k : Vec3) :
    transverseProjC (-k) (vecFourierTransform3D w (-k)) l =
      starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) l) := by
  rw [transverseProjC_eq_sum, transverseProjC_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(lerayM_isMultiplier l i).herm k, map_mul, vecFourierTransform3D, vecFourierTransform3D, ft_neg_arg]

/-- The transform of an element with the values of the projected test. -/
lemma hatFn_leray {n : ℕ} (hn : 2 ≤ n) (f : FluidTest) (l : Fin 3) (r : Hs n)
    (hr : ∀ x, r.eval x = lerayField f.w x l) :
    hatFn r =ᵐ[volume] fun k => (cF : ℂ) * transverseProjC k (vecFourierTransform3D f.w k) l := by
  have hi := lerayHat_integrable f l
  refine ae_eq_of_expInt (hatFn_integrable hn r) (hi.const_mul _) fun x => ?_
  have him := expInt_im (h := fun k => transverseProjC k (vecFourierTransform3D f.w k) l)
    (ae_of_all _ fun k => lerayHat_neg f.w l k) x
  have h1 : r.eval x = cF ^ 2 * (expInt (fun k => transverseProjC k (vecFourierTransform3D f.w k) l) x).re := by
    rw [hr, cF_sq]
    rfl
  rw [expInt_hatFn, expInt_const_mul, h1]
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.re_ofReal_mul]
    field_simp [cF_pos.ne']
  · rw [Complex.ofReal_im, Complex.im_ofReal_mul, him, mul_zero]

/-! ### The solution -/

section

variable {ν D t : ℝ} {θ : ℝ → Vec3 → ℝ} {w₁ : Vec3 → Vec3} {φ₁ : Vec3 → ℝ} {z : BackwardPair}

lemma eval_zero {n : ℕ} (hn : 2 ≤ n) (x : Vec3) : (0 : Hs n).eval x = 0 := map_zero (evalL hn x)

/-- The temperature is the heat evolution of its terminal value. -/
lemma temp_eq (hD : 0 < D) (hz : IsBackwardFluid ν D (fun _ _ => 0) θ t w₁ φ₁ z) {s : ℝ} (hs : s ∈ Icc 0 t) :
    z.φ s = backwardTemp D t φ₁ s := by
  obtain ⟨Φ, hΦ, hΦe⟩ := hz.sobolev_φ 4
  have ht : t ∈ Icc 0 t := ⟨hs.1.trans hs.2, le_rfl⟩
  have h := curve_duhamel (n := 2) hD.le le_rfl hΦ hΦe (G := fun _ => 0) continuousOn_const (fun r hr x => by
    have h1 := hz.temperature r hr x
    have h2 : dot3 (0 : Vec3) (gradScalar3D (z.φ r) x) = 0 := by simp [dot3]
    rw [h2] at h1
    rwa [eval_zero le_rfl]) hs
  simp only [map_zero, intervalIntegral.integral_zero, add_zero] at h
  have h1 : (inclTwo 2 (Φ s)).eval = z.φ s := funext fun x => (eval_inclTwo (Φ s) x).trans (hΦe s hs x)
  have h2 : (inclTwo 2 (Φ t)).eval = φ₁ :=
    funext fun x => ((eval_inclTwo (Φ t) x).trans (hΦe t ht x)).trans (hz.terminal_φ x)
  rw [← h1, h, eval_heatS_eq_heatEvol hD le_rfl (sub_nonneg.mpr hs.2), h2, backwardTemp]

lemma temp_hasHat (hD : 0 < D) (hz : IsBackwardFluid ν D (fun _ _ => 0) θ t w₁ φ₁ z) (hφ : Integrable φ₁) {s : ℝ}
    (hs : s ∈ Icc 0 t) : HasHat 4 (z.φ s) (fourierTransform3D (backwardTemp D t φ₁ s)) := by
  obtain ⟨Φ, _, hΦe⟩ := hz.sobolev_φ 4
  have h1 : (Φ s).eval = backwardTemp D t φ₁ s := (funext (hΦe s hs)).trans (temp_eq hD hz hs)
  refine ⟨Φ s, hΦe s hs, ?_⟩
  have h2 := hatFn_eq_ft (by norm_num) (Φ s) (by
    rw [h1]; exact BulkField.FeatureAux.heatEvol_integrable _ hφ)
  rwa [h1] at h2

/-- The source `θ(r) ∂_i φ_r` as a curve in `H²`. -/
lemma exists_source (hθ : IsSobolevCurve t θ) (hD : 0 < D)
    (hz : IsBackwardFluid ν D (fun _ _ => 0) θ t w₁ φ₁ z) :
    ∃ F : Fin 3 → ℝ → Hs 2, ∀ i, ContinuousOn (F i) (Icc 0 t) ∧ ∀ r ∈ Icc 0 t,
      (∀ x, (F i r).eval x = θ r x * gradScalar3D (backwardTemp D t φ₁ r) x i) ∧ Integrable (F i r).eval := by
  obtain ⟨Θ, hΘ, hΘe⟩ := hθ 2
  obtain ⟨Φ, hΦ, hΦe⟩ := hz.sobolev_φ 3
  refine ⟨fun i r => prodL le_rfl (Θ r) (derivL 2 i (Φ r)), fun i => ⟨?_, fun r hr => ⟨fun x => ?_, ?_⟩⟩⟩
  · exact ((prodL le_rfl).continuous.comp_continuousOn hΘ.continuousOn).clm_apply
      ((derivL 2 i).continuous.comp_continuousOn hΦ.continuousOn)
  · have h1 : backwardTemp D t φ₁ r = (Φ r).eval := ((funext (hΦe r hr)).trans (temp_eq hD hz hr)).symm
    rw [eval_prodL, hΘe r hr, h1, grad_eval le_rfl]
  · have h2 : (prodL le_rfl (Θ r) (derivL 2 i (Φ r))).eval = fun x => (Θ r).eval x * (derivL 2 i (Φ r)).eval x :=
      funext (eval_prodL le_rfl _ _)
    rw [h2]
    exact integrable_eval_mul le_rfl _ _

/-- The velocity equation in `H²` after the projection. -/
lemma vel_duhamel (hν : 0 < ν) (hD : 0 < D) (hz : IsBackwardFluid ν D (fun _ _ => 0) θ t w₁ φ₁ z)
    {F : Fin 3 → ℝ → Hs 2} (hF : ∀ i, ContinuousOn (F i) (Icc 0 t))
    (hFe : ∀ i, ∀ r ∈ Icc 0 t, ∀ x, (F i r).eval x = θ r x * gradScalar3D (backwardTemp D t φ₁ r) x i)
    {W : Fin 3 → ℝ → Hs 4} (hW : ∀ i, ContDiffOn ℝ 1 (W i) (Icc 0 t))
    (hWe : ∀ i, ∀ r ∈ Icc 0 t, ∀ x, (W i r).eval x = z.w r x i) (l : Fin 3) {s : ℝ} (hs : s ∈ Icc 0 t) :
    inclTwo 2 (W l s) = heatS hν.le 2 (t - s) (inclTwo 2 (W l t)) +
      ∫ r in s..t, heatS hν.le 2 (r - s) (projSum l fun i => F i r) := by
  obtain ⟨Q, hQ, hQe⟩ := hz.sobolev_q 3
  have ht : t ∈ Icc 0 t := ⟨hs.1.trans hs.2, le_rfl⟩
  have hG : ∀ i, ContinuousOn (fun r => F i r + derivL 2 i (Q r)) (Icc 0 t) := fun i =>
    (hF i).add ((derivL 2 i).continuous.comp_continuousOn hQ.continuousOn)
  -- the equation of each component, with the pressure
  have h1 : ∀ i, inclTwo 2 (W i s) = heatS hν.le 2 (t - s) (inclTwo 2 (W i t)) +
      ∫ r in s..t, heatS hν.le 2 (r - s) (F i r + derivL 2 i (Q r)) := fun i => by
    refine curve_duhamel (n := 2) hν.le le_rfl (hW i) (hWe i) (hG i) (fun r hr x => ?_) hs
    have h2 := hz.velocity r hr x i
    have h3 : (F i r + derivL 2 i (Q r)).eval x =
        θ r x * gradScalar3D (z.φ r) x i + gradScalar3D (z.q r) x i := by
      have h4 : z.q r = (Q r).eval := (funext (hQe r hr)).symm
      rw [eval_add le_rfl, hFe i r hr, temp_eq hD hz hr, h4, grad_eval le_rfl]
    rw [h3]
    convert h2 using 2
    simp only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero]
    ring
  -- the solution is solenoidal
  have hdiv : ∀ r ∈ Icc 0 t, projSum l (fun i => inclTwo 2 (W i r)) = inclTwo 2 (W l r) := fun r hr => by
    refine projSum_of_divFree l _ ?_
    have h2 : ∑ i : Fin 3, derivL 3 i (W i r) = 0 := by
      refine eval_inj (by norm_num) fun x => ?_
      rw [← evalL_apply (by norm_num) x, map_sum, eval_zero (by norm_num), ← hz.divergence_free r hr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : (fun y => z.w r y i) = (W i r).eval := (funext (hWe i r hr)).symm
      rw [h3, grad_eval (by norm_num), evalL_apply]
    have h4 : ∀ᵐ k : Vec3, ∀ i : Fin 3, hatFn (derivL 3 i (W i r)) k = Complex.I * (k i : ℂ) * hatFn (W i r) k ∧
        hatFn (inclTwo 2 (W i r)) k = hatFn (W i r) k :=
      ae_all_iff.mpr fun i => (hatFn_derivL i (W i r)).and (hatFn_inclTwo (W i r))
    have h5 := hatFn_sum_three fun i => derivL 3 i (W i r)
    rw [h2] at h5
    filter_upwards [h4, h5, hatFn_zero (n := 3)] with k e1 e2 e3
    rw [e3] at e2
    have h6 : Complex.I * ∑ i : Fin 3, (k i : ℂ) * hatFn (inclTwo 2 (W i r)) k = 0 := by
      rw [e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(e1 i).1, (e1 i).2]
      ring
    exact (mul_eq_zero.mp h6).resolve_left Complex.I_ne_zero
  have hint : ∀ i, IntervalIntegrable (fun r => heatS hν.le 2 (r - s) (F i r + derivL 2 i (Q r))) volume s t := fun i =>
    (heatS_continuousOn hν.le ((hG i).mono (Icc_subset_Icc_left hs.1)) s).intervalIntegrable_of_Icc hs.2
  rw [← hdiv s hs, ← hdiv t ht, funext h1, projSum_add, projSum_heatS, projSum_integral l hint]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [projSum_heatS, projSum_add, projSum_grad, add_zero]

/-- A jointly measurable choice of the transforms of the projected source. -/
lemma source_hat_aesm {F : Fin 3 → ℝ → Hs 2} (hF : ∀ i, ContinuousOn (F i) (Icc 0 t)) (l : Fin 3) {s : ℝ}
    (hs : s ∈ Icc 0 t) :
    AEStronglyMeasurable (Function.uncurry fun (r : ℝ) (k : Vec3) =>
      (cF : ℂ) * transverseProjC k (fun i => fourierTransform3D (F i r).eval k) l)
      ((volume.restrict (Ioo s t)).prod volume) := by
  have h0 : (0 : ℝ) ≤ t := hs.1.trans hs.2
  have hc : ∀ i, Continuous (IccExtend h0 ((Icc 0 t).domRestrict (F i))) := fun i =>
    (continuousOn_iff_continuous_domRestrict.mp (hF i)).Icc_extend'
  have hm : ∀ i, Measurable fun q : ℝ × Vec3 => (IccExtend h0 ((Icc 0 t).domRestrict (F i)) q.1).eval q.2 := fun i =>
    ((continuous_eval_uncurry le_rfl).comp (((hc i).comp continuous_fst).prodMk continuous_snd)).measurable
  have h1 : Measurable fun q : ℝ × Vec3 => (cF : ℂ) * transverseProjC q.2 (fun i =>
      fourierTransform3D (fun x => (IccExtend h0 ((Icc 0 t).domRestrict (F i)) q.1).eval x) q.2) l :=
    measurable_const.mul (BulkField.Cov.transverseProjC_param_measurable
      (fun i => BulkField.Cov.fourier_param_measurable (hm i)) l)
  refine h1.aestronglyMeasurable.congr ?_
  have h2 : ∀ᵐ q ∂((volume.restrict (Ioo s t)).prod (volume : Measure Vec3)), q.1 ∈ Ioo s t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [h2] with q hq
  have h3 : q.1 ∈ Icc 0 t := ⟨hs.1.trans hq.1.le, hq.2.le⟩
  have h4 : ∀ i, IccExtend h0 ((Icc 0 t).domRestrict (F i)) q.1 = F i q.1 := fun i => by
    rw [IccExtend_of_mem h0 _ h3]
    rfl
  simp only [h4]
  rfl

/-- The transform of the velocity is the integral of Section 7. -/
theorem vel_hasHat (hν : 0 < ν) (hD : 0 < D) (hθ : IsSobolevCurve t θ) (f : FluidTest)
    (hz : IsBackwardFluid ν D (fun _ _ => 0) θ t (lerayField f.w) f.φ z) (l : Fin 3) {s : ℝ} (hs : s ∈ Icc 0 t) :
    HasHat 4 (fun x => z.w s x l) (fun k => backwardVelHat D ν θ t f s k l) := by
  have ht : t ∈ Icc 0 t := ⟨hs.1.trans hs.2, le_rfl⟩
  obtain ⟨F, hF⟩ := exists_source hθ hD hz
  choose W hW hWe using fun i => hz.sobolev_w i 4
  refine ⟨W l s, hWe l s hs, ?_⟩
  have hsub : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs.1
  have hg : ∀ r ∈ Icc s t, hatFn (projSum l fun i => F i r) =ᵐ[volume]
      fun k => (cF : ℂ) * transverseProjC k (fun i => fourierTransform3D (F i r).eval k) l := fun r hr => by
    have h1 : ∀ᵐ k : Vec3, ∀ i, hatFn (F i r) k = (cF : ℂ) * fourierTransform3D (F i r).eval k :=
      ae_all_iff.mpr fun i => hatFn_eq_ft le_rfl (F i r) ((hF i).2 r (hsub hr)).2
    filter_upwards [hatFn_projSum l fun i => F i r, h1] with k e1 e2
    rw [e1, transverseProjC_eq_sum, transverseProjC_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i]
    ring
  have h := hatFn_duhamel hν.le le_rfl hs.2
    ((continuousOn_projSum l fun i => (hF i).1).mono hsub)
    (vel_duhamel hν hD hz (fun i => (hF i).1) (fun i r hr => ((hF i).2 r hr).1) hW hWe l hs) hg
    (source_hat_aesm (fun i => (hF i).1) l hs)
  have h0 := hatFn_leray le_rfl f l (inclTwo 2 (W l t)) fun x =>
    ((eval_inclTwo (W l t) x).trans (hWe l t ht x)).trans (congrFun (hz.terminal_w x) l)
  filter_upwards [h, h0, hatFn_inclTwo (W l s)] with k e1 e2 e3
  rw [← e3, e1, e2, backwardVelHat, mul_add, ← integral_const_mul]
  congr 1
  · ring
  · refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have h2 : ∀ i, (F i r).eval = fun x => smul3 (θ r x) (gradScalar3D (backwardTemp D t f.φ r) x) i := fun i =>
      funext (((hF i).2 r ⟨hs.1.trans hr.1.le, hr.2.le⟩).1)
    have h3 : (fun i => fourierTransform3D (F i r).eval k) = vecFourierTransform3D
        (fun x => smul3 (θ r x) (gradScalar3D (backwardTemp D t f.φ r) x)) k := by
      funext i
      rw [h2 i]
      rfl
    rw [h3]
    ring

end

end HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux
