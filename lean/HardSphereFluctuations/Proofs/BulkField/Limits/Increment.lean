-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
import HardSphereFluctuations.Proofs.BulkVelocityHeatIntegral
import HardSphereFluctuations.Proofs.BulkField.Limits.Fourier
import HardSphereFluctuations.Proofs.BulkField.Limits.Probe
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Time increments of the tested fields

The response is Lipschitz in time. The stationary fields have square increments `O(|t - s|)`.
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### The stationary fields -/

/-- `∫ E (1 - e^{-c |k|² τ}) ≤ c τ ∫ |k|² B` for `0 ≤ E ≤ B`. -/
lemma integral_sub_exp_le_lim {E B : Vec3 → ℝ} (hE : Integrable E) (hE0 : ∀ k, 0 ≤ E k)
    (hEB : ∀ k, E k ≤ B k) (hB : Integrable (fun k => normSq3 k * B k)) {c τ : ℝ} (hc : 0 ≤ c)
    (hτ : 0 ≤ τ) :
    (∫ k, E k) - ∫ k, E k * Real.exp (-(c * normSq3 k * τ)) ≤ c * τ * ∫ k, normSq3 k * B k := by
  have hx : ∀ k, 0 ≤ c * normSq3 k * τ := fun k =>
    mul_nonneg (mul_nonneg hc (normSq3_nonneg_lim k)) hτ
  have hint : Integrable (fun k => E k * Real.exp (-(c * normSq3 k * τ))) := by
    refine hE.mono' (hE.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable
      (((continuous_const.mul continuous_normSq3_lim).mul continuous_const).neg.rexp)))
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hE0 k) (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right (hE0 k) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx k)))
  rw [← integral_sub hE hint, ← integral_const_mul]
  refine integral_mono (hE.sub hint) (hB.const_mul _) fun k => ?_
  dsimp only
  have h1 : 1 - Real.exp (-(c * normSq3 k * τ)) ≤ c * normSq3 k * τ := by
    linarith [Real.add_one_le_exp (-(c * normSq3 k * τ))]
  calc E k - E k * Real.exp (-(c * normSq3 k * τ))
      = E k * (1 - Real.exp (-(c * normSq3 k * τ))) := by ring
    _ ≤ E k * (c * normSq3 k * τ) := mul_le_mul_of_nonneg_left h1 (hE0 k)
    _ ≤ B k * (c * normSq3 k * τ) := mul_le_mul_of_nonneg_right (hEB k) (hx k)
    _ = _ := by ring

/-- Square increments of a stationary family with covariance `p ∫ E e^{-c |k|² |t - s|}`. -/
lemma stationary_increment_lim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y : ℝ → H} {E B : Vec3 → ℝ} (hE : Integrable E) (hE0 : ∀ k, 0 ≤ E k) (hEB : ∀ k, E k ≤ B k)
    (hB : Integrable (fun k => normSq3 k * B k)) {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hY : ∀ t s : ℝ, inner ℝ (Y t) (Y s) = p * ∫ k, E k * Real.exp (-(c * normSq3 k * |t - s|)))
    (s t : ℝ) :
    ‖Y t - Y s‖ ^ 2 ≤ 2 * p * c * (∫ k, normSq3 k * B k) * |t - s| := by
  have hdiag : ∀ r : ℝ, ‖Y r‖ ^ 2 = p * ∫ k, E k := fun r => by
    rw [← real_inner_self_eq_norm_sq, hY r r]
    simp
  rw [norm_sub_sq_real, hdiag, hdiag, hY t s]
  have h := mul_le_mul_of_nonneg_left
    (integral_sub_exp_le_lim hE hE0 hEB hB hc (abs_nonneg (t - s))) hp
  linarith

lemma transverseProjC_measurable_lim {v : Vec3 → Fin 3 → ℂ} (hv : ∀ i, Continuous fun k => v k i)
    (i : Fin 3) : Measurable (fun k : Vec3 => transverseProjC k (v k) i) := by
  have hq : Measurable (fun k : Vec3 => ((normSq3 k : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_normSq3_lim).measurable
  have hk : ∀ j : Fin 3, Continuous (fun k : Vec3 => ((k j : ℝ) : ℂ)) := fun j => by fun_prop
  have hdot : Measurable (fun k : Vec3 => ∑ j : Fin 3, (k j : ℂ) * v k j) :=
    (continuous_finsetSum _ fun j _ => (hk j).mul (hv j)).measurable
  unfold transverseProjC
  exact (hv i).measurable.sub ((hdot.div hq).mul (hk i).measurable)

lemma velG_increment_le_proof {ν : ℝ} (hν : 0 < ν) (f : FluidTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, ‖velG ν f.w t - velG ν f.w s‖ ^ 2 ≤ C * |t - s| := by
  have hw := FluidTest_w_admissible f
  set E : Vec3 → ℝ := fun k => ∑ i : Fin 3, ‖transverseProjC k (vecFourierTransform3D f.w k) i‖ ^ 2
  set B : Vec3 → ℝ := fun k => ∑ i : Fin 3, ‖fourierTransform3D (fun x => f.vel i x) k‖ ^ 2
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hEB : ∀ k, E k ≤ B k := fun k => BulkVelHeat.transverseProjC_norm_sq_le k _
  have hBi : Integrable B := integrable_finsetSum _ fun i _ => schwartz_fourier_sq_integrable (f.vel i)
  have hqB : Integrable (fun k => normSq3 k * B k) := by
    simp only [B, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => schwartz_fourier_grad_integrable (f.vel i)
  have hcont : ∀ i, Continuous fun k => vecFourierTransform3D f.w k i := fun i =>
    fourierTransform3D_continuous_lim (hw i).1
  have hEm : Measurable E := Finset.measurable_fun_sum _ fun i _ =>
    (transverseProjC_measurable_lim hcont i).norm.pow_const 2
  have hE : Integrable E := hBi.mono' hEm.aestronglyMeasurable (ae_of_all _ fun k => by
    rw [Real.norm_of_nonneg (hE0 k)]; exact hEB k)
  have hcov : ∀ t s : ℝ, inner ℝ (velG ν f.w t) (velG ν f.w s) = (2 * Real.pi) ^ (-(3 : ℝ)) *
      ∫ k, E k * Real.exp (-(ν * normSq3 k * |t - s|)) := fun t s => by
    rw [velG_inner hν hw hw]
    unfold solenoidalVelCrossCov integral3D
    congr 1
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only [E]
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hqB0 : 0 ≤ ∫ k, normSq3 k * B k := integral_nonneg fun k =>
    mul_nonneg (normSq3_nonneg_lim k) ((hE0 k).trans (hEB k))
  exact ⟨_, by positivity, stationary_increment_lim (Y := fun t => velG ν f.w t) hE hE0 hEB hqB hν.le
    (by positivity) hcov⟩

lemma eqTempG_increment_le_proof {D : ℝ} (hD : 0 < D) (φ : SchwartzMap Vec3 ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      ‖eqTempG D (fun x => φ x) t - eqTempG D (fun x => φ x) s‖ ^ 2 ≤ C * |t - s| := by
  have hφ := schwartz_admissible φ
  set E : Vec3 → ℝ := fun k => ‖fourierTransform3D (fun x => φ x) k‖ ^ 2
  have hE0 : ∀ k, 0 ≤ E k := fun k => sq_nonneg _
  have hcov : ∀ t s : ℝ, inner ℝ (eqTempG D (fun x => φ x) t) (eqTempG D (fun x => φ x) s) =
      (1 / thermalHeatCapacity * (2 * Real.pi) ^ (-(3 : ℝ))) *
        ∫ k, E k * Real.exp (-(D * normSq3 k * |t - s|)) := fun t s => by
    rw [eqTempG_inner hD hφ hφ]
    unfold eqCrossCovFourier integral3D
    congr 1
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only [E, testPairHat]
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hc : (0 : ℝ) < thermalHeatCapacity := by norm_num [thermalHeatCapacity]
  have hqB0 : 0 ≤ ∫ k, normSq3 k * E k := integral_nonneg fun k =>
    mul_nonneg (normSq3_nonneg_lim k) (hE0 k)
  exact ⟨_, by positivity, stationary_increment_lim (Y := fun t => eqTempG D (fun x => φ x) t)
    (schwartz_fourier_sq_integrable φ) hE0 (fun _ => le_rfl) (schwartz_fourier_grad_integrable φ)
    hD.le (by positivity) hcov⟩

/-! ### The response -/

lemma driftG_eq_interval_lim (D ν : ℝ) (G : ℝ → Vec3 → Vec3) (φ : Vec3 → ℝ) {t₀ t : ℝ}
    (h : 0 ≤ t₀ + t) :
    driftG D ν G φ t₀ t = -∫ r in (0 : ℝ)..(t₀ + t),
      velG ν (gradProbe (G (t₀ + t - r)) (D * r) φ) (t - r) := by
  unfold driftG
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]

/-- The two parts of an increment: the extra segment of length `h` and the common segment. -/
lemma driftG_sub_eq_lim {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) (φ : SchwartzMap Vec3 ℝ)
    {G : ℝ → Vec3 → Vec3} (hG : IsGradField M G) {t₀ s h : ℝ} (hs : 0 ≤ t₀ + s) (hh : 0 ≤ h) :
    driftG D ν G (fun x => φ x) t₀ (s + h) - driftG D ν G (fun x => φ x) t₀ s =
      -((∫ r in (0 : ℝ)..h, velG ν (gradProbe (G (t₀ + (s + h) - r)) (D * r) (fun x => φ x))
          (s + h - r)) +
        ∫ r in (0 : ℝ)..(t₀ + s),
          (velG ν (gradProbe (G (t₀ + s - r)) (D * (r + h)) (fun x => φ x)) (s - r) -
            velG ν (gradProbe (G (t₀ + s - r)) (D * r) (fun x => φ x)) (s - r))) := by
  have hτ : 0 ≤ t₀ + (s + h) := by linarith
  rw [driftG_eq_interval_lim _ _ _ _ hτ, driftG_eq_interval_lim _ _ _ _ hs]
  set F : ℝ → GL2 := fun r =>
    velG ν (gradProbe (G (t₀ + (s + h) - r)) (D * r) (fun x => φ x)) (s + h - r) with hF
  set F' : ℝ → GL2 := fun r =>
    velG ν (gradProbe (G (t₀ + s - r)) (D * r) (fun x => φ x)) (s - r) with hF'
  have hFc : ContinuousOn F (Icc 0 (t₀ + (s + h))) :=
    driftG_integrand_continuousOn hD hν hG φ _ _
  have hFc' : ContinuousOn F' (Icc 0 (t₀ + s)) := driftG_integrand_continuousOn hD hν hG φ _ _
  have hshift : ∀ r : ℝ, F (r + h) =
      velG ν (gradProbe (G (t₀ + s - r)) (D * (r + h)) (fun x => φ x)) (s - r) := fun r => by
    simp only [hF]
    rw [show t₀ + (s + h) - (r + h) = t₀ + s - r by ring, show s + h - (r + h) = s - r by ring]
  have hF1 : IntervalIntegrable F volume 0 h :=
    (hFc.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hh
  have hF2 : IntervalIntegrable F volume h (t₀ + (s + h)) :=
    (hFc.mono (Icc_subset_Icc_left hh)).intervalIntegrable_of_Icc (by linarith)
  have hF3 : IntervalIntegrable (fun r => F (r + h)) volume 0 (t₀ + s) :=
    (hFc.comp (by fun_prop) fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
      ).intervalIntegrable_of_Icc hs
  have hsplit : ∫ r in (0 : ℝ)..(t₀ + (s + h)), F r =
      (∫ r in (0 : ℝ)..h, F r) + ∫ r in (0 : ℝ)..(t₀ + s), F (r + h) := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals hF1 hF2]
  have hcommon : (∫ r in (0 : ℝ)..(t₀ + s),
      (velG ν (gradProbe (G (t₀ + s - r)) (D * (r + h)) (fun x => φ x)) (s - r) - F' r)) =
      (∫ r in (0 : ℝ)..(t₀ + s), F (r + h)) - ∫ r in (0 : ℝ)..(t₀ + s), F' r := by
    rw [← intervalIntegral.integral_sub hF3 (hFc'.intervalIntegrable_of_Icc hs)]
    simp only [hshift]
  rw [hsplit, hcommon]
  abel

/-- The increment over a step `h ≥ 0`. -/
lemma driftG_step_le_lim {D ν M C : ℝ} (hD : 0 < D) (hν : 0 < ν) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (φ : SchwartzMap Vec3 ℝ)
    (hinc : ∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      Real.sqrt (∫ x : Vec3, (heatEvol (D * (r + h)) (fun x => φ x) x -
        heatEvol (D * r) (fun x => φ x) x) ^ 2) ≤ C * h * (1 + r) ^ (-((7 : ℝ) / 4)))
    {G : ℝ → Vec3 → Vec3} (hG : IsGradField M G) {t₀ s h : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s)
    (hh : 0 ≤ h) :
    ‖driftG D ν G (fun x => φ x) t₀ (s + h) - driftG D ν G (fun x => φ x) t₀ s‖ ≤
      (2 * M * Real.sqrt (∫ x : Vec3, (φ x) ^ 2) +
        2 * M * C * ∫ r in Ioi (0 : ℝ), (1 + r) ^ (-((7 : ℝ) / 4))) * h := by
  have hσ : 0 ≤ t₀ + s := by linarith
  have hK := integrableOn_one_add_rpow_lim (p := -((7 : ℝ) / 4)) (by norm_num)
  rw [driftG_sub_eq_lim hD hν φ hG hσ hh, norm_neg]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖∫ r in (0 : ℝ)..h, velG ν (gradProbe (G (t₀ + (s + h) - r)) (D * r) (fun x => φ x))
      (s + h - r)‖ ≤ 2 * M * Real.sqrt (∫ x : Vec3, (φ x) ^ 2) * h := by
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
      (C := 2 * M * Real.sqrt (∫ x : Vec3, (φ x) ^ 2))
      (f := fun r => velG ν (gradProbe (G (t₀ + (s + h) - r)) (D * r) (fun x => φ x)) (s + h - r))
      fun r hr => by
        rw [uIoc_of_le hh] at hr
        have hr' : 0 ≤ t₀ + (s + h) - r := by linarith [hr.2]
        exact velG_gradProbe_norm_le_test ν hM (hG.continuous_slice hr') (hG.bound _ hr') _ φ _
    rwa [sub_zero, abs_of_nonneg hh] at h2
  have h3 : ‖∫ r in (0 : ℝ)..(t₀ + s),
      (velG ν (gradProbe (G (t₀ + s - r)) (D * (r + h)) (fun x => φ x)) (s - r) -
        velG ν (gradProbe (G (t₀ + s - r)) (D * r) (fun x => φ x)) (s - r))‖ ≤
      ∫ r in (0 : ℝ)..(t₀ + s), 2 * M * C * h * (1 + r) ^ (-((7 : ℝ) / 4)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hσ (ae_of_all _ fun r hr => ?_) ?_
    · have hr' : 0 ≤ t₀ + s - r := by linarith [hr.2]
      have hr0 : 0 ≤ r := hr.1.le
      refine (velG_gradProbe_age_le ν hM (hG.continuous_slice hr') (hG.bound _ hr')
        (a := D * (r + h)) (b := D * r) (by positivity) (by positivity) φ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hinc r h hr0 hh) (by positivity)).trans_eq ?_
      ring
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ]
      exact (hK.mono_set Ioc_subset_Ioi_self).const_mul _
  have h4 : ∫ r in (0 : ℝ)..(t₀ + s), 2 * M * C * h * (1 + r) ^ (-((7 : ℝ) / 4)) ≤
      2 * M * C * h * ∫ r in Ioi (0 : ℝ), (1 + r) ^ (-((7 : ℝ) / 4)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hσ]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hK ?_
      (Eventually.of_forall fun r hr => Ioc_subset_Ioi_self hr)) (by positivity)
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => ?_)
    exact Real.rpow_nonneg (by linarith [mem_Ioi.mp hr]) _
  linarith

lemma driftG_increment_le_proof {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) (hM : 0 ≤ M)
    (φ : SchwartzMap Vec3 ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : ℝ → Vec3 → Vec3, IsGradField M G → ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        ‖driftG D ν G (fun x => φ x) t₀ t - driftG D ν G (fun x => φ x) t₀ s‖ ≤ C * |t - s| := by
  obtain ⟨C, hC, hinc⟩ := heatEvol_increment_L2_le hD φ
  have hK0 : 0 ≤ ∫ r in Ioi (0 : ℝ), (1 + r) ^ (-((7 : ℝ) / 4)) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr =>
      Real.rpow_nonneg (by linarith [mem_Ioi.mp hr]) _
  refine ⟨2 * M * Real.sqrt (∫ x : Vec3, (φ x) ^ 2) +
    2 * M * C * ∫ r in Ioi (0 : ℝ), (1 + r) ^ (-((7 : ℝ) / 4)), by positivity,
    fun G hG t₀ ht₀ s t hs ht => ?_⟩
  rcases le_total s t with hst | hst
  · have h := driftG_step_le_lim hD hν hM hC φ hinc hG ht₀ hs (sub_nonneg.mpr hst)
    rw [add_sub_cancel] at h
    rwa [abs_of_nonneg (sub_nonneg.mpr hst)]
  · have h := driftG_step_le_lim hD hν hM hC φ hinc hG ht₀ ht (sub_nonneg.mpr hst)
    rw [add_sub_cancel] at h
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), norm_sub_rev]

/-! ### The tested field -/

lemma abs_sub_le_sqrt_lim {T s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    |t - s| ≤ Real.sqrt T * Real.sqrt |t - s| := by
  have h1 : |t - s| ≤ T := abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  calc |t - s| = Real.sqrt |t - s| * Real.sqrt |t - s| := (Real.mul_self_sqrt (abs_nonneg _)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _)

lemma norm_add_three_sq_le_lim {H : Type*} [SeminormedAddCommGroup H] (a b c : H) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

lemma fluidG_increment_le_one_lim {D ν M T : ℝ} (hD : 0 < D) (hν : 0 < ν) (hM : 0 ≤ M)
    (f : FluidTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : ℝ → Vec3 → Vec3, IsGradField M G → ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        ‖fluidG D ν G t₀ (t, f) - fluidG D ν G t₀ (s, f)‖ ^ 2 ≤ C * Real.sqrt |t - s| := by
  obtain ⟨C₁, hC₁, h₁⟩ := velG_increment_le_proof hν f
  obtain ⟨C₂, hC₂, h₂⟩ := eqTempG_increment_le_proof hD f.temp
  obtain ⟨C₃, hC₃, h₃⟩ := driftG_increment_le_proof hD hν hM f.temp
  refine ⟨3 * (C₁ + C₂ + C₃ ^ 2 * max T 0) * Real.sqrt T, by positivity,
    fun G hG t₀ ht₀ s hs t ht => ?_⟩
  have hT : |t - s| ≤ max T 0 := (abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩ :
    |t - s| ≤ T).trans (le_max_left _ _)
  have hd : ‖driftG D ν G f.φ t₀ t - driftG D ν G f.φ t₀ s‖ ^ 2 ≤ C₃ ^ 2 * max T 0 * |t - s| := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h₃ G hG t₀ ht₀ s t hs.1 ht.1) 2).trans ?_
    rw [mul_pow, mul_assoc, sq |t - s|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (abs_nonneg _)) (sq_nonneg _)
  have heq : fluidG D ν G t₀ (t, f) - fluidG D ν G t₀ (s, f) =
      (velG ν f.w t - velG ν f.w s) + (eqTempG D f.φ t - eqTempG D f.φ s) +
        (driftG D ν G f.φ t₀ t - driftG D ν G f.φ t₀ s) := by
    simp only [fluidG]
    abel
  rw [heq]
  refine (norm_add_three_sq_le_lim _ _ _).trans ?_
  have hsum : 3 * (‖velG ν f.w t - velG ν f.w s‖ ^ 2 + ‖eqTempG D f.φ t - eqTempG D f.φ s‖ ^ 2 +
      ‖driftG D ν G f.φ t₀ t - driftG D ν G f.φ t₀ s‖ ^ 2) ≤
      3 * (C₁ + C₂ + C₃ ^ 2 * max T 0) * |t - s| := by
    have h2 : ‖eqTempG D f.φ t - eqTempG D f.φ s‖ ^ 2 ≤ C₂ * |t - s| := h₂ s t
    linarith [h₁ s t]
  refine hsum.trans ?_
  rw [mul_assoc _ (Real.sqrt T)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_sqrt_lim hs ht) (by positivity)

lemma fluidG_increment_le_proof {D ν M T : ℝ} (hD : 0 < D) (hν : 0 < ν) (hM : 0 ≤ M)
    {m : ℕ} (f : Fin m → FluidTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : ℝ → Vec3 → Vec3, IsGradField M G → ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
        ‖fluidG D ν G t₀ (t, f j) - fluidG D ν G t₀ (s, f j)‖ ^ 2 ≤ C * Real.sqrt |t - s| := by
  choose C hC h using fun j => fluidG_increment_le_one_lim (T := T) hD hν hM (f j)
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC j, fun G hG t₀ ht₀ s hs t ht j => ?_⟩
  refine (h j G hG t₀ ht₀ s hs t ht).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ j)

end HardSphereFluctuations.Proofs.BulkField
