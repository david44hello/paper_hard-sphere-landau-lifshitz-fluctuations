-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
import HardSphereFluctuations.Proofs.BulkField.Limits.Fourier
import HardSphereFluctuations.Proofs.BulkField.Limits.Probe
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Limits of the response when the gradients converge pointwise

Dominated convergence in the age `r`, on `(0, t)` for all tests and on `(0, ∞)` for tests of integral zero.
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

lemma driftG_integrand_aesm_lim {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) {G : ℝ → Vec3 → Vec3}
    (hG : IsGradField M G) (φ : SchwartzMap Vec3 ℝ) (τ t : ℝ) :
    AEStronglyMeasurable
      (fun r : ℝ => velG ν (gradProbe (G (τ - r)) (D * r) (fun x => φ x)) (t - r))
      (volume.restrict (Ioo 0 τ)) :=
  ((driftG_integrand_continuousOn hD hν hG φ τ t).mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo

lemma IsGradField.bound_nonneg_lim {M : ℝ} {G : ℝ → Vec3 → Vec3} (hG : IsGradField M G) : 0 ≤ M :=
  (abs_nonneg _).trans (hG.bound 0 le_rfl 0 0)

lemma driftG_tendsto_proof {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) {ι : Type} {l : Filter ι}
    [l.IsCountablyGenerated] {G : ι → ℝ → Vec3 → Vec3} (hG : ∀ i, IsGradField M (G i)) (g : Vec3)
    (hlim : ∀ s : ℝ, 0 ≤ s → ∀ (x : Vec3) (a : Fin 3), Tendsto (fun i => G i s x a) l (𝓝 (g a)))
    (φ : SchwartzMap Vec3 ℝ) (t : ℝ) :
    Tendsto (fun i => driftG D ν (G i) (fun x => φ x) 0 t) l
      (𝓝 (driftG D ν (fun _ _ => g) (fun x => φ x) 0 t)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨i₀⟩ := hl.nonempty
  have hM : 0 ≤ M := (hG i₀).bound_nonneg_lim
  unfold driftG
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * M * Real.sqrt (∫ x : Vec3, (φ x) ^ 2))
    (Eventually.of_forall fun i => driftG_integrand_aesm_lim hD hν (hG i) φ _ _)
    (Eventually.of_forall fun i => ?_) (integrable_const _) ?_).neg
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => ?_)
    have hr' : 0 ≤ 0 + t - r := by linarith [hr.2]
    exact velG_gradProbe_norm_le_test ν hM ((hG i).continuous_slice hr') ((hG i).bound _ hr') _ φ _
  · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => ?_)
    have hr' : 0 ≤ 0 + t - r := by linarith [hr.2]
    exact velG_gradProbe_tendsto ν (Eventually.of_forall fun i =>
      ⟨(hG i).continuous_slice hr', (hG i).bound _ hr'⟩) g (hlim _ hr')
      (mul_nonneg hD.le hr.1.le) φ _

/-- The response as an integral over all ages. -/
lemma driftG_eq_indicator_lim (D ν : ℝ) (G : ℝ → Vec3 → Vec3) (φ : Vec3 → ℝ) (t₀ t : ℝ) :
    driftG D ν G φ t₀ t = -∫ r in Ioi (0 : ℝ), (Ioo (0 : ℝ) (t₀ + t)).indicator
      (fun r => velG ν (gradProbe (G (t₀ + t - r)) (D * r) φ) (t - r)) r := by
  unfold driftG
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right fun r hr => hr.1]

lemma driftG_tendsto_stationary_proof {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) {ι : Type}
    {l : Filter ι} [l.IsCountablyGenerated] {G : ι → ℝ → Vec3 → Vec3}
    (hG : ∀ i, IsGradField M (G i)) (g : Vec3) {t₀ : ι → ℝ} (ht₀ : Tendsto t₀ l atTop)
    (hlim : ∀ (u : ℝ) (x : Vec3) (a : Fin 3), Tendsto (fun i => G i (t₀ i + u) x a) l (𝓝 (g a)))
    (φ : SchwartzMap Vec3 ℝ) (hφ : ∫ x : Vec3, φ x = 0) (t : ℝ) :
    Tendsto (fun i => driftG D ν (G i) (fun x => φ x) (t₀ i) t) l
      (𝓝 (driftInfG D ν g (fun x => φ x) t)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨i₀⟩ := hl.nonempty
  have hM : 0 ≤ M := (hG i₀).bound_nonneg_lim
  obtain ⟨C, hC, hdec⟩ := heatEvol_meanZero_decay hD φ hφ
  simp only [driftG_eq_indicator_lim]
  unfold driftInfG
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun r => 2 * M * (C * (1 + r) ^ (-((5 : ℝ) / 4))))
    (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_)
    (((integrableOn_one_add_rpow_lim (by norm_num)).const_mul C).const_mul _) ?_).neg
  · refine AEStronglyMeasurable.mono_measure ?_ Measure.restrict_le_self
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (driftG_integrand_aesm_lim hD hν (hG i) φ _ _)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => ?_)
    have hr0 : 0 < r := hr
    by_cases hmem : r ∈ Ioo (0 : ℝ) (t₀ i + t)
    · rw [indicator_of_mem hmem]
      have hr' : 0 ≤ t₀ i + t - r := by linarith [hmem.2]
      exact (velG_gradProbe_norm_le ν hM ((hG i).continuous_slice hr') ((hG i).bound _ hr') _ φ _).trans
        (mul_le_mul_of_nonneg_left (hdec r hr0.le) (by positivity))
    · rw [indicator_of_notMem hmem, norm_zero]
      positivity
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr => ?_)
    have hr0 : 0 < r := hr
    have hev : ∀ᶠ i in l, r < t₀ i + t := by
      filter_upwards [ht₀.eventually_gt_atTop (r - t)] with i hi
      linarith
    refine (velG_gradProbe_tendsto (M := M) ν (H := fun i => G i (t₀ i + t - r)) ?_ g ?_
      (mul_nonneg hD.le hr0.le) φ (t - r)).congr' ?_
    · filter_upwards [hev] with i hi
      have hr' : 0 ≤ t₀ i + t - r := by linarith
      exact ⟨(hG i).continuous_slice hr', (hG i).bound _ hr'⟩
    · intro x j
      simpa only [add_sub_assoc] using hlim (t - r) x j
    · filter_upwards [hev] with i hi
      rw [indicator_of_mem (show r ∈ Ioo (0 : ℝ) (t₀ i + t) from ⟨hr0, hi⟩)]

end HardSphereFluctuations.Proofs.BulkField
