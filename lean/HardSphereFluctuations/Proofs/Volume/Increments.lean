-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Features
public import HardSphereFluctuations.Proofs.Volume.Tests
public import HardSphereFluctuations.Proofs.Volume.Increments.Features

@[expose] public section

/-!
# The increments in time on the invariant tests

A collision does not change `h = a + b · v + d |v|²`. So the noise vanishes on `h`, and only the transport `κ⁻¹ v ·
∇_x h` remains in the equation for the terminal time. The increments are at most `C |t - s|`, uniformly in the
density.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators
open MeasureTheory Set
open IncrementsAux

variable {κ T γ A : ℝ} {h : Vec3 → Vec3 → ℝ}

/-- The evolution as a function of the terminal time:
`𝒰(r, t) h - 𝒰(r, s) h = κ⁻¹ ∫_s^t 𝒰(r, τ) (v · ∇_x h) dτ` for `r ≤ s ≤ t`. -/
theorem mildEvolution_terminal_increment (hκ : 0 < κ) (hγ : 0 < γ) (hA : 0 ≤ A) {G : ℝ → Vec3 → Vec3 → ℝ}
    (hG : IsGaussianDensity T γ A G) (hh : IsInvariantTest h) {r s t : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (x v : Vec3) :
    IntegrableOn (fun τ => mildEvolution κ G τ (Lemma62.freeTransport h) r x v) (Icc s t) ∧
      mildEvolution κ G t h r x v - mildEvolution κ G s h r x v =
        κ⁻¹ * ∫ τ in Icc s t, mildEvolution κ G τ (Lemma62.freeTransport h) r x v := by
  obtain ⟨i1, e1⟩ := mildEvolution_invariant_test hκ hγ hA hG hh hr (hrs.trans hst) ht x v
  obtain ⟨i2, e2⟩ := mildEvolution_invariant_test hκ hγ hA hG hh hr hrs (hst.trans ht) x v
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hst).mp (i2.symm.trans i1), ?_⟩
  rw [e1, e2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst,
    ← intervalIntegral.integral_interval_sub_left i1 i2]
  ring

/-- The increment of the integrands, with one constant for all densities. -/
theorem exists_cloudFeature_increment (hκ : 0 < κ) (hγ : 0 < γ) (hA : 0 ≤ A) (hh : IsInvariantTest h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ G : ℝ → Vec3 → Vec3 → ℝ, IsGaussianDensity T γ A G →
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖cloudFeature κ G t h - cloudFeature κ G s h‖ ≤ K * |t - s| := by
  have hb : 0 < γ / 4 := by positivity
  obtain ⟨C, hf⟩ := IsInvariantTest.slowGrowth hh hb
  obtain ⟨C₁, hg⟩ := IsInvariantTest.slowGrowth_transport hh hb
  obtain ⟨K₀, hK₀, hK⟩ := exists_cloudFeature_bound (T := T) hκ hA hb.le (by linarith : 2 * (γ / 4) < γ)
  have hC₁ := hg.nonneg
  refine ⟨Real.sqrt 2 * (κ⁻¹ * (K₀ * C₁)), by positivity, fun G hG => ?_⟩
  have key : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖cloudFeature κ G t h - cloudFeature κ G s h‖ ≤ Real.sqrt 2 * (κ⁻¹ * (K₀ * C₁)) * (t - s) :=
    fun s hs t ht hst => by
      have h1 := cloudFeature_increment_sq hκ hγ hA hG hh (fun τ hτ => hK G hG C₁ _ hg τ hτ)
        (fun τ hτ => (hK G hG C h hf τ hτ).1) hs ht hst
      have hts : 0 ≤ t - s := sub_nonneg.mpr hst
      refine (abs_le_of_sq_le_sq' (h1.trans_eq ?_) (by positivity)).2
      have h2 := Real.sq_sqrt (zero_le_two (α := ℝ))
      linear_combination -(κ⁻¹ ^ 2 * (t - s) ^ 2 * (K₀ * C₁) ^ 2) * h2
  intro s hs t ht
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact key s hs t ht hst
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact key t ht s hs hst

end HardSphereFluctuations.Proofs.Volume
