-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.KineticFeatures
public import HardSphereFluctuations.Proofs.Fluctuation.KineticIncrement.Features

@[expose] public section

/-!
# Increments of the kinetic field

For the invariant tests `H = H(ℙ w, φ)` the noise vanishes, and the equation in the terminal time reads
`Φ^κ(t, H) - Φ^κ(s, H) = κ⁻¹ ∫_s^t Φ^κ(r, v · ∇ₓ H) dr`. This is the first estimate of (6.21), without loss at short
times.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

namespace KineticIncrementAux

lemma isInvariant_hydroKineticTest (f : FluidTest) : IsInvariant (hydroKineticTest f) :=
  isInvariant_hydroTest (lerayField f.w) f.φ

lemma two_mul_ofReal {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    2 * (ENNReal.ofReal x * ENNReal.ofReal y) = ENNReal.ofReal (2 * (x * y)) := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul hx, ENNReal.ofReal_ofNat]

section

variable {κ T B : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ}

/-- If the features of `v · ∇ₓ f` have squared norms of at most `K`, then the increments of the feature of the invariant
`f` have squared norms of at most `2 K (t - s)² / κ²`. -/
lemma kineticFeature_increment_sq (hκ : 0 < κ) (hF : IsTheorem41Background T B B κ F g) {f : Vec3 → Vec3 → ℝ}
    (hf : IsKineticTest f) (hg : IsKineticTest (freeTransport f)) (hinv : IsInvariant f) {K s t : ℝ}
    (hK : ∀ τ ∈ Icc 0 T, ENNReal.ofReal (‖kineticFeature κ F τ (freeTransport f)‖ ^ 2) ≤ ENNReal.ofReal K)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ENNReal.ofReal (‖kineticFeature κ F t f - kineticFeature κ F s f‖ ^ 2) ≤
      2 * (ENNReal.ofReal (κ⁻¹ ^ 2 * (t - s) ^ 2) * ENNReal.ofReal K) := by
  obtain ⟨u, w, hu, hw, huw⟩ := exists_measurable_integrands (hs.1.trans hs.2) hκ hF hg
  have hmem : ∀ τ ∈ Ioc s t, τ ∈ Icc 0 T := fun τ hτ => ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩
  have hsum : ∀ τ ∈ Ioc s t,
      ∫⁻ z, ENNReal.ofReal (initialIntegrand (F 0) (mildEvolution κ F τ (freeTransport f) 0) z ^ 2) ∂phaseVol +
        ∫⁻ q, ENNReal.ofReal (noiseIntegrand F (fun r x v =>
          κ⁻¹ * mildEvolution κ F τ (freeTransport f) r x v) τ q ^ 2) ∂noiseVol ≤ ENNReal.ofReal K := fun τ hτ => by
    obtain ⟨h1, h2⟩ := kineticFeature_memLp hκ hF (hmem τ hτ) hg
    rw [← ofReal_norm_fieldFeature_sq h1 h2]
    exact hK τ (hmem τ hτ)
  obtain ⟨h1, h2⟩ := kineticFeature_memLp hκ hF ht hf
  obtain ⟨h3, h4⟩ := kineticFeature_memLp hκ hF hs hf
  unfold kineticFeature
  rw [ofReal_norm_fieldFeature_sub_sq h1 h2 h3 h4, two_mul]
  refine add_le_add ?_ ?_
  · exact lintegral_sq_average_le hst (initialIntegrand_increment hκ hF hf hg hinv hs ht) hu
      (fun τ hτ => (huw τ (hmem τ hτ)).1) fun τ hτ => le_self_add.trans (hsum τ hτ)
  · exact lintegral_sq_average_le hst (noiseIntegrand_increment hκ hF hf hg hinv hs ht) hw
      (fun τ hτ => (huw τ (hmem τ hτ)).2) fun τ hτ => le_add_self.trans (hsum τ hτ)

end

end KineticIncrementAux

open KineticIncrementAux

/-- The mild evolution of a hydrodynamic test as a function of the terminal time. -/
theorem mildEvolution_terminal_increment {κ T B : ℝ} (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hF : IsTheorem41Background T B B κ F g) (f : FluidTest) {r s t : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (x v : Vec3) :
    IntegrableOn (fun τ => mildEvolution κ F τ (freeTransport (hydroKineticTest f)) r x v) (Icc s t) ∧
      mildEvolution κ F t (hydroKineticTest f) r x v - mildEvolution κ F s (hydroKineticTest f) r x v =
        κ⁻¹ * ∫ τ in Icc s t, mildEvolution κ F τ (freeTransport (hydroKineticTest f)) r x v := by
  have hf := hydroKineticTest_isKineticTest f
  have hg := transport_isKineticTest f
  have hinv := isInvariant_hydroKineticTest f
  obtain ⟨i1, e1⟩ := mildEvolution_invariant hκ hF hf hg hinv hr (hrs.trans hst) ht x v
  obtain ⟨i2, e2⟩ := mildEvolution_invariant hκ hF hf hg hinv hr hrs (hst.trans ht) x v
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hst).mp (i2.symm.trans i1), ?_⟩
  rw [e1, e2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hst,
    ← intervalIntegral.integral_interval_sub_left i1 i2]
  ring

/-- The first estimate of (6.21): the increments are at most `C N₅ |t - s| / κ`. -/
theorem kineticFeature_short {T B δ κ₀ C₀ : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hδ : 0 < δ) (hκ₀ : 0 < κ₀)
    (hC₀ : 0 < C₀) (hE : EnergyEstimate T B δ κ₀ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ F g : ℝ → Vec3 → Vec3 → ℝ, IsTheorem41Background T B B κ F g →
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ f : FluidTest,
        ‖kineticFeature κ F t (hydroKineticTest f) - kineticFeature κ F s (hydroKineticTest f)‖ ≤
          C * testNorm5 f * (|t - s| / κ) := by
  obtain ⟨C₁, hC₁, h1⟩ := kineticFeature_norm_sq_le hT hB hδ hκ₀ hC₀ hE
  obtain ⟨C₂, hC₂, h2⟩ := hydro_energy_le δ
  refine ⟨Real.sqrt (2 * (C₁ * C₂)), Real.sqrt_nonneg _, fun κ hκ hκle F g hF => ?_⟩
  have key : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ∀ f : FluidTest,
      ‖kineticFeature κ F t (hydroKineticTest f) - kineticFeature κ F s (hydroKineticTest f)‖ ≤
        Real.sqrt (2 * (C₁ * C₂)) * testNorm5 f * ((t - s) / κ) := fun s hs t ht hst f => by
    have hK : ∀ τ ∈ Icc 0 T, ENNReal.ofReal (‖kineticFeature κ F τ (freeTransport (hydroKineticTest f))‖ ^ 2) ≤
        ENNReal.ofReal (C₁ * (C₂ * testNorm5 f ^ 2)) := fun τ hτ => by
      refine (h1 κ hκ hκle F g hF τ hτ _ (transport_isKineticTest f)).trans ?_
      rw [ENNReal.ofReal_mul hC₁]
      exact mul_le_mul_right (h2 f).2 _
    have h3 := (kineticFeature_increment_sq hκ hF (hydroKineticTest_isKineticTest f) (transport_isKineticTest f)
      (isInvariant_hydroKineticTest f) hK hs ht hst).trans_eq (two_mul_ofReal (by positivity) _)
    have hts : 0 ≤ t - s := sub_nonneg.mpr hst
    have hN := testNorm5_nonneg f
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    refine abs_le_of_sq_le_sq' (h3.trans_eq ?_) (by positivity) |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
    ring
  intro s hs t ht f
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact key s hs t ht hst f
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact key t ht s hs hst f

end HardSphereFluctuations.Proofs.Fluctuation
