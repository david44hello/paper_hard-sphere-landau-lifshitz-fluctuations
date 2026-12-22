-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.KineticFeatures
public import HardSphereFluctuations.Proofs.Fluctuation.KineticError.Constants
public import HardSphereFluctuations.Proofs.Fluctuation.KineticError.Fields

@[expose] public section

/-!
# The error at one time

The features of the kinetic field and of the fluid differ by at most `C κ N₅`, which is (6.20). Each integrand is split as
`√F' (X' - X) + (√F' - √M) X`. The first part is bounded by the strong error (6.17). For the second part
`X = X' - (X' - X)`, and `X'` is bounded by the energy estimate for the exact solution.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Lemma62.FunctionSolutions
open HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
open HardSphereFluctuations.Lemma62.MildEvolution KineticErrorAux

/-- The comparison of the square roots: `|√F_κ - √M| ≤ C κ M^{1/4}` and the same for the product at `v` and `v_*`. -/
theorem sqrt_density_error {T B : ℝ} {u : ℝ → Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} (hB : 0 ≤ B)
    (hu : ∃ U : ℝ, ∀ t ∈ Icc 0 T, ∀ x : Vec3, (∀ i : Fin 3, |u t x i| ≤ U) ∧ |θ t x| ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ F g : ℝ → Vec3 → Vec3 → ℝ, IsCloseBackground T B κ u θ F g →
      ∀ t ∈ Icc 0 T, ∀ x v vStar : Vec3,
        |Real.sqrt (F t x v) - Real.sqrt (unitMaxwellian v)| ≤ C * κ * unitMaxwellian v ^ ((1 : ℝ) / 4) ∧
        |Real.sqrt (F t x v * F t x vStar) - Real.sqrt (unitMaxwellian v * unitMaxwellian vStar)| ≤
          C * κ * (unitMaxwellian v * unitMaxwellian vStar) ^ ((1 : ℝ) / 4) := by
  obtain ⟨U, hU⟩ := hu
  set A : ℝ := 2 * (32 * |U|) + Real.sqrt (2 * B) with hA
  have hA0 : 0 ≤ A := by positivity
  have hS : 1 ≤ 2 * (Real.sqrt B + 1) := by linarith [Real.sqrt_nonneg B]
  refine ⟨2 * (Real.sqrt B + 1) * A, by positivity, fun κ hκ _ F g hF t ht x v vStar => ?_⟩
  obtain ⟨⟨h1, -, h3, -⟩, hg⟩ := hF
  obtain ⟨h4, h5⟩ := sqrt_density_at hκ hB (fun i => ((hU t ht x).1 i).trans (le_abs_self U))
    ((hU t ht x).2.trans (le_abs_self U)) (h1 t ht x) (h3 t ht x)
    (fun w => abs_le_of_weight (hg t ht x w).1) v vStar
  refine ⟨h4.trans ?_, h5⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA0 hS) hκ.le)
    (quarter_nonneg v)

/-- (6.20): the root mean square error at one time is at most `C κ N₅`. -/
theorem kineticFeature_error {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ} (hν : 0 < ν) (hD : 0 < D) (hT : 0 < T)
    (hfluid : IsStrongFluidSolution ν D T u θ p) (hχ : IsWeightedCorrector ν D χA χJ) {B δ κ₀ C₀ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hC₀ : 0 < C₀) (hE : EnergyEstimate T B δ κ₀ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ min κ₀ 1 → ∀ F g : ℝ → Vec3 → Vec3 → ℝ,
      IsCloseBackground T B κ u θ F g → ∀ t ∈ Icc 0 T, ∀ f : FluidTest,
        ‖kineticFeature κ F t (hydroKineticTest f) - fluidFeature χA χJ ν D u θ t f‖ ≤ C * κ * testNorm5 f := by
  obtain ⟨C_d, hCd, hd⟩ := sqrt_density_error (T := T) (u := u) (θ := θ) hB (exists_fluid_bound hfluid)
  obtain ⟨C₁, hC₁, hstrong⟩ := strong_error hν hD hT hfluid hχ hB hδ hκ₀ hC₀ hE
  obtain ⟨C_H, hCH, hH⟩ := hydro_energy_le δ
  obtain ⟨C_e, he⟩ := exists_varpi_bound hδ
  obtain ⟨C_b, hCb, hb⟩ := bracket_bound
  have hCe : 0 < C_e := he.1
  have hδ' : 0 < δ⁻¹ := inv_pos.mpr hδ
  set A₁ : ℝ := 2 * (B * C_e) * C₁ ^ 2 +
    2 * C_d ^ 2 * (2 * (C_e * ((C₀ + 1) * C_H)) + 2 * C_e * C₁ ^ 2) with hA₁
  set A₂ : ℝ := 2 * (C_b * B ^ 2) * C₁ ^ 2 +
    2 * C_d ^ 2 * (2 * (C_b * (δ⁻¹ * (C₀ * C_H))) + 2 * C_b * C₁ ^ 2) with hA₂
  have hA : 0 ≤ A₁ + A₂ := by positivity
  refine ⟨Real.sqrt (A₁ + A₂), Real.sqrt_nonneg _, fun κ hκ hκle F g hF t ht f => ?_⟩
  have hκ₁ : κ ≤ κ₀ := hκle.trans (min_le_left _ _)
  have hκ1 : κ ≤ 1 := hκle.trans (min_le_right _ _)
  have hBG := hF.1
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.1⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hf := hydroKineticTest_isKineticTest f
  have hz := backwardFluid_spec hν hD hfluid ht f
  have hsol := mildEvolution_isEnergySolution (δ := δ) hκ hBG hf ht
  have hFm := isMeasurableOn_background hBG ht.2
  have hlead := isMeasurableOn_leadingTerm hz.sobolev_w hz.sobolev_φ
  have hmicro := isMeasurableOn_microTerm hχ.continuous_A hχ.continuous_J hz.sobolev_w hz.sobolev_φ
  have hEH : 0 ≤ C_H * testNorm5 f ^ 2 := by positivity
  obtain ⟨hs₁, hs₂⟩ := hstrong κ hκ hκle F g hF t ht f
  obtain ⟨hm₁, hm₂⟩ := mild_energy_bounds hκ hκ₁ hδ hC₀ hE hBG ht hf hEH (hH f).1
  have hFb : ∀ r ∈ Icc (0 : ℝ) t, ∀ x v, 0 ≤ F r x v ∧ F r x v ≤ B * halfMaxwellian v :=
    fun r hr => hBG.2.2.1 r ⟨hr.1, hr.2.trans ht.2⟩
  have hc₁ := fun x v => (hd κ hκ hκ1 F g hF 0 h0T x v v).1
  have hc₂ := fun s (hs : s ∈ Icc (0 : ℝ) t) x v w =>
    (hd κ hκ hκ1 F g hF s ⟨hs.1, hs.2.trans ht.2⟩ x v w).2
  have hE₂ : 0 ≤ (C₀ + 1) * (C_H * testNorm5 f ^ 2) := by positivity
  have hK₂ : 0 ≤ δ⁻¹ * (C₀ * (C_H * testNorm5 f ^ 2)) := by positivity
  have hF0 := measurable_slice hFm h0t
  have hh0 := measurable_slice hsol.measurable h0t
  have hk0 := measurable_slice hlead h0t
  have hh' : IsMeasurableOn t fun r x v => κ⁻¹ * mildEvolution κ F t (hydroKineticTest f) r x v :=
    Measurable.const_mul hsol.measurable κ⁻¹
  -- the errors of the two integrands
  have b₁ := initial_error he hB (sq_nonneg _) hE₂ hF0 (hFb 0 h0t) hc₁ hh0 hk0 (hs₁ 0 h0t) hm₁
  have b₂ := noise_error hκ hB hCb hb (sq_nonneg _) hK₂ hFm hFb hc₂ hsol.measurable hmicro hs₂ hm₂
  -- the exact feature is square integrable
  have a₁ := initial_sqBound he hB hE₂ (hFb 0 h0t) hh0 hm₁
  have a₂ := noise_sqBound hκ hB hCb hb hK₂ hFm hFb hsol.measurable hm₂
  rw [← noiseFeature_scale hκ] at a₂
  have hfullm : Measurable (Function.uncurry (fullDensity 0)) :=
    measurable_slice (isMeasurableOn_fullDensity t) h0t
  have key : ‖fieldFeature F (mildEvolution κ F t (hydroKineticTest f) 0)
      (fun r x v => κ⁻¹ * mildEvolution κ F t (hydroKineticTest f) r x v) t -
      fieldFeature fullDensity (leadingTerm (backwardFluid ν D u θ t f) 0)
        (microTerm χA χJ (backwardFluid ν D u θ t f)) t‖ ^ 2 ≤ _ :=
    norm_fieldFeature_sub_sq_le a₁ (measurable_initialFeature hF0 hh0)
      (measurable_initialFeature hfullm hk0)
      (by rw [noiseIntegrand_eq]; exact a₂) (by rw [noiseIntegrand_eq]; exact measurable_noiseFeature hFm hh')
      (by rw [noiseIntegrand_eq]; exact measurable_noiseFeature (isMeasurableOn_fullDensity t) hmicro)
      b₁ (by rw [noiseIntegrand_eq, noiseIntegrand_eq]; exact b₂)
  have o₁ := order_two_le (a := B * C_e) (b := C_e) (c := C_d) (d := C_e * ((C₀ + 1) * C_H)) (C₁ := C₁)
    (N := testNorm5 f) hκ hκ1 hCe.le
  have o₂ := order_two_le (a := C_b * B ^ 2) (b := C_b) (c := C_d) (d := C_b * (δ⁻¹ * (C₀ * C_H)))
    (C₁ := C₁) (N := testNorm5 f) hκ hκ1 hCb.le
  have hN := testNorm5_nonneg f
  refine le_of_sq_le_sq ?_ (by positivity)
  have e : (Real.sqrt (A₁ + A₂) * κ * testNorm5 f) ^ 2 = A₁ * (κ * testNorm5 f) ^ 2 +
      A₂ * (κ * testNorm5 f) ^ 2 := by
    rw [mul_assoc, mul_pow, Real.sq_sqrt hA]
    ring
  rw [e]
  refine key.trans ((le_of_eq ?_).trans (add_le_add o₁ o₂))
  ring

end HardSphereFluctuations.Proofs.Fluctuation
