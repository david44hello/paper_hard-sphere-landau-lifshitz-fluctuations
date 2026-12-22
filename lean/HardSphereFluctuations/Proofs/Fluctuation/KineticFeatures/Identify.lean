-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
public import HardSphereFluctuations.Proofs.Fluctuation.KineticFeatures.Linear
public import HardSphereFluctuations.Lemma62.FieldFeatures

@[expose] public section

/-!
# The kinetic feature is the feature of an energy solution

The pair `(√F₀ h₀, 𝟏_{r < t} √(B F_r F_{r*} / 2) Δh_r / κ)` is the feature of Lemma 6.2 for the mild evolution. So
square integrability, the covariance identity and the bound by the energy follow from the lemmas there.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.KineticFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.FunctionSolutions
open HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux

/-! ### Classes in `L²` -/

theorem toL2_eq_lpClass {α : Type*} [MeasurableSpace α] (m : Measure α) (f : α → ℝ) :
    toL2 m f = lpClass m f := rfl

theorem lpClass_combination {α : Type*} [MeasurableSpace α] {m : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 m) (hg : MemLp g 2 m) (a b : ℝ) :
    lpClass m (fun y => a * f y + b * g y) = a • lpClass m f + b • lpClass m g := by
  have h : MemLp (fun y => a * f y + b * g y) 2 m := (hf.const_mul a).add (hg.const_mul b)
  rw [lpClass_eq hf, lpClass_eq hg, lpClass_eq h]
  rfl

/-! ### The integrands -/

theorem sqrt_scaled {κ W : ℝ} (hκ : 0 < κ) :
    Real.sqrt (1 / (2 * κ ^ 2) * W) = Real.sqrt (W / 2) * κ⁻¹ := by
  have e : 1 / (2 * κ ^ 2) * W = W / 2 * κ⁻¹ ^ 2 := by
    field_simp
  rw [e, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hκ.le)]

theorem pairDiff_const_mul (a : ℝ) (h : Vec3 → ℝ) (v w ω : Vec3) :
    pairDiff (fun u => a * h u) v w ω = a * pairDiff h v w ω := by
  unfold pairDiff
  ring

/-- The two forms of the noise integrand agree. -/
theorem noiseIntegrand_scaled {κ : ℝ} (hκ : 0 < κ) (F h : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) :
    noiseIntegrand F (fun r x v => κ⁻¹ * h r x v) t = noiseFeature κ t F h := by
  funext y
  unfold noiseIntegrand noiseFeature
  refine congrArg (fun p : ℝ → ℝ => (Ioo (0 : ℝ) t).indicator p y.1) (funext fun r => ?_)
  unfold noiseSlice noiseWeight
  rw [sqrt_scaled hκ, pairDiff_const_mul]
  exact (mul_assoc _ _ _).symm

theorem noiseIntegrand_eq (F h : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) :
    noiseIntegrand F h t = noiseFeature 1 t F h := by
  rw [← noiseIntegrand_scaled one_pos]
  simp only [inv_one, one_mul]

theorem initialIntegrand_eq (F₀ h₀ : Vec3 → Vec3 → ℝ) :
    initialIntegrand F₀ h₀ = initialFeature F₀ h₀ := rfl

/-- The kinetic feature is the feature of the mild evolution. -/
theorem kineticFeature_eq {κ : ℝ} (hκ : 0 < κ) (F : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (f : Vec3 → Vec3 → ℝ) :
    kineticFeature κ F t f = feature κ t F (mildEvolution κ F t f) := by
  unfold kineticFeature fieldFeature
  rw [noiseIntegrand_scaled hκ]
  rfl

theorem initialFeature_combination (F₀ h k : Vec3 → Vec3 → ℝ) (a b : ℝ) :
    initialFeature F₀ (fun x v => a * h x v + b * k x v) =
      fun z => a * initialFeature F₀ h z + b * initialFeature F₀ k z := by
  funext z
  unfold initialFeature
  ring

/-- The noise integrand depends only on the values at times in `[0, t]`, and it is linear. -/
theorem noiseFeature_combination (κ : ℝ) {t : ℝ} (F : ℝ → Vec3 → Vec3 → ℝ) {h k l : ℝ → Vec3 → Vec3 → ℝ}
    {a b : ℝ} (hl : ∀ r ∈ Icc (0 : ℝ) t, l r = fun x v => a * h r x v + b * k r x v) :
    noiseFeature κ t F l = fun y => a * noiseFeature κ t F h y + b * noiseFeature κ t F k y := by
  funext y
  unfold noiseFeature
  by_cases hy : y.1 ∈ Ioo (0 : ℝ) t
  · rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem hy, hl y.1 (Ioo_subset_Icc_self hy)]
    unfold noiseSlice pdT
    rw [pairDiff_combination]
    ring
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, indicator_of_notMem hy]
    ring

/-- The feature is linear in the solution. -/
theorem feature_combination {κ t : ℝ} (ht : 0 ≤ t) {F h k l : ℝ → Vec3 → Vec3 → ℝ} {a b : ℝ}
    (hh : FeatureMem κ t F h) (hk : FeatureMem κ t F k)
    (hl : ∀ r ∈ Icc (0 : ℝ) t, l r = fun x v => a * h r x v + b * k r x v) :
    feature κ t F l = a • feature κ t F h + b • feature κ t F k := by
  unfold feature
  rw [hl 0 ⟨le_rfl, ht⟩, initialFeature_combination, noiseFeature_combination κ F hl,
    lpClass_combination hh.1 hk.1, lpClass_combination hh.2 hk.2]
  rfl

/-! ### Square integrability and the energy bound -/

section Background

variable {κ T B : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ}

/-- The constant of a background is not negative. -/
theorem background_const_nonneg (hF : IsTheorem41Background T B B κ F g) (hT : 0 ≤ T) : 0 ≤ B := by
  have h := hF.2.2.2.2.2.2.1 0 ⟨le_rfl, hT⟩ 0 0
  refine le_trans ?_ h
  positivity

/-- The feature of an energy solution without source is square integrable. -/
theorem featureMem_of_isEnergySolution {δ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hF : IsTheorem41Background T B B κ F g) {t : ℝ} (ht : t ∈ Icc 0 T) {f : Vec3 → Vec3 → ℝ}
    {R h : ℝ → Vec3 → Vec3 → ℝ} (hh : IsEnergySolution κ t δ F f R h) : FeatureMem κ t F h := by
  obtain ⟨C_e, -, he⟩ := exists_varpi_bound hδ
  obtain ⟨C_b, -, hb⟩ := bracket_bound
  have hB := background_const_nonneg hF (ht.1.trans ht.2)
  have hFm := isMeasurableOn_background hF ht.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) t := ⟨le_rfl, ht.1⟩
  have hbd : ∀ r ∈ Icc (0 : ℝ) t, ∀ x v, 0 ≤ F r x v ∧ F r x v ≤ B * halfMaxwellian v :=
    fun r hr => hF.2.2.1 r ⟨hr.1, hr.2.trans ht.2⟩
  have hE := hh.energy_lt_top 0 h0
  have h1 := (lintegral_initialFeature_le hB (hbd 0 h0) (h 0)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((he (h 0) (measurable_slice hh.measurable h0) hE).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)))
  have h2 := (lintegral_noiseFeature_le hκ hB hb hFm hbd hh.measurable
    (ae_orthNorm_lt_top hδ hh.measurable hh.dissipation_lt_top)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_orthNorm_le hδ h).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.dissipation_lt_top)))
  exact featureMem_of_lt_top ht.1 hFm hh.measurable (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)

theorem featureMem_mildEvolution (hκ : 0 < κ) (hF : IsTheorem41Background T B B κ F g) {t : ℝ}
    (ht : t ∈ Icc 0 T) {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) :
    FeatureMem κ t F (mildEvolution κ F t f) :=
  featureMem_of_isEnergySolution one_pos hκ hF ht
    (MildEvolution.mildEvolution_isEnergySolution hκ hF hf ht)

theorem measurable_test {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) : Measurable (Function.uncurry f) := by
  obtain ⟨_, _, -, h⟩ := hf
  exact h.continuous.measurable

/-- The energy estimate for the mild evolution, also at the time `t = 0`. -/
theorem mildEvolution_estimate {δ κ₀ C₀ : ℝ} (hE : EnergyEstimate T B δ κ₀ C₀) (hκ : 0 < κ)
    (hκ₀ : κ ≤ κ₀) (hF : IsTheorem41Background T B B κ F g) {t : ℝ} (ht : t ∈ Icc 0 T)
    {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) :
    (⨆ s ∈ Icc (0 : ℝ) t, adjointEnergy δ (mildEvolution κ F t f s)) +
      ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Icc (0 : ℝ) t, adjointDissipation δ (mildEvolution κ F t f s) ≤
        ENNReal.ofReal (max C₀ 1) * adjointEnergy δ f := by
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    have e : ∫⁻ s in Icc (0 : ℝ) 0, adjointDissipation δ (mildEvolution κ F 0 f s) = 0 := by
      rw [Icc_self]
      exact setLIntegral_measure_zero _ _ Real.volume_singleton
    rw [e, mul_zero, add_zero]
    refine iSup₂_le fun s hs => ?_
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0, MildEvolution.MildEstimatesAux.evolution_terminal]
    refine le_mul_of_one_le_left zero_le ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · have h := hE κ hκ hκ₀ F g hF t h0 ht.2 f 0 (mildEvolution κ F t f) (measurable_test hf)
      measurable_const (MildEvolution.mildEvolution_isEnergySolution hκ hF hf ht)
    rw [adjointSourceCost_zero, add_zero] at h
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)

end Background

end HardSphereFluctuations.Proofs.Fluctuation.KineticFeaturesAux
