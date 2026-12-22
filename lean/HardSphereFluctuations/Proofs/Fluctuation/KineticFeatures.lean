-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.StrongError
public import HardSphereFluctuations.Lemma62.FieldFeatures
public import HardSphereFluctuations.Proofs.Fluctuation.KineticFeatures.Identify

@[expose] public section

/-!
# The features of the kinetic field

The covariance (5.2) is the inner product of the features, and `‖Φ^κ(t, f)‖² ≤ C ℰ(f)`. With (6.17) and the comparison
of `√F_κ` with `√M` the features differ from those of the fluid by at most `C κ N₅`, which is (6.20).
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly
open HardSphereFluctuations.Lemma62.FunctionSolutions
open HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
open KineticFeaturesAux

/-- The inner product of two features, when all four integrands are square integrable. -/
theorem fieldFeature_inner {F h k : ℝ → Vec3 → Vec3 → ℝ} {h₀ k₀ : Vec3 → Vec3 → ℝ} {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hF : ∀ r ∈ Icc 0 (min t s), ∀ x v : Vec3, 0 ≤ F r x v)
    (h1 : MemLp (initialIntegrand (F 0) h₀) 2 phaseVol) (h2 : MemLp (initialIntegrand (F 0) k₀) 2 phaseVol)
    (h3 : MemLp (noiseIntegrand F h t) 2 noiseVol) (h4 : MemLp (noiseIntegrand F k s) 2 noiseVol) :
    inner ℝ (fieldFeature F h₀ h t) (fieldFeature F k₀ k s) =
      (∫ z : Vec3 × Vec3, F 0 z.1 z.2 * h₀ z.1 z.2 * k₀ z.1 z.2 ∂phaseVol) +
        ∫ r in Ioo (0 : ℝ) (min t s), instantBracket 1 (F r) (h r) (k r) := by
  rw [noiseIntegrand_eq] at h3 h4
  have hF0 := hF 0 ⟨le_rfl, le_min ht hs⟩
  have e1 := integral_initialFeature_mul hF0 h₀ k₀
  have e2 := integral_noiseFeature_mul one_pos (fun r hr => hF r (Ioo_subset_Icc_self hr))
    (h3.integrable_mul h4)
  unfold fieldFeature
  rw [noiseIntegrand_eq, noiseIntegrand_eq, ← e1, ← e2]
  exact (WithLp.prod_inner_apply _ _).trans
    (congrArg₂ (· + ·) (inner_lpClass h1 h2) (inner_lpClass h3 h4))

section

variable {κ T B : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ}

theorem kineticFeature_memLp (hκ : 0 < κ) (hF : IsTheorem41Background T B B κ F g) {t : ℝ} (ht : t ∈ Icc 0 T)
    {f : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) :
    MemLp (initialIntegrand (F 0) (mildEvolution κ F t f 0)) 2 phaseVol ∧
      MemLp (noiseIntegrand F (fun r x v => κ⁻¹ * mildEvolution κ F t f r x v) t) 2 noiseVol := by
  rw [noiseIntegrand_scaled hκ]
  exact featureMem_mildEvolution hκ hF ht hf

theorem kineticCov_eq_inner (hκ : 0 < κ) (hF : IsTheorem41Background T B B κ F g) {t s : ℝ} (ht : t ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) {f k : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) (hk : IsKineticTest k) :
    kineticCov κ F (t, f) (s, k) = inner ℝ (kineticFeature κ F t f) (kineticFeature κ F s k) := by
  rw [kineticFeature_eq hκ, kineticFeature_eq hκ]
  exact evolutionCov_eq_inner (U := fun a => mildEvolution κ F a.1 a.2) (p := (t, f)) (q := (s, k)) hκ
    (fun x v => (hF.2.2.1 0 ⟨le_rfl, ht.1.trans ht.2⟩ x v).1)
    (fun r hr x v => (hF.2.2.1 r ⟨hr.1.le, (hr.2.le.trans (min_le_left _ _)).trans ht.2⟩ x v).1)
    (featureMem_mildEvolution hκ hF ht hf) (featureMem_mildEvolution hκ hF hs hk)

theorem kineticFeature_combination (hκ : 0 < κ) (hF : IsTheorem41Background T B B κ F g) {t : ℝ}
    (ht : t ∈ Icc 0 T) {f k : Vec3 → Vec3 → ℝ} (hf : IsKineticTest f) (hk : IsKineticTest k) (a b : ℝ) :
    kineticFeature κ F t (fun x v => a * f x v + b * k x v) =
      a • kineticFeature κ F t f + b • kineticFeature κ F t k := by
  rw [kineticFeature_eq hκ, kineticFeature_eq hκ, kineticFeature_eq hκ]
  exact feature_combination ht.1 (featureMem_mildEvolution hκ hF ht hf)
    (featureMem_mildEvolution hκ hF ht hk) fun r hr => mildEvolution_combination hκ hF hf hk a b ht hr

end

/-- The variance bound (6.9) for the features, with a constant independent of `κ`. -/
theorem kineticFeature_norm_sq_le {T B δ κ₀ C₀ : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hδ : 0 < δ) (hκ₀ : 0 < κ₀)
    (hC₀ : 0 < C₀) (hE : EnergyEstimate T B δ κ₀ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ F g : ℝ → Vec3 → Vec3 → ℝ, IsTheorem41Background T B B κ F g →
      ∀ t ∈ Icc 0 T, ∀ f : Vec3 → Vec3 → ℝ, IsKineticTest f →
        ENNReal.ofReal (‖kineticFeature κ F t f‖ ^ 2) ≤ ENNReal.ofReal C * adjointEnergy δ f := by
  obtain ⟨C_e, hCe, he⟩ := exists_varpi_bound hδ
  obtain ⟨C_b, hCb, hb⟩ := bracket_bound
  have hC : 0 < max C₀ 1 := lt_max_of_lt_right one_pos
  have hδ' := inv_pos.mpr hδ
  refine ⟨B * C_e * max C₀ 1 + C_b * B ^ 2 * δ⁻¹ * max C₀ 1 + 1, by positivity,
    fun κ hκ hκκ F g hF t ht f hf => ?_⟩
  have h := (ofReal_norm_feature_sq (featureMem_mildEvolution hκ hF ht hf)).trans_le
    (lintegral_feature_le hκ hδ hC hB hCe hCb ht.1 hb he (isMeasurableOn_background hF ht.2)
      (fun r hr => hF.2.2.1 r ⟨hr.1, hr.2.trans ht.2⟩)
      (MildEvolution.mildEvolution_isEnergySolution hκ hF hf ht)
      (mildEvolution_estimate hE hκ hκκ hF ht hf))
  exact (congrArg (fun z : FieldSpace => ENNReal.ofReal (‖z‖ ^ 2)) (kineticFeature_eq hκ F t f)).trans_le h

end HardSphereFluctuations.Proofs.Fluctuation
