-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.BracketFunctions
public import HardSphereFluctuations.Lemma62.MildEnergySolution
public import HardSphereFluctuations.Lemma62.FieldFeatures.FeatureSpace

@[expose] public section

/-!
# The isonormal integrands of the kinetic field along energy solutions

The covariance along the energy evolution is the inner product of the integrands
`√F₀ h_0` and `𝟏_{r < t} (B F_r F_{r,*} / 2)^{1/2} Δh_r / κ` in `L²`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

/-- Existence, uniqueness and the energy bound for the equation without source on `[0, t]`, for all
`t ≤ T`. -/
structure HomogeneousTheory (κ T δ C : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  exists_solution : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ f : Vec3 → Vec3 → ℝ,
    Measurable (Function.uncurry f) → adjointEnergy δ f < ⊤ → ∃ h, IsEnergySolution κ t δ F f 0 h
  unique : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ f : Vec3 → Vec3 → ℝ, Measurable (Function.uncurry f) →
    ∀ h h', IsEnergySolution κ t δ F f 0 h → IsEnergySolution κ t δ F f 0 h' →
      ∀ s ∈ Set.Icc (0 : ℝ) t, Function.uncurry (h s) =ᵐ[phM] Function.uncurry (h' s)
  estimate : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ f : Vec3 → Vec3 → ℝ, Measurable (Function.uncurry f) →
    ∀ h, IsEnergySolution κ t δ F f 0 h →
      (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
        ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
          ENNReal.ofReal C * adjointEnergy δ f

/-- The energy evolution is an energy solution. -/
theorem HomogeneousTheory.energyEvolution_spec {κ T δ C : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ}
    (H : HomogeneousTheory κ T δ C F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {f : Vec3 → Vec3 → ℝ}
    (hm : Measurable (Function.uncurry f)) (hf : adjointEnergy δ f < ⊤) :
    IsEnergySolution κ t δ F f 0 (energyEvolution κ δ F t f) := by
  have hex := H.exists_solution t ht f hm hf
  unfold energyEvolution
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

namespace FieldFeaturesAux

/-- The features of an energy solution without source are square integrable, and the sum of their squared
norms is bounded by the energy of the terminal value. -/
theorem feature_of_solution {δ C C_F C_e C_b : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hCF : 0 ≤ C_F)
    (hCe : 0 < C_e) (hCb : 0 < C_b) (hb : BracketBound C_b)
    (he : ∀ h : Vec3 → Vec3 → ℝ, Measurable (Function.uncurry h) → adjointEnergy δ h < ⊤ →
      weightedSqNorm halfMaxwellian h ≤ ENNReal.ofReal C_e * adjointEnergy δ h)
    {T G κ : ℝ} (hκ : 0 < κ) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hBG : Assembly.IsTheorem41Background T G C_F κ F g) (H : HomogeneousTheory κ T δ C F) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {f : Vec3 → Vec3 → ℝ} (hf : Measurable (Function.uncurry f))
    {h : ℝ → Vec3 → Vec3 → ℝ} (hh : IsEnergySolution κ t δ F f 0 h) :
    FeatureMem κ t F h ∧ ENNReal.ofReal (‖feature κ t F h‖ ^ 2) ≤
      ENNReal.ofReal (C_F * C_e * C + C_b * C_F ^ 2 * δ⁻¹ * C + 1) * adjointEnergy δ f := by
  have hFm := isMeasurableOn_background hBG ht.2
  have h1 := lintegral_feature_le hκ hδ hC hCF hCe hCb ht.1 hb he hFm
    (fun r hr => hBG.2.2.1 r ⟨hr.1, hr.2.trans ht.2⟩) hh (H.estimate t ht f hf h hh)
  have hfin : adjointEnergy δ f < ⊤ := by
    rw [← adjointEnergy_congr hh.terminal]
    exact hh.energy_lt_top t ⟨ht.1, le_rfl⟩
  have hmem := featureMem_of_lt_top ht.1 hFm hh.measurable
    (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
  exact ⟨hmem, (ofReal_norm_feature_sq hmem).trans_le h1⟩

end FieldFeaturesAux

open FieldFeaturesAux in
/-- The feature map of the field on tests of finite energy. The constant depends only on `δ`, `C` and
`C_F`. -/
theorem exists_feature_map {δ C C_F : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hCF : 0 ≤ C_F) :
    ∃ C_var : ℝ, 0 < C_var ∧ ∀ {T G κ : ℝ}, 0 < T → 0 < κ → ∀ {F g : ℝ → Vec3 → Vec3 → ℝ},
      Assembly.IsTheorem41Background T G C_F κ F g → HomogeneousTheory κ T δ C F →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (_ : TopologicalSpace.SeparableSpace H) (Φ : ℝ × (Vec3 → Vec3 → ℝ) → H),
        (∀ p ∈ finiteEnergyTests T δ, ∀ q ∈ finiteEnergyTests T δ,
          energyCov κ δ F p q = inner ℝ (Φ p) (Φ q)) ∧
        (∀ p ∈ finiteEnergyTests T δ,
          ENNReal.ofReal (‖Φ p‖ ^ 2) ≤ ENNReal.ofReal C_var * adjointEnergy δ p.2) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ f k : Vec3 → Vec3 → ℝ,
          (t, f) ∈ finiteEnergyTests T δ → (t, k) ∈ finiteEnergyTests T δ →
          ENNReal.ofReal (‖Φ (t, f) - Φ (t, k)‖ ^ 2) ≤
            ENNReal.ofReal C_var * adjointEnergy δ (fun x v => f x v - k x v) := by
  obtain ⟨C_e, hCe, he⟩ := exists_varpi_bound hδ
  obtain ⟨C_b, hCb, hb⟩ := bracket_bound
  refine ⟨C_F * C_e * C + C_b * C_F ^ 2 * δ⁻¹ * C + 1, ?_, fun {T G κ} _ hκ {F g} hBG H => ?_⟩
  · have hδ' := inv_pos.mpr hδ
    positivity
  have hsol : ∀ p ∈ finiteEnergyTests T δ,
      IsEnergySolution κ p.1 δ F p.2 0 (energyEvolution κ δ F p.1 p.2) := fun p hp =>
    H.energyEvolution_spec hp.1 hp.2.1 hp.2.2
  have hkey := fun p (hp : p ∈ finiteEnergyTests T δ) =>
    feature_of_solution hδ hC hCF hCe hCb hb he hκ hBG H hp.1 hp.2.1 (hsol p hp)
  refine ⟨FeatureSpace, inferInstance, inferInstance, inferInstance, separableSpace_featureSpace,
    fun p => feature κ p.1 F (energyEvolution κ δ F p.1 p.2), fun p hp q hq => ?_,
    fun p hp => (hkey p hp).2, fun t ht f k hf hk => ?_⟩
  · exact evolutionCov_eq_inner (U := fun a => energyEvolution κ δ F a.1 a.2) hκ
      (fun x v => (hBG.2.2.1 0 ⟨le_rfl, hp.1.1.trans hp.1.2⟩ x v).1)
      (fun r hr x v => (hBG.2.2.1 r ⟨hr.1.le, (hr.2.le.trans (min_le_left _ _)).trans hp.1.2⟩ x v).1)
      (hkey p hp).1 (hkey q hq).1
  · have h1 := feature_sub (hkey (t, f) hf).1 (hkey (t, k) hk).1
    have h2 := isEnergySolution_sub hδ ht hBG (hsol (t, f) hf) (hsol (t, k) hk)
    have hm : Measurable (Function.uncurry fun x v => f x v - k x v) := hf.2.1.sub hk.2.1
    have h3 := feature_of_solution hδ hC hCF hCe hCb hb he hκ hBG H ht hm h2
    exact (congrArg (fun z : FeatureSpace => ENNReal.ofReal (‖z‖ ^ 2)) h1).trans_le h3.2

end HardSphereFluctuations.Lemma62.FunctionSolutions
