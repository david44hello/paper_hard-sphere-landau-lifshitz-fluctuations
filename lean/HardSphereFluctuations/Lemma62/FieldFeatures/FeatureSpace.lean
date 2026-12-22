-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.FieldFeatures.Bounds
public import HardSphereFluctuations.Lemma62.FieldFeatures.Integrands

@[expose] public section

/-!
# The feature of an energy solution in `L² × L²`

The feature of a solution `h` is the pair of the classes of `√F₀ h_0` and of the noise integrand. Its
squared norm is at most a constant times the energy of the terminal value.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.H3 (CollT collM)

/-! ### Classes in `L²` -/

section classes

variable {β : Type*} [MeasurableSpace β] {μ : Measure β} {f g : β → ℝ}

/-- The class of a square integrable function, and `0` for all other functions. -/
noncomputable def lpClass (μ : Measure β) (f : β → ℝ) : Lp ℝ 2 μ :=
  open Classical in if h : MemLp f 2 μ then h.toLp f else 0

theorem lpClass_eq (h : MemLp f 2 μ) : lpClass μ f = h.toLp f := by
  unfold lpClass
  exact dite_eq_left h

theorem lpClass_sub (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    lpClass μ f - lpClass μ g = lpClass μ fun y => f y - g y := by
  rw [lpClass_eq hf, lpClass_eq hg, lpClass_eq (f := fun y => f y - g y) (hf.sub hg)]
  exact (MemLp.toLp_sub hf hg).symm

theorem inner_lpClass (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (lpClass μ f) (lpClass μ g) = ∫ y, f y * g y ∂μ := by
  rw [lpClass_eq hf, lpClass_eq hg, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y h1 h2
  rw [h1, h2]
  simp [mul_comm]

theorem ofReal_norm_lpClass_sq (hf : MemLp f 2 μ) :
    ENNReal.ofReal (‖lpClass μ f‖ ^ 2) = ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_lpClass hf hf,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [sq]

theorem memLp_of_lintegral_sq (hm : Measurable f) (h : ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ < ⊤) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr h⟩

end classes

/-! ### The Hilbert space of the features -/

/-- The measure `dr` times the collision measure. -/
noncomputable abbrev noiseMeasure : Measure (ℝ × CollT) := (volume : Measure ℝ).prod collM

/-- `L²(dx dv) × L²(dr dx dv dv_* dω)`. -/
noncomputable abbrev FeatureSpace := WithLp 2 (Lp ℝ 2 phM × Lp ℝ 2 noiseMeasure)

theorem separableSpace_featureSpace : TopologicalSpace.SeparableSpace FeatureSpace := by
  have : SFinite collM := sfinite_collM
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 phM) := Lp.SecondCountableTopology
  have : SecondCountableTopology (Lp ℝ 2 noiseMeasure) := Lp.SecondCountableTopology
  infer_instance

/-- Both components of the feature are square integrable. -/
def FeatureMem (κ t : ℝ) (F h : ℝ → Vec3 → Vec3 → ℝ) : Prop :=
  MemLp (initialFeature (F 0) (h 0)) 2 phM ∧ MemLp (noiseFeature κ t F h) 2 noiseMeasure

/-- The feature of the evolution `h` with terminal time `t`. -/
noncomputable def feature (κ t : ℝ) (F h : ℝ → Vec3 → Vec3 → ℝ) : FeatureSpace :=
  WithLp.toLp 2 (lpClass phM (initialFeature (F 0) (h 0)), lpClass noiseMeasure (noiseFeature κ t F h))

theorem inner_feature {κ t t' : ℝ} {F h k : ℝ → Vec3 → Vec3 → ℝ} (hh : FeatureMem κ t F h)
    (hk : FeatureMem κ t' F k) : inner ℝ (feature κ t F h) (feature κ t' F k) =
      (∫ z, initialFeature (F 0) (h 0) z * initialFeature (F 0) (k 0) z ∂phM) +
        ∫ y, noiseFeature κ t F h y * noiseFeature κ t' F k y ∂noiseMeasure := by
  rw [← inner_lpClass hh.1 hk.1, ← inner_lpClass hh.2 hk.2]
  exact WithLp.prod_inner_apply _ _

theorem ofReal_norm_feature_sq {κ t : ℝ} {F h : ℝ → Vec3 → Vec3 → ℝ} (hh : FeatureMem κ t F h) :
    ENNReal.ofReal (‖feature κ t F h‖ ^ 2) =
      (∫⁻ z, ENNReal.ofReal (initialFeature (F 0) (h 0) z ^ 2) ∂phM) +
        ∫⁻ y, ENNReal.ofReal (noiseFeature κ t F h y ^ 2) ∂noiseMeasure := by
  rw [← ofReal_norm_lpClass_sq hh.1, ← ofReal_norm_lpClass_sq hh.2,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact congrArg ENNReal.ofReal (WithLp.prod_norm_sq_eq_of_L2 _)

theorem feature_sub {κ t : ℝ} {F h k : ℝ → Vec3 → Vec3 → ℝ} (hh : FeatureMem κ t F h)
    (hk : FeatureMem κ t F k) : feature κ t F h - feature κ t F k =
      feature κ t F fun s x v => h s x v - k s x v := by
  have h1 := lpClass_sub hh.1 hk.1
  have h2 := lpClass_sub hh.2 hk.2
  rw [← initialFeature_sub] at h1
  rw [← noiseFeature_sub] at h2
  unfold feature
  rw [← h1, ← h2]
  rfl

/-! ### The bound of the feature by the energy -/

/-- The statement of the bracket bound with a given constant. -/
def BracketBound (C : ℝ) : Prop :=
  ∀ (κ C_F : ℝ), 0 < κ → 0 ≤ C_F → ∀ F₀ h : Vec3 → Vec3 → ℝ,
    Measurable (Function.uncurry F₀) → Measurable (Function.uncurry h) →
    (∀ x v, 0 ≤ F₀ x v ∧ F₀ x v ≤ C_F * halfMaxwellian v) → orthNorm h < ⊤ →
    Integrable (bracketDensity F₀ h h) (phaseVol.prod ((volume : Measure Vec3).prod sphereMeasure3)) ∧
      ENNReal.ofReal (instantBracket κ F₀ h h) ≤
        ENNReal.ofReal (C * C_F ^ 2 * (κ ^ 2)⁻¹) * orthNorm h

theorem lintegral_noiseFeature_le {κ t C_F C_b : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ C_F)
    (hb : BracketBound C_b) {F h : ℝ → Vec3 → Vec3 → ℝ} (hFm : IsMeasurableOn t F)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) t, ∀ x v, 0 ≤ F r x v ∧ F r x v ≤ C_F * halfMaxwellian v)
    (hm : IsMeasurableOn t h) (hN : ∀ᵐ s : ℝ, s ∈ Set.Icc (0 : ℝ) t → orthNorm (h s) < ⊤) :
    ∫⁻ y, ENNReal.ofReal (noiseFeature κ t F h y ^ 2) ∂noiseMeasure ≤
      ENNReal.ofReal (C_b * C_F ^ 2 * (κ ^ 2)⁻¹) * ∫⁻ s in Set.Icc (0 : ℝ) t, orthNorm (h s) := by
  have : SFinite collM := sfinite_collM
  rw [lintegral_prod _ ((measurable_noiseFeature hFm hm).pow_const 2).ennreal_ofReal.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono_ae ?_
  filter_upwards [hN] with r hr
  by_cases hmem : r ∈ Set.Ioo (0 : ℝ) t
  · have hI := Set.Ioo_subset_Icc_self hmem
    have e : ∀ y, noiseFeature κ t F h (r, y) = noiseSlice κ (F r) (h r) y := fun y =>
      Set.indicator_of_mem hmem _
    obtain ⟨h1, h2⟩ := hb κ C_F hκ hCF (F r) (h r) (measurable_slice hFm hI) (measurable_slice hm hI)
      (hF r hI) (hr hI)
    simp only [e, Set.indicator_of_mem hI]
    exact (lintegral_noiseSlice_eq (fun x v => (hF r hI x v).1) h1).trans_le h2
  · have e : ∀ y, noiseFeature κ t F h (r, y) = 0 := fun y => Set.indicator_of_notMem hmem _
    simp only [e, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero,
      lintegral_zero]
    exact zero_le

/-- The constant of the feature map. -/
theorem ofReal_constants_eq {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (A : ℝ≥0∞) : ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal c * A)) +
      ENNReal.ofReal d * (ENNReal.ofReal c * A) = ENNReal.ofReal (a * b * c + d * c) * A := by
  have h1 : ENNReal.ofReal (a * b * c) = ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]
  rw [ENNReal.ofReal_add (mul_nonneg (mul_nonneg ha hb) hc) (mul_nonneg hd hc), h1,
    ENNReal.ofReal_mul hd]
  ring

theorem lintegral_feature_le {κ t δ C C_F C_e C_b : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hC : 0 < C)
    (hCF : 0 ≤ C_F) (hCe : 0 < C_e) (hCb : 0 < C_b) (ht : 0 ≤ t) (hb : BracketBound C_b)
    (he : ∀ h : Vec3 → Vec3 → ℝ, Measurable (Function.uncurry h) → adjointEnergy δ h < ⊤ →
      weightedSqNorm halfMaxwellian h ≤ ENNReal.ofReal C_e * adjointEnergy δ h)
    {F h R : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ} (hFm : IsMeasurableOn t F)
    (hF : ∀ r ∈ Set.Icc (0 : ℝ) t, ∀ x v, 0 ≤ F r x v ∧ F r x v ≤ C_F * halfMaxwellian v)
    (hh : IsEnergySolution κ t δ F f R h)
    (hest : (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
      ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
        ENNReal.ofReal C * adjointEnergy δ f) :
    (∫⁻ z, ENNReal.ofReal (initialFeature (F 0) (h 0) z ^ 2) ∂phM) +
        ∫⁻ y, ENNReal.ofReal (noiseFeature κ t F h y ^ 2) ∂noiseMeasure ≤
      ENNReal.ofReal (C_F * C_e * C + C_b * C_F ^ 2 * δ⁻¹ * C + 1) * adjointEnergy δ f := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) t := ⟨le_rfl, ht⟩
  have hδ' := inv_pos.mpr hδ
  have a1 : adjointEnergy δ (h 0) ≤ ENNReal.ofReal C * adjointEnergy δ f :=
    ((le_iSup₂ (f := fun s (_ : s ∈ Set.Icc (0 : ℝ) t) => adjointEnergy δ (h s)) 0 h0).trans
      (le_add_of_nonneg_right zero_le)).trans hest
  have a2 := (le_add_of_nonneg_left zero_le).trans hest
  have b1 := (lintegral_initialFeature_le hCF (hF 0 h0) (h 0)).trans
    (mul_le_mul_right (he (h 0) (measurable_slice hh.measurable h0) (hh.energy_lt_top 0 h0)) _)
  have b2 := (lintegral_noiseFeature_le hκ hCF hb hFm hF hh.measurable
    (ae_orthNorm_lt_top hδ hh.measurable hh.dissipation_lt_top)).trans
    (mul_le_mul_right (lintegral_orthNorm_le hδ h) _)
  have e1 : ENNReal.ofReal (C_b * C_F ^ 2 * (κ ^ 2)⁻¹) * (ENNReal.ofReal δ⁻¹ *
      ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s)) =
      ENNReal.ofReal (C_b * C_F ^ 2 * δ⁻¹) * (ENNReal.ofReal (κ ^ 2)⁻¹ *
        ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s)) := by
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  rw [e1] at b2
  have c1 := b1.trans (mul_le_mul_right (mul_le_mul_right a1 _) _)
  have c2 := b2.trans (mul_le_mul_right a2 _)
  refine (add_le_add c1 c2).trans ?_
  rw [ofReal_constants_eq hCF hCe.le hC.le (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

theorem featureMem_of_lt_top {κ t : ℝ} {F h : ℝ → Vec3 → Vec3 → ℝ} (ht : 0 ≤ t)
    (hFm : IsMeasurableOn t F) (hm : IsMeasurableOn t h)
    (hfin : (∫⁻ z, ENNReal.ofReal (initialFeature (F 0) (h 0) z ^ 2) ∂phM) +
      ∫⁻ y, ENNReal.ofReal (noiseFeature κ t F h y ^ 2) ∂noiseMeasure < ⊤) :
    FeatureMem κ t F h := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) t := ⟨le_rfl, ht⟩
  obtain ⟨h1, h2⟩ := ENNReal.add_lt_top.mp hfin
  exact ⟨memLp_of_lintegral_sq
    (measurable_initialFeature (measurable_slice hFm h0) (measurable_slice hm h0)) h1,
    memLp_of_lintegral_sq (measurable_noiseFeature hFm hm) h2⟩

/-- The covariance along two evolutions is the inner product of the features. -/
theorem evolutionCov_eq_inner {κ : ℝ} (hκ : 0 < κ) {F : ℝ → Vec3 → Vec3 → ℝ}
    {U : ℝ × (Vec3 → Vec3 → ℝ) → ℝ → Vec3 → Vec3 → ℝ} {p q : ℝ × (Vec3 → Vec3 → ℝ)}
    (hF0 : ∀ x v, 0 ≤ F 0 x v) (hF : ∀ r ∈ Set.Ioo (0 : ℝ) (min p.1 q.1), ∀ x v, 0 ≤ F r x v)
    (hp : FeatureMem κ p.1 F (U p)) (hq : FeatureMem κ q.1 F (U q)) :
    evolutionCov κ F U p q = inner ℝ (feature κ p.1 F (U p)) (feature κ q.1 F (U q)) := by
  have h1 := integral_noiseFeature_mul hκ hF (hp.2.integrable_mul hq.2)
  rw [inner_feature hp hq, integral_initialFeature_mul hF0, h1]
  rfl

end HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
