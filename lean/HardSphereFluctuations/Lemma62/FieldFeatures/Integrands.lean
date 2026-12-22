-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.BracketFunctions
public import HardSphereFluctuations.Lemma62.FieldFeatures.WeakDifference

@[expose] public section

/-!
# The integrands of the kinetic field

`initialFeature` is `√F₀ h_0` on phase space and `noiseFeature` is
`𝟏_{0 < r < t} (B F_r F_{r,*} / (2 κ²))^{1/2} Δh_r` on `ℝ × (phase space × collisions)`. The integrals of
products of two of them are the two terms of the covariance (5.2).
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators
open HardSphereFluctuations.Lemma62.H3 (CollT collM swapT exchT mp_swapT mp_exchT)

/-! ### Definitions -/

/-- `√F₀ h`. -/
noncomputable def initialFeature (F₀ h : Vec3 → Vec3 → ℝ) (z : Vec3 × Vec3) : ℝ :=
  Real.sqrt (F₀ z.1 z.2) * h z.1 z.2

/-- `B F₀ F₀_* / (2 κ²)`. -/
noncomputable def noiseWeight (κ : ℝ) (F₀ : Vec3 → Vec3 → ℝ) (y : CollT) : ℝ :=
  1 / (2 * κ ^ 2) * (Bk y * F₀ y.1.1 y.1.2 * F₀ y.1.1 y.2.1)

/-- `(B F₀ F₀_* / (2 κ²))^{1/2} Δh`. -/
noncomputable def noiseSlice (κ : ℝ) (F₀ h : Vec3 → Vec3 → ℝ) (y : CollT) : ℝ :=
  Real.sqrt (noiseWeight κ F₀ y) * pdT h y

/-- `𝟏_{0 < r < t} (B F_r F_{r,*} / (2 κ²))^{1/2} Δh_r`. -/
noncomputable def noiseFeature (κ t : ℝ) (F h : ℝ → Vec3 → Vec3 → ℝ) (y : ℝ × CollT) : ℝ :=
  (Set.Ioo (0 : ℝ) t).indicator (fun r => noiseSlice κ (F r) (h r) y.2) y.1

/-! ### Pointwise identities -/

theorem noiseWeight_nonneg {κ : ℝ} {F₀ : Vec3 → Vec3 → ℝ} (hF : ∀ x v, 0 ≤ F₀ x v) (y : CollT) :
    0 ≤ noiseWeight κ F₀ y :=
  mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Bk_nn y) (hF _ _)) (hF _ _))

theorem pdT_sub (h k : Vec3 → Vec3 → ℝ) (y : CollT) :
    pdT (fun x v => h x v - k x v) y = pdT h y - pdT k y := by
  unfold pdT pairDiff
  ring

theorem initialFeature_mul {F₀ : Vec3 → Vec3 → ℝ} (hF : ∀ x v, 0 ≤ F₀ x v) (h k : Vec3 → Vec3 → ℝ)
    (z : Vec3 × Vec3) : initialFeature F₀ h z * initialFeature F₀ k z =
      F₀ z.1 z.2 * h z.1 z.2 * k z.1 z.2 := by
  have h1 := Real.mul_self_sqrt (hF z.1 z.2)
  unfold initialFeature
  linear_combination h z.1 z.2 * k z.1 z.2 * h1

theorem initialFeature_sub (F₀ h k : Vec3 → Vec3 → ℝ) :
    initialFeature F₀ (fun x v => h x v - k x v) =
      fun z => initialFeature F₀ h z - initialFeature F₀ k z :=
  funext fun _ => mul_sub _ _ _

theorem noiseSlice_mul {κ : ℝ} {F₀ : Vec3 → Vec3 → ℝ} (hF : ∀ x v, 0 ≤ F₀ x v)
    (h k : Vec3 → Vec3 → ℝ) (y : CollT) : noiseSlice κ F₀ h y * noiseSlice κ F₀ k y =
      1 / (2 * κ ^ 2) * bracketDensity F₀ h k y := by
  have h1 := Real.mul_self_sqrt (noiseWeight_nonneg (κ := κ) hF y)
  have h2 : bracketDensity F₀ h k y =
      Bk y * F₀ y.1.1 y.1.2 * F₀ y.1.1 y.2.1 * pdT h y * pdT k y := rfl
  rw [h2]
  unfold noiseSlice
  unfold noiseWeight at h1 ⊢
  linear_combination pdT h y * pdT k y * h1

theorem noiseFeature_sub (κ t : ℝ) (F h k : ℝ → Vec3 → Vec3 → ℝ) :
    noiseFeature κ t F (fun s x v => h s x v - k s x v) =
      fun y => noiseFeature κ t F h y - noiseFeature κ t F k y := by
  funext y
  unfold noiseFeature
  by_cases hy : y.1 ∈ Set.Ioo (0 : ℝ) t
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    unfold noiseSlice
    rw [pdT_sub, mul_sub]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, sub_zero]

theorem noiseFeature_mul {κ t t' r : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ}
    (hF : r ∈ Set.Ioo (0 : ℝ) (min t t') → ∀ x v, 0 ≤ F r x v) (h k : ℝ → Vec3 → Vec3 → ℝ)
    (y : CollT) : noiseFeature κ t F h (r, y) * noiseFeature κ t' F k (r, y) =
      (Set.Ioo (0 : ℝ) (min t t')).indicator
        (fun r => 1 / (2 * κ ^ 2) * bracketDensity (F r) (h r) (k r) y) r := by
  unfold noiseFeature
  by_cases hr : r ∈ Set.Ioo (0 : ℝ) (min t t')
  · have h1 : r ∈ Set.Ioo (0 : ℝ) t := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have h2 : r ∈ Set.Ioo (0 : ℝ) t' := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hr]
    exact noiseSlice_mul (hF hr) _ _ y
  · rw [Set.indicator_of_notMem hr]
    by_cases h1 : r ∈ Set.Ioo (0 : ℝ) t
    · have h2 : r ∉ Set.Ioo (0 : ℝ) t' := fun h2 => hr ⟨h1.1, lt_min h1.2 h2.2⟩
      rw [Set.indicator_of_notMem h2, mul_zero]
    · rw [Set.indicator_of_notMem h1, zero_mul]

/-! ### Measurability -/

theorem measurable_initialFeature {F₀ h : Vec3 → Vec3 → ℝ} (hF : Measurable (Function.uncurry F₀))
    (hm : Measurable (Function.uncurry h)) : Measurable (initialFeature F₀ h) :=
  hF.sqrt.mul hm

/-- A function that is measurable for times in `[0, t]`, set to zero outside `(0, t)`. -/
theorem measurable_indicator_time {β : Type*} [MeasurableSpace β] {t : ℝ} {f : ℝ → β → ℝ}
    (hf : Measurable fun y : Set.Icc (0 : ℝ) t × β => f y.1 y.2) :
    Measurable fun y : ℝ × β => (Set.Ioo (0 : ℝ) t).indicator (fun r => f r y.2) y.1 := by
  rcases lt_or_ge t 0 with ht | ht
  · have e : Set.Ioo (0 : ℝ) t = ∅ := Set.Ioo_eq_empty (not_lt.mpr ht.le)
    simp only [e, Set.indicator_empty]
    exact measurable_const
  · have hc : Continuous (Set.projIcc 0 t ht) := continuous_projIcc
    have h1 : Measurable fun y : ℝ × β => f (Set.projIcc 0 t ht y.1) y.2 :=
      hf.comp ((hc.measurable.comp measurable_fst).prodMk measurable_snd)
    have h2 := h1.indicator (measurableSet_Ioo.preimage (measurable_fst (α := ℝ) (β := β)))
      (s := Prod.fst ⁻¹' Set.Ioo (0 : ℝ) t)
    have e : (fun y : ℝ × β => (Set.Ioo (0 : ℝ) t).indicator (fun r => f r y.2) y.1) =
        (Prod.fst ⁻¹' Set.Ioo (0 : ℝ) t).indicator
          fun y : ℝ × β => f (Set.projIcc 0 t ht y.1) y.2 := by
      funext y
      by_cases hy : y.1 ∈ Set.Ioo (0 : ℝ) t
      · rw [Set.indicator_of_mem (show y ∈ Prod.fst ⁻¹' Set.Ioo (0 : ℝ) t from hy),
          Set.indicator_of_mem hy, Set.projIcc_of_mem ht (Set.Ioo_subset_Icc_self hy)]
      · rw [Set.indicator_of_notMem (show y ∉ Prod.fst ⁻¹' Set.Ioo (0 : ℝ) t from hy),
          Set.indicator_of_notMem hy]
    rw [e]
    exact h2

theorem measurable_noiseFeature {κ t : ℝ} {F h : ℝ → Vec3 → Vec3 → ℝ} (hF : IsMeasurableOn t F)
    (hm : IsMeasurableOn t h) : Measurable (noiseFeature κ t F h) := by
  have h1 : Measurable fun y : Set.Icc (0 : ℝ) t × CollT => F y.1 y.2.1.1 y.2.1.2 :=
    Measurable.comp (g := fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 => F q.1 q.2.1 q.2.2) hF
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 := measurable_star_param (F := fun s : Set.Icc (0 : ℝ) t => F s) hF
  have h3 := measurable_pdT_param (h := fun s : Set.Icc (0 : ℝ) t => h s) hm
  have h4 : Measurable fun y : Set.Icc (0 : ℝ) t × CollT => noiseSlice κ (F y.1) (h y.1) y.2 :=
    ((((continuous_Bk.measurable.comp measurable_snd).mul h1).mul h2).const_mul _).sqrt.mul h3
  exact measurable_indicator_time (f := fun r y => noiseSlice κ (F r) (h r) y) h4

/-! ### Integrals over the collision space -/

/-- An integral over the collision space as an iterated integral. -/
theorem integral_collM_eq {f : CollT → ℝ} (hf : Integrable f collM) :
    ∫ y, f y ∂collM = ∫ x : Vec3, ∫ v : Vec3, ∫ vStar : Vec3, ∫ ω : UnitSphere3,
      f ((x, v), (vStar, ω)) ∂sphereMeasure3 := by
  have : SFinite sphereMeasure3 := sfinite_sphere
  have hf' : Integrable f (phM.prod ((volume : Measure Vec3).prod sphereMeasure3)) := hf
  have h1 : ∫ y, f y ∂collM = ∫ p, ∫ q, f (p, q) ∂((volume : Measure Vec3).prod sphereMeasure3) ∂phM :=
    integral_prod f hf'
  rw [h1, integral_prod _ hf'.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hf'.prod_right_ae] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with v hv
  exact integral_prod _ hv

/-- The instantaneous bracket as an integral over the collision space. -/
theorem instantBracket_eq {κ : ℝ} (F₀ h k : Vec3 → Vec3 → ℝ)
    (hI : Integrable (bracketDensity F₀ h k) collM) :
    instantBracket κ F₀ h k = ∫ y, 1 / (2 * κ ^ 2) * bracketDensity F₀ h k y ∂collM := by
  rw [integral_const_mul, integral_collM_eq hI]
  rfl

/-! ### The covariance -/

theorem integral_initialFeature_mul {F₀ : Vec3 → Vec3 → ℝ} (hF : ∀ x v, 0 ≤ F₀ x v)
    (h k : Vec3 → Vec3 → ℝ) :
    ∫ z, initialFeature F₀ h z * initialFeature F₀ k z ∂phM =
      ∫ z : Vec3 × Vec3, F₀ z.1 z.2 * h z.1 z.2 * k z.1 z.2 ∂phaseVol :=
  integral_congr_ae (ae_of_all _ fun z => initialFeature_mul hF h k z)

theorem integral_noiseFeature_mul {κ t t' : ℝ} (hκ : 0 < κ) {F h k : ℝ → Vec3 → Vec3 → ℝ}
    (hF : ∀ r ∈ Set.Ioo (0 : ℝ) (min t t'), ∀ x v, 0 ≤ F r x v)
    (hI : Integrable (fun y => noiseFeature κ t F h y * noiseFeature κ t' F k y)
      ((volume : Measure ℝ).prod collM)) :
    ∫ y, noiseFeature κ t F h y * noiseFeature κ t' F k y ∂((volume : Measure ℝ).prod collM) =
      ∫ r in Set.Ioo (0 : ℝ) (min t t'), instantBracket κ (F r) (h r) (k r) := by
  have : SFinite collM := sfinite_collM
  rw [integral_prod _ hI, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hI.prod_right_ae] with r hr
  have e : ∀ y, noiseFeature κ t F h (r, y) * noiseFeature κ t' F k (r, y) = _ := fun y =>
    noiseFeature_mul (hF r) h k y
  simp only [e] at hr ⊢
  by_cases hmem : r ∈ Set.Ioo (0 : ℝ) (min t t')
  · simp only [Set.indicator_of_mem hmem] at hr ⊢
    have hc : IsUnit (1 / (2 * κ ^ 2)) := (by positivity : (1 / (2 * κ ^ 2)) ≠ 0).isUnit
    exact (instantBracket_eq _ _ _ ((integrable_const_mul_iff hc _).mp hr)).symm
  · simp only [Set.indicator_of_notMem hmem, integral_zero]

/-! ### The squared norms -/

theorem lintegral_initialFeature_le {C_F : ℝ} (hCF : 0 ≤ C_F) {F₀ : Vec3 → Vec3 → ℝ}
    (hF : ∀ x v, 0 ≤ F₀ x v ∧ F₀ x v ≤ C_F * halfMaxwellian v) (h : Vec3 → Vec3 → ℝ) :
    ∫⁻ z, ENNReal.ofReal (initialFeature F₀ h z ^ 2) ∂phM ≤
      ENNReal.ofReal C_F * weightedSqNorm halfMaxwellian h := by
  unfold weightedSqNorm
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul hCF]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sq, initialFeature_mul (fun x v => (hF x v).1)]
  have h1 := mul_le_mul_of_nonneg_right (hF z.1 z.2).2 (sq_nonneg (h z.1 z.2))
  linarith

/-- The squared norm of the noise feature at one time. -/
theorem lintegral_noiseSlice_eq {κ : ℝ} {F₀ h : Vec3 → Vec3 → ℝ} (hF : ∀ x v, 0 ≤ F₀ x v)
    (hI : Integrable (bracketDensity F₀ h h) collM) :
    ∫⁻ y, ENNReal.ofReal (noiseSlice κ F₀ h y ^ 2) ∂collM =
      ENNReal.ofReal (instantBracket κ F₀ h h) := by
  rw [instantBracket_eq _ _ _ hI, ofReal_integral_eq_lintegral_ofReal (hI.const_mul _)
    (ae_of_all _ fun y => by
      change 0 ≤ 1 / (2 * κ ^ 2) * bracketDensity F₀ h h y
      rw [← noiseSlice_mul hF]
      exact mul_self_nonneg _)]
  refine lintegral_congr fun y => ?_
  rw [sq, noiseSlice_mul hF]

end HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
