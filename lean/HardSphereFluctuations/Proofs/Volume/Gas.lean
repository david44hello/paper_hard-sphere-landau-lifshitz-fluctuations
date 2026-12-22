-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Trajectory
public import HardSphereFluctuations.Proofs.Volume.Setting
import Mathlib.Tactic

@[expose] public section

/-!
# The rescaling of the gas

The dilation `y = l x` maps spheres of diameter `d` to spheres of diameter `l d`. A physical time `s` becomes `l s`, and the
velocities do not change. For every `l > 0` the law (5.1) becomes the law (2.1) for `ε = l d` and `f₀ = (κ l)⁻¹ G(y / l, v)`.
For `l = (κ / m)^{1/2}` the field of the cloud is `√m` times the field of Section 2.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter

variable {κ d l : ℝ} {G : Vec3 → Vec3 → ℝ}

/-! ### The dilation -/

/-- The dilation of `N` phase points. -/
def dilate (l : ℝ) {N : ℕ} (z : Fin N → Phase) : Fin N → Phase := fun j => (l • (z j).1, (z j).2)

lemma dilate_inv_dilate (hl : l ≠ 0) {N : ℕ} (z : Fin N → Phase) : dilate l⁻¹ (dilate l z) = z := by
  funext j
  simp [dilate, smul_smul, inv_mul_cancel₀ hl]

lemma dilate_dilate_inv (hl : l ≠ 0) {N : ℕ} (z : Fin N → Phase) : dilate l (dilate l⁻¹ z) = z := by
  funext j
  simp [dilate, smul_smul, mul_inv_cancel₀ hl]

lemma measurable_dilate (l : ℝ) (N : ℕ) : Measurable (dilate l : (Fin N → Phase) → Fin N → Phase) := by
  unfold dilate
  fun_prop

/-- The dilation as a measurable equivalence. -/
noncomputable def dilateEquiv (hl : l ≠ 0) (N : ℕ) : (Fin N → Phase) ≃ᵐ (Fin N → Phase) where
  toFun := dilate l
  invFun := dilate l⁻¹
  left_inv := dilate_inv_dilate hl
  right_inv := dilate_dilate_inv hl
  measurable_toFun := measurable_dilate l N
  measurable_invFun := measurable_dilate l⁻¹ N

lemma measurable_config {X : Type*} [MeasurableSpace X] {g : Config → X}
    (h : ∀ N : ℕ, Measurable fun z : Fin N → Phase => g ⟨N, z⟩) : Measurable g := by
  intro s hs
  rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
  exact fun N => h N hs

lemma measurable_mk (N : ℕ) : Measurable fun z : Fin N → Phase => (⟨N, z⟩ : Config) := by
  intro s hs
  rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf] at hs
  exact hs N

lemma measurable_dilateConfig (l : ℝ) : Measurable (dilateConfig l) :=
  measurable_config fun N => (measurable_mk N).comp (measurable_dilate l N)

/-- The dilation is a measurable bijection of the configuration space. -/
theorem measurableEmbedding_dilateConfig (hl : 0 < l) : MeasurableEmbedding (dilateConfig l) := by
  have h : ∀ {a : ℝ}, a ≠ 0 → ∀ ω : Config, dilateConfig a⁻¹ (dilateConfig a ω) = ω := fun ha ω =>
    congrArg (Sigma.mk ω.1) (dilate_inv_dilate ha ω.2)
  let e : Config ≃ᵐ Config :=
    { toFun := dilateConfig l
      invFun := dilateConfig l⁻¹
      left_inv := h hl.ne'
      right_inv := fun ω => by simpa using h (inv_ne_zero hl.ne') ω
      measurable_toFun := measurable_dilateConfig l
      measurable_invFun := measurable_dilateConfig l⁻¹ }
  exact e.measurableEmbedding

/-! ### The law -/

lemma volume_preimage_phase (hl : 0 < l) {s : Set Phase} (hs : MeasurableSet s) :
    ENNReal.ofReal (l ^ 3) * (volume : Measure Phase) ((fun z : Phase => (l • z.1, z.2)) ⁻¹' s) = volume s := by
  have h1 : Measure.map (fun z : Phase => (l • z.1, z.2)) volume = ENNReal.ofReal (l ^ 3)⁻¹ • volume := by
    have h2 := Measure.map_prod_map (volume : Measure Vec3) (volume : Measure Vec3)
      (measurable_const_smul l) measurable_id
    rw [Measure.map_addHaar_smul (volume : Measure Vec3) hl.ne', Measure.map_id, Measure.prod_smul_left] at h2
    have h3 : |(l ^ Module.finrank ℝ Vec3)⁻¹| = (l ^ 3)⁻¹ := by
      rw [abs_of_pos (by positivity)]
      simp
    rw [h3] at h2
    exact h2.symm
  have hm : Measurable fun z : Phase => (l • z.1, z.2) := by fun_prop
  rw [← Measure.map_apply hm hs, h1, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

lemma volume_eq_map_dilate (hl : 0 < l) (N : ℕ) : (volume : Measure (Fin N → Phase)) =
    ENNReal.ofReal ((l ^ 3) ^ N) • (volume : Measure (Fin N → Phase)).map (dilateEquiv hl.ne' N) := by
  refine Measure.pi_eq fun s hs => ?_
  have hpre : dilateEquiv hl.ne' N ⁻¹' univ.pi s =
      univ.pi fun i => (fun z : Phase => (l • z.1, z.2)) ⁻¹' s i := rfl
  rw [Measure.smul_apply, MeasurableEquiv.map_apply, hpre, volume_pi, Measure.pi_pi, smul_eq_mul,
    ENNReal.ofReal_pow (by positivity)]
  calc _ = ∏ i : Fin N, (ENNReal.ofReal (l ^ 3) *
        (volume : Measure Phase) ((fun z : Phase => (l • z.1, z.2)) ⁻¹' s i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := Finset.prod_congr rfl fun i _ => volume_preimage_phase hl (hs i)

lemma withDensity_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (e : α ≃ᵐ β)
    (g : β → ℝ≥0∞) : (μ.map e).withDensity g = (μ.withDensity fun x => g (e x)).map e := by
  ext s hs
  rw [withDensity_apply _ hs, e.map_apply, withDensity_apply _ (e.measurable hs), e.restrict_map,
    lintegral_map_equiv]

lemma norm3_smul (hl : 0 < l) (x : Vec3) : norm3 (l • x) = l * norm3 x := by
  have h : normSq3 (l • x) = l ^ 2 * normSq3 x := by
    simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [norm3, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le]
  rfl

lemma sub3_smul (l : ℝ) (x y : Vec3) : sub3 (l • x) (l • y) = l • sub3 x y := by
  funext i
  simp [sub3, mul_sub]

lemma preimage_nonOverlapping (hl : 0 < l) (d : ℝ) (N : ℕ) :
    dilateEquiv hl.ne' N ⁻¹' nonOverlapping (l * d) N = nonOverlapping d N := by
  ext z
  change (∀ i j : Fin N, i ≠ j → l * d < norm3 (sub3 (l • (z i).1) (l • (z j).1))) ↔ _
  simp only [sub3_smul, norm3_smul hl, mul_lt_mul_iff_right₀ hl]
  rfl

lemma map_cloudWeight (hκ : 0 < κ) (hd : 0 < d) (hl : 0 < l) (N : ℕ) :
    (cloudWeight κ d G N).map (dilate l) = ensembleWeight (l * d) (scaledDatum κ l G) N := by
  have hdens : (fun z : Fin N → Phase => ENNReal.ofReal
      (∏ i, scaledDatum κ l G (dilateEquiv hl.ne' N z i).1 (dilateEquiv hl.ne' N z i).2)) =
      ENNReal.ofReal ((κ * l)⁻¹ ^ N) • fun z => ENNReal.ofReal (∏ j, G (z j).1 (z j).2) := by
    funext z
    have h1 : ∀ i, scaledDatum κ l G (dilateEquiv hl.ne' N z i).1 (dilateEquiv hl.ne' N z i).2 =
        (κ * l)⁻¹ * G (z i).1 (z i).2 := fun i => by
      change (κ * l)⁻¹ * G (l⁻¹ • l • (z i).1) (z i).2 = _
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    simp only [h1, Pi.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_mul (by positivity)]
  have hconst : ENNReal.ofReal (activity (l * d) ^ N / N.factorial) * ENNReal.ofReal ((l ^ 3) ^ N) *
      ENNReal.ofReal ((κ * l)⁻¹ ^ N) = ENNReal.ofReal (cloudActivity κ d ^ N / N.factorial) := by
    have h0 : 0 ≤ activity (l * d) ^ N / (N.factorial : ℝ) := by unfold activity; positivity
    rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_pow, ← mul_pow]
    congr 2
    unfold activity cloudActivity
    field_simp
  unfold cloudWeight ensembleWeight
  conv_rhs => rw [volume_eq_map_dilate hl N]
  rw [Measure.restrict_smul, MeasurableEquiv.restrict_map, preimage_nonOverlapping hl,
    withDensity_smul_measure, withDensity_map_equiv, hdens, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    Measure.map_smul _ (dilateEquiv hl.ne' N).measurable.aemeasurable, smul_smul, smul_smul, hconst,
    Measure.map_smul _ (measurable_dilate l N).aemeasurable]
  rfl

/-- The law (5.1) in the rescaled variables is (2.1). -/
theorem cloudLaw_map_dilate (hκ : 0 < κ) (hd : 0 < d) (hl : 0 < l) :
    (cloudLaw κ d G).map (dilateConfig l) = grandCanonicalLaw (l * d) (scaledDatum κ l G) := by
  have hZ : ∑' n : ℕ, cloudWeight κ d G n univ = partitionFunction (l * d) (scaledDatum κ l G) :=
    tsum_congr fun n => by
      rw [← map_cloudWeight hκ hd hl n, Measure.map_apply (measurable_dilate l n) MeasurableSet.univ,
        preimage_univ]
  unfold cloudLaw grandCanonicalLaw
  rw [Measure.map_sum (measurable_dilateConfig l).aemeasurable]
  congr 1
  funext N
  rw [Measure.map_map (measurable_dilateConfig l) (measurable_mk N), ensemblePart, ← map_cloudWeight hκ hd hl N,
    hZ, ← Measure.map_smul _ (measurable_dilate l N).aemeasurable,
    Measure.map_map (measurable_mk N) (measurable_dilate l N)]
  rfl

/-! ### The motion -/

/-- The motion `Z` in the rescaled variables. -/
noncomputable def dilateMotion (l : ℝ) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) : Fin N → Phase := dilate l (Z (l⁻¹ * t))

lemma map_nhdsLT_mul (hl : 0 < l) (t : ℝ) : map (fun s => l⁻¹ * s) (𝓝[<] t) = 𝓝[<] (l⁻¹ * t) := by
  have h := (Homeomorph.mulLeft₀ l⁻¹ (inv_ne_zero hl.ne')).isEmbedding.map_nhdsWithin_eq (Iio t) t
  have himg : (fun s => l⁻¹ * s) '' Iio t = Iio (l⁻¹ * t) := by
    simpa using image_mul_left_Iio (inv_pos.mpr hl) t
  change map (fun s => l⁻¹ * s) (𝓝[<] t) = 𝓝[(fun s => l⁻¹ * s) '' Iio t] (l⁻¹ * t) at h
  rw [h, himg]

lemma preVelocity_dilate (hl : 0 < l) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i : Fin N) :
    preVelocity (dilateMotion l Z) t i = preVelocity Z (l⁻¹ * t) i := by
  unfold preVelocity limUnder
  rw [← map_nhdsLT_mul hl, map_map]
  rfl

lemma dot3_smul_right (l : ℝ) (u v : Vec3) : dot3 u (l • v) = l * dot3 u v := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma isIncomingContact_dilate (hl : 0 < l) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i j : Fin N) :
    IsIncomingContact (l * d) (dilateMotion l Z) t i j ↔ IsIncomingContact d Z (l⁻¹ * t) i j := by
  unfold IsIncomingContact
  rw [preVelocity_dilate hl, preVelocity_dilate hl]
  change (0 < t ∧ i ≠ j ∧ norm3 (sub3 (l • (Z (l⁻¹ * t) i).1) (l • (Z (l⁻¹ * t) j).1)) = l * d ∧
    dot3 _ (sub3 (l • (Z (l⁻¹ * t) i).1) (l • (Z (l⁻¹ * t) j).1)) < 0) ↔ _
  rw [sub3_smul, norm3_smul hl, dot3_smul_right, mul_right_inj' hl.ne', mul_pos_iff_of_pos_left (inv_pos.mpr hl)]
  have h : ∀ a : ℝ, l * a < 0 ↔ a < 0 := fun a => by
    constructor <;> intro ha
    · by_contra hc
      exact absurd ha (not_lt.mpr (mul_nonneg hl.le (not_lt.mp hc)))
    · exact mul_neg_of_pos_of_neg hl ha
  rw [h]

lemma scale_mem (hl : 0 < l) {S t : ℝ} (ht : t ∈ Icc 0 (l * S)) : l⁻¹ * t ∈ Icc 0 S :=
  ⟨mul_nonneg (inv_pos.mpr hl).le ht.1, by rw [inv_mul_le_iff₀ hl]; exact ht.2⟩

/-- A motion of spheres of diameter `d` in the rescaled variables is a motion of spheres of diameter `l d`. -/
theorem isSphereMotion_dilate (hd : 0 < d) (hl : 0 < l) {S : ℝ} {N : ℕ} {z : Fin N → Phase}
    {Z : ℝ → Fin N → Phase} (h : IsSphereMotion d S hardSphereRule z Z) :
    IsSphereMotion (l * d) (l * S) hardSphereRule (dilate l z) (dilateMotion l Z) := by
  refine ⟨?_, fun i => ?_, ?_, fun t ht i j k hj hk => ?_, fun i s t hs hst htS hno => ?_,
    fun t ht i j hc _ => ?_⟩
  · unfold dilateMotion
    rw [mul_zero, h.initial]
  · have h1 := (h.continuous_position i).comp (f := fun t => l⁻¹ * t) (s := Icc 0 (l * S)) (by fun_prop)
      fun t ht => scale_mem hl ht
    exact h1.const_smul l
  · refine (h.finite_contacts.image fun p => (l * p.1, p.2)).subset ?_
    rintro ⟨t, i, j⟩ ⟨ht, hc⟩
    refine ⟨(l⁻¹ * t, i, j), ⟨scale_mem hl ht, (isIncomingContact_dilate hl Z t i j).mp hc⟩, ?_⟩
    simp [← mul_assoc, mul_inv_cancel₀ hl.ne']
  · exact h.binary _ (scale_mem hl ht) i j k ((isIncomingContact_dilate hl Z t i j).mp hj)
      ((isIncomingContact_dilate hl Z t i k).mp hk)
  · have hl' := inv_pos.mpr hl
    have h1 := h.flight i (l⁻¹ * s) (l⁻¹ * t) (mul_nonneg hl'.le hs) (mul_le_mul_of_nonneg_left hst hl'.le)
      (by rw [inv_mul_le_iff₀ hl]; exact htS) fun r hr j hc => by
        refine absurd trivial (hno (l * r) ⟨?_, ?_⟩ j ?_)
        · have := mul_lt_mul_of_pos_left hr.1 hl
          rwa [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul] at this
        · have := mul_le_mul_of_nonneg_left hr.2 hl.le
          rwa [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul] at this
        · rw [isIncomingContact_dilate hl, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
          exact hc
    change (l • (Z (l⁻¹ * t) i).1, (Z (l⁻¹ * t) i).2) =
      (l • (Z (l⁻¹ * s) i).1 + (t - s) • (Z (l⁻¹ * s) i).2, (Z (l⁻¹ * s) i).2)
    rw [h1]
    refine Prod.ext ?_ rfl
    change l • ((Z (l⁻¹ * s) i).1 + (l⁻¹ * t - l⁻¹ * s) • (Z (l⁻¹ * s) i).2) = _
    rw [smul_add, smul_smul, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
  · have h1 := h.collision (l⁻¹ * t) (scale_mem hl ht) i j ((isIncomingContact_dilate hl Z t i j).mp hc) trivial
    rw [preVelocity_dilate hl, preVelocity_dilate hl]
    refine h1.trans ?_
    congr 1
    change _ = smul3 (l * d)⁻¹ (sub3 (l • (Z (l⁻¹ * t) i).1) (l • (Z (l⁻¹ * t) j).1))
    rw [sub3_smul]
    funext k
    simp only [smul3, Pi.smul_apply, smul_eq_mul]
    field_simp

/-- The motion of the spheres commutes with the dilation. -/
theorem hardSphereDynamics_dilate (hd : 0 < d) (hl : 0 < l) {S : ℝ} (N : ℕ) (z : Fin N → Phase) {s : ℝ}
    (hs : s ∈ Icc 0 S) :
    hardSphereDynamics (l * d) (l * S) N (dilate l z) (l * s) = dilate l (hardSphereDynamics d S N z s) := by
  have hls : l * s ∈ Icc 0 (l * S) := ⟨mul_nonneg hl.le hs.1, mul_le_mul_of_nonneg_left hs.2 hl.le⟩
  have hback : l⁻¹ * (l * s) = s := by rw [← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
  unfold hardSphereDynamics sphereDynamics
  by_cases h : ∃ Z, IsSphereMotion d S hardSphereRule z Z
  · have h' : ∃ Z, IsSphereMotion (l * d) (l * S) hardSphereRule (dilate l z) Z :=
      ⟨_, isSphereMotion_dilate hd hl h.choose_spec⟩
    rw [dite_eq_left h, dite_eq_left h']
    have h1 := Kinetic.motion_unique (mul_pos hl hd) Kinetic.hardSphereRule_fair h'.choose_spec
      (isSphereMotion_dilate hd hl h.choose_spec) hls
    rw [h1, dilateMotion, hback]
  · have h' : ¬ ∃ Z, IsSphereMotion (l * d) (l * S) hardSphereRule (dilate l z) Z := by
      rintro ⟨Z, hZ⟩
      refine h ⟨dilateMotion l⁻¹ Z, ?_⟩
      have h1 := isSphereMotion_dilate (mul_pos hl hd) (inv_pos.mpr hl) hZ
      rwa [dilate_inv_dilate hl.ne', ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul, one_mul] at h1
    rw [dite_eq_right h, dite_eq_right h']
    funext j
    change (l • (z j).1 + (l * s) • (z j).2, (z j).2) = (l • ((z j).1 + s • (z j).2), (z j).2)
    rw [smul_add, smul_smul]

/-! ### The field -/

/-- The sum of the observations in the rescaled variables. -/
lemma cloudSum_eq {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hl : 0 < l)
    (Ψ : Phase → E) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Config) :
    cloudSum κ T d Ψ t ω = particleSum (hardSphereDynamics (l * d) (l * (T / κ))) (scaledObs l Ψ) (l * (t / κ))
      (dilateConfig l ω) := by
  have hs : t / κ ∈ Icc 0 (T / κ) := ⟨div_nonneg ht.1 hκ.le, div_le_div_of_nonneg_right ht.2 hκ.le⟩
  unfold cloudSum particleSum
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (hardSphereDynamics_dilate hd hl ω.1 ω.2 hs) i
  change _ = scaledObs l Ψ (hardSphereDynamics (l * d) (l * (T / κ)) ω.1 (dilate l ω.2) (l * (t / κ)) i)
  rw [h]
  simp [scaledObs, dilate, smul_smul, inv_mul_cancel₀ hl.ne']

/-- The field of the cloud is `√m` times the field of Section 2 in the rescaled variables. -/
theorem cloudField_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hκ : 0 < κ) (hd : 0 < d)
    (hm : 0 < cloudMass G) (Ψ : Phase → E) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Config) :
    cloudField κ T d G Ψ t ω = Real.sqrt (cloudMass G) •
      centeredField (cloudScale κ G * d) (scaledDatum κ (cloudScale κ G) G)
        (hardSphereDynamics (cloudScale κ G * d) (cloudScale κ G * (T / κ))) (scaledObs (cloudScale κ G) Ψ)
        (cloudScale κ G * (t / κ)) (dilateConfig (cloudScale κ G) ω) := by
  have hl := cloudScale_pos hκ hm
  have hconst : (Real.sqrt (cloudActivity κ d))⁻¹ = Real.sqrt (cloudMass G) * (cloudScale κ G * d) := by
    unfold cloudActivity cloudScale
    rw [← mul_assoc, ← Real.sqrt_mul hm.le, mul_div_cancel₀ _ hm.ne', Real.sqrt_inv, inv_inv,
      Real.sqrt_mul hκ.le, Real.sqrt_sq hd.le]
  unfold cloudField centeredField
  rw [← cloudLaw_map_dilate hκ hd hl, (measurableEmbedding_dilateConfig hl).integral_map, smul_smul, hconst]
  simp only [cloudSum_eq hκ hd hl Ψ ht]

end HardSphereFluctuations.Proofs.Volume
