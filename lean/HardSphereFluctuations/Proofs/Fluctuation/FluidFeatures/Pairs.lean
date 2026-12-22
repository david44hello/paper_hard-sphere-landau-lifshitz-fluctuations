-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.FluidFeatures.Initial
public import HardSphereFluctuations.Proofs.Fluctuation.FluidFeatures.Noise

@[expose] public section

/-!
# Features of pairs of Sobolev curves

The inner product, linearity, the split at a time and the size of the feature of a pair `(w, φ)` whose components are
curves in all Sobolev spaces. The backward equations are not used here.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set

/-- `w` and `φ` are curves in the Sobolev spaces of all orders. -/
structure PairCurve (t : ℝ) (z : BackwardPair) : Prop where
  w : ∀ i : Fin 3, IsSobolevCurve t (fun s x => z.w s x i)
  φ : IsSobolevCurve t z.φ

/-- `∂_j w_i`. -/
noncomputable def gradW (z : BackwardPair) (r : ℝ) (x : Vec3) (i j : Fin 3) : ℝ :=
  gradScalar3D (fun y => z.w r y i) x j

/-- `∇φ`. -/
noncomputable def gradT (z : BackwardPair) (r : ℝ) (x : Vec3) : Vec3 := gradScalar3D (z.φ r) x

/-- `a z₁ + b z₂`. -/
def pairComb (a b : ℝ) (z₁ z₂ : BackwardPair) : BackwardPair :=
  ⟨fun s x i => a * z₁.w s x i + b * z₂.w s x i, fun s x => a * z₁.φ s x + b * z₂.φ s x,
    fun s x => a * z₁.q s x + b * z₂.q s x⟩

/-- The pair that does not depend on the time. -/
def constPair (w : Vec3 → Vec3) (φ : Vec3 → ℝ) : BackwardPair := ⟨fun _ => w, fun _ => φ, fun _ _ => 0⟩

lemma PairCurve.of_backward {ν D t : ℝ} {u : ℝ → Vec3 → Vec3} {θ : ℝ → Vec3 → ℝ} {w₁ : Vec3 → Vec3}
    {φ₁ : Vec3 → ℝ} {z : BackwardPair} (hz : IsBackwardFluid ν D u θ t w₁ φ₁ z) : PairCurve t z :=
  ⟨hz.sobolev_w, hz.sobolev_φ⟩

lemma PairCurve.mono {t s : ℝ} {z : BackwardPair} (h : PairCurve t z) (hst : s ≤ t) : PairCurve s z :=
  ⟨fun i => curve_mono hst (h.w i), curve_mono hst h.φ⟩

lemma PairCurve.comb {t : ℝ} {z₁ z₂ : BackwardPair} (h₁ : PairCurve t z₁) (h₂ : PairCurve t z₂) (a b : ℝ) :
    PairCurve t (pairComb a b z₁ z₂) := ⟨fun i => curve_comb (h₁.w i) (h₂.w i) a b, curve_comb h₁.φ h₂.φ a b⟩

lemma PairCurve.const (t : ℝ) {w : Vec3 → Vec3} {φ : Vec3 → ℝ} (hw : ∀ i, IsSmoothFn fun x => w x i)
    (hφ : IsSmoothFn φ) : PairCurve t (constPair w φ) := ⟨fun i => curve_const t (hw i), curve_const t hφ⟩

lemma PairCurve.l2Fields {t : ℝ} {z : BackwardPair} (h : PairCurve t z) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJt : J ⊆ Icc 0 t) : L2Fields J (gradW z) (gradT z) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · obtain ⟨C, hC⟩ := curve_size (h.w i)
    exact (curve_grad_memLp (h.w i) hJ hJt (fun s hs => hC s (hJt hs)) j).1
  · obtain ⟨C, hC⟩ := curve_size h.φ
    exact (curve_grad_memLp h.φ hJ hJt (fun s hs => hC s (hJt hs)) j).1

lemma gradW_comb {t : ℝ} {z₁ z₂ : BackwardPair} (h₁ : PairCurve t z₁) (h₂ : PairCurve t z₂) (a b : ℝ) {r : ℝ}
    (hr : r ∈ Icc 0 t) : gradW (pairComb a b z₁ z₂) r = fun x i j => a * gradW z₁ r x i j + b * gradW z₂ r x i j := by
  funext x i j
  exact (curve_smooth (h₁.w i) hr).grad_comb (curve_smooth (h₂.w i) hr) a b x j

lemma gradT_comb {t : ℝ} {z₁ z₂ : BackwardPair} (h₁ : PairCurve t z₁) (h₂ : PairCurve t z₂) (a b : ℝ) {r : ℝ}
    (hr : r ∈ Icc 0 t) : gradT (pairComb a b z₁ z₂) r = fun x i => a * gradT z₁ r x i + b * gradT z₂ r x i := by
  funext x i
  exact (curve_smooth h₁.φ hr).grad_comb (curve_smooth h₂.φ hr) a b x i

section

variable {ν D : ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

/-! ### The two parts of a feature -/

lemma initialIntegrand_pair (z : BackwardPair) :
    initialIntegrand (fun _ v => unitMaxwellian v) (leadingTerm z 0) = hydroIntegrand (z.w 0) (z.φ 0) := rfl

lemma noiseIntegrand_pair (z : BackwardPair) (t : ℝ) :
    noiseIntegrand (fun _ _ v => unitMaxwellian v) (microTerm χA χJ z) t =
      fieldNoise χA χJ (Ioo 0 t) (gradW z) (gradT z) := rfl

/-- The part of the noise with times in `J`. -/
noncomputable def noisePart (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) (J : Set ℝ) (z : BackwardPair) :
    Lp ℝ 2 noiseVol := toL2 noiseVol (fieldNoise χA χJ J (gradW z) (gradT z))

/-- The initial part. -/
noncomputable def initialPart (z : BackwardPair) : Lp ℝ 2 phaseVol := toL2 phaseVol (hydroIntegrand (z.w 0) (z.φ 0))

lemma pairFeature_eq (z : BackwardPair) (t : ℝ) :
    pairFeature χA χJ z t = WithLp.toLp 2 (initialPart z, noisePart χA χJ (Ioo 0 t) z) := rfl

lemma PairCurve.initial_memLp {t : ℝ} (ht : 0 ≤ t) {z : BackwardPair} (h : PairCurve t z) :
    (∀ i, MemLp (fun x => z.w 0 x i) 2 (volume : Measure Vec3)) ∧ MemLp (z.φ 0) 2 (volume : Measure Vec3) :=
  ⟨fun i => (curve_smooth (h.w i) ⟨le_rfl, ht⟩).memLp, (curve_smooth h.φ ⟨le_rfl, ht⟩).memLp⟩

lemma PairCurve.noise_memLp (hχ : IsWeightedCorrector ν D χA χJ) {t : ℝ} {z : BackwardPair} (h : PairCurve t z)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJt : J ⊆ Icc 0 t) :
    MemLp (fieldNoise χA χJ J (gradW z) (gradT z)) 2 noiseVol := fieldNoise_memLp hχ hJ (h.l2Fields hJ hJt)

lemma inner_initialPart {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {z z' : BackwardPair} (h : PairCurve t z)
    (h' : PairCurve s z') : inner ℝ (initialPart z) (initialPart z') = fluidInitialCov z z' := by
  obtain ⟨h1, h2⟩ := h.initial_memLp ht
  obtain ⟨h3, h4⟩ := h'.initial_memLp hs
  exact (inner_toL2 (hydroIntegrand_memLp h1 h2) (hydroIntegrand_memLp h3 h4)).trans
    (integral_hydroIntegrand_mul h1 h2 h3 h4)

lemma inner_noisePart (hχ : IsWeightedCorrector ν D χA χJ) {t s : ℝ} {z z' : BackwardPair} (h : PairCurve t z)
    (h' : PairCurve s z') {J J' : Set ℝ} (hJ : MeasurableSet J) (hJt : J ⊆ Icc 0 t) (hJ' : MeasurableSet J')
    (hJs : J' ⊆ Icc 0 s) : inner ℝ (noisePart χA χJ J z) (noisePart χA χJ J' z') =
      ∫ y : ℝ × Vec3, fluxNoiseIntegrand ν D z z' y.1 y.2 ∂(stVol (J ∩ J')) :=
  (inner_toL2 (h.noise_memLp hχ hJ hJt) (h'.noise_memLp hχ hJ' hJs)).trans
    (integral_fieldNoise_mul hχ hJ hJ' (h.l2Fields hJ hJt) (h'.l2Fields hJ' hJs))

lemma integrable_fluxNoise {t s : ℝ} {z z' : BackwardPair} (h : PairCurve t z) (h' : PairCurve s z') {J : Set ℝ}
    (hJ : MeasurableSet J) (hJt : J ⊆ Icc 0 t) (hJs : J ⊆ Icc 0 s) (ν D : ℝ) :
    Integrable (fun y : ℝ × Vec3 => fluxNoiseIntegrand ν D z z' y.1 y.2) (stVol J) :=
  (h.l2Fields hJ hJt).integrable_noiseForm (h'.l2Fields hJ hJs) ν D

/-- The inner product of two features. -/
theorem inner_pairFeature (hχ : IsWeightedCorrector ν D χA χJ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    {z z' : BackwardPair} (h : PairCurve t z) (h' : PairCurve s z') :
    inner ℝ (pairFeature χA χJ z t) (pairFeature χA χJ z' s) = fluidInitialCov z z' +
      ∫ r in Ioo (0 : ℝ) (min t s), ∫ x : Vec3, fluxNoiseIntegrand ν D z z' r x := by
  rw [pairFeature_eq, pairFeature_eq, WithLp.prod_inner_apply]
  change inner ℝ (initialPart z) (initialPart z') +
    inner ℝ (noisePart χA χJ (Ioo 0 t) z) (noisePart χA χJ (Ioo 0 s) z') = _
  rw [inner_initialPart ht hs h h', inner_noisePart hχ h h' measurableSet_Ioo Ioo_subset_Icc_self measurableSet_Ioo
    Ioo_subset_Icc_self, Ioo_inter_Ioo, sup_idem]
  congr 1
  refine integral_prod _ (integrable_fluxNoise h h' measurableSet_Ioo ?_ ?_ ν D)
  · exact Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (min_le_left t s))
  · exact Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (min_le_right t s))

/-! ### Linearity -/

lemma noisePart_comb (hχ : IsWeightedCorrector ν D χA χJ) {t : ℝ} {z₁ z₂ : BackwardPair} (h₁ : PairCurve t z₁)
    (h₂ : PairCurve t z₂) (a b : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) (hJt : J ⊆ Icc 0 t) :
    noisePart χA χJ J (pairComb a b z₁ z₂) = a • noisePart χA χJ J z₁ + b • noisePart χA χJ J z₂ := by
  unfold noisePart
  rw [fieldNoise_congr (fun r hr => gradW_comb h₁ h₂ a b (hJt hr)) fun r hr => gradT_comb h₁ h₂ a b (hJt hr),
    ← toL2_comb (h₁.noise_memLp hχ hJ hJt) (h₂.noise_memLp hχ hJ hJt), ← fieldNoise_comb]

lemma initialPart_comb {t : ℝ} (ht : 0 ≤ t) {z₁ z₂ : BackwardPair} (h₁ : PairCurve t z₁) (h₂ : PairCurve t z₂)
    (a b : ℝ) : initialPart (pairComb a b z₁ z₂) = a • initialPart z₁ + b • initialPart z₂ := by
  obtain ⟨m1, m2⟩ := h₁.initial_memLp ht
  obtain ⟨m3, m4⟩ := h₂.initial_memLp ht
  unfold initialPart
  rw [← toL2_comb (hydroIntegrand_memLp m1 m2) (hydroIntegrand_memLp m3 m4), ← hydroIntegrand_comb]
  rfl

theorem pairFeature_comb (hχ : IsWeightedCorrector ν D χA χJ) {t : ℝ} (ht : 0 ≤ t) {z₁ z₂ : BackwardPair}
    (h₁ : PairCurve t z₁) (h₂ : PairCurve t z₂) (a b : ℝ) :
    pairFeature χA χJ (pairComb a b z₁ z₂) t = a • pairFeature χA χJ z₁ t + b • pairFeature χA χJ z₂ t := by
  rw [pairFeature_eq, initialPart_comb ht h₁ h₂, noisePart_comb hχ h₁ h₂ a b measurableSet_Ioo Ioo_subset_Icc_self]
  rfl

/-- A feature depends only on the values of `w` and `φ` in `[0, t]`. -/
lemma pairFeature_congr {t : ℝ} (ht : 0 ≤ t) {z z' : BackwardPair}
    (h : ∀ r ∈ Icc 0 t, z.w r = z'.w r ∧ z.φ r = z'.φ r) :
    pairFeature χA χJ z t = pairFeature χA χJ z' t := by
  have h1 : initialPart z = initialPart z' := by
    unfold initialPart; rw [(h 0 ⟨le_rfl, ht⟩).1, (h 0 ⟨le_rfl, ht⟩).2]
  have h2 : noisePart χA χJ (Ioo 0 t) z = noisePart χA χJ (Ioo 0 t) z' := by
    unfold noisePart
    rw [fieldNoise_congr (G' := gradW z') (ψ' := gradT z') (fun r hr => ?_) fun r hr => ?_]
    · unfold gradW; rw [(h r (Ioo_subset_Icc_self hr)).1]
    · unfold gradT; rw [(h r (Ioo_subset_Icc_self hr)).2]
  rw [pairFeature_eq, pairFeature_eq, h1, h2]

/-! ### The split at a time -/

/-- The times in `(0, t)` that are not in `(0, s)`. -/
def tailSet (s t : ℝ) : Set ℝ := Ioo 0 t \ Ioo 0 s

lemma measurableSet_tailSet (s t : ℝ) : MeasurableSet (tailSet s t) := measurableSet_Ioo.diff measurableSet_Ioo

lemma tailSet_subset {s t : ℝ} : tailSet s t ⊆ Icc s t := fun _ hr =>
  ⟨not_lt.mp fun h => hr.2 ⟨hr.1.1, h⟩, hr.1.2.le⟩

lemma tailSet_subset_zero {s t : ℝ} : tailSet s t ⊆ Icc 0 t := fun _ hr => Ioo_subset_Icc_self hr.1

lemma volume_tailSet {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : (volume (tailSet s t)).toReal = t - s := by
  rw [tailSet, measure_sdiff (Ioo_subset_Ioo_right hst) measurableSet_Ioo.nullMeasurableSet measure_Ioo_lt_top.ne,
    Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero, ← ENNReal.ofReal_sub _ hs,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]

lemma tailSet_disjoint {s t s' t' : ℝ} (h : t' ≤ s) : tailSet s' t' ∩ tailSet s t = ∅ := by
  refine eq_empty_of_forall_notMem fun r hr => ?_
  exact hr.2.2 ⟨hr.2.1.1, hr.1.1.2.trans_le h⟩

lemma noisePart_split (hχ : IsWeightedCorrector ν D χA χJ) {s t : ℝ} (hst : s ≤ t) {z : BackwardPair}
    (h : PairCurve t z) : noisePart χA χJ (Ioo 0 t) z =
      noisePart χA χJ (Ioo 0 s) z + noisePart χA χJ (tailSet s t) z := by
  have h1 : Ioo 0 t = Ioo 0 s ∪ tailSet s t := (union_sdiff_cancel (Ioo_subset_Ioo_right hst)).symm
  have h2 : Disjoint (Ioo 0 s) (tailSet s t) := disjoint_sdiff_right
  unfold noisePart
  conv_lhs => rw [h1, fieldNoise_union h2]
  rw [toL2_comb (h.noise_memLp hχ measurableSet_Ioo (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hst)))
    (h.noise_memLp hχ (measurableSet_tailSet s t) tailSet_subset_zero), one_smul, one_smul]

/-- An element of the noise space as an element of the space of features. -/
noncomputable def inNoise (y : Lp ℝ 2 noiseVol) : FieldSpace := WithLp.toLp 2 (0, y)

lemma norm_inNoise (y : Lp ℝ 2 noiseVol) : ‖inNoise y‖ = ‖y‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (inNoise y)
  have h' : ‖inNoise y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [h]
    change ‖(0 : Lp ℝ 2 phaseVol)‖ ^ 2 + ‖y‖ ^ 2 = _
    rw [norm_zero]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

lemma inNoise_sub (y y' : Lp ℝ 2 noiseVol) : inNoise y - inNoise y' = inNoise (y - y') := by
  unfold inNoise
  rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]

lemma inner_inNoise (y y' : Lp ℝ 2 noiseVol) : inner ℝ (inNoise y) (inNoise y') = inner ℝ y y' := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ (0 : Lp ℝ 2 phaseVol) 0 + inner ℝ y y' = _
  rw [inner_zero_left, zero_add]

theorem pairFeature_split (hχ : IsWeightedCorrector ν D χA χJ) {s t : ℝ} (hst : s ≤ t) {z : BackwardPair}
    (h : PairCurve t z) :
    pairFeature χA χJ z t = pairFeature χA χJ z s + inNoise (noisePart χA χJ (tailSet s t) z) := by
  rw [pairFeature_eq, noisePart_split hχ hst h, pairFeature_eq]
  unfold inNoise
  rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]

/-! ### Sizes -/

/-- The constant of the noise. -/
noncomputable def noiseConst (ν D : ℝ) : ℝ := (4 * |ν| + 2 * |D|) * 24

lemma noiseConst_nonneg (ν D : ℝ) : 0 ≤ noiseConst ν D := by unfold noiseConst; positivity

theorem noisePart_norm_sq_le (hχ : IsWeightedCorrector ν D χA χJ) {t : ℝ} {z : BackwardPair} (h : PairCurve t z)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJt : J ⊆ Icc 0 t) {N : ℝ} (hN : ∀ s ∈ J, PairSize 2 (z.w s) (z.φ s) N) :
    ‖noisePart χA χJ J z‖ ^ 2 ≤ noiseConst ν D * N ^ 2 * (volume J).toReal := by
  rw [← real_inner_self_eq_norm_sq, inner_noisePart hχ h h hJ hJt hJ hJt, inter_self]
  refine (integral_noiseForm_self_le (h.l2Fields hJ hJt) ν D (K := 2 * N ^ 2 * (volume J).toReal)
    (fun i j => (curve_grad_memLp (h.w i) hJ hJt (fun s hs => (hN s hs).1 i) j).2)
    fun j => (curve_grad_memLp h.φ hJ hJt (fun s hs => (hN s hs).2) j).2).trans (le_of_eq ?_)
  unfold noiseConst
  ring

theorem pairFeature_norm_sq_le (hχ : IsWeightedCorrector ν D χA χJ) {t : ℝ} (ht : 0 ≤ t) {z : BackwardPair}
    (h : PairCurve t z) {N : ℝ} (hN : ∀ s ∈ Icc 0 t, PairSize 2 (z.w s) (z.φ s) N) :
    ‖pairFeature χA χJ z t‖ ^ 2 ≤ (8 + noiseConst ν D * t) * N ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  obtain ⟨m1, m2⟩ := h.initial_memLp ht
  have h1 : ‖initialPart z‖ ^ 2 ≤ 8 * N ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_initialPart ht ht h h]
    refine (integral_initialCov_self_le m1 m2 (K := 2 * N ^ 2) (fun i => integral_sq_le ((hN 0 h0).1 i))
      (integral_sq_le (hN 0 h0).2)).trans (le_of_eq (by ring))
  have h2 := noisePart_norm_sq_le hχ h measurableSet_Ioo Ioo_subset_Icc_self fun s hs => hN s (Ioo_subset_Icc_self hs)
  rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht] at h2
  have h3 : ‖pairFeature χA χJ z t‖ ^ 2 = ‖initialPart z‖ ^ 2 + ‖noisePart χA χJ (Ioo 0 t) z‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (pairFeature χA χJ z t)
  rw [h3]
  linarith

end

end HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux
