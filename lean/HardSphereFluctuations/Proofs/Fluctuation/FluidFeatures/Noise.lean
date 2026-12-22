-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.FluidFeatures.Velocity

@[expose] public section

/-!
# The noise part of a feature as a sum of products

The noise integrand is a finite sum of products of a gradient, a function of `(r, x)`, and a fixed function of
`(v, v_*, ω)`. Both are square integrable, and the inner product of two noise integrands is the integral over `(r, x)`
of the bracket of (6.18).
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set

section

variable {ν D : ℝ} {χA : Fin 3 → Fin 3 → Vec3 → ℝ} {χJ : Fin 3 → Vec3 → ℝ}

/-! ### The noise integrand -/

/-- Square integrable gradients on the times in `J`. -/
structure L2Fields (J : Set ℝ) (G : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ) (ψ : ℝ → Vec3 → Vec3) : Prop where
  matrix : ∀ i j, MemLp (fun y : ℝ × Vec3 => G y.1 y.2 i j) 2 (stVol J)
  vector : ∀ i, MemLp (fun y : ℝ × Vec3 => ψ y.1 y.2 i) 2 (stVol J)

/-- `𝟏_J(r) √(B M M_* / 2) Δχ` for the corrector `χ` of the gradients `G`, `ψ`. -/
noncomputable def fieldNoise (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) (J : Set ℝ)
    (G : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ) (ψ : ℝ → Vec3 → Vec3) (q : ℝ × ((Vec3 × Vec3) × (Vec3 × UnitSphere3))) : ℝ :=
  J.indicator (fun r => velDiff (correctorVel χA χJ (G r q.2.1.1) (ψ r q.2.1.1)) (q.2.1.2, q.2.2)) q.1

/-- The coordinates `((r, x), (v, v_*, ω))`. -/
def splitE : ℝ × ((Vec3 × Vec3) × (Vec3 × UnitSphere3)) ≃ᵐ (ℝ × Vec3) × (Vec3 × (Vec3 × UnitSphere3)) :=
  ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc).trans MeasurableEquiv.prodAssoc.symm

lemma splitE_mp : MeasurePreserving splitE noiseVol
    (((volume : Measure ℝ).prod (volume : Measure Vec3)).prod velVol) := by
  have h1 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_prodAssoc (volume : Measure Vec3) (volume : Measure Vec3)
      ((volume : Measure Vec3).prod sphereMeasure3))
  have h2 := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure Vec3) velVol).symm
  exact h2.comp h1

/-- The noise integrand in the coordinates `((r, x), (v, v_*, ω))`. -/
noncomputable def splitNoise (χA : Fin 3 → Fin 3 → Vec3 → ℝ) (χJ : Fin 3 → Vec3 → ℝ) (J : Set ℝ)
    (G : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ) (ψ : ℝ → Vec3 → Vec3) (z : (ℝ × Vec3) × (Vec3 × (Vec3 × UnitSphere3))) : ℝ :=
  J.indicator (fun r => velDiff (correctorVel χA χJ (G r z.1.2) (ψ r z.1.2)) z.2) z.1.1

lemma splitE_apply (q : ℝ × ((Vec3 × Vec3) × (Vec3 × UnitSphere3))) :
    splitE q = ((q.1, q.2.1.1), (q.2.1.2, q.2.2)) := rfl

lemma fieldNoise_eq_comp (J : Set ℝ) (G : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ) (ψ : ℝ → Vec3 → Vec3) :
    fieldNoise χA χJ J G ψ = splitNoise χA χJ J G ψ ∘ splitE := by
  funext q
  rw [Function.comp_apply, splitE_apply, fieldNoise, splitNoise]

lemma splitNoise_eq_sum (J : Set ℝ) (G : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ) (ψ : ℝ → Vec3 → Vec3)
    (z : (ℝ × Vec3) × (Vec3 × (Vec3 × UnitSphere3))) : splitNoise χA χJ J G ψ z =
      ∑ i : Fin 3, ∑ j : Fin 3, (J ×ˢ univ).indicator (fun y : ℝ × Vec3 => G y.1 y.2 i j) z.1 *
          velDiff (relA χA i j) z.2 +
        ∑ i : Fin 3, (J ×ˢ univ).indicator (fun y : ℝ × Vec3 => ψ y.1 y.2 i) z.1 * velDiff (relJ χJ i) z.2 := by
  unfold splitNoise
  by_cases h : z.1.1 ∈ J
  · have h' : z.1 ∈ J ×ˢ (univ : Set Vec3) := ⟨h, mem_univ _⟩
    simp only [indicator_of_mem h, indicator_of_mem h', velDiff_correctorVel]
  · have h' : z.1 ∉ J ×ˢ (univ : Set Vec3) := fun h' => h h'.1
    simp only [indicator_of_notMem h, indicator_of_notMem h', zero_mul, Finset.sum_const_zero, add_zero]

lemma splitNoise_memLp (hχ : IsWeightedCorrector ν D χA χJ) {J : Set ℝ} (hJ : MeasurableSet J)
    {G : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ} {ψ : ℝ → Vec3 → Vec3} (h : L2Fields J G ψ) :
    MemLp (splitNoise χA χJ J G ψ) 2 (((volume : Measure ℝ).prod (volume : Measure Vec3)).prod velVol) := by
  have hs : MeasurableSet (J ×ˢ (univ : Set Vec3)) := hJ.prod MeasurableSet.univ
  have hind : ∀ {f : ℝ × Vec3 → ℝ}, MemLp f 2 (stVol J) →
      MemLp ((J ×ˢ univ).indicator f) 2 ((volume : Measure ℝ).prod (volume : Measure Vec3)) := fun hf => by
    rw [stVol_eq] at hf
    exact (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hf
  rw [show splitNoise χA χJ J G ψ = _ from funext (splitNoise_eq_sum J G ψ)]
  exact (memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
    memLp_mul_prod (hind (h.matrix i j)) (velDiff_relA_memLp hχ i j)).add
      (memLp_finsetSum _ fun i _ => memLp_mul_prod (hind (h.vector i)) (velDiff_relJ_memLp hχ i))

lemma fieldNoise_memLp (hχ : IsWeightedCorrector ν D χA χJ) {J : Set ℝ} (hJ : MeasurableSet J)
    {G : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ} {ψ : ℝ → Vec3 → Vec3} (h : L2Fields J G ψ) :
    MemLp (fieldNoise χA χJ J G ψ) 2 noiseVol := by
  rw [fieldNoise_eq_comp]
  exact (splitNoise_memLp hχ hJ h).comp_measurePreserving splitE_mp

lemma integral_fieldNoise_mul (hχ : IsWeightedCorrector ν D χA χJ) {J J' : Set ℝ} (hJ : MeasurableSet J)
    (hJ' : MeasurableSet J') {G G' : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ} {ψ ψ' : ℝ → Vec3 → Vec3} (h : L2Fields J G ψ)
    (h' : L2Fields J' G' ψ') :
    ∫ q, fieldNoise χA χJ J G ψ q * fieldNoise χA χJ J' G' ψ' q ∂noiseVol =
      ∫ y, noiseForm ν D (G y.1 y.2) (ψ y.1 y.2) (G' y.1 y.2) (ψ' y.1 y.2) ∂(stVol (J ∩ J')) := by
  have hI : Integrable (fun z => splitNoise χA χJ J G ψ z * splitNoise χA χJ J' G' ψ' z)
      (((volume : Measure ℝ).prod (volume : Measure Vec3)).prod velVol) :=
    (splitNoise_memLp hχ hJ h).integrable_mul (splitNoise_memLp hχ hJ' h')
  have e1 : ∫ q, fieldNoise χA χJ J G ψ q * fieldNoise χA χJ J' G' ψ' q ∂noiseVol =
      ∫ z, splitNoise χA χJ J G ψ z * splitNoise χA χJ J' G' ψ' z
        ∂(((volume : Measure ℝ).prod (volume : Measure Vec3)).prod velVol) := by
    rw [fieldNoise_eq_comp, fieldNoise_eq_comp]
    exact splitE_mp.integral_comp' (g := fun z => splitNoise χA χJ J G ψ z * splitNoise χA χJ J' G' ψ' z)
  rw [e1, integral_prod _ hI, stVol_eq, ← integral_indicator ((hJ.inter hJ').prod MeasurableSet.univ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change ∫ p, splitNoise χA χJ J G ψ (y, p) * splitNoise χA χJ J' G' ψ' (y, p) ∂velVol = _
  unfold splitNoise
  by_cases hy : y.1 ∈ J ∩ J'
  · rw [indicator_of_mem (show y ∈ (J ∩ J') ×ˢ (univ : Set Vec3) from ⟨hy, mem_univ _⟩)]
    simp only [indicator_of_mem hy.1, indicator_of_mem hy.2]
    exact integral_velDiff_mul hχ _ _ _ _
  · rw [indicator_of_notMem (show y ∉ (J ∩ J') ×ˢ (univ : Set Vec3) from fun h => hy h.1)]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)).trans (integral_zero _ _)
    change J.indicator _ y.1 * J'.indicator _ y.1 = 0
    by_cases h1 : y.1 ∈ J
    · rw [indicator_of_notMem (fun h2 => hy ⟨h1, h2⟩ : y.1 ∉ J'), mul_zero]
    · rw [indicator_of_notMem h1, zero_mul]

lemma fieldNoise_comb (J : Set ℝ) (G G' : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ) (ψ ψ' : ℝ → Vec3 → Vec3) (a b : ℝ) :
    fieldNoise χA χJ J (fun r x i j => a * G r x i j + b * G' r x i j) (fun r x i => a * ψ r x i + b * ψ' r x i) =
      fun q => a * fieldNoise χA χJ J G ψ q + b * fieldNoise χA χJ J G' ψ' q := by
  funext q
  unfold fieldNoise
  by_cases h : q.1 ∈ J
  · simp only [indicator_of_mem h, velDiff_correctorVel, Fin.sum_univ_three]
    ring
  · simp only [indicator_of_notMem h, mul_zero, add_zero]

lemma fieldNoise_congr {J : Set ℝ} {G G' : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ} {ψ ψ' : ℝ → Vec3 → Vec3}
    (hG : ∀ r ∈ J, G r = G' r) (hψ : ∀ r ∈ J, ψ r = ψ' r) : fieldNoise χA χJ J G ψ = fieldNoise χA χJ J G' ψ' := by
  funext q
  unfold fieldNoise
  by_cases h : q.1 ∈ J
  · rw [indicator_of_mem h, indicator_of_mem h, hG _ h, hψ _ h]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

lemma fieldNoise_union {J J' : Set ℝ} (hd : Disjoint J J') (G : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ) (ψ : ℝ → Vec3 → Vec3) :
    fieldNoise χA χJ (J ∪ J') G ψ = fun q => 1 * fieldNoise χA χJ J G ψ q + 1 * fieldNoise χA χJ J' G ψ q := by
  funext q
  unfold fieldNoise
  rw [indicator_union_of_disjoint hd, one_mul, one_mul]

lemma L2Fields.mono {J J' : Set ℝ} (hJ : J' ⊆ J) {G : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ} {ψ : ℝ → Vec3 → Vec3}
    (h : L2Fields J G ψ) : L2Fields J' G ψ := by
  have hle : stVol J' ≤ stVol J := by
    rw [stVol_eq, stVol_eq]; exact Measure.restrict_mono_set _ (prod_mono hJ subset_rfl)
  exact ⟨fun i j => (h.matrix i j).mono_measure hle, fun i => (h.vector i).mono_measure hle⟩

lemma L2Fields.integrable_noiseForm {J : Set ℝ} {G G' : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ} {ψ ψ' : ℝ → Vec3 → Vec3}
    (h : L2Fields J G ψ) (h' : L2Fields J G' ψ') (ν D : ℝ) :
    Integrable (fun y : ℝ × Vec3 => noiseForm ν D (G y.1 y.2) (ψ y.1 y.2) (G' y.1 y.2) (ψ' y.1 y.2)) (stVol J) := by
  unfold noiseForm
  refine Integrable.add ?_ ?_
  · refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => ?_
    refine (((h.matrix i j).integrable_mul (h'.matrix k l)).const_mul (2 * ν * isotropicRank4 i j k l)).congr
      (Filter.Eventually.of_forall fun y => ?_)
    change 2 * ν * isotropicRank4 i j k l * (G y.1 y.2 i j * G' y.1 y.2 k l) = _
    ring
  · refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    refine (((h.vector i).integrable_mul (h'.vector j)).const_mul
      (2 * D / thermalHeatCapacity * kroneckerDelta i j)).congr (Filter.Eventually.of_forall fun y => ?_)
    change 2 * D / thermalHeatCapacity * kroneckerDelta i j * (ψ y.1 y.2 i * ψ' y.1 y.2 j) = _
    ring

/-- The square of the norm of the noise from bounds of the gradients. -/
lemma integral_noiseForm_self_le {J : Set ℝ} {G : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ} {ψ : ℝ → Vec3 → Vec3}
    (h : L2Fields J G ψ) (ν D : ℝ) {K : ℝ} (hG : ∀ i j, ∫ y : ℝ × Vec3, G y.1 y.2 i j ^ 2 ∂(stVol J) ≤ K)
    (hψ : ∀ i, ∫ y : ℝ × Vec3, ψ y.1 y.2 i ^ 2 ∂(stVol J) ≤ K) :
    ∫ y : ℝ × Vec3, noiseForm ν D (G y.1 y.2) (ψ y.1 y.2) (G y.1 y.2) (ψ y.1 y.2) ∂(stVol J) ≤
      (4 * |ν| + 2 * |D|) * (12 * K) := by
  have i1 : Integrable (fun y : ℝ × Vec3 => ∑ i : Fin 3, ∑ j : Fin 3, G y.1 y.2 i j ^ 2) (stVol J) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h.matrix i j).integrable_sq
  have i2 : Integrable (fun y : ℝ × Vec3 => ∑ i : Fin 3, ψ y.1 y.2 i ^ 2) (stVol J) :=
    integrable_finsetSum _ fun i _ => (h.vector i).integrable_sq
  refine (integral_mono (h.integrable_noiseForm h ν D) ((i1.add i2).const_mul (4 * |ν| + 2 * |D|))
    fun y => noiseForm_self_le ν D _ _).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e : ∫ y, ((fun y : ℝ × Vec3 => ∑ i : Fin 3, ∑ j : Fin 3, G y.1 y.2 i j ^ 2) +
      fun y : ℝ × Vec3 => ∑ i : Fin 3, ψ y.1 y.2 i ^ 2) y ∂(stVol J) = _ := integral_add i1 i2
  rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h.matrix i j).integrable_sq,
    integral_finsetSum _ fun i _ => (h.vector i).integrable_sq]
  have h1 : ∀ i : Fin 3, ∫ y : ℝ × Vec3, ∑ j : Fin 3, G y.1 y.2 i j ^ 2 ∂(stVol J) ≤ 3 * K := fun i => by
    rw [integral_finsetSum _ fun j _ => (h.matrix i j).integrable_sq, Fin.sum_univ_three]
    linarith [hG i 0, hG i 1, hG i 2]
  simp only [Fin.sum_univ_three (M := ℝ)] at h1 ⊢
  linarith [h1 0, h1 1, h1 2, hψ 0, hψ 1, hψ 2]

end

end HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux
