-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.FieldFeatures.Differences

@[expose] public section

/-!
# The norms in the variance, bounded by the energy and the dissipation

The energy controls the full norm in `L²(ϖ dx dv)`, because `P` maps `L²(M)` into `L²(ϖ)`. The dissipation
controls `‖Q h‖²` in `V_ϖ`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

theorem norm_map_add_smul_sq_le {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (L : E →L[ℝ] E') (u : E) (q : E') (c : ℝ) :
    ‖L u + c • q‖ ^ 2 ≤ (2 * ‖L‖ ^ 2 + 2 * c ^ 2) * (‖u‖ ^ 2 + ‖q‖ ^ 2) := by
  have h1 : ‖L u + c • q‖ ≤ ‖L‖ * ‖u‖ + |c| * ‖q‖ := by
    refine (norm_add_le _ _).trans (add_le_add (L.le_opNorm u) ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (|c| * ‖q‖) ^ 2 = c ^ 2 * ‖q‖ ^ 2 := by rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg (‖L‖ * ‖u‖ - |c| * ‖q‖), mul_nonneg (sq_nonneg ‖L‖) (sq_nonneg ‖q‖),
    mul_nonneg (sq_nonneg c) (sq_nonneg ‖u‖)]

/-- The class of `h = P h + Q h` in `H_ϖ`. -/
theorem class_varpi {δ : ℝ} (hδ : 0 < δ) {h : Vec3 → Vec3 → ℝ} {u : HW unitMaxwellian} {q : Hvarpi}
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV h p.1 p.2) :
    ((PL niceW_M niceW_h u + (Real.sqrt δ)⁻¹ • q : Hvarpi) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      Function.uncurry h := by
  have hs : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  filter_upwards [ae_of_phW continuous_halfMaxwellian halfMaxwellian_pos
      (Lp.coeFn_add (PL niceW_M niceW_h u) ((Real.sqrt δ)⁻¹ • q)),
    ae_of_phW continuous_halfMaxwellian halfMaxwellian_pos (Lp.coeFn_smul (Real.sqrt δ)⁻¹ q),
    PL_coe_of niceW_M niceW_h hu, hq] with p h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul, inv_mul_cancel_left₀ hs]
  change projInvariants (h p.1) p.2 + (h p.1 p.2 - projInvariants (h p.1) p.2) = h p.1 p.2
  ring

/-- The energy controls the norm in `H_ϖ`. -/
theorem exists_varpi_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : Vec3 → Vec3 → ℝ, Measurable (Function.uncurry h) → adjointEnergy δ h < ⊤ →
      weightedSqNorm halfMaxwellian h ≤ ENNReal.ofReal C * adjointEnergy δ h := by
  have hs := inv_pos.mpr (Real.sqrt_pos.mpr hδ)
  refine ⟨2 * ‖PL niceW_M niceW_h‖ ^ 2 + 2 * ((Real.sqrt δ)⁻¹) ^ 2, by positivity, fun h hm hE => ?_⟩
  obtain ⟨u, q, hu, hq, -⟩ := exists_energy_classes hδ hm hE
  rw [weightedSqNorm_eq continuous_halfMaxwellian halfMaxwellian_pos _ (class_varpi hδ hu hq),
    adjointEnergy_eq hδ u q hu hq, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((norm_map_add_smul_sq_le _ _ _ _).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (c0_norm_le continuous_unitMaxwellian u) 2
  linarith

/-- The squared norm of `Q h` in `V_ϖ`. -/
noncomputable def orthNorm (h : Vec3 → Vec3 → ℝ) : ℝ≥0∞ :=
  weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h)

theorem orthNorm_le {δ : ℝ} (hδ : 0 < δ) (h : Vec3 → Vec3 → ℝ) :
    orthNorm h ≤ ENNReal.ofReal δ⁻¹ * adjointDissipation δ h := by
  have h1 : ENNReal.ofReal δ * orthNorm h ≤ adjointDissipation δ h := le_add_of_nonneg_left zero_le
  have h2 : ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal δ * orthNorm h) = orthNorm h := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le), inv_mul_cancel₀ hδ.ne',
      ENNReal.ofReal_one, one_mul]
  rw [← h2]
  exact mul_le_mul_right h1 _

theorem lintegral_orthNorm_le {t δ : ℝ} (hδ : 0 < δ) (h : ℝ → Vec3 → Vec3 → ℝ) :
    ∫⁻ s in Set.Icc (0 : ℝ) t, orthNorm (h s) ≤
      ENNReal.ofReal δ⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun s => orthNorm_le hδ (h s)

/-- For a function with integrable dissipation, `Q h` is in `V_ϖ` at almost every time. -/
theorem ae_orthNorm_lt_top {t δ : ℝ} (hδ : 0 < δ) {h : ℝ → Vec3 → Vec3 → ℝ} (hm : IsMeasurableOn t h)
    (hD : ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) < ⊤) :
    ∀ᵐ s : ℝ, s ∈ Set.Icc (0 : ℝ) t → orthNorm (h s) < ⊤ := by
  have h1 : AEMeasurable (fun s => orthNorm (h s)) (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
      (measurable_weightedSqNorm continuous_freq_mul_halfMaxwellian (isMeasurableOn_projOrthXV hm).1)
  have h2 : ∫⁻ s in Set.Icc (0 : ℝ) t, orthNorm (h s) ≠ ⊤ :=
    ((lintegral_orthNorm_le hδ h).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)).ne
  exact (ae_restrict_iff' measurableSet_Icc).mp (ae_lt_top' h1 h2)

end HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
