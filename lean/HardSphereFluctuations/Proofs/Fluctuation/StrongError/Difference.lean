-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.FieldFeatures.WeakDifference
public import HardSphereFluctuations.Lemma62.WeakToForm.Source
public import HardSphereFluctuations.Lemma62.DataRepresentation

@[expose] public section

/-!
# Differences of energy solutions with sources

A source of finite cost is a square integrable curve in `L²(M / λ dx dv)`. So its pairing with a test function is
integrable in time, and the weak equations of two energy solutions can be subtracted.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.StrongErrorAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.FunctionSolutions
open HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
open HardSphereFluctuations.Lemma62.FunctionSolutions.DataRepresentationAux
open HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormAux (D0 V0 pair0 pair0_eq divM_pos toDual1
  memLp_add_smul source_rep)

/-! ### The source as a curve -/

/-- A source of finite cost is a square integrable curve in `L²(M / λ dx dv)`. -/
theorem exists_sourceCurve {κ t : ℝ} (hκ : 0 < κ) {R : ℝ → Vec3 → Vec3 → ℝ} (hm : IsMeasurableOn t R)
    (hfin : adjointSourceCost κ t R < ⊤) :
    ∃ S : ℝ → D0, MemLp S 2 (timeVol t) ∧
      ∀ᵐ s ∂(timeVol t), (S s : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (R s) := by
  have hP : (∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm unitMaxwellian (projInvariantsXV (R s))) < ⊤ :=
    (le_add_of_nonneg_right zero_le).trans_lt hfin
  have hQ := (lintegral_parts_lt_top hκ hm hfin).1
  obtain ⟨a, ha⟩ := exists_lp_hw1_of_finite continuous_unitMaxwellian unitMaxwellian_pos
    (isMeasurableOn_projOrthXV hm).2 hP
  obtain ⟨b, hb, -⟩ := exists_curve_hw1 continuous_unitMaxwellian_div_freq divM_pos κ
    (isMeasurableOn_projOrthXV hm).1 hQ
  refine ⟨fun s => c0 continuous_unitMaxwellian_div_freq
    (toDual1 ((a : ℝ → HM1) s) + κ⁻¹ • (b : ℝ → VMDual1) s), ?_, ?_⟩
  · exact (c0 continuous_unitMaxwellian_div_freq).comp_memLp'
      (memLp_add_smul (E := HM1) (D := VMDual1) toDual1 (Lp.memLp a) (Lp.memLp b) κ⁻¹)
  · filter_upwards [ha, hb] with s h1 h2
    exact source_rep hκ _ _ h1 h2

/-- The pairing of a source with a test function. -/
noncomputable def sourceRate (R : ℝ → Vec3 → Vec3 → ℝ) (φ : Vec3 → Vec3 → ℝ) (s : ℝ) : ℝ :=
  ∫ p : Vec3 × Vec3, R s p.1 p.2 * φ p.1 p.2 ∂phaseVol

/-- The pairing with a test function is the pairing of the class with `φ / M`. -/
theorem source_pairing {ξ : D0} {w : V0} {R φ : Vec3 → Vec3 → ℝ}
    (hξ : (ξ : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry R)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => φ p.1 p.2 / unitMaxwellian p.2) :
    ∫ p : Vec3 × Vec3, R p.1 p.2 * φ p.1 p.2 ∂phaseVol = pair0 ξ w := by
  rw [pair0_eq]
  refine integral_congr_ae ?_
  filter_upwards [hξ, hw] with p h1 h2
  have h3 : (ξ : Vec3 × Vec3 → ℝ) p = R p.1 p.2 := h1
  have h4 := (unitMaxwellian_pos p.2).ne'
  rw [h3, h2]
  field_simp

section source

variable {κ t : ℝ} {R R₁ R₂ : ℝ → Vec3 → Vec3 → ℝ} {φ : Vec3 → Vec3 → ℝ}

theorem integrableOn_sourceRate (hκ : 0 < κ) (hm : IsMeasurableOn t R) (hfin : adjointSourceCost κ t R < ⊤)
    (hφ : IsTestFunction φ) : IntegrableOn (sourceRate R φ) (Set.Icc (0 : ℝ) t) := by
  obtain ⟨w, hw⟩ := exists_quotient_class continuous_freq_mul_unitMaxwellian freqM_pos hφ.1.continuous hφ.2
  obtain ⟨S, hS, hr⟩ := exists_sourceCurve hκ hm hfin
  have h1 : MemLp (fun s => pair0 (S s) w) 2 (timeVol t) :=
    ((ContinuousLinearMap.flip pair0) w).comp_memLp' hS
  exact (h1.integrable one_le_two).congr (hr.mono fun s hs => (source_pairing hs hw).symm)

theorem sourceRate_sub_ae (hκ : 0 < κ) (hm₁ : IsMeasurableOn t R₁) (hm₂ : IsMeasurableOn t R₂)
    (h₁ : adjointSourceCost κ t R₁ < ⊤) (h₂ : adjointSourceCost κ t R₂ < ⊤) (hφ : IsTestFunction φ) :
    ∀ᵐ s ∂(timeVol t), sourceRate (fun s x v => R₁ s x v - R₂ s x v) φ s =
      sourceRate R₁ φ s - sourceRate R₂ φ s := by
  obtain ⟨w, hw⟩ := exists_quotient_class continuous_freq_mul_unitMaxwellian freqM_pos hφ.1.continuous hφ.2
  obtain ⟨S₁, -, r₁⟩ := exists_sourceCurve hκ hm₁ h₁
  obtain ⟨S₂, -, r₂⟩ := exists_sourceCurve hκ hm₂ h₂
  filter_upwards [r₁, r₂] with s a₁ a₂
  have a₃ := class_sub continuous_unitMaxwellian_div_freq divM_pos a₁ a₂
  have e₁ := source_pairing a₁ hw
  have e₂ := source_pairing a₂ hw
  have e₃ := source_pairing a₃ hw
  unfold sourceRate
  rw [e₁, e₂, e₃, map_sub]
  rfl

end source

/-! ### The weak equation -/

section weak

variable {T G C_F κ t δ : ℝ} {F g : ℝ → Vec3 → Vec3 → ℝ} {f f' φ : Vec3 → Vec3 → ℝ}
  {R R' h k : ℝ → Vec3 → Vec3 → ℝ}

theorem weak_eq (hh : IsEnergySolution κ t δ F f R h) (hφ : IsTestFunction φ) {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁)
    (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ t) :
    (∫ p : Vec3 × Vec3, h s₂ p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
        ∫ p : Vec3 × Vec3, h s₁ p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      ∫ s in Set.Icc s₁ s₂, (weakRate κ F h φ s - sourceRate R φ s) :=
  hh.weak φ hφ s₁ s₂ h1 h12 h2

theorem weak_sub_source (hκ : 0 < κ) (hδ : 0 < δ) (ht : 0 < t) (htT : t ≤ T)
    (hBG : Assembly.IsTheorem41Background T G C_F κ F g) (hm : IsMeasurableOn t R)
    (hm' : IsMeasurableOn t R') (hR : adjointSourceCost κ t R < ⊤) (hR' : adjointSourceCost κ t R' < ⊤)
    (hh : IsEnergySolution κ t δ F f R h) (hk : IsEnergySolution κ t δ F f' R' k) (hφ : IsTestFunction φ)
    {s₁ s₂ : ℝ} (h1 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h2 : s₂ ≤ t) :
    (∫ p : Vec3 × Vec3, (h s₂ p.1 p.2 - k s₂ p.1 p.2) * φ p.1 p.2 ∂phaseVol) -
        ∫ p : Vec3 × Vec3, (h s₁ p.1 p.2 - k s₁ p.1 p.2) * φ p.1 p.2 ∂phaseVol =
      ∫ s in Set.Icc s₁ s₂, (weakRate κ F (fun s x v => h s x v - k s x v) φ s -
        sourceRate (fun s x v => R s x v - R' s x v) φ s) := by
  obtain ⟨u, d, q, hc⟩ := exists_forwardClasses ht hδ hh
  obtain ⟨u', d', q', hc'⟩ := exists_forwardClasses ht hδ hk
  have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc (0 : ℝ) t := Set.Icc_subset_Icc h1 h2
  have e : ∫ s in Set.Icc s₁ s₂, (weakRate κ F (fun s x v => h s x v - k s x v) φ s -
        sourceRate (fun s x v => R s x v - R' s x v) φ s) =
      ∫ s in Set.Icc s₁ s₂, ((weakRate κ F h φ s - sourceRate R φ s) -
        (weakRate κ F k φ s - sourceRate R' φ s)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (weakRate_sub_ae hBG htT hc hc' hφ),
      ae_restrict_of_ae_restrict_of_subset hsub (sourceRate_sub_ae hκ hm hm' hR hR' hφ)] with s e1 e2
    rw [e1, e2]
    ring
  have i1 := ((integrableOn_weakRate hBG htT hh.measurable hc hφ).sub
    (integrableOn_sourceRate hκ hm hR hφ)).mono_set hsub
  have i2 := ((integrableOn_weakRate hBG htT hk.measurable hc' hφ).sub
    (integrableOn_sourceRate hκ hm' hR' hφ)).mono_set hsub
  have e' := integral_sub i1 i2
  simp only [Pi.sub_apply] at e'
  rw [e, e', ← weak_eq hh hφ h1 h12 h2, ← weak_eq hk hφ h1 h12 h2,
    pairing_sub hc hc' hφ ⟨h1.trans h12, h2⟩, pairing_sub hc hc' hφ ⟨h1, h12.trans h2⟩]
  ring

/-- The energy of increments of a difference tends to zero. -/
theorem tendsto_energy_sub_source (hδ : 0 < δ) (hh : IsEnergySolution κ t δ F f R h)
    (hk : IsEnergySolution κ t δ F f' R' k) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) t) :
    Tendsto (fun s => adjointEnergy δ fun x v => (h s x v - k s x v) - (h s₀ x v - k s₀ x v))
      (𝓝[Set.Icc (0 : ℝ) t] s₀) (𝓝 0) := by
  have h1 := hh.continuous s₀ hs₀
  have h2 := hk.continuous s₀ hs₀
  have h3 : Tendsto (fun s => 2 * adjointEnergy δ (fun x v => h s x v - h s₀ x v) +
      2 * adjointEnergy δ (fun x v => k s x v - k s₀ x v)) (𝓝[Set.Icc (0 : ℝ) t] s₀) (𝓝 0) := by
    have h4 := (ENNReal.Tendsto.const_mul (a := 2) h1 (Or.inr ENNReal.ofNat_ne_top)).add
      (ENNReal.Tendsto.const_mul (a := 2) h2 (Or.inr ENNReal.ofNat_ne_top))
    simpa using h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin, h1.eventually_lt_const ENNReal.zero_lt_top,
    h2.eventually_lt_const ENNReal.zero_lt_top] with s hs l1 l2
  have e : (fun x v => (h s x v - k s x v) - (h s₀ x v - k s₀ x v)) =
      fun x v => (h s x v - h s₀ x v) - (k s x v - k s₀ x v) := by funext x v; ring
  rw [e]
  exact energy_sub_le hδ ((measurable_slice hh.measurable hs).sub (measurable_slice hh.measurable hs₀))
    ((measurable_slice hk.measurable hs).sub (measurable_slice hk.measurable hs₀)) l1 l2

theorem dissipation_sub_lt_top (hδ : 0 < δ) (hh : IsEnergySolution κ t δ F f R h)
    (hk : IsEnergySolution κ t δ F f' R' k) :
    ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (fun x v => h s x v - k s x v) < ⊤ := by
  rcases le_or_gt t 0 with h0 | h0
  · have hz : (volume : Measure ℝ) (Set.Icc (0 : ℝ) t) = 0 := by
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero.mpr h0]
    rw [Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]
    exact ENNReal.zero_lt_top
  · obtain ⟨u, d, q, hc⟩ := exists_forwardClasses h0 hδ hh
    obtain ⟨u', d', q', hc'⟩ := exists_forwardClasses h0 hδ hk
    exact lintegral_dissipation_sub_lt_top hδ hc hc'

/-- The difference of two energy solutions is the energy solution of the differences of the data. -/
theorem energySolution_sub (hκ : 0 < κ) (hδ : 0 < δ) (htT : t ≤ T)
    (hBG : Assembly.IsTheorem41Background T G C_F κ F g) (hm : IsMeasurableOn t R)
    (hm' : IsMeasurableOn t R') (hR : adjointSourceCost κ t R < ⊤) (hR' : adjointSourceCost κ t R' < ⊤)
    (hh : IsEnergySolution κ t δ F f R h) (hk : IsEnergySolution κ t δ F f' R' k) :
    IsEnergySolution κ t δ F (fun x v => f x v - f' x v) (fun s x v => R s x v - R' s x v)
      fun s x v => h s x v - k s x v where
  measurable := isMeasurableOn_sub hh.measurable hk.measurable
  energy_lt_top s hs := by
    refine (energy_sub_le hδ (measurable_slice hh.measurable hs) (measurable_slice hk.measurable hs)
      (hh.energy_lt_top s hs) (hk.energy_lt_top s hs)).trans_lt ?_
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hh.energy_lt_top s hs),
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hk.energy_lt_top s hs)⟩
  continuous s₀ hs₀ := tendsto_energy_sub_source hδ hh hk hs₀
  dissipation_lt_top := dissipation_sub_lt_top hδ hh hk
  terminal := by
    filter_upwards [hh.terminal, hk.terminal] with p h1 h2
    exact congrArg₂ (· - ·) h1 h2
  weak φ hφ s₁ s₂ h1 h12 h2 := by
    rcases le_or_gt t 0 with h0 | h0
    · obtain rfl : s₂ = s₁ := le_antisymm ((h2.trans h0).trans h1) h12
      simp
    · exact weak_sub_source hκ hδ h0 htT hBG hm hm' hR hR' hh hk hφ h1 h12 h2

end weak

end HardSphereFluctuations.Proofs.Fluctuation.StrongErrorAux
