-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.DataRepresentation

@[expose] public section

/-!
# The curve of an energy solution

The classes of `h (t - τ)` form a continuous curve in `H_M^1 × H_ϖ`, and the classes of `Q h (t - τ)` form
square integrable curves in `V_M^1` and `V_ϖ`.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators HardSphereFluctuations.Lemma62.EnergySpaces
open HardSphereFluctuations.Lemma62.SolutionAndVariance

/-! ### Reversal of time -/

theorem reverse_mem {t s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) t) : t - s ∈ Set.Icc (0 : ℝ) t :=
  ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem reverse_mp (t a b : ℝ) :
    MeasurePreserving (fun s : ℝ => t - s) (volume.restrict (Set.Icc a b))
      (volume.restrict (Set.Icc (t - b) (t - a))) := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
    (measurableSet_Icc (a := t - b) (b := t - a))
  rwa [Set.preimage_const_sub_Icc, sub_sub_cancel, sub_sub_cancel] at h

theorem lintegral_flip (t : ℝ) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ s in Set.Icc (0 : ℝ) t, φ (t - s) = ∫⁻ s in Set.Icc (0 : ℝ) t, φ s := by
  have h := (reverse_mp t 0 t).lintegral_comp_emb (MeasurableEquiv.subLeft t).measurableEmbedding φ
  rwa [sub_self, sub_zero] at h

theorem integral_flip (t a b : ℝ) (φ : ℝ → ℝ) :
    ∫ s in Set.Icc (t - b) (t - a), φ s = ∫ r in Set.Icc a b, φ (t - r) :=
  ((reverse_mp t a b).integral_comp (MeasurableEquiv.subLeft t).measurableEmbedding φ).symm

/-! ### Time slices and differences -/

theorem measurable_slice {t : ℝ} {h : ℝ → Vec3 → Vec3 → ℝ} (hh : IsMeasurableOn t h) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) : Measurable (Function.uncurry (h s)) := by
  have h1 : Measurable fun p : Vec3 × Vec3 => ((⟨s, hs⟩ : Set.Icc (0 : ℝ) t), p) :=
    measurable_const.prodMk measurable_id
  exact hh.comp h1

/-- The energy of a difference of two functions in terms of their classes. -/
theorem energy_sub {δ : ℝ} (hδ : 0 < δ) {h k : Vec3 → Vec3 → ℝ} {u w : HM1} {q r : Hvarpi}
    (hu : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hw : (c0 continuous_unitMaxwellian w : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry k)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV h p.1 p.2)
    (hr : (r : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV k p.1 p.2) :
    adjointEnergy δ (fun x v => h x v - k x v) = ENNReal.ofReal (‖u - w‖ ^ 2 + ‖q - r‖ ^ 2) := by
  have hM := continuous_unitMaxwellian
  have hsub : (c0 hM (u - w) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      Function.uncurry fun x v => h x v - k x v := by
    rw [map_sub]
    filter_upwards [coe_sub_ae hM unitMaxwellian_pos (c0 hM u) (c0 hM w), hu, hw] with p h1 h2 h3
    rw [h1, h2, h3]
    rfl
  refine adjointEnergy_eq hδ _ _ hsub ?_
  have e1 := QL_coe_of niceW_M (U := fun x v => h x v - k x v) hsub
  rw [map_sub, map_sub] at e1
  filter_upwards [coe_sub_ae continuous_halfMaxwellian halfMaxwellian_pos q r, hq, hr, e1,
    coe_sub_ae hM unitMaxwellian_pos (QL niceW_M (c0 hM u)) (QL niceW_M (c0 hM w)),
    QL_coe_of niceW_M hu, QL_coe_of niceW_M hw] with p h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, ← mul_sub, ← h6, ← h7, ← h5, h4]

/-! ### Continuity from the squared norms -/

theorem tendsto_of_sq {ι E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {l : Filter ι}
    {u : ι → E} {w : ι → F} {u₀ : E} {w₀ : F}
    (h : Tendsto (fun i => ENNReal.ofReal (‖u i - u₀‖ ^ 2 + ‖w i - w₀‖ ^ 2)) l (𝓝 0)) :
    Tendsto u l (𝓝 u₀) ∧ Tendsto w l (𝓝 w₀) := by
  have h1 : Tendsto (fun i => ‖u i - u₀‖ ^ 2 + ‖w i - w₀‖ ^ 2) l (𝓝 0) := by
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h2
    exact h2.congr fun i => ENNReal.toReal_ofReal (by positivity)
  have key : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ^ 2 ≤ ‖u i - u₀‖ ^ 2 + ‖w i - w₀‖ ^ 2) →
      Tendsto x l (𝓝 0) := fun x h0 hx => by
    have h3 : Tendsto (fun i => x i ^ 2) l (𝓝 0) := squeeze_zero (fun i => sq_nonneg _) hx h1
    have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
    rw [Real.sqrt_zero] at h4
    exact h4.congr fun i => Real.sqrt_sq (h0 i)
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (key _ (fun i => norm_nonneg _) fun i =>
      le_add_of_nonneg_right (sq_nonneg _)),
    tendsto_iff_norm_sub_tendsto_zero.mpr (key _ (fun i => norm_nonneg _) fun i =>
      le_add_of_nonneg_left (sq_nonneg _))⟩

section curve
variable {κ t δ : ℝ} {F R h : ℝ → Vec3 → Vec3 → ℝ} {f : Vec3 → Vec3 → ℝ}

theorem exists_classes (hδ : 0 < δ) (hh : IsEnergySolution κ t δ F f R h) :
    ∃ (hM : ℝ → HM1) (hq : ℝ → Hvarpi), ∀ τ ∈ Set.Icc (0 : ℝ) t,
      (c0 continuous_unitMaxwellian (hM τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (h (t - τ)) ∧
      (hq τ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV (h (t - τ)) p.1 p.2 := by
  have key : ∀ τ : ℝ, ∃ (u : HM1) (q : Hvarpi), τ ∈ Set.Icc (0 : ℝ) t →
      (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (h (t - τ)) ∧
      (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV (h (t - τ)) p.1 p.2 := by
    intro τ
    by_cases hτ : τ ∈ Set.Icc (0 : ℝ) t
    · obtain ⟨u, q, h1, h2, -⟩ := exists_energy_classes hδ
        (measurable_slice hh.measurable (reverse_mem hτ)) (hh.energy_lt_top _ (reverse_mem hτ))
      exact ⟨u, q, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, fun hn => absurd hn hτ⟩
  choose hM hq H using key
  exact ⟨hM, hq, H⟩

theorem classes_continuous (hδ : 0 < δ) (hh : IsEnergySolution κ t δ F f R h) {hM : ℝ → HM1}
    {hq : ℝ → Hvarpi} (H : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      (c0 continuous_unitMaxwellian (hM τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (h (t - τ)) ∧
      (hq τ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV (h (t - τ)) p.1 p.2) :
    ContinuousOn hM (Set.Icc (0 : ℝ) t) ∧ ContinuousOn hq (Set.Icc (0 : ℝ) t) := by
  have key : ∀ τ₀ ∈ Set.Icc (0 : ℝ) t, Tendsto hM (𝓝[Set.Icc (0 : ℝ) t] τ₀) (𝓝 (hM τ₀)) ∧
      Tendsto hq (𝓝[Set.Icc (0 : ℝ) t] τ₀) (𝓝 (hq τ₀)) := by
    intro τ₀ hτ₀
    have hr : Tendsto (fun s : ℝ => t - s) (𝓝[Set.Icc (0 : ℝ) t] τ₀)
        (𝓝[Set.Icc (0 : ℝ) t] (t - τ₀)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_const.sub continuous_id).tendsto τ₀).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact reverse_mem hs
    refine tendsto_of_sq (((hh.continuous _ (reverse_mem hτ₀)).comp hr).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact energy_sub hδ (H s hs).1 (H τ₀ hτ₀).1 (H s hs).2 (H τ₀ hτ₀).2
  exact ⟨fun τ₀ h0 => (key τ₀ h0).1, fun τ₀ h0 => (key τ₀ h0).2⟩

theorem exists_dissM (hh : IsEnergySolution κ t δ F f R h) :
    ∃ dM : ℝ → VM1, MemLp dM 2 (timeVol t) ∧ ∀ᵐ τ ∂(timeVol t),
      (c0 continuous_freq_mul_unitMaxwellian (dM τ) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
        fun p => projOrthXV (h (t - τ)) p.1 p.2 := by
  have hm := (isMeasurableOn_projOrthXV (isMeasurableOn_reverse hh.measurable)).1
  have hfin : ∫⁻ s in Set.Icc (0 : ℝ) t,
      weightedH1SqNorm (fun v => collisionFreq v * unitMaxwellian v) (projOrthXV (h (t - s))) < ⊤ := by
    rw [lintegral_flip t fun s =>
      weightedH1SqNorm (fun v => collisionFreq v * unitMaxwellian v) (projOrthXV (h s))]
    exact (lintegral_mono fun s => le_self_add).trans_lt hh.dissipation_lt_top
  obtain ⟨ρ, hρ⟩ := exists_lp_hw1_of_finite continuous_freq_mul_unitMaxwellian freqM_pos hm hfin
  exact ⟨ρ, Lp.memLp ρ, hρ⟩

theorem exists_dissq (hδ : 0 < δ) (hh : IsEnergySolution κ t δ F f R h) :
    ∃ dq : ℝ → Vvarpi, MemLp dq 2 (timeVol t) ∧ ∀ᵐ τ ∂(timeVol t),
      (dq τ : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV (h (t - τ)) p.1 p.2 := by
  have hm := (isMeasurableOn_projOrthXV (isMeasurableOn_reverse hh.measurable)).1
  have hm' : IsMeasurableOn t fun τ x v => Real.sqrt δ * projOrthXV (h (t - τ)) x v :=
    Measurable.const_mul hm _
  have hfin : ∫⁻ s in Set.Icc (0 : ℝ) t, weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v)
      (fun x v => Real.sqrt δ * projOrthXV (h (t - s)) x v) < ⊤ := by
    rw [lintegral_flip t fun s => weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v)
      fun x v => Real.sqrt δ * projOrthXV (h s) x v]
    refine (lintegral_mono fun s => ?_).trans_lt hh.dissipation_lt_top
    rw [weightedSqNorm_const_mul, Real.sq_sqrt hδ.le]
    exact le_add_self
  obtain ⟨ρ, hρ⟩ := exists_lp_hw_of_finite continuous_freq_mul_halfMaxwellian freqh_pos hm' hfin
  exact ⟨ρ, Lp.memLp ρ, hρ⟩

end curve

end HardSphereFluctuations.Lemma62.FunctionSolutions.WeakToFormAux
