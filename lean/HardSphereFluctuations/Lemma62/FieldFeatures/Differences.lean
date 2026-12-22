-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.WeakToForm

@[expose] public section

/-!
# Differences of energy solutions: energy and dissipation

The energy and the dissipation are squared norms of classes that depend linearly on the function. So both
are finite for the difference of two functions with finite values.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Spaces
open HardSphereFluctuations.Lemma62.Operators

/-! ### General facts -/

theorem sq_norm_sub_le {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  have h1 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem ofReal_sq_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (a b : E)
    (c d : F) : ENNReal.ofReal (‖a - b‖ ^ 2 + ‖c - d‖ ^ 2) ≤
      2 * ENNReal.ofReal (‖a‖ ^ 2 + ‖c‖ ^ 2) + 2 * ENNReal.ofReal (‖b‖ ^ 2 + ‖d‖ ^ 2) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [sq_norm_sub_le a b, sq_norm_sub_le c d]

theorem lintegral_sub_sq_lt_top {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure ℝ} {a a' : ℝ → E} {b b' : ℝ → F} (ha : MemLp a 2 μ) (ha' : MemLp a' 2 μ)
    (hb : MemLp b 2 μ) (hb' : MemLp b' 2 μ) :
    ∫⁻ r, ENNReal.ofReal (‖a r - a' r‖ ^ 2 + ‖b r - b' r‖ ^ 2) ∂μ < ⊤ :=
  ((ha.sub ha').norm.integrable_sq.add (hb.sub hb').norm.integrable_sq).lintegral_lt_top

theorem measurePreserving_reflect (t : ℝ) :
    MeasurePreserving (fun s : ℝ => t - s) (timeVol t) (timeVol t) := by
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := t))
  rwa [Set.preimage_const_sub_Icc, sub_self, sub_zero] at h

theorem ae_reflect {t : ℝ} {P : ℝ → Prop} (h : ∀ᵐ τ ∂(timeVol t), P τ) :
    ∀ᵐ s ∂(timeVol t), P (t - s) :=
  (measurePreserving_reflect t).quasiMeasurePreserving.ae h

theorem memLp_reflect {E : Type*} [NormedAddCommGroup E] {t : ℝ} {a : ℝ → E}
    (ha : MemLp a 2 (timeVol t)) : MemLp (fun s => a (t - s)) 2 (timeVol t) :=
  ha.comp_measurePreserving (measurePreserving_reflect t)

theorem measurable_slice {t : ℝ} {h : ℝ → Vec3 → Vec3 → ℝ} (hm : IsMeasurableOn t h) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) : Measurable (Function.uncurry (h s)) :=
  Measurable.comp (g := fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) hm
    (measurable_prodMk_left (x := (⟨s, hs⟩ : Set.Icc (0 : ℝ) t)))

theorem isMeasurableOn_sub {t : ℝ} {h k : ℝ → Vec3 → Vec3 → ℝ} (hh : IsMeasurableOn t h)
    (hk : IsMeasurableOn t k) : IsMeasurableOn t fun s x v => h s x v - k s x v :=
  Measurable.sub (f := fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 => h q.1 q.2.1 q.2.2) hh hk

/-! ### The energy of a difference -/

theorem class_sub {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v) {u w : HW W}
    {h k : Vec3 → Vec3 → ℝ} (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry k) :
    ((u - w : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry fun x v => h x v - k x v := by
  filter_upwards [coe_sub_ae hW hpos u w, hu, hw] with p h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- `Q (h - k) = Q h - Q k` almost everywhere for `h, k ∈ L²(M dx dv)`. -/
theorem projOrthXV_sub_ae {h k : Vec3 → Vec3 → ℝ} {u w : HW unitMaxwellian}
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry k) :
    (fun p : Vec3 × Vec3 => projOrthXV (fun x v => h x v - k x v) p.1 p.2) =ᵐ[phM]
      fun p => projOrthXV h p.1 p.2 - projOrthXV k p.1 p.2 := by
  have e1 := QL_coe_of niceW_M (U := fun x v => h x v - k x v)
    (class_sub continuous_unitMaxwellian unitMaxwellian_pos hu hw)
  rw [(QL niceW_M).map_sub] at e1
  filter_upwards [e1, coe_sub_ae continuous_unitMaxwellian unitMaxwellian_pos (QL niceW_M u)
    (QL niceW_M w), QL_coe_of niceW_M hu, QL_coe_of niceW_M hw] with p h1 h2 h3 h4
  rw [← h1, h2, h3, h4]

/-- The class of `c Q (h - k)` is the difference of the classes of `c Q h` and `c Q k`. -/
theorem class_projOrth_sub {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)
    {h k : Vec3 → Vec3 → ℝ} {u w : HW unitMaxwellian}
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry k) {c : ℝ} {q r : HW W}
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => c * projOrthXV h p.1 p.2)
    (hr : (r : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => c * projOrthXV k p.1 p.2) :
    ((q - r : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => c * projOrthXV (fun x v => h x v - k x v) p.1 p.2 := by
  filter_upwards [coe_sub_ae hW hpos q r, hq, hr, projOrthXV_sub_ae hu hw] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_sub]

theorem class_projOrth_sub_one {W : Vec3 → ℝ} (hW : Continuous W) (hpos : ∀ v, 0 < W v)
    {h k : Vec3 → Vec3 → ℝ} {u w : HW unitMaxwellian}
    (hu : (u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hw : (w : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry k) {q r : HW W}
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV h p.1 p.2)
    (hr : (r : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => projOrthXV k p.1 p.2) :
    ((q - r : HW W) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
      fun p => projOrthXV (fun x v => h x v - k x v) p.1 p.2 := by
  filter_upwards [coe_sub_ae hW hpos q r, hq, hr, projOrthXV_sub_ae hu hw] with p h1 h2 h3 h4
  rw [h1, h2, h3, h4]

theorem energy_sub_eq {δ : ℝ} (hδ : 0 < δ) {h k : Vec3 → Vec3 → ℝ} {u w : HM1} {q r : Hvarpi}
    (hu : (c0 continuous_unitMaxwellian u : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry h)
    (hw : (c0 continuous_unitMaxwellian w : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry k)
    (hq : (q : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV h p.1 p.2)
    (hr : (r : Vec3 × Vec3 → ℝ) =ᵐ[phM] fun p => Real.sqrt δ * projOrthXV k p.1 p.2) :
    adjointEnergy δ (fun x v => h x v - k x v) = ENNReal.ofReal (‖u - w‖ ^ 2 + ‖q - r‖ ^ 2) := by
  refine adjointEnergy_eq hδ (u - w) (q - r) ?_
    (class_projOrth_sub continuous_halfMaxwellian halfMaxwellian_pos hu hw hq hr)
  rw [(c0 continuous_unitMaxwellian).map_sub]
  exact class_sub continuous_unitMaxwellian unitMaxwellian_pos hu hw

/-- `ℰ(h - k) ≤ 2 ℰ(h) + 2 ℰ(k)`. -/
theorem energy_sub_le {δ : ℝ} (hδ : 0 < δ) {h k : Vec3 → Vec3 → ℝ}
    (hm : Measurable (Function.uncurry h)) (km : Measurable (Function.uncurry k))
    (hE : adjointEnergy δ h < ⊤) (kE : adjointEnergy δ k < ⊤) :
    adjointEnergy δ (fun x v => h x v - k x v) ≤ 2 * adjointEnergy δ h + 2 * adjointEnergy δ k := by
  obtain ⟨u, q, hu, hq, -⟩ := exists_energy_classes hδ hm hE
  obtain ⟨w, r, hw, hr, -⟩ := exists_energy_classes hδ km kE
  rw [energy_sub_eq hδ hu hw hq hr, adjointEnergy_eq hδ u q hu hq, adjointEnergy_eq hδ w r hw hr]
  exact ofReal_sq_sub_le u w q r

/-! ### An energy solution as curves in the forward time -/

/-- The classes of an energy solution, with the dissipation as an `L²` curve. -/
structure ForwardClasses (t δ : ℝ) (h : ℝ → Vec3 → Vec3 → ℝ) (u : ℝ → HW unitMaxwellian)
    (d : ℝ → VM1) (q : ℝ → Vvarpi) : Prop where
  cont : ContinuousOn u (Set.Icc (0 : ℝ) t)
  memd : MemLp d 2 (timeVol t)
  memq : MemLp q 2 (timeVol t)
  repu : ∀ s ∈ Set.Icc (0 : ℝ) t, (u s : Vec3 × Vec3 → ℝ) =ᵐ[phM] Function.uncurry (h s)
  repd : ∀ᵐ s ∂(timeVol t), (c0 continuous_freq_mul_unitMaxwellian (d s) : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    fun p => projOrthXV (h s) p.1 p.2
  repq : ∀ᵐ s ∂(timeVol t), (q s : Vec3 × Vec3 → ℝ) =ᵐ[phM]
    fun p => Real.sqrt δ * projOrthXV (h s) p.1 p.2

theorem exists_forwardClasses {κ t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) {F R h : ℝ → Vec3 → Vec3 → ℝ}
    {f : Vec3 → Vec3 → ℝ} (hh : IsEnergySolution κ t δ F f R h) :
    ∃ u d q, ForwardClasses t δ h u d q := by
  obtain ⟨hM, hq, dM, dq, hr, hcM, -, hdM, hdq⟩ := exists_curve_of_solution ht hδ hh
  have hmaps : MapsTo (fun s : ℝ => t - s) (Set.Icc (0 : ℝ) t) (Set.Icc (0 : ℝ) t) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun s => c0 continuous_unitMaxwellian (hM (t - s)), fun s => dM (t - s),
    fun s => dq (t - s), ?_, memLp_reflect hdM, memLp_reflect hdq, fun s hs => ?_, ?_, ?_⟩
  · exact (c0 continuous_unitMaxwellian).continuous.comp_continuousOn
      (hcM.comp (by fun_prop) hmaps)
  · have h1 := hr.repM (t - s) (hmaps hs)
    rwa [sub_sub_cancel] at h1
  · filter_upwards [ae_reflect hr.repdM] with s h1
    rwa [sub_sub_cancel] at h1
  · filter_upwards [ae_reflect hr.repdq] with s h1
    rwa [sub_sub_cancel] at h1

/-- The difference of two energy solutions has integrable dissipation. -/
theorem lintegral_dissipation_sub_lt_top {t δ : ℝ} (hδ : 0 < δ) {h k : ℝ → Vec3 → Vec3 → ℝ}
    {u u' : ℝ → HW unitMaxwellian} {d d' : ℝ → VM1} {q q' : ℝ → Vvarpi}
    (hh : ForwardClasses t δ h u d q) (hk : ForwardClasses t δ k u' d' q') :
    ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (fun x v => h s x v - k s x v) < ⊤ := by
  have e : ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (fun x v => h s x v - k s x v) =
      ∫⁻ s, ENNReal.ofReal (‖d s - d' s‖ ^ 2 + ‖q s - q' s‖ ^ 2) ∂(timeVol t) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hh.repd, hk.repd, hh.repq, hk.repq, ae_restrict_mem measurableSet_Icc]
      with s h1 h2 h3 h4 hs
    refine adjointDissipation_eq hδ (d s - d' s) (q s - q' s) ?_
      (class_projOrth_sub continuous_freq_mul_halfMaxwellian freqh_pos (hh.repu s hs) (hk.repu s hs)
        h3 h4)
    rw [(c0 continuous_freq_mul_unitMaxwellian).map_sub]
    exact class_projOrth_sub_one continuous_freq_mul_unitMaxwellian freqM_pos (hh.repu s hs)
      (hk.repu s hs) h1 h2
  rw [e]
  exact lintegral_sub_sq_lt_top hh.memd hk.memd hh.memq hk.memq

end HardSphereFluctuations.Lemma62.FunctionSolutions.FieldFeaturesAux
