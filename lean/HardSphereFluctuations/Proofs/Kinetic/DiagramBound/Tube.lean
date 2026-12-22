-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Contact
public import HardSphereFluctuations.Proofs.Kinetic.ChordTools
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

/-!
# The tube of a merger

Two flights have the relative velocity `u`. The relative positions for which the incoming crossing of the sphere of radius
`ε` happens at a time in `J` fill a tube of volume `π ε² |u| |J|`. The constant 64 in place of `π` is enough.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- The time of the incoming crossing for the relative position `y`. -/
noncomputable def tubeTime (ε : ℝ) (u y : Vec3) : ℝ := (-dot3 y u - √(crossingDisc ε y u)) / normSq3 u

/-- The relative positions with an incoming crossing. -/
def tubeSet (ε : ℝ) (u : Vec3) : Set Vec3 := {y | 0 < crossingDisc ε y u ∧ 0 < normSq3 u}

lemma tubeTime_shift {ε : ℝ} {u : Vec3} (hu : 0 < normSq3 u) (s : ℝ) (y : Vec3) :
    tubeTime ε u (y - s • u) = tubeTime ε u y + s := by
  unfold tubeTime
  rw [crossingDisc_shift, div_add' _ _ _ hu.ne']
  congr 1
  simp only [normSq3, dot3, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma mem_tubeSet_shift {ε : ℝ} {u : Vec3} (s : ℝ) (y : Vec3) : y - s • u ∈ tubeSet ε u ↔ y ∈ tubeSet ε u := by
  change (0 < crossingDisc ε (y - s • u) u ∧ 0 < normSq3 u) ↔ _
  rw [crossingDisc_shift]
  rfl

lemma measurable_crossingDisc_left (ε : ℝ) (u : Vec3) : Measurable fun y : Vec3 => crossingDisc ε y u := by
  unfold crossingDisc normSq3 dot3; fun_prop

lemma measurableSet_tubeSet (ε : ℝ) (u : Vec3) : MeasurableSet (tubeSet ε u) :=
  (measurableSet_lt measurable_const (measurable_crossingDisc_left ε u)).inter
    (measurableSet_lt (f := fun _ : Vec3 => (0 : ℝ)) (g := fun _ => normSq3 u) measurable_const measurable_const)

lemma measurable_tubeTime (ε : ℝ) (u : Vec3) : Measurable (tubeTime ε u) := by
  unfold tubeTime
  refine Measurable.div_const (Measurable.sub ?_ (measurable_crossingDisc_left ε u).sqrt) _
  unfold dot3; fun_prop

/-- The image of the volume of the tube under the crossing time. -/
noncomputable def tubeMeasure (ε : ℝ) (u : Vec3) : Measure ℝ := (volume.restrict (tubeSet ε u)).map (tubeTime ε u)

lemma tubeMeasure_apply (ε : ℝ) (u : Vec3) {J : Set ℝ} (hJ : MeasurableSet J) :
    tubeMeasure ε u J = volume (tubeTime ε u ⁻¹' J ∩ tubeSet ε u) := by
  rw [tubeMeasure, Measure.map_apply (measurable_tubeTime ε u) hJ, Measure.restrict_apply (measurable_tubeTime ε u hJ)]

/-- The tube of a time interval is covered by the balls along a segment. -/
lemma tubeMeasure_Icc_le {ε : ℝ} (hε : 0 < ε) (u : Vec3) {τ : ℝ} (hτ : 0 ≤ τ) :
    tubeMeasure ε u (Icc 0 τ) ≤ ENNReal.ofReal ((1 + τ * norm3 u / ε) * (64 * ε ^ 3)) := by
  have hneg : norm3 (-u) = norm3 u := by simp [norm3, normSq3, dot3]
  have h := volume_swept_links_le (κ := Unit) (fun _ => -u) hτ hε
  simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_unit, pow_one, hneg] at h
  refine le_trans ?_ h
  rw [tubeMeasure_apply ε u measurableSet_Icc,
    ← (volume_preserving_funUnique Unit Vec3).measure_preimage_equiv]
  refine measure_mono fun y hy => ?_
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨tubeTime ε u (y default), h1, fun j => ?_⟩
  have h4 := normSq3_crossing h2 h3
  have h5 : sub3 (y j) (tubeTime ε u (y default) • -u) = y default + tubeTime ε u (y default) • u := by
    funext i; simp [sub3]
  rw [h5, norm3]
  change √(normSq3 (y default + tubeTime ε u (y default) • u)) ≤ ε
  rw [show normSq3 (y default + tubeTime ε u (y default) • u) = ε ^ 2 from h4, Real.sqrt_sq hε.le]

lemma isAddLeftInvariant_tubeMeasure (ε : ℝ) {u : Vec3} (hu : 0 < normSq3 u) :
    (tubeMeasure ε u).IsAddLeftInvariant := by
  refine ⟨fun s => Measure.ext fun J hJ => ?_⟩
  rw [Measure.map_apply (measurable_const_add s) hJ, tubeMeasure_apply ε u (measurable_const_add s hJ),
    tubeMeasure_apply ε u hJ, ← measure_preimage_add_right volume (-(s • u)) (tubeTime ε u ⁻¹' J ∩ tubeSet ε u)]
  congr 1
  ext y
  simp only [mem_inter_iff, mem_preimage, ← sub_eq_add_neg, tubeTime_shift hu, mem_tubeSet_shift, add_comm s]

/-- The image of the tube is at most `64 ε² |u|` times the Lebesgue measure. -/
lemma tubeMeasure_le {ε : ℝ} (hε : 0 < ε) {u : Vec3} (hu : 0 < normSq3 u) :
    tubeMeasure ε u ≤ ENNReal.ofReal (64 * ε ^ 2 * norm3 u) • volume := by
  have := isAddLeftInvariant_tubeMeasure ε hu
  have : IsFiniteMeasureOnCompacts (tubeMeasure ε u) := by
    refine ⟨fun K hK => ?_⟩
    refine measure_lt_top_of_isCompact_of_isAddLeftInvariant (Ioo (0 : ℝ) 1) isOpen_Ioo (nonempty_Ioo.2 one_pos)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((measure_mono Ioo_subset_Icc_self).trans (tubeMeasure_Icc_le hε u zero_le_one))) hK
  have h := Measure.isAddLeftInvariant_eq_smul (tubeMeasure ε u) (volume : Measure ℝ)
  set c := Measure.addHaarScalarFactor (tubeMeasure ε u) (volume : Measure ℝ) with hc
  have hτ : ∀ τ : ℝ, 0 < τ → (c : ℝ) * τ ≤ (1 + τ * norm3 u / ε) * (64 * ε ^ 3) := by
    intro τ hτ
    have h1 := tubeMeasure_Icc_le hε u hτ.le
    rw [h, Measure.smul_apply, Real.volume_Icc, sub_zero, ENNReal.smul_def, smul_eq_mul,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg c)] at h1
    have h0 : 0 ≤ norm3 u := Real.sqrt_nonneg _
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have hle : (c : ℝ) ≤ 64 * ε ^ 2 * norm3 u := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hτ0 : 0 < 64 * ε ^ 3 / δ := by positivity
    refine le_of_mul_le_mul_right ((hτ _ hτ0).trans_eq ?_) hτ0
    field_simp
    ring
  rw [h]
  refine Measure.le_iff.2 fun J _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal]
  gcongr

/-- The tube, for a function of the crossing time. -/
theorem lintegral_crossing_le {ε : ℝ} (hε : 0 < ε) (u : Vec3) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y : Vec3, (tubeSet ε u).indicator (fun y => f (tubeTime ε u y)) y ≤
      ENNReal.ofReal (64 * ε ^ 2 * norm3 u) * ∫⁻ t, f t := by
  by_cases hu : 0 < normSq3 u
  · rw [lintegral_indicator (measurableSet_tubeSet ε u), ← lintegral_map hf (measurable_tubeTime ε u)]
    refine (lintegral_mono' (tubeMeasure_le hε hu) le_rfl).trans_eq ?_
    rw [lintegral_smul_measure, smul_eq_mul]
  · have h0 : ∀ y : Vec3, y ∉ tubeSet ε u := fun y hy => hu hy.2
    simp [indicator_of_notMem (h0 _)]

/-- A function of the contact time alone in terms of the relative position. -/
lemma afterContact_time {ι : Type*} [DecidableEq ι] (ε : ℝ) (σ : Slot ι) (c : ι × ι × Bool) (B : ℝ → ℝ≥0∞) (t : ℝ)
    (F : ι → Phase) :
    afterContact ε σ c (fun t' _ => B t') t F =
      (tubeSet ε (sub3 (F c.1).2 (F c.2.1).2)).indicator (fun y => (Ioi t ∩ σ.window).indicator B
        (tubeTime ε (sub3 (F c.1).2 (F c.2.1).2) y)) (sub3 (F c.1).1 (F c.2.1).1) := by
  classical
  unfold afterContact contactStep
  by_cases h : 0 < crossingDisc ε (sub3 (F c.1).1 (F c.2.1).1) (sub3 (F c.1).2 (F c.2.1).2) ∧
      0 < normSq3 (sub3 (F c.1).2 (F c.2.1).2)
  · rw [ite_eq_left h, indicator_of_mem (show sub3 (F c.1).1 (F c.2.1).1 ∈ tubeSet ε _ from h)]
    simp only [Option.elim_some]
    by_cases h' : t < crossingTime ε (F c.1) (F c.2.1) ∧ crossingTime ε (F c.1) (F c.2.1) ∈ σ.window
    · rw [ite_eq_left h', indicator_of_mem (show tubeTime ε _ _ ∈ Ioi t ∩ σ.window from h')]
      rfl
    · rw [ite_eq_right h', indicator_of_notMem (show tubeTime ε _ _ ∉ Ioi t ∩ σ.window from h')]
  · rw [ite_eq_right h, indicator_of_notMem (show sub3 (F c.1).1 (F c.2.1).1 ∉ tubeSet ε _ from h)]
    rfl

/-- The tube for a merger: `k` is one of the two components of the contact and is translated by `y`. -/
theorem lintegral_afterContact_shiftComp_le {ι : Type*} [DecidableEq ι] {ε : ℝ} (hε : 0 < ε) {σ : Slot ι}
    (hσ : MeasurableSet σ.window) (c : ι × ι × Bool) (comp : ι → ι) (hc : comp c.1 ≠ comp c.2.1) {k : ι}
    (hk : k = comp c.1 ∨ k = comp c.2.1) {B : ℝ → ℝ≥0∞} (hB : Measurable B) (t : ℝ) (F : ι → Phase) :
    ∫⁻ y, afterContact ε σ c (fun t' _ => B t') t (shiftComp comp k y F) ≤
      ENNReal.ofReal (64 * ε ^ 2 * norm3 (sub3 (F c.1).2 (F c.2.1).2)) * ∫⁻ t' in Ioi t ∩ σ.window, B t' := by
  have hJ : MeasurableSet (Ioi t ∩ σ.window) := measurableSet_Ioi.inter hσ
  have hv : ∀ y l, (shiftComp comp k y F l).2 = (F l).2 := fun y l => by
    simp only [shiftComp]; split_ifs <;> rfl
  simp only [afterContact_time, hv]
  rw [← lintegral_indicator hJ]
  set G : Vec3 → ℝ≥0∞ := (tubeSet ε (sub3 (F c.1).2 (F c.2.1).2)).indicator (fun y => (Ioi t ∩ σ.window).indicator B
        (tubeTime ε (sub3 (F c.1).2 (F c.2.1).2) y)) with hG
  have hd : ∫⁻ y : Vec3, G (sub3 (shiftComp comp k y F c.1).1 (shiftComp comp k y F c.2.1).1) = ∫⁻ y, G y := by
    rcases hk with h | h
    · have h1 : comp c.1 = k := h.symm
      have h2 : comp c.2.1 ≠ k := fun h' => hc (h1.trans h'.symm)
      simp only [shiftComp, h1, h2, ite_true, ite_false]
      rw [← lintegral_add_left_eq_self G (sub3 (F c.1).1 (F c.2.1).1)]
      refine lintegral_congr fun y => congrArg G ?_
      funext i; simp [sub3]; ring
    · have h1 : comp c.2.1 = k := h.symm
      have h2 : comp c.1 ≠ k := fun h' => hc (h'.trans h1.symm)
      simp only [shiftComp, h1, h2, ite_true, ite_false]
      rw [← lintegral_sub_left_eq_self G (sub3 (F c.1).1 (F c.2.1).1)]
      refine lintegral_congr fun y => congrArg G ?_
      funext i; simp [sub3]; ring
  rw [hd]
  exact lintegral_crossing_le hε _ (hB.indicator hJ)

end HardSphereFluctuations.Proofs.Kinetic
