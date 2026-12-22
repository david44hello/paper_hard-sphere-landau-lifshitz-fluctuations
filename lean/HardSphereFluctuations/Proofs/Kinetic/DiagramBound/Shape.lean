-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Mergers
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Links
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Times
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Regroup
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Realize

@[expose] public section

/-!
# The diagrams of one shape

`compIntegral_shape_le` combines the links, the mergers and the sum over the contacts for fixed velocities.
`tsum_integral_le` puts the sum over the contacts under the integral over the starting states.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {L r : ℕ}

/-- The bound for one shape: `c^n (1 + s)^{s/2}` times the sum over the numbers of the contacts and mergers. -/
noncomputable def shapeNumber (c : ℝ) (n : Fin L → ℕ) (K s : ℕ) (ℓ : ℝ) : ℝ :=
  c ^ (∑ i, n i) * (1 + s : ℝ) ^ ((s : ℝ) / 2) * mergerSum n K s ℓ

theorem mergerSum_nonneg (n : Fin L → ℕ) (K s : ℕ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : 0 ≤ mergerSum n K s ℓ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity

theorem mergerSum_mono (n : Fin L → ℕ) (K s : ℕ) {ℓ ℓ' : ℝ} (hℓ : 0 ≤ ℓ) (h : ℓ ≤ ℓ') :
    mergerSum n K s ℓ ≤ mergerSum n K s ℓ' := by
  unfold mergerSum
  gcongr

theorem Diagram.measurable_slotted_window (G : Diagram L r) {W : Fin L → Set ℝ} (hW : ∀ i, MeasurableSet (W i)) :
    ∀ c ∈ G.slotted W, MeasurableSet c.1.window := by
  intro c hc
  obtain ⟨c', _, rfl⟩ := List.mem_map.1 hc
  exact hW _

open Classical in
/-- **One shape with fixed velocities.** The links cost `J` each. There are `s = m - 1 - p` mergers. -/
theorem compIntegral_shape_le {ε : ℝ} (hε : 0 < ε) (K : ℕ) (G : Diagram L r) (l₀ : G.Line)
    (hforest : IsLinkForest l₀ G.links id) {W : Fin L → Set ℝ} (hWm : ∀ i, MeasurableSet (W i)) {lo : Fin L → ℝ}
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hW : ∀ i, W i ⊆ Icc (lo i) (lo i + ℓ)) {ls : List (WLink G.Line)}
    (hls : (ls.map fun e => (e.1, e.2.1)) = G.links) (hlm : ∀ e ∈ ls, Measurable e.2.2) {J : ℝ≥0∞}
    (hJ : ∀ e ∈ ls, ∫⁻ y, e.2.2 y ≤ J) (t : ℝ) (v y X₀ : G.Line → Vec3) {s : ℕ}
    (hs : s + G.links.length + 1 = Fintype.card G.Line) :
    compIntegral l₀ id (fun F => linkProd ls F * ∑' c : G.Contacts, if (G.withContacts c).IsRetained K then
        historyWeight ε ((G.withContacts c).slotted W) t F else 0) (place v y 0) X₀ ≤
      J ^ G.links.length * ENNReal.ofReal ((256 * ε ^ 2 * √(energy v)) ^ s * mergerSum G.lineCount K s ℓ) := by
  have hword : ∀ e : Fin L → ℕ, ∀ σ ∈ blockWord (G.slot W) e, MeasurableSet σ.window := by
    intro e σ hσ
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hσ
    rw [List.eq_of_mem_replicate hi]
    exact hWm i
  have hmeas : ∀ e : Fin L → ℕ, Measurable (historySum ε l₀ (blockWord (G.slot W) e) (linkComp l₀ G.links id) t) :=
    fun e => (measurable_historySum ε l₀ (hword e) _).comp (measurable_const.prodMk measurable_id)
  have hcard : (freeComps l₀ (linkComp l₀ G.links id)).card = s := by
    have h1 := card_freeComps_linkComp l₀ hforest
    have h2 := card_freeComps_id l₀
    omega
  have hlen : ls.length = G.links.length := by rw [← hls, List.length_map]
  refine (compIntegral_mono l₀ id _ (Φ' := fun F => linkProd ls F *
    ∑ e ∈ Fintype.piFinset fun i => Finset.range (G.lineCount i + K + 1),
      historySum ε l₀ (blockWord (G.slot W) e) (linkComp l₀ G.links id) t F)
    (fun X => mul_le_mul_right (G.tsum_contacts_le ε K l₀ W t _) _) X₀).trans ?_
  rw [← hlen]
  refine compIntegral_links_le l₀ (by rw [hls]; exact hforest) hlm hJ
    (Finset.measurable_fun_sum _ fun e _ => hmeas e) v (fun F' hF' X₁ => ?_) _ (fun l => rfl) X₀
  rw [hls, compIntegral_sum l₀ _ _ hmeas]
  refine (Finset.sum_le_sum fun e _ => compIntegral_historySum_le hε l₀ (hword e) _ t (P := energy v) F'
    (le_of_eq (congrArg energy (funext hF'))) X₁).trans ?_
  rw [hcard]
  exact sum_slotBound_le (by positivity) hℓ (G.slot W) lo hW G.lineCount (fun i => G.card_slot_lines W i) K s t

open Classical in
/-- **The sum over the contacts under the integral.** `Hist c` bounds the weight of the records on the realized states, up
to a power of `1 + √E`. -/
theorem tsum_integral_le {ε τ R u w : ℝ} (hτ : 0 < τ) {K D j : ℕ} (G : Diagram L r) {g : Fin L → Phase → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) (H : (Fin r → ℝ × ℝ) → ℝ≥0∞) {Hist : G.Contacts → (G.Line → Phase) → ℝ≥0∞}
    (hHist : ∀ c, Measurable (Hist c))
    (hH : ∀ c z, (∃ ts, (G.withContacts c).Realizes ε τ z ts) → H ((G.withContacts c).marks ε τ u w z) ≤
      ENNReal.ofReal ((1 + √(energy fun l => (z l).2)) ^ j) * Hist c (G.startFlights τ z)) :
    ∑' c : G.Contacts, (if (G.withContacts c).IsRetained K then
        (G.withContacts c).integral ε τ R D g (fun z => H ((G.withContacts c).marks ε τ u w z)) else 0) ≤
      ENNReal.ofReal (activity ε ^ (∑ i, G.fresh i)) * ∫⁻ z, (∏ l, g (G.birth l) (z l)) * (G.linkWeight ε R D z *
        (ENNReal.ofReal ((1 + √(energy fun l => (z l).2)) ^ j) *
          ∑' c : G.Contacts, if (G.withContacts c).IsRetained K then Hist c (G.startFlights τ z) else 0)) := by
  have hF : Measurable (G.startFlights τ) := by
    refine measurable_pi_iff.2 fun l => ?_
    unfold Diagram.startFlights flightThrough
    fun_prop
  have hE : Measurable fun z : G.Line → Phase => ENNReal.ofReal ((1 + √(energy fun l => (z l).2)) ^ j) := by
    refine ENNReal.measurable_ofReal.comp ((measurable_const.add (Measurable.sqrt ?_)).pow_const j)
    unfold energy normSq3 dot3
    fun_prop
  have hlw : Measurable (G.linkWeight ε R D) := by
    unfold Diagram.linkWeight
    induction G.links with
    | nil => simp only [List.map_nil, List.prod_nil]; exact measurable_const
    | cons e ls ih =>
      simp only [List.map_cons, List.prod_cons]
      refine Measurable.mul (Measurable.add (Measurable.ite ?_ measurable_const measurable_const) measurable_const) ih
      refine measurableSet_le (Measurable.sqrt ?_) measurable_const
      unfold normSq3 dot3 sub3
      fun_prop
  have hgm : Measurable fun z : G.Line → Phase => ∏ l, g (G.birth l) (z l) :=
    Finset.measurable_fun_prod _ fun l _ => (hg _).comp (measurable_pi_apply l)
  set Q : G.Contacts → (G.Line → Phase) → ℝ≥0∞ := fun c z => (∏ l, g (G.birth l) (z l)) * (G.linkWeight ε R D z *
    (ENNReal.ofReal ((1 + √(energy fun l => (z l).2)) ^ j) *
      if (G.withContacts c).IsRetained K then Hist c (G.startFlights τ z) else 0)) with hQ
  have hQm : ∀ c, Measurable (Q c) := fun c => by
    refine hgm.mul (hlw.mul (hE.mul ?_))
    split_ifs
    · exact (hHist c).comp hF
    · exact measurable_const
  have hone : ∀ c : G.Contacts, (if (G.withContacts c).IsRetained K then
      (G.withContacts c).integral ε τ R D g (fun z => H ((G.withContacts c).marks ε τ u w z)) else 0) ≤
        ENNReal.ofReal (activity ε ^ (∑ i, G.fresh i)) * ∫⁻ z, Q c z := by
    intro c
    by_cases hc : (G.withContacts c).IsRetained K
    · rw [ite_eq_left hc]
      unfold Diagram.integral
      refine mul_le_mul_right ?_ _
      refine (setLIntegral_mono' ((G.withContacts c).measurableSet_realizes hτ) fun z hz => ?_).trans
        (setLIntegral_le_lintegral _ _)
      simp only [hQ, ite_eq_left hc]
      rw [mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (hH c z hz) _) _
    · rw [ite_eq_right hc]
      exact zero_le
  refine (ENNReal.tsum_le_tsum hone).trans ?_
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun c => (hQm c).aemeasurable]
  simp only [hQ, ENNReal.tsum_mul_left]
  exact le_rfl

end HardSphereFluctuations.Proofs.Kinetic
