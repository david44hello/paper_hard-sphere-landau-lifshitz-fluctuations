-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.ShapeUnmarked
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Chord

@[expose] public section

/-!
# The positions of a shape with a marked contact

The velocities are fixed. `erased_le` drops the mark. `physical_le` uses the chord integral for each contact and
puts the sum over the contacts back under the integral.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ShapeMarkedAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Histories with one marked slot -/

section Histories

variable {ι : Type*} [DecidableEq ι]

lemma afterContact_mono (ε : ℝ) {σ σ' : Slot ι} (hσ : σ.window ⊆ σ'.window) (c : ι × ι × Bool)
    {Φ Φ' : ℝ → (ι → Phase) → ℝ≥0∞} (hΦ : ∀ t F, Φ t F ≤ Φ' t F) (t : ℝ) (F : ι → Phase) :
    afterContact ε σ c Φ t F ≤ afterContact ε σ' c Φ' t F := by
  unfold afterContact
  cases contactStep ε c F with
  | none => exact le_rfl
  | some p =>
    simp only [Option.elim_some]
    by_cases h : t < p.1 ∧ p.1 ∈ σ.window
    · have h' : t < p.1 ∧ p.1 ∈ σ'.window := ⟨h.1, hσ h.2⟩
      rw [ite_eq_left h, ite_eq_left h']
      exact hΦ _ _
    · rw [ite_eq_right h]
      exact zero_le

/-- The mark only makes one window smaller. -/
lemma historyWeight_modify_le (ε : ℝ) (I : Set ℝ) (cs : List (Slot ι × ι × ι × Bool)) (k : ℕ) (t : ℝ)
    (F : ι → Phase) :
    historyWeight ε (cs.modify k fun c => (c.1.restrict I, c.2)) t F ≤ historyWeight ε cs t F := by
  induction cs generalizing k t F with
  | nil => rw [List.modify_nil]
  | cons c cs ih =>
    cases k with
    | zero =>
      rw [List.modify_zero_cons]
      exact afterContact_mono ε inter_subset_left c.2 (fun _ _ => le_rfl) t F
    | succ k =>
      rw [List.modify_succ_cons]
      exact afterContact_mono ε subset_rfl c.2 (fun t F => ih k t F) t F

omit [DecidableEq ι] in
lemma measurable_window_modify {I : Set ℝ} (hI : MeasurableSet I) {cs : List (Slot ι × ι × ι × Bool)}
    (hcs : ∀ c ∈ cs, MeasurableSet c.1.window) (k : ℕ) :
    ∀ c ∈ cs.modify k fun c => (c.1.restrict I, c.2), MeasurableSet c.1.window := by
  induction cs generalizing k with
  | nil => simp
  | cons c cs ih =>
    have hc : MeasurableSet c.1.window := hcs c List.mem_cons_self
    have hcs' : ∀ c ∈ cs, MeasurableSet c.1.window := fun c' h => hcs c' (List.mem_cons_of_mem _ h)
    cases k with
    | zero =>
      rw [List.modify_zero_cons]
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | h
      · exact hc.inter hI
      · exact hcs' c' h
    | succ k =>
      rw [List.modify_succ_cons]
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | h
      · exact hc
      · exact ih hcs' k c' h

lemma measurable_historyWeight_right [Countable ι] (ε : ℝ) {cs : List (Slot ι × ι × ι × Bool)}
    (hcs : ∀ c ∈ cs, MeasurableSet c.1.window) (t : ℝ) : Measurable (historyWeight ε cs t) :=
  (measurable_historyWeight ε hcs).comp (measurable_const.prodMk measurable_id)

end Histories

/-! ### The windows of the delayed times -/

/-- The times that a delay `s ∈ [0, τ]` moves into `W`. -/
def delayWindow (τ : ℝ) (W : Set ℝ) : Set ℝ := {t' | ∃ s ∈ Icc 0 τ, t' + s ∈ W}

lemma isOpen_delayWindow (τ : ℝ) {W : Set ℝ} (hW : IsOpen W) : IsOpen (delayWindow τ W) := by
  have h : delayWindow τ W = ⋃ s ∈ Icc 0 τ, (fun t' : ℝ => t' + s) ⁻¹' W := by
    ext t'; simp [delayWindow]
  rw [h]
  exact isOpen_biUnion fun s _ => hW.preimage (continuous_id.add continuous_const)

lemma delayWindow_slab_subset {τ : ℝ} {L : ℕ} (i : Fin L) :
    delayWindow τ (slabWindow τ i) ⊆ Icc ((((i : ℕ) : ℝ) - 1) * τ) ((((i : ℕ) : ℝ) - 1) * τ + 2 * τ) := by
  rintro t' ⟨s, ⟨hs0, hs1⟩, h1, h2⟩
  constructor <;> nlinarith

/-! ### The sum over the marked slots -/

variable {L r : ℕ} (G : Diagram L r)

/-- The sum over the slots of the history in which one slot is marked by `(u, w]`. -/
noncomputable def markedHist (ε τ u w : ℝ) (c : G.Contacts) (F : G.Line → Phase) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (G.withContacts c).timeline.length,
    historyWeight ε (((G.withContacts c).slotted (slabWindow τ)).modify k fun c => (c.1.restrict (Ioc u w), c.2)) 0 F

lemma measurableSet_slabWindow (τ : ℝ) (i : Fin L) : MeasurableSet (slabWindow τ i) := measurableSet_Ioo

lemma measurable_markedSlot (ε τ u w : ℝ) (c : G.Contacts) (k : ℕ) :
    Measurable (historyWeight ε
      (((G.withContacts c).slotted (slabWindow τ)).modify k fun c => (c.1.restrict (Ioc u w), c.2)) 0) :=
  measurable_historyWeight_right ε (measurable_window_modify measurableSet_Ioc
    ((G.withContacts c).measurable_slotted_window (measurableSet_slabWindow τ)) k) 0

lemma measurable_markedHist (ε τ u w : ℝ) (c : G.Contacts) : Measurable (markedHist G ε τ u w c) :=
  Finset.measurable_fun_sum _ fun k _ => measurable_markedSlot G ε τ u w c k

/-- The number of the slots of a retained diagram. -/
lemma timeline_length_le {K : ℕ} (c : G.Contacts) (hc : (G.withContacts c).IsRetained K) :
    (G.withContacts c).timeline.length ≤ ∑ i, G.lineCount i + K * L := by
  have h := hc.timeline_length_le
  rwa [G.size_withContacts c] at h

/-- Without the mark each slot gives the weight of the history. -/
lemma markedHist_le {K : ℕ} (ε τ u w : ℝ) (c : G.Contacts) (hc : (G.withContacts c).IsRetained K)
    (F : G.Line → Phase) :
    markedHist G ε τ u w c F ≤
      ((∑ i, G.lineCount i + K * L : ℕ) : ℝ≥0∞) * historyWeight ε ((G.withContacts c).slotted (slabWindow τ)) 0 F := by
  refine (Finset.sum_le_sum fun k _ => historyWeight_modify_le ε (Ioc u w) _ k 0 F).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr
  exact timeline_length_le G c hc

/-! ### The erased links -/

open Classical in
/-- **The part with an erased link.** The mark is dropped. -/
theorem erased_le {ε τ ρ δ u w : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (K : ℕ) (l₀ : G.Line)
    (hforest : IsLinkForest l₀ G.links id) (α : G.Line → Fin 3 → ℤ) (v y X₀ : G.Line → Vec3) {s : ℕ}
    (hs : s + G.links.length + 1 = Fintype.card G.Line) :
    compIntegral l₀ id (fun F => linkProd (cellLinks ρ δ α G.links) F *
        ∑' c : G.Contacts, if (G.withContacts c).IsRetained K then markedHist G ε τ u w c F else 0) (place v y 0) X₀ ≤
      ((∑ i, G.lineCount i + K * L : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (8 * ρ ^ 3 + 64 * δ) ^ G.links.length *
        ENNReal.ofReal ((256 * ε ^ 2 * √(energy v)) ^ s * mergerSum G.lineCount K s (2 * τ))) := by
  set N : ℝ≥0∞ := ((∑ i, G.lineCount i + K * L : ℕ) : ℝ≥0∞) with hN
  have hlinks := lintegral_cellLinks_le hρ hδ α G.links
  set Φ : (G.Line → Phase) → ℝ≥0∞ := fun F => linkProd (cellLinks ρ δ α G.links) F *
    ∑' c : G.Contacts, if (G.withContacts c).IsRetained K then
      historyWeight ε ((G.withContacts c).slotted (slabWindow τ)) 0 F else 0 with hΦ
  have hΦm : Measurable Φ := by
    refine (measurable_linkProd fun e he => (hlinks e he).1).mul (Measurable.tsum fun c => ?_)
    split_ifs
    · exact measurable_historyWeight_right ε
        ((G.withContacts c).measurable_slotted_window (measurableSet_slabWindow τ)) 0
    · exact measurable_const
  have hpt : ∀ F, (linkProd (cellLinks ρ δ α G.links) F *
      ∑' c : G.Contacts, if (G.withContacts c).IsRetained K then markedHist G ε τ u w c F else 0) ≤ N * Φ F := by
    intro F
    rw [hΦ]
    simp only
    rw [mul_left_comm N]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun c => ?_
    by_cases hc : (G.withContacts c).IsRetained K
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact markedHist_le G ε τ u w c hc F
    · rw [ite_eq_right hc]
      exact zero_le
  refine (compIntegral_mono l₀ id _ (Φ' := fun F => N * Φ F) (fun X => hpt _) X₀).trans ?_
  rw [compIntegral_const_mul l₀ id N hΦm]
  refine mul_le_mul_right ?_ N
  refine (compIntegral_shape_le hε K G l₀ hforest (measurableSet_slabWindow τ)
    (lo := fun i => ((i : ℕ) : ℝ) * τ) hτ.le (fun i t ht => ⟨ht.1.le, ht.2.le.trans (le_of_eq (by ring))⟩)
    (ls := cellLinks ρ δ α G.links) (by simp [cellLinks, Function.comp_def]) (fun e he => (hlinks e he).1)
    (fun e he => (hlinks e he).2) 0 v y X₀ hs).trans ?_
  gcongr
  exact mergerSum_mono _ _ _ hτ.le (by linarith)

/-! ### The physical links -/

/-- The slot with all times that a delay moves into the window. -/
def delaySlot {ι : Type*} (τ : ℝ) (c : Slot ι × ι × ι × Bool) : Slot ι := ⟨c.1.lines, delayWindow τ c.1.window⟩

lemma slotted_delay (τ : ℝ) (W : Fin L → Set ℝ) :
    (G.slotted W).map (fun c => (delaySlot τ c, c.2)) = G.slotted fun i => delayWindow τ (W i) := by
  rw [Diagram.slotted, Diagram.slotted, List.map_map]
  rfl

lemma measurable_physLinks (ρ : ℝ) {ι : Type*} [DecidableEq ι] [Fintype ι] (ls : List (ι × ι)) :
    Measurable (linkProd (physLinks ρ ls)) := by
  refine measurable_linkProd fun e he => ?_
  obtain ⟨e', _, rfl⟩ := List.mem_map.1 he
  refine measurable_one.indicator (measurableSet_le (Measurable.sqrt ?_) measurable_const)
  unfold normSq3 dot3
  fun_prop

/-- One retained diagram: the chord integral for each of its slots. -/
lemma physical_one_le {ε τ ρ u w : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (huw : u ≤ w) {K : ℕ} (l₀ : G.Line)
    (c : G.Contacts) (hc : (G.withContacts c).IsRetained K) (v y X₀ : G.Line → Vec3) :
    compIntegral l₀ id (fun F => linkProd (physLinks ρ G.links) F * markedHist G ε τ u w c F) (place v y 0) X₀ ≤
      ((∑ i, G.lineCount i + K * L : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((w - u) / τ) *
        ∑ j ∈ Finset.range (⌊τ * linkSpeed G.links v / ρ⌋₊ + 1),
          compIntegral l₀ id (fun F => linkProd (gridLinks ρ G.links v j) F *
            historyWeight ε ((G.withContacts c).slotted fun i => delayWindow τ (slabWindow τ i)) (0 - τ) F)
              (place v y 0) X₀) := by
  have hwin := (G.withContacts c).measurable_slotted_window (measurableSet_slabWindow τ)
  have hlen : ((G.withContacts c).slotted (slabWindow τ)).length = (G.withContacts c).timeline.length := by
    rw [Diagram.slotted, List.length_map]
  have hone : ∀ k ∈ Finset.range (G.withContacts c).timeline.length,
      compIntegral l₀ id (fun F => linkProd (physLinks ρ G.links) F * historyWeight ε
        (((G.withContacts c).slotted (slabWindow τ)).modify k fun c => (c.1.restrict (Ioc u w), c.2)) 0 F)
          (place v y 0) X₀ ≤ ENNReal.ofReal ((w - u) / τ) *
        ∑ j ∈ Finset.range (⌊τ * linkSpeed G.links v / ρ⌋₊ + 1),
          compIntegral l₀ id (fun F => linkProd (gridLinks ρ G.links v j) F *
            historyWeight ε ((G.withContacts c).slotted fun i => delayWindow τ (slabWindow τ i)) (0 - τ) F)
              (place v y 0) X₀ := by
    intro k hk
    have h := compIntegral_marked_le (ε := ε) hτ hρ huw l₀ ((G.withContacts c).slotted (slabWindow τ)) hwin
      (delaySlot τ) (fun c' hc' => ?_) (fun c' _ s hs t' ht' => ⟨s, hs, ht'⟩)
      (k := k) (by rw [hlen]; exact Finset.mem_range.1 hk) G.links 0 v y X₀
    · rw [slotted_delay (G.withContacts c) τ (slabWindow τ)] at h
      exact h
    · obtain ⟨c'', _, rfl⟩ := List.mem_map.1 hc'
      exact (isOpen_delayWindow τ isOpen_Ioo).measurableSet
  simp only [markedHist, Finset.mul_sum (Finset.range (G.withContacts c).timeline.length)]
  have hm : ∀ k : ℕ, Measurable fun F : G.Line → Phase => linkProd (physLinks ρ G.links) F * historyWeight ε
      (((G.withContacts c).slotted (slabWindow τ)).modify k fun c => (c.1.restrict (Ioc u w), c.2)) 0 F :=
    fun k => (measurable_physLinks ρ G.links).mul (measurable_markedSlot G ε τ u w c k)
  rw [compIntegral_sum l₀ id _ hm]
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr
  exact timeline_length_le G c hc

open Classical in
/-- **The part with physical links only.** The mark gives the factor `(w - u) / τ`, and the delays give the number of
the grid times. -/
theorem physical_le {ε τ ρ u w : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hρ : 0 < ρ) (huw : u ≤ w) (K : ℕ) (l₀ : G.Line)
    (hforest : IsLinkForest l₀ G.links id) (v y X₀ : G.Line → Vec3) {s : ℕ}
    (hs : s + G.links.length + 1 = Fintype.card G.Line)
    (hgrid : ∀ j : ℕ, ∀ e ∈ gridLinks ρ G.links v j, Measurable e.2.2 ∧ ∫⁻ y, e.2.2 y ≤ ENNReal.ofReal (64 * ρ ^ 3)) :
    compIntegral l₀ id (fun F => linkProd (physLinks ρ G.links) F *
        ∑' c : G.Contacts, if (G.withContacts c).IsRetained K then markedHist G ε τ u w c F else 0) (place v y 0) X₀ ≤
      ((∑ i, G.lineCount i + K * L : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((w - u) / τ) *
        (((⌊τ * linkSpeed G.links v / ρ⌋₊ + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (64 * ρ ^ 3) ^ G.links.length *
          ENNReal.ofReal ((256 * ε ^ 2 * √(energy v)) ^ s * mergerSum G.lineCount K s (2 * τ))))) := by
  set N : ℝ≥0∞ := ((∑ i, G.lineCount i + K * L : ℕ) : ℝ≥0∞) with hN
  set J := Finset.range (⌊τ * linkSpeed G.links v / ρ⌋₊ + 1) with hJ
  set W : Fin L → Set ℝ := fun i => delayWindow τ (slabWindow τ i) with hW
  have hWm : ∀ i, MeasurableSet (W i) := fun i => (isOpen_delayWindow τ isOpen_Ioo).measurableSet
  have hphys := measurable_physLinks ρ G.links
  -- the terms with the grid links
  set Ψ : ℕ → G.Contacts → (G.Line → Phase) → ℝ≥0∞ := fun j c F => linkProd (gridLinks ρ G.links v j) F *
    if (G.withContacts c).IsRetained K then historyWeight ε ((G.withContacts c).slotted W) (0 - τ) F else 0 with hΨ
  have hΨm : ∀ j c, Measurable (Ψ j c) := by
    intro j c
    refine (measurable_linkProd fun e he => (hgrid j e he).1).mul ?_
    split_ifs
    · exact measurable_historyWeight_right ε ((G.withContacts c).measurable_slotted_window hWm) _
    · exact measurable_const
  have hterm : ∀ c : G.Contacts, compIntegral l₀ id (fun F => linkProd (physLinks ρ G.links) F *
      if (G.withContacts c).IsRetained K then markedHist G ε τ u w c F else 0) (place v y 0) X₀ ≤
        N * (ENNReal.ofReal ((w - u) / τ) * ∑ j ∈ J, compIntegral l₀ id (Ψ j c) (place v y 0) X₀) := by
    intro c
    by_cases hc : (G.withContacts c).IsRetained K
    · simp only [hΨ, ite_eq_left hc]
      exact physical_one_le G hτ hρ huw l₀ c hc v y X₀
    · simp only [ite_eq_right hc, mul_zero]
      refine le_of_eq_of_le ?_ zero_le
      simp [compIntegral, lmarginal]
  have hsum : ∀ j ∈ J, ∑' c, compIntegral l₀ id (Ψ j c) (place v y 0) X₀ ≤ ENNReal.ofReal (64 * ρ ^ 3) ^ G.links.length *
      ENNReal.ofReal ((256 * ε ^ 2 * √(energy v)) ^ s * mergerSum G.lineCount K s (2 * τ)) := by
    intro j _
    rw [← compIntegral_tsum l₀ id (hΨm j)]
    simp only [hΨ, ENNReal.tsum_mul_left]
    exact compIntegral_shape_le hε K G l₀ hforest hWm (lo := fun i => (((i : ℕ) : ℝ) - 1) * τ) (by positivity)
      (fun i => delayWindow_slab_subset i) (ls := gridLinks ρ G.links v j)
      (by simp [gridLinks, Function.comp_def]) (fun e he => (hgrid j e he).1) (fun e he => (hgrid j e he).2)
      (0 - τ) v y X₀ hs
  have hm : ∀ c : G.Contacts, Measurable fun F : G.Line → Phase => linkProd (physLinks ρ G.links) F *
      if (G.withContacts c).IsRetained K then markedHist G ε τ u w c F else 0 := by
    intro c
    refine hphys.mul ?_
    split_ifs
    · exact measurable_markedHist G ε τ u w c
    · exact measurable_const
  simp only [← ENNReal.tsum_mul_left]
  rw [compIntegral_tsum l₀ id hm]
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine mul_le_mul_right (mul_le_mul_right ((Finset.sum_le_sum hsum).trans_eq ?_) _) _
  rw [Finset.sum_const, hJ, Finset.card_range, nsmul_eq_mul]

end HardSphereFluctuations.Proofs.Kinetic.ShapeMarkedAux
