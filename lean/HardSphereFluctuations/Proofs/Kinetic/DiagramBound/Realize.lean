-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Contact

@[expose] public section

/-!
# Realized histories and the records of the roots
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

lemma exists_of_forall₂_mem {α γ : Type*} {R : α → γ → Prop} {as : List α} {bs : List γ} (h : List.Forall₂ R as bs)
    {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => simp at ha
  | cons h _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hab⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

namespace VelocitiesAux

/-- A change of the entry `k` keeps a relation if the changed entry still satisfies it. -/
lemma forall₂_modify {α γ : Type*} {R : α → γ → Prop} {as : List α} {bs : List γ} (h : List.Forall₂ R as bs) (k : ℕ)
    (f : γ → γ) (hk : ∀ a b, as[k]? = some a → bs[k]? = some b → R a (f b)) : List.Forall₂ R as (bs.modify k f) := by
  induction h generalizing k with
  | nil => simp
  | @cons a b as bs hab h ih =>
    cases k with
    | zero =>
      rw [List.modify_zero_cons]
      exact .cons (hk a b (by simp) (by simp)) h
    | succ k =>
      rw [List.modify_succ_cons]
      exact .cons hab (ih k fun a' b' ha hb => hk a' b' (by simpa using ha) (by simpa using hb))

/-- A change of one entry is not seen by a function that the change preserves. -/
lemma map_modify_eq {α γ : Type*} {g : α → γ} {f : α → α} (hf : ∀ a, g (f a) = g a) (as : List α) (k : ℕ) :
    (as.modify k f).map g = as.map g := by
  induction as generalizing k with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => simp [hf]
    | succ k => simp [ih]

end VelocitiesAux

namespace Diagram

variable {L r : ℕ} (G : Diagram L r)

/-- The starting flights in terms of the positions and velocities. -/
theorem startFlights_eq (τ : ℝ) (z : G.Line → Phase) :
    G.startFlights τ z = place (fun l => (z l).2) (G.offsets τ fun l => (z l).2) fun l => (z l).1 := by
  funext l
  simp only [startFlights, flightThrough, place, offsets, sub_eq_add_neg]

/-- The realized states are those for which the history has weight one. -/
theorem realizes_iff {ε τ : ℝ} (hτ : 0 < τ) (z : G.Line → Phase) :
    (∃ ts, G.Realizes ε τ z ts) ↔ historyWeight ε (G.slotted (slabWindow τ)) 0 (G.startFlights τ z) = 1 := by
  classical
  have hmap : (G.slotted (slabWindow τ)).map Prod.snd = G.timeline.map Prod.snd := by
    rw [slotted, List.map_map]; rfl
  have hall : ∀ ts : List ℝ, List.Forall₂ (fun t' c => t' ∈ c.1.window) ts (G.slotted (slabWindow τ)) ↔
      List.Forall₂ (fun t c => ((c.1 : ℕ) : ℝ) * τ < t ∧ t < ((c.1 : ℕ) + 1 : ℝ) * τ) ts G.timeline := by
    intro ts
    rw [slotted, List.forall₂_map_right_iff]
    rfl
  rw [historyWeight_eq, hmap]
  simp only [hall]
  constructor
  · rintro ⟨ts, h1, h2, h3⟩
    refine ite_eq_left ⟨ts, h1, List.pairwise_cons.2 ⟨fun t ht => ?_, h2⟩, h3⟩
    obtain ⟨c, _, hc⟩ := exists_of_forall₂_mem h3 ht
    have h0 : (0 : ℝ) ≤ ((c.1 : ℕ) : ℝ) * τ := by positivity
    exact h0.trans_lt hc.1
  · intro h
    by_contra hne
    rw [ite_eq_right fun ⟨ts, h1, h2, h3⟩ => hne ⟨ts, h1, (List.pairwise_cons.1 h2).2, h3⟩] at h
    exact zero_ne_one h

/-- The set of the realized states is measurable. -/
theorem measurableSet_realizes {ε τ : ℝ} (hτ : 0 < τ) : MeasurableSet {z | ∃ ts, G.Realizes ε τ z ts} := by
  have hw : ∀ c ∈ G.slotted (slabWindow τ), MeasurableSet c.1.window := by
    intro c hc
    obtain ⟨c', _, rfl⟩ := List.mem_map.1 hc
    exact measurableSet_Ioo
  have hF : Measurable fun z : G.Line → Phase => ((0 : ℝ), G.startFlights τ z) := by
    refine measurable_const.prodMk (measurable_pi_iff.2 fun l => ?_)
    unfold startFlights flightThrough
    fun_prop
  have h := ((measurable_historyWeight ε hw).comp hF) (measurableSet_singleton 1)
  have he : {z | ∃ ts, G.Realizes ε τ z ts} =
      ((fun p : ℝ × (G.Line → Phase) => historyWeight ε (G.slotted (slabWindow τ)) p.1 p.2) ∘
        fun z => ((0 : ℝ), G.startFlights τ z)) ⁻¹' {1} := by
    ext z
    exact G.realizes_iff hτ z
  rw [he]
  exact h

/-- The recorded speed of a root is at most the root of the energy. -/
theorem marks_fst_le {ε τ u w : ℝ} (hε : 0 < ε) (z : G.Line → Phase) (a : Fin r) :
    0 ≤ (G.marks ε τ u w z a).1 ∧ (G.marks ε τ u w z a).1 ≤ √(energy fun l => (z l).2) :=
  historySpeed_le hε _ _ _

namespace VelocitiesAux

/-- If the contact `k` of a realized history has its time in `I`, then the history with the times of this slot
restricted to `I` has weight one. -/
lemma historyWeight_modify_eq_one {ε τ : ℝ} (hτ : 0 < τ) {z : G.Line → Phase} {ts : List ℝ}
    (hts : G.Realizes ε τ z ts) {k : ℕ} {I : Set ℝ} (hk : ∀ t, ts[k]? = some t → t ∈ I) :
    historyWeight ε ((G.slotted (slabWindow τ)).modify k fun c => (c.1.restrict I, c.2)) 0 (G.startFlights τ z) =
      1 := by
  classical
  obtain ⟨h1, h2, h3⟩ := hts
  have hmap : ((G.slotted (slabWindow τ)).modify k fun c => (c.1.restrict I, c.2)).map Prod.snd =
      G.timeline.map Prod.snd := by
    rw [VelocitiesAux.map_modify_eq (g := Prod.snd)
      (f := fun c : Slot G.Line × G.Line × G.Line × Bool => (c.1.restrict I, c.2)) fun _ => rfl, slotted, List.map_map]
    rfl
  have hall : List.Forall₂ (fun t' c => t' ∈ c.1.window) ts (G.slotted (slabWindow τ)) := by
    rw [slotted, List.forall₂_map_right_iff]
    exact h3
  rw [historyWeight_eq, hmap]
  refine ite_eq_left ⟨ts, h1, List.pairwise_cons.2 ⟨fun t ht => ?_, h2⟩, ?_⟩
  · obtain ⟨c, _, hc⟩ := exists_of_forall₂_mem h3 ht
    have h0 : (0 : ℝ) ≤ ((c.1 : ℕ) : ℝ) * τ := by positivity
    exact h0.trans_lt hc.1
  · refine VelocitiesAux.forall₂_modify hall k _ fun t c ht hc => ⟨?_, hk t ht⟩
    have := (List.forall₂_iff_get.1 hall).2
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 ht
    obtain ⟨hlc, rfl⟩ := List.getElem?_eq_some_iff.1 hc
    exact this k hlt hlc

end VelocitiesAux

/-- A marked root has a contact in `(u, w]`: one of the slots has its time there. -/
theorem marks_snd_le {ε τ u w : ℝ} (hτ : 0 < τ) (z : G.Line → Phase) (a : Fin r) (hz : ∃ ts, G.Realizes ε τ z ts) :
    ENNReal.ofReal (G.marks ε τ u w z a).2 ≤
      ∑ k ∈ Finset.range G.timeline.length,
        historyWeight ε ((G.slotted (slabWindow τ)).modify k fun c => (c.1.restrict (Ioc u w), c.2)) 0
          (G.startFlights τ z) := by
  unfold marks
  dsimp only
  split_ifs with h
  · obtain ⟨ts, hts, p, hp, hpI, -, -⟩ := h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hp
    obtain ⟨hk1, hk2⟩ := List.getElem?_zip_eq_some.1 hk
    have hlt : k < G.timeline.length := (List.getElem?_eq_some_iff.1 hk2).1
    rw [ENNReal.ofReal_one]
    refine (VelocitiesAux.historyWeight_modify_eq_one G hτ hts (k := k) (I := Ioc u w) fun t ht => ?_).ge.trans
      (Finset.single_le_sum (f := fun k => historyWeight ε
        ((G.slotted (slabWindow τ)).modify k fun c => (c.1.restrict (Ioc u w), c.2)) 0 (G.startFlights τ z))
        (fun _ _ => zero_le) (Finset.mem_range.2 hlt))
    rw [hk1, Option.some.injEq] at ht
    exact ht ▸ hpI
  · simp

/-- The number of all contacts of a retained diagram. -/
theorem IsRetained.timeline_length_le {G : Diagram L r} {K : ℕ} (hG : G.IsRetained K) :
    G.timeline.length ≤ G.size + K * L := by
  have h1 : G.timeline.length = ∑ i, (G.contacts i).length := by
    rw [timeline, List.length_flatMap, Fin.sum_univ_def]
    simp
  rw [h1, size]
  calc ∑ i, (G.contacts i).length ≤ ∑ i, (G.lineCount i + K) := Finset.sum_le_sum fun i _ => hG.contacts_le i
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm L]

end Diagram

end HardSphereFluctuations.Proofs.Kinetic
