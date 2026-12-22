-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Unfold.Run

@[expose] public section

/-!
# Chronicles

A chronicle is the combinatorial data of a diagram over the first `i` slabs with an arbitrary type of lines: the first
slab of each line, the contacts of each slab, and the initial blocks. Its value is the positive integral of a function
of the states at the interface `i`, the largest speeds and the marks of the roots.

* `record_relabel`: the records do not change if the lines are embedded into a larger set of lines.
* `record_extend`: one more slab, in the time of this slab, is the same as a longer history in the common time.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.UnfoldAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- The data of a diagram over `i` slabs with the lines `Λ`. -/
@[ext]
structure Chron (Λ : Type) (i : ℕ) where
  /-- The first slab of each line. -/
  birth : Λ → ℕ
  /-- The contacts of each slab in chronological order. -/
  contacts : Fin i → List (Λ × Λ × Bool)
  /-- The initial blocks. -/
  block : Setoid Λ

section Defs

variable {Λ V : Type} {i : ℕ}

/-- All contacts, each with its slab. -/
def timeline (cs : Fin i → List (Λ × Λ × Bool)) : List (ℕ × Λ × Λ × Bool) :=
  (List.finRange i).flatMap fun k => (cs k).map fun c => ((k : ℕ), c)

/-- The time `t` lies in the slab of the contact `c`. -/
def InWindow (τ t : ℝ) (c : ℕ × Λ × Λ × Bool) : Prop := (c.1 : ℝ) * τ < t ∧ t < ((c.1 : ℝ) + 1) * τ

/-- The contact `c` at the time `t` is a collision of the line `l` in `(u, w]`. -/
def MarkAt (u w : ℝ) (l : Λ) (t : ℝ) (c : Λ × Λ × Bool) : Prop := t ∈ Ioc u w ∧ c.2.2 = true ∧ (c.1 = l ∨ c.2.1 = l)

/-- The flights of the lines from their starting states. -/
def starts (τ : ℝ) (birth : Λ → ℕ) (z : Λ → Phase) : Λ → Phase :=
  fun l => flightThrough (birth l * τ) (z l).1 (z l).2

open Classical in
/-- The starting states realize all contacts, one after the other, each in its slab. -/
def Realized (ε τ : ℝ) (x : Chron Λ i) (z : Λ → Phase) : Prop :=
  RunOk ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z) ∧
    (runTimes ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z)).Pairwise (· < ·) ∧
    List.Forall₂ (InWindow τ) (runTimes ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z))
      (timeline x.contacts)

open Classical in
/-- The state of a line at the interface `i`, its largest speed, and its mark. -/
noncomputable def record (ε τ u w : ℝ) (x : Chron Λ i) (z : Λ → Phase) (l : Λ) : Phase × ℝ × ℝ :=
  (flightAt (i * τ) (runEnd ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z) l),
    historySpeed ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z) l,
    if ∃ p ∈ (runTimes ε ((timeline x.contacts).map Prod.snd) (starts τ x.birth z)).zip (timeline x.contacts),
      MarkAt u w l p.1 p.2.2 then 1 else 0)

open Classical in
/-- The positive integral of `ψ` of the records of the roots. -/
noncomputable def value [Finite Λ] (ε τ u w : ℝ) (g : ℕ → Phase → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (x : Chron Λ i)
    (root : V → Λ) (mk : V → Bool) (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal |blockDensity (fun l => g (x.birth l)) c x.block z| *
    (if Realized ε τ x z then ψ (dropSpeeds mk fun v => record ε τ u w x z (root v)) else 0) ∂(phaseVolume Λ)

end Defs

/-! ### Timelines -/

section Timeline

variable {Λ Λ₁ Λ₂ : Type} {i : ℕ}

theorem timeline_succ (cs : Fin (i + 1) → List (Λ × Λ × Bool)) :
    timeline cs = timeline (fun k => cs k.castSucc) ++ (cs (Fin.last i)).map fun c => (i, c) := by
  unfold timeline
  rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
  simp

theorem timeline_map (e : Λ₁ → Λ₂) (cs : Fin i → List (Λ₁ × Λ₁ × Bool)) :
    timeline (fun k => (cs k).map (mapC e)) = (timeline cs).map (Prod.map id (mapC e)) := by
  unfold timeline
  rw [List.map_flatMap]
  simp [List.map_map, Function.comp_def]

theorem timeline_map_snd (e : Λ₁ → Λ₂) (cs : Fin i → List (Λ₁ × Λ₁ × Bool)) :
    (timeline (fun k => (cs k).map (mapC e))).map Prod.snd = ((timeline cs).map Prod.snd).map (mapC e) := by
  rw [timeline_map, List.map_map, List.map_map]
  rfl

theorem fst_lt_of_mem_timeline {cs : Fin i → List (Λ × Λ × Bool)} {c : ℕ × Λ × Λ × Bool} (hc : c ∈ timeline cs) :
    c.1 < i := by
  unfold timeline at hc
  simp only [List.mem_flatMap, List.mem_map] at hc
  obtain ⟨k, _, c', _, rfl⟩ := hc
  exact k.2

end Timeline

/-! ### Lists of contacts of one slab -/

section Slab

variable {V W Λ : Type}

theorem exists_passes_iff [DecidableEq V] {ε τ : ℝ} {ℓ : List (V × V × Bool)} {X : V → Phase} :
    (∃ ts F, Passes ε τ ℓ X ts F) ↔
      RunOk ε ℓ X ∧ (runTimes ε ℓ X).Pairwise (· < ·) ∧ ∀ t ∈ runTimes ε ℓ X, t ∈ Ioo 0 τ := by
  constructor
  · rintro ⟨ts, F, h1, h2, h3⟩
    obtain ⟨h4, rfl, rfl⟩ := runHistory_eq_some_iff.1 h1
    exact ⟨h4, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, _, runHistory_of_ok ℓ h1, h2, h3⟩

open Classical in
theorem listOutput_of_ok {ε : ℝ} (τ u w : ℝ) {ℓ : List (V × V × Bool)} {X : V → Phase} (h : RunOk ε ℓ X) (l : V) :
    listOutput ε τ u w ℓ X l = (flightAt τ (runEnd ε ℓ X l), historySpeed ε ℓ X l,
      if ∃ e ∈ (runTimes ε ℓ X).zip ℓ, MarkAt u w l e.1 e.2 then 1 else 0) := by
  unfold listOutput
  rw [runHistory_of_ok ℓ h]
  exact Prod.ext rfl (Prod.ext rfl (if_congr Iff.rfl rfl rfl))

open Classical in
theorem listOutput_of_not {ε : ℝ} (τ u w : ℝ) {ℓ : List (V × V × Bool)} {X : V → Phase} (h : ¬ RunOk ε ℓ X) (l : V) :
    listOutput ε τ u w ℓ X l = (X l, 0, 0) := by
  unfold listOutput
  rw [runHistory_of_not ℓ h]

theorem markAt_map {e : W → Λ} (he : Function.Injective e) (u w t : ℝ) (l : W) (c : W × W × Bool) :
    MarkAt u w (e l) t (mapC e c) ↔ MarkAt u w l t c := by
  unfold MarkAt mapC
  rw [he.eq_iff, he.eq_iff]

theorem exists_passes_map [DecidableEq W] [DecidableEq Λ] {e : W → Λ} (he : Function.Injective e) {ε τ : ℝ}
    {ℓ : List (W × W × Bool)} {X : Λ → Phase} :
    (∃ ts F, Passes ε τ (ℓ.map (mapC e)) X ts F) ↔ ∃ ts F, Passes ε τ ℓ (fun l => X (e l)) ts F := by
  rw [exists_passes_iff, exists_passes_iff, runOk_map he, runTimes_map he]

open Classical in
theorem listOutput_map {e : W → Λ} (he : Function.Injective e) {ε : ℝ} (τ u w : ℝ) {ℓ : List (W × W × Bool)}
    {X : Λ → Phase} (h : RunOk ε ℓ fun l => X (e l)) (l : W) :
    listOutput ε τ u w (ℓ.map (mapC e)) X (e l) = listOutput ε τ u w ℓ (fun l => X (e l)) l := by
  rw [listOutput_of_ok τ u w h, listOutput_of_ok τ u w ((runOk_map he ε ℓ X).2 h), runEnd_map he, historySpeed_map he,
    runTimes_map he, List.zip_map_right]
  simp only [List.mem_map, exists_exists_and_eq_and, Prod.map_fst, Prod.map_snd, id_eq, markAt_map he]

end Slab

/-! ### Relabelling -/

section Relabel

variable {Λ₁ Λ₂ : Type} {i : ℕ} {e : Λ₁ → Λ₂} {x₁ : Chron Λ₁ i} {x₂ : Chron Λ₂ i}

theorem starts_relabel (hb : ∀ l, x₂.birth (e l) = x₁.birth l) (τ : ℝ) (z : Λ₂ → Phase) :
    (fun l => starts τ x₂.birth z (e l)) = starts τ x₁.birth fun l => z (e l) := by
  funext l
  simp only [starts, hb]

theorem realized_relabel (he : Function.Injective e) (hb : ∀ l, x₂.birth (e l) = x₁.birth l)
    (hc : ∀ k, x₂.contacts k = (x₁.contacts k).map (mapC e)) (ε τ : ℝ) (z : Λ₂ → Phase) :
    Realized ε τ x₂ z ↔ Realized ε τ x₁ fun l => z (e l) := by
  classical
  have hc' : x₂.contacts = fun k => (x₁.contacts k).map (mapC e) := funext hc
  unfold Realized
  rw [hc', timeline_map_snd, runOk_map he, runTimes_map he, starts_relabel hb, timeline_map, List.forall₂_map_right_iff]
  exact Iff.rfl

theorem record_relabel (he : Function.Injective e) (hb : ∀ l, x₂.birth (e l) = x₁.birth l)
    (hc : ∀ k, x₂.contacts k = (x₁.contacts k).map (mapC e)) (ε τ u w : ℝ) (z : Λ₂ → Phase) (l : Λ₁) :
    record ε τ u w x₂ z (e l) = record ε τ u w x₁ (fun l => z (e l)) l := by
  classical
  have hc' : x₂.contacts = fun k => (x₁.contacts k).map (mapC e) := funext hc
  unfold record
  rw [hc', timeline_map_snd, runEnd_map he, historySpeed_map he, runTimes_map he, starts_relabel hb, timeline_map,
    List.zip_map_right]
  simp only [List.mem_map, exists_exists_and_eq_and, Prod.map_fst, Prod.map_snd, id_eq, markAt_map he]

theorem flightAt_starts {τ : ℝ} {birth : Λ₂ → ℕ} {z : Λ₂ → Phase} {l : Λ₂} (hl : birth l = i) :
    flightAt (i * τ) (starts τ birth z l) = z l := by
  refine Prod.ext ?_ rfl
  simp [flightAt, starts, flightThrough, hl]

/-- The state of a line that starts at the interface `i`. -/
theorem record_fst_of_notMem (hc : ∀ k, x₂.contacts k = (x₁.contacts k).map (mapC e)) (ε τ u w : ℝ) (z : Λ₂ → Phase)
    {l : Λ₂} (hl : l ∉ range e) (hi : x₂.birth l = i) : (record ε τ u w x₂ z l).1 = z l := by
  classical
  have hc' : x₂.contacts = fun k => (x₁.contacts k).map (mapC e) := funext hc
  unfold record
  rw [hc', timeline_map_snd]
  simp only [runEnd_of_notMem ε _ _ hl]
  exact flightAt_starts hi

end Relabel

/-! ### One more slab -/

section Extend

variable {Λ : Type} {i : ℕ}

theorem delay_flightAt (s : ℝ) (a : Phase) : delay s (flightAt s a) = a := by
  refine Prod.ext ?_ rfl
  simp [delay, flightAt]

theorem flightAt_delay (i : ℕ) (τ : ℝ) (a : Phase) : flightAt ((i + 1 : ℕ) * τ) (delay (i * τ) a) = flightAt τ a := by
  refine Prod.ext ?_ rfl
  funext k
  simp [delay, flightAt]
  ring

theorem lt_localTime {τ u t : ℝ} (i : ℕ) (ht : t ∈ Ioo 0 τ) : localTime τ i u < t ↔ u < t + i * τ := by
  unfold localTime
  rw [max_lt_iff, min_lt_iff, sub_lt_iff_lt_add]
  exact ⟨fun h => h.2.resolve_left (not_lt.2 ht.2.le), fun h => ⟨ht.1, Or.inr h⟩⟩

theorem mem_Ioc_localTime {τ u w t : ℝ} (i : ℕ) (ht : t ∈ Ioo 0 τ) :
    t ∈ Ioc (localTime τ i u) (localTime τ i w) ↔ t + i * τ ∈ Ioc u w := by
  rw [mem_Ioc, mem_Ioc, lt_localTime i ht, ← not_lt, lt_localTime i ht, not_lt]

theorem max_ite (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∨ Q)] :
    (if P ∨ Q then (1 : ℝ) else 0) = max (if P then 1 else 0) (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem lt_of_mem_runTimes {τ : ℝ} (hτ : 0 < τ) {cs : Fin i → List (Λ × Λ × Bool)} {ts : List ℝ}
    (h : List.Forall₂ (InWindow τ) ts (timeline cs)) {t : ℝ} (ht : t ∈ ts) : t < i * τ := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ht
  obtain ⟨hlen, hR⟩ := List.forall₂_iff_get.1 h
  have h1 := hR n hn (hlen ▸ hn)
  have h2 := fst_lt_of_mem_timeline (List.get_mem (timeline cs) ⟨n, hlen ▸ hn⟩)
  have h3 : (((timeline cs).get ⟨n, hlen ▸ hn⟩).1 : ℝ) + 1 ≤ i := by exact_mod_cast h2
  exact h1.2.trans_le (mul_le_mul_of_nonneg_right h3 hτ.le)

variable {x : Chron Λ i} {x' : Chron Λ (i + 1)} {ℓ : List (Λ × Λ × Bool)}

theorem forall₂_last {τ : ℝ} {ts : List ℝ} (hlen : ts.length = ℓ.length) (h : ∀ t ∈ ts, t ∈ Ioo 0 τ) :
    List.Forall₂ (InWindow τ) (ts.map (· + i * τ)) (ℓ.map fun c => (i, c)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_iff_get]
  refine ⟨hlen, fun n h1 _ => ?_⟩
  have := h _ (List.get_mem ts ⟨n, h1⟩)
  constructor
  · simpa using this.1
  · have h2 := this.2
    simp only [List.get_eq_getElem] at h2 ⊢
    linarith

open Classical in
/-- **One more slab.** The list `ℓ` in the time of slab `i` prolongs the history. -/
theorem record_extend {ε τ : ℝ} (hτ : 0 < τ) (u w : ℝ) (hb : x'.birth = x.birth)
    (hc : ∀ k : Fin i, x'.contacts k.castSucc = x.contacts k) (hl : x'.contacts (Fin.last i) = ℓ) {z : Λ → Phase}
    (hz : Realized ε τ x z)
    (hp : ∃ ts F, Passes ε τ ℓ (fun l => (record ε τ u w x z l).1) ts F) :
    Realized ε τ x' z ∧ ∀ l, record ε τ u w x' z l = mergeSpeeds (record ε τ u w x z l)
      (listOutput ε τ (localTime τ i u) (localTime τ i w) ℓ (fun l => (record ε τ u w x z l).1) l) := by
  obtain ⟨h1, h2, h3⟩ := hz
  obtain ⟨p1, p2, p3⟩ := exists_passes_iff.1 hp
  have htl : timeline x'.contacts = timeline x.contacts ++ ℓ.map fun c => (i, c) := by
    rw [timeline_succ, hl]
    congr 2
    exact funext hc
  have hsnd : (timeline x'.contacts).map Prod.snd = (timeline x.contacts).map Prod.snd ++ ℓ := by
    rw [htl, List.map_append, List.map_map]
    simp [Function.comp_def]
  set cs := (timeline x.contacts).map Prod.snd with hcs
  set F₀ := starts τ x.birth z with hF₀
  set X : Λ → Phase := fun l => (record ε τ u w x z l).1 with hX
  have hF : runEnd ε cs F₀ = fun l => delay (i * τ) (X l) := by
    funext l
    exact (delay_flightAt _ _).symm
  obtain ⟨q1, q2, q3⟩ := runOk_delay ε (i * τ) p1
  rw [← hF] at q1 q2 q3
  have hok : RunOk ε (cs ++ ℓ) F₀ := (runOk_append ε cs ℓ F₀).2 ⟨h1, q1⟩
  have htimes : runTimes ε (cs ++ ℓ) F₀ = runTimes ε cs F₀ ++ (runTimes ε ℓ X).map (· + i * τ) := by
    rw [runTimes_append, q2]
  have hlen : (runTimes ε ℓ X).length = ℓ.length := runTimes_length ε ℓ X
  refine ⟨?_, fun l => ?_⟩
  · unfold Realized
    rw [hsnd, hb, htimes, htl]
    refine ⟨hok, ?_, List.rel_append h3 (forall₂_last hlen p3)⟩
    refine List.pairwise_append.2 ⟨h2, ?_, fun t ht t' ht' => ?_⟩
    · exact List.pairwise_map.2 (p2.imp fun h => by simpa using h)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht'
      have := (p3 s hs).1
      have h4 := lt_of_mem_runTimes hτ h3 ht
      linarith
  · rw [listOutput_of_ok _ _ _ p1]
    have hrec : record ε τ u w x' z l = (flightAt ((i + 1 : ℕ) * τ) (runEnd ε (cs ++ ℓ) F₀ l),
        historySpeed ε (cs ++ ℓ) F₀ l,
        if ∃ p ∈ (runTimes ε (cs ++ ℓ) F₀).zip (timeline x'.contacts), MarkAt u w l p.1 p.2.2 then 1 else 0) := by
      unfold record
      rw [hsnd, hb]
    rw [hrec]
    unfold mergeSpeeds
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [runEnd_append, q3, flightAt_delay]
    · simp only [historySpeed_append cs ℓ h1]
      congr 1
      rw [hF, historySpeed_delay]
    · have hmem : (∃ p ∈ (runTimes ε (cs ++ ℓ) F₀).zip (timeline x'.contacts), MarkAt u w l p.1 p.2.2) ↔
          (∃ p ∈ (runTimes ε cs F₀).zip (timeline x.contacts), MarkAt u w l p.1 p.2.2) ∨
            ∃ e ∈ (runTimes ε ℓ X).zip ℓ, MarkAt (localTime τ i u) (localTime τ i w) l e.1 e.2 := by
        rw [htimes, htl, List.zip_append (by rw [runTimes_length, hcs, List.length_map])]
        simp only [List.mem_append, or_and_right, exists_or]
        refine or_congr Iff.rfl ?_
        rw [List.zip_map]
        simp only [List.mem_map, exists_exists_and_eq_and, Prod.map_fst, Prod.map_snd]
        refine exists_congr fun e => and_congr_right fun he => ?_
        have hm : e.1 ∈ Ioo 0 τ := p3 _ (List.of_mem_zip (show (e.1, e.2) ∈ _ from he)).1
        unfold MarkAt
        rw [mem_Ioc_localTime i hm]
      simp only [hmem]
      exact max_ite _ _

end Extend

end HardSphereFluctuations.Proofs.Kinetic.UnfoldAux
