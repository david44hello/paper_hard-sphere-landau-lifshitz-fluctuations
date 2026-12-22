-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Components
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Contact
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Links
public import HardSphereFluctuations.Proofs.Kinetic.ChordTools

@[expose] public section

/-!
# The chord integral for a marked contact

All flights are delayed by a common time `s`. This moves all contact times by `s` and the link vectors by `-s w`. For given
flights the times `s` that put the marked contact into `(u, w]` have length at most `w - u`. The average over
`s ∈ [0, τ]` gives the factor `(w - u) / τ` and enlarges the slabs and the balls of the links.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

namespace ChordAux

/-! ### The integral over the positions -/

omit [Fintype ι] in
/-- A shift that vanishes outside `S` acts on the integrated coordinates only. -/
lemma updateFinset_shift (S : Finset ι) (X₀ : ι → Vec3) (y : S → Vec3) (z : ι → Vec3) (hz : ∀ l ∉ S, z l = 0) :
    (fun l => Function.updateFinset X₀ S y l - z l) = Function.updateFinset X₀ S fun i => y i - z i := by
  funext l
  simp only [Function.updateFinset]
  split_ifs with h
  · rfl
  · simp [hz l h]

omit [Fintype ι] in
/-- A shift of the integrated coordinates does not change the integral. -/
lemma lmarginal_shift (S : Finset ι) (f : (ι → Vec3) → ℝ≥0∞) (z : ι → Vec3) (hz : ∀ l ∉ S, z l = 0) (X₀ : ι → Vec3) :
    (∫⋯∫⁻_S, (fun x => f fun l => x l - z l) ∂fun _ => (volume : Measure Vec3)) X₀ =
      (∫⋯∫⁻_S, f ∂fun _ => (volume : Measure Vec3)) X₀ := by
  simp only [lmarginal, updateFinset_shift S X₀ _ z hz]
  exact (volume_preserving_pi fun i : S =>
    measurePreserving_sub_right (volume : Measure Vec3) (z i)).lintegral_comp_emb
      (MeasurableEquiv.subRight fun i : S => z i).measurableEmbedding
      fun y => f (Function.updateFinset X₀ S y)

omit [DecidableEq ι] [Fintype ι] in
/-- For a set that is invariant under common translations, only the relative velocities matter. -/
lemma indicator_relative (l₀ : ι) (v : ι → Vec3) {E : Set (ι → Vec3)}
    (hinv : ∀ (x : ι → Vec3) (y : Vec3), x ∈ E → (fun l => x l + y) ∈ E) (s : ℝ) (x : ι → Vec3) :
    E.indicator (1 : (ι → Vec3) → ℝ≥0∞) (fun l => x l - s • v l) =
      E.indicator 1 fun l => x l - s • (v l - v l₀) := by
  have h : (fun l => x l - s • v l) ∈ E ↔ (fun l => x l - s • (v l - v l₀)) ∈ E := by
    constructor
    · intro h
      convert hinv _ (s • v l₀) h using 2
      rw [smul_sub]; abel
    · intro h
      convert hinv _ (-(s • v l₀)) h using 2
      rw [smul_sub]; abel
  by_cases h1 : (fun l => x l - s • v l) ∈ E
  · rw [indicator_of_mem h1, indicator_of_mem (h.1 h1)]; rfl
  · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 => h1 (h.2 h2)]

/-- The integral over the positions does not change if all flights are delayed by `s`. -/
lemma lmarginal_delay (l₀ : ι) (v : ι → Vec3) {E : Set (ι → Vec3)}
    (hinv : ∀ (x : ι → Vec3) (y : Vec3), x ∈ E → (fun l => x l + y) ∈ E) (s : ℝ) (X₀ : ι → Vec3) :
    (∫⋯∫⁻_Finset.univ.erase l₀, (fun x => E.indicator 1 fun l => x l - s • v l) ∂fun _ => (volume : Measure Vec3)) X₀ =
      (∫⋯∫⁻_Finset.univ.erase l₀, E.indicator 1 ∂fun _ => (volume : Measure Vec3)) X₀ := by
  simp only [indicator_relative l₀ v hinv s]
  refine lmarginal_shift _ (E.indicator 1) (fun l => s • (v l - v l₀)) (fun l hl => ?_) X₀
  have : l = l₀ := by simpa using hl
  simp [this]

omit [DecidableEq ι] [Fintype ι] in
/-- The delays in `[0, τ]` that move `x` into `E`. -/
lemma lintegral_delay_le (v : ι → Vec3) {τ h : ℝ} {E D : Set (ι → Vec3)} (hE : MeasurableSet E)
    (hsweep : ∀ x : ι → Vec3, ∀ s ∈ Icc 0 τ, (fun l => x l - s • v l) ∈ E → x ∈ D)
    (hmark : ∀ x : ι → Vec3, volume {s : ℝ | (fun l => x l - s • v l) ∈ E} ≤ ENNReal.ofReal h) (x : ι → Vec3) :
    ∫⁻ s in Icc 0 τ, E.indicator (1 : (ι → Vec3) → ℝ≥0∞) (fun l => x l - s • v l) ≤
      ENNReal.ofReal h * D.indicator 1 x := by
  by_cases hx : x ∈ D
  · have hm : Measurable fun s : ℝ => fun l => x l - s • v l := by fun_prop
    have he : ∀ s : ℝ, E.indicator (1 : (ι → Vec3) → ℝ≥0∞) (fun l => x l - s • v l) =
        {s : ℝ | (fun l => x l - s • v l) ∈ E}.indicator 1 s := fun s => rfl
    simp only [he]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    have hm' : MeasurableSet {s : ℝ | (fun l => x l - s • v l) ∈ E} := hm hE
    rw [lintegral_indicator_one hm', indicator_of_mem hx, Pi.one_apply, mul_one]
    exact hmark x
  · have hz : ∀ s ∈ Icc 0 τ, E.indicator (1 : (ι → Vec3) → ℝ≥0∞) (fun l => x l - s • v l) = 0 := fun s hs =>
      indicator_of_notMem (fun h' => hx (hsweep x s hs h')) _
    rw [setLIntegral_congr_fun measurableSet_Icc hz]
    simp

end ChordAux

open ChordAux

/-- **The chord integral for sets of positions.** `E` is invariant under common translations in space. If some delay
`s ∈ [0, τ]` moves `x` into `E`, then `x` lies in `D`. -/
theorem lmarginal_chord_le (l₀ : ι) (v : ι → Vec3) {τ h : ℝ} (hτ : 0 < τ) {E D : Set (ι → Vec3)}
    (hE : MeasurableSet E) (hD : MeasurableSet D) (hinv : ∀ (x : ι → Vec3) (y : Vec3), x ∈ E → (fun l => x l + y) ∈ E)
    (hsweep : ∀ x : ι → Vec3, ∀ s ∈ Icc 0 τ, (fun l => x l - s • v l) ∈ E → x ∈ D)
    (hmark : ∀ x : ι → Vec3, volume {s : ℝ | (fun l => x l - s • v l) ∈ E} ≤ ENNReal.ofReal h) (X₀ : ι → Vec3) :
    (∫⋯∫⁻_Finset.univ.erase l₀, E.indicator 1 ∂fun _ => (volume : Measure Vec3)) X₀ ≤
      ENNReal.ofReal (h / τ) *
        (∫⋯∫⁻_Finset.univ.erase l₀, D.indicator 1 ∂fun _ => (volume : Measure Vec3)) X₀ := by
  set S : Finset ι := Finset.univ.erase l₀
  set I : ℝ≥0∞ := (∫⋯∫⁻_S, E.indicator 1 ∂fun _ => (volume : Measure Vec3)) X₀ with hI
  set J : ℝ≥0∞ := (∫⋯∫⁻_S, D.indicator 1 ∂fun _ => (volume : Measure Vec3)) X₀ with hJ
  have hm : Measurable fun p : (S → Vec3) × ℝ =>
      E.indicator (1 : (ι → Vec3) → ℝ≥0∞) fun l => Function.updateFinset X₀ S p.1 l - p.2 • v l := by
    refine (measurable_one.indicator hE).comp (measurable_pi_iff.2 fun l => ?_)
    have h1 : Measurable fun p : (S → Vec3) × ℝ => Function.updateFinset X₀ S p.1 l :=
      ((measurable_pi_apply l).comp (measurable_updateFinset (x := X₀))).comp measurable_fst
    have h2 : Measurable fun p : (S → Vec3) × ℝ => p.2 • v l := measurable_snd.smul_const (v l)
    exact h1.sub h2
  have h1 : ENNReal.ofReal τ * I = ∫⁻ y : S → Vec3, (∫⁻ s in Icc 0 τ, E.indicator (1 : (ι → Vec3) → ℝ≥0∞)
      fun l => Function.updateFinset X₀ S y l - s • v l) ∂Measure.pi fun _ => volume := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have h2 : ∀ s : ℝ, (∫⁻ y : S → Vec3, E.indicator (1 : (ι → Vec3) → ℝ≥0∞)
        (fun l => Function.updateFinset X₀ S y l - s • v l) ∂Measure.pi fun _ => volume) = I :=
      fun s => lmarginal_delay l₀ v hinv s X₀
    simp only [h2, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc, sub_zero]
    rw [mul_comm]
  have h3 : ENNReal.ofReal τ * I ≤ ENNReal.ofReal h * J := by
    have hm' : Measurable fun y : S → Vec3 => D.indicator (1 : (ι → Vec3) → ℝ≥0∞) (Function.updateFinset X₀ S y) :=
      (measurable_one.indicator hD).comp measurable_updateFinset
    calc ENNReal.ofReal τ * I ≤ ∫⁻ y : S → Vec3, ENNReal.ofReal h *
          D.indicator 1 (Function.updateFinset X₀ S y) ∂Measure.pi fun _ => volume := by
          rw [h1]
          exact lintegral_mono fun y => lintegral_delay_le v hE hsweep hmark _
      _ = ENNReal.ofReal h * J := lintegral_const_mul _ hm'
  have hτ' : ENNReal.ofReal τ ≠ 0 := by simpa using hτ
  rw [ENNReal.ofReal_div_of_pos hτ, ENNReal.mul_comm_div, ← mul_div_assoc]
  rw [ENNReal.le_div_iff_mul_le (Or.inl hτ') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h3

/-- The links with the weight `1{|x_a - x_b| ≤ ρ}`. -/
noncomputable def physLinks (ρ : ℝ) (ls : List (ι × ι)) : List (WLink ι) :=
  ls.map fun e => (e.1, e.2, {y | norm3 y ≤ ρ}.indicator 1)

/-- The sum of the relative speeds of the links. -/
noncomputable def linkSpeed (ls : List (ι × ι)) (v : ι → Vec3) : ℝ := (ls.map fun e => norm3 (sub3 (v e.1) (v e.2))).sum

/-- The links with balls of radius `2 ρ` around the link vectors of the grid time number `j`. -/
noncomputable def gridLinks (ρ : ℝ) (ls : List (ι × ι)) (v : ι → Vec3) (j : ℕ) : List (WLink ι) :=
  ls.map fun e => (e.1, e.2, (Metric.closedBall (((j : ℝ) * (ρ / linkSpeed ls v)) • (v e.1 - v e.2)) (2 * ρ)).indicator 1)

namespace ChordAux

/-! ### Histories of delayed and of translated flights -/

omit [DecidableEq ι] [Fintype ι] in
lemma place_delay (v y x : ι → Vec3) (s : ℝ) :
    place v y (fun l => x l - s • v l) = fun l => delay s (place v y x l) := by
  funext l
  refine Prod.ext ?_ rfl
  simp only [place, delay]
  abel

omit [DecidableEq ι] [Fintype ι] in
lemma place_add (l₀ : ι) (v y x : ι → Vec3) (z : Vec3) :
    place v y (fun l => x l + z) = translateBy (fun _ => l₀) (fun _ => z) (place v y x) := by
  funext l
  refine Prod.ext ?_ rfl
  simp only [place, translateBy]
  abel

omit [DecidableEq ι] [Fintype ι] in
lemma translateBy_place (v y X : ι → Vec3) : translateBy id X (place v y 0) = place v y X := by
  funext l
  refine Prod.ext ?_ rfl
  simp only [place, translateBy, id, Pi.zero_apply, zero_add]
  abel

omit [DecidableEq ι] [Fintype ι] in
lemma measurable_place (v y : ι → Vec3) : Measurable fun x : ι → Vec3 => place v y x := by
  unfold place
  fun_prop

omit [Fintype ι] in
/-- A common translation of all lines does not change the weight of a history. -/
lemma historyWeight_translate (ε : ℝ) (l₀ : ι) (z : Vec3) (cs : List (Slot ι × ι × ι × Bool)) (t : ℝ) (F : ι → Phase) :
    historyWeight ε cs t (translateBy (fun _ => l₀) (fun _ => z) F) = historyWeight ε cs t F := by
  induction cs generalizing t F with
  | nil => rfl
  | cons c cs ih =>
    simp only [historyWeight, afterContact, contactStep_translateBy ε c.2 (fun _ => l₀) rfl (fun _ => z) F]
    cases contactStep ε c.2 F with
    | none => rfl
    | some p => simp only [Option.map_some, Option.elim_some, ih]

omit [Fintype ι] in
/-- The weight of a history is one if and only if all contacts happen in this order, each in its window. -/
lemma historyWeight_eq_one_iff (ε : ℝ) (cs : List (Slot ι × ι × ι × Bool)) (t : ℝ) (F : ι → Phase) :
    historyWeight ε cs t F = 1 ↔ ∃ ts, (runHistory ε (cs.map Prod.snd) F).map Prod.fst = some ts ∧
      (t :: ts).Pairwise (· < ·) ∧ List.Forall₂ (fun t' c => t' ∈ c.1.window) ts cs := by
  rw [historyWeight_eq]
  split_ifs with h
  · simpa using h
  · simpa using h

omit [Fintype ι] in
lemma historyWeight_zero_or_one (ε : ℝ) (cs : List (Slot ι × ι × ι × Bool)) (t : ℝ) (F : ι → Phase) :
    historyWeight ε cs t F = 0 ∨ historyWeight ε cs t F = 1 := by
  rw [historyWeight_eq]
  split_ifs <;> simp

omit [Fintype ι] in
/-- The contact times of the delayed flights. -/
lemma runHistory_delay_times {ε s : ℝ} {cs : List (ι × ι × Bool)} {F : ι → Phase} {ts : List ℝ}
    (h : (runHistory ε cs fun l => delay s (F l)).map Prod.fst = some ts) :
    ∃ ts', (runHistory ε cs F).map Prod.fst = some ts' ∧ ts = ts'.map (· + s) := by
  rw [runHistory_delay, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q.1, by rw [hq]; rfl, rfl⟩

/-! ### Lists of slots -/

/-- A weaker condition at the slot number `k`. -/
lemma forall₂_of_modify {α β : Type*} {R : α → β → Prop} {f : β → β} (hf : ∀ a b, R a (f b) → R a b) {as : List α}
    {bs : List β} {k : ℕ} (h : List.Forall₂ R as (bs.modify k f)) : List.Forall₂ R as bs := by
  induction bs generalizing as k with
  | nil => simpa using h
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [List.modify_zero_cons] at h
      cases h with
      | cons h1 h2 => exact .cons (hf _ _ h1) h2
    | succ k =>
      simp only [List.modify_succ_cons] at h
      cases h with
      | cons h1 h2 => exact .cons h1 (ih h2)

/-- The condition at the slot number `k`. -/
lemma exists_of_modify {α β : Type*} {R : α → β → Prop} {f : β → β} {as : List α} {bs : List β} {k : ℕ}
    (hk : k < bs.length) (h : List.Forall₂ R as (bs.modify k f)) : ∃ a b, as[k]? = some a ∧ R a (f b) := by
  induction bs generalizing as k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [List.modify_zero_cons] at h
      cases h with
      | cons h1 h2 => exact ⟨_, b, rfl, h1⟩
    | succ k =>
      simp only [List.modify_succ_cons] at h
      cases h with
      | cons h1 h2 =>
        obtain ⟨a, b', h3, h4⟩ := ih (by simpa using hk) h2
        exact ⟨a, b', by simpa using h3, h4⟩

/-- A condition for the members of the second list. -/
lemma forall₂_imp_of_mem {α β : Type*} {R R' : α → β → Prop} {as : List α} {bs : List β}
    (hR : ∀ a, ∀ b ∈ bs, R a b → R' a b) (h : List.Forall₂ R as bs) : List.Forall₂ R' as bs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih =>
    exact .cons (hR _ _ List.mem_cons_self h1) (ih fun a b hb => hR a b (List.mem_cons_of_mem _ hb))

/-- The slots `cs` with the mark `(u, w]` at the slot number `k`. -/
abbrev markSlots (u w : ℝ) (k : ℕ) (cs : List (Slot ι × ι × ι × Bool)) : List (Slot ι × ι × ι × Bool) :=
  cs.modify k fun c => (c.1.restrict (Ioc u w), c.2)

omit [DecidableEq ι] [Fintype ι] in
lemma map_snd_markSlots (u w : ℝ) (k : ℕ) (cs : List (Slot ι × ι × ι × Bool)) :
    (markSlots u w k cs).map Prod.snd = cs.map Prod.snd := by
  induction cs generalizing k with
  | nil => simp
  | cons c cs ih =>
    cases k with
    | zero => simp
    | succ k => simpa using ih k

omit [DecidableEq ι] [Fintype ι] in
lemma measurableSet_markSlots (u w : ℝ) (k : ℕ) {cs : List (Slot ι × ι × ι × Bool)}
    (hcs : ∀ c ∈ cs, MeasurableSet c.1.window) : ∀ c ∈ markSlots u w k cs, MeasurableSet c.1.window := by
  induction cs generalizing k with
  | nil => simp
  | cons c cs ih =>
    have h1 := hcs c List.mem_cons_self
    have h2 := fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
    cases k with
    | zero =>
      simp only [List.modify_zero_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨h1.inter measurableSet_Ioc, h2⟩
    | succ k =>
      simp only [List.modify_succ_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨h1, ih k h2⟩

omit [Fintype ι] in
/-- If the flights delayed by `s ∈ [0, τ]` realize the marked history, then the flights realize the history with the wide
windows. -/
lemma historyWeight_wide {ε τ u w : ℝ} {cs : List (Slot ι × ι × ι × Bool)} {V : Slot ι × ι × ι × Bool → Slot ι}
    (hV : ∀ c ∈ cs, ∀ s ∈ Icc 0 τ, ∀ t', t' + s ∈ c.1.window → t' ∈ (V c).window) {k : ℕ} {t s : ℝ} (hs : s ∈ Icc 0 τ)
    {F : ι → Phase} (h : historyWeight ε (markSlots u w k cs) t (fun l => delay s (F l)) = 1) :
    historyWeight ε (cs.map fun c => (V c, c.2)) (t - τ) F = 1 := by
  rw [historyWeight_eq_one_iff, map_snd_markSlots] at h
  obtain ⟨ts, h1, h2, h3⟩ := h
  obtain ⟨ts', h4, rfl⟩ := runHistory_delay_times h1
  rw [historyWeight_eq_one_iff]
  refine ⟨ts', ?_, ?_, ?_⟩
  · rw [List.map_map]
    exact h4
  · obtain ⟨h5, h6⟩ := List.pairwise_cons.1 h2
    refine List.pairwise_cons.2 ⟨fun t' ht' => ?_, ?_⟩
    · have h7 := h5 (t' + s) (List.mem_map_of_mem ht')
      have h8 := hs.2
      linarith
    · simpa [List.pairwise_map] using h6
  · have h5 := forall₂_of_modify (fun a b hab => hab.1) h3
    rw [List.forall₂_map_left_iff] at h5
    rw [List.forall₂_map_right_iff]
    exact forall₂_imp_of_mem (fun a c hc hac => hV c hc s hs a hac) h5

omit [Fintype ι] in
/-- The delays for which the marked contact lies in `(u, w]` have length at most `w - u`. -/
lemma volume_marked_le {ε u w : ℝ} {cs : List (Slot ι × ι × ι × Bool)} {k : ℕ} (hk : k < cs.length) (t : ℝ)
    (F : ι → Phase) :
    volume {s : ℝ | historyWeight ε (markSlots u w k cs) t (fun l => delay s (F l)) = 1} ≤ ENNReal.ofReal (w - u) := by
  by_cases h0 : ∃ ts a, (runHistory ε (cs.map Prod.snd) F).map Prod.fst = some ts ∧ ts[k]? = some a
  · obtain ⟨ts, a, h1, h2⟩ := h0
    have hsub : {s : ℝ | historyWeight ε (markSlots u w k cs) t (fun l => delay s (F l)) = 1} ⊆
        Ioc (u - a) (w - a) := by
      intro s hs
      rw [mem_ofPred_eq, historyWeight_eq_one_iff, map_snd_markSlots] at hs
      obtain ⟨ts', h3, -, h5⟩ := hs
      obtain ⟨ts'', h6, rfl⟩ := runHistory_delay_times h3
      obtain rfl : ts = ts'' := Option.some.inj (h1.symm.trans h6)
      obtain ⟨a', c, h7, h8⟩ := exists_of_modify hk h5
      rw [List.getElem?_map, h2, Option.map_some, Option.some.injEq] at h7
      subst h7
      exact ⟨by linarith [h8.2.1], by linarith [h8.2.2]⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [Real.volume_Ioc]
    congr 1
    ring
  · have hempty : {s : ℝ | historyWeight ε (markSlots u w k cs) t (fun l => delay s (F l)) = 1} = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => h0 ?_
      rw [mem_ofPred_eq, historyWeight_eq_one_iff, map_snd_markSlots] at hs
      obtain ⟨ts', h3, -, h5⟩ := hs
      obtain ⟨ts'', h6, rfl⟩ := runHistory_delay_times h3
      obtain ⟨a', c, h7, -⟩ := exists_of_modify hk h5
      rw [List.getElem?_map, Option.map_eq_some_iff] at h7
      obtain ⟨a, h8, -⟩ := h7
      exact ⟨ts'', a, h6, h8⟩
    rw [hempty, measure_empty]
    exact zero_le

/-! ### Links -/

omit [DecidableEq ι] [Fintype ι] in
/-- The product of the indicators of the links. -/
lemma linkProd_indicator (A : ι × ι → Set Vec3) (ls : List (ι × ι)) (F : ι → Phase) :
    linkProd (ls.map fun e => (e.1, e.2, (A e).indicator 1)) F =
      {F : ι → Phase | ∀ e ∈ ls, (F e.1).1 - (F e.2).1 ∈ A e}.indicator 1 F := by
  induction ls with
  | nil => simp [linkProd]
  | cons e ls ih =>
    have h : linkProd ((e :: ls).map fun e => (e.1, e.2, (A e).indicator 1)) F =
        (A e).indicator 1 ((F e.1).1 - (F e.2).1) * linkProd (ls.map fun e => (e.1, e.2, (A e).indicator 1)) F := by
      simp only [linkProd, List.map_cons, List.prod_cons]
    rw [h, ih]
    by_cases h1 : (F e.1).1 - (F e.2).1 ∈ A e
    · have h2 : F ∈ {F : ι → Phase | ∀ e' ∈ e :: ls, (F e'.1).1 - (F e'.2).1 ∈ A e'} ↔
          F ∈ {F : ι → Phase | ∀ e' ∈ ls, (F e'.1).1 - (F e'.2).1 ∈ A e'} :=
        List.forall_mem_cons.trans (and_iff_right h1)
      rw [indicator_of_mem h1, Pi.one_apply, one_mul]
      by_cases h3 : F ∈ {F : ι → Phase | ∀ e' ∈ ls, (F e'.1).1 - (F e'.2).1 ∈ A e'}
      · rw [indicator_of_mem h3, indicator_of_mem (h2.2 h3)]
      · rw [indicator_of_notMem h3, indicator_of_notMem fun h4 => h3 (h2.1 h4)]
    · rw [indicator_of_notMem h1, zero_mul, indicator_of_notMem]
      exact fun h2 => h1 (h2 e List.mem_cons_self)

omit [DecidableEq ι] [Fintype ι] in
/-- The product of the indicators is one if and only if all links hold. -/
lemma linkProd_eq_one_iff (A : ι × ι → Set Vec3) (ls : List (ι × ι)) (F : ι → Phase) :
    linkProd (ls.map fun e => (e.1, e.2, (A e).indicator 1)) F = 1 ↔ ∀ e ∈ ls, (F e.1).1 - (F e.2).1 ∈ A e := by
  rw [linkProd_indicator]
  by_cases h : F ∈ {F : ι → Phase | ∀ e ∈ ls, (F e.1).1 - (F e.2).1 ∈ A e}
  · rw [indicator_of_mem h]
    exact iff_of_true rfl h
  · rw [indicator_of_notMem h]
    exact iff_of_false zero_ne_one h

omit [DecidableEq ι] [Fintype ι] in
/-- The relative speed of a link is at most the sum of the relative speeds. -/
lemma le_linkSpeed {ls : List (ι × ι)} {e : ι × ι} (he : e ∈ ls) (v : ι → Vec3) :
    norm3 (sub3 (v e.1) (v e.2)) ≤ linkSpeed ls v := by
  unfold linkSpeed
  induction ls with
  | nil => simp at he
  | cons e' ls ih =>
    have h0 : 0 ≤ (ls.map fun e => norm3 (sub3 (v e.1) (v e.2))).sum :=
      List.sum_nonneg fun a ha => by
        obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
        exact ChordToolsAux.norm3_nonneg _
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 he with rfl | he
    · linarith
    · linarith [ih he, ChordToolsAux.norm3_nonneg (sub3 (v e'.1) (v e'.2))]

/-- A ball that has moved by `s c` lies in the ball of twice the radius around the grid time below `s`. -/
lemma mem_grid_ball {ρ S s : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) {d c : Vec3} (hc : norm3 c ≤ S)
    (hd : norm3 (d - s • c) ≤ ρ) :
    d ∈ Metric.closedBall (((ChordToolsAux.gridIndex S ρ s : ℝ) * (ρ / S)) • c) (2 * ρ) := by
  have h1 : ‖d - s • c‖ ≤ ρ := (ChordToolsAux.norm_le_norm3 _).trans hd
  have h2 : ‖s • c - ((ChordToolsAux.gridIndex S ρ s : ℝ) * (ρ / S)) • c‖ ≤ ρ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (ChordToolsAux.norm_le_norm3 _) (abs_nonneg _)).trans
      (ChordToolsAux.abs_sub_grid_mul_le hρ hs (ChordToolsAux.norm3_nonneg _) hc)
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (s • c) _).trans ?_
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- If the flights delayed by `s ∈ [0, τ]` satisfy the links, then the flights satisfy the links of one grid time. -/
lemma exists_gridLinks {ρ τ s : ℝ} (hρ : 0 < ρ) (hs : s ∈ Icc 0 τ) (ls : List (ι × ι)) (v y x : ι → Vec3)
    (h : linkProd (physLinks ρ ls) (fun l => delay s (place v y x l)) = 1) :
    ∃ j ∈ Finset.range (⌊τ * linkSpeed ls v / ρ⌋₊ + 1), linkProd (gridLinks ρ ls v j) (place v y x) = 1 := by
  have hS0 : 0 ≤ linkSpeed ls v := List.sum_nonneg fun a ha => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
    exact ChordToolsAux.norm3_nonneg _
  have h1 : ∀ e ∈ ls, norm3 ((delay s (place v y x e.1)).1 - (delay s (place v y x e.2)).1) ≤ ρ :=
    (linkProd_eq_one_iff (fun _ => {y | norm3 y ≤ ρ}) ls _).1 h
  refine ⟨ChordToolsAux.gridIndex (linkSpeed ls v) ρ s, ?_, ?_⟩
  · refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
    have := hs.2
    gcongr
  · refine (linkProd_eq_one_iff (fun e => Metric.closedBall
      (((ChordToolsAux.gridIndex (linkSpeed ls v) ρ s : ℝ) * (ρ / linkSpeed ls v)) • (v e.1 - v e.2)) (2 * ρ)) ls _).2
        fun e he => mem_grid_ball hρ hs.1 (le_linkSpeed he v) ?_
    convert h1 e he using 2
    simp only [place, delay, smul_sub]
    abel

lemma measurable_norm3 : Measurable norm3 := by
  unfold norm3 normSq3 dot3
  fun_prop

omit [DecidableEq ι] [Fintype ι] in
lemma measurable_physLinks (ρ : ℝ) (ls : List (ι × ι)) : Measurable (linkProd (physLinks ρ ls)) := by
  refine measurable_linkProd fun e he => ?_
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
  exact measurable_one.indicator (measurableSet_le measurable_norm3 measurable_const)

omit [DecidableEq ι] [Fintype ι] in
lemma measurable_gridLinks (ρ : ℝ) (ls : List (ι × ι)) (v : ι → Vec3) (j : ℕ) :
    Measurable (linkProd (gridLinks ρ ls v j)) := by
  refine measurable_linkProd fun e he => ?_
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
  exact measurable_one.indicator Metric.isClosed_closedBall.measurableSet

omit [DecidableEq ι] [Fintype ι] in
lemma physLinks_zero_or_one (ρ : ℝ) (ls : List (ι × ι)) (F : ι → Phase) :
    linkProd (physLinks ρ ls) F = 0 ∨ linkProd (physLinks ρ ls) F = 1 := by
  rw [physLinks, linkProd_indicator fun _ => {y | norm3 y ≤ ρ}]
  exact (indicator_eq_zero_or_self _ _ _).imp id id

omit [DecidableEq ι] [Fintype ι] in
/-- A common translation of all lines does not change the weights of the links. -/
lemma linkProd_translate (l₀ : ι) (z : Vec3) (ls : List (WLink ι)) (F : ι → Phase) :
    linkProd ls (translateBy (fun _ => l₀) (fun _ => z) F) = linkProd ls F := by
  simp only [linkProd, translateBy, add_sub_add_right_eq_sub]

omit [Fintype ι] in
lemma measurable_historyWeight_right [Countable ι] (ε : ℝ) {cs : List (Slot ι × ι × ι × Bool)}
    (hcs : ∀ c ∈ cs, MeasurableSet c.1.window) (t : ℝ) : Measurable (historyWeight ε cs t) :=
  (measurable_historyWeight ε hcs).comp (measurable_const.prodMk measurable_id)

/-- At the start all lines except `l₀` are integrated. -/
lemma compIntegral_id (l₀ : ι) (Φ : (ι → Phase) → ℝ≥0∞) (v y X₀ : ι → Vec3) :
    compIntegral l₀ id Φ (place v y 0) X₀ =
      (∫⋯∫⁻_Finset.univ.erase l₀, (fun x => Φ (place v y x)) ∂fun _ => (volume : Measure Vec3)) X₀ := by
  simp only [compIntegral, freeComps, Finset.image_id, translateBy_place, id]

/-- A function with the values zero and one is the indicator of a set. -/
lemma eq_indicator {α : Type*} {f : α → ℝ≥0∞} (hf : ∀ x, f x = 0 ∨ f x = 1) : f = {x | f x = 1}.indicator 1 := by
  funext x
  by_cases h : f x = 1
  · rw [indicator_of_mem (s := {x | f x = 1}) h, h, Pi.one_apply]
  · rw [indicator_of_notMem (s := {x | f x = 1}) h]
    exact (hf x).resolve_right h

end ChordAux

set_option linter.unusedVariables false in
/-- **The chord integral for a marked contact.** The slot number `k` is marked by `(u, w]`. The windows `V` contain
all times that a delay `s ∈ [0, τ]` moves into the windows of `cs`. -/
theorem compIntegral_marked_le {ε τ ρ u w : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (huw : u ≤ w) (l₀ : ι)
    (cs : List (Slot ι × ι × ι × Bool)) (hcs : ∀ c ∈ cs, MeasurableSet c.1.window)
    (V : Slot ι × ι × ι × Bool → Slot ι) (hVm : ∀ c ∈ cs, MeasurableSet (V c).window)
    (hV : ∀ c ∈ cs, ∀ s ∈ Icc 0 τ, ∀ t', t' + s ∈ c.1.window → t' ∈ (V c).window) {k : ℕ} (hk : k < cs.length)
    (ls : List (ι × ι)) (t : ℝ) (v y X₀ : ι → Vec3) :
    compIntegral l₀ id (fun F => linkProd (physLinks ρ ls) F *
        historyWeight ε (cs.modify k fun c => (c.1.restrict (Ioc u w), c.2)) t F) (place v y 0) X₀ ≤
      ENNReal.ofReal ((w - u) / τ) * ∑ j ∈ Finset.range (⌊τ * linkSpeed ls v / ρ⌋₊ + 1),
        compIntegral l₀ id (fun F => linkProd (gridLinks ρ ls v j) F *
          historyWeight ε (cs.map fun c => (V c, c.2)) (t - τ) F) (place v y 0) X₀ := by
  set Φ : (ι → Phase) → ℝ≥0∞ := fun F => linkProd (physLinks ρ ls) F * historyWeight ε (markSlots u w k cs) t F with hΦ
  set Ψ : ℕ → (ι → Phase) → ℝ≥0∞ := fun j F => linkProd (gridLinks ρ ls v j) F *
    historyWeight ε (cs.map fun c => (V c, c.2)) (t - τ) F with hΨ
  set N : Finset ℕ := Finset.range (⌊τ * linkSpeed ls v / ρ⌋₊ + 1) with hN
  have hΦm : Measurable Φ :=
    (measurable_physLinks ρ ls).mul (measurable_historyWeight_right ε (measurableSet_markSlots u w k hcs) t)
  have hVm' : ∀ c ∈ cs.map fun c => (V c, c.2), MeasurableSet c.1.window := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact hVm c' hc'
  have hΨm : ∀ j, Measurable (Ψ j) := fun j =>
    (measurable_gridLinks ρ ls v j).mul (measurable_historyWeight_right ε hVm' (t - τ))
  have hone : ∀ F, Φ F = 1 → linkProd (physLinks ρ ls) F = 1 ∧ historyWeight ε (markSlots u w k cs) t F = 1 := by
    intro F hF
    rcases physLinks_zero_or_one ρ ls F with h | h
    · simp [hΦ, h] at hF
    · exact ⟨h, by simpa [hΦ, h] using hF⟩
  have h01 : ∀ F, Φ F = 0 ∨ Φ F = 1 := by
    intro F
    rcases physLinks_zero_or_one ρ ls F with h | h
    · exact Or.inl (by simp [hΦ, h])
    · simpa [hΦ, h] using historyWeight_zero_or_one ε (markSlots u w k cs) t F
  set E : Set (ι → Vec3) := {x | Φ (place v y x) = 1} with hE
  set D : Set (ι → Vec3) := ⋃ j ∈ N, {x | Ψ j (place v y x) = 1} with hD
  have hEm : MeasurableSet E := (hΦm.comp (measurable_place v y)) (measurableSet_singleton 1)
  have hDm : MeasurableSet D := Finset.measurableSet_biUnion _ fun j _ =>
    ((hΨm j).comp (measurable_place v y)) (measurableSet_singleton 1)
  have hinv : ∀ (x : ι → Vec3) (z : Vec3), x ∈ E → (fun l => x l + z) ∈ E := by
    intro x z hx
    rw [hE, mem_ofPred_eq, place_add l₀]
    simp only [hΦ, linkProd_translate, historyWeight_translate]
    exact hx
  have hsweep : ∀ x : ι → Vec3, ∀ s ∈ Icc 0 τ, (fun l => x l - s • v l) ∈ E → x ∈ D := by
    intro x s hs hx
    rw [hE, mem_ofPred_eq, place_delay] at hx
    obtain ⟨h1, h2⟩ := hone _ hx
    obtain ⟨j, hj, h3⟩ := exists_gridLinks hρ hs ls v y x h1
    refine mem_iUnion₂.2 ⟨j, hj, ?_⟩
    simp only [hΨ, mem_ofPred_eq, h3, historyWeight_wide hV hs h2, one_mul]
  have hmark : ∀ x : ι → Vec3, volume {s : ℝ | (fun l => x l - s • v l) ∈ E} ≤ ENNReal.ofReal (w - u) := by
    intro x
    refine (measure_mono fun s hs => ?_).trans (volume_marked_le (ε := ε) hk t (place v y x))
    rw [mem_ofPred_eq, hE, mem_ofPred_eq, place_delay] at hs
    exact (hone _ hs).2
  have hcover : D.indicator 1 ≤ fun x => ∑ j ∈ N, Ψ j (place v y x) := by
    intro x
    by_cases hx : x ∈ D
    · obtain ⟨j, hj, h1⟩ := mem_iUnion₂.1 hx
      rw [indicator_of_mem hx, Pi.one_apply]
      exact (ge_of_eq h1).trans (Finset.single_le_sum (f := fun j => Ψ j (place v y x)) (fun _ _ => zero_le) hj)
    · rw [indicator_of_notMem hx]
      exact zero_le
  calc compIntegral l₀ id Φ (place v y 0) X₀
      = (∫⋯∫⁻_Finset.univ.erase l₀, E.indicator 1 ∂fun _ => (volume : Measure Vec3)) X₀ := by
        rw [compIntegral_id, eq_indicator fun x => h01 (place v y x)]
    _ ≤ ENNReal.ofReal ((w - u) / τ) *
          (∫⋯∫⁻_Finset.univ.erase l₀, D.indicator 1 ∂fun _ => (volume : Measure Vec3)) X₀ :=
        lmarginal_chord_le l₀ v hτ hEm hDm hinv hsweep hmark X₀
    _ ≤ ENNReal.ofReal ((w - u) / τ) * compIntegral l₀ id (fun F => ∑ j ∈ N, Ψ j F) (place v y 0) X₀ := by
        rw [compIntegral_id]
        gcongr
        exact lmarginal_mono hcover X₀
    _ = _ := by rw [compIntegral_sum l₀ id N hΨm]

end HardSphereFluctuations.Proofs.Kinetic
