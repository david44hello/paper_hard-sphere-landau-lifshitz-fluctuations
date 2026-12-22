-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Components
public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Contact

@[expose] public section

/-!
# The sum over the diagrams as a sum over shapes and contacts

The shape of a diagram is given by its lines and its links. For a fixed shape the sum over the contacts is at most
the sum over the numbers `e i ≤ n i + K` of the contacts in the slabs of `historySum`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {L r : ℕ}

namespace RegroupAux

/-! ### Sums over the diagrams -/

/-- A diagram as a nested tuple: the fresh lines, the first slabs, the links and the contacts. -/
def diagramEquiv (L r : ℕ) :
    (Σ fresh : Fin L → ℕ, ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) → Fin L) ×
      List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i))) ×
      (Fin L → List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × Bool))) ≃
      Diagram L r where
  toFun p := ⟨p.1, p.2.1, p.2.2.2, p.2.2.1⟩
  invFun G := ⟨G.fresh, G.birth, G.links, G.contacts⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The sum over all diagrams as an iterated sum. -/
lemma tsum_diagram (f : Diagram L r → ℝ≥0∞) :
    ∑' G, f G = ∑' (fresh : Fin L → ℕ) (birth : (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) → Fin L)
      (links : List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i))))
      (c : Fin L → List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × Bool)),
      f ⟨fresh, birth, c, links⟩ := by
  rw [← (diagramEquiv L r).tsum_eq f, ENNReal.tsum_sigma']
  refine tsum_congr fun fresh => ?_
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun birth => ?_
  rw [ENNReal.tsum_prod']
  rfl

open Classical in
/-- A sum over a subtype is a sum with an indicator. -/
lemma tsum_subtype_ite {α : Type*} (P : α → Prop) (f : α → ℝ≥0∞) :
    ∑' x : {x // P x}, f x.1 = ∑' x, if P x then f x else 0 := by
  rw [show (∑' x : {x // P x}, f x.1) = ∑' x, Set.indicator {x | P x} f x from tsum_subtype {x | P x} f]
  refine tsum_congr fun x => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

open Classical in
/-- A sum over all elements with an indicator of a finite set. -/
lemma tsum_ite_mem {α : Type*} (S : Finset α) (f : α → ℝ≥0∞) :
    ∑' x, (if x ∈ S then f x else 0) = ∑ x ∈ S, f x := by
  rw [tsum_eq_sum (s := S) fun x hx => ite_eq_right hx]
  exact Finset.sum_congr rfl fun x hx => ite_eq_left hx

/-! ### The names of the components after a list of links -/

section Names

variable {ι : Type*} [DecidableEq ι]

/-- Lines with one name keep one name. -/
lemma linkComp_congr (l₀ : ι) (ls : List (ι × ι)) {comp : ι → ι} {l l' : ι} (h : comp l = comp l') :
    linkComp l₀ ls comp l = linkComp l₀ ls comp l' := by
  induction ls generalizing comp with
  | nil => exact h
  | cons e ls ih => exact ih (mergeComp_congr l₀ h e.1 e.2)

/-- The two lines of a link get one name. -/
lemma linkComp_eq_of_mem (l₀ : ι) {ls : List (ι × ι)} {e : ι × ι} (he : e ∈ ls) (comp : ι → ι) :
    linkComp l₀ ls comp e.1 = linkComp l₀ ls comp e.2 := by
  induction ls generalizing comp with
  | nil => simp at he
  | cons e' ls ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact linkComp_congr l₀ ls (mergeComp_eq l₀ comp e.1 e.2)
    · exact ih he _

lemma linkComp_append (l₀ : ι) (ls ls' : List (ι × ι)) (comp : ι → ι) :
    linkComp l₀ (ls ++ ls') comp = linkComp l₀ ls' (linkComp l₀ ls comp) := by
  induction ls generalizing comp with
  | nil => rfl
  | cons e ls ih => exact ih _

/-- Lines that are connected by the links of a list have one name after it. -/
lemma linkComp_eq_of_eqvGen (l₀ : ι) {ls : List (ι × ι)} {R : ι → ι → Prop} (hR : ∀ a b, R a b → (a, b) ∈ ls)
    (comp : ι → ι) {l l' : ι} (h : Relation.EqvGen R l l') : linkComp l₀ ls comp l = linkComp l₀ ls comp l' := by
  induction h with
  | rel a b hab => exact linkComp_eq_of_mem l₀ (hR a b hab) comp
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The pairs of lines of a list of contacts. -/
def pairs (cs : List (ι × ι × Bool)) : List (ι × ι) := cs.map fun c => (c.1, c.2.1)

end Names

/-! ### The sum over the contacts for a word of slots -/

section Words

variable {ι : Type*} [DecidableEq ι]

/-- Each contact is between two lines of its slot. -/
def Allowed (w : List (Slot ι)) (cs : List (ι × ι × Bool)) : Prop :=
  List.Forall₂ (fun σ c => c.1 ∈ σ.lines ∧ c.2.1 ∈ σ.lines) w cs

open Classical in
/-- The weight of the contacts `cs` in the slots `w`, if they are allowed and connect all lines. -/
noncomputable def historyTerm (ε : ℝ) (l₀ : ι) (w : List (Slot ι)) (comp : ι → ι) (t : ℝ) (F : ι → Phase)
    (cs : List (ι × ι × Bool)) : ℝ≥0∞ :=
  if Allowed w cs ∧ ∀ l, linkComp l₀ (pairs cs) comp l = linkComp l₀ (pairs cs) comp l₀ then
    historyWeight ε (w.zip cs) t F else 0

lemma afterContact_mono (ε : ℝ) (σ : Slot ι) (c : ι × ι × Bool) {Φ Φ' : ℝ → (ι → Phase) → ℝ≥0∞}
    (h : ∀ t F, Φ t F ≤ Φ' t F) (t : ℝ) (F : ι → Phase) : afterContact ε σ c Φ t F ≤ afterContact ε σ c Φ' t F := by
  unfold afterContact
  cases contactStep ε c F with
  | none => exact le_rfl
  | some p =>
    simp only [Option.elim_some]
    split_ifs
    · exact h _ _
    · exact le_rfl

lemma afterContact_tsum {J : Type*} (ε : ℝ) (σ : Slot ι) (c : ι × ι × Bool) (Φ : J → ℝ → (ι → Phase) → ℝ≥0∞) (t : ℝ)
    (F : ι → Phase) :
    ∑' j, afterContact ε σ c (Φ j) t F = afterContact ε σ c (fun t' F' => ∑' j, Φ j t' F') t F := by
  unfold afterContact
  cases contactStep ε c F with
  | none => simp
  | some p =>
    simp only [Option.elim_some]
    split_ifs
    · rfl
    · simp

/-- The first contact of a term. -/
lemma historyTerm_cons_le (ε : ℝ) (l₀ : ι) (σ : Slot ι) (w : List (Slot ι)) (comp : ι → ι) (t : ℝ) (F : ι → Phase)
    (c : ι × ι × Bool) (cs : List (ι × ι × Bool)) :
    historyTerm ε l₀ (σ :: w) comp t F (c :: cs) ≤
      afterContact ε σ c (fun t' F' => historyTerm ε l₀ w (mergeComp l₀ comp c.1 c.2.1) t' F' cs) t F := by
  by_cases h : Allowed (σ :: w) (c :: cs) ∧
      ∀ l, linkComp l₀ (pairs (c :: cs)) comp l = linkComp l₀ (pairs (c :: cs)) comp l₀
  · rw [historyTerm, ite_eq_left h]
    refine afterContact_mono ε σ c (fun t' F' => ?_) t F
    rw [historyTerm, ite_eq_left ⟨(List.forall₂_cons.1 h.1).2, h.2⟩]
    exact le_rfl
  · rw [historyTerm, ite_eq_right h]
    exact zero_le

/-- The first contact of a term that is not zero is between two lines of the first slot. -/
lemma historyTerm_cons_eq_zero (ε : ℝ) (l₀ : ι) (σ : Slot ι) (w : List (Slot ι)) (comp : ι → ι) (t : ℝ) (F : ι → Phase)
    {c : ι × ι × Bool} (hc : c ∉ σ.lines ×ˢ σ.lines ×ˢ (Finset.univ : Finset Bool)) (cs : List (ι × ι × Bool)) :
    historyTerm ε l₀ (σ :: w) comp t F (c :: cs) = 0 := by
  refine ite_eq_right fun h => hc ?_
  have h1 := (List.forall₂_cons.1 h.1).1
  exact Finset.mem_product.2 ⟨h1.1, Finset.mem_product.2 ⟨h1.2, Finset.mem_univ _⟩⟩

/-- A sum over lists that vanishes on the empty list is a sum over the first element and the rest. -/
lemma tsum_list_eq {α : Type*} {f : List α → ℝ≥0∞} (h0 : f [] = 0) : ∑' cs, f cs = ∑' (c) (cs), f (c :: cs) := by
  have hinj : Function.Injective fun p : α × List α => p.1 :: p.2 := by
    rintro ⟨a, as⟩ ⟨b, bs⟩ h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    exact Prod.ext h1 h2
  have hsup : Function.support f ⊆ Set.range fun p : α × List α => p.1 :: p.2 := by
    intro cs hcs
    cases cs with
    | nil => exact absurd h0 hcs
    | cons c cs => exact ⟨(c, cs), rfl⟩
  rw [← hinj.tsum_eq hsup, ENNReal.tsum_prod']

/-- **The sum over all allowed contacts for a word of slots.** -/
theorem tsum_historyTerm_le [Fintype ι] (ε : ℝ) (l₀ : ι) (w : List (Slot ι)) (comp : ι → ι) (t : ℝ) (F : ι → Phase) :
    ∑' cs, historyTerm ε l₀ w comp t F cs ≤ historySum ε l₀ w comp t F := by
  classical
  induction w generalizing comp t F with
  | nil =>
    have h0 : ∀ cs, cs ≠ [] → historyTerm ε l₀ [] comp t F cs = 0 := fun cs hcs =>
      ite_eq_right fun h => hcs (List.forall₂_nil_left_iff.1 h.1)
    rw [tsum_eq_single [] h0]
    unfold historyTerm
    split_ifs with h
    · rw [historySum, ite_eq_left (show ∀ l, comp l = comp l₀ from h.2)]
      exact le_rfl
    · exact zero_le
  | cons σ w ih =>
    have h0 : historyTerm ε l₀ (σ :: w) comp t F [] = 0 :=
      ite_eq_right fun h => by have := List.Forall₂.length_eq h.1; simp at this
    rw [tsum_list_eq h0, historySum, ← tsum_ite_mem]
    refine ENNReal.tsum_le_tsum fun c => ?_
    split_ifs with hc
    · refine (ENNReal.tsum_le_tsum fun cs => historyTerm_cons_le ε l₀ σ w comp t F c cs).trans ?_
      rw [afterContact_tsum]
      exact afterContact_mono ε σ c (fun t' F' => ih _ t' F') t F
    · simp only [historyTerm_cons_eq_zero ε l₀ σ w comp t F hc, tsum_zero, le_refl]

end Words

/-! ### Lists of lists -/

section Lists

variable {α β γ : Type*}

/-- Lists of known lengths are determined by their concatenation. -/
lemma flatMap_inj {c c' : α → List β} {l : List α} (hlen : ∀ i ∈ l, (c i).length = (c' i).length)
    (h : l.flatMap c = l.flatMap c') : ∀ i ∈ l, c i = c' i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (hlen j List.mem_cons_self)
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact h1
    · exact ih (fun i hi => hlen i (List.mem_cons_of_mem _ hi)) h2 i hi

/-- The word of the blocks and the concatenation of the lists have equal lengths. -/
lemma length_flatMap_replicate (σ : α → γ) (c : α → List β) (l : List α) :
    (l.flatMap fun i => List.replicate (c i).length (σ i)).length = (l.flatMap c).length := by
  simp [List.length_flatMap]

lemma zip_replicate_length (a : γ) (l : List β) : (List.replicate l.length a).zip l = l.map fun x => (a, x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons, ih]

/-- Each element of the concatenation with its block. -/
lemma zip_flatMap (σ : α → γ) (c : α → List β) (l : List α) :
    (l.flatMap fun i => List.replicate (c i).length (σ i)).zip (l.flatMap c) =
      l.flatMap fun i => (c i).map fun x => (σ i, x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.flatMap_cons]
    rw [List.zip_append (by simp), ih, zip_replicate_length]

end Lists

/-- The numbers of the contacts in the slabs and the list of all contacts determine the contacts. -/
lemma injective_lengths_flatMap {β : Type*} : Function.Injective fun c : Fin L → List β =>
    ((fun i => (c i).length : Fin L → ℕ), (List.finRange L).flatMap c) := by
  intro c c' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact funext fun i => flatMap_inj (fun j _ => congrFun h1 j) h2 i (List.mem_finRange i)

/-! ### The contacts of a retained diagram -/

section Retained

variable (G : Diagram L r)

/-- The slots do not depend on the contacts. -/
lemma slot_withContacts (W : Fin L → Set ℝ) (c : G.Contacts) (i : Fin L) :
    (G.withContacts c).slot W i = G.slot W i := by
  classical
  simp only [Diagram.slot, Diagram.isPresent_withContacts]

/-- The contacts of a diagram with their slots, as a word of slots and a list of contacts. -/
lemma slotted_withContacts (W : Fin L → Set ℝ) (c : G.Contacts) :
    (G.withContacts c).slotted W =
      (blockWord (G.slot W) fun i => (c i).length).zip ((List.finRange L).flatMap c) := by
  rw [blockWord, zip_flatMap, Diagram.slotted, Diagram.timeline, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  exact Prod.ext (slot_withContacts G W c i) rfl

variable {G} {K : ℕ} {c : G.Contacts}

lemma lengths_mem (h : (G.withContacts c).IsRetained K) :
    (fun i => (c i).length) ∈ Fintype.piFinset fun i => Finset.range (G.lineCount i + K + 1) := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
  rw [← G.lineCount_withContacts c i]
  exact h.contacts_le i

lemma allowed_of_isRetained (h : (G.withContacts c).IsRetained K) (W : Fin L → Set ℝ) :
    Allowed (blockWord (G.slot W) fun i => (c i).length) ((List.finRange L).flatMap c) := by
  classical
  refine List.forall₂_iff_zip.2 ⟨length_flatMap_replicate _ _ _, fun {σ x} hx => ?_⟩
  rw [blockWord, zip_flatMap] at hx
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hx
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 hi
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hyx
  obtain ⟨h1, h2, _⟩ := h.contacts_present i y hy
  exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (G.isPresent_withContacts c i _).1 h1⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (G.isPresent_withContacts c i _).1 h2⟩⟩

/-- After the links and all contacts of a retained diagram all lines have one name. -/
lemma linkComp_eq_of_isRetained (h : (G.withContacts c).IsRetained K) (l₀ l l' : G.Line) :
    linkComp l₀ (pairs ((List.finRange L).flatMap c)) (linkComp l₀ G.links id) l =
      linkComp l₀ (pairs ((List.finRange L).flatMap c)) (linkComp l₀ G.links id) l' := by
  rw [← linkComp_append]
  refine linkComp_eq_of_eqvGen l₀ (fun a b hab => List.mem_append.2 ?_) id (h.connected l l')
  rcases hab with hab | ⟨i, s, hs⟩
  · exact Or.inl hab
  · exact Or.inr (List.mem_map.2 ⟨(a, b, s), List.mem_flatMap.2 ⟨i, List.mem_finRange i, hs⟩, rfl⟩)

end Retained

end RegroupAux

open RegroupAux

open Classical in
/-- The sum over the diagrams: first the fresh lines, then the first slabs, the links and the contacts. -/
theorem tsum_diagram_eq (K : ℕ) (Q : Diagram L r → ℝ≥0∞) :
    ∑' G : {G : Diagram L r // G.IsRetained K}, Q G.1 =
      ∑' (fresh : Fin L → ℕ) (birth : (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) → Fin L)
        (links : List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i))))
        (c : Fin L → List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × Bool)),
        if (⟨fresh, birth, c, links⟩ : Diagram L r).IsRetained K then Q ⟨fresh, birth, c, links⟩ else 0 := by
  rw [tsum_subtype_ite (fun G : Diagram L r => G.IsRetained K) Q, tsum_diagram]

/-- Two lines with one name after a merger are connected by the old links and the new one. -/
lemma eqvGen_of_mergeComp {ι : Type*} [DecidableEq ι] (l₀ : ι) {comp : ι → ι} {R : ι → ι → Prop}
    (hR : ∀ l l', comp l = comp l' → Relation.EqvGen R l l') (a b : ι) {l l' : ι}
    (h : mergeComp l₀ comp a b l = mergeComp l₀ comp a b l') :
    Relation.EqvGen (fun x y => R x y ∨ (x = a ∧ y = b)) l l' := by
  have hmono : ∀ l l', comp l = comp l' → Relation.EqvGen (fun x y => R x y ∨ (x = a ∧ y = b)) l l' :=
    fun l l' h => (hR l l' h).mono fun _ _ => Or.inl
  have hab : Relation.EqvGen (fun x y => R x y ∨ (x = a ∧ y = b)) a b := .rel _ _ (Or.inr ⟨rfl, rfl⟩)
  -- the names of the removed and of the kept component are those of `a` and `b`
  have hrk : (removedComp l₀ comp a b = comp a ∧ keptComp l₀ comp a b = comp b) ∨
      (removedComp l₀ comp a b = comp b ∧ keptComp l₀ comp a b = comp a) := by
    unfold removedComp keptComp
    split_ifs <;> simp
  have hconn : ∀ x y, comp x = removedComp l₀ comp a b → comp y = keptComp l₀ comp a b →
      Relation.EqvGen (fun x y => R x y ∨ (x = a ∧ y = b)) x y := by
    intro x y hx hy
    rcases hrk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ((hmono x a (hx.trans h1)).trans _ _ _ hab).trans _ _ _ (hmono b y (hy.trans h2).symm)
    · exact ((hmono x b (hx.trans h1)).trans _ _ _ hab.symm).trans _ _ _ (hmono a y (hy.trans h2).symm)
  unfold mergeComp at h
  split_ifs at h with h1 h2 h2
  · exact hmono l l' (h1.trans h2.symm)
  · exact hconn l l' h1 h.symm
  · exact (hconn l' l h2 h).symm
  · exact hmono l l' h

/-- A list of links in which no link joins two lines that are connected before it. -/
lemma isLinkForest_of_forest {ι : Type*} [DecidableEq ι] (l₀ : ι) {ls : List (ι × ι)} {comp : ι → ι}
    {R : ι → ι → Prop} (hR : ∀ l l', comp l = comp l' → Relation.EqvGen R l l')
    (hls : ∀ (before after : List (ι × ι)) (e : ι × ι), ls = before ++ e :: after →
      ¬ Relation.EqvGen (fun a b => R a b ∨ (a, b) ∈ before) e.1 e.2) : IsLinkForest l₀ ls comp := by
  induction ls generalizing comp R with
  | nil => trivial
  | cons e ls ih =>
    refine ⟨fun h => hls [] ls e rfl ((hR _ _ h).mono fun _ _ => Or.inl), ?_⟩
    refine ih (R := fun x y => R x y ∨ (x = e.1 ∧ y = e.2)) (fun l l' h => eqvGen_of_mergeComp l₀ hR e.1 e.2 h) ?_
    intro before after e' he' h
    refine hls (e :: before) after e' (by rw [he']; rfl) (h.mono fun x y hxy => ?_)
    rcases hxy with (h1 | ⟨h1, h2⟩) | h1
    · exact Or.inl h1
    · exact Or.inr (by rw [h1, h2]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h1)

namespace Diagram

variable (G : Diagram L r)

/-- The number of lines of a slot is the number of lines in the slab. -/
theorem card_slot_lines (W : Fin L → Set ℝ) (i : Fin L) : (G.slot W i).lines.card = G.lineCount i := by
  classical
  rw [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [slot]

/-- The links of a retained diagram join different components. -/
theorem IsRetained.isLinkForest {G : Diagram L r} {K : ℕ} (hG : G.IsRetained K) (l₀ : G.Line) :
    IsLinkForest l₀ G.links id := by
  refine isLinkForest_of_forest l₀ (R := fun _ _ => False) (fun l l' h => by rw [show l = l' from h]; exact .refl _)
    fun before after e he h => hG.links_forest before after e he (h.mono fun x y hxy => ?_)
  exact hxy.resolve_left id

open Classical in
/-- **The sum over the contacts of a fixed shape.** -/
theorem tsum_contacts_le (ε : ℝ) (K : ℕ) (l₀ : G.Line) (W : Fin L → Set ℝ) (t : ℝ) (F : G.Line → Phase) :
    ∑' c : G.Contacts, (if (G.withContacts c).IsRetained K then
        historyWeight ε ((G.withContacts c).slotted W) t F else 0) ≤
      ∑ e ∈ Fintype.piFinset fun i => Finset.range (G.lineCount i + K + 1),
        historySum ε l₀ (blockWord (G.slot W) e) (linkComp l₀ G.links id) t F := by
  set S := Fintype.piFinset fun i => Finset.range (G.lineCount i + K + 1) with hS
  set g : (Fin L → ℕ) × List (G.Line × G.Line × Bool) → ℝ≥0∞ := fun p =>
    if p.1 ∈ S then historyTerm ε l₀ (blockWord (G.slot W) p.1) (linkComp l₀ G.links id) t F p.2 else 0 with hg
  have hterm : ∀ c : G.Contacts, (if (G.withContacts c).IsRetained K then
      historyWeight ε ((G.withContacts c).slotted W) t F else 0) ≤
        g (fun i => (c i).length, (List.finRange L).flatMap c) := by
    intro c
    split_ifs with h
    · rw [slotted_withContacts]
      simp only [hg, historyTerm]
      rw [ite_eq_left (lengths_mem h),
        ite_eq_left ⟨allowed_of_isRetained h W, fun l => linkComp_eq_of_isRetained h l₀ l l₀⟩]
    · exact zero_le
  refine (ENNReal.tsum_le_tsum hterm).trans
    ((ENNReal.tsum_comp_le_tsum_of_injective injective_lengths_flatMap g).trans ?_)
  rw [ENNReal.tsum_prod', ← tsum_ite_mem]
  refine ENNReal.tsum_le_tsum fun e => ?_
  simp only [hg]
  split_ifs
  · exact tsum_historyTerm_le ε l₀ _ _ t F
  · simp

end Diagram

end HardSphereFluctuations.Proofs.Kinetic
