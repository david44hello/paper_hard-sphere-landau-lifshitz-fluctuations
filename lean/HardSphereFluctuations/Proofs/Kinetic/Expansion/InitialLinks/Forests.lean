-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked

@[expose] public section

/-!
# Forests from spanning trees of the classes of a partition

A family of spanning trees, one on each class of a partition, is the same as a forest whose components are the classes.
A forest is written as a list of ordered pairs.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.InitialLinksAux

open scoped BigOperators ENNReal
open Set

variable {V : Type}

/-! ### The union of graphs on the classes -/

/-- The union of graphs on the classes of a partition. -/
def gather (P : Setoid V) (t : ∀ q : Quotient P, SimpleGraph (ClassOf P q)) : SimpleGraph V where
  Adj a b := ∃ (q : Quotient P) (ha : Quotient.mk P a = q) (hb : Quotient.mk P b = q), (t q).Adj ⟨a, ha⟩ ⟨b, hb⟩
  symm := ⟨fun _ _ ⟨q, ha, hb, h⟩ => ⟨q, hb, ha, h.symm⟩⟩
  loopless := ⟨fun _ ⟨q, _, _, h⟩ => (t q).irrefl h⟩

variable {P : Setoid V} {t : ∀ q : Quotient P, SimpleGraph (ClassOf P q)}

theorem gather_adj_coe {q : Quotient P} (x y : ClassOf P q) : (gather P t).Adj x.1 y.1 ↔ (t q).Adj x y := by
  constructor
  · rintro ⟨q', ha, hb, h⟩
    obtain rfl : q' = q := ha.symm.trans x.2
    exact h
  · exact fun h => ⟨q, x.2, y.2, h⟩

theorem gather_injective (P : Setoid V) : Function.Injective (gather P) := by
  intro t t' h
  funext q
  ext x y
  rw [← gather_adj_coe (t := t), h, gather_adj_coe]

/-- Two labels of the same class that are connected in the graph of their class. -/
def ClassReach (t : ∀ q : Quotient P, SimpleGraph (ClassOf P q)) (a b : V) : Prop :=
  ∃ (q : Quotient P) (ha : Quotient.mk P a = q) (hb : Quotient.mk P b = q), (t q).Reachable ⟨a, ha⟩ ⟨b, hb⟩

theorem classReach_of_reachable {G : SimpleGraph V} (h : ∀ a b, G.Adj a b → ClassReach t a b) {a b : V}
    (hab : G.Reachable a b) : ClassReach t a b := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hab
  induction hab with
  | refl => exact ⟨_, rfl, rfl, SimpleGraph.Reachable.refl _⟩
  | tail _ hbc ih =>
    obtain ⟨q, ha, hb, h1⟩ := ih
    obtain ⟨q', hb', hc, h2⟩ := h _ _ hbc
    obtain rfl : q' = q := hb'.symm.trans hb
    exact ⟨q', ha, hc, h1.trans h2⟩

theorem classReach_coe {q : Quotient P} {x y : ClassOf P q} (h : ClassReach t x.1 y.1) : (t q).Reachable x y := by
  obtain ⟨q', ha, hb, h⟩ := h
  obtain rfl : q' = q := ha.symm.trans x.2
  exact h

theorem reachable_gather {q : Quotient P} {x y : ClassOf P q} (h : (t q).Reachable x y) :
    (gather P t).Reachable x.1 y.1 :=
  h.map (⟨Subtype.val, fun h => (gather_adj_coe _ _).2 h⟩ : t q →g gather P t)

theorem gather_reachable_iff (h : ∀ q, (t q).Connected) (a b : V) : (gather P t).Reachable a b ↔ P a b := by
  constructor
  · intro hab
    have hadj : ∀ a b, (gather P t).Adj a b → ClassReach t a b := fun _ _ ⟨q, ha, hb, h⟩ => ⟨q, ha, hb, h.reachable⟩
    obtain ⟨q, ha, hb, -⟩ := classReach_of_reachable hadj hab
    exact Quotient.exact (ha.trans hb.symm)
  · intro hab
    have h' : Quotient.mk P b = Quotient.mk P a := (Quotient.sound hab).symm
    exact reachable_gather (q := Quotient.mk P a) (x := ⟨a, rfl⟩) (y := ⟨b, h'⟩) ((h _).preconnected _ _)

theorem gather_setoid (h : ∀ q, (t q).Connected) : (gather P t).reachableSetoid = P :=
  Setoid.ext fun a b => gather_reachable_iff h a b

theorem gather_isAcyclic (h : ∀ q, (t q).IsAcyclic) : (gather P t).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  rintro a b ⟨q, ha, hb, hab⟩
  rw [SimpleGraph.isBridge_iff]
  intro hr
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 (h q) hab
  rw [SimpleGraph.isBridge_iff] at hbr
  refine hbr (classReach_coe (t := fun q' => (t q').deleteEdges (Sym2.map Subtype.val ⁻¹' {s(a, b)}))
    (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) (classReach_of_reachable (fun c d hcd => ?_) hr) |>.mono ?_)
  · rw [SimpleGraph.deleteEdges_adj] at hcd
    obtain ⟨⟨q', hc, hd, h1⟩, h2⟩ := hcd
    exact ⟨q', hc, hd, (SimpleGraph.deleteEdges_adj.2 ⟨h1, h2⟩).reachable⟩
  · intro x y hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy ⊢
    refine ⟨hxy.1, fun h => hxy.2 ?_⟩
    rw [mem_singleton_iff] at h
    simp [h]

theorem gather_edgeSet : (gather P t).edgeSet = ⋃ q, Sym2.map Subtype.val '' (t q).edgeSet := by
  ext e
  induction e with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, mem_iUnion, mem_image]
    constructor
    · rintro ⟨q, ha, hb, h⟩
      exact ⟨q, s(⟨a, ha⟩, ⟨b, hb⟩), h, rfl⟩
    · rintro ⟨q, e, he, h⟩
      induction e with
      | _ x y =>
        rw [← SimpleGraph.mem_edgeSet, ← h]
        exact (gather_adj_coe x y).2 he

theorem gather_prod [Finite V] {M : Type*} [CommMonoid M] (W : Sym2 V → M) :
    ∏ᶠ e ∈ (gather P t).edgeSet, W e = ∏ᶠ q, ∏ᶠ e ∈ (t q).edgeSet, W (Sym2.map Subtype.val e) := by
  rw [gather_edgeSet, finprod_mem_iUnion _ fun _ => Set.toFinite _]
  · exact finprod_congr fun q => finprod_mem_image (Sym2.map.injective Subtype.val_injective).injOn
  · intro q q' hq
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨e, -, rfl⟩ ⟨e', -, he⟩
    induction e with
    | _ x y =>
      have h : x.1 ∈ Sym2.map Subtype.val e' := by rw [he]; exact Sym2.mem_mk_left _ _
      obtain ⟨x', -, hx'⟩ := Sym2.mem_map.1 h
      exact hq (x.2.symm.trans ((congrArg _ hx'.symm).trans x'.2))

/-! ### The list of the edges -/

/-- The edges of a graph as a list of ordered pairs. -/
noncomputable def edgeList [Finite V] (F : SimpleGraph V) : List (V × V) :=
  (Set.toFinite F.edgeSet).toFinset.toList.map Quot.out

section EdgeList

variable [Finite V] {F : SimpleGraph V}

omit [Finite V] in
theorem mk_out (e : Sym2 V) : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e

theorem edgeList_map_mk (F : SimpleGraph V) :
    (edgeList F).map (fun e => s(e.1, e.2)) = (Set.toFinite F.edgeSet).toFinset.toList := by
  rw [edgeList, List.map_map]
  exact (List.map_congr_left fun e _ => mk_out e).trans (List.map_id _)

theorem adj_of_mem_edgeList {e : V × V} (h : e ∈ edgeList F) : F.Adj e.1 e.2 := by
  have h' : s(e.1, e.2) ∈ (edgeList F).map (fun e => s(e.1, e.2)) := List.mem_map.2 ⟨e, h, rfl⟩
  simpa [edgeList_map_mk] using h'

theorem exists_mem_edgeList {a b : V} (h : F.Adj a b) : ∃ e ∈ edgeList F, s(e.1, e.2) = s(a, b) := by
  have h' : s(a, b) ∈ (edgeList F).map (fun e => s(e.1, e.2)) := by simpa [edgeList_map_mk] using h
  exact List.mem_map.1 h'

theorem edgeList_injective : Function.Injective (edgeList (V := V)) := by
  intro F F' h
  have h' := congrArg (List.map fun e : V × V => s(e.1, e.2)) h
  rw [edgeList_map_mk, edgeList_map_mk] at h'
  rw [← SimpleGraph.edgeSet_inj]
  ext e
  simpa using congrArg (e ∈ ·) h'

theorem edgeList_prod {M : Type*} [CommMonoid M] (W : Sym2 V → M) :
    ((edgeList F).map fun e => W s(e.1, e.2)).prod = ∏ᶠ e ∈ F.edgeSet, W e := by
  rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite F.edgeSet), ← Finset.prod_map_toList, ← edgeList_map_mk,
    List.map_map]
  rfl

omit [Finite V] in
theorem reachable_of_eqvGen {l : List (V × V)} (h : ∀ e ∈ l, F.Adj e.1 e.2) {a b : V}
    (hab : Relation.EqvGen (fun a b => (a, b) ∈ l) a b) : F.Reachable a b := by
  induction hab with
  | rel _ _ hab => exact (h _ hab).reachable
  | refl => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem eqvGen_edgeList_iff (a b : V) : Relation.EqvGen (fun a b => (a, b) ∈ edgeList F) a b ↔ F.Reachable a b := by
  constructor
  · exact reachable_of_eqvGen fun _ => adj_of_mem_edgeList
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact .refl _
    | @tail b c _ hbc ih =>
      refine ih.trans _ _ _ ?_
      obtain ⟨⟨x, y⟩, he, h⟩ := exists_mem_edgeList hbc
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .rel _ _ he
      · exact .symm _ _ (.rel _ _ he)

/-- Each edge of a forest joins two labels that the other edges do not connect. -/
theorem edgeList_forest (hF : F.IsAcyclic) {before after : List (V × V)} {e : V × V}
    (h : edgeList F = before ++ e :: after) : ¬ Relation.EqvGen (fun a b => (a, b) ∈ before) e.1 e.2 := by
  have he : F.Adj e.1 e.2 := adj_of_mem_edgeList (by simp [h])
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hF he
  rw [SimpleGraph.isBridge_iff] at hbr
  have hnd : ((edgeList F).map (fun e => s(e.1, e.2))).Nodup := by
    rw [edgeList_map_mk]; exact Finset.nodup_toList _
  rw [h, List.map_append, List.map_cons] at hnd
  refine fun hr => hbr (reachable_of_eqvGen (fun c hc => ?_) hr)
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨adj_of_mem_edgeList (by simp [h, hc]), fun hce => ?_⟩
  exact List.disjoint_of_nodup_append hnd (List.mem_map.2 ⟨c, hc, rfl⟩) (by rw [mem_singleton_iff.1 hce]; simp)

/-- A graph without cycles on `n` labels has at most `n` edges. -/
theorem card_edgeSet_le (hF : F.IsAcyclic) : F.edgeSet.ncard ≤ Nat.card V := by
  classical
  cases nonempty_fintype V
  rcases isEmpty_or_nonempty V with hV | hV
  · have : F.edgeSet = ∅ := by
      ext e
      induction e with
      | _ a b => exact hV.elim a
    simp [this]
  · obtain ⟨T, hT, -, htree⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic le_top hF
    have h1 : F.edgeSet.ncard ≤ T.edgeSet.ncard := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hT) (Set.toFinite _)
    have h2 := htree.card_edgeFinset
    rw [← SimpleGraph.coe_edgeFinset T, Set.ncard_coe_finset] at h1
    rw [Nat.card_eq_fintype_card]
    lia

theorem edgeList_length : (edgeList F).length = F.edgeSet.ncard := by
  rw [edgeList, List.length_map, Finset.length_toList, Set.ncard_eq_toFinset_card]

end EdgeList

/-! ### Labels that share their class with another label -/

theorem isTied_iff_exists_adj {F : SimpleGraph V} (l : V) : IsTied F.reachableSetoid l ↔ ∃ k, F.Adj l k := by
  constructor
  · intro h
    simp only [IsTied, IsAlone, not_forall] at h
    obtain ⟨k, hk, hne⟩ := h
    have hk' : F.Reachable l k := hk
    rw [SimpleGraph.reachable_iff_reflTransGen] at hk'
    rcases Relation.ReflTransGen.cases_head hk' with rfl | ⟨m, hm, -⟩
    · exact (hne rfl).elim
    · exact ⟨m, hm⟩
  · rintro ⟨k, hk⟩ h
    exact hk.ne (h k hk.reachable).symm

theorem isTied_iff_exists_mem [Finite V] {F : SimpleGraph V} (l : V) :
    IsTied F.reachableSetoid l ↔ ∃ e ∈ edgeList F, e.1 = l ∨ e.2 = l := by
  rw [isTied_iff_exists_adj]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨⟨x, y⟩, he, h⟩ := exists_mem_edgeList hk
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, he, .inl rfl⟩
    · exact ⟨_, he, .inr rfl⟩
  · rintro ⟨e, he, rfl | rfl⟩
    · exact ⟨_, adj_of_mem_edgeList he⟩
    · exact ⟨_, (adj_of_mem_edgeList he).symm⟩

/-- A forest has at most as many edges as labels that lie on an edge. -/
theorem edgeList_length_le [Finite V] {F : SimpleGraph V} (hF : F.IsAcyclic) :
    (edgeList F).length ≤ Nat.card {l // IsTied F.reachableSetoid l} := by
  rw [edgeList_length]
  refine le_trans ?_ (card_edgeSet_le (hF.induce {l | IsTied F.reachableSetoid l}))
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
    (Set.ncard_image_le (f := Sym2.map Subtype.val) (Set.toFinite _))
  intro e he
  induction e with
  | _ a b =>
    have hab : F.Adj a b := he
    exact ⟨s(⟨a, (isTied_iff_exists_adj a).2 ⟨b, hab⟩⟩, ⟨b, (isTied_iff_exists_adj b).2 ⟨a, hab.symm⟩⟩), hab, rfl⟩

end HardSphereFluctuations.Proofs.Kinetic.InitialLinksAux
