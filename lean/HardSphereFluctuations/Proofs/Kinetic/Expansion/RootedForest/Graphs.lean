-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.ExpansionInputs

@[expose] public section

/-!
# Signed sums over graphs and rooted components

The sign `(-1)^|E(G)|` of a graph, its alternating sum over an interval of graphs, the component of a vertex, and the
set of the vertices that are joined to a root.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.RootedForestAux

open scoped BigOperators
open Set SimpleGraph

variable {W : Type}

/-! ### Finite sets of graphs and signs -/

/-- The finite set of the graphs with the property `P`. -/
noncomputable def graphs [Finite W] (P : SimpleGraph W → Prop) : Finset (SimpleGraph W) := (Set.toFinite {G | P G}).toFinset

@[simp] theorem mem_graphs [Finite W] {P : SimpleGraph W → Prop} {G : SimpleGraph W} : G ∈ graphs P ↔ P G := by
  simp [graphs]

/-- `(-1)^|E(G)|`. -/
noncomputable def sign (G : SimpleGraph W) : ℤ := (-1) ^ Nat.card G.edgeSet

theorem abs_sign (G : SimpleGraph W) : |sign G| = 1 := by simp [sign, abs_pow]

theorem sign_bot : sign (⊥ : SimpleGraph W) = 1 := by simp [sign]

theorem sign_sup_edge [Finite W] {G : SimpleGraph W} {x y : W} (hne : x ≠ y) (h : ¬ G.Adj x y) :
    sign (G ⊔ edge x y) = -sign G := by
  have hset : (G ⊔ edge x y).edgeSet = insert s(x, y) G.edgeSet := by
    rw [edgeSet_sup, edgeSet_edge_of_ne hne, Set.union_singleton]
  have hcard : Nat.card (G ⊔ edge x y).edgeSet = Nat.card G.edgeSet + 1 := by
    rw [hset, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_insert_of_notMem h (Set.toFinite _)
  rw [sign, hcard, pow_succ, sign]
  ring

theorem sign_map {V : Type} (f : V ↪ W) (G : SimpleGraph V) : sign (G.map f) = sign G := by
  rw [sign, sign, SimpleGraph.edgeSet_map, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Set.ncard_image_of_injective _ f.sym2Map.injective]

/-! ### Splitting an interval at an edge -/

theorem sup_edge_le_iff {F G : SimpleGraph W} {x y : W} (hne : x ≠ y) : F ⊔ edge x y ≤ G ↔ F ≤ G ∧ G.Adj x y := by
  rw [sup_le_iff, edge_le_iff]
  simp [hne]

theorem le_sdiff_edge_iff {G B : SimpleGraph W} {x y : W} : G ≤ B \ edge x y ↔ G ≤ B ∧ ¬ G.Adj x y := by
  rw [le_sdiff, disjoint_edge]

theorem mem_split [Finite W] (P : SimpleGraph W → Prop) {F B : SimpleGraph W} {x y : W} (hne : x ≠ y) [DecidableEq (SimpleGraph W)] :
    graphs (fun G => F ≤ G ∧ G ≤ B ∧ P G) =
      graphs (fun G => F ≤ G ∧ G ≤ B \ edge x y ∧ P G) ∪ graphs (fun G => F ⊔ edge x y ≤ G ∧ G ≤ B ∧ P G) := by
  ext G
  simp only [Finset.mem_union, mem_graphs, sup_edge_le_iff hne, le_sdiff_edge_iff]
  tauto

theorem disjoint_split [Finite W] (P : SimpleGraph W → Prop) {F B : SimpleGraph W} {x y : W} (hne : x ≠ y) :
    Disjoint (graphs (fun G => F ≤ G ∧ G ≤ B \ edge x y ∧ P G)) (graphs (fun G => F ⊔ edge x y ≤ G ∧ G ≤ B ∧ P G)) := by
  rw [Finset.disjoint_left]
  intro G
  simp only [mem_graphs, sup_edge_le_iff hne, le_sdiff_edge_iff]
  tauto

theorem sum_split [Finite W] (P : SimpleGraph W → Prop) {F B : SimpleGraph W} {x y : W} (hne : x ≠ y) (f : SimpleGraph W → ℤ) :
    ∑ G ∈ graphs (fun G => F ≤ G ∧ G ≤ B ∧ P G), f G =
      ∑ G ∈ graphs (fun G => F ≤ G ∧ G ≤ B \ edge x y ∧ P G), f G +
        ∑ G ∈ graphs (fun G => F ⊔ edge x y ≤ G ∧ G ≤ B ∧ P G), f G := by
  classical
  rw [mem_split P hne, Finset.sum_union (disjoint_split P hne)]

theorem card_split [Finite W] (P : SimpleGraph W → Prop) {F B : SimpleGraph W} {x y : W} (hne : x ≠ y) :
    (graphs (fun G => F ≤ G ∧ G ≤ B ∧ P G)).card =
      (graphs (fun G => F ≤ G ∧ G ≤ B \ edge x y ∧ P G)).card +
        (graphs (fun G => F ⊔ edge x y ≤ G ∧ G ≤ B ∧ P G)).card := by
  classical
  rw [mem_split P hne, Finset.card_union_of_disjoint (disjoint_split P hne)]

/-- Adding the edge changes the sign, so the two halves of an interval cancel. -/
theorem sum_upper_half [Finite W] {F B : SimpleGraph W} {x y : W} (hB : B.Adj x y) (hF : ¬ F.Adj x y) :
    ∑ G ∈ graphs (fun G => F ⊔ edge x y ≤ G ∧ G ≤ B ∧ True), sign G =
      -∑ G ∈ graphs (fun G => F ≤ G ∧ G ≤ B \ edge x y ∧ True), sign G := by
  have hne := hB.ne
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij' (fun G _ => G ⊔ edge x y) (fun G _ => G \ edge x y) ?_ ?_ ?_ ?_ ?_
  · intro G hG
    simp only [mem_graphs, le_sdiff_edge_iff, and_true] at hG ⊢
    exact ⟨sup_le_sup_right hG.1 _, (sup_edge_le_iff hne).2 ⟨hG.2.1, hB⟩⟩
  · intro G hG
    simp only [mem_graphs, sup_edge_le_iff hne, and_true] at hG ⊢
    refine ⟨(le_sdiff_edge_iff).2 ⟨hG.1.1, hF⟩, sdiff_le_sdiff_right hG.2⟩
  · intro G hG
    simp only [mem_graphs, le_sdiff_edge_iff, and_true] at hG
    simp only [sup_sdiff_right_self]
    exact sdiff_edge _ hG.2.2
  · intro G hG
    simp only [mem_graphs, sup_edge_le_iff hne, and_true] at hG
    simp only [sdiff_sup_self]
    exact sup_edge_of_adj _ hG.1.2
  · intro G hG
    simp only [mem_graphs, le_sdiff_edge_iff, and_true] at hG
    exact (sign_sup_edge hne hG.2.2).symm

theorem exists_adj_of_lt {F B : SimpleGraph W} (h : F ≤ B) (hne : F ≠ B) : ∃ x y, B.Adj x y ∧ ¬ F.Adj x y := by
  by_contra hcon
  push Not at hcon
  exact hne (le_antisymm h fun x y hxy => hcon x y hxy)

open Classical in
/-- The alternating sum over an interval of graphs. -/
theorem sum_interval [Finite W] {F B : SimpleGraph W} (h : F ≤ B) :
    ∑ G ∈ graphs (fun G => F ≤ G ∧ G ≤ B), sign G = if F = B then sign F else 0 := by
  have htrue : graphs (fun G => F ≤ G ∧ G ≤ B) = graphs (fun G => F ≤ G ∧ G ≤ B ∧ True) := by simp
  split_ifs with heq
  · subst heq
    have : graphs (fun G => F ≤ G ∧ G ≤ F) = {F} := by
      ext G
      simp only [mem_graphs, Finset.mem_singleton]
      exact ⟨fun hG => le_antisymm hG.2 hG.1, fun hG => hG ▸ ⟨le_rfl, le_rfl⟩⟩
    rw [this, Finset.sum_singleton]
  · obtain ⟨x, y, hB, hF⟩ := exists_adj_of_lt h heq
    rw [htrue, sum_split _ hB.ne, sum_upper_half hB hF, add_neg_cancel]

/-! ### Components -/

/-- The component of `x`. -/
def comp (G : SimpleGraph W) (x : W) : Set W := {y | G.Reachable x y}

theorem self_mem_comp (G : SimpleGraph W) (x : W) : x ∈ comp G x := Reachable.refl x

theorem comp_mono {F G : SimpleGraph W} (h : F ≤ G) (x : W) : comp F x ⊆ comp G x := fun _ hy => Reachable.mono h hy

theorem comp_eq {G : SimpleGraph W} {x y : W} (h : G.Reachable x y) : comp G x = comp G y :=
  Set.ext fun _ => ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

theorem supp_mk (G : SimpleGraph W) (x : W) : (G.connectedComponentMk x).supp = comp G x := by
  ext y
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact reachable_comm

/-- The vertices that are joined to a root. -/
def reached (root : W → Prop) (G : SimpleGraph W) : Set W := {y | ∃ r, root r ∧ G.Reachable r y}

theorem root_mem_reached {root : W → Prop} {r : W} (hr : root r) (G : SimpleGraph W) : r ∈ reached root G :=
  ⟨r, hr, Reachable.refl r⟩

theorem reached_mono (root : W → Prop) {F G : SimpleGraph W} (h : F ≤ G) : reached root F ⊆ reached root G :=
  fun _ ⟨r, hr, hy⟩ => ⟨r, hr, hy.mono h⟩

theorem reached_closed {root : W → Prop} {G : SimpleGraph W} {x y : W} (hx : x ∈ reached root G) (h : G.Reachable x y) :
    y ∈ reached root G := by
  obtain ⟨r, hr, hrx⟩ := hx
  exact ⟨r, hr, hrx.trans h⟩

/-- A set of vertices that is closed under the edges of `G` is closed under reachability, also inside the set. -/
theorem reachable_comap {G : SimpleGraph W} {P : W → Prop} (hP : ∀ u v, G.Adj u v → P u → P v) {x : {w // P w}} {y : W}
    (h : G.Reachable x.1 y) : ∃ hy : P y, (G.comap (Subtype.val : {w // P w} → W)).Reachable x ⟨y, hy⟩ := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨x.2, Reachable.refl _⟩
  | tail _ hbc ih =>
    obtain ⟨hb, hreach⟩ := ih
    refine ⟨hP _ _ hbc hb, hreach.trans (Adj.reachable ?_)⟩
    exact hbc

theorem reachable_of_comap {V : Type} {f : V → W} {G : SimpleGraph W} {x y : V} (h : (G.comap f).Reachable x y) :
    G.Reachable (f x) (f y) :=
  h.map ⟨f, fun hab => hab⟩

theorem ncard_comp_comap {G : SimpleGraph W} {P : W → Prop} (hP : ∀ u v, G.Adj u v → P u → P v) (x : {w // P w}) :
    (comp (G.comap (Subtype.val : {w // P w} → W)) x).ncard = (comp G x.1).ncard := by
  have himage : comp G x.1 = Subtype.val '' comp (G.comap (Subtype.val : {w // P w} → W)) x := by
    ext y
    constructor
    · intro hy
      obtain ⟨hPy, hr⟩ := reachable_comap hP hy
      exact ⟨⟨y, hPy⟩, hr, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact reachable_of_comap hz
  rw [himage, Set.ncard_image_of_injective _ Subtype.val_injective]

/-! ### The components after adding an edge -/

theorem reachable_sup_edge {F : SimpleGraph W} {x y u v : W} (h : (F ⊔ edge x y).Reachable u v) :
    F.Reachable u v ∨ F.Reachable u x ∧ F.Reachable y v ∨ F.Reachable u y ∧ F.Reachable x v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl (Reachable.refl _)
  | tail _ hbc ih =>
    rw [sup_adj, edge_adj] at hbc
    rcases hbc with hbc | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · rcases ih with ih | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (ih.trans hbc.reachable)
      · exact Or.inr (Or.inl ⟨h1, h2.trans hbc.reachable⟩)
      · exact Or.inr (Or.inr ⟨h1, h2.trans hbc.reachable⟩)
    · rcases ih with ih | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inr (Or.inl ⟨ih, Reachable.refl _⟩)
      · exact Or.inr (Or.inl ⟨h1, Reachable.refl _⟩)
      · exact Or.inl h1
    · rcases ih with ih | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inr (Or.inr ⟨ih, Reachable.refl _⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨h1, Reachable.refl _⟩)

theorem reachable_new_edge {F : SimpleGraph W} {x y : W} (hne : x ≠ y) : (F ⊔ edge x y).Reachable x y :=
  Adj.reachable (Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hne⟩))

theorem comp_sup_edge_subset (F : SimpleGraph W) (x y : W) : comp (F ⊔ edge x y) x ⊆ comp F x ∪ comp F y := by
  intro z hz
  rcases reachable_sup_edge hz with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl h

theorem comp_sup_edge_of_not {F : SimpleGraph W} {x y r : W} (hne : x ≠ y) (h : ¬ (F ⊔ edge x y).Reachable x r) :
    comp (F ⊔ edge x y) r = comp F r := by
  have hrx : ¬ F.Reachable r x := fun hr => h (hr.symm.mono le_sup_left)
  have hry : ¬ F.Reachable r y := fun hr => h ((reachable_new_edge hne).trans (hr.symm.mono le_sup_left))
  refine Set.Subset.antisymm (fun z hz => ?_) (comp_mono le_sup_left r)
  rcases reachable_sup_edge hz with h' | ⟨h', -⟩ | ⟨h', -⟩
  · exact h'
  · exact absurd h' hrx
  · exact absurd h' hry

end HardSphereFluctuations.Proofs.Kinetic.RootedForestAux
