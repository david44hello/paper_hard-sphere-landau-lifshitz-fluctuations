-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.RootedForest.Graphs
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-!
# Graphs with given components

A graph whose components are the classes of a partition is a family of connected graphs on the classes. So the signed sum
over these graphs is a product of connected graph sums.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.RootedForestAux

open scoped BigOperators
open Set SimpleGraph

variable {V : Type}

open Classical in
theorem ursell_eq_sum [Finite V] (a : V → V → Prop) :
    ursell a = ∑ G ∈ graphs (fun G : SimpleGraph V => G.Connected ∧ ∀ x y, G.Adj x y → a x y), sign G := by
  let _ := Fintype.ofFinite (SimpleGraph V)
  have hfilter : graphs (fun G : SimpleGraph V => G.Connected ∧ ∀ x y, G.Adj x y → a x y) =
      Finset.univ.filter (fun G : SimpleGraph V => G.Connected ∧ ∀ x y, G.Adj x y → a x y) := by
    ext G
    simp
  rw [ursell, finsum_eq_sum_of_fintype, hfilter, Finset.sum_filter]
  rfl

/-- The union of graphs on the classes of a partition. -/
def paste {π : Setoid V} (K : ∀ b : Quotient π, SimpleGraph (ClassOf π b)) : SimpleGraph V :=
  ⨆ b, (K b).map (Function.Embedding.subtype _)

variable {π : Setoid V}

theorem paste_adj {K : ∀ b : Quotient π, SimpleGraph (ClassOf π b)} {u v : V} :
    (paste K).Adj u v ↔ ∃ b, ∃ x y : ClassOf π b, (K b).Adj x y ∧ x.1 = u ∧ y.1 = v := by
  simp only [paste, SimpleGraph.iSup_adj, SimpleGraph.map_adj, Function.Embedding.subtype_apply]

theorem paste_adj_class {K : ∀ b : Quotient π, SimpleGraph (ClassOf π b)} {u v : V} (h : (paste K).Adj u v) :
    Quotient.mk π u = Quotient.mk π v := by
  obtain ⟨b, x, y, -, rfl, rfl⟩ := paste_adj.1 h
  rw [x.2, y.2]

theorem comap_paste (K : ∀ b : Quotient π, SimpleGraph (ClassOf π b)) (b : Quotient π) :
    (paste K).comap (Subtype.val : ClassOf π b → V) = K b := by
  ext x y
  rw [SimpleGraph.comap_adj, paste_adj]
  constructor
  · rintro ⟨b', x', y', h, hx, hy⟩
    have hb : b' = b := by rw [← x'.2, hx, x.2]
    subst hb
    rwa [Subtype.ext hx, Subtype.ext hy] at h
  · exact fun h => ⟨b, x, y, h, rfl, rfl⟩

theorem paste_comap {H : SimpleGraph V} (hH : ∀ u v, H.Adj u v → Quotient.mk π u = Quotient.mk π v) :
    paste (fun b : Quotient π => H.comap (Subtype.val : ClassOf π b → V)) = H := by
  ext u v
  rw [paste_adj]
  constructor
  · rintro ⟨b, x, y, h, rfl, rfl⟩
    exact h
  · exact fun h => ⟨Quotient.mk π v, ⟨u, hH u v h⟩, ⟨v, rfl⟩, h, rfl, rfl⟩

theorem disjoint_edgeSet_map (K : ∀ b : Quotient π, SimpleGraph (ClassOf π b)) :
    Pairwise fun b b' => Disjoint ((K b).map (Function.Embedding.subtype _)).edgeSet
      ((K b').map (Function.Embedding.subtype _)).edgeSet := by
  intro b b' hne
  rw [Set.disjoint_left]
  intro e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj, Function.Embedding.subtype_apply]
    rintro ⟨x, -, -, hx, -⟩ ⟨x', -, -, hx', -⟩
    exact hne (by rw [← x.2, ← x'.2, hx, hx'])

theorem sign_paste [Finite V] [Fintype (Quotient π)] (K : ∀ b : Quotient π, SimpleGraph (ClassOf π b)) :
    sign (paste K) = ∏ b, sign (K b) := by
  have hcard : Nat.card (paste K).edgeSet = ∑ b, Nat.card ((K b).map (Function.Embedding.subtype _)).edgeSet := by
    rw [paste, SimpleGraph.edgeSet_iSup, Nat.card_coe_set_eq,
      Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (disjoint_edgeSet_map K), finsum_eq_sum_of_fintype]
    rfl
  rw [sign, hcard, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun b _ => sign_map (Function.Embedding.subtype _) (K b)

theorem reachableSetoid_eq_iff {H : SimpleGraph V} :
    H.reachableSetoid = π ↔ ∀ u v, H.Reachable u v ↔ Quotient.mk π u = Quotient.mk π v := by
  rw [Setoid.ext_iff]
  refine forall_congr' fun u => forall_congr' fun v => ?_
  rw [Quotient.eq]
  rfl

theorem connected_comap {H : SimpleGraph V} (hH : ∀ u v, H.Reachable u v ↔ Quotient.mk π u = Quotient.mk π v)
    (b : Quotient π) : (H.comap (Subtype.val : ClassOf π b → V)).Connected := by
  obtain ⟨w, hw⟩ := Quotient.exists_rep b
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨w, hw⟩, fun x => ?_⟩
  have hclosed : ∀ u v, H.Adj u v → Quotient.mk π u = b → Quotient.mk π v = b :=
    fun u v huv hu => ((hH u v).1 huv.reachable).symm.trans hu
  obtain ⟨_, h⟩ := reachable_comap (x := ⟨w, hw⟩) hclosed ((hH w x.1).2 (hw.trans x.2.symm))
  exact h

theorem reachable_paste {K : ∀ b : Quotient π, SimpleGraph (ClassOf π b)} (hK : ∀ b, (K b).Connected) (u v : V) :
    (paste K).Reachable u v ↔ Quotient.mk π u = Quotient.mk π v := by
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (paste_adj_class hbc)
  · intro h
    have hconn := (hK (Quotient.mk π v)).preconnected ⟨u, h⟩ ⟨v, rfl⟩
    rw [← comap_paste K] at hconn
    exact reachable_of_comap hconn

/-- **The signed sum over the graphs with given components is a product of connected sums.** -/
theorem sum_blocks [Finite V] (a : V → V → Prop) (π : Setoid V) :
    ∑ H ∈ graphs (fun H : SimpleGraph V => (∀ x y, H.Adj x y → a x y) ∧ H.reachableSetoid = π), sign H =
      ∏ᶠ b, ursell (fun x y : ClassOf π b => a x.1 y.1) := by
  classical
  let _ := Fintype.ofFinite (Quotient π)
  rw [finprod_eq_prod_of_fintype]
  simp only [ursell_eq_sum]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij' (fun H _ b => H.comap (Subtype.val : ClassOf π b → V)) (fun K _ => paste K) ?_ ?_ ?_ ?_ ?_
  · intro H hH
    rw [mem_graphs, reachableSetoid_eq_iff] at hH
    rw [Fintype.mem_piFinset]
    exact fun b => mem_graphs.2 ⟨connected_comap hH.2 b, fun x y hxy => hH.1 _ _ hxy⟩
  · intro K hK
    simp only [Fintype.mem_piFinset, mem_graphs] at hK
    rw [mem_graphs, reachableSetoid_eq_iff]
    refine ⟨fun x y hxy => ?_, reachable_paste fun b => (hK b).1⟩
    obtain ⟨b, x', y', h, rfl, rfl⟩ := paste_adj.1 hxy
    exact (hK b).2 _ _ h
  · intro H hH
    rw [mem_graphs, reachableSetoid_eq_iff] at hH
    exact paste_comap fun u v huv => (hH.2 u v).1 huv.reachable
  · intro K _
    exact funext fun b => comap_paste K b
  · intro H hH
    rw [mem_graphs, reachableSetoid_eq_iff] at hH
    rw [← sign_paste, paste_comap fun u v huv => (hH.2 u v).1 huv.reachable]

end HardSphereFluctuations.Proofs.Kinetic.RootedForestAux
