-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.ExpansionInputs

@[expose] public section

/-!
# Finite algebra: the tree inequality

[O, Lemma 4.2], display (4.6), with a proof: a signed sum over connected graphs is bounded by a number of spanning trees.

For a forest `F ≤ H` compare the signed sum over the connected graphs `F ≤ G ≤ H` with the number of the trees in the
same interval. Take an edge `e` of `H` that is not in `F`. If `e` joins two components of `F`, both quantities split
into the intervals `[F ⊔ e, H]` and `[F, H \ e]`, and `F ⊔ e` is again a forest. If `e` lies in one component of `F`,
the graphs with and without `e` cancel and the signed sum is zero.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {W : Type} [Finite W]

namespace TreeInequalityAux

open SimpleGraph

open Classical in
/-- The sum of `f` over the graphs between `F` and `H`. -/
noncomputable def intervalSum (f : SimpleGraph W → ℤ) (F H : SimpleGraph W) : ℤ :=
  ∑ᶠ G : SimpleGraph W, if F ≤ G ∧ G ≤ H then f G else 0

open Classical in
/-- The sign of a connected graph, zero for the other graphs. -/
noncomputable def connSign (G : SimpleGraph W) : ℤ := if G.Connected then (-1) ^ Nat.card G.edgeSet else 0

open Classical in
/-- The indicator of the trees. -/
noncomputable def treeInd (G : SimpleGraph W) : ℤ := if G.IsTree then 1 else 0

/-! ### One edge -/

omit [Finite W] in
theorem edge_le_iff_adj {G : SimpleGraph W} {u v : W} (huv : u ≠ v) : edge u v ≤ G ↔ G.Adj u v := by
  constructor
  · intro hle
    exact hle (by simp [edge_adj, huv])
  · intro hadj x y hxy
    rw [edge_adj] at hxy
    rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm

omit [Finite W] in
theorem le_sdiff_edge_iff {G H : SimpleGraph W} {u v : W} (huv : u ≠ v) :
    G ≤ H \ edge u v ↔ G ≤ H ∧ ¬ G.Adj u v := by
  constructor
  · intro hle
    refine ⟨hle.trans sdiff_le, fun hadj => ?_⟩
    have hmem := hle hadj
    rw [sdiff_adj] at hmem
    exact hmem.2 (by simp [edge_adj, huv])
  · rintro ⟨hle, hnot⟩ x y hxy
    rw [sdiff_adj]
    refine ⟨hle hxy, fun hedge => hnot ?_⟩
    rw [edge_adj] at hedge
    rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm

omit [Finite W] in
theorem edgeSet_sup_edge (G : SimpleGraph W) {u v : W} (huv : u ≠ v) :
    (G ⊔ edge u v).edgeSet = insert s(u, v) G.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeSet, sup_adj, edge_adj, Set.mem_insert_iff, Sym2.eq_iff]
    constructor
    · rintro (hadj | ⟨hxy, -⟩)
      · exact Or.inr hadj
      · exact Or.inl (by tauto)
    · rintro (hxy | hadj)
      · refine Or.inr ⟨by tauto, ?_⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm
      · exact Or.inl hadj

theorem card_edgeSet_sup_edge {G : SimpleGraph W} {u v : W} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    Nat.card (G ⊔ edge u v).edgeSet = Nat.card G.edgeSet + 1 := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, edgeSet_sup_edge G huv]
  exact Set.ncard_insert_of_notMem (by simpa using hnot) (Set.toFinite _)

omit [Finite W] in
theorem reachable_of_adj_reachable {G G' : SimpleGraph W} (hstep : ∀ x y, G'.Adj x y → G.Reachable x y) {x y : W}
    (hxy : G'.Reachable x y) : G.Reachable x y := by
  obtain ⟨walk⟩ := hxy
  induction walk with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (hstep _ _ hadj).trans ih

omit [Finite W] in
theorem connected_sup_edge_iff {G : SimpleGraph W} {u v : W} (hreach : G.Reachable u v) :
    (G ⊔ edge u v).Connected ↔ G.Connected := by
  constructor
  · intro hconn
    have := hconn.nonempty
    refine Connected.mk fun x y => reachable_of_adj_reachable (fun p q hpq => ?_) (hconn.preconnected x y)
    rw [sup_adj, edge_adj] at hpq
    rcases hpq with hadj | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · exact hadj.reachable
    · exact hreach
    · exact hreach.symm
  · exact fun hconn => hconn.mono le_sup_left

theorem connSign_sup_edge {G : SimpleGraph W} {u v : W} (huv : u ≠ v) (hnot : ¬ G.Adj u v)
    (hreach : G.Reachable u v) : connSign (G ⊔ edge u v) = -connSign G := by
  unfold connSign
  rw [card_edgeSet_sup_edge huv hnot]
  by_cases hconn : G.Connected
  · rw [ite_eq_left hconn, ite_eq_left ((connected_sup_edge_iff hreach).2 hconn), pow_succ]
    ring
  · rw [ite_eq_right hconn, ite_eq_right (fun hsup => hconn ((connected_sup_edge_iff hreach).1 hsup)), neg_zero]

/-! ### Splitting and cancelling -/

theorem intervalSum_split (f : SimpleGraph W → ℤ) {F H : SimpleGraph W} {u v : W} (huv : u ≠ v) :
    intervalSum f F H = intervalSum f (F ⊔ edge u v) H + intervalSum f F (H \ edge u v) := by
  unfold intervalSum
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finsum_congr fun G => ?_
  have hup : F ⊔ edge u v ≤ G ↔ F ≤ G ∧ G.Adj u v := by rw [sup_le_iff, edge_le_iff_adj huv]
  rw [hup, le_sdiff_edge_iff huv]
  by_cases hlow : F ≤ G <;> by_cases hhigh : G ≤ H <;> by_cases hadj : G.Adj u v <;> simp [hlow, hhigh, hadj]

omit [Finite W] in
theorem symmDiff_edge_of_not_adj {G : SimpleGraph W} {u v : W} (huv : u ≠ v) (hnot : ¬ G.Adj u v) :
    symmDiff G (edge u v) = G ⊔ edge u v := by
  have hdisj : Disjoint G (edge u v) := (le_sdiff.1 ((le_sdiff_edge_iff (H := G) huv).2 ⟨le_rfl, hnot⟩)).2
  exact hdisj.symmDiff_eq_sup

omit [Finite W] in
theorem not_adj_symmDiff_edge {G : SimpleGraph W} {u v : W} (huv : u ≠ v) (hadj : G.Adj u v) :
    ¬ (symmDiff G (edge u v)).Adj u v := by
  rw [symmDiff_of_ge ((edge_le_iff_adj huv).2 hadj)]
  exact ((le_sdiff_edge_iff (H := G) huv).1 le_rfl).2

open Classical in
/-- The summand changes its sign when the internal edge is added. -/
theorem summand_sup_edge {F H G : SimpleGraph W} {u v : W} (huv : u ≠ v) (hH : H.Adj u v) (hF : ¬ F.Adj u v)
    (hreach : F.Reachable u v) (hnot : ¬ G.Adj u v) :
    (if F ≤ G ⊔ edge u v ∧ G ⊔ edge u v ≤ H then connSign (G ⊔ edge u v) else 0) =
      -(if F ≤ G ∧ G ≤ H then connSign G else 0) := by
  have hlow : F ≤ G ⊔ edge u v ↔ F ≤ G := by
    refine ⟨fun hle => ?_, fun hle => hle.trans le_sup_left⟩
    have hsub : F ≤ (G ⊔ edge u v) \ edge u v := (le_sdiff_edge_iff huv).2 ⟨hle, hF⟩
    rw [sup_sdiff_right_self] at hsub
    exact hsub.trans sdiff_le
  have hhigh : G ⊔ edge u v ≤ H ↔ G ≤ H := by
    rw [sup_le_iff, edge_le_iff_adj huv]
    exact and_iff_left hH
  rw [hlow, hhigh]
  by_cases hbet : F ≤ G ∧ G ≤ H
  · rw [ite_eq_left hbet, ite_eq_left hbet, connSign_sup_edge huv hnot (hreach.mono hbet.1)]
  · rw [ite_eq_right hbet, ite_eq_right hbet, neg_zero]

/-- An edge inside a component of `F` makes the signed sum vanish. -/
theorem intervalSum_connSign_eq_zero {F H : SimpleGraph W} {u v : W} (huv : u ≠ v) (hH : H.Adj u v)
    (hF : ¬ F.Adj u v) (hreach : F.Reachable u v) : intervalSum connSign F H = 0 := by
  classical
  have hinv : Function.Involutive fun G : SimpleGraph W => symmDiff G (edge u v) :=
    fun G => symmDiff_symmDiff_cancel_right _ _
  have hneg : intervalSum connSign F H = -intervalSum connSign F H := by
    unfold intervalSum
    rw [← finsum_neg_distrib, ← finsum_comp_equiv hinv.toPerm]
    refine finsum_congr fun G => ?_
    rw [Function.Involutive.coe_toPerm]
    by_cases hadj : G.Adj u v
    · have hstep := summand_sup_edge huv hH hF hreach (not_adj_symmDiff_edge huv hadj)
      rw [← symmDiff_edge_of_not_adj huv (not_adj_symmDiff_edge huv hadj), symmDiff_symmDiff_cancel_right] at hstep
      rw [hstep, neg_neg]
    · rw [symmDiff_edge_of_not_adj huv hadj]
      exact summand_sup_edge huv hH hF hreach hadj
  linarith

/-! ### The induction -/

omit [Finite W] in
theorem intervalSum_self (f : SimpleGraph W → ℤ) (F : SimpleGraph W) : intervalSum f F F = f F := by
  classical
  unfold intervalSum
  rw [finsum_eq_single _ F fun G hG => ite_eq_right fun hbet => hG (le_antisymm hbet.2 hbet.1)]
  exact ite_eq_left ⟨le_rfl, le_rfl⟩

omit [Finite W] in
theorem abs_connSign_le {F : SimpleGraph W} (hF : F.IsAcyclic) : |connSign F| ≤ treeInd F := by
  unfold connSign treeInd
  by_cases hconn : F.Connected
  · rw [ite_eq_left hconn, ite_eq_left ⟨hconn, hF⟩, abs_pow, abs_neg, abs_one, one_pow]
  · rw [ite_eq_right hconn, ite_eq_right fun htree => hconn htree.1, abs_zero]

omit [Finite W] in
theorem intervalSum_treeInd_nonneg (F H : SimpleGraph W) : 0 ≤ intervalSum treeInd F H := by
  unfold intervalSum treeInd
  refine finsum_nonneg fun G => ?_
  split_ifs <;> norm_num

omit [Finite W] in
theorem sdiff_sup_edge_lt {F H : SimpleGraph W} {u v : W} (huv : u ≠ v) (hH : H.Adj u v) (hF : ¬ F.Adj u v) :
    H \ (F ⊔ edge u v) < H \ F := by
  refine lt_of_le_of_ne (sdiff_le_sdiff_left le_sup_left) fun heq => ?_
  have hadj : (H \ F).Adj u v := by rw [sdiff_adj]; exact ⟨hH, hF⟩
  rw [← heq, sdiff_adj] at hadj
  exact hadj.2 ((edge_le_iff_adj huv).1 le_sup_right)

omit [Finite W] in
theorem sdiff_edge_sdiff_lt {F H : SimpleGraph W} {u v : W} (huv : u ≠ v) (hH : H.Adj u v) (hF : ¬ F.Adj u v) :
    (H \ edge u v) \ F < H \ F := by
  rw [_root_.sdiff_sdiff_left, sup_comm]
  exact sdiff_sup_edge_lt huv hH hF

omit [Finite W] in
theorem exists_edge_of_le_of_ne {F H : SimpleGraph W} (hle : F ≤ H) (hne : F ≠ H) :
    ∃ u v, u ≠ v ∧ H.Adj u v ∧ ¬ F.Adj u v := by
  by_contra! hall
  exact hne (le_antisymm hle fun u v hadj => hall u v hadj.ne hadj)

/-- The tree inequality on an interval that starts at a forest. -/
theorem abs_intervalSum_le (D : SimpleGraph W) :
    ∀ F H : SimpleGraph W, H \ F = D → F ≤ H → F.IsAcyclic → |intervalSum connSign F H| ≤ intervalSum treeInd F H := by
  induction D using WellFoundedLT.induction with
  | _ D ih =>
    rintro F H rfl hle hacyc
    by_cases heq : F = H
    · subst heq
      rw [intervalSum_self, intervalSum_self]
      exact abs_connSign_le hacyc
    obtain ⟨u, v, huv, hH, hF⟩ := exists_edge_of_le_of_ne hle heq
    by_cases hreach : F.Reachable u v
    · rw [intervalSum_connSign_eq_zero huv hH hF hreach, abs_zero]
      exact intervalSum_treeInd_nonneg F H
    · have hwith := ih _ (sdiff_sup_edge_lt huv hH hF) (F ⊔ edge u v) H rfl
        (sup_le hle ((edge_le_iff_adj huv).2 hH)) ((isAcyclic_add_edge_iff_of_not_reachable u v hreach).2 hacyc)
      have hwithout := ih _ (sdiff_edge_sdiff_lt huv hH hF) F (H \ edge u v) rfl
        ((le_sdiff_edge_iff huv).2 ⟨hle, hF⟩) hacyc
      rw [intervalSum_split connSign huv, intervalSum_split treeInd huv]
      exact (abs_add_le _ _).trans (add_le_add hwith hwithout)

/-! ### Back to the relation `a` -/

/-- The graph of the pairs with `a x y` and `a y x`. -/
def pairGraph (a : W → W → Prop) : SimpleGraph W where
  Adj x y := x ≠ y ∧ a x y ∧ a y x
  symm := ⟨fun _ _ hxy => ⟨hxy.1.symm, hxy.2.2, hxy.2.1⟩⟩
  loopless := ⟨fun _ hxx => hxx.1 rfl⟩

omit [Finite W] in
theorem le_pairGraph_iff (a : W → W → Prop) (G : SimpleGraph W) :
    G ≤ pairGraph a ↔ ∀ x y, G.Adj x y → a x y :=
  ⟨fun hle _ _ hxy => (hle hxy).2.1, fun hall _ _ hxy => ⟨hxy.ne, hall _ _ hxy, hall _ _ hxy.symm⟩⟩

theorem ursell_eq_intervalSum (a : W → W → Prop) : ursell a = intervalSum connSign ⊥ (pairGraph a) := by
  classical
  unfold ursell intervalSum connSign
  refine finsum_congr fun G => ?_
  rw [le_pairGraph_iff]
  by_cases hconn : G.Connected <;> by_cases hall : ∀ x y, G.Adj x y → a x y <;> simp [hconn, hall]

theorem card_eq_finsum {α : Type} [Finite α] (P : α → Prop) [DecidablePred P] :
    (Nat.card {x : α // P x} : ℤ) = ∑ᶠ x, if P x then 1 else 0 := by
  let _ := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

theorem card_trees_eq_intervalSum (a : W → W → Prop) :
    (Nat.card {F : SimpleGraph W // F.IsTree ∧ ∀ x y, F.Adj x y → a x y} : ℤ) =
      intervalSum treeInd ⊥ (pairGraph a) := by
  classical
  rw [card_eq_finsum]
  unfold intervalSum treeInd
  refine finsum_congr fun G => ?_
  rw [le_pairGraph_iff]
  by_cases htree : G.IsTree <;> by_cases hall : ∀ x y, G.Adj x y → a x y <;> simp [htree, hall]

end TreeInequalityAux

/-- The tree inequality [O, (4.6)]: `|u(W)|` is at most the number of the trees whose edges all satisfy `a`. -/
theorem abs_ursell_le (a : W → W → Prop) :
    |ursell a| ≤ Nat.card {F : SimpleGraph W // F.IsTree ∧ ∀ x y, F.Adj x y → a x y} := by
  rw [TreeInequalityAux.ursell_eq_intervalSum, TreeInequalityAux.card_trees_eq_intervalSum]
  exact TreeInequalityAux.abs_intervalSum_le _ ⊥ _ rfl bot_le SimpleGraph.isAcyclic_bot

end HardSphereFluctuations.Proofs.Kinetic
