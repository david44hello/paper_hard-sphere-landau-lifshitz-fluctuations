-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.RootedForest.Graphs

@[expose] public section

/-!
# The exploration of a graph from its roots

The graphs between a forest `F` and a graph `B` are explored edge by edge. An edge of `B` between a rooted component and
another component is either removed from `B` or added to `F`. The exploration stops when a rooted component has `M` or
more vertices. The signed sum over the graphs with such a component is bounded by the number of the stopped forests.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.RootedForestAux

open scoped BigOperators
open Set SimpleGraph

variable {W : Type}

/-- All components of roots have fewer than `M` vertices. -/
def IsSmall (root : W → Prop) (M : ℕ) (G : SimpleGraph W) : Prop := ∀ r, root r → (comp G r).ncard < M

/-- A stopped forest on all vertices: it lives on the reached set, one rooted component is large, and `A` has no edge
outside the reached set. -/
structure IsStopped (root : W → Prop) (M : ℕ) (A F : SimpleGraph W) : Prop where
  acyclic : F.IsAcyclic
  touch : ∀ x y, F.Adj x y → x ∈ reached root F
  one_large : ∃ r₀, root r₀ ∧ M ≤ (comp F r₀).ncard ∧ (comp F r₀).ncard ≤ 2 * M - 2 ∧
    ∀ r, root r → ¬ F.Reachable r₀ r → (comp F r).ncard < M
  outside : ∀ x y, A.Adj x y → x ∈ reached root F ∨ y ∈ reached root F

/-- A stage of the exploration: the forest `F` is selected and the edges of `A` that are not in `B` are removed. -/
structure IsStage (root : W → Prop) (M : ℕ) (A F B : SimpleGraph W) : Prop where
  le : F ≤ B
  acyclic : F.IsAcyclic
  small : IsSmall root M F
  touch : ∀ x y, F.Adj x y → x ∈ reached root F
  outside : ∀ x y, A.Adj x y → ¬ B.Adj x y → x ∈ reached root F ∨ y ∈ reached root F

variable {root : W → Prop} {M : ℕ} {A F B : SimpleGraph W}

theorem IsStage.remove {x y : W} (h : IsStage root M A F B) (hx : x ∈ reached root F) (hF : ¬ F.Adj x y) :
    IsStage root M A F (B \ edge x y) where
  le := le_sdiff_edge_iff.2 ⟨h.le, hF⟩
  acyclic := h.acyclic
  small := h.small
  touch := h.touch
  outside := by
    intro u v hA hB
    by_cases hBuv : B.Adj u v
    · have hedge : (edge x y).Adj u v := by
        by_contra hcon
        exact hB ((SimpleGraph.sdiff_adj ..).2 ⟨hBuv, hcon⟩)
      rcases ((edge_adj ..).1 hedge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hx
      · exact Or.inr hx
    · exact h.outside u v hA hBuv

/-- The edges of the enlarged forest touch its reached set. -/
theorem touch_sup_edge {x y : W} (hne : x ≠ y) (htouch : ∀ u v, F.Adj u v → u ∈ reached root F) (hx : x ∈ reached root F) :
    ∀ u v, (F ⊔ edge x y).Adj u v → u ∈ reached root (F ⊔ edge x y) := by
  have hmono : reached root F ⊆ reached root (F ⊔ edge x y) := reached_mono root le_sup_left
  intro u v huv
  rcases (SimpleGraph.sup_adj ..).1 huv with huv | huv
  · exact hmono (htouch u v huv)
  · rcases ((edge_adj ..).1 huv).1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hmono hx
    · exact reached_closed (hmono hx) (reachable_new_edge hne)

theorem IsStage.add {x y : W} (h : IsStage root M A F B) (hx : x ∈ reached root F) (hB : B.Adj x y)
    (hF : ¬ F.Reachable x y) (hsmall : IsSmall root M (F ⊔ edge x y)) : IsStage root M A (F ⊔ edge x y) B where
  le := (sup_edge_le_iff hB.ne).2 ⟨h.le, hB⟩
  acyclic := h.acyclic.sup_edge_of_not_reachable hF
  small := hsmall
  touch := touch_sup_edge hB.ne h.touch hx
  outside := fun u v hA hBuv =>
    (h.outside u v hA hBuv).imp (fun hu => reached_mono root le_sup_left hu) (fun hv => reached_mono root le_sup_left hv)

/-- A component outside the reached set is a single vertex. -/
theorem comp_eq_singleton (htouch : ∀ u v, F.Adj u v → u ∈ reached root F) {y : W} (hy : y ∉ reached root F) :
    comp F y = {y} := by
  refine Set.Subset.antisymm (fun z hz => ?_) (by simpa using self_mem_comp F y)
  by_contra hne
  obtain ⟨w, hw⟩ := Reachable.nonempty_neighborSet_left (Ne.symm hne) hz
  exact hy (htouch y w hw)

theorem IsStage.ncard_comp_lt (h : IsStage root M A F B) (hM : 2 ≤ M) (y : W) : (comp F y).ncard < M := by
  by_cases hy : y ∈ reached root F
  · obtain ⟨r, hr, hry⟩ := hy
    rw [← comp_eq hry]
    exact h.small r hr
  · rw [comp_eq_singleton h.touch hy, Set.ncard_singleton]
    omega

/-- The exploration stops at a stopped forest. -/
theorem IsStage.isStopped [Finite W] {x y : W} (h : IsStage root M A F B) (hM : 2 ≤ M) (hx : x ∈ reached root F)
    (hB : B.Adj x y) (hF : ¬ F.Reachable x y) (hlarge : ¬ IsSmall root M (F ⊔ edge x y)) (heq : F ⊔ edge x y = B) :
    IsStopped root M A (F ⊔ edge x y) := by
  have htouch := touch_sup_edge hB.ne h.touch hx
  refine ⟨h.acyclic.sup_edge_of_not_reachable hF, htouch, ?_, ?_⟩
  · unfold IsSmall at hlarge
    push Not at hlarge
    obtain ⟨r₀, hr₀, hcard⟩ := hlarge
    have hreach : (F ⊔ edge x y).Reachable x r₀ := by
      by_contra hcon
      rw [comp_sup_edge_of_not hB.ne hcon] at hcard
      exact absurd (h.small r₀ hr₀) (not_lt.2 hcard)
    refine ⟨r₀, hr₀, hcard, ?_, ?_⟩
    · rw [← comp_eq hreach]
      have h1 := Set.ncard_le_ncard (comp_sup_edge_subset F x y) (Set.toFinite _)
      have h2 := Set.ncard_union_le (comp F x) (comp F y)
      have h3 := h.ncard_comp_lt hM x
      have h4 := h.ncard_comp_lt hM y
      omega
    · intro r hr hnot
      have hxr : ¬ (F ⊔ edge x y).Reachable x r := fun hcon => hnot (hreach.symm.trans hcon)
      rw [comp_sup_edge_of_not hB.ne hxr]
      exact h.small r hr
  · intro u v hA
    by_cases hBuv : B.Adj u v
    · exact Or.inl (htouch u v (heq ▸ hBuv))
    · exact (h.outside u v hA hBuv).imp (fun hu => reached_mono root le_sup_left hu)
        (fun hv => reached_mono root le_sup_left hv)

/-- If every edge of `B` at the reached set stays in a component of `F`, then no graph between `F` and `B` has a large
rooted component. -/
theorem isSmall_of_complete [Finite W] (hsmall : IsSmall root M F)
    (hdone : ∀ x y, x ∈ reached root F → B.Adj x y → F.Reachable x y) {G : SimpleGraph W} (hG : G ≤ B) : IsSmall root M G := by
  intro r hr
  refine lt_of_le_of_lt (Set.ncard_le_ncard (fun z hz => ?_) (Set.toFinite _)) (hsmall r hr)
  change G.Reachable r z at hz
  rw [reachable_iff_reflTransGen] at hz
  induction hz with
  | refl => exact self_mem_comp F r
  | tail _ hbc ih => exact Reachable.trans ih (hdone _ _ ⟨r, hr, ih⟩ (hG hbc))

theorem not_isSmall_mono [Finite W] {G G' : SimpleGraph W} (h : G ≤ G') (hG : ¬ IsSmall root M G) : ¬ IsSmall root M G' :=
  fun h' => hG fun r hr => lt_of_le_of_lt (Set.ncard_le_ncard (comp_mono h r) (Set.toFinite _)) (h' r hr)

/-- The signed sum over the graphs between `F` and `B` with a large rooted component. -/
noncomputable def badSum [Finite W] (root : W → Prop) (M : ℕ) (F B : SimpleGraph W) : ℤ :=
  ∑ G ∈ graphs (fun G => F ≤ G ∧ G ≤ B ∧ ¬ IsSmall root M G), sign G

/-- The number of the stopped forests between `F` and `B`. -/
noncomputable def stoppedCount [Finite W] (root : W → Prop) (M : ℕ) (A F B : SimpleGraph W) : ℕ :=
  (graphs (fun G => F ≤ G ∧ G ≤ B ∧ IsStopped root M A G)).card

/-- At a stop all graphs that contain the forest are summed, and their signs cancel unless there is only one. -/
theorem abs_badSum_stop [Finite W] {x y : W} (h : IsStage root M A F B) (hM : 2 ≤ M) (hx : x ∈ reached root F)
    (hB : B.Adj x y) (hF : ¬ F.Reachable x y) (hlarge : ¬ IsSmall root M (F ⊔ edge x y)) :
    |badSum root M (F ⊔ edge x y) B| ≤ stoppedCount root M A (F ⊔ edge x y) B := by
  have hle : F ⊔ edge x y ≤ B := (sup_edge_le_iff hB.ne).2 ⟨h.le, hB⟩
  have hall : graphs (fun G => F ⊔ edge x y ≤ G ∧ G ≤ B ∧ ¬ IsSmall root M G) =
      graphs (fun G => F ⊔ edge x y ≤ G ∧ G ≤ B) := by
    ext G
    simp only [mem_graphs]
    exact ⟨fun hG => ⟨hG.1, hG.2.1⟩, fun hG => ⟨hG.1, hG.2, not_isSmall_mono hG.1 hlarge⟩⟩
  rw [badSum, hall, sum_interval hle]
  split_ifs with heq
  · rw [abs_sign]
    have hmem : F ⊔ edge x y ∈ graphs (fun G => F ⊔ edge x y ≤ G ∧ G ≤ B ∧ IsStopped root M A G) :=
      mem_graphs.2 ⟨le_rfl, hle, h.isStopped hM hx hB hF hlarge heq⟩
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  · simp

theorem ncard_sdiff_lt [Finite W] {F B F' B' : SimpleGraph W} {x y : W} (hF : F ≤ F') (hB : B' ≤ B) (hBxy : B.Adj x y)
    (hFxy : ¬ F.Adj x y) (hnew : F'.Adj x y ∨ ¬ B'.Adj x y) :
    (B'.edgeSet \ F'.edgeSet).ncard < (B.edgeSet \ F.edgeSet).ncard := by
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine (Set.ssubset_iff_of_subset ?_).2 ⟨s(x, y), ⟨hBxy, hFxy⟩, ?_⟩
  · exact Set.sdiff_subset_sdiff (edgeSet_mono hB) (edgeSet_mono hF)
  · rintro ⟨h1, h2⟩
    rcases hnew with h | h
    · exact h2 h
    · exact h h1

/-- **The bound for the graphs with a large rooted component.** -/
theorem abs_badSum_le [Finite W] (hM : 2 ≤ M) (n : ℕ) : ∀ F B : SimpleGraph W, IsStage root M A F B →
    (B.edgeSet \ F.edgeSet).ncard < n → |badSum root M F B| ≤ stoppedCount root M A F B := by
  induction n with
  | zero => intro F B _ hn; omega
  | succ n ih =>
    intro F B h hn
    by_cases hdone : ∀ x y, x ∈ reached root F → B.Adj x y → F.Reachable x y
    · have hempty : graphs (fun G => F ≤ G ∧ G ≤ B ∧ ¬ IsSmall root M G) = ∅ := by
        ext G
        simp only [mem_graphs, Finset.notMem_empty, iff_false]
        exact fun hG => hG.2.2 (isSmall_of_complete h.small hdone hG.2.1)
      rw [badSum, hempty, Finset.sum_empty, abs_zero]
      exact Int.natCast_nonneg _
    · push Not at hdone
      obtain ⟨x, y, hx, hB, hF⟩ := hdone
      have hFadj : ¬ F.Adj x y := fun hcon => hF hcon.reachable
      have hsum : badSum root M F B = badSum root M F (B \ edge x y) + badSum root M (F ⊔ edge x y) B := sum_split _ hB.ne _
      have hcount : stoppedCount root M A F B =
          stoppedCount root M A F (B \ edge x y) + stoppedCount root M A (F ⊔ edge x y) B := card_split _ hB.ne
      have hremove : |badSum root M F (B \ edge x y)| ≤ stoppedCount root M A F (B \ edge x y) := by
        refine ih _ _ (h.remove hx hFadj) (lt_of_lt_of_le (ncard_sdiff_lt le_rfl sdiff_le hB hFadj (Or.inr ?_)) (by omega))
        exact (le_sdiff_edge_iff.1 le_rfl).2
      have hadd : |badSum root M (F ⊔ edge x y) B| ≤ stoppedCount root M A (F ⊔ edge x y) B := by
        by_cases hsmall : IsSmall root M (F ⊔ edge x y)
        · refine ih _ _ (h.add hx hB hF hsmall)
            (lt_of_lt_of_le (ncard_sdiff_lt le_sup_left le_rfl hB hFadj (Or.inl ?_)) (by omega))
          exact ((sup_edge_le_iff hB.ne).1 le_rfl).2
        · exact abs_badSum_stop h hM hx hB hF hsmall
      rw [hsum, hcount, Nat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add hremove hadd)

/-- The start of the exploration. -/
theorem isStage_bot (hM : 2 ≤ M) (root : W → Prop) (A : SimpleGraph W) : IsStage root M A ⊥ A where
  le := bot_le
  acyclic := isAcyclic_bot
  small := by
    intro r _
    have : comp (⊥ : SimpleGraph W) r = {r} := by
      ext y
      simp [comp, reachable_bot, eq_comm]
    rw [this, Set.ncard_singleton]
    omega
  touch := fun _ _ h => absurd h (by simp)
  outside := fun _ _ h h' => absurd h h'

theorem abs_badSum_bot_le [Finite W] (hM : 2 ≤ M) (root : W → Prop) (A : SimpleGraph W) :
    |badSum root M ⊥ A| ≤ stoppedCount root M A ⊥ A :=
  abs_badSum_le hM _ ⊥ A (isStage_bot hM root A) (Nat.lt_succ_self _)

end HardSphereFluctuations.Proofs.Kinetic.RootedForestAux
