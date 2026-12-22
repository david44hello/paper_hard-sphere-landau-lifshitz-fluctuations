-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.TreeInequality
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.RootedForest.Blocks
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.RootedForest.Inner

@[expose] public section

/-!
# Finite algebra: rooted forest stopping

[O, Lemma 4.2], display (4.5), with a proof. The vertices are abstract; in the application they are autonomous clusters.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {W : Type} [Finite W]

open Classical in
/-- `∏ (1 - a_e)` over the pairs in `U`. -/
noncomputable def compat (a : W → W → Prop) (U : Set W) : ℤ := if ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ a x y then 1 else 0

open Classical in
/-- The main term of [O, (4.5)]: the reached set `I` contains the roots and is cut into rooted blocks with fewer than `M`
vertices. -/
noncomputable def stoppingMain (a : W → W → Prop) (root : W → Prop) (M : ℕ) : ℤ :=
  ∑ᶠ I : Set W, if {w | root w} ⊆ I then
    (∑ᶠ 𝓑 : Setoid I, if ∀ b, (∃ w : ClassOf 𝓑 b, root w.1) ∧ Nat.card (ClassOf 𝓑 b) < M then
      ∏ᶠ b, ursell (fun x y : ClassOf 𝓑 b => a x.1 y.1) else 0) * compat a Iᶜ else 0

open Classical in
/-- The dominating sum of [O, Lemma 4.2]: stopped forests on the reached set. -/
noncomputable def stoppingError (a : W → W → Prop) (root : W → Prop) (M : ℕ) : ℤ :=
  ∑ᶠ I : Set W, if {w | root w} ⊆ I then
    (Nat.card {F : SimpleGraph I // IsStoppedForest M (fun w : I => root w) F ∧ ∀ x y : I, F.Adj x y → a x y} : ℤ) *
      compat a Iᶜ else 0

namespace RootedForestAux

open SimpleGraph

/-- The graph of the incompatible pairs. -/
def pairGraph (a : W → W → Prop) (ha : ∀ x y, a x y → a y x) : SimpleGraph W where
  Adj x y := x ≠ y ∧ a x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, ha _ _ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {a : W → W → Prop} (ha : ∀ x y, a x y → a y x) {root : W → Prop} {M : ℕ}

omit [Finite W] in
theorem le_pairGraph_iff {G : SimpleGraph W} : G ≤ pairGraph a ha ↔ ∀ x y, G.Adj x y → a x y :=
  ⟨fun h _ _ hxy => (h hxy).2, fun h _ _ hxy => ⟨hxy.ne, h _ _ hxy⟩⟩

omit [Finite W] in
theorem extend_le_pairGraph_iff {I : Set W} {H : SimpleGraph I} :
    extend H ≤ pairGraph a ha ↔ ∀ x y : I, H.Adj x y → a x y := by
  rw [le_pairGraph_iff]
  constructor
  · exact fun h x y hxy => h _ _ (extend_adj.2 ⟨x.2, y.2, hxy⟩)
  · intro h x y hxy
    obtain ⟨hx, hy, h'⟩ := extend_adj.1 hxy
    exact h _ _ h'

open Classical in
omit [Finite W] in
theorem compat_compl (I : Set W) : compat a Iᶜ = if outer (pairGraph a ha) I = ⊥ then 1 else 0 := by
  have hiff : (∀ x ∈ Iᶜ, ∀ y ∈ Iᶜ, x ≠ y → ¬ a x y) ↔ outer (pairGraph a ha) I = ⊥ := by
    rw [eq_bot_iff]
    constructor
    · exact fun h x y hxy => absurd hxy.1.2 (h x hxy.2.1 y hxy.2.2 hxy.1.1)
    · exact fun h x hx y hy hne hxy => h (show (outer (pairGraph a ha) I).Adj x y from ⟨⟨hne, hxy⟩, hx, hy⟩)
  rw [compat]
  simp only [hiff]

omit [Finite W] in
theorem compat_nonneg (U : Set W) : 0 ≤ compat a U := by
  rw [compat]
  split_ifs <;> simp

/-- The product over all pairs is the signed sum over all graphs. -/
theorem compat_univ : compat a univ = ∑ G ∈ graphs (fun G => ⊥ ≤ G ∧ G ≤ pairGraph a ha), sign G := by
  classical
  have houter : outer (pairGraph a ha) ∅ = pairGraph a ha := by
    ext x y
    simp [outer]
  rw [← Set.compl_empty, compat_compl ha, houter, sum_interval bot_le, sign_bot]
  simp only [eq_comm]

/-- The part of the signed sum without a large rooted component, and the rest. -/
theorem compat_univ_split (root : W → Prop) (M : ℕ) : compat a univ =
    ∑ G ∈ graphs (fun G => G ≤ pairGraph a ha ∧ IsSmall root M G), sign G + badSum root M ⊥ (pairGraph a ha) := by
  classical
  rw [compat_univ ha, ← Finset.sum_filter_add_sum_filter_not _ (fun G => IsSmall root M G), badSum]
  congr 2 <;> ext G <;> simp

/-! ### The dominating sum -/

theorem stoppedCount_le : (stoppedCount root M (pairGraph a ha) ⊥ (pairGraph a ha) : ℤ) ≤ stoppingError a root M := by
  classical
  let _ := Fintype.ofFinite (Set W)
  rw [stoppedCount, Finset.card_eq_sum_card_fiberwise (f := reached root) (t := Finset.univ) (fun _ _ => by simp),
    stoppingError, finsum_eq_sum_of_fintype, Nat.cast_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  have hfilter : (graphs (fun F => ⊥ ≤ F ∧ F ≤ pairGraph a ha ∧ IsStopped root M (pairGraph a ha) F)).filter
      (fun F => reached root F = I) =
      graphs (fun F => (⊥ ≤ F ∧ F ≤ pairGraph a ha ∧ IsStopped root M (pairGraph a ha) F) ∧ reached root F = I) := by
    ext F
    simp
  rw [hfilter]
  rcases Finset.eq_empty_or_nonempty (graphs (fun F =>
    (⊥ ≤ F ∧ F ≤ pairGraph a ha ∧ IsStopped root M (pairGraph a ha) F) ∧ reached root F = I)) with hempty | ⟨F, hF⟩
  · rw [hempty, Finset.card_empty, Nat.cast_zero]
    split_ifs
    · exact mul_nonneg (Int.natCast_nonneg _) (compat_nonneg _)
    · exact le_rfl
  · obtain ⟨⟨-, -, hstop⟩, hI⟩ := mem_graphs.1 hF
    have hroot : {w | root w} ⊆ I := fun r hr => hI ▸ root_mem_reached hr F
    rw [ite_eq_left hroot, compat_compl ha, ite_eq_left (outer_eq_bot hstop hI), mul_one, Nat.cast_le,
      Nat.subtype_card (graphs (fun F : SimpleGraph I => IsStoppedForest M (fun w : I => root w) F ∧
        extend F ≤ pairGraph a ha)) (fun F => by rw [mem_graphs, extend_le_pairGraph_iff])]
    exact card_stopped_fibre_le _ I

/-! ### The main term -/

omit [Finite W] in
/-- The conditions on the blocks are the conditions on the components. -/
theorem isInner_iff {I : Set W} {H : SimpleGraph I} {𝓑 : Setoid I} (h : H.reachableSetoid = 𝓑) :
    IsInner root M H ↔ ∀ b, (∃ w : ClassOf 𝓑 b, root w.1) ∧ Nat.card (ClassOf 𝓑 b) < M := by
  have hreach := reachableSetoid_eq_iff.1 h
  have hclass : ∀ w : I, {l : I | Quotient.mk 𝓑 l = Quotient.mk 𝓑 w} = comp H w := fun w =>
    Set.ext fun l => ⟨fun hl => (hreach w l).2 hl.symm, fun hl => ((hreach w l).1 hl).symm⟩
  have hcard : ∀ w : I, Nat.card (ClassOf 𝓑 (Quotient.mk 𝓑 w)) = (comp H w).ncard := fun w => by
    rw [← hclass w]
    exact Nat.card_coe_set_eq _
  constructor
  · intro hinner b
    obtain ⟨w, rfl⟩ := Quotient.exists_rep b
    obtain ⟨⟨r, hr, hrw⟩, hlt⟩ := hinner w
    exact ⟨⟨⟨r, (hreach r w).1 hrw⟩, hr⟩, (hcard w).trans_lt hlt⟩
  · intro hblock w
    obtain ⟨⟨r, hr⟩, hlt⟩ := hblock (Quotient.mk 𝓑 w)
    exact ⟨⟨r.1, hr, (hreach r.1 w).2 r.2⟩, (hcard w).symm.trans_lt hlt⟩

omit [Finite W] in
theorem finite_setoid (V : Type) [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun π : Setoid V => fun x y => π x y) fun _ _ h => Setoid.ext fun x y => iff_of_eq (congrFun₂ h x y)

open Classical in
/-- The signed sum over the graphs on the reached set, grouped by the components. -/
theorem sum_inner (I : Set W) :
    ∑ H ∈ graphs (fun H : SimpleGraph I => extend H ≤ pairGraph a ha ∧ IsInner root M H), sign H =
      ∑ᶠ 𝓑 : Setoid I, if ∀ b, (∃ w : ClassOf 𝓑 b, root w.1) ∧ Nat.card (ClassOf 𝓑 b) < M then
        ∏ᶠ b, ursell (fun x y : ClassOf 𝓑 b => a x.1 y.1) else 0 := by
  have := finite_setoid I
  let _ := Fintype.ofFinite (Setoid I)
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (g := fun H : SimpleGraph I => H.reachableSetoid)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun 𝓑 _ => ?_
  split_ifs with hblock
  · rw [← sum_blocks (fun x y : I => a x y) 𝓑]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext H
    rw [Finset.mem_filter, mem_graphs, mem_graphs, extend_le_pairGraph_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (isInner_iff h.2).2 hblock⟩, h.2⟩⟩
  · refine Finset.sum_eq_zero fun H hH => ?_
    rw [Finset.mem_filter, mem_graphs] at hH
    exact absurd ((isInner_iff hH.2).1 hH.1.2) hblock

/-- The graphs without a large rooted component give the main term. -/
theorem sum_small : ∑ G ∈ graphs (fun G => G ≤ pairGraph a ha ∧ IsSmall root M G), sign G = stoppingMain a root M := by
  classical
  let _ := Fintype.ofFinite (Set W)
  rw [stoppingMain, finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (g := reached root)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hfilter : (graphs (fun G => G ≤ pairGraph a ha ∧ IsSmall root M G)).filter (fun G => reached root G = I) =
      graphs (fun G => G ≤ pairGraph a ha ∧ IsSmall root M G ∧ reached root G = I) := by
    ext G
    simp [and_assoc]
  rw [hfilter]
  split_ifs with hroot
  · rw [sum_reached _ hroot, sum_inner ha I, compat_compl ha]
  · refine Finset.sum_eq_zero fun G hG => absurd ?_ hroot
    exact fun r hr => (mem_graphs.1 hG).2.2 ▸ root_mem_reached hr G

end RootedForestAux

/-- **Rooted forest stopping**, [O, Lemma 4.2]. -/
theorem rooted_forest_stopping {a : W → W → Prop} (ha : ∀ x y, a x y → a y x) (root : W → Prop) {M : ℕ} (hM : 2 ≤ M) :
    |compat a univ - stoppingMain a root M| ≤ stoppingError a root M := by
  rw [RootedForestAux.compat_univ_split ha root M, RootedForestAux.sum_small ha, add_sub_cancel_left]
  exact (RootedForestAux.abs_badSum_bot_le hM root _).trans (RootedForestAux.stoppedCount_le ha)

end HardSphereFluctuations.Proofs.Kinetic
