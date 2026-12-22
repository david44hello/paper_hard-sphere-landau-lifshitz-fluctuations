-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.TreeInequality
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.LayerBound.LayerHits

@[expose] public section

/-!
# One contact for each edge of the spanning trees

A tree family `T` gives a spanning tree of every block whose edges are clashes. For each pair of clusters that clash,
one contact between them is chosen once and for all. The chosen contacts of the edges of `T` are the encounters. All
collisions and encounters happen at different times, they connect exactly the blocks, and `T` can be read off from the
labels of the encounters.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.LayerBoundAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {V : Type} [Finite V]

/-! ### Pairs of clusters in a block -/

/-- A block with an unordered pair of its clusters. -/
abbrev PairIn (y : Layer V) : Type := Σ b : Quotient y.1, Sym2 (Quotient (y.2 b))

/-- The pair as a pair of clusters of the layer. -/
def pairAt {y : Layer V} (p : PairIn y) : Sym2 (ClusterIn y) := p.2.map (Sigma.mk p.1)

omit [Finite V] in
theorem clusterMk_injective {y : Layer V} (b : Quotient y.1) :
    Function.Injective fun c : Quotient (y.2 b) => (⟨b, c⟩ : ClusterIn y) := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

omit [Finite V] in
theorem pairAt_injective (y : Layer V) : Function.Injective (pairAt (y := y)) := by
  rintro ⟨b, p⟩ ⟨b', p'⟩ h
  have hb : b = b' := by
    induction p with | _ c d => ?_
    induction p' with | _ c' d' => ?_
    simp only [pairAt, Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with h | h
    · exact congrArg Sigma.fst h.1
    · exact congrArg Sigma.fst h.1
  subst hb
  exact congrArg (Sigma.mk b) (Sym2.map.injective (clusterMk_injective b) h)

variable (Q : Slab) (y : Layer V) (x : V → Phase)

/-- The spanning trees of a block whose edges are clashes. -/
abbrev TreeOf (b : Quotient y.1) : Type :=
  {F : SimpleGraph (Quotient (y.2 b)) // F.IsTree ∧ ∀ c c', F.Adj c c' → Q.Clash (y.2 b) (fun k => x k) c c'}

/-- `e` is a contact between the two clusters of `p`. -/
def IsEncounter (p : PairIn y) (e : ℝ × V × V) : Prop :=
  e.1 ∈ Ioo 0 Q.τ ∧ PathContact Q.ε (Q.layerFlow y x) e.1 e.2.1 e.2.2 ∧
    s(clusterAt y e.2.1, clusterAt y e.2.2) = pairAt p

/-- The chosen contact of a pair of clusters. -/
noncomputable def pick (p : {p : PairIn y // ∃ e, IsEncounter Q y x p e}) : ℝ × V × V := p.2.choose

variable {Q y x}

theorem pick_spec (p : {p : PairIn y // ∃ e, IsEncounter Q y x p e}) : IsEncounter Q y x p.1 (pick Q y x p) :=
  p.2.choose_spec

theorem pick_injective : Function.Injective (pick Q y x) := fun p p' h => by
  have h1 := (pick_spec p).2.2
  rw [h, (pick_spec p').2.2] at h1
  exact Subtype.ext (pairAt_injective y h1.symm)

/-- The edges of a tree family. -/
def edgesOf (T : ∀ b, TreeOf Q y x b) : Set (PairIn y) := {p | p.2 ∈ (T p.1).1.edgeSet}

theorem edgesOf_injective : Function.Injective (edgesOf (Q := Q) (y := y) (x := x)) := fun T T' h => by
  funext b
  refine Subtype.ext (SimpleGraph.ext ?_)
  funext c c'
  have h1 : (⟨b, s(c, c')⟩ : PairIn y) ∈ edgesOf T ↔ (⟨b, s(c, c')⟩ : PairIn y) ∈ edgesOf T' := by rw [h]
  exact propext h1

theorem exists_encounter (hg : IsGoodStart Q y x) (T : ∀ b, TreeOf Q y x b) {p : PairIn y} (hp : p ∈ edgesOf T) :
    ∃ e, IsEncounter Q y x p e := by
  obtain ⟨b, p⟩ := p
  induction p with | _ c c' => ?_
  have hadj : (T b).1.Adj c c' := hp
  obtain ⟨t, ht, a, a', ha, ha', hc⟩ := exists_contact_of_clash hg ((T b).2.2 c c' hadj)
  exact ⟨(t, a, a'), ht, hc, by simp only [ha, ha', pairAt, Sym2.map_mk]⟩

/-- The chosen contacts of the edges of a tree family. -/
def encounters (T : ∀ b, TreeOf Q y x b) : Set (ℝ × V × V) := {e | ∃ p, p.1 ∈ edgesOf T ∧ pick Q y x p = e}

theorem encounter_spec {T : ∀ b, TreeOf Q y x b} {e : ℝ × V × V} (he : e ∈ encounters T) :
    ∃ p ∈ edgesOf T, IsEncounter Q y x p e := by
  obtain ⟨p, hp, rfl⟩ := he
  exact ⟨p.1, hp, pick_spec p⟩

theorem encounter_unique {T T' : ∀ b, TreeOf Q y x b} {e e' : ℝ × V × V} (he : e ∈ encounters T)
    (he' : e' ∈ encounters T')
    (h : s(clusterAt y e.2.1, clusterAt y e.2.2) = s(clusterAt y e'.2.1, clusterAt y e'.2.2)) : e = e' := by
  obtain ⟨p, -, rfl⟩ := he
  obtain ⟨p', -, rfl⟩ := he'
  rw [(pick_spec p).2.2, (pick_spec p').2.2] at h
  rw [Subtype.ext (pairAt_injective y h)]

/-- An encounter is between two different clusters of one block. -/
theorem encounter_clusters {T : ∀ b, TreeOf Q y x b} {e : ℝ × V × V} (he : e ∈ encounters T) :
    ∃ b c c', (T b).1.Adj c c' ∧ clusterAt y e.2.1 = ⟨b, c⟩ ∧ clusterAt y e.2.2 = ⟨b, c'⟩ := by
  obtain ⟨⟨b, p⟩, hp, -, -, h⟩ := encounter_spec he
  induction p with | _ c c' => ?_
  have hadj : (T b).1.Adj c c' := hp
  simp only [pairAt, Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with h | h
  · exact ⟨b, c, c', hadj, h⟩
  · exact ⟨b, c', c, hadj.symm, h⟩

theorem encounter_ne {T : ∀ b, TreeOf Q y x b} {e : ℝ × V × V} (he : e ∈ encounters T) :
    clusterAt y e.2.1 ≠ clusterAt y e.2.2 := by
  obtain ⟨b, c, c', hadj, h, h'⟩ := encounter_clusters he
  rw [h, h']
  exact fun h => hadj.ne (clusterMk_injective b h)

/-- The tree family can be read off from the labels of the encounters. -/
theorem edgesOf_subset (hg : IsGoodStart Q y x) {T T' : ∀ b, TreeOf Q y x b}
    (h : ∀ a b, (∃ t, (t, a, b) ∈ encounters T) → ∃ t, (t, a, b) ∈ encounters T') : edgesOf T ⊆ edgesOf T' := by
  intro p hp
  obtain ⟨t, ht⟩ := h _ _ ⟨_, ⟨⟨p, exists_encounter hg T hp⟩, hp, rfl⟩⟩
  obtain ⟨p', hp', -, -, h1⟩ := encounter_spec ht
  have h2 := (pick_spec ⟨p, exists_encounter hg T hp⟩).2.2
  have h3 : p = p' := pairAt_injective y (h2.symm.trans h1)
  rwa [h3]

/-! ### Counting -/

theorem ncard_encounters (hg : IsGoodStart Q y x) (T : ∀ b, TreeOf Q y x b) :
    (encounters T).ncard + Nat.card (Quotient y.1) = Nat.card (ClusterIn y) := by
  have h1 : encounters T = pick Q y x '' (Subtype.val ⁻¹' edgesOf T) := rfl
  have h2 : edgesOf T ⊆ range (Subtype.val : {p : PairIn y // ∃ e, IsEncounter Q y x p e} → PairIn y) :=
    fun p hp => ⟨⟨p, exists_encounter hg T hp⟩, rfl⟩
  have e : edgesOf T ≃ Σ b, (T b).1.edgeSet :=
    ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩, fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have h3 : ∀ b, Nat.card (T b).1.edgeSet + 1 = Nat.card (Quotient (y.2 b)) := fun b =>
    (SimpleGraph.isTree_iff_connected_and_card.1 (T b).2.1).2
  let _ := Fintype.ofFinite (Quotient y.1)
  rw [h1, ncard_image_of_injective _ pick_injective, ncard_preimage_of_injective_subset_range Subtype.val_injective h2,
    ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma, Nat.card_sigma,
    Finset.sum_congr rfl fun b _ => (h3 b).symm,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card (α := Quotient y.1)]
  simp

theorem encounters_finite (T : ∀ b, TreeOf Q y x b) : (encounters T).Finite :=
  (toFinite (Subtype.val ⁻¹' edgesOf T)).image (pick Q y x)

/-- What a layer with a weight different from zero gives. -/
theorem block_spec (h : Q.layerWeight y x ≠ 0) (b : Quotient y.1) :
    (∀ q, Q.IsCluster fun k : ClassOf (y.2 b) q => x k.1.1) ∧ Nat.card (Quotient (y.2 b)) < Q.M ∧
      Q.blockWeight (y.2 b) (fun k => x k) = ursell (Q.Clash (y.2 b) fun k => x k) := by
  let _ := Fintype.ofFinite (Quotient y.1)
  unfold Slab.layerWeight at h
  rw [finprod_eq_prod_of_fintype, Finset.prod_ne_zero_iff] at h
  have hb := h b (Finset.mem_univ b)
  unfold Slab.blockWeight at hb ⊢
  split_ifs at hb ⊢ with hc
  · exact ⟨hc.1, hc.2, rfl⟩
  · exact absurd rfl hb

/-- The weight of a layer is at most the number of the tree families. -/
theorem abs_layerWeight_le (h : Q.layerWeight y x ≠ 0) :
    |Q.layerWeight y x| ≤ Nat.card (∀ b, TreeOf Q y x b) := by
  let _ := Fintype.ofFinite (Quotient y.1)
  have h1 : Q.layerWeight y x = ∏ b, ursell (Q.Clash (y.2 b) fun k => x k) := by
    unfold Slab.layerWeight
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_congr rfl fun b _ => (block_spec h b).2.2
  rw [h1, Finset.abs_prod, Nat.card_pi, Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun b _ => abs_nonneg _) fun b _ => abs_ursell_le _

/-! ### Connection and the sets of classes -/

/-- The encounters connect the clusters of each block. -/
theorem blocks_connect (hg : IsGoodStart Q y x) (T : ∀ b, TreeOf Q y x b) {S : V → V → Prop}
    (h1 : ∀ a a', clusterAt y a = clusterAt y a' → Relation.EqvGen S a a')
    (h2 : ∀ a a', (∃ t, (t, a, a') ∈ encounters T) → S a a') {a a' : V}
    (h : Quotient.mk y.1 a = Quotient.mk y.1 a') : Relation.EqvGen S a a' := by
  have hadj : ∀ b c c', (T b).1.Adj c c' → ∃ k k', clusterAt y k = ⟨b, c⟩ ∧ clusterAt y k' = ⟨b, c'⟩ ∧
      Relation.EqvGen S k k' := fun b c c' hcc => by
    have hp : (⟨b, s(c, c')⟩ : PairIn y) ∈ edgesOf T := hcc
    have he : pick Q y x ⟨_, exists_encounter hg T hp⟩ ∈ encounters T := ⟨_, hp, rfl⟩
    have hs := (pick_spec ⟨_, exists_encounter hg T hp⟩).2.2
    have hr := Relation.EqvGen.rel _ _ (h2 _ _ ⟨_, he⟩)
    simp only [pairAt, Sym2.map_mk, Sym2.eq_iff] at hs
    rcases hs with hs | hs
    · exact ⟨_, _, hs.1, hs.2, hr⟩
    · exact ⟨_, _, hs.2, hs.1, Relation.EqvGen.symm _ _ hr⟩
  have hwalk : ∀ b c c', (T b).1.Walk c c' → ∀ k k', clusterAt y k = ⟨b, c⟩ → clusterAt y k' = ⟨b, c'⟩ →
      Relation.EqvGen S k k' := fun b c c' p => by
    induction p with
    | nil => exact fun k k' hk hk' => h1 k k' (hk.trans hk'.symm)
    | cons hcc p ih =>
      intro k k' hk hk'
      obtain ⟨l, l', hl, hl', hll⟩ := hadj b _ _ hcc
      exact ((h1 k l (hk.trans hl.symm)).trans _ _ _ hll).trans _ _ _ (ih l' k' hl' hk')
  obtain ⟨p⟩ := (T (Quotient.mk y.1 a')).2.1.connected.preconnected (Quotient.mk _ ⟨a, h⟩) (Quotient.mk _ ⟨a', rfl⟩)
  exact hwalk _ _ _ p a a' (clusterAt_mk (⟨a, h⟩ : ClassOf y.1 (Quotient.mk y.1 a'))) rfl

omit [Finite V] in
/-- The classes that meet `S` are as many as the values on `S`. -/
theorem ncard_fibers {W : Type*} (g : V → W) (S : Set V) :
    ((fun l => {k | g k = g l}) '' S).ncard = (g '' S).ncard := by
  have h : (fun l => {k | g k = g l}) '' S = (fun w => {k | g k = w}) '' (g '' S) := by rw [image_image]
  rw [h]
  refine InjOn.ncard_image ?_
  rintro _ ⟨k, -, rfl⟩ w' - hw
  have hk : k ∈ {k' | g k' = g k} := rfl
  rw [show {k' | g k' = g k} = {k' | g k' = w'} from hw] at hk
  exact hk

omit [Finite V] in
theorem clusterAt_surjective (y : Layer V) : Function.Surjective (clusterAt y) := by
  rintro ⟨b, c⟩
  obtain ⟨k, rfl⟩ := Quotient.exists_rep c
  exact ⟨k.1, clusterAt_mk k⟩

omit [Finite V] in
/-- The clusters of the block `b`. -/
theorem ncard_clusters (y : Layer V) (b : Quotient y.1) :
    (clusterAt y '' {k | Quotient.mk y.1 k = b}).ncard = Nat.card (Quotient (y.2 b)) := by
  have h : clusterAt y '' {k | Quotient.mk y.1 k = b} =
      (fun c : Quotient (y.2 b) => (⟨b, c⟩ : ClusterIn y)) '' univ := by
    ext w
    simp only [mem_image, mem_ofPred_eq, mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨_, (clusterAt_mk (⟨k, hk⟩ : ClassOf y.1 b)).symm⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨k, rfl⟩ := Quotient.exists_rep c
      exact ⟨k.1, k.2, clusterAt_mk k⟩
  rw [h, ncard_image_of_injective _ (clusterMk_injective b), ncard_univ]

/-! ### All events in the order of time -/

/-- The collisions with the flag `true` and the encounters with the flag `false`. -/
def events (T : ∀ b, TreeOf Q y x b) : Set (ℝ × V × V × Bool) :=
  {p | (p.2.2.2 = true ∧ (p.1, p.2.1, p.2.2.1) ∈ layerHits Q y x) ∨
    (p.2.2.2 = false ∧ (p.1, p.2.1, p.2.2.1) ∈ encounters T)}

theorem events_finite (hg : IsGoodStart Q y x) (T : ∀ b, TreeOf Q y x b) : (events T).Finite := by
  refine (((layerHits_finite hg).image fun h => (h.1, h.2.1, h.2.2, true)).union
    ((encounters_finite T).image fun h => (h.1, h.2.1, h.2.2, false))).subset ?_
  rintro ⟨t, a, b, s⟩ (⟨hs, h⟩ | ⟨hs, h⟩)
  · simp only at hs h
    exact Or.inl ⟨_, h, by rw [hs]⟩
  · simp only at hs h
    exact Or.inr ⟨_, h, by rw [hs]⟩

theorem event_contact (hg : IsGoodStart Q y x) {T : ∀ b, TreeOf Q y x b} {p : ℝ × V × V × Bool} (hp : p ∈ events T) :
    p.1 ∈ Ioo 0 Q.τ ∧ PathContact Q.ε (Q.layerFlow y x) p.1 p.2.1 p.2.2.1 := by
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩
  · have h := hit_spec hg h
    exact ⟨h.1, h.2.1⟩
  · obtain ⟨_, -, h⟩ := encounter_spec h
    exact ⟨h.1, h.2.1⟩

/-- A collision and an encounter happen at different times. -/
theorem hit_ne_encounter (hg : IsGoodStart Q y x) {T : ∀ b, TreeOf Q y x b} {h e : ℝ × V × V}
    (hh : h ∈ layerHits Q y x) (he : e ∈ encounters T) : h.1 ≠ e.1 := by
  intro ht
  obtain ⟨h1, h2, h3⟩ := hit_spec hg hh
  obtain ⟨_, -, -, h4, -⟩ := encounter_spec he
  rw [← ht] at h4
  have hne := encounter_ne he
  rcases hg.times h.1 ⟨h1.1, h1.2.le⟩ _ _ _ _ h2 h4 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨h5, -⟩
  · exact hne (by rw [e1, e2, h3])
  · exact hne (by rw [e1, e2, h3])
  · exact h5 h3

theorem encounters_tie (hg : IsGoodStart Q y x) {T : ∀ b, TreeOf Q y x b} {e e' : ℝ × V × V}
    (he : e ∈ encounters T) (he' : e' ∈ encounters T) (ht : e.1 = e'.1) : e = e' := by
  refine encounter_unique he he' ?_
  obtain ⟨_, -, h1, h2, -⟩ := encounter_spec he
  obtain ⟨_, -, -, h2', -⟩ := encounter_spec he'
  rw [← ht] at h2'
  rw [Sym2.eq_iff]
  rcases hg.times e.1 ⟨h1.1, h1.2.le⟩ _ _ _ _ h2 h2' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
  · exact Or.inl ⟨by rw [e1], by rw [e2]⟩
  · exact Or.inr ⟨by rw [e2], by rw [e1]⟩
  · exact Or.inl ⟨e1.symm, e2.symm⟩
  · exact Or.inr ⟨e2.symm, e1.symm⟩

/-- All events happen at different times. -/
theorem events_tie (hg : IsGoodStart Q y x) (T : ∀ b, TreeOf Q y x b) : InjOn Prod.fst (events T) := by
  rintro ⟨t, a, b, s⟩ hp ⟨t', a', b', s'⟩ hp' ht
  simp only [events, mem_ofPred_eq] at hp hp' ht
  rcases hp with ⟨hs, h⟩ | ⟨hs, h⟩ <;> rcases hp' with ⟨hs', h'⟩ | ⟨hs', h'⟩
  · have h1 := hits_tie hg h h' ht
    simp only [Prod.mk.injEq] at h1 ⊢
    exact ⟨h1.1, h1.2.1, h1.2.2, hs.trans hs'.symm⟩
  · exact absurd ht (hit_ne_encounter hg h h')
  · exact absurd ht.symm (hit_ne_encounter hg h' h)
  · have h1 := encounters_tie hg h h' ht
    simp only [Prod.mk.injEq] at h1 ⊢
    exact ⟨h1.1, h1.2.1, h1.2.2, hs.trans hs'.symm⟩

/-- A finite set with different times is a list in the order of time. -/
theorem exists_sorted_list {α : Type*} {S : Set α} (hS : S.Finite) {f : α → ℝ} (hf : InjOn f S) :
    ∃ C : List α, C.Nodup ∧ (∀ p, p ∈ C ↔ p ∈ S) ∧ C.Pairwise fun p q => f p < f q := by
  classical
  let r : α → α → Prop := fun p q => f p ≤ f q
  have : Std.Total r := ⟨fun p q => le_total (f p) (f q)⟩
  have : IsTrans α r := ⟨fun p q s h h' => le_trans (α := ℝ) h h'⟩
  have hmem : ∀ p, p ∈ hS.toFinset.toList.insertionSort r ↔ p ∈ S := fun p => by simp
  have hnd : (hS.toFinset.toList.insertionSort r).Nodup :=
    (List.perm_insertionSort r _).nodup_iff.2 (Finset.nodup_toList _)
  refine ⟨_, hnd, hmem, ?_⟩
  refine ((List.pairwise_insertionSort r hS.toFinset.toList).and hnd).imp_of_mem fun {p q} hp hq h => ?_
  exact h.1.lt_of_ne fun he => h.2 (hf ((hmem p).1 hp) ((hmem q).1 hq) he)

end HardSphereFluctuations.Proofs.Kinetic.LayerBoundAux
