-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabIdentity.Clusters
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabIdentity.Graphs

@[expose] public section

/-!
# The kernels as sums over cluster partitions

A layer is a partition into clusters and a partition of the clusters into blocks. So the kernel (4.9) is a sum over the
partitions into clusters with the rooted block sum as a weight, and the stopped kernel is such a sum with the number of the
stopped forests.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.SlabIdentityAux

open scoped BigOperators ENNReal NNReal Topology
open Set Function

/-! ### Layers and pairs of partitions -/

section Stack

variable {V : Type}

/-- The layer with the clusters `p.1` and the blocks `p.2` of clusters. -/
def stack (p : Σ 𝒞 : Setoid V, Setoid (Quotient 𝒞)) : Layer V :=
  ⟨p.2.comap (Quotient.mk p.1), fun _ => p.1.comap Subtype.val⟩

/-- Two labels are in the same block and in the same cluster of this block. -/
def SameCluster (y : Layer V) (l l' : V) : Prop :=
  ∃ h : Quotient.mk y.1 l' = Quotient.mk y.1 l, y.2 (Quotient.mk y.1 l) ⟨l, rfl⟩ ⟨l', h⟩

theorem sameCluster_iff (y : Layer V) {b : Quotient y.1} (k k' : ClassOf y.1 b) :
    SameCluster y k.1 k'.1 ↔ y.2 b k k' := by
  obtain ⟨l, rfl⟩ := k
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨k'.2, h⟩⟩

theorem layer_ext {y y' : Layer V} (h1 : ∀ l l', y.1 l l' ↔ y'.1 l l')
    (h2 : ∀ l l', SameCluster y l l' ↔ SameCluster y' l l') : y = y' := by
  obtain ⟨r, F⟩ := y
  obtain ⟨r', F'⟩ := y'
  obtain rfl : r = r' := Setoid.ext h1
  refine Sigma.ext rfl (heq_of_eq (funext fun b => Setoid.ext fun k k' => ?_))
  exact ((sameCluster_iff ⟨r, F⟩ k k').symm.trans (h2 k.1 k'.1)).trans (sameCluster_iff ⟨r, F'⟩ k k')

theorem sameCluster_stack (p : Σ 𝒞 : Setoid V, Setoid (Quotient 𝒞)) (l l' : V) : SameCluster (stack p) l l' ↔ p.1 l l' := by
  refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨?_, h⟩⟩
  refine Quotient.sound ?_
  change p.2 (Quotient.mk p.1 l') (Quotient.mk p.1 l)
  rw [mk_eq_iff.2 h]

/-- The clusters of a layer. -/
def clustersOf (y : Layer V) : Setoid V where
  r := SameCluster y
  iseqv := by
    refine ⟨fun l => ⟨rfl, (y.2 _).refl _⟩, ?_, ?_⟩
    · rintro l l' ⟨h, hl⟩
      exact (sameCluster_iff y (b := Quotient.mk y.1 l) ⟨l', h⟩ ⟨l, rfl⟩).2 ((y.2 _).symm hl)
    · rintro l l' l'' ⟨h, hl⟩ hl'
      have h' : Quotient.mk y.1 l'' = Quotient.mk y.1 l := hl'.1.trans h
      exact ⟨h', (y.2 _).trans hl ((sameCluster_iff y (b := Quotient.mk y.1 l) ⟨l', h⟩ ⟨l'', h'⟩).1 hl')⟩

/-- The block of a cluster. -/
def blockOf (y : Layer V) : Quotient (clustersOf y) → Quotient y.1 := Quotient.lift (Quotient.mk y.1) fun _ _ h => h.1.symm

theorem stack_bijective : Bijective (stack : (Σ 𝒞 : Setoid V, Setoid (Quotient 𝒞)) → Layer V) := by
  constructor
  · rintro ⟨𝒞, 𝓑⟩ ⟨𝒞', 𝓑'⟩ h
    obtain rfl : 𝒞 = 𝒞' := Setoid.ext fun l l' => by
      rw [← sameCluster_stack ⟨𝒞, 𝓑⟩ l l', h, sameCluster_stack]
    refine Sigma.ext rfl (heq_of_eq (Setoid.ext fun q q' => ?_))
    induction q using Quotient.inductionOn with | _ l
    induction q' using Quotient.inductionOn with | _ l'
    exact iff_of_eq (congrArg (fun y : Layer V => y.1 l l') h)
  · refine fun y => ⟨⟨clustersOf y, Setoid.ker (blockOf y)⟩, layer_ext (fun l l' => ?_) fun l l' => ?_⟩
    · exact mk_eq_iff (r := y.1)
    · rw [sameCluster_stack]
      rfl

end Stack

/-! ### Classes of a restricted partition -/

section Quotients

variable {A V : Type}

/-- The classes that meet the range of `f`. -/
noncomputable def quotientEquiv (𝒞 : Setoid V) (f : A → V) (P : Quotient 𝒞 → Prop) (h1 : ∀ a, P (Quotient.mk 𝒞 (f a)))
    (h2 : ∀ q, P q → ∃ a, Quotient.mk 𝒞 (f a) = q) : Quotient (𝒞.comap f) ≃ {q // P q} :=
  Equiv.ofBijective (Quotient.lift (fun a => ⟨Quotient.mk 𝒞 (f a), h1 a⟩) fun _ _ h => Subtype.ext (Quotient.sound h)) (by
    constructor
    · intro q q' h
      induction q using Quotient.inductionOn with | _ a
      induction q' using Quotient.inductionOn with | _ a'
      exact mk_comap_eq_iff.2 (congrArg Subtype.val h)
    · rintro ⟨q, hq⟩
      obtain ⟨a, rfl⟩ := h2 q hq
      exact ⟨Quotient.mk _ a, rfl⟩)

theorem quotientEquiv_mk (𝒞 : Setoid V) (f : A → V) (P : Quotient 𝒞 → Prop) (h1 : ∀ a, P (Quotient.mk 𝒞 (f a)))
    (h2 : ∀ q, P q → ∃ a, Quotient.mk 𝒞 (f a) = q) (a : A) :
    (quotientEquiv 𝒞 f P h1 h2 (Quotient.mk _ a)).1 = Quotient.mk 𝒞 (f a) := rfl

/-- The blocks of labels are the blocks of clusters. -/
noncomputable def blockEquiv (𝒞 : Setoid V) (𝓑 : Setoid (Quotient 𝒞)) : Quotient (𝓑.comap (Quotient.mk 𝒞)) ≃ Quotient 𝓑 :=
  Equiv.ofBijective (Quotient.lift (fun l => Quotient.mk 𝓑 (Quotient.mk 𝒞 l)) fun _ _ h => Quotient.sound h) (by
    constructor
    · intro q q' h
      induction q using Quotient.inductionOn with | _ a
      induction q' using Quotient.inductionOn with | _ a'
      exact mk_comap_eq_iff.2 h
    · intro b
      induction b using Quotient.inductionOn with | _ q
      induction q using Quotient.inductionOn with | _ l
      exact ⟨Quotient.mk _ l, rfl⟩)

theorem blockEquiv_mk (𝒞 : Setoid V) (𝓑 : Setoid (Quotient 𝒞)) (l : V) :
    blockEquiv 𝒞 𝓑 (Quotient.mk _ l) = Quotient.mk 𝓑 (Quotient.mk 𝒞 l) := rfl

/-- The clusters in one block. -/
noncomputable def blockClusters (𝒞 : Setoid V) (𝓑 : Setoid (Quotient 𝒞)) (b : Quotient (𝓑.comap (Quotient.mk 𝒞))) :
    Quotient (𝒞.comap (Subtype.val : ClassOf (𝓑.comap (Quotient.mk 𝒞)) b → V)) ≃ ClassOf 𝓑 (blockEquiv 𝒞 𝓑 b) :=
  quotientEquiv 𝒞 Subtype.val (fun q => Quotient.mk 𝓑 q = blockEquiv 𝒞 𝓑 b)
    (fun k => by rw [← blockEquiv_mk, k.2]) fun q hq => by
      induction q using Quotient.inductionOn with | _ l
      exact ⟨⟨l, (blockEquiv 𝒞 𝓑).injective hq⟩, rfl⟩

theorem blockClusters_mk (𝒞 : Setoid V) (𝓑 : Setoid (Quotient 𝒞)) (b : Quotient (𝓑.comap (Quotient.mk 𝒞)))
    (k : ClassOf (𝓑.comap (Quotient.mk 𝒞)) b) : (blockClusters 𝒞 𝓑 b (Quotient.mk _ k)).1 = Quotient.mk 𝒞 k.1 := rfl

theorem isSaturated_block (𝒞 : Setoid V) (𝓑 : Setoid (Quotient 𝒞)) (b : Quotient (𝓑.comap (Quotient.mk 𝒞))) :
    IsSaturated 𝒞 (Subtype.val : ClassOf (𝓑.comap (Quotient.mk 𝒞)) b → V) := fun k l h => by
  refine ⟨⟨l, ?_⟩, rfl⟩
  rw [← k.2, mk_comap_eq_iff, mk_eq_iff.2 h]

end Quotients

/-! ### The weights of a layer -/

section Weights

variable {V : Type} [Finite V] {Q : Slab} {m : ℕ}

/-- All classes of `𝒞` are clusters. -/
def AllClusters (Q : Slab) (𝒞 : Setoid V) (X : V → Phase) : Prop := ∀ q, Q.IsCluster fun k : ClassOf 𝒞 q => X k

theorem blockWeight_stack (hε : 0 < Q.ε) {𝒞 : Setoid V} (𝓑 : Setoid (Quotient 𝒞)) {X : V → Phase}
    (hX : IsInternal Q 𝒞 X) (b : Quotient (𝓑.comap (Quotient.mk 𝒞))) :
    Q.blockWeight (𝒞.comap (Subtype.val : ClassOf (𝓑.comap (Quotient.mk 𝒞)) b → V)) (fun k => X k) =
      open Classical in
      if (∀ w : ClassOf 𝓑 (blockEquiv 𝒞 𝓑 b), Q.IsCluster fun k : ClassOf 𝒞 w.1 => X k) ∧
        Nat.card (ClassOf 𝓑 (blockEquiv 𝒞 𝓑 b)) < Q.M then
        ursell (fun x y : ClassOf 𝓑 (blockEquiv 𝒞 𝓑 b) => Q.Clash 𝒞 X x.1 y.1) else 0 := by
  classical
  have hs := isSaturated_block 𝒞 𝓑 b
  have h1 : (∀ q, Q.IsCluster fun k : ClassOf (𝒞.comap (Subtype.val : ClassOf (𝓑.comap (Quotient.mk 𝒞)) b → V)) q => X k.1) ↔
      ∀ w : ClassOf 𝓑 (blockEquiv 𝒞 𝓑 b), Q.IsCluster fun k : ClassOf 𝒞 w.1 => X k := by
    rw [← (blockClusters 𝒞 𝓑 b).forall_congr_right]
    refine forall_congr' fun q => ?_
    induction q using Quotient.inductionOn with | _ k
    exact isCluster_restrict hε Subtype.val_injective hs X k
  have h2 := ursell_congr (blockClusters 𝒞 𝓑 b)
    (a := Q.Clash (𝒞.comap (Subtype.val : ClassOf (𝓑.comap (Quotient.mk 𝒞)) b → V)) fun k => X k)
    (a' := fun x y => Q.Clash 𝒞 X x.1 y.1) fun q q' => by
      induction q using Quotient.inductionOn with | _ k
      induction q' using Quotient.inductionOn with | _ k'
      exact clash_restrict hε Subtype.val_injective hs hX k k'
  unfold Slab.blockWeight
  rw [Nat.card_congr (blockClusters 𝒞 𝓑 b), h2]
  simp only [h1]

theorem layerWeight_stack (hε : 0 < Q.ε) {𝒞 : Setoid V} (𝓑 : Setoid (Quotient 𝒞)) {X : V → Phase}
    (hX : IsInternal Q 𝒞 X) : Q.layerWeight (stack ⟨𝒞, 𝓑⟩) X =
      open Classical in
      if AllClusters Q 𝒞 X ∧ ∀ b, Nat.card (ClassOf 𝓑 b) < Q.M then
        ∏ᶠ b, ursell (fun x y : ClassOf 𝓑 b => Q.Clash 𝒞 X x.1 y.1) else 0 := by
  classical
  have h1 : Q.layerWeight (stack ⟨𝒞, 𝓑⟩) X = ∏ᶠ b : Quotient 𝓑,
      if (∀ w : ClassOf 𝓑 b, Q.IsCluster fun k : ClassOf 𝒞 w.1 => X k) ∧ Nat.card (ClassOf 𝓑 b) < Q.M then
        ursell (fun x y : ClassOf 𝓑 b => Q.Clash 𝒞 X x.1 y.1) else 0 := by
    rw [← finprod_comp_equiv (blockEquiv 𝒞 𝓑)]
    exact finprod_congr fun b => (blockWeight_stack hε 𝓑 hX b).trans (by congr)
  have h2 : (∀ b, (∀ w : ClassOf 𝓑 b, Q.IsCluster fun k : ClassOf 𝒞 w.1 => X k) ∧ Nat.card (ClassOf 𝓑 b) < Q.M) ↔
      AllClusters Q 𝒞 X ∧ ∀ b, Nat.card (ClassOf 𝓑 b) < Q.M :=
    ⟨fun h => ⟨fun q => (h _).1 ⟨q, rfl⟩, fun b => (h b).2⟩, fun h b => ⟨fun w => h.1 w.1, h.2 b⟩⟩
  rw [h1, finprod_ite_zero]
  simp only [h2]

theorem layerEvolve_stack (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {𝒞 : Setoid V} (𝓑 : Setoid (Quotient 𝒞)) (O : Observation m)
    (i : ℕ) (X : V → Marked m) (l : V) : layerEvolve Q O i (stack ⟨𝒞, 𝓑⟩) X l = clusterEvolve Q O i 𝒞 X l :=
  clusterEvolve_restrict hε hτ Subtype.val_injective (isSaturated_block 𝒞 𝓑 _) O i X ⟨l, rfl⟩

end Weights

/-! ### The kernels -/

section Kernels

variable {S J : Type} [Finite S] [Finite J] {Q : Slab} {m : ℕ}

/-- The class contains a root. -/
def IsRoot (𝒞 : Setoid (S ⊕ J)) (q : Quotient 𝒞) : Prop := ∃ a : S, Quotient.mk 𝒞 (.inl a) = q

omit [Finite S] [Finite J] in
theorem isRooted_stack {𝒞 : Setoid (S ⊕ J)} (𝓑 : Setoid (Quotient 𝒞)) :
    (stack ⟨𝒞, 𝓑⟩).IsRooted ↔ ∀ b, ∃ w : ClassOf 𝓑 b, IsRoot 𝒞 w.1 := by
  unfold Layer.IsRooted
  rw [← (blockEquiv 𝒞 𝓑).forall_congr_right]
  refine forall_congr' fun b => ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨Quotient.mk 𝒞 (.inl a), rfl⟩, a, rfl⟩
  · rintro ⟨⟨_, hw⟩, a, rfl⟩
    exact ⟨a, (blockEquiv 𝒞 𝓑).injective hw⟩

/-- The kernel (4.9) as a sum over the partitions into clusters. -/
theorem markedKernel_eq (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ) (mk : S → Bool)
    (φ : (S → Marked m) → ℝ) {X : S ⊕ J → Marked m} (hX : ∀ 𝒞, IsInternal Q 𝒞 fun l => (X l).1) :
    markedKernel Q O i S J mk φ X = ∑ᶠ 𝒞 : Setoid (S ⊕ J), open Classical in
      if AllClusters Q 𝒞 (fun l => (X l).1) then φ (dropRecords mk fun a => clusterEvolve Q O i 𝒞 X (.inl a)) *
        (rootedBlocks (Q.Clash 𝒞 fun l => (X l).1) (IsRoot 𝒞) Q.M : ℝ) else 0 := by
  classical
  have := fun V [Finite V] => finite_setoid V
  unfold markedKernel
  rw [← finsum_comp stack stack_bijective, finsum_sigma_type]
  refine finsum_congr fun 𝒞 => ?_
  simp only [layerEvolve_stack hε hτ, layerWeight_stack hε _ (hX 𝒞), isRooted_stack]
  by_cases hcl : AllClusters Q 𝒞 fun l => (X l).1
  · rw [ite_eq_left hcl, rootedBlocks, cast_finsum, mul_finsum_type]
    refine finsum_congr fun 𝓑 => ?_
    by_cases h1 : ∀ b, ∃ w : ClassOf 𝓑 b, IsRoot 𝒞 w.1
    · by_cases h2 : ∀ b, Nat.card (ClassOf 𝓑 b) < Q.M
      · rw [ite_eq_left h1, ite_eq_left ⟨hcl, h2⟩, ite_eq_left fun b => ⟨h1 b, h2 b⟩, mul_comm]
      · rw [ite_eq_left h1, ite_eq_right fun h => h2 h.2, ite_eq_right fun h => h2 fun b => (h b).2]
        simp
    · have h3 : ¬ ∀ b, (∃ w : ClassOf 𝓑 b, IsRoot 𝒞 w.1) ∧ Nat.card (ClassOf 𝓑 b) < Q.M := fun h => h1 fun b => (h b).1
      rw [ite_eq_right h1, ite_eq_right h3, Int.cast_zero, mul_zero]
  · rw [ite_eq_right hcl]
    refine finsum_eq_zero_of_forall_eq_zero fun 𝓑 => ?_
    split_ifs with h1 h2
    · exact absurd h2.1 hcl
    · rw [Int.cast_zero, zero_mul]
    · rfl

theorem card_subtype_eq_finsum {α : Type} [Finite α] (P : α → Prop) [DecidablePred P] :
    (Nat.card {a // P a} : ℝ) = ∑ᶠ a, if P a then 1 else 0 := by
  let _ := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The stopped kernel as a sum over the partitions into clusters. -/
theorem stoppedKernel_eq (X : S ⊕ J → Phase) :
    Q.stoppedKernel S J (fun _ => 1) X = ∑ᶠ 𝒞 : Setoid (S ⊕ J), open Classical in
      if AllClusters Q 𝒞 X then (stoppedCount (Q.Clash 𝒞 X) (IsRoot 𝒞) Q.M : ℝ) else 0 := by
  classical
  have := fun V [Finite V] => finite_setoid V
  unfold Slab.stoppedKernel
  rw [finsum_sigma_type]
  refine finsum_congr fun 𝒞 => ?_
  by_cases hcl : AllClusters Q 𝒞 X
  · rw [ite_eq_left hcl, stoppedCount, Int.cast_natCast, card_subtype_eq_finsum]
    refine finsum_congr fun F => ?_
    refine if_congr (and_iff_right hcl) rfl rfl
  · rw [ite_eq_right hcl]
    exact finsum_eq_zero_of_forall_eq_zero fun F => ite_eq_right fun h => hcl h.1

end Kernels

end HardSphereFluctuations.Proofs.Kinetic.SlabIdentityAux
