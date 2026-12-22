-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked
public import HardSphereFluctuations.Proofs.Kinetic.Trajectory

@[expose] public section

/-!
# Two transformations of a sphere motion

* A motion of the truncated rule of one slab stays one after a renaming of the particles.
* The pasted motion, seen from the interface `i τ` on, is a motion of the truncated rule with the caps of slab `i`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.RestartAux

open scoped BigOperators Topology
open Set Filter TrajectoryAux

variable {ε τ T : ℝ} {M N : ℕ}

theorem slabRule_isFair (ε τ : ℝ) (Λ Γ : ℕ) : IsFairRule (slabRule ε τ Λ Γ) := by
  refine ⟨fun N Z t i j h => ?_, fun N Z Z' t _ hpast i j h => ?_⟩
  · unfold slabRule at h ⊢
    rwa [mergedCluster_comm ε τ Z t j i]
  · have hs := slabCollisions_congr ε τ hpast
    have hm : mergedCluster ε τ Z t i j = mergedCluster ε τ Z' t i j := by
      simp only [mergedCluster, hs]
    unfold slabRule at h ⊢
    rwa [← hs, ← hm]

/-- A map that sends related elements to equivalent ones sends equivalent elements to equivalent ones. -/
theorem eqvGen_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (h : ∀ a b, R a b → Relation.EqvGen S (f a) (f b)) {a b : α} (hab : Relation.EqvGen R a b) :
    Relation.EqvGen S (f a) (f b) := by
  induction hab with
  | rel a b hab => exact h a b hab
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

/-! ### Collisions are symmetric along a motion -/

/-- A collision of `i` with `j` is a collision of `j` with `i`. -/
theorem collision_symm (hε : 0 < ε) {rule : CollisionRule} (hrule : IsFairRule rule) {z : Fin N → Phase}
    {Z : ℝ → Fin N → Phase} (hZ : IsSphereMotion ε T rule z Z) {t : ℝ} (ht : t ≤ T) {i j : Fin N}
    (h : IsCollision ε Z t i j) : IsCollision ε Z t j i := by
  have htI : t ∈ Icc 0 T := ⟨h.1.1.le, ht⟩
  by_cases hr : rule N Z t i j
  · exact isCollision_of_accepted hε hZ htI (contact_symm h.1) (hrule.symm N Z t i j hr)
  · refine absurd (velocity_of_rejected hZ ⟨h.1.1, ht⟩ fun k hk => ?_) h.2
    rwa [← hZ.binary t htI i j k h.1 hk]

/-! ### Renaming of the particles -/

section Relabel

variable {Z : ℝ → Fin N → Phase} (e : Fin M ≃ Fin N)

/-- The motion with renamed particles. -/
def renamed (Z : ℝ → Fin N → Phase) (e : Fin M ≃ Fin N) : ℝ → Fin M → Phase := fun t k => Z t (e k)

theorem renamed_symm : renamed (renamed Z e) e.symm = Z := by
  funext t k
  simp [renamed]

theorem contact_renamed {t : ℝ} {i j : Fin M} :
    IsIncomingContact ε (renamed Z e) t i j ↔ IsIncomingContact ε Z t (e i) (e j) :=
  and_congr_right fun _ => and_congr_left fun _ => e.injective.ne_iff.symm

theorem collision_renamed {t : ℝ} {i j : Fin M} :
    IsCollision ε (renamed Z e) t i j ↔ IsCollision ε Z t (e i) (e j) :=
  and_congr_left fun _ => contact_renamed e

/-- The collisions before `t` are symmetric in the two partners. -/
def SymmetricBefore (ε : ℝ) (Z : ℝ → Fin N → Phase) (t : ℝ) : Prop :=
  ∀ s < t, ∀ i j, IsCollision ε Z s i j → IsCollision ε Z s j i

theorem SymmetricBefore.renamed {t : ℝ} (h : SymmetricBefore ε Z t) : SymmetricBefore ε (renamed Z e) t :=
  fun s hs _ _ hc => (collision_renamed e).2 (h s hs _ _ ((collision_renamed e).1 hc))

/-- An edge of the renamed collision graph is an edge of the old one, up to the order of its ends. -/
theorem edge_renamed {t : ℝ} (h : SymmetricBefore ε Z t) {s : ℝ} {a b : Fin M}
    (hab : (s, a, b) ∈ slabCollisions ε τ (renamed Z e) t) :
    (s, e a, e b) ∈ slabCollisions ε τ Z t ∨ (s, e b, e a) ∈ slabCollisions ε τ Z t := by
  obtain ⟨h1, h2, h3, h4⟩ := hab
  have hc := (collision_renamed e).1 h4
  rcases lt_or_gt_of_ne (e.injective.ne h3.ne) with hlt | hlt
  · exact Or.inl ⟨h1, h2, hlt, hc⟩
  · exact Or.inr ⟨h1, h2, hlt, h s h2 _ _ hc⟩

theorem mem_mergedCluster_renamed {t : ℝ} (h : SymmetricBefore ε Z t) {i j k : Fin M}
    (hk : k ∈ mergedCluster ε τ (renamed Z e) t i j) : e k ∈ mergedCluster ε τ Z t (e i) (e j) := by
  refine eqvGen_map e (fun a b hab => ?_) hk
  rcases hab with ⟨rfl, rfl⟩ | ⟨s, hs⟩
  · exact Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩)
  · rcases edge_renamed e h hs with hs | hs
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨s, hs⟩)
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨s, hs⟩))

theorem mem_mergedCluster_iff {t : ℝ} (h : SymmetricBefore ε Z t) {i j k : Fin M} :
    k ∈ mergedCluster ε τ (renamed Z e) t i j ↔ e k ∈ mergedCluster ε τ Z t (e i) (e j) := by
  refine ⟨mem_mergedCluster_renamed e h, fun hk => ?_⟩
  have hk' := mem_mergedCluster_renamed (τ := τ) e.symm (h.renamed e) (i := e i) (j := e j) (k := e k)
  rw [renamed_symm, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply] at hk'
  exact hk' hk

theorem ncard_mergedCluster_renamed {t : ℝ} (h : SymmetricBefore ε Z t) (i j : Fin M) :
    (mergedCluster ε τ (renamed Z e) t i j).ncard = (mergedCluster ε τ Z t (e i) (e j)).ncard := by
  rw [← ncard_image_of_injective _ e.injective]
  congr 1
  ext k
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact (mem_mergedCluster_iff e h).1 hk
  · intro hk
    exact ⟨e.symm k, (mem_mergedCluster_iff e h).2 (by rwa [e.apply_symm_apply]), e.apply_symm_apply k⟩

/-- The collisions before `t` inside the merged cluster. -/
def clusterEdges (ε τ : ℝ) (Z : ℝ → Fin N → Phase) (t : ℝ) (i j : Fin N) : Set (ℝ × Fin N × Fin N) :=
  {p ∈ slabCollisions ε τ Z t | p.2.1 ∈ mergedCluster ε τ Z t i j}

/-- The renamed edge, with its ends in increasing order. -/
def renameEdge (e : Fin M ≃ Fin N) (p : ℝ × Fin M × Fin M) : ℝ × Fin N × Fin N :=
  if e p.2.1 < e p.2.2 then (p.1, e p.2.1, e p.2.2) else (p.1, e p.2.2, e p.2.1)

theorem renameEdge_mapsTo {t : ℝ} (h : SymmetricBefore ε Z t) (i j : Fin M) :
    MapsTo (renameEdge e) (clusterEdges ε τ (renamed Z e) t i j) (clusterEdges ε τ Z t (e i) (e j)) := by
  rintro ⟨s, a, b⟩ ⟨hp, hcl⟩
  have hb : b ∈ mergedCluster ε τ (renamed Z e) t i j :=
    Relation.EqvGen.trans _ _ _ hcl (Relation.EqvGen.rel _ _ (Or.inr ⟨s, hp⟩))
  have ha := mem_mergedCluster_renamed e h hcl
  have hb := mem_mergedCluster_renamed e h hb
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hc := (collision_renamed e).1 h4
  by_cases hlt : e a < e b
  · simp only [renameEdge, hlt, ite_true]
    exact ⟨⟨h1, h2, hlt, hc⟩, ha⟩
  · simp only [renameEdge, hlt, ite_false]
    exact ⟨⟨h1, h2, lt_of_le_of_ne (not_lt.1 hlt) (e.injective.ne h3.ne'), h s h2 _ _ hc⟩, hb⟩

theorem renameEdge_injOn {t : ℝ} (i j : Fin M) :
    InjOn (renameEdge e) (clusterEdges ε τ (renamed Z e) t i j) := by
  rintro ⟨s, a, b⟩ ⟨⟨-, -, hab, -⟩, -⟩ ⟨s', a', b'⟩ ⟨⟨-, -, hab', -⟩, -⟩ heq
  simp only at hab hab'
  unfold renameEdge at heq
  split_ifs at heq <;> simp only [Prod.mk.injEq, e.injective.eq_iff] at heq <;> obtain ⟨rfl, rfl, rfl⟩ := heq
  · rfl
  · exact absurd hab' hab.asymm
  · exact absurd hab' hab.asymm
  · rfl

theorem ncard_clusterEdges_renamed {t : ℝ} (h : SymmetricBefore ε Z t) (i j : Fin M) :
    (clusterEdges ε τ (renamed Z e) t i j).ncard = (clusterEdges ε τ Z t (e i) (e j)).ncard := by
  refine congrArg ENat.toNat (le_antisymm ?_ ?_)
  · exact encard_le_encard_of_injOn (renameEdge_mapsTo e h i j) (renameEdge_injOn e i j)
  · have h1 := renameEdge_mapsTo (τ := τ) e.symm (h.renamed e) (e i) (e j)
    have h2 := renameEdge_injOn (Z := renamed Z e) (ε := ε) (τ := τ) (t := t) e.symm (e i) (e j)
    rw [renamed_symm, e.symm_apply_apply, e.symm_apply_apply] at h1
    rw [renamed_symm] at h2
    exact encard_le_encard_of_injOn h1 h2

theorem slabRule_renamed {Λ Γ : ℕ} {t : ℝ} (h : SymmetricBefore ε Z t) (i j : Fin M) :
    slabRule ε τ Λ Γ M (renamed Z e) t i j ↔ slabRule ε τ Λ Γ N Z t (e i) (e j) := by
  have hE := ncard_clusterEdges_renamed (τ := τ) e h i j
  unfold clusterEdges at hE
  simp only [slabRule, ncard_mergedCluster_renamed e h, hE]

/-- A motion of the truncated rule stays one after a renaming of the particles. -/
theorem motion_renamed (hε : 0 < ε) {Λ Γ : ℕ} {z : Fin N → Phase} (hZ : IsSphereMotion ε T (slabRule ε τ Λ Γ) z Z) :
    IsSphereMotion ε T (slabRule ε τ Λ Γ) (fun k => z (e k)) (renamed Z e) := by
  have hsym : ∀ t ≤ T, SymmetricBefore ε Z t := fun t ht s hs i j hc =>
    collision_symm hε (slabRule_isFair ε τ Λ Γ) hZ (hs.le.trans ht) hc
  refine ⟨?_, fun i => hZ.continuous_position (e i), ?_, fun t ht i j k hj hk => ?_, fun i s t hs hst ht hq => ?_,
    fun t ht i j hc hr => ?_⟩
  · funext k
    exact congrFun hZ.initial (e k)
  · have hinj : Function.Injective fun p : ℝ × Fin M × Fin M => (p.1, e p.2.1, e p.2.2) :=
      Function.injective_id.prodMap (e.injective.prodMap e.injective)
    exact (hZ.finite_contacts.preimage hinj.injOn).subset fun p hp => ⟨hp.1, (contact_renamed e).1 hp.2⟩
  · exact e.injective (hZ.binary t ht _ _ _ ((contact_renamed e).1 hj) ((contact_renamed e).1 hk))
  · refine hZ.flight (e i) s t hs hst ht fun r hr j hc hacc => ?_
    obtain ⟨j, rfl⟩ := e.surjective j
    exact hq r hr j ((contact_renamed e).2 hc) ((slabRule_renamed e (hsym r (hr.2.trans ht)) i j).2 hacc)
  · exact hZ.collision t ht _ _ ((contact_renamed e).1 hc) ((slabRule_renamed e (hsym t ht.2) i j).1 hr)

end Relabel

/-! ### The motion from an interface on -/

section Shift

variable {Z : ℝ → Fin N → Phase}

/-- The motion from the time `c` on. -/
def shifted (Z : ℝ → Fin N → Phase) (c : ℝ) : ℝ → Fin N → Phase := fun t k => Z (c + t) k

theorem map_add_nhdsLT (c t : ℝ) : Filter.map (c + ·) (𝓝[<] t) = 𝓝[<] (c + t) := by simp

theorem preVelocity_shifted (c t : ℝ) : preVelocity (shifted Z c) t = preVelocity Z (c + t) := by
  funext i
  refine congrArg lim ?_
  rw [← map_add_nhdsLT c t, Filter.map_map]
  rfl

theorem contact_shifted {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) {i j : Fin N} :
    IsIncomingContact ε (shifted Z c) t i j ↔ IsIncomingContact ε Z (c + t) i j := by
  simp only [IsIncomingContact, preVelocity_shifted, shifted, ht, add_pos_of_nonneg_of_pos hc ht, true_and]

theorem collision_shifted {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) {i j : Fin N} :
    IsCollision ε (shifted Z c) t i j ↔ IsCollision ε Z (c + t) i j := by
  simp only [IsCollision, contact_shifted hc ht, preVelocity_shifted, shifted]

theorem slabIndex_shifted (hτ : 0 < τ) (i : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 τ) : slabIndex τ (i * τ + t) = i + 1 := by
  unfold slabIndex
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero i), lt_div_iff₀ hτ, div_le_iff₀ hτ]
  push_cast [Nat.add_sub_cancel]
  constructor
  · linarith [ht.1]
  · linarith [ht.2]

theorem slabIndex_first (hτ : 0 < τ) {t : ℝ} (ht : t ∈ Ioc 0 τ) : slabIndex τ t = 1 := by
  simpa using slabIndex_shifted hτ 0 ht

theorem mem_slabCollisions_shifted (hτ : 0 < τ) (i : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 τ) {s : ℝ} {a b : Fin N} :
    (s, a, b) ∈ slabCollisions ε τ (shifted Z (i * τ)) t ↔ (i * τ + s, a, b) ∈ slabCollisions ε τ Z (i * τ + t) := by
  simp only [slabCollisions, mem_ofPred_eq, slabIndex_first hτ ht, slabIndex_shifted hτ i ht, add_lt_add_iff_left]
  have hwin : ((i + 1 : ℕ) - 1 : ℝ) * τ < i * τ + s ↔ 0 < s := by
    push_cast
    constructor <;> intro h <;> linarith
  have hwin' : ((1 : ℕ) - 1 : ℝ) * τ < s ↔ 0 < s := by simp
  rw [hwin, hwin']
  exact and_congr_right fun hs => and_congr_right fun _ => and_congr_right fun _ =>
    collision_shifted (by positivity) hs

theorem mergedCluster_shifted (hτ : 0 < τ) (i : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 τ) (a b : Fin N) :
    mergedCluster ε τ (shifted Z (i * τ)) t a b = mergedCluster ε τ Z (i * τ + t) a b := by
  have h : ∀ c d : Fin N, (∃ s, (s, c, d) ∈ slabCollisions ε τ (shifted Z (i * τ)) t) ↔
      ∃ s, (s, c, d) ∈ slabCollisions ε τ Z (i * τ + t) := fun c d => by
    simp only [mem_slabCollisions_shifted hτ i ht]
    exact ⟨fun ⟨s, hs⟩ => ⟨_, hs⟩, fun ⟨s, hs⟩ => ⟨s - i * τ, by rwa [add_sub_cancel]⟩⟩
  simp only [mergedCluster, h]

theorem ncard_clusterEdges_shifted (hτ : 0 < τ) (i : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 τ) (a b : Fin N) :
    (clusterEdges ε τ (shifted Z (i * τ)) t a b).ncard = (clusterEdges ε τ Z (i * τ + t) a b).ncard := by
  have hinj : Function.Injective fun p : ℝ × Fin N × Fin N => (i * τ + p.1, p.2) :=
    (add_right_injective (i * τ)).prodMap Function.injective_id
  rw [← ncard_image_of_injective _ hinj]
  congr 1
  ext ⟨s, c, d⟩
  constructor
  · rintro ⟨⟨s, c, d⟩, ⟨hp, hcl⟩, heq⟩
    obtain ⟨rfl, rfl, rfl⟩ : i * τ + _ = _ ∧ _ = _ ∧ _ = _ := by simpa only [Prod.mk.injEq] using heq
    exact ⟨(mem_slabCollisions_shifted hτ i ht).1 hp, by rwa [mergedCluster_shifted hτ i ht] at hcl⟩
  · rintro ⟨hp, hcl⟩
    refine ⟨(s - i * τ, c, d), ⟨(mem_slabCollisions_shifted hτ i ht).2 ?_, ?_⟩, ?_⟩
    · rwa [add_sub_cancel]
    · rwa [mergedCluster_shifted hτ i ht]
    · simp

theorem pastedRule_shifted (hτ : 0 < τ) {Γ L : ℕ} (i : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 τ) (a b : Fin N) :
    slabRule ε τ (sizeCap ε L (i + 1)) Γ N (shifted Z (i * τ)) t a b ↔ pastedRule ε τ Γ L N Z (i * τ + t) a b := by
  have hE := ncard_clusterEdges_shifted (ε := ε) (Z := Z) hτ i ht a b
  unfold clusterEdges at hE
  simp only [slabRule, pastedRule, mergedCluster_shifted hτ i ht, slabIndex_shifted hτ i ht] at hE ⊢
  rw [hE]

/-- The pasted motion from the interface `i τ` on is a motion of the truncated rule with the caps of slab `i`. -/
theorem motion_shifted (hτ : 0 < τ) {Γ L i : ℕ} (hi : i * τ + τ ≤ T) {z : Fin N → Phase}
    (hZ : IsSphereMotion ε T (pastedRule ε τ Γ L) z Z) :
    IsSphereMotion ε τ (slabRule ε τ (sizeCap ε L (i + 1)) Γ) (Z (i * τ)) (shifted Z (i * τ)) := by
  have hc : (0 : ℝ) ≤ i * τ := by positivity
  have hmem : ∀ t ∈ Icc 0 τ, i * τ + t ∈ Icc 0 T := fun t ht => ⟨add_nonneg hc ht.1, by linarith [ht.2]⟩
  refine ⟨?_, fun k => ?_, ?_, fun t ht a b c hb hc' => ?_, fun k s t hs hst ht hq => ?_, fun t ht a b hc' hr => ?_⟩
  · funext k
    simp [shifted]
  · exact (hZ.continuous_position k).comp (by fun_prop) hmem
  · have hinj : Function.Injective fun p : ℝ × Fin N × Fin N => (i * τ + p.1, p.2) :=
      (add_right_injective (i * τ)).prodMap Function.injective_id
    exact (hZ.finite_contacts.preimage hinj.injOn).subset fun p hp =>
      ⟨hmem _ hp.1, (contact_shifted hc hp.2.1).1 hp.2⟩
  · exact hZ.binary _ (hmem t ht) a b c ((contact_shifted hc hb.1).1 hb) ((contact_shifted hc hb.1).1 hc')
  · have h := hZ.flight k (i * τ + s) (i * τ + t) (by linarith) (by linarith) (by linarith) fun r hr j hcon hacc => ?_
    · simpa only [shifted, add_sub_add_left_eq_sub] using h
    · have hr' : r - i * τ ∈ Ioc s t := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have h0 : 0 < r - i * τ := hs.trans_lt hr'.1
      refine hq _ hr' j ((contact_shifted hc h0).2 ?_)
        ((pastedRule_shifted hτ i ⟨h0, hr'.2.trans ht⟩ k j).2 ?_)
      · rwa [add_sub_cancel]
      · rwa [add_sub_cancel]
  · have h := hZ.collision _ (hmem t ht) a b ((contact_shifted hc hc'.1).1 hc')
      ((pastedRule_shifted hτ i ⟨hc'.1, ht.2⟩ a b).1 hr)
    rw [preVelocity_shifted]
    exact h

end Shift

end HardSphereFluctuations.Proofs.Kinetic.RestartAux
