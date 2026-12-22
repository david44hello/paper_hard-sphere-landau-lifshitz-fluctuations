-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabHistory

@[expose] public section

/-!
# The caps of a cluster

If the elastic collisions of a truncated motion on one slab connect all particles, look at the last collision. The rule
accepted it, and its merged cluster contains all particles and all collisions. So the caps of the rule hold for the
whole cluster.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.LayerBoundAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- A map that sends related elements to connected elements sends connected elements to connected elements. -/
theorem eqvGen_lift {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → Relation.EqvGen s (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction hab with
  | rel a b hab => exact h a b hab
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The elastic collisions of a motion on `[0, τ]`, each once. -/
def motionHits (ε τ : ℝ) {n : ℕ} (Z : ℝ → Fin n → Phase) : Set (ℝ × Fin n × Fin n) :=
  {e | e.1 ∈ Ioc 0 τ ∧ e.2.1 < e.2.2 ∧ IsCollision ε Z e.1 e.2.1 e.2.2}

section Motion

variable {ε τ : ℝ} {rule : CollisionRule} {n : ℕ} {z : Fin n → Phase} {Z : ℝ → Fin n → Phase}

theorem motionHits_finite (hZ : IsSphereMotion ε τ rule z Z) : (motionHits ε τ Z).Finite :=
  hZ.finite_contacts.subset fun _ he => ⟨⟨he.1.1.le, he.1.2⟩, he.2.2.1⟩

/-- The collisions are the accepted contacts. -/
theorem collision_iff (hε : 0 < ε) (hZ : IsSphereMotion ε τ rule z Z) {t : ℝ} (ht : t ∈ Ioc 0 τ) {i j : Fin n} :
    IsCollision ε Z t i j ↔ IsIncomingContact ε Z t i j ∧ rule n Z t i j := by
  have htI : t ∈ Icc 0 τ := ⟨ht.1.le, ht.2⟩
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => TrajectoryAux.isCollision_of_accepted hε hZ htI h.1 h.2⟩
  by_contra hr
  refine h.2 (TrajectoryAux.velocity_of_rejected hZ ht fun k hk => ?_)
  rwa [hZ.binary t htI i k j hk h.1]

theorem collision_symm (hε : 0 < ε) (hrule : IsFairRule rule) (hZ : IsSphereMotion ε τ rule z Z) {t : ℝ}
    (ht : t ∈ Ioc 0 τ) {i j : Fin n} (h : IsCollision ε Z t i j) : IsCollision ε Z t j i := by
  rw [collision_iff hε hZ ht] at h ⊢
  exact ⟨TrajectoryAux.contact_symm h.1, hrule.symm _ _ _ _ _ h.2⟩

theorem mem_motionHits_or (hε : 0 < ε) (hrule : IsFairRule rule) (hZ : IsSphereMotion ε τ rule z Z) {t : ℝ}
    (ht : t ∈ Ioc 0 τ) {i j : Fin n} (h : IsCollision ε Z t i j) :
    (t, i, j) ∈ motionHits ε τ Z ∨ (t, j, i) ∈ motionHits ε τ Z := by
  rcases lt_or_gt_of_ne h.1.2.1 with hij | hij
  · exact Or.inl ⟨ht, hij, h⟩
  · exact Or.inr ⟨ht, hij, collision_symm hε hrule hZ ht h⟩

/-- Both velocities after a collision. -/
theorem collision_velocities (hrule : IsFairRule rule) (hZ : IsSphereMotion ε τ rule z Z) {t : ℝ} (ht : t ∈ Icc 0 τ)
    {i j : Fin n} (hc : IsIncomingContact ε Z t i j) (hr : rule n Z t i j) :
    (Z t i).2 = postCollisionV (preVelocity Z t i) (preVelocity Z t j) (smul3 ε⁻¹ (sub3 (Z t i).1 (Z t j).1)) ∧
      (Z t j).2 = postCollisionVStar (preVelocity Z t i) (preVelocity Z t j)
        (smul3 ε⁻¹ (sub3 (Z t i).1 (Z t j).1)) := by
  refine ⟨hZ.collision t ht i j hc hr, ?_⟩
  rw [hZ.collision t ht j i (TrajectoryAux.contact_symm hc) (hrule.symm _ _ _ _ _ hr)]
  funext k
  simp only [postCollisionV, postCollisionVStar, sub3, smul3, dot3, Fin.sum_univ_three]
  ring

end Motion

section Caps

variable {ε τ : ℝ} {Λ Γ n : ℕ} {z : Fin n → Phase} {Z : ℝ → Fin n → Phase}

theorem slabIndex_eq_one {τ t : ℝ} (ht : t ∈ Ioc 0 τ) : slabIndex τ t = 1 := by
  have hτ : 0 < τ := ht.1.trans_le ht.2
  unfold slabIndex
  refine le_antisymm (Nat.ceil_le.2 ?_) (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos ht.1 hτ)).ne')
  rw [Nat.cast_one, div_le_one hτ]
  exact ht.2

/-- The collisions before the last one. -/
theorem slabCollisions_last {e₀ : ℝ × Fin n × Fin n} (h₀ : e₀ ∈ motionHits ε τ Z)
    (hmax : ∀ e ∈ motionHits ε τ Z, e.1 ≤ e₀.1)
    (htie : ∀ e ∈ motionHits ε τ Z, ∀ e' ∈ motionHits ε τ Z, e.1 = e'.1 → e = e') :
    slabCollisions ε τ Z e₀.1 = motionHits ε τ Z \ {e₀} := by
  ext e
  simp only [slabCollisions, slabIndex_eq_one h₀.1, Nat.cast_one, sub_self, zero_mul, mem_ofPred_eq, Set.mem_sdiff,
    mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2.le.trans h₀.1.2⟩, h3, h4⟩, fun he => h2.ne (congrArg Prod.fst he)⟩
  · rintro ⟨he, hne⟩
    exact ⟨he.1.1, (hmax e he).lt_of_ne fun h => hne (htie e he e₀ h₀ h), he.2⟩

/-- **The caps of a cluster.** -/
theorem caps_of_connected (hε : 0 < ε) (hZ : IsSphereMotion ε τ (slabRule ε τ Λ Γ) z Z) (hΛ : 1 ≤ Λ)
    (htie : ∀ e ∈ motionHits ε τ Z, ∀ e' ∈ motionHits ε τ Z, e.1 = e'.1 → e = e')
    (hn : 0 < n) (hcon : ∀ a b, Relation.EqvGen (fun a b => ∃ t ∈ Ioc 0 τ, IsCollision ε Z t a b) a b) :
    n ≤ Λ ∧ (motionHits ε τ Z).ncard + 1 ≤ Γ + n := by
  have hfair := slabRule_fair ε τ Λ Γ
  have hfin := motionHits_finite hZ
  rcases (motionHits ε τ Z).eq_empty_or_nonempty with h0 | hne
  · have hsub : Subsingleton (Fin n) := ⟨fun a b => by
      have h := eqvGen_lift (s := fun _ _ => False) id (fun a b hab => by
        obtain ⟨t, ht, hc⟩ := hab
        rcases mem_motionHits_or hε hfair hZ ht hc with h | h <;> simp [h0] at h) (hcon a b)
      have heq : ∀ {a b : Fin n}, Relation.EqvGen (fun _ _ => False) a b → a = b := fun h => by
        induction h with
        | rel _ _ h => exact h.elim
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      exact heq h⟩
    have h1 : n ≤ 1 := by
      have := Fintype.card_le_one_iff_subsingleton.2 hsub
      rwa [Fintype.card_fin] at this
    rw [h0, ncard_empty]
    omega
  · obtain ⟨e₀, h₀, hmax⟩ := exists_max_image _ Prod.fst hfin hne
    have hlast := slabCollisions_last h₀ hmax htie
    have hrule := ((collision_iff hε hZ h₀.1).1 h₀.2.2).2
    have huniv : mergedCluster ε τ Z e₀.1 e₀.2.1 e₀.2.2 = univ := by
      refine eq_univ_of_forall fun k => eqvGen_lift id (fun a b hab => ?_) (hcon e₀.2.1 k)
      obtain ⟨t, ht, hc⟩ := hab
      have hrel : ∀ {a b : Fin n}, (t, a, b) ∈ motionHits ε τ Z → Relation.EqvGen (fun a b =>
          (a = e₀.2.1 ∧ b = e₀.2.2) ∨ ∃ s, (s, a, b) ∈ slabCollisions ε τ Z e₀.1) a b := fun {a b} h => by
        refine Relation.EqvGen.rel _ _ ?_
        by_cases he : (t, a, b) = e₀
        · exact Or.inl ⟨by rw [← he], by rw [← he]⟩
        · exact Or.inr ⟨t, by rw [hlast]; exact ⟨h, he⟩⟩
      rcases mem_motionHits_or hε hfair hZ ht hc with h | h
      · exact hrel h
      · exact Relation.EqvGen.symm _ _ (hrel h)
    unfold slabRule at hrule
    rw [huniv, hlast, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hrule
    have hsep : {e ∈ motionHits ε τ Z \ {e₀} | e.2.1 ∈ (univ : Set (Fin n))} = motionHits ε τ Z \ {e₀} := by
      ext e; simp
    rw [hsep, ncard_sdiff_singleton_of_mem h₀] at hrule
    have hpos : 0 < (motionHits ε τ Z).ncard := (ncard_pos hfin).2 hne
    omega

end Caps

end HardSphereFluctuations.Proofs.Kinetic.LayerBoundAux
