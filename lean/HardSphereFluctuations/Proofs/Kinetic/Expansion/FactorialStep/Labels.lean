-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.ContactTimes
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Relabel

@[expose] public section

/-!
# Contacts, collisions and the rule of a slab in terms of the labels

The definitions of `Meets`, `Scatters` and `Slab.Accepts` go through a numbering of the labels. If a collision is a
collision for both partners, then the numbering does not matter. For the juxtaposition of several autonomous evolutions
this holds for almost every start only.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter TrajectoryAux

/-! ### Contacts and collisions -/

section Contacts

variable {V V' : Type} [Finite V] [Finite V'] {ε : ℝ}

/-- The velocity of the label `a` just before `t`. -/
noncomputable def leftVelocity (Z : ℝ → V → Phase) (t : ℝ) (a : V) : Vec3 := limUnder (𝓝[<] t) fun s => (Z s a).2

theorem preVelocity_onFin (Z : ℝ → V → Phase) (t : ℝ) (a : V) :
    preVelocity (onFin Z) t (Finite.equivFin V a) = leftVelocity Z t a := by
  simp [preVelocity, onFin, leftVelocity]

theorem meets_iff {Z : ℝ → V → Phase} {t : ℝ} {a b : V} :
    Meets ε Z t a b ↔ 0 < t ∧ a ≠ b ∧ norm3 (sub3 (Z t a).1 (Z t b).1) = ε ∧
      dot3 (sub3 (leftVelocity Z t a) (leftVelocity Z t b)) (sub3 (Z t a).1 (Z t b).1) < 0 := by
  unfold Meets IsIncomingContact
  rw [preVelocity_onFin, preVelocity_onFin]
  simp [onFin]

theorem scatters_iff {Z : ℝ → V → Phase} {t : ℝ} {a b : V} :
    Scatters ε Z t a b ↔ Meets ε Z t a b ∧ (Z t a).2 ≠ leftVelocity Z t a := by
  unfold Scatters IsCollision Meets
  rw [preVelocity_onFin]
  simp [onFin]

omit [Finite V] [Finite V'] in
theorem leftVelocity_congr {Z : ℝ → V → Phase} {Z' : ℝ → V' → Phase} {a : V} {a' : V'} {t : ℝ} (ht : 0 < t)
    (h : ∀ s ∈ Ico 0 t, Z' s a' = Z s a) : leftVelocity Z' t a' = leftVelocity Z t a := by
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [h s ⟨hs.1.le, hs.2⟩]

/-- Contacts seen through an injective map of the labels. -/
theorem meets_comp {Z : ℝ → V → Phase} {Z' : ℝ → V' → Phase} {ι : V' → V} (hι : Function.Injective ι) {t : ℝ}
    (h : ∀ s ∈ Icc 0 t, ∀ l, Z' s l = Z s (ι l)) (a b : V') : Meets ε Z' t a b ↔ Meets ε Z t (ι a) (ι b) := by
  rw [meets_iff, meets_iff]
  refine and_congr_right fun ht => ?_
  have hv : ∀ l, leftVelocity Z' t l = leftVelocity Z t (ι l) := fun l =>
    leftVelocity_congr ht fun s hs => h s ⟨hs.1, hs.2.le⟩ l
  rw [h t ⟨ht.le, le_rfl⟩, h t ⟨ht.le, le_rfl⟩, hv, hv, hι.ne_iff]

theorem scatters_comp {Z : ℝ → V → Phase} {Z' : ℝ → V' → Phase} {ι : V' → V} (hι : Function.Injective ι) {t : ℝ}
    (h : ∀ s ∈ Icc 0 t, ∀ l, Z' s l = Z s (ι l)) (a b : V') :
    Scatters ε Z' t a b ↔ Scatters ε Z t (ι a) (ι b) := by
  rw [scatters_iff, scatters_iff, meets_comp hι h]
  refine and_congr_right fun hm => ?_
  have ht : 0 < t := (meets_iff.1 hm).1
  rw [h t ⟨ht.le, le_rfl⟩, leftVelocity_congr ht fun s hs => h s ⟨hs.1, hs.2.le⟩ a]

theorem meets_symm {Z : ℝ → V → Phase} {t : ℝ} {a b : V} (h : Meets ε Z t a b) : Meets ε Z t b a := contact_symm h

theorem scatters_ne {Z : ℝ → V → Phase} {t : ℝ} {a b : V} (h : Scatters ε Z t a b) : a ≠ b :=
  (meets_iff.1 (scatters_iff.1 h).1).2.1

end Contacts

/-! ### The rule of a slab -/

section Rule

variable {V V' : Type}

/-- The labels that are connected with `a` by the collisions before `t` and the new contact `(a, b)`. -/
def joined (R : ℝ → V → V → Prop) (t : ℝ) (a b : V) : Set V :=
  {k | Relation.EqvGen (fun c d => (c = a ∧ d = b) ∨ ∃ s ∈ Ioo 0 t, R s c d) a k}

/-- The collisions before `t` in the set `K`, as unordered pairs. -/
def hitsIn (R : ℝ → V → V → Prop) (t : ℝ) (K : Set V) : Set (ℝ × Sym2 V) :=
  {p | p.1 ∈ Ioo 0 t ∧ ∃ c d, s(c, d) = p.2 ∧ R p.1 c d ∧ c ∈ K}

theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (g : α → β)
    (h : ∀ c d, r c d → Relation.EqvGen r' (g c) (g d)) {c d : α} (hcd : Relation.EqvGen r c d) :
    Relation.EqvGen r' (g c) (g d) := by
  induction hcd with
  | rel c d hr => exact h c d hr
  | refl c => exact Relation.EqvGen.refl _
  | symm c d _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans c d e _ _ ih ih' => exact ih.trans _ _ _ ih'

theorem joined_comp {R : ℝ → V → V → Prop} {R' : ℝ → V' → V' → Prop} (e : V' ≃ V) {t : ℝ}
    (h : ∀ s ∈ Ioo 0 t, ∀ c d, R' s c d ↔ R s (e c) (e d)) (a b : V') :
    joined R' t a b = e ⁻¹' joined R t (e a) (e b) := by
  ext k
  constructor
  · refine eqvGen_map e fun c d hr => Relation.EqvGen.rel _ _ ?_
    rcases hr with ⟨rfl, rfl⟩ | ⟨s, hs, hr⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨s, hs, (h s hs c d).1 hr⟩
  · intro hk
    have := eqvGen_map (r' := fun c d => (c = a ∧ d = b) ∨ ∃ s ∈ Ioo 0 t, R' s c d) e.symm (fun c d hr => ?_) hk
    · simp only [Equiv.symm_apply_apply] at this
      exact this
    · refine Relation.EqvGen.rel _ _ ?_
      rcases hr with ⟨rfl, rfl⟩ | ⟨s, hs, hr⟩
      · exact .inl ⟨by simp, by simp⟩
      · exact .inr ⟨s, hs, (h s hs _ _).2 (by simpa using hr)⟩

theorem ncard_hitsIn_comp {R : ℝ → V → V → Prop} {R' : ℝ → V' → V' → Prop} (e : V' ≃ V) {t : ℝ}
    (h : ∀ s ∈ Ioo 0 t, ∀ c d, R' s c d ↔ R s (e c) (e d)) (K : Set V) :
    (hitsIn R' t (e ⁻¹' K)).ncard = (hitsIn R t K).ncard := by
  have hinj : Function.Injective (Prod.map (id : ℝ → ℝ) (Sym2.map e)) :=
    Function.injective_id.prodMap (Sym2.map.injective e.injective)
  rw [← ncard_image_of_injective _ hinj]
  congr 1
  ext ⟨s, q⟩
  constructor
  · rintro ⟨⟨s', q'⟩, ⟨hs, c, d, rfl, hr, hc⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hs, e c, e d, rfl, (h _ hs c d).1 hr, hc⟩
  · rintro ⟨hs, c, d, rfl, hr, hc⟩
    refine ⟨(s, s(e.symm c, e.symm d)), ⟨hs, e.symm c, e.symm d, rfl, (h s hs _ _).2 (by simpa using hr), ?_⟩, ?_⟩
    · simpa using hc
    · simp

theorem slabIndex_first {τ t : ℝ} (ht : t ∈ Ioc 0 τ) : slabIndex τ t = 1 := by
  have hτ : 0 < τ := ht.1.trans_le ht.2
  unfold slabIndex
  rw [Nat.ceil_eq_iff one_ne_zero]
  simp only [Nat.sub_self, Nat.cast_zero, Nat.cast_one]
  exact ⟨div_pos ht.1 hτ, (div_le_one hτ).2 ht.2⟩

variable [Finite V] [Finite V'] {Q : Slab} {Z : ℝ → V → Phase} {t : ℝ}

theorem mem_slabCollisions_iff {ε τ : ℝ} (ht : t ∈ Ioc 0 τ) {s : ℝ} {c d : V} :
    (s, Finite.equivFin V c, Finite.equivFin V d) ∈ slabCollisions ε τ (onFin Z) t ↔
      s ∈ Ioo 0 t ∧ Finite.equivFin V c < Finite.equivFin V d ∧ Scatters ε Z s c d := by
  simp only [slabCollisions, slabIndex_first ht, mem_ofPred_eq, Nat.cast_one, sub_self, zero_mul, mem_Ioo, and_assoc]
  rfl

/-- Both partners of a collision before `t` change their velocities. -/
def IsMutual (ε t : ℝ) (Z : ℝ → V → Phase) : Prop := ∀ s ∈ Ioo 0 t, ∀ c d, Scatters ε Z s c d → Scatters ε Z s d c

theorem mem_mergedCluster_iff {ε τ : ℝ} (ht : t ∈ Ioc 0 τ) (hZ : IsMutual ε t Z) (a b k : V) :
    Finite.equivFin V k ∈ mergedCluster ε τ (onFin Z) t (Finite.equivFin V a) (Finite.equivFin V b) ↔
      k ∈ joined (Scatters ε Z) t a b := by
  constructor
  · intro hk
    have := eqvGen_map (r' := fun c d => (c = a ∧ d = b) ∨ ∃ s ∈ Ioo 0 t, Scatters ε Z s c d) (Finite.equivFin V).symm
      (fun c d hr => ?_) hk
    · simpa [joined] using this
    · refine Relation.EqvGen.rel _ _ ?_
      obtain ⟨c, rfl⟩ := (Finite.equivFin V).surjective c
      obtain ⟨d, rfl⟩ := (Finite.equivFin V).surjective d
      rcases hr with ⟨hc, hd⟩ | ⟨s, hs⟩
      · exact .inl ⟨by simpa using hc, by simpa using hd⟩
      · obtain ⟨hs, -, hr⟩ := (mem_slabCollisions_iff ht).1 hs
        exact .inr ⟨s, hs, by simpa using hr⟩
  · refine eqvGen_map (Finite.equivFin V) fun c d hr => ?_
    rcases hr with ⟨rfl, rfl⟩ | ⟨s, hs, hr⟩
    · exact Relation.EqvGen.rel _ _ (.inl ⟨rfl, rfl⟩)
    · have hne : Finite.equivFin V c ≠ Finite.equivFin V d := (Finite.equivFin V).injective.ne (scatters_ne hr)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Relation.EqvGen.rel _ _ (.inr ⟨s, (mem_slabCollisions_iff ht).2 ⟨hs, hlt, hr⟩⟩)
      · exact Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ (.inr ⟨s, (mem_slabCollisions_iff ht).2 ⟨hs, hlt, hZ s hs c d hr⟩⟩))

theorem ncard_mergedCluster {ε τ : ℝ} (ht : t ∈ Ioc 0 τ) (hZ : IsMutual ε t Z) (a b : V) :
    (mergedCluster ε τ (onFin Z) t (Finite.equivFin V a) (Finite.equivFin V b)).ncard =
      (joined (Scatters ε Z) t a b).ncard := by
  rw [← ncard_image_of_injective (joined (Scatters ε Z) t a b) (Finite.equivFin V).injective]
  congr 1
  ext k
  obtain ⟨k, rfl⟩ := (Finite.equivFin V).surjective k
  rw [mem_mergedCluster_iff ht hZ, (Finite.equivFin V).injective.mem_set_image]

omit [Finite V] in
theorem joined_closed {R : ℝ → V → V → Prop} {a b c d : V} {s : ℝ} (hs : s ∈ Ioo 0 t) (hr : R s c d)
    (hc : c ∈ joined R t a b) : d ∈ joined R t a b :=
  Relation.EqvGen.trans _ _ _ hc (Relation.EqvGen.rel _ _ (.inr ⟨s, hs, hr⟩))

theorem ncard_collisions {ε τ : ℝ} (ht : t ∈ Ioc 0 τ) (hZ : IsMutual ε t Z) (a b : V) :
    {e ∈ slabCollisions ε τ (onFin Z) t |
        e.2.1 ∈ mergedCluster ε τ (onFin Z) t (Finite.equivFin V a) (Finite.equivFin V b)}.ncard =
      (hitsIn (Scatters ε Z) t (joined (Scatters ε Z) t a b)).ncard := by
  set φ := Finite.equivFin V with hφ
  let g : ℝ × Fin (Nat.card V) × Fin (Nat.card V) → ℝ × Sym2 V := fun e => (e.1, s(φ.symm e.2.1, φ.symm e.2.2))
  have hinj : InjOn g {e ∈ slabCollisions ε τ (onFin Z) t | e.2.1 ∈ mergedCluster ε τ (onFin Z) t (φ a) (φ b)} := by
    rintro ⟨s, c, d⟩ ⟨⟨-, -, hlt, -⟩, -⟩ ⟨s', c', d'⟩ ⟨⟨-, -, hlt', -⟩, -⟩ heq
    obtain ⟨rfl, hq⟩ := Prod.mk.inj heq
    rcases Sym2.eq_iff.1 hq with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact Prod.ext rfl (Prod.ext (φ.symm.injective hc) (φ.symm.injective hd))
    · have h1 : c = d' := φ.symm.injective hc
      have h2 : d = c' := φ.symm.injective hd
      subst h1 h2
      exact absurd hlt (not_lt.2 (le_of_lt hlt'))
  rw [← hinj.ncard_image]
  congr 1
  ext ⟨s, q⟩
  constructor
  · rintro ⟨⟨s', c, d⟩, ⟨hmem, hc⟩, heq⟩
    obtain ⟨c, rfl⟩ := φ.surjective c
    obtain ⟨d, rfl⟩ := φ.surjective d
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hs, -, hr⟩ := (mem_slabCollisions_iff ht).1 hmem
    exact ⟨hs, c, d, by simp, hr, (mem_mergedCluster_iff ht hZ a b c).1 hc⟩
  · rintro ⟨hs, c, d, rfl, hr, hc⟩
    have hne : φ c ≠ φ d := φ.injective.ne (scatters_ne hr)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨(s, φ c, φ d), ⟨(mem_slabCollisions_iff ht).2 ⟨hs, hlt, hr⟩, (mem_mergedCluster_iff ht hZ a b c).2 hc⟩,
        by simp [g]⟩
    · refine ⟨(s, φ d, φ c), ⟨(mem_slabCollisions_iff ht).2 ⟨hs, hlt, hZ s hs c d hr⟩,
        (mem_mergedCluster_iff ht hZ a b d).2 (joined_closed hs hr hc)⟩, ?_⟩
      simp only [g, Equiv.symm_apply_apply]
      rw [Sym2.eq_swap]

/-- The rule of a slab without a numbering of the labels. -/
theorem accepts_iff (ht : t ∈ Ioc 0 Q.τ) (hZ : IsMutual Q.ε t Z) (a b : V) :
    Q.Accepts Z t a b ↔ (joined (Scatters Q.ε Z) t a b).ncard ≤ Q.Λ ∧
      (hitsIn (Scatters Q.ε Z) t (joined (Scatters Q.ε Z) t a b)).ncard + 2 ≤
        Q.Γ + (joined (Scatters Q.ε Z) t a b).ncard := by
  unfold Slab.Accepts slabRule
  rw [ncard_collisions ht hZ, ncard_mergedCluster ht hZ]

/-- The rule of a slab does not depend on the names of the labels. -/
theorem accepts_comp {Z' : ℝ → V' → Phase} (e : V' ≃ V) (ht : t ∈ Ioc 0 Q.τ)
    (h : ∀ s ∈ Icc 0 t, ∀ l, Z' s l = Z s (e l)) (hZ : IsMutual Q.ε t Z) (a b : V') :
    Q.Accepts Z' t a b ↔ Q.Accepts Z t (e a) (e b) := by
  have hR : ∀ s ∈ Ioo 0 t, ∀ c d, Scatters Q.ε Z' s c d ↔ Scatters Q.ε Z s (e c) (e d) := fun s hs c d =>
    scatters_comp e.injective (fun r hr => h r ⟨hr.1, hr.2.trans hs.2.le⟩) c d
  have hZ' : IsMutual Q.ε t Z' := fun s hs c d hr => (hR s hs d c).2 (hZ s hs _ _ ((hR s hs c d).1 hr))
  rw [accepts_iff ht hZ, accepts_iff ht hZ', joined_comp e hR, ncard_hitsIn_comp e hR,
    ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])]

end Rule

end HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux
