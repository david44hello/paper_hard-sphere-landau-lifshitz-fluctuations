-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.LayerBound.Clusters

@[expose] public section

/-!
# The elastic collisions of a layer

`layerHits` is the finite set of all elastic collisions inside the clusters of a layer. For a good start the paths of
the layer change their velocities only there, different collisions happen at different times, and the collisions connect
each cluster. The caps of the rule hold for each cluster.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.LayerBoundAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {V : Type} [Finite V]

/-- The elastic collisions inside the clusters, each once. -/
def layerHits (Q : Slab) (y : Layer V) (x : V → Phase) : Set (ℝ × V × V) :=
  {h | ∃ w i j, (h.1, i, j) ∈ motionHits Q.ε Q.τ (motionOf Q y x w) ∧ lab y w i = h.2.1 ∧ lab y w j = h.2.2}

variable {Q : Slab} {y : Layer V} {x : V → Phase}

theorem mem_layerHits {w : ClusterIn y} {t : ℝ} {i j : Fin (Nat.card (MemberOf y w))}
    (h : (t, i, j) ∈ motionHits Q.ε Q.τ (motionOf Q y x w)) : (t, lab y w i, lab y w j) ∈ layerHits Q y x :=
  ⟨w, i, j, h, rfl, rfl⟩

theorem collision_mem (hε : 0 < Q.ε) (hg : IsGoodStart Q y x) {w : ClusterIn y} {t : ℝ} (ht : t ∈ Ioc 0 Q.τ)
    {i j : Fin (Nat.card (MemberOf y w))} (h : IsCollision Q.ε (motionOf Q y x w) t i j) :
    (t, lab y w i, lab y w j) ∈ layerHits Q y x ∨ (t, lab y w j, lab y w i) ∈ layerHits Q y x :=
  (mem_motionHits_or hε (slabRule_fair _ _ _ _) (hg.motion w) ht h).imp mem_layerHits mem_layerHits

/-- A collision is a contact inside a cluster, before the end of the slab. -/
theorem hit_spec (hg : IsGoodStart Q y x) {h : ℝ × V × V} (hh : h ∈ layerHits Q y x) :
    h.1 ∈ Ioo 0 Q.τ ∧ PathContact Q.ε (Q.layerFlow y x) h.1 h.2.1 h.2.2 ∧ clusterAt y h.2.1 = clusterAt y h.2.2 := by
  obtain ⟨w, i, j, hm, hi, hj⟩ := hh
  obtain ⟨t, a, b⟩ := h
  subst hi hj
  have hc := (contact_iff.1 hm.2.2.1).2
  refine ⟨⟨hm.1.1, hm.1.2.lt_of_ne fun he => ?_⟩, hc, by rw [clusterAt_lab, clusterAt_lab]⟩
  simp only at he hc
  subst he
  exact hg.last _ _ hc.1 hc.2.1

theorem layerHits_finite (hg : IsGoodStart Q y x) : (layerHits Q y x).Finite := by
  have h : layerHits Q y x = ⋃ w, (fun e => (e.1, lab y w e.2.1, lab y w e.2.2)) ''
      motionHits Q.ε Q.τ (motionOf Q y x w) := by
    ext ⟨t, a, b⟩
    simp only [layerHits, mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨w, i, j, h, hi, hj⟩
      exact ⟨w, t, i, j, h, rfl, hi, hj⟩
    · rintro ⟨w, _, i, j, h, rfl, hi, hj⟩
      exact ⟨w, i, j, h, hi, hj⟩
  rw [h]
  exact finite_iUnion fun w => (motionHits_finite (hg.motion w)).image _

/-- Different collisions happen at different times. -/
theorem hits_tie (hg : IsGoodStart Q y x) {h h' : ℝ × V × V} (hh : h ∈ layerHits Q y x) (hh' : h' ∈ layerHits Q y x)
    (ht : h.1 = h'.1) : h = h' := by
  obtain ⟨h1, h2, h3⟩ := hit_spec hg hh
  obtain ⟨-, h2', -⟩ := hit_spec hg hh'
  rw [← ht] at h2'
  rcases hg.times h.1 ⟨h1.1, h1.2.le⟩ _ _ _ _ h2 h2' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨hne, -⟩
  · exact Prod.ext ht (Prod.ext e1.symm e2.symm)
  · exfalso
    obtain ⟨w, i, j, hm, hi, hj⟩ := hh
    obtain ⟨w', i', j', hm', hi', hj'⟩ := hh'
    have hw : w = w' := by
      rw [← clusterAt_lab (y := y) i', hi', e1, ← hj, clusterAt_lab]
    subst hw
    have e3 : i' = j := lab_injective y w (by rw [hi', e1, hj])
    have e4 : j' = i := lab_injective y w (by rw [hj', e2, hi])
    subst e3 e4
    exact lt_asymm hm.2.1 hm'.2.1
  · exact absurd h3 hne

theorem motionHits_tie (hg : IsGoodStart Q y x) (w : ClusterIn y) :
    ∀ e ∈ motionHits Q.ε Q.τ (motionOf Q y x w), ∀ e' ∈ motionHits Q.ε Q.τ (motionOf Q y x w), e.1 = e'.1 → e = e' := by
  intro e he e' he' ht
  have h := hits_tie hg (mem_layerHits (t := e.1) (i := e.2.1) (j := e.2.2) he)
    (mem_layerHits (t := e'.1) (i := e'.2.1) (j := e'.2.2) he') ht
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (lab_injective y w h.2.1) (lab_injective y w h.2.2))

/-- **The paths of a layer** change their velocities only at the collisions. -/
theorem layer_system (hε : 0 < Q.ε) (hg : IsGoodStart Q y x) :
    IsPathSystem Q.ε Q.τ (Q.layerFlow y x) (layerHits Q y x) := by
  have hlab : ∀ l, ∃ w i, lab y w i = l := fun l => ⟨_, exists_lab rfl⟩
  refine ⟨fun l => ?_, fun l s t h0 hst htτ hq => ?_, fun t a b h => ?_⟩
  · obtain ⟨w, i, rfl⟩ := hlab l
    have h := (hg.motion w).continuous_position i
    simp only [motionOf_eq] at h
    exact h
  · obtain ⟨w, i, rfl⟩ := hlab l
    have h := (hg.motion w).flight i s t h0 hst htτ fun r hr j hc hacc => by
      have hrτ : r ∈ Ioc 0 Q.τ := ⟨h0.trans_lt hr.1, hr.2.trans htτ⟩
      rcases collision_mem hε hg hrτ ((collision_iff hε (hg.motion w) hrτ).2 ⟨hc, hacc⟩) with h | h
      · exact (hq _ h hr).1 rfl
      · exact (hq _ h hr).2 rfl
    simp only [motionOf_eq] at h
    exact h
  · obtain ⟨w, i, j, hm, hi, hj⟩ := h
    simp only at hm hi hj
    subst hi hj
    have h := (collision_iff hε (hg.motion w) hm.1).1 hm.2.2
    have hv := collision_velocities (slabRule_fair _ _ _ _) (hg.motion w) ⟨hm.1.1.le, hm.1.2⟩ h.1 h.2
    simp only [motionOf_eq, preVelocity_motionOf] at hv
    exact hv

theorem layerFlow_zero (y : Layer V) (x : V → Phase) (l : V) : Q.layerFlow y x 0 l = x l := by
  obtain ⟨i, hi⟩ := exists_lab (y := y) (l := l) rfl
  have h := motionOf_eq (Q := Q) (x := x) 0 i
  rw [hi] at h
  rw [← h]
  unfold motionOf
  rw [dynamics_zero, hi]

/-! ### Clusters are connected -/

theorem scatters_iff {w : ClusterIn y} {t : ℝ} {k k' : MemberOf y w} :
    Scatters Q.ε (Q.flow (V := MemberOf y w) fun k => x k.1.1) t k k' ↔
      IsCollision Q.ε (motionOf Q y x w) t (Finite.equivFin _ k) (Finite.equivFin _ k') := by
  unfold Scatters
  rw [onFin_flow]

/-- The collisions connect each cluster. -/
theorem hits_connect (hε : 0 < Q.ε) (hg : IsGoodStart Q y x)
    (hc : ∀ w : ClusterIn y, Q.IsCluster fun k : MemberOf y w => x k.1.1) {a b : V}
    (h : clusterAt y a = clusterAt y b) :
    Relation.EqvGen (fun a b => ∃ t, (t, a, b) ∈ layerHits Q y x) a b := by
  obtain ⟨w, hw⟩ : ∃ w, clusterAt y b = w := ⟨_, rfl⟩
  obtain ⟨k, rfl⟩ := exists_member (h.trans hw)
  obtain ⟨k', rfl⟩ := exists_member hw
  refine eqvGen_lift (fun k : MemberOf y _ => k.1.1) (fun k k' hkk' => ?_) (hc _ k k')
  obtain ⟨t, ht, hs⟩ := hkk'
  rcases collision_mem hε hg ht (scatters_iff.1 hs) with h | h
  · rw [lab_equivFin, lab_equivFin] at h
    exact Relation.EqvGen.rel _ _ ⟨t, h⟩
  · rw [lab_equivFin, lab_equivFin] at h
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨t, h⟩)

theorem hits_same {a b : V} (h : Relation.EqvGen (fun a b => ∃ t, (t, a, b) ∈ layerHits Q y x) a b) :
    clusterAt y a = clusterAt y b := by
  induction h with
  | rel a b h =>
    obtain ⟨t, w, i, j, -, hi, hj⟩ := h
    simp only at hi hj
    rw [← hi, ← hj, clusterAt_lab, clusterAt_lab]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-! ### The caps -/

theorem ncard_members (y : Layer V) (w : ClusterIn y) : {k | clusterAt y k = w}.ncard = Nat.card (MemberOf y w) := by
  have h : {k | clusterAt y k = w} = lab y w '' univ := by
    ext k
    simp only [mem_ofPred_eq, image_univ, mem_range]
    exact ⟨exists_lab, fun ⟨i, hi⟩ => by rw [← hi, clusterAt_lab]⟩
  rw [h, ncard_image_of_injective _ (lab_injective y w), ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem ncard_hits (y : Layer V) (x : V → Phase) (w : ClusterIn y) :
    {h ∈ layerHits Q y x | clusterAt y h.2.1 = w}.ncard = (motionHits Q.ε Q.τ (motionOf Q y x w)).ncard := by
  have h : {h ∈ layerHits Q y x | clusterAt y h.2.1 = w} =
      (fun e => (e.1, lab y w e.2.1, lab y w e.2.2)) '' motionHits Q.ε Q.τ (motionOf Q y x w) := by
    ext ⟨t, a, b⟩
    simp only [mem_ofPred_eq, mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨w', i, j, h, hi, hj⟩, hw⟩
      simp only at h hi hj
      rw [← hi, clusterAt_lab] at hw
      subst hw
      exact ⟨t, i, j, h, rfl, hi, hj⟩
    · rintro ⟨_, i, j, h, rfl, rfl, rfl⟩
      exact ⟨mem_layerHits h, clusterAt_lab i⟩
  rw [h, ncard_image_of_injective]
  rintro ⟨t, i, j⟩ ⟨t', i', j'⟩ h
  simp only [Prod.mk.injEq] at h
  rw [h.1, lab_injective y w h.2.1, lab_injective y w h.2.2]

/-- **The caps of the rule hold for each cluster.** -/
theorem cluster_caps (hε : 0 < Q.ε) (hΛ : 1 ≤ Q.Λ) (hg : IsGoodStart Q y x)
    (hc : ∀ w : ClusterIn y, Q.IsCluster fun k : MemberOf y w => x k.1.1) (l : V) :
    {k | clusterAt y k = clusterAt y l}.ncard ≤ Q.Λ ∧
      {h ∈ layerHits Q y x | clusterAt y h.2.1 = clusterAt y l}.ncard + 1 ≤
        Q.Γ + {k | clusterAt y k = clusterAt y l}.ncard := by
  rw [ncard_members, ncard_hits]
  have : Nonempty (MemberOf y (clusterAt y l)) := ⟨toMember y l⟩
  refine caps_of_connected hε (hg.motion _) hΛ (motionHits_tie hg _) Nat.card_pos fun a b => ?_
  have h := eqvGen_lift (s := fun a b => ∃ t ∈ Ioc 0 Q.τ, IsCollision Q.ε (motionOf Q y x (clusterAt y l)) t a b)
    (Finite.equivFin (MemberOf y (clusterAt y l))) (fun k k' hkk' => ?_)
    (hc _ ((Finite.equivFin _).symm a) ((Finite.equivFin _).symm b))
  · rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  · obtain ⟨t, ht, hs⟩ := hkk'
    exact Relation.EqvGen.rel _ _ ⟨t, ht, scatters_iff.1 hs⟩

/-! ### The mark of a label -/

/-- A label has a collision in its cluster exactly when one of the collisions of the layer contains it. -/
theorem mark_iff (hε : 0 < Q.ε) (hg : IsGoodStart Q y x) {u w : ℝ} (hu : 0 ≤ u) (hw : w ≤ Q.τ) (l : V) :
    (∃ s ∈ Ioc u w, ∃ j, IsCollision Q.ε (motionOf Q y x (clusterAt y l)) s (Finite.equivFin _ (toMember y l)) j) ↔
      ∃ h ∈ layerHits Q y x, h.1 ∈ Ioc u w ∧ (h.2.1 = l ∨ h.2.2 = l) := by
  have hl : lab y (clusterAt y l) (Finite.equivFin _ (toMember y l)) = l := lab_equivFin _
  constructor
  · rintro ⟨s, hs, j, hc⟩
    rcases collision_mem hε hg ⟨hu.trans_lt hs.1, hs.2.trans hw⟩ hc with h | h
    · exact ⟨_, h, hs, Or.inl hl⟩
    · exact ⟨_, h, hs, Or.inr hl⟩
  · rintro ⟨⟨t, a, b⟩, ⟨w', i, j, hm, hi, hj⟩, ht, hab⟩
    simp only at hm hi hj ht hab
    have hw' : w' = clusterAt y l := by
      rcases hab with rfl | rfl
      · rw [← hi, clusterAt_lab]
      · rw [← hj, clusterAt_lab]
    subst hw'
    rcases hab with hab | hab
    · refine ⟨t, ht, j, ?_⟩
      rw [← lab_injective y _ ((hi.trans hab).trans hl.symm)]
      exact hm.2.2
    · refine ⟨t, ht, i, ?_⟩
      rw [← lab_injective y _ ((hj.trans hab).trans hl.symm)]
      exact collision_symm hε (slabRule_fair _ _ _ _) (hg.motion _) hm.1 hm.2.2

/-! ### Clashes -/

/-- Two clusters of a block that clash have a contact before the end of the slab. -/
theorem exists_contact_of_clash (hg : IsGoodStart Q y x) {b : Quotient y.1} {c c' : Quotient (y.2 b)}
    (h : Q.Clash (y.2 b) (fun k => x k) c c') : ∃ t ∈ Ioo 0 Q.τ, ∃ a a' : V, clusterAt y a = ⟨b, c⟩ ∧
      clusterAt y a' = ⟨b, c'⟩ ∧ PathContact Q.ε (Q.layerFlow y x) t a a' := by
  obtain ⟨-, t, ht, a, a', ha, ha', hm, -⟩ := h
  have hp : ∀ k : ClassOf y.1 b, (fun s => Q.clusterFlow (y.2 b) (fun k => x k) s k) =
      fun s => Q.layerFlow y x s k.1 := fun k => by
    obtain ⟨l, rfl⟩ := k
    rfl
  have hm' := (meets_iff.1 hm).2
  have hc : PathContact Q.ε (Q.layerFlow y x) t a.1 a'.1 := by
    refine ⟨fun h => hm'.1 (Subtype.ext h), ?_⟩
    rw [← hp, ← hp]
    exact hm'.2
  refine ⟨t, ⟨ht.1, ht.2.lt_of_ne fun he => ?_⟩, a.1, a'.1, ?_, ?_, hc⟩
  · subst he
    exact hg.last _ _ hc.1 hc.2.1
  · rw [clusterAt_mk, ha]
  · rw [clusterAt_mk, ha']

end HardSphereFluctuations.Proofs.Kinetic.LayerBoundAux
