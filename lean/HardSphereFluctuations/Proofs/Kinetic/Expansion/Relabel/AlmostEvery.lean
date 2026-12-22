-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.ContactTimes
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Relabel

@[expose] public section

/-!
# The weight of a layer under a renaming of the labels, almost everywhere

`slabCollisions` lists a collision `(s, a, b)` with `a < b` if the velocity of `a` jumps at `s`. In a juxtaposition of
autonomous evolutions `a` can jump by a collision inside its own cluster at the moment when it touches a label `b` of another
cluster. Then the pair is a collision in one order only, and the weight depends on the names of the labels. For almost every
start this does not happen, by `ae_contact_times`, and the weight is renamed.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter TrajectoryAux RestartAux RelabelAux

namespace RelabelAux

section Symmetry

variable {V : Type} [Finite V] {Q : Slab}

/-- The labels of one class move as in the autonomous evolution of the class. -/
theorem clusterFlow_class (𝒞 : Setoid V) (X : V → Phase) (q : Quotient 𝒞) (t : ℝ) (l : ClassOf 𝒞 q) :
    Q.flow (fun k : ClassOf 𝒞 q => X k) t l = Q.clusterFlow 𝒞 X t l := by
  obtain ⟨l, rfl⟩ := l
  rfl

/-- The collisions of the autonomous evolution are symmetric. -/
theorem flow_scatters_symm (hε : 0 < Q.ε) (X : V → Phase) {t : ℝ} (ht : t ≤ Q.τ) {a b : V}
    (h : Scatters Q.ε (Q.flow X) t a b) : Scatters Q.ε (Q.flow X) t b a := by
  unfold Scatters at h ⊢
  rw [onFin_flow] at h ⊢
  rcases dynamics_cases Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V) fun k => X ((Finite.equivFin V).symm k) with hZ | hZ
  · exact collision_symm hε (slabRule_isFair _ _ _ _) hZ ht h
  · refine absurd ?_ h.2
    simp only [preVelocity, hZ]
    exact tendsto_const_nhds.limUnder_eq.symm

/-- A label whose velocity jumps has a collision. -/
theorem exists_scatters_of_jump (hε : 0 < Q.ε) (X : V → Phase) {t : ℝ} (ht : t ∈ Ioc 0 Q.τ) {a : V}
    (h : (Q.flow X t a).2 ≠ leftVelocity (Q.flow X) t a) : ∃ b, Scatters Q.ε (Q.flow X) t a b := by
  have h' : (onFin (Q.flow X) t (Finite.equivFin V a)).2 ≠ preVelocity (onFin (Q.flow X)) t (Finite.equivFin V a) := by
    rwa [onFin_apply, preVelocity_onFin]
  rw [onFin_flow] at h'
  rcases dynamics_cases Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V) fun k => X ((Finite.equivFin V).symm k) with hZ | hZ
  · by_contra! hno
    refine h' (velocity_of_rejected hZ ht fun j hc hr => ?_)
    refine hno ((Finite.equivFin V).symm j) ?_
    unfold Scatters
    rw [onFin_flow, Equiv.apply_symm_apply]
    exact isCollision_of_accepted hε hZ ⟨ht.1.le, ht.2⟩ hc hr
  · refine absurd ?_ h'
    simp only [preVelocity, hZ]
    exact tendsto_const_nhds.limUnder_eq.symm

/-- If two contacts at the same time are the same or join the same two clusters, the collisions are symmetric. -/
theorem scattersSymm_of_contact_times (hε : 0 < Q.ε) (𝒞 : Setoid V) (X : V → Phase)
    (h : ∀ t ∈ Ioc 0 Q.τ, ∀ a b a' b' : V, Meets Q.ε (Q.clusterFlow 𝒞 X) t a b →
      Meets Q.ε (Q.clusterFlow 𝒞 X) t a' b' → (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) ∨
        (¬ 𝒞 a b ∧ ((𝒞 a' a ∧ 𝒞 b' b) ∨ (𝒞 a' b ∧ 𝒞 b' a)))) :
    ScattersSymm Q.ε (Q.clusterFlow 𝒞 X) Q.τ := by
  intro t ht a b hab
  obtain ⟨hmeet, hjump⟩ := (scatters_iff _ _ _).1 hab
  obtain ⟨h0, hne, -⟩ := (meets_iff _ _ _).1 hmeet
  have hcl : ∀ s ∈ Icc 0 t, ∀ l : ClassOf 𝒞 (Quotient.mk 𝒞 a),
      Q.flow (fun k : ClassOf 𝒞 (Quotient.mk 𝒞 a) => X k) s l = Q.clusterFlow 𝒞 X s l := fun s _ l =>
    clusterFlow_class 𝒞 X _ s l
  have hinj : Function.Injective (Subtype.val : ClassOf 𝒞 (Quotient.mk 𝒞 a) → V) := Subtype.val_injective
  obtain ⟨⟨c, hc⟩, hac⟩ := exists_scatters_of_jump hε (fun k : ClassOf 𝒞 (Quotient.mk 𝒞 a) => X k) ⟨h0, ht.le⟩
    (a := ⟨a, rfl⟩) (by rw [leftVelocity_congr h0 hcl, hcl t ⟨h0.le, le_rfl⟩]; exact hjump)
  have hac' : Meets Q.ε (Q.clusterFlow 𝒞 X) t a c :=
    ((scatters_iff _ _ _).1 ((scatters_congr hinj hcl _ _).1 hac)).1
  have hca : 𝒞 c a := Quotient.exact hc
  have hcb : c = b := by
    rcases h t ⟨h0, ht.le⟩ a b a c hmeet hac' with h1 | h1 | ⟨h1, h2 | h2⟩
    · exact h1.2
    · exact absurd h1.1 hne
    · exact absurd (𝒞.trans (𝒞.symm hca) h2.2) h1
    · exact absurd h2.1 h1
  subst hcb
  exact (scatters_congr hinj hcl _ _).1 (flow_scatters_symm hε _ ht.le hac)

end Symmetry

/-- A property of almost all starts of some of the labels holds for almost all starts of all labels. -/
theorem ae_restrict_labels {V : Type} [Finite V] {p : V → Prop} {P : ({l // p l} → Phase) → Prop}
    (h : ∀ᵐ Y ∂(phaseVolume {l // p l}), P Y) : ∀ᵐ X ∂(phaseVolume V), P fun k => X k := by
  classical
  let := Fintype.ofFinite V
  have hmp := (volume_preserving_piEquivPiSubtypeProd (fun _ : V => Phase) p).quasiMeasurePreserving
  have hq := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ({l // p l} → Phase)))
    (ν := (volume : Measure ({l // ¬ p l} → Phase)))).comp hmp
  have h' : ∀ᵐ Y ∂(volume : Measure ({l // p l} → Phase)), P Y := by
    unfold phaseVolume at h
    convert h
  exact hq.ae h'

end RelabelAux

section Slabs

variable {V V' : Type} [Finite V] [Finite V'] {Q : Slab}

/-- For almost every start the weight of a layer does not depend on the names of the labels. -/
theorem layerWeight_comap_ae (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (e : V' ≃ V) (y : Layer V) :
    ∀ᵐ X ∂(phaseVolume V), Q.layerWeight (comapLayer e y) (fun k => X (e k)) = Q.layerWeight y X := by
  have h : ∀ᵐ X ∂(phaseVolume V), ∀ b, ScattersSymm Q.ε (Q.clusterFlow (y.2 b) fun k => X k) Q.τ := by
    refine ae_all_iff.2 fun b => ?_
    refine ae_restrict_labels (P := fun Y => ScattersSymm Q.ε (Q.clusterFlow (y.2 b) Y) Q.τ) ?_
    filter_upwards [ae_contact_times hTR hε hτ (y.2 b)] with Y hY
    exact scattersSymm_of_contact_times hε (y.2 b) Y hY
  filter_upwards [h] with X hX
  exact layerWeight_comap_of_symm hε e y X hX

end Slabs

end HardSphereFluctuations.Proofs.Kinetic
