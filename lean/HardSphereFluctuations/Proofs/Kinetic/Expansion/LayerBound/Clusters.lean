-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.ContactTimes
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Relabel
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.LayerBound.Run
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.LayerBound.Caps

@[expose] public section

/-!
# The paths of a layer

A layer has clusters inside blocks. `clusterAt y l` is the pair of the block and the cluster of the label `l`. The
autonomous evolutions of the clusters, side by side, form a system of paths on all labels. For almost every start each
cluster has a motion, no two particles have the distance `ε` at the end of the slab, and contacts at the same time are
between the same clusters.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.LayerBoundAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### The clusters of a layer -/

section Index

variable {V : Type}

/-- A block together with one of its clusters. -/
abbrev ClusterIn (y : Layer V) : Type := Σ b : Quotient y.1, Quotient (y.2 b)

/-- The block and the cluster of a label. -/
def clusterAt (y : Layer V) (l : V) : ClusterIn y := ⟨Quotient.mk y.1 l, Quotient.mk (y.2 _) ⟨l, rfl⟩⟩

/-- The labels of a cluster. -/
abbrev MemberOf (y : Layer V) (w : ClusterIn y) : Type := ClassOf (y.2 w.1) w.2

variable {y : Layer V}

theorem clusterAt_mk {b : Quotient y.1} (k : ClassOf y.1 b) : clusterAt y k.1 = ⟨b, Quotient.mk (y.2 b) k⟩ := by
  obtain ⟨l, rfl⟩ := k
  rfl

theorem clusterAt_member {w : ClusterIn y} (k : MemberOf y w) : clusterAt y k.1.1 = w := by
  obtain ⟨b, c⟩ := w
  obtain ⟨k, hk⟩ := k
  exact (clusterAt_mk k).trans (congrArg (Sigma.mk b) hk)

/-- A label as a member of its cluster. -/
def toMember (y : Layer V) (l : V) : MemberOf y (clusterAt y l) := ⟨⟨l, rfl⟩, rfl⟩

theorem exists_member {l : V} {w : ClusterIn y} (h : clusterAt y l = w) : ∃ k : MemberOf y w, k.1.1 = l := by
  subst h
  exact ⟨toMember y l, rfl⟩

theorem clusterAt_eq_iff {a b : V} : clusterAt y a = clusterAt y b ↔
    ∃ h : Quotient.mk y.1 a = Quotient.mk y.1 b, y.2 (Quotient.mk y.1 b) ⟨a, h⟩ ⟨b, rfl⟩ := by
  constructor
  · intro h
    have h1 : Quotient.mk y.1 a = Quotient.mk y.1 b := congrArg Sigma.fst h
    refine ⟨h1, ?_⟩
    have h2 := (clusterAt_mk (⟨a, h1⟩ : ClassOf y.1 (Quotient.mk y.1 b))).symm.trans h
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj h2).2)
  · rintro ⟨h, h'⟩
    exact (clusterAt_mk (⟨a, h⟩ : ClassOf y.1 (Quotient.mk y.1 b))).trans (congrArg (Sigma.mk _) (Quotient.sound h'))

variable [Finite V]

/-- The numbering of the labels of a cluster. -/
noncomputable def lab (y : Layer V) (w : ClusterIn y) (i : Fin (Nat.card (MemberOf y w))) : V :=
  ((Finite.equivFin (MemberOf y w)).symm i).1.1

theorem lab_injective (y : Layer V) (w : ClusterIn y) : Function.Injective (lab y w) :=
  Subtype.val_injective.comp (Subtype.val_injective.comp (Equiv.injective _))

theorem clusterAt_lab {w : ClusterIn y} (i : Fin (Nat.card (MemberOf y w))) : clusterAt y (lab y w i) = w :=
  clusterAt_member _

theorem lab_equivFin {w : ClusterIn y} (k : MemberOf y w) : lab y w (Finite.equivFin _ k) = k.1.1 := by
  simp [lab]

theorem exists_lab {l : V} {w : ClusterIn y} (h : clusterAt y l = w) : ∃ i, lab y w i = l := by
  obtain ⟨k, rfl⟩ := exists_member h
  exact ⟨_, lab_equivFin k⟩

end Index

/-! ### Restriction to some labels -/

/-- The restriction of the starts to some of the labels pulls null sets back to null sets. -/
theorem restrict_quasiMeasurePreserving {ι V : Type} [Fintype ι] [Fintype V] {g : ι → V} (hg : Function.Injective g) :
    QuasiMeasurePreserving (fun (x : V → Phase) i => x (g i)) volume volume := by
  classical
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : V => Phase) (· ∈ range g)
  let _ : Fintype {v // v ∈ range g} := Subtype.fintype _
  have h2 : QuasiMeasurePreserving
      (Prod.fst : ({v // v ∈ range g} → Phase) × ({v // ¬ v ∈ range g} → Phase) → _) volume volume :=
    Measure.quasiMeasurePreserving_fst
  have h3 := volume_measurePreserving_piCongrLeft (fun _ : ι => Phase) (Equiv.ofInjective g hg).symm
  convert h3.quasiMeasurePreserving.comp (h2.comp h1.quasiMeasurePreserving) using 1
  funext x i
  obtain ⟨v, rfl⟩ := (Equiv.ofInjective g hg).symm.surjective i
  simp only [Function.comp_apply]
  rw [MeasurableEquiv.piCongrLeft_apply_apply, Equiv.apply_ofInjective_symm hg v]
  rfl

/-! ### The motions of the clusters -/

section Paths

variable {V : Type} [Finite V] (Q : Slab) (y : Layer V) (x : V → Phase)

/-- The motion of one cluster. -/
noncomputable def motionOf (w : ClusterIn y) : ℝ → Fin (Nat.card (MemberOf y w)) → Phase :=
  sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) _ fun i => x (lab y w i)

variable {Q y x}

theorem flow_member {w : ClusterIn y} (k : MemberOf y w) (t : ℝ) :
    Q.flow (V := MemberOf y w) (fun k => x k.1.1) t k = Q.layerFlow y x t k.1.1 := by
  obtain ⟨b, c⟩ := w
  obtain ⟨⟨l, h⟩, h'⟩ := k
  dsimp only at h h'
  subst h
  subst h'
  rfl

theorem motionOf_eq {w : ClusterIn y} (t : ℝ) (i : Fin (Nat.card (MemberOf y w))) :
    motionOf Q y x w t i = Q.layerFlow y x t (lab y w i) := by
  unfold lab
  rw [← flow_member]
  unfold Slab.flow motionOf
  rw [Equiv.apply_symm_apply]
  rfl

theorem onFin_flow (w : ClusterIn y) :
    onFin (Q.flow (V := MemberOf y w) fun k => x k.1.1) = motionOf Q y x w := by
  funext t i
  rw [motionOf_eq]
  exact flow_member _ t

/-- Two different labels have an incoming contact along given paths. -/
def PathContact (ε : ℝ) (Z : ℝ → V → Phase) (t : ℝ) (a b : V) : Prop :=
  a ≠ b ∧ Approach ε (fun s => Z s a) (fun s => Z s b) t

theorem path_motionOf {w : ClusterIn y} (i : Fin (Nat.card (MemberOf y w))) :
    (fun s => motionOf Q y x w s i) = fun s => Q.layerFlow y x s (lab y w i) := funext fun t => motionOf_eq t i

theorem preVelocity_motionOf {w : ClusterIn y} (t : ℝ) (i : Fin (Nat.card (MemberOf y w))) :
    preVelocity (motionOf Q y x w) t i = leftVelocity (fun s => Q.layerFlow y x s (lab y w i)) t := by
  rw [← path_motionOf]
  rfl

theorem contact_iff {w : ClusterIn y} {t : ℝ} {i j : Fin (Nat.card (MemberOf y w))} :
    IsIncomingContact Q.ε (motionOf Q y x w) t i j ↔
      0 < t ∧ PathContact Q.ε (Q.layerFlow y x) t (lab y w i) (lab y w j) := by
  unfold PathContact
  rw [(lab_injective y w).ne_iff, ← path_motionOf, ← path_motionOf]
  exact Iff.rfl

omit [Finite V] in
theorem meets_iff [Finite V] {ε : ℝ} {Z : ℝ → V → Phase} {t : ℝ} {a b : V} :
    Meets ε Z t a b ↔ 0 < t ∧ PathContact ε Z t a b := by
  have hp : ∀ a, (fun s => onFin Z s (Finite.equivFin V a)) = fun s => Z s a := fun a => by
    funext s; simp [onFin]
  unfold PathContact
  rw [← (Finite.equivFin V).injective.ne_iff, ← hp a, ← hp b]
  exact Iff.rfl

omit [Finite V] in
theorem pathContact_congr {ε : ℝ} {Z Z' : ℝ → V → Phase} {t : ℝ} (ht : 0 < t) (h : ∀ s ∈ Icc 0 t, ∀ l, Z s l = Z' s l)
    {a b : V} : PathContact ε Z t a b ↔ PathContact ε Z' t a b := by
  have hv : ∀ l, leftVelocity (fun s => Z s l) t = leftVelocity (fun s => Z' s l) t := fun l => by
    refine congrArg lim (Filter.map_congr ?_)
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    rw [h s ⟨hs.1.le, hs.2.le⟩ l]
  unfold PathContact Approach
  rw [hv, hv]
  simp only [h t ⟨ht.le, le_rfl⟩]

/-! ### The clusters as one partition -/

/-- The evolution of a layer is the evolution of the partition into all clusters. -/
theorem clusterFlow_ker (hε : 0 < Q.ε) {t : ℝ} (ht : t ∈ Icc 0 Q.τ) (l : V) :
    Q.clusterFlow (Setoid.ker (clusterAt y)) x t l = Q.layerFlow y x t l := by
  let f : MemberOf y (clusterAt y l) → ClassOf (Setoid.ker (clusterAt y)) (Quotient.mk _ l) :=
    fun k => ⟨k.1.1, Quotient.sound (clusterAt_member k)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun k k' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h : (f k).1 = (f k').1)), fun k => ?_⟩
    obtain ⟨k', hk'⟩ := exists_member (y := y) (l := k.1) (w := clusterAt y l) (Quotient.exact k.2)
    exact ⟨k', Subtype.ext hk'⟩
  exact (flow_relabel (Q := Q) hε (Equiv.ofBijective f hf) (fun k => x k.1) ht (toMember y l)).symm

/-! ### Good starts -/

variable (Q y x) in
/-- The properties of almost every start. -/
structure IsGoodStart : Prop where
  motion : ∀ w, IsSphereMotion Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (fun i => x (lab y w i)) (motionOf Q y x w)
  times : ∀ t ∈ Ioc 0 Q.τ, ∀ a b a' b', PathContact Q.ε (Q.layerFlow y x) t a b →
    PathContact Q.ε (Q.layerFlow y x) t a' b' → (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) ∨
      (clusterAt y a ≠ clusterAt y b ∧ ((clusterAt y a' = clusterAt y a ∧ clusterAt y b' = clusterAt y b) ∨
        (clusterAt y a' = clusterAt y b ∧ clusterAt y b' = clusterAt y a)))
  last : ∀ a b, a ≠ b → norm3 (sub3 (Q.layerFlow y x Q.τ a).1 (Q.layerFlow y x Q.τ b).1) ≠ Q.ε

theorem motion_of_exists {ε T : ℝ} {rule : CollisionRule} {n : ℕ} {z : Fin n → Phase}
    (h : ∃ Z, IsSphereMotion ε T rule z Z) : IsSphereMotion ε T rule z (sphereDynamics ε T rule n z) := by
  unfold sphereDynamics
  rw [dite_eq_left h]
  exact h.choose_spec

theorem ae_motion (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (y : Layer V) :
    ∀ᵐ x ∂(phaseVolume V), ∀ w,
      IsSphereMotion Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (fun i => x (lab y w i)) (motionOf Q y x w) := by
  rw [ae_all_iff]
  intro w
  have h := (hTR Q.ε Q.τ Q.Λ Q.Γ (Nat.card (MemberOf y w)) hε hτ).1
  let _ := Fintype.ofFinite V
  unfold phaseVolume
  filter_upwards [(restrict_quasiMeasurePreserving (lab_injective y w)).ae h] with x hx
  obtain ⟨Z, hZ, -⟩ := hx
  exact motion_of_exists ⟨Z, hZ⟩

/-- **Almost every start is good.** -/
theorem ae_goodStart (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (y : Layer V) :
    ∀ᵐ x ∂(phaseVolume V), IsGoodStart Q y x := by
  filter_upwards [ae_motion hTR hε hτ y, ae_contact_times hTR hε hτ (Setoid.ker (clusterAt y)),
    ae_dist_ne hTR hε hτ (Setoid.ker (clusterAt y)) ⟨hτ.le, le_rfl⟩] with x h1 h2 h3
  refine ⟨h1, fun t ht a b a' b' h h' => ?_, fun a b hab => ?_⟩
  · have hc : ∀ {a b}, PathContact Q.ε (Q.layerFlow y x) t a b →
        Meets Q.ε (Q.clusterFlow (Setoid.ker (clusterAt y)) x) t a b := fun h => by
      rw [meets_iff]
      exact ⟨ht.1, (pathContact_congr ht.1 fun s hs l => clusterFlow_ker hε ⟨hs.1, hs.2.trans ht.2⟩ l).2 h⟩
    exact h2 t ht a b a' b' (hc h) (hc h')
  · have h := h3 a b hab
    rwa [clusterFlow_ker hε ⟨hτ.le, le_rfl⟩, clusterFlow_ker hε ⟨hτ.le, le_rfl⟩] at h

end Paths

end HardSphereFluctuations.Proofs.Kinetic.LayerBoundAux
