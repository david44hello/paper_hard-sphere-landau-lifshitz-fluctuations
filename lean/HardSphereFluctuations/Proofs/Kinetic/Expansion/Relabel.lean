-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Relabel.Classes

@[expose] public section

/-!
# Renaming of the labels

The evolutions, the records and the cluster indicators are equivariant under a bijection of the labels. The motion is
determined by its start on `[0, τ]` (`motion_unique`), so these are identities for every start. The weight of a layer is
renamed for every start with symmetric collisions (`layerWeight_comap_of_symm`), and so for almost every start
(`layerWeight_comap_ae` in `Relabel/AlmostEvery.lean`). It can fail for exceptional starts: if the velocity of `a` jumps by
a collision inside its cluster at the moment when `a` touches a label `b` of another cluster, then `(a, b)` counts as a
collision and `(b, a)` does not.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter RelabelAux

/-- A layer seen through a renaming of the labels. -/
def comapLayer {V V' : Type} (e : V' ≃ V) (y : Layer V) : Layer V' :=
  ⟨y.1.comap e, fun b => (y.2 (Quotient.map (sb := y.1) e (fun _ _ h => h) b)).comap fun k =>
    ⟨e k.1, by obtain ⟨k, rfl⟩ := k; rfl⟩⟩

section Slabs

variable {V V' : Type} [Finite V] [Finite V'] {m : ℕ} {Q : Slab}

theorem flow_relabel (hε : 0 < Q.ε) (e : V' ≃ V) (X : V → Phase) {t : ℝ} (ht : t ∈ Icc 0 Q.τ) (l : V') :
    Q.flow (fun k => X (e k)) t l = Q.flow X t (e l) :=
  flow_renamed hε e X ht l

theorem slabRecord_relabel (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ) (e : V' ≃ V) (X : V → Phase)
    (l : V') : slabRecord Q O i (fun k => X (e k)) l = slabRecord Q O i X (e l) :=
  slabRecord_renamed hε hτ O i e X l

theorem isCluster_relabel (hε : 0 < Q.ε) (e : V' ≃ V) (X : V → Phase) :
    Q.IsCluster (fun k => X (e k)) ↔ Q.IsCluster X :=
  isCluster_renamed hε e X

/-- The weight of a layer is renamed if, in every block, the collisions of the juxtaposed evolution are symmetric in the
two labels. -/
theorem layerWeight_comap_of_symm (hε : 0 < Q.ε) (e : V' ≃ V) (y : Layer V) (X : V → Phase)
    (hsym : ∀ b, ScattersSymm Q.ε (Q.clusterFlow (y.2 b) fun k => X k) Q.τ) :
    Q.layerWeight (comapLayer e y) (fun k => X (e k)) = Q.layerWeight y X := by
  unfold Slab.layerWeight
  rw [← finprod_comp_equiv (quotEquiv e y.1)]
  exact finprod_congr fun b => blockWeight_renamed_of_symm hε (classEquiv e y.1 b) (y.2 (quotEquiv e y.1 b)) (fun k => X k)
    (hsym _)

theorem layerEvolve_comap (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ) (e : V' ≃ V) (y : Layer V)
    (X : V → Marked m) (l : V') :
    layerEvolve Q O i (comapLayer e y) (fun k => X (e k)) l = layerEvolve Q O i y X (e l) :=
  clusterEvolve_renamed hε hτ O i (classEquiv e y.1 (Quotient.mk _ l)) (y.2 (Quotient.mk y.1 (e l))) (fun k => X k)
    ⟨l, rfl⟩

end Slabs

end HardSphereFluctuations.Proofs.Kinetic
