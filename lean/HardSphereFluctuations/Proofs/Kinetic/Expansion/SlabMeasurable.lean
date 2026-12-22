-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabHistory
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabMeasurable.Events
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabMeasurable.Regular

@[expose] public section

/-!
# Measurability of the slab evolution

The cluster indicators, the incompatibilities and the flows are measurable up to null sets, and the flows pull null sets
back to null sets. Every contact event is a countable combination of conditions on the states at fixed times
(`SlabMeasurable/Paths.lean`, `SlabMeasurable/Events.lean`), and the states at fixed times are regular
(`SlabMeasurable/Regular.lean`).
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

section Slabs

variable {V : Type} [Finite V] {m : ℕ} {Q : Slab}

open SlabMeasurableAux

theorem isCluster_nullMeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) :
    NullMeasurableSet {X : V → Phase | Q.IsCluster X} (phaseVolume V) := by
  have hW : ∀ t ∈ Icc 0 Q.τ, AEMeasurable (fun X : V → Phase => onFin (Q.flow X) t) (phaseVolume V) := fun t ht =>
    aemeasurable_onFin (isRegular_flow hTR hε hτ ht).aemeasurable
  have h := nullMeasurable_of_events (κ := V × V)
    (R := fun p X => ∃ t ∈ Ioc 0 Q.τ, Scatters Q.ε (Q.flow X) t p.1 p.2)
    (fun p => nullMeasurableSet_collision hε hW (exists_hasKinks_flow Q) _ _)
    fun r => ∀ a b : V, Relation.EqvGen (fun a b => r (a, b)) a b
  exact nullMeasurableSet_of_prop h

theorem clash_nullMeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V)
    (q q' : Quotient 𝒞) : NullMeasurableSet {X : V → Phase | Q.Clash 𝒞 X q q'} (phaseVolume V) := by
  have hW : ∀ t ∈ Icc 0 Q.τ, AEMeasurable (fun X : V → Phase => onFin (Q.clusterFlow 𝒞 X) t) (phaseVolume V) :=
    fun t ht => aemeasurable_onFin (isRegular_clusterFlow hTR hε hτ 𝒞 ht).aemeasurable
  have h := nullMeasurable_of_events (κ := V × V)
    (R := fun p X => ∃ t ∈ Ioc 0 Q.τ, Meets Q.ε (Q.clusterFlow 𝒞 X) t p.1 p.2 ∧
      Q.Accepts (Q.clusterFlow 𝒞 X) t p.1 p.2)
    (fun p => nullMeasurableSet_accepted hε hW (exists_hasKinks_clusterFlow Q 𝒞) Q.Λ Q.Γ _ _)
    fun r => q ≠ q' ∧ ∃ a b : V, Quotient.mk 𝒞 a = q ∧ Quotient.mk 𝒞 b = q' ∧ r (a, b)
  refine (congrArg (NullMeasurableSet · (phaseVolume V)) (Set.ext fun X => ?_)).mp
    (nullMeasurableSet_of_prop h)
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨a, b, ha, hb, t, ht, h1⟩
    exact ⟨t, ht, a, b, ha, hb, h1⟩
  · rintro ⟨t, ht, a, b, ha, hb, h1⟩
    exact ⟨a, b, ha, hb, t, ht, h1⟩

open Classical in
theorem SlabMeasurableAux.blockWeight_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ)
    (𝒞 : Setoid V) : AEMeasurable (fun X : V → Phase => (Q.blockWeight 𝒞 X : ℝ)) (phaseVolume V) := by
  have h := nullMeasurable_of_events (μ := phaseVolume V) (κ := Quotient 𝒞 ⊕ Quotient 𝒞 × Quotient 𝒞)
    (R := fun k X => Sum.elim (fun q => Q.IsCluster fun l : ClassOf 𝒞 q => X l) (fun p => Q.Clash 𝒞 X p.1 p.2) k)
    (fun k => by
      rcases k with q | p
      · exact (isCluster_nullMeasurable hTR hε hτ).preimage (quasi_restrict fun l => Quotient.mk 𝒞 l = q)
      · exact clash_nullMeasurable hTR hε hτ 𝒞 p.1 p.2)
    fun r => (((if (∀ q, r (.inl q)) ∧ Nat.card (Quotient 𝒞) < Q.M then ursell fun q q' => r (.inr (q, q')) else 0) : ℤ) :
      ℝ)
  exact h.aemeasurable

theorem layerWeight_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (y : Layer V) :
    AEMeasurable (fun X : V → Phase => (Q.layerWeight y X : ℝ)) (phaseVolume V) := by
  have := Fintype.ofFinite (Quotient y.1)
  have h : AEMeasurable (fun X : V → Phase => ∏ b, (Q.blockWeight (y.2 b) (fun k => X k) : ℝ)) (phaseVolume V) :=
    Finset.aemeasurable_fun_prod _ fun b _ => (blockWeight_aemeasurable hTR hε hτ (y.2 b)).comp_quasiMeasurePreserving
      (quasi_restrict fun l => Quotient.mk y.1 l = b)
  simpa only [Slab.layerWeight, finprod_eq_prod_of_fintype, Int.cast_prod] using h

theorem clusterFlow_regular (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V) {t : ℝ}
    (ht : t ∈ Icc 0 Q.τ) : AEMeasurable (fun X : V → Phase => Q.clusterFlow 𝒞 X t) (phaseVolume V) ∧
      (phaseVolume V).map (fun X : V → Phase => Q.clusterFlow 𝒞 X t) ≪ phaseVolume V := by
  have h := isRegular_clusterFlow hTR hε hτ 𝒞 ht
  exact ⟨h.aemeasurable, h.absolutelyContinuous⟩

theorem layerFlow_regular (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (y : Layer V) {t : ℝ}
    (ht : t ∈ Icc 0 Q.τ) : AEMeasurable (fun X : V → Phase => Q.layerFlow y X t) (phaseVolume V) ∧
      (phaseVolume V).map (fun X : V → Phase => Q.layerFlow y X t) ≪ phaseVolume V := by
  have h := isRegular_layerFlow hTR hε hτ y ht
  exact ⟨h.aemeasurable, h.absolutelyContinuous⟩

end Slabs

end HardSphereFluctuations.Proofs.Kinetic
