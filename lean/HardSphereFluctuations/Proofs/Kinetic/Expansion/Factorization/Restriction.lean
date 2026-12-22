-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-!
# Restriction of a configuration to some of its labels

The restriction pulls null sets back to null sets. So a statement for almost every configuration of the labels `B` holds
for the part `B` of almost every configuration of the labels `W`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorizationAux

open MeasureTheory Set Filter

variable {B W : Type} [Finite B] [Finite W]

theorem phaseVolume_eq (V : Type) [Fintype V] : phaseVolume V = (volume : Measure (V → Phase)) := by
  unfold phaseVolume
  congr!

omit [Finite B] [Finite W] in
theorem restrict_aux [Fintype B] [Fintype W] (p : W → Prop) [DecidablePred p] (e : B ≃ {l // p l}) :
    QuasiMeasurePreserving (fun (X : W → Phase) b => X (e b)) volume volume := by
  have h1 := (volume_preserving_piEquivPiSubtypeProd (fun _ : W => Phase) p).quasiMeasurePreserving
  have h2 : QuasiMeasurePreserving (Prod.fst : ({l // p l} → Phase) × ({l // ¬ p l} → Phase) → _) volume volume :=
    Measure.quasiMeasurePreserving_fst
  have h3 := (volume_measurePreserving_piCongrLeft (fun _ : {l // p l} => Phase) e).symm.quasiMeasurePreserving
  exact (h3.comp h2).comp h1

/-- The restriction along an injective map of the labels. -/
theorem restrict_quasiMeasurePreserving {f : B → W} (hf : Function.Injective f) :
    QuasiMeasurePreserving (fun (X : W → Phase) b => X (f b)) (phaseVolume W) (phaseVolume B) := by
  classical
  have := Fintype.ofFinite W
  have := Fintype.ofFinite B
  rw [phaseVolume_eq, phaseVolume_eq]
  exact restrict_aux (fun l => ∃ b, f b = l) (Equiv.ofInjective f hf)

theorem ae_restrict {f : B → W} (hf : Function.Injective f) {P : (B → Phase) → Prop}
    (h : ∀ᵐ Y ∂(phaseVolume B), P Y) : ∀ᵐ X ∂(phaseVolume W), P fun b => X (f b) :=
  QuasiMeasurePreserving.ae (restrict_quasiMeasurePreserving hf) h

theorem aemeasurable_restrict {β : Type*} [MeasurableSpace β] {f : B → W} (hf : Function.Injective f)
    {g : (B → Phase) → β} (h : AEMeasurable g (phaseVolume B)) :
    AEMeasurable (fun X : W → Phase => g fun b => X (f b)) (phaseVolume W) :=
  h.comp_quasiMeasurePreserving (restrict_quasiMeasurePreserving hf)

end HardSphereFluctuations.Proofs.Kinetic.FactorizationAux
