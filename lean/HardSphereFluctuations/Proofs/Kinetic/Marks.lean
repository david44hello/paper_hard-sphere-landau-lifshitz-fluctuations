-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Main
public import HardSphereFluctuations.Proofs.Kinetic.MarksAssembly

@[expose] public section

/-!
# Lemma 2.2: marked cumulants on a short interval

The marked expansion bounds the variation of the marked cumulants by a sum over collision diagrams, and the estimate of the
diagrams gives the powers of `μ` and the length of the interval.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

/-- Lemma 2.2: the bounds (2.3) hold for `Γ` large and then `L` large. -/
theorem markBounds_eventually (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hKE : KineticEnvelope) (hIF : IndependentFactors)
    (hIC : InitialCumulants) (hST : StoppedSumBound) (hCB : CoarseHistoryBound) :
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, MarkBounds T f₀ Γ L :=
  markBounds_of_markedExpansion_of_flow hf hPD (markedExpansion hf hPD hTR hAP hKE hIF hIC hST hCB)

end HardSphereFluctuations.Proofs.Kinetic
