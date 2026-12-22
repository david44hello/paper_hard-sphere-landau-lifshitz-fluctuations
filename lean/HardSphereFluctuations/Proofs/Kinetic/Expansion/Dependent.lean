-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Dependent.Glue
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Dependent.Step

@[expose] public section

/-!
# The dependent part of the retained hierarchy

The dependent part and the independent factors form a multiplicative family at every interface, by induction on the slabs.
So the dependent part is finite, has no mass on null sets of phase points, does not depend on the names of the labels, and is
the product over its components.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

section Dependent

variable {m : ℕ} {ε T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L : ℕ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}

theorem typedCharge_good (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) : IsGoodFamily (typedCharge (g i) (dependent ε T Γ L O g c i)) :=
  DependentAux.typed_good (hD.integrable_factor i hi) (hD.independent.1 i hi)
    (DependentAux.dependent_good hTR hD hO i hi)

theorem dependent_finite (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) :
    IsFiniteMeasure (dependent ε T Γ L O g c i V mk π) :=
  (DependentAux.dependent_good hTR hD hO i hi).finite V mk π

theorem dependent_regular (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) :
    (dependent ε T Γ L O g c i V mk π).map (fun p l => (p.1 l).1) ≪ phaseVolume V :=
  (DependentAux.dependent_good hTR hD hO i hi).regular V mk π

/-- The dependent part is equivariant under a renaming of the labels. -/
theorem dependent_relabel (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) {V V' : Type} [Finite V] [Finite V'] (e : V' ≃ V) (mk : V → Bool) (π : Setoid V) :
    dependent ε T Γ L O g c i V' (fun k => mk (e k)) (π.comap e) =
      Charge.relabel e.symm (dependent ε T Γ L O g c i V mk π) :=
  (DependentAux.dependent_good hTR hD hO i hi).relabel V V' e mk π

/-- The dependent part is the product over the components. -/
theorem dependent_glue (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) :
    dependent ε T Γ L O g c i V mk π =
      Charge.glue π fun q => dependent ε T Γ L O g c i (ClassOf π q) (fun l => mk l) ⊤ :=
  DependentAux.part_glue (DependentAux.dependent_good hTR hD hO i hi) V mk π

end Dependent

end HardSphereFluctuations.Proofs.Kinetic
