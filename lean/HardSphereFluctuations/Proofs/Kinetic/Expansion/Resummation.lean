-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Dependent
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Resummation.Next

@[expose] public section

/-!
# Resummation of the independent factors

[O, Lemma 4.6, (4.18)]: the retained hierarchy with records is the sum of its typed parts. In one step a free root with
all its fresh labels gives the independent factor `g_{i+1}` by (4.15). A label with a record is never free.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter
open scoped ResummationAux

variable {m : ℕ} {ε T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L : ℕ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}

/-- **[O, (4.18)] with records.** -/
theorem markedRetained_eq_typed (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (V : Type) [Finite V] (mk : V → Bool) {φ : (V → Marked m) → ℝ} (hφ : IsTest φ) :
    markedRetained ε T f₀ Γ L O i V mk φ =
      ∑ᶠ p : Setoid V × Set V, (typedCharge (g i) (dependent ε T Γ L O g c i) V mk p.1 p.2).pair φ := by
  rw [ResummationAux.retained_eq_sum hTR hD hO hi V mk hφ, finsum_eq_sum_of_fintype]

/-- If all labels carry records, no label is independent, and the retained hierarchy is the sum over the partitions of
the products of its connected parts: [O, (4.20)] for the designated labels. -/
theorem markedRetained_top (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (V : Type) [Finite V] {φ : (V → Marked m) → ℝ} (hφ : IsTest φ) :
    markedRetained ε T f₀ Γ L O i V (fun _ => true) φ =
      ∑ᶠ π : Setoid V, (Charge.glue π fun q => dependent ε T Γ L O g c i (ClassOf π q) (fun _ => true) ⊤).pair φ := by
  rw [ResummationAux.retained_eq_sum hTR hD hO hi V _ hφ, Fintype.sum_prod_type, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fintype.sum_eq_single ∅ fun I hI => ?_, ResummationAux.pair_typed_dependent_test hTR hD hO hi V _ π hφ]
  · exact congrArg (fun ν => Charge.pair ν φ) (dependent_glue hTR hD hO hi V _ π)
  · obtain ⟨l, hl⟩ := nonempty_iff_ne_empty.2 hI
    rw [ResummationAux.typed_zero O i V _ π I fun h => Bool.noConfusion (h l hl).1, ResummationAux.pair_zero]

end HardSphereFluctuations.Proofs.Kinetic
