-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Ensemble
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabIdentity
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabTests
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.FactorialStep.Assembly

@[expose] public section

/-!
# The one-slab identity for the factorial measures

[O, Lemma 4.3, (4.12)] for the actual hierarchy with records. The remainder is bounded by the unmarked stopped kernel.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter
open FactorialStepAux

/-- `F_{i+1} = ℒ_{i+1} F_i + R_{i+1}` with `|R_{i+1}| ≤ ℰ_{i+1} F_i`, for the marked factorial measures. -/
theorem actual_step {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ} (hf : IsRegularBoltzmannFlow β T f₀ f)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) {ε : ℝ} (hε : 0 < ε) (hlog : 2 ≤ ⌈|Real.log ε|⌉₊)
    {Γ L : ℕ} {m : ℕ} {O : Observation m} (hO : O.IsIn T) {i : ℕ} (hi : i < L) {V : Type} [Finite V] (mk : V → Bool)
    {φ : (V → Marked m) → ℝ} (hφ : IsTest φ) (h1 : ∀ X, |φ X| ≤ 1) :
    |actual ε T f₀ Γ L O (i + 1) V mk φ -
        ∑ j ∈ Finset.range ((slabOf ε T Γ L i).freshBound (Nat.card V) + 1), activity ε ^ j / j.factorial *
          actual ε T f₀ Γ L O i (V ⊕ Fin j) (freshMark mk) (markedKernel (slabOf ε T Γ L i) O i V (Fin j) mk φ)| ≤
      ∑ j ∈ Finset.range ((slabOf ε T Γ L i).freshBound (Nat.card V) + 1), activity ε ^ j / j.factorial *
        actual ε T f₀ Γ L O i (V ⊕ Fin j) (freshMark mk)
          fun X => (slabOf ε T Γ L i).stoppedKernel V (Fin j) (fun _ => 1) fun l => (X l).1 := by
  have := Fintype.ofFinite V
  have hL : 0 < L := (Nat.zero_le i).trans_lt hi
  have hcap := four_le_sizeCap hlog L (i + 1)
  let Q := slabOf ε T Γ L i
  have hQε : 0 < Q.ε := hε
  have hQτ : 0 < Q.τ := div_pos hf.time_pos (Nat.cast_pos.2 hL)
  have hQM : 2 ≤ Q.M := (Nat.le_div_iff_mul_le two_pos).2 hcap
  have hQΛ : 1 ≤ Q.Λ := le_trans (by norm_num) hcap
  have hρ := stateRecord_isRegular (Γ := Γ) hTR hε hf.time_pos hL hO.start_le i
  have hρ' := stateRecord_isRegular (Γ := Γ) hTR hε hf.time_pos hL hO.start_le (i + 1)
  let K : ∀ j : ℕ, (V ⊕ Fin j → Marked m) → ℝ := fun j Y =>
    markedKernel Q O i V (Fin j) mk φ (dropRecords (freshMark mk) Y)
  let E : ∀ j : ℕ, (V ⊕ Fin j → Marked m) → ℝ := fun j Y =>
    Q.stoppedKernel V (Fin j) (fun _ => 1) fun l => (dropRecords (freshMark mk) Y l).1
  have hKt : ∀ j, IsTest (K j) := fun j =>
    isTest_drop (freshMark mk) (isTest_markedKernel hTR hQε hQτ hO.start_le i mk hφ)
  have hEt : ∀ j, IsTest (E j) := fun j => isTest_drop (freshMark mk)
    (φ := fun X : V ⊕ Fin j → Marked m => Q.stoppedKernel V (Fin j) (fun _ => 1) fun l => (X l).1)
    (isTest_stoppedKernel hTR hQε hQτ measurable_const ⟨1, fun _ => by simp⟩)
  have hψt := isTest_drop mk hφ
  have hN : ∀ N, |placeIntegral ε f₀ (stateRecord ε T Γ L O (i + 1)) N V (fun Y => φ (dropRecords mk Y)) -
      ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1), 1 / (j.factorial : ℝ) *
        placeIntegral ε f₀ (stateRecord ε T Γ L O i) N (V ⊕ Fin j) (K j)| ≤
      ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1), 1 / (j.factorial : ℝ) *
        placeIntegral ε f₀ (stateRecord ε T Γ L O i) N (V ⊕ Fin j) (E j) := fun N => by
    refine step_places hf hε hρ hρ' hψt hKt hEt _ N ?_
    filter_upwards [ae_isGoodState hTR hAP hQε hQτ hQM hQΛ hO.start_le i mk h1 hρ ε f₀ N] with z hz
    simp only [K, E, markedKernel_drop, drop_fst]
    exact pointwise_step hQε hQτ O i mk φ hz
  have hcard : ∀ j : ℕ, Nat.card (V ⊕ Fin j) = Nat.card V + j := fun j => by rw [Nat.card_sum, Nat.card_fin]
  have hK := hasSum_sum (s := Finset.range (Q.freshBound (Nat.card V) + 1)) fun j _ =>
    (hasSum_factorial hf hε hρ (hKt j)).mul_left (1 / (j.factorial : ℝ))
  have hE := hasSum_sum (s := Finset.range (Q.freshBound (Nat.card V) + 1)) fun j _ =>
    (hasSum_factorial hf hε hρ (hEt j)).mul_left (1 / (j.factorial : ℝ))
  have hfinal := ((hasSum_factorial hf hε hρ' hψt).sub hK).norm_le_of_bounded hE hN
  refine abs_le_of_scaled (EnsembleAux.activity_pos hε) (s := Nat.card V) ?_
  simp only [← hcard]
  exact hfinal

end HardSphereFluctuations.Proofs.Kinetic
