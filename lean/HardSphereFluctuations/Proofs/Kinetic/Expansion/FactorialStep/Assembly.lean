-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabTests
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.FactorialStep.Pointwise
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.FactorialStep.Series

@[expose] public section

/-!
# The step for one number of particles

Almost every configuration of `N` particles at an interface is good, so the summed one-slab identity can be integrated.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Almost all configurations are good -/

theorem ae_isGoodState (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ)
    (hM : 2 ≤ Q.M) (hΛ : 1 ≤ Q.Λ) {m : ℕ} {O : Observation m} (hO : O.start ≤ O.stop) (i : ℕ) {V : Type} [Finite V]
    (mk : V → Bool) {φ : (V → Marked m) → ℝ} (hφ : ∀ X, |φ X| ≤ 1) {ρ : RecordRule (Marked m)} (hρ : IsRegularRecord ρ)
    (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (N : ℕ) : ∀ᵐ z ∂(ensemblePart ε f₀ N), IsGoodState Q O i mk φ (ρ N z) := by
  have h1 : ∀ᵐ z ∂(ensemblePart ε f₀ N), ∀ (e : V ↪ Fin N) (J : Set ↥(range e)ᶜ),
      IsTypical Q fun l => (reachedState (ρ N z) e J l).1 :=
    ae_all_iff.2 fun e => ae_all_iff.2 fun J => by
      have hinj : Function.Injective fun l : V ⊕ J => place e (Sum.map id Subtype.val l) :=
        (place_bijective e).1.comp (Function.injective_id.sumMap Subtype.val_injective)
      exact ae_state hρ hinj (p := fun x => IsTypical Q x) (ae_isTypical hTR hε hτ hΛ)
  have h2 : ∀ᵐ z ∂(ensemblePart ε f₀ N), ∀ e : V ↪ Fin N,
      |φ (dropRecords mk fun a => evolve Q O i (fun l => ρ N z (place e l)) (.inl a)) -
          ∑ᶠ J : Set ↥(range e)ᶜ, markedKernel Q O i V J mk φ (reachedState (ρ N z) e J)| ≤
        ∑ᶠ J : Set ↥(range e)ᶜ, Q.stoppedKernel V J (fun _ => 1) fun l => (reachedState (ρ N z) e J l).1 :=
    ae_all_iff.2 fun e => by
      filter_upwards [ae_state hρ (place_bijective e).1 (slab_identity hTR hAP hε hτ hM hO i mk hφ)] with z hz
      exact hz fun l => (ρ N z (place e l)).2
  filter_upwards [h1, h2] with z h1 h2
  exact ⟨h1, h2⟩

/-! ### The step for one number of particles -/

theorem abs_integral_sub_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {A B C : α → ℝ} (hA : Integrable A ν)
    (hB : Integrable B ν) (hC : Integrable C ν) (h : ∀ᵐ z ∂ν, |A z - B z| ≤ C z) :
    |∫ z, A z ∂ν - ∫ z, B z ∂ν| ≤ ∫ z, C z ∂ν := by
  rw [← integral_sub hA hB, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hC (h.mono fun z hz => ?_)
  rwa [Real.norm_eq_abs]

section OneNumber

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ} {ε : ℝ} {m : ℕ} {ρ : RecordRule (Marked m)}

/-- The sum over the places of the labels of the integrals of a test function. -/
noncomputable def placeIntegral (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (ρ : RecordRule (Marked m)) (N : ℕ) (V : Type) [Fintype V]
    (ψ : (V → Marked m) → ℝ) : ℝ :=
  ∑ e : V ↪ Fin N, ∫ z, ψ (fun l => ρ N z (e l)) ∂(ensemblePart ε f₀ N)

theorem integrable_places (hf : IsRegularBoltzmannFlow β T f₀ f) (hε : 0 < ε) (hρ : IsRegularRecord ρ) {V : Type}
    [Fintype V] {ψ : (V → Marked m) → ℝ} (hψ : IsTest ψ) (N : ℕ) :
    Integrable (fun z => ∑ e : V ↪ Fin N, ψ fun l => ρ N z (e l)) (ensemblePart ε f₀ N) :=
  integrable_finsetSum _ fun e _ => test_integrable hf hε hρ hψ e.injective

theorem placeIntegral_eq (hf : IsRegularBoltzmannFlow β T f₀ f) (hε : 0 < ε) (hρ : IsRegularRecord ρ) {V : Type}
    [Fintype V] {ψ : (V → Marked m) → ℝ} (hψ : IsTest ψ) (N : ℕ) :
    placeIntegral ε f₀ ρ N V ψ = ∫ z, ∑ e : V ↪ Fin N, ψ (fun l => ρ N z (e l)) ∂(ensemblePart ε f₀ N) :=
  (integral_finsetSum _ fun e _ => test_integrable hf hε hρ hψ e.injective).symm

theorem weighted_places (hf : IsRegularBoltzmannFlow β T f₀ f) (hε : 0 < ε) (hρ : IsRegularRecord ρ) {V : Type}
    [Fintype V] {ψ : ∀ j : ℕ, (V ⊕ Fin j → Marked m) → ℝ} (hψ : ∀ j, IsTest (ψ j)) (s : Finset ℕ) (N : ℕ) :
    Integrable (fun z => ∑ j ∈ s, 1 / (j.factorial : ℝ) * ∑ e : V ⊕ Fin j ↪ Fin N, ψ j fun l => ρ N z (e l))
        (ensemblePart ε f₀ N) ∧
      ∑ j ∈ s, 1 / (j.factorial : ℝ) * placeIntegral ε f₀ ρ N (V ⊕ Fin j) (ψ j) =
        ∫ z, ∑ j ∈ s, 1 / (j.factorial : ℝ) * ∑ e : V ⊕ Fin j ↪ Fin N, ψ j (fun l => ρ N z (e l))
          ∂(ensemblePart ε f₀ N) := by
  have hint := fun j (_ : j ∈ s) => (integrable_places hf hε hρ (hψ j) N).const_mul (1 / (j.factorial : ℝ))
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, placeIntegral_eq hf hε hρ (hψ j)]

theorem step_places (hf : IsRegularBoltzmannFlow β T f₀ f) (hε : 0 < ε) {ρ' : RecordRule (Marked m)}
    (hρ : IsRegularRecord ρ) (hρ' : IsRegularRecord ρ') {V : Type} [Fintype V] {ψ : (V → Marked m) → ℝ}
    {K E : ∀ j : ℕ, (V ⊕ Fin j → Marked m) → ℝ} (hψ : IsTest ψ) (hK : ∀ j, IsTest (K j)) (hE : ∀ j, IsTest (E j))
    (s : Finset ℕ) (N : ℕ)
    (h : ∀ᵐ z ∂(ensemblePart ε f₀ N), |∑ e : V ↪ Fin N, ψ (fun l => ρ' N z (e l)) -
        ∑ j ∈ s, 1 / (j.factorial : ℝ) * ∑ e : V ⊕ Fin j ↪ Fin N, K j fun l => ρ N z (e l)| ≤
      ∑ j ∈ s, 1 / (j.factorial : ℝ) * ∑ e : V ⊕ Fin j ↪ Fin N, E j fun l => ρ N z (e l)) :
    |placeIntegral ε f₀ ρ' N V ψ - ∑ j ∈ s, 1 / (j.factorial : ℝ) * placeIntegral ε f₀ ρ N (V ⊕ Fin j) (K j)| ≤
      ∑ j ∈ s, 1 / (j.factorial : ℝ) * placeIntegral ε f₀ ρ N (V ⊕ Fin j) (E j) := by
  obtain ⟨hK1, hK2⟩ := weighted_places hf hε hρ hK s N
  obtain ⟨hE1, hE2⟩ := weighted_places hf hε hρ hE s N
  rw [placeIntegral_eq hf hε hρ' hψ, hK2, hE2]
  exact abs_integral_sub_le (integrable_places hf hε hρ' hψ N) hK1 hE1 h

end OneNumber

/-! ### The parameters of the slabs -/

theorem four_le_sizeCap {ε : ℝ} (hlog : 2 ≤ ⌈|Real.log ε|⌉₊) (L i : ℕ) : 4 ≤ sizeCap ε L i := by
  unfold sizeCap
  have h1 : 1 ≤ 900 ^ (L - i) := Nat.one_le_pow _ _ (by norm_num)
  calc 4 = 2 ^ 2 := rfl
    _ ≤ 2 ^ (30 * 900 ^ (L - i)) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hlog _

theorem stateRecord_isRegular (hTR : TruncatedFlowRegular) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {Γ L : ℕ} (hL : 0 < L)
    {m : ℕ} {O : Observation m} (hO : O.start ≤ O.stop) (i : ℕ) : IsRegularRecord (stateRecord ε T Γ L O i) :=
  ⟨fun N => (stateRecord_regular hTR hε hT hL hO i N).1, fun N => (stateRecord_regular hTR hε hT hL hO i N).2⟩

/-- Division by the power of the activity that belongs to the roots. -/
theorem abs_le_of_scaled {μ A : ℝ} (hμ : 0 < μ) {s : ℕ} {J : Finset ℕ} {k e : ℕ → ℝ}
    (h : |μ ^ s * A - ∑ j ∈ J, 1 / (j.factorial : ℝ) * (μ ^ (s + j) * k j)| ≤
      ∑ j ∈ J, 1 / (j.factorial : ℝ) * (μ ^ (s + j) * e j)) :
    |A - ∑ j ∈ J, μ ^ j / j.factorial * k j| ≤ ∑ j ∈ J, μ ^ j / j.factorial * e j := by
  have hs : 0 < μ ^ s := pow_pos hμ s
  have hsum : ∀ g : ℕ → ℝ, ∑ j ∈ J, 1 / (j.factorial : ℝ) * (μ ^ (s + j) * g j) =
      μ ^ s * ∑ j ∈ J, μ ^ j / j.factorial * g j := fun g => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  rw [hsum, hsum, ← mul_sub, abs_mul, abs_of_pos hs] at h
  exact le_of_mul_le_mul_left h hs

end HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux
