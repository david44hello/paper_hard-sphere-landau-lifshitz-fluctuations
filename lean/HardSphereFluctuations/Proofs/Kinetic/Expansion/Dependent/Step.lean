-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Dependent.Families

@[expose] public section

/-!
# The dependent part is a multiplicative family

One slab maps the unit to the unit. With `stepCharge_good` this gives the induction on the slabs.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.DependentAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {m : ℕ}

theorem subsingleton_layer (W : Type) [IsEmpty W] : Subsingleton (Layer W) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨π, f⟩ := x
  obtain ⟨π', f'⟩ := y
  obtain rfl : π = π' := Setoid.ext fun a => isEmptyElim a
  have : IsEmpty (Quotient π) := ⟨fun q => q.inductionOn fun l => isEmptyElim l⟩
  rw [Subsingleton.elim f f']

theorem not_isRooted {V : Type} [IsEmpty V] {j : ℕ} (hj : j ≠ 0) (y : Layer (V ⊕ Fin j)) : ¬ y.IsRooted := fun h => by
  obtain ⟨a, -⟩ := h (Quotient.mk y.1 (.inr ⟨0, Nat.pos_of_ne_zero hj⟩))
  exact isEmptyElim a

theorem sum_eq_of_subsingleton {ι β : Type} [MeasurableSpace β] [Subsingleton ι] (μ : ι → Measure β) (x : ι) :
    Measure.sum μ = μ x := by
  ext s hs
  rw [Measure.sum_apply _ hs, tsum_eq_single x fun y hy => absurd (Subsingleton.elim y x) hy]

/-- One slab maps the unit to the unit. -/
theorem step_unit (Q : Slab) (O : Observation m) (i : ℕ) {ν : TypedFamily m}
    (hν : ∀ (W : Type) [Finite W] [IsEmpty W] (mk : W → Bool) (π : Setoid W) (I : Set W), ν W mk π I = unit W)
    (V : Type) [Finite V] [IsEmpty V] (mk : V → Bool) (π' : Setoid V) (I' : Set V) :
    stepCharge Q O i ν V mk π' I' = unit V := by
  unfold stepCharge
  rw [Finset.sum_eq_single 0]
  · have := subsingleton_layer (V ⊕ Fin 0)
    have hS : Subsingleton (Setoid (V ⊕ Fin 0)) := ⟨fun a b => Setoid.ext fun l => isEmptyElim l⟩
    let y : Layer (V ⊕ Fin 0) := ⟨⊥, fun _ => ⊥⟩
    have hQ : IsEmpty (Quotient y.1) := ⟨fun q => q.inductionOn fun l => isEmptyElim l⟩
    rw [sum_eq_of_subsingleton _ ((⊥ : Setoid (V ⊕ Fin 0)), (∅ : Set (V ⊕ Fin 0)), y), ite_eq_left, hν, push_unit]
    · simp
    · intro X
      have h : Q.layerWeight y (fun l => (X l).1) = 1 := finprod_of_isEmpty _
      rw [h, Int.cast_one]
    · exact ⟨fun b => hQ.elim b, Setoid.ext fun l => isEmptyElim l, Set.ext fun l => isEmptyElim l⟩
  · intro j _ hj
    have h : ∀ y : Layer (V ⊕ Fin j), ¬ y.IsRooted := not_isRooted hj
    simp only [h, false_and, ite_false]
    rw [Measure.sum_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

variable {ε T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L : ℕ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}

theorem one_le_sizeCap (hD : IsExpansionData ε T f₀ Γ L g c) (i : ℕ) : 1 ≤ sizeCap ε L i :=
  Nat.one_le_pow _ _ (by have := hD.log_large; omega)

theorem step_good (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) {ν : Family m} (hν : IsGoodPart ν) :
    IsGoodPart fun V _ mk π => stepCharge (slabOf ε T Γ L i) O i (typedCharge (g i) ν) V mk π ∅ := by
  have hg := hD.integrable_factor i hi
  have hgm := hD.independent.1 i hi
  have hL : (0 : ℝ) < L := by exact_mod_cast hD.slabs_pos
  have h := stepCharge_good hTR (Q := slabOf ε T Γ L i) hD.eps_pos (div_pos hD.time_pos hL)
    (one_le_sizeCap hD (i + 1)) hO.start_le i (typed_good hg hgm hν)
  refine ⟨fun V _ mk π => h.finite V mk π ∅, fun V _ mk π => h.regular V mk π ∅,
    fun V V' _ _ e mk π => h.relabel V V' e mk π ∅, fun V₁ V₂ _ _ mk₁ mk₂ π₁ π₂ => ?_, fun V _ _ mk π =>
      step_unit _ O i (fun W _ _ mk π I => typed_unit hgm hν mk π I) V mk π ∅⟩
  have h2 := h.join V₁ V₂ mk₁ mk₂ π₁ π₂ ∅ ∅
  rwa [image_empty, image_empty, union_empty] at h2

/-- **The dependent part is a multiplicative family at every interface.** -/
theorem dependent_good (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) : ∀ i ≤ L, IsGoodPart (dependent ε T Γ L O g c i)
  | 0, hi => initialCharge_good (hD.integrable_factor 0 hi) (hD.independent.1 0 hi) hD.integrable_cumulant
      hD.cumulant.measurable hD.cumulant.symmetric
  | i + 1, hi => step_good hTR hD hO (Nat.le_of_succ_le hi) (dependent_good hTR hD hO i (Nat.le_of_succ_le hi))

end HardSphereFluctuations.Proofs.Kinetic.DependentAux
