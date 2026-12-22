-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Resummation.Base

@[expose] public section

/-!
# The typed parts after one slab

The dependent part without labels is the point mass one. So the output of one slab for one free root is the integral
against the product of the independent factors, and (4.15) gives the next factor. By `pair_unique` the output of one slab
and the next typed family agree for all labels.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ResummationAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {m : ℕ} {ε T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L : ℕ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}

lemma slab_length_pos (hD : IsExpansionData ε T f₀ Γ L g c) (i : ℕ) : 0 < (slabOf ε T Γ L i).τ :=
  div_pos hD.time_pos (Nat.cast_pos.2 hD.slabs_pos)

lemma slab_cap_pos (hD : IsExpansionData ε T f₀ Γ L g c) (i : ℕ) : 1 ≤ (slabOf ε T Γ L i).Λ :=
  Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by have := hD.log_large; omega))

lemma typed_zero (O : Observation m) (i : ℕ) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V)
    (hI : ¬ Admissible mk π I) : typedCharge (g i) (dependent ε T Γ L O g c i) V mk π I = 0 :=
  typedCharge_zero _ _ V mk π I hI

/-- Without independent labels the typed part is the dependent part. -/
lemma pair_typed_dependent (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V)
    {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (typedCharge (g i) (dependent ε T Γ L O g c i) V mk π ∅).pair φ = (dependent ε T Γ L O g c i V mk π).pair φ :=
  pair_typed_none (hD.independent.1 i hi) (hD.integrable_factor i hi) (dependent_finite hTR hD hO hi _ _ _)
    (dependent_relabel hTR hD hO hi (Equiv.subtypeUnivEquiv fun l : V => notMem_empty l) mk π) hφ hb

/-- The same for a test function that is measurable up to null sets. -/
lemma pair_typed_dependent_test (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V)
    {φ : (V → Marked m) → ℝ} (hφ : IsTest φ) :
    (typedCharge (g i) (dependent ε T Γ L O g c i) V mk π ∅).pair φ = (dependent ε T Γ L O g c i V mk π).pair φ := by
  obtain ⟨φ', hφ', hb', hae⟩ := exists_measurable hφ
  rw [pair_congr (IsRegular.ae_eq ((typedCharge_good hTR hD hO hi).regular V mk π ∅) hae),
    pair_congr (IsRegular.ae_eq (dependent_regular hTR hD hO hi V mk π) hae)]
  exact pair_typed_dependent hTR hD hO hi V mk π hφ' hb'

/-! ### No labels -/

section Empty

variable {V : Type} [Finite V] [IsEmpty V]

omit [Finite V] in
lemma subsingleton_layer (y y' : Layer V) : y = y' := by
  obtain ⟨π, z⟩ := y
  obtain ⟨π', z'⟩ := y'
  obtain rfl : π = π' := Setoid.ext fun a => isEmptyElim a
  congr 1
  funext b
  induction b using Quotient.inductionOn with
  | h a => exact isEmptyElim a

omit [Finite V] in
lemma subsingleton_types (x x' : Setoid V × Set V × Layer V) : x = x' :=
  Prod.ext (Setoid.ext fun a => isEmptyElim a) (Prod.ext (Subsingleton.elim _ _) (subsingleton_layer _ _))

/-- One slab maps the point mass one without labels to itself. -/
lemma pair_stepCharge_empty {Q : Slab} (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) {ν : TypedFamily m} (hν : IsGoodFamily ν)
    (hone : ∀ (W : Type) [Finite W] [IsEmpty W] (mk : W → Bool) (π : Setoid W) (ψ : (W → Marked m) → ℝ),
      (ν W mk π ∅).pair ψ = ψ fun l => isEmptyElim l)
    (mk : V → Bool) (π : Setoid V) (φ : (V → Marked m) → ℝ) :
    (stepCharge Q O i ν V mk π ∅).pair φ = φ fun l => isEmptyElim l := by
  classical
  have hφ : Measurable φ := Subsingleton.measurable
  have hb : ∃ C, ∀ X, |φ X| ≤ C := ⟨|φ fun l => isEmptyElim l|, fun X => by
    rw [Subsingleton.elim X fun l => isEmptyElim l]⟩
  rw [pair_stepCharge hν O i mk π ∅ hφ hb, Finset.sum_eq_single 0]
  · let x₀ : Setoid (V ⊕ Fin 0) × Set (V ⊕ Fin 0) × Layer (V ⊕ Fin 0) := (⊥, ∅, ⟨⊥, fun _ => ⊥⟩)
    have hr : x₀.2.2.IsRooted := fun b => by
      induction b using Quotient.inductionOn with
      | h a => exact isEmptyElim a
    have ht : outputType x₀ = (π, ∅) := Prod.ext (Setoid.ext fun a => isEmptyElim a) (Subsingleton.elim _ _)
    have hw : ∀ X : V ⊕ Fin 0 → Marked m, layerFactor Q x₀.2.2 X = 1 := fun X => by
      have : IsEmpty (Quotient x₀.2.2.1) := ⟨fun b => by
        induction b using Quotient.inductionOn with
        | h a => exact isEmptyElim a⟩
      unfold layerFactor Slab.layerWeight
      rw [finprod_of_isEmpty, Int.cast_one]
    have hreg : IsRegular (ν (V ⊕ Fin 0) (freshMark mk) x₀.1 x₀.2.1) := hν.regular _ _ _ _
    rw [Fintype.sum_eq_single x₀ fun x hx => absurd (subsingleton_types x x₀) hx, ite_eq_left ⟨hr, ht⟩]
    unfold layerCharge
    rw [pair_push (layerFactor_aemeasurable hTR hε hτ _ hreg) (rootMap_aemeasurable hTR hε hτ hO i mk _ hreg) hφ,
      hone, hw, Subsingleton.elim (rootMap Q O i mk x₀.2.2 _) fun l => isEmptyElim l]
    simp
  · intro j _ hj
    rw [Finset.sum_eq_zero, mul_zero]
    intro x _
    refine ite_eq_right fun h => ?_
    obtain ⟨a, -⟩ := h.1 (Quotient.mk _ (.inr ⟨0, Nat.pos_of_ne_zero hj⟩))
    exact isEmptyElim a
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

/-- **The dependent part without labels is the point mass one.** -/
lemma pair_dependent_empty (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (V : Type) [Finite V] [IsEmpty V] (mk : V → Bool) (π : Setoid V)
    (φ : (V → Marked m) → ℝ) : (dependent ε T Γ L O g c i V mk π).pair φ = φ fun l => isEmptyElim l := by
  induction i generalizing V with
  | zero =>
    have hq : IsEmpty (Quotient π) := ⟨fun b => by
      induction b using Quotient.inductionOn with
      | h a => exact isEmptyElim a⟩
    refine (pair_initialCharge (hD.independent.1 0 hi) hD.cumulant.measurable (fun ⟨l, _⟩ => isEmptyElim l)
      Subsingleton.measurable).trans ?_
    rw [integral_phaseVolume_empty]
    unfold blockDensity
    rw [finprod_of_isEmpty, one_mul, Subsingleton.elim (startState mk _) fun l => isEmptyElim l]
  | succ i ih =>
    have hi' : i ≤ L := (Nat.le_succ i).trans hi
    refine pair_stepCharge_empty hTR (Q := slabOf ε T Γ L i) hD.eps_pos (slab_length_pos hD i) hO.start_le i
      (typedCharge_good hTR hD hO hi') (fun W _ _ mk π ψ => ?_) mk π φ
    rw [pair_typed_dependent hTR hD hO hi' W mk π Subsingleton.measurable ⟨|ψ fun l => isEmptyElim l|, fun X => by
      rw [Subsingleton.elim X fun l => isEmptyElim l]⟩]
    exact ih hi' W mk π ψ

end Empty

/-! ### One free root -/

/-- The integral against the product of the independent factors. -/
lemma pair_typed_factors (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (V : Type) [Finite V] {mk : V → Bool} (hmk : ∀ l, mk l = false)
    {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (typedCharge (g i) (dependent ε T Γ L O g c i) V mk ⊥ univ).pair φ =
      ∫ z : V → Phase, (∏ᶠ l, g i (z l)) * φ (fun l => (z l, 0)) ∂(phaseVolume V) := by
  have he : IsEmpty {l : V // l ∉ (univ : Set V)} := ⟨fun l => l.2 (mem_univ _)⟩
  refine pair_typed_all (hD.independent.1 i hi) (hD.integrable_factor i hi) hmk (dependent_finite hTR hD hO hi _ _ _)
    (fun ψ => ?_) hφ hb
  rw [pair_dependent_empty hTR hD hO hi]
  exact congrArg ψ (Subsingleton.elim _ _)

/-- The kernel of one root without a flag. -/
lemma markedKernel_free (Q : Slab) (O : Observation m) (i j : ℕ) (φ : (Unit → Marked m) → ℝ)
    (z : Unit ⊕ Fin j → Phase) : markedKernel Q O i Unit (Fin j) (fun _ => false) φ (fun l => (z l, 0)) =
      Q.kernel Unit (Fin j) (fun y => φ fun _ => (y (), 0)) z := rfl

/-- The typed part with only independent labels, for the kernel of a test function. -/
lemma pair_factors_kernel (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (j : ℕ) {φ : (Unit → Marked m) → ℝ} (hφ : Measurable φ)
    (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (typedCharge (g i) (dependent ε T Γ L O g c i) (Unit ⊕ Fin j) (freshMark fun _ => false) ⊥ univ).pair
        (markedKernel (slabOf ε T Γ L i) O i Unit (Fin j) (fun _ => false) φ) =
      ∫ z : Unit ⊕ Fin j → Phase, (∏ l, g i (z l)) *
        (slabOf ε T Γ L i).kernel Unit (Fin j) (fun y => φ fun _ => (y (), 0)) z := by
  have hmk : ∀ l : Unit ⊕ Fin j, freshMark (fun _ => false) l = false := fun l => by cases l <;> rfl
  obtain ⟨φ', hφ', hb', hae⟩ := exists_measurable (isTest_markedKernel (J := Fin j) hTR (Q := slabOf ε T Γ L i)
    hD.eps_pos (slab_length_pos hD i) hO.start_le i (fun _ => false) (isTest_of_measurable hφ hb))
  have hreg : IsRegular (typedCharge (g i) (dependent ε T Γ L O g c i) (Unit ⊕ Fin j) (freshMark fun _ => false) ⊥ univ) :=
    (typedCharge_good hTR hD hO hi).regular _ _ _ _
  rw [pair_congr (hreg.ae_eq hae), pair_typed_factors hTR hD hO hi _ hmk hφ' hb', ← phaseVolume_eq]
  refine integral_congr_ae ?_
  filter_upwards [hae] with z hz
  rw [finprod_eq_prod_of_fintype, ← hz fun _ => 0, markedKernel_free]

/-- **(4.15) for one free root.** -/
lemma pair_step_free (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i < L) {φ : (Unit → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (stepCharge (slabOf ε T Γ L i) O i (typedCharge (g i) (dependent ε T Γ L O g c i)) Unit (fun _ => false) ⊥ univ).pair
        φ = (typedCharge (g (i + 1)) (dependent ε T Γ L O g c (i + 1)) Unit (fun _ => false) ⊥ univ).pair φ := by
  obtain ⟨C, hC⟩ := hb
  have hφ₀ : Measurable fun z : Phase => φ fun _ => (z, 0) := hφ.comp (by fun_prop)
  have h415 := hD.independent.2.2 i hi (fun z => φ fun _ => (z, 0)) hφ₀ ⟨C, fun z => hC _⟩
  rw [pair_stepCharge_free hTR (Q := slabOf ε T Γ L i) hD.eps_pos (slab_length_pos hD i) hO.start_le i
    (typedCharge_good hTR hD hO hi.le) (typed_zero O i) hφ ⟨C, hC⟩,
    pair_typed_factors hTR hD hO hi _ (fun _ => rfl) hφ ⟨C, hC⟩, integral_phaseVolume_unit]
  simp only [finprod_unique]
  rw [h415]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pair_factors_kernel hTR hD hO hi.le j hφ ⟨C, hC⟩]
  rfl

/-- **One slab maps the typed family at the interface `i` to the typed family at the interface `i + 1`.** -/
theorem pair_step (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i < L) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V)
    {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (stepCharge (slabOf ε T Γ L i) O i (typedCharge (g i) (dependent ε T Γ L O g c i)) V mk π I).pair φ =
      (typedCharge (g (i + 1)) (dependent ε T Γ L O g c (i + 1)) V mk π I).pair φ :=
  pair_unique
    (stepCharge_good hTR (Q := slabOf ε T Γ L i) hD.eps_pos (slab_length_pos hD i) (slab_cap_pos hD i) hO.start_le i
      (typedCharge_good hTR hD hO hi.le))
    (typedCharge_good hTR hD hO hi) (fun _ _ mk π I hI => stepCharge_zero O i (typed_zero O i) mk π I hI)
    (typed_zero O (i + 1)) (fun _ hφ hb => pair_step_free hTR hD hO hi hφ hb)
    (fun V _ mk π _ hφ hb => (pair_typed_dependent hTR hD hO hi V mk π hφ hb).symm) V mk π I hφ hb

/-- The retained hierarchy of a test function as the sum over the typed parts. -/
theorem retained_eq_sum (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (V : Type) [Finite V] (mk : V → Bool) {φ : (V → Marked m) → ℝ} (hφ : IsTest φ) :
    markedRetained ε T f₀ Γ L O i V mk φ =
      ∑ p : Setoid V × Set V, (typedCharge (g i) (dependent ε T Γ L O g c i) V mk p.1 p.2).pair φ := by
  induction i generalizing V with
  | zero =>
    obtain ⟨φ', hφ', hb', hae⟩ := exists_measurable hφ
    have h1 : markedRetained ε T f₀ Γ L O 0 V mk φ = initialIntegral ε f₀ V fun z => φ (startState mk z) := rfl
    have h2 : ∀ᵐ z ∂(phaseVolume V), φ (startState mk z) = φ' (startState mk z) := by
      filter_upwards [hae] with z hz
      have h3 : (startState mk z : V → Marked m) = fun l => (z l, (startState mk z l).2) := by
        funext l
        refine Prod.ext ?_ rfl
        unfold startState dropRecords
        split_ifs <;> rfl
      rw [h3]
      exact hz _
    rw [h1, initialIntegral_congr h2, expansion_zero hTR hD hO V mk hφ' hb']
    refine Finset.sum_congr rfl fun p _ => (pair_congr ?_).symm
    exact IsRegular.ae_eq ((typedCharge_good hTR hD hO hi).regular V mk p.1 p.2) hae
  | succ i ih =>
    have hi' : i < L := hi
    have hε : 0 < (slabOf ε T Γ L i).ε := hD.eps_pos
    have hτ := slab_length_pos hD i
    have hgood := typedCharge_good hTR hD hO hi'.le
    obtain ⟨φ', hφ', hb', hae⟩ := exists_measurable hφ
    have h1 : ∀ p : Setoid V × Set V, (typedCharge (g (i + 1)) (dependent ε T Γ L O g c (i + 1)) V mk p.1 p.2).pair φ =
        (stepCharge (slabOf ε T Γ L i) O i (typedCharge (g i) (dependent ε T Γ L O g c i)) V mk p.1 p.2).pair φ' :=
      fun p => by
        rw [pair_step hTR hD hO hi' V mk p.1 p.2 hφ' hb']
        exact pair_congr (IsRegular.ae_eq ((typedCharge_good hTR hD hO hi).regular V mk p.1 p.2) hae)
    simp only [h1]
    rw [sum_pair_stepCharge hTR hε hτ hO.start_le i hgood mk hφ' hb']
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine (ih hi'.le (V ⊕ Fin j) (freshMark mk) (isTest_markedKernel hTR hε hτ hO.start_le i mk hφ)).trans ?_
    refine Finset.sum_congr rfl fun p _ => pair_congr ?_
    exact IsRegular.ae_eq (hgood.regular _ _ _ _) (ae_markedKernel hTR hε hτ O i mk hae)

end HardSphereFluctuations.Proofs.Kinetic.ResummationAux
