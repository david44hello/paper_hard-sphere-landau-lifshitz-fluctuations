-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Resummation.Slabs

@[expose] public section

/-!
# The sum over the types of the output of one slab

Every summand of `stepCharge` has exactly one type of the output. So the sum over these types removes the conditions and
gives the integral of the kernel. If the output is one free root, then all labels of the input are independent.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ResummationAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- The partitions, as a finite type. -/
noncomputable scoped instance fintypeSetoid (V : Type) [Finite V] : Fintype (Setoid V) := Fintype.ofFinite _

/-- The sets of labels, as a finite type. -/
noncomputable scoped instance (priority := high) fintypeSet (V : Type) [Finite V] : Fintype (Set V) := Fintype.ofFinite _

/-- The layers, as a finite type. -/
noncomputable scoped instance (priority := high) fintypeLayer (V : Type) [Finite V] : Fintype (Layer V) :=
  Fintype.ofFinite _

variable {V : Type} [Finite V] {m : ℕ} {Q : Slab}

/-- The type of the output that belongs to a type of the input and a layer. -/
def outputType {S J : Type} (x : Setoid (S ⊕ J) × Set (S ⊕ J) × Layer (S ⊕ J)) : Setoid S × Set S :=
  ((x.1 ⊔ x.2.2.1).comap Sum.inl, {a | IsFree x.2.1 (x.1 ⊔ x.2.2.1) a})

/-- The contribution of a type of the input and a layer. -/
noncomputable def layerCharge (Q : Slab) (O : Observation m) (i : ℕ) (ν : TypedFamily m) (mk : V → Bool) {J : Type}
    [Finite J] (x : Setoid (V ⊕ J) × Set (V ⊕ J) × Layer (V ⊕ J)) : Charge (V → Marked m) :=
  (ν (V ⊕ J) (freshMark mk) x.1 x.2.1).push (layerFactor Q x.2.2) (rootMap Q O i mk x.2.2)

lemma layerCharge_finite {ν : TypedFamily m} (hν : IsGoodFamily ν) (O : Observation m) (i : ℕ) (mk : V → Bool)
    {J : Type} [Finite J] (x : Setoid (V ⊕ J) × Set (V ⊕ J) × Layer (V ⊕ J)) :
    IsFiniteMeasure (layerCharge Q O i ν mk x) := by
  have := hν.finite (V ⊕ J) (freshMark mk) x.1 x.2.1
  exact push_finite (layerFactor_bounded _)

lemma layerCharge_zero {ν : TypedFamily m} (O : Observation m) (i : ℕ) (mk : V → Bool)
    {J : Type} [Finite J] (x : Setoid (V ⊕ J) × Set (V ⊕ J) × Layer (V ⊕ J))
    (h : ν (V ⊕ J) (freshMark mk) x.1 x.2.1 = 0) : layerCharge Q O i ν mk x = 0 := by
  unfold layerCharge Charge.push
  rw [h, withDensity_zero_left, Measure.map_zero]

open Classical in
lemma stepCharge_eq (O : Observation m) (i : ℕ) (ν : TypedFamily m) (mk : V → Bool) (π' : Setoid V) (I' : Set V) :
    stepCharge Q O i ν V mk π' I' = ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1),
      ENNReal.ofReal (activity Q.ε ^ j / j.factorial) •
        ∑ x : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j) × Layer (V ⊕ Fin j),
          if x.2.2.IsRooted ∧ outputType x = (π', I') then layerCharge Q O i ν mk x else 0 := by
  unfold stepCharge
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.sum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [outputType, Prod.mk.injEq]
  rfl

/-- A sum over the types removes the condition on the type. -/
lemma sum_types {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (R : α → Prop) [DecidablePred R] (F : α → β)
    (t : α → ℝ) : ∑ p : β, ∑ x : α, (if R x ∧ F x = p then t x else 0) = ∑ x : α, if R x then t x else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : R x
  · simp [h]
  · simp [h]

lemma activity_term_nonneg (ε : ℝ) (j : ℕ) : 0 ≤ activity ε ^ j / j.factorial := by
  unfold activity
  positivity

open Classical in
lemma pair_stepCharge {ν : TypedFamily m} (hν : IsGoodFamily ν) (O : Observation m) (i : ℕ) (mk : V → Bool)
    (π' : Setoid V) (I' : Set V) {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (stepCharge Q O i ν V mk π' I').pair φ = ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1),
      activity Q.ε ^ j / j.factorial * ∑ x : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j) × Layer (V ⊕ Fin j),
        if x.2.2.IsRooted ∧ outputType x = (π', I') then (layerCharge Q O i ν mk x).pair φ else 0 := by
  have hfin : ∀ (j : ℕ) (x : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j) × Layer (V ⊕ Fin j)),
      IsFiniteMeasure (if x.2.2.IsRooted ∧ outputType x = (π', I') then layerCharge Q O i ν mk x else 0) := fun j x => by
    split_ifs
    · exact layerCharge_finite hν O i mk x
    · infer_instance
  rw [stepCharge_eq, pair_finset_sum _ _ _ hφ hb]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pair_smul, ENNReal.toReal_ofReal (activity_term_nonneg _ _), pair_finset_sum _ _ (fun x _ => hfin j x) hφ hb]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rfl
    · exact pair_zero _
  · intro j _
    have := hfin j
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- **The sum over all types of the output is the integral of the kernel.** -/
lemma sum_pair_stepCharge (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) {ν : TypedFamily m} (hν : IsGoodFamily ν) (mk : V → Bool)
    {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    ∑ p : Setoid V × Set V, (stepCharge Q O i ν V mk p.1 p.2).pair φ =
      ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1), activity Q.ε ^ j / j.factorial *
        ∑ p : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j),
          (ν (V ⊕ Fin j) (freshMark mk) p.1 p.2).pair (markedKernel Q O i V (Fin j) mk φ) := by
  classical
  simp only [pair_stepCharge hν O i mk _ _ hφ hb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [Prod.mk.eta]
  rw [sum_types (fun x : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j) × Layer (V ⊕ Fin j) => x.2.2.IsRooted) outputType
    fun x => (layerCharge Q O i ν mk x).pair φ]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun I _ => ?_
  have := hν.finite (V ⊕ Fin j) (freshMark mk) π I
  rw [pair_markedKernel hTR hε hτ hO i mk (hν.regular _ _ _ _) hφ hb]
  rfl

/-! ### Free roots -/

lemma freshMark_inl {S J : Type} (mk : S → Bool) (a : S) : freshMark (J := J) mk (.inl a) = mk a := rfl

/-- The free roots of the output are alone and have no flag. -/
lemma admissible_output {S J : Type} {mk : S → Bool} {x : Setoid (S ⊕ J) × Set (S ⊕ J) × Layer (S ⊕ J)}
    (h : Admissible (freshMark mk) x.1 x.2.1) : Admissible mk (outputType x).1 (outputType x).2 := by
  intro a ha
  refine ⟨(h (.inl a) (ha _ (Setoid.refl' _ _)).1).1, fun k hk => ?_⟩
  exact (ha (.inl k) hk).2 k rfl

/-- The output vanishes if a label of `I'` has a flag or is not alone. -/
lemma stepCharge_zero (O : Observation m) (i : ℕ) {ν : TypedFamily m}
    (h0 : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V), ¬ Admissible mk π I → ν V mk π I = 0)
    (mk : V → Bool) (π' : Setoid V) (I' : Set V) (hI : ¬ Admissible mk π' I') : stepCharge Q O i ν V mk π' I' = 0 := by
  rw [stepCharge_eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_eq_zero, smul_zero]
  intro x _
  split_ifs with hx
  · refine layerCharge_zero O i mk x (h0 _ _ _ _ fun h => hI ?_)
    have := admissible_output h
    rwa [hx.2] at this
  · rfl

/-- If the only root is free, then all labels are independent. -/
lemma types_of_free_root {J : Type} {x : Setoid (Unit ⊕ J) × Set (Unit ⊕ J) × Layer (Unit ⊕ J)}
    (hr : x.2.2.IsRooted) (hx : (outputType x).2 = univ) (h : Admissible (freshMark fun _ => false) x.1 x.2.1) :
    x.1 = ⊥ ∧ x.2.1 = univ := by
  have hall : ∀ l, l ∈ x.2.1 := fun l => by
    obtain ⟨a, ha⟩ := hr (Quotient.mk _ l)
    have hu : a ∈ (outputType x).2 := hx ▸ mem_univ a
    exact (hu l ((le_sup_right : x.2.2.1 ≤ x.1 ⊔ x.2.2.1) (Quotient.exact ha))).1
  refine ⟨?_, eq_univ_of_forall hall⟩
  refine Setoid.ext fun a b => ⟨fun hab => ?_, fun hab => ?_⟩
  · exact ((h a (hall a)).2 b hab).symm
  · have : a = b := hab
    exact this ▸ x.1.refl _

lemma outputType_univ {J : Type} (y : Layer (Unit ⊕ J)) :
    outputType ((⊥ : Setoid (Unit ⊕ J)), (univ : Set (Unit ⊕ J)), y) = (⊥, univ) := by
  unfold outputType
  refine Prod.ext (Setoid.ext fun a b => ⟨fun _ => rfl, fun _ => Setoid.refl' _ _⟩) ?_
  exact eq_univ_of_forall fun a l _ => ⟨mem_univ _, fun _ _ => rfl⟩

/-- **One free root**: the sum over the histories in which all labels are independent. -/
lemma pair_stepCharge_free (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) {ν : TypedFamily m} (hν : IsGoodFamily ν)
    (h0 : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V), ¬ Admissible mk π I → ν V mk π I = 0)
    {φ : (Unit → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (stepCharge Q O i ν Unit (fun _ => false) ⊥ univ).pair φ =
      ∑ j ∈ Finset.range (Q.freshBound 1 + 1), activity Q.ε ^ j / j.factorial *
        (ν (Unit ⊕ Fin j) (freshMark fun _ => false) ⊥ univ).pair
          (markedKernel Q O i Unit (Fin j) (fun _ => false) φ) := by
  classical
  rw [pair_stepCharge hν O i _ _ _ hφ hb, Nat.card_unique]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have := hν.finite (Unit ⊕ Fin j) (freshMark fun _ => false) ⊥ univ
  rw [pair_markedKernel hTR hε hτ hO i _ (hν.regular _ _ _ _) hφ hb, Fintype.sum_prod_type,
    Fintype.sum_eq_single ⊥, Fintype.sum_prod_type, Fintype.sum_eq_single univ]
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [outputType_univ, and_true]
    rfl
  · intro I hI
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hx
    · rw [layerCharge_zero O i _ _ (h0 _ _ _ _ fun h => hI (types_of_free_root hx.1 (by rw [hx.2]) h).2), pair_zero]
    · rfl
  · intro π hπ
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hx
    · rw [layerCharge_zero O i _ _ (h0 _ _ _ _ fun h => hπ (types_of_free_root hx.1 (by rw [hx.2]) h).1), pair_zero]
    · rfl

end HardSphereFluctuations.Proofs.Kinetic.ResummationAux
