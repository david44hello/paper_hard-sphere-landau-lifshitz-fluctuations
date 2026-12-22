-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Resummation.Peeling

@[expose] public section

/-!
# One slab in terms of integrals

The sum of `stepCharge` over all types of the output is the integral of the kernel (4.9) against the input. For one free
root only one type of the input contributes: all labels are independent.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ResummationAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

section Maps

variable {V : Type} [Finite V] {m : ℕ} {Q : Slab}

/-- The weight of a layer takes finitely many values. -/
lemma layerWeight_bounded (y : Layer V) : ∃ C : ℝ, ∀ X : V → Phase, |(Q.layerWeight y X : ℝ)| ≤ C := by
  classical
  have hfin : (range fun X : V → Phase => Q.layerWeight y X).Finite := by
    refine ((Set.Finite.pi' fun b : Quotient y.1 => (Set.finite_range (ursell (W := Quotient (y.2 b)))).insert 0).image
      fun w => ∏ᶠ b, w b).subset ?_
    rintro _ ⟨X, rfl⟩
    refine ⟨fun b => Q.blockWeight (y.2 b) fun k => X k, fun b => ?_, rfl⟩
    simp only [Slab.blockWeight]
    split_ifs
    · exact mem_insert_of_mem _ ⟨_, rfl⟩
    · exact mem_insert _ _
  obtain ⟨C, hC⟩ := (hfin.image fun n : ℤ => |(n : ℝ)|).bddAbove
  exact ⟨C, fun X => hC ⟨_, ⟨X, rfl⟩, rfl⟩⟩

lemma measurable_mergeRecord (τ : ℝ) (O : Observation m) (i : ℕ) :
    Measurable fun p : Rec m × Rec m => mergeRecord τ O i p.1 p.2 := by
  unfold mergeRecord
  refine (Measurable.of_eval fun k => ?_).prodMk (by fun_prop)
  split_ifs <;> fun_prop

omit [Finite V] in
lemma measurable_dropRecords (mk : V → Bool) : Measurable (dropRecords mk : (V → Marked m) → V → Marked m) := by
  refine Measurable.of_eval fun l => ?_
  unfold dropRecords
  split_ifs <;> fun_prop

lemma layerEvolve_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) (y : Layer V) {ν : Charge (V → Marked m)} (hν : IsRegular ν) :
    AEMeasurable (fun p : (V → Marked m) × ℤˣ => layerEvolve Q O i y p.1) ν := by
  refine AEMeasurable.of_eval fun l => ?_
  have h1 : AEMeasurable (fun p : (V → Marked m) × ℤˣ => Q.layerFlow y (fun k => (p.1 k).1) Q.τ l) ν :=
    hν.aemeasurable (F := fun X => Q.layerFlow y X Q.τ l)
      ((measurable_pi_apply l).comp_aemeasurable (layerFlow_regular hTR hε hτ y ⟨hτ.le, le_rfl⟩).1)
  have hκ : Function.Injective fun k : ClassOf (y.2 (Quotient.mk y.1 l)) (Quotient.mk _ ⟨l, rfl⟩) => (k.1.1 : V) :=
    Subtype.val_injective.comp Subtype.val_injective
  have h2 := hν.aemeasurable ((slabRecord_aemeasurable (m := m) hTR hε hτ hO i
    (⟨⟨l, rfl⟩, rfl⟩ : ClassOf (y.2 (Quotient.mk y.1 l)) (Quotient.mk _ ⟨l, rfl⟩))).comp_quasiMeasurePreserving
      (quasi_comp hκ))
  have h3 : Measurable fun p : (V → Marked m) × ℤˣ => (p.1 l).2 := by fun_prop
  exact h1.prodMk ((measurable_mergeRecord Q.τ O i).comp_aemeasurable (h3.aemeasurable.prodMk h2))

end Maps

/-! ### The image of a layer -/

section Kernel

variable {V J : Type} [Finite V] [Finite J] {m : ℕ} {Q : Slab}

/-- The new states of the roots. -/
noncomputable def rootMap (Q : Slab) (O : Observation m) (i : ℕ) (mk : V → Bool) (y : Layer (V ⊕ J))
    (X : V ⊕ J → Marked m) : V → Marked m := dropRecords mk fun a => layerEvolve Q O i y X (.inl a)

/-- The weight of a layer as a function of the states. -/
noncomputable def layerFactor (Q : Slab) (y : Layer V) (X : V → Marked m) : ℝ := (Q.layerWeight y fun l => (X l).1 : ℝ)

lemma layerFactor_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (y : Layer V)
    {ν : Charge (V → Marked m)} (hν : IsRegular ν) :
    AEMeasurable (fun p : (V → Marked m) × ℤˣ => layerFactor Q y p.1) ν :=
  hν.aemeasurable (layerWeight_aemeasurable hTR hε hτ y)

lemma layerFactor_bounded (y : Layer V) : ∃ C : ℝ, ∀ X : V → Marked m, |layerFactor Q y X| ≤ C := by
  obtain ⟨C, hC⟩ := layerWeight_bounded (Q := Q) y
  exact ⟨C, fun X => hC _⟩

lemma rootMap_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) (mk : V → Bool) (y : Layer (V ⊕ J)) {ν : Charge (V ⊕ J → Marked m)}
    (hν : IsRegular ν) : AEMeasurable (fun p : (V ⊕ J → Marked m) × ℤˣ => rootMap Q O i mk y p.1) ν := by
  have h : Measurable fun X : V ⊕ J → Marked m => dropRecords mk fun a => X (.inl a) :=
    (measurable_dropRecords mk).comp (by fun_prop)
  exact h.comp_aemeasurable (layerEvolve_aemeasurable hTR hε hτ hO i y hν)

/-- The new phase points of the roots pull null sets back to null sets. -/
lemma ae_rootMap (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ)
    (mk : V → Bool) (y : Layer (V ⊕ J)) {φ φ' : (V → Marked m) → ℝ}
    (h : ∀ᵐ x ∂(phaseVolume V), ∀ ρ : V → Rec m, φ (fun l => (x l, ρ l)) = φ' fun l => (x l, ρ l)) :
    ∀ᵐ x ∂(phaseVolume (V ⊕ J)), ∀ ρ : V ⊕ J → Rec m,
      φ (rootMap Q O i mk y fun l => (x l, ρ l)) = φ' (rootMap Q O i mk y fun l => (x l, ρ l)) := by
  have hr := layerFlow_regular hTR hε hτ y ⟨hτ.le, le_rfl⟩
  have h1 := (quasi_comp (V := V ⊕ J) (κ := (Sum.inl : V → V ⊕ J)) Sum.inl_injective).ae h
  filter_upwards [ae_of_ae_map hr.1 (hr.2.ae_le h1)] with x hx ρ
  have h2 := hx fun l => (rootMap Q O i mk y (fun l => (x l, ρ l)) l).2
  have h3 : ∀ l, (rootMap Q O i mk y (fun l => (x l, ρ l)) l).1 = Q.layerFlow y x Q.τ (.inl l) := fun l => by
    unfold rootMap dropRecords
    split_ifs <;> rfl
  simpa only [Function.comp_apply, ← h3] using h2

lemma markedKernel_eq (O : Observation m) (i : ℕ) (mk : V → Bool) (φ : (V → Marked m) → ℝ) (X : V ⊕ J → Marked m) :
    markedKernel Q O i V J mk φ X =
      ∑ᶠ y : Layer (V ⊕ J), open Classical in if y.IsRooted then layerFactor Q y X * φ (rootMap Q O i mk y X) else 0 := rfl

/-- The kernels of two test functions that agree almost everywhere agree almost everywhere. -/
lemma ae_markedKernel (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ)
    (mk : V → Bool) {φ φ' : (V → Marked m) → ℝ}
    (h : ∀ᵐ x ∂(phaseVolume V), ∀ ρ : V → Rec m, φ (fun l => (x l, ρ l)) = φ' fun l => (x l, ρ l)) :
    ∀ᵐ x ∂(phaseVolume (V ⊕ J)), ∀ ρ : V ⊕ J → Rec m,
      markedKernel Q O i V J mk φ (fun l => (x l, ρ l)) = markedKernel Q O i V J mk φ' fun l => (x l, ρ l) := by
  have h1 : ∀ᵐ x ∂(phaseVolume (V ⊕ J)), ∀ y : Layer (V ⊕ J), ∀ ρ : V ⊕ J → Rec m,
      φ (rootMap Q O i mk y fun l => (x l, ρ l)) = φ' (rootMap Q O i mk y fun l => (x l, ρ l)) :=
    ae_all_iff.2 fun y => ae_rootMap hTR hε hτ O i mk y h
  filter_upwards [h1] with x hx ρ
  simp only [markedKernel_eq, hx _ ρ]

lemma integrable_layer (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) (mk : V → Bool) (y : Layer (V ⊕ J)) {ν : Charge (V ⊕ J → Marked m)}
    [IsFiniteMeasure ν] (hν : IsRegular ν) {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    Integrable (fun p : (V ⊕ J → Marked m) × ℤˣ =>
      ((p.2 : ℤ) : ℝ) * (layerFactor Q y p.1 * φ (rootMap Q O i mk y p.1))) ν := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨D, hD⟩ := layerFactor_bounded (Q := Q) (m := m) y
  refine Integrable.of_bound ((measurable_sign.comp measurable_snd).aemeasurable.mul
    ((layerFactor_aemeasurable hTR hε hτ y hν).mul
      (hφ.comp_aemeasurable (rootMap_aemeasurable hTR hε hτ hO i mk y hν)))).aestronglyMeasurable (D * C)
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sign, one_mul, abs_mul]
  exact mul_le_mul (hD _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hD p.1))

open Classical in
/-- The integral of the kernel is the sum over the layers. -/
lemma pair_markedKernel (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) (mk : V → Bool) [Fintype (Layer (V ⊕ J))] {ν : Charge (V ⊕ J → Marked m)}
    [IsFiniteMeasure ν] (hν : IsRegular ν) {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    ν.pair (markedKernel Q O i V J mk φ) = ∑ y : Layer (V ⊕ J),
      if y.IsRooted then (ν.push (layerFactor Q y) (rootMap Q O i mk y)).pair φ else 0 := by
  have h1 : ∀ y : Layer (V ⊕ J), (if y.IsRooted then (ν.push (layerFactor Q y) (rootMap Q O i mk y)).pair φ else 0) =
      ∫ p, ((p.2 : ℤ) : ℝ) * (if y.IsRooted then layerFactor Q y p.1 * φ (rootMap Q O i mk y p.1) else 0) ∂ν := fun y => by
    split_ifs
    · rw [pair_push (layerFactor_aemeasurable hTR hε hτ y hν) (rootMap_aemeasurable hTR hε hτ hO i mk y hν) hφ]
      rfl
    · simp
  simp only [h1]
  rw [← integral_finsetSum]
  · unfold Charge.pair
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [markedKernel_eq, finsum_eq_sum_of_fintype, Finset.mul_sum]
  · intro y _
    split_ifs
    · exact integrable_layer hTR hε hτ hO i mk y hν hφ hb
    · simp

end Kernel

end HardSphereFluctuations.Proofs.Kinetic.ResummationAux
