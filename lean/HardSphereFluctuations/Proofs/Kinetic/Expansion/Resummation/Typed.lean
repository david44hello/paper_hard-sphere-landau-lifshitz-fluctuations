-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Resummation.Steps

@[expose] public section

/-!
# Independent and dependent labels in terms of integrals

The charge `g^{⊗I} ⊗ ν_{V∖I}` as an iterated integral, with the two extreme cases `I = ∅` and `I = V`. The dependent part
without labels is the point mass one. With (4.15), the output of one slab for one free root is the next independent factor.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ResummationAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Integrals over the phase points -/

section Integrals

variable {V W : Type} [Finite V] [Finite W]

lemma integral_comp_equiv (e : W ≃ V) (F : (W → Phase) → ℝ) :
    ∫ x, F (x ∘ e) ∂(phaseVolume V) = ∫ y, F y ∂(phaseVolume W) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  exact (measurePreserving_comp_equiv e).integral_comp
    (MeasurableEquiv.piCongrLeft (fun _ : V => Phase) e).symm.measurableEmbedding F

lemma integral_phaseVolume_empty [IsEmpty V] (F : (V → Phase) → ℝ) :
    ∫ x, F x ∂(phaseVolume V) = F fun l => isEmptyElim l := by
  let := Fintype.ofFinite V
  rw [phaseVolume_eq, Measure.volume_pi_eq_dirac fun l : V => (isEmptyElim l : Phase), integral_dirac]

lemma integral_phaseVolume_unit (F : (Unit → Phase) → ℝ) :
    ∫ x, F x ∂(phaseVolume Unit) = ∫ z : Phase, F fun _ => z := by
  rw [phaseVolume_eq]
  exact ((volume_preserving_funUnique Unit Phase).symm _).integral_comp'
    (f := (MeasurableEquiv.funUnique Unit Phase).symm) F |>.symm

lemma integrable_finprod {g : Phase → ℝ} (hg : Integrable g) :
    Integrable (fun z : V → Phase => ∏ᶠ l, g (z l)) (phaseVolume V) := by
  let := Fintype.ofFinite V
  rw [phaseVolume_eq]
  simp only [finprod_eq_prod_of_fintype]
  exact Integrable.fintype_prod fun _ => hg

omit [Finite W] in
lemma measurable_finprod' {α : Type*} [MeasurableSpace α] {F : V → α → ℝ} (hF : ∀ l, Measurable (F l)) :
    Measurable fun x => ∏ᶠ l, F l x := by
  let := Fintype.ofFinite V
  simp only [finprod_eq_prod_of_fintype]
  exact Finset.measurable_prod _ fun l _ => hF l

end Integrals

/-! ### The product with the independent factors -/

section Typed

variable {V : Type} [Finite V] {m : ℕ}

open Classical in
/-- The independent labels with a constant record, together with the states of the other labels. -/
noncomputable def mergeFree (I : Set V) (z : I → Phase) (Y : {l // l ∉ I} → Marked m) : V → Marked m :=
  fun l => if h : l ∈ I then (z ⟨l, h⟩, 0) else Y ⟨l, h⟩

omit [Finite V] in
lemma measurable_mergeFree (I : Set V) :
    Measurable fun p : (I → Phase) × ({l // l ∉ I} → Marked m) => mergeFree I p.1 p.2 := by
  refine Measurable.of_eval fun l => ?_
  unfold mergeFree
  by_cases h : l ∈ I
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; fun_prop

omit [Finite V] in
lemma typedCharge_zero (g : Phase → ℝ) (ν : Family m) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V)
    (hI : ¬ Admissible mk π I) : typedCharge g ν V mk π I = 0 := ite_eq_right hI

/-- The integral over the independent labels and the other labels. -/
lemma pair_typedCharge {g : Phase → ℝ} (hg : Measurable g) (hgi : Integrable g) {ν : Family m} {mk : V → Bool}
    {π : Setoid V} {I : Set V} (hI : Admissible mk π I)
    (hν : IsFiniteMeasure (ν {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)))
    {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (typedCharge g ν V mk π I).pair φ = ∫ z : I → Phase, (∏ᶠ l, g (z l)) *
      (ν {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)).pair (fun Y => φ (mergeFree I z Y)) ∂(phaseVolume I) := by
  have hmeas : Measurable fun z : I → Phase => ∏ᶠ l, g (z l) :=
    measurable_finprod' fun l => hg.comp (measurable_pi_apply l)
  have hP : IsFiniteMeasure ((phaseVolume I).withDensity fun z => ENNReal.ofReal |∏ᶠ l, g (z l)|) := by
    refine isFiniteMeasure_withDensity ?_
    have h := (integrable_finprod (V := I) hgi).2
    simp only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs] at h
    exact h.ne
  have hM : Measurable fun p : (I → Phase) × ({l // l ∉ I} → Marked m) × ℤˣ =>
      ((mergeFree I p.1 p.2.1 : V → Marked m), Charge.signOf (∏ᶠ l, g (p.1 l)) * p.2.2) :=
    ((measurable_mergeFree I).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_signOf.comp (hmeas.comp measurable_fst)).mul (measurable_snd.comp measurable_snd))
  have hdef : typedCharge g ν V mk π I =
      (((phaseVolume I).withDensity fun z => ENNReal.ofReal |∏ᶠ l, g (z l)|).prod
        (ν {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val))).map fun p =>
          ((mergeFree I p.1 p.2.1 : V → Marked m), Charge.signOf (∏ᶠ l, g (p.1 l)) * p.2.2) := ite_eq_left hI
  have hd : Measurable fun z : I → Phase => ENNReal.ofReal |∏ᶠ l, g (z l)| :=
    ENNReal.measurable_ofReal.comp (measurable_norm.comp hmeas)
  have hint := integrable_pair (((phaseVolume I).withDensity fun z => ENNReal.ofReal |∏ᶠ l, g (z l)|).prod
      (ν {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)) |>.map fun p =>
        ((mergeFree I p.1 p.2.1 : V → Marked m), Charge.signOf (∏ᶠ l, g (p.1 l)) * p.2.2)) hφ hb
  rw [hdef]
  unfold Charge.pair
  rw [integral_map hM.aemeasurable (measurable_integrand hφ).aestronglyMeasurable,
    integral_prod (fun p : (I → Phase) × ({l // l ∉ I} → Marked m) × ℤˣ =>
      (((Charge.signOf (∏ᶠ l, g (p.1 l)) * p.2.2 : ℤˣ) : ℤ) : ℝ) * φ (mergeFree I p.1 p.2.1))
      (hint.comp_aemeasurable hM.aemeasurable),
    integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, Units.val_mul, Int.cast_mul]
  conv_rhs => rw [← abs_mul_signOf (∏ᶠ l, g (z l)), mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  ring

/-- No independent labels. -/
lemma pair_typed_none {g : Phase → ℝ} (hg : Measurable g) (hgi : Integrable g) {ν : Family m} {mk : V → Bool}
    {π : Setoid V} (hν : IsFiniteMeasure (ν {l : V // l ∉ (∅ : Set V)} (fun l => mk l) (π.comap Subtype.val)))
    (hrel : ν {l : V // l ∉ (∅ : Set V)} (fun l => mk l) (π.comap Subtype.val) =
      Charge.relabel (Equiv.subtypeUnivEquiv fun l : V => notMem_empty l).symm (ν V mk π))
    {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (typedCharge g ν V mk π ∅).pair φ = (ν V mk π).pair φ := by
  have hm : Measurable fun Y : {l : V // l ∉ (∅ : Set V)} → Marked m => φ fun l => Y ⟨l, notMem_empty l⟩ :=
    hφ.comp (by fun_prop)
  rw [pair_typedCharge hg hgi (fun l hl => absurd hl (notMem_empty l)) hν hφ hb, integral_phaseVolume_empty,
    finprod_of_isEmpty, one_mul]
  have h1 : (fun Y : {l : V // l ∉ (∅ : Set V)} → Marked m => φ (mergeFree ∅ (fun l => isEmptyElim l) Y)) =
      fun Y => φ fun l => Y ⟨l, notMem_empty l⟩ := by
    funext Y
    congr 1
    funext l
    exact dite_eq_right (notMem_empty l)
  rw [h1, hrel, pair_relabel _ _ hm]
  rfl

/-- Only independent labels. -/
lemma pair_typed_all {g : Phase → ℝ} (hg : Measurable g) (hgi : Integrable g) {ν : Family m} {mk : V → Bool}
    (hmk : ∀ l, mk l = false)
    (hν : IsFiniteMeasure (ν {l : V // l ∉ (univ : Set V)} (fun l => mk l) ((⊥ : Setoid V).comap Subtype.val)))
    (hone : ∀ ψ : ({l : V // l ∉ (univ : Set V)} → Marked m) → ℝ,
      (ν {l : V // l ∉ (univ : Set V)} (fun l => mk l) ((⊥ : Setoid V).comap Subtype.val)).pair ψ =
        ψ fun l => absurd (mem_univ _) l.2)
    {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (typedCharge g ν V mk ⊥ univ).pair φ =
      ∫ z : V → Phase, (∏ᶠ l, g (z l)) * φ (fun l => (z l, 0)) ∂(phaseVolume V) := by
  have hI : Admissible mk (⊥ : Setoid V) univ := fun l _ => ⟨hmk l, fun k hk => by
    have : l = k := hk
    exact this.symm⟩
  rw [pair_typedCharge hg hgi hI hν hφ hb, ← integral_comp_equiv (Equiv.Set.univ V)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [hone]
  congr 1
  · exact finprod_comp_equiv (Equiv.Set.univ V) (f := fun l => g (z l))
  · congr 1
    funext l
    exact dite_eq_left (mem_univ l)

end Typed

end HardSphereFluctuations.Proofs.Kinetic.ResummationAux
