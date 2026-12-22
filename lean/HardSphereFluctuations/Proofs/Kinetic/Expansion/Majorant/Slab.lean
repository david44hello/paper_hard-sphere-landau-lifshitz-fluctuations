-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Majorant.Lists
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabTests

@[expose] public section

/-!
# Absolute values in one slab

The evolution of a layer with records is measurable for every charge whose phase points have no mass on null sets. For
such a charge the variation of the image under one layer is an integral over the charge. The product of the independent
labels with the dependent part is an iterated integral.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.MajorantAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Signs -/

theorem measurable_signOf : Measurable Charge.signOf := by
  unfold Charge.signOf
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

theorem sign_singleton : MeasurableSingletonClass ℤˣ :=
  ⟨fun u => ⟨{(u : ℤ)}, measurableSet_singleton _, by ext; simp [Units.ext_iff]⟩⟩

attribute [local instance] sign_singleton

theorem measurable_sign_mul {α : Type*} [MeasurableSpace α] {f g : α → ℤˣ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => f x * g x :=
  (measurable_of_countable fun q : ℤˣ × ℤˣ => q.1 * q.2).comp (hf.prodMk hg)

/-- The variation of an image with a weight. -/
theorem lintegral_push {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {ν : Charge α} {w : α → ℝ} {f : α → β}
    (hw : AEMeasurable (fun p : α × ℤˣ => w p.1) ν) (hf : AEMeasurable (fun p : α × ℤˣ => f p.1) ν)
    {Ψ : β → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ p, Ψ p.1 ∂(ν.push w f) = ∫⁻ p, ENNReal.ofReal |w p.1| * Ψ (f p.1) ∂ν := by
  have hd : AEMeasurable (fun p : α × ℤˣ => ENNReal.ofReal |w p.1|) ν :=
    (measurable_norm.comp_aemeasurable hw).ennreal_ofReal
  have hs : AEMeasurable (fun p : α × ℤˣ => Charge.signOf (w p.1) * p.2) ν :=
    (measurable_of_countable fun q : ℤˣ × ℤˣ => q.1 * q.2).comp_aemeasurable
      ((measurable_signOf.comp_aemeasurable hw).prodMk measurable_snd.aemeasurable)
  have hF := (hf.prodMk hs).mono_ac (withDensity_absolutelyContinuous ν fun p => ENNReal.ofReal |w p.1|)
  have hΨ' : Measurable fun q : β × ℤˣ => Ψ q.1 := hΨ.comp measurable_fst
  unfold Charge.push
  exact (lintegral_map' hΨ'.aemeasurable hF).trans
    (lintegral_withDensity_eq_lintegral_mul₀ hd (hΨ.comp_aemeasurable hf))

/-! ### Restrictions of phase points -/

theorem phaseVolume_sigmaFinite (V : Type) [Finite V] : SigmaFinite (phaseVolume V) := by
  unfold phaseVolume
  infer_instance

attribute [local instance] phaseVolume_sigmaFinite

/-- The restriction to a subset of the labels pulls null sets back to null sets. -/
theorem restrict_quasi {V : Type} [Finite V] (p : V → Prop) :
    QuasiMeasurePreserving (fun (X : V → Phase) (k : {l // p l}) => X k) (phaseVolume V) (phaseVolume {l // p l}) := by
  classical
  let _ := Fintype.ofFinite V
  have h := (volume_preserving_piEquivPiSubtypeProd (fun _ : V => Phase) p).quasiMeasurePreserving
  have h' := Measure.quasiMeasurePreserving_fst.comp h
  have hinst : Fintype.ofFinite {l // p l} = Subtype.fintype p := Subsingleton.elim _ _
  unfold phaseVolume
  rw [hinst]
  exact h'

/-- A function of the phase points is measurable for a charge without mass on null sets of phase points. -/
theorem comp_phases {W β : Type} [Finite W] [MeasurableSpace β] {m : ℕ} {ν : Charge (W → Marked m)}
    (hν : ν.map (fun p l => (p.1 l).1) ≪ phaseVolume W) {f : (W → Phase) → β} (hf : AEMeasurable f (phaseVolume W)) :
    AEMeasurable (fun p : (W → Marked m) × ℤˣ => f fun l => (p.1 l).1) ν :=
  (hf.mono_ac hν).comp_measurable (by fun_prop)

theorem ae_phases {W : Type} [Finite W] {m : ℕ} {ν : Charge (W → Marked m)}
    (hν : ν.map (fun p l => (p.1 l).1) ≪ phaseVolume W) {P : (W → Phase) → Prop} (hP : ∀ᵐ x ∂(phaseVolume W), P x) :
    ∀ᵐ p ∂ν, P fun l => (p.1 l).1 :=
  ae_of_ae_map (by fun_prop) (hν.ae_le hP)

/-! ### The update of the records -/

theorem measurable_mergeRecord {m : ℕ} (τ : ℝ) (O : Observation m) (i : ℕ) :
    Measurable fun p : Rec m × Rec m => mergeRecord τ O i p.1 p.2 := by
  unfold mergeRecord
  refine Measurable.prodMk (Measurable.of_eval fun k => ?_) (by fun_prop)
  split_ifs <;> fun_prop

section Layers

variable {W : Type} [Finite W] {m : ℕ} {Q : Slab}

theorem layerRecord_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) (y : Layer W) (l : W) :
    AEMeasurable (fun X : W → Phase => layerRecord Q O i y X l) (phaseVolume W) :=
  (slabRecord_aemeasurable hTR hε hτ hO i _).comp_quasiMeasurePreserving ((restrict_quasi _).comp (restrict_quasi _))

/-- The evolution of a layer with records is measurable. -/
theorem layerEvolve_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) (y : Layer W) (l : W) {ν : Charge (W → Marked m)}
    (hν : ν.map (fun p l => (p.1 l).1) ≪ phaseVolume W) :
    AEMeasurable (fun p : (W → Marked m) × ℤˣ => layerEvolve Q O i y p.1 l) ν := by
  simp only [layerEvolve_eq]
  have h1 := comp_phases hν ((measurable_pi_apply l).comp_aemeasurable
    (layerFlow_regular hTR hε hτ y (right_mem_Icc.2 hτ.le)).1)
  have h2 := comp_phases hν (layerRecord_aemeasurable hTR hε hτ hO i y l)
  have h3 : Measurable fun p : (W → Marked m) × ℤˣ => (p.1 l).2 := by fun_prop
  exact h1.prodMk ((measurable_mergeRecord Q.τ O i).comp_aemeasurable (h3.aemeasurable.prodMk h2))

theorem dropRecords_aemeasurable {S : Type} [Finite S] {α : Type} [MeasurableSpace α] {ν : Measure α} (mk : S → Bool)
    {f : α → S → Marked m} (hf : ∀ a, AEMeasurable (fun p => f p a) ν) :
    AEMeasurable (fun p => dropRecords mk (f p)) ν := by
  refine AEMeasurable.of_eval fun a => ?_
  unfold dropRecords
  split_ifs
  · exact hf a
  · exact (hf a).fst.prodMk aemeasurable_const

theorem measurable_dropRecords {S : Type} [Finite S] (mk : S → Bool) :
    Measurable (dropRecords (m := m) mk) := by
  refine Measurable.of_eval fun a => ?_
  unfold dropRecords
  split_ifs <;> fun_prop

end Layers

/-! ### The image under one layer -/

section Images

variable {S J : Type} [Finite S] [Finite J] {m : ℕ} {Q : Slab}

theorem weight_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (y : Layer (S ⊕ J))
    {ν : Charge (S ⊕ J → Marked m)} (hν : ν.map (fun p l => (p.1 l).1) ≪ phaseVolume (S ⊕ J)) :
    AEMeasurable (fun p : (S ⊕ J → Marked m) × ℤˣ => (Q.layerWeight y fun l => (p.1 l).1 : ℝ)) ν :=
  comp_phases (f := fun X => (Q.layerWeight y X : ℝ)) hν (layerWeight_aemeasurable hTR hε hτ y)

theorem roots_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) (mk : S → Bool) (y : Layer (S ⊕ J)) {ν : Charge (S ⊕ J → Marked m)}
    (hν : ν.map (fun p l => (p.1 l).1) ≪ phaseVolume (S ⊕ J)) :
    AEMeasurable (fun p : (S ⊕ J → Marked m) × ℤˣ => dropRecords mk fun a => layerEvolve Q O i y p.1 (.inl a)) ν :=
  dropRecords_aemeasurable (f := fun (p : (S ⊕ J → Marked m) × ℤˣ) a => layerEvolve Q O i y p.1 (.inl a)) mk
    fun a => layerEvolve_aemeasurable hTR hε hτ hO i y (.inl a) hν

/-- The variation of the image of a charge under a layer, as an integral over the charge. -/
theorem lintegral_push_layer (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) (mk : S → Bool) (y : Layer (S ⊕ J)) {ν : Charge (S ⊕ J → Marked m)}
    (hν : ν.map (fun p l => (p.1 l).1) ≪ phaseVolume (S ⊕ J)) {Ψ : (S → Marked m) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ p, Ψ p.1 ∂(ν.push (fun X => (Q.layerWeight y fun l => (X l).1 : ℝ))
        fun X => dropRecords mk fun a => layerEvolve Q O i y X (.inl a)) =
      ∫⁻ p, ENNReal.ofReal |(Q.layerWeight y (fun l => (p.1 l).1) : ℝ)| *
        Ψ (dropRecords mk fun a => layerEvolve Q O i y p.1 (.inl a)) ∂ν :=
  lintegral_push (weight_aemeasurable hTR hε hτ y hν) (roots_aemeasurable hTR hε hτ hO i mk y hν) hΨ

end Images

/-! ### Independent labels -/

theorem measurable_finprod {ι α : Type*} [Finite ι] [MeasurableSpace α] {f : ι → α → ℝ} (hf : ∀ k, Measurable (f k)) :
    Measurable fun z => ∏ᶠ k, f k z := by
  have := Fintype.ofFinite ι
  simp only [finprod_eq_prod_of_fintype]
  exact Finset.measurable_fun_prod _ fun k _ => hf k

open Classical in
/-- Labels in `I` have the phase points `z` and no record. -/
theorem measurable_insert {V : Type} [Finite V] {β : Type} [MeasurableSpace β] [Zero β] (I : Set V) :
    Measurable fun (p : (I → Phase) × ({l // l ∉ I} → Phase × β)) (l : V) =>
      if h : l ∈ I then (p.1 ⟨l, h⟩, (0 : β)) else p.2 ⟨l, h⟩ := by
  refine Measurable.of_eval fun l => ?_
  split_ifs with h <;> fun_prop

open Classical in
/-- Fubini for `|g|^{⊗I} ⊗ ν`. -/
theorem lintegral_typedCharge {m : ℕ} {g : Phase → ℝ} (hg : Measurable g) (ν : Family m) (V : Type) [Finite V]
    (mk : V → Bool) (π : Setoid V) (I : Set V) (hI : ∀ l ∈ I, mk l = false ∧ IsAlone π l)
    (hν : SFinite (ν {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val))) {Ψ : (V → Marked m) → ℝ≥0∞}
    (hΨ : Measurable Ψ) :
    ∫⁻ p, Ψ p.1 ∂(typedCharge g ν V mk π I) = ∫⁻ z : I → Phase, ENNReal.ofReal |∏ᶠ l, g (z l)| *
      ∫⁻ p, Ψ (fun l => if h : l ∈ I then (z ⟨l, h⟩, 0) else p.1 ⟨l, h⟩)
        ∂(ν {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)) ∂(phaseVolume I) := by
  have hw : Measurable fun z : I → Phase => ∏ᶠ l, g (z l) := measurable_finprod fun l => hg.comp (measurable_pi_apply l)
  have hin : Measurable fun p : (I → Phase) × (({l // l ∉ I} → Marked m) × ℤˣ) => fun l : V =>
      if h : l ∈ I then (p.1 ⟨l, h⟩, (0 : Rec m)) else p.2.1 ⟨l, h⟩ :=
    (measurable_insert I).comp (measurable_fst.prodMk measurable_snd.fst)
  have hs : Measurable fun p : (I → Phase) × (({l // l ∉ I} → Marked m) × ℤˣ) =>
      Charge.signOf (∏ᶠ l, g (p.1 l)) * p.2.2 :=
    measurable_sign_mul (measurable_signOf.comp (hw.comp measurable_fst)) measurable_snd.snd
  have hΨ' : Measurable fun q : (V → Marked m) × ℤˣ => Ψ q.1 := hΨ.comp measurable_fst
  unfold typedCharge
  rw [ite_eq_left hI]
  exact (lintegral_map hΨ' (hin.prodMk hs)).trans ((lintegral_prod _ (hΨ.comp hin).aemeasurable).trans
    (lintegral_withDensity_eq_lintegral_mul _ (measurable_norm.comp hw).ennreal_ofReal
      (hΨ.comp hin).lintegral_prod_right'))

/-! ### Initial blocks -/

theorem measurable_blockDensity {V : Type} [Finite V] {g : Phase → ℝ} (hg : Measurable g)
    {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} (hc : ∀ h, Measurable (c h)) (π : Setoid V) :
    Measurable (blockDensity (fun _ => g) c π) := by
  unfold blockDensity
  refine measurable_finprod fun q => ?_
  split_ifs
  · exact measurable_finprod fun l => hg.comp (measurable_pi_apply _)
  · unfold onLabels
    exact (hc _).comp (by fun_prop)

end HardSphereFluctuations.Proofs.Kinetic.MajorantAux
