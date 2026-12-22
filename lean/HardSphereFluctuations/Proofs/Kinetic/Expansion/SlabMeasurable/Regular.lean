-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabMeasurable.Paths

@[expose] public section

/-!
# The flows pull null sets back to null sets

A map is regular if it agrees almost everywhere with a measurable map that pulls null sets back to null sets. The flow of
finitely many labels is regular. If the labels are divided into classes and each class has its own regular map, the
juxtaposition of these maps is regular: change one class after the other, each with a product of two maps.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.SlabMeasurableAux

open scoped BigOperators Topology
open MeasureTheory Set Filter TrajectoryAux

/-! ### Regular maps -/

section Regular

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β}
  {ρ : Measure γ}

/-- The map `f` is measurable and pulls null sets back to null sets, up to a null set. -/
def IsRegular (μ : Measure α) (ν : Measure β) (f : α → β) : Prop := ∃ g, QuasiMeasurePreserving g μ ν ∧ f =ᵐ[μ] g

theorem IsRegular.aemeasurable {f : α → β} (h : IsRegular μ ν f) : AEMeasurable f μ := by
  obtain ⟨g, hg, he⟩ := h
  exact hg.aemeasurable.congr he.symm

theorem IsRegular.absolutelyContinuous {f : α → β} (h : IsRegular μ ν f) : μ.map f ≪ ν := by
  obtain ⟨g, hg, he⟩ := h
  rw [Measure.map_congr he]
  exact hg.absolutelyContinuous

theorem isRegular_of_map {f : α → β} (h : AEMeasurable f μ) (h' : μ.map f ≪ ν) : IsRegular μ ν f :=
  ⟨h.mk f, ⟨h.measurable_mk, by rwa [← Measure.map_congr h.ae_eq_mk]⟩, h.ae_eq_mk⟩

theorem isRegular_of_quasi {f : α → β} (h : QuasiMeasurePreserving f μ ν) : IsRegular μ ν f :=
  ⟨f, h, ae_eq_refl f⟩

theorem IsRegular.comp {g : β → γ} {f : α → β} (hg : IsRegular ν ρ g) (hf : IsRegular μ ν f) :
    IsRegular μ ρ (g ∘ f) := by
  obtain ⟨g', hg', hge⟩ := hg
  obtain ⟨f', hf', hfe⟩ := hf
  refine ⟨g' ∘ f', hg'.comp hf', ?_⟩
  have h1 : g ∘ f =ᵐ[μ] g ∘ f' := hfe.fun_comp g
  exact h1.trans (hf'.ae_eq_comp hge)

/-- Change the first component of a pair. -/
theorem IsRegular.prod_id {f : α → α} (hf : IsRegular μ μ f) [SFinite μ] [SFinite ν] :
    IsRegular (μ.prod ν) (μ.prod ν) (Prod.map f id) := by
  obtain ⟨g, hg, he⟩ := hf
  refine ⟨Prod.map g id, hg.prodMap (QuasiMeasurePreserving.id ν), ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with p hp
  exact Prod.ext hp rfl

end Regular

/-! ### Lebesgue measure on finite sets of labels -/

theorem phaseVolume_eq (V : Type) [Fintype V] : phaseVolume V = volume := by
  unfold phaseVolume
  congr!

instance (V : Type) [Finite V] : SigmaFinite (phaseVolume V) := by
  have := Fintype.ofFinite V
  rw [phaseVolume_eq]
  infer_instance

section Labels

variable {V : Type} [Finite V]

/-- The labels with the property `p` and the other labels. -/
theorem measurePreserving_split (p : V → Prop) [DecidablePred p] :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => Phase) p) (phaseVolume V)
      ((phaseVolume {l // p l}).prod (phaseVolume {l // ¬ p l})) := by
  have := Fintype.ofFinite V
  rw [phaseVolume_eq, phaseVolume_eq, phaseVolume_eq]
  exact volume_preserving_piEquivPiSubtypeProd (fun _ : V => Phase) p

/-- The restriction to a part of the labels. -/
theorem quasi_restrict (p : V → Prop) :
    QuasiMeasurePreserving (fun (X : V → Phase) (k : {l // p l}) => X k) (phaseVolume V)
      (phaseVolume {l // p l}) := by
  classical
  exact Measure.quasiMeasurePreserving_fst.comp (measurePreserving_split p).quasiMeasurePreserving

open Classical in
/-- Apply `f` to the labels with the property `p`. -/
noncomputable def changePart (p : V → Prop) (f : ({l // p l} → Phase) → {l // p l} → Phase) (X : V → Phase) (l : V) :
    Phase := if h : p l then f (fun k => X k) ⟨l, h⟩ else X l

theorem isRegular_changePart (p : V → Prop) {f : ({l // p l} → Phase) → {l // p l} → Phase}
    (hf : IsRegular (phaseVolume {l // p l}) (phaseVolume {l // p l}) f) :
    IsRegular (phaseVolume V) (phaseVolume V) (changePart p f) := by
  classical
  have hE := measurePreserving_split p
  have h := (isRegular_of_quasi (hE.symm _).quasiMeasurePreserving).comp
    ((hf.prod_id (ν := phaseVolume {l // ¬ p l})).comp (isRegular_of_quasi hE.quasiMeasurePreserving))
  refine (congrArg (IsRegular (phaseVolume V) (phaseVolume V)) (funext fun X => funext fun l => ?_)).mp h
  unfold changePart
  by_cases hl : p l
  · simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hl]
  · simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hl]

/-- The juxtaposition of maps of the classes of a partition is regular. -/
theorem isRegular_glue (π : Setoid V) {f : ∀ q : Quotient π, (ClassOf π q → Phase) → ClassOf π q → Phase}
    (hf : ∀ q, IsRegular (phaseVolume (ClassOf π q)) (phaseVolume (ClassOf π q)) (f q)) :
    IsRegular (phaseVolume V) (phaseVolume V) fun X l => f (Quotient.mk π l) (fun k => X k) ⟨l, rfl⟩ := by
  classical
  have := Fintype.ofFinite (Quotient π)
  have h : ∀ S : Finset (Quotient π), IsRegular (phaseVolume V) (phaseVolume V) fun X l =>
      if Quotient.mk π l ∈ S then f (Quotient.mk π l) (fun k => X k) ⟨l, rfl⟩ else X l := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false]
      exact isRegular_of_quasi (QuasiMeasurePreserving.id (phaseVolume V))
    | insert q S hq ih =>
      have h1 := (isRegular_changePart (fun l => Quotient.mk π l = q) (hf q)).comp ih
      refine (congrArg (IsRegular (phaseVolume V) (phaseVolume V)) (funext fun X => funext fun l => ?_)).mp h1
      simp only [Function.comp_apply, changePart]
      by_cases hl : Quotient.mk π l = q
      · subst hl
        have h2 : (fun k : ClassOf π (Quotient.mk π l) =>
            if Quotient.mk π (k : V) ∈ S then f (Quotient.mk π (k : V)) (fun k' => X k') ⟨k, rfl⟩ else X k) =
              fun k : ClassOf π (Quotient.mk π l) => X k := by
          funext k
          have hk : Quotient.mk π (k : V) ∉ S := by rw [k.2]; exact hq
          simp only [hk, ite_false]
        rw [dite_eq_left rfl, ite_eq_left (Finset.mem_insert_self _ _)]
        exact congrFun (congrArg (f (Quotient.mk π l)) h2) ⟨l, rfl⟩
      · rw [dite_eq_right hl]
        simp only [Finset.mem_insert, hl, false_or]
  simpa using h Finset.univ

/-- The labels as numbers. -/
theorem measurePreserving_number (e : V ≃ Fin (Nat.card V)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Phase) e) (phaseVolume V)
      (volume : Measure (Fin (Nat.card V) → Phase)) := by
  have := Fintype.ofFinite V
  rw [phaseVolume_eq]
  exact volume_measurePreserving_piCongrLeft (fun _ => Phase) e

/-- The flow of a slab is regular at every time. -/
theorem isRegular_flow (hTR : TruncatedFlowRegular) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {t : ℝ}
    (ht : t ∈ Icc 0 Q.τ) : IsRegular (phaseVolume V) (phaseVolume V) fun X => Q.flow X t := by
  obtain ⟨h1, h2⟩ := (hTR Q.ε Q.τ Q.Λ Q.Γ (Nat.card V) hε hτ).2 t ht
  have hE := measurePreserving_number (Finite.equivFin V)
  have h := (isRegular_of_quasi (hE.symm _).quasiMeasurePreserving).comp
    ((isRegular_of_map h1 h2).comp (isRegular_of_quasi hE.quasiMeasurePreserving))
  refine (congrArg (IsRegular (phaseVolume V) (phaseVolume V)) (funext fun X => funext fun l => ?_)).mp h
  have hX : (MeasurableEquiv.piCongrLeft (fun _ => Phase) (Finite.equivFin V)) X =
      fun k => X ((Finite.equivFin V).symm k) := by
    funext k
    obtain ⟨a, rfl⟩ := (Finite.equivFin V).surjective k
    rw [Equiv.symm_apply_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Phase) (Finite.equivFin V) X a
  simp only [Function.comp_apply, hX]
  rfl

/-- The juxtaposed flow of the classes is regular at every time. -/
theorem isRegular_clusterFlow (hTR : TruncatedFlowRegular) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V)
    {t : ℝ} (ht : t ∈ Icc 0 Q.τ) : IsRegular (phaseVolume V) (phaseVolume V) fun X => Q.clusterFlow 𝒞 X t :=
  isRegular_glue 𝒞 (f := fun _ Y => Q.flow Y t) fun _ => isRegular_flow hTR hε hτ ht

/-- The flow of a layer is regular at every time. -/
theorem isRegular_layerFlow (hTR : TruncatedFlowRegular) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (y : Layer V)
    {t : ℝ} (ht : t ∈ Icc 0 Q.τ) : IsRegular (phaseVolume V) (phaseVolume V) fun X => Q.layerFlow y X t :=
  isRegular_glue y.1 (f := fun b Y => Q.clusterFlow (y.2 b) Y t) fun b => isRegular_clusterFlow hTR hε hτ (y.2 b) ht

/-! ### Kinks of the flows -/

theorem exists_hasKinks_clusterFlow (Q : Slab) (𝒞 : Setoid V) (X : V → Phase) :
    ∃ J, HasKinks Q.τ J (onFin (Q.clusterFlow 𝒞 X)) := by
  have h : ∀ q : Quotient 𝒞, ∃ J, HasKinks Q.τ J (sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ)
      (Nat.card (ClassOf 𝒞 q)) fun k => X ((Finite.equivFin (ClassOf 𝒞 q)).symm k)) := fun q =>
    exists_hasKinks_dynamics _ _ _ _ _
  choose J hJ using h
  refine ⟨⋃ q, J q, finite_iUnion fun q => (hJ q).finite, fun s t hs hst ht hno k => ?_, fun s t hs hst ht hno k => ?_⟩
  · exact (hJ _).position s t hs hst ht (fun r hr hrJ => hno r hr (mem_iUnion_of_mem _ hrJ)) _
  · exact (hJ _).velocity s t hs hst ht (fun r hr hrJ => hno r hr (mem_iUnion_of_mem _ hrJ)) _

theorem onFin_flow (Q : Slab) (X : V → Phase) : onFin (Q.flow X) = sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ)
    (Nat.card V) fun k => X ((Finite.equivFin V).symm k) := by
  funext t k
  simp only [onFin, Slab.flow, Equiv.apply_symm_apply]

theorem exists_hasKinks_flow (Q : Slab) (X : V → Phase) : ∃ J, HasKinks Q.τ J (onFin (Q.flow X)) := by
  rw [onFin_flow]
  exact exists_hasKinks_dynamics _ _ _ _ _

theorem aemeasurable_onFin {α : Type*} [MeasurableSpace α] {μ : Measure α} {Z : α → V → Phase}
    (hZ : AEMeasurable Z μ) : AEMeasurable (fun x (k : Fin (Nat.card V)) => Z x ((Finite.equivFin V).symm k)) μ :=
  (measurable_pi_iff.2 fun k => measurable_pi_apply ((Finite.equivFin V).symm k) : Measurable fun (z : V → Phase)
    (k : Fin (Nat.card V)) => z ((Finite.equivFin V).symm k)).comp_aemeasurable hZ

end Labels

end HardSphereFluctuations.Proofs.Kinetic.SlabMeasurableAux
