-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabMeasurable

@[expose] public section

/-!
# The kernels map test functions to test functions

The records of a slab are measurable up to null sets. Together with the null-set property of the flows, the kernels map
test functions to test functions, and the states at the interfaces are measurable.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SlabTestsAux

/-! ### Maps that pull null sets back to null sets -/

section Regular

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {κ : Measure γ} {f : α → β} {g : β → γ}

/-- A map that is measurable up to a null set, and pulls null sets back to null sets. -/
def IsRegular (f : α → β) (μ : Measure α) (ν : Measure β) : Prop := AEMeasurable f μ ∧ μ.map f ≪ ν

theorem isRegular_of_quasi (h : QuasiMeasurePreserving f μ ν) : IsRegular f μ ν :=
  ⟨h.measurable.aemeasurable, h.absolutelyContinuous⟩

theorem IsRegular.pull_ae (hf : IsRegular f μ ν) {p : β → Prop} (h : ∀ᵐ y ∂ν, p y) : ∀ᵐ x ∂μ, p (f x) :=
  ae_of_ae_map hf.1 (hf.2.ae_le h)

theorem IsRegular.comp_aemeasurable (hf : IsRegular f μ ν) (hg : AEMeasurable g ν) :
    AEMeasurable (fun x => g (f x)) μ :=
  (hg.mono_ac hf.2).comp_aemeasurable hf.1

theorem IsRegular.comp (hg : IsRegular g ν κ) (hf : IsRegular f μ ν) : IsRegular (fun x => g (f x)) μ κ := by
  have hgf := hf.comp_aemeasurable hg.1
  refine ⟨hgf, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  have h1 : ∀ᵐ z ∂κ, z ∉ s := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 : ∀ᵐ x ∂μ, g (f x) ∉ s := hf.pull_ae (hg.pull_ae h1)
  rw [Measure.map_apply_of_aemeasurable hgf hs]
  exact measure_eq_zero_iff_ae_notMem.2 h2

end Regular

/-! ### Restriction to fewer labels -/

theorem phaseVolume_eq (V : Type) [Fintype V] : phaseVolume V = volume := by
  unfold phaseVolume
  congr!

theorem phaseVolume_fin (N : ℕ) : phaseVolume (Fin N) = volume := phaseVolume_eq _

theorem subtype_quasi {V : Type} [Finite V] (p : V → Prop) :
    QuasiMeasurePreserving (fun X : V → Phase => fun k : {v // p v} => X k) (phaseVolume V)
      (phaseVolume {v // p v}) := by
  classical
  let := Fintype.ofFinite V
  rw [phaseVolume_eq, phaseVolume_eq]
  have h := (volume_preserving_piEquivPiSubtypeProd (fun _ : V => Phase) p).quasiMeasurePreserving
  rw [Measure.volume_eq_prod] at h
  exact Measure.quasiMeasurePreserving_fst.comp h

theorem equiv_quasi {V V' : Type} [Finite V] [Finite V'] (e : V ≃ V') :
    QuasiMeasurePreserving (fun X : V → Phase => fun k => X (e.symm k)) (phaseVolume V) (phaseVolume V') := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite V'
  rw [phaseVolume_eq, phaseVolume_eq]
  convert (volume_measurePreserving_piCongrLeft (fun _ : V' => Phase) e).quasiMeasurePreserving using 1
  funext X k
  obtain ⟨l, rfl⟩ := e.surjective k
  rw [Equiv.symm_apply_apply]
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : V' => Phase) e X l).symm

theorem restrict_quasi {V V' : Type} [Finite V] [Finite V'] {j : V' → V} (hj : Function.Injective j) :
    QuasiMeasurePreserving (fun X : V → Phase => fun k => X (j k)) (phaseVolume V) (phaseVolume V') :=
  (equiv_quasi (Equiv.ofInjective j hj).symm).comp (subtype_quasi (· ∈ range j))

theorem restrict_regular {V V' : Type} [Finite V] [Finite V'] {j : V' → V} (hj : Function.Injective j) :
    IsRegular (fun X : V → Phase => fun k => X (j k)) (phaseVolume V) (phaseVolume V') :=
  isRegular_of_quasi (restrict_quasi hj)

theorem fin_regular (V : Type) [Finite V] :
    IsRegular (fun X : V → Phase => fun k => X ((Finite.equivFin V).symm k)) (phaseVolume V)
      (volume : Measure (Fin (Nat.card V) → Phase)) := by
  rw [← phaseVolume_fin]
  exact restrict_regular (Finite.equivFin V).symm.injective

/-! ### Finitely many layers -/

theorem finite_setoid (V : Type) [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun (s : Setoid V) (a b : V) => s a b) fun _ _ h =>
    Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b)

theorem finite_layer (V : Type) [Finite V] : Finite (Layer V) := by
  have := finite_setoid V
  have : ∀ (𝓑 : Setoid V) (b : Quotient 𝓑), Finite (Setoid (ClassOf 𝓑 b)) := fun _ _ => finite_setoid _
  unfold Layer
  infer_instance

theorem finite_forests (V : Type) [Finite V] : Finite (Σ 𝒞 : Setoid V, SimpleGraph (Quotient 𝒞)) := by
  have := finite_setoid V
  infer_instance

/-- The weights of a layer take finitely many values. -/
theorem layerWeight_bounded {V : Type} [Finite V] (Q : Slab) (y : Layer V) :
    ∃ C, ∀ X : V → Phase, |(Q.layerWeight y X : ℝ)| ≤ C := by
  classical
  let D : Type := ∀ b : Quotient y.1, Prop × (Quotient (y.2 b) → Quotient (y.2 b) → Prop)
  let G : D → ℝ := fun d => |((∏ᶠ b, if (d b).1 then ursell (d b).2 else 0 : ℤ) : ℝ)|
  have : Finite D := by dsimp only [D]; infer_instance
  obtain ⟨C, hC⟩ := (finite_range G).bddAbove
  refine ⟨C, fun X => ?_⟩
  let d : D := fun b => ((∀ q, Q.IsCluster fun k : ClassOf (y.2 b) q => X k) ∧ Nat.card (Quotient (y.2 b)) < Q.M,
    Q.Clash (y.2 b) fun k => X k)
  have h : |(Q.layerWeight y X : ℝ)| = G d := by
    simp only [G, d, Slab.layerWeight, Slab.blockWeight]
  rw [h]
  exact hC ⟨d, rfl⟩

/-! ### Measurability of the updates -/

section Updates

variable {V : Type} [Finite V] {m : ℕ}

theorem localTime_mem {τ : ℝ} (hτ : 0 < τ) (i : ℕ) (t : ℝ) : localTime τ i t ∈ Icc 0 τ :=
  ⟨le_max_left _ _, max_le hτ.le (min_le_left _ _)⟩

theorem localTime_mono (τ : ℝ) (i : ℕ) : Monotone (localTime τ i) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right h _))

theorem measurable_mergeRecord (τ : ℝ) (O : Observation m) (i : ℕ) :
    Measurable fun p : Rec m × Rec m => mergeRecord τ O i p.1 p.2 := by
  unfold mergeRecord
  refine Measurable.prodMk (Measurable.of_eval fun k => ?_) ?_
  · split_ifs <;> fun_prop
  · fun_prop

theorem flow_regular (hTR : TruncatedFlowRegular) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {t : ℝ}
    (ht : t ∈ Icc 0 Q.τ) : IsRegular (fun X : V → Phase => Q.flow X t) (phaseVolume V) (phaseVolume V) := by
  have h1 : IsRegular _ volume volume := (hTR Q.ε Q.τ Q.Λ Q.Γ (Nat.card V) hε hτ).2 t ht
  have h2 := restrict_regular (V := Fin (Nat.card V)) (V' := V) (Finite.equivFin V).injective
  rw [phaseVolume_fin] at h2
  exact h2.comp (h1.comp (fin_regular V))

/-- The new phase points `F`, and the records `R` merged with the old records `ρ` on the labels with a flag. -/
noncomputable def update {S : Type} (τ : ℝ) (O : Observation m) (i : ℕ) (mk : S → Bool) (F : S → Phase)
    (ρ R : S → Rec m) (a : S) : Marked m := (F a, if mk a then mergeRecord τ O i (ρ a) (R a) else 0)

theorem measurable_update {S : Type} (τ : ℝ) (O : Observation m) (i : ℕ) (mk : S → Bool) :
    Measurable fun p : (S → Phase) × (S → Rec m) × (S → Rec m) => update τ O i mk p.1 p.2.1 p.2.2 := by
  unfold update
  refine Measurable.of_eval fun a => Measurable.prodMk (by fun_prop) ?_
  split_ifs
  · exact (measurable_mergeRecord τ O i).comp (Measurable.prodMk (by fun_prop) (by fun_prop))
  · exact measurable_const

end Updates

/-! ### Test functions -/

section Tests

variable {V S : Type} [Finite V] [Finite S] {m : ℕ}

theorem isTest_zero : IsTest fun _ : V → Marked m => (0 : ℝ) :=
  ⟨⟨0, fun _ => by simp⟩, fun _ => 0, measurable_const, Eventually.of_forall fun _ _ => rfl⟩

theorem isTest_add {φ ψ : (V → Marked m) → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) : IsTest fun X => φ X + ψ X := by
  obtain ⟨⟨C, hC⟩, φ', hφ', hφe⟩ := hφ
  obtain ⟨⟨D, hD⟩, ψ', hψ', hψe⟩ := hψ
  refine ⟨⟨C + D, fun X => (abs_add_le _ _).trans (add_le_add (hC X) (hD X))⟩, fun X => φ' X + ψ' X,
    hφ'.add hψ', ?_⟩
  filter_upwards [hφe, hψe] with x h1 h2 ρ
  rw [h1, h2]

theorem isTest_sum {ι : Type*} (s : Finset ι) {φ : ι → (V → Marked m) → ℝ} (h : ∀ a ∈ s, IsTest (φ a)) :
    IsTest fun X => ∑ a ∈ s, φ a X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTest_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isTest_add (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem isTest_finsum {ι : Type*} [Finite ι] {φ : ι → (V → Marked m) → ℝ} (h : ∀ a, IsTest (φ a)) :
    IsTest fun X => ∑ᶠ a, φ a X := by
  let := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype]
  exact isTest_sum _ fun a _ => h a

/-- A bounded function of the phase points that is measurable up to a null set. -/
theorem isTest_phase {ψ : (V → Phase) → ℝ} (hψ : AEMeasurable ψ (phaseVolume V)) (hb : ∃ C, ∀ x, |ψ x| ≤ C) :
    IsTest fun X : V → Marked m => ψ fun l => (X l).1 := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨⟨C, fun X => hC _⟩, fun X => hψ.mk ψ fun l => (X l).1, hψ.measurable_mk.comp (by fun_prop), ?_⟩
  filter_upwards [hψ.ae_eq_mk] with x hx ρ
  exact hx

/-- One summand of the kernel: a weight, a regular map of the phase points, and an update of the records. -/
theorem isTest_term (τ : ℝ) (O : Observation m) (i : ℕ) (mk : S → Bool) (j : S → V) {w : (V → Phase) → ℝ}
    {F : (V → Phase) → S → Phase} {R : (V → Phase) → S → Rec m} (hw : AEMeasurable w (phaseVolume V))
    (hwb : ∃ C, ∀ x, |w x| ≤ C) (hF : IsRegular F (phaseVolume V) (phaseVolume S))
    (hR : AEMeasurable R (phaseVolume V)) {φ : (S → Marked m) → ℝ} (hφ : IsTest φ) :
    IsTest fun X : V → Marked m => w (fun l => (X l).1) *
      φ (update τ O i mk (F fun l => (X l).1) (fun a => (X (j a)).2) (R fun l => (X l).1)) := by
  obtain ⟨⟨C, hC⟩, φ', hφ', hφe⟩ := hφ
  obtain ⟨D, hD⟩ := hwb
  refine ⟨⟨D * C, fun X => ?_⟩, fun X => hw.mk w (fun l => (X l).1) *
    φ' (update τ O i mk (hF.1.mk F fun l => (X l).1) (fun a => (X (j a)).2) (hR.mk R fun l => (X l).1)), ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hD _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hD fun l => (X l).1))
  · have hfst : Measurable fun X : V → Marked m => fun l => (X l).1 := by fun_prop
    refine (hw.measurable_mk.comp hfst).mul (hφ'.comp ((measurable_update τ O i mk).comp
      ((hF.1.measurable_mk.comp hfst).prodMk (Measurable.prodMk ?_ (hR.measurable_mk.comp hfst)))))
    fun_prop
  · filter_upwards [hw.ae_eq_mk, hF.1.ae_eq_mk, hR.ae_eq_mk, hF.pull_ae hφe] with x h1 h2 h3 h4 ρ
    have h5 := h4 fun a => if mk a then mergeRecord τ O i (ρ (j a)) (R x a) else 0
    simp only [← h1, ← h2, ← h3]
    exact congrArg (w x * ·) h5

end Tests

/-! ### The records along a layer -/

section Layers

variable {V : Type} [Finite V] {m : ℕ}

/-- The record of slab `i` along the evolution of a layer. -/
noncomputable def layerRecord (Q : Slab) (O : Observation m) (i : ℕ) (y : Layer V) (x : V → Phase) (l : V) : Rec m :=
  slabRecord Q O i (V := ClassOf (y.2 (Quotient.mk y.1 l)) (Quotient.mk _ ⟨l, rfl⟩)) (fun k => x k.1.1) ⟨⟨l, rfl⟩, rfl⟩

theorem layerEvolve_eq (Q : Slab) (O : Observation m) (i : ℕ) (y : Layer V) (X : V → Marked m) (l : V) :
    layerEvolve Q O i y X l = (Q.layerFlow y (fun k => (X k).1) Q.τ l,
      mergeRecord Q.τ O i (X l).2 (layerRecord Q O i y (fun k => (X k).1) l)) := rfl

theorem dropRecords_layerEvolve {S J : Type} [Finite S] [Finite J] (Q : Slab) (O : Observation m) (i : ℕ)
    (mk : S → Bool) (y : Layer (S ⊕ J)) (X : S ⊕ J → Marked m) :
    dropRecords mk (fun a => layerEvolve Q O i y X (.inl a)) =
      update Q.τ O i mk (fun a => Q.layerFlow y (fun k => (X k).1) Q.τ (.inl a)) (fun a => (X (.inl a)).2)
        fun a => layerRecord Q O i y (fun k => (X k).1) (.inl a) := by
  funext a
  simp only [dropRecords, update, layerEvolve_eq]
  split_ifs <;> rfl

end Layers

end SlabTestsAux

open SlabTestsAux

section Slabs

variable {V : Type} [Finite V] {m : ℕ} {Q : Slab}

theorem slabRecord_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) (l : V) :
    AEMeasurable (fun X : V → Phase => slabRecord Q O i X l) (phaseVolume V) :=
  (fin_regular V).comp_aemeasurable (markedRecord_aemeasurable hε hτ (slabRule_fair Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V)
    volume (fun t ht => ((hTR Q.ε Q.τ Q.Λ Q.Γ (Nat.card V) hε hτ).2 t ht).1) (localTime_mem hτ i _).1
    (localTime_mono Q.τ i hO) (localTime_mem hτ i _).2 _ (fun k => localTime_mem hτ i (O.times k))
    (Finite.equivFin V l))

namespace SlabTestsAux

theorem layerRecord_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) (y : Layer V) (l : V) :
    AEMeasurable (fun x : V → Phase => layerRecord Q O i y x l) (phaseVolume V) :=
  (restrict_regular (Subtype.val_injective.comp Subtype.val_injective)).comp_aemeasurable
    (slabRecord_aemeasurable hTR hε hτ hO i _)

end SlabTestsAux

/-- The kernel (4.9) with records maps test functions to test functions. -/
theorem isTest_markedKernel (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {O : Observation m}
    (hO : O.start ≤ O.stop) (i : ℕ) {S J : Type} [Finite S] [Finite J] (mk : S → Bool) {φ : (S → Marked m) → ℝ}
    (hφ : IsTest φ) : IsTest (markedKernel Q O i S J mk φ) := by
  classical
  have := finite_layer (S ⊕ J)
  unfold markedKernel
  refine isTest_finsum fun y => ?_
  split_ifs with hy
  · simp only [dropRecords_layerEvolve]
    have hflow : IsRegular _ _ _ := layerFlow_regular hTR hε hτ y ⟨hτ.le, le_rfl⟩
    exact isTest_term Q.τ O i mk Sum.inl (layerWeight_aemeasurable hTR hε hτ y) (layerWeight_bounded Q y)
      ((restrict_regular Sum.inl_injective).comp hflow)
      (AEMeasurable.of_eval fun a => layerRecord_aemeasurable hTR hε hτ hO i y (.inl a)) hφ
  · exact isTest_zero

namespace SlabTestsAux

theorem clusters_nullMeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V) :
    NullMeasurableSet {X : V → Phase | ∀ q, Q.IsCluster fun k : ClassOf 𝒞 q => X k} (phaseVolume V) := by
  simp only [ofPred_forall]
  exact NullMeasurableSet.iInter fun q =>
    (isCluster_nullMeasurable (V := ClassOf 𝒞 q) hTR hε hτ).preimage (restrict_quasi Subtype.val_injective)

theorem clashes_nullMeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V)
    (G : SimpleGraph (Quotient 𝒞)) :
    NullMeasurableSet {X : V → Phase | ∀ q q', G.Adj q q' → Q.Clash 𝒞 X q q'} (phaseVolume V) := by
  simp only [ofPred_forall]
  exact NullMeasurableSet.iInter fun q => NullMeasurableSet.iInter fun q' => NullMeasurableSet.iInter fun _ =>
    clash_nullMeasurable hTR hε hτ 𝒞 q q'

theorem aemeasurable_ite {P : (V → Phase) → Prop} [DecidablePred P] {f : (V → Phase) → ℝ}
    (hP : NullMeasurableSet {x | P x} (phaseVolume V)) (hf : AEMeasurable f (phaseVolume V)) :
    AEMeasurable (fun x => if P x then f x else 0) (phaseVolume V) := by
  refine (hf.indicator₀ hP).congr (Eventually.of_forall fun x => ?_)
  simp only [indicator_apply, mem_ofPred_eq]

omit [Finite V] in
theorem bounded_ite {P : (V → Phase) → Prop} [DecidablePred P] {f : (V → Phase) → ℝ} (hf : ∃ C, ∀ x, |f x| ≤ C) :
    ∃ C, ∀ x, |if P x then f x else 0| ≤ C := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun x => ?_⟩
  split_ifs
  · exact hC x
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hC x)

theorem isTest_ite {P : (V → Phase) → Prop} [DecidablePred P] {f : (V → Phase) → ℝ}
    (hP : NullMeasurableSet {x | P x} (phaseVolume V)) (hf : AEMeasurable f (phaseVolume V))
    (hb : ∃ C, ∀ x, |f x| ≤ C) :
    IsTest fun X : V → Marked m => if P (fun l => (X l).1) then f (fun l => (X l).1) else 0 :=
  isTest_phase (aemeasurable_ite hP hf) (bounded_ite hb)

/-- The condition for one summand of the stopped kernel. -/
theorem stopped_nullMeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝒞 : Setoid V)
    (G : SimpleGraph (Quotient 𝒞)) (B : Prop) :
    NullMeasurableSet {X : V → Phase | (∀ q, Q.IsCluster fun k : ClassOf 𝒞 q => X k) ∧ B ∧
      ∀ q q', G.Adj q q' → Q.Clash 𝒞 X q q'} (phaseVolume V) :=
  (clusters_nullMeasurable hTR hε hτ 𝒞).inter
    ((NullMeasurableSet.const B).inter (clashes_nullMeasurable hTR hε hτ 𝒞 G))

theorem rootFlow_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {S J : Type} [Finite S]
    [Finite J] {φ : (S → Phase) → ℝ} (hφ : Measurable φ) (𝒞 : Setoid (S ⊕ J)) :
    AEMeasurable (fun X : S ⊕ J → Phase => φ fun a => Q.clusterFlow 𝒞 X Q.τ (.inl a)) (phaseVolume (S ⊕ J)) := by
  have hflow : IsRegular (fun X : S ⊕ J → Phase => Q.clusterFlow 𝒞 X Q.τ) _ _ :=
    clusterFlow_regular hTR hε hτ 𝒞 ⟨hτ.le, le_rfl⟩
  exact ((restrict_regular Sum.inl_injective).comp hflow).comp_aemeasurable hφ.aemeasurable

end SlabTestsAux

theorem isTest_stoppedKernel (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {S J : Type} [Finite S]
    [Finite J] {φ : (S → Phase) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    IsTest fun X : S ⊕ J → Marked m => Q.stoppedKernel S J φ fun l => (X l).1 := by
  classical
  have := finite_forests (S ⊕ J)
  obtain ⟨C, hC⟩ := hb
  unfold Slab.stoppedKernel
  exact isTest_finsum fun p => isTest_ite (stopped_nullMeasurable hTR hε hτ p.1 p.2 _)
    (rootFlow_aemeasurable hTR hε hτ hφ p.1) ⟨C, fun _ => hC _⟩

end Slabs

theorem isTest_of_measurable {V : Type} [Finite V] {m : ℕ} {φ : (V → Marked m) → ℝ} (hφ : Measurable φ)
    (hb : ∃ C, ∀ X, |φ X| ≤ C) : IsTest φ :=
  ⟨hb, φ, hφ, Eventually.of_forall fun _ _ => rfl⟩

namespace SlabTestsAux

theorem measurable_firstRecord {m : ℕ} : Measurable (firstRecord (m := m)) := by
  unfold firstRecord
  exact Measurable.prodMk (by fun_prop) ((TrajectoryAux.measurable_norm3.comp measurable_snd).prodMk measurable_const)

/-- One slab keeps the measurability of a random state whose phase points have no atoms on null sets. -/
theorem evolve_regular (hTR : TruncatedFlowRegular) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {m : ℕ}
    {O : Observation m} (hO : O.start ≤ O.stop) (i : ℕ) {V : Type} [Finite V] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Y : α → V → Marked m} (hY : AEMeasurable Y μ)
    (hreg : IsRegular (fun z k => (Y z k).1) μ (phaseVolume V)) :
    AEMeasurable (fun z => evolve Q O i (Y z)) μ ∧
      IsRegular (fun z k => (evolve Q O i (Y z) k).1) μ (phaseVolume V) := by
  have hflow : IsRegular (fun z k => (evolve Q O i (Y z) k).1) μ (phaseVolume V) :=
    (flow_regular hTR hε hτ ⟨hτ.le, le_rfl⟩).comp hreg
  refine ⟨AEMeasurable.of_eval fun l => AEMeasurable.prodMk ?_ ?_, hflow⟩
  · exact (measurable_pi_apply l).comp_aemeasurable hflow.1
  · exact (measurable_mergeRecord Q.τ O i).comp_aemeasurable
      ((measurable_snd.comp_aemeasurable ((measurable_pi_apply l).comp_aemeasurable hY)).prodMk
        (hreg.comp_aemeasurable (slabRecord_aemeasurable hTR hε hτ hO i l)))

end SlabTestsAux

/-- The states at the interfaces are measurable, and their phase points have no atoms on null sets. -/
theorem stateRecord_regular (hTR : TruncatedFlowRegular) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {Γ L : ℕ} (hL : 0 < L)
    {m : ℕ} {O : Observation m} (hO : O.start ≤ O.stop) (i N : ℕ) :
    AEMeasurable (fun z : Fin N → Phase => stateRecord ε T Γ L O i N z) ∧
      (volume : Measure (Fin N → Phase)).map (fun z k => (stateRecord ε T Γ L O i N z k).1) ≪ volume := by
  suffices h : AEMeasurable (fun z : Fin N → Phase => stateRecord ε T Γ L O i N z) ∧
      IsRegular (fun (z : Fin N → Phase) k => (stateRecord ε T Γ L O i N z k).1) volume (phaseVolume (Fin N)) by
    rw [phaseVolume_fin] at h
    exact ⟨h.1, h.2.2⟩
  induction i with
  | zero =>
    refine ⟨(Measurable.of_eval fun k => Measurable.prodMk (measurable_pi_apply k)
      (measurable_firstRecord.comp (measurable_pi_apply k))).aemeasurable, ?_⟩
    rw [phaseVolume_fin]
    exact isRegular_of_quasi (QuasiMeasurePreserving.id volume)
  | succ i ih => exact evolve_regular (Q := slabOf ε T Γ L i) hTR hε (div_pos hT (Nat.cast_pos.2 hL)) hO i ih.1 ih.2

end HardSphereFluctuations.Proofs.Kinetic
