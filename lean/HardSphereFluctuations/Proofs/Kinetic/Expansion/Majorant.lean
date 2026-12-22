-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.LayerBound
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Dependent
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Majorant.Slab

@[expose] public section

/-!
# The positive majorant of the dependent part

Absolute values are taken here, before any record is pushed forward. The majorant is a recursion over the slabs with
sums over lists of contacts; it contains neither the dynamics nor signs. The phase points at the observation times are
forgotten in the same step.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-- Labels without a flag have the record `(0, 0)`. -/
noncomputable def dropSpeeds {V : Type} (mk : V → Bool) (X : V → Phase × ℝ × ℝ) (l : V) : Phase × ℝ × ℝ :=
  if mk l then X l else ((X l).1, 0)

/-- Largest speed and mark over the past and one more slab. -/
noncomputable def mergeSpeeds (old new : Phase × ℝ × ℝ) : Phase × ℝ × ℝ :=
  (new.1, max old.2.1 new.2.1, max old.2.2 new.2.2)

/-- The partition into the connected components of a list of contacts. -/
def blocksOf {V : Type} (ℓ : List (V × V × Bool)) : Setoid V := Relation.EqvGen.setoid (Contacts ℓ)

/-- A positive functional of functions of the states and records, indexed by flags and a partition. -/
abbrev PositiveFamily : Type 1 :=
  ∀ (V : Type) [Finite V], (V → Bool) → Setoid V → ((V → Phase × ℝ × ℝ) → ℝ≥0∞) → ℝ≥0∞

open Classical in
/-- `|g|^{⊗I} ⊗ D` applied to `ψ`. -/
noncomputable def typedMajorant (g : Phase → ℝ) (D : PositiveFamily) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V)
    (I : Set V) (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  if ∀ l ∈ I, mk l = false ∧ IsAlone π l then
    ∫⁻ z : I → Phase, ENNReal.ofReal |∏ᶠ l, g (z l)| *
      D {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)
        (fun X => ψ fun l => if h : l ∈ I then (z ⟨l, h⟩, 0) else X ⟨l, h⟩) ∂(phaseVolume I)
  else 0

open Classical in
/-- One slab of the majorant. -/
noncomputable def stepMajorant (Q : Slab) (u w : ℝ) (i : ℕ) (g : Phase → ℝ) (D : PositiveFamily) : PositiveFamily :=
  fun V _ mk π' ψ => ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1),
    ENNReal.ofReal (activity Q.ε ^ j / j.factorial) *
      ∑' x : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j) × List ((V ⊕ Fin j) × (V ⊕ Fin j) × Bool),
        if IsLayerList Q x.2.2 ∧ (∀ l, ∃ a : V, blocksOf x.2.2 l (.inl a)) ∧
            (x.1 ⊔ blocksOf x.2.2).comap Sum.inl = π' ∧ ∀ a, ¬ IsFree x.2.1 (x.1 ⊔ blocksOf x.2.2) a then
          typedMajorant g D (V ⊕ Fin j) (freshMark mk) x.1 x.2.1 fun X =>
            if ∃ ts F, Passes Q.ε Q.τ x.2.2 (fun l => (X l).1) ts F then
              ψ (dropSpeeds mk fun a => mergeSpeeds (X (.inl a))
                (listOutput Q.ε Q.τ (localTime Q.τ i u) (localTime Q.τ i w) x.2.2 (fun l => (X l).1) (.inl a)))
            else 0
        else 0

open Classical in
/-- The positive majorant of the dependent part at the interface `i`. -/
noncomputable def majorant (ε T : ℝ) (Γ L : ℕ) (u w : ℝ) (g : ℕ → Phase → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) :
    ℕ → PositiveFamily
  | 0 => fun V _ mk π ψ => if ∃ l, mk l = false ∧ IsAlone π l then 0 else
      ∫⁻ z, ENNReal.ofReal |blockDensity (fun _ => g 0) c π z| *
        ψ (dropSpeeds mk fun l => (z l, norm3 (z l).2, 0)) ∂(phaseVolume V)
  | i + 1 => stepMajorant (slabOf ε T Γ L i) u w i (g i) (majorant ε T Γ L u w g c i)

namespace MajorantAux

/-! ### Forgetting the phase points at the observation times -/

/-- The states, largest speeds and marks. -/
def speeds {V : Type} {m : ℕ} (X : V → Marked m) (l : V) : Phase × ℝ × ℝ := ((X l).1, (X l).2.2)

theorem measurable_speeds {V : Type} [Finite V] {m : ℕ} : Measurable (speeds (V := V) (m := m)) := by
  unfold speeds
  fun_prop

theorem measurable_dropSpeeds {V : Type} [Finite V] (mk : V → Bool) : Measurable (dropSpeeds mk) := by
  refine Measurable.of_eval fun l => ?_
  unfold dropSpeeds
  split_ifs <;> fun_prop

theorem speeds_dropRecords {V : Type} {m : ℕ} (mk : V → Bool) (X : V → Marked m) :
    speeds (dropRecords mk X) = dropSpeeds mk (speeds X) := by
  funext l
  unfold speeds dropRecords dropSpeeds
  split_ifs <;> rfl

/-- The states and records after one layer, without the phase points at the observation times. -/
theorem speeds_layerEvolve {W : Type} [Finite W] {m : ℕ} (Q : Slab) (O : Observation m) (i : ℕ) (y : Layer W)
    (X : W → Marked m) (l : W) : speeds (layerEvolve Q O i y X) l = mergeSpeeds (speeds X l)
      (Q.layerFlow y (fun k => (X k).1) Q.τ l, (layerRecord Q O i y (fun k => (X k).1) l).2) := by
  unfold speeds
  rw [layerEvolve_eq]
  rfl

/-! ### One layer -/

open Classical in
/-- The test function `ψ` after the contacts `ℓ` of slab `i`, zero if these contacts do not happen. -/
noncomputable def contactTest (Q : Slab) (u w : ℝ) (i : ℕ) {V : Type} {j : ℕ} (mk : V → Bool)
    (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞) (ℓ : List ((V ⊕ Fin j) × (V ⊕ Fin j) × Bool))
    (X : V ⊕ Fin j → Phase × ℝ × ℝ) : ℝ≥0∞ :=
  if ∃ ts F, Passes Q.ε Q.τ ℓ (fun l => (X l).1) ts F then
    ψ (dropSpeeds mk fun a => mergeSpeeds (X (.inl a))
      (listOutput Q.ε Q.τ (localTime Q.τ i u) (localTime Q.τ i w) ℓ (fun l => (X l).1) (.inl a)))
  else 0

theorem measurable_mergeSpeeds {α : Type*} [MeasurableSpace α] {f g : α → Phase × ℝ × ℝ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => mergeSpeeds (f x) (g x) := by
  unfold mergeSpeeds
  fun_prop

theorem measurable_contactTest (Q : Slab) (u w : ℝ) (i : ℕ) {V : Type} [Finite V] {j : ℕ} (mk : V → Bool)
    {ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞} (hψ : Measurable ψ) (ℓ : List ((V ⊕ Fin j) × (V ⊕ Fin j) × Bool)) :
    Measurable (contactTest Q u w i mk ψ ℓ) := by
  classical
  have hph : Measurable fun (X : V ⊕ Fin j → Phase × ℝ × ℝ) l => (X l).1 := by fun_prop
  unfold contactTest
  refine Measurable.ite (hph (measurableSet_passes Q.ε Q.τ ℓ)) (hψ.comp ((measurable_dropSpeeds mk).comp ?_))
    measurable_const
  exact Measurable.of_eval fun a => measurable_mergeSpeeds (measurable_pi_apply _)
    ((measurable_listOutput _ _ _ _ ℓ _).comp hph)

open Classical in
/-- The weight of a layer, applied to `ψ`, is at most the sum of `contactTest` over the lists of this layer. -/
theorem layer_le_contactTest (hTR : TruncatedFlowRegular) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hΛ : 1 ≤ Q.Λ)
    {m : ℕ} {O : Observation m} (hO : O.start ≤ O.stop) (i : ℕ) {V : Type} [Finite V] {j : ℕ} (mk : V → Bool)
    (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞) (y : Layer (V ⊕ Fin j)) {ν : Charge (V ⊕ Fin j → Marked m)}
    (hν : ν.map (fun p l => (p.1 l).1) ≪ phaseVolume (V ⊕ Fin j)) :
    ∀ᵐ p ∂ν, ENNReal.ofReal |(Q.layerWeight y (fun l => (p.1 l).1) : ℝ)| *
        ψ (speeds (dropRecords mk fun a => layerEvolve Q O i y p.1 (.inl a))) ≤
      ∑' ℓ, if FitsLayer Q y ℓ then contactTest Q O.start O.stop i mk ψ ℓ (speeds p.1) else 0 := by
  filter_upwards [ae_phases hν (layer_le hTR hε hτ hΛ hO i y)] with p hp
  refine le_trans (le_of_eq ?_)
    ((hp fun Y => ψ (dropSpeeds mk fun a => mergeSpeeds (speeds p.1 (.inl a)) (Y (.inl a)))).trans
      (ENNReal.tsum_le_tsum fun ℓ => ?_))
  · rw [speeds_dropRecords]
    congr 3
  · unfold contactTest
    by_cases h1 : FitsLayer Q y ℓ
    · by_cases h2 : ∃ ts F, Passes Q.ε Q.τ ℓ (fun l => (speeds p.1 l).1) ts F
      · rw [ite_eq_left ⟨h1, by convert h2; rfl⟩, ite_eq_left h1, ite_eq_left h2]
        exact le_rfl
      · rw [ite_eq_right fun h => h2 (by convert h.2; rfl)]
        exact zero_le
    · rw [ite_eq_right fun h => h1 h.1]
      exact zero_le

theorem lintegral_tsum_ite {α Λ : Type*} [MeasurableSpace α] [Countable Λ] {ν : Measure α} (fits : Λ → Prop)
    [DecidablePred fits] {F : Λ → α → ℝ≥0∞} (hF : ∀ ℓ, AEMeasurable (F ℓ) ν) :
    ∫⁻ p, ∑' ℓ, (if fits ℓ then F ℓ p else 0) ∂ν = ∑' ℓ, if fits ℓ then ∫⁻ p, F ℓ p ∂ν else 0 := by
  rw [lintegral_tsum fun ℓ => ?_]
  · refine tsum_congr fun ℓ => ?_
    split_ifs
    · rfl
    · exact lintegral_zero
  · split_ifs
    · exact hF ℓ
    · exact aemeasurable_const

open Classical in
/-- **One layer.** The variation of the image of a charge under a layer. -/
theorem push_layer_le (hTR : TruncatedFlowRegular) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hΛ : 1 ≤ Q.Λ)
    {m : ℕ} {O : Observation m} (hO : O.start ≤ O.stop) (i : ℕ) {V : Type} [Finite V] {j : ℕ} (mk : V → Bool)
    {ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞} (hψ : Measurable ψ) (y : Layer (V ⊕ Fin j)) {ν : Charge (V ⊕ Fin j → Marked m)}
    (hν : ν.map (fun p l => (p.1 l).1) ≪ phaseVolume (V ⊕ Fin j)) :
    ∫⁻ p, ψ (speeds p.1) ∂(ν.push (fun X => (Q.layerWeight y fun l => (X l).1 : ℝ))
        fun X => dropRecords mk fun a => layerEvolve Q O i y X (.inl a)) ≤
      ∑' ℓ, if FitsLayer Q y ℓ then ∫⁻ p, contactTest Q O.start O.stop i mk ψ ℓ (speeds p.1) ∂ν else 0 := by
  have hF : ∀ ℓ, AEMeasurable (fun p : (V ⊕ Fin j → Marked m) × ℤˣ =>
      contactTest Q O.start O.stop i mk ψ ℓ (speeds p.1)) ν := fun ℓ =>
    ((measurable_contactTest Q O.start O.stop i mk hψ ℓ).comp (measurable_speeds.comp measurable_fst)).aemeasurable
  have hΨ : Measurable fun X : V → Marked m => ψ (speeds X) := hψ.comp measurable_speeds
  refine (lintegral_push_layer hTR hε hτ hO i mk y hν hΨ).le.trans ?_
  refine (lintegral_mono_ae (layer_le_contactTest hTR hε hτ hΛ hO i mk ψ y hν)).trans ?_
  exact (lintegral_tsum_ite (FitsLayer Q y) hF).le

/-! ### The layer of a list -/

/-- A list of contacts determines its layer. -/
theorem fitsLayer_unique {W : Type} {Q : Slab} {y y' : Layer W} {ℓ : List (W × W × Bool)} (h : FitsLayer Q y ℓ)
    (h' : FitsLayer Q y' ℓ) : y = y' := by
  obtain ⟨B, C⟩ := y
  obtain ⟨B', C'⟩ := y'
  obtain rfl : B = B' := Setoid.ext fun a b => (h.blocks a b).symm.trans (h'.blocks a b)
  congr 1
  funext q
  refine Setoid.ext fun a b => ?_
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, rfl⟩ := b
  have h1 := h.clusters a b
  have h2 := h'.clusters a b
  constructor
  · intro hab
    exact (h2.1 (h1.2 ⟨ha, hab⟩)).2
  · intro hab
    exact (h1.1 (h2.2 ⟨ha, hab⟩)).2

theorem blocksOf_eq {W : Type} {Q : Slab} {y : Layer W} {ℓ : List (W × W × Bool)} (h : FitsLayer Q y ℓ) :
    blocksOf ℓ = y.1 := Setoid.ext h.blocks

theorem rooted_of_fits {V J : Type} {Q : Slab} {y : Layer (V ⊕ J)} {ℓ : List ((V ⊕ J) × (V ⊕ J) × Bool)}
    (h : FitsLayer Q y ℓ) (hy : y.IsRooted) (l : V ⊕ J) : ∃ a : V, blocksOf ℓ l (.inl a) := by
  obtain ⟨a, ha⟩ := hy (Quotient.mk y.1 l)
  rw [blocksOf_eq h]
  exact ⟨a, y.1.symm (Quotient.exact ha)⟩

open Classical in
/-- Each list belongs to at most one layer, so the sum over the layers and their lists is a sum over lists. -/
theorem tsum_layers_le {Y Λ : Type*} (fits : Y → Λ → Prop) (huniq : ∀ y y' ℓ, fits y ℓ → fits y' ℓ → y = y')
    (cond : Y → Prop) (cond' : Λ → Prop) [DecidablePred cond] [DecidablePred cond']
    (hcond : ∀ y ℓ, cond y → fits y ℓ → cond' ℓ) (A : Λ → ℝ≥0∞) (a : Y → ℝ≥0∞)
    (ha : ∀ y, a y ≤ if cond y then ∑' ℓ, if fits y ℓ then A ℓ else 0 else 0) :
    ∑' y, a y ≤ ∑' ℓ, if cond' ℓ then A ℓ else 0 := by
  calc ∑' y, a y ≤ ∑' y, ∑' ℓ, if cond y ∧ fits y ℓ then A ℓ else 0 := ENNReal.tsum_le_tsum fun y => (ha y).trans (by
        split_ifs with h
        · simp only [h, true_and, le_refl]
        · exact zero_le)
    _ = ∑' ℓ, ∑' y, if cond y ∧ fits y ℓ then A ℓ else 0 := ENNReal.tsum_comm
    _ ≤ ∑' ℓ, if cond' ℓ then A ℓ else 0 := ENNReal.tsum_le_tsum fun ℓ => by
        by_cases h : ∃ y, cond y ∧ fits y ℓ
        · obtain ⟨y, hy, hf⟩ := h
          rw [tsum_eq_single y fun y' hy' => ite_eq_right fun h' => hy' (huniq _ _ _ h'.2 hf), ite_eq_left ⟨hy, hf⟩,
            ite_eq_left (hcond y ℓ hy hf)]
        · rw [ENNReal.tsum_eq_zero.2 fun y => ite_eq_right fun h' => h ⟨y, h'⟩]
          exact zero_le

/-! ### Independent labels -/

/-- A bound of the dependent part gives a bound of its product with the independent labels. -/
theorem typedCharge_le {m : ℕ} {g : Phase → ℝ} (hg : Measurable g) {ν : Family m} {D : PositiveFamily}
    (hfin : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V), SFinite (ν V mk π))
    (hle : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞), Measurable ψ →
      ∫⁻ p, ψ (speeds p.1) ∂(ν V mk π) ≤ D V mk π ψ)
    (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V) {ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞}
    (hψ : Measurable ψ) :
    ∫⁻ p, ψ (speeds p.1) ∂(typedCharge g ν V mk π I) ≤ typedMajorant g D V mk π I ψ := by
  classical
  by_cases hI : ∀ l ∈ I, mk l = false ∧ IsAlone π l
  · rw [lintegral_typedCharge (Ψ := fun X => ψ (speeds X)) hg ν V mk π I hI (hfin _ _ _) (hψ.comp measurable_speeds)]
    unfold typedMajorant
    rw [ite_eq_left hI]
    refine lintegral_mono fun z => mul_le_mul_right ?_ _
    refine le_trans (le_of_eq ?_) (hle {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)
      (fun X => ψ fun l => if h : l ∈ I then (z ⟨l, h⟩, 0) else X ⟨l, h⟩)
      (hψ.comp ((measurable_insert I).comp (measurable_const.prodMk measurable_id))))
    refine lintegral_congr fun p => congrArg ψ ?_
    funext l
    unfold speeds
    dsimp only
    split_ifs <;> rfl
  · unfold typedCharge
    rw [ite_eq_right hI, lintegral_zero_measure]
    exact zero_le

/-! ### One slab -/

open Classical in
theorem lintegral_stepCharge {m : ℕ} (Q : Slab) (O : Observation m) (i : ℕ) (ν : TypedFamily m) (V : Type) [Finite V]
    (mk : V → Bool) (π' : Setoid V) (I' : Set V) (Ψ : (V → Marked m) × ℤˣ → ℝ≥0∞) :
    ∫⁻ p, Ψ p ∂(stepCharge Q O i ν V mk π' I') = ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1),
      ENNReal.ofReal (activity Q.ε ^ j / j.factorial) *
        ∑' x : Setoid (V ⊕ Fin j) × Set (V ⊕ Fin j) × Layer (V ⊕ Fin j),
          if x.2.2.IsRooted ∧ (x.1 ⊔ x.2.2.1).comap Sum.inl = π' ∧ {a | IsFree x.2.1 (x.1 ⊔ x.2.2.1) a} = I' then
            ∫⁻ p, Ψ p ∂((ν (V ⊕ Fin j) (freshMark mk) x.1 x.2.1).push
              (fun X => (Q.layerWeight x.2.2 fun l => (X l).1 : ℝ))
              fun X => dropRecords mk fun a => layerEvolve Q O i x.2.2 X (.inl a))
          else 0 := by
  unfold stepCharge
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  refine congrArg _ (tsum_congr fun x => ?_)
  split_ifs
  · rfl
  · exact lintegral_zero_measure _

open Classical in
/-- **One slab.** A bound of the dependent part is carried through a slab by `stepMajorant`. -/
theorem stepCharge_le (hTR : TruncatedFlowRegular) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hΛ : 1 ≤ Q.Λ)
    {m : ℕ} {O : Observation m} (hO : O.start ≤ O.stop) (i : ℕ) {g : Phase → ℝ} {ν : TypedFamily m} {D : PositiveFamily}
    (hreg : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V),
      (ν V mk π I).map (fun p l => (p.1 l).1) ≪ phaseVolume V)
    (hle : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V) (ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞),
      Measurable ψ → ∫⁻ p, ψ (speeds p.1) ∂(ν V mk π I) ≤ typedMajorant g D V mk π I ψ)
    (V : Type) [Finite V] (mk : V → Bool) (π' : Setoid V) {ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ p, ψ (speeds p.1) ∂(stepCharge Q O i ν V mk π' ∅) ≤ stepMajorant Q O.start O.stop i g D V mk π' ψ := by
  rw [lintegral_stepCharge]
  unfold stepMajorant
  refine Finset.sum_le_sum fun j _ => mul_le_mul_right ?_ _
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun π => ?_
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun I => ?_
  refine tsum_layers_le (FitsLayer Q) (fun _ _ _ => fitsLayer_unique)
    (fun y => y.IsRooted ∧ (π ⊔ y.1).comap Sum.inl = π' ∧ {a | IsFree I (π ⊔ y.1) a} = ∅) _ ?_ _ _ fun y => ?_
  · rintro y ℓ ⟨h1, h2, h3⟩ hf
    refine ⟨hf.isLayerList, rooted_of_fits hf h1, ?_, fun a ha => ?_⟩
    · rwa [blocksOf_eq hf]
    · rw [blocksOf_eq hf] at ha
      exact eq_empty_iff_forall_notMem.1 h3 a ha
  · dsimp only
    split_ifs
    · refine (push_layer_le hTR hε hτ hΛ hO i mk hψ y (hreg _ _ _ _)).trans (ENNReal.tsum_le_tsum fun ℓ => ?_)
      split_ifs
      · exact hle _ _ _ _ _ (measurable_contactTest Q _ _ i mk hψ ℓ)
      · exact le_rfl
    · exact le_rfl

/-! ### Time zero -/

theorem initialCharge_le {m : ℕ} {g : Phase → ℝ} (hg : Measurable g) {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}
    (hc : ∀ h, Measurable (c h)) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V)
    {ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞} (hψ : Measurable ψ) (h : ¬ ∃ l, mk l = false ∧ IsAlone π l) :
    ∫⁻ p, ψ (speeds p.1) ∂(initialCharge (m := m) g c V mk π) =
      ∫⁻ z, ENNReal.ofReal |blockDensity (fun _ => g) c π z| *
        ψ (dropSpeeds mk fun l => (z l, norm3 (z l).2, 0)) ∂(phaseVolume V) := by
  have hw := measurable_blockDensity hg hc π
  have hf : Measurable fun (z : V → Phase) l => ((z l, firstRecord (z l)) : Marked m) := by
    refine Measurable.of_eval fun l => (measurable_pi_apply l).prodMk ?_
    unfold firstRecord
    exact (Measurable.of_eval fun _ => measurable_pi_apply l).prodMk
      ((measurable_speed (measurable_pi_apply l).snd).prodMk measurable_const)
  have hF := (measurable_dropRecords mk).comp hf
  have hψ' : Measurable fun q : (V → Marked m) × ℤˣ => ψ (speeds q.1) :=
    hψ.comp (measurable_speeds.comp measurable_fst)
  unfold initialCharge
  rw [ite_eq_right h]
  refine (lintegral_map hψ' (hF.prodMk (measurable_signOf.comp hw))).trans
    ((lintegral_withDensity_eq_lintegral_mul _ (measurable_norm.comp hw).ennreal_ofReal
      (hψ.comp (measurable_speeds.comp hF))).trans (lintegral_congr fun z => ?_))
  exact congrArg (fun Y => ENNReal.ofReal |blockDensity (fun _ => g) c π z| * ψ Y) (speeds_dropRecords mk _)

end MajorantAux

open MajorantAux

/-- **Absolute values.** The variation of the dependent part, as a measure on states, largest speeds and marks, is at
most the majorant. -/
theorem dependent_le_majorant (hTR : TruncatedFlowRegular) {m : ℕ} {ε T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L : ℕ}
    {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) {i : ℕ} (hi : i ≤ L) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V)
    {ψ : (V → Phase × ℝ × ℝ) → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ p, ψ (fun l => ((p.1 l).1, (p.1 l).2.2)) ∂(dependent ε T Γ L O g c i V mk π) ≤
      majorant ε T Γ L O.start O.stop g c i V mk π ψ := by
  change ∫⁻ p, ψ (speeds p.1) ∂(dependent ε T Γ L O g c i V mk π) ≤ _
  induction i generalizing V with
  | zero =>
    unfold dependent majorant
    by_cases h : ∃ l, mk l = false ∧ IsAlone π l
    · unfold initialCharge
      rw [ite_eq_left h, lintegral_zero_measure]
      exact zero_le
    · rw [ite_eq_right h]
      exact (initialCharge_le (hD.independent.1 0 hi) hD.cumulant.measurable V mk π hψ h).le
  | succ i ih =>
    have hi' : i ≤ L := (Nat.le_succ i).trans hi
    have hτ : 0 < (slabOf ε T Γ L i).τ := div_pos hD.time_pos (Nat.cast_pos.2 hD.slabs_pos)
    have hΛ : 1 ≤ (slabOf ε T Γ L i).Λ := Nat.one_le_pow _ _ (one_pos.trans_le (one_le_two.trans hD.log_large))
    unfold dependent majorant
    refine stepCharge_le hTR (Q := slabOf ε T Γ L i) hD.eps_pos hτ hΛ hO.start_le i
      (typedCharge_good hTR hD hO hi').regular (fun V _ mk π I ψ hψ => ?_) V mk π hψ
    refine typedCharge_le (hD.independent.1 i hi') (fun V _ mk π => ?_) (fun V _ mk π ψ hψ => ih hi' V mk π hψ)
      V mk π I hψ
    have := dependent_finite hTR hD hO hi' V mk π
    infer_instance

end HardSphereFluctuations.Proofs.Kinetic
