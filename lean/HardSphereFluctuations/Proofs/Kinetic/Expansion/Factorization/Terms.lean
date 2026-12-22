-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabTests
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization.Charges
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization.LayerMaps
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization.Size

@[expose] public section

/-!
# One summand of a slab

A summand is the weighted image of a charge on the configurations of all labels `W` under the evolution of one layer,
seen at the roots. The roots are the values of an injective map `r : V → W`. This file proves that a summand is finite, has
no mass on null sets of phase points, does not depend on the names of the labels, and splits on a disjoint union.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorizationAux

open scoped ENNReal
open MeasureTheory Set Filter

variable {V V' W W' W₁ W₂ V₁ V₂ : Type} [Finite V] [Finite V'] [Finite W] [Finite W'] [Finite W₁] [Finite W₂] [Finite V₁]
  [Finite V₂] {m : ℕ} {Q : Slab}

/-! ### Charges without mass on null sets of phase points -/

/-- A finite charge whose phase points have no mass on null sets. -/
structure Tame (ν : Charge (W → Marked m)) : Prop where
  finite : IsFiniteMeasure ν
  regular : ν.map (fun p l => (p.1 l).1) ≪ phaseVolume W

omit [Finite W] in
theorem measurable_phases : Measurable fun (p : (W → Marked m) × ℤˣ) l => (p.1 l).1 :=
  Measurable.of_eval fun l => measurable_fst.comp ((measurable_pi_apply l).comp measurable_fst)

theorem Tame.ae {ν : Charge (W → Marked m)} (hν : Tame ν) {P : (W → Phase) → Prop} (h : ∀ᵐ x ∂(phaseVolume W), P x) :
    ∀ᵐ p ∂ν, P fun l => (p.1 l).1 := ae_of_ae_map measurable_phases.aemeasurable (hν.regular.ae_le h)

theorem Tame.aemeasurable {ν : Charge (W → Marked m)} (hν : Tame ν) {β : Type*} [MeasurableSpace β] {g : (W → Phase) → β}
    (h : AEMeasurable g (phaseVolume W)) : AEMeasurable (fun p : (W → Marked m) × ℤˣ => g fun l => (p.1 l).1) ν :=
  (h.mono_ac hν.regular).comp_measurable measurable_phases

/-! ### Weight and output -/

variable (Q) in
/-- The weight of a layer for marked configurations. -/
noncomputable def weight (𝓑 𝒞 : Setoid W) (X : W → Marked m) : ℝ := Q.layerWeight (mkLayer 𝓑 𝒞) fun l => (X l).1

variable (Q) in
/-- The state of the roots after the slab. -/
noncomputable def output (O : Observation m) (i : ℕ) (mk : V → Bool) (r : V → W) (𝓑 𝒞 : Setoid W) (X : W → Marked m) :
    V → Marked m := dropRecords mk fun a => layerEvolve Q O i (mkLayer 𝓑 𝒞) X (r a)

omit [Finite V] in
theorem dropRecords_true {mk : V → Bool} {X : V → Marked m} {l : V} (h : mk l = true) : dropRecords mk X l = X l :=
  ite_eq_left h

omit [Finite V] in
theorem dropRecords_false {mk : V → Bool} {X : V → Marked m} {l : V} (h : ¬ mk l = true) :
    dropRecords mk X l = ((X l).1, 0) := ite_eq_right h

omit [Finite V] [Finite V'] in
theorem dropRecords_congr {mk : V → Bool} {mk' : V' → Bool} {X : V → Marked m} {X' : V' → Marked m} {l : V} {l' : V'}
    (h : mk l = mk' l') (hX : X l = X' l') : dropRecords mk X l = dropRecords mk' X' l' := by
  by_cases hl : mk l = true
  · rw [dropRecords_true hl, dropRecords_true (h ▸ hl), hX]
  · rw [dropRecords_false hl, dropRecords_false (h ▸ hl), hX]

theorem ursell_bounded (U : Type) [Finite U] : ∃ C : ℤ, ∀ a : U → U → Prop, |ursell a| ≤ C := by
  obtain ⟨C, hC⟩ := (finite_range fun a : U → U → Prop => |ursell a|).bddAbove
  exact ⟨C, fun a => hC ⟨a, rfl⟩⟩

theorem blockWeight_bounded (𝒞 : Setoid W) : ∃ C : ℤ, ∀ X : W → Phase, |Q.blockWeight 𝒞 X| ≤ C := by
  classical
  obtain ⟨C, hC⟩ := ursell_bounded (Quotient 𝒞)
  refine ⟨C, fun X => ?_⟩
  unfold Slab.blockWeight
  split_ifs
  · exact hC _
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hC fun _ _ => False)

theorem weight_bounded (𝓑 𝒞 : Setoid W) : ∃ C : ℝ, ∀ X : W → Marked m, |weight Q 𝓑 𝒞 X| ≤ C := by
  have := Fintype.ofFinite (Quotient 𝓑)
  choose C hC using fun b : Quotient 𝓑 => blockWeight_bounded (Q := Q) (𝒞.comap (Subtype.val : ClassOf 𝓑 b → W))
  refine ⟨((∏ b, C b : ℤ) : ℝ), fun X => ?_⟩
  unfold weight
  rw [layerWeight_mk, finprod_eq_prod_of_fintype, ← Int.cast_abs, Finset.abs_prod]
  exact Int.cast_le.2 (Finset.prod_le_prod₀ (fun b _ => abs_nonneg _) fun b _ => hC b _)

theorem weight_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝓑 𝒞 : Setoid W)
    {ν : Charge (W → Marked m)} (hν : Tame ν) : AEMeasurable (fun p : (W → Marked m) × ℤˣ => weight Q 𝓑 𝒞 p.1) ν :=
  hν.aemeasurable (layerWeight_aemeasurable hTR hε hτ (mkLayer 𝓑 𝒞))

theorem measurable_mergeRecord (τ : ℝ) (O : Observation m) (i : ℕ) :
    Measurable fun p : Rec m × Rec m => mergeRecord τ O i p.1 p.2 := by
  unfold mergeRecord
  refine Measurable.prodMk (Measurable.of_eval fun k => ?_) (by fun_prop)
  by_cases h : i * τ < O.times k ∧ O.times k ≤ (i + 1) * τ
  · simp only [h]
    exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
  · simp only [h]
    exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)

variable {O : Observation m} {i : ℕ}

theorem layerEvolve_mk (𝓑 𝒞 : Setoid W) (X : W → Marked m) (l : W) : layerEvolve Q O i (mkLayer 𝓑 𝒞) X l =
    (Q.layerFlow (mkLayer 𝓑 𝒞) (fun k => (X k).1) Q.τ l, mergeRecord Q.τ O i (X l).2
      (slabRecord Q O i (fun k : Nest 𝓑 𝒞 l => (X k.1.1).1) ⟨⟨l, rfl⟩, rfl⟩)) := rfl

theorem layerEvolve_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hO : O.start ≤ O.stop)
    (𝓑 𝒞 : Setoid W) {ν : Charge (W → Marked m)} (hν : Tame ν) (l : W) :
    AEMeasurable (fun p : (W → Marked m) × ℤˣ => layerEvolve Q O i (mkLayer 𝓑 𝒞) p.1 l) ν := by
  simp only [layerEvolve_mk]
  have h1 : AEMeasurable (fun p : (W → Marked m) × ℤˣ =>
      Q.layerFlow (mkLayer 𝓑 𝒞) (fun k => (p.1 k).1) Q.τ) ν :=
    hν.aemeasurable (layerFlow_regular hTR hε hτ (mkLayer 𝓑 𝒞) ⟨hτ.le, le_rfl⟩).1
  have h2 : AEMeasurable (fun x : W → Phase =>
      slabRecord Q O i (fun k : Nest 𝓑 𝒞 l => x k.1.1) ⟨⟨l, rfl⟩, rfl⟩) (phaseVolume W) :=
    aemeasurable_restrict (f := fun k : Nest 𝓑 𝒞 l => k.1.1) (Subtype.val_injective.comp Subtype.val_injective)
      (slabRecord_aemeasurable hTR hε hτ hO i _)
  have h3 : Measurable fun p : (W → Marked m) × ℤˣ => (p.1 l).2 :=
    measurable_snd.comp ((measurable_pi_apply l).comp measurable_fst)
  exact ((measurable_pi_apply l).comp_aemeasurable h1).prodMk
    ((measurable_mergeRecord Q.τ O i).comp_aemeasurable (h3.aemeasurable.prodMk (hν.aemeasurable h2)))

theorem output_aemeasurable (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hO : O.start ≤ O.stop)
    (mk : V → Bool) (r : V → W) (𝓑 𝒞 : Setoid W) {ν : Charge (W → Marked m)} (hν : Tame ν) :
    AEMeasurable (fun p : (W → Marked m) × ℤˣ => output Q O i mk r 𝓑 𝒞 p.1) ν := by
  refine AEMeasurable.of_eval fun a => ?_
  have h := layerEvolve_aemeasurable (i := i) hTR hε hτ hO 𝓑 𝒞 hν (r a)
  unfold output
  by_cases ha : mk a = true
  · simpa only [dropRecords_true ha] using h
  · simp only [dropRecords_false ha]
    exact (measurable_fst.comp_aemeasurable h).prodMk aemeasurable_const

/-- One summand of a slab. -/
noncomputable def term (Q : Slab) (O : Observation m) (i : ℕ) (mk : V → Bool) (r : V → W) (𝓑 𝒞 : Setoid W)
    (ν : Charge (W → Marked m)) : Charge (V → Marked m) := ν.push (weight Q 𝓑 𝒞) (output Q O i mk r 𝓑 𝒞)

omit [Finite V] in
theorem term_finite (mk : V → Bool) (r : V → W) (𝓑 𝒞 : Setoid W) {ν : Charge (W → Marked m)} (hν : Tame ν) :
    IsFiniteMeasure (term Q O i mk r 𝓑 𝒞 ν) := by
  have := hν.finite
  obtain ⟨C, hC⟩ := weight_bounded (Q := Q) (m := m) 𝓑 𝒞
  exact push_finite hC

omit [Finite V] in
theorem output_phase (mk : V → Bool) (r : V → W) (𝓑 𝒞 : Setoid W) (X : W → Marked m) (a : V) :
    (output Q O i mk r 𝓑 𝒞 X a).1 = Q.layerFlow (mkLayer 𝓑 𝒞) (fun k => (X k).1) Q.τ (r a) := by
  unfold output dropRecords
  split_ifs <;> rfl

/-- The phase points of a summand have no mass on null sets. -/
theorem term_regular (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hO : O.start ≤ O.stop)
    (mk : V → Bool) {r : V → W} (hr : Function.Injective r) (𝓑 𝒞 : Setoid W) {ν : Charge (W → Marked m)} (hν : Tame ν) :
    (term Q O i mk r 𝓑 𝒞 ν).map (fun p l => (p.1 l).1) ≪ phaseVolume V := by
  have hG := (image_aemeasurable (weight_aemeasurable hTR hε hτ 𝓑 𝒞 hν)
    (output_aemeasurable (i := i) hTR hε hτ hO mk r 𝓑 𝒞 hν)).mono_ac
      (withDensity_absolutelyContinuous _ fun p => ENNReal.ofReal |weight Q 𝓑 𝒞 p.1|)
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  have h1 : ∀ᵐ x ∂(phaseVolume W), (fun a => Q.layerFlow (mkLayer 𝓑 𝒞) x Q.τ (r a)) ∉ s := by
    have hflow := layerFlow_regular hTR hε hτ (mkLayer 𝓑 𝒞) (t := Q.τ) ⟨hτ.le, le_rfl⟩
    have h2 : ∀ᵐ y ∂(phaseVolume W), (fun a => y (r a)) ∉ s :=
      ae_restrict hr (P := fun y => y ∉ s) (measure_eq_zero_iff_ae_notMem.1 h0)
    exact ae_of_ae_map hflow.1 (hflow.2.ae_le h2)
  have h2 := (withDensity_absolutelyContinuous ν fun p => ENNReal.ofReal |weight Q 𝓑 𝒞 p.1|).ae_le (hν.ae h1)
  unfold term Charge.push
  rw [Measure.map_apply measurable_phases hs, Measure.map_apply_of_aemeasurable hG (measurable_phases hs),
    measure_eq_zero_iff_ae_notMem]
  filter_upwards [h2] with p hp hmem
  refine hp ?_
  have : (fun a => (output Q O i mk r 𝓑 𝒞 p.1 a).1) ∈ s := hmem
  simpa only [output_phase] using this

/-- A summand vanishes if there are too many labels. -/
theorem term_eq_zero (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hΛ : 1 ≤ Q.Λ) (mk : V → Bool)
    {r : V → W} {𝓑 : Setoid W} (𝒞 : Setoid W) (hroot : ∀ l, ∃ a, 𝓑 (r a) l)
    (hc : Nat.card V * ((Q.M - 1) * Q.Λ) < Nat.card W) {ν : Charge (W → Marked m)} (hν : Tame ν) :
    term Q O i mk r 𝓑 𝒞 ν = 0 := by
  refine push_eq_zero ?_
  filter_upwards [hν.ae (ae_layerWeight_eq_zero hTR hε hτ hΛ 𝒞 hroot hc)] with p hp
  simp [weight, hp]

/-! ### Renaming -/

theorem Tame.relabel (e : W' ≃ W) {ν : Charge (W → Marked m)} (hν : Tame ν) : Tame (Charge.relabel e.symm ν) := by
  have := hν.finite
  have hG : Measurable fun p : (W → Marked m) × ℤˣ => (p.1 ∘ e.symm.symm, p.2) :=
    (Measurable.of_eval fun l => (measurable_pi_apply (e l)).comp measurable_fst).prodMk measurable_snd
  refine ⟨by unfold Charge.relabel; infer_instance, ?_⟩
  unfold Charge.relabel
  rw [Measure.map_map measurable_phases hG]
  have h := restrict_quasiMeasurePreserving e.injective
  have h2 : (fun (p : (W' → Marked m) × ℤˣ) l => (p.1 l).1) ∘ (fun p : (W → Marked m) × ℤˣ => (p.1 ∘ e.symm.symm, p.2)) =
      (fun (X : W → Phase) b => X (e b)) ∘ fun (p : (W → Marked m) × ℤˣ) l => (p.1 l).1 := rfl
  rw [h2, ← Measure.map_map h.measurable measurable_phases]
  exact (hν.regular.map h.measurable).trans h.absolutelyContinuous

/-- **A summand does not depend on the names of the labels.** -/
theorem term_relabel (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hO : O.start ≤ O.stop)
    (mk : V → Bool) (r : V → W') (e : W' ≃ W) (𝓑 𝒞 : Setoid W) {ν : Charge (W → Marked m)} (hν : Tame ν) :
    term Q O i mk r (𝓑.comap e) (𝒞.comap e) (Charge.relabel e.symm ν) = term Q O i mk (e ∘ r) 𝓑 𝒞 ν := by
  have hrel : Charge.relabel e.symm ν = ν.map fun p => ((fun k => p.1 (e k)), p.2) := rfl
  have hν' := hν.relabel e
  rw [hrel] at hν' ⊢
  have hg : Measurable fun (X : W → Marked m) (k : W') => X (e k) :=
    Measurable.of_eval fun l => measurable_pi_apply (e l)
  have hw := weight_aemeasurable hTR hε hτ 𝓑 𝒞 hν
  have hf := output_aemeasurable (i := i) hTR hε hτ hO mk (e ∘ r) 𝓑 𝒞 hν
  have hw' := weight_aemeasurable hTR hε hτ (𝓑.comap e) (𝒞.comap e) hν'
  have hf' := output_aemeasurable (i := i) hTR hε hτ hO mk r (𝓑.comap e) (𝒞.comap e) hν'
  unfold term
  refine push_map hg hw hf hw' hf' ?_ fun X => ?_
  · filter_upwards [hν.ae (ae_goodLayer hTR hε hτ 𝓑 𝒞)] with p hp
    unfold weight
    rw [layerWeight_rename hε e hp]
  · unfold output
    congr 1
    funext a
    exact layerEvolve_local O i hε hτ e.injective (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (r a)
      (fun k _ => e.surjective k) X

omit [Finite V'] in
/-- The names of the roots. -/
theorem term_roots (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hO : O.start ≤ O.stop)
    (mk : V → Bool) (r : V → W) (e : V' ≃ V) (𝓑 𝒞 : Setoid W) {ν : Charge (W → Marked m)} (hν : Tame ν) :
    term Q O i (fun k => mk (e k)) (r ∘ e) 𝓑 𝒞 ν = Charge.relabel e.symm (term Q O i mk r 𝓑 𝒞 ν) :=
  (map_push (g := fun (Y : V → Marked m) (k : V') => Y (e k)) (Measurable.of_eval fun l => measurable_pi_apply (e l))
    (weight_aemeasurable hTR hε hτ 𝓑 𝒞 hν) (output_aemeasurable hTR hε hτ hO mk r 𝓑 𝒞 hν)).symm

/-! ### Products -/

/-- **A summand on a disjoint union is the product of the summands on the halves.** -/
theorem term_join (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hO : O.start ≤ O.stop)
    (mk₁ : V₁ → Bool) (mk₂ : V₂ → Bool) (r₁ : V₁ → W₁) (r₂ : V₂ → W₂) (𝓑₁ 𝒞₁ : Setoid W₁) (𝓑₂ 𝒞₂ : Setoid W₂)
    {ν₁ : Charge (W₁ → Marked m)} {ν₂ : Charge (W₂ → Marked m)} (hν₁ : Tame ν₁) (hν₂ : Tame ν₂)
    (hν : Tame (ν₁.join ν₂)) :
    term Q O i (Sum.elim mk₁ mk₂) (Sum.map r₁ r₂) (joinSetoid 𝓑₁ 𝓑₂) (joinSetoid 𝒞₁ 𝒞₂) (ν₁.join ν₂) =
      (term Q O i mk₁ r₁ 𝓑₁ 𝒞₁ ν₁).join (term Q O i mk₂ r₂ 𝓑₂ 𝒞₂ ν₂) := by
  have := hν₁.finite
  have := hν₂.finite
  refine push_join (weight_aemeasurable hTR hε hτ _ _ hν) (output_aemeasurable hTR hε hτ hO _ _ _ _ hν)
    (weight_aemeasurable hTR hε hτ _ _ hν₁) (output_aemeasurable hTR hε hτ hO _ _ _ _ hν₁)
    (weight_aemeasurable hTR hε hτ _ _ hν₂) (output_aemeasurable hTR hε hτ hO _ _ _ _ hν₂) ?_ fun X => ?_
  · filter_upwards [hν.ae (ae_goodLayer hTR hε hτ (joinSetoid 𝓑₁ 𝓑₂) (joinSetoid 𝒞₁ 𝒞₂))] with p hp
    unfold weight
    rw [layerWeight_join hε hp, Int.cast_mul]
  · funext a
    rcases a with a | a
    · have h := layerEvolve_local O i hε hτ (f := Sum.inl) Sum.inl_injective (𝓑 := joinSetoid 𝓑₁ 𝓑₂)
        (𝒞 := joinSetoid 𝒞₁ 𝒞₂) (𝓑' := 𝓑₁) (𝒞' := 𝒞₁) (fun _ _ => join_inl_inl.symm) (fun _ _ => join_inl_inl.symm)
        (r₁ a) (fun k hk => by
          rcases k with k | k
          · exact ⟨k, rfl⟩
          · exact absurd hk join_inr_inl) X
      exact dropRecords_congr (mk := Sum.elim mk₁ mk₂) (mk' := mk₁)
        (X := fun a => layerEvolve Q O i (mkLayer (joinSetoid 𝓑₁ 𝓑₂) (joinSetoid 𝒞₁ 𝒞₂)) X (Sum.map r₁ r₂ a))
        (X' := fun a => layerEvolve Q O i (mkLayer 𝓑₁ 𝒞₁) (fun k => X (.inl k)) (r₁ a)) (l := Sum.inl a) (l' := a)
        rfl h.symm
    · have h := layerEvolve_local O i hε hτ (f := Sum.inr) Sum.inr_injective (𝓑 := joinSetoid 𝓑₁ 𝓑₂)
        (𝒞 := joinSetoid 𝒞₁ 𝒞₂) (𝓑' := 𝓑₂) (𝒞' := 𝒞₂) (fun _ _ => join_inr_inr.symm) (fun _ _ => join_inr_inr.symm)
        (r₂ a) (fun k hk => by
          rcases k with k | k
          · exact absurd hk join_inl_inr
          · exact ⟨k, rfl⟩) X
      exact dropRecords_congr (mk := Sum.elim mk₁ mk₂) (mk' := mk₂)
        (X := fun a => layerEvolve Q O i (mkLayer (joinSetoid 𝓑₁ 𝓑₂) (joinSetoid 𝒞₁ 𝒞₂)) X (Sum.map r₁ r₂ a))
        (X' := fun a => layerEvolve Q O i (mkLayer 𝓑₂ 𝒞₂) (fun k => X (.inr k)) (r₂ a)) (l := Sum.inr a) (l' := a)
        rfl h.symm

end HardSphereFluctuations.Proofs.Kinetic.FactorizationAux
