-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Dependent.Charges

@[expose] public section

/-!
# The density at time zero

The product of the initial cumulants over the classes of a partition is integrable, does not depend on the names of the
labels, and is a product for a partition of a disjoint union.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.DependentAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Products over a disjoint union of labels -/

/-- The labels of a family over `Option ι`. -/
def sigmaOption {ι : Type} (W : Option ι → Type) : (Σ o, W o) ≃ W none ⊕ Σ i, W (some i) where
  toFun p := match p with
    | ⟨none, w⟩ => .inl w
    | ⟨some i, w⟩ => .inr ⟨i, w⟩
  invFun := Sum.elim (fun w => ⟨none, w⟩) fun p => ⟨some p.1, p.2⟩
  left_inv p := by rcases p with ⟨_ | i, w⟩ <;> rfl
  right_inv p := by rcases p with w | ⟨i, w⟩ <;> rfl

theorem integrable_sigma (ι : Type) [Finite ι] : ∀ (W : ι → Type) [∀ i, Finite (W i)] (F : ∀ i, (W i → Phase) → ℝ),
    (∀ i, Integrable (F i) (phaseVolume (W i))) →
      Integrable (fun z : (Σ i, W i) → Phase => ∏ᶠ i, F i fun w => z ⟨i, w⟩) (phaseVolume (Σ i, W i)) := by
  refine Finite.induction_empty_option (P := fun ι : Type => ∀ [Finite ι] (W : ι → Type) [∀ i, Finite (W i)]
    (F : ∀ i, (W i → Phase) → ℝ), (∀ i, Integrable (F i) (phaseVolume (W i))) →
      Integrable (fun z : (Σ i, W i) → Phase => ∏ᶠ i, F i fun w => z ⟨i, w⟩) (phaseVolume (Σ i, W i))) ?_ ?_ ?_ ι
  · intro ι κ e ih _ W _ F hF
    have : Finite ι := Finite.of_equiv κ e.symm
    have h := (measurePreserving_comp (Equiv.sigmaCongrLeft (β := W) e)).integrable_comp_of_integrable
      (ih (fun i => W (e i)) (fun i => F (e i)) fun i => hF (e i))
    refine h.congr (Eventually.of_forall fun z => ?_)
    exact finprod_comp_equiv e (f := fun k => F k fun w => z ⟨k, w⟩)
  · intro _ W _ F _
    have : IsFiniteMeasure (phaseVolume (Σ i, W i)) := by
      rw [phaseVolume_of_isEmpty]
      infer_instance
    simp only [finprod_of_isEmpty]
    exact integrable_const _
  · intro ι _ ih _ W _ F hF
    have h1 := (hF none).mul_prod (ih (fun i => W (some i)) (fun i => F (some i)) fun i => hF (some i))
    have h2 := measurePreserving_split.integrable_comp_of_integrable h1
    have h3 := (measurePreserving_comp (sigmaOption W).symm).integrable_comp_of_integrable h2
    refine h3.congr (Eventually.of_forall fun z => ?_)
    simp only [Function.comp_apply, finprod_eq_prod_of_fintype, Fintype.prod_option]
    rfl

theorem integrable_labels {g : Phase → ℝ} (hg : Integrable g) (V : Type) [Finite V] :
    Integrable (fun z : V → Phase => ∏ᶠ l, g (z l)) (phaseVolume V) := by
  let _ := Fintype.ofFinite V
  rw [phaseVolume_eq]
  simp only [finprod_eq_prod_of_fintype]
  exact Integrable.fintype_prod fun _ => hg

theorem measurable_labels {g : Phase → ℝ} (hg : Measurable g) (V : Type) [Finite V] :
    Measurable fun z : V → Phase => ∏ᶠ l, g (z l) := by
  let _ := Fintype.ofFinite V
  simp only [finprod_eq_prod_of_fintype]
  exact Finset.measurable_prod _ fun l _ => hg.comp (measurable_pi_apply l)

/-! ### One block -/

open Classical in
/-- The factor of one block of labels. -/
noncomputable def blockFactor (g : Phase → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (W : Type) [Finite W]
    (z : W → Phase) : ℝ :=
  if Subsingleton W then ∏ᶠ l, g (z l) else onLabels c z

variable {g : Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}

theorem blockDensity_eq {V : Type} [Finite V] (π : Setoid V) (z : V → Phase) :
    blockDensity (fun _ => g) c π z = ∏ᶠ q, blockFactor g c (ClassOf π q) fun l => z l := rfl

theorem onLabels_eq (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) {W : Type} [Finite W] {n : ℕ}
    (h : Nat.card W = n) (f : Fin n ≃ W) (z : W → Phase) : (c n fun k => z (f k)) = onLabels c z := by
  subst h
  have h1 := hc _ (f.trans (Finite.equivFin W)) fun k => z ((Finite.equivFin W).symm k)
  rw [onLabels, ← h1]
  congr 1
  funext k
  simp

theorem blockFactor_comp (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) {W W' : Type} [Finite W]
    [Finite W'] (e : W' ≃ W) (z : W → Phase) :
    (blockFactor g c W' fun k => z (e k)) = blockFactor g c W z := by
  unfold blockFactor
  rw [e.subsingleton_congr, finprod_comp_equiv e (f := fun l => g (z l)),
    ← onLabels_eq hc (Nat.card_congr e.symm) ((Finite.equivFin W').symm.trans e) z]
  rfl

theorem integrable_blockFactor (hg : Integrable g) (hc : ∀ h, Integrable (c h)) (W : Type) [Finite W] :
    Integrable (blockFactor g c W) (phaseVolume W) := by
  unfold blockFactor
  by_cases h : Subsingleton W
  · simp only [h, ite_true]
    exact integrable_labels hg W
  · simp only [h, ite_false]
    refine (measurePreserving_comp (Finite.equivFin W).symm).integrable_comp_of_integrable ?_
    rw [phaseVolume_eq]
    exact hc _

theorem measurable_blockFactor (hg : Measurable g) (hc : ∀ h, Measurable (c h)) (W : Type) [Finite W] :
    Measurable (blockFactor g c W) := by
  unfold blockFactor
  by_cases h : Subsingleton W
  · simp only [h, ite_true]
    exact measurable_labels hg W
  · simp only [h, ite_false]
    exact (hc _).comp (measurable_comp_left _)

/-! ### All blocks -/

section Blocks

variable {V V' V₁ V₂ : Type} [Finite V] [Finite V'] [Finite V₁] [Finite V₂]

theorem integrable_blockDensity (hg : Integrable g) (hc : ∀ h, Integrable (c h)) (π : Setoid V) :
    Integrable (blockDensity (fun _ => g) c π) (phaseVolume V) :=
  (measurePreserving_comp (Equiv.sigmaFiberEquiv (Quotient.mk π))).integrable_comp_of_integrable
    (integrable_sigma (Quotient π) (ClassOf π) (fun q => blockFactor g c (ClassOf π q)) fun _ =>
      integrable_blockFactor hg hc _)

theorem measurable_blockDensity (hg : Measurable g) (hc : ∀ h, Measurable (c h)) (π : Setoid V) :
    Measurable (blockDensity (fun _ => g) c π) := by
  let _ := Fintype.ofFinite (Quotient π)
  have h : blockDensity (fun _ => g) c π = fun z => ∏ q, blockFactor g c (ClassOf π q) fun l => z l := by
    funext z
    rw [blockDensity_eq, finprod_eq_prod_of_fintype]
  rw [h]
  exact Finset.measurable_prod _ fun q _ => (measurable_blockFactor hg hc _).comp (measurable_comp_left _)

/-- The classes of `π` are the fibres of a map `p`. -/
theorem blockDensity_of_fibres (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (π : Setoid V) {ι : Type}
    (p : V → ι) (hp : Function.Surjective p) (hπ : ∀ a b, π a b ↔ p a = p b) (z : V → Phase) :
    blockDensity (fun _ => g) c π z = ∏ᶠ i, blockFactor g c {l // p l = i} fun l => z l := by
  let E : Quotient π → ι := Quotient.lift p fun a b h => (hπ a b).1 h
  have hE : Function.Bijective E := by
    refine ⟨fun q q' => ?_, fun i => ?_⟩
    · induction q using Quotient.inductionOn
      induction q' using Quotient.inductionOn
      exact fun h => Quotient.sound ((hπ _ _).2 h)
    · obtain ⟨a, rfl⟩ := hp i
      exact ⟨Quotient.mk π a, rfl⟩
  rw [blockDensity_eq]
  refine finprod_eq_of_bijective E hE fun q => ?_
  induction q using Quotient.inductionOn with
  | h a =>
    exact blockFactor_comp hc (Equiv.subtypeEquivRight fun l => (Quotient.eq (r := π)).trans (hπ l a))
      fun l : {l // p l = p a} => z l

theorem blockDensity_comap (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (e : V' ≃ V) (π : Setoid V)
    (z : V → Phase) :
    (blockDensity (fun _ => g) c (π.comap e) fun k => z (e k)) = blockDensity (fun _ => g) c π z := by
  rw [blockDensity_of_fibres hc (π.comap e) (fun k => Quotient.mk π (e k))
    (Quotient.mk_surjective.comp e.surjective) (fun a b => (Quotient.eq (r := π)).symm), blockDensity_eq]
  refine finprod_congr fun q => ?_
  exact blockFactor_comp hc (e.subtypeEquiv fun k => Iff.rfl : {k // Quotient.mk π (e k) = q} ≃ ClassOf π q)
    fun l => z l

theorem blockDensity_sum (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (π₁ : Setoid V₁) (π₂ : Setoid V₂)
    (z₁ : V₁ → Phase) (z₂ : V₂ → Phase) :
    blockDensity (fun _ => g) c (sumSetoid π₁ π₂) (Sum.elim z₁ z₂) =
      blockDensity (fun _ => g) c π₁ z₁ * blockDensity (fun _ => g) c π₂ z₂ := by
  let _ := Fintype.ofFinite (Quotient π₁)
  let _ := Fintype.ofFinite (Quotient π₂)
  rw [blockDensity_of_fibres hc (sumSetoid π₁ π₂) (Sum.map (Quotient.mk π₁) (Quotient.mk π₂))
    (Quotient.mk_surjective.sumMap Quotient.mk_surjective), blockDensity_eq, blockDensity_eq]
  · simp only [finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun q _ => ?_
      let e : ClassOf π₁ q ≃ {l // Sum.map (Quotient.mk π₁) (Quotient.mk π₂) l = .inl q} :=
        Equiv.ofBijective (fun l => ⟨.inl l.1, congrArg Sum.inl l.2⟩)
          ⟨fun l l' h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), fun l => by
            obtain ⟨l | l, h⟩ := l
            · exact ⟨⟨l, Sum.inl_injective h⟩, rfl⟩
            · cases h⟩
      exact (blockFactor_comp hc e fun l => Sum.elim z₁ z₂ l.1).symm
    · refine Finset.prod_congr rfl fun q _ => ?_
      let e : ClassOf π₂ q ≃ {l // Sum.map (Quotient.mk π₁) (Quotient.mk π₂) l = .inr q} :=
        Equiv.ofBijective (fun l => ⟨.inr l.1, congrArg Sum.inr l.2⟩)
          ⟨fun l l' h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)), fun l => by
            obtain ⟨l | l, h⟩ := l
            · cases h
            · exact ⟨⟨l, Sum.inr_injective h⟩, rfl⟩⟩
      exact (blockFactor_comp hc e fun l => Sum.elim z₁ z₂ l.1).symm
  · rintro (a | a) (b | b)
    · exact ⟨fun h => by cases h with | inl h => exact congrArg Sum.inl (Quotient.sound h),
        fun h => .inl (Quotient.exact (Sum.inl_injective h))⟩
    · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · exact ⟨fun h => by cases h with | inr h => exact congrArg Sum.inr (Quotient.sound h),
        fun h => .inr (Quotient.exact (Sum.inr_injective h))⟩

end Blocks

end HardSphereFluctuations.Proofs.Kinetic.DependentAux
