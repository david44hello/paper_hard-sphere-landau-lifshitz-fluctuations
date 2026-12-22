-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Unfold.Classes

@[expose] public section

/-!
# Densities and integrals with additional lines

If lines are added that are alone in their initial blocks, the density gets one factor for each new line, and the
integral is an iterated integral over the new and the old lines.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.UnfoldAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

section Density

variable {A B Λ : Type} [Finite A] [Finite B] [Finite Λ] {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}

theorem symmetric_equiv (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) {n m : ℕ} (ρ : Fin n ≃ Fin m)
    (y : Fin m → Phase) : c n (y ∘ ρ) = c m y := by
  obtain rfl : n = m := by simpa using Fintype.card_congr ρ
  exact hc n ρ y

theorem onLabels_congr (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (f : A ≃ B) (z : B → Phase) :
    onLabels c (fun a => z (f a)) = onLabels c z := by
  unfold onLabels
  rw [← symmetric_equiv hc (((Finite.equivFin A).symm.trans f).trans (Finite.equivFin B))]
  congr 1
  funext k
  simp

omit [Finite A] [Finite B] [Finite Λ] in
theorem extend_equiv {e : B → Λ} (he : Function.Injective e) (P : Setoid B) :
    Equivalence fun x y : Λ => x = y ∨ ∃ a b, e a = x ∧ e b = y ∧ P a b where
  refl _ := Or.inl rfl
  symm := by
    rintro x y (rfl | ⟨a, b, ha, hb, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨b, a, hb, ha, P.symm' h⟩
  trans := by
    rintro x y z (rfl | ⟨a, b, ha, hb, h⟩) (rfl | ⟨b', d, hb', hd, h'⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨b', d, hb', hd, h'⟩
    · exact Or.inr ⟨a, b, ha, hb, h⟩
    · obtain rfl := he (hb'.trans hb.symm)
      exact Or.inr ⟨a, d, ha, hd, P.trans' h h'⟩

/-- The partition of the larger set in which the new lines are alone. -/
def extendBlock {e : B → Λ} (he : Function.Injective e) (P : Setoid B) : Setoid Λ := ⟨_, extend_equiv he P⟩

omit [Finite A] [Finite B] [Finite Λ] in
theorem extendBlock_iff {e : B → Λ} (he : Function.Injective e) (P : Setoid B) (x y : Λ) :
    extendBlock he P x y ↔ x = y ∨ ∃ a b, e a = x ∧ e b = y ∧ P a b := Iff.rfl

omit [Finite A] [Finite B] [Finite Λ] in
theorem extendBlock_range {e : B → Λ} (he : Function.Injective e) (P : Setoid B) (a b : B) :
    extendBlock he P (e a) (e b) ↔ P a b := by
  rw [extendBlock_iff]
  constructor
  · rintro (h | ⟨a', b', ha, hb, h⟩)
    · rw [he h]
    · rwa [← he ha, ← he hb]
  · exact fun h => Or.inr ⟨a, b, rfl, rfl, h⟩

omit [Finite A] [Finite B] [Finite Λ] in
theorem isAlone_extendBlock {e : B → Λ} (he : Function.Injective e) (P : Setoid B) (b : B) :
    IsAlone (extendBlock he P) (e b) ↔ IsAlone P b := by
  constructor
  · intro h k hk
    exact he (h (e k) ((extendBlock_range he P b k).2 hk))
  · rintro h k (hk | ⟨a', b', ha, rfl, hk⟩)
    · exact hk.symm
    · obtain rfl := he ha
      rw [h b' hk]

omit [Finite A] [Finite B] [Finite Λ] in
theorem isAlone_extendBlock_of_notMem {e : B → Λ} (he : Function.Injective e) (P : Setoid B) {l : Λ}
    (hl : l ∉ range e) : IsAlone (extendBlock he P) l := by
  rintro k (hk | ⟨a', _, ha, _, _⟩)
  · exact hk.symm
  · exact absurd ⟨a', ha⟩ hl

section Quotients

variable (e : A ⊕ B ≃ Λ) (P : Setoid B)

omit [Finite A] [Finite B] [Finite Λ] in
theorem inr_injective : Function.Injective fun b => e (.inr b) := e.injective.comp Sum.inr_injective

/-- The classes of the larger partition: the new lines and the old classes. -/
def classMap : A ⊕ Quotient P → Quotient (extendBlock (inr_injective e) P) :=
  Sum.elim (fun a => Quotient.mk _ (e (.inl a)))
    (Quotient.map (fun b => e (.inr b)) fun a b h => (extendBlock_range (inr_injective e) P a b).2 h)

omit [Finite A] [Finite B] [Finite Λ] in
theorem inl_notMem (a : A) : e (.inl a) ∉ range fun b => e (.inr b) := by
  rintro ⟨b, hb⟩
  exact Sum.inr_ne_inl (e.injective hb)

omit [Finite A] [Finite B] [Finite Λ] in
theorem classMap_bijective : Function.Bijective (classMap e P) := by
  constructor
  · rintro (a | q) (a' | q') h
    · have h1 := Quotient.exact h
      exact congrArg _ (Sum.inl_injective (e.injective
        (isAlone_extendBlock_of_notMem (inr_injective e) P (inl_notMem e a) _ h1).symm))
    · induction q' using Quotient.inductionOn with
      | h b =>
        have h1 := Quotient.exact h
        exact absurd (e.injective (isAlone_extendBlock_of_notMem (inr_injective e) P (inl_notMem e a) _ h1))
          Sum.inr_ne_inl
    · induction q using Quotient.inductionOn with
      | h b =>
        have h1 := Quotient.exact h.symm
        exact absurd (e.injective (isAlone_extendBlock_of_notMem (inr_injective e) P (inl_notMem e a') _ h1))
          Sum.inr_ne_inl
    · induction q using Quotient.inductionOn with
      | h b =>
        induction q' using Quotient.inductionOn with
        | h b' =>
          have h1 := Quotient.exact h
          exact congrArg _ (Quotient.sound ((extendBlock_range (inr_injective e) P b b').1 h1))
  · intro q
    induction q using Quotient.inductionOn with
    | h l =>
      obtain ⟨a | b, rfl⟩ := e.surjective l
      · exact ⟨.inl a, rfl⟩
      · exact ⟨.inr (Quotient.mk _ b), rfl⟩

/-- The labels of an old class. -/
noncomputable def classEquiv (b : B) : ClassOf P (Quotient.mk P b) ≃
    ClassOf (extendBlock (inr_injective e) P) (Quotient.mk _ (e (.inr b))) :=
  Equiv.ofBijective (fun k => ⟨e (.inr k.1),
      Quotient.sound ((extendBlock_range (inr_injective e) P k.1 b).2 (Quotient.exact k.2))⟩) <| by
    constructor
    · intro k k' h
      exact Subtype.ext (inr_injective e (congrArg Subtype.val h))
    · rintro ⟨l, hl⟩
      have h1 := Quotient.exact hl
      rcases h1 with h1 | ⟨a', b', rfl, hb, h1⟩
      · exact ⟨⟨b, rfl⟩, Subtype.ext h1.symm⟩
      · obtain rfl := inr_injective e hb
        exact ⟨⟨a', Quotient.sound h1⟩, rfl⟩

/-- **The density with new lines.** -/
theorem blockDensity_extend (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (G : Λ → Phase → ℝ)
    (z : Λ → Phase) : blockDensity G c (extendBlock (inr_injective e) P) z =
      (∏ᶠ a, G (e (.inl a)) (z (e (.inl a)))) *
        blockDensity (fun b => G (e (.inr b))) c P fun b => z (e (.inr b)) := by
  classical
  unfold blockDensity
  rw [← finprod_comp_equiv (Equiv.ofBijective _ (classMap_bijective e P))]
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite (Quotient P)
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    have huniq : ∀ k : ClassOf (extendBlock (inr_injective e) P) (Quotient.mk _ (e (.inl a))), k = ⟨e (.inl a), rfl⟩ :=
      fun k => Subtype.ext (isAlone_extendBlock_of_notMem (inr_injective e) P (inl_notMem e a) _
        (Setoid.symm' _ (Quotient.exact k.2)))
    have hsub : Subsingleton (ClassOf (extendBlock (inr_injective e) P) (Quotient.mk _ (e (.inl a)))) :=
      ⟨fun k k' => (huniq k).trans (huniq k').symm⟩
    change (if Subsingleton (ClassOf (extendBlock (inr_injective e) P) (Quotient.mk _ (e (.inl a)))) then _ else _) = _
    rw [ite_eq_left hsub]
    exact finprod_eq_single
      (fun l : ClassOf (extendBlock (inr_injective e) P) (Quotient.mk _ (e (.inl a))) => G l (z l))
      ⟨e (.inl a), rfl⟩ fun k hk => absurd (huniq k) hk
  · refine Finset.prod_congr rfl fun q _ => ?_
    induction q using Quotient.inductionOn with
    | h b =>
      change (if Subsingleton (ClassOf (extendBlock (inr_injective e) P) (Quotient.mk _ (e (.inr b)))) then
        ∏ᶠ l : ClassOf (extendBlock (inr_injective e) P) (Quotient.mk _ (e (.inr b))), G l (z l) else
        onLabels c fun l : ClassOf (extendBlock (inr_injective e) P) (Quotient.mk _ (e (.inr b))) => z l) = _
      refine if_congr (classEquiv e P b).symm.subsingleton_congr ?_ ?_
      · exact (finprod_comp_equiv (classEquiv e P b)).symm
      · exact (onLabels_congr hc (classEquiv e P b) fun l => z l).symm

end Quotients

end Density

/-! ### Integrals -/

section Integrals

variable {A B Λ : Type} [Finite A] [Finite B] [Finite Λ]

theorem phaseVolume_eq (V : Type) [Finite V] [h : Fintype V] : phaseVolume V = volume := by
  unfold phaseVolume
  rw [Subsingleton.elim (Fintype.ofFinite V) h]

theorem lintegral_relabel (e : B ≃ Λ) (f : (B → Phase) → ℝ≥0∞) :
    ∫⁻ z, f (fun b => z (e b)) ∂(phaseVolume Λ) = ∫⁻ y, f y ∂(phaseVolume B) := by
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite Λ
  rw [phaseVolume_eq, phaseVolume_eq]
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Λ => Phase) e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) fun z => f fun b => z (e b)
  rw [← h]
  refine lintegral_congr fun y => ?_
  congr 1
  funext b
  exact Equiv.piCongrLeft_apply_apply (fun _ : Λ => Phase) e y b

theorem lintegral_split (e : A ⊕ B ≃ Λ) {f : (Λ → Phase) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(phaseVolume Λ) =
      ∫⁻ a, ∫⁻ b, f (fun l => Sum.elim a b (e.symm l)) ∂(phaseVolume B) ∂(phaseVolume A) := by
  have h := lintegral_relabel e fun y => f fun l => y (e.symm l)
  simp only [Equiv.apply_symm_apply] at h
  rw [h]
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [phaseVolume_eq, phaseVolume_eq, phaseVolume_eq]
  have h2 := (volume_measurePreserving_sumPiEquivProdPi_symm fun _ : A ⊕ B => Phase).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) fun y => f fun l => y (e.symm l)
  rw [← h2, Measure.volume_eq_prod, lintegral_prod]
  · rfl
  · refine Measurable.aemeasurable (hf.comp (measurable_pi_iff.2 fun l => ?_))
    exact (measurable_pi_apply (e.symm l)).comp (MeasurableEquiv.measurable _)

end Integrals

end HardSphereFluctuations.Proofs.Kinetic.UnfoldAux
