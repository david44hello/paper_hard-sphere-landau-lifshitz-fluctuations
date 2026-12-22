-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Defs

@[expose] public section

/-!
# The integral over the translations of the components

When two components merge, the translation of one of them is replaced by the relative translation `y` of the two.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {ι : Type*} [DecidableEq ι]

lemma mergeComp_of_eq (l₀ : ι) {comp : ι → ι} {a b : ι} (h : comp a = comp b) : mergeComp l₀ comp a b = comp := by
  funext l
  simp only [mergeComp, removedComp, keptComp, h, ite_self]
  split_ifs with h1
  · exact h1.symm
  · rfl

/-- After the merger the two lines are in one component. -/
lemma mergeComp_eq (l₀ : ι) (comp : ι → ι) (a b : ι) : mergeComp l₀ comp a b a = mergeComp l₀ comp a b b := by
  simp only [mergeComp, removedComp, keptComp]
  split_ifs <;> simp_all

/-- Lines that are in one component stay in one component. -/
lemma mergeComp_congr (l₀ : ι) {comp : ι → ι} {l l' : ι} (h : comp l = comp l') (a b : ι) :
    mergeComp l₀ comp a b l = mergeComp l₀ comp a b l' := by
  simp only [mergeComp, h]

lemma removedComp_eq_or (l₀ : ι) (comp : ι → ι) (a b : ι) :
    removedComp l₀ comp a b = comp a ∨ removedComp l₀ comp a b = comp b := by
  unfold removedComp
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

variable [Fintype ι]

omit [Fintype ι] in
/-- The removed component is not the one of `l₀`, and it is different from the one that stays. -/
lemma removedComp_ne (l₀ : ι) {comp : ι → ι} {a b : ι} (h : comp a ≠ comp b) :
    removedComp l₀ comp a b ≠ comp l₀ ∧ removedComp l₀ comp a b ≠ keptComp l₀ comp a b := by
  unfold removedComp keptComp
  split_ifs with h1
  · exact ⟨h1 ▸ h, h⟩
  · exact ⟨h1, h.symm⟩

lemma removedComp_mem (l₀ : ι) {comp : ι → ι} {a b : ι} (h : comp a ≠ comp b) :
    removedComp l₀ comp a b ∈ freeComps l₀ comp := by
  refine Finset.mem_erase.2 ⟨(removedComp_ne l₀ h).1, ?_⟩
  rcases removedComp_eq_or l₀ comp a b with h1 | h1 <;> rw [h1] <;>
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The free components after a merger. -/
theorem freeComps_mergeComp (l₀ : ι) {comp : ι → ι} {a b : ι} (h : comp a ≠ comp b) :
    freeComps l₀ (mergeComp l₀ comp a b) = (freeComps l₀ comp).erase (removedComp l₀ comp a b) := by
  obtain ⟨h1, h2⟩ := removedComp_ne l₀ h
  have hk : ∃ x, comp x = keptComp l₀ comp a b := by
    unfold keptComp
    split_ifs
    · exact ⟨b, rfl⟩
    · exact ⟨a, rfl⟩
  have h0 : mergeComp l₀ comp a b l₀ = comp l₀ := ite_eq_right (Ne.symm h1)
  ext k
  simp only [freeComps, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, h0]
  constructor
  · rintro ⟨hk0, x, rfl⟩
    by_cases hx : comp x = removedComp l₀ comp a b
    · have : mergeComp l₀ comp a b x = keptComp l₀ comp a b := ite_eq_left hx
      rw [this] at hk0 ⊢
      exact ⟨h2.symm, hk0, hk⟩
    · have : mergeComp l₀ comp a b x = comp x := ite_eq_right hx
      rw [this] at hk0 ⊢
      exact ⟨hx, hk0, x, rfl⟩
  · rintro ⟨hkr, hk0, x, rfl⟩
    exact ⟨hk0, x, ite_eq_right hkr⟩

/-- A merger removes one free component. -/
theorem card_freeComps_mergeComp (l₀ : ι) {comp : ι → ι} {a b : ι} (h : comp a ≠ comp b) :
    (freeComps l₀ (mergeComp l₀ comp a b)).card + 1 = (freeComps l₀ comp).card := by
  rw [freeComps_mergeComp l₀ h, Finset.card_erase_add_one (removedComp_mem l₀ h)]

/-- There is no free component if and only if all lines are in one component. -/
theorem freeComps_eq_empty_iff (l₀ : ι) (comp : ι → ι) : freeComps l₀ comp = ∅ ↔ ∀ l, comp l = comp l₀ := by
  constructor
  · intro h l
    by_contra hne
    have : comp l ∈ freeComps l₀ comp :=
      Finset.mem_erase.2 ⟨hne, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    simp [h] at this
  · intro h
    refine Finset.eq_empty_of_forall_notMem fun k hk => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hk
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h2
    exact h1 (h x)

/-- At the start every line except `l₀` is a free component. -/
theorem card_freeComps_id (l₀ : ι) : (freeComps l₀ (id : ι → ι)).card + 1 = Fintype.card ι := by
  rw [freeComps, Finset.image_id, Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]

/-! ### Rules for `compIntegral` -/

section Rules

variable (l₀ : ι) (comp : ι → ι)

omit [DecidableEq ι] [Fintype ι] in
lemma measurable_translateBy (F : ι → Phase) : Measurable fun X : ι → Vec3 => translateBy comp X F := by
  unfold translateBy
  fun_prop

theorem compIntegral_mono {Φ Φ' : (ι → Phase) → ℝ≥0∞} (F : ι → Phase)
    (h : ∀ X, Φ (translateBy comp X F) ≤ Φ' (translateBy comp X F)) (X₀ : ι → Vec3) :
    compIntegral l₀ comp Φ F X₀ ≤ compIntegral l₀ comp Φ' F X₀ :=
  lmarginal_mono (fun X => h X) X₀

theorem compIntegral_const_mul (r : ℝ≥0∞) {Φ : (ι → Phase) → ℝ≥0∞} (hΦ : Measurable Φ) (F : ι → Phase)
    (X₀ : ι → Vec3) : compIntegral l₀ comp (fun F' => r * Φ F') F X₀ = r * compIntegral l₀ comp Φ F X₀ := by
  simp only [compIntegral, lmarginal]
  exact lintegral_const_mul _ (hΦ.comp ((measurable_translateBy comp F).comp measurable_updateFinset))

theorem compIntegral_add {Φ Φ' : (ι → Phase) → ℝ≥0∞} (hΦ : Measurable Φ) (F : ι → Phase) (X₀ : ι → Vec3) :
    compIntegral l₀ comp (fun F' => Φ F' + Φ' F') F X₀ = compIntegral l₀ comp Φ F X₀ + compIntegral l₀ comp Φ' F X₀ := by
  simp only [compIntegral, lmarginal]
  exact lintegral_add_left (hΦ.comp ((measurable_translateBy comp F).comp measurable_updateFinset)) _

theorem compIntegral_tsum {J : Type*} [Countable J] {Φ : J → (ι → Phase) → ℝ≥0∞} (hΦ : ∀ j, Measurable (Φ j))
    (F : ι → Phase) (X₀ : ι → Vec3) :
    compIntegral l₀ comp (fun F' => ∑' j, Φ j F') F X₀ = ∑' j, compIntegral l₀ comp (Φ j) F X₀ := by
  simp only [compIntegral, lmarginal]
  exact lintegral_tsum fun j =>
    ((hΦ j).comp ((measurable_translateBy comp F).comp measurable_updateFinset)).aemeasurable

theorem compIntegral_sum {J : Type*} (S : Finset J) {Φ : J → (ι → Phase) → ℝ≥0∞} (hΦ : ∀ j, Measurable (Φ j))
    (F : ι → Phase) (X₀ : ι → Vec3) :
    compIntegral l₀ comp (fun F' => ∑ j ∈ S, Φ j F') F X₀ = ∑ j ∈ S, compIntegral l₀ comp (Φ j) F X₀ := by
  simp only [compIntegral, lmarginal]
  exact lintegral_finsetSum _ fun j _ => (hΦ j).comp ((measurable_translateBy comp F).comp measurable_updateFinset)

end Rules

/-- **The merger of two components.** The translation of the removed component is integrated relative to the component that
stays. -/
theorem compIntegral_mergeComp (l₀ : ι) {comp : ι → ι} {a b : ι} (h : comp a ≠ comp b) {Φ : (ι → Phase) → ℝ≥0∞}
    (hΦ : Measurable Φ) (F : ι → Phase) (X₀ : ι → Vec3) :
    compIntegral l₀ comp Φ F X₀ =
      ∫⁻ y : Vec3, compIntegral l₀ (mergeComp l₀ comp a b) Φ (shiftComp comp (removedComp l₀ comp a b) y F) X₀ := by
  obtain ⟨h1, h2⟩ := removedComp_ne l₀ h
  set k := removedComp l₀ comp a b with hk
  set k' := keptComp l₀ comp a b with hk'
  have hpt : ∀ (X : ι → Vec3) (y : Vec3), translateBy comp (Function.update X k (y + X k')) F =
      translateBy (mergeComp l₀ comp a b) X (shiftComp comp k y F) := by
    intro X y
    funext l
    simp only [translateBy, shiftComp, mergeComp, ← hk, ← hk']
    by_cases hl : comp l = k
    · simp [hl, add_assoc]
    · simp [hl]
  have hjoint : Measurable fun p : (ι → Vec3) × Vec3 =>
      Φ (translateBy (mergeComp l₀ comp a b) p.1 (shiftComp comp k p.2 F)) := by
    refine hΦ.comp (measurable_pi_iff.2 fun l => ?_)
    simp only [translateBy, shiftComp]
    split_ifs <;> fun_prop
  have hinner : (fun X : ι → Vec3 => ∫⁻ x : Vec3, Φ (translateBy comp (Function.update X k x) F)) =
      fun X => ∫⁻ y : Vec3, Φ (translateBy (mergeComp l₀ comp a b) X (shiftComp comp k y F)) := by
    funext X
    rw [← lintegral_add_right_eq_self _ (X k')]
    simp only [hpt]
  have hm : Measurable fun X : ι → Vec3 => Φ (translateBy comp X F) := hΦ.comp (measurable_translateBy comp F)
  rw [compIntegral, lmarginal_erase' _ hm (removedComp_mem l₀ h), hinner]
  have hS : freeComps l₀ (mergeComp l₀ comp a b) = (freeComps l₀ comp).erase k := freeComps_mergeComp l₀ h
  simp only [compIntegral, hS]
  simp only [lmarginal]
  refine lintegral_lintegral_swap ?_
  exact (hjoint.comp ((measurable_updateFinset.comp measurable_fst).prodMk measurable_snd)).aemeasurable

end HardSphereFluctuations.Proofs.Kinetic
