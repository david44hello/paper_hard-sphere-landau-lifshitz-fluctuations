-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Resummation.Initial

@[expose] public section

/-!
# The typed parts at time zero

For a partition `π` only one set `I` contributes: the labels without a flag that are alone in their classes. Its term is
the integral against the product of the initial cumulants over the classes of `π`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ResummationAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

section Typed

variable {V : Type} [Finite V] {m : ℕ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} {g : Phase → ℝ}

/-- The labels without a flag that are alone in their classes. -/
def freeLabels (mk : V → Bool) (π : Setoid V) : Set V := {l | mk l = false ∧ IsAlone π l}

omit [Finite V] in
/-- The other labels contain a label that is alone exactly if `I` does not contain all free labels. -/
lemma exists_alone_iff {mk : V → Bool} {π : Setoid V} {I : Set V} (hI : Admissible mk π I) :
    (∃ l : {l // l ∉ I}, mk l = false ∧ IsAlone (π.comap Subtype.val) l) ↔ I ≠ freeLabels mk π := by
  constructor
  · rintro ⟨l, hl, hal⟩ rfl
    refine l.2 ⟨hl, fun k hk => ?_⟩
    by_cases hkI : k ∈ freeLabels mk π
    · exact (hkI.2 _ (π.symm hk)).symm
    · exact congrArg Subtype.val (hal ⟨k, hkI⟩ hk)
  · intro hne
    obtain ⟨l, hl, hlI⟩ : ∃ l ∈ freeLabels mk π, l ∉ I := by
      by_contra h
      push Not at h
      exact hne (Subset.antisymm hI h)
    exact ⟨⟨l, hlI⟩, hl.1, fun k hk => Subtype.ext (hl.2 _ hk)⟩

open Classical in
/-- Fubini for the labels in `I` and the other labels. -/
lemma integral_split (I : Set V) {G : (V → Phase) → ℝ} (hG : Integrable G (phaseVolume V)) :
    ∫ x, G x ∂(phaseVolume V) = ∫ z : I → Phase, ∫ y : {l // l ∉ I} → Phase,
      G (fun l => if h : l ∈ I then z ⟨l, h⟩ else y ⟨l, h⟩) ∂(phaseVolume {l // l ∉ I}) ∂(phaseVolume I) := by
  let := Fintype.ofFinite V
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => Phase) fun l => l ∈ I).symm
      ((phaseVolume I).prod (phaseVolume {l // l ∉ I})) (phaseVolume V) := by
    have h2 : (phaseVolume I) = (volume : Measure ({l // l ∈ I} → Phase)) := phaseVolume_eq {l // l ∈ I}
    rw [h2, phaseVolume_eq, phaseVolume_eq]
    exact (volume_preserving_piEquivPiSubtypeProd (fun _ : V => Phase) fun l => l ∈ I).symm
  rw [← h1.integral_comp']
  exact integral_prod _ (h1.integrable_comp_of_integrable hG)

omit [Finite V] in
lemma mergeFree_startState {mk : V → Bool} {π : Setoid V} {I : Set V} (hI : Admissible mk π I) (z : I → Phase)
    (y : {l // l ∉ I} → Phase) : mergeFree (m := m) I z (startState (fun l => mk l) y) =
      startState mk (open Classical in fun l => if h : l ∈ I then z ⟨l, h⟩ else y ⟨l, h⟩) := by
  funext l
  unfold mergeFree startState dropRecords
  by_cases h : l ∈ I
  · simp [h, (hI l h).1]
  · simp only [h, dite_false]

/-- **The term of the free labels.** -/
lemma pair_typed_initial (hg : Measurable g) (hgi : Integrable g) (hc : ∀ h, Measurable (c h))
    (hs : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (mk : V → Bool) (π : Setoid V)
    (hfin : ∀ (W : Type) [Finite W] (mk : W → Bool) (π : Setoid W),
      IsFiniteMeasure (initialCharge g c W mk π : Charge (W → Marked m)))
    {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (typedCharge g (initialCharge g c) V mk π (freeLabels mk π)).pair φ =
      ∫ z, blockDensity (fun _ => g) c π z * φ (startState mk z) ∂(phaseVolume V) := by
  have hI : Admissible mk π (freeLabels mk π) := fun l hl => hl
  have hno : ¬ ∃ l : {l // l ∉ freeLabels mk π}, mk l = false ∧ IsAlone (π.comap Subtype.val) l := fun h =>
    (exists_alone_iff hI).1 h rfl
  obtain ⟨C, hC⟩ := hb
  have hG : Integrable (fun z => blockDensity (fun _ => g) c π z * φ (startState mk z)) (phaseVolume V) :=
    (integrable_blockDensity hg hc π (hfin V _ π)).mul_bdd
      (hφ.comp (measurable_startState mk)).aestronglyMeasurable (Eventually.of_forall fun z => hC _)
  rw [pair_typedCharge hg hgi hI (hfin _ _ _) hφ ⟨C, hC⟩, integral_split (freeLabels mk π) hG]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hm : Measurable fun Y : {l // l ∉ freeLabels mk π} → Marked m => φ (mergeFree (freeLabels mk π) z Y) :=
    hφ.comp ((measurable_mergeFree _).comp (measurable_const.prodMk measurable_id))
  simp only [pair_initialCharge hg hc hno hm]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [mergeFree_startState hI]
  rw [blockDensity_split hs g (I := freeLabels mk π) fun l hl => hl.2, ← mul_assoc]
  congr 2
  · refine finprod_congr fun l => ?_
    rw [dite_eq_left l.2]
  · congr 1
    funext l
    rw [dite_eq_right l.2]

/-- The other terms vanish. -/
lemma pair_typed_initial_zero (hg : Measurable g) (hgi : Integrable g) (mk : V → Bool) (π : Setoid V) {I : Set V}
    (hne : I ≠ freeLabels mk π)
    (hfin : ∀ (W : Type) [Finite W] (mk : W → Bool) (π : Setoid W),
      IsFiniteMeasure (initialCharge g c W mk π : Charge (W → Marked m)))
    {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (typedCharge g (initialCharge g c) V mk π I).pair φ = 0 := by
  by_cases hI : Admissible mk π I
  · rw [pair_typedCharge hg hgi hI (hfin _ _ _) hφ hb, initialCharge_zero ((exists_alone_iff hI).2 hne)]
    simp only [pair_zero, mul_zero, integral_zero]
  · rw [typedCharge_zero g _ V mk π I hI, pair_zero]

end Typed

section Data

variable {m : ℕ} {ε T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L : ℕ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}

/-- **The expansion at time zero.** -/
theorem expansion_zero (hTR : TruncatedFlowRegular) (hD : IsExpansionData ε T f₀ Γ L g c) {O : Observation m}
    (hO : O.IsIn T) (V : Type) [Finite V] (mk : V → Bool) {φ : (V → Marked m) → ℝ} (hφ : Measurable φ)
    (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    initialIntegral ε f₀ V (fun z => φ (startState mk z)) =
      ∑ p : Setoid V × Set V, (typedCharge (g 0) (initialCharge (g 0) c) V mk p.1 p.2).pair φ := by
  classical
  have hg : Measurable (g 0) := hD.independent.1 0 (Nat.zero_le _)
  have hgi := hD.integrable_factor 0 (Nat.zero_le _)
  have hfin : ∀ (W : Type) [Finite W] (mk : W → Bool) (π : Setoid W),
      IsFiniteMeasure (initialCharge (g 0) c W mk π : Charge (W → Marked m)) := fun W _ mk π =>
    dependent_finite hTR hD hO (Nat.zero_le L) W mk π
  obtain ⟨C, hC⟩ := hb
  have hψ : Measurable fun z : V → Phase => φ (startState mk z) := hφ.comp (measurable_startState mk)
  have hint : ∀ π : Setoid V, Integrable (fun z => blockDensity (fun _ => g 0) c π z * φ (startState mk z))
      (phaseVolume V) := fun π => (integrable_blockDensity hg hD.cumulant.measurable π (hfin V _ π)).mul_bdd
        hψ.aestronglyMeasurable (Eventually.of_forall fun z => hC _)
  rw [initialIntegral_eq hD.cumulant hψ ⟨C, fun z => hC _⟩, Fintype.sum_prod_type]
  have h1 : ∀ π : Setoid V, ∑ I : Set V, (typedCharge (g 0) (initialCharge (g 0) c) V mk π I).pair φ =
      ∫ z, blockDensity (fun _ => g 0) c π z * φ (startState mk z) ∂(phaseVolume V) := fun π => by
    rw [Fintype.sum_eq_single (freeLabels mk π) fun I hI => pair_typed_initial_zero hg hgi mk π hI hfin hφ ⟨C, hC⟩,
      pair_typed_initial hg hgi hD.cumulant.measurable hD.cumulant.symmetric mk π hfin hφ ⟨C, hC⟩]
  simp only [h1]
  rw [← integral_finsetSum _ fun π _ => hint π]
  refine integral_congr_ae ?_
  filter_upwards [blockDensity_ae hD V] with z hz
  simp only [hz, partitionSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ => mul_comm _ _

end Data

end HardSphereFluctuations.Proofs.Kinetic.ResummationAux
