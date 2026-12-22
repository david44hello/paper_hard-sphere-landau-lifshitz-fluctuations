-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Resummation.Charges

@[expose] public section

/-!
# One free label at a time

A multiplicative family of charges is the product of its value for one free label and its value for the labels that are not
free. So two multiplicative families agree if they agree for one free label and for labels without a free label.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ResummationAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {m : ℕ}

/-- The labels in `I` are alone in their classes and have no flag. -/
def Admissible {V : Type} (mk : V → Bool) (π : Setoid V) (I : Set V) : Prop := ∀ l ∈ I, mk l = false ∧ IsAlone π l

/-- The label `a` in front of the other labels. -/
noncomputable def frontEquiv {V : Type} (a : V) : Unit ⊕ {l : V // ¬ l = a} ≃ V :=
  open Classical in
  (Equiv.sumCongr (Equiv.ofUnique Unit {l : V // l = a}) (Equiv.refl _)).trans (Equiv.sumCompl fun l => l = a)

@[simp] lemma frontEquiv_inl {V : Type} (a : V) (x : Unit) : frontEquiv a (.inl x) = a := rfl

@[simp] lemma frontEquiv_inr {V : Type} (a : V) (l : {l : V // ¬ l = a}) : frontEquiv a (.inr l) = l := rfl

lemma comap_frontEquiv {V : Type} {π : Setoid V} {a : V} (ha : IsAlone π a) :
    π.comap (frontEquiv a) = sumSetoid ⊥ (π.comap Subtype.val) := by
  refine Setoid.ext fun x y => ?_
  rw [Setoid.comap_rel]
  rcases x with x | x <;> rcases y with y | y
  · exact ⟨fun _ => .inl rfl, fun _ => π.refl _⟩
  · refine ⟨fun h => absurd (ha _ h) y.2, fun h => ?_⟩
    cases h
  · refine ⟨fun h => absurd (ha _ (π.symm h)) x.2, fun h => ?_⟩
    cases h
  · refine ⟨fun h => .inr h, fun h => ?_⟩
    cases h with
    | inr h => exact h

lemma preimage_frontEquiv {V : Type} {I : Set V} {a : V} (ha : a ∈ I) :
    frontEquiv a ⁻¹' I = Sum.inl '' univ ∪ Sum.inr '' {l : {l : V // ¬ l = a} | (l : V) ∈ I} := by
  ext x
  rcases x with x | x
  · simp [ha]
  · simp

lemma flags_frontEquiv {V : Type} {mk : V → Bool} {a : V} (ha : mk a = false) :
    (fun k => mk (frontEquiv a k)) = Sum.elim (fun _ => false) fun l : {l : V // ¬ l = a} => mk l := by
  funext x
  rcases x with x | x
  · exact ha
  · rfl

/-- One free label is a factor. -/
lemma pair_peel {ν : TypedFamily m} (hν : IsGoodFamily ν) {V : Type} [Finite V] {mk : V → Bool} {π : Setoid V} {I : Set V}
    (hI : Admissible mk π I) {a : V} (ha : a ∈ I) {φ : (V → Marked m) → ℝ} (hφ : Measurable φ)
    (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (ν V mk π I).pair φ = (ν Unit (fun _ => false) ⊥ univ).pair fun x =>
      (ν {l : V // ¬ l = a} (fun l => mk l) (π.comap Subtype.val) {l | (l : V) ∈ I}).pair fun y =>
        φ (Sum.elim x y ∘ (frontEquiv a).symm) := by
  have hrel := hν.relabel V _ (frontEquiv a) mk π I
  rw [flags_frontEquiv (hI a ha).1, comap_frontEquiv (hI a ha).2, preimage_frontEquiv ha, hν.join] at hrel
  have hψ : Measurable fun X : Unit ⊕ {l : V // ¬ l = a} → Marked m => φ (X ∘ (frontEquiv a).symm) :=
    hφ.comp (by fun_prop)
  have := hν.finite Unit (fun _ => false) ⊥ univ
  have := hν.finite {l : V // ¬ l = a} (fun l => mk l) (π.comap Subtype.val) {l | (l : V) ∈ I}
  obtain ⟨C, hC⟩ := hb
  rw [← pair_join _ _ hψ ⟨C, fun X => hC _⟩, hrel, pair_relabel _ _ hψ]
  congr 1
  funext X
  congr 1
  funext l
  simp

/-- **Two multiplicative families agree if they agree for one free label and for labels without a free label.** -/
theorem pair_unique {ν ν' : TypedFamily m} (hν : IsGoodFamily ν) (hν' : IsGoodFamily ν')
    (h0 : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V), ¬ Admissible mk π I → ν V mk π I = 0)
    (h0' : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V), ¬ Admissible mk π I → ν' V mk π I = 0)
    (h1 : ∀ φ : (Unit → Marked m) → ℝ, Measurable φ → (∃ C, ∀ X, |φ X| ≤ C) →
      (ν Unit (fun _ => false) ⊥ univ).pair φ = (ν' Unit (fun _ => false) ⊥ univ).pair φ)
    (hE : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (φ : (V → Marked m) → ℝ), Measurable φ →
      (∃ C, ∀ X, |φ X| ≤ C) → (ν V mk π ∅).pair φ = (ν' V mk π ∅).pair φ)
    (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) (I : Set V) {φ : (V → Marked m) → ℝ} (hφ : Measurable φ)
    (hb : ∃ C, ∀ X, |φ X| ≤ C) : (ν V mk π I).pair φ = (ν' V mk π I).pair φ := by
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.card V := ⟨_, rfl⟩
  induction n generalizing V with
  | zero =>
    have : IsEmpty V := by
      rcases (Nat.card_eq_zero.1 hn.symm) with h | h
      · exact h
      · exact absurd ‹Finite V› (not_finite_iff_infinite.2 h)
    rw [Set.eq_empty_of_isEmpty I]
    exact hE V mk π φ hφ hb
  | succ n ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact hE V mk π φ hφ hb
    by_cases hI : Admissible mk π I
    swap
    · rw [h0 V mk π I hI, h0' V mk π I hI]
    have hcard : n = Nat.card {l : V // ¬ l = a} := by
      have h := Nat.card_congr (frontEquiv a)
      rw [Nat.card_sum, Nat.card_unique, ← hn] at h
      omega
    obtain ⟨C, hC⟩ := hb
    have hm : Measurable fun X : Unit ⊕ {l : V // ¬ l = a} → Marked m => φ (X ∘ (frontEquiv a).symm) :=
      hφ.comp (by fun_prop)
    rw [pair_peel hν hI ha hφ ⟨C, hC⟩, pair_peel hν' hI ha hφ ⟨C, hC⟩]
    have hin : ∀ x : Unit → Marked m, (ν {l : V // ¬ l = a} (fun l => mk l) (π.comap Subtype.val) {l | (l : V) ∈ I}).pair
        (fun y => φ (Sum.elim x y ∘ (frontEquiv a).symm)) =
        (ν' {l : V // ¬ l = a} (fun l => mk l) (π.comap Subtype.val) {l | (l : V) ∈ I}).pair
          (fun y => φ (Sum.elim x y ∘ (frontEquiv a).symm)) := fun x => by
      refine ih _ _ _ _ (hφ.comp (Measurable.of_eval fun l => ?_)) ⟨C, fun X => hC _⟩ hcard
      simp only [Function.comp_apply]
      rcases (frontEquiv a).symm l with y | y <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    simp only [hin]
    have := hν'.finite {l : V // ¬ l = a} (fun l => mk l) (π.comap Subtype.val) {l | (l : V) ∈ I}
    exact h1 _ (measurable_pair_right _ hm) (bounded_pair _ ⟨C, fun x y => hC _⟩)

end HardSphereFluctuations.Proofs.Kinetic.ResummationAux
