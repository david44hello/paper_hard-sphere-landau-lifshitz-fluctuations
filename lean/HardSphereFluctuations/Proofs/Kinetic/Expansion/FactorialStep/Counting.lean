-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic

@[expose] public section

/-!
# Reached sets and ordered fresh labels

A set with `j` elements has `j!` orders. So the sum over the injections `e` of the roots into `N` particles and over the
sets of further particles is a sum over `j` and over the injections of the roots and `j` fresh labels, with the factor
`1 / j!`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux

open scoped BigOperators
open Set

section Orders

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The orders of a set are the injections with this range. -/
noncomputable def orderEquiv {j : ℕ} (J : Finset U) : {f : Fin j ↪ U // Finset.univ.map f = J} ≃ (Fin j ≃ J) where
  toFun f := Equiv.ofBijective (fun k => ⟨f.1 k, f.2.subset (Finset.mem_map_of_mem f.1 (Finset.mem_univ k))⟩) (by
    refine ⟨fun k k' h => f.1.injective (congrArg Subtype.val h), fun ⟨u, hu⟩ => ?_⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 (f.2.symm ▸ hu)
    exact ⟨k, rfl⟩)
  invFun e := ⟨e.toEmbedding.trans (Function.Embedding.subtype _), by
    ext u
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (e k).2, fun hu => ⟨e.symm ⟨u, hu⟩, by simp⟩⟩⟩
  left_inv f := by
    ext k
    rfl
  right_inv e := by
    ext k
    rfl

theorem card_orders {j : ℕ} {J : Finset U} (hJ : J.card = j) :
    (Finset.univ.filter fun f : Fin j ↪ U => Finset.univ.map f = J).card = j.factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (orderEquiv J), Fintype.card_equiv (J.equivFinOfCardEq hJ).symm,
    Fintype.card_fin]

theorem sum_range_embedding (j : ℕ) (g : Set U → ℝ) :
    ∑ f : Fin j ↪ U, g (range f) = j.factorial * ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset U), g J := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.powersetCard j (Finset.univ : Finset U))
    (g := fun f : Fin j ↪ U => Finset.univ.map f) fun f _ => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by simp⟩,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g J), Finset.sum_const, card_orders (Finset.mem_powersetCard.1 hJ).2,
    nsmul_eq_mul]
  intro f hf
  rw [← (Finset.mem_filter.1 hf).2]
  simp

/-- A sum over the subsets with at most `B` elements. -/
theorem finsum_sets_eq (B : ℕ) {g : Set U → ℝ} (hg : ∀ J : Set U, B < J.ncard → g J = 0) :
    ∑ᶠ J : Set U, g J = ∑ j ∈ Finset.range (B + 1), 1 / (j.factorial : ℝ) * ∑ f : Fin j ↪ U, g (range f) := by
  rw [← finsum_comp_equiv (Fintype.finsetEquivSet (α := U)), finsum_eq_sum_of_fintype]
  have h : ∀ j : ℕ, 1 / (j.factorial : ℝ) * ∑ f : Fin j ↪ U, g (range f) =
      ∑ J : Finset U, if J.card = j then g J else 0 := fun j => by
    rw [sum_range_embedding, ← mul_assoc, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 j.factorial_ne_zero), one_mul,
      ← Finset.sum_filter, Finset.univ_filter_card_eq]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with hJ
  · rfl
  · refine hg _ ?_
    rw [Fintype.finsetEquivSet_apply, Set.ncard_coe_finset]
    simpa using hJ

end Orders

section Placements

variable {V : Type} {α : Type*} {N : ℕ}

/-- The roots at their places and the other particles. -/
def place (e : V ↪ Fin N) : V ⊕ ↥(range e)ᶜ → Fin N := Sum.elim e Subtype.val

theorem place_bijective (e : V ↪ Fin N) : Function.Bijective (place e) := by
  classical
  constructor
  · rintro (a | a) (b | b) h
    · exact congrArg _ (e.injective h)
    · exact absurd ⟨a, h⟩ b.2
    · exact absurd ⟨b, h.symm⟩ a.2
    · exact congrArg _ (Subtype.ext h)
  · intro n
    by_cases hn : n ∈ range e
    · obtain ⟨a, rfl⟩ := hn
      exact ⟨.inl a, rfl⟩
    · exact ⟨.inr ⟨n, hn⟩, rfl⟩

variable [Fintype V]

/-- The sum over the places of the roots and over the reached sets. -/
theorem sum_reached (X : Fin N → α) (G : ∀ J : Type, [Finite J] → (V ⊕ J → α) → ℝ) (B : ℕ)
    (hG : ∀ (e : V ↪ Fin N) (j : ℕ) (f : Fin j ↪ ↥(range e)ᶜ), G (Fin j) (fun l => X (place e (Sum.map id f l))) =
      G (range f) fun l => X (place e (Sum.map id Subtype.val l)))
    (hB : ∀ (e : V ↪ Fin N) (J : Set ↥(range e)ᶜ), B < J.ncard →
      G J (fun l => X (place e (Sum.map id Subtype.val l))) = 0) :
    ∑ e : V ↪ Fin N, ∑ᶠ J : Set ↥(range e)ᶜ, G J (fun l => X (place e (Sum.map id Subtype.val l))) =
      ∑ j ∈ Finset.range (B + 1), 1 / (j.factorial : ℝ) *
        ∑ e : V ⊕ Fin j ↪ Fin N, G (Fin j) fun l => X (e l) := by
  classical
  rw [Finset.sum_congr rfl fun e _ => finsum_sets_eq B (hB e), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_sigma' (fun (e : V ↪ Fin N) (f : Fin j ↪ ↥(range e)ᶜ) =>
    G (range f) fun l => X (place e (Sum.map id Subtype.val l)))]
  refine (Fintype.sum_equiv Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted _ _ fun e => ?_).symm
  rw [← hG]
  congr 1
  funext l
  cases l <;> rfl

end Placements

end HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux
