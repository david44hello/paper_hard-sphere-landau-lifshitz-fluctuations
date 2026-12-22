-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.FactorialStep.Caps

@[expose] public section

/-!
# The number of fresh labels

For a typical start the kernels vanish if there are more fresh labels than `Slab.freshBound`: every block contains a
root, a block has fewer than `M` clusters (one block of a stopped forest has at most `2 M - 2`), and a cluster has at most
`Λ` labels.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Counting classes -/

theorem card_eq_sum_classes {W ι : Type} [Finite W] [Fintype ι] (g : W → ι) :
    Nat.card W = ∑ q, Nat.card {w // g w = q} := by
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv g)]

theorem card_le_classes {W ι : Type} [Finite W] [Finite ι] (g : W → ι) {n : ℕ}
    (h : ∀ q, Nat.card {w // g w = q} ≤ n) : Nat.card W ≤ Nat.card ι * n := by
  have := Fintype.ofFinite ι
  rw [card_eq_sum_classes g, Nat.card_eq_fintype_card, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun q _ => h q

/-- A stopped forest with the roots `S` has at most `(|S| + 1) (M - 1)` vertices. -/
theorem card_stoppedForest {W S : Type} [Finite W] [Finite S] {M : ℕ} (g : S → W) {F : SimpleGraph W}
    (hF : IsStoppedForest M (fun w => ∃ a, g a = w) F) : Nat.card W ≤ (Nat.card S + 1) * (M - 1) := by
  classical
  have hfin : Finite F.ConnectedComponent := Quot.finite _
  have := Fintype.ofFinite F.ConnectedComponent
  have hcomp : Nat.card F.ConnectedComponent ≤ Nat.card S := by
    refine Nat.card_le_card_of_surjective (fun a => F.connectedComponentMk (g a)) fun c => ?_
    obtain ⟨w, ⟨a, rfl⟩, hc⟩ := hF.rooted c
    exact ⟨a, hc⟩
  obtain ⟨c₀, -, h2, h3⟩ := hF.one_large
  have hterm : ∀ c : F.ConnectedComponent, Nat.card {w // F.connectedComponentMk w = c} ≤
      (M - 1) + if c = c₀ then M - 1 else 0 := fun c => by
    have heq : Nat.card {w // F.connectedComponentMk w = c} = c.supp.ncard := Nat.card_coe_set_eq _
    rw [heq]
    split_ifs with hc
    · subst hc
      omega
    · have := h3 c hc
      omega
  rw [card_eq_sum_classes F.connectedComponentMk]
  refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq' Finset.univ c₀, ite_eq_left (Finset.mem_univ _),
    Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hcomp) _

/-! ### The kernels -/

section Kernels

variable {S J : Type} [Finite S] [Finite J] {Q : Slab}

theorem blockWeight_ne_zero {V : Type} [Finite V] {𝒞 : Setoid V} {X : V → Phase} (h : Q.blockWeight 𝒞 X ≠ 0) :
    (∀ q, Q.IsCluster fun k : ClassOf 𝒞 q => X k) ∧ Nat.card (Quotient 𝒞) < Q.M := by
  by_contra hno
  exact h (ite_eq_right hno)

/-- The number of labels of a rooted layer with a weight. -/
theorem card_le_of_layerWeight {X : S ⊕ J → Phase} (hX : IsTypical Q X) {y : Layer (S ⊕ J)} (hy : y.IsRooted)
    (hw : Q.layerWeight y X ≠ 0) : Nat.card (S ⊕ J) ≤ Nat.card S * ((Q.M - 1) * Q.Λ) := by
  have := Fintype.ofFinite (Quotient y.1)
  unfold Slab.layerWeight at hw
  rw [finprod_eq_prod_of_fintype, Finset.prod_ne_zero_iff] at hw
  have hblock : ∀ b : Quotient y.1, Nat.card (ClassOf y.1 b) ≤ (Q.M - 1) * Q.Λ := fun b => by
    obtain ⟨h1, h2⟩ := blockWeight_ne_zero (hw b (Finset.mem_univ b))
    refine (card_le_classes (Quotient.mk (y.2 b)) (n := Q.Λ) fun q => ?_).trans (Nat.mul_le_mul_right _ (by omega))
    exact hX.cap_block {l | Quotient.mk y.1 l = b} {k | Quotient.mk (y.2 b) k = q} (h1 q)
  refine (card_le_classes (Quotient.mk y.1) hblock).trans (Nat.mul_le_mul_right _ ?_)
  exact Nat.card_le_card_of_surjective (fun a : S => Quotient.mk y.1 (.inl a)) hy

theorem markedKernel_eq_zero {m : ℕ} (O : Observation m) (i : ℕ) (mk : S → Bool) (φ : (S → Marked m) → ℝ)
    {X : S ⊕ J → Marked m} (hX : IsTypical Q fun l => (X l).1) (hJ : Q.freshBound (Nat.card S) < Nat.card J) :
    markedKernel Q O i S J mk φ X = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  split_ifs with hy
  · by_cases hw : Q.layerWeight y (fun l => (X l).1) = 0
    · rw [hw, Int.cast_zero, zero_mul]
    · have h := card_le_of_layerWeight hX hy hw
      rw [Nat.card_sum] at h
      have h2 : Nat.card S * ((Q.M - 1) * Q.Λ) ≤ Q.freshBound (Nat.card S) := by
        unfold Slab.freshBound
        rw [mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
  · rfl

theorem stoppedKernel_eq_zero {X : S ⊕ J → Phase} (hX : IsTypical Q X)
    (hJ : Q.freshBound (Nat.card S) < Nat.card J) : Q.stoppedKernel S J (fun _ => 1) X = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun p => ite_eq_right ?_
  rintro ⟨h1, h2, -⟩
  have hcard : Nat.card (S ⊕ J) ≤ Nat.card (Quotient p.1) * Q.Λ :=
    card_le_classes (Quotient.mk p.1) fun q => hX.cap {l | Quotient.mk p.1 l = q} (h1 q)
  have hforest := card_stoppedForest (fun a : S => Quotient.mk p.1 (.inl a)) h2
  have h := hcard.trans (Nat.mul_le_mul_right Q.Λ hforest)
  rw [Nat.card_sum] at h
  have h3 : (Nat.card S + 1) * (Q.M - 1) * Q.Λ = Q.freshBound (Nat.card S) := rfl
  omega

end Kernels

end HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux
