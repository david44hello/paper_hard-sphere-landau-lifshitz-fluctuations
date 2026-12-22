-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked

@[expose] public section

/-!
# Counting partitions, layers and graphs

On `n` labels there are at most `2^{n²}` partitions, at most `2^{n²}` graphs, and at most `2^{2n²}` layers. The weight
of a layer is at most `2^{n²}`. This gives the crude bounds of the kernels.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ErrorInductionAux

open scoped BigOperators
open Set Filter

/-! ### Numbers of partitions and graphs -/

theorem natCard_set_prod (V : Type) [Finite V] : Nat.card (Set (V × V)) = 2 ^ Nat.card V ^ 2 := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_prod, Nat.card_eq_fintype_card, sq]

theorem setoid_graph_injective (V : Type) :
    Function.Injective fun π : Setoid V => {p : V × V | π p.1 p.2} := fun _ _ h =>
  Setoid.ext fun x y => iff_of_eq (congrArg (fun A : Set (V × V) => (x, y) ∈ A) h)

theorem finite_setoid (V : Type) [Finite V] : Finite (Setoid V) := Finite.of_injective _ (setoid_graph_injective V)

theorem finite_layer (V : Type) [Finite V] : Finite (Layer V) := by
  have := finite_setoid V
  have := fun (𝓑 : Setoid V) (b : Quotient 𝓑) => finite_setoid (ClassOf 𝓑 b)
  infer_instance

theorem finite_stopped (V : Type) [Finite V] : Finite (Σ 𝒞 : Setoid V, SimpleGraph (Quotient 𝒞)) := by
  have := finite_setoid V
  infer_instance

theorem natCard_setoid_le (V : Type) [Finite V] : Nat.card (Setoid V) ≤ 2 ^ Nat.card V ^ 2 := by
  rw [← natCard_set_prod]
  exact Nat.card_le_card_of_injective _ (setoid_graph_injective V)

theorem natCard_graph_le (V : Type) [Finite V] : Nat.card (SimpleGraph V) ≤ 2 ^ Nat.card V ^ 2 := by
  rw [← natCard_set_prod]
  refine Nat.card_le_card_of_injective (fun G : SimpleGraph V => {p : V × V | G.Adj p.1 p.2}) fun G H h => ?_
  refine SimpleGraph.ext (funext fun x => funext fun y => ?_)
  exact congrArg (fun A : Set (V × V) => (x, y) ∈ A) h

theorem natCard_quotient_le {V : Type} [Finite V] (π : Setoid V) : Nat.card (Quotient π) ≤ Nat.card V :=
  Nat.card_le_card_of_surjective (Quotient.mk π) Quotient.mk_surjective

theorem two_pow_sq_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ^ 2 ≤ 2 ^ b ^ 2 :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left h 2)

/-- The classes have `∑ n_b² ≤ n²`. -/
theorem prod_two_pow_le {V : Type} [Finite V] (π : Setoid V) [Fintype (Quotient π)] :
    ∏ b : Quotient π, 2 ^ Nat.card (ClassOf π b) ^ 2 ≤ 2 ^ Nat.card V ^ 2 := by
  have hsum : ∑ b : Quotient π, Nat.card (ClassOf π b) = Nat.card V := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk π))
  rw [Finset.prod_pow_eq_pow_sum, ← hsum]
  exact Nat.pow_le_pow_right two_pos (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _)

theorem natCard_family_le {V : Type} [Finite V] (π : Setoid V) :
    Nat.card (∀ b : Quotient π, Setoid (ClassOf π b)) ≤ 2 ^ Nat.card V ^ 2 := by
  have := Fintype.ofFinite (Quotient π)
  rw [Nat.card_pi]
  exact (Finset.prod_le_prod fun b _ => natCard_setoid_le (ClassOf π b)).trans (prod_two_pow_le π)

/-- A sigma type over at most `a` indices with fibers of size at most `b`. -/
theorem natCard_sigma_le {ι : Type} [Finite ι] {F : ι → Type} [∀ i, Finite (F i)] {a b : ℕ} (ha : Nat.card ι ≤ a)
    (hb : ∀ i, Nat.card (F i) ≤ b) : Nat.card (Σ i, F i) ≤ a * b := by
  have := Fintype.ofFinite ι
  rw [Nat.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ b fun i _ => hb i).trans ?_
  rw [smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right b ha

theorem natCard_layer_le (V : Type) [Finite V] : Nat.card (Layer V) ≤ 2 ^ (2 * Nat.card V ^ 2) := by
  have := finite_setoid V
  have := fun (𝓑 : Setoid V) (b : Quotient 𝓑) => finite_setoid (ClassOf 𝓑 b)
  rw [two_mul, pow_add]
  exact natCard_sigma_le (natCard_setoid_le V) natCard_family_le

theorem natCard_stopped_le (V : Type) [Finite V] :
    Nat.card (Σ 𝒞 : Setoid V, SimpleGraph (Quotient 𝒞)) ≤ 2 ^ (2 * Nat.card V ^ 2) := by
  have := finite_setoid V
  rw [two_mul, pow_add]
  exact natCard_sigma_le (natCard_setoid_le V) fun 𝒞 =>
    (natCard_graph_le _).trans (two_pow_sq_mono (natCard_quotient_le 𝒞))

/-! ### Sums over finite types -/

/-- A finite sum of terms bounded by `B`. -/
theorem abs_finsum_le {ι : Type} [Finite ι] {f : ι → ℝ} {B : ℝ} (hB : ∀ i, |f i| ≤ B) :
    |∑ᶠ i, f i| ≤ Nat.card ι * B := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun i _ => hB i).trans_eq ?_)
  rw [nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]

/-! ### Weights -/

theorem abs_ursell_le_count {W : Type} [Finite W] (a : W → W → Prop) : |ursell a| ≤ 2 ^ Nat.card W ^ 2 := by
  classical
  have := Fintype.ofFinite (SimpleGraph W)
  unfold ursell
  rw [finsum_eq_sum_of_fintype]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun G _ => ?_).trans ?_)
  · split_ifs
    · rw [abs_pow, abs_neg, abs_one, one_pow]
    · simp
  · rw [nsmul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast natCard_graph_le W

theorem abs_blockWeight_le (Q : Slab) {V : Type} [Finite V] (𝒞 : Setoid V) (X : V → Phase) :
    |Q.blockWeight 𝒞 X| ≤ 2 ^ Nat.card V ^ 2 := by
  unfold Slab.blockWeight
  split_ifs
  · exact (abs_ursell_le_count _).trans (by exact_mod_cast two_pow_sq_mono (natCard_quotient_le 𝒞))
  · simp

theorem abs_layerWeight_le (Q : Slab) {V : Type} [Finite V] (y : Layer V) (X : V → Phase) :
    |Q.layerWeight y X| ≤ 2 ^ Nat.card V ^ 2 := by
  have := Fintype.ofFinite (Quotient y.1)
  unfold Slab.layerWeight
  rw [finprod_eq_prod_of_fintype, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun b _ => abs_blockWeight_le Q (y.2 b) _).trans ?_
  exact_mod_cast prod_two_pow_le y.1

theorem abs_layerWeight_real_le (Q : Slab) {V : Type} [Finite V] (y : Layer V) (X : V → Phase) :
    |(Q.layerWeight y X : ℝ)| ≤ 2 ^ Nat.card V ^ 2 := by
  exact_mod_cast abs_layerWeight_le Q y X

/-! ### The kernels -/

theorem bound_nonneg {α : Type} [Nonempty α] {φ : α → ℝ} {A : ℝ} (hφ : ∀ X, |φ X| ≤ A) : 0 ≤ A :=
  (abs_nonneg _).trans (hφ (Classical.arbitrary α))

theorem markedKernel_bound {m : ℕ} (Q : Slab) (O : Observation m) (i : ℕ) {S J : Type} [Finite S] [Finite J]
    (mk : S → Bool) {φ : (S → Marked m) → ℝ} {A : ℝ} (hφ : ∀ X, |φ X| ≤ A) (X : S ⊕ J → Marked m) :
    |markedKernel Q O i S J mk φ X| ≤ 2 ^ (3 * Nat.card (S ⊕ J) ^ 2) * A := by
  have hA := bound_nonneg hφ
  have hterm : ∀ y : Layer (S ⊕ J), |(open Classical in if y.IsRooted then (Q.layerWeight y (fun l => (X l).1) : ℝ) *
      φ (dropRecords mk fun a => layerEvolve Q O i y X (.inl a)) else 0)| ≤ 2 ^ Nat.card (S ⊕ J) ^ 2 * A := fun y => by
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (abs_layerWeight_real_le Q y _) (hφ _) (abs_nonneg _) (by positivity)
    · rw [abs_zero]; positivity
  have := finite_layer (S ⊕ J)
  refine (abs_finsum_le hterm).trans ?_
  have hc : (Nat.card (Layer (S ⊕ J)) : ℝ) ≤ 2 ^ (2 * Nat.card (S ⊕ J) ^ 2) := by
    exact_mod_cast natCard_layer_le (S ⊕ J)
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← pow_add]
  congr 2
  ring

theorem stoppedKernel_bound (Q : Slab) {S J : Type} [Finite S] [Finite J] {φ : (S → Phase) → ℝ} {A : ℝ}
    (hφ : ∀ X, |φ X| ≤ A) (X : S ⊕ J → Phase) :
    |Q.stoppedKernel S J φ X| ≤ 2 ^ (2 * Nat.card (S ⊕ J) ^ 2) * A := by
  have hA := bound_nonneg hφ
  have := finite_stopped (S ⊕ J)
  unfold Slab.stoppedKernel
  refine (abs_finsum_le (B := A) fun p => ?_).trans ?_
  · split_ifs
    · exact hφ _
    · rwa [abs_zero]
  · refine mul_le_mul_of_nonneg_right ?_ hA
    exact_mod_cast natCard_stopped_le (S ⊕ J)

end HardSphereFluctuations.Proofs.Kinetic.ErrorInductionAux
