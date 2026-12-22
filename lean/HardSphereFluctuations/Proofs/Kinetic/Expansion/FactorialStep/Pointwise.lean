-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabIdentity
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.FactorialStep.Counting
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.FactorialStep.Renaming
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.FactorialStep.Vanishing

@[expose] public section

/-!
# The one-slab identity for `N` particles

The identity for one configuration is summed over the places of the roots. The reached sets become ordered fresh labels
with the factor `1 / j!`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Records that are dropped -/

section Drop

variable {m : ℕ}

theorem drop_fst {V : Type} (mk : V → Bool) (X : V → Marked m) (l : V) : (dropRecords mk X l).1 = (X l).1 := by
  unfold dropRecords; split_ifs <;> rfl

theorem layerEvolve_congr {V : Type} [Finite V] (Q : Slab) (O : Observation m) (i : ℕ) (y : Layer V)
    {X X' : V → Marked m} (h : ∀ k, (X k).1 = (X' k).1) (l : V) :
    (layerEvolve Q O i y X l).1 = (layerEvolve Q O i y X' l).1 ∧
      ((X l).2 = (X' l).2 → layerEvolve Q O i y X l = layerEvolve Q O i y X' l) := by
  have hx : (fun k => (X k).1) = fun k => (X' k).1 := funext h
  let F : (V → Phase) → Rec m → Marked m := fun x r => (Q.layerFlow y x Q.τ l, mergeRecord Q.τ O i r
    (slabRecord Q O i (V := ClassOf (y.2 (Quotient.mk y.1 l)) (Quotient.mk _ ⟨l, rfl⟩)) (fun k => x k) ⟨⟨l, rfl⟩, rfl⟩))
  have h1 : layerEvolve Q O i y X l = F (fun k => (X k).1) (X l).2 := rfl
  have h2 : layerEvolve Q O i y X' l = F (fun k => (X' k).1) (X' l).2 := rfl
  rw [h1, h2, hx]
  exact ⟨rfl, fun hr => by rw [hr]⟩

/-- The kernel does not see the records of the labels without a flag. -/
theorem markedKernel_drop {S J : Type} [Finite S] [Finite J] (Q : Slab) (O : Observation m) (i : ℕ) (mk : S → Bool)
    (φ : (S → Marked m) → ℝ) (X : S ⊕ J → Marked m) :
    markedKernel Q O i S J mk φ (dropRecords (freshMark mk) X) = markedKernel Q O i S J mk φ X := by
  refine finsum_congr fun y => ?_
  have h1 : (fun l => (dropRecords (freshMark mk) X l).1) = fun l => (X l).1 := funext fun l => drop_fst _ _ _
  have h2 : (dropRecords mk fun a => layerEvolve Q O i y (dropRecords (freshMark mk) X) (.inl a)) =
      dropRecords mk fun a => layerEvolve Q O i y X (.inl a) := by
    funext a
    have h := layerEvolve_congr Q O i y (X := dropRecords (freshMark mk) X) (X' := X) (fun k => drop_fst _ _ _) (.inl a)
    by_cases ha : mk a = true
    · have hr : dropRecords (freshMark mk) X (.inl a) = X (.inl a) := by simp [dropRecords, freshMark, ha]
      simp only [dropRecords, ha, ite_true]
      exact h.2 (by rw [hr])
    · simp only [dropRecords, ha]
      exact congrArg (fun z : Phase => ((z, 0) : Marked m)) h.1
  rw [h1, h2]

theorem measurable_drop {V : Type} (mk : V → Bool) : Measurable (dropRecords (m := m) mk) := by
  refine Measurable.of_eval fun l => ?_
  by_cases hl : mk l = true
  · simp only [dropRecords, hl, ite_true]
    exact measurable_pi_apply l
  · simp only [dropRecords, hl]
    exact (measurable_pi_apply l).fst.prodMk measurable_const

theorem isTest_drop {V : Type} [Finite V] (mk : V → Bool) {φ : (V → Marked m) → ℝ} (hφ : IsTest φ) :
    IsTest fun Y => φ (dropRecords mk Y) := by
  obtain ⟨⟨C, hC⟩, φ', hm, h⟩ := hφ
  refine ⟨⟨C, fun Y => hC _⟩, fun Y => φ' (dropRecords mk Y), hm.comp (measurable_drop mk), ?_⟩
  filter_upwards [h] with x hx r
  have hd : dropRecords mk (fun l => (x l, r l)) = fun l => (x l, if mk l then r l else 0) := by
    funext l
    unfold dropRecords
    split_ifs <;> rfl
  rw [hd]
  exact hx _

theorem evolve_relabel {V V' : Type} [Finite V] [Finite V'] {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m)
    (i : ℕ) (e : V' ≃ V) (X : V → Marked m) (l : V') :
    evolve Q O i (fun k => X (e k)) l = evolve Q O i X (e l) := by
  unfold evolve
  rw [slabRecord_relabel hε hτ O i e (fun k => (X k).1) l,
    flow_relabel hε e (fun k => (X k).1) (right_mem_Icc.2 hτ.le) l]

end Drop

/-! ### The sum over the places of the roots -/

section Places

variable {V : Type} {m N : ℕ} {Q : Slab}

/-- The phase points of the roots at the places `e` and of the reached set `J`. -/
abbrev reachedState (X : Fin N → Marked m) (e : V ↪ Fin N) (J : Set ↥(range e)ᶜ) : V ⊕ J → Marked m :=
  fun l => X (place e (Sum.map id Subtype.val l))

/-- The configuration is typical for all places of the roots and all reached sets, and the one-slab identity holds. -/
structure IsGoodState [Finite V] (Q : Slab) (O : Observation m) (i : ℕ) (mk : V → Bool) (φ : (V → Marked m) → ℝ)
    (X : Fin N → Marked m) : Prop where
  typical : ∀ (e : V ↪ Fin N) (J : Set ↥(range e)ᶜ), IsTypical Q fun l => (reachedState X e J l).1
  identity : ∀ e : V ↪ Fin N, |φ (dropRecords mk fun a => evolve Q O i (fun l => X (place e l)) (.inl a)) -
      ∑ᶠ J : Set ↥(range e)ᶜ, markedKernel Q O i V J mk φ (reachedState X e J)| ≤
    ∑ᶠ J : Set ↥(range e)ᶜ, Q.stoppedKernel V J (fun _ => 1) fun l => (reachedState X e J l).1

theorem reachedState_range (X : Fin N → Marked m) (e : V ↪ Fin N) {j : ℕ} (g : Fin j ↪ ↥(range e)ᶜ) :
    (fun l => reachedState X e (range g) (Sum.map id (Equiv.ofInjective g g.injective) l)) =
      fun l => X (place e (Sum.map id g l)) := by
  funext l
  cases l <;> rfl

variable [Fintype V]

theorem sum_markedKernel (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ) (mk : V → Bool)
    (φ : (V → Marked m) → ℝ) {X : Fin N → Marked m}
    (hX : ∀ (e : V ↪ Fin N) (J : Set ↥(range e)ᶜ), IsTypical Q fun l => (reachedState X e J l).1) :
    ∑ e : V ↪ Fin N, ∑ᶠ J : Set ↥(range e)ᶜ, markedKernel Q O i V J mk φ (reachedState X e J) =
      ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1), 1 / (j.factorial : ℝ) *
        ∑ e : V ⊕ Fin j ↪ Fin N, markedKernel Q O i V (Fin j) mk φ fun l => X (e l) := by
  refine sum_reached X (fun J _ Y => markedKernel Q O i V J mk φ Y) _ (fun e j g => ?_) fun e J hJ => ?_
  · rw [← reachedState_range]
    exact markedKernel_comap hε hτ O i mk φ (Equiv.ofInjective g g.injective) (hX e (range g))
  · exact markedKernel_eq_zero O i mk φ (hX e J) (by rwa [Nat.card_coe_set_eq])

theorem sum_stoppedKernel (hε : 0 < Q.ε) {X : Fin N → Marked m}
    (hX : ∀ (e : V ↪ Fin N) (J : Set ↥(range e)ᶜ), IsTypical Q fun l => (reachedState X e J l).1) :
    ∑ e : V ↪ Fin N, ∑ᶠ J : Set ↥(range e)ᶜ, Q.stoppedKernel V J (fun _ => 1) (fun l => (reachedState X e J l).1) =
      ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1), 1 / (j.factorial : ℝ) *
        ∑ e : V ⊕ Fin j ↪ Fin N, Q.stoppedKernel V (Fin j) (fun _ => 1) fun l => (X (e l)).1 := by
  refine sum_reached X (fun J _ Y => Q.stoppedKernel V J (fun _ => 1) fun l => (Y l).1) _ (fun e j g => ?_)
    fun e J hJ => ?_
  · have h := stoppedKernel_comap hε (Equiv.ofInjective g g.injective) (hX e (range g))
    have h2 := reachedState_range X e g
    rw [← h]
    exact congrArg (fun Y : V ⊕ Fin j → Marked m => Q.stoppedKernel V (Fin j) (fun _ => 1) fun l => (Y l).1) h2.symm
  · exact stoppedKernel_eq_zero (hX e J) (by rwa [Nat.card_coe_set_eq])

/-- The one-slab identity, summed over the places of the roots. -/
theorem pointwise_step (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (O : Observation m) (i : ℕ) (mk : V → Bool)
    (φ : (V → Marked m) → ℝ) {X : Fin N → Marked m} (hX : IsGoodState Q O i mk φ X) :
    |∑ e : V ↪ Fin N, φ (dropRecords mk fun a => evolve Q O i X (e a)) -
        ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1), 1 / (j.factorial : ℝ) *
          ∑ e : V ⊕ Fin j ↪ Fin N, markedKernel Q O i V (Fin j) mk φ fun l => X (e l)| ≤
      ∑ j ∈ Finset.range (Q.freshBound (Nat.card V) + 1), 1 / (j.factorial : ℝ) *
        ∑ e : V ⊕ Fin j ↪ Fin N, Q.stoppedKernel V (Fin j) (fun _ => 1) fun l => (X (e l)).1 := by
  rw [← sum_markedKernel hε hτ O i mk φ hX.typical, ← sum_stoppedKernel hε hX.typical, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have h : (fun a : V => evolve Q O i X (e a)) = fun a => evolve Q O i (fun l => X (place e l)) (.inl a) :=
    funext fun a => (evolve_relabel hε hτ O i (Equiv.ofBijective _ (place_bijective e)) X (.inl a)).symm
  rw [h]
  exact hX.identity e

end Places

end HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux
