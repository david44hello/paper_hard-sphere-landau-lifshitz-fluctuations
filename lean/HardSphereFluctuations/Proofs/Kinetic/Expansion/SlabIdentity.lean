-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.RootedForest
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabHistory
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Relabel
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabIdentity.Resum

@[expose] public section

/-!
# The one-slab identity for one configuration

The labels are `S ⊕ U`: the roots `S` and all other particles `U`. For almost every start and all incoming records, a
function of the evolved roots is the sum of the kernels (4.9) over the reached sets `J ⊆ U`, up to the stopped kernels.
The unreached particles are summed with [O, (4.2)].
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SlabIdentityAux

/-- A null set of starts of some of the labels is a null set of starts of all labels. -/
theorem ae_part {A B V : Type} [Finite A] [Finite B] [Finite V] (e : A ⊕ B ≃ V) {P : (B → Phase) → Prop}
    (h : ∀ᵐ y ∂(phaseVolume B), P y) : ∀ᵐ x ∂(phaseVolume V), P fun b => x (e (.inr b)) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite V
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : V => Phase) e).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi fun _ : A ⊕ B => Phase
  exact (Measure.quasiMeasurePreserving_snd.comp (h2.comp h1).quasiMeasurePreserving).ae h

section Bound

variable {S U : Type} [Finite S] [Finite U] {Q : Slab} {m : ℕ}

theorem rootedBlocks_invariant (M : ℕ) : IsInvariant fun _ _ a root => rootedBlocks a root M :=
  fun _ _ _ _ e _ _ _ _ h hr => rootedBlocks_congr e M h hr

theorem stoppedCount_invariant (M : ℕ) : IsInvariant fun _ _ a root => stoppedCount a root M :=
  fun _ _ _ _ e _ _ _ _ h hr => stoppedCount_congr e M h hr

/-- The identity for a start outside the null sets. -/
theorem identity_of_regular (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hM : 2 ≤ Q.M) (O : Observation m) (i : ℕ) (mk : S → Bool)
    {φ : (S → Marked m) → ℝ} (hφ : ∀ X, |φ X| ≤ 1) {X : S ⊕ U → Marked m}
    (hX : ∀ 𝒞, IsInternal Q 𝒞 fun l => (X l).1)
    (hfull : ∃ 𝒞₀, Q.IsAutonomous 𝒞₀ (fun l => (X l).1) ∧ (∀ 𝒞, Q.IsAutonomous 𝒞 (fun l => (X l).1) → 𝒞 = 𝒞₀) ∧
      ∀ t ∈ Icc 0 Q.τ, ∀ l, Q.clusterFlow 𝒞₀ (fun l => (X l).1) t l = Q.flow (fun l => (X l).1) t l)
    (hA : ∀ J : Set U, ∃ 𝒞₀ : Setoid (Jᶜ : Set U), Q.IsAutonomous 𝒞₀ (fun u => (X (splitEquiv S J (.inr u))).1) ∧
      ∀ 𝒞, Q.IsAutonomous 𝒞 (fun u => (X (splitEquiv S J (.inr u))).1) → 𝒞 = 𝒞₀) :
    |φ (dropRecords mk fun a => evolve Q O i X (.inl a)) -
        ∑ᶠ J : Set U, markedKernel Q O i S J mk φ fun k => X (splitEquiv S J (.inl k))| ≤
      ∑ᶠ J : Set U, Q.stoppedKernel S J (fun _ => 1) fun k => (X (splitEquiv S J (.inl k))).1 := by
  classical
  have := fun V [Finite V] => finite_setoid V
  have hin : ∀ J : Set U, ∀ r, IsInternal Q r fun k => (X (splitEquiv S J (.inl k))).1 := fun J r => by
    have h := isInternal_restrict hε inl_injective
      (isSaturated_inl (isSplit_glued (e := splitEquiv S J) r ⊥)) (hX (glued (splitEquiv S J) r ⊥))
    rwa [comap_inl_glued] at h
  obtain ⟨𝒞₀, h0, huniq, hflow⟩ := hfull
  have hmain : φ (dropRecords mk fun a => evolve Q O i X (.inl a)) = ∑ᶠ 𝒞 : Setoid (S ⊕ U),
      if AllClusters Q 𝒞 (fun l => (X l).1) then φ (dropRecords mk fun a => clusterEvolve Q O i 𝒞 X (.inl a)) *
        (compat (Q.Clash 𝒞 fun l => (X l).1) univ : ℝ) else 0 := by
    rw [sum_autonomous h0 huniq fun 𝒞 => φ (dropRecords mk fun a => clusterEvolve Q O i 𝒞 X (.inl a))]
    simp only [evolve_eq_clusterEvolve hε hτ O i hflow]
  have hker := resum hε hτ O i (rootedBlocks_invariant Q.M) (fun Y => φ (dropRecords mk Y)) hX hA
  have hstop := resum hε hτ O i (stoppedCount_invariant Q.M) (fun _ => 1) hX hA
  simp only [one_mul] at hstop
  simp only [markedKernel_eq hε hτ O i mk φ (hin _), stoppedKernel_eq]
  rw [hmain, ← hker, ← hstop, finsum_sub_type]
  refine abs_finsum_le fun 𝒞 => ?_
  by_cases hcl : AllClusters Q 𝒞 fun l => (X l).1
  · rw [ite_eq_left hcl, ite_eq_left hcl, ite_eq_left hcl, ← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hφ _)).trans ?_
    exact_mod_cast rooted_forest_stopping (fun _ _ => clash_symm) (IsRoot 𝒞) hM
  · simp only [ite_eq_right hcl, sub_self, abs_zero, le_refl]

end Bound

end SlabIdentityAux

open SlabIdentityAux in
/-- [O, (4.3), (4.5)] for one configuration, with records. -/
theorem slab_identity (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) {Q : Slab} (hε : 0 < Q.ε) (hτ : 0 < Q.τ)
    (hM : 2 ≤ Q.M) {m : ℕ} {O : Observation m} (hO : O.start ≤ O.stop) (i : ℕ) {S U : Type} [Finite S] [Finite U]
    (mk : S → Bool) {φ : (S → Marked m) → ℝ} (hφ : ∀ X, |φ X| ≤ 1) :
    ∀ᵐ x ∂(phaseVolume (S ⊕ U)), ∀ ρ : S ⊕ U → Rec m,
      |φ (dropRecords mk fun a => evolve Q O i (fun l => (x l, ρ l)) (.inl a)) -
          ∑ᶠ J : Set U, markedKernel Q O i S J mk φ
            fun l => (x (Sum.map id Subtype.val l), ρ (Sum.map id Subtype.val l))| ≤
        ∑ᶠ J : Set U, Q.stoppedKernel S J (fun _ => 1) fun l => x (Sum.map id Subtype.val l) := by
  have := finite_setoid (S ⊕ U)
  have hin : ∀ᵐ x ∂(phaseVolume (S ⊕ U)), ∀ 𝒞, IsInternal Q 𝒞 x := ae_all_iff.2 fun 𝒞 => ae_isInternal hTR hε hτ 𝒞
  have hpart : ∀ᵐ x ∂(phaseVolume (S ⊕ U)), ∀ J : Set U, ∃ 𝒞₀ : Setoid (Jᶜ : Set U),
      Q.IsAutonomous 𝒞₀ (fun u => x (splitEquiv S J (.inr u))) ∧
        ∀ 𝒞, Q.IsAutonomous 𝒞 (fun u => x (splitEquiv S J (.inr u))) → 𝒞 = 𝒞₀ :=
    ae_all_iff.2 fun J => ae_part (splitEquiv S J)
      (P := fun y => ∃ 𝒞₀ : Setoid (Jᶜ : Set U), Q.IsAutonomous 𝒞₀ y ∧ ∀ 𝒞, Q.IsAutonomous 𝒞 y → 𝒞 = 𝒞₀)
      ((hAP Q hε hτ (Jᶜ : Set U)).mono fun _ ⟨𝒞₀, h0, huniq, _⟩ => ⟨𝒞₀, h0, huniq⟩)
  filter_upwards [hin, hpart, hAP Q hε hτ (S ⊕ U)] with x hx hA hfull ρ
  have h := identity_of_regular hε hτ hM O i mk hφ (X := fun l => (x l, ρ l)) hx hfull hA
  simpa only [splitEquiv_inl] using h

end HardSphereFluctuations.Proofs.Kinetic
