-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Relabel.AlmostEvery
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization.Algebra
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization.Restriction

@[expose] public section

/-!
# The size of a layer with a nonzero weight

The last collision of a cluster is accepted, and it merges the whole cluster. So a cluster has at most `Λ` labels. A block
has fewer than `M` clusters and contains a root. This bounds the number of the fresh labels.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorizationAux

open MeasureTheory Set Filter TrajectoryAux RestartAux RelabelAux

variable {B V W : Type} [Finite B] [Finite V] [Finite W] {Q : Slab}

/-! ### The last collision of a cluster -/

/-- The evolution is a motion, or no velocity jumps. -/
theorem flow_cases (Q : Slab) (X : B → Phase) :
    IsSphereMotion Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (fun k => X ((Finite.equivFin B).symm k)) (onFin (Q.flow X)) ∨
      ∀ t a, (Q.flow X t a).2 = leftVelocity (Q.flow X) t a := by
  rw [onFin_flow]
  refine (dynamics_cases Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card B) _).imp id fun h t a => ?_
  have hv : ∀ s, (Q.flow X s a).2 = (X a).2 := fun s => by simp [Slab.flow, h]
  rw [leftVelocity, hv]
  simp only [hv]
  exact tendsto_const_nhds.limUnder_eq.symm

/-- The rule accepts a contact at which the velocity jumps. -/
theorem flow_accepts (X : B → Phase) {t : ℝ} (ht : t ∈ Ioc 0 Q.τ) {a b : B} (h : Scatters Q.ε (Q.flow X) t a b) :
    Q.Accepts (Q.flow X) t a b := by
  rcases flow_cases Q X with hZ | hZ
  · by_contra hno
    refine h.2 (velocity_of_rejected hZ ht fun j hc hr => hno ?_)
    rwa [← hZ.binary t ⟨ht.1.le, ht.2⟩ _ _ _ h.1 hc] at hr
  · exact absurd (hZ t a) ((scatters_iff _ _ _).1 h).2

/-- The edges that generate the merged cluster. -/
def Edge (ε τ : ℝ) {n : ℕ} (Y : ℝ → Fin n → Phase) (t : ℝ) (i j a b : Fin n) : Prop :=
  (a = i ∧ b = j) ∨ ∃ s, (s, a, b) ∈ slabCollisions ε τ Y t

/-- No two contacts of the evolution happen at the same time. -/
def NoTies (Q : Slab) (X : B → Phase) : Prop := ∀ t ∈ Ioc 0 Q.τ, ∀ a b c d, Meets Q.ε (Q.flow X) t a b →
  Meets Q.ε (Q.flow X) t c d → (c = a ∧ d = b) ∨ (c = b ∧ d = a)

theorem ae_noTies (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) : ∀ᵐ X ∂(phaseVolume B), NoTies Q X := by
  have h := (hTR Q.ε Q.τ Q.Λ Q.Γ (Nat.card B) hε hτ).1
  rw [← phaseVolume_eq] at h
  filter_upwards [ae_restrict (Finite.equivFin B).symm.injective h] with X hX t ht a b c d hab hcd
  obtain ⟨Z, hZ, htie⟩ := hX
  have hmotion : IsSphereMotion Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (fun k => X ((Finite.equivFin B).symm k))
      (onFin (Q.flow X)) := by
    rw [onFin_flow]
    unfold sphereDynamics
    rw [dite_eq_left ⟨Z, hZ⟩]
    exact Exists.choose_spec (⟨Z, hZ⟩ : ∃ Z, IsSphereMotion Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) _ Z)
  have heq := motion_unique hε (slabRule_fair Q.ε Q.τ Q.Λ Q.Γ) hmotion hZ
  have hcon : ∀ i j, IsIncomingContact Q.ε (onFin (Q.flow X)) t i j ↔ IsIncomingContact Q.ε Z t i j := fun i j =>
    contact_congr (preVelocity_congr ht.1 fun s hs => heq ⟨hs.1, hs.2.le.trans ht.2⟩) (heq ⟨ht.1.le, ht.2⟩)
  have := htie t ⟨ht.1.le, ht.2⟩ _ _ _ _ ((hcon _ _).1 hab) ((hcon _ _).1 hcd)
  simpa using this

theorem slabIndex_eq_one {τ t : ℝ} (ht : t ∈ Ioc 0 τ) : slabIndex τ t = 1 := by
  have hτ : 0 < τ := ht.1.trans_le ht.2
  unfold slabIndex
  rw [Nat.ceil_eq_iff one_ne_zero]
  constructor
  · simpa using div_pos ht.1 hτ
  · simpa using (div_le_one hτ).2 ht.2

theorem scatter_times_finite (X : B → Phase) :
    {t | t ∈ Ioc 0 Q.τ ∧ ∃ a b, Scatters Q.ε (Q.flow X) t a b}.Finite := by
  rcases flow_cases Q X with h | h
  · refine (contactTimes_finite h).subset ?_
    rintro t ⟨ht, a, b, hab⟩
    exact ⟨⟨ht.1.le, ht.2⟩, _, _, hab.1⟩
  · refine finite_empty.subset ?_
    rintro t ⟨-, a, b, hab⟩
    exact ((scatters_iff _ _ _).1 hab).2 (h t a)

theorem eq_of_eqvGen {α : Type*} {R : α → α → Prop} (h : ∀ a b, ¬ R a b) {a b : α} (hab : Relation.EqvGen R a b) :
    a = b := by
  induction hab with
  | rel a b hab => exact absurd hab (h a b)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- A collision not later than the last collision `(t, a, b)` is an edge of the merged cluster of `(t, a, b)`. -/
theorem edge_of_scatters (hε : 0 < Q.ε) {X : B → Phase} (hX : NoTies Q X) {t s : ℝ} (ht : t ∈ Ioc 0 Q.τ) {a b c d : B}
    (hab : Scatters Q.ε (Q.flow X) t a b) (hs : s ∈ Ioc 0 Q.τ) (hst : s ≤ t)
    (hcd : Scatters Q.ε (Q.flow X) s c d) :
    Relation.EqvGen (Edge Q.ε Q.τ (onFin (Q.flow X)) t (Finite.equivFin B a) (Finite.equivFin B b))
      (Finite.equivFin B c) (Finite.equivFin B d) := by
  have hlow : ((slabIndex Q.τ t : ℝ) - 1) * Q.τ < s := by
    rw [slabIndex_eq_one ht]
    simpa using hs.1
  rcases hst.eq_or_lt with rfl | hlt
  · rcases hX s hs a b c d hab.1 hcd.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .rel _ _ (.inl ⟨rfl, rfl⟩)
    · exact .symm _ _ (.rel _ _ (.inl ⟨rfl, rfl⟩))
  · have hne : Finite.equivFin B c ≠ Finite.equivFin B d := hcd.1.2.1
    rcases lt_or_gt_of_ne hne with h | h
    · exact .rel _ _ (.inr ⟨s, hlow, hlt, h, hcd⟩)
    · exact .symm _ _ (.rel _ _ (.inr ⟨s, hlow, hlt, h, flow_scatters_symm hε X hs.2 hcd⟩))

/-- A cluster has at most `Λ` labels. -/
theorem card_le_of_isCluster (hε : 0 < Q.ε) (hΛ : 1 ≤ Q.Λ) {X : B → Phase} (hX : NoTies Q X) (hC : Q.IsCluster X) :
    Nat.card B ≤ Q.Λ := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact (Finite.card_le_one_iff_subsingleton.2 hB).trans hΛ
  obtain ⟨a₀, b₀, hne⟩ := hB
  let S : Set ℝ := {t | t ∈ Ioc 0 Q.τ ∧ ∃ a b, Scatters Q.ε (Q.flow X) t a b}
  have hS : S.Nonempty := by
    by_contra hS
    rw [not_nonempty_iff_eq_empty] at hS
    refine hne (eq_of_eqvGen (fun a b => ?_) (hC a₀ b₀))
    rintro ⟨t, ht, hab⟩
    exact (hS ▸ (show t ∈ S from ⟨ht, a, b, hab⟩) : t ∈ (∅ : Set ℝ))
  obtain ⟨t, ⟨ht, a, b, hab⟩, hmax⟩ := (scatter_times_finite X).exists_maximal hS
  have hle : ∀ s ∈ S, s ≤ t := fun s hs => (le_total s t).elim id fun h => hmax hs h
  have huniv : mergedCluster Q.ε Q.τ (onFin (Q.flow X)) t (Finite.equivFin B a) (Finite.equivFin B b) = univ := by
    refine eq_univ_of_forall fun k => ?_
    obtain ⟨k, rfl⟩ := (Finite.equivFin B).surjective k
    refine eqvGen_map (S := Edge Q.ε Q.τ (onFin (Q.flow X)) t (Finite.equivFin B a) (Finite.equivFin B b))
      (Finite.equivFin B) (fun c d hcd => ?_) (hC a k)
    obtain ⟨s, hs, hcd⟩ := hcd
    exact edge_of_scatters hε hX ht hab hs (hle s ⟨hs, c, d, hcd⟩) hcd
  have hrule := (flow_accepts X ht hab).1
  rw [huniv, ncard_univ, Nat.card_fin] at hrule
  exact hrule

/-! ### Counting the labels of a layer -/

theorem card_eq_sum_classes (π : Setoid W) : Nat.card W = ∑ᶠ q : Quotient π, Nat.card (ClassOf π q) := by
  classical
  have := Fintype.ofFinite W
  have := Fintype.ofFinite (Quotient π)
  rw [finsum_eq_sum_of_fintype, ← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk π)).symm

theorem card_le_of_classes (π : Setoid W) {N : ℕ} (h : ∀ q, Nat.card (ClassOf π q) ≤ N) :
    Nat.card W ≤ Nat.card (Quotient π) * N := by
  have := Fintype.ofFinite (Quotient π)
  rw [card_eq_sum_classes π, finsum_eq_sum_of_fintype]
  refine (Finset.sum_le_card_nsmul _ _ N fun q _ => h q).trans ?_
  simp [Nat.card_eq_fintype_card]

/-- A block with a nonzero weight has at most `(M - 1) Λ` labels. -/
theorem card_le_of_blockWeight (hε : 0 < Q.ε) (hΛ : 1 ≤ Q.Λ) {𝒞 : Setoid B} {X : B → Phase}
    (hX : ∀ q, NoTies Q fun k : ClassOf 𝒞 q => X k) (hw : Q.blockWeight 𝒞 X ≠ 0) :
    Nat.card B ≤ (Q.M - 1) * Q.Λ := by
  classical
  unfold Slab.blockWeight at hw
  by_cases h : (∀ q, Q.IsCluster fun k : ClassOf 𝒞 q => X k) ∧ Nat.card (Quotient 𝒞) < Q.M
  · exact (card_le_of_classes 𝒞 fun q => card_le_of_isCluster hε hΛ (hX q) (h.1 q)).trans
      (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt h.2))
  · exact absurd (ite_eq_right h) hw

theorem blockWeight_ne_zero {𝓑 𝒞 : Setoid W} {X : W → Phase} (hw : Q.layerWeight (mkLayer 𝓑 𝒞) X ≠ 0)
    (b : Quotient 𝓑) : Q.blockWeight (𝒞.comap (Subtype.val : ClassOf 𝓑 b → W)) (fun k => X k) ≠ 0 := by
  have := Fintype.ofFinite (Quotient 𝓑)
  intro h0
  refine hw ?_
  change ∏ᶠ b : Quotient 𝓑, Q.blockWeight (𝒞.comap (Subtype.val : ClassOf 𝓑 b → W)) (fun k => X k) = 0
  rw [finprod_eq_prod_of_fintype]
  exact Finset.prod_eq_zero (Finset.mem_univ b) h0

/-- A layer with roots in all blocks and more labels than this bound has the weight zero, for almost every start. -/
theorem ae_layerWeight_eq_zero (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (hΛ : 1 ≤ Q.Λ) {r : V → W}
    {𝓑 : Setoid W} (𝒞 : Setoid W) (hr : ∀ l, ∃ a, 𝓑 (r a) l) (hc : Nat.card V * ((Q.M - 1) * Q.Λ) < Nat.card W) :
    ∀ᵐ X ∂(phaseVolume W), Q.layerWeight (mkLayer 𝓑 𝒞) X = 0 := by
  have hX : ∀ᵐ X ∂(phaseVolume W), ∀ (b : Quotient 𝓑) (q : Quotient (𝒞.comap (Subtype.val : ClassOf 𝓑 b → W))),
      NoTies Q fun k : ClassOf (𝒞.comap (Subtype.val : ClassOf 𝓑 b → W)) q => X k := by
    refine ae_all_iff.2 fun b => ae_all_iff.2 fun q => ?_
    exact ae_restrict (f := fun k : ClassOf (𝒞.comap (Subtype.val : ClassOf 𝓑 b → W)) q => (k.1.1 : W))
      (Subtype.val_injective.comp Subtype.val_injective) (ae_noTies hTR hε hτ)
  filter_upwards [hX] with X hX
  by_contra hw
  refine hc.not_ge ?_
  have hb : ∀ b : Quotient 𝓑, Nat.card (ClassOf 𝓑 b) ≤ (Q.M - 1) * Q.Λ := fun b =>
    card_le_of_blockWeight hε hΛ (𝒞 := 𝒞.comap (Subtype.val : ClassOf 𝓑 b → W)) (X := fun k => X k) (hX b)
      (blockWeight_ne_zero hw b)
  have hsurj : Function.Surjective fun a => Quotient.mk 𝓑 (r a) := fun b => by
    obtain ⟨l, rfl⟩ := Quotient.exists_rep b
    obtain ⟨a, ha⟩ := hr l
    exact ⟨a, Quotient.sound ha⟩
  exact (card_le_of_classes 𝓑 hb).trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_surjective _ hsurj))

end HardSphereFluctuations.Proofs.Kinetic.FactorizationAux
