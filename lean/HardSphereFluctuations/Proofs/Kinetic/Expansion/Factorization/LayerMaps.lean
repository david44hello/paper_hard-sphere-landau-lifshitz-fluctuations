-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Relabel.AlmostEvery
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization.Algebra
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization.Restriction

@[expose] public section

/-!
# The weight and the evolution of a layer under maps of the labels

The weight of a layer is a product over the blocks, and the evolution of a label depends on its cluster only. So both are
equivariant under a renaming, and on a disjoint union of two layers they split.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorizationAux

open MeasureTheory Set Filter RelabelAux

variable {W W' W₁ W₂ : Type} [Finite W] [Finite W'] [Finite W₁] [Finite W₂] {Q : Slab}

/-- In every block the collisions of the juxtaposed clusters are symmetric. -/
def GoodLayer (Q : Slab) (𝓑 𝒞 : Setoid W) (X : W → Phase) : Prop :=
  ∀ b : Quotient 𝓑, ScattersSymm Q.ε (Q.clusterFlow (𝒞.comap (Subtype.val : ClassOf 𝓑 b → W)) fun k => X k) Q.τ

theorem ae_goodLayer (hTR : TruncatedFlowRegular) (hε : 0 < Q.ε) (hτ : 0 < Q.τ) (𝓑 𝒞 : Setoid W) :
    ∀ᵐ X ∂(phaseVolume W), GoodLayer Q 𝓑 𝒞 X :=
  ae_all_iff.2 fun b => ae_restrict Subtype.val_injective
    ((ae_contact_times hTR hε hτ (𝒞.comap (Subtype.val : ClassOf 𝓑 b → W))).mono fun X hX =>
      scattersSymm_of_contact_times hε _ X hX)

theorem layerWeight_mk (𝓑 𝒞 : Setoid W) (X : W → Phase) : Q.layerWeight (mkLayer 𝓑 𝒞) X =
    ∏ᶠ b : Quotient 𝓑, Q.blockWeight (𝒞.comap (Subtype.val : ClassOf 𝓑 b → W)) fun k => X k := rfl

/-- The weight of a block that is the image of another block. -/
theorem blockWeight_local (hε : 0 < Q.ε) {f : W' → W} {𝓑' 𝒞' : Setoid W'} {𝓑 𝒞 : Setoid W} {b' : Quotient 𝓑'}
    {b : Quotient 𝓑} (E : ClassOf 𝓑' b' ≃ ClassOf 𝓑 b) (hE : ∀ k, (E k).1 = f k.1)
    (h𝒞 : ∀ k k', 𝒞' k k' ↔ 𝒞 (f k) (f k')) {X : W → Phase} (hX : GoodLayer Q 𝓑 𝒞 X) :
    Q.blockWeight (𝒞'.comap (Subtype.val : ClassOf 𝓑' b' → W')) (fun k => X (f k)) =
      Q.blockWeight (𝒞.comap (Subtype.val : ClassOf 𝓑 b → W)) fun k => X k := by
  have h1 : 𝒞'.comap (Subtype.val : ClassOf 𝓑' b' → W') = (𝒞.comap (Subtype.val : ClassOf 𝓑 b → W)).comap E := by
    refine Setoid.ext fun k k' => ?_
    change 𝒞' k.1 k'.1 ↔ 𝒞 (E k).1 (E k').1
    rw [hE, hE]
    exact h𝒞 _ _
  have h2 : (fun k : ClassOf 𝓑' b' => X (f k)) = fun k => X (E k) := funext fun k => by rw [hE]
  rw [h1, h2]
  exact blockWeight_renamed_of_symm hε E _ _ (hX b)

/-- The weight of a layer does not depend on the names of the labels. -/
theorem layerWeight_rename (hε : 0 < Q.ε) (e : W' ≃ W) {𝓑 𝒞 : Setoid W} {X : W → Phase} (hX : GoodLayer Q 𝓑 𝒞 X) :
    Q.layerWeight (mkLayer (𝓑.comap e) (𝒞.comap e)) (fun k => X (e k)) = Q.layerWeight (mkLayer 𝓑 𝒞) X := by
  rw [layerWeight_mk, layerWeight_mk]
  refine finprod_eq_of_bijective _ (quotEquiv e 𝓑).bijective fun b' => ?_
  exact blockWeight_local hε (classEquiv e 𝓑 b') (fun _ => rfl) (fun _ _ => Iff.rfl) hX

/-! ### The blocks of a disjoint union -/

section Join

variable {𝓑₁ 𝒞₁ : Setoid W₁} {𝓑₂ 𝒞₂ : Setoid W₂}

omit [Finite W₁] [Finite W₂] in
theorem joinQuotient_bijective : Function.Bijective (Sum.elim
    (fun b : Quotient 𝓑₁ => Quotient.map' (s₂ := joinSetoid 𝓑₁ 𝓑₂) Sum.inl (fun _ _ h => join_inl_inl.2 h) b)
    (fun b : Quotient 𝓑₂ => Quotient.map' (s₂ := joinSetoid 𝓑₁ 𝓑₂) Sum.inr (fun _ _ h => join_inr_inr.2 h) b)) := by
  constructor
  · rintro (b | b) (b' | b') h <;> obtain ⟨l, rfl⟩ := Quotient.exists_rep b <;>
      obtain ⟨l', rfl⟩ := Quotient.exists_rep b'
    · exact congrArg Sum.inl (Quotient.sound (join_inl_inl.1 (Quotient.exact h)))
    · exact absurd (Quotient.exact h) join_inl_inr
    · exact absurd (Quotient.exact h) join_inr_inl
    · exact congrArg Sum.inr (Quotient.sound (join_inr_inr.1 (Quotient.exact h)))
  · intro b
    obtain ⟨l | l, rfl⟩ := Quotient.exists_rep b
    · exact ⟨.inl (Quotient.mk _ l), rfl⟩
    · exact ⟨.inr (Quotient.mk _ l), rfl⟩

/-- The class of a label of the first half. -/
def classInl (l : W₁) : ClassOf 𝓑₁ (Quotient.mk _ l) ≃ ClassOf (joinSetoid 𝓑₁ 𝓑₂) (Quotient.mk _ (.inl l)) where
  toFun k := ⟨.inl k.1, Quotient.sound (join_inl_inl.2 (Quotient.exact k.2))⟩
  invFun
    | ⟨.inl k, h⟩ => ⟨k, Quotient.sound (join_inl_inl.1 (Quotient.exact h))⟩
    | ⟨.inr _, h⟩ => absurd (Quotient.exact h) join_inr_inl
  left_inv _ := rfl
  right_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, h⟩ => absurd (Quotient.exact h) join_inr_inl

/-- The class of a label of the second half. -/
def classInr (l : W₂) : ClassOf 𝓑₂ (Quotient.mk _ l) ≃ ClassOf (joinSetoid 𝓑₁ 𝓑₂) (Quotient.mk _ (.inr l)) where
  toFun k := ⟨.inr k.1, Quotient.sound (join_inr_inr.2 (Quotient.exact k.2))⟩
  invFun
    | ⟨.inr k, h⟩ => ⟨k, Quotient.sound (join_inr_inr.1 (Quotient.exact h))⟩
    | ⟨.inl _, h⟩ => absurd (Quotient.exact h) join_inl_inr
  left_inv _ := rfl
  right_inv
    | ⟨.inr _, _⟩ => rfl
    | ⟨.inl _, h⟩ => absurd (Quotient.exact h) join_inl_inr

theorem finprod_sum_elim {α β M : Type*} [Finite α] [Finite β] [CommMonoid M] (f : α → M) (g : β → M) :
    ∏ᶠ x, Sum.elim f g x = (∏ᶠ a, f a) * ∏ᶠ b, g b := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
  simp

/-- The weight of a disjoint union is the product of the weights. -/
theorem layerWeight_join (hε : 0 < Q.ε) {X : W₁ ⊕ W₂ → Phase}
    (hX : GoodLayer Q (joinSetoid 𝓑₁ 𝓑₂) (joinSetoid 𝒞₁ 𝒞₂) X) :
    Q.layerWeight (mkLayer (joinSetoid 𝓑₁ 𝓑₂) (joinSetoid 𝒞₁ 𝒞₂)) X =
      Q.layerWeight (mkLayer 𝓑₁ 𝒞₁) (fun k => X (.inl k)) * Q.layerWeight (mkLayer 𝓑₂ 𝒞₂) fun k => X (.inr k) := by
  rw [layerWeight_mk, layerWeight_mk, layerWeight_mk, ← finprod_sum_elim]
  refine (finprod_eq_of_bijective _ joinQuotient_bijective ?_).symm
  rintro (b | b) <;> obtain ⟨l, rfl⟩ := Quotient.exists_rep b
  · exact blockWeight_local hε (classInl l) (fun _ => rfl) (fun _ _ => join_inl_inl.symm) hX
  · exact blockWeight_local hε (classInr l) (fun _ => rfl) (fun _ _ => join_inr_inr.symm) hX

end Join

/-! ### The evolution of a label -/

variable {m : ℕ} (O : Observation m) (i : ℕ)


/-- The labels in the cluster of `l`, inside its block. -/
abbrev Nest (𝓑 𝒞 : Setoid W) (l : W) : Type :=
  ClassOf (𝒞.comap (Subtype.val : ClassOf 𝓑 (Quotient.mk 𝓑 l) → W)) (Quotient.mk _ ⟨l, rfl⟩)

/-- The cluster of an image. -/
def nestMap {f : W' → W} {𝓑' 𝒞' : Setoid W'} {𝓑 𝒞 : Setoid W} (h𝓑 : ∀ k k', 𝓑' k k' ↔ 𝓑 (f k) (f k'))
    (h𝒞 : ∀ k k', 𝒞' k k' ↔ 𝒞 (f k) (f k')) (l : W') (k : Nest 𝓑' 𝒞' l) : Nest 𝓑 𝒞 (f l) :=
  ⟨⟨f k.1.1, Quotient.sound ((h𝓑 _ _).1 (Quotient.exact k.1.2))⟩, Quotient.sound (by
    have hk : 𝒞' k.1.1 l := (Quotient.exact k.2 : (𝒞'.comap Subtype.val) k.1 ⟨l, rfl⟩)
    exact (h𝒞 _ _).1 hk)⟩

omit [Finite W] [Finite W'] in
theorem nestMap_bijective {f : W' → W} (hf : Function.Injective f) {𝓑' 𝒞' : Setoid W'} {𝓑 𝒞 : Setoid W}
    (h𝓑 : ∀ k k', 𝓑' k k' ↔ 𝓑 (f k) (f k')) (h𝒞 : ∀ k k', 𝒞' k k' ↔ 𝒞 (f k) (f k')) (l : W')
    (hr : ∀ k, 𝓑 k (f l) → k ∈ range f) : Function.Bijective (nestMap h𝓑 h𝒞 l) := by
  constructor
  · intro k k' h
    have h' : f k.1.1 = f k'.1.1 := congrArg (fun k : Nest 𝓑 𝒞 (f l) => k.1.1) h
    exact Subtype.ext (Subtype.ext (hf h'))
  · rintro ⟨⟨k, hk⟩, hk'⟩
    obtain ⟨k, rfl⟩ := hr k (Quotient.exact hk)
    have h𝒞k : 𝒞 (f k) (f l) :=
      (Quotient.exact hk' : (𝒞.comap (Subtype.val : ClassOf 𝓑 (Quotient.mk 𝓑 (f l)) → W)) ⟨f k, hk⟩ ⟨f l, rfl⟩)
    exact ⟨⟨⟨k, Quotient.sound ((h𝓑 _ _).2 (Quotient.exact hk))⟩, Quotient.sound (by
      change 𝒞' k l
      exact (h𝒞 _ _).2 h𝒞k)⟩, rfl⟩

/-- The evolution of a label depends on its cluster only. -/
theorem layerEvolve_local (hε : 0 < Q.ε) (hτ : 0 < Q.τ) {f : W' → W} (hf : Function.Injective f) {𝓑' 𝒞' : Setoid W'}
    {𝓑 𝒞 : Setoid W} (h𝓑 : ∀ k k', 𝓑' k k' ↔ 𝓑 (f k) (f k')) (h𝒞 : ∀ k k', 𝒞' k k' ↔ 𝒞 (f k) (f k')) (l : W')
    (hr : ∀ k, 𝓑 k (f l) → k ∈ range f) (X : W → Marked m) :
    layerEvolve Q O i (mkLayer 𝓑' 𝒞') (fun k => X (f k)) l = layerEvolve Q O i (mkLayer 𝓑 𝒞) X (f l) :=
  evolve_renamed hε hτ O i (Equiv.ofBijective _ (nestMap_bijective hf h𝓑 h𝒞 l hr)) (fun k : Nest 𝓑 𝒞 (f l) => X k.1.1)
    ⟨⟨l, rfl⟩, rfl⟩

end HardSphereFluctuations.Proofs.Kinetic.FactorizationAux
