-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Unfold.Chronicle

@[expose] public section

/-!
# The conditions of one slab

The conditions of a layered diagram on one slab, for any type of lines. They survive an embedding of the lines into a
larger set whose new lines are not present in the slab, and they follow from the conditions of one step of the majorant.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.UnfoldAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Equivalence closures under an embedding -/

section Closure

variable {Λ₁ Λ₂ : Type} {e : Λ₁ → Λ₂}

theorem eqvGen_map_iff (he : Function.Injective e) {R : Λ₁ → Λ₁ → Prop} {R' : Λ₂ → Λ₂ → Prop}
    (h : ∀ x y, R' x y → x = y ∨ ∃ a b, e a = x ∧ e b = y ∧ R a b) (h' : ∀ a b, R a b → R' (e a) (e b)) (x y : Λ₂) :
    Relation.EqvGen R' x y ↔ x = y ∨ ∃ a b, e a = x ∧ e b = y ∧ Relation.EqvGen R a b := by
  constructor
  · intro hxy
    induction hxy with
    | rel x y hR =>
      rcases h x y hR with rfl | ⟨a, b, ha, hb, hab⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨a, b, ha, hb, .rel _ _ hab⟩
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with rfl | ⟨a, b, ha, hb, hab⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨b, a, hb, ha, .symm _ _ hab⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨a, b, ha, hb, hab⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨b', c, hb', hc, hbc⟩
        · exact Or.inr ⟨a, b, ha, hb, hab⟩
        · obtain rfl := he (hb'.trans hb.symm)
          exact Or.inr ⟨a, c, ha, hc, .trans _ _ _ hab hbc⟩
  · rintro (rfl | ⟨a, b, rfl, rfl, hab⟩)
    · exact .refl _
    · induction hab with
      | rel a b hR => exact .rel _ _ (h' a b hR)
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem eqvGen_map_iff_of_range (he : Function.Injective e) {R : Λ₁ → Λ₁ → Prop} {R' : Λ₂ → Λ₂ → Prop}
    (h : ∀ x y, R' x y → x = y ∨ ∃ a b, e a = x ∧ e b = y ∧ R a b) (h' : ∀ a b, R a b → R' (e a) (e b)) (a b : Λ₁) :
    Relation.EqvGen R' (e a) (e b) ↔ Relation.EqvGen R a b := by
  rw [eqvGen_map_iff he h h']
  constructor
  · rintro (hab | ⟨a', b', ha, hb, hab⟩)
    · rw [he hab]; exact .refl _
    · rwa [← he ha, ← he hb]
  · exact fun hab => Or.inr ⟨a, b, rfl, rfl, hab⟩

theorem contacts_map_iff {ℓ : List (Λ₁ × Λ₁ × Bool)} (x y : Λ₂) :
    Contacts (ℓ.map (mapC e)) x y ↔ ∃ a b, e a = x ∧ e b = y ∧ Contacts ℓ a b := by
  unfold Contacts
  simp only [List.mem_map, mapC, Prod.mk.injEq]
  constructor
  · rintro ⟨s, ⟨a, b, s'⟩, h, h1, h2, rfl⟩
    exact ⟨a, b, h1, h2, s', h⟩
  · rintro ⟨a, b, h1, h2, s, h⟩
    exact ⟨s, ⟨a, b, s⟩, h, h1, h2, rfl⟩

theorem hits_map_iff {ℓ : List (Λ₁ × Λ₁ × Bool)} (x y : Λ₂) :
    Hits (ℓ.map (mapC e)) x y ↔ ∃ a b, e a = x ∧ e b = y ∧ Hits ℓ a b := by
  unfold Hits
  simp only [List.mem_map, mapC, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b, s'⟩, h, h1, h2, h3⟩
    exact ⟨a, b, h1, h2, h3 ▸ h⟩
  · rintro ⟨a, b, h1, h2, h⟩
    exact ⟨⟨a, b, true⟩, h, h1, h2, rfl⟩

variable {ℓ : List (Λ₁ × Λ₁ × Bool)}

theorem contactClass_map (he : Function.Injective e) (a : Λ₁) :
    contactClass (ℓ.map (mapC e)) (e a) = e '' contactClass ℓ a := by
  ext y
  unfold contactClass
  rw [mem_ofPred_eq, eqvGen_map_iff he (fun x y h => Or.inr ((contacts_map_iff x y).1 h))
    fun a b h => (contacts_map_iff _ _).2 ⟨a, b, rfl, rfl, h⟩]
  constructor
  · rintro (rfl | ⟨a', b, ha, rfl, h⟩)
    · exact ⟨a, .refl _, rfl⟩
    · obtain rfl := he ha
      exact ⟨b, h, rfl⟩
  · rintro ⟨b, h, rfl⟩
    exact Or.inr ⟨a, b, rfl, rfl, h⟩

theorem hitClass_map (he : Function.Injective e) (a : Λ₁) :
    hitClass (ℓ.map (mapC e)) (e a) = e '' hitClass ℓ a := by
  ext y
  unfold hitClass
  rw [mem_ofPred_eq, eqvGen_map_iff he (fun x y h => Or.inr ((hits_map_iff x y).1 h))
    fun a b h => (hits_map_iff _ _).2 ⟨a, b, rfl, rfl, h⟩]
  constructor
  · rintro (rfl | ⟨a', b, ha, rfl, h⟩)
    · exact ⟨a, .refl _, rfl⟩
    · obtain rfl := he ha
      exact ⟨b, h, rfl⟩
  · rintro ⟨b, h, rfl⟩
    exact Or.inr ⟨a, b, rfl, rfl, h⟩

theorem contactClass_of_notMem (he : Function.Injective e) {l : Λ₂} (hl : l ∉ range e) :
    contactClass (ℓ.map (mapC e)) l = {l} := by
  ext y
  unfold contactClass
  rw [mem_ofPred_eq, eqvGen_map_iff he (fun x y h => Or.inr ((contacts_map_iff x y).1 h))
    fun a b h => (contacts_map_iff _ _).2 ⟨a, b, rfl, rfl, h⟩]
  constructor
  · rintro (rfl | ⟨a', b, ha, rfl, h⟩)
    · rfl
    · exact absurd ⟨a', ha⟩ hl
  · rintro rfl
    exact Or.inl rfl

theorem hitClass_of_notMem (he : Function.Injective e) {l : Λ₂} (hl : l ∉ range e) :
    hitClass (ℓ.map (mapC e)) l = {l} := by
  ext y
  unfold hitClass
  rw [mem_ofPred_eq, eqvGen_map_iff he (fun x y h => Or.inr ((hits_map_iff x y).1 h))
    fun a b h => (hits_map_iff _ _).2 ⟨a, b, rfl, rfl, h⟩]
  constructor
  · rintro (rfl | ⟨a', b, ha, rfl, h⟩)
    · rfl
    · exact absurd ⟨a', ha⟩ hl
  · rintro rfl
    exact Or.inl rfl

theorem image_hitClass_map (he : Function.Injective e) (S : Set Λ₁) :
    hitClass (ℓ.map (mapC e)) '' (e '' S) = image e '' (hitClass ℓ '' S) := by
  rw [image_image, image_image]
  exact image_congr fun a _ => hitClass_map he a

theorem image_contactClass_map (he : Function.Injective e) (S : Set Λ₁) :
    contactClass (ℓ.map (mapC e)) '' (e '' S) = image e '' (contactClass ℓ '' S) := by
  rw [image_image, image_image]
  exact image_congr fun a _ => contactClass_map he a

end Closure

/-! ### The conditions of one slab -/

section SlabGood

variable {Λ Λ₁ Λ₂ : Type}

open Classical in
/-- The conditions of a layered diagram on one slab: the lines that are present, the lines that continue above it, the
designated roots, and the lines that come from below. -/
structure SlabGood (cap Γ A r : ℕ) (present top mark old : Λ → Prop) (ℓ : List (Λ × Λ × Bool)) : Prop where
  contacts_present : ∀ c ∈ ℓ, present c.1 ∧ present c.2.1 ∧ c.1 ≠ c.2.1
  rooted : ∀ l, present l → ∃ l', top l' ∧ Relation.EqvGen (Contacts ℓ) l l'
  top_le : Nat.card {l // top l} + r ≤ A
  cluster_le : ∀ l, (hitClass ℓ l).ncard ≤ cap
  excess_le : ∀ l, (ℓ.filter fun c => c.2.2 = true ∧ c.1 ∈ hitClass ℓ l).length + 1 ≤ Γ + (hitClass ℓ l).ncard
  block_lt : ∀ l, (hitClass ℓ '' contactClass ℓ l).ncard < cap
  forest : (ℓ.filter fun c => c.2.2 = false).length + (contactClass ℓ '' {l | present l}).ncard =
    (hitClass ℓ '' {l | present l}).ncard
  continued : ∀ l, ¬ mark l → top l → (∃ l', l' ≠ l ∧ top l' ∧ l' ∈ contactClass ℓ l) ∨
    ∃ l' ∈ contactClass ℓ l, present l' ∧ old l'

/-- New lines that are not present in the slab do not matter. -/
theorem SlabGood.map {cap Γ A r : ℕ} {present₁ top₁ mark₁ old₁ : Λ₁ → Prop} {present₂ top₂ mark₂ old₂ : Λ₂ → Prop}
    {ℓ : List (Λ₁ × Λ₁ × Bool)} {e : Λ₁ → Λ₂} (he : Function.Injective e) (hcap : 2 ≤ cap)
    (hp : ∀ l, present₂ (e l) ↔ present₁ l) (hout : ∀ l, l ∉ range e → ¬ present₂ l) (ht : ∀ l, top₂ (e l) ↔ top₁ l)
    (htp : ∀ l, top₂ l → present₂ l) (hm : ∀ l, mark₂ (e l) ↔ mark₁ l) (ho : ∀ l, old₁ l → old₂ (e l))
    (h : SlabGood cap Γ A r present₁ top₁ mark₁ old₁ ℓ) :
    SlabGood cap Γ A r present₂ top₂ mark₂ old₂ (ℓ.map (mapC e)) := by
  classical
  have hrange : ∀ l, present₂ l → ∃ a, e a = l := fun l hl => by
    by_contra hne
    exact hout l (fun ⟨a, ha⟩ => hne ⟨a, ha⟩) hl
  have hset : {l | present₂ l} = e '' {l | present₁ l} := by
    ext l
    constructor
    · intro hl
      obtain ⟨a, rfl⟩ := hrange l hl
      exact ⟨a, (hp a).1 hl, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact (hp a).2 ha
  have hinj := (image_injective (f := e)).2 he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    obtain ⟨h1, h2, h3⟩ := h.contacts_present c' hc'
    exact ⟨(hp _).2 h1, (hp _).2 h2, fun h => h3 (he h)⟩
  · intro l hl
    obtain ⟨a, rfl⟩ := hrange l hl
    obtain ⟨b, hb, hab⟩ := h.rooted a ((hp a).1 hl)
    refine ⟨e b, (ht b).2 hb, ?_⟩
    have : e b ∈ contactClass (ℓ.map (mapC e)) (e a) := by
      rw [contactClass_map he]; exact ⟨b, hab, rfl⟩
    exact this
  · have hcard : Nat.card {l // top₂ l} = Nat.card {l // top₁ l} := by
      refine (Nat.card_congr (Equiv.ofBijective
        (fun l : {l // top₁ l} => (⟨e l, (ht l).2 l.2⟩ : {l // top₂ l})) ⟨?_, ?_⟩)).symm
      · intro a b hab
        exact Subtype.ext (he (congrArg Subtype.val hab))
      · rintro ⟨l, hl⟩
        obtain ⟨a, rfl⟩ := hrange l (htp l hl)
        exact ⟨⟨a, (ht a).1 hl⟩, rfl⟩
    rw [hcard]
    exact h.top_le
  · intro l
    by_cases hl : l ∈ range e
    · obtain ⟨a, rfl⟩ := hl
      rw [hitClass_map he, ncard_image_of_injective _ he]
      exact h.cluster_le a
    · rw [hitClass_of_notMem he hl, ncard_singleton]
      omega
  · intro l
    by_cases hl : l ∈ range e
    · obtain ⟨a, rfl⟩ := hl
      rw [hitClass_map he, ncard_image_of_injective _ he, List.filter_map, List.length_map]
      refine le_trans (le_of_eq ?_) (h.excess_le a)
      congr 2
      refine List.filter_congr fun c _ => ?_
      simp only [Function.comp_apply, mapC, he.mem_set_image]
    · have hnil : ((ℓ.map (mapC e)).filter fun c => c.2.2 = true ∧ c.1 ∈ hitClass (ℓ.map (mapC e)) l) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc
        obtain ⟨c', _, rfl⟩ := List.mem_map.1 hc
        rw [hitClass_of_notMem he hl]
        simp only [decide_eq_true_eq, not_and]
        intro _ h1
        exact hl ⟨_, h1⟩
      rw [hnil, hitClass_of_notMem he hl, ncard_singleton]
      simp
  · intro l
    by_cases hl : l ∈ range e
    · obtain ⟨a, rfl⟩ := hl
      rw [contactClass_map he, image_hitClass_map he, ncard_image_of_injective _ hinj]
      exact h.block_lt a
    · rw [contactClass_of_notMem he hl, image_singleton, ncard_singleton]
      omega
  · rw [hset, image_hitClass_map he, image_contactClass_map he, ncard_image_of_injective _ hinj,
      ncard_image_of_injective _ hinj, List.filter_map, List.length_map]
    exact h.forest
  · intro l hl htl
    obtain ⟨a, rfl⟩ := hrange l (htp l htl)
    rw [contactClass_map he]
    rcases h.continued a (fun h => hl ((hm a).2 h)) ((ht a).1 htl) with ⟨b, h1, h2, h3⟩ | ⟨b, h1, h2, h3⟩
    · exact Or.inl ⟨e b, fun h => h1 (he h), (ht b).2 h2, b, h3, rfl⟩
    · exact Or.inr ⟨e b, ⟨b, h1, rfl⟩, (hp b).2 h2, ho b h3⟩

/-- A block without labels from below and without a second root is free. -/
theorem isFree_of_block {V J : Type} {π : Setoid (V ⊕ J)} {I : Set (V ⊕ J)} {ℓ : List ((V ⊕ J) × (V ⊕ J) × Bool)}
    (hI : ∀ l ∈ I, IsAlone π l) {a : V} (h1 : ∀ l ∈ contactClass ℓ (.inl a), l ∈ I)
    (h2 : ∀ b, .inl b ∈ contactClass ℓ (.inl a) → b = a) : IsFree I (π ⊔ blocksOf ℓ) a := by
  set C := contactClass ℓ (.inl a) with hC
  have hclosed : ∀ x y, Relation.EqvGen (fun x y => π x y ∨ blocksOf ℓ x y) x y → (x ∈ C ↔ y ∈ C) := by
    intro x y hxy
    induction hxy with
    | rel x y hR =>
      rcases hR with hR | hR
      · constructor
        · intro hx
          rwa [hI x (h1 x hx) y hR]
        · intro hy
          rwa [hI y (h1 y hy) x (π.symm' hR)]
      · exact ⟨fun hx => .trans _ _ _ hx hR, fun hy => .trans _ _ _ hy (.symm _ _ hR)⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  intro l hl
  rw [Setoid.sup_eq_eqvGen] at hl
  have hlC : l ∈ C := (hclosed _ _ hl).1 (.refl _)
  exact ⟨h1 l hlC, fun b hb => h2 b (hb ▸ hlC)⟩

/-- The conditions of one step of the majorant are those of a layered diagram. -/
theorem slabGood_of_layerList {V J : Type} {Q : Slab} {π : Setoid (V ⊕ J)} {I : Set (V ⊕ J)}
    {ℓ : List ((V ⊕ J) × (V ⊕ J) × Bool)} {A r : ℕ} {mark old : V ⊕ J → Prop} (hℓ : IsLayerList Q ℓ)
    (hroot : ∀ l, ∃ a : V, blocksOf ℓ l (.inl a)) (hfree : ∀ a, ¬ IsFree I (π ⊔ blocksOf ℓ) a)
    (hI : ∀ l ∈ I, IsAlone π l) (hA : Nat.card V + r ≤ A) (hM : Q.M ≤ Q.Λ) (hold : ∀ l, l ∉ I → old l) :
    SlabGood Q.Λ Q.Γ A r (fun _ => True) (fun l => ∃ a, l = .inl a) mark old ℓ := by
  classical
  refine ⟨fun c hc => ⟨trivial, trivial, hℓ.ne c hc⟩, fun l _ => ?_, ?_, hℓ.cluster_le, ?_,
    fun l => (hℓ.block_lt l).trans_le hM, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hroot l
    exact ⟨.inl a, ⟨a, rfl⟩, ha⟩
  · have : Nat.card {l : V ⊕ J // ∃ a, l = .inl a} = Nat.card V := by
      refine (Nat.card_congr (Equiv.ofBijective
        (fun a : V => (⟨.inl a, a, rfl⟩ : {l : V ⊕ J // ∃ a, l = .inl a})) ⟨?_, ?_⟩)).symm
      · intro a b hab
        exact Sum.inl_injective (congrArg Subtype.val hab)
      · rintro ⟨_, a, rfl⟩
        exact ⟨a, rfl⟩
    rwa [this]
  · intro l
    convert hℓ.excess_le l
  · have huniv : {l : V ⊕ J | True} = univ := by ext; simp
    rw [huniv, image_univ, image_univ]
    convert hℓ.forest
  · rintro _ - ⟨a, rfl⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    refine hfree a (isFree_of_block hI (fun l hl => ?_) fun b hb => ?_)
    · by_contra hlI
      exact h2 ⟨l, hl, trivial, hold l hlI⟩
    · by_contra hne
      exact h1 ⟨.inl b, fun h => hne (Sum.inl_injective h), ⟨b, rfl⟩, hb⟩

end SlabGood

end HardSphereFluctuations.Proofs.Kinetic.UnfoldAux
