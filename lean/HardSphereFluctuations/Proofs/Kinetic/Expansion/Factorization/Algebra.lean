-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked

@[expose] public section

/-!
# Partitions of a disjoint union

A layer is a pair of partitions, one finer than the other. A structure on `W₁ ⊕ W₂` whose classes do not meet both halves
is a pair of structures on the halves.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorizationAux

open Set

variable {V V' V₁ V₂ W W' W₁ W₂ : Type}

/-! ### The partition with the classes of two partitions -/

/-- The partition of `V₁ ⊕ V₂` with the classes of both partitions. -/
def joinSetoid (π₁ : Setoid V₁) (π₂ : Setoid V₂) : Setoid (V₁ ⊕ V₂) where
  r := Sum.LiftRel π₁ π₂
  iseqv := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
    · cases x
      · exact .inl (π₁.refl _)
      · exact .inr (π₂.refl _)
    · cases h with
      | inl h => exact .inl (π₁.symm h)
      | inr h => exact .inr (π₂.symm h)
    · cases h with
      | inl h => cases h' with
        | inl h' => exact .inl (π₁.trans h h')
      | inr h => cases h' with
        | inr h' => exact .inr (π₂.trans h h')

section Join

variable {π₁ ρ₁ : Setoid V₁} {π₂ ρ₂ : Setoid V₂}

@[simp] theorem join_inl_inl {a b : V₁} : joinSetoid π₁ π₂ (.inl a) (.inl b) ↔ π₁ a b := Sum.liftRel_inl_inl

@[simp] theorem join_inr_inr {a b : V₂} : joinSetoid π₁ π₂ (.inr a) (.inr b) ↔ π₂ a b := Sum.liftRel_inr_inr

@[simp] theorem join_inl_inr {a : V₁} {b : V₂} : ¬ joinSetoid π₁ π₂ (.inl a) (.inr b) := Sum.not_liftRel_inl_inr

@[simp] theorem join_inr_inl {a : V₁} {b : V₂} : ¬ joinSetoid π₁ π₂ (.inr b) (.inl a) := Sum.not_liftRel_inr_inl

theorem join_comap_inl : (joinSetoid π₁ π₂).comap Sum.inl = π₁ := Setoid.ext fun _ _ => join_inl_inl

theorem join_comap_inr : (joinSetoid π₁ π₂).comap Sum.inr = π₂ := Setoid.ext fun _ _ => join_inr_inr

theorem join_inj : joinSetoid π₁ π₂ = joinSetoid ρ₁ ρ₂ ↔ π₁ = ρ₁ ∧ π₂ = ρ₂ := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · rw [← join_comap_inl (π₁ := π₁) (π₂ := π₂), h, join_comap_inl]
  · rw [← join_comap_inr (π₁ := π₁) (π₂ := π₂), h, join_comap_inr]

theorem join_le : joinSetoid π₁ π₂ ≤ joinSetoid ρ₁ ρ₂ ↔ π₁ ≤ ρ₁ ∧ π₂ ≤ ρ₂ := by
  refine ⟨fun h => ⟨fun {a b} hab => ?_, fun {a b} hab => ?_⟩, fun h {a b} hab => ?_⟩
  · exact join_inl_inl.1 (h (join_inl_inl.2 hab))
  · exact join_inr_inr.1 (h (join_inr_inr.2 hab))
  · cases hab with
    | inl hab => exact .inl (h.1 hab)
    | inr hab => exact .inr (h.2 hab)

theorem join_sup : joinSetoid π₁ π₂ ⊔ joinSetoid ρ₁ ρ₂ = joinSetoid (π₁ ⊔ ρ₁) (π₂ ⊔ ρ₂) := by
  refine le_antisymm (sup_le (join_le.2 ⟨le_sup_left, le_sup_left⟩) (join_le.2 ⟨le_sup_right, le_sup_right⟩)) ?_
  have h1 : π₁ ⊔ ρ₁ ≤ (joinSetoid π₁ π₂ ⊔ joinSetoid ρ₁ ρ₂).comap Sum.inl :=
    sup_le (fun {a b} h => (le_sup_left : joinSetoid π₁ π₂ ≤ _) (join_inl_inl.2 h))
      fun {a b} h => (le_sup_right : joinSetoid ρ₁ ρ₂ ≤ joinSetoid π₁ π₂ ⊔ joinSetoid ρ₁ ρ₂) (join_inl_inl.2 h)
  have h2 : π₂ ⊔ ρ₂ ≤ (joinSetoid π₁ π₂ ⊔ joinSetoid ρ₁ ρ₂).comap Sum.inr :=
    sup_le (fun {a b} h => (le_sup_left : joinSetoid π₁ π₂ ≤ _) (join_inr_inr.2 h))
      fun {a b} h => (le_sup_right : joinSetoid ρ₁ ρ₂ ≤ joinSetoid π₁ π₂ ⊔ joinSetoid ρ₁ ρ₂) (join_inr_inr.2 h)
  intro a b hab
  cases hab with
  | inl hab => exact h1 hab
  | inr hab => exact h2 hab

theorem join_comap_map (r₁ : W₁ → V₁) (r₂ : W₂ → V₂) :
    (joinSetoid π₁ π₂).comap (Sum.map r₁ r₂) = joinSetoid (π₁.comap r₁) (π₂.comap r₂) := by
  refine Setoid.ext fun a b => ?_
  rcases a with a | a <;> rcases b with b | b <;>
    simp [Setoid.comap_rel]

/-- A partition of a disjoint union without a class that meets both halves. -/
theorem eq_join {ρ : Setoid (V₁ ⊕ V₂)} (h : ∀ a b, ¬ ρ (.inl a) (.inr b)) :
    ρ = joinSetoid (ρ.comap Sum.inl) (ρ.comap Sum.inr) := by
  refine Setoid.ext fun a b => ?_
  rcases a with a | a <;> rcases b with b | b
  · simp [Setoid.comap_rel]
  · simp [h a b]
  · simpa using fun hab => h b a (ρ.symm hab)
  · simp [Setoid.comap_rel]

end Join

theorem comap_sup (e : W' ≃ W) (ρ ρ' : Setoid W) : (ρ ⊔ ρ').comap e = ρ.comap e ⊔ ρ'.comap e := by
  refine le_antisymm (fun {a b} h => ?_) (sup_le ?_ ?_)
  · have hle : ρ ⊔ ρ' ≤ (ρ.comap e ⊔ ρ'.comap e).comap e.symm := by
      refine sup_le (fun {a b} h => ?_) fun {a b} h => ?_
      · exact (le_sup_left : ρ.comap e ≤ ρ.comap e ⊔ ρ'.comap e) (by simpa [Setoid.comap_rel] using h)
      · exact (le_sup_right : ρ'.comap e ≤ ρ.comap e ⊔ ρ'.comap e) (by simpa [Setoid.comap_rel] using h)
    simpa [Setoid.comap_rel] using hle h
  · exact fun {a b} h => (le_sup_left : ρ ≤ ρ ⊔ ρ') h
  · exact fun {a b} h => (le_sup_right : ρ' ≤ ρ ⊔ ρ') h

/-! ### Layers as pairs of partitions -/

/-- The layer with the blocks `𝓑` and the clusters `𝒞`. -/
def mkLayer (𝓑 𝒞 : Setoid W) : Layer W := ⟨𝓑, fun _ => 𝒞.comap Subtype.val⟩

/-- The cluster of a label, with its block. -/
def clusterPoint (y : Layer W) (l : W) : Σ b, Quotient (y.2 b) := ⟨Quotient.mk y.1 l, Quotient.mk _ ⟨l, rfl⟩⟩

/-- The partition into the clusters of all blocks. -/
def fine (y : Layer W) : Setoid W := Setoid.ker (clusterPoint y)

theorem clusterPoint_eq (y : Layer W) {b : Quotient y.1} (k : ClassOf y.1 b) :
    clusterPoint y k.1 = ⟨b, Quotient.mk _ k⟩ := by
  obtain ⟨k, rfl⟩ := k
  rfl

theorem fine_le (y : Layer W) : fine y ≤ y.1 := fun {_ _} h => Quotient.exact (congrArg Sigma.fst h)

theorem fine_comap (y : Layer W) (b : Quotient y.1) :
    (fine y).comap (Subtype.val : ClassOf y.1 b → W) = y.2 b := by
  refine Setoid.ext fun k k' => ?_
  change clusterPoint y k.1 = clusterPoint y k'.1 ↔ _
  rw [clusterPoint_eq, clusterPoint_eq, Sigma.mk.inj_iff]
  simp only [heq_eq_eq, true_and]
  exact Quotient.eq

theorem mkLayer_fine (y : Layer W) : mkLayer y.1 (fine y) = y :=
  Sigma.ext rfl (heq_of_eq (funext fun b => fine_comap y b))

theorem mkLayer_inj {𝓑 𝒞 𝓑' 𝒞' : Setoid W} (h : 𝒞 ≤ 𝓑) (h' : 𝒞' ≤ 𝓑') (he : mkLayer 𝓑 𝒞 = mkLayer 𝓑' 𝒞') :
    𝓑 = 𝓑' ∧ 𝒞 = 𝒞' := by
  obtain rfl : 𝓑 = 𝓑' := congrArg Sigma.fst he
  have h2 := eq_of_heq (Sigma.mk.inj_iff.1 he).2
  have key : ∀ {𝒟 𝒟' : Setoid W}, 𝒟 ≤ 𝓑 →
      (fun b : Quotient 𝓑 => 𝒟.comap (Subtype.val : ClassOf 𝓑 b → W)) = (fun b => 𝒟'.comap Subtype.val) → 𝒟 ≤ 𝒟' := by
    intro 𝒟 𝒟' hle heq a b hab
    have hb := congrFun heq (Quotient.mk 𝓑 b)
    exact (Setoid.ext_iff.1 hb (⟨a, Quotient.sound (hle hab)⟩ : ClassOf 𝓑 (Quotient.mk 𝓑 b)) ⟨b, rfl⟩).1 hab
  exact ⟨rfl, le_antisymm (key h h2) (key h' h2.symm)⟩

/-! ### The index of a summand of one slab -/

/-- The data of a summand: the components `π` and the independent labels `A` before the slab, the blocks and the
clusters. -/
abbrev Index (W : Type) : Type := Setoid W × Set W × Setoid W × Setoid W

/-- The data seen through a map of the labels. -/
def Index.comap (f : W' → W) (x : Index W) : Index W' :=
  (x.1.comap f, f ⁻¹' x.2.1, x.2.2.1.comap f, x.2.2.2.comap f)

/-- The data on a disjoint union. -/
def Index.join (x₁ : Index W₁) (x₂ : Index W₂) : Index (W₁ ⊕ W₂) :=
  (joinSetoid x₁.1 x₂.1, Sum.inl '' x₁.2.1 ∪ Sum.inr '' x₂.2.1, joinSetoid x₁.2.2.1 x₂.2.2.1,
    joinSetoid x₁.2.2.2 x₂.2.2.2)

/-- The root `a` is the only root in its class of `ρ`, and all labels of this class are in `A`. The roots are the values
of `r`. -/
def Free (r : V → W) (A : Set W) (ρ : Setoid W) (a : V) : Prop := ∀ l, ρ (r a) l → l ∈ A ∧ ∀ b, l = r b → b = a

/-- The conditions of a summand: clusters in blocks, every block has a root, the components after the slab are `π'` and
the free roots are `I'`. -/
structure Valid (r : V → W) (π' : Setoid V) (I' : Set V) (x : Index W) : Prop where
  le : x.2.2.2 ≤ x.2.2.1
  rooted : ∀ l, ∃ a, x.2.2.1 (r a) l
  components : (x.1 ⊔ x.2.2.1).comap r = π'
  free : {a | Free r x.2.1 (x.1 ⊔ x.2.2.1) a} = I'

theorem Index.comap_comap (f : W' → W) (g : W₁ → W') (x : Index W) : (x.comap f).comap g = x.comap (f ∘ g) := rfl

theorem Index.comap_id (x : Index W) : x.comap id = x := rfl

theorem Index.comap_symm (e : W' ≃ W) (x : Index W') : (x.comap e.symm).comap e = x := by
  rw [Index.comap_comap]
  simp [Index.comap_id]

theorem Index.comap_symm' (e : W' ≃ W) (x : Index W) : (x.comap e).comap e.symm = x := by
  rw [Index.comap_comap]
  simp [Index.comap_id]

theorem Index.comap_injective (e : W' ≃ W) : Function.Injective (Index.comap e) := fun x x' h => by
  rw [← Index.comap_symm' e x, h, Index.comap_symm']

theorem Index.join_comap_inl (x₁ : Index W₁) (x₂ : Index W₂) : (x₁.join x₂).comap Sum.inl = x₁ := by
  refine Prod.ext FactorizationAux.join_comap_inl (Prod.ext ?_ (Prod.ext FactorizationAux.join_comap_inl
    FactorizationAux.join_comap_inl))
  ext a
  simp [Index.join, Index.comap]

theorem Index.join_comap_inr (x₁ : Index W₁) (x₂ : Index W₂) : (x₁.join x₂).comap Sum.inr = x₂ := by
  refine Prod.ext FactorizationAux.join_comap_inr (Prod.ext ?_ (Prod.ext FactorizationAux.join_comap_inr
    FactorizationAux.join_comap_inr))
  ext a
  simp [Index.join, Index.comap]

theorem Index.eq_join {x : Index (W₁ ⊕ W₂)} (h1 : ∀ a b, ¬ x.1 (.inl a) (.inr b))
    (h2 : ∀ a b, ¬ x.2.2.1 (.inl a) (.inr b)) (h3 : ∀ a b, ¬ x.2.2.2 (.inl a) (.inr b)) :
    x = (x.comap Sum.inl).join (x.comap Sum.inr) := by
  refine Prod.ext (FactorizationAux.eq_join h1) (Prod.ext ?_ (Prod.ext (FactorizationAux.eq_join h2)
    (FactorizationAux.eq_join h3)))
  ext a
  rcases a with a | a <;> simp [Index.join, Index.comap]

/-! ### The conditions under a renaming and on a disjoint union -/

theorem free_comap (e : W' ≃ W) (r : V → W') (A : Set W) (ρ : Setoid W) (a : V) :
    Free r (e ⁻¹' A) (ρ.comap e) a ↔ Free (e ∘ r) A ρ a := by
  refine ⟨fun h l hl => ?_, fun h l hl => ?_⟩
  · have hl' := h (e.symm l) (by simpa [Setoid.comap_rel] using hl)
    refine ⟨by simpa using hl'.1, fun b hb => hl'.2 b ?_⟩
    rw [hb]
    simp
  · refine ⟨(h (e l) hl).1, fun b hb => (h (e l) hl).2 b ?_⟩
    rw [hb]
    rfl

theorem valid_comap (e : W' ≃ W) (r : V → W') (π' : Setoid V) (I' : Set V) (x : Index W) :
    Valid r π' I' (x.comap e) ↔ Valid (e ∘ r) π' I' x := by
  have hle : (x.comap e).2.2.2 ≤ (x.comap e).2.2.1 ↔ x.2.2.2 ≤ x.2.2.1 := by
    refine ⟨fun h {a b} hab => ?_, fun h {a b} hab => h hab⟩
    have := @h (e.symm a) (e.symm b) (by
      change x.2.2.2 (e (e.symm a)) (e (e.symm b))
      simpa using hab)
    change x.2.2.1 (e (e.symm a)) (e (e.symm b)) at this
    simpa using this
  have hroot : (∀ l, ∃ a, (x.comap e).2.2.1 (r a) l) ↔ ∀ l, ∃ a, x.2.2.1 ((e ∘ r) a) l := by
    refine ⟨fun h l => ?_, fun h l => h (e l)⟩
    obtain ⟨a, ha⟩ := h (e.symm l)
    change x.2.2.1 (e (r a)) (e (e.symm l)) at ha
    exact ⟨a, by simpa using ha⟩
  have hsup : (x.comap e).1 ⊔ (x.comap e).2.2.1 = (x.1 ⊔ x.2.2.1).comap e := (comap_sup e _ _).symm
  have hfree : {a | Free r (x.comap e).2.1 ((x.comap e).1 ⊔ (x.comap e).2.2.1) a} =
      {a | Free (e ∘ r) x.2.1 (x.1 ⊔ x.2.2.1) a} := by
    ext a
    rw [hsup]
    exact free_comap e r _ _ a
  refine ⟨fun h => ⟨hle.1 h.le, hroot.1 h.rooted, ?_, hfree ▸ h.free⟩,
    fun h => ⟨hle.2 h.le, hroot.2 h.rooted, ?_, hfree ▸ h.free⟩⟩
  · rw [← h.components, hsup]
    rfl
  · rw [← h.components, hsup]
    rfl

/-- The roots are renamed. -/
theorem valid_roots (e : V' ≃ V) (r : V → W) (π' : Setoid V) (I' : Set V) (x : Index W) :
    Valid (r ∘ e) (π'.comap e) (e ⁻¹' I') x ↔ Valid r π' I' x := by
  have hfree : {a | Free (r ∘ e) x.2.1 (x.1 ⊔ x.2.2.1) a} = e ⁻¹' {a | Free r x.2.1 (x.1 ⊔ x.2.2.1) a} := by
    ext a
    refine ⟨fun h l hl => ⟨(h l hl).1, fun b hb => ?_⟩, fun h l hl => ⟨(h l hl).1, fun b hb => ?_⟩⟩
    · have := (h l hl).2 (e.symm b) (by simpa using hb)
      rw [← this]
      simp
    · exact e.injective ((h l hl).2 (e b) hb)
  have hcomp : (x.1 ⊔ x.2.2.1).comap (r ∘ e) = π'.comap e ↔ (x.1 ⊔ x.2.2.1).comap r = π' := by
    refine ⟨fun h => Setoid.ext fun a b => ?_, fun h => by rw [← h]; rfl⟩
    have := Setoid.ext_iff.1 h (e.symm a) (e.symm b)
    simpa [Setoid.comap_rel] using this
  have hroot : (∀ l, ∃ a, x.2.2.1 ((r ∘ e) a) l) ↔ ∀ l, ∃ a, x.2.2.1 (r a) l := by
    refine forall_congr' fun l => ⟨fun ⟨a, ha⟩ => ⟨e a, ha⟩, fun ⟨a, ha⟩ => ⟨e.symm a, by simpa using ha⟩⟩
  refine ⟨fun h => ⟨h.le, hroot.1 h.rooted, hcomp.1 h.components, ?_⟩,
    fun h => ⟨h.le, hroot.2 h.rooted, hcomp.2 h.components, by rw [hfree, h.free]⟩⟩
  exact e.surjective.preimage_injective (hfree.symm.trans h.free)

theorem free_join_inl (r₁ : V₁ → W₁) (r₂ : V₂ → W₂) (A₁ : Set W₁) (A₂ : Set W₂) (ρ₁ : Setoid W₁) (ρ₂ : Setoid W₂)
    (a : V₁) : Free (Sum.map r₁ r₂) (Sum.inl '' A₁ ∪ Sum.inr '' A₂) (joinSetoid ρ₁ ρ₂) (.inl a) ↔ Free r₁ A₁ ρ₁ a := by
  refine ⟨fun h l hl => ?_, fun h l hl => ?_⟩
  · obtain ⟨h1, h2⟩ := h (.inl l) (join_inl_inl.2 hl)
    exact ⟨by simpa using h1, fun b hb => Sum.inl_injective (h2 (.inl b) (by simp [hb]))⟩
  · rcases l with l | l
    · obtain ⟨h1, h2⟩ := h l (join_inl_inl.1 hl)
      refine ⟨by simpa using h1, fun b hb => ?_⟩
      rcases b with b | b
      · rw [h2 b (by simpa using hb)]
      · simp at hb
    · exact absurd hl join_inl_inr

theorem free_join_inr (r₁ : V₁ → W₁) (r₂ : V₂ → W₂) (A₁ : Set W₁) (A₂ : Set W₂) (ρ₁ : Setoid W₁) (ρ₂ : Setoid W₂)
    (a : V₂) : Free (Sum.map r₁ r₂) (Sum.inl '' A₁ ∪ Sum.inr '' A₂) (joinSetoid ρ₁ ρ₂) (.inr a) ↔ Free r₂ A₂ ρ₂ a := by
  refine ⟨fun h l hl => ?_, fun h l hl => ?_⟩
  · obtain ⟨h1, h2⟩ := h (.inr l) (join_inr_inr.2 hl)
    exact ⟨by simpa using h1, fun b hb => Sum.inr_injective (h2 (.inr b) (by simp [hb]))⟩
  · rcases l with l | l
    · exact absurd hl join_inr_inl
    · obtain ⟨h1, h2⟩ := h l (join_inr_inr.1 hl)
      refine ⟨by simpa using h1, fun b hb => ?_⟩
      rcases b with b | b
      · simp at hb
      · rw [h2 b (by simpa using hb)]

theorem union_inj {A A' : Set V₁} {B B' : Set V₂} :
    Sum.inl '' A ∪ Sum.inr '' B = Sum.inl '' A' ∪ Sum.inr '' B' ↔ A = A' ∧ B = B' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · ext a
    have := Set.ext_iff.1 h (.inl a)
    simpa using this
  · ext a
    have := Set.ext_iff.1 h (.inr a)
    simpa using this

/-- The conditions on a disjoint union are the conditions on both halves. -/
theorem valid_join {r₁ : V₁ → W₁} {r₂ : V₂ → W₂} {π₁ : Setoid V₁} {π₂ : Setoid V₂} {I₁ : Set V₁} {I₂ : Set V₂}
    {x₁ : Index W₁} {x₂ : Index W₂} :
    Valid (Sum.map r₁ r₂) (joinSetoid π₁ π₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂) (x₁.join x₂) ↔
      Valid r₁ π₁ I₁ x₁ ∧ Valid r₂ π₂ I₂ x₂ := by
  have hsup : (x₁.join x₂).1 ⊔ (x₁.join x₂).2.2.1 = joinSetoid (x₁.1 ⊔ x₁.2.2.1) (x₂.1 ⊔ x₂.2.2.1) := join_sup
  have hcomp : ((x₁.join x₂).1 ⊔ (x₁.join x₂).2.2.1).comap (Sum.map r₁ r₂) = joinSetoid π₁ π₂ ↔
      (x₁.1 ⊔ x₁.2.2.1).comap r₁ = π₁ ∧ (x₂.1 ⊔ x₂.2.2.1).comap r₂ = π₂ := by
    rw [hsup, join_comap_map, join_inj]
  have hfree : {a | Free (Sum.map r₁ r₂) (x₁.join x₂).2.1 ((x₁.join x₂).1 ⊔ (x₁.join x₂).2.2.1) a} =
      Sum.inl '' {a | Free r₁ x₁.2.1 (x₁.1 ⊔ x₁.2.2.1) a} ∪ Sum.inr '' {a | Free r₂ x₂.2.1 (x₂.1 ⊔ x₂.2.2.1) a} := by
    rw [hsup]
    ext a
    rcases a with a | a
    · refine (free_join_inl r₁ r₂ x₁.2.1 x₂.2.1 _ _ a).trans ?_
      simp
    · refine (free_join_inr r₁ r₂ x₁.2.1 x₂.2.1 _ _ a).trans ?_
      simp
  have hle : (x₁.join x₂).2.2.2 ≤ (x₁.join x₂).2.2.1 ↔ x₁.2.2.2 ≤ x₁.2.2.1 ∧ x₂.2.2.2 ≤ x₂.2.2.1 := join_le
  have hroot : (∀ l, ∃ a, (x₁.join x₂).2.2.1 (Sum.map r₁ r₂ a) l) ↔
      (∀ l, ∃ a, x₁.2.2.1 (r₁ a) l) ∧ ∀ l, ∃ a, x₂.2.2.1 (r₂ a) l := by
    refine ⟨fun h => ⟨fun l => ?_, fun l => ?_⟩, fun h l => ?_⟩
    · obtain ⟨a | a, ha⟩ := h (.inl l)
      · exact ⟨a, join_inl_inl.1 ha⟩
      · exact absurd ha join_inr_inl
    · obtain ⟨a | a, ha⟩ := h (.inr l)
      · exact absurd ha join_inl_inr
      · exact ⟨a, join_inr_inr.1 ha⟩
    · rcases l with l | l
      · obtain ⟨a, ha⟩ := h.1 l
        exact ⟨.inl a, join_inl_inl.2 ha⟩
      · obtain ⟨a, ha⟩ := h.2 l
        exact ⟨.inr a, join_inr_inr.2 ha⟩
  constructor
  · intro h
    have h1 := hle.1 h.le
    have h2 := hroot.1 h.rooted
    have h3 := hcomp.1 h.components
    have h4 := union_inj.1 (hfree.symm.trans h.free)
    exact ⟨⟨h1.1, h2.1, h3.1, h4.1⟩, h1.2, h2.2, h3.2, h4.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hle.2 ⟨h1.le, h2.le⟩, hroot.2 ⟨h1.rooted, h2.rooted⟩, hcomp.2 ⟨h1.components, h2.components⟩,
      hfree.trans (union_inj.2 ⟨h1.free, h2.free⟩)⟩

end HardSphereFluctuations.Proofs.Kinetic.FactorizationAux
