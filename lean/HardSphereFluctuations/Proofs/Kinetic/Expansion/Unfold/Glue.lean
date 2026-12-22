-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Unfold.Density

@[expose] public section

/-!
# Gluing of chronicles

The two steps of the unfolding on the level of the combinatorial data.

* `addRoots`: independent roots are added. They start at the current interface, have no contacts below it, and are alone
  in their initial blocks.
* `addSlab`: one more slab. Its fresh labels become the lines whose last slab is this one.

Both maps are injective and preserve the conditions `Good`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.UnfoldAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### The conditions of a chronicle -/

section Good

variable {Λ V : Type} {i : ℕ}

/-- Two lines are connected by contacts and initial blocks. -/
def Linked (x : Chron Λ i) : Λ → Λ → Prop :=
  Relation.EqvGen fun a b => x.block a b ∨ ∃ k, Contacts (x.contacts k) a b

/-- The line comes from below the slab `k`; in the first slab, it is tied or a designated root. -/
def IsOld (x : Chron Λ i) (mark : Λ → Prop) (k : ℕ) (l : Λ) : Prop :=
  x.birth l < k ∨ (k = 0 ∧ (IsTied x.block l ∨ mark l))

/-- The conditions of a chronicle with the roots `root` and the last slabs `last`, whose components are `π`. -/
structure Good (ε : ℝ) (Γ L r : ℕ) (root : V → Λ) (last : Λ → ℕ) (mark : Λ → Prop) (π : Setoid V) (x : Chron Λ i) :
    Prop where
  birth_le : ∀ l, x.birth l ≤ last l
  mark_birth : ∀ l, mark l → x.birth l = 0
  tied_birth : ∀ l, IsTied x.block l → x.birth l = 0
  slab : ∀ k : Fin i, SlabGood (sizeCap ε L (k + 1)) Γ (rootCap ε L (k + 1)) r
    (fun l => x.birth l ≤ k ∧ (k : ℕ) ≤ last l) (fun l => x.birth l ≤ k ∧ (k : ℕ) < last l) mark (IsOld x mark k)
    (x.contacts k)
  comps : ∀ v w, π v w ↔ Linked x (root v) (root w)
  rooted : ∀ l, ∃ v, Linked x l (root v)

/-- The lines over the roots `V`: the roots and `n k` lines with the last slab `k`. -/
abbrev Lines (V : Type) {i : ℕ} (n : Fin i → ℕ) : Type := V ⊕ Σ k : Fin i, Fin (n k)

/-- The last slab of a line. The roots continue above all slabs. -/
def lastOf (V : Type) {i : ℕ} (n : Fin i → ℕ) : Lines V n → ℕ := Sum.elim (fun _ => i) fun p => p.1

/-- The designated roots. -/
def markOf (mk : V → Bool) {i : ℕ} (n : Fin i → ℕ) : Lines V n → Prop := Sum.elim (fun v => mk v = true) fun _ => False

end Good

theorem two_le_pow_cap {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : m ≠ 0) : 2 ≤ n ^ m :=
  hn.trans (Nat.le_self_pow hm n)

theorem two_le_sizeCap {ε : ℝ} (h : 2 ≤ ⌈|Real.log ε|⌉₊) (L k : ℕ) : 2 ≤ sizeCap ε L k :=
  two_le_pow_cap h (by positivity)

/-! ### Embeddings -/

section Embed

variable {Λ₁ Λ₂ : Type} {i : ℕ} {e : Λ₁ → Λ₂} {x₁ : Chron Λ₁ i} {x₂ : Chron Λ₂ i}

theorem linked_embed (he : Function.Injective e) (hc : ∀ k, x₂.contacts k = (x₁.contacts k).map (mapC e))
    (hP : x₂.block = extendBlock he x₁.block) (x y : Λ₂) :
    Linked x₂ x y ↔ x = y ∨ ∃ a b, e a = x ∧ e b = y ∧ Linked x₁ a b := by
  refine eqvGen_map_iff he (fun x y h => ?_) (fun a b h => ?_) x y
  · rcases h with h | ⟨k, h⟩
    · rw [hP, extendBlock_iff] at h
      rcases h with h | ⟨a, b, ha, hb, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, b, ha, hb, Or.inl h⟩
    · rw [hc, contacts_map_iff] at h
      obtain ⟨a, b, ha, hb, h⟩ := h
      exact Or.inr ⟨a, b, ha, hb, Or.inr ⟨k, h⟩⟩
  · rcases h with h | ⟨k, h⟩
    · left
      rw [hP, extendBlock_range]
      exact h
    · right
      exact ⟨k, by rw [hc, contacts_map_iff]; exact ⟨a, b, rfl, rfl, h⟩⟩

theorem linked_embed_range (he : Function.Injective e) (hc : ∀ k, x₂.contacts k = (x₁.contacts k).map (mapC e))
    (hP : x₂.block = extendBlock he x₁.block) (a b : Λ₁) : Linked x₂ (e a) (e b) ↔ Linked x₁ a b := by
  rw [linked_embed he hc hP]
  constructor
  · rintro (h | ⟨a', b', ha, hb, h⟩)
    · rw [he h]; exact .refl _
    · rwa [← he ha, ← he hb]
  · exact fun h => Or.inr ⟨a, b, rfl, rfl, h⟩

theorem isTied_embed (he : Function.Injective e) (hP : x₂.block = extendBlock he x₁.block) (a : Λ₁) :
    IsTied x₂.block (e a) ↔ IsTied x₁.block a := by
  unfold IsTied
  rw [hP, isAlone_extendBlock]

theorem isOld_embed (he : Function.Injective e) (hb : ∀ l, x₂.birth (e l) = x₁.birth l)
    (hP : x₂.block = extendBlock he x₁.block) {mark₁ : Λ₁ → Prop} {mark₂ : Λ₂ → Prop}
    (hm : ∀ l, mark₂ (e l) ↔ mark₁ l) (k : ℕ) (a : Λ₁) : IsOld x₂ mark₂ k (e a) ↔ IsOld x₁ mark₁ k a := by
  unfold IsOld
  rw [hb, isTied_embed he hP, hm]

/-- The conditions of the slab `k` under an embedding of the lines. -/
theorem slabGood_embed (he : Function.Injective e) (hb : ∀ l, x₂.birth (e l) = x₁.birth l)
    (hP : x₂.block = extendBlock he x₁.block) {mark₁ : Λ₁ → Prop} {mark₂ : Λ₂ → Prop}
    (hm : ∀ l, mark₂ (e l) ↔ mark₁ l) {last₁ : Λ₁ → ℕ} {last₂ : Λ₂ → ℕ} {cap Γ A r k : ℕ} (hcap : 2 ≤ cap)
    (hl : ∀ l, k ≤ last₂ (e l) ↔ k ≤ last₁ l) (hl' : ∀ l, k < last₂ (e l) ↔ k < last₁ l)
    (hout : ∀ l, l ∉ range e → k < x₂.birth l) {ℓ : List (Λ₁ × Λ₁ × Bool)}
    (h : SlabGood cap Γ A r (fun l => x₁.birth l ≤ k ∧ k ≤ last₁ l) (fun l => x₁.birth l ≤ k ∧ k < last₁ l) mark₁
      (IsOld x₁ mark₁ k) ℓ) :
    SlabGood cap Γ A r (fun l => x₂.birth l ≤ k ∧ k ≤ last₂ l) (fun l => x₂.birth l ≤ k ∧ k < last₂ l) mark₂
      (IsOld x₂ mark₂ k) (ℓ.map (mapC e)) := by
  refine h.map he hcap (fun l => ?_) (fun l h1 h2 => ?_) (fun l => ?_) (fun l h => ⟨h.1, h.2.le⟩) hm
    fun l => (isOld_embed he hb hP hm k l).2
  · rw [hb, hl]
  · exact absurd (hout l h1) (not_lt.2 h2.1)
  · rw [hb, hl']

end Embed

/-! ### New independent roots -/

section AddRoots

variable {W : Type} {i : ℕ} (I : Set W) (n : Fin i → ℕ)

/-- The lines over the dependent roots among the lines over all roots. -/
def oldLine : Lines {w // w ∉ I} n → Lines W n := Sum.map Subtype.val id

theorem oldLine_injective : Function.Injective (oldLine I n) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩

/-- All lines: the independent roots and the other lines. -/
noncomputable def rootsEquiv : I ⊕ Lines {w // w ∉ I} n ≃ Lines W n :=
  Equiv.ofBijective (Sum.elim (fun w => .inl w.1) (oldLine I n)) <| by
    constructor
    · rintro (a | a | a) (b | b | b) h
      · exact congrArg _ (Subtype.ext (Sum.inl_injective h))
      · exact absurd a.2 (Sum.inl_injective h ▸ b.2)
      · exact absurd h Sum.inl_ne_inr
      · exact absurd b.2 (Sum.inl_injective h ▸ a.2)
      · exact congrArg _ (oldLine_injective I n h)
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · exact absurd h Sum.inr_ne_inl
      · exact congrArg _ (oldLine_injective I n h)
    · rintro (w | p)
      · by_cases hw : w ∈ I
        · exact ⟨.inl ⟨w, hw⟩, rfl⟩
        · exact ⟨.inr (.inl ⟨w, hw⟩), rfl⟩
      · exact ⟨.inr (.inr p), rfl⟩

theorem rootsEquiv_inl (w : I) : rootsEquiv I n (.inl w) = .inl w.1 := rfl

theorem rootsEquiv_inr (l : Lines {w // w ∉ I} n) : rootsEquiv I n (.inr l) = oldLine I n l := rfl

/-- The chronicle with the additional independent roots `I`. -/
noncomputable def addRoots (x : Chron (Lines {w // w ∉ I} n) i) : Chron (Lines W n) i where
  birth l := Sum.elim (fun _ => i) x.birth ((rootsEquiv I n).symm l)
  contacts k := (x.contacts k).map (mapC (oldLine I n))
  block := extendBlock (oldLine_injective I n) x.block

variable {I n}

theorem addRoots_birth_old (x : Chron (Lines {w // w ∉ I} n) i) (l : Lines {w // w ∉ I} n) :
    (addRoots I n x).birth (oldLine I n l) = x.birth l := by
  change Sum.elim _ _ ((rootsEquiv I n).symm (rootsEquiv I n (.inr l))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem addRoots_birth_new (x : Chron (Lines {w // w ∉ I} n) i) {w : W} (hw : w ∈ I) :
    (addRoots I n x).birth (.inl w) = i := by
  change Sum.elim _ _ ((rootsEquiv I n).symm (rootsEquiv I n (.inl ⟨w, hw⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem new_notMem {w : W} (hw : w ∈ I) : (.inl w : Lines W n) ∉ range (oldLine I n) := by
  rintro ⟨a | a, ha⟩
  · exact a.2 (Sum.inl_injective ha ▸ hw)
  · exact absurd ha Sum.inr_ne_inl

theorem exists_new {l : Lines W n} (hl : l ∉ range (oldLine I n)) : ∃ w ∈ I, l = .inl w := by
  obtain ⟨w | l', rfl⟩ := (rootsEquiv I n).surjective l
  · exact ⟨w.1, w.2, rfl⟩
  · exact absurd ⟨l', rfl⟩ hl

theorem addRoots_injective : Function.Injective (addRoots I n) := by
  intro x y h
  refine Chron.ext ?_ ?_ ?_
  · funext l
    rw [← addRoots_birth_old x, h, addRoots_birth_old]
  · funext k
    exact List.map_injective_iff.2 (mapC_injective (oldLine_injective I n)) (congrFun (congrArg Chron.contacts h) k)
  · ext a b
    rw [← extendBlock_range (oldLine_injective I n), ← extendBlock_range (oldLine_injective I n)]
    exact iff_of_eq (congrArg (fun P : Setoid (Lines W n) => P (oldLine I n a) (oldLine I n b))
      (congrArg Chron.block h))

variable {ε : ℝ} {Γ L r : ℕ} {mk : W → Bool} {π : Setoid W}

theorem lastOf_oldLine (l : Lines {w // w ∉ I} n) : lastOf W n (oldLine I n l) = lastOf _ n l := by
  rcases l with l | l <;> rfl

theorem markOf_oldLine (l : Lines {w // w ∉ I} n) :
    markOf mk n (oldLine I n l) ↔ markOf (fun w : {w // w ∉ I} => mk w) n l := by
  rcases l with l | l <;> exact Iff.rfl

/-- **New independent roots preserve the conditions.** -/
theorem good_addRoots (hlog : 2 ≤ ⌈|Real.log ε|⌉₊) (hI : ∀ w ∈ I, mk w = false ∧ IsAlone π w)
    {x : Chron (Lines {w // w ∉ I} n) i}
    (hx : Good ε Γ L r Sum.inl (lastOf _ n) (markOf (fun w : {w // w ∉ I} => mk w) n) (π.comap Subtype.val) x) :
    Good ε Γ L r Sum.inl (lastOf W n) (markOf mk n) π (addRoots I n x) := by
  have he := oldLine_injective I n
  have hlink := linked_embed (x₁ := x) (x₂ := addRoots I n x) he (fun _ => rfl) rfl
  have hold : ∀ l, l ∈ range (oldLine I n) ∨ ∃ w ∈ I, l = .inl w := fun l =>
    (em (l ∈ range (oldLine I n))).imp id exists_new
  refine ⟨fun l => ?_, fun l hl => ?_, fun l hl => ?_, fun k => ?_, fun v w => ?_, fun l => ?_⟩
  · rcases hold l with ⟨a, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [addRoots_birth_old, lastOf_oldLine]
      exact hx.birth_le a
    · rw [addRoots_birth_new x hw]
      exact le_rfl
  · rcases hold l with ⟨a, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [addRoots_birth_old]
      exact hx.mark_birth a (markOf_oldLine a |>.1 hl)
    · exact absurd ((hI w hw).1.symm.trans hl) Bool.false_ne_true
  · rcases hold l with ⟨a, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [addRoots_birth_old]
      exact hx.tied_birth a ((isTied_embed (x₁ := x) (x₂ := addRoots I n x) he rfl a).1 hl)
    · exact absurd (isAlone_extendBlock_of_notMem he x.block (new_notMem hw)) hl
  · refine slabGood_embed (x₁ := x) (x₂ := addRoots I n x) he (addRoots_birth_old x) rfl markOf_oldLine
      (two_le_sizeCap hlog L _) (fun l => by rw [lastOf_oldLine]) (fun l => by rw [lastOf_oldLine])
      (fun l hl => ?_) (hx.slab k)
    obtain ⟨w, hw, rfl⟩ := exists_new hl
    rw [addRoots_birth_new x hw]
    exact k.2
  · rw [hlink]
    constructor
    · intro h
      by_cases hv : v ∈ I
      · exact Or.inl (congrArg _ ((hI v hv).2 w h).symm)
      · by_cases hw : w ∈ I
        · exact Or.inl (congrArg _ ((hI w hw).2 v (π.symm' h)))
        · exact Or.inr ⟨.inl ⟨v, hv⟩, .inl ⟨w, hw⟩, rfl, rfl, (hx.comps ⟨v, hv⟩ ⟨w, hw⟩).1 h⟩
    · rintro (h | ⟨a | a, b | b, ha, hb, h⟩)
      · rw [Sum.inl_injective h]
      · obtain rfl := Sum.inl_injective ha
        obtain rfl := Sum.inl_injective hb
        exact (hx.comps a b).2 h
      · exact absurd hb Sum.inr_ne_inl
      · exact absurd ha Sum.inr_ne_inl
      · exact absurd ha Sum.inr_ne_inl
  · rcases hold l with ⟨a, rfl⟩ | ⟨w, _, rfl⟩
    · obtain ⟨v, hv⟩ := hx.rooted a
      exact ⟨v.1, (hlink _ _).2 (Or.inr ⟨a, .inl v, rfl, rfl, hv⟩)⟩
    · exact ⟨w, .refl _⟩

/-- The new roots are exactly those that do not come from below. -/
theorem addRoots_isOld (hI : ∀ w ∈ I, mk w = false ∧ IsAlone π w) {x : Chron (Lines {w // w ∉ I} n) i}
    (hx : ∀ v, IsOld x (markOf (fun w : {w // w ∉ I} => mk w) n) i (.inl v)) (w : W) :
    w ∈ I ↔ ¬ IsOld (addRoots I n x) (markOf mk n) i (.inl w) := by
  have he := oldLine_injective I n
  constructor
  · rintro hw (h | ⟨_, h | h⟩)
    · rw [addRoots_birth_new x hw] at h
      exact lt_irrefl _ h
    · exact h (isAlone_extendBlock_of_notMem he x.block (new_notMem hw))
    · exact absurd ((hI w hw).1.symm.trans h) Bool.false_ne_true
  · intro h
    by_contra hw
    exact h ((isOld_embed (x₁ := x) (x₂ := addRoots I n x) he (addRoots_birth_old x) rfl markOf_oldLine i
      (.inl ⟨w, hw⟩)).2 (hx ⟨w, hw⟩))

end AddRoots

/-! ### One more slab -/

section AddSlab

variable {V : Type} {i : ℕ} (n : Fin (i + 1) → ℕ)

/-- The lines over the labels of slab `i` as lines over its roots. -/
def slabLine : Lines (V ⊕ Fin (n (Fin.last i))) (fun k : Fin i => n k.castSucc) → Lines V n :=
  Sum.elim (Sum.map id fun m => ⟨Fin.last i, m⟩) fun p => .inr ⟨p.1.castSucc, p.2⟩

theorem slabLine_bijective : Function.Bijective (slabLine (V := V) n) := by
  constructor
  · rintro ((a | a) | ⟨k, a⟩) ((b | b) | ⟨k', b⟩) h
    · exact congrArg _ (congrArg _ (Sum.inl_injective h))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · have h1 := Sum.inr_injective h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
      rw [h1]
    · have h1 := congrArg Sigma.fst (Sum.inr_injective h)
      exact absurd h1.symm (Fin.castSucc_lt_last k').ne
    · exact absurd h Sum.inr_ne_inl
    · have h1 := congrArg Sigma.fst (Sum.inr_injective h)
      exact absurd h1 (Fin.castSucc_lt_last k).ne
    · have h1 := Sum.inr_injective h
      obtain rfl : k = k' := Fin.castSucc_injective i (congrArg Sigma.fst h1)
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1
      rw [h1]
  · rintro (v | ⟨k, m⟩)
    · exact ⟨.inl (.inl v), rfl⟩
    · induction k using Fin.lastCases with
      | last => exact ⟨.inl (.inr m), rfl⟩
      | cast k => exact ⟨.inr ⟨k, m⟩, rfl⟩

/-- The renaming of the lines. -/
noncomputable def slabEquiv : Lines (V ⊕ Fin (n (Fin.last i))) (fun k : Fin i => n k.castSucc) ≃ Lines V n :=
  Equiv.ofBijective _ (slabLine_bijective n)

/-- The labels of the last slab as lines. -/
def topLine (w : V ⊕ Fin (n (Fin.last i))) : Lines V n := slabLine n (.inl w)

theorem topLine_injective : Function.Injective (topLine (V := V) n) :=
  (slabLine_bijective n).1.comp Sum.inl_injective

/-- The chronicle with one more slab. -/
noncomputable def addSlab (x : Chron (Lines (V ⊕ Fin (n (Fin.last i))) fun k : Fin i => n k.castSucc) i)
    (ℓ : List ((V ⊕ Fin (n (Fin.last i))) × (V ⊕ Fin (n (Fin.last i))) × Bool)) : Chron (Lines V n) (i + 1) where
  birth l := x.birth ((slabEquiv n).symm l)
  contacts := Fin.snoc (α := fun _ => List (Lines V n × Lines V n × Bool))
    (fun k => (x.contacts k).map (mapC (slabLine n))) (ℓ.map (mapC (topLine n)))
  block := extendBlock (slabLine_bijective n).1 x.block

/-- The same chronicle without the last slab. -/
noncomputable def renameSlab (x : Chron (Lines (V ⊕ Fin (n (Fin.last i))) fun k : Fin i => n k.castSucc) i) :
    Chron (Lines V n) i where
  birth l := x.birth ((slabEquiv n).symm l)
  contacts k := (x.contacts k).map (mapC (slabLine n))
  block := extendBlock (slabLine_bijective n).1 x.block

variable {n} {x : Chron (Lines (V ⊕ Fin (n (Fin.last i))) fun k : Fin i => n k.castSucc) i}
  {ℓ : List ((V ⊕ Fin (n (Fin.last i))) × (V ⊕ Fin (n (Fin.last i))) × Bool)}

theorem addSlab_birth (l : Lines (V ⊕ Fin (n (Fin.last i))) fun k : Fin i => n k.castSucc) :
    (addSlab n x ℓ).birth (slabLine n l) = x.birth l := by
  change x.birth ((slabEquiv n).symm (slabEquiv n l)) = _
  rw [Equiv.symm_apply_apply]

theorem renameSlab_birth (l : Lines (V ⊕ Fin (n (Fin.last i))) fun k : Fin i => n k.castSucc) :
    (renameSlab n x).birth (slabLine n l) = x.birth l := addSlab_birth (ℓ := []) l

theorem addSlab_contacts_castSucc (k : Fin i) :
    (addSlab n x ℓ).contacts k.castSucc = (x.contacts k).map (mapC (slabLine n)) := by
  simp only [addSlab, Fin.snoc_castSucc]

theorem addSlab_contacts_last : (addSlab n x ℓ).contacts (Fin.last i) = ℓ.map (mapC (topLine n)) := by
  simp only [addSlab, Fin.snoc_last]

theorem addSlab_injective {y : Chron (Lines (V ⊕ Fin (n (Fin.last i))) fun k : Fin i => n k.castSucc) i}
    {ℓ' : List ((V ⊕ Fin (n (Fin.last i))) × (V ⊕ Fin (n (Fin.last i))) × Bool)}
    (h : addSlab n x ℓ = addSlab n y ℓ') : x = y ∧ ℓ = ℓ' := by
  have he := (slabLine_bijective (V := V) n).1
  refine ⟨Chron.ext ?_ ?_ ?_, ?_⟩
  · funext l
    rw [← addSlab_birth (x := x) (ℓ := ℓ), h, addSlab_birth]
  · funext k
    refine List.map_injective_iff.2 (mapC_injective he) ?_
    rw [← addSlab_contacts_castSucc (ℓ := ℓ), h, addSlab_contacts_castSucc]
  · ext a b
    rw [← extendBlock_range he, ← extendBlock_range he]
    exact iff_of_eq (congrArg (fun P : Setoid (Lines V n) => P (slabLine n a) (slabLine n b)) (congrArg Chron.block h))
  · refine List.map_injective_iff.2 (mapC_injective (topLine_injective n)) ?_
    rw [← addSlab_contacts_last (x := x), h, addSlab_contacts_last]

variable {mk : V → Bool}

theorem markOf_slabLine (l : Lines (V ⊕ Fin (n (Fin.last i))) fun k : Fin i => n k.castSucc) :
    markOf mk n (slabLine n l) ↔ markOf (freshMark mk) (fun k : Fin i => n k.castSucc) l := by
  rcases l with (l | l) | l
  · exact Iff.rfl
  · exact ⟨fun h => h.elim, fun h => absurd h Bool.false_ne_true⟩
  · exact Iff.rfl

/-- In the slabs below, the lines end at the same place. -/
theorem lastOf_slabLine {k : ℕ} (hk : k < i) (l : Lines (V ⊕ Fin (n (Fin.last i))) fun k : Fin i => n k.castSucc) :
    (k ≤ lastOf V n (slabLine n l) ↔ k ≤ lastOf _ (fun k : Fin i => n k.castSucc) l) ∧
      (k < lastOf V n (slabLine n l) ↔ k < lastOf _ (fun k : Fin i => n k.castSucc) l) := by
  rcases l with (l | l) | l
  · change (k ≤ i + 1 ↔ k ≤ i) ∧ (k < i + 1 ↔ k < i)
    omega
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · exact ⟨Iff.rfl, Iff.rfl⟩

theorem linked_of_renameSlab {p q : Lines V n} (h : Linked (renameSlab n x) p q) : Linked (addSlab n x ℓ) p q := by
  induction h with
  | rel p q h =>
    rcases h with h | ⟨k, hk⟩
    · exact .rel _ _ (Or.inl h)
    · exact .rel _ _ (Or.inr ⟨k.castSucc, by rw [addSlab_contacts_castSucc]; exact hk⟩)
  | refl p => exact .refl _
  | symm p q _ ih => exact .symm _ _ ih
  | trans p q s _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- The components after one more slab. -/
theorem linked_addSlab {π : Setoid (V ⊕ Fin (n (Fin.last i)))}
    (hcomp : ∀ a b, π a b ↔ Linked x (.inl a) (.inl b)) (hroot : ∀ l, ∃ a, Linked x l (.inl a))
    (a b : V ⊕ Fin (n (Fin.last i))) :
    Linked (addSlab n x ℓ) (topLine n a) (topLine n b) ↔ (π ⊔ blocksOf ℓ) a b := by
  have he := (slabLine_bijective (V := V) n).1
  have hy := linked_embed_range (x₁ := x) (x₂ := renameSlab n x) he (fun _ => rfl) rfl
  constructor
  · intro h
    have key : ∀ p q, Linked (addSlab n x ℓ) p q → ∀ a b, Linked (renameSlab n x) p (topLine n a) →
        Linked (renameSlab n x) q (topLine n b) → (π ⊔ blocksOf ℓ) a b := by
      have hsame : ∀ p a b, Linked (renameSlab n x) p (topLine n a) → Linked (renameSlab n x) p (topLine n b) →
          (π ⊔ blocksOf ℓ) a b := by
        intro p a b h1 h2
        have h3 := (hy (.inl a) (.inl b)).1 (.trans _ _ _ (.symm _ _ h1) h2)
        exact (le_sup_left : π ≤ π ⊔ blocksOf ℓ) ((hcomp a b).2 h3)
      have hex : ∀ p, ∃ a, Linked (renameSlab n x) p (topLine n a) := by
        intro p
        obtain ⟨l, rfl⟩ := (slabLine_bijective (V := V) n).2 p
        obtain ⟨a, ha⟩ := hroot l
        exact ⟨a, (hy l (.inl a)).2 ha⟩
      intro p q hpq
      induction hpq with
      | rel p q h =>
        intro a b ha hb
        rcases h with h | ⟨k, h⟩
        · exact hsame p a b ha (.trans _ _ _ (.rel _ _ (Or.inl h)) hb)
        · induction k using Fin.lastCases with
          | last =>
            rw [addSlab_contacts_last, contacts_map_iff] at h
            obtain ⟨a', b', rfl, rfl, h⟩ := h
            have h1 := hsame _ a a' ha (.refl _)
            have h2 := hsame _ b' b (.refl _) hb
            exact (π ⊔ blocksOf ℓ).trans' ((π ⊔ blocksOf ℓ).trans' h1
              ((le_sup_right : blocksOf ℓ ≤ π ⊔ blocksOf ℓ) (.rel _ _ h))) h2
          | cast k =>
            rw [addSlab_contacts_castSucc] at h
            exact hsame p a b ha (.trans _ _ _ (.rel _ _ (Or.inr ⟨k, h⟩)) hb)
      | refl p => exact fun a b => hsame p a b
      | symm p q _ ih => exact fun a b ha hb => (π ⊔ blocksOf ℓ).symm' (ih b a hb ha)
      | trans p q s _ _ ih1 ih2 =>
        intro a b ha hb
        obtain ⟨d, hd⟩ := hex q
        exact (π ⊔ blocksOf ℓ).trans' (ih1 a d ha hd) (ih2 d b hd hb)
    exact key _ _ h a b (.refl _) (.refl _)
  · intro h
    rw [Setoid.sup_eq_eqvGen] at h
    induction h with
    | rel a b h =>
      rcases h with h | h
      · exact linked_of_renameSlab ((hy (.inl a) (.inl b)).2 ((hcomp a b).1 h))
      · induction h with
        | rel a b h =>
          exact .rel _ _ (Or.inr ⟨Fin.last i, by
            rw [addSlab_contacts_last, contacts_map_iff]; exact ⟨a, b, rfl, rfl, h⟩⟩)
        | refl a => exact .refl _
        | symm a b _ ih => exact .symm _ _ ih
        | trans a b d _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b d _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- **One more slab preserves the conditions.** -/
theorem good_addSlab {ε T : ℝ} {Γ L r : ℕ} (hlog : 2 ≤ ⌈|Real.log ε|⌉₊) {π : Setoid (V ⊕ Fin (n (Fin.last i)))}
    {I : Set (V ⊕ Fin (n (Fin.last i)))} {π' : Setoid V} (hA : Nat.card V + r ≤ rootCap ε L (i + 1))
    (hx : Good ε Γ L r Sum.inl (lastOf _ fun k : Fin i => n k.castSucc)
      (markOf (freshMark mk) fun k : Fin i => n k.castSucc) π x)
    (hold : ∀ a, a ∈ I ↔ ¬ IsOld x (markOf (freshMark mk) fun k : Fin i => n k.castSucc) i (.inl a))
    (hI : ∀ a ∈ I, IsAlone π a) (hℓ : IsLayerList (slabOf ε T Γ L i) ℓ) (hroot : ∀ l, ∃ a : V, blocksOf ℓ l (.inl a))
    (hπ : (π ⊔ blocksOf ℓ).comap Sum.inl = π') (hfree : ∀ a, ¬ IsFree I (π ⊔ blocksOf ℓ) a) :
    Good ε Γ L r Sum.inl (lastOf V n) (markOf mk n) π' (addSlab n x ℓ) := by
  have hbij := slabLine_bijective (V := V) n
  have he := hbij.1
  have hbirth : ∀ l, (addSlab n x ℓ).birth (slabLine n l) = x.birth l := fun l => addSlab_birth l
  have hsurj : ∀ l, l ∈ range (slabLine (V := V) n) := hbij.2
  have hlink := linked_addSlab (ℓ := ℓ) hx.comps hx.rooted
  refine ⟨fun l => ?_, fun l hl => ?_, fun l hl => ?_, fun k => ?_, fun v w => ?_, fun l => ?_⟩
  · obtain ⟨a, rfl⟩ := hbij.2 l
    rw [hbirth]
    refine (hx.birth_le a).trans ?_
    rcases a with (a | a) | a
    · exact Nat.le_succ i
    · exact le_rfl
    · exact le_rfl
  · obtain ⟨a, rfl⟩ := hbij.2 l
    rw [hbirth]
    exact hx.mark_birth a ((markOf_slabLine a).1 hl)
  · obtain ⟨a, rfl⟩ := hbij.2 l
    rw [hbirth]
    exact hx.tied_birth a ((isTied_embed (x₁ := x) (x₂ := renameSlab n x) he rfl a).1 hl)
  · induction k using Fin.lastCases with
    | cast k =>
      rw [addSlab_contacts_castSucc]
      exact slabGood_embed (x₁ := x) (x₂ := renameSlab n x) he renameSlab_birth rfl markOf_slabLine
        (two_le_sizeCap hlog L _) (fun l => (lastOf_slabLine k.2 l).1) (fun l => (lastOf_slabLine k.2 l).2)
        (fun l hl => absurd (hsurj l) hl) (hx.slab k)
    | last =>
      rw [addSlab_contacts_last]
      have h := slabGood_of_layerList (mark := fun a => markOf (freshMark mk) (fun k : Fin i => n k.castSucc) (.inl a))
        (old := fun a => IsOld x (markOf (freshMark mk) fun k : Fin i => n k.castSucc) i (.inl a)) hℓ hroot hfree hI hA
        (Nat.div_le_self _ 2) (fun l hl => by_contra fun h => hl ((hold l).2 h))
      refine h.map (topLine_injective n) (two_le_sizeCap hlog L _) (fun a => ?_) (fun l hl hp => ?_) (fun a => ?_)
        (fun l hl => ⟨hl.1, hl.2.le⟩) (fun a => markOf_slabLine _) fun a =>
          (isOld_embed (x₁ := x) (x₂ := renameSlab n x) he renameSlab_birth rfl markOf_slabLine i (.inl a)).2
      · refine iff_of_true ⟨(hbirth (.inl a)).trans_le (hx.birth_le (.inl a)), ?_⟩ trivial
        rcases a with a | a
        · exact Nat.le_succ i
        · exact le_rfl
      · obtain ⟨a | ⟨k, m⟩, rfl⟩ := hbij.2 l
        · exact hl ⟨a, rfl⟩
        · exact absurd hp.2 (not_le.2 k.2)
      · rcases a with a | a
        · exact iff_of_true ⟨(hbirth (.inl (.inl a))).trans_le (hx.birth_le (.inl (.inl a))), Nat.lt_succ_self i⟩
            ⟨a, rfl⟩
        · refine iff_of_false (fun h => lt_irrefl _ h.2) ?_
          rintro ⟨b, hb⟩
          exact absurd hb Sum.inr_ne_inl
  · rw [← hπ]
    exact (hlink (.inl v) (.inl w)).symm
  · obtain ⟨a, rfl⟩ := hbij.2 l
    obtain ⟨b, hb⟩ := hx.rooted a
    obtain ⟨v, hv⟩ := hroot b
    refine ⟨v, .trans _ (topLine n b) _ ?_ ?_⟩
    · exact linked_of_renameSlab
        ((linked_embed_range (x₁ := x) (x₂ := renameSlab n x) he (fun _ => rfl) rfl a (.inl b)).2 hb)
    · exact (hlink b (.inl v)).2 ((le_sup_right : blocksOf ℓ ≤ π ⊔ blocksOf ℓ) hv)

theorem isOld_addSlab {ε : ℝ} {Γ L r : ℕ} {π : Setoid (V ⊕ Fin (n (Fin.last i)))}
    (hx : Good ε Γ L r Sum.inl (lastOf _ fun k : Fin i => n k.castSucc)
      (markOf (freshMark mk) fun k : Fin i => n k.castSucc) π x) (v : V) :
    IsOld (addSlab n x ℓ) (markOf mk n) (i + 1) (.inl v) := by
  left
  have h1 : (addSlab n x ℓ).birth (.inl v) = x.birth (.inl (.inl v)) := addSlab_birth (.inl (.inl v))
  rw [h1]
  exact Nat.lt_succ_of_le (hx.birth_le (.inl (.inl v)))

end AddSlab

end HardSphereFluctuations.Proofs.Kinetic.UnfoldAux
