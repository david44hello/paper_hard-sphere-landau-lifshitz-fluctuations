-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.ExpansionInputs
public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Partition

@[expose] public section

/-!
# Inversion on the lattice of partitions

Partitions are written as equivalence relations. For a function `y` of sets of labels, `blockExp y j` is the sum over
the partitions of the label set `V` of the products of `y` over the classes, seen in `α` through `j : V → α`. The signed
sum over the partitions `σ` of `α`, with the weights `(-1)^{|σ| - 1} (|σ| - 1)!`, of the products of `blockExp y` over
the classes of `σ` is `y` of the whole set (`sum_mob_prod_blockExp`).
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantInversionAux

open scoped BigOperators
open Finset

variable {V V' α : Type}

theorem finite_setoid [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun s : Setoid V => (s : V → V → Prop)) fun _ _ h => Setoid.eq_iff_rel_eq.2 h

attribute [local instance] finite_setoid
attribute [local instance 10] Fintype.ofFinite
attribute [local instance 10] Classical.propDecidable

/-! ### The weights -/

/-- The weight `(-1)^{k - 1} (k - 1)!` of a partition with `k` classes. -/
def mob (k : ℕ) : ℤ := (-1) ^ (k - 1) * ((k - 1).factorial : ℤ)

theorem mob_one : mob 1 = 1 := by simp [mob]

theorem mob_step {k : ℕ} (hk : 1 ≤ k) : mob (k + 1) + k * mob k = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [mob, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
  push_cast
  ring

/-- The sum of the weights over all partitions of `V`. -/
noncomputable def mobSum (V : Type) [Finite V] : ℤ := ∑ s : Setoid V, mob (Nat.card (Quotient s))

/-! ### Renaming of the labels -/

/-- Partitions of two sets of labels with the same number of elements. -/
def setoidCongr (w : V ≃ V') : Setoid V' ≃ Setoid V where
  toFun s := s.comap w
  invFun s := s.comap w.symm
  left_inv s := by ext a b; simp [Setoid.comap_rel]
  right_inv s := by ext a b; simp [Setoid.comap_rel]

/-- The classes of a partition after a renaming. -/
def quotientComap (w : V ≃ V') (s : Setoid V') : Quotient (s.comap w) ≃ Quotient s :=
  Quotient.congr w fun _ _ => Iff.rfl

theorem mobSum_congr [Finite V] [Finite V'] (w : V ≃ V') : mobSum V = mobSum V' := by
  unfold mobSum
  rw [← (setoidCongr w).sum_comp]
  exact Finset.sum_congr rfl fun s _ => congrArg mob (Nat.card_congr (quotientComap w s))

/-! ### One more label -/

/-- The new label goes to the class `o`, or it is alone if `o = none`. -/
def extendMap (s : Setoid V) (o : Option (Quotient s)) : Option V → Option (Quotient s)
  | none => o
  | some a => some (Quotient.mk s a)

/-- The partition of `V` with one more label. -/
def extendSetoid (x : Σ s : Setoid V, Option (Quotient s)) : Setoid (Option V) := Setoid.ker (extendMap x.1 x.2)

theorem extendSetoid_rel (x : Σ s : Setoid V, Option (Quotient s)) (a b : Option V) :
    extendSetoid x a b ↔ extendMap x.1 x.2 a = extendMap x.1 x.2 b := Iff.rfl

theorem extendSetoid_injective : Function.Injective (extendSetoid (V := V)) := by
  rintro ⟨s, o⟩ ⟨s', o'⟩ h
  have h1 : ∀ a b, extendMap s o a = extendMap s o b ↔ extendMap s' o' a = extendMap s' o' b := fun a b => by
    have h2 := extendSetoid_rel ⟨s, o⟩ a b
    rw [h] at h2
    exact h2.symm.trans (extendSetoid_rel ⟨s', o'⟩ a b)
  obtain rfl : s = s' := by
    ext a b
    have h2 := h1 (some a) (some b)
    simp only [extendMap, Option.some.injEq] at h2
    exact (Quotient.eq (r := s)).symm.trans (h2.trans (Quotient.eq (r := s')))
  have h2 : o = o' := by
    ext q
    induction q using Quotient.ind with
    | _ a => exact h1 none (some a)
  rw [h2]

theorem extendSetoid_surjective : Function.Surjective (extendSetoid (V := V)) := by
  intro t
  have hin : ∀ (o : Option (Quotient (t.comap some))) (a b : V),
      extendMap _ o (some a) = extendMap _ o (some b) ↔ t (some a) (some b) := fun o a b => by
    simp only [extendMap, Option.some.injEq]
    exact Quotient.eq (r := t.comap some)
  have key : ∃ o : Option (Quotient (t.comap some)), ∀ b, o = some (Quotient.mk _ b) ↔ t none (some b) := by
    by_cases h : ∃ b, t none (some b)
    · obtain ⟨b, hb⟩ := h
      refine ⟨some (Quotient.mk _ b), fun a => ?_⟩
      rw [Option.some.injEq]
      refine (Quotient.eq (r := t.comap some)).trans ⟨fun h => t.trans' hb h, fun h => t.trans' (t.symm' hb) h⟩
    · exact ⟨none, fun b => ⟨fun h' => absurd h' (by simp), fun h' => absurd ⟨b, h'⟩ h⟩⟩
  obtain ⟨o, ho⟩ := key
  refine ⟨⟨t.comap some, o⟩, ?_⟩
  ext a b
  rw [extendSetoid_rel]
  rcases a with _ | a <;> rcases b with _ | b
  · exact ⟨fun _ => t.refl' _, fun _ => rfl⟩
  · exact ho b
  · exact eq_comm.trans ((ho a).trans t.comm')
  · exact hin o a b

theorem extendSetoid_bijective : Function.Bijective (extendSetoid (V := V)) :=
  ⟨extendSetoid_injective, extendSetoid_surjective⟩

theorem card_extend_none [Finite V] (s : Setoid V) :
    Nat.card (Quotient (extendSetoid ⟨s, none⟩)) = Nat.card (Quotient s) + 1 := by
  have h : Function.Surjective (extendMap s none) := by
    rintro (_ | q)
    · exact ⟨none, rfl⟩
    · induction q using Quotient.ind with
      | _ a => exact ⟨some a, rfl⟩
  rw [← Finite.card_option]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ h)

theorem card_extend_some [Finite V] (s : Setoid V) (q : Quotient s) :
    Nat.card (Quotient (extendSetoid ⟨s, some q⟩)) = Nat.card (Quotient s) := by
  have h : Set.range (extendMap s (some q)) = Set.range (some : Quotient s → Option (Quotient s)) := by
    ext o
    constructor
    · rintro ⟨_ | a, rfl⟩
      · exact ⟨q, rfl⟩
      · exact ⟨_, rfl⟩
    · rintro ⟨p, rfl⟩
      induction p using Quotient.ind with
      | _ a => exact ⟨some a, rfl⟩
  refine (Nat.card_congr (Setoid.quotientKerEquivRange (f := extendMap s (some q)))).trans ?_
  rw [h, Nat.card_range_of_injective (Option.some_injective _)]

theorem mobSum_option [Finite V] [Nonempty V] : mobSum (Option V) = 0 := by
  unfold mobSum
  rw [← extendSetoid_bijective.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun s _ => ?_
  have : Nonempty (Quotient s) := ‹Nonempty V›.map (Quotient.mk s)
  rw [Fintype.sum_option, card_extend_none]
  simp only [card_extend_some, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact mob_step Nat.card_pos

/-- The sum of the weights is one for one label and zero for more labels. -/
theorem mobSum_eq (V : Type) [Finite V] [Nonempty V] : mobSum V = if Nat.card V = 1 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨hs, _⟩ := Nat.card_eq_one_iff_unique.1 h
    have h1 : ∀ s : Setoid V, s = ⊤ := fun s => Setoid.eq_top_iff.2 fun a b => by
      rw [Subsingleton.elim a b]
    have h2 : Nat.card (Quotient (⊤ : Setoid V)) = 1 := 
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ‹Nonempty V›.map (Quotient.mk _)⟩
    unfold mobSum
    rw [Fintype.sum_eq_single ⊤ fun s hs => absurd (h1 s) hs, h2, mob_one]
  · obtain ⟨n, hn⟩ : ∃ n, Nat.card V = n + 1 + 1 := by
      have := Nat.card_pos (α := V)
      exact ⟨Nat.card V - 2, by omega⟩
    rw [mobSum_congr ((Finite.equivFinOfCardEq hn).trans (finSuccEquivLast)), mobSum_option]

/-! ### Sums over the partitions of the labels -/

/-- `∑_π ∏_{B ∈ π} y(B)` over the partitions of `V`, with the classes seen in `α`. -/
noncomputable def blockExp [Finite V] (y : Set α → ℝ) (j : V → α) : ℝ :=
  ∑ s : Setoid V, ∏ q : Quotient s, y (j '' {l | Quotient.mk s l = q})

theorem blockExp_congr [Finite V] [Finite V'] (y : Set α → ℝ) (w : V' ≃ V) (j : V → α) :
    blockExp y (fun l => j (w l)) = blockExp y j := by
  unfold blockExp
  rw [← (setoidCongr w).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Fintype.prod_equiv (quotientComap w s) _ _ fun q => ?_
  induction q using Quotient.ind with
  | _ x =>
    congr 1
    ext a
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨w l, congrArg (quotientComap w s) hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      refine ⟨w.symm l, (quotientComap w s).injective ?_, congrArg j (w.apply_symm_apply l)⟩
      refine Eq.trans ?_ hl
      exact congrArg (Quotient.mk s) (w.apply_symm_apply l)

theorem blockExp_congr_range [Finite V] [Finite V'] (y : Set α → ℝ) {j : V → α} {j' : V' → α}
    (hj : Function.Injective j) (hj' : Function.Injective j') (h : Set.range j = Set.range j') :
    blockExp y j = blockExp y j' := by
  have hex : ∀ l, ∃ l', j' l' = j l := fun l => by
    have h1 : j l ∈ Set.range j' := h ▸ Set.mem_range_self l
    exact h1
  choose w hw using hex
  have hb : Function.Bijective w := by
    refine ⟨fun a b hab => hj ?_, fun l' => ?_⟩
    · rw [← hw a, ← hw b, hab]
    · obtain ⟨l, hl⟩ : j' l' ∈ Set.range j := h ▸ Set.mem_range_self l'
      exact ⟨l, hj' ((hw l).trans hl)⟩
  rw [← blockExp_congr y (Equiv.ofBijective w hb) j']
  congr 1
  funext l
  exact (hw l).symm

/-! ### Partitions below a partition -/

/-- The restriction of a finer partition to the classes. -/
def restrictClasses (σ : Setoid α) (π : {π : Setoid α // π ≤ σ}) (q : Quotient σ) : Setoid (ClassOf σ q) :=
  π.1.comap Subtype.val

theorem restrictClasses_injective (σ : Setoid α) : Function.Injective (restrictClasses σ) := by
  have key : ∀ π π' : {π : Setoid α // π ≤ σ}, restrictClasses σ π = restrictClasses σ π' →
      ∀ a b, π.1 a b → π'.1 a b := fun π π' h a b hab => by
    have h1 : Quotient.mk σ a = Quotient.mk σ b := Quotient.sound (π.2 hab)
    have h2 : restrictClasses σ π (Quotient.mk σ b) ⟨a, h1⟩ ⟨b, rfl⟩ := hab
    rw [h] at h2
    exact h2
  intro π π' h
  refine Subtype.ext ?_
  ext a b
  exact ⟨key π π' h a b, key π' π h.symm a b⟩

/-- The class of `σ` and the class of `f` in it. -/
def nestedClass (σ : Setoid α) (f : ∀ q : Quotient σ, Setoid (ClassOf σ q)) (a : α) : Σ q, Quotient (f q) :=
  ⟨Quotient.mk σ a, Quotient.mk _ ⟨a, rfl⟩⟩

theorem nestedClass_eq (σ : Setoid α) (f : ∀ q : Quotient σ, Setoid (ClassOf σ q)) (q : Quotient σ) (a : ClassOf σ q) :
    nestedClass σ f a = ⟨q, Quotient.mk _ a⟩ := by
  obtain ⟨a, rfl⟩ := a
  rfl

theorem restrictClasses_surjective (σ : Setoid α) : Function.Surjective (restrictClasses σ) := by
  intro f
  refine ⟨⟨Setoid.ker (nestedClass σ f), fun {a b} h => ?_⟩, ?_⟩
  · exact Quotient.exact (congrArg Sigma.fst h)
  · funext q
    ext a b
    have h : restrictClasses σ ⟨Setoid.ker (nestedClass σ f), fun {a b} h => Quotient.exact (congrArg Sigma.fst h)⟩ q a b ↔
        nestedClass σ f a = nestedClass σ f b := Iff.rfl
    rw [h, nestedClass_eq, nestedClass_eq, Sigma.mk.inj_iff]
    simp only [heq_eq_eq, true_and]
    exact Quotient.eq (r := f q)

theorem restrictClasses_bijective (σ : Setoid α) : Function.Bijective (restrictClasses σ) :=
  ⟨restrictClasses_injective σ, restrictClasses_surjective σ⟩

/-- A class of a finer partition lies in one class. -/
def joinClass (σ : Setoid α) (π : {π : Setoid α // π ≤ σ}) (x : Σ q, Quotient (restrictClasses σ π q)) : Quotient π.1 :=
  Quotient.lift (s := restrictClasses σ π x.1) (fun a => Quotient.mk π.1 a)
    (fun a b h => Quotient.sound (show π.1 a b from h)) x.2

theorem joinClass_bijective (σ : Setoid α) (π : {π : Setoid α // π ≤ σ}) : Function.Bijective (joinClass σ π) := by
  constructor
  · rintro ⟨q, x⟩ ⟨q', x'⟩ h
    induction x using Quotient.ind with
    | _ a => induction x' using Quotient.ind with
      | _ b =>
        have hab : π.1 a b := Quotient.exact h
        obtain ⟨a, rfl⟩ := a
        obtain ⟨b, rfl⟩ := b
        have h1 : Quotient.mk σ a = Quotient.mk σ b := Quotient.sound (π.2 hab)
        have h2 : (⟨Quotient.mk σ b, Quotient.mk _ ⟨a, h1⟩⟩ : Σ q, Quotient (restrictClasses σ π q)) =
            ⟨Quotient.mk σ b, Quotient.mk _ ⟨b, rfl⟩⟩ := by
          congr 1
          exact Quotient.sound hab
        rw [← h2]
        exact nestedClass_eq σ (restrictClasses σ π) (Quotient.mk σ b) ⟨a, h1⟩
  · intro p
    induction p using Quotient.ind with
    | _ a => exact ⟨⟨Quotient.mk σ a, Quotient.mk _ ⟨a, rfl⟩⟩, rfl⟩

theorem prod_joinClass [Finite α] (y : Set α → ℝ) (σ : Setoid α) (π : {π : Setoid α // π ≤ σ}) :
    ∏ q, ∏ p : Quotient (restrictClasses σ π q), y (Subtype.val '' {l : ClassOf σ q | Quotient.mk _ l = p}) =
      ∏ p : Quotient π.1, y {a | Quotient.mk π.1 a = p} := by
  rw [← Fintype.prod_sigma']
  refine Fintype.prod_bijective _ (joinClass_bijective σ π) _ _ ?_
  rintro ⟨q, x⟩
  induction x using Quotient.ind with
  | _ b =>
    congr 1
    ext a
    constructor
    · rintro ⟨l, hl, rfl⟩
      have h : restrictClasses σ π q l b := Quotient.exact hl
      exact Quotient.sound h
    · intro h
      have hab : π.1 a b := Quotient.exact h
      exact ⟨⟨a, (Quotient.sound (π.2 hab)).trans b.2⟩, Quotient.sound hab, rfl⟩

/-- The product of the sums over the partitions of the classes is the sum over the finer partitions. -/
theorem prod_blockExp [Finite α] (y : Set α → ℝ) (σ : Setoid α) :
    ∏ q : Quotient σ, blockExp y (Subtype.val : ClassOf σ q → α) =
      ∑ π : {π : Setoid α // π ≤ σ}, ∏ p : Quotient π.1, y {a | Quotient.mk π.1 a = p} := by
  unfold blockExp
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← (restrictClasses_bijective σ).sum_comp]
  refine Finset.sum_congr rfl fun π _ => ?_
  convert prod_joinClass y σ π

/-! ### Partitions above a partition -/

theorem card_quotient_comap [Finite α] (π : Setoid α) (t : Setoid (Quotient π)) :
    Nat.card (Quotient (t.comap (Quotient.mk π))) = Nat.card (Quotient t) := by
  have h : Function.Surjective fun a => Quotient.mk t (Quotient.mk π a) :=
    (Quotient.mk_surjective (s := t)).comp (Quotient.mk_surjective (s := π))
  have h1 : t.comap (Quotient.mk π) = Setoid.ker fun a => Quotient.mk t (Quotient.mk π a) := Setoid.comap_eq
  rw [h1]
  exact Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ h)

theorem sum_mob_above [Finite α] (π : Setoid α) :
    ∑ σ : {σ : Setoid α // π ≤ σ}, mob (Nat.card (Quotient σ.1)) = mobSum (Quotient π) := by
  unfold mobSum
  rw [← (Setoid.correspondence π).symm.toEquiv.sum_comp]
  exact Finset.sum_congr rfl fun t _ => congrArg mob (card_quotient_comap π t)

/-- **Inversion on the lattice of partitions.** -/
theorem sum_mob_prod_blockExp [Finite α] [Nonempty α] (y : Set α → ℝ) :
    ∑ σ : Setoid α, (mob (Nat.card (Quotient σ)) : ℝ) * ∏ q : Quotient σ, blockExp y (Subtype.val : ClassOf σ q → α) =
      y Set.univ := by
  set P : Setoid α → ℝ := fun π => ∏ p : Quotient π, y {a | Quotient.mk π a = p} with hP
  have h1 : ∀ σ : Setoid α,
      (mob (Nat.card (Quotient σ)) : ℝ) * ∏ q : Quotient σ, blockExp y (Subtype.val : ClassOf σ q → α) =
        ∑ π, if π ≤ σ then (mob (Nat.card (Quotient σ)) : ℝ) * P π else 0 := fun σ => by
    rw [prod_blockExp, ← Finset.sum_filter, Finset.mul_sum]
    exact (Finset.sum_subtype _ (fun π => by simp) fun π => (mob (Nat.card (Quotient σ)) : ℝ) * P π).symm
  have h0 : ∀ π : Setoid α, Nonempty (Quotient π) := fun π => ‹Nonempty α›.map (Quotient.mk π)
  have h2 : ∀ π : Setoid α, (∑ σ, if π ≤ σ then (mob (Nat.card (Quotient σ)) : ℝ) * P π else 0) =
      if π = ⊤ then P π else 0 := fun π => by
    have h3 : (mobSum (Quotient π) : ℝ) = if π = ⊤ then 1 else 0 := by
      have h4 : Nat.card (Quotient π) = 1 ↔ π = ⊤ := by
        rw [← Quotient.subsingleton_iff, Nat.card_eq_one_iff_unique]
        exact ⟨fun h => h.1, fun h => ⟨h, h0 π⟩⟩
      have := h0 π
      rw [mobSum_eq]
      simp only [h4]
      split_ifs <;> simp
    rw [← Finset.sum_filter, Finset.sum_subtype _ (fun σ => by simp : ∀ σ, σ ∈ Finset.univ.filter (π ≤ ·) ↔ π ≤ σ),
      ← Finset.sum_mul, ← Int.cast_sum, sum_mob_above, h3]
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [h2]
  rw [Finset.sum_ite_eq' Finset.univ ⊤ P, ite_eq_left (Finset.mem_univ _)]
  obtain ⟨a⟩ := ‹Nonempty α›
  have : Unique (Quotient (⊤ : Setoid α)) :=
    { default := Quotient.mk _ a, uniq := fun q => (Quotient.subsingleton_iff.2 rfl).elim _ _ }
  rw [hP]
  simp only [Fintype.prod_unique]
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact (Quotient.subsingleton_iff.2 rfl).elim _ _

/-! ### Partitions as sets of blocks -/

section Blocks

variable {r : ℕ}

/-- The class `q` as a finite set. -/
noncomputable def classBlock (s : Setoid (Fin r)) (q : Quotient s) : Finset (Fin r) :=
  Finset.univ.filter fun a => Quotient.mk s a = q

theorem coe_classBlock (s : Setoid (Fin r)) (q : Quotient s) : (classBlock s q : Set (Fin r)) = {a | Quotient.mk s a = q} := by
  ext a; simp [classBlock]

theorem classBlock_injective (s : Setoid (Fin r)) : Function.Injective (classBlock s) := by
  intro q q' h
  induction q using Quotient.ind with
  | _ a =>
    have h1 : a ∈ classBlock s (Quotient.mk s a) := by simp [classBlock]
    rw [h] at h1
    simpa [classBlock] using h1

/-- The partition into blocks. -/
noncomputable def blocks (s : Setoid (Fin r)) : Finpartition (Finset.univ : Finset (Fin r)) := Finpartition.ofSetoid s

theorem blocks_parts (s : Setoid (Fin r)) : (blocks s).parts = Finset.univ.image (classBlock s) := by
  unfold blocks
  rw [Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts]
  ext D
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have h : ∀ a, (Finset.univ.filter fun b => s.r a b) = classBlock s (Quotient.mk s a) := fun a => by
    ext b
    simp only [classBlock, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Quotient.sound (s.symm' h), fun h => s.symm' (Quotient.exact h)⟩
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, (h a).symm⟩
  · rintro ⟨q, rfl⟩
    induction q using Quotient.ind with
    | _ a => exact ⟨a, h a⟩

theorem blocks_bijective : Function.Bijective (blocks (r := r)) := by
  constructor
  · intro s s' h
    ext a b
    have h1 : b ∈ (blocks s).part a ↔ s a b := Finpartition.mem_part_ofSetoid_iff_rel
    have h2 : b ∈ (blocks s').part a ↔ s' a b := Finpartition.mem_part_ofSetoid_iff_rel
    rw [← h1, h, h2]
  · intro P
    refine ⟨Setoid.ker P.part, Finpartition.ext ?_⟩
    rw [CumulantsAux.parts_eq_image, CumulantsAux.parts_eq_image]
    refine Finset.image_congr fun a _ => ?_
    ext b
    have h1 : b ∈ (blocks (Setoid.ker P.part)).part a ↔ P.part a = P.part b := Finpartition.mem_part_ofSetoid_iff_rel
    rw [h1]
    exact ⟨fun h => h ▸ P.mem_part (Finset.mem_univ b),
      fun h => (P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ a)) h).symm⟩

/-- A sum over partitions into blocks as a sum over equivalence relations. -/
theorem sum_blocks {M : Type} [CommRing M] (c : ℕ → M) (G : Set (Fin r) → M) :
    ∑ P : Finpartition (Finset.univ : Finset (Fin r)), c P.parts.card * ∏ D ∈ P.parts, G D =
      ∑ s : Setoid (Fin r), c (Nat.card (Quotient s)) * ∏ q : Quotient s, G {a | Quotient.mk s a = q} := by
  rw [← (blocks_bijective (r := r)).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [blocks_parts, Finset.card_image_of_injective _ (classBlock_injective s),
    Finset.prod_image fun q _ q' _ h => classBlock_injective s h, Finset.card_univ, ← Nat.card_eq_fintype_card]
  simp only [coe_classBlock]

/-- The inversion for partitions into blocks. The labels of a block are counted in increasing order. -/
theorem sum_blocks_blockExp (hr : 1 ≤ r) (y : Set (Fin r) → ℝ) :
    ∑ P : Finpartition (Finset.univ : Finset (Fin r)), (mob P.parts.card : ℝ) *
      ∏ D ∈ P.parts, blockExp y (fun k => D.orderEmbOfFin rfl k) = y Set.univ := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h1 : ∀ D : Finset (Fin r), blockExp y (fun k => D.orderEmbOfFin rfl k) =
      (fun B : Set (Fin r) => blockExp y (Subtype.val : B → Fin r)) (D : Set (Fin r)) := fun D => by
    refine blockExp_congr_range y (D.orderEmbOfFin rfl).injective Subtype.val_injective ?_
    rw [Subtype.range_val]
    exact Finset.range_orderEmbOfFin D rfl
  simp only [h1]
  rw [sum_blocks (fun k => (mob k : ℝ)) fun B : Set (Fin r) => blockExp y (Subtype.val : B → Fin r)]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans (sum_mob_prod_blockExp y)
  congr 1
  refine Finset.prod_congr (Finset.ext fun q => by simp only [Finset.mem_univ]) fun q _ => ?_
  refine blockExp_congr_range y Subtype.val_injective Subtype.val_injective ?_
  rw [Subtype.range_val, Subtype.range_val_subtype]

end Blocks

theorem sum_partition_mob (n : ℕ) (hn : 1 ≤ n) :
    ∑ P : Finpartition (Finset.univ : Finset (Fin n)), mob P.parts.card = if n = 1 then 1 else 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := sum_blocks (r := n) mob fun _ => 1
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  have h1 := mobSum_eq (Fin n)
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h1

end HardSphereFluctuations.Proofs.Kinetic.CumulantInversionAux
