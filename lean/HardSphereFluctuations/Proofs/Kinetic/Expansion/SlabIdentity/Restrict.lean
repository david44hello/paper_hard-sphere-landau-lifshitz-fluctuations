-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.SlabHistory

@[expose] public section

/-!
# Contacts of a subsystem

If the paths of the labels `A` are the paths of some of the labels `V`, then contacts, collisions and the acceptance test
between labels of `A` are the same in both systems, as long as no collision joins a label of `A` with another label.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.SlabIdentityAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Contacts in terms of the labels -/

section Labels

variable {V : Type} [Finite V]

/-- The left limit of the velocity of a label. -/
noncomputable def leftVelocity (Z : ℝ → V → Phase) (t : ℝ) (a : V) : Vec3 := limUnder (𝓝[<] t) fun s => (Z s a).2

theorem preVelocity_onFin (Z : ℝ → V → Phase) (t : ℝ) (a : V) :
    preVelocity (onFin Z) t (Finite.equivFin V a) = leftVelocity Z t a := by
  simp only [preVelocity, onFin, leftVelocity, Equiv.symm_apply_apply]

theorem meets_iff (ε : ℝ) (Z : ℝ → V → Phase) (t : ℝ) (a b : V) :
    Meets ε Z t a b ↔ 0 < t ∧ a ≠ b ∧ norm3 (sub3 (Z t a).1 (Z t b).1) = ε ∧
      dot3 (sub3 (leftVelocity Z t a) (leftVelocity Z t b)) (sub3 (Z t a).1 (Z t b).1) < 0 := by
  simp only [Meets, IsIncomingContact, preVelocity_onFin, ne_eq, EmbeddingLike.apply_eq_iff_eq, onFin,
    Equiv.symm_apply_apply]

theorem scatters_iff (ε : ℝ) (Z : ℝ → V → Phase) (t : ℝ) (a b : V) :
    Scatters ε Z t a b ↔ Meets ε Z t a b ∧ (Z t a).2 ≠ leftVelocity Z t a := by
  simp only [Scatters, IsCollision, Meets, preVelocity_onFin, onFin, Equiv.symm_apply_apply]

theorem scatters_ne {ε : ℝ} {Z : ℝ → V → Phase} {t : ℝ} {a b : V} (h : Scatters ε Z t a b) : a ≠ b :=
  ((meets_iff ε Z t a b).1 ((scatters_iff ε Z t a b).1 h).1).2.1

theorem scatters_pos {ε : ℝ} {Z : ℝ → V → Phase} {t : ℝ} {a b : V} (h : Scatters ε Z t a b) : 0 < t :=
  ((meets_iff ε Z t a b).1 ((scatters_iff ε Z t a b).1 h).1).1

/-- The labels that are connected with `a` by the collisions before `t` and the new contact `(t, a, b)`. -/
def merged (ε : ℝ) (Z : ℝ → V → Phase) (t : ℝ) (a b : V) : Set V :=
  {k | Relation.EqvGen (fun c d => (c = a ∧ d = b) ∨ ∃ s ∈ Ioo 0 t, Scatters ε Z s c d) a k}

/-- The collisions before `t` between labels in `K`, as times with unordered pairs. -/
def pairsIn (ε : ℝ) (Z : ℝ → V → Phase) (t : ℝ) (K : Set V) : Set (ℝ × Sym2 V) :=
  {p | p.1 ∈ Ioo 0 t ∧ ∃ c d, p.2 = s(c, d) ∧ Scatters ε Z p.1 c d ∧ c ∈ K}

theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (h : α → β)
    (H : ∀ x y, r x y → Relation.EqvGen r' (h x) (h y)) {x y : α} (hxy : Relation.EqvGen r x y) :
    Relation.EqvGen r' (h x) (h y) := by
  induction hxy with
  | rel x y hr => exact H x y hr
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem slabIndex_eq_one {τ t : ℝ} (ht : t ∈ Ioc 0 τ) : slabIndex τ t = 1 := by
  have hτ : 0 < τ := ht.1.trans_le ht.2
  unfold slabIndex
  rw [Nat.ceil_eq_iff one_ne_zero]
  simp only [tsub_self, Nat.cast_zero, Nat.cast_one]
  exact ⟨div_pos ht.1 hτ, (div_le_one hτ).2 ht.2⟩

theorem mem_slabCollisions {ε τ t : ℝ} (ht : t ∈ Ioc 0 τ) (Z : ℝ → V → Phase) (s : ℝ) (a b : V) :
    (s, Finite.equivFin V a, Finite.equivFin V b) ∈ slabCollisions ε τ (onFin Z) t ↔
      s ∈ Ioo 0 t ∧ Finite.equivFin V a < Finite.equivFin V b ∧ Scatters ε Z s a b := by
  simp only [slabCollisions, slabIndex_eq_one ht, Nat.cast_one, sub_self, zero_mul, mem_ofPred_eq, mem_Ioo, and_assoc,
    Scatters]

/-- Collisions are symmetric up to the time `τ`. -/
def IsSymmetric (ε τ : ℝ) (Z : ℝ → V → Phase) : Prop :=
  ∀ s ∈ Ioc 0 τ, ∀ a b, Scatters ε Z s a b → Scatters ε Z s b a

theorem mergedCluster_onFin {ε τ t : ℝ} (ht : t ∈ Ioc 0 τ) {Z : ℝ → V → Phase} (hZ : IsSymmetric ε τ Z) (a b : V) :
    mergedCluster ε τ (onFin Z) t (Finite.equivFin V a) (Finite.equivFin V b) =
      Finite.equivFin V '' merged ε Z t a b := by
  ext k
  obtain ⟨k, rfl⟩ := (Finite.equivFin V).surjective k
  rw [(Finite.equivFin V).injective.mem_set_image]
  constructor
  · intro h
    have h' := eqvGen_map (r' := fun c d => (c = a ∧ d = b) ∨ ∃ s ∈ Ioo 0 t, Scatters ε Z s c d)
      (Finite.equivFin V).symm ?_ h
    · rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
    · intro x y hxy
      obtain ⟨x, rfl⟩ := (Finite.equivFin V).surjective x
      obtain ⟨y, rfl⟩ := (Finite.equivFin V).surjective y
      simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hxy ⊢
      refine .rel _ _ (hxy.imp_right ?_)
      rintro ⟨s, hs⟩
      obtain ⟨hs, -, hsc⟩ := (mem_slabCollisions ht Z s x y).1 hs
      exact ⟨s, hs, hsc⟩
  · refine fun h => eqvGen_map (Finite.equivFin V) (fun x y hxy => ?_) h
    rcases hxy with ⟨rfl, rfl⟩ | ⟨s, hs, hsc⟩
    · exact .rel _ _ (Or.inl ⟨rfl, rfl⟩)
    · rcases lt_trichotomy (Finite.equivFin V x) (Finite.equivFin V y) with hlt | heq | hlt
      · exact .rel _ _ (Or.inr ⟨s, (mem_slabCollisions ht Z s x y).2 ⟨hs, hlt, hsc⟩⟩)
      · exact absurd ((Finite.equivFin V).injective heq) (scatters_ne hsc)
      · exact .symm _ _ (.rel _ _ (Or.inr ⟨s, (mem_slabCollisions ht Z s y x).2
          ⟨hs, hlt, hZ s ⟨hs.1, hs.2.le.trans ht.2⟩ x y hsc⟩⟩))

theorem merged_closed {ε t s : ℝ} {Z : ℝ → V → Phase} {a b c d : V} (hs : s ∈ Ioo 0 t) (hsc : Scatters ε Z s c d)
    (hc : c ∈ merged ε Z t a b) : d ∈ merged ε Z t a b :=
  Relation.EqvGen.trans _ _ _ hc (.rel _ _ (Or.inr ⟨s, hs, hsc⟩))

theorem ncard_collisions {ε τ t : ℝ} (ht : t ∈ Ioc 0 τ) {Z : ℝ → V → Phase} (hZ : IsSymmetric ε τ Z) (a b : V) :
    {e ∈ slabCollisions ε τ (onFin Z) t | e.2.1 ∈ Finite.equivFin V '' merged ε Z t a b}.ncard =
      (pairsIn ε Z t (merged ε Z t a b)).ncard := by
  refine ncard_congr (fun e _ => (e.1, s((Finite.equivFin V).symm e.2.1, (Finite.equivFin V).symm e.2.2))) ?_ ?_ ?_
  · rintro ⟨s, x, y⟩ ⟨he, hm⟩
    obtain ⟨x, rfl⟩ := (Finite.equivFin V).surjective x
    obtain ⟨y, rfl⟩ := (Finite.equivFin V).surjective y
    obtain ⟨hs, -, hsc⟩ := (mem_slabCollisions ht Z s x y).1 he
    rw [(Finite.equivFin V).injective.mem_set_image] at hm
    simp only [Equiv.symm_apply_apply]
    exact ⟨hs, x, y, rfl, hsc, hm⟩
  · rintro ⟨s, x, y⟩ ⟨s', x', y'⟩ ⟨he, -⟩ ⟨he', -⟩ heq
    have hlt : x < y := he.2.2.1
    have hlt' : x' < y' := he'.2.2.1
    simp only [Prod.mk.injEq, Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq] at heq
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := heq
    · rfl
    · exact absurd hlt hlt'.not_gt
  · rintro ⟨s, p⟩ ⟨hs, c, d, hp, hsc, hc⟩
    simp only at hs hp hsc
    subst hp
    have hsI : s ∈ Ioc 0 τ := ⟨hs.1, hs.2.le.trans ht.2⟩
    rcases lt_trichotomy (Finite.equivFin V c) (Finite.equivFin V d) with hlt | heq | hlt
    · exact ⟨(s, Finite.equivFin V c, Finite.equivFin V d),
        ⟨(mem_slabCollisions ht Z s c d).2 ⟨hs, hlt, hsc⟩, mem_image_of_mem _ hc⟩, by simp⟩
    · exact absurd ((Finite.equivFin V).injective heq) (scatters_ne hsc)
    · refine ⟨(s, Finite.equivFin V d, Finite.equivFin V c),
        ⟨(mem_slabCollisions ht Z s d c).2 ⟨hs, hlt, hZ s hsI c d hsc⟩, mem_image_of_mem _ (merged_closed hs hsc hc)⟩, ?_⟩
      simp [Sym2.eq_swap]

/-- The acceptance test in terms of the labels. -/
theorem accepts_iff {Q : Slab} {t : ℝ} (ht : t ∈ Ioc 0 Q.τ) {Z : ℝ → V → Phase} (hZ : IsSymmetric Q.ε Q.τ Z) (a b : V) :
    Q.Accepts Z t a b ↔ (merged Q.ε Z t a b).ncard ≤ Q.Λ ∧
      (pairsIn Q.ε Z t (merged Q.ε Z t a b)).ncard + 2 ≤ Q.Γ + (merged Q.ε Z t a b).ncard := by
  unfold Slab.Accepts slabRule
  rw [mergedCluster_onFin ht hZ, ncard_collisions ht hZ, ncard_image_of_injective _ (Finite.equivFin V).injective]

end Labels

/-! ### Subsystems -/

section Subsystem

variable {A V : Type} [Finite A] [Finite V] {ε τ : ℝ} {f : A → V} {Z : ℝ → V → Phase} {W : ℝ → A → Phase}

omit [Finite A] [Finite V] in
theorem leftVelocity_congr (hZW : ∀ t ∈ Icc 0 τ, ∀ k, Z t (f k) = W t k) {t : ℝ} (ht : t ∈ Ioc 0 τ) (k : A) :
    leftVelocity Z t (f k) = leftVelocity W t k := by
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  rw [hZW s ⟨hs.1.le, hs.2.le.trans ht.2⟩]

theorem meets_restrict (hf : Function.Injective f) (hZW : ∀ t ∈ Icc 0 τ, ∀ k, Z t (f k) = W t k) {t : ℝ}
    (ht : t ∈ Ioc 0 τ) (a b : A) : Meets ε Z t (f a) (f b) ↔ Meets ε W t a b := by
  rw [meets_iff, meets_iff, leftVelocity_congr hZW ht, leftVelocity_congr hZW ht, hZW t ⟨ht.1.le, ht.2⟩,
    hZW t ⟨ht.1.le, ht.2⟩, hf.ne_iff]

theorem scatters_restrict (hf : Function.Injective f) (hZW : ∀ t ∈ Icc 0 τ, ∀ k, Z t (f k) = W t k) {t : ℝ}
    (ht : t ∈ Ioc 0 τ) (a b : A) : Scatters ε Z t (f a) (f b) ↔ Scatters ε W t a b := by
  rw [scatters_iff, scatters_iff, meets_restrict hf hZW ht, leftVelocity_congr hZW ht, hZW t ⟨ht.1.le, ht.2⟩]

/-- No collision joins the range of `f` with its complement. -/
def IsSeparated (ε τ : ℝ) (f : A → V) (Z : ℝ → V → Phase) : Prop :=
  ∀ s ∈ Ioc 0 τ, ∀ x y, Scatters ε Z s x y → (x ∈ range f ↔ y ∈ range f)

theorem isSymmetric_restrict (hf : Function.Injective f) (hZW : ∀ t ∈ Icc 0 τ, ∀ k, Z t (f k) = W t k)
    (hZ : IsSymmetric ε τ Z) : IsSymmetric ε τ W := fun s hs a b h =>
  (scatters_restrict hf hZW hs b a).1 (hZ s hs _ _ ((scatters_restrict hf hZW hs a b).2 h))

theorem merged_restrict (hf : Function.Injective f) (hZW : ∀ t ∈ Icc 0 τ, ∀ k, Z t (f k) = W t k)
    (hsep : IsSeparated ε τ f Z) {t : ℝ} (ht : t ∈ Ioc 0 τ) (a b : A) :
    merged ε Z t (f a) (f b) = f '' merged ε W t a b := by
  have key : ∀ x y, Relation.EqvGen (fun c d => (c = f a ∧ d = f b) ∨ ∃ s ∈ Ioo 0 t, Scatters ε Z s c d) x y →
      (x ∈ range f ↔ y ∈ range f) ∧ ∀ c d, f c = x → f d = y →
        Relation.EqvGen (fun c d => (c = a ∧ d = b) ∨ ∃ s ∈ Ioo 0 t, Scatters ε W s c d) c d := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with ⟨rfl, rfl⟩ | ⟨s, hs, hsc⟩
      · refine ⟨by simp, fun c d hc hd => ?_⟩
        rw [hf hc, hf hd]
        exact .rel _ _ (Or.inl ⟨rfl, rfl⟩)
      · have hsI : s ∈ Ioc 0 τ := ⟨hs.1, hs.2.le.trans ht.2⟩
        refine ⟨hsep s hsI x y hsc, ?_⟩
        rintro c d rfl rfl
        exact .rel _ _ (Or.inr ⟨s, hs, (scatters_restrict hf hZW hsI c d).1 hsc⟩)
    | refl x =>
      refine ⟨Iff.rfl, fun c d hc hd => ?_⟩
      rw [hf (hc.trans hd.symm)]
      exact .refl _
    | symm x y _ ih => exact ⟨ih.1.symm, fun c d hc hd => .symm _ _ (ih.2 d c hd hc)⟩
    | trans x y z _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun c d hc hd => ?_⟩
      obtain ⟨e, he⟩ := ih.1.1 ⟨c, hc⟩
      exact .trans _ _ _ (ih.2 c e hc he) (ih'.2 e d he hd)
  ext k
  constructor
  · intro hk
    obtain ⟨c, rfl⟩ := (key _ _ hk).1.1 ⟨a, rfl⟩
    exact ⟨c, (key _ _ hk).2 a c rfl rfl, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    refine eqvGen_map f (fun x y hxy => .rel _ _ ?_) hc
    rcases hxy with ⟨rfl, rfl⟩ | ⟨s, hs, hsc⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨s, hs, (scatters_restrict hf hZW ⟨hs.1, hs.2.le.trans ht.2⟩ x y).2 hsc⟩

theorem pairsIn_restrict (hf : Function.Injective f) (hZW : ∀ t ∈ Icc 0 τ, ∀ k, Z t (f k) = W t k)
    (hsep : IsSeparated ε τ f Z) {t : ℝ} (ht : t ∈ Ioc 0 τ) (K : Set A) :
    pairsIn ε Z t (f '' K) = Prod.map id (Sym2.map f) '' pairsIn ε W t K := by
  ext ⟨s, p⟩
  constructor
  · rintro ⟨hs, c, d, hp, hsc, c, hc, rfl⟩
    simp only at hs hp hsc
    subst hp
    have hsI : s ∈ Ioc 0 τ := ⟨hs.1, hs.2.le.trans ht.2⟩
    obtain ⟨d, rfl⟩ := (hsep s hsI _ _ hsc).1 ⟨c, rfl⟩
    exact ⟨(s, s(c, d)), ⟨hs, c, d, rfl, (scatters_restrict hf hZW hsI c d).1 hsc, hc⟩, rfl⟩
  · rintro ⟨⟨s', p'⟩, ⟨hs, c, d, hp, hsc, hc⟩, heq⟩
    simp only at hs hp hsc
    subst hp
    simp only [Prod.map_apply, id_eq, Sym2.map_mk, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨hs, f c, f d, rfl, (scatters_restrict hf hZW ⟨hs.1, hs.2.le.trans ht.2⟩ c d).2 hsc, mem_image_of_mem f hc⟩

/-- The acceptance test of a subsystem. -/
theorem accepts_restrict {Q : Slab} (hf : Function.Injective f) (hZW : ∀ t ∈ Icc 0 Q.τ, ∀ k, Z t (f k) = W t k)
    (hZ : IsSymmetric Q.ε Q.τ Z) (hsep : IsSeparated Q.ε Q.τ f Z) {t : ℝ} (ht : t ∈ Ioc 0 Q.τ) (a b : A) :
    Q.Accepts Z t (f a) (f b) ↔ Q.Accepts W t a b := by
  have hinj : Function.Injective (Prod.map id (Sym2.map f) : ℝ × Sym2 A → ℝ × Sym2 V) :=
    Function.injective_id.prodMap (Sym2.map.injective hf)
  rw [accepts_iff ht hZ, accepts_iff ht (isSymmetric_restrict hf hZW hZ), merged_restrict hf hZW hsep ht,
    pairsIn_restrict hf hZW hsep ht, ncard_image_of_injective _ hf, ncard_image_of_injective _ hinj]

end Subsystem

end HardSphereFluctuations.Proofs.Kinetic.SlabIdentityAux
