-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Resummation.Typed

@[expose] public section

/-!
# The densities of the initial cumulants on finite sets of labels

The value of a symmetric function on a set of labels does not depend on the order of the labels. So the products over the
classes of a partition are compatible with renamings, and labels that are alone in their classes split off as factors.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ResummationAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {V W : Type} [Finite V] [Finite W] {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}

/-! ### Classes under a map of the labels -/

/-- The map of the classes that belongs to a map of the labels. -/
def classMap (κ : W → V) (π : Setoid V) : Quotient (π.comap κ) → Quotient π := Quotient.map κ fun _ _ h => h

omit [Finite V] [Finite W] in
lemma classMap_injective (κ : W → V) (π : Setoid V) : Function.Injective (classMap κ π) := by
  intro q q' h
  induction q using Quotient.inductionOn
  induction q' using Quotient.inductionOn
  exact Quotient.sound (s := π.comap κ) (Quotient.exact (s := π) h)

omit [Finite V] [Finite W] in
/-- If the image of the labels is a union of classes, then the classes are in bijection with their images. -/
lemma exists_classEquiv {κ : W → V} (hκ : Function.Injective κ) {π : Setoid V}
    (hs : ∀ a k, π (κ a) k → k ∈ range κ) (q : Quotient (π.comap κ)) :
    ∃ e : ClassOf (π.comap κ) q ≃ ClassOf π (classMap κ π q), ∀ l, (e l : V) = κ l := by
  refine ⟨Equiv.ofBijective (fun l => ⟨κ l.1, by obtain ⟨l, rfl⟩ := l; rfl⟩) ⟨fun l l' h => ?_, fun k => ?_⟩, fun l => rfl⟩
  · exact Subtype.ext (hκ (congrArg Subtype.val h))
  · obtain ⟨k, hk⟩ := k
    induction q using Quotient.inductionOn with
    | h a =>
      have hak : π (κ a) k := π.symm (Quotient.exact (s := π) hk)
      obtain ⟨b, rfl⟩ := hs a k hak
      exact ⟨⟨b, Quotient.sound (s := π.comap κ) ((π.comap κ).symm hak)⟩, rfl⟩

/-! ### Symmetric functions -/

omit [Finite V] [Finite W] in
lemma cumulant_cast {n n' : ℕ} (h : n = n') (w : Fin n' → Phase) : c n (fun k => w (Fin.cast h k)) = c n' w := by
  subst h
  rfl

/-- The value on a set of labels does not depend on their names. -/
lemma onLabels_equiv (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (e : W ≃ V) (z : V → Phase) :
    onLabels c (fun l => z (e l)) = onLabels c z := by
  have h : Nat.card W = Nat.card V := Nat.card_congr e
  unfold onLabels
  rw [← hc _ (((finCongr h).symm.trans (Finite.equivFin W).symm).trans (e.trans (Finite.equivFin V)))
    fun k => z ((Finite.equivFin V).symm k), ← cumulant_cast (c := c) h]
  congr 1
  funext k
  simp

lemma measurable_onLabels (hc : ∀ h, Measurable (c h)) : Measurable fun z : V → Phase => onLabels c z :=
  (hc _).comp (by fun_prop)

/-- The value on one label. -/
lemma onLabels_single (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) [Subsingleton W] (l : W)
    (z : W → Phase) : onLabels c z = onLabels c fun _ : Unit => z l := by
  have : Unique W := ⟨⟨l⟩, fun k => Subsingleton.elim _ _⟩
  rw [← onLabels_equiv hc (Equiv.ofUnique W Unit) fun _ => z l]
  congr 1
  funext k
  rw [Subsingleton.elim k l]

/-- The sum over the partitions of the products over the classes. -/
noncomputable def partitionSum (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (z : V → Phase) : ℝ :=
  ∑ᶠ π : Setoid V, ∏ᶠ q : Quotient π, onLabels c fun l : ClassOf π q => z l

lemma partitionSum_equiv (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (e : W ≃ V) (z : V → Phase) :
    partitionSum c (fun l => z (e l)) = partitionSum c z := by
  unfold partitionSum
  refine (finsum_eq_of_bijective (fun π : Setoid V => π.comap e) ⟨fun π π' h => ?_, fun π => ⟨π.comap e.symm, ?_⟩⟩
    fun π => ?_).symm
  · refine Setoid.ext fun a b => ?_
    have := Setoid.ext_iff.1 h (e.symm a) (e.symm b)
    simpa [Setoid.comap_rel] using this
  · refine Setoid.ext fun a b => ?_
    simp [Setoid.comap_rel]
  · refine (finprod_eq_of_bijective (classMap e π) ⟨classMap_injective _ _, fun q => ?_⟩ fun q => ?_).symm
    · induction q using Quotient.inductionOn with
      | h a => exact ⟨Quotient.mk _ (e.symm a), congrArg (Quotient.mk π) (e.apply_symm_apply a)⟩
    · obtain ⟨e', he'⟩ := exists_classEquiv e.injective (π := π) (fun a k _ => e.surjective k) q
      rw [← onLabels_equiv hc e']
      simp only [he']

/-- One label has one partition. -/
lemma partitionSum_unit (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (z : Unit → Phase) :
    partitionSum c z = onLabels c z := by
  have hs : ∀ π : Setoid Unit, π = ⊥ := fun π => Setoid.ext fun a b => ⟨fun _ => rfl, fun _ => π.refl' _⟩
  have hq : ∀ q : Quotient (⊥ : Setoid Unit), q = Quotient.mk _ () := fun q => by
    induction q using Quotient.inductionOn
    rfl
  unfold partitionSum
  rw [finsum_eq_single _ (⊥ : Setoid Unit) fun π h => absurd (hs π) h,
    finprod_eq_single _ (Quotient.mk _ ()) fun q h => absurd (hq q) h, onLabels_single hc ⟨(), rfl⟩]

/-! ### Products over the classes -/

lemma measurable_blockDensity {g : V → Phase → ℝ} (hg : ∀ l, Measurable (g l)) (hc : ∀ h, Measurable (c h))
    (π : Setoid V) : Measurable (blockDensity g c π) := by
  refine measurable_finprod' fun q => ?_
  split_ifs
  · exact measurable_finprod' fun l => (hg l).comp (measurable_pi_apply _)
  · have h : Measurable fun (z : V → Phase) (l : ClassOf π q) => z l := by fun_prop
    exact (measurable_onLabels hc).comp h

/-- Labels that are alone in their classes split off as factors. -/
lemma blockDensity_split (hc : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) (g : Phase → ℝ) {π : Setoid V}
    {I : Set V} (hI : ∀ l ∈ I, IsAlone π l) (z : V → Phase) :
    blockDensity (fun _ => g) c π z = (∏ᶠ l : I, g (z l)) *
      blockDensity (fun _ => g) c (π.comap Subtype.val) (fun l : {l // l ∉ I} => z l) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (Quotient (π.comap (Subtype.val : {l // l ∉ I} → V)))
  have hsat : ∀ (a : {l // l ∉ I}) (k : V), π a k → k ∈ range (Subtype.val : {l // l ∉ I} → V) := fun a k h => by
    refine ⟨⟨k, fun hk => a.2 ?_⟩, rfl⟩
    rwa [hI k hk _ (π.symm h)]
  have hbij : Function.Bijective (Sum.elim (fun l : I => Quotient.mk π (l : V))
      (classMap (Subtype.val : {l // l ∉ I} → V) π)) := by
    refine ⟨fun x y h => ?_, fun q => ?_⟩
    · rcases x with x | x <;> rcases y with y | y
      · exact congrArg Sum.inl (Subtype.ext (hI _ x.2 _ (Quotient.exact h)).symm)
      · induction y using Quotient.inductionOn with
        | h y => exact absurd (hI _ x.2 _ (Quotient.exact h) ▸ x.2 : (y : V) ∈ I) y.2
      · induction x using Quotient.inductionOn with
        | h x => exact absurd (hI _ y.2 _ (π.symm (Quotient.exact h)) ▸ y.2 : (x : V) ∈ I) x.2
      · exact congrArg Sum.inr (classMap_injective _ _ h)
    · induction q using Quotient.inductionOn with
      | h a =>
        by_cases ha : a ∈ I
        · exact ⟨.inl ⟨a, ha⟩, rfl⟩
        · exact ⟨.inr (Quotient.mk _ ⟨a, ha⟩), rfl⟩
  unfold blockDensity
  rw [← finprod_comp _ hbij, finprod_eq_prod_of_fintype, Fintype.prod_sum_type, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype]
  congr 1
  · refine Finset.prod_congr rfl fun l _ => ?_
    have hsub : Subsingleton (ClassOf π (Quotient.mk π (l : V))) := ⟨fun k k' => Subtype.ext
      ((hI l l.2 k (π.symm (Quotient.exact k.2))).trans (hI l l.2 k' (π.symm (Quotient.exact k'.2))).symm)⟩
    simp only [Sum.elim_inl]
    exact (ite_eq_left hsub).trans (finprod_eq_single _ (⟨l, rfl⟩ : ClassOf π (Quotient.mk π (l : V)))
      fun k hk => absurd (Subsingleton.elim _ _) hk)
  · refine Finset.prod_congr rfl fun q _ => ?_
    simp only [Sum.elim_inr]
    obtain ⟨e, he⟩ := exists_classEquiv Subtype.val_injective hsat q
    have hsub : Subsingleton (ClassOf (π.comap (Subtype.val : {l // l ∉ I} → V)) q) ↔
      Subsingleton (ClassOf π (classMap (Subtype.val : {l // l ∉ I} → V) π q)) := e.subsingleton_congr
    simp only [hsub]
    refine if_congr Iff.rfl ?_ ?_
    · rw [← finprod_comp_equiv e]
      simp only [he]
    · rw [← onLabels_equiv hc e]
      simp only [he]

end HardSphereFluctuations.Proofs.Kinetic.ResummationAux
