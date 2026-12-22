-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.CumulantInversion.Charges
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.CumulantInversion.Lattice

@[expose] public section

/-!
# The sum over partitions of products of charges

For a family `Y` of charges that does not depend on the names of the labels, `expCharge Y n` is the sum over the partitions
of `n` labels of the products of `Y` over the classes. It is symmetric (`expCharge_perm`), and the signed sum over the
partitions into blocks of its products over the blocks is `Y` (`sum_blockCharge_eq`).
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantInversionAux

open scoped BigOperators ENNReal
open MeasureTheory

attribute [local instance] finite_setoid
attribute [local instance 10] Fintype.ofFinite
attribute [local instance 10] Classical.propDecidable

variable {R : Type} [MeasurableSpace R] {r n : ℕ}

/-- The product over all elements does not depend on the way they are listed. -/
theorem prod_univ_eq {ι : Type} (i₁ i₂ : Fintype ι) (f : ι → ℝ) :
    ∏ i ∈ @Finset.univ ι i₁, f i = ∏ i ∈ @Finset.univ ι i₂, f i :=
  Finset.prod_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) fun _ _ => rfl

/-! ### Products over the classes -/

section Glue

variable {V : Type} [Finite V] (s : Setoid V) (ν : ∀ q : Quotient s, Charge (ClassOf s q → R))

/-- One function of all labels from its restrictions to the classes. -/
def glueClasses (x : ∀ q : Quotient s, ClassOf s q → R) (l : V) : R := x (Quotient.mk s l) ⟨l, rfl⟩

omit [Finite V] in
theorem measurable_glueClasses : Measurable (glueClasses (R := R) s) :=
  measurable_pi_iff.2 fun l => (measurable_pi_apply _).comp (measurable_pi_apply (Quotient.mk s l))

instance glue_isFinite [∀ q, IsFiniteMeasure (ν q)] : IsFiniteMeasure (Charge.glue s ν) := by
  unfold Charge.glue; infer_instance

theorem pair_glue {φ : (V → R) → ℝ} (hφ : Measurable φ) :
    let _ := Fintype.ofFinite (Quotient s)
    (Charge.glue s ν).pair φ = (prodCharge ν).pair fun x => φ (glueClasses s x) := by
  let _ := Fintype.ofFinite (Quotient s)
  have hg : Measurable fun p : (∀ q : Quotient s, ClassOf s q → R) × ℤˣ => (glueClasses s p.1, p.2) :=
    ((measurable_glueClasses s).comp measurable_fst).prodMk measurable_snd
  have h : Charge.glue s ν = image (glueClasses s) (prodCharge ν) := by
    unfold image prodCharge
    rw [Measure.map_map hg measurable_prodCharge_map]
    rfl
  rw [h, pair_image (measurable_glueClasses s) _ hφ]

/-- A product over the classes against a product of functions of one variable. -/
theorem pair_glue_prod [Fintype V] [Fintype (Quotient s)] [∀ q, Fintype (ClassOf s q)] [∀ q, IsFiniteMeasure (ν q)]
    {u : V → R → ℝ} (hu : ∀ l, Measurable (u l)) :
    (Charge.glue s ν).pair (fun x => ∏ l, u l (x l)) = ∏ q, (ν q).pair fun x => ∏ l : ClassOf s q, u l (x l) := by
  have hm : Measurable fun x : V → R => ∏ l, u l (x l) :=
    Finset.measurable_prod _ fun l _ => (hu l).comp (measurable_pi_apply l)
  have hm' : ∀ q, Measurable fun x : ClassOf s q → R => ∏ l : ClassOf s q, u l (x l) := fun q =>
    Finset.measurable_prod _ fun l _ => (hu l).comp (measurable_pi_apply l)
  have h : ∀ x : ∀ q : Quotient s, ClassOf s q → R, ∏ l, u l (glueClasses s x l) =
      ∏ q, ∏ l : ClassOf s q, u l (x q l) := fun x => by
    rw [← Fintype.prod_fiberwise (Quotient.mk s)]
    refine Finset.prod_congr rfl fun q _ => ?_
    refine (prod_univ_eq _ _ _).trans (Finset.prod_congr rfl fun l _ => ?_)
    obtain ⟨l, rfl⟩ := l
    rfl
  have h1 := pair_glue s ν hm
  have h2 := @pair_prodCharge_prod _ (Fintype.ofFinite (Quotient s)) _ _ ν _ _ hm'
  rw [h1]
  simp only [h]
  convert h2

end Glue

/-! ### Families of charges -/

/-- A family of finite charges that does not depend on the names of the labels. -/
structure IsLabelFree (Y : ∀ (V : Type) [Finite V], Charge (V → R)) : Prop where
  finite : ∀ (V : Type) [Finite V], IsFiniteMeasure (Y V)
  relabel : ∀ (V V' : Type) [Finite V] [Finite V'] (e : V' ≃ V), Y V' = Charge.relabel e.symm (Y V)

variable (Y : ∀ (V : Type) [Finite V], Charge (V → R))

/-- The value of `Y` on the labels `B` for a product of functions of one variable. -/
noncomputable def blockValue (u : Fin r → R → ℝ) (B : Set (Fin r)) : ℝ := (Y B).pair fun x => ∏ l : B, u l (x l)

variable {Y}

theorem pair_eq_blockValue (hY : IsLabelFree Y) {u : Fin r → R → ℝ} (hu : ∀ i, Measurable (u i)) {V : Type} [Fintype V]
    {j : V → Fin r} (hj : Function.Injective j) {B : Set (Fin r)} (hB : Set.range j = B) :
    (Y V).pair (fun x => ∏ l, u (j l) (x l)) = blockValue Y u B := by
  subst hB
  let e : V ≃ Set.range j := Equiv.ofInjective j hj
  have hm : Measurable fun x : V → R => ∏ l, u (j l) (x l) :=
    Finset.measurable_prod _ fun l _ => (hu (j l)).comp (measurable_pi_apply l)
  have hc : Measurable fun x : Set.range j → R => x ∘ e := measurable_pi_iff.2 fun l => measurable_pi_apply (e l)
  have h : Y V = image (fun x : Set.range j → R => x ∘ e) (Y (Set.range j)) := hY.relabel _ _ e
  rw [h, pair_image hc _ hm, blockValue]
  congr 1
  funext x
  exact (e.prod_comp fun b : Set.range j => u b (x b)).trans (prod_univ_eq _ _ _)

variable (Y)

/-- The sum over the partitions of `n` labels of the products of `Y` over the classes. -/
noncomputable def expCharge (n : ℕ) : Charge (Fin n → R) :=
  ∑ s : Setoid (Fin n), Charge.glue s fun q => Y (ClassOf s q)

variable {Y}

theorem expCharge_isFinite (hY : IsLabelFree Y) (n : ℕ) : IsFiniteMeasure (expCharge Y n) := by
  have := hY.finite
  unfold expCharge
  infer_instance

theorem pair_expCharge (hY : IsLabelFree Y) {M : ℝ} {φ : (Fin n → R) → ℝ} (hφ : IsB M φ) :
    (expCharge Y n).pair φ = ∑ᶠ s : Setoid (Fin n), (Charge.glue s fun q => Y (ClassOf s q)).pair φ := by
  have := hY.finite
  rw [finsum_eq_sum_of_fintype]
  exact pair_sum _ _ hφ

theorem isB_prod {u : Fin n → R → ℝ} (hu : ∀ i, CumulantsAux.IsBM (u i)) :
    ∃ M, IsB M fun q : Fin n → R => ∏ i, u i (q i) := by
  obtain ⟨M, hM⟩ := CumulantsAux.exists_bound_prod hu
  exact ⟨M, CumulantsAux.measurable_prod hu, hM⟩

theorem pair_expCharge_prod (hY : IsLabelFree Y) {u : Fin r → R → ℝ} (hu : ∀ i, CumulantsAux.IsBM (u i)) {j : Fin n → Fin r}
    (hj : Function.Injective j) :
    (expCharge Y n).pair (fun x => ∏ k, u (j k) (x k)) = blockExp (blockValue Y u) j := by
  have := hY.finite
  obtain ⟨M, hM⟩ := isB_prod fun k => hu (j k)
  rw [expCharge, pair_sum _ _ hM, blockExp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pair_glue_prod s _ fun k => (hu (j k)).1]
  refine (prod_univ_eq _ _ _).trans (Finset.prod_congr rfl fun q _ => ?_)
  refine pair_eq_blockValue hY (fun i => (hu i).1) (j := fun l : ClassOf s q => j l) (hj.comp Subtype.val_injective) ?_
  ext a
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l, l.2, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨l, hl⟩, rfl⟩

/-- The sum over partitions is symmetric. -/
theorem expCharge_perm (hY : IsLabelFree Y) (e : Fin n ≃ Fin n) {M : ℝ} {φ : (Fin n → R) → ℝ} (hφ : IsB M φ) :
    (expCharge Y n).pair (fun x => φ fun k => x (e k)) = (expCharge Y n).pair φ := by
  have := expCharge_isFinite hY n
  have hc : Measurable fun x : Fin n → R => fun k => x (e k) := measurable_pi_iff.2 fun k => measurable_pi_apply (e k)
  have h := sum_pair_eq_of_prod (J := Unit) (fun _ => 1) (fun _ => image (fun x k => x (e k)) (expCharge Y n)) (expCharge Y n)
    (fun u hu => ?_) hφ
  · rw [Fintype.sum_unique, one_mul, pair_image hc _ hφ.meas] at h
    exact h
  · rw [Fintype.sum_unique, one_mul, pair_image hc _ (CumulantsAux.measurable_prod hu)]
    have h1 : ∀ x : Fin n → R, ∏ i, u i (x (e i)) = ∏ k, u (e.symm k) (x k) := fun x => by
      have h2 := e.prod_comp fun k => u (e.symm k) (x k)
      simp only [Equiv.symm_apply_apply] at h2
      exact h2
    refine (congrArg (Charge.pair _) (funext h1)).trans ?_
    rw [pair_expCharge_prod hY hu e.symm.injective, pair_expCharge_prod hY hu (j := fun k => k) fun _ _ h => h]
    exact blockExp_congr (blockValue Y u) e.symm fun k => k

/-! ### Products over the blocks of a partition -/

section Blocks

variable (P : Finpartition (Finset.univ : Finset (Fin r)))

variable (Y) in
/-- The product over the blocks of `P` of the sums over partitions. -/
noncomputable def blockCharge : Charge (Fin r → R) :=
  image (CumulantsAux.glue P) (prodCharge fun D : {D // D ∈ P.parts} => expCharge Y D.1.card)

theorem blockCharge_isFinite (hY : IsLabelFree Y) : IsFiniteMeasure (blockCharge Y P) := by
  have := expCharge_isFinite hY
  unfold blockCharge
  infer_instance

theorem pair_blockCharge_prod (hY : IsLabelFree Y) {u : Fin r → R → ℝ} (hu : ∀ i, CumulantsAux.IsBM (u i)) :
    (blockCharge Y P).pair (fun q => ∏ i, u i (q i)) =
      ∏ D ∈ P.parts, blockExp (blockValue Y u) fun k => D.orderEmbOfFin rfl k := by
  have := expCharge_isFinite hY
  rw [blockCharge, pair_image (CumulantsAux.measurable_glue P) _ (CumulantsAux.measurable_prod hu)]
  have h : ∀ y : ∀ D : {D // D ∈ P.parts}, Fin D.1.card → R,
      ∏ i, u i (CumulantsAux.glue P y i) = ∏ D : {D // D ∈ P.parts}, ∏ k, u (D.1.orderEmbOfFin rfl k) (y D k) := by
    intro y
    rw [← (CumulantsAux.bijective_blockLabel P).prod_comp fun i => u i (CumulantsAux.glue P y i), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun D _ => Finset.prod_congr rfl fun k _ => ?_
    rw [CumulantsAux.glue_apply]
  simp only [h]
  rw [pair_prodCharge_prod _ fun D : {D // D ∈ P.parts} =>
    CumulantsAux.measurable_prod fun k => hu (D.1.orderEmbOfFin rfl k)]
  rw [← Finset.prod_coe_sort P.parts]
  exact Finset.prod_congr rfl fun D _ => pair_expCharge_prod hY hu (D.1.orderEmbOfFin rfl).injective

/-- **The signed sum of the products over blocks is `Y`.** -/
theorem sum_blockCharge_eq (hr : 1 ≤ r) (hY : IsLabelFree Y) {M : ℝ} {φ : (Fin r → R) → ℝ} (hφ : IsB M φ) :
    ∑ P : Finpartition (Finset.univ : Finset (Fin r)), (mob P.parts.card : ℝ) * (blockCharge Y P).pair φ =
      (Y (Fin r)).pair φ := by
  have := hY.finite
  have := fun P : Finpartition (Finset.univ : Finset (Fin r)) => blockCharge_isFinite P hY
  refine sum_pair_eq_of_prod (fun P : Finpartition (Finset.univ : Finset (Fin r)) => (mob P.parts.card : ℝ))
    (blockCharge Y) (Y (Fin r)) (fun u hu => ?_) hφ
  simp only [pair_blockCharge_prod _ hY hu]
  rw [sum_blocks_blockExp hr]
  exact (pair_eq_blockValue hY (fun i => (hu i).1) (j := fun k => k) (fun _ _ h => h) Set.range_id).symm

end Blocks

end HardSphereFluctuations.Proofs.Kinetic.CumulantInversionAux
