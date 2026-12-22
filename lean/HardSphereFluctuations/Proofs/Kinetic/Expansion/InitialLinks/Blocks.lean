-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.InitialLinks.Forests

@[expose] public section

/-!
# The product of the initial blocks as a sum over forests

`treeWeight W` is the sum over the spanning trees with the weight `W e` for each edge. The product of these sums over
the classes of a partition is at most the sum over the forests whose components are the classes.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.InitialLinksAux

open scoped BigOperators ENNReal
open Set

variable {V V' : Type}

/-! ### Sums over trees with values in `[0, ∞]` -/

/-- The value of a kernel at an unordered pair of labels. -/
noncomputable def edgeWeight (k : Phase → Phase → ℝ) (z : V → Phase) (e : Sym2 V) : ℝ≥0∞ :=
  ENNReal.ofReal (k (z (Quot.out e).1) (z (Quot.out e).2))

theorem edgeWeight_mk {k : Phase → Phase → ℝ} (hk : ∀ x y, k x y = k y x) (z : V → Phase) (a b : V) :
    edgeWeight k z s(a, b) = ENNReal.ofReal (k (z a) (z b)) := by
  rcases Sym2.eq_iff.1 (mk_out s(a, b)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [edgeWeight, h1, h2]
  · rw [edgeWeight, h1, h2, hk]

theorem edgeWeight_comp {k : Phase → Phase → ℝ} (hk : ∀ x y, k x y = k y x) (z : V → Phase) (f : V' → V) :
    edgeWeight k (fun l => z (f l)) = fun e => edgeWeight k z (Sym2.map f e) := by
  funext e
  induction e with
  | _ a b => rw [Sym2.map_mk, edgeWeight_mk hk, edgeWeight_mk hk]

open Classical in
/-- The sum over the spanning trees with a weight for each edge. -/
noncomputable def treeWeight (W : Sym2 V → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' t : SimpleGraph V, if t.IsTree then ∏ᶠ e ∈ t.edgeSet, W e else 0

theorem ofReal_treeSum [Finite V] {k : Phase → Phase → ℝ} (h0 : ∀ x y, 0 ≤ k x y) (z : V → Phase) :
    ENNReal.ofReal (treeSum k z) = treeWeight (edgeWeight k z) := by
  classical
  cases nonempty_fintype V
  rw [treeSum, treeWeight, finsum_eq_sum_of_fintype, tsum_fintype, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [← finprod_set_coe_eq_finprod_mem, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => h0 _ _]
      rfl
    · exact ENNReal.ofReal_zero
  · intro t _
    split_ifs with h
    · rw [finprod_eq_prod_of_fintype]; exact Finset.prod_nonneg fun _ _ => h0 _ _
    · exact le_rfl

theorem treeSum_nonneg [Finite V] {k : Phase → Phase → ℝ} (h0 : ∀ x y, 0 ≤ k x y) (z : V → Phase) :
    0 ≤ treeSum k z := by
  classical
  refine finsum_nonneg fun t => ?_
  split_ifs with h
  · exact finprod_nonneg fun _ => h0 _ _
  · exact le_rfl

theorem treeSum_mono [Finite V] {k k' : Phase → Phase → ℝ} (h0 : ∀ x y, 0 ≤ k x y) (h : ∀ x y, k x y ≤ k' x y)
    (z : V → Phase) : treeSum k z ≤ treeSum k' z := by
  classical
  cases nonempty_fintype V
  rw [treeSum, treeSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with ht
  · rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
    exact Finset.prod_le_prod₀ (fun _ _ => h0 _ _) fun _ _ => h _ _
  · exact le_rfl

theorem comap_edgeSet (f : V' ≃ V) (t : SimpleGraph V) : Sym2.map f '' (t.comap f).edgeSet = t.edgeSet := by
  ext e
  induction e with
  | _ a b =>
    constructor
    · rintro ⟨e, he, h⟩
      induction e with
      | _ x y => rw [← h]; exact he
    · intro h
      refine ⟨s(f.symm a, f.symm b), ?_, by simp⟩
      simpa using h

theorem treeWeight_comp (f : V' ≃ V) (W : Sym2 V → ℝ≥0∞) : treeWeight (fun e => W (Sym2.map f e)) = treeWeight W := by
  classical
  let E : SimpleGraph V ≃ SimpleGraph V' :=
    { toFun := fun t => t.comap f
      invFun := fun t => t.comap f.symm
      left_inv := fun t => by ext a b; simp
      right_inv := fun t => by ext a b; simp }
  rw [treeWeight, treeWeight, ← E.tsum_eq]
  refine tsum_congr fun t => ?_
  have h1 : (E t).IsTree ↔ t.IsTree := (SimpleGraph.Iso.comap f t).isTree_iff
  have h2 : ∏ᶠ e ∈ (E t).edgeSet, W (Sym2.map f e) = ∏ᶠ e ∈ t.edgeSet, W e := by
    rw [← comap_edgeSet f t]
    exact (finprod_mem_image (Sym2.map.injective f.injective).injOn).symm
  simp only [h1, h2]

theorem one_le_treeWeight [Subsingleton V] [Nonempty V] (W : Sym2 V → ℝ≥0∞) : 1 ≤ treeWeight W := by
  classical
  refine le_trans ?_ (ENNReal.le_tsum (⊥ : SimpleGraph V))
  rw [ite_eq_left SimpleGraph.IsTree.of_subsingleton]
  simp

open Classical in
/-- The product of the sums over trees is at most the sum over forests with the given components. -/
theorem prod_treeWeight_le [Finite V] (P : Setoid V) (W : Sym2 V → ℝ≥0∞) :
    ∏ᶠ q : Quotient P, treeWeight (fun e : Sym2 (ClassOf P q) => W (Sym2.map Subtype.val e)) ≤
      ∑' F : SimpleGraph V, if F.IsAcyclic ∧ F.reachableSetoid = P then ∏ᶠ e ∈ F.edgeSet, W e else 0 := by
  cases nonempty_fintype V
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (gather_injective P) _)
  rw [finprod_eq_prod_of_fintype]
  simp only [treeWeight, tsum_fintype]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases h : ∀ q, (t q).IsTree
  · rw [ite_eq_left ⟨gather_isAcyclic fun q => (h q).isAcyclic, gather_setoid fun q => (h q).connected⟩, gather_prod,
      finprod_eq_prod_of_fintype]
    exact (Finset.prod_congr rfl fun q _ => ite_eq_left (h q)).le
  · obtain ⟨q, hq⟩ := not_forall.1 h
    exact (Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)).trans_le zero_le

/-! ### The bound of the block density -/

theorem finprod_classes [Finite V] {M : Type*} [CommMonoid M] (P : Setoid V) (w : V → M) :
    ∏ᶠ q : Quotient P, ∏ᶠ l : ClassOf P q, w l = ∏ᶠ l, w l := by
  classical
  cases nonempty_fintype V
  simp only [finprod_eq_prod_of_fintype]
  rw [← Fintype.prod_sigma']
  exact Fintype.prod_equiv (Equiv.sigmaFiberEquiv (Quotient.mk P)) _ _ fun _ => rfl

open Classical in
theorem finprod_tied [Finite V] (P : Setoid V) (a : ℝ≥0∞) :
    ∏ᶠ l, (if IsTied P l then a else 1) = a ^ Nat.card {l // IsTied P l} := by
  cases nonempty_fintype V
  rw [finprod_eq_prod_of_fintype, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The bound for one class with at least two labels. -/
theorem onLabels_le [Finite V] {k : Phase → Phase → ℝ} (hk : ∀ x y, k x y = k y x) (h0 : ∀ x y, 0 ≤ k x y)
    {f₀ : Vec3 → Vec3 → ℝ} (hf : ∀ x v, 0 ≤ f₀ x v) {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} {A : ℝ}
    (hc : ∀ y, |c (Nat.card V) y| ≤ A * (∏ j, f₀ (y j).1 (y j).2) * treeSum k y) (z : V → Phase) :
    ENNReal.ofReal |onLabels c z| ≤
      ENNReal.ofReal A * (∏ᶠ l, ENNReal.ofReal (f₀ (z l).1 (z l).2)) * treeWeight (edgeWeight k z) := by
  cases nonempty_fintype V
  refine (ENNReal.ofReal_le_ofReal (hc _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul' (treeSum_nonneg h0 _), ENNReal.ofReal_mul' (Finset.prod_nonneg fun _ _ => hf _ _),
    ofReal_treeSum h0, edgeWeight_comp hk z, treeWeight_comp, ENNReal.ofReal_prod_of_nonneg fun _ _ => hf _ _,
    finprod_eq_prod_of_fintype]
  congr 2
  exact Equiv.prod_comp (Finite.equivFin V).symm fun l => ENNReal.ofReal (f₀ (z l).1 (z l).2)

theorem isAlone_of_subsingleton {P : Setoid V} {q : Quotient P} (h : Subsingleton (ClassOf P q)) (l : ClassOf P q) :
    IsAlone P l.1 := fun j hj =>
  congrArg Subtype.val (h.elim ⟨j, (Quotient.sound hj).symm.trans l.2⟩ l)

theorem isTied_of_not_subsingleton {P : Setoid V} {q : Quotient P} (h : ¬ Subsingleton (ClassOf P q))
    (l : ClassOf P q) : IsTied P l.1 := by
  intro ha
  have hl : ∀ x : ClassOf P q, x = l := fun x => Subtype.ext (ha x.1 (Quotient.exact (l.2.trans x.2.symm)))
  exact h ⟨fun _ _ => (hl _).trans (hl _).symm⟩

theorem card_class_le [Finite V] {P : Setoid V} {q : Quotient P} (h : ¬ Subsingleton (ClassOf P q)) :
    Nat.card (ClassOf P q) ≤ Nat.card {l // IsTied P l} :=
  Nat.card_le_card_of_injective (fun l : ClassOf P q => ⟨l.1, isTied_of_not_subsingleton h l⟩) fun _ _ hxy =>
    Subtype.ext (congrArg (fun p : {l // IsTied P l} => p.1) hxy)

/-- **The block density.** `b` bounds the densities of the labels, `a` is the constant for each tied label. -/
theorem blockDensity_le [Finite V] {k : Phase → Phase → ℝ} (hk : ∀ x y, k x y = k y x) (h0 : ∀ x y, 0 ≤ k x y)
    {f₀ : Vec3 → Vec3 → ℝ} (hf : ∀ x v, 0 ≤ f₀ x v) {g : V → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}
    {P : Setoid V} {b : V → Phase → ℝ≥0∞} {A : ℕ → ℝ} {a : ℝ≥0∞}
    (hc : ∀ h, 2 ≤ h → h ≤ Nat.card {l // IsTied P l} → ENNReal.ofReal (A h) ≤ a ^ h ∧
      ∀ y, |c h y| ≤ A h * (∏ j, f₀ (y j).1 (y j).2) * treeSum k y)
    {z : V → Phase} (halone : ∀ l, IsAlone P l → ENNReal.ofReal |g l (z l)| ≤ b l (z l))
    (htied : ∀ l, IsTied P l → ENNReal.ofReal (f₀ (z l).1 (z l).2) ≤ b l (z l)) :
    ENNReal.ofReal |blockDensity g c P z| ≤ a ^ Nat.card {l // IsTied P l} * (∏ᶠ l, b l (z l)) *
      ∏ᶠ q : Quotient P, treeWeight (fun e : Sym2 (ClassOf P q) => edgeWeight k z (Sym2.map Subtype.val e)) := by
  classical
  cases nonempty_fintype V
  rw [← finprod_tied, ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _), ← finprod_classes P,
    ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _), blockDensity, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ => abs_nonneg _]
  refine Finset.prod_le_prod fun q _ => ?_
  split_ifs with h
  · obtain ⟨l, hl⟩ := Quotient.exists_rep q
    have : Nonempty (ClassOf P q) := ⟨⟨l, hl⟩⟩
    refine le_trans ?_ (le_mul_of_one_le_right' (one_le_treeWeight _))
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Finset.abs_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => abs_nonneg _]
    refine Finset.prod_le_prod fun l _ => ?_
    have hl := isAlone_of_subsingleton h l
    rw [ite_eq_right (show ¬ IsTied P l.1 from not_not_intro hl), one_mul]
    exact halone _ hl
  · have h2 : 2 ≤ Nat.card (ClassOf P q) := Finite.one_lt_card_iff_nontrivial.2 (not_subsingleton_iff_nontrivial.1 h)
    obtain ⟨hA, hb⟩ := hc _ h2 (card_class_le h)
    refine (onLabels_le hk h0 hf hb _).trans ?_
    rw [edgeWeight_comp hk z]
    gcongr
    refine (mul_le_mul_left hA _).trans ?_
    rw [Nat.card_eq_fintype_card, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun l _ => ?_
    have hl := isTied_of_not_subsingleton h l
    rw [ite_eq_left hl]
    gcongr
    exact htied _ hl

end HardSphereFluctuations.Proofs.Kinetic.InitialLinksAux
