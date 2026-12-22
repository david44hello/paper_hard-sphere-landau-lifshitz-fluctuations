-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Dependent.Density

@[expose] public section

/-!
# Multiplicative families of charges

A family without independent labels is multiplicative if it is finite, regular, equivariant, a product over disjoint
unions, and the unit for no label. The family at time zero is multiplicative, and the product with independent labels
keeps this property.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.DependentAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {m : ℕ}

/-- The properties of the dependent part at one interface. -/
structure IsGoodPart (ν : Family m) : Prop where
  finite : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V), IsFiniteMeasure (ν V mk π)
  regular : ∀ (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V),
    (ν V mk π).map (fun p l => (p.1 l).1) ≪ phaseVolume V
  relabel : ∀ (V V' : Type) [Finite V] [Finite V'] (e : V' ≃ V) (mk : V → Bool) (π : Setoid V),
    ν V' (fun k => mk (e k)) (π.comap e) = Charge.relabel e.symm (ν V mk π)
  join : ∀ (V₁ V₂ : Type) [Finite V₁] [Finite V₂] (mk₁ : V₁ → Bool) (mk₂ : V₂ → Bool) (π₁ : Setoid V₁)
    (π₂ : Setoid V₂), ν (V₁ ⊕ V₂) (Sum.elim mk₁ mk₂) (sumSetoid π₁ π₂) = (ν V₁ mk₁ π₁).join (ν V₂ mk₂ π₂)
  unit : ∀ (V : Type) [Finite V] [IsEmpty V] (mk : V → Bool) (π : Setoid V), ν V mk π = unit V

/-! ### Labels that are alone -/

section Alone

variable {V V' V₁ V₂ : Type}

theorem isAlone_comap (e : V' ≃ V) (π : Setoid V) (k : V') : IsAlone (π.comap e) k ↔ IsAlone π (e k) := by
  refine ⟨fun h l hl => ?_, fun h l hl => e.injective (h (e l) hl)⟩
  have h2 : (π.comap e) k (e.symm l) := by
    rw [Setoid.comap_rel, e.apply_symm_apply]
    exact hl
  rw [← h _ h2, e.apply_symm_apply]

theorem isAlone_inl (π₁ : Setoid V₁) (π₂ : Setoid V₂) (l : V₁) :
    IsAlone (sumSetoid π₁ π₂) (.inl l) ↔ IsAlone π₁ l := by
  refine ⟨fun h k hk => Sum.inl_injective (h (.inl k) (.inl hk)), fun h k hk => ?_⟩
  cases hk with
  | inl hk => exact congrArg Sum.inl (h _ hk)

theorem isAlone_inr (π₁ : Setoid V₁) (π₂ : Setoid V₂) (l : V₂) :
    IsAlone (sumSetoid π₁ π₂) (.inr l) ↔ IsAlone π₂ l := by
  refine ⟨fun h k hk => Sum.inr_injective (h (.inr k) (.inr hk)), fun h k hk => ?_⟩
  cases hk with
  | inr hk => exact congrArg Sum.inr (h _ hk)

theorem exists_alone_comap (e : V' ≃ V) (mk : V → Bool) (π : Setoid V) :
    (∃ k, mk (e k) = false ∧ IsAlone (π.comap e) k) ↔ ∃ l, mk l = false ∧ IsAlone π l := by
  simp only [isAlone_comap]
  exact (e.surjective.exists (p := fun l => mk l = false ∧ IsAlone π l)).symm

theorem exists_alone_sum (mk₁ : V₁ → Bool) (mk₂ : V₂ → Bool) (π₁ : Setoid V₁) (π₂ : Setoid V₂) :
    (∃ l, Sum.elim mk₁ mk₂ l = false ∧ IsAlone (sumSetoid π₁ π₂) l) ↔
      (∃ l, mk₁ l = false ∧ IsAlone π₁ l) ∨ ∃ l, mk₂ l = false ∧ IsAlone π₂ l := by
  simp only [Sum.exists, Sum.elim_inl, Sum.elim_inr, isAlone_inl, isAlone_inr]

end Alone

/-! ### The family at time zero -/

section Initial

/-- The marked labels at time zero. -/
noncomputable def start {V : Type} (mk : V → Bool) (z : V → Phase) : V → Marked m :=
  dropRecords mk fun l => (z l, firstRecord (z l))

theorem measurable_firstRecord : Measurable (firstRecord : Phase → Rec m) := by
  have h : Measurable fun v : Vec3 => norm3 v := by
    unfold norm3 normSq3 dot3
    fun_prop
  exact (measurable_pi_iff.2 fun _ => measurable_id).prodMk ((h.comp measurable_snd).prodMk measurable_const)

theorem measurable_start {V : Type} (mk : V → Bool) : Measurable (start (m := m) mk) := by
  refine measurable_pi_iff.2 fun l => ?_
  have h := measurable_pi_apply (X := fun _ : V => Phase) l
  unfold start dropRecords
  by_cases hl : mk l = true
  · simp only [hl, ite_true]
    exact h.prodMk (measurable_firstRecord.comp h)
  · simp only [hl]
    exact h.prodMk measurable_const

theorem start_fst {V : Type} (mk : V → Bool) (z : V → Phase) (l : V) : (start (m := m) mk z l).1 = z l := by
  unfold start dropRecords
  split_ifs <;> rfl

variable {g : Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}

open Classical in
theorem initialCharge_eq (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) :
    initialCharge (m := m) g c V mk π =
      if ∃ l, mk l = false ∧ IsAlone π l then 0 else dense (blockDensity (fun _ => g) c π) (start mk) := rfl

theorem initialCharge_good (hg : Integrable g) (hgm : Measurable g) (hc : ∀ h, Integrable (c h))
    (hcm : ∀ h, Measurable (c h)) (hs : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z) :
    IsGoodPart (m := m) (initialCharge g c) where
  finite V _ mk π := by
    rw [initialCharge_eq]
    split_ifs
    · infer_instance
    · exact dense_finite (integrable_blockDensity hg hc π)
  regular V _ mk π := by
    rw [initialCharge_eq]
    split_ifs
    · rw [Measure.map_zero]
      exact Measure.AbsolutelyContinuous.zero _
    · exact dense_regular (measurable_blockDensity hgm hcm π) (measurable_start mk) (start_fst mk)
  relabel V V' _ _ e mk π := by
    rw [initialCharge_eq, initialCharge_eq, exists_alone_comap]
    split_ifs
    · rw [relabel_zero]
    · exact dense_relabel e (measurable_blockDensity hgm hcm π) (measurable_start mk)
        (measurable_blockDensity hgm hcm _) (measurable_start _) (blockDensity_comap hs e π) fun _ _ => rfl
  join V₁ V₂ _ _ mk₁ mk₂ π₁ π₂ := by
    rw [initialCharge_eq, initialCharge_eq, initialCharge_eq, exists_alone_sum]
    by_cases h₁ : ∃ l, mk₁ l = false ∧ IsAlone π₁ l
    · rw [ite_eq_left (Or.inl h₁), ite_eq_left h₁, zero_join]
    by_cases h₂ : ∃ l, mk₂ l = false ∧ IsAlone π₂ l
    · rw [ite_eq_left (Or.inr h₂), ite_eq_left h₂, join_zero]
    rw [ite_eq_right (not_or.2 ⟨h₁, h₂⟩), ite_eq_right h₁, ite_eq_right h₂]
    refine dense_join (integrable_blockDensity hg hc π₁) (integrable_blockDensity hg hc π₂)
      (measurable_blockDensity hgm hcm π₁) (measurable_blockDensity hgm hcm π₂) (measurable_blockDensity hgm hcm _)
      (measurable_start _) (measurable_start _) (measurable_start _) (blockDensity_sum hs π₁ π₂) fun z₁ z₂ => ?_
    funext l
    cases l <;> rfl
  unit V _ _ mk π := by
    rw [initialCharge_eq, ite_eq_right fun ⟨l, _⟩ => isEmptyElim l]
    refine dense_of_isEmpty (measurable_blockDensity hgm hcm π) (measurable_start mk) fun z => ?_
    have : IsEmpty (Quotient π) := ⟨fun q => q.inductionOn fun l => isEmptyElim l⟩
    exact finprod_of_isEmpty _

end Initial

/-! ### Independent labels -/

section Independent

/-- The product of the independent labels, which carry no record. -/
noncomputable def indep (g : Phase → ℝ) (I : Type) [Finite I] : Charge (I → Marked m) :=
  dense (fun z => ∏ᶠ l, g (z l)) fun z l => (z l, 0)

variable {g : Phase → ℝ} {V V' I I' I₁ I₂ : Type} [Finite V] [Finite V'] [Finite I] [Finite I'] [Finite I₁] [Finite I₂]

theorem measurable_bare (I : Type) : Measurable fun (z : I → Phase) l => ((z l, 0) : Marked m) :=
  measurable_pi_iff.2 fun l => (measurable_pi_apply l).prodMk measurable_const

theorem indep_finite (hg : Integrable g) : IsFiniteMeasure (indep (m := m) g I) := dense_finite (integrable_labels hg I)

theorem indep_regular (hgm : Measurable g) : (indep (m := m) g I).map (fun p l => (p.1 l).1) ≪ phaseVolume I :=
  dense_regular (measurable_labels hgm I) (measurable_bare I) fun _ _ => rfl

theorem indep_relabel (hgm : Measurable g) (e : I' ≃ I) : indep (m := m) g I' = Charge.relabel e.symm (indep g I) :=
  dense_relabel e (measurable_labels hgm I) (measurable_bare I) (measurable_labels hgm I') (measurable_bare I')
    (fun z => finprod_comp_equiv e (f := fun l => g (z l))) fun _ _ => rfl

theorem indep_join (hg : Integrable g) (hgm : Measurable g) :
    indep (m := m) g (I₁ ⊕ I₂) = (indep g I₁).join (indep g I₂) := by
  refine dense_join (integrable_labels hg I₁) (integrable_labels hg I₂) (measurable_labels hgm I₁)
    (measurable_labels hgm I₂) (measurable_labels hgm _) (measurable_bare I₁) (measurable_bare I₂) (measurable_bare _)
    (fun z₁ z₂ => ?_) fun z₁ z₂ => ?_
  · let _ := Fintype.ofFinite I₁
    let _ := Fintype.ofFinite I₂
    simp only [finprod_eq_prod_of_fintype, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  · funext l
    cases l <;> rfl

theorem indep_unit (hgm : Measurable g) [IsEmpty I] : indep (m := m) g I = unit I :=
  dense_of_isEmpty (measurable_labels hgm I) (measurable_bare I) fun _ => finprod_of_isEmpty _

/-- The labels in `I` are alone and carry no flag. -/
def IsBare (mk : V → Bool) (π : Setoid V) (I : Set V) : Prop := ∀ l ∈ I, mk l = false ∧ IsAlone π l

open Classical in
theorem typedCharge_eq (hgm : Measurable g) {ν : Family m} (hν : IsGoodPart ν) (mk : V → Bool) (π : Setoid V)
    (I : Set V) : typedCharge g ν V mk π I = if IsBare mk π I then
      Charge.relabel (Equiv.sumCompl (· ∈ I))
        ((indep g {l // l ∈ I}).join (ν {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val))) else 0 := by
  have := hν.finite {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)
  unfold typedCharge
  refine if_congr Iff.rfl ?_ rfl
  have hd := measurable_denseMap (m := m) (measurable_labels hgm {l // l ∈ I}) (measurable_bare {l // l ∈ I})
  have h1 := Measure.map_prod_map ((phaseVolume {l // l ∈ I}).withDensity fun z => ENNReal.ofReal |∏ᶠ l, g (z l)|)
    (ν {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)) hd measurable_id
  rw [Measure.map_id] at h1
  rw [indep, dense, Charge.join, Charge.relabel, h1, Measure.map_map measurable_joinMap (hd.prodMap measurable_id),
    Measure.map_map (measurable_relabelMap _) (measurable_joinMap.comp (hd.prodMap measurable_id))]
  congr 1
  funext p
  refine Prod.ext (funext fun l => ?_) rfl
  by_cases hl : l ∈ I
  · simp [hl, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ I)) hl]
  · simp [hl, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ I)) hl]

omit [Finite V] [Finite V'] in
theorem isBare_comap (e : V' ≃ V) (mk : V → Bool) (π : Setoid V) (I : Set V) :
    IsBare (fun k => mk (e k)) (π.comap e) (e ⁻¹' I) ↔ IsBare mk π I := by
  unfold IsBare
  simp only [isAlone_comap, mem_preimage]
  exact (e.surjective.forall (p := fun l => l ∈ I → mk l = false ∧ IsAlone π l)).symm

theorem isBare_sum {V₁ V₂ : Type} (mk₁ : V₁ → Bool) (mk₂ : V₂ → Bool) (π₁ : Setoid V₁) (π₂ : Setoid V₂) (I₁ : Set V₁)
    (I₂ : Set V₂) : IsBare (Sum.elim mk₁ mk₂) (sumSetoid π₁ π₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂) ↔
      IsBare mk₁ π₁ I₁ ∧ IsBare mk₂ π₂ I₂ := by
  unfold IsBare
  simp [Sum.forall, isAlone_inl, isAlone_inr]

/-- The labels of a disjoint union that lie in the union of two sets. -/
def sumMem {V₁ V₂ : Type} (I₁ : Set V₁) (I₂ : Set V₂) :
    {l : V₁ ⊕ V₂ // l ∈ Sum.inl '' I₁ ∪ Sum.inr '' I₂} ≃ {l // l ∈ I₁} ⊕ {l // l ∈ I₂} where
  toFun l := match l with
    | ⟨.inl l, h⟩ => .inl ⟨l, by simpa using h⟩
    | ⟨.inr l, h⟩ => .inr ⟨l, by simpa using h⟩
  invFun := Sum.elim (fun l => ⟨.inl l.1, by simp [l.2]⟩) fun l => ⟨.inr l.1, by simp [l.2]⟩
  left_inv l := by rcases l with ⟨l | l, h⟩ <;> rfl
  right_inv l := by rcases l with l | l <;> rfl

/-- The labels of a disjoint union outside the union of two sets. -/
def sumNotMem {V₁ V₂ : Type} (I₁ : Set V₁) (I₂ : Set V₂) :
    {l : V₁ ⊕ V₂ // l ∉ Sum.inl '' I₁ ∪ Sum.inr '' I₂} ≃ {l // l ∉ I₁} ⊕ {l // l ∉ I₂} where
  toFun l := match l with
    | ⟨.inl l, h⟩ => .inl ⟨l, by simpa using h⟩
    | ⟨.inr l, h⟩ => .inr ⟨l, by simpa using h⟩
  invFun := Sum.elim (fun l => ⟨.inl l.1, by simp [l.2]⟩) fun l => ⟨.inr l.1, by simp [l.2]⟩
  left_inv l := by rcases l with ⟨l | l, h⟩ <;> rfl
  right_inv l := by rcases l with l | l <;> rfl

theorem typed_relabel (hg : Integrable g) (hgm : Measurable g) {ν : Family m} (hν : IsGoodPart ν) (e : V' ≃ V)
    (mk : V → Bool) (π : Setoid V) (I : Set V) :
    typedCharge g ν V' (fun k => mk (e k)) (π.comap e) (e ⁻¹' I) =
      Charge.relabel e.symm (typedCharge g ν V mk π I) := by
  have := hν.finite {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)
  have := indep_finite (m := m) (I := {l // l ∈ I}) hg
  rw [typedCharge_eq hgm hν, typedCharge_eq hgm hν, isBare_comap]
  split_ifs
  · let e₁ : {k // k ∈ e ⁻¹' I} ≃ {l // l ∈ I} := e.subtypeEquiv fun _ => Iff.rfl
    let e₂ : {k // k ∉ e ⁻¹' I} ≃ {l // l ∉ I} := e.subtypeEquiv fun _ => Iff.rfl
    have h2 : ν {k // k ∉ e ⁻¹' I} (fun k => mk (e k)) ((π.comap e).comap Subtype.val) =
        Charge.relabel e₂.symm (ν {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)) :=
      hν.relabel _ _ e₂ (fun l => mk l) (π.comap Subtype.val)
    rw [h2, indep_relabel hgm e₁, relabel_join, relabel_relabel, relabel_relabel]
    congr 1
    ext l
    rcases l with l | l <;> rfl
  · rw [relabel_zero]

theorem typed_join {V₁ V₂ : Type} [Finite V₁] [Finite V₂] (hg : Integrable g) (hgm : Measurable g) {ν : Family m}
    (hν : IsGoodPart ν) (mk₁ : V₁ → Bool) (mk₂ : V₂ → Bool) (π₁ : Setoid V₁) (π₂ : Setoid V₂) (I₁ : Set V₁)
    (I₂ : Set V₂) :
    typedCharge g ν (V₁ ⊕ V₂) (Sum.elim mk₁ mk₂) (sumSetoid π₁ π₂) (Sum.inl '' I₁ ∪ Sum.inr '' I₂) =
      (typedCharge g ν V₁ mk₁ π₁ I₁).join (typedCharge g ν V₂ mk₂ π₂ I₂) := by
  have := hν.finite {l // l ∉ I₁} (fun l => mk₁ l) (π₁.comap Subtype.val)
  have := hν.finite {l // l ∉ I₂} (fun l => mk₂ l) (π₂.comap Subtype.val)
  have := indep_finite (m := m) (I := {l // l ∈ I₁}) hg
  have := indep_finite (m := m) (I := {l // l ∈ I₂}) hg
  rw [typedCharge_eq hgm hν, typedCharge_eq hgm hν, typedCharge_eq hgm hν, isBare_sum]
  by_cases h₁ : IsBare mk₁ π₁ I₁
  swap
  · rw [ite_eq_right fun h => h₁ h.1, ite_eq_right h₁, zero_join]
  by_cases h₂ : IsBare mk₂ π₂ I₂
  swap
  · rw [ite_eq_right fun h => h₂ h.2, ite_eq_right h₂, join_zero]
  rw [ite_eq_left ⟨h₁, h₂⟩, ite_eq_left h₁, ite_eq_left h₂]
  have hmk : (fun l : {l // l ∉ Sum.inl '' I₁ ∪ Sum.inr '' I₂} => Sum.elim mk₁ mk₂ l.1) =
      fun l => Sum.elim (fun l : {l // l ∉ I₁} => mk₁ l) (fun l : {l // l ∉ I₂} => mk₂ l) (sumNotMem I₁ I₂ l) := by
    funext l
    rcases l with ⟨l | l, h⟩ <;> rfl
  have hπ : (sumSetoid π₁ π₂).comap (Subtype.val : {l // l ∉ Sum.inl '' I₁ ∪ Sum.inr '' I₂} → V₁ ⊕ V₂) =
      (sumSetoid (π₁.comap (Subtype.val : {l // l ∉ I₁} → V₁)) (π₂.comap (Subtype.val : {l // l ∉ I₂} → V₂))).comap
        (sumNotMem I₁ I₂) := by
    refine Setoid.ext fun a b => ?_
    rcases a with ⟨a | a, ha⟩ <;> rcases b with ⟨b | b, hb⟩
    · exact ⟨fun h => (by cases h with | inl h => exact .inl h), fun h => (by cases h with | inl h => exact .inl h)⟩
    · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    · exact ⟨fun h => (by cases h with | inr h => exact .inr h), fun h => (by cases h with | inr h => exact .inr h)⟩
  rw [hmk, hπ, hν.relabel, hν.join, indep_relabel hgm (sumMem I₁ I₂), indep_join hg hgm, relabel_join, relabel_join,
    join_join_comm, relabel_relabel, relabel_relabel]
  congr 1
  ext l
  rcases l with (l | l) | (l | l) <;> rfl

theorem typed_unit [IsEmpty V] (hgm : Measurable g) {ν : Family m} (hν : IsGoodPart ν) (mk : V → Bool) (π : Setoid V)
    (I : Set V) : typedCharge g ν V mk π I = unit V := by
  have h : IsBare mk π I := fun l => isEmptyElim l
  rw [typedCharge_eq hgm hν, ite_eq_left h, indep_unit hgm, hν.unit, join_unit, relabel_unit]

/-- The product with independent labels keeps the product structure. -/
theorem typed_good (hg : Integrable g) (hgm : Measurable g) {ν : Family m} (hν : IsGoodPart ν) :
    IsGoodFamily (typedCharge g ν) where
  finite V _ mk π I := by
    have := hν.finite {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)
    have := indep_finite (m := m) (I := {l // l ∈ I}) hg
    rw [typedCharge_eq hgm hν]
    split_ifs <;> infer_instance
  regular V _ mk π I := by
    have := hν.finite {l // l ∉ I} (fun l => mk l) (π.comap Subtype.val)
    have := indep_finite (m := m) (I := {l // l ∈ I}) hg
    rw [typedCharge_eq hgm hν]
    split_ifs
    · exact regular_relabel _ (regular_join (indep_regular hgm) (hν.regular _ _ _))
    · rw [Measure.map_zero]
      exact Measure.AbsolutelyContinuous.zero _
  relabel _ _ _ _ e mk π I := typed_relabel hg hgm hν e mk π I
  join _ _ _ _ mk₁ mk₂ π₁ π₂ I₁ I₂ := typed_join hg hgm hν mk₁ mk₂ π₁ π₂ I₁ I₂

end Independent

end HardSphereFluctuations.Proofs.Kinetic.DependentAux
