-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Dependent.Families

@[expose] public section

/-!
# A multiplicative family is the product over the classes

First for the labels of a finite family of types, by induction on the number of types, then for the classes of a
partition.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.DependentAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {α : Type} [MeasurableSpace α] {m : ℕ}

/-- The product of charges on the members of a finite family of types. -/
noncomputable def sigmaGlue {ι : Type} [Finite ι] {W : ι → Type} (μ : ∀ i, Charge (W i → α)) :
    Charge ((Σ i, W i) → α) :=
  let _ := Fintype.ofFinite ι
  (Measure.pi μ).map fun p => (fun l => (p l.1).1 l.2, ∏ i, (p i).2)

theorem sigmaGlue_eq {ι : Type} [Fintype ι] {W : ι → Type} (μ : ∀ i, Charge (W i → α)) :
    sigmaGlue μ = (Measure.pi μ).map fun p => (fun l => (p l.1).1 l.2, ∏ i, (p i).2) := by
  unfold sigmaGlue
  congr!

theorem measurable_sigmaMap {ι : Type} [Fintype ι] (W : ι → Type) :
    Measurable fun p : ∀ i, (W i → α) × ℤˣ => ((fun l => (p l.1).1 l.2 : (Σ i, W i) → α), ∏ i, (p i).2) := by
  refine (measurable_pi_iff.2 fun l => ?_).prodMk ?_
  · exact (measurable_pi_apply l.2).comp (measurable_fst.comp (measurable_pi_apply l.1))
  · have h : Measurable fun s : ι → ℤˣ => ∏ i, s i := Measurable.of_discrete
    exact h.comp (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i))

/-- The product does not depend on the names of the types. -/
theorem sigmaGlue_equiv {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) {W : κ → Type} (μ : ∀ k, Charge (W k → α))
    [∀ k, IsFiniteMeasure (μ k)] :
    Charge.relabel (Equiv.sigmaCongrLeft (β := W) e) (sigmaGlue fun i => μ (e i)) = sigmaGlue μ := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  rw [sigmaGlue_eq, sigmaGlue_eq, ← Measure.pi_map_piCongrLeft e μ, Charge.relabel,
    Measure.map_map (measurable_relabelMap _) (measurable_sigmaMap fun i => W (e i)),
    Measure.map_map (measurable_sigmaMap W) (MeasurableEquiv.measurable _)]
  congr 1
  funext p
  refine Prod.ext (funext fun l => ?_) ?_
  · obtain ⟨⟨i, w⟩, rfl⟩ := (Equiv.sigmaCongrLeft (β := W) e).surjective l
    have h : ∀ x : Σ i, W (e i), x = ⟨i, w⟩ → (p x.1).1 x.2 = (p i).1 w := by
      rintro _ rfl
      rfl
    refine (h _ ((Equiv.sigmaCongrLeft (β := W) e).symm_apply_apply ⟨i, w⟩)).trans ?_
    change (p i).1 w = ((Equiv.piCongrLeft (fun k => (W k → α) × ℤˣ) e p) (e i)).1 w
    rw [Equiv.piCongrLeft_apply_apply]
  · change ∏ i, (p i).2 = ∏ k, ((Equiv.piCongrLeft (fun k => (W k → α) × ℤˣ) e p) k).2
    rw [← e.prod_comp]
    simp only [Equiv.piCongrLeft_apply_apply]

/-- One more type gives one more factor. -/
theorem sigmaGlue_option {ι : Type} [Finite ι] {W : Option ι → Type} (μ : ∀ o, Charge (W o → α))
    [∀ o, IsFiniteMeasure (μ o)] :
    Charge.relabel (sigmaOption W).symm ((μ none).join (sigmaGlue fun i => μ (some i))) = sigmaGlue μ := by
  let _ := Fintype.ofFinite ι
  have hG := measurable_sigmaMap (α := α) fun i => W (some i)
  have h1 := Measure.map_prod_map (μ none) (Measure.pi fun i => μ (some i)) measurable_id hG
  rw [Measure.map_id] at h1
  rw [sigmaGlue_eq, sigmaGlue_eq, ← Measure.pi_map_piOptionEquivProd μ, ← Measure.prod_swap,
    Charge.join, h1, Charge.relabel,
    Measure.map_map measurable_joinMap (measurable_id.prodMap hG),
    Measure.map_map (measurable_relabelMap _) (measurable_joinMap.comp (measurable_id.prodMap hG)),
    Measure.map_map (MeasurableEquiv.measurable _) measurable_swap,
    Measure.map_map (measurable_sigmaMap W) ((MeasurableEquiv.measurable _).comp measurable_swap)]
  congr 1
  funext p
  refine Prod.ext (funext fun l => ?_) ?_
  · rcases l with ⟨_ | i, w⟩ <;> rfl
  · exact (Fintype.prod_option fun o =>
      ((MeasurableEquiv.piOptionEquivProd fun o => (W o → α) × ℤˣ).symm p.swap o).2).symm

theorem ker_comap {ι κ : Type} (e : ι ≃ κ) (W : κ → Type) :
    (Setoid.ker (Sigma.fst : (Σ k, W k) → κ)).comap (Equiv.sigmaCongrLeft (β := W) e) =
      Setoid.ker (Sigma.fst : (Σ i, W (e i)) → ι) :=
  Setoid.ext fun _ _ => e.injective.eq_iff

theorem ker_option {ι : Type} (W : Option ι → Type) :
    (sumSetoid (⊤ : Setoid (W none)) (Setoid.ker (Sigma.fst : (Σ i, W (some i)) → ι))).comap (sigmaOption W) =
      Setoid.ker (Sigma.fst : (Σ o, W o) → Option ι) := by
  refine Setoid.ext fun a b => ?_
  rcases a with ⟨_ | i, a⟩ <;> rcases b with ⟨_ | j, b⟩
  · exact ⟨fun _ => rfl, fun _ => .inl trivial⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h with | inr h => exact congrArg some h), fun h => .inr (Option.some_injective _ h)⟩

/-- A multiplicative family on the labels of a finite family of types. -/
theorem part_sigma {ν : Family m} (hν : IsGoodPart ν) (ι : Type) [Finite ι] :
    ∀ (W : ι → Type) [∀ i, Finite (W i)] (mk : (Σ i, W i) → Bool),
      ν (Σ i, W i) mk (Setoid.ker Sigma.fst) = sigmaGlue fun i => ν (W i) (fun w => mk ⟨i, w⟩) ⊤ := by
  refine Finite.induction_empty_option (P := fun ι : Type => ∀ [Finite ι] (W : ι → Type) [∀ i, Finite (W i)]
    (mk : (Σ i, W i) → Bool), ν (Σ i, W i) mk (Setoid.ker Sigma.fst) =
      sigmaGlue fun i => ν (W i) (fun w => mk ⟨i, w⟩) ⊤) ?_ ?_ ?_ ι
  · intro ι κ e ih _ W _ mk
    have : Finite ι := Finite.of_equiv κ e.symm
    have := fun k => hν.finite (W k) (fun w => mk ⟨k, w⟩) ⊤
    have h1 := hν.relabel _ _ (Equiv.sigmaCongrLeft (β := W) e) mk (Setoid.ker Sigma.fst)
    rw [ker_comap] at h1
    have h2 := (ih (fun i => W (e i)) fun k => mk (Equiv.sigmaCongrLeft (β := W) e k)).symm.trans h1
    rw [← sigmaGlue_equiv e fun k => ν (W k) (fun w => mk ⟨k, w⟩) ⊤]
    refine Eq.trans ?_ (congrArg (Charge.relabel (Equiv.sigmaCongrLeft (β := W) e)) h2).symm
    rw [relabel_relabel, Equiv.symm_trans_self, relabel_refl]
  · intro _ W _ mk
    rw [hν.unit, sigmaGlue_eq, Measure.pi_of_empty, Measure.map_dirac' (measurable_sigmaMap W)]
    exact congrArg Measure.dirac (Prod.ext (Subsingleton.elim _ _) rfl)
  · intro ι _ ih _ W _ mk
    have := fun o => hν.finite (W o) (fun w => mk ⟨o, w⟩) ⊤
    rw [← sigmaGlue_option, ← ih (fun i => W (some i)) fun l => mk ⟨some l.1, l.2⟩, ← hν.join, ← hν.relabel, ker_option]
    congr 1
    funext l
    rcases l with ⟨_ | i, w⟩ <;> rfl

/-- **A multiplicative family is the product over the classes of the partition.** -/
theorem part_glue {ν : Family m} (hν : IsGoodPart ν) (V : Type) [Finite V] (mk : V → Bool) (π : Setoid V) :
    ν V mk π = Charge.glue π fun q => ν (ClassOf π q) (fun l => mk l) ⊤ := by
  let _ := Fintype.ofFinite (Quotient π)
  let e : (Σ q : Quotient π, ClassOf π q) ≃ V := Equiv.sigmaFiberEquiv (Quotient.mk π)
  have hker : π.comap e = Setoid.ker (Sigma.fst : (Σ q : Quotient π, ClassOf π q) → Quotient π) := by
    refine Setoid.ext fun a b => ?_
    rcases a with ⟨q, a, rfl⟩
    rcases b with ⟨q', b, rfl⟩
    exact (Quotient.eq (r := π)).symm
  have h1 := hν.relabel _ _ e mk π
  rw [hker, part_sigma hν, sigmaGlue_eq] at h1
  have h2 := congrArg (Charge.relabel e) h1
  rw [relabel_relabel, Equiv.symm_trans_self, relabel_refl] at h2
  rw [← h2, Charge.relabel, Measure.map_map (measurable_relabelMap e) (measurable_sigmaMap _), Charge.glue]
  congr!

end HardSphereFluctuations.Proofs.Kinetic.DependentAux
