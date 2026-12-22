-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Factorization

@[expose] public section

/-!
# Algebra of charges

Products and renamings of charges, and charges with a density with respect to the phase volume.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.DependentAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### The phase volume -/

section Volume

variable {V V' V₁ V₂ : Type} [Finite V] [Finite V'] [Finite V₁] [Finite V₂]

theorem phaseVolume_eq (V : Type) [Fintype V] : phaseVolume V = (volume : Measure (V → Phase)) := by
  unfold phaseVolume
  congr!

instance sigmaFinite_phaseVolume : SigmaFinite (phaseVolume V) := by
  let _ := Fintype.ofFinite V
  rw [phaseVolume_eq]
  infer_instance

theorem measurePreserving_comp (e : V' ≃ V) :
    MeasurePreserving (fun (z : V → Phase) k => z (e k)) (phaseVolume V) (phaseVolume V') := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite V'
  rw [phaseVolume_eq, phaseVolume_eq]
  exact (volume_measurePreserving_piCongrLeft (fun _ : V => Phase) e).symm

theorem measurePreserving_elim :
    MeasurePreserving (fun p : (V₁ → Phase) × (V₂ → Phase) => (Sum.elim p.1 p.2 : V₁ ⊕ V₂ → Phase))
      ((phaseVolume V₁).prod (phaseVolume V₂)) (phaseVolume (V₁ ⊕ V₂)) := by
  let _ := Fintype.ofFinite V₁
  let _ := Fintype.ofFinite V₂
  rw [phaseVolume_eq, phaseVolume_eq, phaseVolume_eq]
  have h := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : V₁ ⊕ V₂ => Phase)
  have h2 : (⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : V₁ ⊕ V₂ => Phase).symm) =
      fun p : (V₁ → Phase) × (V₂ → Phase) => (Sum.elim p.1 p.2 : V₁ ⊕ V₂ → Phase) := by
    funext p l
    cases l <;> rfl
  rw [h2] at h
  exact h

theorem measurePreserving_split :
    MeasurePreserving
      (fun z : V₁ ⊕ V₂ → Phase => ((fun l => z (.inl l) : V₁ → Phase), (fun l => z (.inr l) : V₂ → Phase)))
      (phaseVolume (V₁ ⊕ V₂)) ((phaseVolume V₁).prod (phaseVolume V₂)) := by
  let _ := Fintype.ofFinite V₁
  let _ := Fintype.ofFinite V₂
  rw [phaseVolume_eq, phaseVolume_eq, phaseVolume_eq]
  exact volume_measurePreserving_sumPiEquivProdPi (fun _ : V₁ ⊕ V₂ => Phase)

theorem phaseVolume_of_isEmpty [IsEmpty V] : phaseVolume V = Measure.dirac isEmptyElim := by
  let _ := Fintype.ofFinite V
  rw [phaseVolume_eq]
  exact Measure.volume_pi_eq_dirac _

end Volume

/-! ### Signs -/

instance discrete_sign : DiscreteMeasurableSpace ℤˣ where
  forall_measurableSet s := ⟨Units.val '' s, MeasurableSet.of_discrete, preimage_image_eq _ Units.val_injective⟩

theorem signOf_one : Charge.signOf 1 = 1 := by simp [Charge.signOf]

theorem signOf_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Charge.signOf (x * y) = Charge.signOf x * Charge.signOf y := by
  unfold Charge.signOf
  rcases hx.lt_or_gt with h | h <;> rcases hy.lt_or_gt with h' | h'
  · simp [h, h', (mul_pos_of_neg_of_neg h h').not_gt]
  · simp [h, h'.not_gt, mul_neg_of_neg_of_pos h h']
  · simp [h', h.not_gt, mul_neg_of_pos_of_neg h h']
  · simp [h.not_gt, h'.not_gt, (mul_pos h h').not_gt]

theorem measurable_signOf : Measurable Charge.signOf :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

/-! ### Products and renamings -/

section Algebra

variable {α : Type} [MeasurableSpace α] {V V' V'' V₁ V₂ V₃ V₄ W₁ W₂ : Type}

theorem measurable_elim : Measurable fun p : (V₁ → α) × (V₂ → α) => (Sum.elim p.1 p.2 : V₁ ⊕ V₂ → α) := by
  refine measurable_pi_iff.2 fun l => ?_
  cases l with
  | inl l => exact (measurable_pi_apply l).comp measurable_fst
  | inr l => exact (measurable_pi_apply l).comp measurable_snd

theorem measurable_sign_mul : Measurable fun p : ℤˣ × ℤˣ => p.1 * p.2 := Measurable.of_discrete

theorem measurable_joinMap : Measurable fun p : ((V₁ → α) × ℤˣ) × ((V₂ → α) × ℤˣ) =>
    ((Sum.elim p.1.1 p.2.1 : V₁ ⊕ V₂ → α), p.1.2 * p.2.2) := by
  refine Measurable.prodMk ?_ ?_
  · exact measurable_elim.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  · exact measurable_sign_mul.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

theorem measurable_joinMap_right (x : (V₁ → α) × ℤˣ) : Measurable fun q : (V₂ → α) × ℤˣ =>
    ((Sum.elim x.1 q.1 : V₁ ⊕ V₂ → α), x.2 * q.2) :=
  measurable_joinMap.comp (measurable_const.prodMk measurable_id : Measurable fun q : (V₂ → α) × ℤˣ => (x, q))

theorem measurable_comp_left (f : V' → V) : Measurable fun (x : V → α) k => x (f k) :=
  measurable_pi_iff.2 fun k => measurable_pi_apply (f k)

theorem measurable_relabelMap (e : V₁ ≃ V₂) :
    Measurable fun p : (V₁ → α) × ℤˣ => (p.1 ∘ e.symm, p.2) :=
  ((measurable_comp_left e.symm).comp measurable_fst).prodMk measurable_snd

theorem lintegral_relabel (e : V₁ ≃ V₂) (ν : Charge (V₁ → α)) {F : (V₂ → α) × ℤˣ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(Charge.relabel e ν) = ∫⁻ p, F (p.1 ∘ e.symm, p.2) ∂ν := by
  rw [Charge.relabel, lintegral_map hF (measurable_relabelMap e)]

theorem lintegral_join (ν₁ : Charge (V₁ → α)) (ν₂ : Charge (V₂ → α)) [SFinite ν₂]
    {F : (V₁ ⊕ V₂ → α) × ℤˣ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(ν₁.join ν₂) = ∫⁻ p, ∫⁻ q, F (Sum.elim p.1 q.1, p.2 * q.2) ∂ν₂ ∂ν₁ := by
  rw [Charge.join, lintegral_map hF measurable_joinMap]
  exact lintegral_prod _ (hF.comp measurable_joinMap).aemeasurable

instance finite_relabel (e : V₁ ≃ V₂) (ν : Charge (V₁ → α)) [IsFiniteMeasure ν] :
    IsFiniteMeasure (Charge.relabel e ν) := by
  unfold Charge.relabel
  infer_instance

instance finite_join (ν₁ : Charge (V₁ → α)) (ν₂ : Charge (V₂ → α)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    IsFiniteMeasure (ν₁.join ν₂) := by
  unfold Charge.join
  infer_instance

theorem relabel_relabel (e : V ≃ V') (e' : V' ≃ V'') (ν : Charge (V → α)) :
    Charge.relabel e' (Charge.relabel e ν) = Charge.relabel (e.trans e') ν := by
  unfold Charge.relabel
  rw [Measure.map_map (measurable_relabelMap e') (measurable_relabelMap e)]
  rfl

theorem relabel_refl (ν : Charge (V → α)) : Charge.relabel (Equiv.refl V) ν = ν :=
  Measure.map_id

theorem relabel_zero (e : V₁ ≃ V₂) : Charge.relabel e (0 : Charge (V₁ → α)) = 0 := Measure.map_zero _

theorem zero_join (ν : Charge (V₂ → α)) : (0 : Charge (V₁ → α)).join ν = 0 := by
  rw [Charge.join, Measure.zero_prod, Measure.map_zero]

theorem join_zero (ν : Charge (V₁ → α)) : ν.join (0 : Charge (V₂ → α)) = 0 := by
  rw [Charge.join, Measure.prod_zero, Measure.map_zero]

theorem relabel_join (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂) (ν₁ : Charge (V₁ → α)) (ν₂ : Charge (V₂ → α)) [SFinite ν₁]
    [SFinite ν₂] :
    (Charge.relabel e₁ ν₁).join (Charge.relabel e₂ ν₂) = Charge.relabel (e₁.sumCongr e₂) (ν₁.join ν₂) := by
  unfold Charge.relabel Charge.join
  rw [Measure.map_prod_map _ _ (measurable_relabelMap e₁) (measurable_relabelMap e₂),
    Measure.map_map measurable_joinMap ((measurable_relabelMap e₁).prodMap (measurable_relabelMap e₂)),
    Measure.map_map (measurable_relabelMap _) measurable_joinMap]
  congr 1
  funext p
  refine Prod.ext ?_ rfl
  funext l
  cases l <;> rfl

/-- The middle factors of a product of four charges change places. -/
theorem join_join_comm (ν₁ : Charge (V₁ → α)) (ν₂ : Charge (V₂ → α)) (ν₃ : Charge (V₃ → α)) (ν₄ : Charge (V₄ → α))
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] [IsFiniteMeasure ν₃] [IsFiniteMeasure ν₄] :
    (ν₁.join ν₂).join (ν₃.join ν₄) =
      Charge.relabel (Equiv.sumSumSumComm V₁ V₃ V₂ V₄) ((ν₁.join ν₃).join (ν₂.join ν₄)) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF' := hF.comp (measurable_relabelMap (α := α) (Equiv.sumSumSumComm V₁ V₃ V₂ V₄))
  have hG : Measurable fun x : (((V₁ → α) × ℤˣ) × ((V₂ → α) × ℤˣ)) × (((V₃ → α) × ℤˣ) × ((V₄ → α) × ℤˣ)) =>
      F (Sum.elim (Sum.elim x.1.1.1 x.1.2.1) (Sum.elim x.2.1.1 x.2.2.1), x.1.1.2 * x.1.2.2 * (x.2.1.2 * x.2.2.2)) :=
    hF.comp (measurable_joinMap.comp (measurable_joinMap.prodMap measurable_joinMap))
  rw [lintegral_relabel _ _ hF, lintegral_join _ _ hF]
  refine Eq.trans ?_ (lintegral_join _ _ hF').symm
  have h1 : Measurable fun p : (V₁ ⊕ V₂ → α) × ℤˣ =>
      ∫⁻ q, F (Sum.elim p.1 q.1, p.2 * q.2) ∂(ν₃.join ν₄) :=
    Measurable.lintegral_prod_right' (hF.comp measurable_joinMap)
  have h2 : Measurable fun p : (V₁ ⊕ V₃ → α) × ℤˣ =>
      ∫⁻ q, (F ∘ fun p => (p.1 ∘ (Equiv.sumSumSumComm V₁ V₃ V₂ V₄).symm, p.2)) (Sum.elim p.1 q.1, p.2 * q.2)
        ∂(ν₂.join ν₄) :=
    Measurable.lintegral_prod_right' (hF'.comp measurable_joinMap)
  rw [lintegral_join _ _ h1]
  refine Eq.trans ?_ (lintegral_join _ _ h2).symm
  refine lintegral_congr fun a => ?_
  have h3 : ∀ b : (V₂ → α) × ℤˣ, ∫⁻ q, F (Sum.elim (Sum.elim a.1 b.1) q.1, a.2 * b.2 * q.2) ∂(ν₃.join ν₄) =
      ∫⁻ c, ∫⁻ d, F (Sum.elim (Sum.elim a.1 b.1) (Sum.elim c.1 d.1), a.2 * b.2 * (c.2 * d.2)) ∂ν₄ ∂ν₃ := fun b =>
    lintegral_join _ _ (F := fun q => F (Sum.elim (Sum.elim a.1 b.1) q.1, a.2 * b.2 * q.2))
      (hF.comp (measurable_joinMap_right (Sum.elim a.1 b.1, a.2 * b.2)))
  have h4 : ∀ c : (V₃ → α) × ℤˣ,
      ∫⁻ q, (F ∘ fun p => (p.1 ∘ (Equiv.sumSumSumComm V₁ V₃ V₂ V₄).symm, p.2))
        (Sum.elim (Sum.elim a.1 c.1) q.1, a.2 * c.2 * q.2) ∂(ν₂.join ν₄) =
      ∫⁻ b, ∫⁻ d, F (Sum.elim (Sum.elim a.1 b.1) (Sum.elim c.1 d.1), a.2 * b.2 * (c.2 * d.2)) ∂ν₄ ∂ν₂ := fun c => by
    refine (lintegral_join _ _ (F := fun q => (F ∘ fun p => (p.1 ∘ (Equiv.sumSumSumComm V₁ V₃ V₂ V₄).symm, p.2))
      (Sum.elim (Sum.elim a.1 c.1) q.1, a.2 * c.2 * q.2))
      (hF'.comp (measurable_joinMap_right (Sum.elim a.1 c.1, a.2 * c.2)))).trans ?_
    refine lintegral_congr fun b => lintegral_congr fun d => congrArg F (Prod.ext ?_ (mul_mul_mul_comm _ _ _ _))
    funext l
    rcases l with (l | l) | (l | l) <;> rfl
  simp only [h3]
  refine Eq.trans ?_ (lintegral_congr h4).symm
  refine lintegral_lintegral_swap ?_
  have h5 : Measurable fun x : (((V₂ → α) × ℤˣ) × ((V₃ → α) × ℤˣ)) × ((V₄ → α) × ℤˣ) =>
      F (Sum.elim (Sum.elim a.1 x.1.1.1) (Sum.elim x.1.2.1 x.2.1), a.2 * x.1.1.2 * (x.1.2.2 * x.2.2)) :=
    hG.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (Measurable.lintegral_prod_right' h5).aemeasurable

end Algebra

/-! ### Phase points -/

section Phases

variable {m : ℕ} {V V₁ V₂ : Type} [Finite V] [Finite V₁] [Finite V₂]

theorem measurable_phases (V : Type) : Measurable fun (p : (V → Marked m) × ℤˣ) l => (p.1 l).1 :=
  measurable_pi_iff.2 fun l => measurable_fst.comp ((measurable_pi_apply l).comp measurable_fst)

theorem regular_relabel (e : V₁ ≃ V₂) {ν : Charge (V₁ → Marked m)}
    (h : ν.map (fun p l => (p.1 l).1) ≪ phaseVolume V₁) :
    (Charge.relabel e ν).map (fun p l => (p.1 l).1) ≪ phaseVolume V₂ := by
  rw [Charge.relabel, Measure.map_map (measurable_phases V₂) (measurable_relabelMap e)]
  have h2 := (h.map (measurePreserving_comp e.symm).measurable)
  rw [(measurePreserving_comp e.symm).map_eq, Measure.map_map (measurePreserving_comp e.symm).measurable
    (measurable_phases V₁)] at h2
  exact h2

theorem regular_join {ν₁ : Charge (V₁ → Marked m)} {ν₂ : Charge (V₂ → Marked m)} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] (h₁ : ν₁.map (fun p l => (p.1 l).1) ≪ phaseVolume V₁)
    (h₂ : ν₂.map (fun p l => (p.1 l).1) ≪ phaseVolume V₂) :
    (ν₁.join ν₂).map (fun p l => (p.1 l).1) ≪ phaseVolume (V₁ ⊕ V₂) := by
  have h := (h₁.prod h₂).map (measurePreserving_elim (V₁ := V₁) (V₂ := V₂)).measurable
  rw [measurePreserving_elim.map_eq, Measure.map_prod_map _ _ (measurable_phases V₁) (measurable_phases V₂),
    Measure.map_map measurePreserving_elim.measurable ((measurable_phases V₁).prodMap (measurable_phases V₂))] at h
  rw [Charge.join, Measure.map_map (measurable_phases _) measurable_joinMap]
  convert h using 2
  funext p l
  cases l <;> rfl

/-! ### Charges with a density -/

/-- The charge with the real density `D`, seen through the map `R` to the marked labels. -/
noncomputable def dense (D : (V → Phase) → ℝ) (R : (V → Phase) → V → Marked m) : Charge (V → Marked m) :=
  ((phaseVolume V).withDensity fun z => ENNReal.ofReal |D z|).map fun z => (R z, Charge.signOf (D z))

variable {D : (V → Phase) → ℝ} {R : (V → Phase) → V → Marked m}

omit [Finite V] in
theorem measurable_absDensity (hD : Measurable D) : Measurable fun z => ENNReal.ofReal |D z| :=
  ENNReal.measurable_ofReal.comp (measurable_norm.comp hD)

omit [Finite V] in
theorem measurable_denseMap (hD : Measurable D) (hR : Measurable R) :
    Measurable fun z => (R z, Charge.signOf (D z)) :=
  hR.prodMk (measurable_signOf.comp hD)

theorem lintegral_dense (hD : Measurable D) (hR : Measurable R) {F : (V → Marked m) × ℤˣ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂(dense D R) = ∫⁻ z, ENNReal.ofReal |D z| * F (R z, Charge.signOf (D z)) ∂(phaseVolume V) := by
  rw [dense, lintegral_map hF (measurable_denseMap hD hR)]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_absDensity hD) (hF.comp (measurable_denseMap hD hR))

theorem dense_finite (hD : Integrable D (phaseVolume V)) : IsFiniteMeasure (dense D R) := by
  have : IsFiniteMeasure ((phaseVolume V).withDensity fun z => ENNReal.ofReal |D z|) := by
    refine isFiniteMeasure_withDensity ?_
    have h := hD.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at h
    exact h.ne
  unfold dense
  infer_instance

theorem dense_regular (hD : Measurable D) (hR : Measurable R) (h : ∀ z l, (R z l).1 = z l) :
    (dense D R).map (fun p l => (p.1 l).1) ≪ phaseVolume V := by
  rw [dense, Measure.map_map (measurable_phases V) (measurable_denseMap hD hR)]
  have h1 : ((fun (p : (V → Marked m) × ℤˣ) l => (p.1 l).1) ∘ fun z => (R z, Charge.signOf (D z))) = id := by
    funext z l
    exact h z l
  rw [h1, Measure.map_id]
  exact withDensity_absolutelyContinuous _ _

theorem dense_relabel {V' : Type} [Finite V'] (e : V' ≃ V) {D' : (V' → Phase) → ℝ}
    {R' : (V' → Phase) → V' → Marked m} (hD : Measurable D) (hR : Measurable R) (hD' : Measurable D')
    (hR' : Measurable R') (h1 : ∀ z, D' (fun k => z (e k)) = D z) (h2 : ∀ z k, R' (fun k => z (e k)) k = R z (e k)) :
    dense D' R' = Charge.relabel e.symm (dense D R) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_relabel _ _ hF, lintegral_dense hD' hR' hF]
  refine Eq.trans ?_ (lintegral_dense hD hR (hF.comp (measurable_relabelMap e.symm))).symm
  refine ((measurePreserving_comp e).lintegral_comp
    ((measurable_absDensity hD').mul (hF.comp (measurable_denseMap hD' hR')))).symm.trans ?_
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  have h3 : R' (fun k => z (e k)) = R z ∘ e := funext (h2 z)
  rw [h1, h3]
  rfl

theorem dense_join {D₁ : (V₁ → Phase) → ℝ} {D₂ : (V₂ → Phase) → ℝ} {D : (V₁ ⊕ V₂ → Phase) → ℝ}
    {R₁ : (V₁ → Phase) → V₁ → Marked m} {R₂ : (V₂ → Phase) → V₂ → Marked m}
    {R : (V₁ ⊕ V₂ → Phase) → V₁ ⊕ V₂ → Marked m} (hD₁ : Integrable D₁ (phaseVolume V₁))
    (hD₂ : Integrable D₂ (phaseVolume V₂)) (hm₁ : Measurable D₁) (hm₂ : Measurable D₂) (hm : Measurable D)
    (hR₁ : Measurable R₁) (hR₂ : Measurable R₂) (hR : Measurable R)
    (h1 : ∀ z₁ z₂, D (Sum.elim z₁ z₂) = D₁ z₁ * D₂ z₂)
    (h2 : ∀ z₁ z₂, R (Sum.elim z₁ z₂) = Sum.elim (R₁ z₁) (R₂ z₂)) :
    dense D R = (dense D₁ R₁).join (dense D₂ R₂) := by
  have := dense_finite (R := R₁) hD₁
  have := dense_finite (R := R₂) hD₂
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hG := (measurable_absDensity hm).mul (hF.comp (measurable_denseMap hm hR))
  have hin : Measurable fun p : (V₁ → Marked m) × ℤˣ =>
      ∫⁻ q, F (Sum.elim p.1 q.1, p.2 * q.2) ∂(dense D₂ R₂) :=
    Measurable.lintegral_prod_right' (hF.comp measurable_joinMap)
  rw [lintegral_join _ _ hF, lintegral_dense hm hR hF, lintegral_dense hm₁ hR₁ hin]
  refine ((measurePreserving_elim (V₁ := V₁) (V₂ := V₂)).lintegral_comp hG).symm.trans ?_
  refine (lintegral_prod _ (hG.comp measurePreserving_elim.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun z₁ => ?_
  have hF₂ : Measurable fun q : (V₂ → Marked m) × ℤˣ =>
      F (Sum.elim (R₁ z₁) q.1, Charge.signOf (D₁ z₁) * q.2) :=
    hF.comp (measurable_joinMap_right (R₁ z₁, Charge.signOf (D₁ z₁)))
  rw [lintegral_dense hm₂ hR₂ hF₂]
  refine Eq.trans ?_ (lintegral_const_mul _
    ((measurable_absDensity hm₂).mul (hF₂.comp (measurable_denseMap hm₂ hR₂))))
  refine lintegral_congr fun z₂ => ?_
  simp only [Pi.mul_apply, Function.comp_apply, h1, h2, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
  by_cases hz₁ : D₁ z₁ = 0
  · simp [hz₁]
  by_cases hz₂ : D₂ z₂ = 0
  · simp [hz₂]
  rw [signOf_mul hz₁ hz₂]

/-- The charge of no label. -/
noncomputable def unit (V : Type) [IsEmpty V] : Charge (V → Marked m) := Measure.dirac (isEmptyElim, 1)

theorem dense_of_isEmpty [IsEmpty V] (hD : Measurable D) (hR : Measurable R) (h : ∀ z, D z = 1) :
    dense D R = unit V := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_dense hD hR hF, phaseVolume_of_isEmpty, lintegral_dirac, unit, lintegral_dirac, h, signOf_one]
  simp only [abs_one, ENNReal.ofReal_one, one_mul]
  exact congrArg F (Prod.ext (Subsingleton.elim _ _) rfl)

theorem relabel_unit {V V' : Type} [IsEmpty V] [IsEmpty V'] (e : V ≃ V') :
    Charge.relabel e (unit (m := m) V) = unit V' := by
  rw [Charge.relabel, unit, Measure.map_dirac' (measurable_relabelMap e)]
  exact congrArg Measure.dirac (Prod.ext (Subsingleton.elim _ _) rfl)

theorem join_unit {V₁ V₂ : Type} [IsEmpty V₁] [IsEmpty V₂] :
    (unit (m := m) V₁).join (unit V₂) = unit (V₁ ⊕ V₂) := by
  rw [Charge.join, unit, unit, Measure.dirac_prod_dirac, Measure.map_dirac' measurable_joinMap]
  exact congrArg Measure.dirac (Prod.ext (Subsingleton.elim _ _) (mul_one _))

/-- A weight that is one keeps the unit. -/
theorem push_unit {V W : Type} [IsEmpty V] [IsEmpty W] (w : (W → Marked m) → ℝ) (hw : ∀ X, w X = 1)
    (f : (W → Marked m) → V → Marked m) : (unit W).push w f = unit V := by
  have h : (fun p : (W → Marked m) × ℤˣ => (f p.1, Charge.signOf (w p.1) * p.2)) =
      fun p => (isEmptyElim, p.2) := by
    funext p
    rw [hw, signOf_one, one_mul]
    exact Prod.ext (Subsingleton.elim _ _) rfl
  rw [Charge.push, h]
  simp only [hw, abs_one, ENNReal.ofReal_one]
  rw [show (fun _ : (W → Marked m) × ℤˣ => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one, unit,
    Measure.map_dirac' (measurable_const.prodMk measurable_snd)]
  rfl

end Phases

end HardSphereFluctuations.Proofs.Kinetic.DependentAux
