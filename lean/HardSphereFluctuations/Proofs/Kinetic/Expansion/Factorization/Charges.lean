-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Marked

@[expose] public section

/-!
# Weighted images and products of charges

A weighted image of a product is the product of the weighted images if the weight is a product and the map acts on both
factors separately. All identities are tested with the integral of a measurable function.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorizationAux

open scoped ENNReal
open MeasureTheory Set Filter

/-! ### Signs -/

theorem measurableSet_units (s : Set ℤˣ) : MeasurableSet s :=
  ⟨Units.val '' s, MeasurableSet.of_discrete, preimage_image_eq _ Units.val_injective⟩

instance : DiscreteMeasurableSpace ℤˣ := ⟨measurableSet_units⟩

theorem measurable_mulSign : Measurable fun p : ℤˣ × ℤˣ => p.1 * p.2 := measurable_of_countable _

theorem measurable_signOf : Measurable Charge.signOf := by
  unfold Charge.signOf
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

theorem signOf_mul {x y : ℝ} (h : x * y ≠ 0) : Charge.signOf (x * y) = Charge.signOf x * Charge.signOf y := by
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.1 h
  unfold Charge.signOf
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · simp [hx, hy, (mul_pos_of_neg_of_neg hx hy).not_gt]
  · simp [hx, hy.not_gt, mul_neg_of_neg_of_pos hx hy]
  · simp [hx.not_gt, hy, mul_neg_of_pos_of_neg hx hy]
  · simp [hx.not_gt, hy.not_gt, (mul_pos hx hy).not_gt]

/-! ### Weighted images -/

variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

section Push

variable {ν : Charge α} {w : α → ℝ} {f : α → β}

theorem density_aemeasurable (hw : AEMeasurable (fun p : α × ℤˣ => w p.1) ν) :
    AEMeasurable (fun p : α × ℤˣ => ENNReal.ofReal |w p.1|) ν :=
  (continuous_abs.measurable.comp_aemeasurable hw).ennreal_ofReal

theorem image_aemeasurable (hw : AEMeasurable (fun p : α × ℤˣ => w p.1) ν)
    (hf : AEMeasurable (fun p : α × ℤˣ => f p.1) ν) :
    AEMeasurable (fun p : α × ℤˣ => (f p.1, Charge.signOf (w p.1) * p.2)) ν :=
  hf.prodMk (measurable_mulSign.comp_aemeasurable
    ((measurable_signOf.comp_aemeasurable hw).prodMk measurable_snd.aemeasurable))

theorem integrand_aemeasurable (hw : AEMeasurable (fun p : α × ℤˣ => w p.1) ν)
    (hf : AEMeasurable (fun p : α × ℤˣ => f p.1) ν) {φ : β × ℤˣ → ℝ≥0∞} (hφ : Measurable φ) :
    AEMeasurable (fun p : α × ℤˣ => ENNReal.ofReal |w p.1| * φ (f p.1, Charge.signOf (w p.1) * p.2)) ν :=
  (density_aemeasurable hw).mul (hφ.comp_aemeasurable (image_aemeasurable hw hf))

theorem lintegral_push (hw : AEMeasurable (fun p : α × ℤˣ => w p.1) ν) (hf : AEMeasurable (fun p : α × ℤˣ => f p.1) ν)
    {φ : β × ℤˣ → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ y, φ y ∂(ν.push w f) =
      ∫⁻ p, ENNReal.ofReal |w p.1| * φ (f p.1, Charge.signOf (w p.1) * p.2) ∂ν := by
  have hG := image_aemeasurable hw hf
  have hφG : AEMeasurable (fun p : α × ℤˣ => φ (f p.1, Charge.signOf (w p.1) * p.2)) ν := hφ.comp_aemeasurable hG
  unfold Charge.push
  rw [lintegral_map' hφ.aemeasurable (hG.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ (density_aemeasurable hw) hφG]
  rfl

/-- The weighted image of an image. -/
theorem push_map {g : α → γ} (hg : Measurable g) {w' : γ → ℝ} {f' : γ → β}
    (hw : AEMeasurable (fun p : α × ℤˣ => w p.1) ν) (hf : AEMeasurable (fun p : α × ℤˣ => f p.1) ν)
    (hw' : AEMeasurable (fun p : γ × ℤˣ => w' p.1) (ν.map fun p => (g p.1, p.2)))
    (hf' : AEMeasurable (fun p : γ × ℤˣ => f' p.1) (ν.map fun p => (g p.1, p.2)))
    (hwe : ∀ᵐ p ∂ν, w' (g p.1) = w p.1) (hfe : ∀ X, f' (g X) = f X) :
    Charge.push (ν.map fun p => (g p.1, p.2)) w' f' = ν.push w f := by
  have hG : Measurable fun p : α × ℤˣ => (g p.1, p.2) := (hg.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_push hw' hf' hφ, lintegral_push hw hf hφ,
    lintegral_map' (integrand_aemeasurable hw' hf' hφ) hG.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hwe] with p hp
  simp only [hp, hfe]

/-- The image of a weighted image. -/
theorem map_push {g : β → γ} (hg : Measurable g) (hw : AEMeasurable (fun p : α × ℤˣ => w p.1) ν)
    (hf : AEMeasurable (fun p : α × ℤˣ => f p.1) ν) :
    (ν.push w f).map (fun p => (g p.1, p.2)) = ν.push w fun X => g (f X) := by
  have hG : Measurable fun p : β × ℤˣ => (g p.1, p.2) := (hg.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hφG : Measurable fun p : β × ℤˣ => φ (g p.1, p.2) := hφ.comp hG
  have hgf : AEMeasurable (fun p : α × ℤˣ => g (f p.1)) ν := hg.comp_aemeasurable hf
  rw [lintegral_map hφ hG, lintegral_push hw hf hφG, lintegral_push hw hgf hφ]

/-- The weight is zero almost everywhere. -/
theorem push_eq_zero (hw : ∀ᵐ p ∂ν, w p.1 = 0) : ν.push w f = 0 := by
  unfold Charge.push
  have h : (ν.withDensity fun p => ENNReal.ofReal |w p.1|) = 0 := by
    rw [← withDensity_zero (μ := ν)]
    refine withDensity_congr_ae ?_
    filter_upwards [hw] with p hp
    simp [hp]
  rw [h, Measure.map_zero]

theorem push_finite [IsFiniteMeasure ν] {C : ℝ} (hC : ∀ X, |w X| ≤ C) : IsFiniteMeasure (ν.push w f) := by
  have : IsFiniteMeasure (ν.withDensity fun p => ENNReal.ofReal |w p.1|) := by
    refine isFiniteMeasure_withDensity ?_
    refine ((lintegral_mono fun p : α × ℤˣ => ENNReal.ofReal_le_ofReal (hC p.1)).trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  unfold Charge.push
  infer_instance

end Push

/-! ### Products -/

section Join

variable {V₁ V₂ W₁ W₂ : Type}

theorem measurable_joinMap : Measurable fun p : ((V₁ → α) × ℤˣ) × ((V₂ → α) × ℤˣ) =>
    ((Sum.elim p.1.1 p.2.1 : V₁ ⊕ V₂ → α), p.1.2 * p.2.2) := by
  refine Measurable.prodMk (Measurable.of_eval ?_) ?_
  · rintro (a | a)
    · exact (measurable_pi_apply a).comp (measurable_fst.comp measurable_fst)
    · exact (measurable_pi_apply a).comp (measurable_fst.comp measurable_snd)
  · exact measurable_mulSign.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

theorem lintegral_join (ν₁ : Charge (V₁ → α)) (ν₂ : Charge (V₂ → α)) [SFinite ν₂] {φ : (V₁ ⊕ V₂ → α) × ℤˣ → ℝ≥0∞}
    (hφ : Measurable φ) : ∫⁻ y, φ y ∂(ν₁.join ν₂) =
      ∫⁻ p₁, ∫⁻ p₂, φ (Sum.elim p₁.1 p₂.1, p₁.2 * p₂.2) ∂ν₂ ∂ν₁ := by
  have hφJ : Measurable fun p : ((V₁ → α) × ℤˣ) × ((V₂ → α) × ℤˣ) =>
      φ (Sum.elim p.1.1 p.2.1, p.1.2 * p.2.2) := hφ.comp measurable_joinMap
  unfold Charge.join
  rw [lintegral_map hφ measurable_joinMap, lintegral_prod _ hφJ.aemeasurable]

theorem join_weight (x y : ℝ) (s s' : ℤˣ) (Φ : ℤˣ → ℝ≥0∞) :
    ENNReal.ofReal |x * y| * Φ (Charge.signOf (x * y) * (s * s')) =
      ENNReal.ofReal |x| * (ENNReal.ofReal |y| * Φ (Charge.signOf x * s * (Charge.signOf y * s'))) := by
  by_cases h : x * y = 0
  · rcases mul_eq_zero.1 h with rfl | rfl <;> simp
  · rw [signOf_mul h, abs_mul, ENNReal.ofReal_mul (abs_nonneg x), mul_assoc, mul_mul_mul_comm]

/-- **The weighted image of a product.** -/
theorem push_join {ν₁ : Charge (W₁ → α)} {ν₂ : Charge (W₂ → α)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {w : (W₁ ⊕ W₂ → α) → ℝ} {w₁ : (W₁ → α) → ℝ} {w₂ : (W₂ → α) → ℝ} {f : (W₁ ⊕ W₂ → α) → V₁ ⊕ V₂ → β}
    {f₁ : (W₁ → α) → V₁ → β} {f₂ : (W₂ → α) → V₂ → β}
    (hw : AEMeasurable (fun p : (W₁ ⊕ W₂ → α) × ℤˣ => w p.1) (ν₁.join ν₂))
    (hf : AEMeasurable (fun p : (W₁ ⊕ W₂ → α) × ℤˣ => f p.1) (ν₁.join ν₂))
    (hw₁ : AEMeasurable (fun p : (W₁ → α) × ℤˣ => w₁ p.1) ν₁) (hf₁ : AEMeasurable (fun p : (W₁ → α) × ℤˣ => f₁ p.1) ν₁)
    (hw₂ : AEMeasurable (fun p : (W₂ → α) × ℤˣ => w₂ p.1) ν₂) (hf₂ : AEMeasurable (fun p : (W₂ → α) × ℤˣ => f₂ p.1) ν₂)
    (hwe : ∀ᵐ p ∂(ν₁.join ν₂), w p.1 = w₁ (fun k => p.1 (.inl k)) * w₂ fun k => p.1 (.inr k))
    (hfe : ∀ X, f X = Sum.elim (f₁ fun k => X (.inl k)) (f₂ fun k => X (.inr k))) :
    (ν₁.join ν₂).push w f = (ν₁.push w₁ f₁).join (ν₂.push w₂ f₂) := by
  have hs : SFinite (ν₂.push w₂ f₂) := by
    unfold Charge.push
    infer_instance
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hm : Measurable fun y₁ : (V₁ → β) × ℤˣ =>
      ∫⁻ y₂, φ (Sum.elim y₁.1 y₂.1, y₁.2 * y₂.2) ∂(ν₂.push w₂ f₂) :=
    (hφ.comp measurable_joinMap).lintegral_prod_right'
  have hm' : ∀ y₁ : (V₁ → β) × ℤˣ,
      Measurable fun y₂ : (V₂ → β) × ℤˣ => φ (Sum.elim y₁.1 y₂.1, y₁.2 * y₂.2) := fun y₁ =>
    (hφ.comp measurable_joinMap).comp measurable_prodMk_left
  rw [lintegral_push hw hf hφ, lintegral_join _ _ hφ, lintegral_push hw₁ hf₁ hm]

  have hint := integrand_aemeasurable hw hf hφ
  unfold Charge.join at hint hwe ⊢
  have hint' := hint.comp_measurable measurable_joinMap
  rw [lintegral_map' hint measurable_joinMap.aemeasurable]
  have heq : ∀ᵐ p ∂(ν₁.prod ν₂), ENNReal.ofReal |w (Sum.elim p.1.1 p.2.1)| *
      φ (f (Sum.elim p.1.1 p.2.1), Charge.signOf (w (Sum.elim p.1.1 p.2.1)) * (p.1.2 * p.2.2)) =
        ENNReal.ofReal |w₁ p.1.1| * (ENNReal.ofReal |w₂ p.2.1| *
          φ (Sum.elim (f₁ p.1.1) (f₂ p.2.1), Charge.signOf (w₁ p.1.1) * p.1.2 * (Charge.signOf (w₂ p.2.1) * p.2.2))) := by
    filter_upwards [ae_of_ae_map measurable_joinMap.aemeasurable hwe] with p hp
    simp only [Sum.elim_inl, Sum.elim_inr] at hp
    rw [hp, hfe]
    exact join_weight _ _ _ _ fun s => φ (Sum.elim (f₁ p.1.1) (f₂ p.2.1), s)
  rw [lintegral_congr_ae heq, lintegral_prod _ (hint'.congr heq)]
  refine lintegral_congr fun p₁ => ?_
  rw [lintegral_push hw₂ hf₂ (hm' (f₁ p₁.1, Charge.signOf (w₁ p₁.1) * p₁.2)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end Join

end HardSphereFluctuations.Proofs.Kinetic.FactorizationAux
