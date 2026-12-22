-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Dependent

@[expose] public section

/-!
# Integrals against charges

Lebesgue measure on phase points under a restriction of the labels, charges without mass on null sets of phase points,
and the integral `Charge.pair` against sums, products, images and weights.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ResummationAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Lebesgue measure on the phase points -/

instance finite_setoid (V : Type) [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun π : Setoid V => fun a b => π a b) fun π π' h => Setoid.ext fun a b => by
    exact iff_of_eq (congrFun (congrFun h a) b)

lemma phaseVolume_eq (V : Type) [Fintype V] : phaseVolume V = (volume : Measure (V → Phase)) := by
  unfold phaseVolume
  congr!

instance phaseVolume_sigmaFinite (V : Type) [Finite V] : SigmaFinite (phaseVolume V) := by
  let := Fintype.ofFinite V
  rw [phaseVolume_eq]
  infer_instance

lemma measurePreserving_comp_equiv {V W : Type} [Finite V] [Finite W] (e : W ≃ V) :
    MeasurePreserving (fun x : V → Phase => x ∘ e) (phaseVolume V) (phaseVolume W) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  rw [phaseVolume_eq, phaseVolume_eq]
  exact (volume_measurePreserving_piCongrLeft (fun _ : V => Phase) e).symm

/-- A restriction of the labels pulls null sets back to null sets. -/
lemma quasi_comp {V W : Type} [Finite V] [Finite W] {κ : W → V} (hκ : Function.Injective κ) :
    QuasiMeasurePreserving (fun x : V → Phase => x ∘ κ) (phaseVolume V) (phaseVolume W) := by
  classical
  let := Fintype.ofFinite V
  have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => Phase) fun l => l ∈ range κ)
      (phaseVolume V) ((phaseVolume {l // l ∈ range κ}).prod (phaseVolume {l // l ∉ range κ})) := by
    rw [phaseVolume_eq, phaseVolume_eq, phaseVolume_eq]
    exact volume_preserving_piEquivPiSubtypeProd (fun _ : V => Phase) fun l => l ∈ range κ
  exact ((measurePreserving_comp_equiv (Equiv.ofInjective κ hκ)).quasiMeasurePreserving.comp
    Measure.quasiMeasurePreserving_fst).comp h1.quasiMeasurePreserving

/-! ### Signs -/

scoped instance discrete_sign : DiscreteMeasurableSpace ℤˣ :=
  ⟨fun s => ⟨Units.val '' s, .of_discrete, preimage_image_eq s Units.val_injective⟩⟩

lemma abs_sign (s : ℤˣ) : |((s : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

lemma measurable_sign : Measurable fun s : ℤˣ => ((s : ℤ) : ℝ) := measurable_of_countable _

lemma measurable_signOf : Measurable Charge.signOf := by
  unfold Charge.signOf
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma abs_mul_signOf (x : ℝ) : |x| * ((Charge.signOf x : ℤ) : ℝ) = x := by
  unfold Charge.signOf
  split_ifs with h
  · rw [abs_of_neg h]; simp
  · rw [abs_of_nonneg (not_lt.1 h)]; simp

/-! ### Charges without mass on null sets of phase points -/

section Regular

variable {V : Type} [Finite V] {m : ℕ}

/-- The phase points of a null set of configurations have no mass. -/
def IsRegular (ν : Charge (V → Marked m)) : Prop := ν.map (fun p l => (p.1 l).1) ≪ phaseVolume V

omit [Finite V] in
lemma measurable_phases : Measurable fun (p : (V → Marked m) × ℤˣ) (l : V) => (p.1 l).1 := by
  fun_prop

lemma IsRegular.ae {ν : Charge (V → Marked m)} (hν : IsRegular ν) {P : (V → Phase) → Prop}
    (h : ∀ᵐ x ∂(phaseVolume V), P x) : ∀ᵐ p ∂ν, P fun l => (p.1 l).1 :=
  ae_of_ae_map measurable_phases.aemeasurable (hν.ae_le h)

lemma IsRegular.aemeasurable {ν : Charge (V → Marked m)} (hν : IsRegular ν) {β : Type*} [MeasurableSpace β]
    {F : (V → Phase) → β} (hF : AEMeasurable F (phaseVolume V)) : AEMeasurable (fun p => F fun l => (p.1 l).1) ν :=
  (hF.mono_ac hν).comp_measurable measurable_phases

/-- A test function agrees with a bounded measurable function. -/
lemma exists_measurable {φ : (V → Marked m) → ℝ} (hφ : IsTest φ) :
    ∃ φ' : (V → Marked m) → ℝ, Measurable φ' ∧ (∃ C, ∀ X, |φ' X| ≤ C) ∧
      ∀ᵐ x ∂(phaseVolume V), ∀ ρ : V → Rec m, φ (fun l => (x l, ρ l)) = φ' fun l => (x l, ρ l) := by
  obtain ⟨⟨C, hC⟩, φ', hφ', hae⟩ := hφ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => 0)
  refine ⟨fun X => max (-C) (min C (φ' X)), measurable_const.max (measurable_const.min hφ'), ⟨C, fun X => ?_⟩, ?_⟩
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hae] with x hx ρ
    have h := abs_le.1 (hC fun l => (x l, ρ l))
    rw [hx ρ] at h ⊢
    rw [min_eq_right h.2, max_eq_right h.1]

lemma IsRegular.ae_eq {ν : Charge (V → Marked m)} (hν : IsRegular ν) {φ φ' : (V → Marked m) → ℝ}
    (h : ∀ᵐ x ∂(phaseVolume V), ∀ ρ : V → Rec m, φ (fun l => (x l, ρ l)) = φ' fun l => (x l, ρ l)) :
    ∀ᵐ p ∂ν, φ p.1 = φ' p.1 := by
  filter_upwards [hν.ae h] with p hp
  exact hp fun l => (p.1 l).2

end Regular

/-! ### The integral against a charge -/

section Pair

variable {α β V V₁ V₂ : Type} [MeasurableSpace α] [MeasurableSpace β]

lemma pair_congr {ν : Charge α} {φ φ' : α → ℝ} (h : ∀ᵐ p ∂ν, φ p.1 = φ' p.1) : ν.pair φ = ν.pair φ' := by
  refine integral_congr_ae ?_
  filter_upwards [h] with p hp
  rw [hp]

lemma pair_zero (φ : α → ℝ) : (0 : Charge α).pair φ = 0 := integral_zero_measure _

lemma pair_smul (a : ℝ≥0∞) (ν : Charge α) (φ : α → ℝ) : Charge.pair (a • ν) φ = a.toReal * ν.pair φ :=
  integral_smul_measure _ _

lemma measurable_integrand {φ : α → ℝ} (hφ : Measurable φ) : Measurable fun p : α × ℤˣ => ((p.2 : ℤ) : ℝ) * φ p.1 :=
  (measurable_sign.comp measurable_snd).mul (hφ.comp measurable_fst)

lemma integrable_pair (ν : Charge α) [IsFiniteMeasure ν] {φ : α → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    Integrable (fun p : α × ℤˣ => ((p.2 : ℤ) : ℝ) * φ p.1) ν := by
  obtain ⟨C, hC⟩ := hb
  refine Integrable.of_bound (measurable_integrand hφ).aestronglyMeasurable C (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sign, one_mul]
  exact hC _

lemma pair_finset_sum {ι : Type*} (s : Finset ι) (ν : ι → Charge α) (hν : ∀ i ∈ s, IsFiniteMeasure (ν i)) {φ : α → ℝ}
    (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    Charge.pair (∑ i ∈ s, ν i) φ = ∑ i ∈ s, (ν i).pair φ :=
  integral_finsetSum_measure fun i hi => have := hν i hi; integrable_pair (ν i) hφ hb

lemma measurable_push_map {w : α → ℝ} {f : α → β} {ν : Charge α} (hw : AEMeasurable (fun p : α × ℤˣ => w p.1) ν)
    (hf : AEMeasurable (fun p : α × ℤˣ => f p.1) ν) :
    AEMeasurable (fun p : α × ℤˣ => (f p.1, Charge.signOf (w p.1) * p.2)) ν :=
  hf.prodMk ((measurable_signOf.comp_aemeasurable hw).mul measurable_snd.aemeasurable)

/-- The integral against a charge with a weight. -/
lemma pair_push {w : α → ℝ} {f : α → β} {ν : Charge α} (hw : AEMeasurable (fun p : α × ℤˣ => w p.1) ν)
    (hf : AEMeasurable (fun p : α × ℤˣ => f p.1) ν) {φ : β → ℝ} (hφ : Measurable φ) :
    (ν.push w f).pair φ = ν.pair fun X => w X * φ (f X) := by
  have hd : AEMeasurable (fun p : α × ℤˣ => ENNReal.ofReal |w p.1|) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable (measurable_norm.comp_aemeasurable hw)
  unfold Charge.push Charge.pair
  rw [integral_map ((measurable_push_map hw hf).mono_ac (withDensity_absolutelyContinuous _ _))
    (measurable_integrand hφ).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hd (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, Units.val_mul, Int.cast_mul]
  calc |w p.1| * (((Charge.signOf (w p.1) : ℤ) : ℝ) * ((p.2 : ℤ) : ℝ) * φ (f p.1))
      = (|w p.1| * ((Charge.signOf (w p.1) : ℤ) : ℝ)) * (((p.2 : ℤ) : ℝ) * φ (f p.1)) := by ring
    _ = ((p.2 : ℤ) : ℝ) * (w p.1 * φ (f p.1)) := by rw [abs_mul_signOf]; ring

lemma push_finite {w : α → ℝ} {f : α → β} {ν : Charge α} [IsFiniteMeasure ν] (hb : ∃ C, ∀ X, |w X| ≤ C) :
    IsFiniteMeasure (ν.push w f) := by
  obtain ⟨C, hC⟩ := hb
  have : IsFiniteMeasure (ν.withDensity fun p : α × ℤˣ => ENNReal.ofReal |w p.1|) := by
    refine isFiniteMeasure_withDensity ?_
    refine ((lintegral_mono fun p : α × ℤˣ => ENNReal.ofReal_le_ofReal (hC p.1)).trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  unfold Charge.push
  infer_instance

lemma measurable_join_map : Measurable fun p : ((V₁ → α) × ℤˣ) × (V₂ → α) × ℤˣ =>
    ((Sum.elim p.1.1 p.2.1 : V₁ ⊕ V₂ → α), p.1.2 * p.2.2) := by
  refine Measurable.prodMk (Measurable.of_eval fun l => ?_) (by fun_prop)
  cases l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- Fubini for the product of two charges. -/
lemma pair_join (ν₁ : Charge (V₁ → α)) (ν₂ : Charge (V₂ → α)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {φ : (V₁ ⊕ V₂ → α) → ℝ} (hφ : Measurable φ) (hb : ∃ C, ∀ X, |φ X| ≤ C) :
    (ν₁.join ν₂).pair φ = ν₁.pair fun x => ν₂.pair fun y => φ (Sum.elim x y) := by
  have hint : Integrable (fun p => ((p.2 : ℤ) : ℝ) * φ p.1) (ν₁.join ν₂) := by
    have : IsFiniteMeasure (ν₁.join ν₂) := by unfold Charge.join; infer_instance
    exact integrable_pair _ hφ hb
  unfold Charge.join at hint ⊢
  unfold Charge.pair
  rw [integral_map measurable_join_map.aemeasurable (measurable_integrand hφ).aestronglyMeasurable,
    integral_prod (fun p : ((V₁ → α) × ℤˣ) × (V₂ → α) × ℤˣ => (((p.1.2 * p.2.2 : ℤˣ) : ℤ) : ℝ) *
      φ (Sum.elim p.1.1 p.2.1)) (hint.comp_aemeasurable measurable_join_map.aemeasurable)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Units.val_mul, Int.cast_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  ring

lemma pair_relabel (e : V₁ ≃ V₂) (ν : Charge (V₁ → α)) {φ : (V₂ → α) → ℝ} (hφ : Measurable φ) :
    (Charge.relabel e ν).pair φ = ν.pair fun X => φ (X ∘ e.symm) := by
  unfold Charge.relabel Charge.pair
  rw [integral_map (by fun_prop) (measurable_integrand hφ).aestronglyMeasurable]

/-- The inner integral in `pair_join` is a bounded measurable function. -/
lemma measurable_pair_right (ν₂ : Charge (V₂ → α)) [IsFiniteMeasure ν₂] {φ : (V₁ ⊕ V₂ → α) → ℝ} (hφ : Measurable φ) :
    Measurable fun x : V₁ → α => ν₂.pair fun y => φ (Sum.elim x y) := by
  unfold Charge.pair
  refine (StronglyMeasurable.integral_prod_right (f := fun (x : V₁ → α) (p : (V₂ → α) × ℤˣ) =>
    ((p.2 : ℤ) : ℝ) * φ (Sum.elim x p.1)) ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  refine (measurable_sign.comp (measurable_snd.comp measurable_snd)).mul (hφ.comp (Measurable.of_eval fun l => ?_))
  cases l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

omit [MeasurableSpace α] in
lemma bounded_pair (ν : Charge β) [IsFiniteMeasure ν] {ψ : α → β → ℝ} (hb : ∃ C, ∀ x y, |ψ x y| ≤ C) :
    ∃ C, ∀ x, |ν.pair (ψ x)| ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C * ν.real univ, fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sign, one_mul]
  exact hC _ _

end Pair

end HardSphereFluctuations.Proofs.Kinetic.ResummationAux
