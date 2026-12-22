-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Expansion.Resummation.Blocks

@[expose] public section

/-!
# The expansion at time zero

The first factorial measures are absolutely continuous, and their densities are the sums over the partitions of the
products of the initial cumulants. A class with one label has the density `g_0 = c_1`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.ResummationAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### The initial factorial measures -/

section Factorial

variable {ε : ℝ} {f₀ : Vec3 → Vec3 → ℝ}

lemma ensemblePart_ac (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (N : ℕ) : ensemblePart ε f₀ N ≪ phaseVolume (Fin N) := by
  rw [phaseVolume_eq]
  exact Measure.smul_absolutelyContinuous.trans (Measure.smul_absolutelyContinuous.trans
    ((withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict))

lemma factorialMeasure_ac (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (n : ℕ) :
    factorialMeasure ε f₀ (fun _ z k => z k) n ≪ phaseVolume (Fin n) := by
  refine Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_sum_left fun N => ?_)
  rw [← Measure.sum_fintype]
  refine Measure.absolutelyContinuous_sum_left fun e => ?_
  have h := quasi_comp (V := Fin N) (W := Fin n) e.injective
  exact ((ensemblePart_ac ε f₀ N).map h.measurable).trans h.absolutelyContinuous

variable {V : Type} [Finite V]

lemma initialIntegral_congr {φ φ' : (V → Phase) → ℝ} (h : ∀ᵐ x ∂(phaseVolume V), φ x = φ' x) :
    initialIntegral ε f₀ V φ = initialIntegral ε f₀ V φ' :=
  integral_congr_ae ((factorialMeasure_ac ε f₀ _).ae_le
    ((measurePreserving_comp_equiv (Finite.equivFin V)).quasiMeasurePreserving.ae h))

omit [Finite V] in
lemma integral_factorial_cast {n n' : ℕ} (h : n = n') (w : V → Fin n) (φ : (V → Phase) → ℝ) :
    ∫ z, φ (fun l => z (Fin.cast h (w l))) ∂(factorialMeasure ε f₀ (fun _ z k => z k) n') =
      ∫ z, φ (fun l => z (w l)) ∂(factorialMeasure ε f₀ (fun _ z k => z k) n) := by
  subst h
  rfl

/-- The densities of the initial factorial measures on any finite set of labels. -/
lemma initialIntegral_eq {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} (hc : IsInitialCumulant ε f₀ c) {φ : (V → Phase) → ℝ}
    (hφ : Measurable φ) (hb : ∃ C, ∀ z, |φ z| ≤ C) :
    initialIntegral ε f₀ V φ = ∫ z, φ z * partitionSum c z ∂(phaseVolume V) := by
  obtain ⟨C, hC⟩ := hb
  have hcard : Nat.card V = Nat.card (Fin (Nat.card V)) := (Nat.card_fin _).symm
  let e : V ≃ Fin (Nat.card V) := ((Finite.equivFin V).trans (finCongr hcard)).trans
    (Finite.equivFin (Fin (Nat.card V))).symm
  have h1 := hc.expansion (Nat.card V) (fun y => φ fun l => y (e l)) (hφ.comp (by fun_prop)) ⟨C, fun z => hC _⟩
  have h2 : initialIntegral ε f₀ (Fin (Nat.card V)) (fun y => φ fun l => y (e l)) = initialIntegral ε f₀ V φ := by
    unfold initialIntegral
    rw [← integral_factorial_cast hcard (Finite.equivFin V) φ]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [e]
    congr 1
    funext l
    simp
  rw [← h2, h1, ← phaseVolume_eq, ← integral_comp_equiv e.symm]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_def, e.symm_apply_apply]
  congr 1
  exact partitionSum_equiv hc.symmetric e.symm z

end Factorial

/-! ### The density of one label -/

section Data

variable {m : ℕ} {ε T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {Γ L : ℕ} {g : ℕ → Phase → ℝ} {c : ∀ h : ℕ, (Fin h → Phase) → ℝ}

lemma integrable_onLabels {V : Type} [Finite V] (hc : ∀ h, Integrable (c h)) :
    Integrable (fun z : V → Phase => onLabels c z) (phaseVolume V) := by
  have h := hc (Nat.card V)
  rw [← phaseVolume_eq] at h
  exact (measurePreserving_comp_equiv (Finite.equivFin V).symm).integrable_comp_of_integrable h

lemma integrable_unit {F : Phase → ℝ} (hF : Integrable F) :
    Integrable (fun y : Unit → Phase => F (y ())) (phaseVolume Unit) := by
  rw [phaseVolume_eq]
  exact (volume_preserving_funUnique Unit Phase).integrable_comp_of_integrable hF

/-- `g_0 = c_1` almost everywhere. -/
lemma factor_zero_ae (hD : IsExpansionData ε T f₀ Γ L g c) :
    ∀ᵐ y ∂(phaseVolume Unit), g 0 (y ()) = onLabels c y := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (integrable_unit (hD.integrable_factor 0 (Nat.zero_le _)))
    (integrable_onLabels hD.integrable_cumulant) fun s hs _ => ?_
  classical
  let φ : Phase → ℝ := fun z => s.indicator (fun _ => 1) fun _ : Unit => z
  have hφ : Measurable φ := (measurable_const.indicator hs).comp (by fun_prop)
  have hφb : ∀ z, |φ z| ≤ 1 := fun z => by
    simp only [φ, indicator]
    split_ifs <;> simp
  have h1 := hD.independent.2.1 φ hφ ⟨1, hφb⟩
  rw [initialIntegral_eq (φ := fun y : Unit → Phase => φ (y ())) hD.cumulant (hφ.comp (measurable_pi_apply ()))
    ⟨1, fun z => hφb _⟩] at h1
  rw [← integral_indicator hs, ← integral_indicator hs, integral_phaseVolume_unit]
  calc ∫ z : Phase, s.indicator (fun y : Unit → Phase => g 0 (y ())) (fun _ => z) = ∫ z, g 0 z * φ z := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [φ, indicator]
        split_ifs <;> simp
    _ = _ := h1
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have hy : (fun _ : Unit => y ()) = y := rfl
        simp only [φ, indicator, hy, partitionSum_unit hD.cumulant.symmetric]
        split_ifs <;> simp

/-- The density with `g_0` for the classes with one label is the density of the cumulants. -/
lemma blockDensity_ae (hD : IsExpansionData ε T f₀ Γ L g c) (V : Type) [Finite V] :
    ∀ᵐ z ∂(phaseVolume V), ∀ π : Setoid V,
      blockDensity (fun _ => g 0) c π z = ∏ᶠ q : Quotient π, onLabels c fun l : ClassOf π q => z l := by
  have h : ∀ᵐ z ∂(phaseVolume V), ∀ l : V, g 0 (z l) = onLabels c fun _ : Unit => z l :=
    ae_all_iff.2 fun l => (quasi_comp (κ := fun _ : Unit => l) fun _ _ _ => rfl).ae (factor_zero_ae hD)
  filter_upwards [h] with z hz π
  unfold blockDensity
  refine finprod_congr fun q => ?_
  split_ifs with hs
  · obtain ⟨l, hl⟩ : Nonempty (ClassOf π q) := by
      induction q using Quotient.inductionOn with
      | h a => exact ⟨⟨a, rfl⟩⟩
    rw [finprod_eq_single _ (⟨l, hl⟩ : ClassOf π q) fun k hk => absurd (Subsingleton.elim _ _) hk,
      onLabels_single hD.cumulant.symmetric ⟨l, hl⟩]
    exact hz l
  · rfl

end Data

/-! ### The dependent part at time zero -/

section Start

variable {V : Type} {m : ℕ}

/-- The states at time zero. -/
noncomputable def startState (mk : V → Bool) (z : V → Phase) : V → Marked m :=
  dropRecords mk fun l => (z l, firstRecord (z l))

lemma measurable_norm3 : Measurable norm3 := by
  unfold norm3 normSq3 dot3
  fun_prop

lemma measurable_startState (mk : V → Bool) : Measurable (startState mk : (V → Phase) → V → Marked m) := by
  refine (measurable_dropRecords mk).comp (Measurable.of_eval fun l => ?_)
  have h : Measurable fun z : V → Phase => norm3 (z l).2 := measurable_norm3.comp (by fun_prop)
  exact (measurable_pi_apply l).prodMk ((Measurable.of_eval fun _ => measurable_pi_apply l).prodMk (h.prodMk measurable_const))

variable [Finite V] {c : ∀ h : ℕ, (Fin h → Phase) → ℝ} {g : Phase → ℝ}

/-- The integral against the dependent part at time zero. -/
lemma pair_initialCharge (hg : Measurable g) (hc : ∀ h, Measurable (c h)) {mk : V → Bool} {π : Setoid V}
    (h : ¬ ∃ l, mk l = false ∧ IsAlone π l) {φ : (V → Marked m) → ℝ} (hφ : Measurable φ) :
    (initialCharge g c V mk π).pair φ =
      ∫ z, blockDensity (fun _ => g) c π z * φ (startState mk z) ∂(phaseVolume V) := by
  have hm := measurable_blockDensity (V := V) (fun _ => hg) hc π
  have hd : Measurable fun z : V → Phase => ENNReal.ofReal |blockDensity (fun _ => g) c π z| :=
    ENNReal.measurable_ofReal.comp (measurable_norm.comp hm)
  have hF : Measurable fun z : V → Phase =>
      ((startState mk z : V → Marked m), Charge.signOf (blockDensity (fun _ => g) c π z)) :=
    (measurable_startState mk).prodMk (measurable_signOf.comp hm)
  have hdef : (initialCharge g c V mk π : Charge (V → Marked m)) =
      ((phaseVolume V).withDensity fun z => ENNReal.ofReal |blockDensity (fun _ => g) c π z|).map fun z =>
        (startState mk z, Charge.signOf (blockDensity (fun _ => g) c π z)) := ite_eq_right h
  rw [hdef]
  unfold Charge.pair
  rw [integral_map hF.aemeasurable (measurable_integrand hφ).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  rw [← mul_assoc, abs_mul_signOf]

lemma initialCharge_zero {mk : V → Bool} {π : Setoid V} (h : ∃ l, mk l = false ∧ IsAlone π l) :
    (initialCharge g c V mk π : Charge (V → Marked m)) = 0 := ite_eq_left h

/-- The density is integrable if the charge with all flags is finite. -/
lemma integrable_blockDensity (hg : Measurable g) (hc : ∀ h, Measurable (c h)) (π : Setoid V)
    (hfin : IsFiniteMeasure (initialCharge g c V (fun _ => true) π : Charge (V → Marked m))) :
    Integrable (blockDensity (fun _ => g) c π) (phaseVolume V) := by
  have hm := measurable_blockDensity (V := V) (fun _ => hg) hc π
  have hF : Measurable fun z : V → Phase =>
      ((startState (fun _ => true) z : V → Marked m), Charge.signOf (blockDensity (fun _ => g) c π z)) :=
    (measurable_startState _).prodMk (measurable_signOf.comp hm)
  have hdef : (initialCharge g c V (fun _ => true) π : Charge (V → Marked m)) =
      ((phaseVolume V).withDensity fun z => ENNReal.ofReal |blockDensity (fun _ => g) c π z|).map fun z =>
        (startState (fun _ => true) z, Charge.signOf (blockDensity (fun _ => g) c π z)) :=
    ite_eq_right fun ⟨_, h, _⟩ => Bool.noConfusion h
  have h := hfin.measure_univ_lt_top
  rw [hdef, Measure.map_apply hF MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs] using h

end Start

end HardSphereFluctuations.Proofs.Kinetic.ResummationAux
