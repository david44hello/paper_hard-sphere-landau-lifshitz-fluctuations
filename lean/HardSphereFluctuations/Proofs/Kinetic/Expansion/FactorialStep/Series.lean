-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Ensemble
public import HardSphereFluctuations.Proofs.Kinetic.Expansion.FactorialStep.Caps

@[expose] public section

/-!
# Integrals of the factorial measures as series

The integral of a test function against the factorial measure is the sum over the number `N` of the particles and over the
injections of the labels into the particles. The records are measurable up to null sets, and their phase points pull null
sets back to null sets.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter EnsembleAux

/-- What the series needs from the records. -/
structure IsRegularRecord {m : ℕ} (ρ : RecordRule (Marked m)) : Prop where
  aemeasurable : ∀ N, AEMeasurable (fun z : Fin N → Phase => ρ N z)
  null : ∀ N, (volume : Measure (Fin N → Phase)).map (fun z k => (ρ N z k).1) ≪ volume

theorem measurable_phases {V : Type} [Finite V] {m : ℕ} : Measurable fun (Y : V → Marked m) l => (Y l).1 :=
  Measurable.of_eval fun l => (measurable_pi_apply l).fst

theorem measurable_relabel {ι κ α : Type*} [MeasurableSpace α] (g : κ → ι) : Measurable fun (y : ι → α) k => y (g k) :=
  Measurable.of_eval fun k => measurable_pi_apply (g k)

section Pullback

variable {V : Type} [Finite V] {m : ℕ} {ρ : RecordRule (Marked m)} {ε : ℝ} {f₀ : Vec3 → Vec3 → ℝ}

theorem ensemblePart_ac (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (N : ℕ) :
    ensemblePart ε f₀ N ≪ (volume : Measure (Fin N → Phase)) :=
  (ensemblePart_absolutelyContinuous ε f₀ N).trans Measure.absolutelyContinuous_restrict

/-- A property of almost all phase points holds for the phase points of the records. -/
theorem ae_state (hρ : IsRegularRecord ρ) {N : ℕ} {g : V → Fin N} (hg : Function.Injective g) {p : (V → Phase) → Prop}
    (hp : ∀ᵐ x ∂(phaseVolume V), p x) : ∀ᵐ z ∂(ensemblePart ε f₀ N), p fun l => (ρ N z (g l)).1 := by
  refine (ensemblePart_ac ε f₀ N).ae_le ?_
  have h1 : ∀ᵐ x ∂(volume : Measure (Fin N → Phase)), p fun l => x (g l) := by
    rw [← phaseVolume_eq]
    exact ae_comp hg hp
  exact ae_of_ae_map (measurable_phases.comp_aemeasurable (hρ.aemeasurable N)) ((hρ.null N).ae_le h1)

omit [Finite V] in
theorem state_aemeasurable (hρ : IsRegularRecord ρ) {N : ℕ} (g : V → Fin N) :
    AEMeasurable (fun z l => ρ N z (g l)) (ensemblePart ε f₀ N) :=
  (measurable_relabel g).comp_aemeasurable ((hρ.aemeasurable N).mono_ac (ensemblePart_ac ε f₀ N))

/-- A test function of the records is almost everywhere a measurable function of the records. -/
theorem test_ae_eq (hρ : IsRegularRecord ρ) {ψ ψ' : (V → Marked m) → ℝ}
    (h : ∀ᵐ x ∂(phaseVolume V), ∀ r : V → Rec m, ψ (fun l => (x l, r l)) = ψ' fun l => (x l, r l)) {N : ℕ} {g : V → Fin N}
    (hg : Function.Injective g) :
    ∀ᵐ z ∂(ensemblePart ε f₀ N), ψ (fun l => ρ N z (g l)) = ψ' fun l => ρ N z (g l) := by
  filter_upwards [ae_state hρ hg h] with z hz
  exact hz fun l => (ρ N z (g l)).2

theorem test_aestronglyMeasurable (hρ : IsRegularRecord ρ) {ψ : (V → Marked m) → ℝ} (hψ : IsTest ψ) {N : ℕ}
    {g : V → Fin N} (hg : Function.Injective g) :
    AEStronglyMeasurable (fun z => ψ fun l => ρ N z (g l)) (ensemblePart ε f₀ N) := by
  obtain ⟨ψ', hm, h⟩ := hψ.2
  exact ((hm.comp_aemeasurable (state_aemeasurable hρ g)).aestronglyMeasurable).congr
    ((test_ae_eq hρ h hg).mono fun _ hz => hz.symm)

/-- The same under the image measure. -/
theorem test_aestronglyMeasurable_map (hρ : IsRegularRecord ρ) {ψ : (V → Marked m) → ℝ} (hψ : IsTest ψ) {N : ℕ}
    {g : V → Fin N} (hg : Function.Injective g) :
    AEStronglyMeasurable ψ ((ensemblePart ε f₀ N).map fun z l => ρ N z (g l)) := by
  obtain ⟨ψ', hm, h⟩ := hψ.2
  refine hm.aestronglyMeasurable.congr ?_
  have hF := state_aemeasurable (ε := ε) (f₀ := f₀) hρ g
  have hac : ((ensemblePart ε f₀ N).map fun z l => ρ N z (g l)).map (fun Y l => (Y l).1) ≪ phaseVolume V := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_phases.aemeasurable hF]
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have h1 : ∀ᵐ x ∂(phaseVolume V), x ∉ A := measure_eq_zero_iff_ae_notMem.1 h0
    have h2 : ∀ᵐ z ∂(ensemblePart ε f₀ N), (fun l => (ρ N z (g l)).1) ∉ A :=
      ae_state hρ hg (p := fun x => x ∉ A) h1
    rw [Measure.map_apply_of_aemeasurable (measurable_phases.comp_aemeasurable hF) hA]
    exact measure_eq_zero_iff_ae_notMem.2 h2
  have h' := ae_of_ae_map measurable_phases.aemeasurable (hac.ae_le h)
  filter_upwards [h'] with Y hY
  exact (hY fun l => (Y l).2).symm

theorem ensemblePart_univ_le {β T : ℝ} {f : ℝ → Vec3 → Vec3 → ℝ} (hf : IsRegularBoltzmannFlow β T f₀ f) (hε : 0 < ε)
    (N : ℕ) : ensemblePart ε f₀ N univ ≤ 1 := by
  have := grandCanonicalLaw_isProbabilityMeasure hf hε
  have h1 := Measure.le_iff'.1 (Measure.le_sum (fun N : ℕ => (ensemblePart ε f₀ N).map (Sigma.mk N)) N) univ
  rw [Measure.map_apply (measurableEmbedding_mk N).measurable MeasurableSet.univ, preimage_univ] at h1
  exact h1.trans (measure_univ (μ := grandCanonicalLaw ε f₀)).le

theorem test_integrable {β T : ℝ} {f : ℝ → Vec3 → Vec3 → ℝ} (hf : IsRegularBoltzmannFlow β T f₀ f) (hε : 0 < ε)
    (hρ : IsRegularRecord ρ) {ψ : (V → Marked m) → ℝ} (hψ : IsTest ψ) {N : ℕ} {g : V → Fin N}
    (hg : Function.Injective g) : Integrable (fun z => ψ fun l => ρ N z (g l)) (ensemblePart ε f₀ N) := by
  have : IsFiniteMeasure (ensemblePart ε f₀ N) := ⟨(ensemblePart_univ_le hf hε N).trans_lt ENNReal.one_lt_top⟩
  obtain ⟨C, hC⟩ := hψ.1
  exact Integrable.of_bound (test_aestronglyMeasurable hρ hψ hg) C (ae_of_all _ fun z => hC _)

end Pullback

/-! ### The series -/

section Series

variable {m : ℕ} {ρ : RecordRule (Marked m)} {ε β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

theorem isTest_relabel {V V' : Type} [Finite V] [Finite V'] (e : V' ≃ V) {ψ : (V' → Marked m) → ℝ} (hψ : IsTest ψ) :
    IsTest fun Y : V → Marked m => ψ fun l => Y (e l) := by
  obtain ⟨⟨C, hC⟩, ψ', hm, h⟩ := hψ
  refine ⟨⟨C, fun Y => hC _⟩, fun Y => ψ' fun l => Y (e l), hm.comp (measurable_relabel _), ?_⟩
  filter_upwards [ae_comp e.injective h] with x hx r
  exact hx fun l => r (e l)

/-- The integral against the factorial measure as a series over the number of the particles. -/
theorem hasSum_factorial (hf : IsRegularBoltzmannFlow β T f₀ f) (hε : 0 < ε) (hρ : IsRegularRecord ρ) {V : Type}
    [Fintype V] {ψ : (V → Marked m) → ℝ} (hψ : IsTest ψ) :
    HasSum (fun N => ∑ e : V ↪ Fin N, ∫ z, ψ (fun l => ρ N z (e l)) ∂(ensemblePart ε f₀ N))
      (activity ε ^ Nat.card V *
        ∫ y, ψ (fun l => y (Finite.equivFin V l)) ∂(factorialMeasure ε f₀ ρ (Nat.card V))) := by
  set r := Nat.card V
  set Ψ : (Fin r → Marked m) → ℝ := fun y => ψ fun l => y (Finite.equivFin V l) with hΨ
  have hΨt : IsTest Ψ := isTest_relabel (Finite.equivFin V) hψ
  let ν : ℕ → Measure (Fin r → Marked m) := fun N => ∑ e : Fin r ↪ Fin N, (ensemblePart ε f₀ N).map fun z k => ρ N z (e k)
  have hact : 0 < activity ε ^ r := pow_pos (activity_pos hε) r
  have hfac : factorialMeasure ε f₀ ρ r = (ENNReal.ofReal (activity ε ^ r))⁻¹ • Measure.sum ν := rfl
  have hle := factorialMeasure_univ_le hf hε ρ (fun N k => (measurable_pi_apply k).comp_aemeasurable
    ((hρ.aemeasurable N).mono_ac (ensemblePart_ac ε f₀ N))) r
  have hfin : IsFiniteMeasure (Measure.sum ν) := by
    refine ⟨lt_top_iff_ne_top.2 fun htop => ?_⟩
    rw [hfac, Measure.smul_apply, htop, smul_eq_mul, ENNReal.mul_top (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)] at hle
    exact absurd hle (by simp)
  have hmeas : AEStronglyMeasurable Ψ (Measure.sum ν) := by
    refine aestronglyMeasurable_sum_measure_iff.2 fun N => ?_
    change AEStronglyMeasurable Ψ (∑ e : Fin r ↪ Fin N, _)
    rw [← Measure.sum_fintype]
    exact aestronglyMeasurable_sum_measure_iff.2 fun e => test_aestronglyMeasurable_map hρ hΨt e.injective
  obtain ⟨C, hC⟩ := hΨt.1
  have hint : Integrable Ψ (Measure.sum ν) := Integrable.of_bound hmeas C (ae_of_all _ hC)
  have hsum := hasSum_integral_measure hint
  have hval : ∫ y, Ψ y ∂(Measure.sum ν) = activity ε ^ r * ∫ y, Ψ y ∂(factorialMeasure ε f₀ ρ r) := by
    rw [hfac, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hact.le, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hact.ne', one_mul]
  rw [← hval]
  convert hsum using 2 with N
  have hN : Integrable Ψ (∑ e : Fin r ↪ Fin N, (ensemblePart ε f₀ N).map fun z k => ρ N z (e k)) :=
    hint.mono_measure (Measure.le_sum ν N)
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.1 hN)]
  refine Fintype.sum_equiv (Equiv.embeddingCongr (Finite.equivFin V) (Equiv.refl _)) _ _ fun e => ?_
  rw [integral_map (state_aemeasurable hρ _) (test_aestronglyMeasurable_map hρ hΨt (Function.Embedding.injective _))]
  simp [hΨ, Equiv.embeddingCongr]

end Series

end HardSphereFluctuations.Proofs.Kinetic.FactorialStepAux
