-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Ensemble
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

@[expose] public section

/-!
# Factorial cumulants as signed measures

The integral against a factorial cumulant is the signed sum of the integrals against the products over partitions.
The image of a cumulant under a function of the records is the cumulant of the image.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantsAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Signed measures -/

section Signed

variable {α α' : Type*} [MeasurableSpace α] [MeasurableSpace α']

theorem toSigned_eq (m : Measure α) [h : IsFiniteMeasure m] : toSigned m = m.toSignedMeasure := by
  unfold toSigned
  rw [dite_eq_left h]

theorem toSigned_map (m : Measure α) [IsFiniteMeasure m] {φ : α → α'} (hφ : Measurable φ) :
    toSigned (m.map φ) = (toSigned m).map φ := by
  rw [toSigned_eq, toSigned_eq]
  ext s hs
  rw [Measure.toSignedMeasure_apply_measurable hs, VectorMeasure.map_apply _ hφ hs,
    Measure.toSignedMeasure_apply_measurable (hφ hs), measureReal_def, measureReal_def, Measure.map_apply hφ hs]

theorem totalVariation_map_le (c : SignedMeasure α) (φ : α → α') :
    SignedMeasure.totalVariation (c.map φ) ≤ c.totalVariation.map φ := by
  rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.variation_map_le

theorem signedIntegral_eq_integral (c : SignedMeasure α) {h : α → ℝ} (hh : Integrable h c.totalVariation) :
    signedIntegral c h = VectorMeasure.integral c h (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
  have hp : Integrable h c.toJordanDecomposition.posPart :=
    hh.mono_measure (Measure.le_add_right le_rfl)
  have hn : Integrable h c.toJordanDecomposition.negPart :=
    hh.mono_measure (Measure.le_add_left le_rfl)
  have hc : c = c.toJordanDecomposition.posPart.toSignedMeasure -
      c.toJordanDecomposition.negPart.toSignedMeasure :=
    c.toSignedMeasure_toJordanDecomposition.symm
  conv_rhs => rw [hc]
  rw [VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure, signedIntegral]
  · simpa [VectorMeasure.Integrable] using hp
  · simpa [VectorMeasure.Integrable] using hn

theorem enorm_signedIntegral_le (c : SignedMeasure α) (h : α → ℝ) :
    ‖signedIntegral c h‖ₑ ≤ ∫⁻ a, ‖h a‖ₑ ∂c.totalVariation := by
  rw [signedIntegral, SignedMeasure.totalVariation, lintegral_add_measure]
  exact enorm_sub_le.trans (add_le_add (enorm_integral_le_lintegral_enorm _) (enorm_integral_le_lintegral_enorm _))

/-- The integral against a finite combination of finite measures. -/
theorem signedIntegral_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (m : ι → Measure α)
    [∀ i, IsFiniteMeasure (m i)] {h : α → ℝ} (hh : ∀ i, Integrable h (m i)) :
    signedIntegral (∑ i ∈ s, w i • toSigned (m i)) h = ∑ i ∈ s, w i * ∫ a, h a ∂(m i) := by
  have hi : ∀ i, VectorMeasure.Integrable (toSigned (m i)) h := by
    intro i
    rw [toSigned_eq, VectorMeasure.Integrable, Measure.variation_toSignedMeasure]
    exact hh i
  have hw : ∀ i ∈ s, VectorMeasure.Integrable (w i • toSigned (m i)) h :=
    fun i _ => (hi i).smul_vectorMeasure (w i)
  rw [signedIntegral_eq_integral, VectorMeasure.integral_finsetSum_vectorMeasure hw]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [VectorMeasure.integral_smul_vectorMeasure, toSigned_eq, VectorMeasure.integral_toSignedMeasure, smul_eq_mul]
  · rw [SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.Integrable.finsetSum_vectorMeasure hw

end Signed

/-! ### Products over partitions -/

section Partition

variable {R S : Type*} [MeasurableSpace R] [MeasurableSpace S]

/-- The map that puts the factors of a product over the blocks of `π` together. -/
def glue {R : Type*} {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r)))
    (y : ∀ D : {D // D ∈ π.parts}, Fin D.1.card → R) (i : Fin r) : R :=
  y ⟨π.part i, π.part_mem.2 (Finset.mem_univ i)⟩
    (((π.part i).orderIsoOfFin rfl).symm ⟨i, π.mem_part (Finset.mem_univ i)⟩)

theorem measurable_glue {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) :
    Measurable (glue (R := R) π) := by
  refine Measurable.of_eval fun i => ?_
  exact (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem partitionProduct_eq (F : ∀ n : ℕ, Measure (Fin n → R)) {r : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin r))) :
    partitionProduct F π = (Measure.pi fun D : {D // D ∈ π.parts} => F D.1.card).map (glue π) := rfl

instance partitionProduct_isFinite (F : ∀ n : ℕ, Measure (Fin n → R)) [∀ n, IsFiniteMeasure (F n)] {r : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin r))) : IsFiniteMeasure (partitionProduct F π) := by
  rw [partitionProduct_eq]
  infer_instance

theorem partitionProduct_map (F : ∀ n : ℕ, Measure (Fin n → R)) [∀ n, IsFiniteMeasure (F n)] {p : R → S}
    (hp : Measurable p) {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) :
    partitionProduct (fun n => (F n).map fun q i => p (q i)) π =
      (partitionProduct F π).map fun q i => p (q i) := by
  have hq : ∀ n : ℕ, Measurable fun (q : Fin n → R) i => p (q i) := fun n =>
    Measurable.of_eval fun i => hp.comp (measurable_pi_apply i)
  rw [partitionProduct_eq, partitionProduct_eq, Measure.map_map (hq r) (measurable_glue π),
    ← Measure.pi_map_pi (fun D => (hq _).aemeasurable), Measure.map_map (measurable_glue π)]
  · rfl
  · exact Measurable.of_eval fun D => (hq _).comp (measurable_pi_apply D)

theorem factorialCumulant_map (F : ∀ n : ℕ, Measure (Fin n → R)) [∀ n, IsFiniteMeasure (F n)] {p : R → S}
    (hp : Measurable p) (r : ℕ) :
    factorialCumulant (fun n => (F n).map fun q i => p (q i)) r =
      (factorialCumulant F r).map fun q i => p (q i) := by
  have hq : Measurable fun (q : Fin r → R) i => p (q i) :=
    Measurable.of_eval fun i => hp.comp (measurable_pi_apply i)
  have hsum : ∀ (s : Finset (Finpartition (Finset.univ : Finset (Fin r))))
      (c : Finpartition (Finset.univ : Finset (Fin r)) → SignedMeasure (Fin r → R)),
      (∑ π ∈ s, c π).map (fun q i => p (q i)) = ∑ π ∈ s, (c π).map fun q i => p (q i) := fun s c =>
    map_sum (VectorMeasure.mapGm (M := ℝ) fun (q : Fin r → R) i => p (q i)) c s
  rw [factorialCumulant, factorialCumulant, hsum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [partitionProduct_map F hp, toSigned_map _ hq, VectorMeasure.map_smul]

/-- The integral against a factorial cumulant. -/
theorem signedIntegral_factorialCumulant (F : ∀ n : ℕ, Measure (Fin n → R)) [∀ n, IsFiniteMeasure (F n)] {r : ℕ}
    {h : (Fin r → R) → ℝ} (hh : ∀ π, Integrable h (partitionProduct F π)) :
    signedIntegral (factorialCumulant F r) h =
      ∑ π : Finpartition (Finset.univ : Finset (Fin r)),
        ((-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)) * ∫ q, h q ∂(partitionProduct F π) :=
  signedIntegral_sum _ _ _ hh

end Partition

/-! ### The factorial measures of a function of the records -/

section Factorial

variable {R S : Type*} [MeasurableSpace R] [MeasurableSpace S] {ε : ℝ} {f₀ : Vec3 → Vec3 → ℝ}

theorem aemeasurable_records {ρ : RecordRule R}
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {r N : ℕ}
    (e : Fin r ↪ Fin N) : AEMeasurable (fun z k => ρ N z (e k)) (ensemblePart ε f₀ N) :=
  AEMeasurable.of_eval fun k => hρ N (e k)

theorem factorialMeasure_map {ρ : RecordRule R}
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {p : R → S}
    (hp : Measurable p) (r : ℕ) :
    factorialMeasure ε f₀ (fun N z i => p (ρ N z i)) r =
      (factorialMeasure ε f₀ ρ r).map fun q i => p (q i) := by
  have hq : Measurable fun (q : Fin r → R) i => p (q i) :=
    Measurable.of_eval fun i => hp.comp (measurable_pi_apply i)
  ext s hs
  rw [Measure.map_apply hq hs, factorialMeasure, factorialMeasure, Measure.smul_apply, Measure.smul_apply,
    Measure.sum_apply _ hs, Measure.sum_apply _ (hq hs)]
  congr 1
  refine tsum_congr fun N => ?_
  rw [Measure.finsetSum_apply, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hmap : (ensemblePart ε f₀ N).map (fun z k => p (ρ N z (e k))) s =
      ensemblePart ε f₀ N ((fun z k => p (ρ N z (e k))) ⁻¹' s) :=
    Measure.map_apply_of_aemeasurable (hq.comp_aemeasurable (aemeasurable_records hρ e)) hs
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_records hρ e) (hq hs), hmap]
  rfl

end Factorial

end HardSphereFluctuations.Proofs.Kinetic.CumulantsAux
