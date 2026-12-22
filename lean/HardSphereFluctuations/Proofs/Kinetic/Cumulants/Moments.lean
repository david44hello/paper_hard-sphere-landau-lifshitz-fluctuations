-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Signed

@[expose] public section

/-!
# Sums over tuples of distinct particles

The expectation of a sum over ordered `k`-tuples of distinct particles is `μ^k` times the integral against the
factorial measure of order `k`. A product of sums over particles is a sum of such sums.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantsAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### The configuration space -/

theorem measurableEmbedding_sigmaMk (N : ℕ) : MeasurableEmbedding (@Sigma.mk ℕ (fun N => Fin N → Phase) N) where
  injective := sigma_mk_injective
  measurable := by
    intro s hs
    exact MeasurableSpace.measurableSet_iInf.1 hs N
  measurableSet_image' := by
    intro s hs
    refine MeasurableSpace.measurableSet_iInf.2 fun M => ?_
    change MeasurableSet (@Sigma.mk ℕ (fun N => Fin N → Phase) M ⁻¹' (@Sigma.mk ℕ (fun N => Fin N → Phase) N '' s))
    by_cases h : M = N
    · subst h
      rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · rw [Set.preimage_image_sigmaMk_of_ne h]
      exact MeasurableSet.empty

variable {ε : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {R : Type*} [MeasurableSpace R]

theorem activity_pos (hε : 0 < ε) : 0 < activity ε := by
  unfold activity
  positivity

/-- The sum of `h` over the ordered `k`-tuples of records of distinct particles. -/
noncomputable def embSum {R V : Type*} [AddCommMonoid V] (ρ : RecordRule R) {k : ℕ} (h : (Fin k → R) → V)
    (ω : Config) : V :=
  ∑ e : Fin k ↪ Fin ω.1, h fun i => ρ ω.1 ω.2 (e i)

theorem factorialMeasure_eq (ρ : RecordRule R) (k : ℕ) :
    factorialMeasure ε f₀ ρ k = (ENNReal.ofReal (activity ε ^ k))⁻¹ •
      Measure.sum fun N : ℕ => ∑ e : Fin k ↪ Fin N, (ensemblePart ε f₀ N).map fun z i => ρ N z (e i) := rfl

theorem ofReal_activity_pow_ne_zero (hε : 0 < ε) (k : ℕ) : ENNReal.ofReal (activity ε ^ k) ≠ 0 :=
  (ENNReal.ofReal_pos.2 (pow_pos (activity_pos hε) k)).ne'

theorem aemeasurable_comp_records {ρ : RecordRule R}
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {k N : ℕ}
    {h : (Fin k → R) → ℝ≥0∞} (hh : Measurable h) (e : Fin k ↪ Fin N) :
    AEMeasurable (fun z => h fun i => ρ N z (e i)) (ensemblePart ε f₀ N) :=
  hh.comp_aemeasurable (aemeasurable_records hρ e)

theorem lintegral_embSum (hε : 0 < ε) {ρ : RecordRule R}
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {k : ℕ}
    {h : (Fin k → R) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, embSum ρ h ω ∂(grandCanonicalLaw ε f₀) =
      ENNReal.ofReal (activity ε ^ k) * ∫⁻ q, h q ∂(factorialMeasure ε f₀ ρ k) := by
  rw [factorialMeasure_eq, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (ofReal_activity_pow_ne_zero hε k) ENNReal.ofReal_ne_top, one_mul, grandCanonicalLaw,
    lintegral_sum_measure, lintegral_sum_measure]
  refine tsum_congr fun N => ?_
  rw [(measurableEmbedding_sigmaMk N).lintegral_map, lintegral_finsetSum_measure]
  change ∫⁻ z, ∑ e : Fin k ↪ Fin N, h (fun i => ρ N z (e i)) ∂(ensemblePart ε f₀ N) = _
  rw [lintegral_finsetSum' _ fun e _ => aemeasurable_comp_records hρ hh e]
  exact Finset.sum_congr rfl fun e _ => (lintegral_map' hh.aemeasurable (aemeasurable_records hρ e)).symm

theorem aemeasurable_embSum {ρ : RecordRule R}
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {k : ℕ}
    {h : (Fin k → R) → ℝ≥0∞} (hh : Measurable h) : AEMeasurable (embSum ρ h) (grandCanonicalLaw ε f₀) := by
  rw [grandCanonicalLaw, aemeasurable_sum_measure_iff]
  intro N
  rw [(measurableEmbedding_sigmaMk N).aemeasurable_map_iff]
  change AEMeasurable (fun z => ∑ e : Fin k ↪ Fin N, h fun i => ρ N z (e i)) (ensemblePart ε f₀ N)
  exact Finset.aemeasurable_fun_sum _ fun e _ => aemeasurable_comp_records hρ hh e

section Vector

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem aestronglyMeasurable_comp_records {ρ : RecordRule R}
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {k N : ℕ}
    {h : (Fin k → R) → V} (hh : StronglyMeasurable h) (e : Fin k ↪ Fin N) :
    AEStronglyMeasurable (fun z => h fun i => ρ N z (e i)) (ensemblePart ε f₀ N) :=
  hh.aestronglyMeasurable.comp_aemeasurable (aemeasurable_records hρ e)

omit [NormedSpace ℝ V] in
theorem aestronglyMeasurable_embSum {ρ : RecordRule R}
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {k : ℕ}
    {h : (Fin k → R) → V} (hh : StronglyMeasurable h) :
    AEStronglyMeasurable (embSum ρ h) (grandCanonicalLaw ε f₀) := by
  rw [grandCanonicalLaw, aestronglyMeasurable_sum_measure_iff]
  intro N
  rw [(measurableEmbedding_sigmaMk N).aestronglyMeasurable_map_iff]
  change AEStronglyMeasurable (fun z => ∑ e : Fin k ↪ Fin N, h fun i => ρ N z (e i)) (ensemblePart ε f₀ N)
  exact Finset.aestronglyMeasurable_fun_sum _ fun e _ => aestronglyMeasurable_comp_records hρ hh e

omit [NormedSpace ℝ V] in
theorem integrable_embSum (hε : 0 < ε) {ρ : RecordRule R}
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {k : ℕ}
    {h : (Fin k → R) → V} (hh : StronglyMeasurable h) (hi : Integrable h (factorialMeasure ε f₀ ρ k)) :
    Integrable (embSum ρ h) (grandCanonicalLaw ε f₀) := by
  refine ⟨aestronglyMeasurable_embSum hρ hh, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_ : _ ≤ ∫⁻ ω, embSum ρ (fun q => ‖h q‖ₑ) ω ∂_) ?_
  · exact enorm_sum_le _ _
  · rw [lintegral_embSum hε hρ hh.enorm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi.2

/-- The integral over the configurations of `N` particles. -/
theorem integral_embSum_part {ρ : RecordRule R}
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {k N : ℕ}
    {h : (Fin k → R) → V} (hh : StronglyMeasurable h)
    (hN : ∀ e : Fin k ↪ Fin N, Integrable h ((ensemblePart ε f₀ N).map fun z i => ρ N z (e i))) :
    ∫ z, ∑ e : Fin k ↪ Fin N, h (fun i => ρ N z (e i)) ∂(ensemblePart ε f₀ N) =
      ∑ e : Fin k ↪ Fin N, ∫ q, h q ∂((ensemblePart ε f₀ N).map fun z i => ρ N z (e i)) := by
  have hi : ∀ e ∈ (Finset.univ : Finset (Fin k ↪ Fin N)),
      Integrable (fun z => h fun i => ρ N z (e i)) (ensemblePart ε f₀ N) := fun e _ =>
    (integrable_map_measure hh.aestronglyMeasurable (aemeasurable_records hρ e)).1 (hN e)
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun e _ => (integral_map (aemeasurable_records hρ e) hh.aestronglyMeasurable).symm

omit [NormedSpace ℝ V] in
theorem integrable_tuples (hε : 0 < ε) {ρ : RecordRule R} {k : ℕ} {h : (Fin k → R) → V}
    (hi : Integrable h (factorialMeasure ε f₀ ρ k)) :
    Integrable h (Measure.sum fun N : ℕ =>
      ∑ e : Fin k ↪ Fin N, (ensemblePart ε f₀ N).map fun z i => ρ N z (e i)) := by
  rw [factorialMeasure_eq, integrable_smul_measure (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.2 (ofReal_activity_pow_ne_zero hε k))] at hi
  exact hi

theorem integral_factorialMeasure (hε : 0 < ε) {ρ : RecordRule R} {k : ℕ} {h : (Fin k → R) → V}
    (hi : Integrable h (factorialMeasure ε f₀ ρ k)) :
    activity ε ^ k • ∫ q, h q ∂(factorialMeasure ε f₀ ρ k) =
      ∑' N : ℕ, ∫ q, h q ∂(∑ e : Fin k ↪ Fin N, (ensemblePart ε f₀ N).map fun z i => ρ N z (e i)) := by
  have hpos := pow_pos (activity_pos hε) k
  rw [factorialMeasure_eq, integral_smul_measure, smul_smul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
    mul_inv_cancel₀ hpos.ne', one_smul, integral_sum_measure (integrable_tuples hε hi)]

theorem integral_grandCanonicalLaw {X : Config → V} (hX : Integrable X (grandCanonicalLaw ε f₀)) :
    ∫ ω, X ω ∂(grandCanonicalLaw ε f₀) = ∑' N : ℕ, ∫ z, X ⟨N, z⟩ ∂(ensemblePart ε f₀ N) := by
  have h := integral_sum_measure (μ := fun N : ℕ => (ensemblePart ε f₀ N).map (Sigma.mk N)) hX
  refine Eq.trans h (tsum_congr fun N => ?_)
  exact (measurableEmbedding_sigmaMk N).integral_map _

omit [NormedSpace ℝ V] in
theorem integrable_tuples_part (hε : 0 < ε) {ρ : RecordRule R} {k : ℕ} {h : (Fin k → R) → V}
    (hi : Integrable h (factorialMeasure ε f₀ ρ k)) (N : ℕ) (e : Fin k ↪ Fin N) :
    Integrable h ((ensemblePart ε f₀ N).map fun z i => ρ N z (e i)) := by
  have h1 := (integrable_tuples hε hi).mono_measure (Measure.le_sum (fun N : ℕ =>
    ∑ e : Fin k ↪ Fin N, (ensemblePart ε f₀ N).map fun z i => ρ N z (e i)) N)
  exact (integrable_finsetSum_measure (s := (Finset.univ : Finset (Fin k ↪ Fin N)))
    (μ := fun e : Fin k ↪ Fin N => (ensemblePart ε f₀ N).map fun z i => ρ N z (e i))).1 h1 e (Finset.mem_univ e)

theorem integral_embSum_eq (hε : 0 < ε) {ρ : RecordRule R}
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {k : ℕ}
    {h : (Fin k → R) → V} (hh : StronglyMeasurable h) (hi : Integrable h (factorialMeasure ε f₀ ρ k)) (N : ℕ) :
    ∫ z, embSum ρ h ⟨N, z⟩ ∂(ensemblePart ε f₀ N) =
      ∫ q, h q ∂(∑ e : Fin k ↪ Fin N, (ensemblePart ε f₀ N).map fun z i => ρ N z (e i)) := by
  have hN := integrable_tuples_part hε hi N
  have h2 := integral_finsetSum_measure (s := (Finset.univ : Finset (Fin k ↪ Fin N))) (f := h)
    (μ := fun e : Fin k ↪ Fin N => (ensemblePart ε f₀ N).map fun z i => ρ N z (e i)) fun e _ => hN e
  exact (integral_embSum_part hρ hh hN).trans h2.symm

theorem integral_embSum (hε : 0 < ε) {ρ : RecordRule R}
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) {k : ℕ}
    {h : (Fin k → R) → V} (hh : StronglyMeasurable h) (hi : Integrable h (factorialMeasure ε f₀ ρ k)) :
    ∫ ω, embSum ρ h ω ∂(grandCanonicalLaw ε f₀) = activity ε ^ k • ∫ q, h q ∂(factorialMeasure ε f₀ ρ k) := by
  rw [integral_factorialMeasure hε hi, integral_grandCanonicalLaw (integrable_embSum hε hρ hh hi)]
  exact tsum_congr fun N => integral_embSum_eq hε hρ hh hi N

end Vector

/-! ### Products of sums over particles -/

section Tuples

variable {R : Type*} {N : ℕ} (x : Fin N → R)

/-- The sum of `∏ u_i` over the ordered tuples of distinct entries of `x`. -/
noncomputable def tupleSum {k : ℕ} (u : Fin k → R → ℝ) : ℝ := ∑ e : Fin k ↪ Fin N, ∏ i, u i (x (e i))

theorem tupleSum_cons {k : ℕ} (v : R → ℝ) (u : Fin k → R → ℝ) :
    tupleSum x (Fin.cons v u : Fin (k + 1) → R → ℝ) =
      ∑ e : Fin k ↪ Fin N, (∑ j : {j // j ∉ Set.range e}, v (x j)) * ∏ i, u i (x (e i)) := by
  rw [tupleSum, ← (Equiv.embeddingFinSucc k (Fin N)).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Equiv.coe_embeddingFinSucc_symm, Fin.cons_zero, Fin.cons_succ]

theorem sum_eq_sum_range_add {k : ℕ} (e : Fin k ↪ Fin N) (w : Fin N → ℝ) :
    ∑ j, w j = ∑ j : {j // j ∉ Set.range e}, w j + ∑ i, w (e i) := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∉ Set.range e) w]
  congr 1
  let g : Fin k ≃ {j // ¬ j ∉ Set.range e} :=
    Equiv.ofBijective (fun i => ⟨e i, not_not.2 (Set.mem_range_self i)⟩)
      ⟨fun i i' h => e.injective (Subtype.ext_iff.1 h), fun ⟨j, hj⟩ => by
        obtain ⟨i, hi⟩ := not_not.1 hj
        exact ⟨i, Subtype.ext hi⟩⟩
  exact (g.sum_comp fun j => w j).symm

theorem sum_mul_tupleSum {k : ℕ} (v : R → ℝ) (u : Fin k → R → ℝ) :
    (∑ j, v (x j)) * tupleSum x u =
      tupleSum x (Fin.cons v u : Fin (k + 1) → R → ℝ) + ∑ i, tupleSum x (Function.update u i (v * u i)) := by
  classical
  have h : ∀ e : Fin k ↪ Fin N, ∀ i : Fin k,
      ∏ l, (Function.update u i (v * u i)) l (x (e l)) = v (x (e i)) * ∏ l, u l (x (e l)) := by
    intro e i
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ (fun l => u l (x (e l)))
      (Finset.mem_univ i), Function.update_self, Pi.mul_apply, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [tupleSum_cons]
  simp only [tupleSum, h]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sum_eq_sum_range_add e fun j => v (x j), add_mul, Finset.sum_mul _ (fun i => v (x (e i)))]

variable (a b c d : R → ℝ)

theorem sum_eq_tupleSum : ∑ j, a (x j) = tupleSum x ![a] := by
  have h := sum_mul_tupleSum x a (![] : Fin 0 → R → ℝ)
  have h0 : tupleSum x (![] : Fin 0 → R → ℝ) = 1 := by
    simp [tupleSum]
  rw [h0, mul_one, Fin.sum_univ_zero, add_zero] at h
  exact h

theorem sum_mul_tupleSum_one : (∑ j, a (x j)) * tupleSum x ![b] = tupleSum x ![a, b] + tupleSum x ![a * b] := by
  rw [sum_mul_tupleSum, Fin.sum_univ_one]
  congr 2
  funext i
  fin_cases i
  rfl

theorem sum_mul_tupleSum_two : (∑ j, a (x j)) * tupleSum x ![b, c] =
    tupleSum x ![a, b, c] + (tupleSum x ![a * b, c] + tupleSum x ![b, a * c]) := by
  rw [sum_mul_tupleSum, Fin.sum_univ_two]
  congr 3 <;> · funext i; fin_cases i <;> rfl

theorem sum_mul_tupleSum_three : (∑ j, a (x j)) * tupleSum x ![b, c, d] =
    tupleSum x ![a, b, c, d] +
      (tupleSum x ![a * b, c, d] + tupleSum x ![b, a * c, d] + tupleSum x ![b, c, a * d]) := by
  rw [sum_mul_tupleSum, Fin.sum_univ_three]
  congr 4 <;> · funext i; fin_cases i <;> rfl

theorem sums_mul_two : (∑ j, a (x j)) * ∑ j, b (x j) = tupleSum x ![a, b] + tupleSum x ![a * b] := by
  rw [sum_eq_tupleSum x b, sum_mul_tupleSum_one]

theorem sums_mul_three : (∑ j, a (x j)) * ((∑ j, b (x j)) * ∑ j, c (x j)) =
    tupleSum x ![a, b, c] + (tupleSum x ![a * b, c] + tupleSum x ![b, a * c] + tupleSum x ![a, b * c]) +
      tupleSum x ![a * (b * c)] := by
  rw [sums_mul_two, mul_add, sum_mul_tupleSum_two, sum_mul_tupleSum_one]
  ring

theorem sums_mul_four : (∑ j, a (x j)) * ((∑ j, b (x j)) * ((∑ j, c (x j)) * ∑ j, d (x j))) =
    tupleSum x ![a, b, c, d] +
      (tupleSum x ![a * b, c, d] + tupleSum x ![b, a * c, d] + tupleSum x ![b, c, a * d] +
        tupleSum x ![a, b * c, d] + tupleSum x ![a, c, b * d] + tupleSum x ![a, b, c * d]) +
      (tupleSum x ![a * (b * c), d] + tupleSum x ![b * c, a * d] + tupleSum x ![a * c, b * d] +
        tupleSum x ![c, a * (b * d)] + tupleSum x ![a * b, c * d] + tupleSum x ![b, a * (c * d)] +
        tupleSum x ![a, b * (c * d)]) +
      tupleSum x ![a * (b * (c * d))] := by
  rw [sums_mul_three, mul_add, mul_add, mul_add, mul_add, sum_mul_tupleSum_three, sum_mul_tupleSum_two,
    sum_mul_tupleSum_two, sum_mul_tupleSum_two, sum_mul_tupleSum_one]
  ring

end Tuples

end HardSphereFluctuations.Proofs.Kinetic.CumulantsAux
