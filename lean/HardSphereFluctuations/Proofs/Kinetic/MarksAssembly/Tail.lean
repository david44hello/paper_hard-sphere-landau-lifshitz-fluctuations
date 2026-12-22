-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Partition
public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Moments
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section

/-!
# An exponential moment of the marked cumulants

The records `(x, V, B)` of the particles satisfy `V_j² ≤ Y` with the energy `Y` of the configuration. The variation of the
factorial cumulant is at most the sum of the products of the factorial measures over the partitions, with the absolute
values of the coefficients. So the integral of `∏_j e^{κ V_j²}` against this variation is at most `K e^{Λ μ}` for a small
`κ > 0` (`cumulant_energyWeight_le`).
-/

namespace HardSphereFluctuations.Proofs.Kinetic.MarksAssemblyAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}

/-! ### Products of functions of single variables -/

section Fubini

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, SigmaFinite (μ i)] {h : ∀ i, X i → ℝ≥0∞}

omit [DecidableEq ι] in
theorem measurable_prod_eval (hh : ∀ i, Measurable (h i)) (s : Finset ι) :
    Measurable fun y : ∀ i, X i => ∏ i ∈ s, h i (y i) :=
  Finset.measurable_fun_prod _ fun i _ => (hh i).comp (measurable_pi_apply i)

theorem lmarginal_prod (hh : ∀ i, Measurable (h i)) (s : Finset ι) (x : ∀ i, X i) :
    lmarginal μ s (fun y => ∏ i ∈ s, h i (y i)) x = ∏ i ∈ s, ∫⁻ a, h i a ∂μ i := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | insert i s hi ih =>
    have hin : (fun y : ∀ i, X i => ∫⁻ a, ∏ j ∈ insert i s, h j (Function.update y i a j) ∂μ i) =
        fun y => (∫⁻ a, h i a ∂μ i) * ∏ j ∈ s, h j (y j) := by
      funext y
      rw [← lintegral_mul_const _ (hh i)]
      refine lintegral_congr fun a => ?_
      rw [Finset.prod_insert hi, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [lmarginal_insert' _ (measurable_prod_eval hh _) hi, hin, Finset.prod_insert hi, ← ih x]
    unfold lmarginal
    exact lintegral_const_mul _ ((measurable_prod_eval hh s).comp measurable_updateFinset)

/-- The integral of a product of functions of single variables against a product measure. -/
theorem lintegral_pi_prod_le [Fintype ι] (hh : ∀ i, Measurable (h i)) :
    ∫⁻ x, ∏ i, h i (x i) ∂(Measure.pi μ) ≤ ∏ i, ∫⁻ a, h i a ∂μ i := by
  rcases isEmpty_or_nonempty (∀ i, X i) with he | ⟨⟨x⟩⟩
  · rw [lintegral_of_isEmpty]
    exact zero_le
  · rw [lintegral_eq_lmarginal_univ x, lmarginal_prod μ hh]

end Fubini

/-! ### The variation of a factorial cumulant -/

section Variation

variable {α R : Type*} [MeasurableSpace α] [MeasurableSpace R]

theorem variation_toSigned_le (m : Measure α) : (toSigned m).variation ≤ m := by
  by_cases hm : IsFiniteMeasure m
  · rw [CumulantsAux.toSigned_eq, Measure.variation_toSignedMeasure]
  · unfold toSigned
    rw [dite_eq_right hm, VectorMeasure.variation_zero]
    exact Measure.zero_le m

theorem totalVariation_sum_le {J : Type*} (s : Finset J) (c : J → ℝ) (m : J → Measure α) :
    SignedMeasure.totalVariation (∑ j ∈ s, c j • toSigned (m j)) ≤ ∑ j ∈ s, ‖c j‖₊ • m j := by
  rw [SignedMeasure.totalVariation_eq_variation]
  refine (VectorMeasure.variation_finsetSum_le s fun j => c j • toSigned (m j)).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [VectorMeasure.variation_smul]
  refine Measure.le_iff.2 fun t _ => ?_
  rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, ENNReal.smul_def]
  exact mul_le_mul_right (variation_toSigned_le (m j) t) _

/-- The sum of the absolute values of the coefficients of `c_r`. -/
noncomputable def coeffSum (r : ℕ) : ℝ≥0 :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin r)),
    ‖(-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)‖₊

variable (F : ∀ n : ℕ, Measure (Fin n → R)) [∀ n, IsFiniteMeasure (F n)] {E : R → ℝ≥0∞} {M : ℝ≥0∞} {r : ℕ}

theorem lintegral_partitionProduct_le (hE : Measurable E) (hM1 : 1 ≤ M)
    (hM : ∀ k ≤ r, ∫⁻ q, ∏ i, E (q i) ∂(F k) ≤ M) (π : Finpartition (Finset.univ : Finset (Fin r))) :
    ∫⁻ q, ∏ i, E (q i) ∂(partitionProduct F π) ≤ M ^ r := by
  have hprod : ∀ y : ∀ D : {D // D ∈ π.parts}, Fin D.1.card → R,
      ∏ i, E (CumulantsAux.glue π y i) = ∏ D : {D // D ∈ π.parts}, ∏ k, E (y D k) := fun y => by
    rw [← (CumulantsAux.bijective_blockLabel π).prod_comp fun i => E (CumulantsAux.glue π y i), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun D _ => Finset.prod_congr rfl fun k _ => ?_
    rw [CumulantsAux.glue_apply]
  have hcard : ∀ D : {D // D ∈ π.parts}, D.1.card ≤ r := fun D =>
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
  have hparts : Fintype.card {D // D ∈ π.parts} ≤ r := by
    rw [Fintype.card_coe]
    exact π.card_parts_le_card.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  rw [CumulantsAux.partitionProduct_eq,
    lintegral_map (measurable_prod_eval (fun _ => hE) _) (CumulantsAux.measurable_glue π)]
  simp_rw [hprod]
  calc ∫⁻ y, ∏ D : {D // D ∈ π.parts}, ∏ k, E (y D k) ∂(Measure.pi fun D : {D // D ∈ π.parts} => F D.1.card)
      ≤ ∏ D : {D // D ∈ π.parts}, ∫⁻ q, ∏ k, E (q k) ∂(F D.1.card) := by
        classical
        exact lintegral_pi_prod_le (fun D : {D // D ∈ π.parts} => F D.1.card)
          (h := fun D q => ∏ k, E (q k)) fun D => measurable_prod_eval (fun _ => hE) _
    _ ≤ ∏ _D : {D // D ∈ π.parts}, M := Finset.prod_le_prod fun D _ => hM _ (hcard D)
    _ = M ^ Fintype.card {D // D ∈ π.parts} := by rw [Finset.prod_const, Finset.card_univ]
    _ ≤ M ^ r := pow_le_pow_right₀ hM1 hparts

/-- A product weight against the variation of a factorial cumulant. -/
theorem lintegral_cumulant_le (hE : Measurable E) (hM1 : 1 ≤ M)
    (hM : ∀ k ≤ r, ∫⁻ q, ∏ i, E (q i) ∂(F k) ≤ M) :
    ∫⁻ q, ∏ i, E (q i) ∂(factorialCumulant F r).totalVariation ≤ coeffSum r * M ^ r := by
  calc ∫⁻ q, ∏ i, E (q i) ∂(factorialCumulant F r).totalVariation
      ≤ ∫⁻ q, ∏ i, E (q i) ∂(∑ π : Finpartition (Finset.univ : Finset (Fin r)),
          ‖(-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)‖₊ • partitionProduct F π) :=
        lintegral_mono' (totalVariation_sum_le _ _ _) le_rfl
    _ ≤ ∑ π : Finpartition (Finset.univ : Finset (Fin r)),
          (‖(-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)‖₊ : ℝ≥0∞) * M ^ r := by
        rw [lintegral_finsetSum_measure]
        refine Finset.sum_le_sum fun π _ => ?_
        rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
        exact mul_le_mul_right (lintegral_partitionProduct_le F hE hM1 hM π) _
    _ = coeffSum r * M ^ r := by
        rw [← Finset.sum_mul, coeffSum, ENNReal.ofNNReal_finsetSum]

end Variation

/-! ### The factorial measures -/

section Energy

variable {R : Type*} {ρ : RecordRule R} {E : R → ℝ≥0∞} {κ a Λ ε : ℝ}

theorem card_le_particleEnergy (ω : Config) : (ω.1 : ℝ) ≤ particleEnergy ω := by
  unfold particleEnergy
  calc (ω.1 : ℝ) = ∑ _i : Fin ω.1, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by linarith [normSq3_nonneg' (ω.2 i).2]

theorem pow_mul_exp_le {y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) {k : ℕ} (hκ : k * κ ≤ a / 2) :
    y ^ k * Real.exp (k * (κ * y)) ≤ k.factorial * (2 / a) ^ k * Real.exp (a * y) := by
  have h1 : (a / 2 * y) ^ k ≤ k.factorial * Real.exp (a / 2 * y) := by
    have := Real.pow_div_factorial_le_exp (a / 2 * y) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at this
    exact this.trans (mul_comm _ _).le
  have h2 : y ^ k = (2 / a) ^ k * (a / 2 * y) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h3 : Real.exp (k * (κ * y)) ≤ Real.exp (a / 2 * y) := by
    refine Real.exp_le_exp.2 ?_
    rw [← mul_assoc]
    gcongr
  calc y ^ k * Real.exp (k * (κ * y))
      ≤ (2 / a) ^ k * (k.factorial * Real.exp (a / 2 * y)) * Real.exp (a / 2 * y) := by
        rw [h2]
        gcongr
    _ = k.factorial * (2 / a) ^ k * (Real.exp (a / 2 * y) * Real.exp (a / 2 * y)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The sum over the tuples of distinct particles is at most a power of `Y` times an exponential. -/
theorem embSum_le (hE : ∀ N z i, E (ρ N z i) ≤ ENNReal.ofReal (Real.exp (κ * particleEnergy ⟨N, z⟩))) (k : ℕ)
    (ω : Config) : CumulantsAux.embSum ρ (fun q : Fin k → R => ∏ i, E (q i)) ω ≤
      ENNReal.ofReal (particleEnergy ω ^ k * Real.exp (k * (κ * particleEnergy ω))) := by
  have hY := EnsembleAux.particleEnergy_nonneg ω
  have hterm : ∀ e : Fin k ↪ Fin ω.1, ∏ i, E (ρ ω.1 ω.2 (e i)) ≤
      ENNReal.ofReal (Real.exp (k * (κ * particleEnergy ω))) := fun e => by
    calc ∏ i, E (ρ ω.1 ω.2 (e i)) ≤ ∏ _i : Fin k, ENNReal.ofReal (Real.exp (κ * particleEnergy ω)) :=
          Finset.prod_le_prod fun i _ => hE ω.1 ω.2 (e i)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
            ← Real.exp_nat_mul]
  have hcard : (Fintype.card (Fin k ↪ Fin ω.1) : ℝ) ≤ particleEnergy ω ^ k := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    calc ((ω.1.descFactorial k : ℕ) : ℝ) ≤ (ω.1 : ℝ) ^ k := by exact_mod_cast Nat.descFactorial_le_pow _ _
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (card_le_particleEnergy ω) k
  unfold CumulantsAux.embSum
  calc ∑ e : Fin k ↪ Fin ω.1, ∏ i, E (ρ ω.1 ω.2 (e i))
      ≤ ∑ _e : Fin k ↪ Fin ω.1, ENNReal.ofReal (Real.exp (k * (κ * particleEnergy ω))) :=
        Finset.sum_le_sum fun e _ => hterm e
    _ = ENNReal.ofReal (Fintype.card (Fin k ↪ Fin ω.1) * Real.exp (k * (κ * particleEnergy ω))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

theorem lintegral_factorialMeasure_le [MeasurableSpace R] (hε : ε ∈ Ioc (0 : ℝ) 1) (ha : 0 < a)
    (hexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (a * particleEnergy ω)) ∂(grandCanonicalLaw ε f₀) ≤
      ENNReal.ofReal (Real.exp (Λ * activity ε)))
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (hEm : Measurable E)
    (hE : ∀ N z i, E (ρ N z i) ≤ ENNReal.ofReal (Real.exp (κ * particleEnergy ⟨N, z⟩))) {k : ℕ}
    (hκ : k * κ ≤ a / 2) :
    ∫⁻ q, ∏ i, E (q i) ∂(factorialMeasure ε f₀ ρ k) ≤
      ENNReal.ofReal (k.factorial * (2 / a) ^ k * Real.exp (Λ * activity ε)) := by
  have h1 : 1 ≤ ENNReal.ofReal (activity ε ^ k) := by
    rw [ENNReal.one_le_ofReal]
    exact one_le_pow₀ (EnsembleAux.one_le_activity hε)
  have hc : 0 ≤ k.factorial * (2 / a) ^ k := by positivity
  calc ∫⁻ q, ∏ i, E (q i) ∂(factorialMeasure ε f₀ ρ k)
      ≤ ENNReal.ofReal (activity ε ^ k) * ∫⁻ q, ∏ i, E (q i) ∂(factorialMeasure ε f₀ ρ k) :=
        le_mul_of_one_le_left zero_le h1
    _ = ∫⁻ ω, CumulantsAux.embSum ρ (fun q : Fin k → R => ∏ i, E (q i)) ω ∂(grandCanonicalLaw ε f₀) :=
        (CumulantsAux.lintegral_embSum hε.1 hρ (measurable_prod_eval (fun _ => hEm) _)).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (k.factorial * (2 / a) ^ k) * ENNReal.ofReal (Real.exp (a * particleEnergy ω))
          ∂(grandCanonicalLaw ε f₀) := by
        refine lintegral_mono fun ω => (embSum_le hE k ω).trans ?_
        rw [← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_le_ofReal (pow_mul_exp_le ha (EnsembleAux.particleEnergy_nonneg ω) hκ)
    _ ≤ ENNReal.ofReal (k.factorial * (2 / a) ^ k) * ENNReal.ofReal (Real.exp (Λ * activity ε)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right hexp _
    _ = _ := (ENNReal.ofReal_mul hc).symm

end Energy

/-! ### The weight of the records -/

section Weight

variable {X : Type*}

open Classical in
/-- `e^{κ V²}` for a record `(x, V, B)` with `V ≥ 0` and `B ∈ [0, 1]`, and `∞` for all other values. -/
noncomputable def energyWeight (κ : ℝ) (x : X × ℝ × ℝ) : ℝ≥0∞ :=
  if 0 ≤ x.2.1 ∧ x.2.2 ∈ Icc (0 : ℝ) 1 then ENNReal.ofReal (Real.exp (κ * x.2.1 ^ 2)) else ∞

theorem measurable_energyWeight [MeasurableSpace X] (κ : ℝ) :
    Measurable (energyWeight κ : X × ℝ × ℝ → ℝ≥0∞) := by
  unfold energyWeight
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  have hV : Measurable fun x : X × ℝ × ℝ => x.2.1 := measurable_fst.comp measurable_snd
  exact (measurableSet_le measurable_const hV).inter ((measurable_snd.comp measurable_snd) measurableSet_Icc)

theorem energyWeight_ne_zero (κ : ℝ) (x : X × ℝ × ℝ) : energyWeight κ x ≠ 0 := by
  unfold energyWeight
  split_ifs
  · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  · exact ENNReal.top_ne_zero

/-- The records of all particles have a speed `0 ≤ V` with `V² ≤ ∑_j |v_j|²` and a mark in `[0, 1]`. -/
def IsEnergyRecord (ρ : RecordRule (X × ℝ × ℝ)) : Prop :=
  ∀ N z i, 0 ≤ (ρ N z i).2.1 ∧ (ρ N z i).2.1 ^ 2 ≤ ∑ j, normSq3 (z j).2 ∧ (ρ N z i).2.2 ∈ Icc (0 : ℝ) 1

theorem energyWeight_record_le {ρ : RecordRule (X × ℝ × ℝ)} (hρ : IsEnergyRecord ρ) {κ : ℝ} (hκ : 0 ≤ κ) (N : ℕ)
    (z : Fin N → Phase) (i : Fin N) :
    energyWeight κ (ρ N z i) ≤ ENNReal.ofReal (Real.exp (κ * particleEnergy ⟨N, z⟩)) := by
  obtain ⟨h0, h1, h2⟩ := hρ N z i
  unfold energyWeight
  rw [ite_eq_left ⟨h0, h2⟩]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h1.trans ?_) hκ))
  unfold particleEnergy
  exact Finset.sum_le_sum fun j _ => by linarith

/-- **The exponential moment of the cumulants.** The constants do not depend on `ε` and on the rule for the records. -/
theorem cumulant_energyWeight_le (hf : IsRegularBoltzmannFlow β T f₀ f) (r : ℕ) :
    ∃ κ Λ K : ℝ, 0 < κ ∧ 0 ≤ Λ ∧ 0 ≤ K ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (X : Type) [MeasurableSpace X]
      (ρ : RecordRule (X × ℝ × ℝ)),
      (∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) → IsEnergyRecord ρ →
      ∫⁻ y, ∏ j, energyWeight κ (y j) ∂(factorialCumulant (factorialMeasure ε f₀ ρ) r).totalVariation ≤
        ENNReal.ofReal (K * Real.exp (Λ * activity ε)) := by
  obtain ⟨a, Λ, ha, hΛ, hexp⟩ := energy_exp_moment hf
  set κ : ℝ := a / (2 * (r + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  set K : ℝ := 1 + ∑ k ∈ Finset.range (r + 1), (k.factorial : ℝ) * (2 / a) ^ k with hK
  have hterm : ∀ k : ℕ, 0 ≤ (k.factorial : ℝ) * (2 / a) ^ k := fun k => by positivity
  have hK1 : 1 ≤ K := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (r + 1)) => hterm k
    linarith
  have hKk : ∀ k ≤ r, (k.factorial : ℝ) * (2 / a) ^ k ≤ K := fun k hk => by
    have := Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    linarith
  have hκk : ∀ k ≤ r, k * κ ≤ a / 2 := fun k hk => by
    have h1 : (k : ℝ) ≤ r + 1 := by
      have : (k : ℝ) ≤ r := by exact_mod_cast hk
      linarith
    calc k * κ ≤ (r + 1) * κ := by gcongr
      _ = a / 2 := by rw [hκ]; field_simp
  refine ⟨κ, r * Λ, coeffSum r * K ^ r, hκ0, by positivity, by positivity, fun ε hε X _ ρ hρ hρe => ?_⟩
  have hμ : 0 < activity ε := EnsembleAux.activity_pos hε.1
  have hfin : ∀ n, IsFiniteMeasure (factorialMeasure ε f₀ ρ n) := fun n =>
    ⟨(factorialMeasure_univ_le hf hε.1 ρ hρ n).trans_lt ENNReal.one_lt_top⟩
  have hexp1 : 1 ≤ Real.exp (Λ * activity ε) := Real.one_le_exp (by positivity)
  set M : ℝ≥0∞ := ENNReal.ofReal (K * Real.exp (Λ * activity ε)) with hM
  have hM1 : 1 ≤ M := ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hK1 hexp1)
  have hMk : ∀ k ≤ r, ∫⁻ q, ∏ i, energyWeight κ (q i) ∂(factorialMeasure ε f₀ ρ k) ≤ M := fun k hk =>
    (lintegral_factorialMeasure_le hε ha (hexp ε hε.1) hρ (measurable_energyWeight κ)
      (energyWeight_record_le hρe hκ0.le) (hκk k hk)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hKk k hk) (Real.exp_pos _).le))
  refine (lintegral_cumulant_le _ (measurable_energyWeight κ) hM1 hMk).trans_eq ?_
  rw [hM, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    mul_pow, ← Real.exp_nat_mul]
  congr 1
  ring_nf

end Weight

end HardSphereFluctuations.Proofs.Kinetic.MarksAssemblyAux
