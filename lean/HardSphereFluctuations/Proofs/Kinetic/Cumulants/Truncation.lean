-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Limit

@[expose] public section

/-!
# Removal of the bounds on the functions of the records

The envelope `G` is cut at the height `n`, and `g` is set to zero where `‖g‖ > n`. The bounds do not depend on `n`.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantsAux

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

variable {R : Type*} [MeasurableSpace R]

/-! ### The cut functions -/

/-- The envelope cut at the height `n`. -/
noncomputable def cutEnv {R : Type*} (G : R → ℝ≥0∞) (n : ℕ) (x : R) : ℝ := (min (G x) n).toReal

section Cut

variable {G : R → ℝ≥0∞}

omit [MeasurableSpace R] in
theorem ofReal_cutEnv (n : ℕ) (x : R) : ENNReal.ofReal (cutEnv G n x) = min (G x) n :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))

omit [MeasurableSpace R] in
theorem cutEnv_nonneg (n : ℕ) (x : R) : 0 ≤ cutEnv G n x := ENNReal.toReal_nonneg

theorem isBM_cutEnv (hG : Measurable G) (n : ℕ) : IsBM (cutEnv G n) := by
  refine ⟨(hG.min measurable_const).ennreal_toReal, n, fun x => ?_⟩
  rw [abs_of_nonneg (cutEnv_nonneg n x)]
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg n) (by
    rw [ENNReal.ofReal_natCast]
    exact min_le_right _ _)

omit [MeasurableSpace R] in
theorem tendsto_cut (x : R) : Tendsto (fun n : ℕ => min (G x) (n : ℝ≥0∞)) atTop (𝓝 (G x)) := by
  have h := (tendsto_const_nhds (x := G x)).min ENNReal.tendsto_nat_nhds_top
  rwa [min_eq_left le_top] at h

theorem realEnvelope_cut {F : ∀ n : ℕ, Measure (Fin n → R)} {μ : ℝ} {M : ℝ≥0∞} (hMtop : M ≠ ∞)
    (hM : ∀ r : ℕ, 1 ≤ r → ∀ k : Fin r → ℕ, (∀ i, 1 ≤ k i) → ∑ i, k i ≤ 4 →
      ENNReal.ofReal (μ ^ r) * ∫⁻ q, ∏ i, G (q i) ^ k i ∂(factorialCumulant F r).totalVariation ≤ M) (n : ℕ) :
    RealEnvelope F μ (cutEnv G n) M.toReal := by
  intro r hr k hk hk4
  rw [ENNReal.ofReal_toReal hMtop]
  refine le_trans (mul_le_mul_right (lintegral_mono fun q => ?_) _) (hM r hr k hk hk4)
  refine Finset.prod_le_prod fun i _ => ?_
  rw [ofReal_cutEnv]
  exact pow_le_pow_left₀ zero_le (min_le_left _ _) _

/-- `g` where `‖g‖ ≤ n`, and zero elsewhere. -/
noncomputable def cutFun {R E : Type*} [NormedAddCommGroup E] (g : R → E) (n : ℕ) : R → E :=
  {x | ‖g x‖ ≤ n}.indicator g

variable {E : Type*} [NormedAddCommGroup E] {g : R → E}

theorem stronglyMeasurable_cutFun (hg : StronglyMeasurable g) (n : ℕ) : StronglyMeasurable (cutFun g n) :=
  hg.indicator (hg.norm.measurable measurableSet_Iic)

omit [MeasurableSpace R] in
theorem norm_cutFun_le (g : R → E) (n : ℕ) (x : R) : ‖cutFun g n x‖ ≤ ‖g x‖ := norm_indicator_le_norm_self _ _

omit [MeasurableSpace R] in
theorem norm_cutFun_le_nat (g : R → E) (n : ℕ) (x : R) : ‖cutFun g n x‖ ≤ n := by
  unfold cutFun
  by_cases h : x ∈ {x | ‖g x‖ ≤ n}
  · rw [indicator_of_mem h]
    exact h
  · rw [indicator_of_notMem h, norm_zero]
    exact Nat.cast_nonneg n

omit [MeasurableSpace R] in
theorem norm_cutFun_le_cutEnv (hgG : ∀ q, ‖g q‖ₑ ≤ G q) (n : ℕ) (x : R) : ‖cutFun g n x‖ ≤ cutEnv G n x := by
  rw [← ENNReal.ofReal_le_ofReal_iff (cutEnv_nonneg n x), ofReal_cutEnv]
  refine le_min ?_ ?_
  · refine le_trans ?_ (hgG x)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_cutFun_le g n x)
  · rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (norm_cutFun_le_nat g n x)

omit [MeasurableSpace R] in
theorem tendsto_cutFun (g : R → E) (x : R) : Tendsto (fun n => cutFun g n x) atTop (𝓝 (g x)) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖g x‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have h : x ∈ {x | ‖g x‖ ≤ (n : ℝ)} := hn₀.trans (Nat.cast_le.2 hn)
  exact (indicator_of_mem h g).symm

end Cut

/-! ### The limits -/

section Limits

variable {ε : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {ρ : RecordRule R}
  [∀ n, IsFiniteMeasure (factorialMeasure ε f₀ ρ n)] {G : R → ℝ≥0∞} {M : ℝ≥0∞}

/-- The envelope is integrable against `F_1`. -/
theorem lintegral_envelope_lt_top (hε : 0 < ε) (hG : Measurable G) (hMtop : M ≠ ∞)
    (hM : ∀ r : ℕ, 1 ≤ r → ∀ k : Fin r → ℕ, (∀ i, 1 ≤ k i) → ∑ i, k i ≤ 4 →
      ENNReal.ofReal (activity ε ^ r) *
        ∫⁻ q, ∏ i, G (q i) ^ k i ∂(factorialCumulant (factorialMeasure ε f₀ ρ) r).totalVariation ≤ M) :
    ∫⁻ q : Fin 1 → R, G (q 0) ∂(factorialMeasure ε f₀ ρ 1) < ∞ := by
  have hμ := activity_pos hε
  refine lt_of_le_of_lt (lintegral_le_of_tendsto (l := atTop) (C := ENNReal.ofReal (M.toReal / activity ε))
    (Y := fun (n : ℕ) (q : Fin 1 → R) => ENNReal.ofReal (cutEnv G n (q 0))) (fun n => ?_) (fun q => ?_) fun n => ?_)
    ENNReal.ofReal_lt_top
  · exact ((isBM_cutEnv hG n).1.comp (measurable_pi_apply 0)).ennreal_ofReal.aemeasurable
  · simp only [ofReal_cutEnv]
    exact tendsto_cut (q 0)
  · have hb := isBM_cutEnv hG n
    have hk := (abs_le.1 (abs_kap1_le hμ ENNReal.toReal_nonneg hb (cutEnv_nonneg n) (realEnvelope_cut hMtop hM n))).2
    rw [kap1, cumInt_one _ hb] at hk
    have hi := integrable_prod (isBM_one hb) (factorialMeasure ε f₀ ρ 1)
    simp only [prodInt, Fin.prod_univ_one, Matrix.cons_val] at hk hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun q => cutEnv_nonneg n (q 0))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hμ, mul_comm]
    exact hk

variable [IsProbabilityMeasure (grandCanonicalLaw ε f₀)]

omit [∀ n, IsFiniteMeasure (factorialMeasure ε f₀ ρ n)] [IsProbabilityMeasure (grandCanonicalLaw ε f₀)]
  [MeasurableSpace R] in
theorem tendsto_markSum {V : Type*} [AddCommMonoid V] [TopologicalSpace V] [ContinuousAdd V] {h : ℕ → R → V}
    {h' : R → V} (hh : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (h' x))) (ω : Config) :
    Tendsto (fun n => markSum ρ (h n) ω) atTop (𝓝 (markSum ρ h' ω)) :=
  tendsto_finsetSum _ fun i _ => hh (ρ ω.1 ω.2 i)

section Central

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  {g : R → E}

omit [∀ n, IsFiniteMeasure (factorialMeasure ε f₀ ρ n)] [IsProbabilityMeasure (grandCanonicalLaw ε f₀)]
  [CompleteSpace E] [SecondCountableTopology E] in
theorem tendsto_mean_cut (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (hg : StronglyMeasurable g)
    (hi : Integrable (fun q : Fin 1 → R => g (q 0)) (factorialMeasure ε f₀ ρ 1)) :
    Tendsto (fun n => ∫ ω, markSum ρ (cutFun g n) ω ∂(grandCanonicalLaw ε f₀)) atTop
      (𝓝 (∫ ω, markSum ρ g ω ∂(grandCanonicalLaw ε f₀))) := by
  refine tendsto_integral_of_dominated_convergence (markSum ρ fun x => ‖g x‖)
    (fun n => aestronglyMeasurable_markSum hρ (stronglyMeasurable_cutFun hg n))
    (integrable_markSum hε hρ hg.norm hi.norm) (fun n => ae_of_all _ fun ω => ?_)
    (ae_of_all _ fun ω => tendsto_markSum (tendsto_cutFun g) ω)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_cutFun_le g n _)

theorem ofReal_central_le (hMtop : M ≠ ∞) :
    ENNReal.ofReal (15 * M.toReal + 12 * M.toReal ^ 2) ≤ 100 * (M + M ^ 2) := by
  have hm : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have h : (100 : ℝ≥0∞) * (M + M ^ 2) = ENNReal.ofReal (100 * (M.toReal + M.toReal ^ 2)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add hm (by positivity), ENNReal.ofReal_pow hm,
      ENNReal.ofReal_toReal hMtop, ENNReal.ofReal_ofNat]
  rw [h]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg M.toReal])

theorem fourth_central_aux (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (hg : StronglyMeasurable g)
    (hG : Measurable G) (hgG : ∀ q, ‖g q‖ₑ ≤ G q) (hMtop : M ≠ ∞)
    (hM : ∀ r : ℕ, 1 ≤ r → ∀ k : Fin r → ℕ, (∀ i, 1 ≤ k i) → ∑ i, k i ≤ 4 →
      ENNReal.ofReal (activity ε ^ r) *
        ∫⁻ q, ∏ i, G (q i) ^ k i ∂(factorialCumulant (factorialMeasure ε f₀ ρ) r).totalVariation ≤ M) :
    ∫⁻ ω, ‖markSum ρ g ω - ∫ ω', markSum ρ g ω' ∂(grandCanonicalLaw ε f₀)‖ₑ ^ 4 ∂(grandCanonicalLaw ε f₀) ≤
      100 * (M + M ^ 2) := by
  have hi : Integrable (fun q : Fin 1 → R => g (q 0)) (factorialMeasure ε f₀ ρ 1) :=
    ⟨(hg.comp_measurable (measurable_pi_apply 0)).aestronglyMeasurable,
      lt_of_le_of_lt (lintegral_mono fun q => hgG (q 0)) (lintegral_envelope_lt_top hε hG hMtop hM)⟩
  refine lintegral_le_of_tendsto (l := (atTop : Filter ℕ))
    (Y := fun n ω => ‖markSum ρ (cutFun g n) ω -
      ∫ ω', markSum ρ (cutFun g n) ω' ∂(grandCanonicalLaw ε f₀)‖ₑ ^ 4) (fun n => ?_) (fun ω => ?_) fun n => ?_
  · exact ((aestronglyMeasurable_markSum hρ (stronglyMeasurable_cutFun hg n)).sub
      aestronglyMeasurable_const).enorm.pow_const 4
  · have h := (tendsto_markSum (ρ := ρ) (tendsto_cutFun g) ω).sub (tendsto_mean_cut hε hρ hg hi)
    exact ((ENNReal.continuous_pow 4).tendsto _).comp h.enorm
  · exact (central_bounded_le hε hρ (stronglyMeasurable_cutFun hg n) (norm_cutFun_le_nat g n)
      (norm_cutFun_le_cutEnv hgG n) ENNReal.toReal_nonneg (realEnvelope_cut hMtop hM n)).trans
      (ofReal_central_le hMtop)

end Central

theorem ofReal_moment_le (hMtop : M ≠ ∞) :
    ENNReal.ofReal (15 * M.toReal + 32 * M.toReal ^ 2 + 12 * M.toReal ^ 3 + M.toReal ^ 4) ≤
      100 * (M + M ^ 2 + M ^ 3 + M ^ 4) := by
  have hm : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have h : (100 : ℝ≥0∞) * (M + M ^ 2 + M ^ 3 + M ^ 4) =
      ENNReal.ofReal (100 * (M.toReal + M.toReal ^ 2 + M.toReal ^ 3 + M.toReal ^ 4)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hm (by positivity),
      ENNReal.ofReal_pow hm, ENNReal.ofReal_pow hm, ENNReal.ofReal_pow hm, ENNReal.ofReal_toReal hMtop,
      ENNReal.ofReal_ofNat]
  rw [h]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := pow_nonneg hm 2
  have h3 := pow_nonneg hm 3
  have h4 := pow_nonneg hm 4
  linarith

omit [∀ n, IsFiniteMeasure (factorialMeasure ε f₀ ρ n)] [IsProbabilityMeasure (grandCanonicalLaw ε f₀)]
  [MeasurableSpace R] in
theorem markSum_cut_eq (n : ℕ) (ω : Config) :
    markSum ρ (fun x => min (G x) (n : ℝ≥0∞)) ω = ENNReal.ofReal (markSum ρ (cutEnv G n) ω) := by
  unfold markSum
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => cutEnv_nonneg n _]
  simp only [ofReal_cutEnv]

omit [IsProbabilityMeasure (grandCanonicalLaw ε f₀)] in
theorem fourth_moment_cut_le (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N))
    (hG : Measurable G) {m : ℝ} (hm : 0 ≤ m) (n : ℕ)
    (hE : RealEnvelope (factorialMeasure ε f₀ ρ) (activity ε) (cutEnv G n) m) :
    ∫⁻ ω, markSum ρ (fun x => min (G x) (n : ℝ≥0∞)) ω ^ 4 ∂(grandCanonicalLaw ε f₀) ≤
      ENNReal.ofReal (15 * m + 32 * m ^ 2 + 12 * m ^ 3 + m ^ 4) := by
  have hμ := activity_pos hε
  have hb := isBM_cutEnv hG n
  have h0 := cutEnv_nonneg (G := G) n
  have hS : ∀ ω, 0 ≤ markSum ρ (cutEnv G n) ω := fun ω => Finset.sum_nonneg fun i _ => h0 _
  have h := moment_four_eq hε hρ hb hb hb hb
  have hpt : ∀ ω, markSum ρ (fun x => min (G x) (n : ℝ≥0∞)) ω ^ 4 =
      ENNReal.ofReal (markSum ρ (cutEnv G n) ω * (markSum ρ (cutEnv G n) ω *
        (markSum ρ (cutEnv G n) ω * markSum ρ (cutEnv G n) ω))) := by
    intro ω
    rw [markSum_cut_eq, ← ENNReal.ofReal_pow (hS ω)]
    congr 1
    ring
  simp only [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun ω =>
    mul_nonneg (hS ω) (mul_nonneg (hS ω) (mul_nonneg (hS ω) (hS ω)))), h.2]
  exact ENNReal.ofReal_le_ofReal (moment_combination_le (abs_kap1_le hμ hm hb h0 hE) (abs_kap2_le hμ hm hb h0 hE)
    (abs_kap3_le hμ hm hb h0 hE) (abs_kap4_le hμ hm hb h0 hE))

omit [IsProbabilityMeasure (grandCanonicalLaw ε f₀)] in
theorem fourth_moment_aux (hε : 0 < ε)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N))
    (hG : Measurable G) (hMtop : M ≠ ∞)
    (hM : ∀ r : ℕ, 1 ≤ r → ∀ k : Fin r → ℕ, (∀ i, 1 ≤ k i) → ∑ i, k i ≤ 4 →
      ENNReal.ofReal (activity ε ^ r) *
        ∫⁻ q, ∏ i, G (q i) ^ k i ∂(factorialCumulant (factorialMeasure ε f₀ ρ) r).totalVariation ≤ M) :
    ∫⁻ ω, markSum ρ G ω ^ 4 ∂(grandCanonicalLaw ε f₀) ≤ 100 * (M + M ^ 2 + M ^ 3 + M ^ 4) := by
  refine lintegral_le_of_tendsto (l := (atTop : Filter ℕ))
    (Y := fun n ω => markSum ρ (fun x => min (G x) (n : ℝ≥0∞)) ω ^ 4) (fun n => ?_) (fun ω => ?_) fun n => ?_
  · exact (aemeasurable_markSum hρ (hG.min measurable_const)).pow_const 4
  · exact ((ENNReal.continuous_pow 4).tendsto _).comp (tendsto_markSum (ρ := ρ) (fun x => tendsto_cut x) ω)
  · exact (fourth_moment_cut_le hε hρ hG ENNReal.toReal_nonneg n (realEnvelope_cut hMtop hM n)).trans
      (ofReal_moment_le hMtop)

end Limits

end HardSphereFluctuations.Proofs.Kinetic.CumulantsAux
