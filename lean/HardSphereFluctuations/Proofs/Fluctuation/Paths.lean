-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Hermite
public import HardSphereFluctuations.Proofs.Fluctuation.Paths.SequencePath
public import Mathlib.Probability.ProductMeasure
import HardSphereFluctuations.Proofs.FluidAndCoupling
import HardSphereFluctuations.Proofs.Fluctuation.Paths.Isonormal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

/-!
# Gaussian paths in `𝓗₋₁₀` from features, and the upper bound in (6.5)

One isonormal process realizes two families of features. If the features differ by at most `A κ N₅` and both have
increments of at most `A N₅ |t - s|^{1/2}`, dyadic chaining gives the error `C κ (log (1/κ))^{1/2}` for the supremum in
time of the norm (6.2).
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

/-- The law of a sequence of independent standard normal variables. -/
noncomputable abbrev normalSeq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

namespace PathsAux

/-! ### The weights -/

/-- The factor between a coefficient of `𝓗₋₁₀` and its square summable coordinate. -/
noncomputable def coordWeight (i : ModeIndex) : ℝ := (modeWeight i ^ 5)⁻¹

lemma modeWeight_pos (i : ModeIndex) : 0 < modeWeight i := zero_lt_one.trans_le (one_le_modeWeight i)

lemma coordWeight_pos (i : ModeIndex) : 0 < coordWeight i := by
  have h := modeWeight_pos i
  unfold coordWeight
  positivity

lemma summable_coordWeight : Summable coordWeight := by
  refine (summable_prod_of_nonneg fun i => (coordWeight_pos i).le).mpr
    ⟨fun j => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype]
  refine (HardSphereFluctuations.Proofs.hermite_series_summable_proof.mul_left 4).congr fun j => ?_
  have h : (0 : ℝ) < 1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ) := by positivity
  simp only [coordWeight, modeWeight, hermiteWeight10, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  norm_num

/-- The size of the feature of the mode `i`. -/
noncomputable def modeSize (a : ℝ) (i : ModeIndex) : ℝ := a * modeWeight i ^ ((5 : ℝ) / 2)

lemma modeSize_pos {a : ℝ} (ha : 0 < a) (i : ModeIndex) : 0 < modeSize a i :=
  mul_pos ha (Real.rpow_pos_of_pos (modeWeight_pos i) _)

lemma coordWeight_mul_modeSize_sq (a : ℝ) (i : ModeIndex) :
    coordWeight i ^ 2 * modeSize a i ^ 2 = a ^ 2 * coordWeight i := by
  have h := modeWeight_pos i
  have h1 : (modeWeight i ^ ((5 : ℝ) / 2)) ^ 2 = modeWeight i ^ 5 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h.le, ← Real.rpow_natCast _ 5]
    norm_num
  unfold modeSize
  rw [mul_pow, h1]
  unfold coordWeight
  field_simp

lemma exists_modeSize {A : ℝ} (hA : 0 ≤ A) :
    ∃ a : ℝ, 0 < a ∧ ∀ i : ModeIndex, A * testNorm5 (modeTest i) ≤ modeSize a i := by
  obtain ⟨C, hC, h⟩ := testNorm5_modeTest_le
  refine ⟨A * C + 1, by positivity, fun i => ?_⟩
  have h1 : 0 ≤ modeWeight i ^ ((5 : ℝ) / 2) := Real.rpow_nonneg (modeWeight_pos i).le _
  calc A * testNorm5 (modeTest i) ≤ A * (C * modeWeight i ^ ((5 : ℝ) / 2)) := mul_le_mul_of_nonneg_left (h i) hA
    _ ≤ modeSize (A * C + 1) i := by unfold modeSize; linarith

/-! ### Square sums of coordinate paths -/

section Coordinates

variable {T : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The sum of the weighted second moments of the coordinate suprema. -/
lemma lintegral_tsum_le {Y : ModeIndex → Ω → C(Icc (0 : ℝ) T, ℝ)} (hY : ∀ i, AEMeasurable (Y i) μ) {R a : ℝ}
    (h : ∀ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ((R * modeSize a i) ^ 2)) :
    ∫⁻ ω, ∑' i, ‖coordWeight i • Y i ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ((R * a) ^ 2 * ∑' i, coordWeight i) := by
  have h1 : ∀ i ω, ‖coordWeight i • Y i ω‖ₑ ^ 2 = ENNReal.ofReal (coordWeight i ^ 2) * ‖Y i ω‖ₑ ^ 2 :=
    fun i ω => by
      rw [enorm_smul, mul_pow, Real.enorm_eq_ofReal (coordWeight_pos i).le,
        ENNReal.ofReal_pow (coordWeight_pos i).le]
  simp only [h1]
  rw [lintegral_tsum fun i => ((hY i).enorm.pow_const 2).const_mul _, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (sq_nonneg _) (coordWeight_pos i).le)
      (summable_coordWeight.mul_left _)]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [lintegral_const_mul'' _ ((hY i).enorm.pow_const 2)]
  refine (mul_le_mul_right (h i) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  calc coordWeight i ^ 2 * (R * modeSize a i) ^ 2 = R ^ 2 * (coordWeight i ^ 2 * modeSize a i ^ 2) := by ring
    _ = (R * a) ^ 2 * coordWeight i := by rw [coordWeight_mul_modeSize_sq]; ring

lemma ae_summable {Y : ModeIndex → Ω → C(Icc (0 : ℝ) T, ℝ)} (hY : ∀ i, AEMeasurable (Y i) μ) {R a : ℝ}
    (h : ∀ i, ∫⁻ ω, ‖Y i ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ((R * modeSize a i) ^ 2)) :
    ∀ᵐ ω ∂μ, Summable fun i => ‖coordWeight i • Y i ω‖ ^ 2 := by
  have h1 : AEMeasurable (fun ω => ∑' i, ‖coordWeight i • Y i ω‖ₑ ^ 2) μ :=
    AEMeasurable.tsum fun i => ((hY i).const_smul (coordWeight i)).enorm.pow_const 2
  filter_upwards [ae_lt_top' h1 ((lintegral_tsum_le hY h).trans_lt ENNReal.ofReal_lt_top).ne] with ω hω
  exact summable_of_tsum_enorm hω.ne

end Coordinates

/-! ### The path tested with Schwartz functions -/

/-- The series of the pairing with a test converges. -/
lemma hasSum_testPairing (f : FluidTest) (y : HermiteNeg10) :
    HasSum (fun i : ModeIndex => hermiteCoord y i * hermiteCoeff f i) (testPairing f y) := by
  classical
  obtain ⟨L, hL⟩ := exists_testPairingCLM f
  have h := (lp.hasSum_single (E := fun _ : ModeIndex => ℝ) (p := 2) (by norm_num) y).mapL L
  rw [hL] at h
  refine h.congr_fun fun i => ?_
  rw [hL, testPairing, tsum_eq_single i fun k hk => ?_]
  · simp only [hermiteCoord, lp.single_apply_self]
  · simp only [hermiteCoord, lp.single_apply_ne _ _ _ hk, mul_zero, zero_mul]

section Field

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {T A : ℝ} {G : ℝ → FluidTest → K}

/-- A feature of a finite linear combination of tests. -/
lemma feature_sub_sum (hG : IsHermiteFeature T A G) {t : ℝ} (ht : t ∈ Icc 0 T) (f : FluidTest)
    (s : Finset ModeIndex) (c : ModeIndex → ℝ) :
    G t (f - ∑ i ∈ s, c i • modeTest i) = G t f - ∑ i ∈ s, c i • G t (modeTest i) := by
  let L : FluidTest →ₗ[ℝ] K := ⟨⟨G t, hG.add t ht⟩, hG.smul t ht⟩
  change L (f - ∑ i ∈ s, c i • modeTest i) = L f - ∑ i ∈ s, c i • L (modeTest i)
  simp only [map_sub, map_sum, map_smul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : K → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The Hermite expansion of the test converges in measure after the isonormal process. -/
lemma tendstoInMeasure_expansion (hW : IsCenteredGaussianFamily μ univ (fun x y : K => inner ℝ x y) W)
    (hG : IsHermiteFeature T A G) {t : ℝ} (ht : t ∈ Icc 0 T) (f : FluidTest) :
    TendstoInMeasure μ (fun (s : Finset ModeIndex) ω => ∑ i ∈ s, hermiteCoeff f i * W (G t (modeTest i)) ω)
      Filter.atTop (W (G t f)) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
  have h1 : ∀ s : Finset ModeIndex,
      eLpNorm ((fun ω => ∑ i ∈ s, hermiteCoeff f i * W (G t (modeTest i)) ω) - W (G t f)) 2 μ =
        ‖G t (f - ∑ i ∈ s, hermiteCoeff f i • modeTest i)‖ₑ := fun s => by
    have hL := hasLaw_sub_sum hW (G t f) s (hermiteCoeff f) fun i => G t (modeTest i)
    have h2 := lintegral_sq_of_hasLaw hL
    have hm : AEStronglyMeasurable
        (W (G t f) - fun ω => ∑ i ∈ s, hermiteCoeff f i * W (G t (modeTest i)) ω) μ :=
      hL.aemeasurable.aestronglyMeasurable
    rw [eLpNorm_sub_comm, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero (by norm_num) hm,
      feature_sub_sum hG ht]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, Pi.sub_apply]
    rw [h2, ENNReal.coe_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    rfl
  simp only [h1]
  have h2 : Filter.Tendsto (fun s : Finset ModeIndex =>
      A * testNorm5 (f - ∑ i ∈ s, hermiteCoeff f i • modeTest i)) Filter.atTop (nhds 0) := by
    simpa using (hermite_expansion f).const_mul A
  have h3 := squeeze_zero (fun s => norm_nonneg _) (fun s => hG.bound t ht _) h2
  have h4 := ENNReal.tendsto_ofReal h3
  simpa only [ofReal_norm, ENNReal.ofReal_zero] using h4

/-- The path of the weighted coordinates is a version of the field. -/
theorem isFieldPath_seqPath (hW : IsCenteredGaussianFamily μ univ (fun x y : K => inner ℝ x y) W)
    (hG : IsHermiteFeature T A G) {Y : ModeIndex → Ω → C(Icc (0 : ℝ) T, ℝ)} (hYm : ∀ i, AEMeasurable (Y i) μ)
    (hY : ∀ i, ∀ t : Icc (0 : ℝ) T, (fun ω => Y i ω t) =ᵐ[μ] W (G t (modeTest i)))
    (hs : ∀ᵐ ω ∂μ, Summable fun i => ‖coordWeight i • Y i ω‖ ^ 2) :
    IsFieldPath μ T (fun q => W (G q.1 q.2)) fun ω => seqPath fun i => coordWeight i • Y i ω := by
  refine ⟨aemeasurable_seqPath (fun i => (hYm i).const_smul (coordWeight i)) hs, fun t f => ?_⟩
  have h1 : ∀ᵐ ω ∂μ, Filter.Tendsto (fun s : Finset ModeIndex =>
      ∑ i ∈ s, hermiteCoeff f i * W (G t (modeTest i)) ω) Filter.atTop
      (nhds (testPairing f (seqPath (fun i => coordWeight i • Y i ω) t))) := by
    filter_upwards [hs, ae_all_iff.mpr fun i => hY i t] with ω h2 h3
    refine (hasSum_testPairing f _).congr_fun fun i => ?_
    have h4 := modeWeight_pos i
    change _ = modeWeight i ^ 5 * _ * _
    rw [seqPath_apply h2, ContinuousMap.smul_apply, h3 i, smul_eq_mul, coordWeight]
    field_simp
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto (Filter.atTop : Filter (Finset ModeIndex))
  have h5 := (tendstoInMeasure_expansion hW hG t.2 f).comp hu
  refine tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_) h5
  · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (hasLaw_eval hW _).aemeasurable.aestronglyMeasurable.const_mul _
  · filter_upwards [h1] with ω hω
    exact hω.comp hu

omit [IsProbabilityMeasure μ] in
/-- Additivity of the isonormal process. -/
lemma ae_map_sub (hW : IsCenteredGaussianFamily μ univ (fun x y : K => inner ℝ x y) W) (x y : K) :
    (fun ω => W x ω - W y ω) =ᵐ[μ] W (x - y) := by
  have h := hasLaw_sub_sum hW (x - y) Finset.univ ![1, -1] ![x, y]
  have h1 := lintegral_sq_of_hasLaw h
  have h2 : x - y - ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i • (![x, y] : Fin 2 → K) i = 0 := by
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  rw [h2, nnnorm_zero, zero_pow two_ne_zero, ENNReal.coe_zero,
    lintegral_eq_zero_iff' (h.aemeasurable.enorm.pow_const 2)] at h1
  filter_upwards [h1] with ω hω
  have h3 : W (x - y) ω - ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i * W ((![x, y] : Fin 2 → K) i) ω = 0 := by
    simpa using hω
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul] at h3
  linarith

/-- The coordinates of the difference of two families of features. -/
lemma mode_difference {κ a : ℝ} (hκ : 0 < κ) (ha : ∀ i : ModeIndex, A * testNorm5 (modeTest i) ≤ modeSize a i)
    {G' : ℝ → FluidTest → K} (hG : IsHermiteFeature T A G) (hG' : IsHermiteFeature T A G')
    (h : ∀ t ∈ Icc 0 T, ∀ f : FluidTest, ‖G t f - G' t f‖ ≤ A * κ * testNorm5 f) (i : ModeIndex) :
    (∀ t ∈ Icc 0 T, ‖G t (modeTest i) - G' t (modeTest i)‖ ≤ 2 * modeSize a i * κ) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ‖(G t (modeTest i) - G' t (modeTest i)) - (G s (modeTest i) - G' s (modeTest i))‖ ≤
          2 * modeSize a i * Real.sqrt |t - s| := by
  refine ⟨fun t ht => ?_, fun s hs t ht => ?_⟩
  · have h0 := norm_nonneg (G t (modeTest i) - G' t (modeTest i))
    have h1 := h t ht (modeTest i)
    have h2 := mul_le_mul_of_nonneg_right (ha i) hκ.le
    linarith
  · have h1 := hG.increment s hs t ht (modeTest i)
    have h2 := hG'.increment s hs t ht (modeTest i)
    have h3 := mul_le_mul_of_nonneg_right (ha i) (Real.sqrt_nonneg |t - s|)
    have h4 : (G t (modeTest i) - G' t (modeTest i)) - (G s (modeTest i) - G' s (modeTest i)) =
        (G t (modeTest i) - G s (modeTest i)) - (G' t (modeTest i) - G' s (modeTest i)) := by abel
    rw [h4]
    linarith [norm_sub_le (G t (modeTest i) - G s (modeTest i)) (G' t (modeTest i) - G' s (modeTest i))]

end Field

end PathsAux

open PathsAux in
/-- There is an isonormal process `W` on `K` such that any two families of features have paths in `C([0, T], 𝓗₋₁₀)` for
the fields `W (G t f)` and `W (G' t f)`, with the uniform root mean square distance of (6.5) if they are close. -/
theorem exists_isonormal_paths (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A) :
    ∃ W : K → (ℕ → ℝ) → ℝ, IsCenteredGaussianFamily normalSeq univ (fun x y => inner ℝ x y) W ∧
      ∃ C : ℝ, 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 2 → ∀ G G' : ℝ → FluidTest → K,
        IsHermiteFeature T A G → IsHermiteFeature T A G' →
        (∀ t ∈ Icc 0 T, ∀ f : FluidTest, ‖G t f - G' t f‖ ≤ A * κ * testNorm5 f) →
        ∃ X X' : (ℕ → ℝ) → C(Icc (0 : ℝ) T, HermiteNeg10),
          IsFieldPath normalSeq T (fun q => W (G q.1 q.2)) X ∧
          IsFieldPath normalSeq T (fun q => W (G' q.1 q.2)) X' ∧
          (∫⁻ ω, ‖X ω - X' ω‖ₑ ^ 2 ∂normalSeq) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (C * κ * Real.sqrt (Real.log (1 / κ))) := by
  obtain ⟨W, hW, hver⟩ := exists_isonormal K hT
  obtain ⟨a, ha, hsize⟩ := exists_modeSize hA
  obtain ⟨C, hC, hsup⟩ := exists_sup_bound hT
  have hS : 0 ≤ ∑' i, coordWeight i := tsum_nonneg fun i => (coordWeight_pos i).le
  refine ⟨W, hW, 2 * C * a * Real.sqrt (∑' i, coordWeight i + 1), by positivity, ?_⟩
  intro κ hκ hκ2 G G' hG hG' hclose
  -- the coordinate paths of one family
  have single : ∀ H : ℝ → FluidTest → K, IsHermiteFeature T A H →
      ∃ Y : ModeIndex → (ℕ → ℝ) → C(Icc (0 : ℝ) T, ℝ), (∀ i, AEMeasurable (Y i) normalSeq) ∧
        (∀ i, ∀ t : Icc (0 : ℝ) T, (fun ω => Y i ω t) =ᵐ[normalSeq] W (H t (modeTest i))) ∧
        ∀ᵐ ω ∂normalSeq, Summable fun i => ‖coordWeight i • Y i ω‖ ^ 2 := by
    intro H hH
    choose Y hYm hY using fun i : ModeIndex => hver (fun t => H t (modeTest i)) (A * testNorm5 (modeTest i))
      fun s hs t ht => hH.increment s hs t ht (modeTest i)
    refine ⟨Y, hYm, hY, ae_summable hYm (R := 2 * C * (1 / 2) * Real.sqrt (Real.log (1 / (1 / 2)))) (a := a)
      fun i => ?_⟩
    have hp := modeSize_pos ha i
    refine (hsup K (ℕ → ℝ) normalSeq W hW (fun t => H t (modeTest i)) (2 * modeSize a i) (1 / 2)
      (mul_pos two_pos hp) one_half_pos le_rfl (fun t ht => ?_) (fun s hs t ht => ?_) (Y i) (hY i)).trans_eq ?_
    · linarith [hH.bound t ht (modeTest i), hsize i]
    · refine (hH.increment s hs t ht (modeTest i)).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      linarith [hsize i]
    · congr 2
      ring
  obtain ⟨Y, hYm, hY, hs⟩ := single G hG
  obtain ⟨Y', hYm', hY', hs'⟩ := single G' hG'
  refine ⟨_, _, isFieldPath_seqPath hW hG hYm hY hs, isFieldPath_seqPath hW hG' hYm' hY' hs', ?_⟩
  -- the coordinates of the difference
  set r : ℝ := 2 * C * κ * Real.sqrt (Real.log (1 / κ))
  have hr : 0 ≤ r := by positivity
  have hdiff : ∀ i, ∫⁻ ω, ‖Y i ω - Y' i ω‖ₑ ^ 2 ∂normalSeq ≤ ENNReal.ofReal ((r * modeSize a i) ^ 2) := by
    intro i
    obtain ⟨h1, h2⟩ := mode_difference hκ hsize hG hG' hclose i
    refine (hsup K (ℕ → ℝ) normalSeq W hW (fun t => G t (modeTest i) - G' t (modeTest i)) (2 * modeSize a i) κ
      (mul_pos two_pos (modeSize_pos ha i)) hκ hκ2 h1 h2 (fun ω => Y i ω - Y' i ω) fun t => ?_).trans_eq ?_
    · exact ((hY i t).sub (hY' i t)).trans (ae_map_sub hW _ _)
    · congr 2
      simp only [r]
      ring
  have htotal : ∫⁻ ω, ‖(seqPath fun i => coordWeight i • Y i ω) - seqPath fun i => coordWeight i • Y' i ω‖ₑ ^ 2
      ∂normalSeq ≤ ENNReal.ofReal ((r * a) ^ 2 * ∑' i, coordWeight i) := by
    refine (lintegral_mono_ae ?_).trans (lintegral_tsum_le (fun i => (hYm i).sub (hYm' i)) hdiff)
    filter_upwards [hs, hs'] with ω h1 h2
    rw [seqPath_sub h1 h2]
    simp only [← smul_sub]
    exact seqPath_enorm_sq_le _
  refine (ENNReal.rpow_le_rpow htotal one_half_pos.le).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (sq_nonneg _) hS) one_half_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hr ha.le)]
  calc r * a * Real.sqrt (∑' i, coordWeight i) ≤ r * a * Real.sqrt (∑' i, coordWeight i + 1) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (mul_nonneg hr ha.le)
    _ = 2 * C * a * Real.sqrt (∑' i, coordWeight i + 1) * κ * Real.sqrt (Real.log (1 / κ)) := by
        simp only [r]
        ring

end HardSphereFluctuations.Proofs.Fluctuation
