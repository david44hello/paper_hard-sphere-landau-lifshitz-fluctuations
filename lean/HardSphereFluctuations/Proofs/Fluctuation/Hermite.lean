-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
public import HardSphereFluctuations.Proofs.Fluctuation.Hermite.Sobolev
import HardSphereFluctuations.Proofs.FluidAndCoupling
import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# Hermite functions as tests

The Hermite functions are Schwartz functions, orthonormal in `L²(ℝ³)`, with `N₅(ψ_j) ≤ C (1 + |j|)^{5/2}`. The
Hermite series of a pair of Schwartz tests converges in `H⁵`, with rapidly decreasing coefficients.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology

/-- The index set of the coefficients of `𝓗₋₁₀`. -/
abbrev ModeIndex := (Fin 3 → ℕ) × Fin 4

/-- `1 + |j|`. -/
noncomputable def modeWeight (i : ModeIndex) : ℝ := 1 + ((i.1 0 + i.1 1 + i.1 2 : ℕ) : ℝ)

lemma one_le_modeWeight (i : ModeIndex) : 1 ≤ modeWeight i := by
  unfold modeWeight; exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- The ground mode of the temperature. -/
def groundMode : ModeIndex := (0, 3)

theorem hermiteFn3_schwartz (j : Fin 3 → ℕ) : ∃ ψ : SchwartzMap Vec3 ℝ, ∀ x : Vec3, ψ x = hermiteFn3 j x :=
  HermiteAux.exists_hermiteS j

/-- `ψ_j` as a Schwartz function. -/
noncomputable def hermiteTest (j : Fin 3 → ℕ) : SchwartzMap Vec3 ℝ := (hermiteFn3_schwartz j).choose

lemma hermiteTest_apply (j : Fin 3 → ℕ) (x : Vec3) : hermiteTest j x = hermiteFn3 j x :=
  (hermiteFn3_schwartz j).choose_spec x

/-- The test with `ψ_j` in the component `i.2` and zero in the others. -/
noncomputable def modeTest (i : ModeIndex) : FluidTest :=
  ⟨fun a => if a.castSucc = i.2 then hermiteTest i.1 else 0, if i.2 = 3 then hermiteTest i.1 else 0⟩

lemma component_modeTest (i : ModeIndex) (c : Fin 4) :
    (modeTest i).component c = if c = i.2 then hermiteTest i.1 else 0 := by
  obtain ⟨j, e⟩ := i
  refine Fin.lastCases ?_ (fun a => ?_) c
  · simp only [FluidTest.component, modeTest, Fin.snoc_last]
    congr 1
    exact propext ⟨fun h => h.symm, fun h => h.symm⟩
  · simp only [FluidTest.component, modeTest, Fin.snoc_castSucc]

theorem hermiteFn3_orthonormal (j k : Fin 3 → ℕ) :
    ∫ x : Vec3, hermiteFn3 j x * hermiteFn3 k x = if j = k then 1 else 0 := by
  rw [← HermiteAux.inner_hS, HermiteAux.inner_cl]
  simp only [HermiteAux.hS_apply]

lemma hermiteCoeff_modeTest (i k : ModeIndex) : hermiteCoeff (modeTest i) k = if k = i then 1 else 0 := by
  unfold hermiteCoeff
  rw [component_modeTest]
  by_cases h2 : k.2 = i.2
  · simp only [h2, ite_true, hermiteTest_apply, hermiteFn3_orthonormal, Prod.ext_iff, and_true]
  · have h : k ≠ i := fun h => h2 (congrArg Prod.snd h)
    simp [h2, h]

/-- Testing with a Hermite mode gives the coefficient. -/
lemma testPairing_modeTest (i : ModeIndex) (y : HermiteNeg10) : testPairing (modeTest i) y = hermiteCoord y i := by
  unfold testPairing
  rw [tsum_eq_single i fun k hk => by rw [hermiteCoeff_modeTest, ite_eq_right hk, mul_zero],
    hermiteCoeff_modeTest, ite_eq_left rfl, mul_one]

/-- The norm of `𝓗₋₁₀` is (6.2). -/
theorem hermiteNeg10_norm_sq (y : HermiteNeg10) :
    ‖y‖ ^ 2 = ∑' j : Fin 3 → ℕ, hermiteWeight10 j * ∑ c : Fin 4, hermiteCoord y (j, c) ^ 2 := by
  have h1 : ‖y‖ ^ 2 = ∑' i : (Fin 3 → ℕ) × Fin 4, y i ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hs : Summable fun i : (Fin 3 → ℕ) × Fin 4 => y i ^ 2 := by
    have h := (lp.memℓp y).summable (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] using h
  rw [h1, hs.tsum_prod]
  refine tsum_congr fun j => ?_
  rw [tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h0 : (0 : ℝ) < 1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ) := by positivity
  unfold hermiteWeight10 hermiteCoord
  simp only
  field_simp

namespace HermiteAux

lemma hermiteTest_eq (j : Fin 3 → ℕ) : hermiteTest j = hS j := by
  ext x; rw [hermiteTest_apply, hS_apply]

lemma testNorm5_eq (f : FluidTest) : testNorm5 f = Real.sqrt (∑ c : Fin 4, h5 (f.component c)) := rfl

lemma hermiteCoeff_eq (f : FluidTest) (i : ModeIndex) : hermiteCoeff f i = coef (f.component i.2) i.1 := by
  unfold hermiteCoeff coef
  rw [inner_cl]
  simp only [hS_apply]

/-- A component of a test as a linear map. -/
noncomputable def componentL (c : Fin 4) : FluidTest →ₗ[ℝ] SchwartzMap Vec3 ℝ where
  toFun f := f.component c
  map_add' f g := by
    refine Fin.lastCases ?_ (fun a => ?_) c
    · simp only [FluidTest.component, Fin.snoc_last]; rfl
    · simp only [FluidTest.component, Fin.snoc_castSucc]; rfl
  map_smul' a f := by
    refine Fin.lastCases ?_ (fun b => ?_) c
    · simp only [FluidTest.component, Fin.snoc_last]; rfl
    · simp only [FluidTest.component, Fin.snoc_castSucc]; rfl

/-- The part of the term `i` of the Hermite series in the component `c`. -/
noncomputable def term (f : FluidTest) (c : Fin 4) (i : ModeIndex) : SchwartzMap Vec3 ℝ :=
  if c = i.2 then coef (f.component i.2) i.1 • hS i.1 else 0

lemma component_expansion (f : FluidTest) (s : Finset ModeIndex) (c : Fin 4) :
    (f - ∑ i ∈ s, hermiteCoeff f i • modeTest i).component c = f.component c - ∑ i ∈ s, term f c i := by
  change componentL c _ = _
  rw [map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  change hermiteCoeff f i • (modeTest i).component c = _
  rw [component_modeTest, hermiteCoeff_eq, hermiteTest_eq, term]
  split_ifs
  · rfl
  · rw [smul_zero]

lemma pair_injective (c : Fin 4) : Function.Injective fun j : Fin 3 → ℕ => ((j, c) : ModeIndex) :=
  fun _ _ h => congrArg Prod.fst h

lemma term_pair (f : FluidTest) (c : Fin 4) (j : Fin 3 → ℕ) :
    term f c (j, c) = coef (f.component c) j • hS j := by simp [term]

lemma term_eq_zero (f : FluidTest) (c : Fin 4) (i : ModeIndex)
    (hi : i ∉ Set.range fun j : Fin 3 → ℕ => ((j, c) : ModeIndex)) : term f c i = 0 := by
  have h : c ≠ i.2 := fun h => hi ⟨i.1, by rw [h]⟩
  simp [term, h]

lemma hasSum_term (f : FluidTest) (c : Fin 4) : HasSum (fun i => cl (term f c i)) (cl (f.component c)) := by
  rw [← (pair_injective c).hasSum_iff fun i hi => by rw [term_eq_zero f c i hi, map_zero]]
  refine (hasSum_coef (f.component c)).congr_fun ?_
  intro j
  simp only [Function.comp_apply, term_pair, map_smul]

lemma summable_term (f : FluidTest) (c : Fin 4) : Summable fun i => ‖cl ((opD ^ 5) (term f c i))‖ := by
  rw [← (pair_injective c).summable_iff fun i hi => by
    rw [term_eq_zero f c i hi, map_zero, map_zero, norm_zero]]
  refine (summable_opD_coef (f.component c)).congr fun j => ?_
  simp only [Function.comp_apply, term_pair]

end HermiteAux

open HermiteAux in
theorem testNorm5_modeTest_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ModeIndex,
    testNorm5 (modeTest i) ≤ C * modeWeight i ^ ((5 : ℝ) / 2) := by
  obtain ⟨C, hC, hb⟩ := exists_opD_bound
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun i => ?_⟩
  have hw : 0 < modeWeight i := zero_lt_one.trans_le (one_le_modeWeight i)
  have h1 : ∑ c : Fin 4, h5 ((modeTest i).component c) = h5 (hS i.1) := by
    rw [Finset.sum_eq_single i.2]
    · rw [component_modeTest, ite_eq_left rfl, hermiteTest_eq]
    · intro c _ hc
      rw [component_modeTest, ite_eq_right hc, h5_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : h5 (hS i.1) ≤ C * modeWeight i ^ 5 := by
    have h := h5_le (hS i.1)
    rw [norm_cl_hS, one_mul] at h
    exact h.trans (hb i.1)
  have h3 : Real.sqrt (modeWeight i ^ 5) = modeWeight i ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hw.le]
    norm_num
  rw [testNorm5_eq, h1, ← h3, ← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt h2

theorem hermiteCoeff_decay (f : FluidTest) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ModeIndex, |hermiteCoeff f i| ≤ C * (modeWeight i ^ n)⁻¹ := by
  refine ⟨∑ c : Fin 4, ‖HermiteAux.cl ((HermiteAux.numOp ^ n) (f.component c))‖,
    Finset.sum_nonneg fun c _ => norm_nonneg _, fun i => ?_⟩
  have hw : 0 < modeWeight i := zero_lt_one.trans_le (one_le_modeWeight i)
  rw [HermiteAux.hermiteCoeff_eq]
  refine (HermiteAux.coef_decay (f.component i.2) n i.1).trans
    (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_pos hw n).le))
  exact Finset.single_le_sum (f := fun c => ‖HermiteAux.cl ((HermiteAux.numOp ^ n) (f.component c))‖)
    (fun c _ => norm_nonneg _) (Finset.mem_univ i.2)

/-- The Hermite series converges in `H⁵`. -/
theorem hermite_expansion (f : FluidTest) :
    Tendsto (fun s : Finset ModeIndex => testNorm5 (f - ∑ i ∈ s, hermiteCoeff f i • modeTest i)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : Finset ModeIndex => ∑ c : Fin 4,
      HermiteAux.h5 (f.component c - ∑ i ∈ s, HermiteAux.term f c i)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun c _ =>
      HermiteAux.tendsto_h5 (HermiteAux.hasSum_term f c) (HermiteAux.summable_term f c)
    simpa using h
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun s => ?_
  simp only [Function.comp_apply, HermiteAux.testNorm5_eq, HermiteAux.component_expansion]

/-- Testing with a pair of Schwartz functions is a bounded linear functional on `𝓗₋₁₀`. -/
theorem exists_testPairingCLM (f : FluidTest) :
    ∃ L : HermiteNeg10 →L[ℝ] ℝ, ∀ y, L y = testPairing f y := by
  obtain ⟨C, hC, hdec⟩ := hermiteCoeff_decay f 8
  -- the weighted coefficients are square summable
  have hsum : Summable fun i : ModeIndex => (modeWeight i ^ 3)⁻¹ ^ 2 := by
    have h := HardSphereFluctuations.Proofs.hermite_series_summable_proof
    refine (summable_prod_of_nonneg fun i => sq_nonneg _).mpr ⟨fun j => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype]
    refine Summable.of_nonneg_of_le (fun j => Finset.sum_nonneg fun c _ => sq_nonneg _) (fun j => ?_) (h.mul_left 4)
    have hw : ∀ c : Fin 4, 1 ≤ modeWeight (j, c) := fun c => one_le_modeWeight _
    have hb : ∀ c : Fin 4, (modeWeight (j, c) ^ 3)⁻¹ ^ 2 ≤
        hermiteWeight10 j * (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ 5 := fun c => by
      have h1 := hw c
      change ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ 3)⁻¹ ^ 2 ≤ ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ 10)⁻¹ * _
      change 1 ≤ 1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ) at h1
      set s := 1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)
      have hs : 0 < s := zero_lt_one.trans_le h1
      have e1 : (s ^ 10)⁻¹ * s ^ 5 = (s ^ 5)⁻¹ := by field_simp
      rw [e1, inv_pow, ← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
    calc ∑ c : Fin 4, (modeWeight (j, c) ^ 3)⁻¹ ^ 2
        ≤ ∑ _c : Fin 4, hermiteWeight10 j * (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ 5 := Finset.sum_le_sum fun c _ => hb c
      _ = 4 * (hermiteWeight10 j * (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ 5) := by simp
  have hmem : Memℓp (fun i : ModeIndex => modeWeight i ^ 5 * hermiteCoeff f i) 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hsum.mul_left (C ^ 2))
    have h1 := hdec i
    have hw : 0 < modeWeight i := zero_lt_one.trans_le (one_le_modeWeight i)
    rw [← mul_pow]
    refine sq_le_sq' ?_ ?_
    · have := abs_le.mp (show |modeWeight i ^ 5 * hermiteCoeff f i| ≤ C * (modeWeight i ^ 3)⁻¹ from ?_)
      · exact this.1
      · rw [abs_mul, abs_of_pos (by positivity)]
        calc modeWeight i ^ 5 * |hermiteCoeff f i| ≤ modeWeight i ^ 5 * (C * (modeWeight i ^ 8)⁻¹) := by gcongr
          _ = C * (modeWeight i ^ 3)⁻¹ := by field_simp
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos (by positivity)]
      calc modeWeight i ^ 5 * |hermiteCoeff f i| ≤ modeWeight i ^ 5 * (C * (modeWeight i ^ 8)⁻¹) := by gcongr
        _ = C * (modeWeight i ^ 3)⁻¹ := by field_simp
  refine ⟨innerSL ℝ (⟨_, hmem⟩ : HermiteNeg10), fun y => ?_⟩
  rw [innerSL_apply_apply, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  simp only [RCLike.inner_apply, conj_trivial, hermiteCoord, modeWeight]
  ring

end HardSphereFluctuations.Proofs.Fluctuation
