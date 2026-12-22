-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import HardSphereFluctuations.Proofs.GaussianCoupling
public import HardSphereFluctuations.Proofs.FluidAndCoupling
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators ENNReal
open Filter Topology MeasureTheory ProbabilityTheory

/-! ### Gaussian series with coefficients in `ℓ²(ℕ)` -/

/-- The law of a sequence of independent standard normal variables on `ℕ → ℝ`. -/
noncomputable def stdGaussianSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)

instance : IsProbabilityMeasure stdGaussianSeqMeasure := by
  unfold stdGaussianSeqMeasure
  infer_instance

lemma stdGaussianSeqMeasure_eval_hasLaw (m : ℕ) :
    ProbabilityTheory.HasLaw (fun ω : ℕ → ℝ => ω m)
      (ProbabilityTheory.gaussianReal 0 1) stdGaussianSeqMeasure := by
  refine ⟨(measurable_pi_apply m).aemeasurable, ?_⟩
  exact Measure.infinitePi_map_eval (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1) m

lemma stdGaussianSeqMeasure_iIndepFun_eval :
    ProbabilityTheory.iIndepFun (fun (m : ℕ) (ω : ℕ → ℝ) => ω m) stdGaussianSeqMeasure :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
    (X := fun _ => id) (fun _ => measurable_id)

lemma stdGaussianSeqMeasure_scaled_eval_hasLaw (c : ℝ) (m : ℕ) :
    ProbabilityTheory.HasLaw (fun ω : ℕ → ℝ => c * ω m)
      (ProbabilityTheory.gaussianReal 0 (⟨c ^ 2, sq_nonneg c⟩ : NNReal)) stdGaussianSeqMeasure := by
  have hEval := stdGaussianSeqMeasure_eval_hasLaw m
  have hMeas : Measurable (fun x : ℝ => c * x) := measurable_const_mul c
  refine ⟨hMeas.aemeasurable.comp_aemeasurable hEval.aemeasurable, ?_⟩
  have hComp : (fun ω : ℕ → ℝ => c * ω m) = (fun x : ℝ => c * x) ∘ (fun ω => ω m) := rfl
  rw [hComp, ← Measure.map_map hMeas (measurable_pi_apply m), hEval.map_eq]
  have hScale := ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : NNReal)) c
  rw [hScale]
  congr 1
  · ring
  · exact Subtype.ext (by simp)

/-- Characteristic function of a finite linear combination `∑ m ∈ s, a m * ω m` on `stdGaussianSeqMeasure`. -/
lemma stdGaussianSeqMeasure_finsetSum_charFun (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    charFun (stdGaussianSeqMeasure.map (fun ω : ℕ → ℝ => ∑ m ∈ s, a m * ω m)) t =
      Complex.exp (-((∑ m ∈ s, (a m) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
  have hInd : ProbabilityTheory.iIndepFun
      (fun (m : ℕ) (ω : ℕ → ℝ) => a m * ω m) stdGaussianSeqMeasure :=
    stdGaussianSeqMeasure_iIndepFun_eval.comp (fun m x => a m * x)
      (fun m => measurable_const_mul (a m))
  have hProd := (hInd.restrict s).charFun_map_fun_finsetSum_eq_prod
    (fun m _ => (measurable_const_mul (a m) |>.comp (measurable_pi_apply m)).aemeasurable)
  have hEval := congrArg (fun f => f t) hProd
  rw [Finset.prod_apply] at hEval
  change charFun (stdGaussianSeqMeasure.map (fun ω => ∑ i ∈ s, ((fun x => a i * x) ∘ fun ω => ω i) ω)) t = _
  rw [hEval]
  have hTerm : ∀ m ∈ s,
      charFun (stdGaussianSeqMeasure.map ((fun x : ℝ => a m * x) ∘ fun ω : ℕ → ℝ => ω m)) t =
        Complex.exp (-(((a m) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
    intro m _
    change charFun (stdGaussianSeqMeasure.map (fun ω : ℕ → ℝ => a m * ω m)) t = _
    rw [(stdGaussianSeqMeasure_scaled_eval_hasLaw (a m) m).map_eq]
    let vm : NNReal := ⟨(a m) ^ 2, sq_nonneg (a m)⟩
    rw [ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := vm) t]
    congr 1
    have hvm : (vm : ℂ) = (((a m) ^ 2 : ℝ) : ℂ) := congrArg Complex.ofReal rfl
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    rw [hvm]
    ring
  rw [Finset.prod_congr rfl hTerm, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]

/-- If `a ∈ ℓ²(ℕ)` and the series `∑ m, a m * ω m` converges almost everywhere to `X`, then `X` has the law
`N(0, ∑' m, (a m)²)`. -/
theorem gaussianSeries_hasLaw {a : ℕ → ℝ} (ha : Summable (fun m => (a m) ^ 2))
    {X : (ℕ → ℝ) → ℝ} (hXmeas : AEMeasurable X stdGaussianSeqMeasure)
    (hLim : ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun N => ∑ m ∈ Finset.range N, a m * ω m) atTop (nhds (X ω))) :
    ProbabilityTheory.HasLaw X
      (ProbabilityTheory.gaussianReal 0 ⟨∑' m, (a m) ^ 2, tsum_nonneg (fun _ => sq_nonneg _)⟩)
      stdGaussianSeqMeasure := by
  refine ⟨hXmeas, ?_⟩
  have _ : IsProbabilityMeasure (stdGaussianSeqMeasure.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hXmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let v_lim : NNReal := ⟨∑' m, (a m) ^ 2, tsum_nonneg (fun _ => sq_nonneg _)⟩
  have _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v_lim) := inferInstance
  apply Measure.ext_of_charFun
  ext t
  have hTendMap : Tendsto
      (fun N => charFun (stdGaussianSeqMeasure.map (fun ω => ∑ m ∈ Finset.range N, a m * ω m)) t)
      atTop (nhds (charFun (stdGaussianSeqMeasure.map X) t)) := by
    have hEqN : ∀ N : ℕ,
        charFun (stdGaussianSeqMeasure.map (fun ω => ∑ m ∈ Finset.range N, a m * ω m)) t =
          ∫ ω, Complex.exp (((t * ∑ m ∈ Finset.range N, a m * ω m : ℝ) : ℂ) * Complex.I)
            ∂stdGaussianSeqMeasure := by
      intro N
      rw [charFun_apply_real, integral_map]
      · refine integral_congr_ae (Eventually.of_forall fun ω => by simp [mul_comm])
      · exact (Finset.measurable_sum _ fun m _ =>
          (measurable_const_mul (a m)).comp (measurable_pi_apply m)).aemeasurable
      · exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))).aestronglyMeasurable
    have hEqX : charFun (stdGaussianSeqMeasure.map X) t =
        ∫ ω, Complex.exp (((t * X ω : ℝ) : ℂ) * Complex.I) ∂stdGaussianSeqMeasure := by
      rw [charFun_apply_real, integral_map hXmeas]
      · refine integral_congr_ae (Eventually.of_forall fun ω => by simp [mul_comm])
      · exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))).aestronglyMeasurable
    simp_rw [hEqN, hEqX]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro N
      have hM : Measurable (fun ω : ℕ → ℝ => ∑ m ∈ Finset.range N, a m * ω m) :=
        Finset.measurable_sum _ fun m _ => (measurable_const_mul (a m)).comp (measurable_pi_apply m)
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).measurable.comp hM |>.aestronglyMeasurable
    · intro N
      refine Eventually.of_forall fun ω => ?_
      rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hLim] with ω hω
      have hCont : Continuous (fun x : ℝ => Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
      exact (hCont.tendsto (X ω)).comp hω
  have hTendGauss : Tendsto
      (fun N => charFun (stdGaussianSeqMeasure.map (fun ω => ∑ m ∈ Finset.range N, a m * ω m)) t)
      atTop
      (nhds (charFun (ProbabilityTheory.gaussianReal 0
        ⟨∑' m, (a m) ^ 2, tsum_nonneg (fun _ => sq_nonneg _)⟩) t)) := by
    simp_rw [stdGaussianSeqMeasure_finsetSum_charFun]
    rw [ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := v_lim) t]
    have hSum : Tendsto (fun N => ∑ m ∈ Finset.range N, (a m) ^ 2) atTop
        (nhds (∑' m, (a m) ^ 2)) := ha.hasSum.tendsto_sum_nat
    have hCont : Continuous (fun v : ℝ => Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2)) := by fun_prop
    have hT := (hCont.tendsto (∑' m, (a m) ^ 2)).comp hSum
    have hEqR : Complex.exp ((t : ℂ) * (0 : ℝ) * Complex.I - (v_lim : ℂ) * (t : ℂ) ^ 2 / 2) =
        Complex.exp (-((∑' m, (a m) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
      congr 1
      have hv : ((v_lim : NNReal) : ℝ) = ∑' m, (a m) ^ 2 := rfl
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
      rw [show (v_lim : ℂ) = ((∑' m, (a m) ^ 2 : ℝ) : ℂ) by exact_mod_cast hv]
      ring
    rwa [hEqR]
  exact tendsto_nhds_unique hTendMap hTendGauss

/-- Gaussian series on `stdGaussianSeqMeasure` whose coefficients are pairwise orthogonal in `ℓ²(ℕ)` are independent
(`iIndepFun`). -/
theorem gaussianSeries_iIndepFun_of_orthogonal {m : ℕ}
    {a : Fin m → ℕ → ℝ}
    (ha : ∀ i : Fin m, Summable (fun n => (a i n) ^ 2))
    (hOrth : ∀ i j : Fin m, i ≠ j → ∑' n, a i n * a j n = 0)
    {X : Fin m → (ℕ → ℝ) → ℝ}
    (hXmeas : ∀ i : Fin m, AEMeasurable (X i) stdGaussianSeqMeasure)
    (hLim : ∀ i : Fin m, ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun N => ∑ n ∈ Finset.range N, a i n * ω n) atTop (nhds (X i ω))) :
    ProbabilityTheory.iIndepFun X stdGaussianSeqMeasure := by
  rw [ProbabilityTheory.iIndepFun_iff_charFunDual_pi hXmeas]
  intro L
  let u : Fin m → ℝ := fun i => L (Pi.single i 1)
  have hL_eq : ∀ x : Fin m → ℝ, L x = ∑ i : Fin m, u i * x i := by
    intro x
    have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hXlaw : ∀ i : Fin m,
      ProbabilityTheory.HasLaw (X i)
        (ProbabilityTheory.gaussianReal 0
          ⟨∑' n, (a i n) ^ 2, tsum_nonneg (fun _ => sq_nonneg _)⟩)
        stdGaussianSeqMeasure := fun i => gaussianSeries_hasLaw (ha i) (hXmeas i) (hLim i)
  have hProdSummable : ∀ i j : Fin m, Summable (fun n => a i n * a j n) := by
    intro i j
    refine Summable.of_norm_bounded (g := fun n => ((a i n) ^ 2 + (a j n) ^ 2) / 2)
      (((ha i).add (ha j)).div_const 2) fun n => ?_
    rw [Real.norm_eq_abs]
    have h1 : 0 ≤ (|a i n| - |a j n|) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs, sq_abs] at h1
    rw [abs_mul]
    linarith
  let c : ℕ → ℝ := fun n => ∑ i : Fin m, u i * a i n
  have hcSq_eq : ∀ n : ℕ, (c n) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, (u i * u j) * (a i n * a j n) := by
    intro n
    dsimp only [c]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcSummable : Summable (fun n => (c n) ^ 2) := by
    simp_rw [hcSq_eq]
    exact summable_sum fun i _ => summable_sum fun j _ =>
      (hProdSummable i j).mul_left (u i * u j)
  have hcTsum : (∑' n, (c n) ^ 2) = ∑ i : Fin m, (u i) ^ 2 * (∑' n, (a i n) ^ 2) := by
    simp_rw [hcSq_eq]
    rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ =>
      (hProdSummable i j).mul_left (u i * u j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum (fun j _ => (hProdSummable i j).mul_left (u i * u j))]
    rw [Finset.sum_eq_single i]
    · rw [tsum_mul_left]; simp_rw [← sq]
    · intro j _ hji
      rw [tsum_mul_left, hOrth i j hji.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hLimComb : ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun N => ∑ n ∈ Finset.range N, c n * ω n) atTop (nhds (L (fun i => X i ω))) := by
    have hAll : ∀ᵐ ω ∂stdGaussianSeqMeasure, ∀ i : Fin m,
        Tendsto (fun N => ∑ n ∈ Finset.range N, a i n * ω n) atTop (nhds (X i ω)) :=
      ae_all_iff.mpr hLim
    filter_upwards [hAll] with ω hω
    rw [hL_eq]
    have hSumT : Tendsto (fun N => ∑ i : Fin m, u i * ∑ n ∈ Finset.range N, a i n * ω n)
        atTop (nhds (∑ i : Fin m, u i * X i ω)) :=
      tendsto_finsetSum Finset.univ fun i _ => (hω i).const_mul (u i)
    refine hSumT.congr fun N => ?_
    calc ∑ i : Fin m, u i * ∑ n ∈ Finset.range N, a i n * ω n
        = ∑ i : Fin m, ∑ n ∈ Finset.range N, (u i * a i n) * ω n := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ = ∑ n ∈ Finset.range N, ∑ i : Fin m, (u i * a i n) * ω n := Finset.sum_comm
      _ = ∑ n ∈ Finset.range N, c n * ω n := by
          refine Finset.sum_congr rfl fun n _ => by simp only [c, Finset.sum_mul]
  have hMeasVec : AEMeasurable (fun ω i => X i ω) stdGaussianSeqMeasure :=
    aemeasurable_pi_iff.mpr hXmeas
  have hMeasL : AEMeasurable (fun ω => L (fun i => X i ω)) stdGaussianSeqMeasure :=
    L.continuous.measurable.aemeasurable.comp_aemeasurable hMeasVec
  have hLawL := gaussianSeries_hasLaw hcSummable hMeasL hLimComb
  rw [charFunDual_eq_charFun_map_one, AEMeasurable.map_map_of_aemeasurable
    L.continuous.measurable.aemeasurable hMeasVec]
  change charFun (stdGaussianSeqMeasure.map (fun ω => L (fun i => X i ω))) 1 = _
  let vc : NNReal := ⟨∑' n, (c n) ^ 2, tsum_nonneg (fun _ => sq_nonneg _)⟩
  rw [hLawL.map_eq, ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := vc) 1]
  have hLHS : Complex.exp (((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - (vc : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2) =
      Complex.exp (-((∑ i : Fin m, (u i) ^ 2 * (∑' n, (a i n) ^ 2) : ℝ) : ℂ) / 2) := by
    congr 1
    have hv : (vc : ℂ) = ((∑' n, (c n) ^ 2 : ℝ) : ℂ) := congrArg Complex.ofReal rfl
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, one_pow, mul_one]
    rw [hv, hcTsum]
    ring
  rw [hLHS]
  have hRHS : ∀ i : Fin m,
      charFunDual (stdGaussianSeqMeasure.map (X i))
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℝ) i)) =
      Complex.exp (-(((u i) ^ 2 * ∑' n, (a i n) ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    rw [charFunDual_eq_charFun_map_one, AEMeasurable.map_map_of_aemeasurable
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℝ) i)).continuous.measurable.aemeasurable
      (hXmeas i)]
    have hCompEq : ((L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℝ) i)) ∘ X i) =
        (fun x : ℝ => u i * x) ∘ X i := by
      funext ω
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.single_apply, u]
      have hsm : Pi.single i (X i ω) = X i ω • Pi.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      rw [hsm, map_smul, smul_eq_mul, mul_comm]
    rw [hCompEq, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (u i)).aemeasurable
      (hXmeas i), (hXlaw i).map_eq]
    have hScale := ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ))
      (v := ⟨∑' n, (a i n) ^ 2, tsum_nonneg (fun _ => sq_nonneg _)⟩) (u i)
    simp only [mul_zero] at hScale
    rw [hScale, ProbabilityTheory.charFun_gaussianReal]
    congr 1
    have hvr : (((NNReal.mk ((u i) ^ 2) (sq_nonneg _) *
        ⟨∑' n, (a i n) ^ 2, tsum_nonneg (fun _ => sq_nonneg _)⟩ : NNReal) : ℝ)) =
        (u i) ^ 2 * ∑' n, (a i n) ^ 2 := rfl
    have hvc : (((NNReal.mk ((u i) ^ 2) (sq_nonneg _) *
        ⟨∑' n, (a i n) ^ 2, tsum_nonneg (fun _ => sq_nonneg _)⟩ : NNReal) : ℂ)) =
        (((u i) ^ 2 * ∑' n, (a i n) ^ 2 : ℝ) : ℂ) := congrArg Complex.ofReal hvr
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, one_pow, mul_one]
    rw [hvc]
    ring
  rw [Finset.prod_congr rfl fun i _ => hRHS i, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

/-! ### The Haar system and the Schauder functions on `[0, 1]` -/

/-- Dyadic level `n = ⌊log₂ m⌋` for `m ≥ 1`. -/
def haarLvl (m : ℕ) : ℕ := Nat.log 2 m

/-- Dyadic offset `k = m - 2^n` for `m ≥ 1`. -/
def haarOff (m : ℕ) : ℕ := m - 2 ^ Nat.log 2 m

lemma haarLvl_pow_add {n k : ℕ} (hk : k < 2 ^ n) : haarLvl (2 ^ n + k) = n := by
  unfold haarLvl
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)]
  exact ⟨Nat.le_add_right _ _, by rw [pow_succ, mul_two]; omega⟩

lemma haarOff_pow_add {n k : ℕ} (hk : k < 2 ^ n) : haarOff (2 ^ n + k) = k := by
  unfold haarOff
  rw [show Nat.log 2 (2 ^ n + k) = n from haarLvl_pow_add hk]
  omega

/-- Dyadic endpoints `k / 2^n`, `(2k + 1) / 2^{n+1}`, `(k + 1) / 2^n`. -/
noncomputable def dyadL (n k : ℕ) : ℝ := (k : ℝ) / (2 : ℝ) ^ n
noncomputable def dyadM (n k : ℕ) : ℝ := (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (n + 1)
noncomputable def dyadR (n k : ℕ) : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ n

lemma dyadL_lt_dyadM (n k : ℕ) : dyadL n k < dyadM n k := by
  unfold dyadL dyadM
  rw [pow_succ]
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_lt_div_iff₀ hp (by positivity)]
  linarith

lemma dyadM_lt_dyadR (n k : ℕ) : dyadM n k < dyadR n k := by
  unfold dyadM dyadR
  rw [pow_succ]
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_lt_div_iff₀ (by positivity) hp]
  linarith

lemma dyadM_eq_mid (n k : ℕ) : 2 * dyadM n k = dyadL n k + dyadR n k := by
  unfold dyadL dyadM dyadR
  rw [pow_succ]
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hp]
  ring

lemma dyadL_succ_even (n k : ℕ) : dyadL (n + 1) (2 * k) = dyadL n k := by
  unfold dyadL; rw [pow_succ]; push_cast; field_simp

lemma dyadR_succ_even (n k : ℕ) : dyadR (n + 1) (2 * k) = dyadM n k := by
  unfold dyadR dyadM; push_cast; rfl

lemma dyadL_succ_odd (n k : ℕ) : dyadL (n + 1) (2 * k + 1) = dyadM n k := by
  unfold dyadL dyadM; push_cast; rfl

lemma dyadR_succ_odd (n k : ℕ) : dyadR (n + 1) (2 * k + 1) = dyadR n k := by
  unfold dyadR; rw [pow_succ]; push_cast; field_simp; ring

lemma dyadR_sub_dyadL (n k : ℕ) : dyadR n k - dyadL n k = 1 / (2 : ℝ) ^ n := by
  unfold dyadL dyadR; field_simp; ring

/-- Haar basis function at level `n`, offset `k` (`0 ≤ k < 2^n`). -/
noncomputable def haarLevel (n k : ℕ) (u : ℝ) : ℝ :=
  if dyadL n k ≤ u ∧ u < dyadM n k then Real.sqrt ((2 : ℝ) ^ n)
  else if dyadM n k ≤ u ∧ u < dyadR n k then -Real.sqrt ((2 : ℝ) ^ n)
  else 0

/-- The Haar system on `[0, 1)`, indexed by `ℕ`. -/
noncomputable def haar (m : ℕ) (u : ℝ) : ℝ :=
  if m = 0 then (if (0 : ℝ) ≤ u ∧ u < 1 then 1 else 0)
  else haarLevel (haarLvl m) (haarOff m) u

/-- Schauder tent function at level `n`, offset `k`. -/
noncomputable def schauderLevel (n k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ n) * max 0 (min (t - dyadL n k) (dyadR n k - t))

/-- The Schauder functions `schauder m t = ∫_0^t haar m`, indexed by `ℕ`. -/
noncomputable def schauder (m : ℕ) (t : ℝ) : ℝ :=
  if m = 0 then max 0 (min 1 t)
  else schauderLevel (haarLvl m) (haarOff m) t

lemma haar_pow_add {n k : ℕ} (hk : k < 2 ^ n) (u : ℝ) :
    haar (2 ^ n + k) u = haarLevel n k u := by
  unfold haar
  have hne : 2 ^ n + k ≠ 0 := by positivity
  rw [ite_eq_right hne, haarLvl_pow_add hk, haarOff_pow_add hk]

lemma schauder_pow_add {n k : ℕ} (hk : k < 2 ^ n) (t : ℝ) :
    schauder (2 ^ n + k) t = schauderLevel n k t := by
  unfold schauder
  have hne : 2 ^ n + k ≠ 0 := by positivity
  rw [ite_eq_right hne, haarLvl_pow_add hk, haarOff_pow_add hk]

lemma schauderLevel_continuous (n k : ℕ) : Continuous (schauderLevel n k) := by
  unfold schauderLevel; fun_prop

lemma schauder_continuous (m : ℕ) : Continuous (schauder m) := by
  unfold schauder
  split_ifs
  · fun_prop
  · exact schauderLevel_continuous _ _

lemma schauderLevel_nonneg (n k : ℕ) (t : ℝ) : 0 ≤ schauderLevel n k t :=
  mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)

lemma schauderLevel_le_peak (n k : ℕ) (t : ℝ) :
    schauderLevel n k t ≤ Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1) := by
  unfold schauderLevel
  have h1 : max 0 (min (t - dyadL n k) (dyadR n k - t)) ≤ 1 / (2 : ℝ) ^ (n + 1) := by
    refine max_le (by positivity) ?_
    have hsum : (t - dyadL n k) + (dyadR n k - t) = 1 / (2 : ℝ) ^ n := by
      unfold dyadL dyadR; field_simp; ring
    have hmin2 : 2 * min (t - dyadL n k) (dyadR n k - t) ≤ (t - dyadL n k) + (dyadR n k - t) :=
      by linarith [min_le_left (t - dyadL n k) (dyadR n k - t),
        min_le_right (t - dyadL n k) (dyadR n k - t)]
    rw [pow_succ]
    have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ (by positivity)]
    have h3 : (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * 2) = 2 := by field_simp
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg ((2 : ℝ) ^ n))
  simpa [div_eq_mul_inv] using h2

lemma schauderLevel_support_unique {n k₁ k₂ : ℕ} {t : ℝ}
    (h1 : schauderLevel n k₁ t ≠ 0) (h2 : schauderLevel n k₂ t ≠ 0) : k₁ = k₂ := by
  have hInt : ∀ k : ℕ, schauderLevel n k t ≠ 0 → dyadL n k < t ∧ t < dyadR n k := by
    intro k hk
    unfold schauderLevel at hk
    have hm : 0 < min (t - dyadL n k) (dyadR n k - t) := by
      by_contra hle; push Not at hle
      exact hk (by rw [max_eq_left hle, mul_zero])
    exact ⟨by linarith [lt_min_iff.mp hm |>.1], by linarith [lt_min_iff.mp hm |>.2]⟩
  obtain ⟨hl1, hr1⟩ := hInt k₁ h1
  obtain ⟨hl2, hr2⟩ := hInt k₂ h2
  unfold dyadL at hl1 hl2; unfold dyadR at hr1 hr2
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1' : (k₁ : ℝ) < t * (2 : ℝ) ^ n ∧ t * (2 : ℝ) ^ n < (k₁ : ℝ) + 1 :=
    ⟨(div_lt_iff₀ hp).mp hl1, (lt_div_iff₀ hp).mp hr1⟩
  have h2' : (k₂ : ℝ) < t * (2 : ℝ) ^ n ∧ t * (2 : ℝ) ^ n < (k₂ : ℝ) + 1 :=
    ⟨(div_lt_iff₀ hp).mp hl2, (lt_div_iff₀ hp).mp hr2⟩
  have hk12 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := lt_trans h1'.1 h2'.2
  have hk21 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := lt_trans h2'.1 h1'.2
  have h12 : k₁ < k₂ + 1 := by exact_mod_cast hk12
  have h21 : k₂ < k₁ + 1 := by exact_mod_cast hk21
  omega

lemma schauder_eq_zero_of_le_zero (m : ℕ) {t : ℝ} (ht : t ≤ 0) : schauder m t = 0 := by
  unfold schauder
  split_ifs with hm
  · have hmin : min 1 t ≤ 0 := le_trans (min_le_right 1 t) ht
    exact max_eq_left hmin
  · unfold schauderLevel
    have hL : 0 ≤ dyadL (haarLvl m) (haarOff m) := by unfold dyadL; positivity
    have hmin : min (t - dyadL (haarLvl m) (haarOff m)) (dyadR (haarLvl m) (haarOff m) - t) ≤ 0 :=
      le_trans (min_le_left _ _) (by linarith)
    rw [max_eq_left hmin, mul_zero]

lemma haar_measurable (m : ℕ) : Measurable (haar m) := by
  unfold haar
  split_ifs
  · exact measurable_const.ite (measurableSet_Ico) measurable_const
  · unfold haarLevel
    exact measurable_const.ite measurableSet_Ico
      (measurable_const.ite measurableSet_Ico measurable_const)

/-- `∫_{u ∈ [0, 1)} haar m u * 1_{u < t} = schauder m t` for all real `t`. -/
lemma integral_haar_mul_lt (m : ℕ) (t : ℝ) :
    (∫ u in Set.Ico (0 : ℝ) 1, haar m u * (if u < t then (1 : ℝ) else 0)) = schauder m t := by
  have hMeasIco : ∀ a b : ℝ, a ≤ b →
      (∫ u in Set.Ico a b, (if u < t then (1 : ℝ) else 0)) = max 0 (min b t - a) := by
    intro a b hab
    have hEq : (fun u : ℝ => if u < t then (1 : ℝ) else 0) =
        (Set.Iio t).indicator (fun _ => (1 : ℝ)) := by
      funext u; simp [Set.indicator]
    rw [hEq, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hInter : Set.Iio t ∩ Set.Ico a b = Set.Ico a (min b t) := by
      ext u; simp [and_left_comm, and_comm]
    rw [hInter, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico, max_comm]
  by_cases hm : m = 0
  · subst hm
    unfold haar schauder
    simp only [↓reduceIte]
    have hEq : Set.EqOn (fun u : ℝ => (if (0 : ℝ) ≤ u ∧ u < 1 then (1 : ℝ) else 0) *
        (if u < t then (1 : ℝ) else 0))
        (fun u : ℝ => if u < t then (1 : ℝ) else 0) (Set.Ico 0 1) := by
      intro u hu; simp [hu.1, hu.2]
    rw [setIntegral_congr_fun measurableSet_Ico hEq, hMeasIco 0 1 zero_le_one, sub_zero]
  · set n := haarLvl m
    set k := haarOff m
    have hk : k < 2 ^ n := by
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      have hge : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
      rw [pow_succ, mul_two] at hlt
      dsimp only [n, k, haarLvl, haarOff]; omega
    have h0L : (0 : ℝ) ≤ dyadL n k := by unfold dyadL; positivity
    have hR1 : dyadR n k ≤ 1 := by
      unfold dyadR
      rw [div_le_one (by positivity)]
      have : k + 1 ≤ 2 ^ n := hk
      exact_mod_cast this
    have hLM := dyadL_lt_dyadM n k
    have hMR := dyadM_lt_dyadR n k
    have hSubL : Set.Ico (dyadL n k) (dyadM n k) ⊆ Set.Ico 0 1 :=
      fun u hu => ⟨le_trans h0L hu.1, lt_of_lt_of_le (lt_trans hu.2 hMR) hR1⟩
    have hSubR : Set.Ico (dyadM n k) (dyadR n k) ⊆ Set.Ico 0 1 :=
      fun u hu => ⟨le_trans h0L (le_trans hLM.le hu.1), lt_of_lt_of_le hu.2 hR1⟩
    have hDecomp : ∀ u : ℝ, haar m u * (if u < t then (1 : ℝ) else 0) =
        (Set.Ico (dyadL n k) (dyadM n k)).indicator
          (fun u => Real.sqrt ((2 : ℝ) ^ n) * (if u < t then (1 : ℝ) else 0)) u -
        (Set.Ico (dyadM n k) (dyadR n k)).indicator
          (fun u => Real.sqrt ((2 : ℝ) ^ n) * (if u < t then (1 : ℝ) else 0)) u := by
      intro u
      unfold haar haarLevel
      rw [ite_eq_right hm]
      change (if dyadL n k ≤ u ∧ u < dyadM n k then Real.sqrt ((2 : ℝ) ^ n)
        else if dyadM n k ≤ u ∧ u < dyadR n k then -Real.sqrt ((2 : ℝ) ^ n) else 0) *
        (if u < t then (1 : ℝ) else 0) = _
      by_cases h1 : dyadL n k ≤ u ∧ u < dyadM n k
      · have h2 : ¬ (dyadM n k ≤ u ∧ u < dyadR n k) := fun h => not_lt.mpr h.1 h1.2
        simp [h1, h2, Set.indicator, Set.mem_Ico]
      · by_cases h2 : dyadM n k ≤ u ∧ u < dyadR n k
        · simp [h1, h2, Set.indicator, Set.mem_Ico]; split_ifs <;> ring
        · simp [h1, h2, Set.indicator, Set.mem_Ico]
    simp_rw [hDecomp]
    have hInt1 : IntegrableOn
        ((Set.Ico (dyadL n k) (dyadM n k)).indicator
          (fun u => Real.sqrt ((2 : ℝ) ^ n) * (if u < t then (1 : ℝ) else 0)))
        (Set.Ico 0 1) := by
      refine (integrableOn_const (C := Real.sqrt ((2 : ℝ) ^ n))
        (hs := measure_Ico_lt_top.ne)).mono'
        ((measurable_const.mul (measurable_const.ite measurableSet_Iio measurable_const)).indicator
          measurableSet_Ico).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      by_cases h : u ∈ Set.Ico (dyadL n k) (dyadM n k)
      · simp only [Set.indicator_of_mem h, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        split_ifs <;> simp [Real.sqrt_nonneg]
      · simp [Set.indicator_of_notMem h, Real.sqrt_nonneg]
    have hInt2 : IntegrableOn
        ((Set.Ico (dyadM n k) (dyadR n k)).indicator
          (fun u => Real.sqrt ((2 : ℝ) ^ n) * (if u < t then (1 : ℝ) else 0)))
        (Set.Ico 0 1) := by
      refine (integrableOn_const (C := Real.sqrt ((2 : ℝ) ^ n))
        (hs := measure_Ico_lt_top.ne)).mono'
        ((measurable_const.mul (measurable_const.ite measurableSet_Iio measurable_const)).indicator
          measurableSet_Ico).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      by_cases h : u ∈ Set.Ico (dyadM n k) (dyadR n k)
      · simp only [Set.indicator_of_mem h, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        split_ifs <;> simp [Real.sqrt_nonneg]
      · simp [Set.indicator_of_notMem h, Real.sqrt_nonneg]
    rw [integral_sub hInt1 hInt2,
      setIntegral_indicator measurableSet_Ico, setIntegral_indicator measurableSet_Ico,
      Set.inter_eq_self_of_subset_right hSubL, Set.inter_eq_self_of_subset_right hSubR,
      integral_const_mul, integral_const_mul,
      hMeasIco (dyadL n k) (dyadM n k) hLM.le, hMeasIco (dyadM n k) (dyadR n k) hMR.le,
      ← mul_sub]
    unfold schauder
    rw [ite_eq_right hm]
    unfold schauderLevel
    congr 1
    have hMid := dyadM_eq_mid n k
    rcases le_total t (dyadL n k) with h1 | h1
    · rw [min_eq_right (le_trans h1 hLM.le), min_eq_right (le_trans h1 (le_trans hLM.le hMR.le)),
        max_eq_left (by linarith), max_eq_left (by linarith), sub_self,
        max_eq_left (le_trans (min_le_left _ _) (by linarith))]
    · rcases le_total t (dyadM n k) with h2 | h2
      · rw [min_eq_right h2, min_eq_right (le_trans h2 hMR.le),
          max_eq_right (by linarith), max_eq_left (by linarith), sub_zero,
          min_eq_left (by linarith), max_eq_right (by linarith)]
      · rcases le_total t (dyadR n k) with h3 | h3
        · rw [min_eq_left h2, min_eq_right h3,
            max_eq_right (by linarith), max_eq_right (by linarith),
            min_eq_right (by linarith), max_eq_right (by linarith)]
          linarith
        · rw [min_eq_left (le_trans hMR.le h3), min_eq_left h3,
            max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_left (le_trans (min_le_right _ _) (by linarith))]
          linarith

/-- Haar coefficient `c_m(f) = ∫_{u ∈ [0, 1)} f(u) * haar m u`. -/
noncomputable def haarCoeff (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∫ u in Set.Ico (0 : ℝ) 1, f u * haar m u

/-- Level-`N` Haar partial sum `P_N f (u) = ∑ m < 2^N, haarCoeff f m * haar m u`. -/
noncomputable def haarProj (N : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (2 ^ N), haarCoeff f m * haar m u

/-- The partial sum is a dyadic average: on `[k / 2^N, (k + 1) / 2^N)`,
`haarProj N f u = 2^N ∫_{[k/2^N, (k+1)/2^N)} f`. -/
lemma haarProj_eq_dyadic_avg {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ico 0 1)) :
    ∀ (N : ℕ) (k : ℕ), k < 2 ^ N → ∀ u ∈ Set.Ico (dyadL N k) (dyadR N k),
      haarProj N f u = (2 : ℝ) ^ N * ∫ v in Set.Ico (dyadL N k) (dyadR N k), f v := by
  intro N
  induction N with
  | zero =>
    intro k hk u hu
    have hk0 : k = 0 := by omega
    subst hk0
    unfold haarProj haarCoeff dyadL dyadR at *
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
      zero_add, div_one, one_mul] at *
    unfold haar
    simp only [↓reduceIte, hu.1, hu.2, and_self, mul_one]
    refine setIntegral_congr_fun measurableSet_Ico fun v hv => ?_
    simp [hv.1, hv.2]
  | succ N ih =>
    intro k hk u hu
    have hsplit : haarProj (N + 1) f u =
        haarProj N f u +
          ∑ j ∈ Finset.range (2 ^ N), haarCoeff f (2 ^ N + j) * haar (2 ^ N + j) u := by
      unfold haarProj
      rw [pow_succ, mul_two, Finset.sum_range_add]
    rw [hsplit]
    let j₀ : ℕ := k / 2
    have hj₀ : j₀ < 2 ^ N := by rw [pow_succ, mul_two] at hk; omega
    have hu_parent : u ∈ Set.Ico (dyadL N j₀) (dyadR N j₀) := by
      rcases Nat.even_or_odd' k with ⟨q, hq | hq⟩
      · have hqeq : j₀ = q := by omega
        subst hq; rw [dyadL_succ_even, dyadR_succ_even] at hu; rw [hqeq]
        exact ⟨hu.1, lt_trans hu.2 (dyadM_lt_dyadR N q)⟩
      · have hqeq : j₀ = q := by omega
        subst hq; rw [dyadL_succ_odd, dyadR_succ_odd] at hu; rw [hqeq]
        exact ⟨le_trans (dyadL_lt_dyadM N q).le hu.1, hu.2⟩
    have hSumSingle :
        ∑ j ∈ Finset.range (2 ^ N), haarCoeff f (2 ^ N + j) * haar (2 ^ N + j) u =
          haarCoeff f (2 ^ N + j₀) * haarLevel N j₀ u := by
      rw [Finset.sum_eq_single j₀]
      · rw [haar_pow_add hj₀]
      · intro j hj hne
        have hjlt : j < 2 ^ N := Finset.mem_range.mp hj
        rw [haar_pow_add hjlt]
        have hZero : haarLevel N j u = 0 := by
          unfold haarLevel
          have hnotL : ¬ (dyadL N j ≤ u ∧ u < dyadM N j) := by
            intro h
            have hSub : dyadL N j ≤ u ∧ u < dyadR N j := ⟨h.1, lt_trans h.2 (dyadM_lt_dyadR N j)⟩
            have hp : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
            unfold dyadL dyadR at hSub hu_parent
            have h1 : (j : ℝ) < (j₀ : ℝ) + 1 := by
              have a := (div_le_iff₀ hp).mp hSub.1
              have b := (lt_div_iff₀ hp).mp hu_parent.2
              linarith
            have h2 : (j₀ : ℝ) < (j : ℝ) + 1 := by
              have a := (div_le_iff₀ hp).mp hu_parent.1
              have b := (lt_div_iff₀ hp).mp hSub.2
              linarith
            have : j < j₀ + 1 := by exact_mod_cast h1
            have : j₀ < j + 1 := by exact_mod_cast h2
            omega
          have hnotR : ¬ (dyadM N j ≤ u ∧ u < dyadR N j) := by
            intro h
            have hSub : dyadL N j ≤ u ∧ u < dyadR N j :=
              ⟨le_trans (dyadL_lt_dyadM N j).le h.1, h.2⟩
            have hp : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
            unfold dyadL dyadR at hSub hu_parent
            have h1 : (j : ℝ) < (j₀ : ℝ) + 1 := by
              have a := (div_le_iff₀ hp).mp hSub.1
              have b := (lt_div_iff₀ hp).mp hu_parent.2
              linarith
            have h2 : (j₀ : ℝ) < (j : ℝ) + 1 := by
              have a := (div_le_iff₀ hp).mp hu_parent.1
              have b := (lt_div_iff₀ hp).mp hSub.2
              linarith
            have : j < j₀ + 1 := by exact_mod_cast h1
            have : j₀ < j + 1 := by exact_mod_cast h2
            omega
          simp [hnotL, hnotR]
        rw [hZero, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr hj₀)).elim
    rw [hSumSingle, ih j₀ hj₀ u hu_parent]
    have h0L : (0 : ℝ) ≤ dyadL N j₀ := by unfold dyadL; positivity
    have hR1 : dyadR N j₀ ≤ 1 := by
      unfold dyadR; rw [div_le_one (by positivity)]
      have : j₀ + 1 ≤ 2 ^ N := hj₀
      exact_mod_cast this
    have hLM := dyadL_lt_dyadM N j₀
    have hMR := dyadM_lt_dyadR N j₀
    have hSubL : Set.Ico (dyadL N j₀) (dyadM N j₀) ⊆ Set.Ico 0 1 :=
      fun v hv => ⟨le_trans h0L hv.1, lt_of_lt_of_le (lt_trans hv.2 hMR) hR1⟩
    have hSubR : Set.Ico (dyadM N j₀) (dyadR N j₀) ⊆ Set.Ico 0 1 :=
      fun v hv => ⟨le_trans h0L (le_trans hLM.le hv.1), lt_of_lt_of_le hv.2 hR1⟩
    have hSubP : Set.Ico (dyadL N j₀) (dyadR N j₀) ⊆ Set.Ico 0 1 :=
      fun v hv => ⟨le_trans h0L hv.1, lt_of_lt_of_le hv.2 hR1⟩
    have hSplitInt :
        (∫ v in Set.Ico (dyadL N j₀) (dyadR N j₀), f v) =
          (∫ v in Set.Ico (dyadL N j₀) (dyadM N j₀), f v) +
          (∫ v in Set.Ico (dyadM N j₀) (dyadR N j₀), f v) := by
      have hU : Set.Ico (dyadL N j₀) (dyadR N j₀) =
          Set.Ico (dyadL N j₀) (dyadM N j₀) ∪ Set.Ico (dyadM N j₀) (dyadR N j₀) :=
        (Set.Ico_union_Ico_eq_Ico hLM.le hMR.le).symm
      rw [hU, setIntegral_union ((Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt.mpr hx2.1 hx1.2)) measurableSet_Ico
        (hf.mono_set hSubL) (hf.mono_set hSubR)]
    have hCoeffEq : haarCoeff f (2 ^ N + j₀) =
        Real.sqrt ((2 : ℝ) ^ N) *
          ((∫ v in Set.Ico (dyadL N j₀) (dyadM N j₀), f v) -
           (∫ v in Set.Ico (dyadM N j₀) (dyadR N j₀), f v)) := by
      unfold haarCoeff
      have hDecomp : ∀ v : ℝ, f v * haar (2 ^ N + j₀) v =
          (Set.Ico (dyadL N j₀) (dyadM N j₀)).indicator
            (fun v => Real.sqrt ((2 : ℝ) ^ N) * f v) v -
          (Set.Ico (dyadM N j₀) (dyadR N j₀)).indicator
            (fun v => Real.sqrt ((2 : ℝ) ^ N) * f v) v := by
        intro v
        rw [haar_pow_add hj₀]
        unfold haarLevel
        by_cases h1 : dyadL N j₀ ≤ v ∧ v < dyadM N j₀
        · have h2 : ¬ (dyadM N j₀ ≤ v ∧ v < dyadR N j₀) := fun h => not_lt.mpr h.1 h1.2
          simp [h1, h2, Set.indicator, mul_comm]
        · by_cases h2 : dyadM N j₀ ≤ v ∧ v < dyadR N j₀
          · simp [h1, h2, Set.indicator, mul_comm]
          · simp [h1, h2, Set.indicator]
      simp_rw [hDecomp]
      rw [integral_sub ((hf.const_mul _).indicator measurableSet_Ico)
          ((hf.const_mul _).indicator measurableSet_Ico),
        setIntegral_indicator measurableSet_Ico, setIntegral_indicator measurableSet_Ico,
        Set.inter_eq_self_of_subset_right hSubL, Set.inter_eq_self_of_subset_right hSubR,
        integral_const_mul, integral_const_mul, mul_sub]
    rw [hSplitInt, hCoeffEq]
    have hSq : Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N) = (2 : ℝ) ^ N :=
      Real.mul_self_sqrt (by positivity)
    rcases Nat.even_or_odd' k with ⟨q, hq | hq⟩
    · have hqeq : j₀ = q := by omega
      subst hq; rw [hqeq] at *
      rw [dyadL_succ_even, dyadR_succ_even] at hu ⊢
      have hVal : haarLevel N q u = Real.sqrt ((2 : ℝ) ^ N) := by
        unfold haarLevel; rw [ite_eq_left ⟨hu.1, hu.2⟩]
      rw [hVal, pow_succ]
      set IL := ∫ v in Set.Ico (dyadL N q) (dyadM N q), f v
      set IR := ∫ v in Set.Ico (dyadM N q) (dyadR N q), f v
      have hmul : Real.sqrt ((2 : ℝ) ^ N) * (IL - IR) * Real.sqrt ((2 : ℝ) ^ N) = (2 : ℝ) ^ N * (IL - IR) := by
        calc Real.sqrt ((2 : ℝ) ^ N) * (IL - IR) * Real.sqrt ((2 : ℝ) ^ N)
            = (Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N)) * (IL - IR) := by ring
          _ = (2 : ℝ) ^ N * (IL - IR) := by rw [hSq]
      linarith
    · have hqeq : j₀ = q := by omega
      subst hq; rw [hqeq] at *
      rw [dyadL_succ_odd, dyadR_succ_odd] at hu ⊢
      have hnotL : ¬ (dyadL N q ≤ u ∧ u < dyadM N q) := fun h => not_lt.mpr hu.1 h.2
      have hVal : haarLevel N q u = -Real.sqrt ((2 : ℝ) ^ N) := by
        unfold haarLevel; rw [ite_eq_right hnotL, ite_eq_left ⟨hu.1, hu.2⟩]
      rw [hVal, pow_succ]
      set IL := ∫ v in Set.Ico (dyadL N q) (dyadM N q), f v
      set IR := ∫ v in Set.Ico (dyadM N q) (dyadR N q), f v
      have hmul : Real.sqrt ((2 : ℝ) ^ N) * (IL - IR) * -Real.sqrt ((2 : ℝ) ^ N) = -(2 : ℝ) ^ N * (IL - IR) := by
        calc Real.sqrt ((2 : ℝ) ^ N) * (IL - IR) * -Real.sqrt ((2 : ℝ) ^ N)
            = -(Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N)) * (IL - IR) := by ring
          _ = -(2 : ℝ) ^ N * (IL - IR) := by rw [hSq]
      linarith

/-- The Haar functions are orthonormal in `L²([0, 1))`. -/
lemma haar_orthonormal_inner (m₁ m₂ : ℕ) :
    (∫ u in Set.Ico (0 : ℝ) 1, haar m₁ u * haar m₂ u) = if m₁ = m₂ then 1 else 0 := by
  have hZero : ∀ n k : ℕ, k < 2 ^ n →
      (∫ u in Set.Ico (0 : ℝ) 1, haarLevel n k u) = 0 := by
    intro n k hk
    have h0L : (0 : ℝ) ≤ dyadL n k := by unfold dyadL; positivity
    have hR1 : dyadR n k ≤ 1 := by
      unfold dyadR; rw [div_le_one (by positivity)]
      have : k + 1 ≤ 2 ^ n := hk; exact_mod_cast this
    have hLM := dyadL_lt_dyadM n k
    have hMR := dyadM_lt_dyadR n k
    have hSubL : Set.Ico (dyadL n k) (dyadM n k) ⊆ Set.Ico 0 1 :=
      fun v hv => ⟨le_trans h0L hv.1, lt_of_lt_of_le (lt_trans hv.2 hMR) hR1⟩
    have hSubR : Set.Ico (dyadM n k) (dyadR n k) ⊆ Set.Ico 0 1 :=
      fun v hv => ⟨le_trans h0L (le_trans hLM.le hv.1), lt_of_lt_of_le hv.2 hR1⟩
    have hDecomp : ∀ v : ℝ, haarLevel n k v =
        (Set.Ico (dyadL n k) (dyadM n k)).indicator (fun _ => Real.sqrt ((2 : ℝ) ^ n)) v -
        (Set.Ico (dyadM n k) (dyadR n k)).indicator (fun _ => Real.sqrt ((2 : ℝ) ^ n)) v := by
      intro v; unfold haarLevel
      by_cases h1 : dyadL n k ≤ v ∧ v < dyadM n k
      · have h2 : ¬ (dyadM n k ≤ v ∧ v < dyadR n k) := fun h => not_lt.mpr h.1 h1.2
        simp [h1, h2, Set.indicator]
      · by_cases h2 : dyadM n k ≤ v ∧ v < dyadR n k
        · simp [h1, h2, Set.indicator]
        · simp [h1, h2, Set.indicator]
    simp_rw [hDecomp]
    rw [integral_sub ((integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator measurableSet_Ico)
        ((integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator measurableSet_Ico),
      setIntegral_indicator measurableSet_Ico, setIntegral_indicator measurableSet_Ico,
      Set.inter_eq_self_of_subset_right hSubL, Set.inter_eq_self_of_subset_right hSubR,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real,
      Real.volume_Ico, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
    have hMid := dyadM_eq_mid n k
    have hEqD : dyadM n k - dyadL n k = dyadR n k - dyadM n k := by linarith
    rw [hEqD, sub_self]
  have hNormSq : ∀ n k : ℕ, k < 2 ^ n →
      (∫ u in Set.Ico (0 : ℝ) 1, haarLevel n k u * haarLevel n k u) = 1 := by
    intro n k hk
    have h0L : (0 : ℝ) ≤ dyadL n k := by unfold dyadL; positivity
    have hR1 : dyadR n k ≤ 1 := by
      unfold dyadR; rw [div_le_one (by positivity)]
      have : k + 1 ≤ 2 ^ n := hk; exact_mod_cast this
    have hLM := dyadL_lt_dyadM n k
    have hMR := dyadM_lt_dyadR n k
    have hSub : Set.Ico (dyadL n k) (dyadR n k) ⊆ Set.Ico 0 1 :=
      fun v hv => ⟨le_trans h0L hv.1, lt_of_lt_of_le hv.2 hR1⟩
    have hEq : ∀ v : ℝ, haarLevel n k v * haarLevel n k v =
        (Set.Ico (dyadL n k) (dyadR n k)).indicator (fun _ => (2 : ℝ) ^ n) v := by
      intro v; unfold haarLevel
      have hSq : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
        Real.mul_self_sqrt (by positivity)
      by_cases h1 : dyadL n k ≤ v ∧ v < dyadM n k
      · have hmem : v ∈ Set.Ico (dyadL n k) (dyadR n k) := ⟨h1.1, lt_trans h1.2 hMR⟩
        simp [h1, hmem, Set.indicator, hSq]
      · by_cases h2 : dyadM n k ≤ v ∧ v < dyadR n k
        · have hmem : v ∈ Set.Ico (dyadL n k) (dyadR n k) := ⟨le_trans hLM.le h2.1, h2.2⟩
          simp [h1, h2, hmem, Set.indicator, hSq]
        · have hnot : v ∉ Set.Ico (dyadL n k) (dyadR n k) := by
            intro h
            rcases lt_or_ge v (dyadM n k) with hlt | hge
            · exact h1 ⟨h.1, hlt⟩
            · exact h2 ⟨hge, h.2⟩
          simp [h1, h2, hnot, Set.indicator]
    simp_rw [hEq]
    rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right hSub,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith)]
    unfold dyadL dyadR
    have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hp]; ring
  have hDiffLvl : ∀ {n₁ k₁ n₂ k₂ : ℕ}, n₁ < n₂ → k₁ < 2 ^ n₁ → k₂ < 2 ^ n₂ →
      (∫ u in Set.Ico (0 : ℝ) 1, haarLevel n₁ k₁ u * haarLevel n₂ k₂ u) = 0 := by
    intro n₁ k₁ n₂ k₂ hlt hk₁ hk₂
    -- On `[dyadL n₂ k₂, dyadR n₂ k₂)`, `haarLevel n₁ k₁` is constant.
    have hConst : ∃ c : ℝ, ∀ u ∈ Set.Ico (dyadL n₂ k₂) (dyadR n₂ k₂), haarLevel n₁ k₁ u = c := by
      refine ⟨haarLevel n₁ k₁ (dyadL n₂ k₂), fun u hu => ?_⟩
      -- Every dyadic endpoint of level `n₁ + 1` is an integer multiple of `1 / 2^{n₂}`.
      have hStep : ∀ (a : ℕ), (a : ℝ) / (2 : ℝ) ^ (n₁ + 1) ≤ dyadL n₂ k₂ ∨
          dyadR n₂ k₂ ≤ (a : ℝ) / (2 : ℝ) ^ (n₁ + 1) := by
        intro a
        have hPow : ∃ d : ℕ, n₂ = (n₁ + 1) + d := ⟨n₂ - (n₁ + 1), by omega⟩
        obtain ⟨d, hd⟩ := hPow
        have hEqA : (a : ℝ) / (2 : ℝ) ^ (n₁ + 1) = ((a * 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ n₂ := by
          have hP : (2 : ℝ) ^ n₂ = (2 : ℝ) ^ (n₁ + 1) * (2 : ℝ) ^ d := by rw [hd, pow_add]
          rw [hP]; push_cast; field_simp
        rw [hEqA]; unfold dyadL dyadR
        have hp : (0 : ℝ) < (2 : ℝ) ^ n₂ := by positivity
        rcases le_or_gt (a * 2 ^ d) k₂ with hle | hgt
        · left; exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hp.le
        · right; exact div_le_div_of_nonneg_right (by exact_mod_cast hgt) hp.le
      have hCmp : ∀ (a : ℕ),
          ((a : ℝ) / (2 : ℝ) ^ (n₁ + 1) ≤ u ↔ (a : ℝ) / (2 : ℝ) ^ (n₁ + 1) ≤ dyadL n₂ k₂) ∧
          (u < (a : ℝ) / (2 : ℝ) ^ (n₁ + 1) ↔ dyadL n₂ k₂ < (a : ℝ) / (2 : ℝ) ^ (n₁ + 1)) := by
        intro a
        rcases hStep a with hL | hR
        · have h1 : (a : ℝ) / (2 : ℝ) ^ (n₁ + 1) ≤ u := le_trans hL hu.1
          exact ⟨⟨fun _ => hL, fun _ => h1⟩,
            ⟨fun h => (not_lt.mpr h1 h).elim, fun h => (not_lt.mpr hL h).elim⟩⟩
        · have h1 : u < (a : ℝ) / (2 : ℝ) ^ (n₁ + 1) := lt_of_lt_of_le hu.2 hR
          have h2 : dyadL n₂ k₂ < (a : ℝ) / (2 : ℝ) ^ (n₁ + 1) :=
            lt_of_lt_of_le (lt_trans (dyadL_lt_dyadM n₂ k₂) (dyadM_lt_dyadR n₂ k₂)) hR
          exact ⟨⟨fun h => (not_lt.mpr h h1).elim, fun h => (not_lt.mpr h h2).elim⟩,
            ⟨fun _ => h2, fun _ => h1⟩⟩
      have hDL : dyadL n₁ k₁ = ((2 * k₁ : ℕ) : ℝ) / (2 : ℝ) ^ (n₁ + 1) := by
        unfold dyadL; rw [pow_succ]; push_cast; field_simp
      have hDM : dyadM n₁ k₁ = ((2 * k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n₁ + 1) := by
        unfold dyadM; push_cast; rfl
      have hDR : dyadR n₁ k₁ = ((2 * k₁ + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n₁ + 1) := by
        unfold dyadR; rw [pow_succ]; push_cast; field_simp
      unfold haarLevel
      simp only [hDL, hDM, hDR, (hCmp (2 * k₁)).1, (hCmp (2 * k₁ + 1)).2,
        (hCmp (2 * k₁ + 1)).1, (hCmp (2 * k₁ + 2)).2]
    obtain ⟨c, hc⟩ := hConst
    have hEq : Set.EqOn (fun u => haarLevel n₁ k₁ u * haarLevel n₂ k₂ u)
        (fun u => c * haarLevel n₂ k₂ u) (Set.Ico 0 1) := by
      intro u _
      dsimp only
      by_cases hu : u ∈ Set.Ico (dyadL n₂ k₂) (dyadR n₂ k₂)
      · rw [hc u hu]
      · have hZero2 : haarLevel n₂ k₂ u = 0 := by
          unfold haarLevel
          have h1 : ¬ (dyadL n₂ k₂ ≤ u ∧ u < dyadM n₂ k₂) :=
            fun h => hu ⟨h.1, lt_trans h.2 (dyadM_lt_dyadR n₂ k₂)⟩
          have h2 : ¬ (dyadM n₂ k₂ ≤ u ∧ u < dyadR n₂ k₂) :=
            fun h => hu ⟨le_trans (dyadL_lt_dyadM n₂ k₂).le h.1, h.2⟩
          simp [h1, h2]
        rw [hZero2, mul_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico hEq, integral_const_mul, hZero n₂ k₂ hk₂, mul_zero]
  by_cases h1 : m₁ = 0 <;> by_cases h2 : m₂ = 0
  · subst h1 h2
    simp only [↓reduceIte]
    have hEq : Set.EqOn (fun u => haar 0 u * haar 0 u) (fun _ => (1 : ℝ)) (Set.Ico 0 1) := by
      intro u hu; unfold haar; simp [hu.1, hu.2]
    rw [setIntegral_congr_fun measurableSet_Ico hEq, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  · subst h1
    rw [ite_eq_right (Ne.symm h2)]
    set n₂ := haarLvl m₂; set k₂ := haarOff m₂
    have hk₂ : k₂ < 2 ^ n₂ := by
      have hlt : m₂ < 2 ^ (Nat.log 2 m₂ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m₂
      have hge : 2 ^ Nat.log 2 m₂ ≤ m₂ := Nat.pow_log_le_self 2 h2
      rw [pow_succ, mul_two] at hlt; dsimp only [n₂, k₂, haarLvl, haarOff]; omega
    have hEq : Set.EqOn (fun u => haar 0 u * haar m₂ u) (fun u => haarLevel n₂ k₂ u) (Set.Ico 0 1) := by
      intro u hu; unfold haar; simp [h2, hu.1, hu.2, n₂, k₂]
    rw [setIntegral_congr_fun measurableSet_Ico hEq, hZero n₂ k₂ hk₂]
  · subst h2
    rw [ite_eq_right h1]
    set n₁ := haarLvl m₁; set k₁ := haarOff m₁
    have hk₁ : k₁ < 2 ^ n₁ := by
      have hlt : m₁ < 2 ^ (Nat.log 2 m₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m₁
      have hge : 2 ^ Nat.log 2 m₁ ≤ m₁ := Nat.pow_log_le_self 2 h1
      rw [pow_succ, mul_two] at hlt; dsimp only [n₁, k₁, haarLvl, haarOff]; omega
    have hEq : Set.EqOn (fun u => haar m₁ u * haar 0 u) (fun u => haarLevel n₁ k₁ u) (Set.Ico 0 1) := by
      intro u hu; unfold haar; simp [h1, hu.1, hu.2, n₁, k₁]
    rw [setIntegral_congr_fun measurableSet_Ico hEq, hZero n₁ k₁ hk₁]
  · set n₁ := haarLvl m₁; set k₁ := haarOff m₁
    set n₂ := haarLvl m₂; set k₂ := haarOff m₂
    have hk₁ : k₁ < 2 ^ n₁ := by
      have hlt : m₁ < 2 ^ (Nat.log 2 m₁ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m₁
      have hge : 2 ^ Nat.log 2 m₁ ≤ m₁ := Nat.pow_log_le_self 2 h1
      rw [pow_succ, mul_two] at hlt; dsimp only [n₁, k₁, haarLvl, haarOff]; omega
    have hk₂ : k₂ < 2 ^ n₂ := by
      have hlt : m₂ < 2 ^ (Nat.log 2 m₂ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m₂
      have hge : 2 ^ Nat.log 2 m₂ ≤ m₂ := Nat.pow_log_le_self 2 h2
      rw [pow_succ, mul_two] at hlt; dsimp only [n₂, k₂, haarLvl, haarOff]; omega
    have hEq : ∀ u, haar m₁ u * haar m₂ u = haarLevel n₁ k₁ u * haarLevel n₂ k₂ u := by
      intro u; unfold haar; simp [h1, h2, n₁, k₁, n₂, k₂]
    simp_rw [hEq]
    by_cases heq : m₁ = m₂
    · subst heq; rw [ite_eq_left rfl]; exact hNormSq n₁ k₁ hk₁
    · rw [ite_eq_right heq]
      rcases lt_trichotomy n₁ n₂ with hlt | hneq | hgt
      · exact hDiffLvl hlt hk₁ hk₂
      · have hkne : k₁ ≠ k₂ := by
          intro hkeq
          have hm1 : 2 ^ n₁ + k₁ = m₁ := Nat.add_sub_of_le (Nat.pow_log_le_self 2 h1)
          have hm2 : 2 ^ n₂ + k₂ = m₂ := Nat.add_sub_of_le (Nat.pow_log_le_self 2 h2)
          exact heq (by rw [← hm1, ← hm2, hneq, hkeq])
        have hProd0 : ∀ u, haarLevel n₁ k₁ u * haarLevel n₂ k₂ u = 0 := by
          intro u
          rw [← hneq]
          by_cases hu : haarLevel n₁ k₁ u = 0
          · rw [hu, zero_mul]
          · have hu1 : dyadL n₁ k₁ ≤ u ∧ u < dyadR n₁ k₁ := by
              unfold haarLevel at hu
              by_cases ha : dyadL n₁ k₁ ≤ u ∧ u < dyadM n₁ k₁
              · exact ⟨ha.1, lt_trans ha.2 (dyadM_lt_dyadR n₁ k₁)⟩
              · by_cases hb : dyadM n₁ k₁ ≤ u ∧ u < dyadR n₁ k₁
                · exact ⟨le_trans (dyadL_lt_dyadM n₁ k₁).le hb.1, hb.2⟩
                · exact (hu (by simp [ha, hb])).elim
            have hu2 : haarLevel n₁ k₂ u = 0 := by
              have hnot : ¬ (dyadL n₁ k₂ ≤ u ∧ u < dyadR n₁ k₂) := by
                intro h
                unfold dyadL dyadR at hu1 h
                have hp : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
                have a1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by
                  linarith [(div_le_iff₀ hp).mp hu1.1, (lt_div_iff₀ hp).mp h.2]
                have a2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by
                  linarith [(div_le_iff₀ hp).mp h.1, (lt_div_iff₀ hp).mp hu1.2]
                have : k₁ < k₂ + 1 := by exact_mod_cast a1
                have : k₂ < k₁ + 1 := by exact_mod_cast a2
                omega
              unfold haarLevel
              have ha : ¬ (dyadL n₁ k₂ ≤ u ∧ u < dyadM n₁ k₂) :=
                fun h => hnot ⟨h.1, lt_trans h.2 (dyadM_lt_dyadR n₁ k₂)⟩
              have hb : ¬ (dyadM n₁ k₂ ≤ u ∧ u < dyadR n₁ k₂) :=
                fun h => hnot ⟨le_trans (dyadL_lt_dyadM n₁ k₂).le h.1, h.2⟩
              simp [ha, hb]
            rw [hu2, mul_zero]
        simp [hProd0]
      · simp_rw [mul_comm (haarLevel n₁ k₁ _)]; exact hDiffLvl hgt hk₂ hk₁

lemma haar_norm_le (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖haar m u‖ ≤ C := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_le_one, fun u => ?_⟩
    unfold haar; simp only [↓reduceIte]; split_ifs <;> simp
  · refine ⟨Real.sqrt ((2 : ℝ) ^ haarLvl m), Real.sqrt_nonneg _, fun u => ?_⟩
    unfold haar haarLevel; rw [ite_eq_right hm]
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_nonneg]

lemma haar_integrableOn (m : ℕ) : IntegrableOn (haar m) (Set.Ico 0 1) := by
  obtain ⟨C, _, hC⟩ := haar_norm_le m
  exact (integrableOn_const (C := C) (hs := measure_Ico_lt_top.ne)).mono'
    (haar_measurable m).aestronglyMeasurable (Eventually.of_forall hC)

lemma haar_mul_integrableOn (m₁ m₂ : ℕ) :
    IntegrableOn (fun u => haar m₁ u * haar m₂ u) (Set.Ico 0 1) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := haar_norm_le m₁
  obtain ⟨C₂, _, hb₂⟩ := haar_norm_le m₂
  exact (integrableOn_const (C := C₁ * C₂) (hs := measure_Ico_lt_top.ne)).mono'
    ((haar_measurable m₁).mul (haar_measurable m₂)).aestronglyMeasurable
    (Eventually.of_forall fun u => by
      rw [norm_mul]; exact mul_le_mul (hb₁ u) (hb₂ u) (norm_nonneg _) hC₁)

/-- Inner product of two partial sums in terms of the Haar coefficients:
`∑ m < 2^N, c_m(f) * c_m(g) = ∫_{u ∈ [0, 1)} P_N f(u) * P_N g(u)`. -/
lemma haar_proj_inner_eq_sum (N : ℕ) (f g : ℝ → ℝ) :
    (∫ u in Set.Ico (0 : ℝ) 1, haarProj N f u * haarProj N g u) =
      ∑ m ∈ Finset.range (2 ^ N), haarCoeff f m * haarCoeff g m := by
  unfold haarProj
  have hExpand : ∀ u, (∑ m₁ ∈ Finset.range (2 ^ N), haarCoeff f m₁ * haar m₁ u) *
      (∑ m₂ ∈ Finset.range (2 ^ N), haarCoeff g m₂ * haar m₂ u) =
      ∑ m₁ ∈ Finset.range (2 ^ N), ∑ m₂ ∈ Finset.range (2 ^ N),
        (haarCoeff f m₁ * haarCoeff g m₂) * (haar m₁ u * haar m₂ u) := by
    intro u
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => by ring
  simp_rw [hExpand]
  rw [integral_finsetSum _ fun m₁ _ =>
    integrable_finsetSum _ fun m₂ _ => (haar_mul_integrableOn m₁ m₂).const_mul _]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  rw [integral_finsetSum _ fun m₂ _ => (haar_mul_integrableOn m₁ m₂).const_mul _]
  rw [Finset.sum_eq_single m₁]
  · rw [integral_const_mul, haar_orthonormal_inner, ite_eq_left rfl, mul_one]
  · intro m₂ _ hne
    rw [integral_const_mul, haar_orthonormal_inner, ite_eq_right hne.symm, mul_zero]
  · intro h; exact (h hm₁).elim

/-- Bessel's inequality for the Haar system on `[0, 1)`:
for any `f` with `f` and `f^2` integrable on `[0, 1)`, `∑' m, (haarCoeff f m)^2 ≤ ∫_{[0, 1)} f^2`. -/
theorem haar_bessel {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ico 0 1))
    (hf2 : IntegrableOn (fun u => (f u) ^ 2) (Set.Ico 0 1)) :
    Summable (fun m => (haarCoeff f m) ^ 2) ∧
    (∑' m, (haarCoeff f m) ^ 2) ≤ ∫ u in Set.Ico (0 : ℝ) 1, (f u) ^ 2 := by
  have hBoundPow : ∀ N : ℕ,
      (∑ m ∈ Finset.range (2 ^ N), (haarCoeff f m) ^ 2) ≤
        ∫ u in Set.Ico (0 : ℝ) 1, (f u) ^ 2 := by
    intro N
    have hEq : (∑ m ∈ Finset.range (2 ^ N), (haarCoeff f m) ^ 2) =
        ∫ u in Set.Ico (0 : ℝ) 1, (haarProj N f u) ^ 2 := by
      simp_rw [sq]; exact (haar_proj_inner_eq_sum N f f).symm
    rw [hEq]
    -- Partition `[0, 1)` into `2^N` dyadic intervals `[k/2^N, (k+1)/2^N)`.
    have hPart : ∀ {h : ℝ → ℝ}, IntegrableOn h (Set.Ico 0 1) →
        (∫ u in Set.Ico (0 : ℝ) 1, h u) =
          ∑ k ∈ Finset.range (2 ^ N), ∫ u in Set.Ico (dyadL N k) (dyadR N k), h u := by
      intro h hh
      have hSub : ∀ m : ℕ, m ≤ 2 ^ N →
          (∫ u in Set.Ico (0 : ℝ) ((m : ℝ) / (2 : ℝ) ^ N), h u) =
            ∑ k ∈ Finset.range m, ∫ u in Set.Ico (dyadL N k) (dyadR N k), h u := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
          have hSub1 : Set.Ico (0 : ℝ) ((m : ℝ) / (2 : ℝ) ^ N) ⊆ Set.Ico 0 1 := by
            intro u hu
            refine ⟨hu.1, lt_of_lt_of_le hu.2 ?_⟩
            rw [div_le_one (by positivity)]; exact_mod_cast (Nat.le_of_succ_le hm)
          have hSub2 : Set.Ico (dyadL N m) (dyadR N m) ⊆ Set.Ico 0 1 := by
            intro u hu
            refine ⟨le_trans (by unfold dyadL; positivity) hu.1, lt_of_lt_of_le hu.2 ?_⟩
            unfold dyadR; rw [div_le_one (by positivity)]; exact_mod_cast hm
          have hU : Set.Ico (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) =
              Set.Ico (0 : ℝ) ((m : ℝ) / (2 : ℝ) ^ N) ∪ Set.Ico (dyadL N m) (dyadR N m) := by
            unfold dyadL dyadR
            rw [Nat.cast_add, Nat.cast_one]
            exact (Set.Ico_union_Ico_eq_Ico (by positivity)
              (div_le_div_of_nonneg_right (by linarith) (by positivity))).symm
          rw [hU, setIntegral_union ((Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt.mpr hx2.1 hx1.2)) measurableSet_Ico
            (hh.mono_set hSub1) (hh.mono_set hSub2)]
      have h1 : ((2 ^ N : ℕ) : ℝ) / (2 : ℝ) ^ N = 1 := by push_cast; exact div_self (by positivity)
      simpa [h1] using hSub (2 ^ N) le_rfl
    have hProjSqInt : IntegrableOn (fun u => (haarProj N f u) ^ 2) (Set.Ico 0 1) := by
      simp_rw [sq, haarProj, Finset.sum_mul, Finset.mul_sum]
      exact integrable_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ =>
        ((haar_mul_integrableOn m₁ m₂).const_mul (haarCoeff f m₁ * haarCoeff f m₂)).congr
          (Eventually.of_forall fun u => by ring)
    rw [hPart hProjSqInt, hPart hf2]
    refine Finset.sum_le_sum fun k hk => ?_
    have hklt : k < 2 ^ N := Finset.mem_range.mp hk
    have hSubK : Set.Ico (dyadL N k) (dyadR N k) ⊆ Set.Ico 0 1 := by
      intro u hu
      refine ⟨le_trans (by unfold dyadL; positivity) hu.1, lt_of_lt_of_le hu.2 ?_⟩
      unfold dyadR; rw [div_le_one (by positivity)]
      have : k + 1 ≤ 2 ^ N := hklt; exact_mod_cast this
    set avg : ℝ := (2 : ℝ) ^ N * ∫ v in Set.Ico (dyadL N k) (dyadR N k), f v
    have hL : (∫ u in Set.Ico (dyadL N k) (dyadR N k), (haarProj N f u) ^ 2) =
        avg ^ 2 / (2 : ℝ) ^ N := by
      have hEqInt : (∫ u in Set.Ico (dyadL N k) (dyadR N k), (haarProj N f u) ^ 2) =
          ∫ _ in Set.Ico (dyadL N k) (dyadR N k), avg ^ 2 :=
        setIntegral_congr_fun measurableSet_Ico fun u hu => by
          rw [haarProj_eq_dyadic_avg hf N k hklt u hu]
      rw [hEqInt, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
        dyadR_sub_dyadL, ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [hL]
    -- Cauchy-Schwarz via `0 ≤ ∫ (f u - avg)^2`.
    have hNN : 0 ≤ ∫ u in Set.Ico (dyadL N k) (dyadR N k), (f u - avg) ^ 2 :=
      setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _
    have hExp : (fun u => (f u - avg) ^ 2) =
        fun u => ((f u) ^ 2 - (2 * avg) * f u) + avg ^ 2 := by funext u; ring
    have hIntDiff : IntegrableOn (fun u => (f u) ^ 2 - (2 * avg) * f u)
        (Set.Ico (dyadL N k) (dyadR N k)) :=
      (hf2.mono_set hSubK).sub ((hf.mono_set hSubK).const_mul (2 * avg))
    rw [hExp, integral_add hIntDiff (integrableOn_const (hs := measure_Ico_lt_top.ne)),
      integral_sub (hf2.mono_set hSubK) ((hf.mono_set hSubK).const_mul (2 * avg)),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hNN
    have hMuReal : volume.real (Set.Ico (dyadL N k) (dyadR N k)) = 1 / (2 : ℝ) ^ N := by
      rw [Measure.real, Real.volume_Ico, dyadR_sub_dyadL, ENNReal.toReal_ofReal (by positivity)]
    rw [hMuReal] at hNN
    have hIntF : (∫ u in Set.Ico (dyadL N k) (dyadR N k), f u) = avg / (2 : ℝ) ^ N := by
      dsimp only [avg]; field_simp
    rw [hIntF] at hNN
    have hAlg1 : 2 * avg * (avg / (2 : ℝ) ^ N) = 2 * (avg ^ 2 / (2 : ℝ) ^ N) := by ring
    have hAlg2 : 1 / (2 : ℝ) ^ N * avg ^ 2 = avg ^ 2 / (2 : ℝ) ^ N := by ring
    linarith
  have hSum : Summable (fun m => (haarCoeff f m) ^ 2) := by
    refine summable_of_sum_range_le (fun _ => sq_nonneg _)
      (c := ∫ u in Set.Ico (0 : ℝ) 1, (f u) ^ 2) fun n => ?_
    have hn : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    calc ∑ m ∈ Finset.range n, (haarCoeff f m) ^ 2
        ≤ ∑ m ∈ Finset.range (2 ^ n), (haarCoeff f m) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun _ _ _ => sq_nonneg _)
      _ ≤ ∫ u in Set.Ico (0 : ℝ) 1, (f u) ^ 2 := hBoundPow n
  refine ⟨hSum, ?_⟩
  refine le_of_tendsto (hSum.hasSum.tendsto_sum_nat.comp ((tendsto_atTop_mono (fun n => Nat.le_of_lt Nat.lt_two_pow_self) tendsto_id))) ?_
  exact Eventually.of_forall hBoundPow

/-- Parseval's identity for the indicator of `[a, b)`, `0 ≤ a ≤ b ≤ 1`:
`∑' m, (schauder m b - schauder m a)^2 = b - a`. -/
theorem schauder_increment_parseval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Summable (fun m => (schauder m b - schauder m a) ^ 2) ∧
    (∑' m, (schauder m b - schauder m a) ^ 2) = b - a := by
  let f : ℝ → ℝ := fun u => if a ≤ u ∧ u < b then 1 else 0
  have hf_int : IntegrableOn f (Set.Ico 0 1) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).mono'
      (measurable_const.ite measurableSet_Ico measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun u => by dsimp [f]; split_ifs <;> simp)
  have hf2_eq : (fun u => (f u) ^ 2) = f := by funext u; dsimp [f]; split_ifs <;> norm_num
  have hCoeff : ∀ m : ℕ, haarCoeff f m = schauder m b - schauder m a := by
    intro m
    unfold haarCoeff
    rw [← integral_haar_mul_lt m b, ← integral_haar_mul_lt m a]
    have hIntLT : ∀ t : ℝ, IntegrableOn (fun u => haar m u * (if u < t then (1 : ℝ) else 0)) (Set.Ico 0 1) := by
      intro t
      refine Integrable.mono (haar_integrableOn m)
        ((haar_measurable m).mul (measurable_const.ite measurableSet_Iio measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      rw [norm_mul]; split_ifs <;> simp
    rw [← integral_sub (hIntLT b) (hIntLT a)]
    refine setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
    dsimp [f]
    by_cases h1 : u < a
    · have h2 : u < b := lt_of_lt_of_le h1 hab
      have h3 : ¬ (a ≤ u ∧ u < b) := fun h => not_lt.mpr h.1 h1
      simp [h1, h2]
    · by_cases h2 : u < b
      · have h3 : a ≤ u ∧ u < b := ⟨not_lt.mp h1, h2⟩
        simp [h1, h2]
      · have h3 : ¬ (a ≤ u ∧ u < b) := fun h => h2 h.2
        simp [h1, h2]
  have hBess := haar_bessel hf_int (by rwa [hf2_eq])
  have hFInt : (∫ u in Set.Ico (0 : ℝ) 1, f u) = b - a := by
    have hInd : f = (Set.Ico a b).indicator (fun _ => (1 : ℝ)) := by
      funext u; simp [f, Set.indicator]
    have hSub : Set.Ico a b ⊆ Set.Ico 0 1 := fun u hu => ⟨le_trans ha hu.1, lt_of_lt_of_le hu.2 hb⟩
    rw [hInd, setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right hSub,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith)]
  have hUpper : (∑' m, (schauder m b - schauder m a) ^ 2) ≤ b - a := by
    simpa only [hCoeff, hf2_eq, hFInt] using hBess.2
  have hSumm : Summable (fun m => (schauder m b - schauder m a) ^ 2) := by
    simpa only [hCoeff] using hBess.1
  -- Lower bound: on `[a + 2^{-N}, b - 2^{-N})`, `haarProj N f u = 1`
  have hLower : b - a ≤ ∑' m, (schauder m b - schauder m a) ^ 2 := by
    have hPowLower : ∀ N : ℕ,
        (b - a) - 2 / (2 : ℝ) ^ N ≤ ∑ m ∈ Finset.range (2 ^ N), (haarCoeff f m) ^ 2 := by
      intro N
      have hEq : (∑ m ∈ Finset.range (2 ^ N), (haarCoeff f m) ^ 2) =
          ∫ u in Set.Ico (0 : ℝ) 1, (haarProj N f u) ^ 2 := by
        simp_rw [sq]; exact (haar_proj_inner_eq_sum N f f).symm
      rw [hEq]
      have hProjSqInt : IntegrableOn (fun u => (haarProj N f u) ^ 2) (Set.Ico 0 1) := by
        simp_rw [sq, haarProj, Finset.sum_mul, Finset.mul_sum]
        exact integrable_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ =>
          ((haar_mul_integrableOn m₁ m₂).const_mul (haarCoeff f m₁ * haarCoeff f m₂)).congr
            (Eventually.of_forall fun u => by ring)
      by_cases hBig : b - a ≤ 2 / (2 : ℝ) ^ N
      · exact le_trans (by linarith) (setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _)
      · push Not at hBig
        let a' : ℝ := a + 1 / (2 : ℝ) ^ N
        let b' : ℝ := b - 1 / (2 : ℝ) ^ N
        have hpow_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ N := by positivity
        have hab' : a' < b' := by
          dsimp [a', b']
          have : 2 / (2 : ℝ) ^ N = 2 * (1 / (2 : ℝ) ^ N) := by ring
          linarith
        have hSub' : Set.Ico a' b' ⊆ Set.Ico 0 1 := fun u hu =>
          ⟨le_trans ha (le_trans (by dsimp [a']; linarith) hu.1),
           lt_of_lt_of_le hu.2 (le_trans (by dsimp [b']; linarith) hb)⟩
        have hGe1 : ∀ u ∈ Set.Ico a' b', (1 : ℝ) ≤ (haarProj N f u) ^ 2 := by
          intro u hu
          have hu01 : 0 ≤ u ∧ u < 1 := hSub' hu
          let k : ℕ := Nat.floor (u * (2 : ℝ) ^ N)
          have hklt : k < 2 ^ N := by
            have h1 : u * (2 : ℝ) ^ N < ((2 ^ N : ℕ) : ℝ) := by
              push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ N by positivity]
            exact (Nat.floor_lt (mul_nonneg hu01.1 (by positivity))).mpr h1
          have huk : u ∈ Set.Ico (dyadL N k) (dyadR N k) := by
            unfold dyadL dyadR
            have hp : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
            exact ⟨(div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hu01.1 hp.le)),
              (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)⟩
          have hSubAB : Set.Ico (dyadL N k) (dyadR N k) ⊆ Set.Ico a b := by
            intro v hv
            have hW : dyadR N k - dyadL N k = 1 / (2 : ℝ) ^ N := by
              unfold dyadL dyadR; field_simp; ring
            exact ⟨by linarith [hu.1, huk.2, hv.1], by linarith [hu.2, huk.1, hv.2]⟩
          rw [haarProj_eq_dyadic_avg hf_int N k hklt u huk]
          have hInt1 : (∫ v in Set.Ico (dyadL N k) (dyadR N k), f v) = 1 / (2 : ℝ) ^ N := by
            have hEqInt : (∫ v in Set.Ico (dyadL N k) (dyadR N k), f v) =
                ∫ _ in Set.Ico (dyadL N k) (dyadR N k), (1 : ℝ) :=
              setIntegral_congr_fun measurableSet_Ico fun v hv => by
                have h := hSubAB hv; dsimp [f]; simp [h.1, h.2]
            rw [hEqInt, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
              dyadR_sub_dyadL, ENNReal.toReal_ofReal (by positivity)]
          rw [hInt1, mul_one_div_cancel (by positivity)]
          norm_num
        calc (b - a) - 2 / (2 : ℝ) ^ N
            = b' - a' := by dsimp [a', b']; ring
          _ = ∫ _ in Set.Ico a' b', (1 : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
                ENNReal.toReal_ofReal (by linarith)]
          _ ≤ ∫ u in Set.Ico a' b', (haarProj N f u) ^ 2 :=
              setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne))
                (hProjSqInt.mono_set hSub') measurableSet_Ico hGe1
          _ ≤ ∫ u in Set.Ico 0 1, (haarProj N f u) ^ 2 :=
              setIntegral_mono_set hProjSqInt
                (Eventually.of_forall fun _ => sq_nonneg _) hSub'.eventuallyLE
    have hTendL : Tendsto (fun N : ℕ => (b - a) - 2 / (2 : ℝ) ^ N) atTop (nhds (b - a)) := by
      have h0 : Tendsto (fun N : ℕ => 2 / (2 : ℝ) ^ N) atTop (nhds 0) := by
        simpa [div_eq_mul_inv, inv_pow] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
            (by norm_num)).const_mul 2
      simpa using tendsto_const_nhds.sub h0
    have hTendR : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (2 ^ N), (haarCoeff f m) ^ 2)
        atTop (nhds (∑' m, (schauder m b - schauder m a) ^ 2)) := by
      simp_rw [hCoeff]
      exact hSumm.hasSum.tendsto_sum_nat.comp
        ((tendsto_atTop_mono (fun n => Nat.le_of_lt Nat.lt_two_pow_self) tendsto_id))
    exact le_of_tendsto_of_tendsto hTendL hTendR (Eventually.of_forall hPowLower)
  exact ⟨hSumm, le_antisymm hUpper hLower⟩

/-- Orthogonality for two intervals `[a₁, b₁)` and `[a₂, b₂)` in `[0, 1]` that do not overlap. -/
theorem schauder_increment_orthogonal {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (h1 : a₁ ≤ b₁) (hdisj : b₁ ≤ a₂) (h2 : a₂ ≤ b₂) (hb₂ : b₂ ≤ 1) :
    (∑' m, (schauder m b₁ - schauder m a₁) * (schauder m b₂ - schauder m a₂)) = 0 := by
  let f₁ : ℝ → ℝ := fun u => if a₁ ≤ u ∧ u < b₁ then 1 else 0
  let f₂ : ℝ → ℝ := fun u => if a₂ ≤ u ∧ u < b₂ then 1 else 0
  have hf₁ : IntegrableOn f₁ (Set.Ico 0 1) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).mono'
      (measurable_const.ite measurableSet_Ico measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun u => by dsimp [f₁]; split_ifs <;> simp)
  have hf₂ : IntegrableOn f₂ (Set.Ico 0 1) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).mono'
      (measurable_const.ite measurableSet_Ico measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun u => by dsimp [f₂]; split_ifs <;> simp)
  have hCoeff : ∀ (a b : ℝ) (hab : a ≤ b) (m : ℕ),
      haarCoeff (fun u => if a ≤ u ∧ u < b then 1 else 0) m = schauder m b - schauder m a := by
    intro a b hab m
    unfold haarCoeff
    rw [← integral_haar_mul_lt m b, ← integral_haar_mul_lt m a]
    have hIntLT : ∀ t : ℝ, IntegrableOn (fun u => haar m u * (if u < t then (1 : ℝ) else 0)) (Set.Ico 0 1) := by
      intro t
      refine Integrable.mono (haar_integrableOn m)
        ((haar_measurable m).mul (measurable_const.ite measurableSet_Iio measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      rw [norm_mul]; split_ifs <;> simp
    rw [← integral_sub (hIntLT b) (hIntLT a)]
    refine setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
    by_cases hlt1 : u < a
    · have hlt2 : u < b := lt_of_lt_of_le hlt1 hab
      have hnot : ¬ (a ≤ u ∧ u < b) := fun h => not_lt.mpr h.1 hlt1
      simp [hlt1, hlt2]
    · by_cases hlt2 : u < b
      · simp [hlt1, hlt2, not_lt.mp hlt1]
      · have hnot : ¬ (a ≤ u ∧ u < b) := fun h => hlt2 h.2
        simp [hlt1, hlt2]
  have hSumm1 := (schauder_increment_parseval ha₁ h1 (le_trans hdisj (le_trans h2 hb₂))).1
  have hSumm2 := (schauder_increment_parseval (le_trans ha₁ (le_trans h1 hdisj)) h2 hb₂).1
  have hSummProd : Summable (fun m => (schauder m b₁ - schauder m a₁) * (schauder m b₂ - schauder m a₂)) := by
    refine Summable.of_norm_bounded (g := fun m => ((schauder m b₁ - schauder m a₁) ^ 2 +
        (schauder m b₂ - schauder m a₂) ^ 2) / 2) ((hSumm1.add hSumm2).div_const 2) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hsq := sq_nonneg (|schauder m b₁ - schauder m a₁| - |schauder m b₂ - schauder m a₂|)
    rw [sub_sq, sq_abs, sq_abs] at hsq; linarith
  have hBoundN : ∀ N : ℕ,
      0 ≤ (∑ m ∈ Finset.range (2 ^ N), haarCoeff f₁ m * haarCoeff f₂ m) ∧
      (∑ m ∈ Finset.range (2 ^ N), haarCoeff f₁ m * haarCoeff f₂ m) ≤ 1 / (2 : ℝ) ^ N := by
    intro N
    rw [← haar_proj_inner_eq_sum N f₁ f₂]
    have hProj01 : ∀ (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ico 0 1)),
        (∀ u, 0 ≤ f u ∧ f u ≤ 1) →
        ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ haarProj N f u ∧ haarProj N f u ≤ 1 := by
      intro f hf hf01 u hu
      let k : ℕ := Nat.floor (u * (2 : ℝ) ^ N)
      have hklt : k < 2 ^ N := (Nat.floor_lt (mul_nonneg hu.1 (by positivity))).mpr (by
        push_cast; nlinarith [hu.2, show (0 : ℝ) < (2 : ℝ) ^ N by positivity])
      have huk : u ∈ Set.Ico (dyadL N k) (dyadR N k) := by
        unfold dyadL dyadR; have hp : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        exact ⟨(div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hu.1 hp.le)),
          (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)⟩
      rw [haarProj_eq_dyadic_avg hf N k hklt u huk]
      have hSubK : Set.Ico (dyadL N k) (dyadR N k) ⊆ Set.Ico 0 1 := by
        intro v hv
        refine ⟨le_trans (by unfold dyadL; positivity) hv.1, lt_of_lt_of_le hv.2 ?_⟩
        unfold dyadR; rw [div_le_one (by positivity)]; have : k + 1 ≤ 2 ^ N := hklt; exact_mod_cast this
      refine ⟨mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ico fun v _ => (hf01 v).1), ?_⟩
      have hLe : (∫ v in Set.Ico (dyadL N k) (dyadR N k), f v) ≤ 1 / (2 : ℝ) ^ N := by
        calc (∫ v in Set.Ico (dyadL N k) (dyadR N k), f v)
            ≤ ∫ _ in Set.Ico (dyadL N k) (dyadR N k), (1 : ℝ) :=
              setIntegral_mono_on (hf.mono_set hSubK)
                (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico fun v _ => (hf01 v).2
          _ = 1 / (2 : ℝ) ^ N := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
                ENNReal.toReal_ofReal (by linarith [dyadL_lt_dyadM N k, dyadM_lt_dyadR N k])]
              unfold dyadL dyadR; field_simp; ring
      have := mul_le_mul_of_nonneg_left hLe (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)
      rwa [mul_one_div_cancel (by positivity)] at this
    have h01_1 : ∀ u, 0 ≤ f₁ u ∧ f₁ u ≤ 1 := fun u => by dsimp [f₁]; split_ifs <;> norm_num
    have h01_2 : ∀ u, 0 ≤ f₂ u ∧ f₂ u ≤ 1 := fun u => by dsimp [f₂]; split_ifs <;> norm_num
    refine ⟨setIntegral_nonneg measurableSet_Ico fun u hu =>
      mul_nonneg (hProj01 f₁ hf₁ h01_1 u hu).1 (hProj01 f₂ hf₂ h01_2 u hu).1, ?_⟩
    -- At most one dyadic interval `I_{N,k}` can meet both `[a₁, b₁)` and `[a₂, b₂)`, namely the one that contains `b₁`
    let k₀ : ℕ := Nat.floor (b₁ * (2 : ℝ) ^ N)
    have hSupp : ∀ u ∈ Set.Ico (0 : ℝ) 1,
        haarProj N f₁ u * haarProj N f₂ u ≤
          (Set.Ico (dyadL N k₀) (dyadR N k₀)).indicator (fun _ => (1 : ℝ)) u := by
      intro u hu
      by_cases hmem : u ∈ Set.Ico (dyadL N k₀) (dyadR N k₀)
      · rw [Set.indicator_of_mem hmem]
        have h1' := hProj01 f₁ hf₁ h01_1 u hu
        have h2' := hProj01 f₂ hf₂ h01_2 u hu
        nlinarith
      · rw [Set.indicator_of_notMem hmem]
        let k : ℕ := Nat.floor (u * (2 : ℝ) ^ N)
        have hklt : k < 2 ^ N := (Nat.floor_lt (mul_nonneg hu.1 (by positivity))).mpr (by
          push_cast; nlinarith [hu.2, show (0 : ℝ) < (2 : ℝ) ^ N by positivity])
        have huk : u ∈ Set.Ico (dyadL N k) (dyadR N k) := by
          unfold dyadL dyadR; have hp : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
          exact ⟨(div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hu.1 hp.le)),
            (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)⟩
        have hkne : k ≠ k₀ := fun heq => hmem (heq ▸ huk)
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · -- `k < k₀` ⇒ `dyadR N k ≤ b₁ ≤ a₂` ⇒ `f₂ = 0` on `I_{N,k}`
          have hRb : dyadR N k ≤ b₁ := by
            unfold dyadR
            have hp : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
            rw [div_le_iff₀ hp]
            have hle : k + 1 ≤ k₀ := hlt
            have hle' : ((k + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hle
            have hfl : (k₀ : ℝ) ≤ b₁ * (2 : ℝ) ^ N :=
              Nat.floor_le (mul_nonneg (le_trans ha₁ h1) hp.le)
            push_cast at hle'; linarith
          rw [haarProj_eq_dyadic_avg hf₂ N k hklt u huk]
          have hZ : (∫ v in Set.Ico (dyadL N k) (dyadR N k), f₂ v) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun v hv => by
              dsimp [f₂]; exact ite_eq_right fun h => by linarith [hv.2, hRb, hdisj, h.1]
          rw [hZ, mul_zero, mul_zero]
        · -- `k > k₀` ⇒ `b₁ < dyadL N k` ⇒ `f₁ = 0` on `I_{N,k}`
          have hbL : b₁ < dyadL N k := by
            unfold dyadL
            have hp : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
            rw [lt_div_iff₀ hp]
            have hle : k₀ + 1 ≤ k := hgt
            have hle' : ((k₀ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
            have hfl : b₁ * (2 : ℝ) ^ N < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
            push_cast at hle'; linarith
          rw [haarProj_eq_dyadic_avg hf₁ N k hklt u huk]
          have hZ : (∫ v in Set.Ico (dyadL N k) (dyadR N k), f₁ v) = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun v hv => by
              dsimp [f₁]; exact ite_eq_right fun h => by linarith [hv.1, hbL, h.2]
          rw [hZ, mul_zero, zero_mul]
    have hProdInt : IntegrableOn (fun u => haarProj N f₁ u * haarProj N f₂ u) (Set.Ico 0 1) := by
      simp_rw [haarProj, Finset.sum_mul, Finset.mul_sum]
      exact integrable_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ =>
        ((haar_mul_integrableOn m₁ m₂).const_mul (haarCoeff f₁ m₁ * haarCoeff f₂ m₂)).congr
          (Eventually.of_forall fun u => by ring)
    calc (∫ u in Set.Ico (0 : ℝ) 1, haarProj N f₁ u * haarProj N f₂ u)
        ≤ ∫ u in Set.Ico (0 : ℝ) 1,
            (Set.Ico (dyadL N k₀) (dyadR N k₀)).indicator (fun _ => (1 : ℝ)) u :=
          setIntegral_mono_on hProdInt
            ((integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator measurableSet_Ico)
            measurableSet_Ico hSupp
      _ = ∫ _ in Set.Ico (0 : ℝ) 1 ∩ Set.Ico (dyadL N k₀) (dyadR N k₀), (1 : ℝ) :=
          setIntegral_indicator measurableSet_Ico
      _ ≤ ∫ _ in Set.Ico (dyadL N k₀) (dyadR N k₀), (1 : ℝ) :=
          setIntegral_mono_set (integrableOn_const (hs := measure_Ico_lt_top.ne))
            (Eventually.of_forall fun _ => zero_le_one) Set.inter_subset_right.eventuallyLE
      _ = 1 / (2 : ℝ) ^ N := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
            dyadR_sub_dyadL, ENNReal.toReal_ofReal (by positivity)]
  have hTend : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (2 ^ N), haarCoeff f₁ m * haarCoeff f₂ m)
      atTop (nhds (∑' m, (schauder m b₁ - schauder m a₁) * (schauder m b₂ - schauder m a₂))) := by
    dsimp only [f₁, f₂]
    simp_rw [hCoeff a₁ b₁ h1, hCoeff a₂ b₂ h2]
    exact hSummProd.hasSum.tendsto_sum_nat.comp
      ((tendsto_atTop_mono (fun n => Nat.le_of_lt Nat.lt_two_pow_self) tendsto_id))
  have hZeroLim : Tendsto (fun N : ℕ => 1 / (2 : ℝ) ^ N) atTop (nhds 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
  exact le_antisymm
    (le_of_tendsto_of_tendsto hTend hZeroLim (Eventually.of_forall fun N => (hBoundN N).2))
    (ge_of_tendsto hTend (Eventually.of_forall fun N => (hBoundN N).1))

/-! ### Brownian motion on `stdGaussianSeqMeasure` by the Lévy-Ciesielski series -/

/-- Level-`n` Lévy–Ciesielski partial sum. -/
noncomputable def levyLevelSum (n : ℕ) (ω : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), schauderLevel n k t * ω (2 ^ n + k)

lemma levyLevelSum_continuous (n : ℕ) (ω : ℕ → ℝ) : Continuous (levyLevelSum n ω) :=
  continuous_finsetSum _ fun k _ => (schauderLevel_continuous n k).mul continuous_const

/-- The set of sequences with `|ω(2^n + k)| ≤ 2 √(n + 1)` for all `k < 2^n` and all large `n`. It has full measure
(Borel-Cantelli). -/
def goodLevyOmega : Set (ℕ → ℝ) :=
  {ω | ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k < 2 ^ n, |ω (2 ^ n + k)| ≤ 2 * Real.sqrt ((n : ℝ) + 1)}

lemma measurableSet_goodLevyOmega : MeasurableSet goodLevyOmega := by
  unfold goodLevyOmega
  have hEq : {ω : ℕ → ℝ | ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k < 2 ^ n,
      |ω (2 ^ n + k)| ≤ 2 * Real.sqrt ((n : ℝ) + 1)} =
      ⋃ N₀ : ℕ, ⋂ n : ℕ, ⋂ (_ : N₀ ≤ n), ⋂ k : ℕ, ⋂ (_ : k < 2 ^ n),
        {ω : ℕ → ℝ | |ω (2 ^ n + k)| ≤ 2 * Real.sqrt ((n : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
  rw [hEq]
  refine MeasurableSet.iUnion fun N₀ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply (2 ^ n + k)))
    measurable_const

lemma stdGaussianSeqMeasure_goodLevyOmega_compl :
    stdGaussianSeqMeasure goodLevyOmegaᶜ = 0 := by
  let E : ℕ → Set (ℕ → ℝ) := fun n =>
    {ω | ∃ k < 2 ^ n, 2 * Real.sqrt ((n : ℝ) + 1) < |ω (2 ^ n + k)|}
  have hSub : goodLevyOmegaᶜ ⊆ limsup E atTop := by
    intro ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
    intro N₀
    by_contra hall
    push Not at hall
    exact hω ⟨N₀, fun n hn k hk => not_lt.mp fun hlt => hall n hn ⟨k, hk, hlt⟩⟩
  refine measure_mono_null hSub (measure_limsup_atTop_eq_zero ?_)
  have hBound : ∀ n : ℕ,
      stdGaussianSeqMeasure (E n) ≤
        ENNReal.ofReal (2 * Real.exp (-2) * (2 * Real.exp (-2)) ^ n) := by
    intro n
    have hne : (Finset.univ : Finset (Fin (2 ^ n))).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by positivity))
    have hMax := finite_gaussian_max_upper_bound_proof stdGaussianSeqMeasure
      (Finset.univ : Finset (Fin (2 ^ n))) hne 1 zero_lt_one (fun _ => 1) (fun _ _ => by norm_num)
      (fun (k : Fin (2 ^ n)) (ω : ℕ → ℝ) => ω (2 ^ n + k.1))
      (fun k _ => stdGaussianSeqMeasure_eval_hasLaw (2 ^ n + k.1))
    have hSubE : E n ⊆ {ω | 2 * Real.sqrt ((n : ℝ) + 1) ≤
        (Finset.univ : Finset (Fin (2 ^ n))).sup' hne (fun k => |ω (2 ^ n + k.1)|)} := by
      intro ω ⟨k, hk, hlt⟩
      exact le_trans hlt.le (Finset.le_sup' (f := fun j : Fin (2 ^ n) => |ω (2 ^ n + j.1)|)
        (Finset.mem_univ ⟨k, hk⟩))
    have hTail := hMax.2.2.1 (2 * Real.sqrt ((n : ℝ) + 1)) (by positivity)
    have hSq : -((2 * Real.sqrt ((n : ℝ) + 1)) ^ 2) / (2 * 1 ^ 2) = -2 * ((n : ℝ) + 1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hSq, Finset.card_univ, Fintype.card_fin] at hTail
    have hExpEq : 2 * ((2 ^ n : ℕ) : ℝ) * Real.exp (-2 * ((n : ℝ) + 1)) =
        2 * Real.exp (-2) * (2 * Real.exp (-2)) ^ n := by
      push_cast
      rw [mul_pow, ← Real.exp_nat_mul]
      have : Real.exp (-2 * ((n : ℝ) + 1)) = Real.exp (-2) * Real.exp ((n : ℝ) * (-2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    rw [hExpEq] at hTail
    have hFinite : stdGaussianSeqMeasure {ω | 2 * Real.sqrt ((n : ℝ) + 1) ≤
        (Finset.univ : Finset (Fin (2 ^ n))).sup' hne (fun k => |ω (2 ^ n + k.1)|)} ≠ ⊤ :=
      measure_ne_top _ _
    calc stdGaussianSeqMeasure (E n)
        ≤ stdGaussianSeqMeasure {ω | 2 * Real.sqrt ((n : ℝ) + 1) ≤
            (Finset.univ : Finset (Fin (2 ^ n))).sup' hne (fun k => |ω (2 ^ n + k.1)|)} :=
          measure_mono hSubE
      _ = ENNReal.ofReal (stdGaussianSeqMeasure.real {ω | 2 * Real.sqrt ((n : ℝ) + 1) ≤
            (Finset.univ : Finset (Fin (2 ^ n))).sup' hne (fun k => |ω (2 ^ n + k.1)|)}) :=
          (ENNReal.ofReal_toReal hFinite).symm
      _ ≤ ENNReal.ofReal (2 * Real.exp (-2) * (2 * Real.exp (-2)) ^ n) :=
          ENNReal.ofReal_le_ofReal hTail
  have hRatio : 2 * Real.exp (-2) < 1 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    rw [← div_eq_mul_inv, div_lt_one hpos]
    linarith
  have hGeom : Summable (fun n : ℕ => 2 * Real.exp (-2) * (2 * Real.exp (-2)) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hRatio).mul_left _
  exact ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hBound)
    (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hGeom]; exact ENNReal.ofReal_lt_top))

lemma levyLevelSum_bound_of_good {ω : ℕ → ℝ} (hω : ω ∈ goodLevyOmega) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t : ℝ,
      ‖levyLevelSum n ω t‖ ≤ 2 * Real.sqrt ((n : ℝ) + 1) * (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1)) := by
  obtain ⟨N₀, hN₀⟩ := hω
  refine ⟨N₀, fun n hn t => ?_⟩
  rw [Real.norm_eq_abs]
  by_cases hex : ∃ k ∈ Finset.range (2 ^ n), schauderLevel n k t ≠ 0
  · obtain ⟨k₀, hk₀, hne⟩ := hex
    have hSumEq : levyLevelSum n ω t = schauderLevel n k₀ t * ω (2 ^ n + k₀) := by
      unfold levyLevelSum
      rw [Finset.sum_eq_single k₀]
      · intro k _ hkne
        have h0 : schauderLevel n k t = 0 := by
          by_contra h; exact hkne (schauderLevel_support_unique h hne)
        rw [h0, zero_mul]
      · intro h; exact (h hk₀).elim
    rw [hSumEq, abs_mul, abs_of_nonneg (schauderLevel_nonneg n k₀ t)]
    have h1 := schauderLevel_le_peak n k₀ t
    have h2 := hN₀ n hn k₀ (Finset.mem_range.mp hk₀)
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    linarith
  · push Not at hex
    have hZero : levyLevelSum n ω t = 0 := by
      unfold levyLevelSum; exact Finset.sum_eq_zero fun k hk => by rw [hex k hk, zero_mul]
    rw [hZero, abs_zero]
    positivity

lemma levyTail_summable :
    Summable (fun n : ℕ => 2 * Real.sqrt ((n : ℝ) + 1) * (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1))) := by
  -- `√(n + 1) ≤ 4 * (5 / 4)^n`, and `√(2^n) / 2^{n+1}` is `(1 / √2)^n / 2`
  have hLinPow : ∀ n : ℕ, Real.sqrt ((n : ℝ) + 1) ≤ 4 * (5 / 4 : ℝ) ^ n := by
    intro n
    have h1 : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, this⟩
    have hBern : (1 : ℝ) + (n : ℝ) * (1 / 4 : ℝ) ≤ (5 / 4 : ℝ) ^ n := by
      have := one_add_mul_le_pow (a := (1 / 4 : ℝ)) (by norm_num) n
      norm_num at this; linarith
    linarith
  have hRatio : (5 / 4 : ℝ) * (Real.sqrt 2)⁻¹ < 1 := by
    have hsq : ((5 / 4 : ℝ)) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hlt : (5 / 4 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    rw [← div_eq_mul_inv, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact hlt
  have hGeom : Summable (fun n : ℕ => 4 * ((5 / 4 : ℝ) * (Real.sqrt 2)⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hRatio).mul_left 4
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hGeom
  have hPow : Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ ^ n := by
    have h1 : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
    have h2 : (2 : ℝ) ^ (n + 1) = 2 * ((Real.sqrt 2) ^ n * (Real.sqrt 2) ^ n) := by
      rw [pow_succ, ← mul_pow, Real.mul_self_sqrt (by norm_num)]; ring
    rw [h1, h2]
    have hpos : (Real.sqrt 2) ^ n ≠ 0 := by positivity
    rw [inv_pow]
    field_simp [hpos]
  rw [hPow, mul_pow]
  have := mul_le_mul_of_nonneg_right (hLinPow n) (by positivity : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ ^ n)
  linarith

lemma stdGaussianSeqMeasure_goodLevyOmega_ae :
    ∀ᵐ ω ∂stdGaussianSeqMeasure, ω ∈ goodLevyOmega := by
  rw [ae_iff]
  exact stdGaussianSeqMeasure_goodLevyOmega_compl

open Classical in
/-- Brownian motion on `(ℕ → ℝ, stdGaussianSeqMeasure)` by the Lévy-Ciesielski series, as a function of `t ∈ ℝ`. It is `0` for
`t ≤ 0` and constant for `t ≥ 1`. For `ω` outside `goodLevyOmega` the path is `0`. -/
noncomputable def bmPath (ω : ℕ → ℝ) (t : ℝ) : ℝ :=
  if ω ∈ goodLevyOmega then schauder 0 t * ω 0 + ∑' n : ℕ, levyLevelSum n ω t else 0

open Classical in
lemma bmPath_eq_zero_of_le_zero (ω : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) : bmPath ω t = 0 := by
  unfold bmPath
  split_ifs
  · have h0 : schauder 0 t = 0 := schauder_eq_zero_of_le_zero 0 ht
    have hL : ∀ n, levyLevelSum n ω t = 0 := fun n => by
      unfold levyLevelSum
      exact Finset.sum_eq_zero fun k hk => by
        rw [← schauder_pow_add (Finset.mem_range.mp hk), schauder_eq_zero_of_le_zero _ ht, zero_mul]
    simp [h0, hL]
  · rfl

/-- The partial sums of the Lévy-Ciesielski series converge uniformly on `ℝ` for `ω ∈ goodLevyOmega`. -/
lemma bmPath_tendstoUniformly {ω : ℕ → ℝ} (hω : ω ∈ goodLevyOmega) :
    TendstoUniformly (fun N t => ∑ m ∈ Finset.range (2 ^ N), schauder m t * ω m)
      (bmPath ω) atTop := by
  obtain ⟨N₀, hN₀⟩ := levyLevelSum_bound_of_good hω
  let u : ℕ → ℝ := fun n =>
    if n < N₀ then (∑ k ∈ Finset.range (2 ^ n), |ω (2 ^ n + k)|) * (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1))
    else 2 * Real.sqrt ((n : ℝ) + 1) * (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1))
  have hu_summ : Summable u := by
    refine (summable_nat_add_iff N₀).mp ?_
    have hShift := (summable_nat_add_iff N₀).mpr levyTail_summable
    refine hShift.congr fun n => ?_
    dsimp [u]; rw [ite_eq_right (by omega)]
  have hBound : ∀ n t, ‖levyLevelSum n ω t‖ ≤ u n := by
    intro n t
    dsimp [u]
    split_ifs with hlt
    · calc |∑ k ∈ Finset.range (2 ^ n), schauderLevel n k t * ω (2 ^ n + k)|
          ≤ ∑ k ∈ Finset.range (2 ^ n), |schauderLevel n k t * ω (2 ^ n + k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (2 ^ n), (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1)) * |ω (2 ^ n + k)| := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (schauderLevel_nonneg n k t)]
            exact mul_le_mul_of_nonneg_right (schauderLevel_le_peak n k t) (abs_nonneg _)
        _ = (∑ k ∈ Finset.range (2 ^ n), |ω (2 ^ n + k)|) * (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1)) := by
            rw [← Finset.mul_sum, mul_comm]
    · exact hN₀ n (not_lt.mp hlt) t
  have hRangeTend : Tendsto Finset.range atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun s =>
      ⟨s.sup id + 1, fun n hn x hx =>
        Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) hn)⟩
  have hUnifSum : TendstoUniformly (fun N t => ∑ n ∈ Finset.range N, levyLevelSum n ω t)
      (fun t => ∑' n, levyLevelSum n ω t) atTop := by
    have hU := tendstoUniformly_tsum hu_summ hBound
    rw [Metric.tendstoUniformly_iff] at hU ⊢
    intro ε hε
    exact hRangeTend.eventually (hU ε hε)
  have hEqPart : ∀ N t,
      (∑ m ∈ Finset.range (2 ^ N), schauder m t * ω m) =
        schauder 0 t * ω 0 + ∑ n ∈ Finset.range N, levyLevelSum n ω t := by
    intro N t
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ, mul_two, Finset.sum_range_add, ih, Finset.sum_range_succ, add_assoc]
      congr 1; congr 1; unfold levyLevelSum
      refine Finset.sum_congr rfl fun k hk => by rw [schauder_pow_add (Finset.mem_range.mp hk)]
  have hBmEq : bmPath ω = fun t => schauder 0 t * ω 0 + ∑' n, levyLevelSum n ω t := by
    funext t; unfold bmPath; classical rw [ite_eq_left hω]
  rw [hBmEq]
  simp_rw [hEqPart]
  rw [Metric.tendstoUniformly_iff] at hUnifSum ⊢
  intro ε hε
  filter_upwards [hUnifSum ε hε] with N hN t
  simpa [Real.dist_eq] using hN t

/-- Every path `bmPath ω` is continuous on `ℝ`. -/
lemma bmPath_continuous (ω : ℕ → ℝ) : Continuous (bmPath ω) := by
  by_cases hω : ω ∈ goodLevyOmega
  · exact (bmPath_tendstoUniformly hω).continuous ((Eventually.of_forall fun N =>
      continuous_finsetSum _ fun m _ => (schauder_continuous m).mul continuous_const).frequently)
  · have hEq : bmPath ω = fun _ => 0 := by funext t; unfold bmPath; classical rw [ite_eq_right hω]
    rw [hEq]; exact continuous_const

/-- For every `ω ∈ goodLevyOmega` and every `t : ℝ`, the partial sums `∑ m < N, schauder m t * ω m` converge to `bmPath ω t`. -/
lemma bmPath_tendsto_range {ω : ℕ → ℝ} (hω : ω ∈ goodLevyOmega) (t : ℝ) :
    Tendsto (fun N => ∑ m ∈ Finset.range N, schauder m t * ω m) atTop (nhds (bmPath ω t)) := by
  obtain ⟨N₀, hN₀⟩ := levyLevelSum_bound_of_good hω
  have hUnif := (bmPath_tendstoUniformly hω).tendsto_at t
  -- At fixed `t` at most one `k < 2^n` in each level `n` is nonzero, so the tail between
  -- `2^n` and `2^{n+1}` is bounded by `|levyLevelSum n ω t|`, which tends to `0`
  rw [Metric.tendsto_atTop] at hUnif ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := hUnif (ε / 2) (by positivity)
  have hTail0 : Tendsto (fun n : ℕ => 2 * Real.sqrt ((n : ℝ) + 1) *
      (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1))) atTop (nhds 0) :=
    levyTail_summable.tendsto_atTop_zero
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hTail0) (ε / 2) (by positivity)
  refine ⟨2 ^ (max (max K₁ K₂) N₀), fun N hN => ?_⟩
  set n : ℕ := Nat.log 2 N
  have hnGe : max (max K₁ K₂) N₀ ≤ n := by
    have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
    exact (Nat.le_log_iff_pow_le (by norm_num) hNpos.ne').mpr hN
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h2n_le : 2 ^ n ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
  have hN_lt : N < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hDiffBound : dist (∑ m ∈ Finset.range N, schauder m t * ω m)
      (∑ m ∈ Finset.range (2 ^ n), schauder m t * ω m) < ε / 2 := by
    rw [Real.dist_eq]
    have hSplit : (∑ m ∈ Finset.range N, schauder m t * ω m) -
        (∑ m ∈ Finset.range (2 ^ n), schauder m t * ω m) =
        ∑ k ∈ Finset.range (N - 2 ^ n), schauderLevel n k t * ω (2 ^ n + k) := by
      have hEq : N = 2 ^ n + (N - 2 ^ n) := (Nat.add_sub_of_le h2n_le).symm
      conv_lhs => rw [hEq, Finset.sum_range_add]
      rw [add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < 2 ^ n := by
        have := Finset.mem_range.mp hk
        rw [pow_succ, mul_two] at hN_lt; omega
      rw [schauder_pow_add hklt]
    rw [hSplit]
    by_cases hex : ∃ k ∈ Finset.range (N - 2 ^ n), schauderLevel n k t ≠ 0
    · obtain ⟨k₀, hk₀, hne⟩ := hex
      have hk₀lt : k₀ < 2 ^ n := by
        have := Finset.mem_range.mp hk₀
        rw [pow_succ, mul_two] at hN_lt; omega
      have hSingle : (∑ k ∈ Finset.range (N - 2 ^ n), schauderLevel n k t * ω (2 ^ n + k)) =
          levyLevelSum n ω t := by
        rw [Finset.sum_eq_single k₀]
        · unfold levyLevelSum
          rw [Finset.sum_eq_single k₀]
          · intro k _ hkne
            have h0 : schauderLevel n k t = 0 := by
              by_contra h; exact hkne (schauderLevel_support_unique h hne)
            rw [h0, zero_mul]
          · intro h; exact (h (Finset.mem_range.mpr hk₀lt)).elim
        · intro k _ hkne
          have h0 : schauderLevel n k t = 0 := by
            by_contra h; exact hkne (schauderLevel_support_unique h hne)
          rw [h0, zero_mul]
        · intro h; exact (h hk₀).elim
      rw [hSingle]
      have h1 := hN₀ n (le_trans (le_max_right _ _) hnGe) t
      have h2 := hK₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      rw [Real.norm_eq_abs] at h1
      linarith
    · push Not at hex
      have hZ : (∑ k ∈ Finset.range (N - 2 ^ n), schauderLevel n k t * ω (2 ^ n + k)) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hex k hk, zero_mul]
      rw [hZ, abs_zero]; positivity
  have h1 := hK₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe)
  linarith [dist_triangle (∑ m ∈ Finset.range N, schauder m t * ω m)
    (∑ m ∈ Finset.range (2 ^ n), schauder m t * ω m) (bmPath ω t)]

open Classical in
lemma bmPath_measurable_at (t : ℝ) : Measurable (fun ω : ℕ → ℝ => bmPath ω t) := by
  refine measurable_of_tendsto_metrizable
    (f := fun (N : ℕ) (ω : ℕ → ℝ) =>
      if ω ∈ goodLevyOmega then ∑ m ∈ Finset.range N, schauder m t * ω m else 0)
    (fun N => Measurable.ite measurableSet_goodLevyOmega
      (Finset.measurable_sum _ fun m _ => (measurable_const_mul _).comp (measurable_pi_apply m))
      measurable_const) ?_
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hω : ω ∈ goodLevyOmega
  · simp only [hω, ↓reduceIte]; exact bmPath_tendsto_range hω t
  · simp only [hω, ↓reduceIte]
    have h0 : bmPath ω t = 0 := by unfold bmPath; exact ite_eq_right hω
    rw [h0]; exact tendsto_const_nhds

/-- The law of the increments: for `s, t ∈ [0, 1]`, `bmPath · t - bmPath · s ~ N(0, |t - s|)`. -/
theorem bmPath_increment_hasLaw {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasLaw (fun ω => bmPath ω t - bmPath ω s)
      (ProbabilityTheory.gaussianReal 0 ⟨|t - s|, abs_nonneg _⟩) stdGaussianSeqMeasure := by
  have hParse : Summable (fun m => (schauder m t - schauder m s) ^ 2) ∧
      (∑' m, (schauder m t - schauder m s) ^ 2) = |t - s| := by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact schauder_increment_parseval hs.1 hst ht.2
    · rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
      have hP := schauder_increment_parseval ht.1 hts hs.2
      have hEq : (fun m => (schauder m t - schauder m s) ^ 2) = fun m => (schauder m s - schauder m t) ^ 2 := by
        funext m; ring
      rwa [hEq]
  have hLim : ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun N => ∑ m ∈ Finset.range N, (schauder m t - schauder m s) * ω m)
        atTop (nhds (bmPath ω t - bmPath ω s)) := by
    filter_upwards [stdGaussianSeqMeasure_goodLevyOmega_ae] with ω hω
    have hT := (bmPath_tendsto_range hω t).sub (bmPath_tendsto_range hω s)
    refine hT.congr fun N => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hLaw := gaussianSeries_hasLaw hParse.1
    ((bmPath_measurable_at t).sub (bmPath_measurable_at s)).aemeasurable hLim
  convert hLaw using 1
  congr 1
  exact Subtype.ext hParse.2.symm

/-- Increments of `bmPath` over intervals in `[0, 1]` that do not overlap are independent (`iIndepFun`). -/
theorem bmPath_disjoint_increments_iIndepFun {m : ℕ} (a b : Fin m → ℝ)
    (hSub : ∀ i : Fin m, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (hDisj : ∀ i j : Fin m, i < j → b i ≤ a j) :
    ProbabilityTheory.iIndepFun (fun (i : Fin m) (ω : ℕ → ℝ) => bmPath ω (b i) - bmPath ω (a i))
      stdGaussianSeqMeasure := by
  refine gaussianSeries_iIndepFun_of_orthogonal
    (a := fun i n => schauder n (b i) - schauder n (a i))
    (fun i => (schauder_increment_parseval (hSub i).1 (hSub i).2.1 (hSub i).2.2).1)
    (fun i j hij => ?_)
    (fun i => ((bmPath_measurable_at (b i)).sub (bmPath_measurable_at (a i))).aemeasurable)
    (fun i => ?_)
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact schauder_increment_orthogonal (hSub i).1 (hSub i).2.1 (hDisj i j hlt)
        (hSub j).2.1 (hSub j).2.2
    · simp_rw [mul_comm (schauder _ (b i) - _)]
      exact schauder_increment_orthogonal (hSub j).1 (hSub j).2.1 (hDisj j i hgt)
        (hSub i).2.1 (hSub i).2.2
  · filter_upwards [stdGaussianSeqMeasure_goodLevyOmega_ae] with ω hω
    have hT := (bmPath_tendsto_range hω (b i)).sub (bmPath_tendsto_range hω (a i))
    refine hT.congr fun N => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring

/-- Section 6.5. On the product space `(ℕ → ℝ, N(0, 1)^ℕ)` there is a Brownian motion on `[0, 1]` with continuous paths:
`B(0) = 0`, `B(t) - B(s)` has the law `N(0, |t - s|)`, and the increments over finitely many ordered intervals without
overlap are independent. -/
theorem brownian_motion_levy_ciesielski_exists_proof :
    ∃ B : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ ω, B ω ⟨0, le_rfl, zero_le_one⟩ = 0) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, Measurable (fun ω => B ω t)) ∧
      (∀ s t : Set.Icc (0 : ℝ) 1,
        ProbabilityTheory.HasLaw (fun ω => B ω t - B ω s)
          (ProbabilityTheory.gaussianReal 0 ⟨|(t : ℝ) - (s : ℝ)|, abs_nonneg _⟩)
          stdGaussianSeqMeasure) ∧
      (∀ (m : ℕ) (a b : Fin m → Set.Icc (0 : ℝ) 1),
        (∀ i : Fin m, (a i : ℝ) ≤ (b i : ℝ)) →
        (∀ i j : Fin m, i < j → (b i : ℝ) ≤ (a j : ℝ)) →
        ProbabilityTheory.iIndepFun (fun (i : Fin m) (ω : ℕ → ℝ) => B ω (b i) - B ω (a i))
          stdGaussianSeqMeasure) := by
  refine ⟨fun ω => ⟨fun t => bmPath ω t.1, (bmPath_continuous ω).comp continuous_subtype_val⟩,
    fun ω => bmPath_eq_zero_of_le_zero ω le_rfl,
    fun t => bmPath_measurable_at t.1,
    fun s t => bmPath_increment_hasLaw s.2 t.2,
    fun m a b hab hdisj => bmPath_disjoint_increments_iIndepFun (fun i => (a i : ℝ))
      (fun i => (b i : ℝ)) (fun i => ⟨(a i).2.1, hab i, (b i).2.2⟩) hdisj⟩

/-! ### The average of the Brownian path over the last time `κ²`, and its variance bounds -/

/-- The average of the Brownian path over the last time `κ²`: `(1 / κ²) ∫_{t - κ²}^t bmPath ω r dr`. -/
noncomputable def mollifiedBM (κ : ℝ) (ω : ℕ → ℝ) (t : ℝ) : ℝ :=
  (1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, bmPath ω r

/-- The same average of a Schauder function: `(1 / κ²) ∫_{t - κ²}^t schauder m r dr`. -/
noncomputable def mollSchauder (κ : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, schauder m r

lemma mollifiedBM_continuous (κ : ℝ) (ω : ℕ → ℝ) : Continuous (mollifiedBM κ ω) := by
  unfold mollifiedBM
  have hCont := bmPath_continuous ω
  have hInt : Continuous (fun t : ℝ => ∫ r in (t - κ ^ 2)..t, bmPath ω r) := by
    have hEq : (fun t : ℝ => ∫ r in (t - κ ^ 2)..t, bmPath ω r) =
        fun t => (∫ r in (0 : ℝ)..t, bmPath ω r) - (∫ r in (0 : ℝ)..(t - κ ^ 2), bmPath ω r) := by
      funext t
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hCont.intervalIntegrable (μ := volume) 0 (t - κ ^ 2))
        (hCont.intervalIntegrable (μ := volume) (t - κ ^ 2) t)
      linarith
    rw [hEq]
    exact (intervalIntegral.continuous_primitive (μ := volume) (fun a b => hCont.intervalIntegrable (μ := volume) a b) 0).sub
      ((intervalIntegral.continuous_primitive (μ := volume) (fun a b => hCont.intervalIntegrable (μ := volume) a b) 0).comp
        (continuous_id.sub continuous_const))
  exact continuous_const.mul hInt

/-- For `ω ∈ goodLevyOmega` the partial sums `∑ m < N, mollSchauder κ m t * ω m` converge to `mollifiedBM κ ω t`. -/
lemma mollifiedBM_tendsto_range {κ : ℝ} (_hκ : 0 < κ) {ω : ℕ → ℝ} (hω : ω ∈ goodLevyOmega) (t : ℝ) :
    Tendsto (fun N => ∑ m ∈ Finset.range N, mollSchauder κ m t * ω m)
      atTop (nhds (mollifiedBM κ ω t)) := by
  -- Uniform convergence of `∑ m < N, schauder m r * ω m` on `[t - κ², t]`
  have hUnif2 := bmPath_tendstoUniformly hω
  obtain ⟨N₀, hN₀⟩ := levyLevelSum_bound_of_good hω
  have hUnifRange : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N ≥ M, ∀ r : ℝ,
      dist (bmPath ω r) (∑ m ∈ Finset.range N, schauder m r * ω m) < ε := by
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hUnif2) (ε / 2) (by positivity))
    have hTail0 : Tendsto (fun n : ℕ => 2 * Real.sqrt ((n : ℝ) + 1) *
        (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ (n + 1))) atTop (nhds 0) :=
      levyTail_summable.tendsto_atTop_zero
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hTail0) (ε / 2) (by positivity)
    refine ⟨2 ^ (max (max K₁ K₂) N₀), fun N hN r => ?_⟩
    set n : ℕ := Nat.log 2 N
    have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
    have hnGe : max (max K₁ K₂) N₀ ≤ n :=
      (Nat.le_log_iff_pow_le (by norm_num) hNpos.ne').mpr hN
    have h2n_le : 2 ^ n ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
    have hN_lt : N < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have h1 := hK₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnGe) r
    have h2 : dist (∑ m ∈ Finset.range (2 ^ n), schauder m r * ω m)
        (∑ m ∈ Finset.range N, schauder m r * ω m) < ε / 2 := by
      rw [dist_comm, Real.dist_eq]
      have hSplit : (∑ m ∈ Finset.range N, schauder m r * ω m) -
          (∑ m ∈ Finset.range (2 ^ n), schauder m r * ω m) =
          ∑ k ∈ Finset.range (N - 2 ^ n), schauderLevel n k r * ω (2 ^ n + k) := by
        have hEq : N = 2 ^ n + (N - 2 ^ n) := (Nat.add_sub_of_le h2n_le).symm
        conv_lhs => rw [hEq, Finset.sum_range_add]
        rw [add_sub_cancel_left]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < 2 ^ n := by
          have := Finset.mem_range.mp hk; rw [pow_succ, mul_two] at hN_lt; omega
        rw [schauder_pow_add hklt]
      rw [hSplit]
      by_cases hex : ∃ k ∈ Finset.range (N - 2 ^ n), schauderLevel n k r ≠ 0
      · obtain ⟨k₀, hk₀, hne⟩ := hex
        have hk₀lt : k₀ < 2 ^ n := by
          have := Finset.mem_range.mp hk₀; rw [pow_succ, mul_two] at hN_lt; omega
        have hSingle : (∑ k ∈ Finset.range (N - 2 ^ n), schauderLevel n k r * ω (2 ^ n + k)) =
            levyLevelSum n ω r := by
          rw [Finset.sum_eq_single k₀]
          · unfold levyLevelSum
            rw [Finset.sum_eq_single k₀]
            · intro k _ hkne
              have h0 : schauderLevel n k r = 0 := by
                by_contra h; exact hkne (schauderLevel_support_unique h hne)
              rw [h0, zero_mul]
            · intro h; exact (h (Finset.mem_range.mpr hk₀lt)).elim
          · intro k _ hkne
            have h0 : schauderLevel n k r = 0 := by
              by_contra h; exact hkne (schauderLevel_support_unique h hne)
            rw [h0, zero_mul]
          · intro h; exact (h hk₀).elim
        rw [hSingle]
        have ha := hN₀ n (le_trans (le_max_right _ _) hnGe) r
        have hb := hK₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnGe)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
        rw [Real.norm_eq_abs] at ha
        linarith
      · push Not at hex
        have hZ : (∑ k ∈ Finset.range (N - 2 ^ n), schauderLevel n k r * ω (2 ^ n + k)) = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [hex k hk, zero_mul]
        rw [hZ, abs_zero]; positivity
    linarith [dist_triangle (bmPath ω r) (∑ m ∈ Finset.range (2 ^ n), schauder m r * ω m)
      (∑ m ∈ Finset.range N, schauder m r * ω m)]
  have hIntTend : Tendsto (fun N => ∫ r in (t - κ ^ 2)..t, ∑ m ∈ Finset.range N, schauder m r * ω m)
      atTop (nhds (∫ r in (t - κ ^ 2)..t, bmPath ω r)) := by
    have hle : t - κ ^ 2 ≤ t := by nlinarith
    simp_rw [intervalIntegral.integral_of_le hle]
    obtain ⟨M₀, hM₀⟩ := hUnifRange 1 zero_lt_one
    have hShift : Tendsto (fun k => ∫ r in Set.Ioc (t - κ ^ 2) t,
        ∑ m ∈ Finset.range (k + M₀), schauder m r * ω m)
        atTop (nhds (∫ r in Set.Ioc (t - κ ^ 2) t, bmPath ω r)) := by
      refine tendsto_integral_of_dominated_convergence (fun r => |bmPath ω r| + 1) ?_ ?_ ?_ ?_
      · intro k
        exact (continuous_finsetSum _ fun m _ =>
          (schauder_continuous m).mul continuous_const).aestronglyMeasurable
      · exact ((continuous_abs.comp (bmPath_continuous ω)).integrableOn_Ioc).add
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      · intro k
        refine Eventually.of_forall fun r => ?_
        have hd := hM₀ (k + M₀) (Nat.le_add_left _ _) r
        rw [Real.dist_eq] at hd
        rw [Real.norm_eq_abs]
        have := abs_sub_abs_le_abs_sub (∑ m ∈ Finset.range (k + M₀), schauder m r * ω m) (bmPath ω r)
        rw [abs_sub_comm] at hd
        linarith
      · exact Eventually.of_forall fun r => (bmPath_tendsto_range hω r).comp (tendsto_add_atTop_nat M₀)
    exact (tendsto_add_atTop_iff_nat M₀).mp hShift
  have hMul := hIntTend.const_mul (1 / κ ^ 2)
  refine hMul.congr fun N => ?_
  rw [intervalIntegral.integral_finsetSum (f := fun m r => schauder m r * ω m) (fun m _ =>
    ((schauder_continuous m).mul continuous_const).intervalIntegrable (μ := volume) _ _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold mollSchauder
  rw [intervalIntegral.integral_mul_const]; ring

open Classical in
lemma mollifiedBM_measurable_at {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    Measurable (fun ω : ℕ → ℝ => mollifiedBM κ ω t) := by
  refine measurable_of_tendsto_metrizable
    (f := fun (N : ℕ) (ω : ℕ → ℝ) =>
      if ω ∈ goodLevyOmega then ∑ m ∈ Finset.range N, mollSchauder κ m t * ω m else 0)
    (fun N => Measurable.ite measurableSet_goodLevyOmega
      (Finset.measurable_sum _ fun m _ => (measurable_const_mul _).comp (measurable_pi_apply m))
      measurable_const) ?_
  rw [tendsto_pi_nhds]
  intro ω
  by_cases hω : ω ∈ goodLevyOmega
  · simp only [hω, ↓reduceIte]; exact mollifiedBM_tendsto_range hκ hω t
  · simp only [hω, ↓reduceIte]
    have h0 : mollifiedBM κ ω t = 0 := by
      unfold mollifiedBM
      have hbm : ∀ r, bmPath ω r = 0 := fun r => by unfold bmPath; exact ite_eq_right hω
      simp [hbm]
    rw [h0]; exact tendsto_const_nhds

/-- `mollSchauder κ m t` as a Haar coefficient of a function on `[0, 1)`, by Fubini. -/
lemma mollSchauder_eq_haarCoeff {κ : ℝ} (_hκ : 0 < κ) (m : ℕ) (t : ℝ) :
    mollSchauder κ m t =
      haarCoeff (fun u => (1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, (if u < r then (1 : ℝ) else 0)) m := by
  unfold mollSchauder haarCoeff
  have hle : t - κ ^ 2 ≤ t := by nlinarith
  have hProdInt : Integrable
      (Function.uncurry (fun r u : ℝ => (if u < r then (1 : ℝ) else 0) * haar m u))
      ((volume.restrict (Set.Ioc (t - κ ^ 2) t)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))) := by
    have hMeas : Measurable (fun p : ℝ × ℝ => (if p.2 < p.1 then (1 : ℝ) else 0) * haar m p.2) :=
      (measurable_const.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const).mul
        ((haar_measurable m).comp measurable_snd)
    obtain ⟨C, hCnn, hC⟩ := haar_norm_le m
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (t - κ ^ 2) t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have _ : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
    refine (integrable_const C).mono' hMeas.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul]
    split_ifs
    · simpa using hC p.2
    · simpa using hCnn
  have hFub := integral_integral_swap hProdInt
  rw [intervalIntegral.integral_of_le hle]
  have hL : (∫ r in Set.Ioc (t - κ ^ 2) t, schauder m r) =
      ∫ r in Set.Ioc (t - κ ^ 2) t, ∫ u in Set.Ico (0 : ℝ) 1,
        (if u < r then (1 : ℝ) else 0) * haar m u := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    rw [← integral_haar_mul_lt m r]
    refine setIntegral_congr_fun measurableSet_Ico fun u _ => mul_comm _ _
  rw [hL, hFub, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
  dsimp only
  rw [intervalIntegral.integral_of_le hle, integral_mul_const]; ring

/-- `∫_{u ∈ [0, 1)} (1_{u < a} - 1_{u < b})^2 ≤ |a - b|` for all real `a, b`. -/
lemma integral_lt_indicator_sub_sq_le (a b : ℝ) :
    (∫ u in Set.Ico (0 : ℝ) 1, ((if u < a then (1 : ℝ) else 0) - (if u < b then (1 : ℝ) else 0)) ^ 2) ≤
      |a - b| := by
  have hPt : ∀ u : ℝ,
      ((if u < a then (1 : ℝ) else 0) - (if u < b then (1 : ℝ) else 0)) ^ 2 ≤
        (Set.Ico (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    by_cases h1 : u < a <;> by_cases h2 : u < b
    · simp [h1, h2]
    · have hmem : u ∈ Set.Ico (min a b) (max a b) :=
        ⟨le_trans (min_le_right a b) (not_lt.mp h2), lt_of_lt_of_le h1 (le_max_left a b)⟩
      simp [h1, h2, Set.indicator_of_mem hmem]
    · have hmem : u ∈ Set.Ico (min a b) (max a b) :=
        ⟨le_trans (min_le_left a b) (not_lt.mp h1), lt_of_lt_of_le h2 (le_max_right a b)⟩
      simp [h1, h2, Set.indicator_of_mem hmem]
    · simp [h1, h2]
  have hIntL : IntegrableOn
      (fun u => ((if u < a then (1 : ℝ) else 0) - (if u < b then (1 : ℝ) else 0)) ^ 2) (Set.Ico 0 1) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).mono'
      (((measurable_const.ite measurableSet_Iio measurable_const).sub
        (measurable_const.ite measurableSet_Iio measurable_const)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; split_ifs <;> norm_num)
  calc (∫ u in Set.Ico (0 : ℝ) 1,
          ((if u < a then (1 : ℝ) else 0) - (if u < b then (1 : ℝ) else 0)) ^ 2)
      ≤ ∫ u in Set.Ico (0 : ℝ) 1, (Set.Ico (min a b) (max a b)).indicator (fun _ => (1 : ℝ)) u :=
        setIntegral_mono_on hIntL
          ((integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator measurableSet_Ico)
          measurableSet_Ico fun u _ => hPt u
    _ = ∫ _ in Set.Ico (0 : ℝ) 1 ∩ Set.Ico (min a b) (max a b), (1 : ℝ) :=
        setIntegral_indicator measurableSet_Ico
    _ ≤ ∫ _ in Set.Ico (min a b) (max a b), (1 : ℝ) :=
        setIntegral_mono_set (integrableOn_const (hs := measure_Ico_lt_top.ne))
          (Eventually.of_forall fun _ => zero_le_one) Set.inter_subset_right.eventuallyLE
    _ = |a - b| := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ico,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
        rcases le_total a b with h | h
        · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]

/-- `mollifiedBM κ ω t - bmPath ω t` is centered Gaussian with variance at most `κ²`. -/
theorem mollifiedBM_diff_margin_hasLaw {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v : NNReal, (v : ℝ) ≤ κ ^ 2 ∧
      ProbabilityTheory.HasLaw (fun ω => mollifiedBM κ ω t - bmPath ω t)
        (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure := by
  let K : ℝ → ℝ := fun u =>
    (1 / κ ^ 2) * (∫ r in (t - κ ^ 2)..t, (if u < r then (1 : ℝ) else 0)) -
    (if u < t then (1 : ℝ) else 0)
  have hK_eval : ∀ u : ℝ,
      (∫ r in (t - κ ^ 2)..t, (if u < r then (1 : ℝ) else 0)) =
        max 0 (t - max u (t - κ ^ 2)) := by
    intro u
    rw [intervalIntegral.integral_of_le (by nlinarith)]
    have hInd : (fun r : ℝ => if u < r then (1 : ℝ) else 0) =
        (Set.Ioi u).indicator (fun _ => (1 : ℝ)) := by funext r; simp [Set.indicator]
    rw [hInd, setIntegral_indicator measurableSet_Ioi]
    have hInter : Set.Ioc (t - κ ^ 2) t ∩ Set.Ioi u = Set.Ioc (max u (t - κ ^ 2)) t := by
      ext r; simp [and_comm]
    rw [hInter, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc, max_comm]
  have hK_meas : Measurable K := by
    have hEq : K = fun u => (1 / κ ^ 2) * max 0 (t - max u (t - κ ^ 2)) -
        (if u < t then (1 : ℝ) else 0) := by funext u; dsimp [K]; rw [hK_eval u]
    rw [hEq]
    exact (measurable_const.mul (measurable_const.max (measurable_const.sub
      (measurable_id.max measurable_const)))).sub
      (measurable_const.ite measurableSet_Iio measurable_const)
  have hK_bound : ∀ u : ℝ, |K u| ≤ if t - κ ^ 2 < u ∧ u < t then 1 else 0 := by
    intro u
    dsimp [K]; rw [hK_eval u]
    by_cases hlt : u < t
    · by_cases hgt : t - κ ^ 2 < u
      · rw [ite_eq_left hlt, ite_eq_left ⟨hgt, hlt⟩, max_eq_left hgt.le, max_eq_right (by linarith)]
        have h1 : 0 ≤ (1 / κ ^ 2) * (t - u) := by positivity
        have h2 : (1 / κ ^ 2) * (t - u) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one (sq_pos_of_pos hκ)]; linarith
        rw [abs_le]; constructor <;> linarith
      · push Not at hgt
        rw [ite_eq_left hlt, ite_eq_right (fun h => not_lt.mpr hgt h.1), max_eq_right hgt,
          show t - (t - κ ^ 2) = κ ^ 2 by ring, max_eq_right (sq_nonneg κ),
          one_div_mul_cancel (sq_pos_of_pos hκ).ne', sub_self, abs_zero]
    · push Not at hlt
      have hmax1 : max u (t - κ ^ 2) = u := max_eq_left (by nlinarith)
      rw [ite_eq_right (not_lt.mpr hlt), ite_eq_right (fun h => not_lt.mpr hlt h.2),
        hmax1, max_eq_left (by linarith), mul_zero, sub_zero, abs_zero]
  have hK_int : IntegrableOn K (Set.Ico 0 1) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).mono' hK_meas.aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact le_trans (hK_bound u) (by split_ifs <;> norm_num))
  have hK2_int : IntegrableOn (fun u => (K u) ^ 2) (Set.Ico 0 1) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).mono'
      (hK_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h := le_trans (hK_bound u) (by split_ifs <;> norm_num : (if t - κ ^ 2 < u ∧ u < t then (1 : ℝ) else 0) ≤ 1)
        nlinarith [abs_nonneg (K u)])
  have hK2_le : (∫ u in Set.Ico (0 : ℝ) 1, (K u) ^ 2) ≤ κ ^ 2 := by
    calc (∫ u in Set.Ico (0 : ℝ) 1, (K u) ^ 2)
        ≤ ∫ u in Set.Ico (0 : ℝ) 1, (Set.Ioo (t - κ ^ 2) t).indicator (fun _ => (1 : ℝ)) u := by
          refine setIntegral_mono_on hK2_int
            ((integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator measurableSet_Ioo)
            measurableSet_Ico fun u _ => ?_
          rw [← sq_abs]
          have h := hK_bound u
          by_cases hu : t - κ ^ 2 < u ∧ u < t
          · rw [ite_eq_left hu] at h; rw [Set.indicator_of_mem (show u ∈ Set.Ioo (t - κ ^ 2) t from hu)]; nlinarith [abs_nonneg (K u)]
          · rw [ite_eq_right hu] at h; rw [Set.indicator_of_notMem (show u ∉ Set.Ioo (t - κ ^ 2) t from hu)]
            have h0 : |K u| = 0 := le_antisymm h (abs_nonneg _)
            rw [h0]; norm_num
      _ = ∫ _ in Set.Ico (0 : ℝ) 1 ∩ Set.Ioo (t - κ ^ 2) t, (1 : ℝ) :=
          setIntegral_indicator measurableSet_Ioo
      _ ≤ ∫ _ in Set.Ioo (t - κ ^ 2) t, (1 : ℝ) :=
          setIntegral_mono_set (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            (Eventually.of_forall fun _ => zero_le_one) Set.inter_subset_right.eventuallyLE
      _ = κ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
            show t - (t - κ ^ 2) = κ ^ 2 by ring, ENNReal.toReal_ofReal (sq_nonneg κ)]
  have hCoeff : ∀ m : ℕ, haarCoeff K m = mollSchauder κ m t - schauder m t := by
    intro m
    rw [mollSchauder_eq_haarCoeff hκ m t, ← integral_haar_mul_lt m t]
    unfold haarCoeff
    have hInt1 : IntegrableOn
        (fun u => ((1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, (if u < r then (1 : ℝ) else 0)) * haar m u)
        (Set.Ico 0 1) := by
      refine Integrable.mono (haar_integrableOn m) ?_ ?_
      · have hEq : (fun u => ((1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, (if u < r then (1 : ℝ) else 0)) * haar m u) =
            fun u => ((1 / κ ^ 2) * max 0 (t - max u (t - κ ^ 2))) * haar m u := by
          funext u; rw [hK_eval u]
        rw [hEq]
        exact ((measurable_const.mul (measurable_const.max (measurable_const.sub
          (measurable_id.max measurable_const)))).mul (haar_measurable m)).aestronglyMeasurable
      · refine Eventually.of_forall fun u => ?_
        rw [hK_eval u, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hle1 : (1 / κ ^ 2) * max 0 (t - max u (t - κ ^ 2)) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one (sq_pos_of_pos hκ)]
          exact max_le (sq_nonneg κ) (by linarith [le_max_right u (t - κ ^ 2)])
        exact mul_le_of_le_one_left (norm_nonneg _) hle1
    have hInt2 : IntegrableOn (fun u => (if u < t then (1 : ℝ) else 0) * haar m u) (Set.Ico 0 1) :=
      Integrable.mono (haar_integrableOn m)
        ((measurable_const.ite measurableSet_Iio measurable_const).mul (haar_measurable m)).aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [norm_mul]; split_ifs <;> simp)
    have hSub : (fun u => K u * haar m u) =
        fun u => ((1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, (if u < r then (1 : ℝ) else 0)) * haar m u -
          (if u < t then (1 : ℝ) else 0) * haar m u := by funext u; dsimp [K]; ring
    rw [hSub, integral_sub hInt1 hInt2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ico fun u _ => mul_comm _ _
  have hBess := haar_bessel hK_int hK2_int
  simp_rw [hCoeff] at hBess
  have hLim : ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun N => ∑ m ∈ Finset.range N, (mollSchauder κ m t - schauder m t) * ω m)
        atTop (nhds (mollifiedBM κ ω t - bmPath ω t)) := by
    filter_upwards [stdGaussianSeqMeasure_goodLevyOmega_ae] with ω hω
    have hT := (mollifiedBM_tendsto_range hκ hω t).sub (bmPath_tendsto_range hω t)
    refine hT.congr fun N => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  refine ⟨⟨∑' m, (mollSchauder κ m t - schauder m t) ^ 2, tsum_nonneg (fun _ => sq_nonneg _)⟩,
    le_trans hBess.2 hK2_le,
    gaussianSeries_hasLaw hBess.1
      ((mollifiedBM_measurable_at hκ t).sub (bmPath_measurable_at t)).aemeasurable hLim⟩

/-- `(mollifiedBM κ t - bmPath t) - (mollifiedBM κ s - bmPath s)` is centered Gaussian with variance at most `4 |t - s|`. -/
theorem mollifiedBM_diff_inc_hasLaw {κ : ℝ} (hκ : 0 < κ)
    {s t : ℝ} (_hs : s ∈ Set.Icc (0 : ℝ) 1) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v : NNReal, (v : ℝ) ≤ 4 * |t - s| ∧
      ProbabilityTheory.HasLaw
        (fun ω => (mollifiedBM κ ω t - bmPath ω t) - (mollifiedBM κ ω s - bmPath ω s))
        (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure := by
  let Kt : ℝ → ℝ := fun u =>
    (1 / κ ^ 2) * (∫ r in (t - κ ^ 2)..t, (if u < r then (1 : ℝ) else 0)) -
    (if u < t then (1 : ℝ) else 0)
  let Ks : ℝ → ℝ := fun u =>
    (1 / κ ^ 2) * (∫ r in (s - κ ^ 2)..s, (if u < r then (1 : ℝ) else 0)) -
    (if u < s then (1 : ℝ) else 0)
  let K : ℝ → ℝ := fun u => Kt u - Ks u
  have hShift : ∀ (x u : ℝ),
      (∫ r in (x - κ ^ 2)..x, (if u < r then (1 : ℝ) else 0)) =
        ∫ v in (0 : ℝ)..(κ ^ 2), (if u < x - v then (1 : ℝ) else 0) := by
    intro x u
    have h1 := intervalIntegral.integral_comp_sub_left (fun r => if u < r then (1 : ℝ) else 0) x
      (a := (0 : ℝ)) (b := κ ^ 2)
    simpa only [sub_zero] using h1.symm
  have hK_eval : ∀ (x u : ℝ),
      (∫ r in (x - κ ^ 2)..x, (if u < r then (1 : ℝ) else 0)) =
        max 0 (x - max u (x - κ ^ 2)) := by
    intro x u
    rw [intervalIntegral.integral_of_le (by nlinarith)]
    have hInd : (fun r : ℝ => if u < r then (1 : ℝ) else 0) =
        (Set.Ioi u).indicator (fun _ => (1 : ℝ)) := by funext r; simp [Set.indicator]
    rw [hInd, setIntegral_indicator measurableSet_Ioi]
    have hInter : Set.Ioc (x - κ ^ 2) x ∩ Set.Ioi u = Set.Ioc (max u (x - κ ^ 2)) x := by
      ext r; simp [and_comm]
    rw [hInter, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc, max_comm]
  have hMeasX : ∀ x : ℝ, Measurable (fun u =>
      (1 / κ ^ 2) * (∫ r in (x - κ ^ 2)..x, (if u < r then (1 : ℝ) else 0)) -
      (if u < x then (1 : ℝ) else 0)) := by
    intro x
    have hEq : (fun u => (1 / κ ^ 2) * (∫ r in (x - κ ^ 2)..x, (if u < r then (1 : ℝ) else 0)) -
        (if u < x then (1 : ℝ) else 0)) =
        fun u => (1 / κ ^ 2) * max 0 (x - max u (x - κ ^ 2)) - (if u < x then (1 : ℝ) else 0) := by
      funext u; rw [hK_eval x u]
    rw [hEq]
    exact (measurable_const.mul (measurable_const.max (measurable_const.sub
      (measurable_id.max measurable_const)))).sub
      (measurable_const.ite measurableSet_Iio measurable_const)
  have hBddX : ∀ x u : ℝ,
      |(1 / κ ^ 2) * (∫ r in (x - κ ^ 2)..x, (if u < r then (1 : ℝ) else 0)) -
        (if u < x then (1 : ℝ) else 0)| ≤ 1 := by
    intro x u; rw [hK_eval x u]
    have h0 : 0 ≤ (1 / κ ^ 2) * max 0 (x - max u (x - κ ^ 2)) := by positivity
    have h1 : (1 / κ ^ 2) * max 0 (x - max u (x - κ ^ 2)) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (sq_pos_of_pos hκ)]
      exact max_le (sq_nonneg κ) (by linarith [le_max_right u (x - κ ^ 2)])
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hK_meas : Measurable K := (hMeasX t).sub (hMeasX s)
  have hK_int : IntegrableOn K (Set.Ico 0 1) :=
    (integrableOn_const (C := (2 : ℝ)) (hs := measure_Ico_lt_top.ne)).mono' hK_meas.aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact le_trans (abs_sub _ _) (by linarith [hBddX t u, hBddX s u]))
  have hK2_int : IntegrableOn (fun u => (K u) ^ 2) (Set.Ico 0 1) :=
    (integrableOn_const (C := (4 : ℝ)) (hs := measure_Ico_lt_top.ne)).mono'
      (hK_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h : |K u| ≤ 2 := le_trans (abs_sub _ _) (by linarith [hBddX t u, hBddX s u])
        nlinarith [abs_nonneg (K u)])
  -- Pointwise Cauchy-Schwarz bound on `(K u)^2`
  have hPtSq : ∀ u : ℝ, (K u) ^ 2 ≤
      (2 / κ ^ 2) * (∫ v in Set.Ioc (0 : ℝ) (κ ^ 2),
        ((if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0)) ^ 2) +
      2 * ((if u < t then (1 : ℝ) else 0) - (if u < s then (1 : ℝ) else 0)) ^ 2 := by
    intro u
    let A : ℝ := (1 / κ ^ 2) * ∫ v in Set.Ioc (0 : ℝ) (κ ^ 2),
      ((if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0))
    let B : ℝ := (if u < t then (1 : ℝ) else 0) - (if u < s then (1 : ℝ) else 0)
    have hK_AB : K u = A - B := by
      dsimp only [K, Kt, Ks, A, B]
      rw [hShift t u, hShift s u, intervalIntegral.integral_of_le (sq_nonneg κ),
        intervalIntegral.integral_of_le (sq_nonneg κ)]
      have hIntG : ∀ x : ℝ, IntegrableOn (fun v => if u < x - v then (1 : ℝ) else 0)
          (Set.Ioc 0 (κ ^ 2)) := fun x =>
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
          (measurable_const.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
            measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun _ => by split_ifs <;> simp)
      rw [integral_sub (hIntG t) (hIntG s)]; ring
    have hSqAB : (K u) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
      rw [hK_AB]; nlinarith [sq_nonneg (A + B)]
    -- Cauchy-Schwarz: `A^2 ≤ (1/κ²) ∫_0^{κ²} g(v)^2 dv` via `0 ≤ ∫ (g(v) - A)^2 dv`
    have hCS : A ^ 2 ≤ (1 / κ ^ 2) * ∫ v in Set.Ioc (0 : ℝ) (κ ^ 2),
        ((if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0)) ^ 2 := by
      let g : ℝ → ℝ := fun v => (if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0)
      have hg_meas : Measurable g :=
        (measurable_const.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
          measurable_const).sub
        (measurable_const.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
          measurable_const)
      have hg_int : IntegrableOn g (Set.Ioc 0 (κ ^ 2)) :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
          hg_meas.aestronglyMeasurable (Eventually.of_forall fun v => by
            dsimp [g]; split_ifs <;> norm_num)
      have hg2_int : IntegrableOn (fun v => (g v) ^ 2) (Set.Ioc 0 (κ ^ 2)) :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
          (hg_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun v => by
            dsimp [g]; split_ifs <;> norm_num)
      have hNN : 0 ≤ ∫ v in Set.Ioc (0 : ℝ) (κ ^ 2), (g v - A) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
      have hInt12 : IntegrableOn (fun v => (g v) ^ 2 - (2 * A) * g v) (Set.Ioc 0 (κ ^ 2)) :=
        hg2_int.sub (hg_int.const_mul (2 * A))
      have hExp : (fun v => (g v - A) ^ 2) = fun v => ((g v) ^ 2 - (2 * A) * g v) + A ^ 2 := by
        funext v; ring
      rw [hExp, integral_add hInt12 (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
        integral_sub hg2_int (hg_int.const_mul (2 * A)), integral_const_mul, setIntegral_const,
        smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (sq_nonneg κ)] at hNN
      have hIntG : (∫ v in Set.Ioc (0 : ℝ) (κ ^ 2), g v) = κ ^ 2 * A := by
        dsimp [A, g]; field_simp [(sq_pos_of_pos hκ).ne']
      rw [hIntG] at hNN
      have hle : κ ^ 2 * A ^ 2 ≤ ∫ v in Set.Ioc (0 : ℝ) (κ ^ 2), (g v) ^ 2 := by linarith
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / κ ^ 2)
      rwa [← mul_assoc, one_div_mul_cancel (sq_pos_of_pos hκ).ne', one_mul] at this
    linarith [mul_le_mul_of_nonneg_left hCS (by norm_num : (0 : ℝ) ≤ 2),
      show 2 * ((1 / κ ^ 2) * ∫ v in Set.Ioc (0 : ℝ) (κ ^ 2),
        ((if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0)) ^ 2) =
        (2 / κ ^ 2) * ∫ v in Set.Ioc (0 : ℝ) (κ ^ 2),
        ((if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0)) ^ 2 by ring]
  -- Integrate `hPtSq` over `u ∈ [0, 1)` and swap `u` and `v` via Fubini
  have hProdInt : Integrable
      (Function.uncurry (fun u v : ℝ => ((if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0)) ^ 2))
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) (κ ^ 2)))) := by
    have _ : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (κ ^ 2))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hM : Measurable (fun p : ℝ × ℝ =>
        ((if p.1 < t - p.2 then (1 : ℝ) else 0) - (if p.1 < s - p.2 then (1 : ℝ) else 0)) ^ 2) :=
      ((measurable_const.ite (measurableSet_lt measurable_fst (measurable_const.sub measurable_snd))
        measurable_const).sub
       (measurable_const.ite (measurableSet_lt measurable_fst (measurable_const.sub measurable_snd))
        measurable_const)).pow_const 2
    exact (integrable_const (1 : ℝ)).mono' hM.aestronglyMeasurable
      (Eventually.of_forall fun p => by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; split_ifs <;> norm_num)
  have hIntA : IntegrableOn
      (fun u => ∫ v in Set.Ioc (0 : ℝ) (κ ^ 2),
        ((if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0)) ^ 2)
      (Set.Ico 0 1) := hProdInt.integral_prod_left
  have hIntB : IntegrableOn
      (fun u => ((if u < t then (1 : ℝ) else 0) - (if u < s then (1 : ℝ) else 0)) ^ 2)
      (Set.Ico 0 1) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).mono'
      (((measurable_const.ite measurableSet_Iio measurable_const).sub
        (measurable_const.ite measurableSet_Iio measurable_const)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; split_ifs <;> norm_num)
  have hK2_le : (∫ u in Set.Ico (0 : ℝ) 1, (K u) ^ 2) ≤ 4 * |t - s| := by
    have hIntRHS : IntegrableOn (fun u =>
        (2 / κ ^ 2) * (∫ v in Set.Ioc (0 : ℝ) (κ ^ 2),
          ((if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0)) ^ 2) +
        2 * ((if u < t then (1 : ℝ) else 0) - (if u < s then (1 : ℝ) else 0)) ^ 2) (Set.Ico 0 1) :=
      (hIntA.const_mul (2 / κ ^ 2)).add (hIntB.const_mul 2)
    calc (∫ u in Set.Ico (0 : ℝ) 1, (K u) ^ 2)
        ≤ ∫ u in Set.Ico (0 : ℝ) 1,
            ((2 / κ ^ 2) * (∫ v in Set.Ioc (0 : ℝ) (κ ^ 2),
              ((if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0)) ^ 2) +
             2 * ((if u < t then (1 : ℝ) else 0) - (if u < s then (1 : ℝ) else 0)) ^ 2) :=
          setIntegral_mono_on hK2_int hIntRHS
            measurableSet_Ico fun u _ => hPtSq u
      _ = (2 / κ ^ 2) * (∫ v in Set.Ioc (0 : ℝ) (κ ^ 2), ∫ u in Set.Ico (0 : ℝ) 1,
            ((if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0)) ^ 2) +
          2 * (∫ u in Set.Ico (0 : ℝ) 1,
            ((if u < t then (1 : ℝ) else 0) - (if u < s then (1 : ℝ) else 0)) ^ 2) := by
          rw [integral_add (hIntA.const_mul _) (hIntB.const_mul _),
            integral_const_mul, integral_const_mul, integral_integral_swap hProdInt]
      _ ≤ (2 / κ ^ 2) * (∫ _ in Set.Ioc (0 : ℝ) (κ ^ 2), |t - s|) + 2 * |t - s| := by
          have h1 : (∫ v in Set.Ioc (0 : ℝ) (κ ^ 2), ∫ u in Set.Ico (0 : ℝ) 1,
              ((if u < t - v then (1 : ℝ) else 0) - (if u < s - v then (1 : ℝ) else 0)) ^ 2) ≤
              ∫ _ in Set.Ioc (0 : ℝ) (κ ^ 2), |t - s| := by
            refine setIntegral_mono_on hProdInt.integral_prod_right
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun v _ => ?_
            simpa only [sub_sub_sub_cancel_right] using integral_lt_indicator_sub_sq_le (t - v) (s - v)
          have h2 := integral_lt_indicator_sub_sq_le t s
          linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / κ ^ 2)]
      _ = 4 * |t - s| := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal (sq_nonneg κ)]
          field_simp [(sq_pos_of_pos hκ).ne']; ring
  have hCoeff : ∀ m : ℕ, haarCoeff K m =
      (mollSchauder κ m t - schauder m t) - (mollSchauder κ m s - schauder m s) := by
    intro m
    have hEach : ∀ x : ℝ,
        (∫ u in Set.Ico (0 : ℝ) 1,
          ((1 / κ ^ 2) * (∫ r in (x - κ ^ 2)..x, (if u < r then (1 : ℝ) else 0)) -
           (if u < x then (1 : ℝ) else 0)) * haar m u) =
        mollSchauder κ m x - schauder m x := by
      intro x
      rw [mollSchauder_eq_haarCoeff hκ m x, ← integral_haar_mul_lt m x]
      unfold haarCoeff
      have hInt1 : IntegrableOn
          (fun u => ((1 / κ ^ 2) * ∫ r in (x - κ ^ 2)..x, (if u < r then (1 : ℝ) else 0)) * haar m u)
          (Set.Ico 0 1) := by
        refine Integrable.mono (haar_integrableOn m) ?_ ?_
        · have hEq : (fun u => ((1 / κ ^ 2) * ∫ r in (x - κ ^ 2)..x, (if u < r then (1 : ℝ) else 0)) * haar m u) =
              fun u => ((1 / κ ^ 2) * max 0 (x - max u (x - κ ^ 2))) * haar m u := by
            funext u; rw [hK_eval x u]
          rw [hEq]
          exact ((measurable_const.mul (measurable_const.max (measurable_const.sub
            (measurable_id.max measurable_const)))).mul (haar_measurable m)).aestronglyMeasurable
        · refine Eventually.of_forall fun u => ?_
          rw [hK_eval x u, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hle1 : (1 / κ ^ 2) * max 0 (x - max u (x - κ ^ 2)) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (sq_pos_of_pos hκ)]
            exact max_le (sq_nonneg κ) (by linarith [le_max_right u (x - κ ^ 2)])
          exact mul_le_of_le_one_left (norm_nonneg _) hle1
      have hInt2 : IntegrableOn (fun u => (if u < x then (1 : ℝ) else 0) * haar m u) (Set.Ico 0 1) :=
        Integrable.mono (haar_integrableOn m)
          ((measurable_const.ite measurableSet_Iio measurable_const).mul (haar_measurable m)).aestronglyMeasurable
          (Eventually.of_forall fun u => by rw [norm_mul]; split_ifs <;> simp)
      have hSub : ∀ u, ((1 / κ ^ 2) * (∫ r in (x - κ ^ 2)..x, (if u < r then (1 : ℝ) else 0)) -
          (if u < x then (1 : ℝ) else 0)) * haar m u =
          ((1 / κ ^ 2) * ∫ r in (x - κ ^ 2)..x, (if u < r then (1 : ℝ) else 0)) * haar m u -
          (if u < x then (1 : ℝ) else 0) * haar m u := fun u => by ring
      simp_rw [hSub]
      rw [integral_sub hInt1 hInt2]
      congr 1; refine setIntegral_congr_fun measurableSet_Ico fun u _ => mul_comm _ _
    unfold haarCoeff
    have hIntX : ∀ x : ℝ, IntegrableOn
        (fun u => ((1 / κ ^ 2) * (∫ r in (x - κ ^ 2)..x, (if u < r then (1 : ℝ) else 0)) -
          (if u < x then (1 : ℝ) else 0)) * haar m u) (Set.Ico 0 1) := fun x =>
      Integrable.mono (haar_integrableOn m) ((hMeasX x).mul (haar_measurable m)).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hBddX x u))
    have hSub : (fun u => K u * haar m u) = fun u => Kt u * haar m u - Ks u * haar m u := by
      funext u; dsimp [K]; ring
    rw [hSub, integral_sub (hIntX t) (hIntX s), hEach t, hEach s]
  have hBess := haar_bessel hK_int hK2_int
  simp_rw [hCoeff] at hBess
  have hLim : ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun N => ∑ m ∈ Finset.range N,
        ((mollSchauder κ m t - schauder m t) - (mollSchauder κ m s - schauder m s)) * ω m)
        atTop (nhds ((mollifiedBM κ ω t - bmPath ω t) - (mollifiedBM κ ω s - bmPath ω s))) := by
    filter_upwards [stdGaussianSeqMeasure_goodLevyOmega_ae] with ω hω
    have hT := ((mollifiedBM_tendsto_range hκ hω t).sub (bmPath_tendsto_range hω t)).sub
      ((mollifiedBM_tendsto_range hκ hω s).sub (bmPath_tendsto_range hω s))
    refine hT.congr fun N => ?_
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  refine ⟨⟨∑' m, ((mollSchauder κ m t - schauder m t) - (mollSchauder κ m s - schauder m s)) ^ 2,
      tsum_nonneg (fun _ => sq_nonneg _)⟩,
    le_trans hBess.2 hK2_le,
    gaussianSeries_hasLaw hBess.1
      (((mollifiedBM_measurable_at hκ t).sub (bmPath_measurable_at t)).sub
        ((mollifiedBM_measurable_at hκ s).sub (bmPath_measurable_at s))).aemeasurable hLim⟩

/-- `mollifiedBM κ ω b - mollifiedBM κ ω a` is centered Gaussian with variance at most `((b - a) / κ)²`, for `0 ≤ a ≤ b ≤ 1`. -/
theorem mollifiedBM_inc_hasLaw {κ : ℝ} (hκ : 0 < κ) {a b : ℝ} (_ha : 0 ≤ a) (hab : a ≤ b) (_hb : b ≤ 1) :
    ∃ v : NNReal, (v : ℝ) ≤ ((b - a) / κ) ^ 2 ∧
      ProbabilityTheory.HasLaw (fun ω => mollifiedBM κ ω b - mollifiedBM κ ω a)
        (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure := by
  -- Use `∫_{b-κ²}^b f - ∫_{a-κ²}^a f = ∫_a^b (f(r) - f(r - κ²)) dr`
  have hAdj : ∀ (f : ℝ → ℝ), Continuous f →
      (∫ r in (b - κ ^ 2)..b, f r) - (∫ r in (a - κ ^ 2)..a, f r) =
        ∫ r in a..b, (f r - f (r - κ ^ 2)) := by
    intro f hf
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (a - κ ^ 2) (b - κ ^ 2))
      (hf.intervalIntegrable (μ := volume) (b - κ ^ 2) b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (a - κ ^ 2) a)
      (hf.intervalIntegrable (μ := volume) a b)
    have hShift := intervalIntegral.integral_comp_sub_right f (κ ^ 2) (a := a) (b := b)
    have hSubInt : IntervalIntegrable (fun r => f (r - κ ^ 2)) volume a b :=
      (hf.comp (continuous_id.sub continuous_const)).intervalIntegrable (μ := volume) a b
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable (μ := volume) a b) hSubInt, hShift]
    linarith
  let K : ℝ → ℝ := fun u =>
    (1 / κ ^ 2) * ∫ r in Set.Ioc a b,
      ((if u < r then (1 : ℝ) else 0) - (if u < r - κ ^ 2 then (1 : ℝ) else 0))
  have hK_eval : ∀ u : ℝ,
      (∫ r in Set.Ioc a b, ((if u < r then (1 : ℝ) else 0) - (if u < r - κ ^ 2 then (1 : ℝ) else 0))) =
        max 0 (min b (u + κ ^ 2) - max a u) := by
    intro u
    have hInd : (fun r : ℝ => (if u < r then (1 : ℝ) else 0) - (if u < r - κ ^ 2 then (1 : ℝ) else 0)) =
        (Set.Ioc u (u + κ ^ 2)).indicator (fun _ => (1 : ℝ)) := by
      funext r
      by_cases h1 : u < r <;> by_cases h2 : r ≤ u + κ ^ 2
      · have h3 : ¬ (u < r - κ ^ 2) := by linarith
        simp [h1, h2, h3, Set.indicator]
      · have h3 : u < r - κ ^ 2 := by linarith
        simp [h1, h2, h3, Set.indicator]
      · have h3 : ¬ (u < r - κ ^ 2) := by nlinarith
        simp [h1, h2, h3, Set.indicator]
      · have h3 : ¬ (u < r - κ ^ 2) := by nlinarith
        simp [h1, h2, h3, Set.indicator]
    rw [hInd, setIntegral_indicator measurableSet_Ioc]
    have hInter : Set.Ioc a b ∩ Set.Ioc u (u + κ ^ 2) = Set.Ioc (max a u) (min b (u + κ ^ 2)) := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, max_lt_iff, le_min_iff]; tauto
    rw [hInter, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc, max_comm]
  have hK_meas : Measurable K := by
    have hEq : K = fun u => (1 / κ ^ 2) * max 0 (min b (u + κ ^ 2) - max a u) := by
      funext u; dsimp [K]; rw [hK_eval u]
    rw [hEq]
    exact measurable_const.mul (measurable_const.max
      ((measurable_const.min (measurable_id.add measurable_const)).sub
        (measurable_const.max measurable_id)))
  have hK_le_bound : ∀ u : ℝ, 0 ≤ K u ∧ K u ≤ (b - a) / κ ^ 2 := by
    intro u; dsimp [K]; rw [hK_eval u]
    refine ⟨by positivity, ?_⟩
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (max_le (by linarith) (by linarith [min_le_left b (u + κ ^ 2), le_max_left a u]))
      (sq_nonneg κ)
  have hK_int : IntegrableOn K (Set.Ico 0 1) :=
    (integrableOn_const (C := (b - a) / κ ^ 2) (hs := measure_Ico_lt_top.ne)).mono'
      hK_meas.aestronglyMeasurable (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hK_le_bound u).1]; exact (hK_le_bound u).2)
  have hK2_int : IntegrableOn (fun u => (K u) ^ 2) (Set.Ico 0 1) :=
    (integrableOn_const (C := ((b - a) / κ ^ 2) ^ 2) (hs := measure_Ico_lt_top.ne)).mono'
      (hK_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hK_le_bound u).1 (hK_le_bound u).2 2)
  have hProdInt : Integrable
      (Function.uncurry (fun u r : ℝ => ((if u < r then (1 : ℝ) else 0) - (if u < r - κ ^ 2 then (1 : ℝ) else 0))))
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc a b))) := by
    have _ : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hM : Measurable (fun p : ℝ × ℝ =>
        (if p.1 < p.2 then (1 : ℝ) else 0) - (if p.1 < p.2 - κ ^ 2 then (1 : ℝ) else 0)) :=
      (measurable_const.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const).sub
      (measurable_const.ite (measurableSet_lt measurable_fst (measurable_snd.sub measurable_const))
        measurable_const)
    exact (integrable_const (1 : ℝ)).mono' hM.aestronglyMeasurable
      (Eventually.of_forall fun p => by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
  have hK2_le : (∫ u in Set.Ico (0 : ℝ) 1, (K u) ^ 2) ≤ ((b - a) / κ) ^ 2 := by
    calc (∫ u in Set.Ico (0 : ℝ) 1, (K u) ^ 2)
        ≤ ∫ u in Set.Ico (0 : ℝ) 1, ((b - a) / κ ^ 2) * K u :=
          setIntegral_mono_on hK2_int (hK_int.const_mul _) measurableSet_Ico fun u _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hK_le_bound u).2 (hK_le_bound u).1
      _ = ((b - a) / κ ^ 4) * ∫ r in Set.Ioc a b, ∫ u in Set.Ico (0 : ℝ) 1,
            ((if u < r then (1 : ℝ) else 0) - (if u < r - κ ^ 2 then (1 : ℝ) else 0)) := by
          rw [integral_const_mul]
          dsimp only [K]
          rw [integral_const_mul, integral_integral_swap hProdInt, ← mul_assoc]
          congr 1; field_simp [(sq_pos_of_pos hκ).ne']
      _ ≤ ((b - a) / κ ^ 4) * ∫ _ in Set.Ioc a b, κ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine setIntegral_mono_on hProdInt.integral_prod_right
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun r _ => ?_
          have hEqSq : ∀ u, ((if u < r then (1 : ℝ) else 0) - (if u < r - κ ^ 2 then (1 : ℝ) else 0)) =
              ((if u < r then (1 : ℝ) else 0) - (if u < r - κ ^ 2 then (1 : ℝ) else 0)) ^ 2 := by
            intro u
            by_cases h1 : u < r - κ ^ 2
            · have h2 : u < r := by nlinarith
              simp [h1, h2]
            · split_ifs <;> norm_num
          rw [setIntegral_congr_fun measurableSet_Ico (fun u _ => hEqSq u)]
          have hLe := integral_lt_indicator_sub_sq_le r (r - κ ^ 2)
          simpa only [sub_sub_cancel, abs_of_nonneg (sq_nonneg κ)] using hLe
      _ = ((b - a) / κ) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
          field_simp [hκ.ne']
  have hCoeff : ∀ m : ℕ, haarCoeff K m = mollSchauder κ m b - mollSchauder κ m a := by
    intro m
    unfold mollSchauder
    rw [← mul_sub, hAdj (schauder m) (schauder_continuous m),
      intervalIntegral.integral_of_le hab]
    have hProdM : Integrable
        (Function.uncurry (fun u r : ℝ =>
          ((if u < r then (1 : ℝ) else 0) - (if u < r - κ ^ 2 then (1 : ℝ) else 0)) *
          haar m u))
        ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc a b))) := by
      have _ : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
      have _ : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have hM : Measurable (fun p : ℝ × ℝ =>
          ((if p.1 < p.2 then (1 : ℝ) else 0) - (if p.1 < p.2 - κ ^ 2 then (1 : ℝ) else 0)) *
          haar m p.1) :=
        ((measurable_const.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const).sub
         (measurable_const.ite (measurableSet_lt measurable_fst (measurable_snd.sub measurable_const))
          measurable_const)).mul ((haar_measurable m).comp measurable_fst)
      obtain ⟨C, _, hC⟩ := haar_norm_le m
      exact (integrable_const C).mono' hM.aestronglyMeasurable
        (Eventually.of_forall fun p => by
          dsimp only [Function.uncurry]
          rw [norm_mul]
          have h1 : ‖(if p.1 < p.2 then (1 : ℝ) else 0) - (if p.1 < p.2 - κ ^ 2 then (1 : ℝ) else 0)‖ ≤ 1 := by
            rw [Real.norm_eq_abs]; split_ifs <;> norm_num
          exact le_trans (mul_le_of_le_one_left (norm_nonneg _) h1) (hC p.1))
    have hFub := integral_integral_swap hProdM
    unfold haarCoeff
    dsimp only [K]
    have hL : (∫ u in Set.Ico (0 : ℝ) 1,
        ((1 / κ ^ 2) * ∫ r in Set.Ioc a b,
          ((if u < r then (1 : ℝ) else 0) - (if u < r - κ ^ 2 then (1 : ℝ) else 0))) * haar m u) =
        (1 / κ ^ 2) * ∫ u in Set.Ico (0 : ℝ) 1, ∫ r in Set.Ioc a b,
          ((if u < r then (1 : ℝ) else 0) - (if u < r - κ ^ 2 then (1 : ℝ) else 0)) * haar m u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
      rw [integral_mul_const]; ring
    rw [hL, hFub]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    rw [← integral_haar_mul_lt m r, ← integral_haar_mul_lt m (r - κ ^ 2)]
    have hIntLT : ∀ t : ℝ, IntegrableOn (fun u => haar m u * (if u < t then (1 : ℝ) else 0)) (Set.Ico 0 1) := by
      intro t
      refine Integrable.mono (haar_integrableOn m)
        ((haar_measurable m).mul (measurable_const.ite measurableSet_Iio measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [norm_mul]; split_ifs <;> simp)
    rw [← integral_sub (hIntLT r) (hIntLT (r - κ ^ 2))]
    refine setIntegral_congr_fun measurableSet_Ico fun u _ => by ring
  have hBess := haar_bessel hK_int hK2_int
  simp_rw [hCoeff] at hBess
  have hLim : ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun N => ∑ m ∈ Finset.range N, (mollSchauder κ m b - mollSchauder κ m a) * ω m)
        atTop (nhds (mollifiedBM κ ω b - mollifiedBM κ ω a)) := by
    filter_upwards [stdGaussianSeqMeasure_goodLevyOmega_ae] with ω hω
    have hT := (mollifiedBM_tendsto_range hκ hω b).sub (mollifiedBM_tendsto_range hκ hω a)
    refine hT.congr fun N => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  refine ⟨⟨∑' m, (mollSchauder κ m b - mollSchauder κ m a) ^ 2, tsum_nonneg (fun _ => sq_nonneg _)⟩,
    le_trans hBess.2 hK2_le,
    gaussianSeries_hasLaw hBess.1
      ((mollifiedBM_measurable_at hκ b).sub (mollifiedBM_measurable_at hκ a)).aemeasurable hLim⟩

/-! ### The two paths in `HermitePath4` -/

/-- The path in `HermitePath4` whose ground temperature mode (`j = 0`, `c = tempCoord`) is `bmPath`. All other modes are `0`. -/
noncomputable def bmHermitePath (ω : ℕ → ℝ) : HermitePath4 :=
  fun t j c => if j = 0 ∧ c = tempCoord then bmPath ω t else 0

/-- The path in `HermitePath4` whose ground temperature mode is `mollifiedBM κ`. All other modes are `0`. -/
noncomputable def mollBMHermitePath (κ : ℝ) (ω : ℕ → ℝ) : HermitePath4 :=
  fun t j c => if j = 0 ∧ c = tempCoord then mollifiedBM κ ω t else 0

lemma bmHermitePath_measurable : Measurable bmHermitePath := by
  refine measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun c => ?_
  unfold bmHermitePath
  split_ifs
  · exact bmPath_measurable_at t
  · exact measurable_const

lemma mollBMHermitePath_measurable {κ : ℝ} (hκ : 0 < κ) : Measurable (mollBMHermitePath κ) := by
  refine measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun c => ?_
  unfold mollBMHermitePath
  split_ifs
  · exact mollifiedBM_measurable_at hκ t
  · exact measurable_const

lemma continuousOnH10_single_mode_real {T : ℝ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 T)) :
    ContinuousOnH10 T (fun t j c => if j = 0 ∧ c = tempCoord then f t else 0) := by
  refine ⟨fun t _ => ?_, fun t ht ε hε => ?_⟩
  · refine summable_of_ne_finset_zero (s := {(0 : Fin 3 → ℕ)}) fun j hj => ?_
    have hj0 : j ≠ 0 := Finset.notMem_singleton.mp hj
    simp [hj0]
  · obtain ⟨δ, hδ, hCont⟩ := Metric.continuousOn_iff.mp hf t ht ε hε
    refine ⟨δ, hδ, fun s hs hst => ?_⟩
    have hDist : hermiteDistNeg10
        (fun j c => if j = 0 ∧ c = tempCoord then f s else 0)
        (fun j c => if j = 0 ∧ c = tempCoord then f t else 0) = |f s - f t| := by
      unfold hermiteDistNeg10 hermiteNormNeg10Sq
      rw [tsum_eq_single (0 : Fin 3 → ℕ)]
      · simp only [hermiteWeight10, Pi.zero_apply, add_zero, Nat.cast_zero, one_pow,
          inv_one, one_mul]
        rw [Finset.sum_eq_single tempCoord]
        · simp [Real.sqrt_sq_eq_abs]
        · intro c _ hc; simp [hc]
        · intro h; exact (h (Finset.mem_univ tempCoord)).elim
      · intro j hj; simp [hj]
    rw [hDist]
    simpa [Real.dist_eq] using hCont s hs (by simpa [Real.dist_eq] using hst)

lemma bmHermitePath_continuousOnH10 (ω : ℕ → ℝ) : ContinuousOnH10 1 (bmHermitePath ω) :=
  continuousOnH10_single_mode_real (bmPath ω) (bmPath_continuous ω).continuousOn

lemma mollBMHermitePath_continuousOnH10 (κ : ℝ) (ω : ℕ → ℝ) :
    ContinuousOnH10 1 (mollBMHermitePath κ ω) :=
  continuousOnH10_single_mode_real (mollifiedBM κ ω) (mollifiedBM_continuous κ ω).continuousOn

/-- `maxAbsInc 1 ℓ` of `bmPath` is integrable on `stdGaussianSeqMeasure` for `0 < ℓ ≤ 1`. -/
lemma bmPath_maxAbsInc_integrable {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    Integrable (fun ω => maxAbsInc 1 ℓ (fun t => bmHermitePath ω t 0 tempCoord))
      stdGaussianSeqMeasure := by
  unfold maxAbsInc
  split_ifs with h
  · set m₀ : ℕ := Nat.floor (1 / ℓ)
    have hm₀ : 0 < m₀ := Nat.floor_pos.mpr ((one_le_div hℓ).mpr hℓ1)
    have hne : (Finset.univ : Finset (Fin m₀)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm₀)
    have hBound := finite_gaussian_max_upper_bound_proof stdGaussianSeqMeasure
      (Finset.univ : Finset (Fin m₀)) hne (Real.sqrt ℓ) (Real.sqrt_pos.mpr hℓ)
      (fun _ => ⟨ℓ, hℓ.le⟩) (fun _ _ => by change ℓ ≤ (Real.sqrt ℓ) ^ 2; rw [Real.sq_sqrt hℓ.le])
      (fun (k : Fin m₀) (ω : ℕ → ℝ) =>
        bmPath ω ((((k : ℕ) : ℝ) + 1) * ℓ) - bmPath ω (((k : ℕ) : ℝ) * ℓ))
      (fun k _ => by
        have hk1 : (((k : ℕ) : ℝ) + 1) * ℓ ≤ 1 := by
          have hk : (k : ℕ) + 1 ≤ m₀ := k.2
          have h1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / ℓ :=
            le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
          push_cast at h1
          exact (le_div_iff₀ hℓ).mp h1
        have hLaw := bmPath_increment_hasLaw
          (s := ((k : ℕ) : ℝ) * ℓ) (t := (((k : ℕ) : ℝ) + 1) * ℓ)
          ⟨by positivity, by nlinarith⟩ ⟨by positivity, hk1⟩
        have hAbs : |(((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ| = ℓ := by
          rw [show (((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ = ℓ by ring, abs_of_pos hℓ]
        convert hLaw using 1; congr 1; exact Subtype.ext hAbs.symm)
    refine hBound.1.congr (Eventually.of_forall fun ω => ?_)
    have hEq : (Finset.univ : Finset (Fin m₀)).sup' hne
        (fun k => |bmPath ω ((((k : ℕ) : ℝ) + 1) * ℓ) - bmPath ω (((k : ℕ) : ℝ) * ℓ)|) =
        (Finset.range m₀).sup' (Finset.nonempty_range_iff.mpr hm₀.ne')
        (fun k => |bmHermitePath ω (((k : ℝ) + 1) * ℓ) 0 tempCoord -
          bmHermitePath ω ((k : ℝ) * ℓ) 0 tempCoord|) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne _ fun k _ => ?_
        have hmem : (k : ℕ) ∈ Finset.range m₀ := Finset.mem_range.mpr k.2
        have hle := Finset.le_sup' (f := fun j : ℕ =>
          |bmHermitePath ω (((j : ℝ) + 1) * ℓ) 0 tempCoord -
            bmHermitePath ω ((j : ℝ) * ℓ) 0 tempCoord|) hmem
        simpa only [bmHermitePath, and_self, ↓reduceIte] using hle
      · refine Finset.sup'_le _ _ fun k hk => ?_
        have hklt : k < m₀ := Finset.mem_range.mp hk
        have hle := Finset.le_sup' (f := fun j : Fin m₀ =>
          |bmPath ω ((((j : ℕ) : ℝ) + 1) * ℓ) - bmPath ω (((j : ℕ) : ℝ) * ℓ)|)
          (Finset.mem_univ ⟨k, hklt⟩)
        simpa only [bmHermitePath, and_self, ↓reduceIte] using hle
    exact hEq
  · exact integrable_const 0

/-- `maxAbsInc 1 ℓ` of `mollifiedBM κ` is integrable on `stdGaussianSeqMeasure` for `0 < ℓ ≤ 1`. -/
lemma mollBM_maxAbsInc_integrable {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    Integrable (fun ω => maxAbsInc 1 ℓ (fun t => mollBMHermitePath κ ω t 0 tempCoord))
      stdGaussianSeqMeasure := by
  unfold maxAbsInc
  split_ifs with h
  · set m₀ : ℕ := Nat.floor (1 / ℓ)
    have hm₀ : 0 < m₀ := Nat.floor_pos.mpr ((one_le_div hℓ).mpr hℓ1)
    have hne : (Finset.univ : Finset (Fin m₀)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm₀)
    have hEach : ∀ k : Fin m₀, ∃ v : NNReal, (v : ℝ) ≤ (ℓ / κ) ^ 2 ∧
        ProbabilityTheory.HasLaw
          (fun ω => mollifiedBM κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) - mollifiedBM κ ω (((k : ℕ) : ℝ) * ℓ))
          (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure := by
      intro k
      have hk1 : (((k : ℕ) : ℝ) + 1) * ℓ ≤ 1 := by
        have hk : (k : ℕ) + 1 ≤ m₀ := k.2
        have h1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / ℓ :=
          le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
        push_cast at h1; exact (le_div_iff₀ hℓ).mp h1
      have hL := mollifiedBM_inc_hasLaw hκ (a := ((k : ℕ) : ℝ) * ℓ)
        (b := (((k : ℕ) : ℝ) + 1) * ℓ) (by positivity) (by nlinarith) hk1
      simpa only [show (((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ = ℓ by ring] using hL
    choose v hv hLaw using hEach
    have hBound := finite_gaussian_max_upper_bound_proof stdGaussianSeqMeasure
      (Finset.univ : Finset (Fin m₀)) hne (ℓ / κ) (div_pos hℓ hκ)
      v (fun k _ => hv k)
      (fun (k : Fin m₀) (ω : ℕ → ℝ) =>
        mollifiedBM κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) - mollifiedBM κ ω (((k : ℕ) : ℝ) * ℓ))
      (fun k _ => hLaw k)
    refine hBound.1.congr (Eventually.of_forall fun ω => ?_)
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne _ fun k _ => ?_
      have hmem : (k : ℕ) ∈ Finset.range m₀ := Finset.mem_range.mpr k.2
      have hle := Finset.le_sup' (f := fun j : ℕ =>
        |mollBMHermitePath κ ω (((j : ℝ) + 1) * ℓ) 0 tempCoord -
          mollBMHermitePath κ ω ((j : ℝ) * ℓ) 0 tempCoord|) hmem
      simpa only [mollBMHermitePath, and_self, ↓reduceIte] using hle
    · refine Finset.sup'_le _ _ fun k hk => ?_
      have hklt : k < m₀ := Finset.mem_range.mp hk
      have hle := Finset.le_sup' (f := fun j : Fin m₀ =>
        |mollifiedBM κ ω ((((j : ℕ) : ℝ) + 1) * ℓ) - mollifiedBM κ ω (((j : ℕ) : ℝ) * ℓ)|)
        (Finset.mem_univ ⟨k, hklt⟩)
      simpa only [mollBMHermitePath, and_self, ↓reduceIte] using hle
  · exact integrable_const 0

/-- Section 6.5, an example for the hypotheses of `flu_main_coupling_rate_from_literal_gaussian_paths_proof`, with `T = 1`. It is
a model and not the law in Theorem 6.1. On `(ℕ → ℝ, N(0, 1)^ℕ)` there is a path `X_fl` whose ground temperature mode is zero
for `t ≤ 0` and has the increments of a Brownian motion on `[0, 1]`. The path `X_kin κ` has as its ground temperature mode
the average of that of `X_fl` over `[t - κ², t]`. For `0 < κ ≤ 1/2` the paths have the continuity, the Gaussian bounds and
the short-time decomposition that the theorem asks for. For small `κ` the pair is an `IsPathCoupling` with error at most
`C_T κ √(log(1/κ))`, and every `IsPathCoupling` of the same laws has error at least `c_T κ √(log(1/κ))`. -/
theorem literal_gaussian_path_coupling_realization_exists_proof :
    let T : ℝ := 1
    let κ₁ : ℝ := (2 : ℝ)⁻¹
    let C_chain : ℝ := 2
    let flPathLaw : Measure HermitePath4 := stdGaussianSeqMeasure.map bmHermitePath
    let kinPathLaw : ℝ → Measure HermitePath4 := fun κ => stdGaussianSeqMeasure.map (mollBMHermitePath κ)
    let fluidMax : ℝ → ℝ := fun ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂flPathLaw
    let kinMax : ℝ → ℝ → ℝ := fun κ ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂(kinPathLaw κ)
    (∀ ω, ∀ t ≤ (0 : ℝ), bmHermitePath ω t 0 tempCoord = 0) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ProbabilityTheory.HasLaw
        (fun ω => bmHermitePath ω t 0 tempCoord - bmHermitePath ω s 0 tempCoord)
        (ProbabilityTheory.gaussianReal 0 ⟨|t - s|, abs_nonneg _⟩) stdGaussianSeqMeasure) ∧
    (∀ (m : ℕ) (a b : Fin m → ℝ),
      (∀ i : Fin m, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) →
      (∀ i j : Fin m, i < j → b i ≤ a j) →
      ProbabilityTheory.iIndepFun
        (fun (i : Fin m) (ω : ℕ → ℝ) =>
          bmHermitePath ω (b i) 0 tempCoord - bmHermitePath ω (a i) 0 tempCoord)
        stdGaussianSeqMeasure) ∧
    (∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
      (∀ ω t, mollBMHermitePath κ ω t 0 tempCoord =
        (1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, bmHermitePath ω r 0 tempCoord) ∧
      Measurable (mollBMHermitePath κ) ∧
      Measurable bmHermitePath ∧
      (∀ ω, ContinuousOnH10 T (mollBMHermitePath κ ω)) ∧
      (∀ ω, ContinuousOnH10 T (bmHermitePath ω)) ∧
      (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc 0 T,
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5 * κ) ^ 2 ∧
          ProbabilityTheory.HasLaw (fun ω => mollBMHermitePath κ ω t j c - bmHermitePath ω t j c)
            (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure) ∧
      (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5) ^ 2 * |t - s| ∧
          ProbabilityTheory.HasLaw
            (fun ω => (mollBMHermitePath κ ω t j c - bmHermitePath ω t j c) -
              (mollBMHermitePath κ ω s j c - bmHermitePath ω s j c))
            (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure) ∧
      (∀ (ℓ : ℝ) (hℓ : 0 < ℓ), ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
        ∃ (B R : Fin (Nat.floor (T / ℓ)) → (ℕ → ℝ) → ℝ),
          (∀ ω : ℕ → ℝ, ∀ k : Fin (Nat.floor (T / ℓ)),
            bmHermitePath ω (((k : ℕ) : ℝ) * ℓ + ℓ) 0 tempCoord -
              bmHermitePath ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord = B k ω + R k ω) ∧
          ProbabilityTheory.iIndepFun B stdGaussianSeqMeasure ∧
          (∀ k : Fin (Nat.floor (T / ℓ)),
            ProbabilityTheory.HasLaw (B k)
              (ProbabilityTheory.gaussianReal 0 ⟨ℓ, hℓ.le⟩) stdGaussianSeqMeasure) ∧
          (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ ℓ ^ 2 ∧
            ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure) ∧
          (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (ℓ / κ) ^ 2 ∧
            ProbabilityTheory.HasLaw
              (fun ω => mollBMHermitePath κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) 0 tempCoord -
                mollBMHermitePath κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord)
              (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure))) ∧
    (∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        let supCost₀ : (ℕ → ℝ) → ℝ := fun ω =>
          sSup ((fun t => hermiteDistNeg10 (mollBMHermitePath κ ω t) (bmHermitePath ω t)) '' Set.Icc 0 T)
        IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax
          (ℕ → ℝ) stdGaussianSeqMeasure (mollBMHermitePath κ) bmHermitePath supCost₀ ∧
        (Integrable (fun ω => (supCost₀ ω) ^ 2) stdGaussianSeqMeasure ∧
         Real.sqrt (∫ ω, (supCost₀ ω) ^ 2 ∂stdGaussianSeqMeasure) ≤
           C_T * κ * Real.sqrt (Real.log (1 / κ))) ∧
        (∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (Y_kin Y_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax Ω μ Y_kin Y_fl E_sup →
          let supCost : Ω → ℝ := fun ω =>
            sSup ((fun t => hermiteDistNeg10 (Y_kin ω t) (Y_fl ω t)) '' Set.Icc 0 T)
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤
            Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂μ))) := by
  have hDiffMargin : ∀ κ : ℝ, 0 < κ → κ ≤ min (2 : ℝ)⁻¹ (2 : ℝ)⁻¹ →
      ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (2 * N5 * κ) ^ 2 ∧
          ProbabilityTheory.HasLaw (fun ω => mollBMHermitePath κ ω t j c - bmHermitePath ω t j c)
            (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure := by
    intro κ hκ _ j c t ht N5
    by_cases hjc : j = 0 ∧ c = tempCoord
    · obtain ⟨hj, hc⟩ := hjc
      subst hj hc
      have hN5 : N5 = 1 := by dsimp [N5]; simp
      obtain ⟨v, hv, hLaw⟩ := mollifiedBM_diff_margin_hasLaw hκ ht
      refine ⟨v, ?_, ?_⟩
      · rw [hN5]; nlinarith [sq_nonneg κ]
      · simpa [mollBMHermitePath, bmHermitePath] using hLaw
    · refine ⟨0, by positivity, ?_⟩
      have hFun : (fun ω => mollBMHermitePath κ ω t j c - bmHermitePath ω t j c) = fun _ => 0 := by
        funext ω; unfold mollBMHermitePath bmHermitePath; rw [ite_eq_right hjc, ite_eq_right hjc, sub_self]
      rw [hFun, ProbabilityTheory.gaussianReal_zero_var]
      exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  have hDiffInc : ∀ κ : ℝ, 0 < κ → κ ≤ min (2 : ℝ)⁻¹ (2 : ℝ)⁻¹ →
      ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (2 * N5) ^ 2 * |t - s| ∧
          ProbabilityTheory.HasLaw
            (fun ω => (mollBMHermitePath κ ω t j c - bmHermitePath ω t j c) -
              (mollBMHermitePath κ ω s j c - bmHermitePath ω s j c))
            (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure := by
    intro κ hκ _ j c s hs t ht N5
    by_cases hjc : j = 0 ∧ c = tempCoord
    · obtain ⟨hj, hc⟩ := hjc
      subst hj hc
      have hN5 : N5 = 1 := by dsimp [N5]; simp
      obtain ⟨v, hv, hLaw⟩ := mollifiedBM_diff_inc_hasLaw hκ hs ht
      refine ⟨v, ?_, ?_⟩
      · rw [hN5]; norm_num at hv ⊢; exact hv
      · simpa [mollBMHermitePath, bmHermitePath] using hLaw
    · refine ⟨0, by positivity, ?_⟩
      have hFun : (fun ω => (mollBMHermitePath κ ω t j c - bmHermitePath ω t j c) -
          (mollBMHermitePath κ ω s j c - bmHermitePath ω s j c)) = fun _ => 0 := by
        funext ω; unfold mollBMHermitePath bmHermitePath; rw [ite_eq_right hjc, ite_eq_right hjc, ite_eq_right hjc, ite_eq_right hjc]; ring
      rw [hFun, ProbabilityTheory.gaussianReal_zero_var]
      exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  have hShortTime : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ (2 : ℝ)⁻¹ → (hℓ : 0 < ℓ) → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ 1 →
      ∃ (B R : Fin (Nat.floor (1 / ℓ)) → (ℕ → ℝ) → ℝ),
        (∀ ω : ℕ → ℝ, ∀ k : Fin (Nat.floor (1 / ℓ)),
          bmHermitePath ω (((k : ℕ) : ℝ) * ℓ + ℓ) 0 tempCoord -
            bmHermitePath ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord = B k ω + R k ω) ∧
        ProbabilityTheory.iIndepFun B stdGaussianSeqMeasure ∧
        (∀ k : Fin (Nat.floor (1 / ℓ)),
          ProbabilityTheory.HasLaw (B k)
            (ProbabilityTheory.gaussianReal 0 ⟨1 ^ 2 * ℓ, mul_nonneg (sq_nonneg _) hℓ.le⟩)
            stdGaussianSeqMeasure) ∧
        (∀ k : Fin (Nat.floor (1 / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (1 * ℓ) ^ 2 ∧
          ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure) ∧
        (∀ k : Fin (Nat.floor (1 / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (1 * (ℓ / κ)) ^ 2 ∧
          ProbabilityTheory.HasLaw
            (fun ω => mollBMHermitePath κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) 0 tempCoord -
              mollBMHermitePath κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord)
            (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure) := by
    intro κ ℓ hκ _ hℓ _ _
    set m₀ : ℕ := Nat.floor (1 / ℓ)
    refine ⟨fun k ω => bmPath ω ((((k : ℕ) : ℝ) + 1) * ℓ) - bmPath ω (((k : ℕ) : ℝ) * ℓ),
      fun _ _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro ω k; unfold bmHermitePath; simp only [and_self, ↓reduceIte, add_zero]; ring_nf
    · refine bmPath_disjoint_increments_iIndepFun
        (fun k : Fin m₀ => ((k : ℕ) : ℝ) * ℓ) (fun k : Fin m₀ => (((k : ℕ) : ℝ) + 1) * ℓ)
        (fun k => ?_) (fun i j hij => ?_)
      · have hk1 : (((k : ℕ) : ℝ) + 1) * ℓ ≤ 1 := by
          have hk : (k : ℕ) + 1 ≤ m₀ := k.2
          have h1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / ℓ :=
            le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
          push_cast at h1; exact (le_div_iff₀ hℓ).mp h1
        exact ⟨by positivity, by nlinarith, hk1⟩
      · have hij' : (i : ℕ) + 1 ≤ (j : ℕ) := hij
        have hijr : (((i : ℕ) : ℝ) + 1) ≤ (j : ℕ) := by exact_mod_cast hij'
        nlinarith
    · intro k
      have hk1 : (((k : ℕ) : ℝ) + 1) * ℓ ≤ 1 := by
        have hk : (k : ℕ) + 1 ≤ m₀ := k.2
        have h1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / ℓ :=
          le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
        push_cast at h1; exact (le_div_iff₀ hℓ).mp h1
      have hLaw := bmPath_increment_hasLaw
        (s := ((k : ℕ) : ℝ) * ℓ) (t := (((k : ℕ) : ℝ) + 1) * ℓ)
        ⟨by positivity, by nlinarith⟩ ⟨by positivity, hk1⟩
      have hAbs : |(((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ| = 1 ^ 2 * ℓ := by
        rw [show (((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ = ℓ by ring, abs_of_pos hℓ]; ring
      convert hLaw using 1; congr 1; exact Subtype.ext hAbs.symm
    · intro k
      refine ⟨0, by positivity, ?_⟩
      rw [ProbabilityTheory.gaussianReal_zero_var]
      exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
    · intro k
      have hk1 : (((k : ℕ) : ℝ) + 1) * ℓ ≤ 1 := by
        have hk : (k : ℕ) + 1 ≤ m₀ := k.2
        have h1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / ℓ :=
          le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
        push_cast at h1; exact (le_div_iff₀ hℓ).mp h1
      obtain ⟨v, hv, hLaw⟩ := mollifiedBM_inc_hasLaw hκ
        (a := ((k : ℕ) : ℝ) * ℓ) (b := (((k : ℕ) : ℝ) + 1) * ℓ)
        (by positivity) (by nlinarith) hk1
      refine ⟨v, ?_, ?_⟩
      · simpa only [show (((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ = ℓ by ring, one_mul] using hv
      · simpa [mollBMHermitePath] using hLaw
  have hMeasMax : ∀ ℓ : ℝ, Measurable (fun p : HermitePath4 => maxAbsInc 1 ℓ (fun t => p t 0 tempCoord)) := by
    intro ℓ; unfold maxAbsInc
    split_ifs with h
    · have hcoord : ∀ t : ℝ, Measurable (fun p : HermitePath4 => p t 0 tempCoord) := fun t =>
        (measurable_pi_apply tempCoord).comp
          ((measurable_pi_apply (0 : Fin 3 → ℕ)).comp (measurable_pi_apply t))
      have hterm : ∀ k : ℕ, Measurable (fun p : HermitePath4 =>
          |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|) := fun k =>
        continuous_abs.measurable.comp ((hcoord (((k : ℝ) + 1) * ℓ)).sub (hcoord ((k : ℝ) * ℓ)))
      have hsup : ∀ (s : Finset ℕ) (hs : s.Nonempty),
          Measurable (fun p : HermitePath4 =>
            s.sup' hs (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a =>
          have h1 : (fun p : HermitePath4 => ({a} : Finset ℕ).sup' (Finset.singleton_nonempty a)
              (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) =
              fun p => |p (((a : ℝ) + 1) * ℓ) 0 tempCoord - p ((a : ℝ) * ℓ) 0 tempCoord| := by
            funext p; simp
          rw [h1]; exact hterm a
        | cons a s ha hs ih =>
          have hEq : (fun p : HermitePath4 =>
              (Finset.cons a s ha).sup' (Finset.cons_nonempty ha)
                (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) =
              fun p => max |p (((a : ℝ) + 1) * ℓ) 0 tempCoord - p ((a : ℝ) * ℓ) 0 tempCoord|
                (s.sup' hs (fun k => |p (((k : ℝ) + 1) * ℓ) 0 tempCoord - p ((k : ℝ) * ℓ) 0 tempCoord|)) := by
            funext p; exact Finset.sup'_cons hs _
          rw [hEq]; exact (hterm a).max ih
      exact hsup _ _
    · exact measurable_const
  refine ⟨fun ω t ht => by simpa [bmHermitePath] using bmPath_eq_zero_of_le_zero ω ht,
    fun s hs t ht => by simpa [bmHermitePath] using bmPath_increment_hasLaw hs ht,
    fun m a b hSub hDisj => by simpa [bmHermitePath] using bmPath_disjoint_increments_iIndepFun a b hSub hDisj,
    fun κ hκ hκle => ⟨fun ω t => by simp [mollBMHermitePath, bmHermitePath, mollifiedBM],
      mollBMHermitePath_measurable hκ, bmHermitePath_measurable,
      mollBMHermitePath_continuousOnH10 κ, bmHermitePath_continuousOnH10,
      hDiffMargin κ hκ (le_min hκle hκle), hDiffInc κ hκ (le_min hκle hκle),
      fun ℓ hℓ hℓk h4ℓ => by
        obtain ⟨B, R, hDec, hInd, hBlaw, hRlaw, hKlaw⟩ := hShortTime κ ℓ hκ hκle hℓ hℓk h4ℓ
        refine ⟨B, R, hDec, hInd, ?_, ?_, ?_⟩
        · intro k; convert hBlaw k using 1; congr 1; exact Subtype.ext (by simp)
        · intro k; obtain ⟨v, hv, hL⟩ := hRlaw k; exact ⟨v, by simpa only [one_mul] using hv, hL⟩
        · intro k; obtain ⟨v, hv, hL⟩ := hKlaw k; exact ⟨v, by simpa only [one_mul] using hv, hL⟩⟩,
    ?_⟩
  obtain ⟨c_T, C_T, κ_star, hcT, hCT, hκs, hκs_le, hMain⟩ :=
    flu_main_coupling_rate_from_literal_gaussian_paths_proof
      zero_lt_one (by norm_num) (by norm_num) zero_lt_one zero_lt_one zero_lt_one
      (stdGaussianSeqMeasure.map bmHermitePath)
      (fun κ => stdGaussianSeqMeasure.map (mollBMHermitePath κ))
      (fun _ => ℕ → ℝ) (fun _ => inferInstance) (fun _ => stdGaussianSeqMeasure)
      (fun _ _ _ => inferInstance)
      mollBMHermitePath (fun _ => bmHermitePath)
      (fun κ hκ _ => mollBMHermitePath_measurable hκ)
      (fun _ _ _ => bmHermitePath_measurable)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun κ _ _ => mollBMHermitePath_continuousOnH10 κ)
      (fun _ _ _ => bmHermitePath_continuousOnH10)
      hDiffMargin hDiffInc hShortTime
  refine ⟨c_T, C_T, κ_star, hcT, hCT, hκs, hκs_le, fun κ hκ hκle => ?_⟩
  obtain ⟨⟨hSupSqInt, hSupUp⟩, hLow⟩ := hMain κ hκ hκle
  set supCost₀ : (ℕ → ℝ) → ℝ := exactH10Sup 1 (mollBMHermitePath κ) bmHermitePath
  have hSupNN : ∀ ω, 0 ≤ supCost₀ ω := fun ω => by
    have hBdd : BddAbove ((fun t => hermiteDistNeg10 (mollBMHermitePath κ ω t) (bmHermitePath ω t)) '' Set.Icc 0 1) :=
      (isCompact_Icc.image_of_continuousOn
        (continuousOnH10_sub_and_dist (mollBMHermitePath_continuousOnH10 κ ω)
          (bmHermitePath_continuousOnH10 ω)).2).bddAbove
    exact le_trans (Real.sqrt_nonneg _) (le_csSup hBdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hSupAEM : AEStronglyMeasurable supCost₀ stdGaussianSeqMeasure := by
    have hEq : supCost₀ = fun ω => Real.sqrt ((supCost₀ ω) ^ 2) := by
      funext ω; exact (Real.sqrt_sq (hSupNN ω)).symm
    rw [hEq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hSupSqInt.aestronglyMeasurable
  have hSupInt : Integrable supCost₀ stdGaussianSeqMeasure :=
    ((integrable_const (1 : ℝ)).add hSupSqInt).mono hSupAEM
      (Eventually.of_forall fun ω => by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (hSupNN ω)]
        rw [abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (supCost₀ ω - 1)])
  have hCoup : IsPathCoupling 1 κ (stdGaussianSeqMeasure.map bmHermitePath)
      (fun κ' => stdGaussianSeqMeasure.map (mollBMHermitePath κ'))
      (fun ℓ => ∫ p, maxAbsInc 1 ℓ (fun t => p t 0 tempCoord) ∂(stdGaussianSeqMeasure.map bmHermitePath))
      (fun κ' ℓ => ∫ p, maxAbsInc 1 ℓ (fun t => p t 0 tempCoord) ∂(stdGaussianSeqMeasure.map (mollBMHermitePath κ')))
      (ℕ → ℝ) stdGaussianSeqMeasure (mollBMHermitePath κ) bmHermitePath supCost₀ :=
    { isProb := inferInstance
      eSupNonneg := hSupNN
      eSupSqIntegrable := hSupSqInt
      eSupIntegrable := hSupInt
      diffSummable := fun ω t ht0 ht1 =>
        (continuousOnH10_sub_and_dist (mollBMHermitePath_continuousOnH10 κ ω)
          (bmHermitePath_continuousOnH10 ω)).1.1 t ⟨ht0, ht1⟩
      eSupBoundsFinset := fun ω t ht0 ht1 S => by
        have hDiffS := (continuousOnH10_sub_and_dist (mollBMHermitePath_continuousOnH10 κ ω)
          (bmHermitePath_continuousOnH10 ω)).1.1 t ⟨ht0, ht1⟩
        have hBdd : BddAbove ((fun s => hermiteDistNeg10 (mollBMHermitePath κ ω s) (bmHermitePath ω s)) '' Set.Icc 0 1) :=
          (isCompact_Icc.image_of_continuousOn
            (continuousOnH10_sub_and_dist (mollBMHermitePath_continuousOnH10 κ ω)
              (bmHermitePath_continuousOnH10 ω)).2).bddAbove
        have hLeDist : Real.sqrt (∑ j ∈ S, hermiteWeight10 j *
            ∑ c : Fin 4, (mollBMHermitePath κ ω t j c - bmHermitePath ω t j c) ^ 2) ≤
            hermiteDistNeg10 (mollBMHermitePath κ ω t) (bmHermitePath ω t) := by
          unfold hermiteDistNeg10 hermiteNormNeg10Sq
          exact Real.sqrt_le_sqrt (hDiffS.sum_le_tsum S fun j _ =>
            mul_nonneg (by unfold hermiteWeight10; positivity)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        exact le_trans hLeDist (le_csSup hBdd ⟨t, ⟨ht0, ht1⟩, rfl⟩)
      eSupBoundsNorm := fun ω t ht0 ht1 => by
        have hBdd : BddAbove ((fun s => hermiteDistNeg10 (mollBMHermitePath κ ω s) (bmHermitePath ω s)) '' Set.Icc 0 1) :=
          (isCompact_Icc.image_of_continuousOn
            (continuousOnH10_sub_and_dist (mollBMHermitePath_continuousOnH10 κ ω)
              (bmHermitePath_continuousOnH10 ω)).2).bddAbove
        exact le_csSup hBdd ⟨t, ⟨ht0, ht1⟩, rfl⟩
      flIncIntegrable := fun ℓ hℓ hℓ1 => bmPath_maxAbsInc_integrable hℓ hℓ1
      kinIncIntegrable := fun ℓ hℓ hℓ1 => mollBM_maxAbsInc_integrable hκ hℓ hℓ1
      flMarginalMatch := fun ℓ _ _ =>
        (integral_map bmHermitePath_measurable.aemeasurable (hMeasMax ℓ).aestronglyMeasurable).symm
      kinMarginalMatch := fun ℓ _ _ =>
        (integral_map (mollBMHermitePath_measurable hκ).aemeasurable (hMeasMax ℓ).aestronglyMeasurable).symm
      kinMeas := mollBMHermitePath_measurable hκ
      flMeas := bmHermitePath_measurable
      kinLawEq := rfl
      flLawEq := rfl
      kinContH10 := mollBMHermitePath_continuousOnH10 κ
      flContH10 := bmHermitePath_continuousOnH10
      eSupBoundsSup := fun _ => le_rfl }
  exact ⟨hCoup, ⟨hSupSqInt, hSupUp⟩, hLow⟩

end HardSphereFluctuations.Proofs
