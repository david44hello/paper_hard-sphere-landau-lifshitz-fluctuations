-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology Real

/-! ### A smooth function `b` with compact support and a given gradient at `0` -/

section SmoothPotential
open scoped ContDiff

/-- A smooth function with compact support on `ℝ³`. It is `1` on `closedBall 0 1` and has its support in `closedBall 0 2`. -/
noncomputable def stdBump3 : ContDiffBump (0 : Vec3) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

/-- The initial temperature `b(x) = stdBump3(x) * (g · x)` of Section 7. It equals `g · x` near `0`. -/
noncomputable def smoothCompactPotential (g : Vec3) (x : Vec3) : ℝ :=
  stdBump3 x * dot3 g x

private def dot3CLM (g : Vec3) : Vec3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

private lemma dot3CLM_apply (g x : Vec3) : dot3CLM g x = dot3 g x := by
  simp [dot3CLM, dot3, Fin.sum_univ_three]

/-- For every `g` the function `b(x) = stdBump3(x) * (g · x)` is smooth with compact support, and so is its gradient
`gradScalar3D b`. At the origin `∇b(0) = g`. -/
theorem smoothCompactPotential_properties (g : Vec3) :
    ContDiff ℝ ∞ (smoothCompactPotential g) ∧
    ContDiff ℝ ∞ (gradScalar3D (smoothCompactPotential g)) ∧
    HasCompactSupport (smoothCompactPotential g) ∧
    HasCompactSupport (gradScalar3D (smoothCompactPotential g)) ∧
    gradScalar3D (smoothCompactPotential g) 0 = g := by
  have hContDiff_b : ContDiff ℝ ∞ (smoothCompactPotential g) := by
    have hEq : smoothCompactPotential g = fun x => stdBump3 x * dot3CLM g x := by
      funext x; rw [smoothCompactPotential, dot3CLM_apply]
    rw [hEq]
    exact stdBump3.contDiff.mul (dot3CLM g).contDiff
  have hContDiff_grad : ContDiff ℝ ∞ (gradScalar3D (smoothCompactPotential g)) := by
    rw [contDiff_pi]
    intro i
    have hfd : ContDiff ℝ ∞ (fderiv ℝ (smoothCompactPotential g)) :=
      hContDiff_b.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp hfd
  have hSupp_b : HasCompactSupport (smoothCompactPotential g) := by
    refine HasCompactSupport.of_support_subset_isCompact stdBump3.hasCompactSupport ?_
    intro x hx
    refine subset_tsupport _ ?_
    intro hzero
    apply hx
    simp [smoothCompactPotential, hzero]
  have hSupp_grad : HasCompactSupport (gradScalar3D (smoothCompactPotential g)) := by
    refine HasCompactSupport.of_support_subset_isCompact hSupp_b ?_
    intro x hx
    by_contra hnot
    have hEv : smoothCompactPotential g =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen (tsupport (smoothCompactPotential g))ᶜ := isClosed_tsupport _ |>.isOpen_compl
      filter_upwards [hopen.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ (smoothCompactPotential g) x = 0 := by
      have hEv' : smoothCompactPotential g =ᶠ[𝓝 x] fun _ : Vec3 => (0 : ℝ) := hEv
      rw [hEv'.fderiv_eq, fderiv_const_apply 0]
    apply hx
    funext i
    simp [gradScalar3D, hfd]
  have hGradZero : gradScalar3D (smoothCompactPotential g) 0 = g := by
    have hEv : smoothCompactPotential g =ᶠ[𝓝 (0 : Vec3)] dot3CLM g := by
      filter_upwards [Metric.ball_mem_nhds (0 : Vec3) zero_lt_one] with x hx
      have hmem : x ∈ Metric.closedBall (0 : Vec3) stdBump3.rIn :=
        Metric.ball_subset_closedBall hx
      rw [smoothCompactPotential, stdBump3.one_of_mem_closedBall hmem, one_mul, dot3CLM_apply]
    have hfd : fderiv ℝ (smoothCompactPotential g) 0 = dot3CLM g := by
      rw [hEv.fderiv_eq, (dot3CLM g).fderiv]
    funext i
    simp only [gradScalar3D, hfd, dot3CLM_apply, dot3]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact ⟨hContDiff_b, hContDiff_grad, hSupp_b, hSupp_grad, hGradZero⟩

end SmoothPotential

/-! ### `L²` norms of the heat kernel, the scaling limit, and decay for integral zero -/

private lemma normSq3_eq_sum_sq (x : Vec3) : normSq3 x = ∑ i : Fin 3, (x i) ^ 2 := by
  simp only [normSq3, dot3]; refine Finset.sum_congr rfl fun i _ => by ring

private lemma normSq3_nonneg' (x : Vec3) : 0 ≤ normSq3 x := by
  rw [normSq3_eq_sum_sq]; exact Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma continuous_normSq3 : Continuous normSq3 := by
  have h : normSq3 = fun x : Vec3 => x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
    funext x; simp [normSq3, dot3, Fin.sum_univ_three]
  rw [h]; fun_prop

private lemma integral3D_exp_neg_c_normSq3 {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Vec3 => Real.exp (-(c * normSq3 x))) volume ∧
    (∫ x : Vec3, Real.exp (-(c * normSq3 x))) = (Real.pi / c) ^ ((3 : ℝ) / 2) := by
  have hEq : (fun x : Vec3 => Real.exp (-(c * normSq3 x))) =
      fun x : Vec3 => ∏ i : Fin 3, Real.exp (-(c * (x i) ^ 2)) := by
    funext x
    rw [normSq3_eq_sum_sq, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have h1D_int : Integrable (fun u : ℝ => Real.exp (-(c * u ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hc
  have h1D_val : (∫ u : ℝ, Real.exp (-(c * u ^ 2))) = Real.sqrt (Real.pi / c) := by
    simpa [neg_mul] using integral_gaussian c
  rw [hEq]
  refine ⟨Integrable.fintype_prod (f := fun (_ : Fin 3) (u : ℝ) => Real.exp (-(c * u ^ 2)))
    (fun _ => h1D_int), ?_⟩
  have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
  rw [hVol, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : Fin 3) (u : ℝ) => Real.exp (-(c * u ^ 2)))]
  simp only [h1D_val, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.pi / c) ^ _) 3,
    ← Real.rpow_mul (by positivity)]
  congr 1; norm_num

/-- Inner product of two heat kernels, one of them shifted:
`∫_{ℝ³} p_a(x - h) p_a(x) dx = (8π a)^{-3/2} exp(-|h|² / (8a))`. -/
lemma heatKernel3D_inner_shift {a : ℝ} (ha : 0 < a) (h : Vec3) :
    Integrable (fun x : Vec3 => heatKernel3D a (x - h) * heatKernel3D a x) volume ∧
    (∫ x : Vec3, heatKernel3D a (x - h) * heatKernel3D a x) =
      (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * Real.exp (-(normSq3 h) / (8 * a)) := by
  have hIdent : ∀ x : Vec3,
      normSq3 (x - h) + normSq3 x = 2 * normSq3 (x - (1 / 2 : ℝ) • h) + normSq3 h / 2 := by
    intro x
    simp only [normSq3, dot3, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hFactor : ∀ x : Vec3,
      heatKernel3D a (x - h) * heatKernel3D a x =
      ((4 * Real.pi * a) ^ (-(3 : ℝ)) * Real.exp (-(normSq3 h) / (8 * a))) *
        Real.exp (-((1 / (2 * a)) * normSq3 (x - (1 / 2 : ℝ) • h))) := by
    intro x
    unfold heatKernel3D
    have hpow : (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) =
        (4 * Real.pi * a) ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    have hexp : Real.exp (-(normSq3 (x - h)) / (4 * a)) * Real.exp (-(normSq3 x) / (4 * a)) =
        Real.exp (-(normSq3 h) / (8 * a)) *
          Real.exp (-((1 / (2 * a)) * normSq3 (x - (1 / 2 : ℝ) • h))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have h1 := hIdent x
      field_simp [ha.ne']
      linarith
    calc (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * Real.exp (-(normSq3 (x - h)) / (4 * a)) *
          ((4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * Real.exp (-(normSq3 x) / (4 * a)))
        = ((4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * (4 * Real.pi * a) ^ (-((3 : ℝ) / 2))) *
          (Real.exp (-(normSq3 (x - h)) / (4 * a)) * Real.exp (-(normSq3 x) / (4 * a))) := by ring
      _ = ((4 * Real.pi * a) ^ (-(3 : ℝ)) * Real.exp (-(normSq3 h) / (8 * a))) *
            Real.exp (-((1 / (2 * a)) * normSq3 (x - (1 / 2 : ℝ) • h))) := by
          rw [hpow, hexp]; ring
  have hBase := integral3D_exp_neg_c_normSq3 (c := 1 / (2 * a)) (by positivity)
  have hShift_int : Integrable (fun x : Vec3 =>
      Real.exp (-((1 / (2 * a)) * normSq3 (x - (1 / 2 : ℝ) • h)))) volume :=
    hBase.1.comp_sub_right ((1 / 2 : ℝ) • h)
  have hShift_val : (∫ x : Vec3,
      Real.exp (-((1 / (2 * a)) * normSq3 (x - (1 / 2 : ℝ) • h)))) =
      (2 * Real.pi * a) ^ ((3 : ℝ) / 2) := by
    rw [integral_sub_right_eq_self (f := fun x : Vec3 => Real.exp (-((1 / (2 * a)) * normSq3 x))),
      hBase.2]
    congr 1; field_simp [ha.ne']
  have hFunEq : (fun x : Vec3 => heatKernel3D a (x - h) * heatKernel3D a x) =
      fun x => ((4 * Real.pi * a) ^ (-(3 : ℝ)) * Real.exp (-(normSq3 h) / (8 * a))) *
        Real.exp (-((1 / (2 * a)) * normSq3 (x - (1 / 2 : ℝ) • h))) := funext hFactor
  rw [hFunEq]
  refine ⟨hShift_int.const_mul _, ?_⟩
  rw [integral_const_mul, hShift_val]
  have hConst : (4 * Real.pi * a) ^ (-(3 : ℝ)) * (2 * Real.pi * a) ^ ((3 : ℝ) / 2) =
      (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) := by
    have hpos1 : 0 < 4 * Real.pi * a := by positivity
    have hpos2 : 0 < 2 * Real.pi * a := by positivity
    have h1 : (4 * Real.pi * a) ^ (-(3 : ℝ)) = ((4 * Real.pi * a) ^ (2 : ℝ)) ^ (-((3 : ℝ) / 2)) := by
      rw [← Real.rpow_mul hpos1.le]; congr 1; norm_num
    have h2 : (2 * Real.pi * a) ^ ((3 : ℝ) / 2) = ((2 * Real.pi * a)⁻¹) ^ (-((3 : ℝ) / 2)) := by
      rw [Real.inv_rpow hpos2.le, Real.rpow_neg hpos2.le, inv_inv]
    rw [h1, h2, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [Real.rpow_two]
    field_simp [ha.ne', Real.pi_pos.ne']
    ring
  calc ((4 * Real.pi * a) ^ (-(3 : ℝ)) * Real.exp (-(normSq3 h) / (8 * a))) *
        (2 * Real.pi * a) ^ ((3 : ℝ) / 2)
      = ((4 * Real.pi * a) ^ (-(3 : ℝ)) * (2 * Real.pi * a) ^ ((3 : ℝ) / 2)) *
          Real.exp (-(normSq3 h) / (8 * a)) := by ring
    _ = (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * Real.exp (-(normSq3 h) / (8 * a)) := by rw [hConst]

/-- `L²` norm of the heat kernel: `∫ p_a(x)² dx = (8π a)^{-3/2}`. -/
lemma heatKernel3D_L2_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Vec3 => (heatKernel3D a x) ^ 2) volume ∧
    (∫ x : Vec3, (heatKernel3D a x) ^ 2) = (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) := by
  have h := heatKernel3D_inner_shift ha 0
  have h0 : normSq3 (0 : Vec3) = 0 := by simp [normSq3, dot3]
  have heq : (fun x : Vec3 => (heatKernel3D a x) ^ 2) =
      fun x => heatKernel3D a (x - 0) * heatKernel3D a x := by
    funext x; rw [sub_zero, sq]
  rw [heq]
  refine ⟨h.1, ?_⟩
  rw [h.2, h0]; simp

/-- Shift of the heat kernel in `L²`:
`∫ (p_a(x - h) - p_a(x))² dx = 2 (8π a)^{-3/2} (1 - exp(-|h|² / (8a)))`. -/
lemma heatKernel3D_shift_diff_L2_sq {a : ℝ} (ha : 0 < a) (h : Vec3) :
    Integrable (fun x : Vec3 => (heatKernel3D a (x - h) - heatKernel3D a x) ^ 2) volume ∧
    (∫ x : Vec3, (heatKernel3D a (x - h) - heatKernel3D a x) ^ 2) =
      2 * (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * (1 - Real.exp (-(normSq3 h) / (8 * a))) := by
  have hL2 := heatKernel3D_L2_sq ha
  have hShiftL2 : Integrable (fun x : Vec3 => (heatKernel3D a (x - h)) ^ 2) volume :=
    hL2.1.comp_sub_right h
  have hShiftVal : (∫ x : Vec3, (heatKernel3D a (x - h)) ^ 2) = (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) := by
    rw [integral_sub_right_eq_self (f := fun x : Vec3 => (heatKernel3D a x) ^ 2), hL2.2]
  have hIn := heatKernel3D_inner_shift ha h
  have hSumInt : Integrable (fun x : Vec3 => (heatKernel3D a (x - h)) ^ 2 + (heatKernel3D a x) ^ 2) volume :=
    hShiftL2.add hL2.1
  have hExp : (fun x : Vec3 => (heatKernel3D a (x - h) - heatKernel3D a x) ^ 2) =
      fun x => ((heatKernel3D a (x - h)) ^ 2 + (heatKernel3D a x) ^ 2) -
        2 * (heatKernel3D a (x - h) * heatKernel3D a x) := by
    funext x; ring
  rw [hExp]
  refine ⟨hSumInt.sub (hIn.1.const_mul 2), ?_⟩
  rw [integral_sub hSumInt (hIn.1.const_mul 2),
    integral_add hShiftL2 hL2.1, integral_const_mul, hShiftVal, hL2.2, hIn.2]
  ring

private lemma abs_integral_mul_sq_le_weighted
    {α : Type} [MeasurableSpace α] {μ : Measure α}
    (K g : α → ℝ)
    (hKg : Integrable (fun y => K y * g y) μ)
    (hg : Integrable (fun y => |g y|) μ)
    (hK2g : Integrable (fun y => (K y) ^ 2 * |g y|) μ) :
    (∫ y, K y * g y ∂μ) ^ 2 ≤ (∫ y, |g y| ∂μ) * (∫ y, (K y) ^ 2 * |g y| ∂μ) := by
  have h1 : |∫ y, K y * g y ∂μ| ≤ ∫ y, |K y| * |g y| ∂μ := by
    calc |∫ y, K y * g y ∂μ|
        ≤ ∫ y, |K y * g y| ∂μ := abs_integral_le_integral_abs
      _ = ∫ y, |K y| * |g y| ∂μ := by simp_rw [abs_mul]
  have hSq1 : (∫ y, K y * g y ∂μ) ^ 2 ≤ (∫ y, |K y| * |g y| ∂μ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  set A : ℝ := ∫ y, |g y| ∂μ
  set B : ℝ := ∫ y, (K y) ^ 2 * |g y| ∂μ
  set C : ℝ := ∫ y, |K y| * |g y| ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hKg_abs : Integrable (fun y => |K y| * |g y|) μ := by
    simpa [abs_mul] using hKg.norm
  have hQuad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := by
    intro t
    have hnn : 0 ≤ ∫ y, (t + |K y|) ^ 2 * |g y| ∂μ :=
      integral_nonneg fun y => mul_nonneg (sq_nonneg _) (abs_nonneg _)
    have h12 : Integrable (fun y => t ^ 2 * |g y| + (2 * t) * (|K y| * |g y|)) μ :=
      (hg.const_mul (t ^ 2)).add (hKg_abs.const_mul (2 * t))
    have hexp : (fun y => (t + |K y|) ^ 2 * |g y|) =
        fun y => (t ^ 2 * |g y| + (2 * t) * (|K y| * |g y|)) + (K y) ^ 2 * |g y| := by
      funext y; rw [add_sq, sq_abs]; ring
    rw [hexp, integral_add h12 hK2g,
      integral_add (hg.const_mul (t ^ 2)) (hKg_abs.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hCS : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hCne
        have hq := hQuad (-(B + 1) / (2 * C))
        rw [hA0, mul_zero, zero_add] at hq
        have h2 : 2 * (-(B + 1) / (2 * C)) * C = -(B + 1) := by field_simp [hCne]
        linarith
      rw [hC0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hQuad (-C / A)
      have hsimp : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hApos.ne']; ring
      have h1 : C ^ 2 / A ≤ B := by linarith
      have h2 := (div_le_iff₀ hApos).mp h1
      linarith
  exact le_trans hSq1 hCS

private lemma heatKernel3D_continuous {a : ℝ} : Continuous (heatKernel3D a) := by
  unfold heatKernel3D
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_normSq3.neg.div_const _))

private lemma heatKernel3D_nonneg_and_le {a : ℝ} (ha : 0 < a) (u : Vec3) :
    0 ≤ heatKernel3D a u ∧ heatKernel3D a u ≤ (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) := by
  unfold heatKernel3D
  refine ⟨by positivity, ?_⟩
  have hexp : Real.exp (-(normSq3 u) / (4 * a)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hns := normSq3_nonneg' u
    have h4a : 0 ≤ 4 * a := by positivity
    have hdiv := div_nonneg hns h4a
    have hneg : -(normSq3 u) / (4 * a) = -(normSq3 u / (4 * a)) := by ring
    linarith
  have h1 := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)))
  linarith

private lemma heatConv3D_rescaled_eq {a A : ℝ} (hA : 0 < A) (φ : Vec3 → ℝ) (x : Vec3) :
    heatConv3D a (phiRescaled3D A φ) x =
      ∫ z : Vec3, heatKernel3D a (x - (Real.sqrt A)⁻¹ • z) * φ z := by
  unfold heatConv3D phiRescaled3D
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hcomp := Measure.integral_comp_smul (volume : Measure Vec3)
    (fun z : Vec3 => heatKernel3D a (x - (Real.sqrt A)⁻¹ • z) * φ z) (Real.sqrt A)
  simp only [Module.finrank_fin_fun, smul_eq_mul, inv_smul_smul₀ hsA.ne',
    abs_of_pos (inv_pos.mpr (pow_pos hsA 3))] at hcomp
  have hjac : ((Real.sqrt A) ^ 3)⁻¹ = A ^ (-((3 : ℝ) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (A ^ _) 3, ← Real.rpow_mul hA.le,
      ← Real.rpow_neg hA.le]
    congr 1; norm_num
  have hPowMul : A ^ ((3 : ℝ) / 2) * A ^ (-((3 : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add hA, add_neg_cancel, Real.rpow_zero]
  have hFun : (fun y : Vec3 => heatKernel3D a (sub3 x y) * (A ^ ((3 : ℝ) / 2) * φ (smul3 (Real.sqrt A) y))) =
      fun y => A ^ ((3 : ℝ) / 2) * (heatKernel3D a (x - y) * φ (Real.sqrt A • y)) := by
    funext y
    have hs : sub3 x y = x - y := rfl
    have hm : smul3 (Real.sqrt A) y = Real.sqrt A • y := rfl
    rw [hs, hm]; ring
  rw [hFun, integral_const_mul, hcomp, hjac, ← mul_assoc, hPowMul, one_mul]

/-- Corollary 7.2, a bound that is uniform in the scale. For `φ ∈ L¹(ℝ³)`, `a > 0` and `A > 0`,
`‖p_a * φ_A‖_{L²(ℝ³)} ≤ (8π a)^{-3/4} ‖φ‖_{L¹(ℝ³)}`. For `a = D r` this is of order `r^{-3/4}`. -/
theorem heat_kernel_rescaled_L2_bound_proof
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    Integrable (fun x : Vec3 => (heatConv3D a (phiRescaled3D A φ) x) ^ 2) volume ∧
    Real.sqrt (∫ x : Vec3, (heatConv3D a (phiRescaled3D A φ) x) ^ 2) ≤
      (8 * Real.pi * a) ^ (-((3 : ℝ) / 4)) * ∫ z : Vec3, |φ z| := by
  have hL2 := heatKernel3D_L2_sq ha
  let s : ℝ := (Real.sqrt A)⁻¹
  let F : Vec3 × Vec3 → ℝ := fun p => (heatKernel3D a (p.1 - s • p.2)) ^ 2 * |φ p.2|
  have hSubCont : Continuous (fun p : Vec3 × Vec3 => p.1 - s • p.2) :=
    continuous_fst.sub (continuous_snd.const_smul s)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    ((heatKernel3D_continuous.comp hSubCont).pow 2).aestronglyMeasurable.mul
      (hφ.norm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hF_prod : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨ae_of_all _ fun z => (hL2.1.comp_sub_right (s • z)).mul_const |φ z|, ?_⟩
    have hEq : (fun z : Vec3 => ∫ x : Vec3, ‖F (x, z)‖) =
        fun z : Vec3 => (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * |φ z| := by
      funext z
      have h1 : (fun x : Vec3 => ‖F (x, z)‖) =
          fun x : Vec3 => (heatKernel3D a (x - s • z)) ^ 2 * |φ z| := by
        funext x
        exact abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      rw [h1, integral_mul_const,
        integral_sub_right_eq_self (f := fun x : Vec3 => (heatKernel3D a x) ^ 2), hL2.2]
    rw [hEq]
    exact hφ.norm.const_mul _
  have hIntX_F : Integrable (fun x : Vec3 => ∫ z : Vec3, F (x, z)) volume :=
    hF_prod.integral_prod_left
  have hIntX_F_val : (∫ x : Vec3, ∫ z : Vec3, F (x, z)) =
      (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * ∫ z : Vec3, |φ z| := by
    rw [integral_integral_swap hF_prod]
    have hEq : (fun z : Vec3 => ∫ x : Vec3, F (x, z)) =
        fun z : Vec3 => (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * |φ z| := by
      funext z; dsimp [F]
      rw [integral_mul_const,
        integral_sub_right_eq_self (f := fun x : Vec3 => (heatKernel3D a x) ^ 2), hL2.2]
    rw [hEq, integral_const_mul]
  have hPtBound : ∀ x : Vec3, (heatConv3D a (phiRescaled3D A φ) x) ^ 2 ≤
      (∫ z : Vec3, |φ z|) * ∫ z : Vec3, F (x, z) := by
    intro x
    rw [heatConv3D_rescaled_eq hA φ x]
    have hContZ : Continuous (fun z : Vec3 => heatKernel3D a (x - s • z)) :=
      heatKernel3D_continuous.comp (continuous_const.sub (continuous_id.const_smul s))
    have hKg : Integrable (fun z : Vec3 => heatKernel3D a (x - s • z) * φ z) volume := by
      refine Integrable.mono' (hφ.norm.const_mul ((4 * Real.pi * a) ^ (-((3 : ℝ) / 2))))
        (hContZ.aestronglyMeasurable.mul hφ.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3D_nonneg_and_le ha _).1]
      exact mul_le_mul_of_nonneg_right (heatKernel3D_nonneg_and_le ha _).2 (abs_nonneg _)
    have hK2g : Integrable (fun z : Vec3 => F (x, z)) volume := by
      refine Integrable.mono' (hφ.norm.const_mul (((4 * Real.pi * a) ^ (-((3 : ℝ) / 2))) ^ 2))
        ((hContZ.pow 2).aestronglyMeasurable.mul hφ.norm.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      have hb := heatKernel3D_nonneg_and_le ha (x - s • z)
      calc ‖F (x, z)‖ = (heatKernel3D a (x - s • z)) ^ 2 * |φ z| :=
            abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
        _ ≤ ((4 * Real.pi * a) ^ (-((3 : ℝ) / 2))) ^ 2 * |φ z| :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2 2) (abs_nonneg _)
    exact abs_integral_mul_sq_le_weighted (fun z => heatKernel3D a (x - s • z)) φ hKg hφ.norm hK2g
  have hConv_meas : AEStronglyMeasurable (fun x : Vec3 => heatConv3D a (phiRescaled3D A φ) x) volume := by
    have hG_meas : AEStronglyMeasurable
        (fun p : Vec3 × Vec3 => heatKernel3D a (p.1 - s • p.2) * φ p.2) (volume.prod volume) :=
      (heatKernel3D_continuous.comp hSubCont).aestronglyMeasurable.mul
        (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hEq : (fun x : Vec3 => heatConv3D a (phiRescaled3D A φ) x) =
        fun x => ∫ z : Vec3, heatKernel3D a (x - s • z) * φ z := funext (heatConv3D_rescaled_eq hA φ)
    rw [hEq]
    exact hG_meas.integral_prod_right'
  have hConvSq_int : Integrable (fun x : Vec3 => (heatConv3D a (phiRescaled3D A φ) x) ^ 2) volume := by
    refine Integrable.mono' (hIntX_F.const_mul (∫ z : Vec3, |φ z|))
      (hConv_meas.pow 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hPtBound x
  have hIntLe : (∫ x : Vec3, (heatConv3D a (phiRescaled3D A φ) x) ^ 2) ≤
      ((8 * Real.pi * a) ^ (-((3 : ℝ) / 4)) * ∫ z : Vec3, |φ z|) ^ 2 := by
    have h1 := integral_mono hConvSq_int (hIntX_F.const_mul (∫ z : Vec3, |φ z|)) hPtBound
    rw [integral_const_mul, hIntX_F_val] at h1
    have hrhs : ((8 * Real.pi * a) ^ (-((3 : ℝ) / 4)) * ∫ z : Vec3, |φ z|) ^ 2 =
        (∫ z : Vec3, |φ z|) * ((8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * ∫ z : Vec3, |φ z|) := by
      rw [mul_pow, ← Real.rpow_natCast ((8 * Real.pi * a) ^ _) 2, ← Real.rpow_mul (by positivity)]
      have hexp : -((3 : ℝ) / 4) * (2 : ℕ) = -((3 : ℝ) / 2) := by norm_num
      rw [hexp]; ring
    linarith
  refine ⟨hConvSq_int, ?_⟩
  calc Real.sqrt (∫ x : Vec3, (heatConv3D a (phiRescaled3D A φ) x) ^ 2)
      ≤ Real.sqrt (((8 * Real.pi * a) ^ (-((3 : ℝ) / 4)) * ∫ z : Vec3, |φ z|) ^ 2) :=
        Real.sqrt_le_sqrt hIntLe
    _ = (8 * Real.pi * a) ^ (-((3 : ℝ) / 4)) * ∫ z : Vec3, |φ z| :=
        Real.sqrt_sq (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))

private lemma heat_kernel_scaling_L2_diff_pt
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (x : Vec3) :
    (heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) ^ 2 ≤
      (∫ z : Vec3, |φ z|) *
        ∫ z : Vec3, (heatKernel3D a (x - (Real.sqrt A)⁻¹ • z) - heatKernel3D a x) ^ 2 * |φ z| := by
  set s : ℝ := (Real.sqrt A)⁻¹
  set M₀ : ℝ := (4 * Real.pi * a) ^ (-((3 : ℝ) / 2))
  have hContZ : Continuous (fun z : Vec3 => heatKernel3D a (x - s • z)) :=
    heatKernel3D_continuous.comp (continuous_const.sub (continuous_id.const_smul s))
  have hSubInt : heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x =
      ∫ z : Vec3, (heatKernel3D a (x - s • z) - heatKernel3D a x) * φ z := by
    rw [heatConv3D_rescaled_eq hA φ x]
    have h1 : Integrable (fun z : Vec3 => heatKernel3D a (x - s • z) * φ z) volume := by
      refine Integrable.mono' (hφ.norm.const_mul M₀)
        (hContZ.aestronglyMeasurable.mul hφ.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3D_nonneg_and_le ha _).1]
      exact mul_le_mul_of_nonneg_right (heatKernel3D_nonneg_and_le ha _).2 (abs_nonneg _)
    have h2 : Integrable (fun z : Vec3 => heatKernel3D a x * φ z) volume := hφ.const_mul _
    have hEq : (fun z : Vec3 => (heatKernel3D a (x - s • z) - heatKernel3D a x) * φ z) =
        fun z => heatKernel3D a (x - s • z) * φ z - heatKernel3D a x * φ z := by funext z; ring
    rw [hEq, integral_sub h1 h2, integral_const_mul]; ring
  rw [hSubInt]
  have hKg : Integrable (fun z : Vec3 => (heatKernel3D a (x - s • z) - heatKernel3D a x) * φ z) volume := by
    refine Integrable.mono' (hφ.norm.const_mul (2 * M₀))
      ((hContZ.sub continuous_const).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hb1 := heatKernel3D_nonneg_and_le ha (x - s • z)
    have hb2 := heatKernel3D_nonneg_and_le ha x
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have hK2g : Integrable (fun z : Vec3 =>
      (heatKernel3D a (x - s • z) - heatKernel3D a x) ^ 2 * |φ z|) volume := by
    refine Integrable.mono' (hφ.norm.const_mul ((2 * M₀) ^ 2))
      (((hContZ.sub continuous_const).pow 2).aestronglyMeasurable.mul hφ.norm.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    have hb1 := heatKernel3D_nonneg_and_le ha (x - s • z)
    have hb2 := heatKernel3D_nonneg_and_le ha x
    have hsq_le : (heatKernel3D a (x - s • z) - heatKernel3D a x) ^ 2 ≤ (2 * M₀) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
    calc ‖(heatKernel3D a (x - s • z) - heatKernel3D a x) ^ 2 * |φ z|‖
        = (heatKernel3D a (x - s • z) - heatKernel3D a x) ^ 2 * |φ z| :=
          abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      _ ≤ (2 * M₀) ^ 2 * |φ z| := mul_le_mul_of_nonneg_right hsq_le (abs_nonneg _)
  exact abs_integral_mul_sq_le_weighted
    (fun z => heatKernel3D a (x - s • z) - heatKernel3D a x) φ hKg hφ.norm hK2g

private lemma heat_kernel_scaling_L2_diff_bound
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    Integrable (fun x : Vec3 =>
      (heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) ^ 2) volume ∧
    (∫ x : Vec3,
      (heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) ^ 2) ≤
      (∫ z : Vec3, |φ z|) * (2 * (8 * Real.pi * a) ^ (-((3 : ℝ) / 2))) *
        ∫ z : Vec3, (1 - Real.exp (-(normSq3 z) / (8 * a * A))) * |φ z| := by
  let s : ℝ := (Real.sqrt A)⁻¹
  let H : Vec3 × Vec3 → ℝ := fun p =>
    (heatKernel3D a (p.1 - s • p.2) - heatKernel3D a p.1) ^ 2 * |φ p.2|
  have hSubCont : Continuous (fun p : Vec3 × Vec3 => p.1 - s • p.2) :=
    continuous_fst.sub (continuous_snd.const_smul s)
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) :=
    (((heatKernel3D_continuous.comp hSubCont).sub
      (heatKernel3D_continuous.comp continuous_fst)).pow 2).aestronglyMeasurable.mul
      (hφ.norm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hNormSq_smul : ∀ z : Vec3, -(normSq3 (s • z)) / (8 * a) = -(normSq3 z) / (8 * a * A) := by
    intro z
    have h1 : normSq3 (s • z) = A⁻¹ * normSq3 z := by
      simp only [normSq3, dot3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, s]
      have hsq : (Real.sqrt A)⁻¹ * (Real.sqrt A)⁻¹ = A⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hA.le]
      calc (Real.sqrt A)⁻¹ * z 0 * ((Real.sqrt A)⁻¹ * z 0) +
            (Real.sqrt A)⁻¹ * z 1 * ((Real.sqrt A)⁻¹ * z 1) +
            (Real.sqrt A)⁻¹ * z 2 * ((Real.sqrt A)⁻¹ * z 2)
          = ((Real.sqrt A)⁻¹ * (Real.sqrt A)⁻¹) * (z 0 * z 0 + z 1 * z 1 + z 2 * z 2) := by ring
        _ = A⁻¹ * (z 0 * z 0 + z 1 * z 1 + z 2 * z 2) := by rw [hsq]
    rw [h1]; field_simp [ha.ne', hA.ne']
  have hSliceVal : ∀ z : Vec3,
      (∫ x : Vec3, H (x, z)) =
        2 * (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) *
          ((1 - Real.exp (-(normSq3 z) / (8 * a * A))) * |φ z|) := by
    intro z; dsimp [H]
    rw [integral_mul_const, (heatKernel3D_shift_diff_L2_sq ha (s • z)).2, hNormSq_smul z]; ring
  have hH_prod : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨ae_of_all _ fun z => (heatKernel3D_shift_diff_L2_sq ha (s • z)).1.mul_const |φ z|, ?_⟩
    have hEq : (fun z : Vec3 => ∫ x : Vec3, ‖H (x, z)‖) = fun z : Vec3 => ∫ x : Vec3, H (x, z) := by
      funext z; refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    rw [hEq]; simp_rw [hSliceVal]
    refine Integrable.mono' (hφ.norm.const_mul (2 * (8 * Real.pi * a) ^ (-((3 : ℝ) / 2))))
      (((continuous_const.sub (Real.continuous_exp.comp
        (continuous_normSq3.neg.div_const _))).aestronglyMeasurable.mul
        hφ.norm.aestronglyMeasurable).const_mul _) (ae_of_all _ fun z => ?_)
    have hexp_le1 : Real.exp (-(normSq3 z) / (8 * a * A)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := div_nonneg (normSq3_nonneg' z) (by positivity : (0 : ℝ) ≤ 8 * a * A)
      have hneg : -(normSq3 z) / (8 * a * A) = -(normSq3 z / (8 * a * A)) := by ring
      linarith
    have h1m_nn : 0 ≤ 1 - Real.exp (-(normSq3 z) / (8 * a * A)) := by linarith
    have h1m_le1 : 1 - Real.exp (-(normSq3 z) / (8 * a * A)) ≤ 1 := by
      linarith [Real.exp_pos (-(normSq3 z) / (8 * a * A))]
    have hprod_le : (1 - Real.exp (-(normSq3 z) / (8 * a * A))) * |φ z| ≤ |φ z| := by
      simpa using mul_le_mul_of_nonneg_right h1m_le1 (abs_nonneg (φ z))
    calc ‖2 * (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) *
            ((1 - Real.exp (-(normSq3 z) / (8 * a * A))) * |φ z|)‖
        = 2 * (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) *
            ((1 - Real.exp (-(normSq3 z) / (8 * a * A))) * |φ z|) :=
          abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg h1m_nn (abs_nonneg _)))
      _ ≤ 2 * (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * |φ z| :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have hIntX_H : Integrable (fun x : Vec3 => ∫ z : Vec3, H (x, z)) volume :=
    hH_prod.integral_prod_left
  have hIntX_H_val : (∫ x : Vec3, ∫ z : Vec3, H (x, z)) =
      2 * (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)) *
        ∫ z : Vec3, (1 - Real.exp (-(normSq3 z) / (8 * a * A))) * |φ z| := by
    rw [integral_integral_swap hH_prod]; simp_rw [hSliceVal]; rw [integral_const_mul]
  have hDiff_meas : AEStronglyMeasurable
      (fun x : Vec3 => heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) volume := by
    have hG_meas : AEStronglyMeasurable
        (fun p : Vec3 × Vec3 => heatKernel3D a (p.1 - s • p.2) * φ p.2) (volume.prod volume) :=
      (heatKernel3D_continuous.comp hSubCont).aestronglyMeasurable.mul
        (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hEq : (fun x : Vec3 => heatConv3D a (phiRescaled3D A φ) x) =
        fun x => ∫ z : Vec3, heatKernel3D a (x - s • z) * φ z := funext (heatConv3D_rescaled_eq hA φ)
    exact (hEq ▸ hG_meas.integral_prod_right').sub (heatKernel3D_continuous.aestronglyMeasurable.const_mul _)
  have hDiffSq_int : Integrable
      (fun x : Vec3 => (heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) ^ 2) volume := by
    refine Integrable.mono' (hIntX_H.const_mul (∫ z : Vec3, |φ z|))
      (hDiff_meas.pow 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact heat_kernel_scaling_L2_diff_pt ha hA φ hφ x
  have hIntLe := integral_mono hDiffSq_int (hIntX_H.const_mul (∫ z : Vec3, |φ z|))
    (heat_kernel_scaling_L2_diff_pt ha hA φ hφ)
  rw [integral_const_mul, hIntX_H_val] at hIntLe
  exact ⟨hDiffSq_int, by linarith⟩

/-- Corollary 7.2, a scaling limit of the heat flow. Let `φ ∈ L¹(ℝ³)`, `φ_A(y) = A^{3/2} φ(√A y)` and `a > 0`. Then
`‖p_a * φ_A‖_{L²} ≤ (8π a)^{-3/4} ‖φ‖_{L¹}`, and `p_a * φ_A → (∫ φ) p_a` in `L²` as `A → ∞`. -/
theorem heat_kernel_scaling_L2_approx_proof
    {a : ℝ} (ha : 0 < a) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    (∀ A : ℝ, 0 < A →
      Integrable (fun x : Vec3 => (heatConv3D a (phiRescaled3D A φ) x) ^ 2) volume ∧
      Real.sqrt (∫ x : Vec3, (heatConv3D a (phiRescaled3D A φ) x) ^ 2) ≤
        (8 * Real.pi * a) ^ (-((3 : ℝ) / 4)) * ∫ z : Vec3, |φ z|) ∧
    (∀ A : ℝ, 0 < A →
      Integrable (fun x : Vec3 =>
        (heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) ^ 2) volume) ∧
    Tendsto (fun A : ℝ =>
        ∫ x : Vec3, (heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) ^ 2)
      atTop (nhds 0) := by
  have hDCT : Tendsto
      (fun A : ℝ => ∫ z : Vec3, (1 - Real.exp (-(normSq3 z) / (8 * a * A))) * |φ z|)
      atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _z : Vec3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |φ z|) ?_ ?_ hφ.norm ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with A _
      exact (continuous_const.sub (Real.continuous_exp.comp
        (continuous_normSq3.neg.div_const _))).aestronglyMeasurable.mul hφ.norm.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
      filter_upwards with z
      have hexp_le1 : Real.exp (-(normSq3 z) / (8 * a * A)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := div_nonneg (normSq3_nonneg' z) (by positivity : (0 : ℝ) ≤ 8 * a * A)
        have hneg : -(normSq3 z) / (8 * a * A) = -(normSq3 z / (8 * a * A)) := by ring
        linarith
      have h1m_nn : 0 ≤ 1 - Real.exp (-(normSq3 z) / (8 * a * A)) := by linarith
      have h1m_le1 : 1 - Real.exp (-(normSq3 z) / (8 * a * A)) ≤ 1 := by
        linarith [Real.exp_pos (-(normSq3 z) / (8 * a * A))]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1m_nn (abs_nonneg _))]
      nlinarith [abs_nonneg (φ z)]
    · filter_upwards with z
      have hdiv : Tendsto (fun A : ℝ => -(normSq3 z) / (8 * a * A)) atTop (nhds 0) := by
        have h2 := tendsto_inv_atTop_zero.const_mul (-(normSq3 z) / (8 * a))
        rw [mul_zero] at h2
        refine h2.congr fun A => by ring
      have hexp : Tendsto (fun A : ℝ => Real.exp (-(normSq3 z) / (8 * a * A))) atTop (nhds 1) := by
        simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hdiv
      have hsub : Tendsto (fun A : ℝ => 1 - Real.exp (-(normSq3 z) / (8 * a * A))) atTop (nhds 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
      simpa [zero_mul] using hsub.mul_const |φ z|
  refine ⟨fun A hA => heat_kernel_rescaled_L2_bound_proof ha hA φ hφ,
    fun A hA => (heat_kernel_scaling_L2_diff_bound ha hA φ hφ).1, ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    ?_ (by simpa [mul_zero] using hDCT.const_mul ((∫ z : Vec3, |φ z|) * (2 * (8 * Real.pi * a) ^ (-((3 : ℝ) / 2)))))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  exact (heat_kernel_scaling_L2_diff_bound ha hA φ hφ).2

/-- Corollary 7.2, the same limit integrated in time: `∫_0^t ‖p_{Dr} * φ_A - (∫ φ) p_{Dr}‖_{L²} dr → 0` as `A → ∞`, for `D, t > 0`
and `φ ∈ L¹(ℝ³)`. The bound `(8π D r)^{-3/4}` is integrable on `(0, t)` with integral `(8π D)^{-3/4} · 4 t^{1/4}`. -/
theorem heat_kernel_time_integrated_L2_approx_proof
    {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    IntegrableOn (fun r : ℝ => (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) (Set.Ioo (0 : ℝ) t) ∧
    (∫ r in Set.Ioo (0 : ℝ) t, (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) =
      (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * (4 * t ^ ((1 : ℝ) / 4)) ∧
    Tendsto (fun A : ℝ =>
        ∫ r in Set.Ioo (0 : ℝ) t,
          Real.sqrt (∫ x : Vec3,
            (heatConv3D (D * r) (phiRescaled3D A φ) x -
             (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2))
      atTop (nhds 0) := by
  have hrpow_ii : IntervalIntegrable (fun r : ℝ => r ^ (-((3 : ℝ) / 4))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -((3 : ℝ) / 4))
  have hrpow_int : IntegrableOn (fun r : ℝ => r ^ (-((3 : ℝ) / 4))) (Set.Ioo (0 : ℝ) t) := by
    have hIoc : IntegrableOn (fun r : ℝ => r ^ (-((3 : ℝ) / 4))) (Set.Ioc (0 : ℝ) t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hrpow_ii
    exact hIoc.mono_set Set.Ioo_subset_Ioc_self
  have hrpow_val : (∫ r in Set.Ioo (0 : ℝ) t, r ^ (-((3 : ℝ) / 4))) = 4 * t ^ ((1 : ℝ) / 4) := by
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le ht.le,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -((3 : ℝ) / 4)))]
    have hexp : -((3 : ℝ) / 4) + 1 = (1 : ℝ) / 4 := by norm_num
    rw [hexp, Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0), sub_zero]
    ring
  have hFactor : ∀ r ∈ Set.Ioo (0 : ℝ) t,
      (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4)) =
        (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * r ^ (-((3 : ℝ) / 4)) := by
    intro r hr
    rw [show 8 * Real.pi * (D * r) = (8 * Real.pi * D) * r by ring,
      Real.mul_rpow (by positivity) hr.1.le]
  have hMajInt : IntegrableOn (fun r : ℝ => (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) (Set.Ioo (0 : ℝ) t) := by
    refine (hrpow_int.const_mul ((8 * Real.pi * D) ^ (-((3 : ℝ) / 4)))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hFactor r hr).symm
  have hMajVal : (∫ r in Set.Ioo (0 : ℝ) t, (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) =
      (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * (4 * t ^ ((1 : ℝ) / 4)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hFactor, integral_const_mul, hrpow_val]
  -- A bound on (0, t) that is uniform in A > 0:
  -- √(∫ (p_{Dr}*φ_A - (∫φ) p_{Dr})²) ≤ √2 * (√(∫ (p_{Dr}*φ_A)²) + |∫φ| √(∫ p_{Dr}²)) ≤ 2√2 ‖φ‖₁ (8π D r)^{-3/4}
  set L1 : ℝ := ∫ z : Vec3, |φ z|
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ => abs_nonneg _
  have hAbsInt_le : |∫ z : Vec3, φ z| ≤ L1 := abs_integral_le_integral_abs
  have hPtMaj : ∀ A : ℝ, 0 < A → ∀ r ∈ Set.Ioo (0 : ℝ) t,
      Real.sqrt (∫ x : Vec3,
        (heatConv3D (D * r) (phiRescaled3D A φ) x -
         (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2) ≤
      (2 * L1) * (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4)) := by
    intro A hA r hr
    have hDr : 0 < D * r := mul_pos hD hr.1
    have h1 := heat_kernel_rescaled_L2_bound_proof hDr hA φ hφ
    have h2 := heatKernel3D_L2_sq hDr
    have hDiffInt := (heat_kernel_scaling_L2_approx_proof hDr φ hφ).2.1 A hA
    have hPtSq : ∀ x : Vec3,
        (heatConv3D (D * r) (phiRescaled3D A φ) x -
          (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2 ≤
        2 * (heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2 +
        2 * ((∫ z : Vec3, φ z) ^ 2 * (heatKernel3D (D * r) x) ^ 2) := by
      intro x
      nlinarith [sq_nonneg (heatConv3D (D * r) (phiRescaled3D A φ) x +
        (∫ z : Vec3, φ z) * heatKernel3D (D * r) x)]
    have hDomX : Integrable (fun x : Vec3 =>
        2 * (heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2 +
        2 * ((∫ z : Vec3, φ z) ^ 2 * (heatKernel3D (D * r) x) ^ 2)) volume :=
      (h1.1.const_mul 2).add ((h2.1.const_mul _).const_mul 2)
    have hIntLe : (∫ x : Vec3,
        (heatConv3D (D * r) (phiRescaled3D A φ) x -
          (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2) ≤
        2 * (∫ x : Vec3, (heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2) +
        2 * ((∫ z : Vec3, φ z) ^ 2 * (∫ x : Vec3, (heatKernel3D (D * r) x) ^ 2)) := by
      have hM := integral_mono hDiffInt hDomX hPtSq
      rwa [integral_add (h1.1.const_mul 2) ((h2.1.const_mul _).const_mul 2),
        integral_const_mul, integral_const_mul, integral_const_mul] at hM
    have hTerm1 : (∫ x : Vec3, (heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2) ≤
        ((8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4)) * L1) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1.2 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
    have hPowSq : ((8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) ^ 2 =
        (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 2)) := by
      rw [← Real.rpow_natCast ((8 * Real.pi * (D * r)) ^ _) 2, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    have hTerm2 : (∫ z : Vec3, φ z) ^ 2 * (∫ x : Vec3, (heatKernel3D (D * r) x) ^ 2) ≤
        ((8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4)) * L1) ^ 2 := by
      rw [h2.2, mul_pow, hPowSq]
      have hsqAbs : (∫ z : Vec3, φ z) ^ 2 ≤ L1 ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hAbsInt_le 2
      have := mul_le_mul_of_nonneg_right hsqAbs (by positivity : (0 : ℝ) ≤ (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 2)))
      linarith
    have hTot : (∫ x : Vec3,
        (heatConv3D (D * r) (phiRescaled3D A φ) x -
          (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2) ≤
        ((2 * L1) * (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) ^ 2 := by
      have hEq : ((2 * L1) * (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) ^ 2 =
          4 * ((8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4)) * L1) ^ 2 := by ring
      linarith
    calc Real.sqrt (∫ x : Vec3,
          (heatConv3D (D * r) (phiRescaled3D A φ) x -
           (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2)
        ≤ Real.sqrt (((2 * L1) * (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) ^ 2) :=
          Real.sqrt_le_sqrt hTot
      _ = (2 * L1) * (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4)) :=
          Real.sqrt_sq (by positivity)
  -- Measurability of r ↦ √(∫ x, ...) on (0, t) for each A > 0 (heatKernel3D is globally measurable)
  have hMeasR : ∀ A : ℝ, 0 < A →
      AEStronglyMeasurable (fun r : ℝ =>
        Real.sqrt (∫ x : Vec3,
          (heatConv3D (D * r) (phiRescaled3D A φ) x -
           (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2))
        (volume.restrict (Set.Ioo (0 : ℝ) t)) := by
    intro A hA
    let s : ℝ := (Real.sqrt A)⁻¹
    have hKerMeasGlob : Measurable (fun q : (ℝ × Vec3) × Vec3 =>
        heatKernel3D (D * q.1.1) (q.1.2 - s • q.2)) := by
      unfold heatKernel3D
      have h1 : Measurable (fun q : (ℝ × Vec3) × Vec3 => (4 * Real.pi * (D * q.1.1)) ^ (-((3 : ℝ) / 2))) :=
        (measurable_const.mul (measurable_const.mul (measurable_fst.comp measurable_fst))).pow_const _
      have h2 : Measurable (fun q : (ℝ × Vec3) × Vec3 =>
          Real.exp (-(normSq3 (q.1.2 - s • q.2)) / (4 * (D * q.1.1)))) :=
        Real.continuous_exp.measurable.comp
          ((continuous_normSq3.measurable.comp
            ((measurable_snd.comp measurable_fst).sub (measurable_snd.const_smul s))).neg.div
            (measurable_const.mul (measurable_const.mul (measurable_fst.comp measurable_fst))))
      exact h1.mul h2
    have hKerMeas : AEStronglyMeasurable
        (fun q : (ℝ × Vec3) × Vec3 =>
          heatKernel3D (D * q.1.1) (q.1.2 - s • q.2) * φ q.2)
        (((volume.restrict (Set.Ioo (0 : ℝ) t)).prod volume).prod volume) :=
      hKerMeasGlob.aestronglyMeasurable.mul
        (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hConvMeas : AEStronglyMeasurable
        (fun p : ℝ × Vec3 => heatConv3D (D * p.1) (phiRescaled3D A φ) p.2)
        ((volume.restrict (Set.Ioo (0 : ℝ) t)).prod volume) := by
      have hEq : (fun p : ℝ × Vec3 => heatConv3D (D * p.1) (phiRescaled3D A φ) p.2) =
          fun p => ∫ z : Vec3, heatKernel3D (D * p.1) (p.2 - s • z) * φ z :=
        funext fun p => heatConv3D_rescaled_eq hA φ p.2
      rw [hEq]
      exact hKerMeas.integral_prod_right'
    have hSingleKerMeas : AEStronglyMeasurable
        (fun p : ℝ × Vec3 => (∫ z : Vec3, φ z) * heatKernel3D (D * p.1) p.2)
        ((volume.restrict (Set.Ioo (0 : ℝ) t)).prod volume) := by
      have hM : Measurable (fun p : ℝ × Vec3 => (∫ z : Vec3, φ z) * heatKernel3D (D * p.1) p.2) := by
        unfold heatKernel3D
        exact measurable_const.mul
          (((measurable_const.mul (measurable_const.mul measurable_fst)).pow_const _).mul
            (Real.continuous_exp.measurable.comp
              ((continuous_normSq3.measurable.comp measurable_snd).neg.div
                (measurable_const.mul (measurable_const.mul measurable_fst)))))
      exact hM.aestronglyMeasurable
    have hDiffSqMeas : AEStronglyMeasurable
        (fun p : ℝ × Vec3 =>
          (heatConv3D (D * p.1) (phiRescaled3D A φ) p.2 -
           (∫ z : Vec3, φ z) * heatKernel3D (D * p.1) p.2) ^ 2)
        ((volume.restrict (Set.Ioo (0 : ℝ) t)).prod volume) :=
      (hConvMeas.sub hSingleKerMeas).pow 2
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hDiffSqMeas.integral_prod_right'
  -- DCT on Set.Ioo 0 t
  refine ⟨hMajInt, hMajVal, ?_⟩
  have hDCT : Tendsto (fun A : ℝ =>
      ∫ r in Set.Ioo (0 : ℝ) t,
        Real.sqrt (∫ x : Vec3,
          (heatConv3D (D * r) (phiRescaled3D A φ) x -
           (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2))
      atTop (nhds (∫ _r in Set.Ioo (0 : ℝ) t, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r : ℝ => (2 * L1) * (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4)))
      ?_ ?_ (hMajInt.const_mul (2 * L1)) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
      exact hMeasR A hA
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hPtMaj A hA r hr
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hLim := (heat_kernel_scaling_L2_approx_proof (mul_pos hD hr.1) φ hφ).2.2
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hLim
  simpa using hDCT

/-- Corollary 7.2, convergence at one time. If the `L²(Ω)` norm of an error `err A` is at most
`A^{-1/4} C_eq + C_U ∫_0^t ‖p_{Dr} * φ_A - (∫ φ) p_{Dr}‖_{L²} dr` for `A ≥ 1`, then it tends to zero as `A → ∞`. -/
theorem parabolic_pointwise_L2_from_heat_approx_proof
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (err : ℝ → Ω → ℝ)
    (_hErrSqInt : ∀ A : ℝ, 1 ≤ A → Integrable (fun ω => (err A ω) ^ 2) μ)
    (hBound : ∃ C_eq C_U : ℝ, 0 ≤ C_eq ∧ 0 ≤ C_U ∧ ∀ A : ℝ, 1 ≤ A →
      Real.sqrt (∫ ω, (err A ω) ^ 2 ∂μ) ≤
        A ^ (-((1 : ℝ) / 4)) * C_eq +
        C_U * ∫ r in Set.Ioo (0 : ℝ) t,
          Real.sqrt (∫ x : Vec3,
            (heatConv3D (D * r) (phiRescaled3D A φ) x -
             (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2)) :
    Tendsto (fun A : ℝ => ∫ ω, (err A ω) ^ 2 ∂μ) atTop (nhds 0) := by
  obtain ⟨C_eq, C_U, _hCeq, _hCU, hB⟩ := hBound
  have hPowZero : Tendsto (fun A : ℝ => A ^ (-((1 : ℝ) / 4)) * C_eq) atTop (nhds 0) := by
    have h1 : Tendsto (fun A : ℝ => A ^ (-((1 : ℝ) / 4))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
    have h2 : Tendsto (fun A : ℝ => A ^ (-((1 : ℝ) / 4)) * C_eq) atTop (nhds (0 * C_eq)) :=
      h1.mul_const C_eq
    rwa [zero_mul] at h2
  have hHeatZero : Tendsto (fun A : ℝ =>
      C_U * ∫ r in Set.Ioo (0 : ℝ) t,
        Real.sqrt (∫ x : Vec3,
          (heatConv3D (D * r) (phiRescaled3D A φ) x -
           (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2)) atTop (nhds 0) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · simpa [mul_zero] using (heat_kernel_time_integrated_L2_approx_proof hD ht_pos φ hφ).2.2.const_mul C_U
  have hRootZero : Tendsto (fun A : ℝ => Real.sqrt (∫ ω, (err A ω) ^ 2 ∂μ)) atTop (nhds 0) := by
    have hSum : Tendsto (fun A : ℝ =>
        A ^ (-((1 : ℝ) / 4)) * C_eq +
        C_U * ∫ r in Set.Ioo (0 : ℝ) t,
          Real.sqrt (∫ x : Vec3,
            (heatConv3D (D * r) (phiRescaled3D A φ) x -
             (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2)) atTop (nhds (0 + 0)) :=
      hPowZero.add hHeatZero
    rw [add_zero] at hSum
    refine squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_ hSum
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
    exact hB A hA
  have hSq := (continuous_pow 2).continuousAt.tendsto.comp hRootZero
  simp only [zero_pow (by norm_num : 2 ≠ 0)] at hSq
  refine hSq.congr fun A => ?_
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- Inner product of two heat kernels at different times:
`∫_{ℝ³} p_a(x) p_b(x) dx = (4π (a + b))^{-3/2}` for `a, b > 0`. -/
lemma heatKernel3D_inner_unequal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : Vec3 => heatKernel3D a x * heatKernel3D b x) volume ∧
    (∫ x : Vec3, heatKernel3D a x * heatKernel3D b x) =
      (4 * Real.pi * (a + b)) ^ (-((3 : ℝ) / 2)) := by
  set c : ℝ := (a + b) / (4 * a * b)
  have hc : 0 < c := by dsimp [c]; positivity
  have hFactor : ∀ x : Vec3,
      heatKernel3D a x * heatKernel3D b x =
        ((4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * (4 * Real.pi * b) ^ (-((3 : ℝ) / 2))) *
          Real.exp (-(c * normSq3 x)) := by
    intro x
    unfold heatKernel3D
    have hexp : Real.exp (-(normSq3 x) / (4 * a)) * Real.exp (-(normSq3 x) / (4 * b)) =
        Real.exp (-(c * normSq3 x)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [c]
      field_simp [ha.ne', hb.ne']
      ring
    calc (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * Real.exp (-(normSq3 x) / (4 * a)) *
          ((4 * Real.pi * b) ^ (-((3 : ℝ) / 2)) * Real.exp (-(normSq3 x) / (4 * b)))
        = ((4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * (4 * Real.pi * b) ^ (-((3 : ℝ) / 2))) *
            (Real.exp (-(normSq3 x) / (4 * a)) * Real.exp (-(normSq3 x) / (4 * b))) := by ring
      _ = _ := by rw [hexp]
  have hBase := integral3D_exp_neg_c_normSq3 hc
  have hFunEq : (fun x : Vec3 => heatKernel3D a x * heatKernel3D b x) =
      fun x => ((4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * (4 * Real.pi * b) ^ (-((3 : ℝ) / 2))) *
        Real.exp (-(c * normSq3 x)) := funext hFactor
  rw [hFunEq]
  refine ⟨hBase.1.const_mul _, ?_⟩
  rw [integral_const_mul, hBase.2]
  have hdiv : Real.pi / c = (4 * Real.pi * a * b) / (a + b) := by
    dsimp only [c]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']
  have h4b : (4 * Real.pi * b) ^ (-((3 : ℝ) / 2)) = (4 * Real.pi) ^ (-((3 : ℝ) / 2)) * b ^ (-((3 : ℝ) / 2)) :=
    Real.mul_rpow (by positivity) hb.le
  have h4ab : (4 * Real.pi * a * b) ^ ((3 : ℝ) / 2) = (4 * Real.pi * a) ^ ((3 : ℝ) / 2) * b ^ ((3 : ℝ) / 2) :=
    Real.mul_rpow (by positivity) hb.le
  have h4sum : (4 * Real.pi * (a + b)) ^ (-((3 : ℝ) / 2)) =
      (4 * Real.pi) ^ (-((3 : ℝ) / 2)) * (a + b) ^ (-((3 : ℝ) / 2)) :=
    Real.mul_rpow (by positivity) (add_pos ha hb).le
  rw [hdiv, Real.div_rpow (by positivity) (add_pos ha hb).le, h4b, h4ab, h4sum]
  have h1 : (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * (4 * Real.pi * a) ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  have h2 : b ^ (-((3 : ℝ) / 2)) * b ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  have h3 : ((a + b) ^ ((3 : ℝ) / 2))⁻¹ = (a + b) ^ (-((3 : ℝ) / 2)) :=
    (Real.rpow_neg (add_pos ha hb).le ((3 : ℝ) / 2)).symm
  have hDivMul : ((4 * Real.pi * a) ^ ((3 : ℝ) / 2) * b ^ ((3 : ℝ) / 2)) / (a + b) ^ ((3 : ℝ) / 2) =
      (4 * Real.pi * a) ^ ((3 : ℝ) / 2) * b ^ ((3 : ℝ) / 2) * ((a + b) ^ ((3 : ℝ) / 2))⁻¹ := by ring
  rw [hDivMul, h3]
  calc (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * ((4 * Real.pi) ^ (-((3 : ℝ) / 2)) * b ^ (-((3 : ℝ) / 2))) *
        ((4 * Real.pi * a) ^ ((3 : ℝ) / 2) * b ^ ((3 : ℝ) / 2) * (a + b) ^ (-((3 : ℝ) / 2)))
      = ((4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * (4 * Real.pi * a) ^ ((3 : ℝ) / 2)) *
        (b ^ (-((3 : ℝ) / 2)) * b ^ ((3 : ℝ) / 2)) *
        ((4 * Real.pi) ^ (-((3 : ℝ) / 2)) * (a + b) ^ (-((3 : ℝ) / 2))) := by ring
    _ = (4 * Real.pi) ^ (-((3 : ℝ) / 2)) * (a + b) ^ (-((3 : ℝ) / 2)) := by rw [h1, h2, one_mul, one_mul]

/-- Increment of the heat kernel in time, in `L²`:
`∫ (p_{a+d}(x) - p_a(x))² dx = F(2a) + F(2a+2d) - 2 F(2a+d)` with `F(x) = (4π x)^{-3/2}`. -/
lemma heatKernel3D_time_diff_L2_sq {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    Integrable (fun x : Vec3 => (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2) volume ∧
    (∫ x : Vec3, (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2) =
      (4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)) +
      (4 * Real.pi * (2 * a + 2 * d)) ^ (-((3 : ℝ) / 2)) -
      2 * (4 * Real.pi * (2 * a + d)) ^ (-((3 : ℝ) / 2)) := by
  have had : 0 < a + d := by linarith
  have h1 := heatKernel3D_inner_unequal had had
  have h2 := heatKernel3D_inner_unequal ha ha
  have h3 := heatKernel3D_inner_unequal had ha
  have hExp : (fun x : Vec3 => (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2) =
      fun x => (heatKernel3D (a + d) x * heatKernel3D (a + d) x +
                heatKernel3D a x * heatKernel3D a x) -
               2 * (heatKernel3D (a + d) x * heatKernel3D a x) := by
    funext x; ring
  rw [hExp]
  have hAddInt : Integrable (fun x : Vec3 =>
      heatKernel3D (a + d) x * heatKernel3D (a + d) x + heatKernel3D a x * heatKernel3D a x) volume :=
    h1.1.add h2.1
  refine ⟨hAddInt.sub (h3.1.const_mul 2), ?_⟩
  rw [integral_sub hAddInt (h3.1.const_mul 2),
    integral_add h1.1 h2.1, integral_const_mul, h1.2, h2.2, h3.2]
  have e1 : a + d + (a + d) = 2 * a + 2 * d := by ring
  have e2 : a + a = 2 * a := by ring
  have e3 : a + d + a = 2 * a + d := by ring
  rw [e1, e2, e3]; ring

/-- Second difference of `x ↦ x^{-3/2}`, by the mean value theorem:
`x^{-3/2} + (x + 2d)^{-3/2} - 2(x + d)^{-3/2} ≤ (15/4) d² x^{-7/2}` for `x > 0, d ≥ 0`. -/
private lemma second_diff_rpow_neg_three_halves {x d : ℝ} (hx : 0 < x) (hd : 0 ≤ d) :
    x ^ (-((3 : ℝ) / 2)) + (x + 2 * d) ^ (-((3 : ℝ) / 2)) - 2 * (x + d) ^ (-((3 : ℝ) / 2)) ≤
      (15 / 4 : ℝ) * d ^ 2 * x ^ (-((7 : ℝ) / 2)) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp; linarith
  let f : ℝ → ℝ := fun u => u ^ (-((3 : ℝ) / 2))
  let f' : ℝ → ℝ := fun u => -((3 : ℝ) / 2) * u ^ (-((5 : ℝ) / 2))
  let f'' : ℝ → ℝ := fun u => (15 / 4 : ℝ) * u ^ (-((7 : ℝ) / 2))
  have hf_deriv : ∀ u : ℝ, 0 < u → HasDerivAt f (f' u) u := fun u hu => by
    have h := Real.hasDerivAt_rpow_const (p := -((3 : ℝ) / 2)) (Or.inl hu.ne')
    convert h using 1
    dsimp only [f']; congr 2; norm_num
  have hf'_deriv : ∀ u : ℝ, 0 < u → HasDerivAt f' (f'' u) u := fun u hu => by
    have h := (Real.hasDerivAt_rpow_const (p := -((5 : ℝ) / 2)) (Or.inl hu.ne')).const_mul (-((3 : ℝ) / 2))
    convert h using 1
    dsimp only [f'']
    have hexp : -((5 : ℝ) / 2) - 1 = -((7 : ℝ) / 2) := by norm_num
    rw [hexp]; ring
  let g : ℝ → ℝ := fun u => f (u + d) - f u
  have hg_deriv : ∀ u : ℝ, 0 < u → HasDerivAt g (f' (u + d) - f' u) u := fun u hu => by
    have h1 : HasDerivAt (fun w : ℝ => w + d) 1 u := (hasDerivAt_id u).add_const d
    have h2 : HasDerivAt (fun w : ℝ => f (w + d)) (f' (u + d) * 1) u := by
      simpa [Function.comp_def] using (hf_deriv (u + d) (by linarith)).comp u h1
    rw [mul_one] at h2
    exact h2.sub (hf_deriv u hu)
  have hcont_g : ContinuousOn g (Set.Icc x (x + d)) := fun u hu =>
    (hg_deriv u (lt_of_lt_of_le hx hu.1)).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g (fun u => f' (u + d) - f' u)
    (by linarith : x < x + d) hcont_g (fun u hu => hg_deriv u (lt_trans hx hu.1))
  have hc₁_pos : 0 < c₁ := lt_trans hx hc₁.1
  have hcont_f' : ContinuousOn f' (Set.Icc c₁ (c₁ + d)) := fun u hu =>
    (hf'_deriv u (lt_of_lt_of_le hc₁_pos hu.1)).continuousAt.continuousWithinAt
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f' f''
    (by linarith : c₁ < c₁ + d) hcont_f' (fun u hu => hf'_deriv u (lt_trans hc₁_pos hu.1))
  have h1 : g (x + d) - g x = d * (f' (c₁ + d) - f' c₁) := by
    have hsub : x + d - x = d := by ring
    rw [hsub] at hslope₁
    have := congrArg (fun z => d * z) hslope₁
    rw [mul_div_cancel₀ _ hd_pos.ne'] at this
    exact this.symm
  have h2 : f' (c₁ + d) - f' c₁ = d * f'' c₂ := by
    have hsub : c₁ + d - c₁ = d := by ring
    rw [hsub] at hslope₂
    have := congrArg (fun z => d * z) hslope₂
    rw [mul_div_cancel₀ _ hd_pos.ne'] at this
    exact this.symm
  have hLHS : x ^ (-((3 : ℝ) / 2)) + (x + 2 * d) ^ (-((3 : ℝ) / 2)) - 2 * (x + d) ^ (-((3 : ℝ) / 2)) =
      g (x + d) - g x := by
    dsimp only [g, f]
    have hx2 : x + d + d = x + 2 * d := by ring
    rw [hx2]; ring
  rw [hLHS, h1, h2]
  have hc₂_gt_x : x < c₂ := lt_trans hc₁.1 hc₂.1
  have hmono : c₂ ^ (-((7 : ℝ) / 2)) ≤ x ^ (-((7 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos hx hc₂_gt_x.le (by norm_num)
  dsimp only [f'']
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ (15 / 4 : ℝ) * d ^ 2)
  linarith [show d * (d * ((15 / 4 : ℝ) * c₂ ^ (-((7 : ℝ) / 2)))) =
      (15 / 4 : ℝ) * d ^ 2 * c₂ ^ (-((7 : ℝ) / 2)) by ring]

/-- Increments in time of `p_a * φ_A`, uniformly in `A > 0`:
`‖p_{a+d} * φ_A - p_a * φ_A‖_{L²} ≤ ‖φ‖_{L¹} * ‖p_{a+d} - p_a‖_{L²}`. -/
private lemma heatConv3D_time_diff_L2_le
    {a d A : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hA : 0 < A) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    Integrable (fun x : Vec3 =>
      (heatConv3D (a + d) (phiRescaled3D A φ) x - heatConv3D a (phiRescaled3D A φ) x) ^ 2) volume ∧
    (∫ x : Vec3, (heatConv3D (a + d) (phiRescaled3D A φ) x - heatConv3D a (phiRescaled3D A φ) x) ^ 2) ≤
      (∫ z : Vec3, |φ z|) ^ 2 * ∫ x : Vec3, (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2 := by
  have had : 0 < a + d := by linarith
  let s : ℝ := (Real.sqrt A)⁻¹
  let H : Vec3 × Vec3 → ℝ := fun p =>
    (heatKernel3D (a + d) (p.1 - s • p.2) - heatKernel3D a (p.1 - s • p.2)) ^ 2 * |φ p.2|
  have hSubCont : Continuous (fun p : Vec3 × Vec3 => p.1 - s • p.2) :=
    continuous_fst.sub (continuous_snd.const_smul s)
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) :=
    (((heatKernel3D_continuous.comp hSubCont).sub
      (heatKernel3D_continuous.comp hSubCont)).pow 2).aestronglyMeasurable.mul
      (hφ.norm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hBase := heatKernel3D_time_diff_L2_sq ha hd
  set I0 : ℝ := ∫ x : Vec3, (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2
  have hSliceVal : ∀ z : Vec3, (∫ x : Vec3, H (x, z)) = I0 * |φ z| := by
    intro z; dsimp [H, I0]
    rw [integral_mul_const,
      integral_sub_right_eq_self (f := fun x : Vec3 => (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2)]
  have hH_prod : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨ae_of_all _ fun z => (hBase.1.comp_sub_right (s • z)).mul_const |φ z|, ?_⟩
    have hEq : (fun z : Vec3 => ∫ x : Vec3, ‖H (x, z)‖) = fun z => I0 * |φ z| := by
      funext z
      rw [← hSliceVal z]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    rw [hEq]
    exact hφ.norm.const_mul I0
  have hIntX_H : Integrable (fun x : Vec3 => ∫ z : Vec3, H (x, z)) volume :=
    hH_prod.integral_prod_left
  have hIntX_H_val : (∫ x : Vec3, ∫ z : Vec3, H (x, z)) = I0 * ∫ z : Vec3, |φ z| := by
    rw [integral_integral_swap hH_prod]; simp_rw [hSliceVal]; rw [integral_const_mul]
  set M₁ : ℝ := (4 * Real.pi * (a + d)) ^ (-((3 : ℝ) / 2))
  set M₂ : ℝ := (4 * Real.pi * a) ^ (-((3 : ℝ) / 2))
  have hPtBound : ∀ x : Vec3,
      (heatConv3D (a + d) (phiRescaled3D A φ) x - heatConv3D a (phiRescaled3D A φ) x) ^ 2 ≤
        (∫ z : Vec3, |φ z|) * ∫ z : Vec3, H (x, z) := by
    intro x
    rw [heatConv3D_rescaled_eq hA φ x, heatConv3D_rescaled_eq hA φ x]
    have hContZ1 : Continuous (fun z : Vec3 => heatKernel3D (a + d) (x - s • z)) :=
      heatKernel3D_continuous.comp (continuous_const.sub (continuous_id.const_smul s))
    have hContZ2 : Continuous (fun z : Vec3 => heatKernel3D a (x - s • z)) :=
      heatKernel3D_continuous.comp (continuous_const.sub (continuous_id.const_smul s))
    have h1 : Integrable (fun z : Vec3 => heatKernel3D (a + d) (x - s • z) * φ z) volume := by
      refine Integrable.mono' (hφ.norm.const_mul M₁)
        (hContZ1.aestronglyMeasurable.mul hφ.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3D_nonneg_and_le had _).1]
      exact mul_le_mul_of_nonneg_right (heatKernel3D_nonneg_and_le had _).2 (abs_nonneg _)
    have h2 : Integrable (fun z : Vec3 => heatKernel3D a (x - s • z) * φ z) volume := by
      refine Integrable.mono' (hφ.norm.const_mul M₂)
        (hContZ2.aestronglyMeasurable.mul hφ.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3D_nonneg_and_le ha _).1]
      exact mul_le_mul_of_nonneg_right (heatKernel3D_nonneg_and_le ha _).2 (abs_nonneg _)
    have hSub : (∫ z : Vec3, heatKernel3D (a + d) (x - s • z) * φ z) -
        (∫ z : Vec3, heatKernel3D a (x - s • z) * φ z) =
        ∫ z : Vec3, (heatKernel3D (a + d) (x - s • z) - heatKernel3D a (x - s • z)) * φ z := by
      rw [← integral_sub h1 h2]; congr 1; funext z; ring
    rw [hSub]
    have hKg : Integrable (fun z : Vec3 =>
        (heatKernel3D (a + d) (x - s • z) - heatKernel3D a (x - s • z)) * φ z) volume := by
      have heq : (fun z : Vec3 => (heatKernel3D (a + d) (x - s • z) - heatKernel3D a (x - s • z)) * φ z) =
          fun z => heatKernel3D (a + d) (x - s • z) * φ z - heatKernel3D a (x - s • z) * φ z := by
        funext z; ring
      rw [heq]; exact h1.sub h2
    have hK2g : Integrable (fun z : Vec3 => H (x, z)) volume := by
      refine Integrable.mono' (hφ.norm.const_mul ((M₁ + M₂) ^ 2))
        (((hContZ1.sub hContZ2).pow 2).aestronglyMeasurable.mul hφ.norm.aestronglyMeasurable)
        (ae_of_all _ fun z => ?_)
      have hb1 := heatKernel3D_nonneg_and_le had (x - s • z)
      have hb2 := heatKernel3D_nonneg_and_le ha (x - s • z)
      have hsq_le : (heatKernel3D (a + d) (x - s • z) - heatKernel3D a (x - s • z)) ^ 2 ≤ (M₁ + M₂) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) 2
      calc ‖H (x, z)‖ = (heatKernel3D (a + d) (x - s • z) - heatKernel3D a (x - s • z)) ^ 2 * |φ z| :=
            abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
        _ ≤ (M₁ + M₂) ^ 2 * |φ z| := mul_le_mul_of_nonneg_right hsq_le (abs_nonneg _)
    exact abs_integral_mul_sq_le_weighted
      (fun z => heatKernel3D (a + d) (x - s • z) - heatKernel3D a (x - s • z)) φ hKg hφ.norm hK2g
  have hDiff_meas : AEStronglyMeasurable
      (fun x : Vec3 => heatConv3D (a + d) (phiRescaled3D A φ) x - heatConv3D a (phiRescaled3D A φ) x) volume := by
    have hG1 : AEStronglyMeasurable
        (fun p : Vec3 × Vec3 => heatKernel3D (a + d) (p.1 - s • p.2) * φ p.2) (volume.prod volume) :=
      (heatKernel3D_continuous.comp hSubCont).aestronglyMeasurable.mul
        (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hG2 : AEStronglyMeasurable
        (fun p : Vec3 × Vec3 => heatKernel3D a (p.1 - s • p.2) * φ p.2) (volume.prod volume) :=
      (heatKernel3D_continuous.comp hSubCont).aestronglyMeasurable.mul
        (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hEq1 : (fun x : Vec3 => heatConv3D (a + d) (phiRescaled3D A φ) x) =
        fun x => ∫ z : Vec3, heatKernel3D (a + d) (x - s • z) * φ z := funext (heatConv3D_rescaled_eq hA φ)
    have hEq2 : (fun x : Vec3 => heatConv3D a (phiRescaled3D A φ) x) =
        fun x => ∫ z : Vec3, heatKernel3D a (x - s • z) * φ z := funext (heatConv3D_rescaled_eq hA φ)
    have h1m : AEStronglyMeasurable (fun x : Vec3 => heatConv3D (a + d) (phiRescaled3D A φ) x) volume :=
      hEq1 ▸ hG1.integral_prod_right'
    have h2m : AEStronglyMeasurable (fun x : Vec3 => heatConv3D a (phiRescaled3D A φ) x) volume :=
      hEq2 ▸ hG2.integral_prod_right'
    exact h1m.sub h2m
  have hDiffSq_int : Integrable (fun x : Vec3 =>
      (heatConv3D (a + d) (phiRescaled3D A φ) x - heatConv3D a (phiRescaled3D A φ) x) ^ 2) volume := by
    refine Integrable.mono' (hIntX_H.const_mul (∫ z : Vec3, |φ z|)) (hDiff_meas.pow 2)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hPtBound x
  have hMono := integral_mono hDiffSq_int (hIntX_H.const_mul (∫ z : Vec3, |φ z|)) hPtBound
  rw [integral_const_mul, hIntX_H_val] at hMono
  exact ⟨hDiffSq_int, by linarith [show (∫ z : Vec3, |φ z|) * (I0 * ∫ z : Vec3, |φ z|) =
    (∫ z : Vec3, |φ z|) ^ 2 * I0 by ring]⟩

/-- Corollary 7.2, increments of the heat kernel in time.
1. `∫ p_a p_b = (4π(a + b))^{-3/2}`.
2. `‖p_{a+d} - p_a‖²_{L²}` has the displayed formula and is at most `(15/4) (4π)^{-3/2} d² (2a)^{-7/2}`.
3. `∫_0^h ‖p_{Dr}‖ dr + ∫_h^∞ ‖p_{D(r+h)} - p_{Dr}‖ dr ≤ C h^{1/4}`. With `p_{Dr} * φ_A` in place of `p_{Dr}` the bound is
   `C ‖φ‖_{L¹} h^{1/4}` for all `A > 0`. The constant depends on `D` only. -/
theorem heat_kernel_time_increment_L2_bound_proof :
    (∀ a b : ℝ, 0 < a → 0 < b →
      (∫ x : Vec3, heatKernel3D a x * heatKernel3D b x) =
        (4 * Real.pi * (a + b)) ^ (-((3 : ℝ) / 2))) ∧
    (∀ a d : ℝ, 0 < a → 0 ≤ d →
      (∫ x : Vec3, (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2) =
        (4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)) +
        (4 * Real.pi * (2 * a + 2 * d)) ^ (-((3 : ℝ) / 2)) -
        2 * (4 * Real.pi * (2 * a + d)) ^ (-((3 : ℝ) / 2)) ∧
      (∫ x : Vec3, (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2) ≤
        (15 / 4 : ℝ) * (4 * Real.pi) ^ (-((3 : ℝ) / 2)) * d ^ 2 * (2 * a) ^ (-((7 : ℝ) / 2))) ∧
    (∀ D : ℝ, 0 < D → ∃ C_inc : ℝ, 0 < C_inc ∧ ∀ h : ℝ, 0 < h →
      (∫ r in Set.Ioo (0 : ℝ) h, Real.sqrt (∫ x : Vec3, (heatKernel3D (D * r) x) ^ 2)) +
      (∫ r in Set.Ioi h, Real.sqrt (∫ x : Vec3, (heatKernel3D (D * (r + h)) x - heatKernel3D (D * r) x) ^ 2)) ≤
        C_inc * h ^ ((1 : ℝ) / 4) ∧
      ∀ (φ : Vec3 → ℝ), Integrable φ volume → ∀ A : ℝ, 0 < A →
        (∫ r in Set.Ioo (0 : ℝ) h,
          Real.sqrt (∫ x : Vec3, (heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2)) +
        (∫ r in Set.Ioi h,
          Real.sqrt (∫ x : Vec3,
            (heatConv3D (D * (r + h)) (phiRescaled3D A φ) x -
             heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2)) ≤
          C_inc * (∫ z : Vec3, |φ z|) * h ^ ((1 : ℝ) / 4)) := by
  have hDiffBound : ∀ a d : ℝ, 0 < a → 0 ≤ d →
      (∫ x : Vec3, (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2) ≤
        (15 / 4 : ℝ) * (4 * Real.pi) ^ (-((3 : ℝ) / 2)) * d ^ 2 * (2 * a) ^ (-((7 : ℝ) / 2)) := by
    intro a d ha hd
    rw [(heatKernel3D_time_diff_L2_sq ha hd).2]
    have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
    rw [Real.mul_rpow h4pi.le (by positivity : (0 : ℝ) ≤ 2 * a),
      Real.mul_rpow h4pi.le (by positivity : (0 : ℝ) ≤ 2 * a + 2 * d),
      Real.mul_rpow h4pi.le (by positivity : (0 : ℝ) ≤ 2 * a + d)]
    have hFactor :
        (4 * Real.pi) ^ (-((3 : ℝ) / 2)) * (2 * a) ^ (-((3 : ℝ) / 2)) +
        (4 * Real.pi) ^ (-((3 : ℝ) / 2)) * (2 * a + 2 * d) ^ (-((3 : ℝ) / 2)) -
        2 * ((4 * Real.pi) ^ (-((3 : ℝ) / 2)) * (2 * a + d) ^ (-((3 : ℝ) / 2))) =
        (4 * Real.pi) ^ (-((3 : ℝ) / 2)) *
          ((2 * a) ^ (-((3 : ℝ) / 2)) + (2 * a + 2 * d) ^ (-((3 : ℝ) / 2)) -
            2 * (2 * a + d) ^ (-((3 : ℝ) / 2))) := by ring
    rw [hFactor]
    have hsd := second_diff_rpow_neg_three_halves (x := 2 * a) (d := d) (by positivity) hd
    have hmul := mul_le_mul_of_nonneg_left hsd (by positivity : (0 : ℝ) ≤ (4 * Real.pi) ^ (-((3 : ℝ) / 2)))
    linarith
  refine ⟨fun a b ha hb => (heatKernel3D_inner_unequal ha hb).2,
    fun a d ha hd => ⟨(heatKernel3D_time_diff_L2_sq ha hd).2, hDiffBound a d ha hd⟩, ?_⟩
  intro D hD
  set c₁ : ℝ := (8 * Real.pi * D) ^ (-((3 : ℝ) / 4))
  set c₂ : ℝ := Real.sqrt ((15 / 4 : ℝ) * (4 * Real.pi) ^ (-((3 : ℝ) / 2))) *
    D * (2 * D) ^ (-((7 : ℝ) / 4))
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by
    dsimp [c₂]
    have h15 : (0 : ℝ) < (15 / 4 : ℝ) * (4 * Real.pi) ^ (-((3 : ℝ) / 2)) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr h15) hD) (Real.rpow_pos_of_pos (by positivity) _)
  set C_inc : ℝ := 4 * c₁ + (4 / 3 : ℝ) * c₂
  have hCinc : 0 < C_inc := by dsimp [C_inc]; positivity
  refine ⟨C_inc, hCinc, fun h hh => ?_⟩
  -- Short-age integral ∫_0^h r^{-3/4} dr = 4 h^{1/4}
  have hr34_int : IntegrableOn (fun r : ℝ => r ^ (-((3 : ℝ) / 4))) (Set.Ioo (0 : ℝ) h) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -((3 : ℝ) / 4)))).mono_set
      Set.Ioo_subset_Ioc_self
  have hr34_val : (∫ r in Set.Ioo (0 : ℝ) h, r ^ (-((3 : ℝ) / 4))) = 4 * h ^ ((1 : ℝ) / 4) := by
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hh.le,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -((3 : ℝ) / 4)))]
    have hexp : -((3 : ℝ) / 4) + 1 = (1 : ℝ) / 4 := by norm_num
    rw [hexp, Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0), sub_zero]; ring
  -- Large-age integral ∫_h^∞ r^{-7/4} dr = (4/3) h^{-3/4}
  have hr74_int : IntegrableOn (fun r : ℝ => r ^ (-((7 : ℝ) / 4))) (Set.Ioi h) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : -((7 : ℝ) / 4) < -1) hh
  have hr74_val : h * (∫ r in Set.Ioi h, r ^ (-((7 : ℝ) / 4))) = (4 / 3 : ℝ) * h ^ ((1 : ℝ) / 4) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : -((7 : ℝ) / 4) < -1) hh]
    have h1 : h * (-(h ^ (-((7 : ℝ) / 4) + 1)) / (-((7 : ℝ) / 4) + 1)) =
        (4 / 3 : ℝ) * (h ^ (1 : ℝ) * h ^ (-((3 : ℝ) / 4))) := by
      rw [Real.rpow_one]
      have : -((7 : ℝ) / 4) + 1 = -((3 : ℝ) / 4) := by norm_num
      rw [this]; ring
    rw [h1, ← Real.rpow_add hh]; norm_num
  -- Pointwise bare kernel bounds on (0, h) and (h, ∞)
  have hBare_short_eq : ∀ r ∈ Set.Ioo (0 : ℝ) h,
      Real.sqrt (∫ x : Vec3, (heatKernel3D (D * r) x) ^ 2) = c₁ * r ^ (-((3 : ℝ) / 4)) := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    rw [(heatKernel3D_L2_sq (mul_pos hD hr_pos)).2, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity),
      show -((3 : ℝ) / 2) * ((1 : ℝ) / 2) = -((3 : ℝ) / 4) by norm_num,
      show 8 * Real.pi * (D * r) = (8 * Real.pi * D) * r by ring,
      Real.mul_rpow (by positivity) hr_pos.le]
  have hBare_long_le : ∀ r ∈ Set.Ioi h,
      Real.sqrt (∫ x : Vec3, (heatKernel3D (D * (r + h)) x - heatKernel3D (D * r) x) ^ 2) ≤
        (c₂ * h) * r ^ (-((7 : ℝ) / 4)) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hh hr
    have hEq : D * (r + h) = D * r + D * h := by ring
    rw [hEq]
    have hB := hDiffBound (D * r) (D * h) (mul_pos hD hr_pos) (mul_pos hD hh).le
    calc Real.sqrt (∫ x : Vec3, (heatKernel3D (D * r + D * h) x - heatKernel3D (D * r) x) ^ 2)
        ≤ Real.sqrt ((15 / 4 : ℝ) * (4 * Real.pi) ^ (-((3 : ℝ) / 2)) * (D * h) ^ 2 *
            (2 * (D * r)) ^ (-((7 : ℝ) / 2))) := Real.sqrt_le_sqrt hB
      _ = Real.sqrt ((15 / 4 : ℝ) * (4 * Real.pi) ^ (-((3 : ℝ) / 2))) *
          Real.sqrt ((D * h) ^ 2) * Real.sqrt ((2 * (D * r)) ^ (-((7 : ℝ) / 2))) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ = (c₂ * h) * r ^ (-((7 : ℝ) / 4)) := by
          have hs3 : Real.sqrt ((2 * (D * r)) ^ (-((7 : ℝ) / 2))) =
              (2 * D) ^ (-((7 : ℝ) / 4)) * r ^ (-((7 : ℝ) / 4)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
              show -((7 : ℝ) / 2) * ((1 : ℝ) / 2) = -((7 : ℝ) / 4) by norm_num,
              show 2 * (D * r) = (2 * D) * r by ring,
              Real.mul_rpow (by positivity) hr_pos.le]
          rw [Real.sqrt_sq (by positivity), hs3]
          dsimp only [c₂]; ring
  have hBare_short_val : (∫ r in Set.Ioo (0 : ℝ) h,
      Real.sqrt (∫ x : Vec3, (heatKernel3D (D * r) x) ^ 2)) = 4 * c₁ * h ^ ((1 : ℝ) / 4) := by
    rw [setIntegral_congr_fun measurableSet_Ioo hBare_short_eq, integral_const_mul, hr34_val]; ring
  have hBare_long_int : IntegrableOn (fun r : ℝ =>
      Real.sqrt (∫ x : Vec3, (heatKernel3D (D * (r + h)) x - heatKernel3D (D * r) x) ^ 2)) (Set.Ioi h) := by
    have hContOn : ContinuousOn (fun r : ℝ =>
        Real.sqrt ((4 * Real.pi * (2 * (D * r))) ^ (-((3 : ℝ) / 2)) +
          (4 * Real.pi * (2 * (D * r) + 2 * (D * h))) ^ (-((3 : ℝ) / 2)) -
          2 * (4 * Real.pi * (2 * (D * r) + D * h)) ^ (-((3 : ℝ) / 2)))) (Set.Ioi h) := by
      refine ContinuousOn.sqrt (((ContinuousOn.rpow_const ?_ fun r hr => Or.inl (by have := lt_trans hh hr; positivity)).add
        (ContinuousOn.rpow_const ?_ fun r hr => Or.inl (by have := lt_trans hh hr; positivity))).sub
        ((ContinuousOn.rpow_const ?_ fun r hr => Or.inl (by have := lt_trans hh hr; positivity)).const_mul 2))
      · fun_prop
      · fun_prop
      · fun_prop
    have hEqOn : Set.EqOn
        (fun r : ℝ => Real.sqrt (∫ x : Vec3, (heatKernel3D (D * (r + h)) x - heatKernel3D (D * r) x) ^ 2))
        (fun r : ℝ => Real.sqrt ((4 * Real.pi * (2 * (D * r))) ^ (-((3 : ℝ) / 2)) +
          (4 * Real.pi * (2 * (D * r) + 2 * (D * h))) ^ (-((3 : ℝ) / 2)) -
          2 * (4 * Real.pi * (2 * (D * r) + D * h)) ^ (-((3 : ℝ) / 2)))) (Set.Ioi h) := by
      intro r hr
      dsimp only
      have hEq : D * (r + h) = D * r + D * h := by ring
      rw [hEq, (heatKernel3D_time_diff_L2_sq (mul_pos hD (lt_trans hh hr)) (mul_pos hD hh).le).2]
    refine Integrable.mono' (hr74_int.const_mul (c₂ * h))
      ((hContOn.aestronglyMeasurable measurableSet_Ioi).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => (hEqOn hr).symm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hBare_long_le r hr
  have hBare_long_le_int : (∫ r in Set.Ioi h,
      Real.sqrt (∫ x : Vec3, (heatKernel3D (D * (r + h)) x - heatKernel3D (D * r) x) ^ 2)) ≤
      (4 / 3 : ℝ) * c₂ * h ^ ((1 : ℝ) / 4) := by
    have hM := setIntegral_mono_on hBare_long_int (hr74_int.const_mul (c₂ * h))
      measurableSet_Ioi hBare_long_le
    rw [integral_const_mul, mul_assoc c₂ h, hr74_val] at hM
    linarith
  refine ⟨by dsimp [C_inc]; linarith, fun φ hφ A hA => ?_⟩
  set L1 : ℝ := ∫ z : Vec3, |φ z|
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ => abs_nonneg _
  -- Measurability of r ↦ √(∫ (p_{Dr} * φ_A)²) on Ioo 0 h and difference on Ioi h
  have hConvMeasGen : ∀ (S : Set ℝ) (_hS : MeasurableSet S) (shift : ℝ),
      AEStronglyMeasurable
        (fun p : ℝ × Vec3 => heatConv3D (D * (p.1 + shift)) (phiRescaled3D A φ) p.2)
        ((volume.restrict S).prod volume) := by
    intro S _ shift
    let s : ℝ := (Real.sqrt A)⁻¹
    have hKerMeas : Measurable (fun q : (ℝ × Vec3) × Vec3 =>
        heatKernel3D (D * (q.1.1 + shift)) (q.1.2 - s • q.2)) := by
      unfold heatKernel3D
      have h1 : Measurable (fun q : (ℝ × Vec3) × Vec3 =>
          (4 * Real.pi * (D * (q.1.1 + shift))) ^ (-((3 : ℝ) / 2))) :=
        (measurable_const.mul (measurable_const.mul
          ((measurable_fst.comp measurable_fst).add measurable_const))).pow_const _
      have h2 : Measurable (fun q : (ℝ × Vec3) × Vec3 =>
          Real.exp (-(normSq3 (q.1.2 - s • q.2)) / (4 * (D * (q.1.1 + shift))))) :=
        Real.continuous_exp.measurable.comp
          ((continuous_normSq3.measurable.comp
            ((measurable_snd.comp measurable_fst).sub (measurable_snd.const_smul s))).neg.div
            (measurable_const.mul (measurable_const.mul
              ((measurable_fst.comp measurable_fst).add measurable_const))))
      exact h1.mul h2
    have hProd : AEStronglyMeasurable
        (fun q : (ℝ × Vec3) × Vec3 => heatKernel3D (D * (q.1.1 + shift)) (q.1.2 - s • q.2) * φ q.2)
        (((volume.restrict S).prod volume).prod volume) :=
      hKerMeas.aestronglyMeasurable.mul
        (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hEq : (fun p : ℝ × Vec3 => heatConv3D (D * (p.1 + shift)) (phiRescaled3D A φ) p.2) =
        fun p => ∫ z : Vec3, heatKernel3D (D * (p.1 + shift)) (p.2 - s • z) * φ z :=
      funext fun p => heatConv3D_rescaled_eq hA φ p.2
    rw [hEq]
    exact hProd.integral_prod_right'
  have hShortConvInt : IntegrableOn (fun r : ℝ =>
      Real.sqrt (∫ x : Vec3, (heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2)) (Set.Ioo (0 : ℝ) h) := by
    have hM := hConvMeasGen (Set.Ioo (0 : ℝ) h) measurableSet_Ioo 0
    simp only [add_zero] at hM
    refine Integrable.mono' (hr34_int.const_mul (c₁ * L1))
      (Real.continuous_sqrt.comp_aestronglyMeasurable (hM.pow 2).integral_prod_right') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := (heat_kernel_rescaled_L2_bound_proof (mul_pos hD hr.1) hA φ hφ).2
    have h2 : (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4)) = c₁ * r ^ (-((3 : ℝ) / 4)) := by
      rw [show 8 * Real.pi * (D * r) = (8 * Real.pi * D) * r by ring,
        Real.mul_rpow (by positivity) hr.1.le]
    rw [h2] at h1
    linarith [show c₁ * r ^ (-((3 : ℝ) / 4)) * L1 = c₁ * L1 * r ^ (-((3 : ℝ) / 4)) by ring]
  have hShortConvLe : (∫ r in Set.Ioo (0 : ℝ) h,
      Real.sqrt (∫ x : Vec3, (heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2)) ≤
      4 * c₁ * L1 * h ^ ((1 : ℝ) / 4) := by
    have hM := setIntegral_mono_on hShortConvInt (hr34_int.const_mul (c₁ * L1))
      measurableSet_Ioo fun r hr => by
        have h1 := (heat_kernel_rescaled_L2_bound_proof (mul_pos hD hr.1) hA φ hφ).2
        have h2 : (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4)) = c₁ * r ^ (-((3 : ℝ) / 4)) := by
          rw [show 8 * Real.pi * (D * r) = (8 * Real.pi * D) * r by ring,
            Real.mul_rpow (by positivity) hr.1.le]
        rw [h2] at h1
        linarith [show c₁ * r ^ (-((3 : ℝ) / 4)) * L1 = c₁ * L1 * r ^ (-((3 : ℝ) / 4)) by ring]
    rw [integral_const_mul, hr34_val] at hM
    linarith
  have hLongConvPt : ∀ r ∈ Set.Ioi h,
      Real.sqrt (∫ x : Vec3,
        (heatConv3D (D * (r + h)) (phiRescaled3D A φ) x -
         heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2) ≤
      (c₂ * L1 * h) * r ^ (-((7 : ℝ) / 4)) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hh hr
    have hEq : D * (r + h) = D * r + D * h := by ring
    have hC := (heatConv3D_time_diff_L2_le (mul_pos hD hr_pos) (mul_pos hD hh).le hA φ hφ).2
    have hRt : Real.sqrt (∫ x : Vec3,
        (heatConv3D (D * (r + h)) (phiRescaled3D A φ) x -
         heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2) ≤
        L1 * Real.sqrt (∫ x : Vec3, (heatKernel3D (D * (r + h)) x - heatKernel3D (D * r) x) ^ 2) := by
      rw [hEq]
      calc Real.sqrt _ ≤ Real.sqrt (L1 ^ 2 * ∫ x : Vec3, (heatKernel3D (D * r + D * h) x - heatKernel3D (D * r) x) ^ 2) :=
            Real.sqrt_le_sqrt hC
        _ = Real.sqrt (L1 ^ 2) * Real.sqrt _ := Real.sqrt_mul (sq_nonneg _) _
        _ = L1 * Real.sqrt _ := by rw [Real.sqrt_sq hL1_nn]
    have hB := mul_le_mul_of_nonneg_left (hBare_long_le r hr) hL1_nn
    linarith [show L1 * (c₂ * h * r ^ (-((7 : ℝ) / 4))) = (c₂ * L1 * h) * r ^ (-((7 : ℝ) / 4)) by ring]
  have hLongConvInt : IntegrableOn (fun r : ℝ =>
      Real.sqrt (∫ x : Vec3,
        (heatConv3D (D * (r + h)) (phiRescaled3D A φ) x -
         heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2)) (Set.Ioi h) := by
    have hM1 := hConvMeasGen (Set.Ioi h) measurableSet_Ioi h
    have hM0 := hConvMeasGen (Set.Ioi h) measurableSet_Ioi 0
    simp only [add_zero] at hM0
    refine Integrable.mono' (hr74_int.const_mul (c₂ * L1 * h))
      (Real.continuous_sqrt.comp_aestronglyMeasurable ((hM1.sub hM0).pow 2).integral_prod_right') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hLongConvPt r hr
  have hLongConvLe : (∫ r in Set.Ioi h,
      Real.sqrt (∫ x : Vec3,
        (heatConv3D (D * (r + h)) (phiRescaled3D A φ) x -
         heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2)) ≤
      (4 / 3 : ℝ) * c₂ * L1 * h ^ ((1 : ℝ) / 4) := by
    have hM := setIntegral_mono_on hLongConvInt (hr74_int.const_mul (c₂ * L1 * h))
      measurableSet_Ioi hLongConvPt
    rw [integral_const_mul, mul_assoc (c₂ * L1) h, hr74_val] at hM
    linarith
  dsimp only [C_inc]
  linarith

/-- Theorem 7.1: `|φ̂(k)|² ≤ (∫ |x| |φ(x)| dx)² |k|²` for `φ ∈ L¹(ℝ³)` with integral zero and finite first moment. -/
theorem mean_zero_fourier_first_moment_bound
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hMeanZero : (∫ x : Vec3, φ x) = 0)
    (hFirstMom : Integrable (fun x : Vec3 => norm3 x * |φ x|) volume) (k : Vec3) :
    ‖∫ x : Vec3, Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)‖ ^ 2 ≤
      (∫ x : Vec3, norm3 x * |φ x|) ^ 2 * normSq3 k := by
  have hSub : (∫ x : Vec3, Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)) =
      ∫ x : Vec3, (Complex.exp (-(Complex.I * (dot3 k x : ℂ))) - 1) * (φ x : ℂ) := by
    have hdot_cont : Continuous (fun x : Vec3 => dot3 k x) := by
      have : (fun x : Vec3 => dot3 k x) = fun x => k 0 * x 0 + k 1 * x 1 + k 2 * x 2 := by
        funext x; simp [dot3, Fin.sum_univ_three]
      rw [this]; fun_prop
    have hExpCont : Continuous (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ)))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot_cont)).neg
    have h1 : Integrable (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)) volume := by
      refine Integrable.mono' hφ.norm
        (hExpCont.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable))
        (ae_of_all _ fun x => ?_)
      rw [norm_mul, show -(Complex.I * (dot3 k x : ℂ)) = ((-dot3 k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have h2 : Integrable (fun x : Vec3 => (φ x : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hφ
    have hEq : (fun x : Vec3 => (Complex.exp (-(Complex.I * (dot3 k x : ℂ))) - 1) * (φ x : ℂ)) =
        fun x => Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ) - (φ x : ℂ) := by
      funext x; ring
    have hInt0 : (∫ x : Vec3, (φ x : ℂ)) = 0 := by
      change (∫ x : Vec3, Complex.ofRealCLM (φ x)) = 0
      rw [Complex.ofRealCLM.integral_comp_comm hφ, hMeanZero, map_zero]
    rw [hEq, integral_sub h1 h2, hInt0, sub_zero]
  have hCS3 : ∀ x : Vec3, |dot3 k x| ≤ norm3 k * norm3 x := by
    intro x
    have hsq : (dot3 k x) ^ 2 ≤ normSq3 k * normSq3 x := by
      simp only [normSq3, dot3, Fin.sum_univ_three]
      nlinarith [sq_nonneg (k 0 * x 1 - k 1 * x 0), sq_nonneg (k 0 * x 2 - k 2 * x 0),
        sq_nonneg (k 1 * x 2 - k 2 * x 1)]
    calc |dot3 k x| = Real.sqrt ((dot3 k x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (normSq3 k * normSq3 x) := Real.sqrt_le_sqrt hsq
      _ = norm3 k * norm3 x := Real.sqrt_mul (normSq3_nonneg' k) _
  have hExpSub1 : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
    intro θ
    have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I]
      simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
        mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
        Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
      have hsc := Real.sin_sq_add_cos_sq θ
      have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at h
        nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
      nlinarith
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have habs : 2 * |Real.sin (θ / 2)| ≤ |θ| := by
      rw [abs_div, abs_of_pos h2pos] at hsin; linarith
    calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
        = Real.sqrt (‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt ((2 * Real.sin (θ / 2)) ^ 2) := by rw [hsq]
      _ = |2 * Real.sin (θ / 2)| := Real.sqrt_sq_eq_abs _
      _ = 2 * |Real.sin (θ / 2)| := by rw [abs_mul, abs_of_pos h2pos]
      _ ≤ |θ| := habs
  have hNormLe : ‖∫ x : Vec3, Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)‖ ≤
      norm3 k * ∫ x : Vec3, norm3 x * |φ x| := by
    rw [hSub, ← integral_const_mul]
    have hPt : ∀ x : Vec3,
        ‖(Complex.exp (-(Complex.I * (dot3 k x : ℂ))) - 1) * (φ x : ℂ)‖ ≤
          norm3 k * (norm3 x * |φ x|) := by
      intro x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp : ‖Complex.exp (-(Complex.I * (dot3 k x : ℂ))) - 1‖ ≤ |dot3 k x| := by
        have hrew : -(Complex.I * (dot3 k x : ℂ)) = ((-dot3 k x : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hrew]
        simpa [abs_neg] using hExpSub1 (-(dot3 k x))
      have h1 := le_trans hexp (hCS3 x)
      calc ‖Complex.exp (-(Complex.I * (dot3 k x : ℂ))) - 1‖ * |φ x|
          ≤ (norm3 k * norm3 x) * |φ x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ = norm3 k * (norm3 x * |φ x|) := by ring
    have hdot_cont : Continuous (fun x : Vec3 => dot3 k x) := by
      have h : (fun x : Vec3 => dot3 k x) = fun x => k 0 * x 0 + k 1 * x 1 + k 2 * x 2 := by
        funext x; simp [dot3, Fin.sum_univ_three]
      rw [h]; fun_prop
    exact le_trans (norm_integral_le_integral_norm _)
      (integral_mono
        (Integrable.mono' (hFirstMom.const_mul (norm3 k))
          (((Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp hdot_cont)).neg).sub
            continuous_const).aestronglyMeasurable.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable)).norm
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hPt x))
        (hFirstMom.const_mul (norm3 k)) hPt)
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNormLe 2
  rw [mul_pow, show (norm3 k) ^ 2 = normSq3 k from Real.sq_sqrt (normSq3_nonneg' k)] at hSq
  linarith

/-- Theorem 7.1, decay of `e^{Dr Δ} φ` in `L²`, written with a function `phiHatSq` in place of `|φ̂|²`. If `phiHatSq` is
nonnegative and integrable and `phiHatSq(k) ≤ C₀ |k|²`, the norm is at most `C (1 + r)^{-5/4}`. -/
theorem mean_zero_heat_decay_L2_proof
    {D C₀ : ℝ} (hD : 0 < D) (hC₀ : 0 ≤ C₀)
    (phiHatSq : Vec3 → ℝ)
    (hNonneg : ∀ k : Vec3, 0 ≤ phiHatSq k)
    (hInt : Integrable phiHatSq volume)
    (hZeroOrder : ∀ k : Vec3, phiHatSq k ≤ C₀ * normSq3 k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, 0 ≤ r →
        Integrable (fun k : Vec3 => phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) volume ∧
        Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤
          C * (1 + r) ^ (-((5 : ℝ) / 4)) := by
  set I₀ : ℝ := ∫ k : Vec3, phiHatSq k
  have hI₀ : 0 ≤ I₀ := integral_nonneg hNonneg
  set K_hi : ℝ := C₀ * (2 / (2 * D)) * (2 * Real.pi / (2 * D)) ^ ((3 : ℝ) / 2)
  have hKhi : 0 ≤ K_hi := by dsimp [K_hi]; positivity
  set M_sq : ℝ := (2 * Real.pi) ^ (-(3 : ℝ)) * (2 : ℝ) ^ ((5 : ℝ) / 2) * (I₀ + K_hi)
  have hMsq : 0 ≤ M_sq := by dsimp [M_sq]; positivity
  refine ⟨Real.sqrt M_sq, Real.sqrt_nonneg _, fun r hr => ?_⟩
  have hexp_le1 : ∀ k : Vec3, Real.exp (-(2 * D * r * normSq3 k)) ≤ 1 := fun k =>
    Real.exp_le_one_iff.mpr (by have := normSq3_nonneg' k; nlinarith [mul_nonneg hD.le hr])
  have hProdInt : Integrable (fun k : Vec3 => phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) volume := by
    refine Integrable.mono' hInt
      (hInt.aestronglyMeasurable.mul
        (Real.continuous_exp.comp (continuous_normSq3.const_mul (2 * D * r)).neg).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hNonneg k) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (hNonneg k) (hexp_le1 k)
  refine ⟨hProdInt, ?_⟩
  have hBound : (2 * Real.pi) ^ (-(3 : ℝ)) *
      (∫ k : Vec3, phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤
      M_sq * (1 + r) ^ (-((5 : ℝ) / 2)) := by
    by_cases hr1 : r ≤ 1
    · have hIntLe : (∫ k : Vec3, phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤ I₀ :=
        integral_mono hProdInt hInt fun k => mul_le_of_le_one_right (hNonneg k) (hexp_le1 k)
      have h1pr : (1 + r) ^ ((5 : ℝ) / 2) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have hInv : (1 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + r) ^ (-((5 : ℝ) / 2)) := by
        rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + r), ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos (by linarith) _)]
        exact h1pr
      have hStep : I₀ ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((5 : ℝ) / 2)) := by
        calc I₀ = I₀ * 1 := (mul_one _).symm
          _ ≤ (I₀ + K_hi) * ((2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + r) ^ (-((5 : ℝ) / 2))) :=
              mul_le_mul (by linarith) hInv zero_le_one (by linarith)
          _ = (2 : ℝ) ^ ((5 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((5 : ℝ) / 2)) := by ring
      calc (2 * Real.pi) ^ (-(3 : ℝ)) * (∫ k : Vec3, phiHatSq k * Real.exp (-(2 * D * r * normSq3 k)))
          ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * I₀ := mul_le_mul_of_nonneg_left hIntLe (by positivity)
        _ ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * ((2 : ℝ) ^ ((5 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((5 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left hStep (by positivity)
        _ = M_sq * (1 + r) ^ (-((5 : ℝ) / 2)) := by dsimp [M_sq]; ring
    · have hr_gt1 : 1 < r := not_le.mp hr1
      have hr_pos : 0 < r := by linarith
      set c : ℝ := 2 * D * r
      have hc : 0 < c := by dsimp [c]; positivity
      have hPt : ∀ k : Vec3, phiHatSq k * Real.exp (-(c * normSq3 k)) ≤
          (C₀ * (2 / c)) * Real.exp (-((c / 2) * normSq3 k)) := by
        intro k
        have h1 : (c / 2) * normSq3 k ≤ Real.exp ((c / 2) * normSq3 k) := by
          linarith [Real.add_one_le_exp ((c / 2) * normSq3 k)]
        have h2 : normSq3 k ≤ (2 / c) * Real.exp ((c / 2) * normSq3 k) := by
          have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / c)
          have hEq : (2 / c) * ((c / 2) * normSq3 k) = normSq3 k := by field_simp [hc.ne']
          linarith
        have h3 : phiHatSq k ≤ C₀ * ((2 / c) * Real.exp ((c / 2) * normSq3 k)) :=
          le_trans (hZeroOrder k) (mul_le_mul_of_nonneg_left h2 hC₀)
        have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(c * normSq3 k))).le
        have hexp : Real.exp ((c / 2) * normSq3 k) * Real.exp (-(c * normSq3 k)) =
            Real.exp (-((c / 2) * normSq3 k)) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith [show C₀ * ((2 / c) * Real.exp ((c / 2) * normSq3 k)) * Real.exp (-(c * normSq3 k)) =
          (C₀ * (2 / c)) * Real.exp (-((c / 2) * normSq3 k)) by rw [mul_assoc, mul_assoc, hexp]; ring]
      have hGauss := integral3D_exp_neg_c_normSq3 (c := c / 2) (by positivity)
      have hIntLe : (∫ k : Vec3, phiHatSq k * Real.exp (-(c * normSq3 k))) ≤
          (C₀ * (2 / c)) * (Real.pi / (c / 2)) ^ ((3 : ℝ) / 2) := by
        have h1 := integral_mono hProdInt (hGauss.1.const_mul (C₀ * (2 / c))) hPt
        rwa [integral_const_mul, hGauss.2] at h1
      have hPowSplit : (C₀ * (2 / c)) * (Real.pi / (c / 2)) ^ ((3 : ℝ) / 2) =
          K_hi * r ^ (-((5 : ℝ) / 2)) := by
        dsimp only [c, K_hi]
        have hdiv1 : 2 / (2 * D * r) = (2 / (2 * D)) * r⁻¹ := by field_simp [hD.ne', hr_pos.ne']
        have hdiv2 : Real.pi / (2 * D * r / 2) = (2 * Real.pi / (2 * D)) * r⁻¹ := by
          field_simp [hD.ne', hr_pos.ne']
        rw [hdiv1, hdiv2, Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
        have hrmul : r⁻¹ * r ^ (-((3 : ℝ) / 2)) = r ^ (-((5 : ℝ) / 2)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hr_pos]; congr 1; norm_num
        calc C₀ * ((2 / (2 * D)) * r⁻¹) * ((2 * Real.pi / (2 * D)) ^ ((3 : ℝ) / 2) * r ^ (-((3 : ℝ) / 2)))
            = C₀ * (2 / (2 * D)) * (2 * Real.pi / (2 * D)) ^ ((3 : ℝ) / 2) * (r⁻¹ * r ^ (-((3 : ℝ) / 2))) := by ring
          _ = C₀ * (2 / (2 * D)) * (2 * Real.pi / (2 * D)) ^ ((3 : ℝ) / 2) * r ^ (-((5 : ℝ) / 2)) := by rw [hrmul]
      have h1pr : (1 + r) ^ ((5 : ℝ) / 2) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) * r ^ ((5 : ℝ) / 2) := by
        rw [← Real.mul_rpow (by norm_num) hr_pos.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have hr_vs_1pr : r ^ (-((5 : ℝ) / 2)) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + r) ^ (-((5 : ℝ) / 2)) := by
        have h1pr_pos : 0 < (1 + r) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
        have hr_pow_pos : 0 < r ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hr_pos _
        rw [Real.rpow_neg hr_pos.le, Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + r),
          ← div_eq_mul_inv, le_div_iff₀ h1pr_pos, inv_mul_le_iff₀ hr_pow_pos]
        linarith [h1pr]
      have hStep : K_hi * r ^ (-((5 : ℝ) / 2)) ≤
          (2 : ℝ) ^ ((5 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((5 : ℝ) / 2)) := by
        calc K_hi * r ^ (-((5 : ℝ) / 2))
            ≤ (I₀ + K_hi) * ((2 : ℝ) ^ ((5 : ℝ) / 2) * (1 + r) ^ (-((5 : ℝ) / 2))) :=
              mul_le_mul (by linarith) hr_vs_1pr (by positivity) (by linarith)
          _ = (2 : ℝ) ^ ((5 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((5 : ℝ) / 2)) := by ring
      calc (2 * Real.pi) ^ (-(3 : ℝ)) * (∫ k : Vec3, phiHatSq k * Real.exp (-(2 * D * r * normSq3 k)))
          ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * (K_hi * r ^ (-((5 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left (by rw [← hPowSplit]; exact hIntLe) (by positivity)
        _ ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * ((2 : ℝ) ^ ((5 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((5 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left hStep (by positivity)
        _ = M_sq * (1 + r) ^ (-((5 : ℝ) / 2)) := by dsimp [M_sq]; ring
  calc Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, phiHatSq k * Real.exp (-(2 * D * r * normSq3 k)))
      ≤ Real.sqrt (M_sq * (1 + r) ^ (-((5 : ℝ) / 2))) := Real.sqrt_le_sqrt hBound
    _ = Real.sqrt M_sq * Real.sqrt ((1 + r) ^ (-((5 : ℝ) / 2))) := Real.sqrt_mul hMsq _
    _ = Real.sqrt M_sq * (1 + r) ^ (-((5 : ℝ) / 4)) := by
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + r)]
        congr 1; norm_num

/-- Theorem 7.1, decay of `Δ e^{Dr Δ} φ` in `L²`, written with a function `phiHatSq` in place of `|φ̂|²`. If `phiHatSq` is
nonnegative and bounded and `|k|⁴ phiHatSq` is integrable, the norm is at most `C (1 + r)^{-7/4}`. If also
`phiHatSq(k) ≤ C₀ |k|²`, it is at most `C (1 + r)^{-9/4}`. -/
theorem laplacian_heat_decay_L2_proof
    {D M : ℝ} (hD : 0 < D) (hM : 0 ≤ M)
    (phiHatSq : Vec3 → ℝ)
    (hNonneg : ∀ k : Vec3, 0 ≤ phiHatSq k)
    (hBound : ∀ k : Vec3, phiHatSq k ≤ M)
    (hIntLap : Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * phiHatSq k) volume) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) volume ∧
      Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤
        C * (1 + r) ^ (-((7 : ℝ) / 4))) ∧
    (∀ C₀ : ℝ, 0 ≤ C₀ → (∀ k : Vec3, phiHatSq k ≤ C₀ * normSq3 k) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ r : ℝ, 0 ≤ r →
        Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤
          C' * (1 + r) ^ (-((9 : ℝ) / 4))) := by
  set I₀ : ℝ := ∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun k => mul_nonneg (sq_nonneg _) (hNonneg k)
  have hProdInt : ∀ r : ℝ, 0 ≤ r →
      Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) volume := by
    intro r hr
    refine Integrable.mono' hIntLap
      (hIntLap.aestronglyMeasurable.mul
        (Real.continuous_exp.comp (continuous_normSq3.const_mul (2 * D * r)).neg).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    have hnn : 0 ≤ (normSq3 k) ^ 2 * phiHatSq k := mul_nonneg (sq_nonneg _) (hNonneg k)
    have hexp : Real.exp (-(2 * D * r * normSq3 k)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := normSq3_nonneg' k; nlinarith [mul_nonneg hD.le hr])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right hnn hexp
  constructor
  · set K_hi : ℝ := M * (16 / (2 * D) ^ 2) * (2 * Real.pi / (2 * D)) ^ ((3 : ℝ) / 2)
    have hKhi : 0 ≤ K_hi := by dsimp [K_hi]; positivity
    set M_sq : ℝ := (2 * Real.pi) ^ (-(3 : ℝ)) * (2 : ℝ) ^ ((7 : ℝ) / 2) * (I₀ + K_hi)
    have hMsq : 0 ≤ M_sq := by dsimp [M_sq]; positivity
    refine ⟨Real.sqrt M_sq, Real.sqrt_nonneg _, fun r hr => ⟨hProdInt r hr, ?_⟩⟩
    have hB : (2 * Real.pi) ^ (-(3 : ℝ)) *
        (∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤
        M_sq * (1 + r) ^ (-((7 : ℝ) / 2)) := by
      by_cases hr1 : r ≤ 1
      · have hIntLe : (∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤ I₀ :=
          integral_mono (hProdInt r hr) hIntLap fun k =>
            mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hNonneg k))
              (Real.exp_le_one_iff.mpr (by have := normSq3_nonneg' k; nlinarith [mul_nonneg hD.le hr]))
        have hInv : (1 : ℝ) ≤ (2 : ℝ) ^ ((7 : ℝ) / 2) * (1 + r) ^ (-((7 : ℝ) / 2)) := by
          rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + r), ← div_eq_mul_inv,
            one_le_div (Real.rpow_pos_of_pos (by linarith) _)]
          exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        have hStep : I₀ ≤ (2 : ℝ) ^ ((7 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((7 : ℝ) / 2)) := by
          calc I₀ = I₀ * 1 := (mul_one _).symm
            _ ≤ (I₀ + K_hi) * ((2 : ℝ) ^ ((7 : ℝ) / 2) * (1 + r) ^ (-((7 : ℝ) / 2))) :=
                mul_le_mul (by linarith) hInv zero_le_one (by linarith)
            _ = (2 : ℝ) ^ ((7 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((7 : ℝ) / 2)) := by ring
        calc (2 * Real.pi) ^ (-(3 : ℝ)) * _
            ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * I₀ := mul_le_mul_of_nonneg_left hIntLe (by positivity)
          _ ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * ((2 : ℝ) ^ ((7 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((7 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hStep (by positivity)
          _ = M_sq * (1 + r) ^ (-((7 : ℝ) / 2)) := by dsimp [M_sq]; ring
      · have hr_gt1 : 1 < r := not_le.mp hr1
        have hr_pos : 0 < r := by linarith
        set c : ℝ := 2 * D * r
        have hc : 0 < c := by dsimp [c]; positivity
        have hPt : ∀ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(c * normSq3 k)) ≤
            (M * (16 / c ^ 2)) * Real.exp (-((c / 2) * normSq3 k)) := by
          intro k
          set u : ℝ := (c / 2) * normSq3 k
          have hu_nn : 0 ≤ u := mul_nonneg (by positivity) (normSq3_nonneg' k)
          have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
          have h2 : u ^ 2 ≤ 4 * Real.exp u := by
            have hsq := pow_le_pow_left₀ (by positivity) h1 2
            rw [div_pow, ← Real.exp_nat_mul] at hsq
            have h2u : (2 : ℕ) * (u / 2) = u := by push_cast; ring
            rw [h2u] at hsq; linarith
          have h3 : (normSq3 k) ^ 2 ≤ (16 / c ^ 2) * Real.exp ((c / 2) * normSq3 k) := by
            have hu_sq : u ^ 2 = (c ^ 2 / 4) * (normSq3 k) ^ 2 := by dsimp [u]; ring
            rw [hu_sq] at h2
            have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 / c ^ 2)
            have hEq : (4 / c ^ 2) * ((c ^ 2 / 4) * (normSq3 k) ^ 2) = (normSq3 k) ^ 2 := by field_simp [hc.ne']
            linarith [show (4 / c ^ 2) * (4 * Real.exp ((c / 2) * normSq3 k)) =
              (16 / c ^ 2) * Real.exp ((c / 2) * normSq3 k) by ring]
          have h4 : (normSq3 k) ^ 2 * phiHatSq k ≤ (M * (16 / c ^ 2)) * Real.exp ((c / 2) * normSq3 k) := by
            have hm := mul_le_mul h3 (hBound k) (hNonneg k) (by positivity)
            linarith [show (16 / c ^ 2) * Real.exp ((c / 2) * normSq3 k) * M =
              (M * (16 / c ^ 2)) * Real.exp ((c / 2) * normSq3 k) by ring]
          have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(c * normSq3 k))).le
          have hexp : Real.exp ((c / 2) * normSq3 k) * Real.exp (-(c * normSq3 k)) =
              Real.exp (-((c / 2) * normSq3 k)) := by rw [← Real.exp_add]; congr 1; ring
          linarith [show (M * (16 / c ^ 2)) * Real.exp ((c / 2) * normSq3 k) * Real.exp (-(c * normSq3 k)) =
            (M * (16 / c ^ 2)) * Real.exp (-((c / 2) * normSq3 k)) by rw [mul_assoc, hexp]]
        have hGauss := integral3D_exp_neg_c_normSq3 (c := c / 2) (by positivity)
        have hIntLe : (∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(c * normSq3 k))) ≤
            (M * (16 / c ^ 2)) * (Real.pi / (c / 2)) ^ ((3 : ℝ) / 2) := by
          have h1 := integral_mono (hProdInt r hr) (hGauss.1.const_mul (M * (16 / c ^ 2))) hPt
          rwa [integral_const_mul, hGauss.2] at h1
        have hPowSplit : (M * (16 / c ^ 2)) * (Real.pi / (c / 2)) ^ ((3 : ℝ) / 2) =
            K_hi * r ^ (-((7 : ℝ) / 2)) := by
          dsimp only [c, K_hi]
          have hdiv1 : 16 / (2 * D * r) ^ 2 = (16 / (2 * D) ^ 2) * r ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg hr_pos.le, Real.rpow_two]; field_simp [hD.ne', hr_pos.ne']
          have hdiv2 : Real.pi / (2 * D * r / 2) = (2 * Real.pi / (2 * D)) * r⁻¹ := by
            field_simp [hD.ne', hr_pos.ne']
          rw [hdiv1, hdiv2, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
          have hrmul : r ^ (-(2 : ℝ)) * r ^ (-((3 : ℝ) / 2)) = r ^ (-((7 : ℝ) / 2)) := by
            rw [← Real.rpow_add hr_pos]; congr 1; norm_num
          calc M * ((16 / (2 * D) ^ 2) * r ^ (-(2 : ℝ))) *
                ((2 * Real.pi / (2 * D)) ^ ((3 : ℝ) / 2) * r ^ (-((3 : ℝ) / 2)))
              = M * (16 / (2 * D) ^ 2) * (2 * Real.pi / (2 * D)) ^ ((3 : ℝ) / 2) *
                (r ^ (-(2 : ℝ)) * r ^ (-((3 : ℝ) / 2))) := by ring
            _ = _ := by rw [hrmul]
        have hr_vs_1pr : r ^ (-((7 : ℝ) / 2)) ≤ (2 : ℝ) ^ ((7 : ℝ) / 2) * (1 + r) ^ (-((7 : ℝ) / 2)) := by
          have h1pr : (1 + r) ^ ((7 : ℝ) / 2) ≤ (2 : ℝ) ^ ((7 : ℝ) / 2) * r ^ ((7 : ℝ) / 2) := by
            rw [← Real.mul_rpow (by norm_num) hr_pos.le]
            exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
          rw [Real.rpow_neg hr_pos.le, Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + r),
            ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _),
            inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
          linarith [h1pr]
        have hStep : K_hi * r ^ (-((7 : ℝ) / 2)) ≤
            (2 : ℝ) ^ ((7 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((7 : ℝ) / 2)) := by
          calc K_hi * r ^ (-((7 : ℝ) / 2))
              ≤ (I₀ + K_hi) * ((2 : ℝ) ^ ((7 : ℝ) / 2) * (1 + r) ^ (-((7 : ℝ) / 2))) :=
                mul_le_mul (by linarith) hr_vs_1pr (by positivity) (by linarith)
            _ = (2 : ℝ) ^ ((7 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((7 : ℝ) / 2)) := by ring
        calc (2 * Real.pi) ^ (-(3 : ℝ)) * _
            ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * (K_hi * r ^ (-((7 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left (by rw [← hPowSplit]; exact hIntLe) (by positivity)
          _ ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * ((2 : ℝ) ^ ((7 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((7 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hStep (by positivity)
          _ = M_sq * (1 + r) ^ (-((7 : ℝ) / 2)) := by dsimp [M_sq]; ring
    calc Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * _)
        ≤ Real.sqrt (M_sq * (1 + r) ^ (-((7 : ℝ) / 2))) := Real.sqrt_le_sqrt hB
      _ = Real.sqrt M_sq * Real.sqrt ((1 + r) ^ (-((7 : ℝ) / 2))) := Real.sqrt_mul hMsq _
      _ = Real.sqrt M_sq * (1 + r) ^ (-((7 : ℝ) / 4)) := by
          congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + r)]
          congr 1; norm_num
  · intro C₀ hC₀ hZeroOrder
    set K_hi : ℝ := C₀ * (216 / (2 * D) ^ 3) * (2 * Real.pi / (2 * D)) ^ ((3 : ℝ) / 2)
    have hKhi : 0 ≤ K_hi := by dsimp [K_hi]; positivity
    set M_sq : ℝ := (2 * Real.pi) ^ (-(3 : ℝ)) * (2 : ℝ) ^ ((9 : ℝ) / 2) * (I₀ + K_hi)
    have hMsq : 0 ≤ M_sq := by dsimp [M_sq]; positivity
    refine ⟨Real.sqrt M_sq, Real.sqrt_nonneg _, fun r hr => ?_⟩
    have hB : (2 * Real.pi) ^ (-(3 : ℝ)) *
        (∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤
        M_sq * (1 + r) ^ (-((9 : ℝ) / 2)) := by
      by_cases hr1 : r ≤ 1
      · have hIntLe : (∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤ I₀ :=
          integral_mono (hProdInt r hr) hIntLap fun k =>
            mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hNonneg k))
              (Real.exp_le_one_iff.mpr (by have := normSq3_nonneg' k; nlinarith [mul_nonneg hD.le hr]))
        have hInv : (1 : ℝ) ≤ (2 : ℝ) ^ ((9 : ℝ) / 2) * (1 + r) ^ (-((9 : ℝ) / 2)) := by
          rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + r), ← div_eq_mul_inv,
            one_le_div (Real.rpow_pos_of_pos (by linarith) _)]
          exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        have hStep : I₀ ≤ (2 : ℝ) ^ ((9 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((9 : ℝ) / 2)) := by
          calc I₀ = I₀ * 1 := (mul_one _).symm
            _ ≤ (I₀ + K_hi) * ((2 : ℝ) ^ ((9 : ℝ) / 2) * (1 + r) ^ (-((9 : ℝ) / 2))) :=
                mul_le_mul (by linarith) hInv zero_le_one (by linarith)
            _ = (2 : ℝ) ^ ((9 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((9 : ℝ) / 2)) := by ring
        calc (2 * Real.pi) ^ (-(3 : ℝ)) * _
            ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * I₀ := mul_le_mul_of_nonneg_left hIntLe (by positivity)
          _ ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * ((2 : ℝ) ^ ((9 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((9 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hStep (by positivity)
          _ = M_sq * (1 + r) ^ (-((9 : ℝ) / 2)) := by dsimp [M_sq]; ring
      · have hr_gt1 : 1 < r := not_le.mp hr1
        have hr_pos : 0 < r := by linarith
        set c : ℝ := 2 * D * r
        have hc : 0 < c := by dsimp [c]; positivity
        have hPt : ∀ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(c * normSq3 k)) ≤
            (C₀ * (216 / c ^ 3)) * Real.exp (-((c / 2) * normSq3 k)) := by
          intro k
          set u : ℝ := (c / 2) * normSq3 k
          have hu_nn : 0 ≤ u := mul_nonneg (by positivity) (normSq3_nonneg' k)
          have h1 : u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
          have h2 : u ^ 3 ≤ 27 * Real.exp u := by
            have hcb := pow_le_pow_left₀ (by positivity) h1 3
            rw [div_pow, ← Real.exp_nat_mul] at hcb
            have h3u : (3 : ℕ) * (u / 3) = u := by push_cast; ring
            rw [h3u] at hcb; linarith
          have h3 : (normSq3 k) ^ 3 ≤ (216 / c ^ 3) * Real.exp ((c / 2) * normSq3 k) := by
            have hu_cb : u ^ 3 = (c ^ 3 / 8) * (normSq3 k) ^ 3 := by dsimp [u]; ring
            rw [hu_cb] at h2
            have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 / c ^ 3)
            have hEq : (8 / c ^ 3) * ((c ^ 3 / 8) * (normSq3 k) ^ 3) = (normSq3 k) ^ 3 := by field_simp [hc.ne']
            linarith [show (8 / c ^ 3) * (27 * Real.exp ((c / 2) * normSq3 k)) =
              (216 / c ^ 3) * Real.exp ((c / 2) * normSq3 k) by ring]
          have h4 : (normSq3 k) ^ 2 * phiHatSq k ≤ (C₀ * (216 / c ^ 3)) * Real.exp ((c / 2) * normSq3 k) := by
            have hzo := mul_le_mul_of_nonneg_left (hZeroOrder k) (sq_nonneg (normSq3 k))
            have hcb_eq : (normSq3 k) ^ 2 * (C₀ * normSq3 k) = C₀ * (normSq3 k) ^ 3 := by ring
            rw [hcb_eq] at hzo
            have hm := mul_le_mul_of_nonneg_left h3 hC₀
            linarith [show C₀ * ((216 / c ^ 3) * Real.exp ((c / 2) * normSq3 k)) =
              (C₀ * (216 / c ^ 3)) * Real.exp ((c / 2) * normSq3 k) by ring]
          have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(c * normSq3 k))).le
          have hexp : Real.exp ((c / 2) * normSq3 k) * Real.exp (-(c * normSq3 k)) =
              Real.exp (-((c / 2) * normSq3 k)) := by rw [← Real.exp_add]; congr 1; ring
          linarith [show (C₀ * (216 / c ^ 3)) * Real.exp ((c / 2) * normSq3 k) * Real.exp (-(c * normSq3 k)) =
            (C₀ * (216 / c ^ 3)) * Real.exp (-((c / 2) * normSq3 k)) by rw [mul_assoc, hexp]]
        have hGauss := integral3D_exp_neg_c_normSq3 (c := c / 2) (by positivity)
        have hIntLe : (∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(c * normSq3 k))) ≤
            (C₀ * (216 / c ^ 3)) * (Real.pi / (c / 2)) ^ ((3 : ℝ) / 2) := by
          have h1 := integral_mono (hProdInt r hr) (hGauss.1.const_mul (C₀ * (216 / c ^ 3))) hPt
          rwa [integral_const_mul, hGauss.2] at h1
        have hPowSplit : (C₀ * (216 / c ^ 3)) * (Real.pi / (c / 2)) ^ ((3 : ℝ) / 2) =
            K_hi * r ^ (-((9 : ℝ) / 2)) := by
          dsimp only [c, K_hi]
          have hdiv1 : 216 / (2 * D * r) ^ 3 = (216 / (2 * D) ^ 3) * r ^ (-(3 : ℝ)) := by
            rw [Real.rpow_neg hr_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            field_simp [hD.ne', hr_pos.ne']
          have hdiv2 : Real.pi / (2 * D * r / 2) = (2 * Real.pi / (2 * D)) * r⁻¹ := by
            field_simp [hD.ne', hr_pos.ne']
          rw [hdiv1, hdiv2, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
          have hrmul : r ^ (-(3 : ℝ)) * r ^ (-((3 : ℝ) / 2)) = r ^ (-((9 : ℝ) / 2)) := by
            rw [← Real.rpow_add hr_pos]; congr 1; norm_num
          calc C₀ * ((216 / (2 * D) ^ 3) * r ^ (-(3 : ℝ))) *
                ((2 * Real.pi / (2 * D)) ^ ((3 : ℝ) / 2) * r ^ (-((3 : ℝ) / 2)))
              = C₀ * (216 / (2 * D) ^ 3) * (2 * Real.pi / (2 * D)) ^ ((3 : ℝ) / 2) *
                (r ^ (-(3 : ℝ)) * r ^ (-((3 : ℝ) / 2))) := by ring
            _ = _ := by rw [hrmul]
        have hr_vs_1pr : r ^ (-((9 : ℝ) / 2)) ≤ (2 : ℝ) ^ ((9 : ℝ) / 2) * (1 + r) ^ (-((9 : ℝ) / 2)) := by
          have h1pr : (1 + r) ^ ((9 : ℝ) / 2) ≤ (2 : ℝ) ^ ((9 : ℝ) / 2) * r ^ ((9 : ℝ) / 2) := by
            rw [← Real.mul_rpow (by norm_num) hr_pos.le]
            exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
          rw [Real.rpow_neg hr_pos.le, Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 + r),
            ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _),
            inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)]
          linarith [h1pr]
        have hStep : K_hi * r ^ (-((9 : ℝ) / 2)) ≤
            (2 : ℝ) ^ ((9 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((9 : ℝ) / 2)) := by
          calc K_hi * r ^ (-((9 : ℝ) / 2))
              ≤ (I₀ + K_hi) * ((2 : ℝ) ^ ((9 : ℝ) / 2) * (1 + r) ^ (-((9 : ℝ) / 2))) :=
                mul_le_mul (by linarith) hr_vs_1pr (by positivity) (by linarith)
            _ = (2 : ℝ) ^ ((9 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((9 : ℝ) / 2)) := by ring
        calc (2 * Real.pi) ^ (-(3 : ℝ)) * _
            ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * (K_hi * r ^ (-((9 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left (by rw [← hPowSplit]; exact hIntLe) (by positivity)
          _ ≤ (2 * Real.pi) ^ (-(3 : ℝ)) * ((2 : ℝ) ^ ((9 : ℝ) / 2) * (I₀ + K_hi) * (1 + r) ^ (-((9 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hStep (by positivity)
          _ = M_sq * (1 + r) ^ (-((9 : ℝ) / 2)) := by dsimp [M_sq]; ring
    calc Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * _)
        ≤ Real.sqrt (M_sq * (1 + r) ^ (-((9 : ℝ) / 2))) := Real.sqrt_le_sqrt hB
      _ = Real.sqrt M_sq * Real.sqrt ((1 + r) ^ (-((9 : ℝ) / 2))) := Real.sqrt_mul hMsq _
      _ = Real.sqrt M_sq * (1 + r) ^ (-((9 : ℝ) / 4)) := by
          congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + r)]
          congr 1; norm_num

private lemma heatKernel3D_integral_one {a : ℝ} (ha : 0 < a) :
    Integrable (heatKernel3D a) volume ∧ (∫ y : Vec3, heatKernel3D a y) = 1 := by
  have hBase := integral3D_exp_neg_c_normSq3 (c := 1 / (4 * a)) (by positivity)
  have hEq : heatKernel3D a = fun y : Vec3 =>
      (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * Real.exp (-((1 / (4 * a)) * normSq3 y)) := by
    funext y; unfold heatKernel3D; congr 2; ring
  rw [hEq]
  refine ⟨hBase.1.const_mul _, ?_⟩
  rw [integral_const_mul, hBase.2,
    show Real.pi / (1 / (4 * a)) = 4 * Real.pi * a by field_simp [ha.ne'],
    ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]

private lemma heatEvolvedGradAt_rescale {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ)
    (gradB : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    heatEvolvedGradAt D τ gradB x i =
      ∫ u : Vec3, heatKernel3D 1 u * gradB (sub3 x (smul3 (Real.sqrt (D * τ)) u)) i := by
  unfold heatEvolvedGradAt
  rw [ite_eq_right (not_le.mpr hτ)]
  set s : ℝ := Real.sqrt (D * τ)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hD hτ)
  have hcomp := Measure.integral_comp_smul (volume : Measure Vec3)
    (fun y : Vec3 => heatKernel3D (D * τ) y * gradB (sub3 x y) i) s
  simp only [Module.finrank_fin_fun, smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos hs 3))] at hcomp
  have hPow : s ^ 3 * (4 * Real.pi * (D * τ)) ^ (-((3 : ℝ) / 2)) = (4 * Real.pi) ^ (-((3 : ℝ) / 2)) := by
    have hs3 : s ^ 3 = (D * τ) ^ ((3 : ℝ) / 2) := by
      dsimp only [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (mul_pos hD hτ).le]
      congr 1; norm_num
    rw [hs3, Real.mul_rpow (by positivity) (mul_pos hD hτ).le]
    have h1 : (D * τ) ^ ((3 : ℝ) / 2) * (D * τ) ^ (-((3 : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add (mul_pos hD hτ), add_neg_cancel, Real.rpow_zero]
    calc (D * τ) ^ ((3 : ℝ) / 2) * ((4 * Real.pi) ^ (-((3 : ℝ) / 2)) * (D * τ) ^ (-((3 : ℝ) / 2)))
        = ((D * τ) ^ ((3 : ℝ) / 2) * (D * τ) ^ (-((3 : ℝ) / 2))) * (4 * Real.pi) ^ (-((3 : ℝ) / 2)) := by ring
      _ = (4 * Real.pi) ^ (-((3 : ℝ) / 2)) := by rw [h1, one_mul]
  have hKer : ∀ u : Vec3, s ^ 3 * heatKernel3D (D * τ) (s • u) = heatKernel3D 1 u := by
    intro u; unfold heatKernel3D
    have hns : normSq3 (s • u) = (D * τ) * normSq3 u := by
      simp only [normSq3, dot3, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      have hsq : s * s = D * τ := Real.mul_self_sqrt (mul_pos hD hτ).le
      calc s * u 0 * (s * u 0) + s * u 1 * (s * u 1) + s * u 2 * (s * u 2)
          = (s * s) * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) := by ring
        _ = (D * τ) * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) := by rw [hsq]
    rw [hns, show -((D * τ) * normSq3 u) / (4 * (D * τ)) = -(normSq3 u) / (4 * 1) by
      field_simp [(mul_pos hD hτ).ne'], ← mul_assoc, hPow, mul_one, mul_one]
  have hEq : (fun u : Vec3 => heatKernel3D 1 u * gradB (sub3 x (smul3 s u)) i) =
      fun u => s ^ 3 * (heatKernel3D (D * τ) (s • u) * gradB (sub3 x (s • u)) i) := by
    funext u
    have hsm : smul3 s u = s • u := rfl
    rw [hsm, ← mul_assoc, hKer u]
  rw [hEq, integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs 3).ne', one_mul]

/-- Theorem 7.1, the background gradient. If the components of a continuous field `∇b` are at most `M`, then so are those of
`(e^{Dτ Δ} ∇b)(x)`. If `R → ∞` and `t₀ / R² → α ≥ 0`, then `(e^{D (t₀ + s)/R² Δ} ∇b)(x / R) → (e^{Dα Δ} ∇b)(0)`. The choice
`t₀ = 0`, `α = 0` is the limit at fixed times. -/
theorem bulk_macroscopic_gradient_limit_proof
    {D M : ℝ} (hD : 0 < D) (_hM : 0 ≤ M)
    (gradB : Vec3 → Vec3) (hCont : Continuous gradB)
    (hBound : ∀ y : Vec3, ∀ i : Fin 3, |gradB y i| ≤ M) :
    (∀ τ : ℝ, 0 ≤ τ → ∀ x : Vec3, ∀ i : Fin 3,
      |heatEvolvedGradAt D τ gradB x i| ≤ M) ∧
    (∀ (α s : ℝ), 0 ≤ α → ∀ (x : Vec3) (Rseq tseq : ℕ → ℝ),
      Tendsto Rseq atTop atTop →
      Tendsto (fun n => tseq n / (Rseq n) ^ 2) atTop (nhds α) →
      ∀ i : Fin 3,
        Tendsto (fun n =>
          heatEvolvedGradAt D ((tseq n + s) / (Rseq n) ^ 2) gradB (smul3 (Rseq n)⁻¹ x) i)
          atTop (nhds (heatEvolvedGrad D α gradB i))) := by
  have hKer1 := heatKernel3D_integral_one zero_lt_one
  have hContArg : ∀ (y : Vec3) (c : ℝ), Continuous (fun u : Vec3 => sub3 y (smul3 c u)) := fun y c =>
    continuous_pi fun j => continuous_const.sub (continuous_const.mul (continuous_apply j))
  constructor
  · intro τ hτ x i
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · unfold heatEvolvedGradAt; simp only [le_refl, ↓reduceIte]; exact hBound x i
    · rw [heatEvolvedGradAt_rescale hD hτ_pos gradB x i]
      calc |∫ u : Vec3, heatKernel3D 1 u * gradB (sub3 x (smul3 (Real.sqrt (D * τ)) u)) i|
          ≤ ∫ u : Vec3, |heatKernel3D 1 u * gradB (sub3 x (smul3 (Real.sqrt (D * τ)) u)) i| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u : Vec3, M * heatKernel3D 1 u := by
            have hMeas : AEStronglyMeasurable (fun u : Vec3 =>
                |heatKernel3D 1 u * gradB (sub3 x (smul3 (Real.sqrt (D * τ)) u)) i|) volume := by
              have hC : Continuous (fun u : Vec3 =>
                  |heatKernel3D 1 u * gradB (sub3 x (smul3 (Real.sqrt (D * τ)) u)) i|) :=
                continuous_abs.comp (heatKernel3D_continuous.mul
                  ((continuous_apply i).comp (hCont.comp (hContArg x (Real.sqrt (D * τ))))))
              exact hC.aestronglyMeasurable
            have hIntAbs : Integrable (fun u : Vec3 =>
                |heatKernel3D 1 u * gradB (sub3 x (smul3 (Real.sqrt (D * τ)) u)) i|) volume := by
              refine Integrable.mono' (hKer1.1.const_mul M) hMeas (ae_of_all _ fun u => ?_)
              rw [Real.norm_eq_abs, abs_abs, abs_mul,
                abs_of_nonneg (heatKernel3D_nonneg_and_le zero_lt_one u).1]
              have := mul_le_mul_of_nonneg_left
                (hBound (sub3 x (smul3 (Real.sqrt (D * τ)) u)) i)
                (heatKernel3D_nonneg_and_le zero_lt_one u).1
              linarith
            refine integral_mono hIntAbs (hKer1.1.const_mul M) fun u => ?_
            rw [abs_mul, abs_of_nonneg (heatKernel3D_nonneg_and_le zero_lt_one u).1]
            have := mul_le_mul_of_nonneg_left
              (hBound (sub3 x (smul3 (Real.sqrt (D * τ)) u)) i)
              (heatKernel3D_nonneg_and_le zero_lt_one u).1
            linarith
        _ = M := by rw [integral_const_mul, hKer1.2, mul_one]
  · intro α s hα x Rseq tseq hR hRat i
    have hRinv0 : Tendsto (fun n => (Rseq n)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hR
    have hx0 : Tendsto (fun n => smul3 (Rseq n)⁻¹ x) atTop (nhds (0 : Vec3)) := by
      have h : (fun n => smul3 (Rseq n)⁻¹ x) = fun n => (Rseq n)⁻¹ • x := rfl
      rw [h]; simpa using hRinv0.smul_const x
    have hsDiv0 : Tendsto (fun n => s / (Rseq n) ^ 2) atTop (nhds 0) := by
      have h2 : Tendsto (fun n => (Rseq n)⁻¹ * (Rseq n)⁻¹) atTop (nhds (0 * 0)) := hRinv0.mul hRinv0
      rw [mul_zero] at h2
      have h3 := h2.const_mul s
      rw [mul_zero] at h3
      refine h3.congr fun n => by rw [div_eq_mul_inv, sq, mul_inv]
    have hTauLim : Tendsto (fun n => (tseq n + s) / (Rseq n) ^ 2) atTop (nhds α) := by
      have hSum := hRat.add hsDiv0
      rw [add_zero] at hSum
      refine hSum.congr fun n => by ring
    -- Express the limit via heatKernel3D 1 rescaled integral
    have hLimEq : heatEvolvedGrad D α gradB i =
        ∫ u : Vec3, heatKernel3D 1 u * gradB (sub3 0 (smul3 (Real.sqrt (D * α)) u)) i := by
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · unfold heatEvolvedGrad
        simp only [le_refl, ↓reduceIte, mul_zero, Real.sqrt_zero]
        have hSub : ∀ u : Vec3, sub3 0 (smul3 0 u) = 0 := fun u => by
          funext j; simp [sub3, smul3]
        simp_rw [hSub, integral_mul_const, hKer1.2, one_mul]
      · have hAt0 : heatEvolvedGradAt D α gradB 0 i = heatEvolvedGrad D α gradB i := by
          unfold heatEvolvedGradAt heatEvolvedGrad
          rw [ite_eq_right (not_le.mpr hα_pos), ite_eq_right (not_le.mpr hα_pos)]
          unfold heatKernel3D integral3D
          simp_rw [mul_assoc]
          rw [integral_const_mul]
          have hNeg := integral_neg_eq_self (fun y : Vec3 =>
            Real.exp (-(normSq3 y) / (4 * (D * α))) * gradB (sub3 0 y) i)
          rw [← hNeg]
          have hexp : -(3 : ℝ) / 2 = -((3 : ℝ) / 2) := by ring
          rw [hexp]
          congr 1
          congr 1; funext y
          have hns : normSq3 (-y) = normSq3 y := by
            simp only [normSq3, dot3, Fin.sum_univ_three, Pi.neg_apply]; ring
          have hsub : sub3 0 (-y) = y := by funext j; simp [sub3]
          rw [hns, hsub]
        rw [← hAt0, heatEvolvedGradAt_rescale hD hα_pos gradB 0 i]
    rw [hLimEq]
    -- The same integral formula for all n, with max 0 τ_n in place of τ_n
    have hSeqEq : ∀ n : ℕ,
        heatEvolvedGradAt D ((tseq n + s) / (Rseq n) ^ 2) gradB (smul3 (Rseq n)⁻¹ x) i =
        ∫ u : Vec3, heatKernel3D 1 u *
          gradB (sub3 (smul3 (Rseq n)⁻¹ x)
            (smul3 (Real.sqrt (D * max 0 ((tseq n + s) / (Rseq n) ^ 2))) u)) i := by
      intro n
      set τ := (tseq n + s) / (Rseq n) ^ 2
      by_cases hτ : τ ≤ 0
      · unfold heatEvolvedGradAt
        rw [ite_eq_left hτ, max_eq_left hτ, mul_zero, Real.sqrt_zero]
        have hSub : ∀ u : Vec3, sub3 (smul3 (Rseq n)⁻¹ x) (smul3 0 u) = smul3 (Rseq n)⁻¹ x := fun u => by
          funext j; simp [sub3, smul3]
        simp_rw [hSub, integral_mul_const, hKer1.2, one_mul]
      · have hτ_pos : 0 < τ := lt_of_not_ge hτ
        rw [max_eq_right hτ_pos.le, heatEvolvedGradAt_rescale hD hτ_pos gradB (smul3 (Rseq n)⁻¹ x) i]
    simp_rw [hSeqEq]
    refine tendsto_integral_of_dominated_convergence (fun u : Vec3 => M * heatKernel3D 1 u)
      ?_ (hKer1.1.const_mul M) ?_ ?_
    · intro n
      have hC : Continuous (fun u : Vec3 => heatKernel3D 1 u *
          gradB (sub3 (smul3 (Rseq n)⁻¹ x)
            (smul3 (Real.sqrt (D * max 0 ((tseq n + s) / (Rseq n) ^ 2))) u)) i) :=
        heatKernel3D_continuous.mul
          ((continuous_apply i).comp (hCont.comp (hContArg _ _)))
      exact hC.aestronglyMeasurable
    · intro n
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3D_nonneg_and_le zero_lt_one u).1]
      have := mul_le_mul_of_nonneg_left
        (hBound (sub3 (smul3 (Rseq n)⁻¹ x)
          (smul3 (Real.sqrt (D * max 0 ((tseq n + s) / (Rseq n) ^ 2))) u)) i)
        (heatKernel3D_nonneg_and_le zero_lt_one u).1
      linarith
    · filter_upwards with u
      have hMaxLim : Tendsto (fun n => Real.sqrt (D * max 0 ((tseq n + s) / (Rseq n) ^ 2)))
          atTop (nhds (Real.sqrt (D * α))) := by
        have h1 : Tendsto (fun n => max (0 : ℝ) ((tseq n + s) / (Rseq n) ^ 2)) atTop (nhds (max 0 α)) :=
          tendsto_const_nhds.max hTauLim
        rw [max_eq_right hα] at h1
        exact (Real.continuous_sqrt.tendsto (D * α)).comp (h1.const_mul D)
      have hArgLim : Tendsto (fun n => sub3 (smul3 (Rseq n)⁻¹ x)
          (smul3 (Real.sqrt (D * max 0 ((tseq n + s) / (Rseq n) ^ 2))) u))
          atTop (nhds (sub3 0 (smul3 (Real.sqrt (D * α)) u))) := by
        have hSub : ∀ a b : Vec3, sub3 a b = a - b := fun _ _ => rfl
        have hSm : ∀ c : ℝ, smul3 c u = c • u := fun _ => rfl
        simp_rw [hSub, hSm]
        exact hx0.sub (hMaxLim.smul_const u)
      exact (((continuous_apply i).comp hCont).tendsto _).comp hArgLim |>.const_mul (heatKernel3D 1 u)

/-! ### One response for all tests: limits in mean square and of second moments (Corollary 7.2) -/

private lemma abs_integral_mul_le_sqrt_mul_sqrt
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) μ)
    (hg2 : Integrable (fun ω => (g ω) ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    |∫ ω, f ω * g ω ∂μ| ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  set a : ℝ := ∫ ω, (f ω) ^ 2 ∂μ
  set b : ℝ := ∫ ω, (g ω) ^ 2 ∂μ
  set c : ℝ := ∫ ω, f ω * g ω ∂μ
  have ha : 0 ≤ a := integral_nonneg fun ω => sq_nonneg (f ω)
  have hb : 0 ≤ b := integral_nonneg fun ω => sq_nonneg (g ω)
  have hcs_sq : c ^ 2 ≤ a * b := by
    by_cases hb0 : b = 0
    · have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * c + t ^ 2 * b := by
        intro t
        have hnn : 0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
        have h12 : Integrable (fun ω => (f ω) ^ 2 + (2 * t) * (f ω * g ω)) μ :=
          hf2.add (hfg.const_mul (2 * t))
        have hexp : (fun ω => (f ω + t * g ω) ^ 2) =
            fun ω => ((f ω) ^ 2 + (2 * t) * (f ω * g ω)) + t ^ 2 * (g ω) ^ 2 := by
          funext ω; ring
        rw [hexp, integral_add h12 (hg2.const_mul (t ^ 2)),
          integral_add hf2 (hfg.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at hnn
        linarith
      have hc0 : c = 0 := by
        by_contra hcne
        have h1 := hquad (-(a + 1) / (2 * c))
        rw [hb0, mul_zero, add_zero] at h1
        have h2 : 2 * (-(a + 1) / (2 * c)) * c = -(a + 1) := by field_simp [hcne]
        linarith
      rw [hc0, hb0]; norm_num
    · have hbPos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      set t : ℝ := -c / b
      have hnn : 0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
      have h12 : Integrable (fun ω => (f ω) ^ 2 + (2 * t) * (f ω * g ω)) μ :=
        hf2.add (hfg.const_mul (2 * t))
      have hexp : (fun ω => (f ω + t * g ω) ^ 2) =
          fun ω => ((f ω) ^ 2 + (2 * t) * (f ω * g ω)) + t ^ 2 * (g ω) ^ 2 := by
        funext ω; ring
      rw [hexp, integral_add h12 (hg2.const_mul (t ^ 2)),
        integral_add hf2 (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hnn
      have hsimp : a + 2 * t * c + t ^ 2 * b = a - c ^ 2 / b := by
        dsimp only [t]; field_simp [hbPos.ne']; ring
      have h1 : 0 ≤ a - c ^ 2 / b := by linarith
      have h2 : c ^ 2 / b ≤ a := by linarith
      exact (div_le_iff₀ hbPos).mp h2
  calc |c| = Real.sqrt (c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
    _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt hcs_sq
    _ = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b

/-- Corollary 7.2, one response for all tests. Let `Θ_t(φ) = Θ_eq(φ, t) - (∫ φ) R_t + E(φ, t)`. Suppose that the second moment of
`Θ_eq(φ, t)` is bounded in `t`, and that those of `R_t` and `E(φ, t)`, divided by `√t`, tend to `C_g` and to zero. Then
`t^{-1/4} (Θ_t(φ) + (∫ φ) R_t) → 0` in mean square. The scaled mixed moment of `Θ_t(φ)` and `R_t` tends to `-C_g ∫ φ`, and that
of `Θ_t(φ₁)` and `Θ_t(φ₂)` tends to `C_g (∫ φ₁)(∫ φ₂)`. `testInt φ` stands for `∫ φ`. -/
theorem bulk_common_response_cross_covariance_transfer_proof
    {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (C_g : ℝ)
    (testInt : Test → ℝ)
    (Θ Θ_eq E : Test → ℝ → Ω → ℝ) (R : ℝ → Ω → ℝ)
    (hDecomp : ∀ φ t ω, Θ φ t ω = Θ_eq φ t ω - testInt φ * R t ω + E φ t ω)
    (hR2 : ∀ t, Integrable (fun ω => (R t ω) ^ 2) μ)
    (hEq2 : ∀ φ t, Integrable (fun ω => (Θ_eq φ t ω) ^ 2) μ)
    (hE2 : ∀ φ t, Integrable (fun ω => (E φ t ω) ^ 2) μ)
    (hCrossREq : ∀ φ t, Integrable (fun ω => R t ω * Θ_eq φ t ω) μ)
    (hCrossRE : ∀ φ t, Integrable (fun ω => R t ω * E φ t ω) μ)
    (hCrossEqE : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * E φ₂ t ω) μ)
    (hCrossEqEq : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * Θ_eq φ₂ t ω) μ)
    (hCrossEE : ∀ φ₁ φ₂ t, Integrable (fun ω => E φ₁ t ω * E φ₂ t ω) μ)
    (hEqBound : ∀ φ, ∃ M_eq : ℝ, 0 ≤ M_eq ∧ ∀ t, 0 < t → (∫ ω, (Θ_eq φ t ω) ^ 2 ∂μ) ≤ M_eq)
    (hRLim : Tendsto (fun t : ℝ => (∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds C_g))
    (hELim : ∀ φ, Tendsto (fun t : ℝ => (∫ ω, (E φ t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds 0)) :
    (∀ φ : Test,
      Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ t ω + testInt φ * (t ^ (-(1 : ℝ) / 4) * R t ω)) ^ 2 ∂μ)
        atTop (nhds 0)) ∧
    (∀ φ : Test,
      Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ t ω) * (t ^ (-(1 : ℝ) / 4) * R t ω) ∂μ)
        atTop (nhds (-(C_g * testInt φ)))) ∧
    (∀ φ₁ φ₂ : Test,
      Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ₁ t ω) * (t ^ (-(1 : ℝ) / 4) * Θ φ₂ t ω) ∂μ)
        atTop (nhds (C_g * testInt φ₁ * testInt φ₂))) := by
  have hpowSq : ∀ t : ℝ, 0 < t → (t ^ (-(1 : ℝ) / 4)) ^ 2 = (Real.sqrt t)⁻¹ := by
    intro t ht
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]
    rw [show (-(1 : ℝ) / 4) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num]
    rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  have hDeltaInt : ∀ φ t, Integrable (fun ω => (Θ_eq φ t ω + E φ t ω) ^ 2) μ := by
    intro φ t
    have h1 : (fun ω => (Θ_eq φ t ω + E φ t ω) ^ 2) =
        fun ω => (Θ_eq φ t ω) ^ 2 + 2 * (Θ_eq φ t ω * E φ t ω) + (E φ t ω) ^ 2 := by
      funext ω; ring
    rw [h1]
    exact ((hEq2 φ t).add ((hCrossEqE φ φ t).const_mul 2)).add (hE2 φ t)
  have hDeltaZero : ∀ φ : Test,
      Tendsto (fun t : ℝ => (∫ ω, (Θ_eq φ t ω + E φ t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds 0) := by
    intro φ
    obtain ⟨M_eq, hMeq, hEqB⟩ := hEqBound φ
    have hUpper : Tendsto
        (fun t : ℝ => 2 * M_eq / Real.sqrt t + 2 * ((∫ ω, (E φ t ω) ^ 2 ∂μ) / Real.sqrt t))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => 2 * M_eq / Real.sqrt t) atTop (nhds 0) := by
        have hsqrtTop : Tendsto Real.sqrt atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro b
          refine ⟨(max b 0) ^ 2, fun x hx => ?_⟩
          calc b ≤ max b 0 := le_max_left _ _
            _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
            _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
        have hinv : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp hsqrtTop
        simpa [div_eq_mul_inv, mul_zero] using hinv.const_mul (2 * M_eq)
      have h2 : Tendsto (fun t : ℝ => 2 * ((∫ ω, (E φ t ω) ^ 2 ∂μ) / Real.sqrt t)) atTop (nhds 0) := by
        simpa [mul_zero] using (hELim φ).const_mul 2
      simpa using h1.add h2
    refine squeeze_zero' ?_ ?_ hUpper
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg (integral_nonneg fun ω => sq_nonneg _) (Real.sqrt_nonneg t)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hpt : ∀ ω, (Θ_eq φ t ω + E φ t ω) ^ 2 ≤ 2 * (Θ_eq φ t ω) ^ 2 + 2 * (E φ t ω) ^ 2 := by
        intro ω; nlinarith [sq_nonneg (Θ_eq φ t ω - E φ t ω)]
      have hI : (∫ ω, (Θ_eq φ t ω + E φ t ω) ^ 2 ∂μ) ≤
          2 * (∫ ω, (Θ_eq φ t ω) ^ 2 ∂μ) + 2 * (∫ ω, (E φ t ω) ^ 2 ∂μ) := by
        calc (∫ ω, (Θ_eq φ t ω + E φ t ω) ^ 2 ∂μ)
            ≤ ∫ ω, (2 * (Θ_eq φ t ω) ^ 2 + 2 * (E φ t ω) ^ 2) ∂μ :=
              integral_mono (hDeltaInt φ t) (((hEq2 φ t).const_mul 2).add ((hE2 φ t).const_mul 2)) hpt
          _ = 2 * (∫ ω, (Θ_eq φ t ω) ^ 2 ∂μ) + 2 * (∫ ω, (E φ t ω) ^ 2 ∂μ) := by
              rw [integral_add ((hEq2 φ t).const_mul 2) ((hE2 φ t).const_mul 2),
                integral_const_mul, integral_const_mul]
      have hI2 : (∫ ω, (Θ_eq φ t ω + E φ t ω) ^ 2 ∂μ) ≤
          2 * M_eq + 2 * (∫ ω, (E φ t ω) ^ 2 ∂μ) := by
        linarith [hEqB t ht]
      have hdiv := div_le_div_of_nonneg_right hI2 (Real.sqrt_nonneg t)
      calc (∫ ω, (Θ_eq φ t ω + E φ t ω) ^ 2 ∂μ) / Real.sqrt t
          ≤ (2 * M_eq + 2 * (∫ ω, (E φ t ω) ^ 2 ∂μ)) / Real.sqrt t := hdiv
        _ = 2 * M_eq / Real.sqrt t + 2 * ((∫ ω, (E φ t ω) ^ 2 ∂μ) / Real.sqrt t) := by
            ring
  have hCrossRDeltaInt : ∀ φ t, Integrable (fun ω => R t ω * (Θ_eq φ t ω + E φ t ω)) μ := by
    intro φ t
    have h : (fun ω => R t ω * (Θ_eq φ t ω + E φ t ω)) =
        fun ω => R t ω * Θ_eq φ t ω + R t ω * E φ t ω := by funext ω; ring
    rw [h]
    exact (hCrossREq φ t).add (hCrossRE φ t)
  have hCrossRZero : ∀ φ : Test,
      Tendsto (fun t : ℝ => (∫ ω, R t ω * (Θ_eq φ t ω + E φ t ω) ∂μ) / Real.sqrt t)
        atTop (nhds 0) := by
    intro φ
    refine squeeze_zero_norm' (a := fun t : ℝ =>
        Real.sqrt ((∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt t) *
          Real.sqrt ((∫ ω, (Θ_eq φ t ω + E φ t ω) ^ 2 ∂μ) / Real.sqrt t)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr ht)]
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt μ (R t) (fun ω => Θ_eq φ t ω + E φ t ω)
        (hR2 t) (hDeltaInt φ t) (hCrossRDeltaInt φ t)
      have hsq : Real.sqrt (Real.sqrt t) * Real.sqrt (Real.sqrt t) = Real.sqrt t :=
        Real.mul_self_sqrt (Real.sqrt_nonneg t)
      rw [Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _),
          Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _)]
      have hprod : Real.sqrt (∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt (Real.sqrt t) *
          (Real.sqrt (∫ ω, (Θ_eq φ t ω + E φ t ω) ^ 2 ∂μ) / Real.sqrt (Real.sqrt t)) =
          (Real.sqrt (∫ ω, (R t ω) ^ 2 ∂μ) *
            Real.sqrt (∫ ω, (Θ_eq φ t ω + E φ t ω) ^ 2 ∂μ)) / Real.sqrt t := by
        rw [div_mul_div_comm, hsq]
      rw [hprod]
      exact div_le_div_of_nonneg_right hcs (Real.sqrt_nonneg t)
    · have h1 := (Real.continuous_sqrt.tendsto C_g).comp hRLim
      have h2 := (Real.continuous_sqrt.tendsto 0).comp (hDeltaZero φ)
      simpa [Real.sqrt_zero, mul_zero] using h1.mul h2
  refine ⟨?_, ?_, ?_⟩
  · intro φ
    refine (hDeltaZero φ).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hfun : (fun ω => (t ^ (-(1 : ℝ) / 4) * Θ φ t ω + testInt φ * (t ^ (-(1 : ℝ) / 4) * R t ω)) ^ 2) =
        fun ω => (Real.sqrt t)⁻¹ * (Θ_eq φ t ω + E φ t ω) ^ 2 := by
      funext ω
      rw [hDecomp φ t ω]
      have halg : (t ^ (-(1 : ℝ) / 4) * (Θ_eq φ t ω - testInt φ * R t ω + E φ t ω) +
            testInt φ * (t ^ (-(1 : ℝ) / 4) * R t ω)) ^ 2 =
          (t ^ (-(1 : ℝ) / 4)) ^ 2 * (Θ_eq φ t ω + E φ t ω) ^ 2 := by ring
      rw [halg, hpowSq t ht]
    rw [hfun, integral_const_mul, div_eq_inv_mul]
  · intro φ
    have hMainR : Tendsto (fun t : ℝ => (-testInt φ) * ((∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt t))
        atTop (nhds (-(C_g * testInt φ))) := by
      have h := hRLim.const_mul (-testInt φ)
      have heq : (-testInt φ) * C_g = -(C_g * testInt φ) := by ring
      rwa [heq] at h
    have hCombR : Tendsto (fun t : ℝ =>
        (-testInt φ) * ((∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt t) +
        (∫ ω, R t ω * (Θ_eq φ t ω + E φ t ω) ∂μ) / Real.sqrt t)
        atTop (nhds (-(C_g * testInt φ))) := by
      simpa [add_zero] using hMainR.add (hCrossRZero φ)
    refine hCombR.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hfun : (fun ω => (t ^ (-(1 : ℝ) / 4) * Θ φ t ω) * (t ^ (-(1 : ℝ) / 4) * R t ω)) =
        fun ω => (Real.sqrt t)⁻¹ *
          ((-testInt φ) * (R t ω) ^ 2 + R t ω * (Θ_eq φ t ω + E φ t ω)) := by
      funext ω
      rw [hDecomp φ t ω]
      have halg : (t ^ (-(1 : ℝ) / 4) * (Θ_eq φ t ω - testInt φ * R t ω + E φ t ω)) *
            (t ^ (-(1 : ℝ) / 4) * R t ω) =
          (t ^ (-(1 : ℝ) / 4)) ^ 2 *
            ((-testInt φ) * (R t ω) ^ 2 + R t ω * (Θ_eq φ t ω + E φ t ω)) := by ring
      rw [halg, hpowSq t ht]
    rw [hfun, integral_const_mul, integral_add ((hR2 t).const_mul (-testInt φ)) (hCrossRDeltaInt φ t),
      integral_const_mul]
    ring
  · intro φ₁ φ₂
    have hMain : Tendsto
        (fun t : ℝ => (testInt φ₁ * testInt φ₂) * ((∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt t))
        atTop (nhds (C_g * testInt φ₁ * testInt φ₂)) := by
      have h := hRLim.const_mul (testInt φ₁ * testInt φ₂)
      have heq : testInt φ₁ * testInt φ₂ * C_g = C_g * testInt φ₁ * testInt φ₂ := by ring
      rwa [heq] at h
    have hCrossDDInt : ∀ t, Integrable
        (fun ω => (Θ_eq φ₁ t ω + E φ₁ t ω) * (Θ_eq φ₂ t ω + E φ₂ t ω)) μ := by
      intro t
      have h : (fun ω => (Θ_eq φ₁ t ω + E φ₁ t ω) * (Θ_eq φ₂ t ω + E φ₂ t ω)) =
          fun ω => (Θ_eq φ₁ t ω * Θ_eq φ₂ t ω + Θ_eq φ₁ t ω * E φ₂ t ω) +
            (Θ_eq φ₂ t ω * E φ₁ t ω + E φ₁ t ω * E φ₂ t ω) := by funext ω; ring
      rw [h]
      exact ((hCrossEqEq φ₁ φ₂ t).add (hCrossEqE φ₁ φ₂ t)).add
        ((hCrossEqE φ₂ φ₁ t).add (hCrossEE φ₁ φ₂ t))
    have hCrossDDZero :
        Tendsto (fun t : ℝ =>
          (∫ ω, (Θ_eq φ₁ t ω + E φ₁ t ω) * (Θ_eq φ₂ t ω + E φ₂ t ω) ∂μ) / Real.sqrt t)
          atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ =>
          Real.sqrt ((∫ ω, (Θ_eq φ₁ t ω + E φ₁ t ω) ^ 2 ∂μ) / Real.sqrt t) *
            Real.sqrt ((∫ ω, (Θ_eq φ₂ t ω + E φ₂ t ω) ^ 2 ∂μ) / Real.sqrt t)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr ht)]
        have hcs := abs_integral_mul_le_sqrt_mul_sqrt μ
          (fun ω => Θ_eq φ₁ t ω + E φ₁ t ω) (fun ω => Θ_eq φ₂ t ω + E φ₂ t ω)
          (hDeltaInt φ₁ t) (hDeltaInt φ₂ t) (hCrossDDInt t)
        have hsq : Real.sqrt (Real.sqrt t) * Real.sqrt (Real.sqrt t) = Real.sqrt t :=
          Real.mul_self_sqrt (Real.sqrt_nonneg t)
        rw [Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _),
            Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _)]
        have hprod : Real.sqrt (∫ ω, (Θ_eq φ₁ t ω + E φ₁ t ω) ^ 2 ∂μ) / Real.sqrt (Real.sqrt t) *
            (Real.sqrt (∫ ω, (Θ_eq φ₂ t ω + E φ₂ t ω) ^ 2 ∂μ) / Real.sqrt (Real.sqrt t)) =
            (Real.sqrt (∫ ω, (Θ_eq φ₁ t ω + E φ₁ t ω) ^ 2 ∂μ) *
              Real.sqrt (∫ ω, (Θ_eq φ₂ t ω + E φ₂ t ω) ^ 2 ∂μ)) / Real.sqrt t := by
          rw [div_mul_div_comm, hsq]
        rw [hprod]
        exact div_le_div_of_nonneg_right hcs (Real.sqrt_nonneg t)
      · have h1 := (Real.continuous_sqrt.tendsto 0).comp (hDeltaZero φ₁)
        have h2 := (Real.continuous_sqrt.tendsto 0).comp (hDeltaZero φ₂)
        simpa [Real.sqrt_zero, mul_zero] using h1.mul h2
    have hComb : Tendsto (fun t : ℝ =>
        (testInt φ₁ * testInt φ₂) * ((∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt t) +
        (-testInt φ₁) * ((∫ ω, R t ω * (Θ_eq φ₂ t ω + E φ₂ t ω) ∂μ) / Real.sqrt t) +
        (-testInt φ₂) * ((∫ ω, R t ω * (Θ_eq φ₁ t ω + E φ₁ t ω) ∂μ) / Real.sqrt t) +
        (∫ ω, (Θ_eq φ₁ t ω + E φ₁ t ω) * (Θ_eq φ₂ t ω + E φ₂ t ω) ∂μ) / Real.sqrt t)
        atTop (nhds (C_g * testInt φ₁ * testInt φ₂)) := by
      have h1 := (hCrossRZero φ₂).const_mul (-testInt φ₁)
      have h2 := (hCrossRZero φ₁).const_mul (-testInt φ₂)
      simpa [mul_zero, add_zero] using ((hMain.add h1).add h2).add hCrossDDZero
    refine hComb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hfun : (fun ω => (t ^ (-(1 : ℝ) / 4) * Θ φ₁ t ω) * (t ^ (-(1 : ℝ) / 4) * Θ φ₂ t ω)) =
        fun ω => (Real.sqrt t)⁻¹ *
          (((testInt φ₁ * testInt φ₂) * (R t ω) ^ 2 +
            (-testInt φ₁) * (R t ω * (Θ_eq φ₂ t ω + E φ₂ t ω))) +
           ((-testInt φ₂) * (R t ω * (Θ_eq φ₁ t ω + E φ₁ t ω)) +
            (Θ_eq φ₁ t ω + E φ₁ t ω) * (Θ_eq φ₂ t ω + E φ₂ t ω))) := by
      funext ω
      rw [hDecomp φ₁ t ω, hDecomp φ₂ t ω]
      have halg : (t ^ (-(1 : ℝ) / 4) * (Θ_eq φ₁ t ω - testInt φ₁ * R t ω + E φ₁ t ω)) *
            (t ^ (-(1 : ℝ) / 4) * (Θ_eq φ₂ t ω - testInt φ₂ * R t ω + E φ₂ t ω)) =
          (t ^ (-(1 : ℝ) / 4)) ^ 2 *
            (((testInt φ₁ * testInt φ₂) * (R t ω) ^ 2 +
              (-testInt φ₁) * (R t ω * (Θ_eq φ₂ t ω + E φ₂ t ω))) +
             ((-testInt φ₂) * (R t ω * (Θ_eq φ₁ t ω + E φ₁ t ω)) +
              (Θ_eq φ₁ t ω + E φ₁ t ω) * (Θ_eq φ₂ t ω + E φ₂ t ω))) := by ring
      rw [halg, hpowSq t ht]
    rw [hfun, integral_const_mul]
    have hi1 : Integrable (fun ω => (testInt φ₁ * testInt φ₂) * (R t ω) ^ 2) μ :=
      (hR2 t).const_mul _
    have hi2 : Integrable (fun ω => (-testInt φ₁) * (R t ω * (Θ_eq φ₂ t ω + E φ₂ t ω))) μ :=
      (hCrossRDeltaInt φ₂ t).const_mul _
    have hi3 : Integrable (fun ω => (-testInt φ₂) * (R t ω * (Θ_eq φ₁ t ω + E φ₁ t ω))) μ :=
      (hCrossRDeltaInt φ₁ t).const_mul _
    have hi4 := hCrossDDInt t
    have hi12 : Integrable (fun ω => (testInt φ₁ * testInt φ₂) * (R t ω) ^ 2 +
        (-testInt φ₁) * (R t ω * (Θ_eq φ₂ t ω + E φ₂ t ω))) μ := hi1.add hi2
    have hi34 : Integrable (fun ω => (-testInt φ₂) * (R t ω * (Θ_eq φ₁ t ω + E φ₁ t ω)) +
        (Θ_eq φ₁ t ω + E φ₁ t ω) * (Θ_eq φ₂ t ω + E φ₂ t ω)) μ := hi3.add hi4
    rw [integral_add hi12 hi34, integral_add hi1 hi2, integral_add hi3 hi4,
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring

/-! ### Centered fields that are linear in the test: limits of covariances -/

/-- Corollary 7.2, `bulk_common_response_cross_covariance_transfer_proof` for a probability measure and centered fields that
respect differences of tests. The scaled fields are integrable and centered, so the limits are limits of covariances. If
`∫ φ₁ = ∫ φ₂`, the variance of `t^{-1/4} (Θ_t(φ₁) - Θ_t(φ₂))` tends to zero. -/
theorem bulk_common_response_centered_linear_covariance_proof
    {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C_g : ℝ)
    (testSub : Test → Test → Test)
    (testInt : Test → ℝ)
    (hTestIntSub : ∀ φ₁ φ₂, testInt (testSub φ₁ φ₂) = testInt φ₁ - testInt φ₂)
    (Θ Θ_eq E : Test → ℝ → Ω → ℝ) (R : ℝ → Ω → ℝ)
    (hLinearSub : ∀ φ₁ φ₂ t ω, Θ (testSub φ₁ φ₂) t ω = Θ φ₁ t ω - Θ φ₂ t ω)
    (hIntΘ : ∀ φ t, Integrable (Θ φ t) μ)
    (hIntR : ∀ t, Integrable (R t) μ)
    (hCenteredΘ : ∀ φ t, (∫ ω, Θ φ t ω ∂μ) = 0)
    (hCenteredR : ∀ t, (∫ ω, R t ω ∂μ) = 0)
    (hDecomp : ∀ φ t ω, Θ φ t ω = Θ_eq φ t ω - testInt φ * R t ω + E φ t ω)
    (hR2 : ∀ t, Integrable (fun ω => (R t ω) ^ 2) μ)
    (hEq2 : ∀ φ t, Integrable (fun ω => (Θ_eq φ t ω) ^ 2) μ)
    (hE2 : ∀ φ t, Integrable (fun ω => (E φ t ω) ^ 2) μ)
    (hCrossREq : ∀ φ t, Integrable (fun ω => R t ω * Θ_eq φ t ω) μ)
    (hCrossRE : ∀ φ t, Integrable (fun ω => R t ω * E φ t ω) μ)
    (hCrossEqE : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * E φ₂ t ω) μ)
    (hCrossEqEq : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * Θ_eq φ₂ t ω) μ)
    (hCrossEE : ∀ φ₁ φ₂ t, Integrable (fun ω => E φ₁ t ω * E φ₂ t ω) μ)
    (hEqBound : ∀ φ, ∃ M_eq : ℝ, 0 ≤ M_eq ∧ ∀ t, 0 < t → (∫ ω, (Θ_eq φ t ω) ^ 2 ∂μ) ≤ M_eq)
    (hRLim : Tendsto (fun t : ℝ => (∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds C_g))
    (hELim : ∀ φ, Tendsto (fun t : ℝ => (∫ ω, (E φ t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds 0)) :
    (∀ φ t, Integrable (fun ω => t ^ (-(1 : ℝ) / 4) * Θ φ t ω) μ ∧
      (∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ t ω) ∂μ) = 0) ∧
    (∀ t, Integrable (fun ω => t ^ (-(1 : ℝ) / 4) * R t ω) μ ∧
      (∫ ω, (t ^ (-(1 : ℝ) / 4) * R t ω) ∂μ) = 0) ∧
    (∀ φ₁ φ₂ : Test,
      Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ₁ t ω - (∫ ω', t ^ (-(1 : ℝ) / 4) * Θ φ₁ t ω' ∂μ)) *
             (t ^ (-(1 : ℝ) / 4) * Θ φ₂ t ω - (∫ ω', t ^ (-(1 : ℝ) / 4) * Θ φ₂ t ω' ∂μ)) ∂μ)
        atTop (nhds (C_g * testInt φ₁ * testInt φ₂))) ∧
    (∀ φ₁ φ₂ : Test, testInt φ₁ = testInt φ₂ →
      Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * (Θ φ₁ t ω - Θ φ₂ t ω)) ^ 2 ∂μ)
        atTop (nhds 0)) := by
  have hBase := bulk_common_response_cross_covariance_transfer_proof μ C_g testInt Θ Θ_eq E R
    hDecomp hR2 hEq2 hE2 hCrossREq hCrossRE hCrossEqE hCrossEqEq hCrossEE hEqBound hRLim hELim
  have hMeanΘ : ∀ φ t, (∫ ω, t ^ (-(1 : ℝ) / 4) * Θ φ t ω ∂μ) = 0 := fun φ t => by
    rw [integral_const_mul, hCenteredΘ φ t, mul_zero]
  have hMeanR : ∀ t, (∫ ω, t ^ (-(1 : ℝ) / 4) * R t ω ∂μ) = 0 := fun t => by
    rw [integral_const_mul, hCenteredR t, mul_zero]
  refine ⟨fun φ t => ⟨(hIntΘ φ t).const_mul _, hMeanΘ φ t⟩,
    fun t => ⟨(hIntR t).const_mul _, hMeanR t⟩, ?_, ?_⟩
  · intro φ₁ φ₂
    simpa [hMeanΘ] using hBase.2.2 φ₁ φ₂
  · intro φ₁ φ₂ hEq
    have hSub := hBase.2.2 (testSub φ₁ φ₂) (testSub φ₁ φ₂)
    rw [hTestIntSub φ₁ φ₂, hEq, sub_self, mul_zero] at hSub
    refine hSub.congr fun t => ?_
    congr 1; funext ω; rw [hLinearSub φ₁ φ₂ t ω, sq]

/-! ### Uniform convergence in probability, and convergence in distribution in `C([0, T₀], ℝ^m)` -/

/-- Corollary 7.2, uniform convergence on a bounded interval. For the `φ` in a finite list let `t ↦ D A φ t` be continuous on
`[0, T₀]`, let `D A φ t → 0` in mean square for every `t`, and let `E[(D A φ t - D A φ s)⁸] ≤ C₈ |t - s|²` for all `A`. Then the
probability that `sup_{t ≤ T₀} |D A φ t| ≥ ε` for some `φ` in the list tends to zero as `A → ∞`, for every `ε > 0`. -/
theorem bulk_joint_uniform_prob_convergence_proof
    {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T₀ : ℝ} (hT₀ : 0 < T₀) (L : List Test)
    (D : ℝ → Test → ℝ → Ω → ℝ)
    (hCont : ∀ A : ℝ, ∀ φ ∈ L, ∀ ω : Ω, ContinuousOn (fun t => D A φ t ω) (Set.Icc 0 T₀))
    (hPtL2Int : ∀ A : ℝ, ∀ φ ∈ L, ∀ t ∈ Set.Icc 0 T₀,
      Integrable (fun ω => (D A φ t ω) ^ 2) μ)
    (hPtL2 : ∀ φ ∈ L, ∀ t ∈ Set.Icc 0 T₀,
      Tendsto (fun A : ℝ => ∫ ω, (D A φ t ω) ^ 2 ∂μ) atTop (nhds 0))
    (hMom8 : ∃ C₈ : ℝ, 0 ≤ C₈ ∧ ∀ A : ℝ, ∀ φ ∈ L, ∀ s ∈ Set.Icc 0 T₀, ∀ t ∈ Set.Icc 0 T₀,
      Integrable (fun ω => (D A φ t ω - D A φ s ω) ^ 8) μ ∧
      (∫ ω, (D A φ t ω - D A φ s ω) ^ 8 ∂μ) ≤ C₈ * |t - s| ^ 2) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun A : ℝ =>
        μ.real {ω : Ω | ∃ φ ∈ L, ε ≤ sSup ((fun t => |D A φ t ω|) '' Set.Icc 0 T₀)})
        atTop (nhds 0) := by
  obtain ⟨C₈, hC₈, hM8⟩ := hMom8
  intro ε hε
  have hSingle : ∀ φ ∈ L,
      Tendsto (fun A : ℝ =>
        μ.real {ω : Ω | ε ≤ sSup ((fun t => |D A φ t ω|) '' Set.Icc 0 T₀)})
        atTop (nhds 0) := by
    intro φ hφ
    rw [Metric.tendsto_atTop]
    intro η hη
    set r : ℝ := (2 : ℝ) ^ (-((1 : ℝ) / 16))
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_lt1 : r < 1 := by
      dsimp [r]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    set c : ℝ := (ε / 2) * (1 - r)
    have hc_pos : 0 < c := mul_pos (by linarith) (sub_pos.mpr hr_lt1)
    have hr8 : r ^ 8 = (2 : ℝ) ^ (-((1 : ℝ) / 2)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; norm_num
    set q : ℝ := (2 : ℝ) ^ (-((1 : ℝ) / 2))
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have hq_lt1 : q < 1 := by
      dsimp [q]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    set K_tail : ℝ := C₈ * T₀ ^ 2 / c ^ 8 * (1 - q)⁻¹
    have hPowZero : Tendsto (fun m : ℕ => K_tail * ((2 : ℝ)⁻¹) ^ m) atTop (nhds 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul K_tail
      simpa using h
    obtain ⟨m, hm_tail⟩ := (hPowZero.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 2))).exists
    have hGridSum : Tendsto (fun A : ℝ =>
        ∑ j ∈ Finset.range (2 ^ m + 1),
          (4 / ε ^ 2) * ∫ ω, (D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω) ^ 2 ∂μ)
        atTop (nhds 0) := by
      have hEach : ∀ j ∈ Finset.range (2 ^ m + 1),
          Tendsto (fun A : ℝ =>
            (4 / ε ^ 2) * ∫ ω, (D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω) ^ 2 ∂μ)
            atTop (nhds 0) := fun j hj => by
        have hj_le : j ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hmem : (j : ℝ) * T₀ / (2 : ℝ) ^ m ∈ Set.Icc 0 T₀ := by
          constructor
          · positivity
          · rw [div_le_iff₀ (by positivity)]
            have : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hj_le
            nlinarith
        simpa [mul_zero] using (hPtL2 φ hφ _ hmem).const_mul (4 / ε ^ 2)
      simpa using tendsto_finsetSum (Finset.range (2 ^ m + 1)) hEach
    obtain ⟨A₀, hA₀⟩ := (Metric.tendsto_atTop.mp hGridSum) (η / 2) (by linarith)
    refine ⟨A₀, fun A hA => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    let gridBad : Set Ω := ⋃ j ∈ Finset.range (2 ^ m + 1),
      {ω | ε / 2 ≤ |D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω|}
    let levelBad : ℕ → Set Ω := fun k => ⋃ i ∈ Finset.range (2 ^ (m + k)),
      {ω | c * r ^ k ≤
        |D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω -
         D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω|}
    have hCover : {ω : Ω | ε ≤ sSup ((fun t => |D A φ t ω|) '' Set.Icc 0 T₀)} ⊆
        gridBad ∪ ⋃ k : ℕ, levelBad k := by
      intro ω hω
      by_contra hNot
      have hG_lt : ∀ j ∈ Finset.range (2 ^ m + 1),
          |D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω| < ε / 2 := fun j hj => by
        by_contra hge
        exact hNot (Or.inl (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, not_lt.mp hge⟩⟩))
      have hL_lt : ∀ k : ℕ, ∀ i ∈ Finset.range (2 ^ (m + k)),
          |D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω -
           D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω| < c * r ^ k := fun k i hi => by
        by_contra hge
        exact hNot (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, not_lt.mp hge⟩⟩⟩))
      have hG_strict : ∃ γ : ℝ, 0 < γ ∧ ∀ j ∈ Finset.range (2 ^ m + 1),
          |D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω| ≤ ε / 2 - γ := by
        set M₀ := (Finset.range (2 ^ m + 1)).sup' (by simp)
          (fun j => |D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω|)
        have hM₀_lt : M₀ < ε / 2 := (Finset.sup'_lt_iff _).mpr hG_lt
        refine ⟨(ε / 2 - M₀) / 2, by linarith, fun j hj => ?_⟩
        have hle : |D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω| ≤ M₀ :=
          Finset.le_sup' (s := Finset.range (2 ^ m + 1))
            (f := fun k => |D A φ ((k : ℝ) * T₀ / (2 : ℝ) ^ m) ω|) hj
        linarith
      obtain ⟨γ, hγ, hG_le⟩ := hG_strict
      have hInd' : ∀ N : ℕ, ∀ j ∈ Finset.range (2 ^ (m + N) + 1),
          |D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ (m + N)) ω| ≤ ε - γ := by
        intro N j hj
        have hbase : ∀ N' : ℕ, ∀ j' ∈ Finset.range (2 ^ (m + N') + 1),
            |D A φ ((j' : ℝ) * T₀ / (2 : ℝ) ^ (m + N')) ω| ≤
              (ε / 2 - γ) + ∑ k ∈ Finset.range N', c * r ^ k := by
          intro N'
          induction N' with
          | zero =>
            intro j' hj'
            simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hj' ⊢
            exact hG_le j' hj'
          | succ N' ih' =>
            intro j' hj'
            have hj'_le : j' ≤ 2 ^ (m + (N' + 1)) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
            rw [Finset.sum_range_succ]
            rcases Nat.even_or_odd j' with ⟨i, rfl⟩ | ⟨i, rfl⟩
            · have hi_mem : i ∈ Finset.range (2 ^ (m + N') + 1) := by
                rw [Finset.mem_range]
                rw [show m + (N' + 1) = (m + N') + 1 by omega, pow_succ] at hj'_le; omega
              have hpt : ((i + i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + (N' + 1)) =
                  (i : ℝ) * T₀ / (2 : ℝ) ^ (m + N') := by
                rw [show m + (N' + 1) = (m + N') + 1 by omega, pow_succ]; push_cast; field_simp; ring
              rw [hpt]
              linarith [ih' i hi_mem, mul_nonneg hc_pos.le (pow_nonneg hr_pos.le N')]
            · have hi_lt : i < 2 ^ (m + N') := by
                rw [show m + (N' + 1) = (m + N') + 1 by omega, pow_succ] at hj'_le; omega
              have hi_mem1 : i ∈ Finset.range (2 ^ (m + N') + 1) := by rw [Finset.mem_range]; omega
              have hi_mem2 : i ∈ Finset.range (2 ^ (m + N')) := Finset.mem_range.mpr hi_lt
              have hpt : ((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + (N' + 1)) =
                  (i : ℝ) * T₀ / (2 : ℝ) ^ (m + N') := by
                rw [show m + (N' + 1) = (m + N') + 1 by omega, pow_succ]; push_cast; field_simp
              have htri := abs_add_le
                (D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + (N' + 1))) ω)
                (D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + (N' + 1))) ω -
                 D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + (N' + 1))) ω)
              rw [add_sub_cancel] at htri
              have hleft : |D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + (N' + 1))) ω| =
                  |D A φ ((i : ℝ) * T₀ / (2 : ℝ) ^ (m + N')) ω| := by rw [hpt]
              have hL := hL_lt N' i hi_mem2
              have hIdx : m + (N' + 1) = m + N' + 1 := by omega
              have hright :
                  |D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + (N' + 1))) ω -
                   D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + (N' + 1))) ω| =
                  |D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + N' + 1)) ω -
                   D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + N' + 1)) ω| := by rw [hIdx]
              linarith [ih' i hi_mem1, hL, htri, hleft, hright]
        have hgeo : (∑ k ∈ Finset.range N, c * r ^ k) ≤ ε / 2 := by
          rw [← Finset.mul_sum]
          have hsum_le : (∑ k ∈ Finset.range N, r ^ k) ≤ (1 - r)⁻¹ := by
            have := (summable_geometric_of_lt_one hr_pos.le hr_lt1).sum_le_tsum
              (Finset.range N) (fun k _ => pow_nonneg hr_pos.le k)
            rwa [tsum_geometric_of_lt_one hr_pos.le hr_lt1] at this
          have h1 := mul_le_mul_of_nonneg_left hsum_le hc_pos.le
          have h2 : c * (1 - r)⁻¹ = ε / 2 := by
            dsimp only [c]; field_simp [(sub_pos.mpr hr_lt1).ne']
          linarith
        linarith [hbase N j hj]
      have hSup_le : sSup ((fun t => |D A φ t ω|) '' Set.Icc 0 T₀) ≤ ε - γ := by
        refine csSup_le ⟨|D A φ 0 ω|, 0, ⟨le_rfl, hT₀.le⟩, rfl⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        by_contra hgt
        push Not at hgt
        have hContAbs := (continuous_abs.comp_continuousOn (hCont A φ hφ ω)) t ht
        rw [Metric.continuousWithinAt_iff] at hContAbs
        obtain ⟨δ, hδ, hBall⟩ := hContAbs ((|D A φ t ω| - (ε - γ)) / 2) (by linarith)
        obtain ⟨N, hN⟩ := exists_nat_gt (T₀ / δ)
        have h2pow : T₀ / δ < (2 : ℝ) ^ (m + N) := by
          have h1 : (N : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ m + N)
          have h2 : ((m + N : ℕ) : ℝ) < (2 : ℝ) ^ (m + N) := by exact_mod_cast Nat.lt_two_pow_self
          linarith
        set j : ℕ := Nat.floor (t * (2 : ℝ) ^ (m + N) / T₀)
        have hj_le : j ≤ 2 ^ (m + N) := by
          apply Nat.floor_le_of_le
          push_cast; rw [div_le_iff₀ hT₀]
          nlinarith [ht.2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m + N)]
        have hj_mem : j ∈ Finset.range (2 ^ (m + N) + 1) := by rw [Finset.mem_range]; omega
        have hpt_mem : (j : ℝ) * T₀ / (2 : ℝ) ^ (m + N) ∈ Set.Icc 0 T₀ := by
          constructor
          · positivity
          · rw [div_le_iff₀ (by positivity)]
            have : (j : ℝ) ≤ (2 : ℝ) ^ (m + N) := by exact_mod_cast hj_le
            nlinarith
        have hdist : dist ((j : ℝ) * T₀ / (2 : ℝ) ^ (m + N)) t < δ := by
          rw [Real.dist_eq]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + N) := by positivity
          have hfl_le : (j : ℝ) ≤ t * (2 : ℝ) ^ (m + N) / T₀ :=
            Nat.floor_le (by have := ht.1; positivity)
          have hfl_gt : t * (2 : ℝ) ^ (m + N) / T₀ - 1 < (j : ℝ) := Nat.sub_one_lt_floor _
          have hstep : T₀ / (2 : ℝ) ^ (m + N) < δ := by
            rw [div_lt_iff₀ hpos]; linarith [(div_lt_iff₀ hδ).mp h2pow]
          have hle1 : (j : ℝ) * T₀ / (2 : ℝ) ^ (m + N) ≤ t := by
            rw [div_le_iff₀ hpos]
            have hmul := (le_div_iff₀ hT₀).mp hfl_le
            linarith
          have hgt1 : t - T₀ / (2 : ℝ) ^ (m + N) < (j : ℝ) * T₀ / (2 : ℝ) ^ (m + N) := by
            have h1 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hfl_gt hT₀) hpos
            have h2 : (t * (2 : ℝ) ^ (m + N) / T₀ - 1) * T₀ / (2 : ℝ) ^ (m + N) =
                t - T₀ / (2 : ℝ) ^ (m + N) := by field_simp [hT₀.ne', hpos.ne']
            linarith
          rw [abs_of_nonpos (by linarith)]; linarith
        have hclose : |(|D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ (m + N)) ω| - |D A φ t ω|)| <
            (|D A φ t ω| - (ε - γ)) / 2 := by
          simpa [Real.dist_eq] using hBall hpt_mem hdist
        have hpt_le := hInd' N j hj_mem
        have hneg : -((|D A φ t ω| - (ε - γ)) / 2) <
            |D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ (m + N)) ω| - |D A φ t ω| := (abs_lt.mp hclose).1
        linarith
      change ε ≤ sSup ((fun t => |D A φ t ω|) '' Set.Icc 0 T₀) at hω
      linarith
    have hGridBad_le : μ.real gridBad < η / 2 := by
      have h1 : μ.real gridBad ≤ ∑ j ∈ Finset.range (2 ^ m + 1),
          μ.real {ω | ε / 2 ≤ |D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω|} :=
        measureReal_biUnion_finset_le _ _
      have h2 : ∀ j ∈ Finset.range (2 ^ m + 1),
          μ.real {ω | ε / 2 ≤ |D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω|} ≤
            (4 / ε ^ 2) * ∫ ω, (D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω) ^ 2 ∂μ := by
        intro j hj
        have hj_le : j ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hmem : (j : ℝ) * T₀ / (2 : ℝ) ^ m ∈ Set.Icc 0 T₀ := by
          constructor
          · positivity
          · rw [div_le_iff₀ (by positivity)]
            have : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hj_le
            nlinarith
        have hsub : {ω | ε / 2 ≤ |D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω|} ⊆
            {ω | (ε / 2) ^ 2 ≤ (D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω) ^ 2} := fun ω hω => by
          change ε / 2 ≤ |D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω| at hω
          change (ε / 2) ^ 2 ≤ (D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω) ^ 2
          rw [← sq_abs (D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω)]
          exact pow_le_pow_left₀ (by linarith) hω 2
        have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          (hPtL2Int A φ hφ _ hmem) ((ε / 2) ^ 2)
        have hle := le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)) hmk
        have hdiv := (le_div_iff₀' (by positivity : (0 : ℝ) < (ε / 2) ^ 2)).mpr hle
        have hEq : (∫ ω, (D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω) ^ 2 ∂μ) / (ε / 2) ^ 2 =
            (4 / ε ^ 2) * ∫ ω, (D A φ ((j : ℝ) * T₀ / (2 : ℝ) ^ m) ω) ^ 2 ∂μ := by
          field_simp [hε.ne']; ring
        linarith
      have h3 := le_trans h1 (Finset.sum_le_sum h2)
      have hA0_lt := hA₀ A hA
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))] at hA0_lt
      linarith
    have hLevel_le : ∀ k : ℕ, μ.real (levelBad k) ≤
        (C₈ * T₀ ^ 2 / c ^ 8) * ((2 : ℝ)⁻¹) ^ m * q ^ k := by
      intro k
      have h1 : μ.real (levelBad k) ≤ ∑ i ∈ Finset.range (2 ^ (m + k)),
          μ.real {ω | c * r ^ k ≤
            |D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω -
             D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω|} :=
        measureReal_biUnion_finset_le _ _
      have hEach : ∀ i ∈ Finset.range (2 ^ (m + k)),
          μ.real {ω | c * r ^ k ≤
            |D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω -
             D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω|} ≤
          C₈ * (T₀ / (2 : ℝ) ^ (m + k + 1)) ^ 2 / (c * r ^ k) ^ 8 := by
        intro i hi
        have hi_lt : i < 2 ^ (m + k) := Finset.mem_range.mp hi
        have hs_mem : ((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1) ∈ Set.Icc 0 T₀ := by
          constructor
          · positivity
          · rw [div_le_iff₀ (by positivity)]
            have : ((2 * i : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + k + 1) := by
              exact_mod_cast (show 2 * i ≤ 2 ^ (m + k + 1) by rw [pow_succ]; omega)
            nlinarith
        have ht_mem : ((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1) ∈ Set.Icc 0 T₀ := by
          constructor
          · positivity
          · rw [div_le_iff₀ (by positivity)]
            have : ((2 * i + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + k + 1) := by
              exact_mod_cast (show 2 * i + 1 ≤ 2 ^ (m + k + 1) by rw [pow_succ]; omega)
            nlinarith
        obtain ⟨hInt8, hBound8⟩ := hM8 A φ hφ _ hs_mem _ ht_mem
        have hdiff : |((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1) -
            ((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)| = T₀ / (2 : ℝ) ^ (m + k + 1) := by
          have heq : ((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1) -
              ((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1) = T₀ / (2 : ℝ) ^ (m + k + 1) := by
            push_cast; ring
          rw [heq, abs_of_pos (by positivity)]
        rw [hdiff] at hBound8
        have hsub : {ω | c * r ^ k ≤
            |D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω -
             D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω|} ⊆
            {ω | (c * r ^ k) ^ 8 ≤
              (D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω -
               D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω) ^ 8} := fun ω hω => by
          have heven : ∀ x : ℝ, |x| ^ 8 = x ^ 8 := fun x => by
            have : (8 : ℕ) = 2 * 4 := rfl
            rw [this, pow_mul, pow_mul, sq_abs]
          change c * r ^ k ≤
            |D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω -
             D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω| at hω
          change (c * r ^ k) ^ 8 ≤
            (D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω -
             D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω) ^ 8
          rw [← heven (D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω -
            D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω)]
          exact pow_le_pow_left₀ (mul_nonneg hc_pos.le (pow_nonneg hr_pos.le k)) hω 8
        have hnn8 : ∀ ω : Ω, (0 : ℝ) ≤
            (D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω -
             D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω) ^ 8 := fun ω => by
          have h8 : (8 : ℕ) = 2 * 4 := rfl
          rw [h8, pow_mul]
          exact pow_nonneg
            (sq_nonneg (D A φ (((2 * i + 1 : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω -
              D A φ (((2 * i : ℕ) : ℝ) * T₀ / (2 : ℝ) ^ (m + k + 1)) ω)) 4
        have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hnn8)
          hInt8 ((c * r ^ k) ^ 8)
        have hle := le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity))
          (le_trans hmk hBound8)
        exact (le_div_iff₀' (by positivity)).mpr hle
      have hSum := le_trans h1 (Finset.sum_le_sum hEach)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSum
      have hAlg : ((2 ^ (m + k) : ℕ) : ℝ) * (C₈ * (T₀ / (2 : ℝ) ^ (m + k + 1)) ^ 2 / (c * r ^ k) ^ 8) ≤
          (C₈ * T₀ ^ 2 / c ^ 8) * ((2 : ℝ)⁻¹) ^ m * q ^ k := by
        have hrk8 : (r ^ k) ^ 8 = q ^ k := by
          rw [← pow_mul, mul_comm k 8, pow_mul, hr8]
        have h2mk : ((2 ^ (m + k) : ℕ) : ℝ) = (2 : ℝ) ^ m * (2 : ℝ) ^ k := by
          push_cast; rw [pow_add]
        have h2mk1 : ((2 : ℝ) ^ (m + k + 1)) ^ 2 = 4 * ((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ k) ^ 2 := by
          rw [pow_succ, pow_add]; ring
        have h2k_q : ((2 : ℝ) ^ k)⁻¹ / q ^ k = q ^ k := by
          have hqq : q * q = (2 : ℝ)⁻¹ := by
            dsimp only [q]
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            norm_num
          rw [div_eq_iff (pow_pos hq_pos k).ne', ← mul_pow, hqq, inv_pow]
        rw [h2mk, div_pow, h2mk1, mul_pow, hrk8]
        have hEq : (2 : ℝ) ^ m * (2 : ℝ) ^ k *
            (C₈ * (T₀ ^ 2 / (4 * ((2 : ℝ) ^ m) ^ 2 * ((2 : ℝ) ^ k) ^ 2)) / (c ^ 8 * q ^ k)) =
            (1 / 4 : ℝ) * ((C₈ * T₀ ^ 2 / c ^ 8) * ((2 : ℝ)⁻¹) ^ m * (((2 : ℝ) ^ k)⁻¹ / q ^ k)) := by
          rw [inv_pow]
          field_simp [hc_pos.ne', (pow_pos hq_pos k).ne']
        rw [hEq, h2k_q]
        have hnn : 0 ≤ (C₈ * T₀ ^ 2 / c ^ 8) * ((2 : ℝ)⁻¹) ^ m * q ^ k := by positivity
        linarith
      exact le_trans hSum hAlg
    have hUnion_le : μ.real (⋃ k : ℕ, levelBad k) < η / 2 := by
      have hSumm : Summable (fun k : ℕ => (C₈ * T₀ ^ 2 / c ^ 8) * ((2 : ℝ)⁻¹) ^ m * q ^ k) :=
        (summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _
      have hENN : μ (⋃ k : ℕ, levelBad k) ≤ ∑' k : ℕ, μ (levelBad k) :=
        measure_iUnion_le levelBad
      have hReal : μ.real (⋃ k : ℕ, levelBad k) ≤
          ∑' k : ℕ, (C₈ * T₀ ^ 2 / c ^ 8) * ((2 : ℝ)⁻¹) ^ m * q ^ k := by
        have hfin : ∑' k : ℕ, μ (levelBad k) ≤
            ENNReal.ofReal (∑' k : ℕ, (C₈ * T₀ ^ 2 / c ^ 8) * ((2 : ℝ)⁻¹) ^ m * q ^ k) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hSumm]
          refine ENNReal.tsum_le_tsum fun k => ?_
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal (hLevel_le k)
        have hle := le_trans hENN hfin
        rw [Measure.real]
        calc (μ (⋃ k : ℕ, levelBad k)).toReal
            ≤ (ENNReal.ofReal (∑' k : ℕ, (C₈ * T₀ ^ 2 / c ^ 8) * ((2 : ℝ)⁻¹) ^ m * q ^ k)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
          _ = ∑' k : ℕ, (C₈ * T₀ ^ 2 / c ^ 8) * ((2 : ℝ)⁻¹) ^ m * q ^ k :=
              ENNReal.toReal_ofReal (tsum_nonneg fun k => by positivity)
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1] at hReal
      have hEq : (C₈ * T₀ ^ 2 / c ^ 8) * ((2 : ℝ)⁻¹) ^ m * (1 - q)⁻¹ =
          K_tail * ((2 : ℝ)⁻¹) ^ m := by dsimp [K_tail]; ring
      linarith [hm_tail]
    calc μ.real {ω : Ω | ε ≤ sSup ((fun t => |D A φ t ω|) '' Set.Icc 0 T₀)}
        ≤ μ.real (gridBad ∪ ⋃ k : ℕ, levelBad k) := measureReal_mono hCover
      _ ≤ μ.real gridBad + μ.real (⋃ k : ℕ, levelBad k) := measureReal_union_le _ _
      _ < η / 2 + η / 2 := add_lt_add hGridBad_le hUnion_le
      _ = η := by ring
  induction L with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, Set.ofPred_false, measureReal_empty]
    exact tendsto_const_nhds
  | cons φ₀ L' ih =>
    have hHead := hSingle φ₀ List.mem_cons_self
    have hTail := ih
      (fun A φ hφ => hCont A φ (List.mem_cons_of_mem _ hφ))
      (fun A φ hφ => hPtL2Int A φ (List.mem_cons_of_mem _ hφ))
      (fun φ hφ => hPtL2 φ (List.mem_cons_of_mem _ hφ))
      (fun A φ hφ => hM8 A φ (List.mem_cons_of_mem _ hφ))
      (fun φ hφ => hSingle φ (List.mem_cons_of_mem _ hφ))
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun A => ?_)
      (by simpa using hHead.add hTail)
    have hSub : {ω : Ω | ∃ φ ∈ φ₀ :: L', ε ≤ sSup ((fun t => |D A φ t ω|) '' Set.Icc 0 T₀)} ⊆
        {ω : Ω | ε ≤ sSup ((fun t => |D A φ₀ t ω|) '' Set.Icc 0 T₀)} ∪
        {ω : Ω | ∃ φ ∈ L', ε ≤ sSup ((fun t => |D A φ t ω|) '' Set.Icc 0 T₀)} := by
      rintro ω ⟨φ, hφ, hge⟩
      rcases List.mem_cons.mp hφ with rfl | hmem
      · exact Or.inl hge
      · exact Or.inr ⟨φ, hmem, hge⟩
    exact le_trans (measureReal_mono hSub) (measureReal_union_le _ _)

/-- Corollary 7.2, convergence in distribution in `C([0, T₀], Fin m → ℝ)` with `m = L.length`. If the components of
`X_C A - Xlim_C` tend to zero in mean square at every time and have eighth moments of increments at most `C₈ |t - s|²`, then
`X_C A` converges in distribution to `Xlim_C`. The proof uses `bulk_joint_uniform_prob_convergence_proof`. -/
theorem bulk_joint_tendstoInDistribution_C_proof
    {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T₀ : ℝ} (hT₀ : 0 < T₀) (L : List Test)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    (X_C : ℝ → Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))
    (Xlim_C : Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))
    (hMeasC : ∀ A : ℝ, AEMeasurable (X_C A) μ)
    (hPtL2Int : ∀ A : ℝ, ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => (X_C A ω t j - Xlim_C ω t j) ^ 2) μ)
    (hPtL2 : ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Tendsto (fun A : ℝ => ∫ ω, (X_C A ω t j - Xlim_C ω t j) ^ 2 ∂μ) atTop (nhds 0))
    (hMom8 : ∃ C₈ : ℝ, 0 ≤ C₈ ∧ ∀ A : ℝ, ∀ j : Fin L.length, ∀ s t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω =>
        ((X_C A ω t j - Xlim_C ω t j) - (X_C A ω s j - Xlim_C ω s j)) ^ 8) μ ∧
      (∫ ω, ((X_C A ω t j - Xlim_C ω t j) - (X_C A ω s j - Xlim_C ω s j)) ^ 8 ∂μ) ≤
        C₈ * |(t : ℝ) - (s : ℝ)| ^ 2) :
    TendstoInDistribution X_C atTop Xlim_C (fun _ => μ) μ := by
  apply TendstoInMeasure.tendstoInDistribution _ hMeasC
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  -- Express dist in C([0, T₀], Fin m → ℝ) via Fin.list and bulk_joint_uniform_prob_convergence_proof
  let idxList : List (Fin L.length) := List.finRange L.length
  let D : ℝ → Fin L.length → ℝ → Ω → ℝ := fun A j t ω =>
    if h : t ∈ Set.Icc (0 : ℝ) T₀ then X_C A ω ⟨t, h⟩ j - Xlim_C ω ⟨t, h⟩ j else 0
  have hContD : ∀ A : ℝ, ∀ j ∈ idxList, ∀ ω : Ω,
      ContinuousOn (fun t => D A j t ω) (Set.Icc 0 T₀) := by
    intro A j _ ω
    have hcont : Continuous (fun t : Set.Icc (0 : ℝ) T₀ => X_C A ω t j - Xlim_C ω t j) :=
      ((continuous_apply j).comp (X_C A ω).continuous).sub
        ((continuous_apply j).comp (Xlim_C ω).continuous)
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcont.congr fun t => ?_
    change X_C A ω t j - Xlim_C ω t j = D A j t.1 ω
    simp only [D, t.2, ↓reduceDIte]
  have hUnif := bulk_joint_uniform_prob_convergence_proof μ hT₀ idxList D hContD
    (fun A j _ t ht => by
      have hfun : (fun ω => (D A j t ω) ^ 2) = fun ω => (X_C A ω ⟨t, ht⟩ j - Xlim_C ω ⟨t, ht⟩ j) ^ 2 := by
        funext ω; simp only [D, ht, ↓reduceDIte]
      rw [hfun]; exact hPtL2Int A j ⟨t, ht⟩)
    (fun j _ t ht => by
      have hfun : (fun A => ∫ ω, (D A j t ω) ^ 2 ∂μ) =
          fun A => ∫ ω, (X_C A ω ⟨t, ht⟩ j - Xlim_C ω ⟨t, ht⟩ j) ^ 2 ∂μ := by
        funext A; congr 1; funext ω; simp only [D, ht, ↓reduceDIte]
      rw [hfun]; exact hPtL2 j ⟨t, ht⟩)
    (by
      obtain ⟨C₈, hC₈, hM⟩ := hMom8
      refine ⟨C₈, hC₈, fun A j _ s hs t ht => ?_⟩
      have hfun : (fun ω => (D A j t ω - D A j s ω) ^ 8) =
          fun ω => ((X_C A ω ⟨t, ht⟩ j - Xlim_C ω ⟨t, ht⟩ j) -
            (X_C A ω ⟨s, hs⟩ j - Xlim_C ω ⟨s, hs⟩ j)) ^ 8 := by
        funext ω; simp only [D, hs, ht, ↓reduceDIte]
      rw [hfun]; exact hM A j ⟨s, hs⟩ ⟨t, ht⟩)
    (ε / 2) (by linarith)
  have hToENN : Tendsto (fun A : ℝ =>
      μ {ω : Ω | ∃ j ∈ idxList, ε / 2 ≤ sSup ((fun t => |D A j t ω|) '' Set.Icc 0 T₀)})
      atTop (nhds 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hUnif
    rw [ENNReal.ofReal_zero] at h1
    refine h1.congr fun A => ?_
    exact ENNReal.ofReal_toReal (measure_ne_top μ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hToENN (fun _ => bot_le) ?_
  intro A
  refine measure_mono fun ω hω => ?_
  change ε ≤ dist (X_C A ω) (Xlim_C ω) at hω
  have hne : (Set.range (fun t : Set.Icc (0 : ℝ) T₀ => dist (X_C A ω t) (Xlim_C ω t))).Nonempty :=
    ⟨dist (X_C A ω ⟨0, le_rfl, hT₀.le⟩) (Xlim_C ω ⟨0, le_rfl, hT₀.le⟩), ⟨⟨0, le_rfl, hT₀.le⟩, rfl⟩⟩
  have hdist_eq : dist (X_C A ω) (Xlim_C ω) =
      sSup (Set.range (fun t : Set.Icc (0 : ℝ) T₀ => dist (X_C A ω t) (Xlim_C ω t))) := by
    rw [dist_eq_norm, ContinuousMap.norm_eq_iSup_norm]
    simp_rw [ContinuousMap.coe_sub, Pi.sub_apply, ← dist_eq_norm]
    rfl
  rw [hdist_eq] at hω
  have hlt : ε / 2 < sSup (Set.range (fun t : Set.Icc (0 : ℝ) T₀ => dist (X_C A ω t) (Xlim_C ω t))) :=
    by linarith
  obtain ⟨_, ⟨t, rfl⟩, ht_gt⟩ := exists_lt_of_lt_csSup hne hlt
  have hnot_le : ¬ dist (X_C A ω t) (Xlim_C ω t) ≤ ε / 2 := not_le.mpr ht_gt
  rw [dist_pi_le_iff (by linarith : (0 : ℝ) ≤ ε / 2)] at hnot_le
  push Not at hnot_le
  obtain ⟨j, hj_gt⟩ := hnot_le
  rw [Real.dist_eq] at hj_gt
  refine ⟨j, List.mem_finRange j, ?_⟩
  have hBdd : BddAbove ((fun u => |D A j u ω|) '' Set.Icc 0 T₀) :=
    (isCompact_Icc.image_of_continuousOn
      (continuous_abs.comp_continuousOn (hContD A j (List.mem_finRange j) ω))).bddAbove
  have hle : |D A j (t : ℝ) ω| ≤ sSup ((fun u => |D A j u ω|) '' Set.Icc 0 T₀) :=
    le_csSup hBdd ⟨(t : ℝ), t.2, rfl⟩
  have hval : D A j (t : ℝ) ω = X_C A ω t j - Xlim_C ω t j := by simp only [D, t.2, ↓reduceDIte]
  rw [hval] at hle
  linarith

/-- Corollary 7.2, convergence of paths from two hypotheses. Suppose that `X_A(t, j) + (∫ φ_j) R(t) → 0` in mean square for all
`t` and `j`, and that the eighth moments of the increments of this sum are at most `C |t - s|²` for all `A`. Then `X_A`
converges in distribution in `C([0, T₀])`, jointly for the finite list of tests, to `-(∫ φ_j) R`. -/
theorem bulk_parabolic_common_response_tendstoInDistribution_proof
    {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T₀ : ℝ} (hT₀ : 0 < T₀) (L : List Test) (testInt : Test → ℝ)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    (X_C : ℝ → Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))
    (R_C : Ω → C(Set.Icc (0 : ℝ) T₀, ℝ))
    (hMeasC : ∀ A : ℝ, AEMeasurable (X_C A) μ)
    (hPtL2Int : ∀ A : ℝ, ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2) μ)
    (hPtL2 : ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Tendsto (fun A : ℝ => ∫ ω, (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2 ∂μ)
        atTop (nhds 0))
    (hMom8 : ∃ C₈ : ℝ, 0 ≤ C₈ ∧ ∀ A : ℝ, ∀ j : Fin L.length, ∀ s t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω =>
        ((X_C A ω t j + testInt (L.get j) * R_C ω t) -
         (X_C A ω s j + testInt (L.get j) * R_C ω s)) ^ 8) μ ∧
      (∫ ω, ((X_C A ω t j + testInt (L.get j) * R_C ω t) -
         (X_C A ω s j + testInt (L.get j) * R_C ω s)) ^ 8 ∂μ) ≤
        C₈ * |(t : ℝ) - (s : ℝ)| ^ 2) :
    let Xlim_C : Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun ω =>
      ⟨fun t j => -(testInt (L.get j)) * R_C ω t,
        continuous_pi fun _j => continuous_const.mul (R_C ω).continuous⟩
    TendstoInDistribution X_C atTop Xlim_C (fun _ => μ) μ := by
  intro Xlim_C
  have hSub : ∀ A ω t j,
      X_C A ω t j - Xlim_C ω t j = X_C A ω t j + testInt (L.get j) * R_C ω t := by
    intro A ω t j
    change X_C A ω t j - (-(testInt (L.get j)) * R_C ω t) = _
    ring
  refine bulk_joint_tendstoInDistribution_C_proof μ hT₀ L X_C Xlim_C hMeasC
    (fun A j t => by simpa [hSub] using hPtL2Int A j t)
    (fun j t => by simpa [hSub] using hPtL2 j t) ?_
  obtain ⟨C₈, hC₈, hM⟩ := hMom8
  exact ⟨C₈, hC₈, fun A j s t => by simpa [hSub] using hM A j s t⟩

/-- Eighth moment of a centered real Gaussian `Z ~ N(0, v)` with `v ≤ σ²`: `Z⁸` is integrable and
`E[Z⁸] ≤ (2 * 8⁸ * exp(1/2)) * σ⁸`. For `σ = C |t - s|^{1/4}` the bound is of order `|t - s|²`. -/
theorem gaussianReal_eighth_moment_bound
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : 0 < σ) {v : NNReal} (hv : (v : ℝ) ≤ σ ^ 2)
    (Z : Ω → ℝ) (hLaw : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 v) μ) :
    Integrable (fun ω => (Z ω) ^ 8) μ ∧
    (∫ ω, (Z ω) ^ 8 ∂μ) ≤ 2 * (8 : ℝ) ^ 8 * Real.exp (1 / 2 : ℝ) * σ ^ 8 := by
  have hmgf1 : ProbabilityTheory.mgf Z μ σ⁻¹ = Real.exp ((v : ℝ) * σ⁻¹ ^ 2 / 2) := by
    simpa using ProbabilityTheory.mgf_gaussianReal hLaw σ⁻¹
  have hmgf2 : ProbabilityTheory.mgf Z μ (-σ⁻¹) = Real.exp ((v : ℝ) * σ⁻¹ ^ 2 / 2) := by
    simpa [neg_sq] using ProbabilityTheory.mgf_gaussianReal hLaw (-σ⁻¹)
  have hint1 : Integrable (fun ω => Real.exp (σ⁻¹ * Z ω)) μ := by
    rw [← ProbabilityTheory.mgf_pos_iff, hmgf1]; exact Real.exp_pos _
  have hint2 : Integrable (fun ω => Real.exp ((-σ⁻¹) * Z ω)) μ := by
    rw [← ProbabilityTheory.mgf_pos_iff, hmgf2]; exact Real.exp_pos _
  have hpt : ∀ ω : Ω, (Z ω) ^ 8 ≤
      (8 : ℝ) ^ 8 * σ ^ 8 * (Real.exp (σ⁻¹ * Z ω) + Real.exp ((-σ⁻¹) * Z ω)) := by
    intro ω
    have hlin : |Z ω| / (8 * σ) ≤ Real.exp (|Z ω| / (8 * σ)) := by
      linarith [Real.add_one_le_exp (|Z ω| / (8 * σ))]
    have hpow := pow_le_pow_left₀ (by positivity) hlin 8
    have hexp8 : (Real.exp (|Z ω| / (8 * σ))) ^ 8 = Real.exp (σ⁻¹ * |Z ω|) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp [hσ.ne']
    have hlhs : (|Z ω| / (8 * σ)) ^ 8 = (Z ω) ^ 8 / ((8 : ℝ) ^ 8 * σ ^ 8) := by
      rw [div_pow, mul_pow]
      congr 1
      have h8 : (8 : ℕ) = 2 * 4 := rfl
      rw [h8, pow_mul, pow_mul, sq_abs]
    rw [hexp8, hlhs, div_le_iff₀ (by positivity)] at hpow
    have habs_exp : Real.exp (σ⁻¹ * |Z ω|) ≤ Real.exp (σ⁻¹ * Z ω) + Real.exp ((-σ⁻¹) * Z ω) := by
      rcases le_total 0 (Z ω) with hp | hn
      · rw [abs_of_nonneg hp]; linarith [Real.exp_pos ((-σ⁻¹) * Z ω)]
      · rw [abs_of_nonpos hn, show σ⁻¹ * -Z ω = (-σ⁻¹) * Z ω by ring]
        linarith [Real.exp_pos (σ⁻¹ * Z ω)]
    calc (Z ω) ^ 8 ≤ Real.exp (σ⁻¹ * |Z ω|) * ((8 : ℝ) ^ 8 * σ ^ 8) := hpow
      _ ≤ (Real.exp (σ⁻¹ * Z ω) + Real.exp ((-σ⁻¹) * Z ω)) * ((8 : ℝ) ^ 8 * σ ^ 8) :=
          mul_le_mul_of_nonneg_right habs_exp (by positivity)
      _ = (8 : ℝ) ^ 8 * σ ^ 8 * (Real.exp (σ⁻¹ * Z ω) + Real.exp ((-σ⁻¹) * Z ω)) := by ring
  have hDom : Integrable (fun ω => (8 : ℝ) ^ 8 * σ ^ 8 *
      (Real.exp (σ⁻¹ * Z ω) + Real.exp ((-σ⁻¹) * Z ω))) μ := (hint1.add hint2).const_mul _
  have hZ8_int : Integrable (fun ω => (Z ω) ^ 8) μ := by
    refine Integrable.mono' hDom (hLaw.aemeasurable.pow_const 8).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    have hnn : 0 ≤ (Z ω) ^ 8 := by
      have h8 : (8 : ℕ) = 2 * 4 := rfl
      rw [h8, pow_mul]; exact pow_nonneg (sq_nonneg _) 4
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hpt ω
  refine ⟨hZ8_int, ?_⟩
  have hMono := integral_mono hZ8_int hDom hpt
  rw [integral_const_mul, integral_add hint1 hint2] at hMono
  have hExpLe : Real.exp ((v : ℝ) * σ⁻¹ ^ 2 / 2) ≤ Real.exp (1 / 2 : ℝ) := by
    apply Real.exp_le_exp.mpr
    have h1 : (v : ℝ) * σ⁻¹ ^ 2 ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (sq_pos_of_pos hσ)]
      exact hv
    linarith
  have hI1 : (∫ ω, Real.exp (σ⁻¹ * Z ω) ∂μ) ≤ Real.exp (1 / 2 : ℝ) := by
    have : ProbabilityTheory.mgf Z μ σ⁻¹ = ∫ ω, Real.exp (σ⁻¹ * Z ω) ∂μ := rfl
    linarith
  have hI2 : (∫ ω, Real.exp ((-σ⁻¹) * Z ω) ∂μ) ≤ Real.exp (1 / 2 : ℝ) := by
    have : ProbabilityTheory.mgf Z μ (-σ⁻¹) = ∫ ω, Real.exp ((-σ⁻¹) * Z ω) ∂μ := rfl
    linarith
  have hSum : (∫ ω, Real.exp (σ⁻¹ * Z ω) ∂μ) + (∫ ω, Real.exp ((-σ⁻¹) * Z ω) ∂μ) ≤
      2 * Real.exp (1 / 2 : ℝ) := by linarith
  have hMul := mul_le_mul_of_nonneg_left hSum (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ 8 * σ ^ 8)
  linarith

/-- Corollary 7.2, `bulk_parabolic_common_response_tendstoInDistribution_proof` with Gaussian increments. The increments of
`X_A(t, j) + (∫ φ_j) R(t)` are centered Gaussian with standard deviation at most `C |t - s|^{1/4}`. The hypotheses are needed for
`A ≥ 1` only, and the statement uses `X_1` in place of `X_A` for `A < 1`. -/
theorem bulk_parabolic_gaussian_tendstoInDistribution_proof
    {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T₀ : ℝ} (hT₀ : 0 < T₀) (L : List Test) (testInt : Test → ℝ)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    (X_C : ℝ → Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))
    (R_C : Ω → C(Set.Icc (0 : ℝ) T₀, ℝ))
    (hMeasC : ∀ A : ℝ, 1 ≤ A → AEMeasurable (X_C A) μ)
    (hPtL2Int : ∀ A : ℝ, 1 ≤ A → ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2) μ)
    (hPtL2 : ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Tendsto (fun A : ℝ => ∫ ω, (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2 ∂μ)
        atTop (nhds 0))
    (hGaussInc : ∃ C_inc : ℝ, 0 < C_inc ∧ ∀ A : ℝ, 1 ≤ A → ∀ j : Fin L.length,
      ∀ s t : Set.Icc (0 : ℝ) T₀, ∃ v : NNReal,
        (v : ℝ) ≤ C_inc ^ 2 * Real.sqrt |(t : ℝ) - (s : ℝ)| ∧
        ProbabilityTheory.HasLaw
          (fun ω => (X_C A ω t j + testInt (L.get j) * R_C ω t) -
            (X_C A ω s j + testInt (L.get j) * R_C ω s))
          (ProbabilityTheory.gaussianReal 0 v) μ) :
    let Xlim_C : Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun ω =>
      ⟨fun t j => -(testInt (L.get j)) * R_C ω t,
        continuous_pi fun _j => continuous_const.mul (R_C ω).continuous⟩
    let X_ext : ℝ → Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun A =>
      if 1 ≤ A then X_C A else X_C 1
    TendstoInDistribution X_ext atTop Xlim_C (fun _ => μ) μ := by
  intro Xlim_C X_ext
  obtain ⟨C_inc, hCinc, hGI⟩ := hGaussInc
  have hMeasExt : ∀ A : ℝ, AEMeasurable (X_ext A) μ := fun A => by
    dsimp only [X_ext]
    split_ifs with hA
    · exact hMeasC A hA
    · exact hMeasC 1 le_rfl
  refine bulk_parabolic_common_response_tendstoInDistribution_proof μ hT₀ L testInt X_ext R_C
    hMeasExt ?_ ?_ ?_
  · intro A j t
    dsimp only [X_ext]
    split_ifs with hA
    · exact hPtL2Int A hA j t
    · exact hPtL2Int 1 le_rfl j t
  · intro j t
    refine (hPtL2 j t).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
    simp only [X_ext, hA, ↓reduceIte]
  · refine ⟨2 * (8 : ℝ) ^ 8 * Real.exp (1 / 2 : ℝ) * C_inc ^ 8, by positivity, ?_⟩
    intro A j s t
    have hCase : ∀ A' : ℝ, 1 ≤ A' →
        Integrable (fun ω =>
          ((X_C A' ω t j + testInt (L.get j) * R_C ω t) -
           (X_C A' ω s j + testInt (L.get j) * R_C ω s)) ^ 8) μ ∧
        (∫ ω, ((X_C A' ω t j + testInt (L.get j) * R_C ω t) -
           (X_C A' ω s j + testInt (L.get j) * R_C ω s)) ^ 8 ∂μ) ≤
          (2 * (8 : ℝ) ^ 8 * Real.exp (1 / 2 : ℝ) * C_inc ^ 8) * |(t : ℝ) - (s : ℝ)| ^ 2 := by
      intro A' hA'
      obtain ⟨v, hv, hLaw⟩ := hGI A' hA' j s t
      by_cases hst : (t : ℝ) = (s : ℝ)
      · have hEq : t = s := Subtype.ext hst
        subst hEq
        simp only [sub_self, zero_pow (by norm_num : 8 ≠ 0), abs_zero,
          zero_pow (by norm_num : 2 ≠ 0), mul_zero]
        exact ⟨integrable_zero _ _ _, by simp⟩
      · have hdist_pos : 0 < |(t : ℝ) - (s : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hst)
        set σ : ℝ := C_inc * |(t : ℝ) - (s : ℝ)| ^ ((1 : ℝ) / 4)
        have hσ_pos : 0 < σ := by dsimp [σ]; positivity
        have hσ_sq : σ ^ 2 = C_inc ^ 2 * Real.sqrt |(t : ℝ) - (s : ℝ)| := by
          dsimp only [σ]
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hdist_pos.le,
            Real.sqrt_eq_rpow]
          congr 2; norm_num
        have hσ8 : σ ^ 8 = C_inc ^ 8 * |(t : ℝ) - (s : ℝ)| ^ 2 := by
          dsimp only [σ]
          rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 8, ← Real.rpow_mul hdist_pos.le]
          have : ((1 : ℝ) / 4) * (8 : ℕ) = (2 : ℕ) := by norm_num
          rw [this, Real.rpow_natCast]
        have hB := gaussianReal_eighth_moment_bound μ hσ_pos (hσ_sq ▸ hv) _ hLaw
        refine ⟨hB.1, ?_⟩
        rw [hσ8] at hB
        linarith [hB.2]
    dsimp only [X_ext]
    split_ifs with hA
    · exact hCase A hA
    · exact hCase 1 le_rfl

end HardSphereFluctuations.Proofs
