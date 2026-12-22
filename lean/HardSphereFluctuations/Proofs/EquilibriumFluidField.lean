-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import HardSphereFluctuations.Proofs.BulkFiniteScaleField
public import HardSphereFluctuations.Proofs.BulkGaussianResponse
public import HardSphereFluctuations.Proofs.BulkSpatialFourier
public import HardSphereFluctuations.Proofs.EquilibriumGroundMode
public import HardSphereFluctuations.Proofs.GaussianPathRealization
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

namespace EqFluidField

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
noncomputable local instance : SMul ℝ (Lp.simpleFunc ℝ 2 (volume : Measure Vec3)) := Lp.simpleFunc.smul
noncomputable local instance : Module ℝ (Lp.simpleFunc ℝ 2 (volume : Measure Vec3)) := Lp.simpleFunc.module

/-! ### The Fourier transform as an isometry on `L²(ℝ³)` (`fourierL2`) -/

private lemma normSq3_nonneg_ef (x : Vec3) : 0 ≤ normSq3 x := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma normSq3_eq_sum_ef (x : Vec3) : normSq3 x = ∑ i : Fin 3, (x i) ^ 2 := by
  unfold normSq3 dot3
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

private lemma normSq3_pos_of_ne_zero_ef {k : Vec3} (hk : k ≠ 0) : 0 < normSq3 k := by
  refine lt_of_le_of_ne (normSq3_nonneg_ef k) (Ne.symm fun h0 => hk ?_)
  rw [normSq3_eq_sum_ef, Fin.sum_univ_three] at h0
  funext i; fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]

private lemma heatKernel3D_nonneg_ef {a : ℝ} (ha : 0 < a) (y : Vec3) : 0 ≤ heatKernel3D a y := by
  unfold heatKernel3D; positivity

private lemma heatKernel3D_integrable_and_integral_one {a : ℝ} (ha : 0 < a) :
    Integrable (heatKernel3D a) volume ∧ (∫ y : Vec3, heatKernel3D a y) = 1 := by
  have h4a : 0 < 4 * a := by positivity
  have h1D_int : Integrable (fun u : ℝ => Real.exp (-(1 / (4 * a)) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have h1D_val : (∫ u : ℝ, Real.exp (-(1 / (4 * a)) * u ^ 2)) = Real.sqrt (Real.pi / (1 / (4 * a))) :=
    integral_gaussian (1 / (4 * a))
  have hEq : (fun y : Vec3 => Real.exp (-(normSq3 y) / (4 * a))) =
      fun y => ∏ i : Fin 3, Real.exp (-(1 / (4 * a)) * (y i) ^ 2) := by
    funext y
    rw [normSq3_eq_sum_ef, Fin.sum_univ_three, Fin.prod_univ_three,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hExpInt : Integrable (fun y : Vec3 => Real.exp (-(normSq3 y) / (4 * a))) volume := by
    rw [hEq]; exact Integrable.fintype_prod fun _ => h1D_int
  have hExpVal : (∫ y : Vec3, Real.exp (-(normSq3 y) / (4 * a))) = (4 * Real.pi * a) ^ ((3 : ℝ) / 2) := by
    rw [hEq]
    have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
    rw [hVol, MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin 3) (u : ℝ) =>
      Real.exp (-(1 / (4 * a)) * u ^ 2))]
    simp only [h1D_val, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdiv : Real.pi / (1 / (4 * a)) = 4 * Real.pi * a := by field_simp [h4a.ne']
    rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((4 * Real.pi * a) ^ _) 3,
      ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  refine ⟨hExpInt.const_mul _, ?_⟩
  unfold heatKernel3D
  rw [integral_const_mul, hExpVal, ← Real.rpow_add (by positivity)]
  norm_num

private lemma heatKernel3D_rescaling {a : ℝ} (ha : 0 < a) (f : Vec3 → ℝ) :
    (∫ y : Vec3, heatKernel3D a y * f y) =
      ∫ z : Vec3, heatKernel3D 1 z * f (Real.sqrt a • z) := by
  have hSqrtPos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hScale := Measure.integral_comp_smul (volume : Measure Vec3)
    (fun y : Vec3 => heatKernel3D a y * f y) (Real.sqrt a)
  simp only [Module.finrank_fin_fun, abs_inv, abs_pow, abs_of_pos hSqrtPos, smul_eq_mul] at hScale
  have hEq : (fun z : Vec3 => heatKernel3D a (Real.sqrt a • z) * f (Real.sqrt a • z)) =
      fun z => ((Real.sqrt a) ^ 3)⁻¹ * (heatKernel3D 1 z * f (Real.sqrt a • z)) := by
    funext z
    unfold heatKernel3D
    have hns : normSq3 (Real.sqrt a • z) = a * normSq3 z := by
      rw [normSq3_eq_sum_ef, normSq3_eq_sum_ef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt ha.le]
    rw [hns]
    have hExp : -(a * normSq3 z) / (4 * a) = -normSq3 z / (4 * 1) := by field_simp [ha.ne']
    rw [hExp]
    have hPref : (4 * Real.pi * a) ^ (-(3 / 2 : ℝ)) =
        ((Real.sqrt a) ^ 3)⁻¹ * (4 * Real.pi * 1) ^ (-(3 / 2 : ℝ)) := by
      rw [show 4 * Real.pi * a = (4 * Real.pi * 1) * a by ring,
        Real.mul_rpow (by positivity) ha.le, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (a ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul ha.le,
        ← Real.rpow_neg ha.le]
      have h3 : -((1 : ℝ) / 2 * (3 : ℕ)) = -(3 / 2 : ℝ) := by norm_num
      rw [h3]; ring
    rw [hPref]; ring
  rw [hEq, integral_const_mul] at hScale
  have hpow_ne : ((Real.sqrt a) ^ 3)⁻¹ ≠ 0 := inv_ne_zero (pow_pos hSqrtPos 3).ne'
  exact mul_left_cancel₀ hpow_ne hScale.symm

private lemma heatConv3D_eq_sub_right (a : ℝ) (φ : Vec3 → ℝ) (x : Vec3) :
    heatConv3D a φ x = ∫ y : Vec3, heatKernel3D a y * φ (x - y) := by
  have hsub : ∀ y : Vec3, sub3 x y = x - y := fun _ => rfl
  unfold heatConv3D
  simp_rw [hsub]
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun y : Vec3 => heatKernel3D a (x - y) * φ y) volume x).symm

private lemma heatConv3D_aestronglyMeasurable {a : ℝ} (ha : 0 < a) {φ : Vec3 → ℝ}
    (hφ1 : Integrable φ volume) :
    AEStronglyMeasurable (heatConv3D a φ) volume := by
  have hKer := heatKernel3D_integrable_and_integral_one ha
  have hKerNN := heatKernel3D_nonneg_ef ha
  have hProd : Integrable (fun p : Vec3 × Vec3 => heatKernel3D a p.2 * φ (p.1 - p.2))
      (volume.prod volume) := by
    have hSub := MeasureTheory.measurePreserving_sub_prod (volume : Measure Vec3) (volume : Measure Vec3)
    have hM : AEStronglyMeasurable (fun p : Vec3 × Vec3 => heatKernel3D a p.2 * φ (p.1 - p.2))
        (volume.prod volume) :=
      (hKer.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        ((hφ1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
          hSub.quasiMeasurePreserving)
    rw [integrable_prod_iff' hM]
    refine ⟨ae_of_all _ fun y => ?_, ?_⟩
    · dsimp only; exact (hφ1.comp_sub_right y).const_mul (heatKernel3D a y)
    · have hN : (fun y : Vec3 => ∫ x : Vec3, ‖heatKernel3D a y * φ (x - y)‖) =
          fun y => heatKernel3D a y * ∫ x : Vec3, |φ x| := by
        funext y
        simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKerNN y), integral_const_mul]
        congr 1; exact integral_sub_right_eq_self (fun u : Vec3 => |φ u|) y
      rw [hN]; exact hKer.1.mul_const _
  have hEq : heatConv3D a φ = fun x : Vec3 => ∫ y : Vec3, heatKernel3D a y * φ (x - y) :=
    funext (heatConv3D_eq_sub_right a φ)
  rw [hEq]
  exact hProd.integral_prod_left.aestronglyMeasurable

/-- The heat flow does not increase the `L²` norm, for `φ ∈ L¹(ℝ³) ∩ L²(ℝ³)`:
`∫ (p_a * φ)(x)² dx ≤ ∫ φ(x)² dx`. -/
lemma heatConv3D_L2_contraction {a : ℝ} (ha : 0 < a) {φ : Vec3 → ℝ}
    (hφ1 : Integrable φ volume) (hφ2 : MemLp φ 2 volume) :
    Integrable (fun x : Vec3 => (heatConv3D a φ x) ^ 2) volume ∧
    (∫ x : Vec3, (heatConv3D a φ x) ^ 2) ≤ ∫ x : Vec3, (φ x) ^ 2 := by
  have hKer := heatKernel3D_integrable_and_integral_one ha
  have hKerNN : ∀ y : Vec3, 0 ≤ heatKernel3D a y := heatKernel3D_nonneg_ef ha
  have hSqInt : Integrable (fun x : Vec3 => (φ x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hφ2.aestronglyMeasurable).mp hφ2
  have hConvSqInt : Integrable (fun x : Vec3 => (heatConv3D a φ x) ^ 2) volume :=
    (heatConv3D_L2_eq_fourier_plancherel ha φ hφ1).1
  refine ⟨hConvSqInt, ?_⟩
  -- For each x, (∫ p_a(y) φ(x - y) dy)² ≤ ∫ p_a(y) φ(x - y)² dy by Cauchy-Schwarz on p_a(y) dy
  have hProdInt : Integrable (fun p : Vec3 × Vec3 => heatKernel3D a p.2 * (φ (sub3 p.1 p.2)) ^ 2)
      (volume.prod volume) := by
    have hMeas : AEStronglyMeasurable (fun p : Vec3 × Vec3 =>
        heatKernel3D a p.2 * (φ (sub3 p.1 p.2)) ^ 2) (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => heatKernel3D a p.2)
          (volume.prod volume) :=
        hKer.1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hm2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (φ (sub3 p.1 p.2)) ^ 2)
          (volume.prod volume) := by
        have hSub : MeasurePreserving (fun p : Vec3 × Vec3 => (p.1 - p.2, p.2))
            (volume.prod volume) (volume.prod volume) :=
          MeasureTheory.measurePreserving_sub_prod volume volume
        exact (hSqInt.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving hSub.quasiMeasurePreserving
      exact hm1.mul hm2
    rw [integrable_prod_iff' hMeas]
    refine ⟨ae_of_all _ fun y => ?_, ?_⟩
    · have hShift : Integrable (fun x : Vec3 => (φ (x - y)) ^ 2) volume :=
        hSqInt.comp_sub_right y
      exact hShift.const_mul (heatKernel3D a y)
    · have hNorm : (fun y : Vec3 => ∫ x : Vec3, ‖heatKernel3D a y * (φ (sub3 x y)) ^ 2‖) =
          fun y => heatKernel3D a y * (∫ x : Vec3, (φ x) ^ 2) := by
        funext y
        simp_rw [Real.norm_of_nonneg (mul_nonneg (hKerNN y) (sq_nonneg _)), integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self (fun u : Vec3 => (φ u) ^ 2) y
      rw [hNorm]
      exact hKer.1.mul_const _
  have hRHS_val : (∫ x : Vec3, ∫ y : Vec3, heatKernel3D a y * (φ (sub3 x y)) ^ 2) =
      ∫ x : Vec3, (φ x) ^ 2 := by
    rw [← MeasureTheory.integral_prod _ hProdInt, MeasureTheory.integral_prod_symm _ hProdInt]
    have hInner : (fun y : Vec3 => ∫ x : Vec3, heatKernel3D a y * (φ (sub3 x y)) ^ 2) =
        fun y => heatKernel3D a y * ∫ x : Vec3, (φ x) ^ 2 := by
      funext y
      rw [integral_const_mul]
      congr 1
      exact integral_sub_right_eq_self (fun u : Vec3 => (φ u) ^ 2) y
    rw [hInner, integral_mul_const, hKer.2, one_mul]
  rw [← hRHS_val]
  refine integral_mono_ae hConvSqInt hProdInt.integral_prod_left ?_
  filter_upwards [(integrable_prod_iff hProdInt.aestronglyMeasurable).mp hProdInt |>.1] with x hxSq
  -- Pointwise Jensen / Cauchy-Schwarz: (∫ p_a(y) φ(x - y) dy)² ≤ ∫ p_a(y) φ(x - y)² dy
  have hInt1 : Integrable (fun y : Vec3 => heatKernel3D a y * φ (x - y)) volume := by
    refine (hKer.1.add hxSq).mono'
      (hKer.1.aestronglyMeasurable.mul
        (hφ1.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
      (ae_of_all _ fun y => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKerNN y)]
    have hsub : sub3 x y = x - y := rfl
    rw [hsub]
    nlinarith [sq_nonneg (|φ (x - y)| - 1), sq_abs (φ (x - y)), hKerNN y]
  set m : ℝ := heatConv3D a φ x
  have hm_eq : m = ∫ y : Vec3, heatKernel3D a y * φ (x - y) := heatConv3D_eq_sub_right a φ x
  have hNonneg : 0 ≤ ∫ y : Vec3, heatKernel3D a y * (φ (x - y) - m) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hKerNN y) (sq_nonneg _)
  have hExp : (fun y : Vec3 => heatKernel3D a y * (φ (x - y) - m) ^ 2) =
      fun y => (heatKernel3D a y * (φ (x - y)) ^ 2 -
        (2 * m) * (heatKernel3D a y * φ (x - y))) +
        m ^ 2 * heatKernel3D a y := by
    funext y; ring
  have hxSq' : Integrable (fun y : Vec3 => heatKernel3D a y * (φ (x - y)) ^ 2) volume := hxSq
  have hSubInt : Integrable (fun y : Vec3 =>
      heatKernel3D a y * (φ (x - y)) ^ 2 - (2 * m) * (heatKernel3D a y * φ (x - y))) volume :=
    hxSq'.sub (hInt1.const_mul (2 * m))
  rw [hExp, integral_add hSubInt (hKer.1.const_mul (m ^ 2)),
    integral_sub hxSq' (hInt1.const_mul (2 * m)), integral_const_mul, integral_const_mul,
    ← hm_eq, hKer.2] at hNonneg
  change m ^ 2 ≤ ∫ y : Vec3, heatKernel3D a y * (φ (x - y)) ^ 2
  linarith

/-- For a continuous function `g : Vec3 → ℝ` with compact support, `∫ (p_a * g - g)² → 0` as `a ↓ 0`. -/
private lemma heatConv3D_sub_L2_tendsto_zero_of_compact
    {g : Vec3 → ℝ} (hgC : Continuous g) (hgK : HasCompactSupport g) :
    Tendsto (fun a : ℝ => ∫ x : Vec3, (heatConv3D a g x - g x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hg1 : Integrable g volume := hgC.integrable_of_hasCompactSupport hgK
  have hg2 : MemLp g 2 volume := hgC.memLp_of_hasCompactSupport hgK
  have hgSqInt : Integrable (fun x : Vec3 => (g x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg2.aestronglyMeasurable).mp hg2
  -- Define G(y) := ∫ (g(x - y) - g(x))² dx
  let G : Vec3 → ℝ := fun y => ∫ x : Vec3, (g (x - y) - g x) ^ 2
  have hG_nn : ∀ y : Vec3, 0 ≤ G y := fun y => integral_nonneg fun _ => sq_nonneg _
  have hG_le : ∀ y : Vec3, G y ≤ 4 * ∫ x : Vec3, (g x) ^ 2 := fun y => by
    have hShift : Integrable (fun x : Vec3 => (g (x - y)) ^ 2) volume :=
      hgSqInt.comp_sub_right y
    have hDom : Integrable (fun x : Vec3 => 2 * (g (x - y)) ^ 2 + 2 * (g x) ^ 2) volume :=
      (hShift.const_mul 2).add (hgSqInt.const_mul 2)
    have hDiffInt : Integrable (fun x : Vec3 => (g (x - y) - g x) ^ 2) volume :=
      hDom.mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (g (x - y) + g x)])
    calc G y ≤ ∫ x : Vec3, (2 * (g (x - y)) ^ 2 + 2 * (g x) ^ 2) :=
          integral_mono hDiffInt hDom fun x => by nlinarith [sq_nonneg (g (x - y) + g x)]
      _ = 2 * (∫ x : Vec3, (g (x - y)) ^ 2) + 2 * (∫ x : Vec3, (g x) ^ 2) := by
          rw [integral_add (hShift.const_mul 2) (hgSqInt.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ = 4 * ∫ x : Vec3, (g x) ^ 2 := by
          rw [integral_sub_right_eq_self (fun u : Vec3 => (g u) ^ 2) y]; ring
  -- G(y) → 0 as y → 0 via uniform continuity of g on a closed ball containing tsupport g
  have hG_zero : Tendsto G (𝓝 0) (𝓝 0) := by
    obtain ⟨R, hR⟩ := hgK.isBounded.subset_closedBall (0 : Vec3)
    set B : Set Vec3 := Metric.closedBall 0 (max R 1 + 2)
    have hB_comp : IsCompact B := isCompact_closedBall 0 (max R 1 + 2)
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have hB_fin : volume B < ∞ := hB_comp.measure_lt_top
    have hUC : UniformContinuousOn g B := hB_comp.uniformContinuousOn_of_continuous hgC.continuousOn
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    set Mv : ℝ := (volume B).toReal + 1
    have hMv : 0 < Mv := by dsimp [Mv]; positivity
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hUC (Real.sqrt (ε / (2 * Mv)))
      (Real.sqrt_pos.mpr (by positivity))
    refine ⟨min δ 1, lt_min hδpos zero_lt_one, fun y hy => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG_nn y)]
    have hy1 : ‖y‖ < 1 := by simpa [dist_zero_right] using lt_of_lt_of_le hy (min_le_right _ _)
    have hyδ : ‖y‖ < δ := by simpa [dist_zero_right] using lt_of_lt_of_le hy (min_le_left _ _)
    -- Outside B both g(x) and g(x - y) vanish
    have hSupp : ∀ x : Vec3, x ∉ B → g (x - y) - g x = 0 := by
      intro x hxB
      have hxn : max R 1 + 2 < ‖x‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB
      have hx0 : x ∉ tsupport g := fun h => by
        have hle := hR h
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        linarith [le_max_left R 1]
      have hxy0 : x - y ∉ tsupport g := fun h => by
        have hle := hR h
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
        linarith [le_max_left R 1]
      rw [image_eq_zero_of_notMem_tsupport hxy0, image_eq_zero_of_notMem_tsupport hx0, sub_self]
    have hPt : ∀ x : Vec3, (g (x - y) - g x) ^ 2 ≤
        B.indicator (fun _ => ε / (2 * Mv)) x := by
      intro x
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB]
        by_cases hxyB : x - y ∈ B
        · have hdist : dist (x - y) x < δ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact hyδ
          have hlt := hδ (x - y) hxyB x hxB hdist
          rw [Real.dist_eq] at hlt
          calc (g (x - y) - g x) ^ 2 = |g (x - y) - g x| ^ 2 := (sq_abs _).symm
            _ ≤ (Real.sqrt (ε / (2 * Mv))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
            _ = ε / (2 * Mv) := Real.sq_sqrt (by positivity)
        · have hxyn : max R 1 + 2 < ‖x - y‖ := by
            simpa [B, Metric.mem_closedBall, dist_zero_right] using hxyB
          have hxy0 : x - y ∉ tsupport g := fun h => by
            have hle := hR h; rw [Metric.mem_closedBall, dist_zero_right] at hle
            linarith [le_max_left R 1]
          have hx0 : x ∉ tsupport g := fun h => by
            have hle := hR h; rw [Metric.mem_closedBall, dist_zero_right] at hle
            have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
            linarith [le_max_left R 1]
          rw [image_eq_zero_of_notMem_tsupport hxy0, image_eq_zero_of_notMem_tsupport hx0,
            sub_self, zero_pow (by norm_num)]
          positivity
      · rw [Set.indicator_of_notMem hxB, hSupp x hxB, zero_pow (by norm_num)]
    have hIndInt : Integrable (B.indicator (fun _ : Vec3 => ε / (2 * Mv))) volume :=
      (integrable_indicator_iff hB_meas).mpr (integrableOn_const (hs := hB_fin.ne))
    have hDiffInt : Integrable (fun x : Vec3 => (g (x - y) - g x) ^ 2) volume :=
      hIndInt.mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPt x)
    have hLe := integral_mono hDiffInt hIndInt hPt
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, Measure.real] at hLe
    have hStrict : (volume B).toReal * (ε / (2 * Mv)) < ε := by
      have h1 : (volume B).toReal < Mv := by dsimp [Mv]; linarith
      calc (volume B).toReal * (ε / (2 * Mv))
          < Mv * (ε / (2 * Mv)) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = ε / 2 := by field_simp [hMv.ne']
        _ < ε := half_lt_self hε
    exact lt_of_le_of_lt hLe hStrict
  -- Bound ∫ (p_a * g - g)² ≤ ∫ p_a(y) G(y) dy = ∫ p_1(z) G(√a z) dz → 0
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro y₀
    have hMeasG : ∀ y : Vec3, AEStronglyMeasurable (fun x : Vec3 => (g (x - y) - g x) ^ 2) volume :=
      fun y => ((hgC.comp (continuous_id.sub continuous_const)).sub hgC).pow 2 |>.aestronglyMeasurable
    obtain ⟨R, hR⟩ := hgK.isBounded.subset_closedBall (0 : Vec3)
    obtain ⟨M, hM⟩ := hgK.exists_bound_of_continuous hgC
    set B : Set Vec3 := Metric.closedBall 0 (max R 1 + ‖y₀‖ + 2)
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have hB_fin : volume B < ∞ := (isCompact_closedBall 0 _).measure_lt_top
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := B.indicator (fun _ => (2 * M) ^ 2))
      (Eventually.of_forall hMeasG) ?_
      ((integrable_indicator_iff hB_meas).mpr (integrableOn_const (hs := hB_fin.ne)))
      (ae_of_all _ fun x => by
        have hc : Continuous fun y : Vec3 => (g (x - y) - g x) ^ 2 :=
          ((hgC.comp (continuous_const.sub continuous_id)).sub continuous_const).pow 2
        exact hc.continuousAt)
    filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with y hy
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
      have h1 : |g (x - y) - g x| ≤ 2 * M := by
        calc |g (x - y) - g x| ≤ |g (x - y)| + |g x| := abs_sub _ _
          _ ≤ M + M := add_le_add (by simpa [Real.norm_eq_abs] using hM _)
              (by simpa [Real.norm_eq_abs] using hM _)
          _ = 2 * M := by ring
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · rw [Set.indicator_of_notMem hxB]
      have hxn : max R 1 + ‖y₀‖ + 2 < ‖x‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB
      have hy_norm : ‖y‖ ≤ ‖y₀‖ + 1 := by
        have h1 : ‖y - y₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have h2 : ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := by simpa using norm_add_le (y - y₀) y₀
        linarith
      have hx0 : x ∉ tsupport g := fun h => by
        have hle := hR h; rw [Metric.mem_closedBall, dist_zero_right] at hle
        linarith [le_max_left R 1, norm_nonneg y₀]
      have hxy0 : x - y ∉ tsupport g := fun h => by
        have hle := hR h; rw [Metric.mem_closedBall, dist_zero_right] at hle
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
        linarith [le_max_left R 1]
      rw [image_eq_zero_of_notMem_tsupport hxy0, image_eq_zero_of_notMem_tsupport hx0,
        sub_self, zero_pow (by norm_num)]
  have hBound : ∀ a : ℝ, 0 < a →
      (∫ x : Vec3, (heatConv3D a g x - g x) ^ 2) ≤
        ∫ z : Vec3, heatKernel3D 1 z * G (Real.sqrt a • z) := by
    intro a ha
    rw [← heatKernel3D_rescaling ha G]
    have hKer := heatKernel3D_integrable_and_integral_one ha
    have hKerNN := heatKernel3D_nonneg_ef ha
    have hProdInt : Integrable (fun p : Vec3 × Vec3 =>
        heatKernel3D a p.2 * (g (p.1 - p.2) - g p.1) ^ 2) (volume.prod volume) := by
      have hMeas : AEStronglyMeasurable (fun p : Vec3 × Vec3 =>
          heatKernel3D a p.2 * (g (p.1 - p.2) - g p.1) ^ 2) (volume.prod volume) := by
        have hc1 : Continuous (fun p : Vec3 × Vec3 => heatKernel3D a p.2) := by
          unfold heatKernel3D normSq3 dot3
          simp only [Fin.sum_univ_three]; fun_prop
        have hc2 : Continuous (fun p : Vec3 × Vec3 => (g (p.1 - p.2) - g p.1) ^ 2) :=
          ((hgC.comp (continuous_fst.sub continuous_snd)).sub (hgC.comp continuous_fst)).pow 2
        exact (hc1.mul hc2).aestronglyMeasurable
      rw [integrable_prod_iff' hMeas]
      refine ⟨ae_of_all _ fun y => ?_, ?_⟩
      · have hShift : Integrable (fun x : Vec3 => (g (x - y)) ^ 2) volume :=
          hgSqInt.comp_sub_right y
        have hDom : Integrable (fun x : Vec3 => 2 * (g (x - y)) ^ 2 + 2 * (g x) ^ 2) volume :=
          (hShift.const_mul 2).add (hgSqInt.const_mul 2)
        exact (hDom.mono' (by fun_prop) (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (g (x - y) + g x)])).const_mul (heatKernel3D a y)
      · have hEq : (fun y : Vec3 => ∫ x : Vec3, ‖heatKernel3D a y * (g (x - y) - g x) ^ 2‖) =
            fun y => heatKernel3D a y * G y := by
          funext y
          simp_rw [Real.norm_of_nonneg (mul_nonneg (hKerNN y) (sq_nonneg _)), integral_const_mul]
          rfl
        rw [hEq]
        refine (hKer.1.mul_const (4 * ∫ x : Vec3, (g x) ^ 2)).mono'
          (hKer.1.aestronglyMeasurable.mul hG_cont.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hKerNN y) (hG_nn y))]
        exact mul_le_mul_of_nonneg_left (hG_le y) (hKerNN y)
    have hRHS : (∫ y : Vec3, heatKernel3D a y * G y) =
        ∫ x : Vec3, ∫ y : Vec3, heatKernel3D a y * (g (x - y) - g x) ^ 2 := by
      have h1 : (∫ y : Vec3, heatKernel3D a y * G y) =
          ∫ y : Vec3, ∫ x : Vec3, heatKernel3D a y * (g (x - y) - g x) ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only [G]; rw [integral_const_mul]
      rw [h1, ← MeasureTheory.integral_prod_symm _ hProdInt, MeasureTheory.integral_prod _ hProdInt]
    rw [hRHS]
    have hConvSq := (heatConv3D_L2_contraction ha hg1 hg2).1
    have hLHSInt : Integrable (fun x : Vec3 => (heatConv3D a g x - g x) ^ 2) volume := by
      refine ((hConvSq.const_mul 2).add (hgSqInt.const_mul 2)).mono'
        (((heatConv3D_aestronglyMeasurable ha hg1).sub hg1.aestronglyMeasurable).pow 2)
        (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (heatConv3D a g x + g x)]
    refine integral_mono_ae hLHSInt hProdInt.integral_prod_left ?_
    filter_upwards [(integrable_prod_iff hProdInt.aestronglyMeasurable).mp hProdInt |>.1] with x hxSq
    have hDiffEq : heatConv3D a g x - g x = ∫ y : Vec3, heatKernel3D a y * (g (x - y) - g x) := by
      have h1 : Integrable (fun y : Vec3 => heatKernel3D a y * g (x - y)) volume := by
        obtain ⟨M, hM⟩ := hgK.exists_bound_of_continuous hgC
        exact (hKer.1.mul_const M).mono'
          (by have hc1 : Continuous (fun y : Vec3 => heatKernel3D a y) := by
                unfold heatKernel3D normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
              exact (hc1.mul (hgC.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
          (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKerNN y)]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM (x - y)) (hKerNN y))
      have h2 : Integrable (fun y : Vec3 => heatKernel3D a y * g x) volume := hKer.1.mul_const _
      have hrew : (fun y : Vec3 => heatKernel3D a y * (g (x - y) - g x)) =
          fun y => heatKernel3D a y * g (x - y) - heatKernel3D a y * g x := by
        funext y; ring
      rw [hrew, integral_sub h1 h2, integral_mul_const, hKer.2, one_mul, heatConv3D_eq_sub_right]
    set d : ℝ := heatConv3D a g x - g x
    have hInt1 : Integrable (fun y : Vec3 => heatKernel3D a y * (g (x - y) - g x)) volume := by
      refine (hKer.1.add hxSq).mono' ?_ (ae_of_all _ fun y => ?_)
      · have hc1 : Continuous (fun y : Vec3 => heatKernel3D a y) := by
          unfold heatKernel3D normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
        exact (hc1.mul ((hgC.comp (continuous_const.sub continuous_id)).sub continuous_const)).aestronglyMeasurable
      · dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKerNN y)]
        nlinarith [sq_nonneg (|g (x - y) - g x| - 1), sq_abs (g (x - y) - g x), hKerNN y]
    have hNonneg : 0 ≤ ∫ y : Vec3, heatKernel3D a y * ((g (x - y) - g x) - d) ^ 2 :=
      integral_nonneg fun y => mul_nonneg (hKerNN y) (sq_nonneg _)
    have hExp : (fun y : Vec3 => heatKernel3D a y * ((g (x - y) - g x) - d) ^ 2) =
        fun y => (heatKernel3D a y * (g (x - y) - g x) ^ 2 -
          (2 * d) * (heatKernel3D a y * (g (x - y) - g x))) +
          d ^ 2 * heatKernel3D a y := by
      funext y; ring
    have hxSq' : Integrable (fun y : Vec3 => heatKernel3D a y * (g (x - y) - g x) ^ 2) volume := hxSq
    have hSubInt : Integrable (fun y : Vec3 =>
        heatKernel3D a y * (g (x - y) - g x) ^ 2 - (2 * d) * (heatKernel3D a y * (g (x - y) - g x))) volume :=
      hxSq'.sub (hInt1.const_mul (2 * d))
    rw [hExp, integral_add hSubInt (hKer.1.const_mul (d ^ 2)),
      integral_sub hxSq' (hInt1.const_mul (2 * d)), integral_const_mul, integral_const_mul,
      ← hDiffEq, hKer.2] at hNonneg
    change d ^ 2 ≤ ∫ y : Vec3, heatKernel3D a y * (g (x - y) - g x) ^ 2
    linarith
  -- Apply DCT to ∫ p_1(z) G(√a z) dz → 0 as a ↓ 0
  have hLimRHS : Tendsto (fun a : ℝ => ∫ z : Vec3, heatKernel3D 1 z * G (Real.sqrt a • z))
      (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Vec3, (0 : ℝ) by simp]
    have hKer1 := heatKernel3D_integrable_and_integral_one zero_lt_one
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun z : Vec3 => heatKernel3D 1 z * (4 * ∫ x : Vec3, (g x) ^ 2)) ?_ ?_
      (hKer1.1.mul_const _) ?_
    · refine Eventually.of_forall fun a => ?_
      have hK1C : Continuous (heatKernel3D 1) := by
        unfold heatKernel3D normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
      exact (hK1C.mul (hG_cont.comp (continuous_pi fun i =>
        continuous_const.mul (continuous_apply i)))).aestronglyMeasurable
    · refine Eventually.of_forall fun a => ae_of_all _ fun z => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (heatKernel3D_nonneg_ef zero_lt_one z) (hG_nn _))]
      exact mul_le_mul_of_nonneg_left (hG_le _) (heatKernel3D_nonneg_ef zero_lt_one z)
    · refine ae_of_all _ fun z => ?_
      have hSqrt0 : Tendsto (fun a : ℝ => Real.sqrt a) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      have hSmul0 : Tendsto (fun a : ℝ => Real.sqrt a • z) (𝓝[>] 0) (𝓝 (0 : Vec3)) := by
        simpa [zero_smul] using hSqrt0.smul_const z
      simpa [mul_zero] using (hG_zero.comp hSmul0).const_mul (heatKernel3D 1 z)
  exact squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (eventually_nhdsWithin_of_forall fun a ha => hBound a (Set.mem_Ioi.mp ha)) hLimRHS

/-- `∫ (p_a * φ)² → ∫ φ²` as `a ↓ 0`, for `φ ∈ L¹(ℝ³) ∩ L²(ℝ³)`. -/
lemma heatConv3D_L2_sq_tendsto {φ : Vec3 → ℝ}
    (hφ1 : Integrable φ volume) (hφ2 : MemLp φ 2 volume) :
    Tendsto (fun a : ℝ => ∫ x : Vec3, (heatConv3D a φ x) ^ 2) (𝓝[>] 0)
      (𝓝 (∫ x : Vec3, (φ x) ^ 2)) := by
  have hSqInt : Integrable (fun x : Vec3 => (φ x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hφ2.aestronglyMeasurable).mp hφ2
  -- First prove ∫ (p_a * φ - φ)² → 0 by density of C_c(ℝ³) in L²(ℝ³) + L² contraction
  have hDiffZero : Tendsto (fun a : ℝ => ∫ x : Vec3, (heatConv3D a φ x - φ x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hSqrtPos : 0 < Real.sqrt (ε / 18) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨g, hgK, hDist, hgC, hg2⟩ := hφ2.exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr hSqrtPos).ne'
    have hg1 : Integrable g volume := hgC.integrable_of_hasCompactSupport hgK
    have hDiff2 : MemLp (φ - g) 2 volume := hφ2.sub hg2
    have hDiff1 : Integrable (φ - g) volume := hφ1.sub hg1
    have hDiffSqInt : Integrable (fun x : Vec3 => (φ x - g x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hDiff2.aestronglyMeasurable).mp hDiff2
    have hDiffSqLe : (∫ x : Vec3, (φ x - g x) ^ 2) ≤ ε / 18 := by
      have hNormLe : ‖hDiff2.toLp (φ - g)‖ ≤ Real.sqrt (ε / 18) := by
        rw [Lp.norm_toLp]
        exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hDist
      have hSqEq : (∫ x : Vec3, (φ x - g x) ^ 2) = ‖hDiff2.toLp (φ - g)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hDiff2.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, Pi.sub_apply, sq]
      rw [hSqEq]
      calc ‖hDiff2.toLp (φ - g)‖ ^ 2 ≤ (Real.sqrt (ε / 18)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hNormLe 2
        _ = ε / 18 := Real.sq_sqrt (by positivity)
    have hCompLim := heatConv3D_sub_L2_tendsto_zero_of_compact hgC hgK
    filter_upwards [self_mem_nhdsWithin,
      (Metric.tendsto_nhds.mp hCompLim) (ε / 6) (by positivity)] with a ha haG
    have haPos : 0 < a := Set.mem_Ioi.mp ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at haG
    have hLin : ∀ x : Vec3, heatConv3D a φ x - heatConv3D a g x = heatConv3D a (φ - g) x := by
      intro x
      rw [heatConv3D_eq_sub_right, heatConv3D_eq_sub_right, heatConv3D_eq_sub_right]
      have hK := (heatKernel3D_integrable_and_integral_one haPos).1
      have hBd : ∀ y : Vec3, heatKernel3D a y ≤ (4 * Real.pi * a) ^ (-(3 / 2 : ℝ)) := fun y => by
        unfold heatKernel3D
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (normSq3_nonneg_ef y)) (by positivity)))
      have hIntPhi : Integrable (fun y : Vec3 => heatKernel3D a y * φ (x - y)) volume := by
        refine ((hφ1.comp_sub_left x).norm.const_mul ((4 * Real.pi * a) ^ (-(3 / 2 : ℝ)))).mono'
          (hK.aestronglyMeasurable.mul
            (hφ1.aestronglyMeasurable.comp_quasiMeasurePreserving
              (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
          (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3D_nonneg_ef haPos y)]
            exact mul_le_mul_of_nonneg_right (hBd y) (abs_nonneg _))
      have hIntG : Integrable (fun y : Vec3 => heatKernel3D a y * g (x - y)) volume := by
        refine ((hg1.comp_sub_left x).norm.const_mul ((4 * Real.pi * a) ^ (-(3 / 2 : ℝ)))).mono'
          (hK.aestronglyMeasurable.mul
            (hg1.aestronglyMeasurable.comp_quasiMeasurePreserving
              (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
          (ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel3D_nonneg_ef haPos y)]
            exact mul_le_mul_of_nonneg_right (hBd y) (abs_nonneg _))
      rw [← integral_sub hIntPhi hIntG]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [Pi.sub_apply]; ring
    have hPt : ∀ x : Vec3, (heatConv3D a φ x - φ x) ^ 2 ≤
        3 * (heatConv3D a (φ - g) x) ^ 2 + 3 * (heatConv3D a g x - g x) ^ 2 + 3 * (g x - φ x) ^ 2 := by
      intro x
      have hSum : heatConv3D a φ x - φ x =
          heatConv3D a (φ - g) x + (heatConv3D a g x - g x) + (g x - φ x) := by
        rw [← hLin x]; ring
      rw [hSum]
      set u := heatConv3D a (φ - g) x
      set v := heatConv3D a g x - g x
      set w := g x - φ x
      nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
    have hC1 := heatConv3D_L2_contraction haPos hDiff1 hDiff2
    have hC2 := heatConv3D_L2_contraction haPos hg1 hg2
    have hCphi := heatConv3D_L2_contraction haPos hφ1 hφ2
    have hgSqInt : Integrable (fun x : Vec3 => (g x) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hg2.aestronglyMeasurable).mp hg2
    have hIntGdiff : Integrable (fun x : Vec3 => (heatConv3D a g x - g x) ^ 2) volume :=
      ((hC2.1.const_mul 2).add (hgSqInt.const_mul 2)).mono'
        (((heatConv3D_aestronglyMeasurable haPos hg1).sub hg1.aestronglyMeasurable).pow 2)
        (ae_of_all _ fun x => by
          dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (heatConv3D a g x + g x)])
    have hIntPhidiff : Integrable (fun x : Vec3 => (heatConv3D a φ x - φ x) ^ 2) volume :=
      ((hCphi.1.const_mul 2).add (hSqInt.const_mul 2)).mono'
        (((heatConv3D_aestronglyMeasurable haPos hφ1).sub hφ1.aestronglyMeasurable).pow 2)
        (ae_of_all _ fun x => by
          dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (heatConv3D a φ x + φ x)])
    have hIntDiffSymm : Integrable (fun x : Vec3 => (g x - φ x) ^ 2) volume :=
      hDiffSqInt.congr (ae_of_all _ fun x => by dsimp only; ring)
    have hSum12 : Integrable (fun x : Vec3 =>
        3 * (heatConv3D a (φ - g) x) ^ 2 + 3 * (heatConv3D a g x - g x) ^ 2) volume :=
      (hC1.1.const_mul 3).add (hIntGdiff.const_mul 3)
    have hRHSInt : Integrable (fun x : Vec3 =>
        (3 * (heatConv3D a (φ - g) x) ^ 2 + 3 * (heatConv3D a g x - g x) ^ 2) + 3 * (g x - φ x) ^ 2)
        volume :=
      hSum12.add (hIntDiffSymm.const_mul 3)
    have hMon := integral_mono hIntPhidiff hRHSInt hPt
    rw [integral_add hSum12 (hIntDiffSymm.const_mul 3),
      integral_add (hC1.1.const_mul 3) (hIntGdiff.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul] at hMon
    have hSymmEq : (∫ x : Vec3, (g x - φ x) ^ 2) = ∫ x : Vec3, (φ x - g x) ^ 2 :=
      integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)
    have hC1le : (∫ x : Vec3, (heatConv3D a (φ - g) x) ^ 2) ≤ ∫ x : Vec3, (φ x - g x) ^ 2 := by
      simpa [Pi.sub_apply] using hC1.2
    linarith [hMon, hC1le, hDiffSqLe, haG, hSymmEq]
  -- Deduce ∫ (p_a * φ)² → ∫ φ² from ∫ (p_a * φ - φ)² → 0 and Cauchy-Schwarz
  have hDiffBound : ∀ a : ℝ, 0 < a →
      |(∫ x : Vec3, (heatConv3D a φ x) ^ 2) - (∫ x : Vec3, (φ x) ^ 2)| ≤
        (∫ x : Vec3, (heatConv3D a φ x - φ x) ^ 2) +
          2 * Real.sqrt (∫ x : Vec3, (φ x) ^ 2) *
            Real.sqrt (∫ x : Vec3, (heatConv3D a φ x - φ x) ^ 2) := by
    intro a ha
    have hCphi := heatConv3D_L2_contraction ha hφ1 hφ2
    have hIntPhidiff : Integrable (fun x : Vec3 => (heatConv3D a φ x - φ x) ^ 2) volume :=
      ((hCphi.1.const_mul 2).add (hSqInt.const_mul 2)).mono'
        (((heatConv3D_aestronglyMeasurable ha hφ1).sub hφ1.aestronglyMeasurable).pow 2)
        (ae_of_all _ fun x => by
          dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (heatConv3D a φ x + φ x)])
    have hCrossInt : Integrable (fun x : Vec3 => (heatConv3D a φ x - φ x) * φ x) volume :=
      (hIntPhidiff.add hSqInt).mono'
        (((heatConv3D_aestronglyMeasurable ha hφ1).sub hφ1.aestronglyMeasurable).mul
          hφ1.aestronglyMeasurable)
        (ae_of_all _ fun x => by
          dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|heatConv3D a φ x - φ x| - |φ x|), sq_abs (heatConv3D a φ x - φ x),
            sq_abs (φ x)])
    have hExp : (fun x : Vec3 => (heatConv3D a φ x) ^ 2 - (φ x) ^ 2) =
        fun x => (heatConv3D a φ x - φ x) ^ 2 + 2 * ((heatConv3D a φ x - φ x) * φ x) := by
      funext x; ring
    rw [← integral_sub hCphi.1 hSqInt, hExp, integral_add hIntPhidiff (hCrossInt.const_mul 2),
      integral_const_mul]
    -- CS for |∫ (p_a * φ - φ) φ| ≤ √(∫ φ²) √(∫ (p_a * φ - φ)²)
    have hCS : |∫ x : Vec3, (heatConv3D a φ x - φ x) * φ x| ≤
        Real.sqrt (∫ x : Vec3, (φ x) ^ 2) * Real.sqrt (∫ x : Vec3, (heatConv3D a φ x - φ x) ^ 2) := by
      set A := ∫ x : Vec3, (φ x) ^ 2
      set B := ∫ x : Vec3, (heatConv3D a φ x - φ x) ^ 2
      set C := ∫ x : Vec3, (heatConv3D a φ x - φ x) * φ x
      have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
      have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
      have hQuad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := fun t => by
        have hnn : 0 ≤ ∫ x : Vec3, (t * φ x + (heatConv3D a φ x - φ x)) ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        have hE : (fun x : Vec3 => (t * φ x + (heatConv3D a φ x - φ x)) ^ 2) =
            fun x => (t ^ 2 * (φ x) ^ 2 + (2 * t) * ((heatConv3D a φ x - φ x) * φ x)) +
              (heatConv3D a φ x - φ x) ^ 2 := by
          funext x; ring
        have hAdd12 : Integrable (fun x : Vec3 =>
            t ^ 2 * (φ x) ^ 2 + (2 * t) * ((heatConv3D a φ x - φ x) * φ x)) volume :=
          (hSqInt.const_mul (t ^ 2)).add (hCrossInt.const_mul (2 * t))
        rw [hE, integral_add hAdd12 hIntPhidiff,
          integral_add (hSqInt.const_mul (t ^ 2)) (hCrossInt.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at hnn
        linarith
      have hDisc : C ^ 2 ≤ A * B := by
        by_cases hA0 : A = 0
        · have h1 := hQuad (-C)
          have h2 := hQuad (C)
          by_contra hlt; push Not at hlt
          rw [hA0, zero_mul] at hlt
          have hCne : C ≠ 0 := fun h0 => by simp [h0] at hlt
          have h3 := hQuad (-(B + 1) / (2 * C))
          rw [hA0, mul_zero, zero_add] at h3
          have hsimp : 2 * (-(B + 1) / (2 * C)) * C + B = -1 := by field_simp [hCne]; ring
          linarith
        · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
          have h3 := hQuad (-C / A)
          have hsimp : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = B - C ^ 2 / A := by
            field_simp [hApos.ne']; ring
          rw [hsimp] at h3
          have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp h3) hApos.le
          have h4 : A * (C ^ 2 / A) = C ^ 2 := by field_simp [hApos.ne']
          linarith
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hA]
      exact Real.sqrt_le_sqrt hDisc
    calc |(∫ x : Vec3, (heatConv3D a φ x - φ x) ^ 2) +
            2 * ∫ x : Vec3, (heatConv3D a φ x - φ x) * φ x|
        ≤ |∫ x : Vec3, (heatConv3D a φ x - φ x) ^ 2| +
            |2 * ∫ x : Vec3, (heatConv3D a φ x - φ x) * φ x| := abs_add_le _ _
      _ = (∫ x : Vec3, (heatConv3D a φ x - φ x) ^ 2) +
            2 * |∫ x : Vec3, (heatConv3D a φ x - φ x) * φ x| := by
          rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), abs_mul, abs_of_pos zero_lt_two]
      _ ≤ _ := by linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun a ha => by
      simpa [Real.norm_eq_abs] using hDiffBound a (Set.mem_Ioi.mp ha)) ?_
  have hLim : Tendsto (fun a : ℝ =>
      (∫ x : Vec3, (heatConv3D a φ x - φ x) ^ 2) +
        2 * Real.sqrt (∫ x : Vec3, (φ x) ^ 2) *
          Real.sqrt (∫ x : Vec3, (heatConv3D a φ x - φ x) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hDiffZero
    rw [Real.sqrt_zero] at h1
    simpa [mul_zero, add_zero] using hDiffZero.add (h1.const_mul (2 * Real.sqrt (∫ x : Vec3, (φ x) ^ 2)))
  exact hLim

/-- Plancherel's formula for `φ ∈ L¹(ℝ³) ∩ L²(ℝ³)`:
`(2π)^{-3/2} φ̂ ∈ L²(ℝ³, ℂ)` and `(2π)^{-3} ∫ ‖φ̂(k)‖² dk = ∫ φ(x)² dx`. -/
theorem fourierTransform3D_plancherel_L1_L2 {φ : Vec3 → ℝ}
    (hφ1 : Integrable φ volume) (hφ2 : MemLp φ 2 volume) :
    MemLp (fun k : Vec3 => (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D φ k) 2 volume ∧
    Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume ∧
    (2 * Real.pi) ^ (-(3 : ℝ)) * (∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2) =
      ∫ x : Vec3, (φ x) ^ 2 := by
  have hSqInt : Integrable (fun x : Vec3 => (φ x) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hφ2.aestronglyMeasurable).mp hφ2
  have hFTCont : Continuous (fourierTransform3D φ) := by
    rw [continuous_iff_continuousAt]
    intro k₀
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun x : Vec3 => |φ x|) ?_ ?_ hφ1.norm ?_
    · exact Eventually.of_forall fun k =>
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (by unfold dot3; simp only [Fin.sum_univ_three]; fun_prop : Continuous fun x : Vec3 => dot3 k x))).neg).aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ1.aestronglyMeasurable)
    · exact Eventually.of_forall fun k => ae_of_all _ fun x => by
        rw [norm_mul, show -(Complex.I * (dot3 k x : ℂ)) = ((-dot3 k x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    · exact ae_of_all _ fun x => by
        have hc : Continuous fun k : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ) := by
          refine (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp ?_)).neg).mul continuous_const
          unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
        exact hc.continuousAt
  -- Monotone convergence along a_n = 1 / (n + 1) ↓ 0
  let aSeq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have haPos : ∀ n : ℕ, 0 < aSeq n := fun n => by dsimp [aSeq]; positivity
  have haLim : Tendsto aSeq atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => Set.mem_Ioi.mpr (haPos n)⟩
  let fSeq : ℕ → Vec3 → ℝ≥0∞ := fun n k =>
    ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ)) * (‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * aSeq n * normSq3 k))))
  have hfMeas : ∀ n : ℕ, Measurable (fSeq n) := fun n => by
    refine ENNReal.measurable_ofReal.comp ?_
    have hc : Continuous fun k : Vec3 =>
        (2 * Real.pi) ^ (-(3 : ℝ)) * (‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * aSeq n * normSq3 k))) := by
      have hns : Continuous normSq3 := by
        unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
      exact continuous_const.mul ((hFTCont.norm.pow 2).mul
        (Real.continuous_exp.comp ((hns.const_mul (2 * aSeq n)).neg)))
    exact hc.measurable
  have hfMono : Monotone fSeq := fun n m hnm k => by
    dsimp [fSeq]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by positivity))
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (normSq3_nonneg_ef k)))
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hfLimPt : ∀ k : Vec3, Tendsto (fun n => fSeq n k) atTop
      (𝓝 (ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ)) * ‖fourierTransform3D φ k‖ ^ 2))) := fun k => by
    have h0 : Tendsto (fun n : ℕ => -(2 * aSeq n * normSq3 k)) atTop (𝓝 0) := by
      have h1 : Tendsto aSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [mul_zero, zero_mul, neg_zero] using ((h1.const_mul 2).mul_const (normSq3 k)).neg
    have hExp : Tendsto (fun n : ℕ => Real.exp (-(2 * aSeq n * normSq3 k))) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
    have hMul := ((hExp.const_mul (‖fourierTransform3D φ k‖ ^ 2)).const_mul ((2 * Real.pi) ^ (-(3 : ℝ))))
    rw [mul_one] at hMul
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMul
  have hMCT := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone (μ := (volume : Measure Vec3))
    (fun n => (hfMeas n).aemeasurable) (ae_of_all (volume : Measure Vec3) fun k n m hnm => hfMono hnm k)
    (ae_of_all (volume : Measure Vec3) hfLimPt)
  have hLhsEq : ∀ n : ℕ, (∫⁻ k : Vec3, fSeq n k) =
      ENNReal.ofReal (∫ x : Vec3, (heatConv3D (aSeq n) φ x) ^ 2) := fun n => by
    have hP := heatConv3D_L2_eq_fourier_plancherel (haPos n) φ hφ1
    rw [hP.2.2, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hP.2.1.const_mul _)
        (ae_of_all _ fun k => by positivity)]
  simp_rw [hLhsEq] at hMCT
  have hLimVal : Tendsto (fun n : ℕ => ENNReal.ofReal (∫ x : Vec3, (heatConv3D (aSeq n) φ x) ^ 2))
      atTop (𝓝 (ENNReal.ofReal (∫ x : Vec3, (φ x) ^ 2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((heatConv3D_L2_sq_tendsto hφ1 hφ2).comp haLim)
  have hLintEq : (∫⁻ k : Vec3, ENNReal.ofReal ((2 * Real.pi) ^ (-(3 : ℝ)) * ‖fourierTransform3D φ k‖ ^ 2)) =
      ENNReal.ofReal (∫ x : Vec3, (φ x) ^ 2) :=
    tendsto_nhds_unique hMCT hLimVal
  have hIntScaled : Integrable (fun k : Vec3 => (2 * Real.pi) ^ (-(3 : ℝ)) * ‖fourierTransform3D φ k‖ ^ 2) volume := by
    refine ⟨(continuous_const.mul (hFTCont.norm.pow 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity), hLintEq]
    exact ENNReal.ofReal_lt_top
  have hIntFT : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume := by
    have hEq : (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) =
        fun k => (2 * Real.pi) ^ (3 : ℝ) * ((2 * Real.pi) ^ (-(3 : ℝ)) * ‖fourierTransform3D φ k‖ ^ 2) := by
      funext k
      rw [← mul_assoc, ← Real.rpow_add (by positivity)]; norm_num
    rw [hEq]; exact hIntScaled.const_mul _
  have hValEq : (2 * Real.pi) ^ (-(3 : ℝ)) * (∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2) =
      ∫ x : Vec3, (φ x) ^ 2 := by
    rw [← integral_const_mul]
    have hOf := ofReal_integral_eq_lintegral_ofReal hIntScaled (ae_of_all _ fun _ => by positivity)
    rw [hLintEq] at hOf
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => sq_nonneg _)).mp hOf
  have hMem : MemLp (fun k : Vec3 => (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D φ k) 2 volume := by
    have hMeasC : AEStronglyMeasurable
        (fun k : Vec3 => (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D φ k) volume :=
      (continuous_const.mul hFTCont).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hMeasC]
    have hEq : (fun k : Vec3 => ‖(((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D φ k‖ ^ 2) =
        fun k => (2 * Real.pi) ^ (-(3 : ℝ)) * ‖fourierTransform3D φ k‖ ^ 2 := by
      funext k
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 2; norm_num
    rw [hEq]; exact hIntScaled
  exact ⟨hMem, hIntFT, hValEq⟩

private lemma fourierTransform3D_congr_ae {φ ψ : Vec3 → ℝ} (h : φ =ᵐ[volume] ψ) (k : Vec3) :
    fourierTransform3D φ k = fourierTransform3D ψ k := by
  unfold fourierTransform3D
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

private lemma fourierTransform3D_add {φ ψ : Vec3 → ℝ}
    (hφ : Integrable φ volume) (hψ : Integrable ψ volume) (k : Vec3) :
    fourierTransform3D (φ + ψ) k = fourierTransform3D φ k + fourierTransform3D ψ k := by
  unfold fourierTransform3D
  have hInt : ∀ f : Vec3 → ℝ, Integrable f volume →
      Integrable (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (f x : ℂ)) volume := by
    intro f hf
    refine hf.norm.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (by unfold dot3; simp only [Fin.sum_univ_three]; fun_prop : Continuous fun x : Vec3 => dot3 k x))).neg).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    · rw [norm_mul, show -(Complex.I * (dot3 k x : ℂ)) = ((-dot3 k x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  rw [← integral_add (hInt φ hφ) (hInt ψ hψ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [Pi.add_apply, mul_add]

private lemma fourierTransform3D_smul (c : ℝ) (φ : Vec3 → ℝ) (k : Vec3) :
    fourierTransform3D (c • φ) k = (c : ℂ) * fourierTransform3D φ k := by
  unfold fourierTransform3D
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [Pi.smul_apply, smul_eq_mul]; ring

private lemma lp_complex_norm_sq_eq (f : Lp ℂ 2 (volume : Measure Vec3)) :
    ‖f‖ ^ 2 = ∫ k : Vec3, ‖f k‖ ^ 2 := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = inner ℂ f f := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [L2.inner_def] at h1
  have hRe := congrArg Complex.re h1
  rw [Complex.ofReal_re, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner f f)] at hRe
  rw [hRe]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
  simp [sq]

noncomputable def fourierL2Simple (s : Lp.simpleFunc ℝ 2 (volume : Measure Vec3)) :
    Lp ℂ 2 (volume : Measure Vec3) :=
  let sf := Lp.simpleFunc.toSimpleFunc s
  let h2 : MemLp sf 2 volume := Lp.simpleFunc.memLp s
  let h1 : Integrable sf volume :=
    (SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).mp h2
  (fourierTransform3D_plancherel_L1_L2 h1 h2).1.toLp
    (fun k : Vec3 => (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D sf k)

lemma fourierL2Simple_norm (s : Lp.simpleFunc ℝ 2 (volume : Measure Vec3)) :
    ‖fourierL2Simple s‖ = ‖(s : Lp ℝ 2 (volume : Measure Vec3))‖ := by
  set sf := Lp.simpleFunc.toSimpleFunc s
  have h2 : MemLp sf 2 volume := Lp.simpleFunc.memLp s
  have h1 : Integrable sf volume :=
    (SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).mp h2
  have hP := fourierTransform3D_plancherel_L1_L2 h1 h2
  have hSq : ‖fourierL2Simple s‖ ^ 2 = ‖(s : Lp ℝ 2 (volume : Measure Vec3))‖ ^ 2 := by
    have hL : ‖fourierL2Simple s‖ ^ 2 =
        ∫ k : Vec3, ‖(((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D sf k‖ ^ 2 := by
      rw [lp_complex_norm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [hP.1.coeFn_toLp] with k hk
      dsimp only [fourierL2Simple]; rw [hk]
    have hL' : (∫ k : Vec3, ‖(((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D sf k‖ ^ 2) =
        (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ‖fourierTransform3D sf k‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      dsimp only
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 2; norm_num
    have hR : ‖(s : Lp ℝ 2 (volume : Measure Vec3))‖ ^ 2 = ∫ x : Vec3, (sf x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun s] with x hx
      rw [← hx, RCLike.inner_apply, conj_trivial, sq]
    rw [hL, hL', hR, hP.2.2]
  nlinarith [norm_nonneg (fourierL2Simple s), norm_nonneg (s : Lp ℝ 2 (volume : Measure Vec3))]

noncomputable def fourierL2SimpleLM :
    Lp.simpleFunc ℝ 2 (volume : Measure Vec3) →ₗ[ℝ] Lp ℂ 2 (volume : Measure Vec3) where
  toFun := fourierL2Simple
  map_add' s t := by
    apply Lp.ext
    have h2s : MemLp (Lp.simpleFunc.toSimpleFunc s) 2 volume := Lp.simpleFunc.memLp s
    have h1s : Integrable (Lp.simpleFunc.toSimpleFunc s) volume :=
      (SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).mp h2s
    have h2t : MemLp (Lp.simpleFunc.toSimpleFunc t) 2 volume := Lp.simpleFunc.memLp t
    have h1t : Integrable (Lp.simpleFunc.toSimpleFunc t) volume :=
      (SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).mp h2t
    have h2st : MemLp (Lp.simpleFunc.toSimpleFunc (s + t)) 2 volume := Lp.simpleFunc.memLp (s + t)
    have h1st : Integrable (Lp.simpleFunc.toSimpleFunc (s + t)) volume :=
      (SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).mp h2st
    have hAeSum : (Lp.simpleFunc.toSimpleFunc (s + t) : Vec3 → ℝ) =ᵐ[volume]
        (Lp.simpleFunc.toSimpleFunc s : Vec3 → ℝ) + (Lp.simpleFunc.toSimpleFunc t : Vec3 → ℝ) := by
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (s + t),
        Lp.coeFn_add (s : Lp ℝ 2 volume) (t : Lp ℝ 2 volume),
        Lp.simpleFunc.toSimpleFunc_eq_toFun s,
        Lp.simpleFunc.toSimpleFunc_eq_toFun t] with x h1 h2 h3 h4
      change (Lp.simpleFunc.toSimpleFunc (s + t)) x =
        (Lp.simpleFunc.toSimpleFunc s) x + (Lp.simpleFunc.toSimpleFunc t) x
      rw [h1]
      change ((s.1 + t.1 : Lp ℝ 2 volume) : Vec3 → ℝ) x = _
      rw [h2, Pi.add_apply, h3, h4]
    filter_upwards [(fourierTransform3D_plancherel_L1_L2 h1st h2st).1.coeFn_toLp,
      Lp.coeFn_add (fourierL2Simple s) (fourierL2Simple t),
      (fourierTransform3D_plancherel_L1_L2 h1s h2s).1.coeFn_toLp,
      (fourierTransform3D_plancherel_L1_L2 h1t h2t).1.coeFn_toLp] with k hk1 hk2 hks hkt
    dsimp only [fourierL2Simple] at hk2 ⊢
    rw [hk1, hk2, Pi.add_apply, hks, hkt,
      fourierTransform3D_congr_ae hAeSum k, fourierTransform3D_add h1s h1t k, mul_add]
  map_smul' c s := by
    apply Lp.ext
    have h2s : MemLp (Lp.simpleFunc.toSimpleFunc s) 2 volume := Lp.simpleFunc.memLp s
    have h1s : Integrable (Lp.simpleFunc.toSimpleFunc s) volume :=
      (SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).mp h2s
    have h2cs : MemLp (Lp.simpleFunc.toSimpleFunc (c • s)) 2 volume := Lp.simpleFunc.memLp (c • s)
    have h1cs : Integrable (Lp.simpleFunc.toSimpleFunc (c • s)) volume :=
      (SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).mp h2cs
    have hAeSmul : (Lp.simpleFunc.toSimpleFunc (c • s) : Vec3 → ℝ) =ᵐ[volume]
        c • (Lp.simpleFunc.toSimpleFunc s : Vec3 → ℝ) := by
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (c • s),
        Lp.coeFn_smul c (s : Lp ℝ 2 volume),
        Lp.simpleFunc.toSimpleFunc_eq_toFun s] with x h1 h2 h3
      change (Lp.simpleFunc.toSimpleFunc (c • s)) x = c * (Lp.simpleFunc.toSimpleFunc s) x
      rw [h1]; change ((c • (s : Lp ℝ 2 volume)) : Vec3 → ℝ) x = _
      rw [h2, Pi.smul_apply, smul_eq_mul, h3]
    filter_upwards [(fourierTransform3D_plancherel_L1_L2 h1cs h2cs).1.coeFn_toLp,
      Lp.coeFn_smul c (fourierL2Simple s),
      (fourierTransform3D_plancherel_L1_L2 h1s h2s).1.coeFn_toLp] with k hk1 hk2 hks
    dsimp only [fourierL2Simple, RingHom.id_apply] at hk2 ⊢
    rw [hk1, hk2, Pi.smul_apply, hks,
      fourierTransform3D_congr_ae hAeSmul k, fourierTransform3D_smul c _ k, Complex.real_smul]
    ring

/-- The Fourier transform on `L²(ℝ³)` as a linear isometry `Lp ℝ 2 volume →ₗᵢ[ℝ] Lp ℂ 2 volume`. It extends
`(2π)^{-3/2} fourierTransform3D` from the simple functions `Lp.simpleFunc ℝ 2 volume`. -/
noncomputable def fourierL2 :
    Lp ℝ 2 (volume : Measure Vec3) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure Vec3) :=
  fourierL2SimpleLM.extendOfIsometry
    (e := (Lp.simpleFunc.coeToLp Vec3 ℝ ℝ (p := 2) (μ := volume)).toLinearMap)
    (Lp.simpleFunc.denseRange ENNReal.ofNat_ne_top)
    fourierL2Simple_norm

/-- On `L¹(ℝ³) ∩ L²(ℝ³)` the map `fourierL2` agrees almost everywhere with `(2π)^{-3/2} fourierTransform3D`. -/
theorem fourierL2_eq_of_L1_L2 {φ : Vec3 → ℝ}
    (hφ1 : Integrable φ volume) (hφ2 : MemLp φ 2 volume) :
    (fourierL2 (hφ2.toLp φ) : Vec3 → ℂ) =ᵐ[volume]
      fun k : Vec3 => (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D φ k := by
  set target : Lp ℂ 2 (volume : Measure Vec3) :=
    (fourierTransform3D_plancherel_L1_L2 hφ1 hφ2).1.toLp
      (fun k : Vec3 => (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D φ k)
  suffices hEq : fourierL2 (hφ2.toLp φ) = target by
    rw [hEq]; exact (fourierTransform3D_plancherel_L1_L2 hφ1 hφ2).1.coeFn_toLp
  have hDense : hφ2.toLp φ ∈ closure (Set.range (Lp.simpleFunc.coeToLp Vec3 ℝ ℝ (p := 2) (μ := volume))) :=
    (Lp.simpleFunc.denseRange (E := ℝ) (p := 2) (μ := volume) ENNReal.ofNat_ne_top) _
  rw [mem_closure_iff_seq_limit] at hDense
  obtain ⟨u, huRange, huLim⟩ := hDense
  choose s hs using huRange
  have hsLim : Tendsto (fun n : ℕ => (s n : Lp ℝ 2 volume)) atTop (𝓝 (hφ2.toLp φ)) := by
    refine huLim.congr fun n => ?_
    exact (hs n).symm
  have hLim1 : Tendsto (fun n : ℕ => fourierL2 (s n : Lp ℝ 2 volume)) atTop (𝓝 (fourierL2 (hφ2.toLp φ))) :=
    (fourierL2.continuous.tendsto _).comp hsLim
  have hDistEq : ∀ n : ℕ, ‖target - fourierL2 (s n : Lp ℝ 2 volume)‖ =
      ‖hφ2.toLp φ - (s n : Lp ℝ 2 volume)‖ := by
    intro n
    have hSimpEq : fourierL2 (s n : Lp ℝ 2 volume) = fourierL2Simple (s n) :=
      LinearMap.extendOfIsometry_eq fourierL2SimpleLM
        (e := (Lp.simpleFunc.coeToLp Vec3 ℝ ℝ (p := 2) (μ := volume)).toLinearMap)
        (Lp.simpleFunc.denseRange ENNReal.ofNat_ne_top) fourierL2Simple_norm (s n)
    rw [hSimpEq]
    set sf := Lp.simpleFunc.toSimpleFunc (s n)
    have h2s : MemLp sf 2 volume := Lp.simpleFunc.memLp (s n)
    have h1s : Integrable sf volume :=
      (SimpleFunc.memLp_iff_integrable (by norm_num) ENNReal.ofNat_ne_top).mp h2s
    have hPdiff := fourierTransform3D_plancherel_L1_L2 (hφ1.sub h1s) (hφ2.sub h2s)
    have hSqEq : ‖target - fourierL2Simple (s n)‖ ^ 2 = ‖hφ2.toLp φ - (s n : Lp ℝ 2 volume)‖ ^ 2 := by
      have hL : ‖target - fourierL2Simple (s n)‖ ^ 2 =
          (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ‖fourierTransform3D (φ - sf) k‖ ^ 2 := by
        rw [lp_complex_norm_sq_eq, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub target (fourierL2Simple (s n)),
          (fourierTransform3D_plancherel_L1_L2 hφ1 hφ2).1.coeFn_toLp,
          (fourierTransform3D_plancherel_L1_L2 h1s h2s).1.coeFn_toLp] with k hkSub hkt hks
        dsimp only [target, fourierL2Simple] at hkSub ⊢
        rw [hkSub, Pi.sub_apply, hkt, hks]
        have hFTsub : fourierTransform3D φ k - fourierTransform3D sf k = fourierTransform3D (φ - sf) k := by
          have hadd := fourierTransform3D_add (hφ1.sub h1s) h1s k
          have heq : (φ - sf) + sf = φ := sub_add_cancel φ sf
          rw [heq] at hadd; exact (eq_sub_of_add_eq hadd.symm).symm
        rw [← mul_sub, hFTsub, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by positivity)]
        congr 2; norm_num
      have hR : ‖hφ2.toLp φ - (s n : Lp ℝ 2 volume)‖ ^ 2 = ∫ x : Vec3, (φ x - sf x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (hφ2.toLp φ) (s n : Lp ℝ 2 volume),
          hφ2.coeFn_toLp, Lp.simpleFunc.toSimpleFunc_eq_toFun (s n)] with x hxSub hxφ hxs
        rw [hxSub, Pi.sub_apply, hxφ, ← hxs, RCLike.inner_apply, conj_trivial, sq]
      rw [hL, hR, hPdiff.2.2]; rfl
    nlinarith [norm_nonneg (target - fourierL2Simple (s n)), norm_nonneg (hφ2.toLp φ - (s n : Lp ℝ 2 volume))]
  have hLim2 : Tendsto (fun n : ℕ => fourierL2 (s n : Lp ℝ 2 volume)) atTop (𝓝 target) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp hsLim
    refine h0.congr fun n => ?_
    rw [norm_sub_rev (s n : Lp ℝ 2 volume) (hφ2.toLp φ), ← hDistEq n, norm_sub_rev]
  exact tendsto_nhds_unique hLim1 hLim2

/-- Parseval identity for `ψ₁, ψ₂ ∈ Lp ℝ 2 volume`:
`∫ k, (fourierL2 ψ₁ k * conj (fourierL2 ψ₂ k)).re = inner ℝ ψ₁ ψ₂`. -/
theorem fourierL2_inner_re (ψ₁ ψ₂ : Lp ℝ 2 (volume : Measure Vec3)) :
    Integrable (fun k : Vec3 => (fourierL2 ψ₁ k * starRingEnd ℂ (fourierL2 ψ₂ k)).re) volume ∧
    (∫ k : Vec3, (fourierL2 ψ₁ k * starRingEnd ℂ (fourierL2 ψ₂ k)).re) = inner ℝ ψ₁ ψ₂ := by
  have h1 : MemLp (fourierL2 ψ₁) 2 volume := Lp.memLp _
  have h2 : MemLp (fourierL2 ψ₂) 2 volume := Lp.memLp _
  have h2conj : MemLp (fun k : Vec3 => starRingEnd ℂ (fourierL2 ψ₂ k)) 2 volume :=
    h2.mono (Complex.continuous_conj.comp_aestronglyMeasurable h2.aestronglyMeasurable)
      (ae_of_all _ fun k => by simp)
  have hIntC : Integrable (fun k : Vec3 => fourierL2 ψ₁ k * starRingEnd ℂ (fourierL2 ψ₂ k)) volume :=
    h1.integrable_mul h2conj
  have hIntRe : Integrable (fun k : Vec3 => (fourierL2 ψ₁ k * starRingEnd ℂ (fourierL2 ψ₂ k)).re) volume :=
    Complex.reCLM.integrable_comp hIntC
  refine ⟨hIntRe, ?_⟩
  have hNormSq : ∀ ψ : Lp ℝ 2 (volume : Measure Vec3),
      (∫ k : Vec3, ‖fourierL2 ψ k‖ ^ 2) = ‖ψ‖ ^ 2 := fun ψ => by
    rw [← lp_complex_norm_sq_eq, fourierL2.norm_map ψ]
  have hPol : ‖ψ₁ + ψ₂‖ ^ 2 - ‖ψ₁‖ ^ 2 - ‖ψ₂‖ ^ 2 = 2 * inner ℝ ψ₁ ψ₂ := by
    rw [norm_add_sq_real]; ring
  have hSumInt : Integrable (fun k : Vec3 => ‖fourierL2 (ψ₁ + ψ₂) k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (fourierL2 (ψ₁ + ψ₂))).aestronglyMeasurable).mp (Lp.memLp _)
  have h1Int : Integrable (fun k : Vec3 => ‖fourierL2 ψ₁ k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1
  have h2Int : Integrable (fun k : Vec3 => ‖fourierL2 ψ₂ k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2
  have hSubInt : Integrable (fun k : Vec3 => ‖fourierL2 (ψ₁ + ψ₂) k‖ ^ 2 - ‖fourierL2 ψ₁ k‖ ^ 2) volume :=
    hSumInt.sub h1Int
  have hAe : (fun k : Vec3 => (‖fourierL2 (ψ₁ + ψ₂) k‖ ^ 2 - ‖fourierL2 ψ₁ k‖ ^ 2) - ‖fourierL2 ψ₂ k‖ ^ 2) =ᵐ[volume]
      fun k => 2 * (fourierL2 ψ₁ k * starRingEnd ℂ (fourierL2 ψ₂ k)).re := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (fourierL2 ψ₁) (fourierL2 ψ₂)] with k hk
    rw [hk, Pi.add_apply, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_add, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hLHS : 2 * inner ℝ ψ₁ ψ₂ = 2 * ∫ k : Vec3, (fourierL2 ψ₁ k * starRingEnd ℂ (fourierL2 ψ₂ k)).re := by
    rw [← hPol, ← hNormSq (ψ₁ + ψ₂), ← hNormSq ψ₁, ← hNormSq ψ₂,
      ← integral_sub hSumInt h1Int, ← integral_sub hSubInt h2Int,
      integral_congr_ae hAe, integral_const_mul]
  linarith

/-! ### Eight orthogonal slots and the Gaussian map `eqFluidNoise` on `(ℕ → ℝ, stdGaussianSeqMeasure)` -/

/-- Interleaves the eight elements `x r` of `BulkL2` into one sequence in `ℓ²(ℕ)`:
- slots `0, 1`: velocity `U_0` (`Re, Im`)
- slots `2, 3`: velocity `U_1` (`Re, Im`)
- slots `4, 5`: velocity `U_2` (`Re, Im`)
- slots `6, 7`: temperature `Θ` (`Re, Im`). -/
noncomputable def interleave8 (x : Fin 8 → BulkL2) (m : ℕ) : ℝ :=
  bulkL2Coord (x ⟨m % 8, Nat.mod_lt m (by norm_num)⟩) (m / 8)

lemma interleave8_add (x y : Fin 8 → BulkL2) (m : ℕ) :
    interleave8 (x + y) m = interleave8 x m + interleave8 y m := by
  unfold interleave8; simp [Pi.add_apply, bulkL2Coord_add]

lemma interleave8_smul (c : ℝ) (x : Fin 8 → BulkL2) (m : ℕ) :
    interleave8 (c • x) m = c * interleave8 x m := by
  unfold interleave8; simp [Pi.smul_apply, bulkL2Coord_smul]

lemma interleave8_zero (m : ℕ) : interleave8 0 m = 0 := by
  unfold interleave8; simp [bulkL2Coord_zero]

lemma interleave8_sum {ι : Type*} (s : Finset ι) (x : ι → Fin 8 → BulkL2) (m : ℕ) :
    interleave8 (∑ i ∈ s, x i) m = ∑ i ∈ s, interleave8 (x i) m := by
  unfold interleave8
  rw [Finset.sum_apply, bulkL2Coord_sum]

private lemma hasSum_slot8 (r : Fin 8) (x y : BulkL2) :
    HasSum (fun m : ℕ => if m % 8 = r.1 then bulkL2Coord x (m / 8) * bulkL2Coord y (m / 8) else 0)
      (inner ℝ x y) := by
  let emb : ℕ → ℕ := fun n => 8 * n + r.1
  have hinj : Function.Injective emb := fun a b h => by dsimp [emb] at h; omega
  have hBase := bulkL2Coord_hasSum x y
  have hComp : (fun n : ℕ => if emb n % 8 = r.1 then bulkL2Coord x (emb n / 8) * bulkL2Coord y (emb n / 8) else 0) =
      fun n => bulkL2Coord x n * bulkL2Coord y n := by
    funext n
    have hr : r.1 < 8 := r.2
    have h1 : emb n % 8 = r.1 := by dsimp [emb]; omega
    have h2 : emb n / 8 = n := by dsimp [emb]; omega
    simp [h1, h2]
  rw [← hComp] at hBase
  refine (Function.Injective.hasSum_iff hinj ?_).mp hBase
  intro m hm
  have hne : m % 8 ≠ r.1 := by
    intro heq
    apply hm
    refine ⟨m / 8, ?_⟩
    dsimp [emb]; omega
  simp [hne]

/-- Parseval identity for eight slots:
`∑' m, interleave8 x m * interleave8 y m = ∑ r : Fin 8, ⟪x r, y r⟫`. -/
lemma interleave8_hasSum (x y : Fin 8 → BulkL2) :
    HasSum (fun m : ℕ => interleave8 x m * interleave8 y m)
      (∑ r : Fin 8, inner ℝ (x r) (y r)) := by
  have hSum := hasSum_sum (s := (Finset.univ : Finset (Fin 8)))
    (fun r _ => hasSum_slot8 r (x r) (y r))
  refine hSum.congr_fun fun m => ?_
  set r₀ : Fin 8 := ⟨m % 8, Nat.mod_lt m (by norm_num)⟩
  rw [Finset.sum_eq_single r₀]
  · simp [interleave8, r₀]
  · intro r _ hr
    have hne : m % 8 ≠ r.1 := fun h => hr (Fin.ext h.symm)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ r₀)).elim

lemma interleave8_summable_sq (x : Fin 8 → BulkL2) :
    Summable (fun m : ℕ => (interleave8 x m) ^ 2) := by
  simpa [sq] using (interleave8_hasSum x x).summable

lemma interleave8_tsum_sq (x : Fin 8 → BulkL2) :
    (∑' m : ℕ, (interleave8 x m) ^ 2) = ∑ r : Fin 8, ‖x r‖ ^ 2 := by
  simpa [sq, real_inner_self_eq_norm_sq] using (interleave8_hasSum x x).tsum_eq

/-- The Gaussian map `(Fin 8 → BulkL2) → ((ℕ → ℝ) → ℝ)`, given by a Gaussian series on `(ℕ → ℝ, stdGaussianSeqMeasure)`. -/
noncomputable def eqFluidNoise (x : Fin 8 → BulkL2) : (ℕ → ℝ) → ℝ :=
  gaussSeqSum (interleave8 x) (interleave8_summable_sq x)

private lemma gaussSeqLaw_eq_std : gaussSeqLaw = stdGaussianSeqMeasure := rfl

lemma eqFluidNoise_hasLaw (x : Fin 8 → BulkL2) :
    ProbabilityTheory.HasLaw (eqFluidNoise x)
      (ProbabilityTheory.gaussianReal 0
        ⟨∑ r : Fin 8, ‖x r‖ ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩)
      stdGaussianSeqMeasure := by
  have h := gaussSeqSum_hasLaw (interleave8_summable_sq x)
  rw [gaussSeqLaw_eq_std] at h
  have hEq : NNReal.mk (∑' n : ℕ, (interleave8 x n) ^ 2) (tsum_nonneg fun _ => sq_nonneg _) =
      ⟨∑ r : Fin 8, ‖x r‖ ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ :=
    Subtype.ext (interleave8_tsum_sq x)
  unfold eqFluidNoise
  rwa [hEq] at h

lemma eqFluidNoise_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (x : ι → Fin 8 → BulkL2) :
    eqFluidNoise (∑ i ∈ s, c i • x i) =ᵐ[stdGaussianSeqMeasure]
      fun ω => ∑ i ∈ s, c i * eqFluidNoise (x i) ω := by
  classical
  let e : Fin s.card ≃ s := s.equivFin.symm
  let cs : Fin s.card → ℝ := fun k => c (e k).1
  let us : Fin s.card → ℕ → ℝ := fun k => interleave8 (x (e k).1)
  have hus : ∀ k : Fin s.card, Summable (fun n => (us k n) ^ 2) := fun k =>
    interleave8_summable_sq (x (e k).1)
  have hEqSeq : interleave8 (∑ i ∈ s, c i • x i) = fun n => ∑ k : Fin s.card, cs k * us k n := by
    funext n
    rw [interleave8_sum]
    simp_rw [interleave8_smul]
    rw [← Finset.sum_attach s (fun i => c i * interleave8 (x i) n)]
    exact (Fintype.sum_equiv e (fun k => cs k * us k n)
      (fun i : s => c i.1 * interleave8 (x i.1) n) (fun _ => rfl)).symm
  have hSum : Summable (fun n => (∑ k : Fin s.card, cs k * us k n) ^ 2) :=
    (interleave8_summable_sq (∑ i ∈ s, c i • x i)).congr fun n => by rw [hEqSeq]
  have hBase := gaussSeqSum_finset_sum cs us hus hSum
  rw [gaussSeqLaw_eq_std] at hBase
  have hLhs : gaussSeqSum (fun n => ∑ k : Fin s.card, cs k * us k n) hSum =
      eqFluidNoise (∑ i ∈ s, c i • x i) := by
    unfold eqFluidNoise
    have h1 : ∀ (u v : ℕ → ℝ) (hu : Summable fun n => (u n) ^ 2) (hv : Summable fun n => (v n) ^ 2),
        u = v → gaussSeqSum u hu = gaussSeqSum v hv := by
      intro u v hu hv huv; subst huv; rfl
    exact h1 _ _ hSum (interleave8_summable_sq _) hEqSeq.symm
  rw [hLhs] at hBase
  filter_upwards [hBase] with ω hω
  rw [hω]
  rw [← Finset.sum_attach s (fun i => c i * eqFluidNoise (x i) ω)]
  exact Fintype.sum_equiv e (fun k => cs k * gaussSeqSum (us k) (hus k) ω)
    (fun i : s => c i.1 * eqFluidNoise (x i.1) ω) (fun _ => rfl)

lemma eqFluidNoise_linearComb_hasLaw {m : ℕ} (cs : Fin m → ℝ) (xs : Fin m → Fin 8 → BulkL2) :
    ∃ v : NNReal,
      (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * (∑ r : Fin 8, inner ℝ (xs i r) (xs j r)) ∧
      ProbabilityTheory.HasLaw (fun ω => ∑ i : Fin m, cs i * eqFluidNoise (xs i) ω)
        (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure := by
  have hEqAe := eqFluidNoise_finset_sum Finset.univ cs xs
  have hBase := eqFluidNoise_hasLaw (∑ i : Fin m, cs i • xs i)
  refine ⟨⟨∑ r : Fin 8, ‖(∑ i : Fin m, cs i • xs i) r‖ ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩, ?_, ?_⟩
  · change (∑ r : Fin 8, ‖(∑ i : Fin m, cs i • xs i) r‖ ^ 2) = _
    simp_rw [Finset.sum_apply, Pi.smul_apply, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  · refine ⟨hBase.aemeasurable.congr hEqAe, ?_⟩
    rw [← Measure.map_congr hEqAe, hBase.map_eq]

lemma eqFluidNoise_centered_and_cov (x y : Fin 8 → BulkL2) :
    Integrable (eqFluidNoise x) stdGaussianSeqMeasure ∧
    (∫ ω, eqFluidNoise x ω ∂stdGaussianSeqMeasure) = 0 ∧
    Integrable (fun ω => eqFluidNoise x ω * eqFluidNoise y ω) stdGaussianSeqMeasure ∧
    (∫ ω, eqFluidNoise x ω * eqFluidNoise y ω ∂stdGaussianSeqMeasure) =
      ∑ r : Fin 8, inner ℝ (x r) (y r) := by
  have hLaw : ∀ z : Fin 8 → BulkL2,
      Integrable (eqFluidNoise z) stdGaussianSeqMeasure ∧
      (∫ ω, eqFluidNoise z ω ∂stdGaussianSeqMeasure) = 0 ∧
      Integrable (fun ω => (eqFluidNoise z ω) ^ 2) stdGaussianSeqMeasure ∧
      (∫ ω, (eqFluidNoise z ω) ^ 2 ∂stdGaussianSeqMeasure) = ∑ r : Fin 8, ‖z r‖ ^ 2 := by
    intro z
    have hL := eqFluidNoise_hasLaw z
    set vz : NNReal := ⟨∑ r : Fin 8, ‖z r‖ ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
    have hIntId : Integrable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 vz) :=
      memLp_one_iff_integrable.mp (ProbabilityTheory.memLp_id_gaussianReal 1)
    have hInt1 : Integrable (eqFluidNoise z) stdGaussianSeqMeasure := by
      have h := hIntId
      rw [← hL.map_eq] at h
      exact (integrable_map_measure h.aestronglyMeasurable hL.aemeasurable).mp h
    have hMean : (∫ ω, eqFluidNoise z ω ∂stdGaussianSeqMeasure) = 0 := by
      have h1 := integral_map hL.aemeasurable (aestronglyMeasurable_id (μ := stdGaussianSeqMeasure.map (eqFluidNoise z)))
      rw [hL.map_eq] at h1
      simp only [id_eq] at h1
      rw [integral_id_gaussianReal] at h1
      exact h1.symm
    have hMem2 : MemLp (eqFluidNoise z) 2 stdGaussianSeqMeasure := by
      have h := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := vz) (p := 2)
      rw [← hL.map_eq] at h
      exact (memLp_map_measure_iff h.aestronglyMeasurable hL.aemeasurable).mp h
    have hInt2 : Integrable (fun ω => (eqFluidNoise z ω) ^ 2) stdGaussianSeqMeasure :=
      (memLp_two_iff_integrable_sq hMem2.aestronglyMeasurable).mp hMem2
    have hVar : (∫ ω, (eqFluidNoise z ω) ^ 2 ∂stdGaussianSeqMeasure) = ∑ r : Fin 8, ‖z r‖ ^ 2 := by
      have h1 := integral_map hL.aemeasurable
        ((continuous_pow 2 : Continuous fun t : ℝ => t ^ 2).aestronglyMeasurable)
      rw [hL.map_eq] at h1
      have h2 := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := vz)
      rw [ProbabilityTheory.variance_eq_integral aemeasurable_id] at h2
      simp only [id_eq, integral_id_gaussianReal, sub_zero] at h2
      exact h1.symm.trans h2
    exact ⟨hInt1, hMean, hInt2, hVar⟩
  obtain ⟨hx1, hx0, hx2, hxV⟩ := hLaw x
  obtain ⟨_, _, hy2, hyV⟩ := hLaw y
  obtain ⟨_, _, hxy2, hxyV⟩ := hLaw (x + y)
  have hAddAe : eqFluidNoise (x + y) =ᵐ[stdGaussianSeqMeasure]
      fun ω => eqFluidNoise x ω + eqFluidNoise y ω := by
    have h := eqFluidNoise_finset_sum (Finset.univ : Finset (Fin 2)) (fun _ => (1 : ℝ)) ![x, y]
    simpa [Fin.sum_univ_two] using h
  have hProdInt : Integrable (fun ω => eqFluidNoise x ω * eqFluidNoise y ω) stdGaussianSeqMeasure :=
    (hx2.add hy2).mono'
      (hx1.aestronglyMeasurable.mul (hLaw y).1.aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|eqFluidNoise x ω| - |eqFluidNoise y ω|),
          sq_abs (eqFluidNoise x ω), sq_abs (eqFluidNoise y ω)])
  have hSqAdd : (∫ ω, (eqFluidNoise (x + y) ω) ^ 2 ∂stdGaussianSeqMeasure) =
      (∫ ω, (eqFluidNoise x ω) ^ 2 ∂stdGaussianSeqMeasure) +
      2 * (∫ ω, eqFluidNoise x ω * eqFluidNoise y ω ∂stdGaussianSeqMeasure) +
      (∫ ω, (eqFluidNoise y ω) ^ 2 ∂stdGaussianSeqMeasure) := by
    have hEqAe : (fun ω => (eqFluidNoise (x + y) ω) ^ 2) =ᵐ[stdGaussianSeqMeasure]
        fun ω => ((eqFluidNoise x ω) ^ 2 + 2 * (eqFluidNoise x ω * eqFluidNoise y ω)) + (eqFluidNoise y ω) ^ 2 := by
      filter_upwards [hAddAe] with ω hω
      rw [hω]; ring
    have hSum12 : Integrable (fun ω => (eqFluidNoise x ω) ^ 2 + 2 * (eqFluidNoise x ω * eqFluidNoise y ω))
        stdGaussianSeqMeasure := hx2.add (hProdInt.const_mul 2)
    rw [integral_congr_ae hEqAe, integral_add hSum12 hy2,
      integral_add hx2 (hProdInt.const_mul 2), integral_const_mul]
  have hNormAdd : (∑ r : Fin 8, ‖(x + y) r‖ ^ 2) =
      (∑ r : Fin 8, ‖x r‖ ^ 2) + 2 * (∑ r : Fin 8, inner ℝ (x r) (y r)) + (∑ r : Fin 8, ‖y r‖ ^ 2) := by
    simp_rw [Pi.add_apply, norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨hx1, hx0, hProdInt, by linarith⟩

/-- Finite families of values of `eqFluidNoise` are independent (`iIndepFun`) if the vectors of different families are
orthogonal. -/
theorem eqFluidNoise_iIndepFun_tuples {K : ℕ} (m : Fin K → ℕ)
    (xs : ∀ b : Fin K, Fin (m b) → Fin 8 → BulkL2)
    (hOrth : ∀ b₁ b₂ : Fin K, b₁ ≠ b₂ →
      ∀ (i : Fin (m b₁)) (j : Fin (m b₂)), ∑ r : Fin 8, inner ℝ (xs b₁ i r) (xs b₂ j r) = 0) :
    ProbabilityTheory.iIndepFun
      (fun (b : Fin K) (ω : ℕ → ℝ) (i : Fin (m b)) => eqFluidNoise (xs b i) ω)
      stdGaussianSeqMeasure := by
  have hAEM : ∀ b : Fin K,
      AEMeasurable (fun (ω : ℕ → ℝ) (i : Fin (m b)) => eqFluidNoise (xs b i) ω)
        stdGaussianSeqMeasure := fun b =>
    AEMeasurable.of_eval (fun i => (eqFluidNoise_hasLaw (xs b i)).aemeasurable)
  rw [ProbabilityTheory.iIndepFun_iff_charFunDual_pi hAEM]
  intro L
  let u : ∀ b : Fin K, Fin (m b) → ℝ := fun b i =>
    L ((ContinuousLinearMap.single ℝ (fun b => Fin (m b) → ℝ) b) (Pi.single i 1))
  have hL_single : ∀ (b : Fin K) (v : Fin (m b) → ℝ),
      (L.comp (ContinuousLinearMap.single ℝ (fun b => Fin (m b) → ℝ) b)) v =
        ∑ i : Fin (m b), u b i * v i := by
    intro b v
    have hv : v = ∑ i : Fin (m b), v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hL_all : ∀ (w : ∀ b : Fin K, Fin (m b) → ℝ),
      L w = ∑ b : Fin K, ∑ i : Fin (m b), u b i * w b i := by
    intro w
    have hw : w = ∑ b : Fin K,
        (ContinuousLinearMap.single ℝ (fun b => Fin (m b) → ℝ) b) (w b) := by
      funext b
      rw [Finset.sum_apply, Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [hb'.symm]
      · intro h; exact (h (Finset.mem_univ b)).elim
    conv_lhs => rw [hw, map_sum]
    refine Finset.sum_congr rfl fun b _ => hL_single b (w b)
  let fb : Fin K → Fin 8 → BulkL2 := fun b => ∑ i : Fin (m b), u b i • xs b i
  have hBlock : ∀ b : Fin K,
      charFunDual (stdGaussianSeqMeasure.map (fun ω i => eqFluidNoise (xs b i) ω))
        (L.comp (ContinuousLinearMap.single ℝ (fun b => Fin (m b) → ℝ) b)) =
      Complex.exp (-((∑ r : Fin 8, ‖fb b r‖ ^ 2 : ℝ) : ℂ) / 2) := by
    intro b
    rw [charFunDual_apply, integral_map (hAEM b)
      (by fun_prop : Continuous fun v : Fin (m b) → ℝ =>
        Complex.exp ((L.comp (ContinuousLinearMap.single ℝ (fun b => Fin (m b) → ℝ) b)) v * Complex.I)).aestronglyMeasurable]
    have hCombAe : (fun ω => (L.comp (ContinuousLinearMap.single ℝ (fun b => Fin (m b) → ℝ) b))
        (fun i => eqFluidNoise (xs b i) ω)) =ᵐ[stdGaussianSeqMeasure] eqFluidNoise (fb b) := by
      filter_upwards [eqFluidNoise_finset_sum Finset.univ (u b) (xs b)] with ω hω
      rw [hL_single b, ← hω]
    have hEqInt : (∫ ω, Complex.exp (((L.comp (ContinuousLinearMap.single ℝ (fun b => Fin (m b) → ℝ) b))
        (fun i => eqFluidNoise (xs b i) ω) : ℝ) * Complex.I) ∂stdGaussianSeqMeasure) =
        charFun (stdGaussianSeqMeasure.map (eqFluidNoise (fb b))) 1 := by
      rw [charFun_apply_real, integral_map (eqFluidNoise_hasLaw (fb b)).aemeasurable
        (by fun_prop : Continuous fun x : ℝ => Complex.exp (((1 : ℝ) : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hCombAe] with ω hω
      simp [hω]
    rw [hEqInt, (eqFluidNoise_hasLaw (fb b)).map_eq]
    set vb : NNReal := ⟨∑ r : Fin 8, ‖fb b r‖ ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
    change charFun (ProbabilityTheory.gaussianReal 0 vb) 1 = _
    rw [ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := vb) 1]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_one, one_pow,
      mul_one, vb, neg_div]
    rfl
  have hLHS : charFunDual (stdGaussianSeqMeasure.map (fun ω b i => eqFluidNoise (xs b i) ω)) L =
      Complex.exp (-((∑ r : Fin 8, ‖(∑ b : Fin K, fb b) r‖ ^ 2 : ℝ) : ℂ) / 2) := by
    have hAEMall : AEMeasurable (fun (ω : ℕ → ℝ) (b : Fin K) (i : Fin (m b)) => eqFluidNoise (xs b i) ω)
        stdGaussianSeqMeasure := AEMeasurable.of_eval hAEM
    rw [charFunDual_apply, integral_map hAEMall
      (by fun_prop : Continuous fun w : ∀ b : Fin K, Fin (m b) → ℝ =>
        Complex.exp ((L w : ℝ) * Complex.I)).aestronglyMeasurable]
    have hEachAe : ∀ᵐ ω ∂stdGaussianSeqMeasure, ∀ b : Fin K,
        (∑ i : Fin (m b), u b i * eqFluidNoise (xs b i) ω) = eqFluidNoise (fb b) ω :=
      ae_all_iff.mpr fun b => (eqFluidNoise_finset_sum Finset.univ (u b) (xs b)).mono fun _ h => h.symm
    have hSumAe := eqFluidNoise_finset_sum (Finset.univ : Finset (Fin K)) (fun _ => (1 : ℝ)) fb
    have hAllAe : (fun ω => L (fun b i => eqFluidNoise (xs b i) ω)) =ᵐ[stdGaussianSeqMeasure]
        eqFluidNoise (∑ b : Fin K, fb b) := by
      filter_upwards [hEachAe, hSumAe] with ω h1 h2
      rw [hL_all]
      simp_rw [h1]
      have h2' : eqFluidNoise (∑ b : Fin K, fb b) ω = ∑ b : Fin K, eqFluidNoise (fb b) ω := by
        simpa [one_smul, one_mul] using h2
      exact h2'.symm
    have hEqInt : (∫ ω, Complex.exp ((L (fun b i => eqFluidNoise (xs b i) ω) : ℝ) * Complex.I)
        ∂stdGaussianSeqMeasure) =
        charFun (stdGaussianSeqMeasure.map (eqFluidNoise (∑ b : Fin K, fb b))) 1 := by
      rw [charFun_apply_real, integral_map (eqFluidNoise_hasLaw (∑ b : Fin K, fb b)).aemeasurable
        (by fun_prop : Continuous fun x : ℝ => Complex.exp (((1 : ℝ) : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [hAllAe] with ω hω
      simp [hω]
    rw [hEqInt, (eqFluidNoise_hasLaw (∑ b : Fin K, fb b)).map_eq]
    set vall : NNReal := ⟨∑ r : Fin 8, ‖(∑ b : Fin K, fb b) r‖ ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
    change charFun (ProbabilityTheory.gaussianReal 0 vall) 1 = _
    rw [ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := vall) 1]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_one, one_pow,
      mul_one, vall, neg_div]
    rfl
  rw [hLHS]
  simp_rw [hBlock, ← Complex.exp_sum]
  congr 1
  have hPyth : (∑ r : Fin 8, ‖(∑ b : Fin K, fb b) r‖ ^ 2) =
      ∑ b : Fin K, ∑ r : Fin 8, ‖fb b r‖ ^ 2 := by
    have hInnerSum : ∀ r : Fin 8, ‖(∑ b : Fin K, fb b) r‖ ^ 2 =
        ∑ b₁ : Fin K, ∑ b₂ : Fin K, inner ℝ (fb b₁ r) (fb b₂ r) := fun r => by
      rw [Finset.sum_apply, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun b₁ _ => inner_sum _ _ _
    simp_rw [hInnerSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single b₁]
    · simp_rw [real_inner_self_eq_norm_sq]
    · intro b₂ _ hb
      have h0 : (∑ r : Fin 8, inner ℝ (fb b₁ r) (fb b₂ r)) = 0 := by
        have hStep : ∀ r : Fin 8, inner ℝ (fb b₁ r) (fb b₂ r) =
            ∑ i : Fin (m b₁), ∑ j : Fin (m b₂), u b₁ i * u b₂ j * inner ℝ (xs b₁ i r) (xs b₂ j r) := fun r => by
          dsimp only [fb]
          rw [Finset.sum_apply, Finset.sum_apply, sum_inner]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.smul_apply, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]; ring
        simp_rw [hStep]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum, hOrth b₁ b₂ hb.symm i j, mul_zero]
      exact h0
    · intro h; exact (h (Finset.mem_univ b₁)).elim
  rw [hPyth, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

/-! ### The Leray projection, and the covariances of the Landau-Lifshitz fluxes -/

/-- The Leray projection of a vector `z ∈ ℂ³` at the wave vector `k ∈ ℝ³`:
`(P_k z)_a = z_a - ((k · z) / |k|²) k_a` for `k ≠ 0`, and `0` for `k = 0`. -/
noncomputable def lerayProjC (k : Vec3) (z : Fin 3 → ℂ) (a : Fin 3) : ℂ :=
  if normSq3 k = 0 then 0
  else z a - ((∑ b : Fin 3, (k b : ℂ) * z b) / (normSq3 k : ℂ)) * (k a : ℂ)

/-- The projected vector is orthogonal to `k`: `k · (P_k z) = 0` for all `k, z`. -/
lemma lerayProjC_dot_k_zero (k : Vec3) (z : Fin 3 → ℂ) :
    (∑ a : Fin 3, (k a : ℂ) * lerayProjC k z a) = 0 := by
  unfold lerayProjC
  split_ifs with h0
  · simp
  · have hq : (normSq3 k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    have hns : (∑ a : Fin 3, (k a : ℂ) * (k a : ℂ)) = (normSq3 k : ℂ) := by
      unfold normSq3 dot3; push_cast; rfl
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h2 : (∑ a : Fin 3, (k a : ℂ) * ((∑ b : Fin 3, (k b : ℂ) * z b) / (normSq3 k : ℂ) * (k a : ℂ))) =
        (∑ b : Fin 3, (k b : ℂ) * z b) / (normSq3 k : ℂ) * (∑ a : Fin 3, (k a : ℂ) * (k a : ℂ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [h2, hns, div_mul_cancel₀ _ hq, sub_self]

/-- Gradient modes are mapped to zero: if `z_a = k_a ζ`, then `P_k z = 0`. -/
lemma lerayProjC_of_gradient (k : Vec3) (ζ : ℂ) :
    lerayProjC k (fun a => (k a : ℂ) * ζ) = 0 := by
  funext a
  unfold lerayProjC
  split_ifs with h0
  · rfl
  · have hq : (normSq3 k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    have hsum : (∑ b : Fin 3, (k b : ℂ) * ((k b : ℂ) * ζ)) = (normSq3 k : ℂ) * ζ := by
      unfold normSq3 dot3; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum, mul_div_cancel_left₀ _ hq]; simp only [Pi.zero_apply]; ring

lemma lerayProjC_add (k : Vec3) (z w : Fin 3 → ℂ) (a : Fin 3) :
    lerayProjC k (fun b => z b + w b) a = lerayProjC k z a + lerayProjC k w a := by
  unfold lerayProjC
  split_ifs with h0
  · simp
  · simp_rw [mul_add, Finset.sum_add_distrib, add_div, add_mul]; ring

lemma lerayProjC_smul_real (k : Vec3) (c : ℝ) (z : Fin 3 → ℂ) (a : Fin 3) :
    lerayProjC k (fun b => (c : ℂ) * z b) a = (c : ℂ) * lerayProjC k z a := by
  unfold lerayProjC
  split_ifs with h0
  · simp
  · have h : (∑ b : Fin 3, (k b : ℂ) * ((c : ℂ) * z b)) = (c : ℂ) * ∑ b : Fin 3, (k b : ℂ) * z b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [h]; ring

/-- The projection does not increase the norm: `∑_a ‖(P_k z)_a‖² ≤ ∑_a ‖z_a‖²`. -/
lemma lerayProjC_norm_sq_le (k : Vec3) (z : Fin 3 → ℂ) :
    (∑ a : Fin 3, ‖lerayProjC k z a‖ ^ 2) ≤ ∑ a : Fin 3, ‖z a‖ ^ 2 := by
  unfold lerayProjC
  split_ifs with h0
  · simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hqpos : 0 < normSq3 k := lt_of_le_of_ne (normSq3_nonneg_ef k) (Ne.symm h0)
    have hqC : (normSq3 k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    set s : ℂ := ∑ b : Fin 3, (k b : ℂ) * z b
    set c : ℂ := s / (normSq3 k : ℂ)
    have hEq : (∑ a : Fin 3, ‖z a - c * (k a : ℂ)‖ ^ 2) =
        (∑ a : Fin 3, ‖z a‖ ^ 2) - ‖s‖ ^ 2 / normSq3 k := by
      have h1 : ∀ a : Fin 3, ‖z a - c * (k a : ℂ)‖ ^ 2 =
          ‖z a‖ ^ 2 - 2 * (z a * starRingEnd ℂ (c * (k a : ℂ))).re + ‖c * (k a : ℂ)‖ ^ 2 := by
        intro a
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hMid : (∑ a : Fin 3, (z a * starRingEnd ℂ (c * (k a : ℂ))).re) = ‖s‖ ^ 2 / normSq3 k := by
        have hsumC : (∑ a : Fin 3, z a * starRingEnd ℂ (c * (k a : ℂ))) =
            s * starRingEnd ℂ c := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_mul, Complex.conj_ofReal]; ring
        rw [← Complex.re_sum, hsumC]
        dsimp only [c]
        rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj',
          ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
      have hLast : (∑ a : Fin 3, ‖c * (k a : ℂ)‖ ^ 2) = ‖s‖ ^ 2 / normSq3 k := by
        simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          ← Finset.mul_sum, ← normSq3_eq_sum_ef]
        dsimp only [c]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hqpos.le, div_pow]
        field_simp [hqpos.ne']
      rw [hMid, hLast]; ring
    rw [hEq]
    linarith [div_nonneg (sq_nonneg ‖s‖) hqpos.le]

lemma lerayProjC_eq_self_of_div_free {k : Vec3} (hk : normSq3 k ≠ 0) {z : Fin 3 → ℂ}
    (hdiv : (∑ b : Fin 3, (k b : ℂ) * z b) = 0) :
    lerayProjC k z = z := by
  funext a
  unfold lerayProjC
  rw [ite_eq_right hk, hdiv, zero_div, zero_mul, sub_zero]

/-- The covariance `2 ν isotropicRank4` of the stress noise, contracted with `k` and `P_k z`:
`∑_{a,b,c,d} (P_k z)_a k_b conj((P_k z)_c) k_d (2 ν isotropicRank4 a b c d) = 2 ν |k|² ∑_a ‖(P_k z)_a‖²`. -/
theorem landauLifshitz_stress_fdt (ν : ℝ) (k : Vec3) (z : Fin 3 → ℂ) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      lerayProjC k z a * (k b : ℂ) * starRingEnd ℂ (lerayProjC k z c) * (k d : ℂ) *
        ((2 * ν * isotropicRank4 a b c d : ℝ) : ℂ)) =
      ((2 * ν * normSq3 k * (∑ a : Fin 3, ‖lerayProjC k z a‖ ^ 2) : ℝ) : ℂ) := by
  set p : Fin 3 → ℂ := lerayProjC k z
  have hDot : (∑ a : Fin 3, (k a : ℂ) * p a) = 0 := lerayProjC_dot_k_zero k z
  have hDotBar : (∑ c : Fin 3, (k c : ℂ) * starRingEnd ℂ (p c)) = 0 := by
    have h := congrArg (starRingEnd ℂ) hDot
    rw [map_sum, map_zero] at h
    refine h.symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun c _ => by rw [map_mul, Complex.conj_ofReal]
  have hNormP : (∑ a : Fin 3, p a * starRingEnd ℂ (p a)) = ((∑ a : Fin 3, ‖p a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun a _ => Complex.mul_conj' (p a)
  have hNormK : (∑ b : Fin 3, (k b : ℂ) * (k b : ℂ)) = (normSq3 k : ℂ) := by
    unfold normSq3 dot3; push_cast; rfl
  -- Expand isotropicRank4 = δ_{ac} δ_{bd} + δ_{ad} δ_{bc} - (2/3) δ_{ab} δ_{cd}
  have hT1 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      p a * (k b : ℂ) * starRingEnd ℂ (p c) * (k d : ℂ) *
        ((kroneckerDelta a c * kroneckerDelta b d : ℝ) : ℂ)) =
      (normSq3 k : ℂ) * ((∑ a : Fin 3, ‖p a‖ ^ 2 : ℝ) : ℂ) := by
    have hinner : ∀ a b : Fin 3,
        (∑ c : Fin 3, ∑ d : Fin 3,
          p a * (k b : ℂ) * starRingEnd ℂ (p c) * (k d : ℂ) *
            ((kroneckerDelta a c * kroneckerDelta b d : ℝ) : ℂ)) =
        p a * starRingEnd ℂ (p a) * ((k b : ℂ) * (k b : ℂ)) := by
      intro a b
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [kroneckerDelta]; ring
        · intro d _ hd; simp [kroneckerDelta, Ne.symm hd]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro c _ hc
        refine Finset.sum_eq_zero fun d _ => by simp [kroneckerDelta, Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ a)).elim
    simp_rw [hinner, ← Finset.mul_sum, hNormK, ← Finset.sum_mul, hNormP]; ring
  have hT2 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      p a * (k b : ℂ) * starRingEnd ℂ (p c) * (k d : ℂ) *
        ((kroneckerDelta a d * kroneckerDelta b c : ℝ) : ℂ)) = 0 := by
    have hinner : ∀ a b : Fin 3,
        (∑ c : Fin 3, ∑ d : Fin 3,
          p a * (k b : ℂ) * starRingEnd ℂ (p c) * (k d : ℂ) *
            ((kroneckerDelta a d * kroneckerDelta b c : ℝ) : ℂ)) =
        ((k a : ℂ) * p a) * ((k b : ℂ) * starRingEnd ℂ (p b)) := by
      intro a b
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp [kroneckerDelta]; ring
        · intro d _ hd; simp [kroneckerDelta, Ne.symm hd]
        · intro h; exact (h (Finset.mem_univ a)).elim
      · intro c _ hc
        refine Finset.sum_eq_zero fun d _ => by simp [kroneckerDelta, Ne.symm hc]
      · intro h; exact (h (Finset.mem_univ b)).elim
    simp_rw [hinner, ← Finset.mul_sum, hDotBar, mul_zero, Finset.sum_const_zero]
  have hT3 : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      p a * (k b : ℂ) * starRingEnd ℂ (p c) * (k d : ℂ) *
        ((kroneckerDelta a b * kroneckerDelta c d : ℝ) : ℂ)) = 0 := by
    have hinner : ∀ a b : Fin 3,
        (∑ c : Fin 3, ∑ d : Fin 3,
          p a * (k b : ℂ) * starRingEnd ℂ (p c) * (k d : ℂ) *
            ((kroneckerDelta a b * kroneckerDelta c d : ℝ) : ℂ)) =
        (p a * (k b : ℂ) * (kroneckerDelta a b : ℂ)) * (∑ c : Fin 3, (k c : ℂ) * starRingEnd ℂ (p c)) := by
      intro a b
      have hcd : ∀ c : Fin 3,
          (∑ d : Fin 3, p a * (k b : ℂ) * starRingEnd ℂ (p c) * (k d : ℂ) *
            ((kroneckerDelta a b * kroneckerDelta c d : ℝ) : ℂ)) =
          (p a * (k b : ℂ) * (kroneckerDelta a b : ℂ)) * ((k c : ℂ) * starRingEnd ℂ (p c)) := by
        intro c
        rw [Finset.sum_eq_single c]
        · simp [kroneckerDelta]; ring
        · intro d _ hd; simp [kroneckerDelta, Ne.symm hd]
        · intro h; exact (h (Finset.mem_univ c)).elim
      simp_rw [hcd, ← Finset.mul_sum]
    simp_rw [hinner, hDotBar, mul_zero, Finset.sum_const_zero]
  have hSplit : (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      p a * (k b : ℂ) * starRingEnd ℂ (p c) * (k d : ℂ) *
        ((2 * ν * isotropicRank4 a b c d : ℝ) : ℂ)) =
      ((2 * ν : ℝ) : ℂ) *
        ((∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            p a * (k b : ℂ) * starRingEnd ℂ (p c) * (k d : ℂ) *
              ((kroneckerDelta a c * kroneckerDelta b d : ℝ) : ℂ)) +
         (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            p a * (k b : ℂ) * starRingEnd ℂ (p c) * (k d : ℂ) *
              ((kroneckerDelta a d * kroneckerDelta b c : ℝ) : ℂ)) -
         ((2 / 3 : ℝ) : ℂ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            p a * (k b : ℂ) * starRingEnd ℂ (p c) * (k d : ℂ) *
              ((kroneckerDelta a b * kroneckerDelta c d : ℝ) : ℂ))) := by
    rw [mul_sub, mul_add]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    unfold isotropicRank4; push_cast; ring
  rw [hSplit, hT1, hT2, hT3]
  push_cast; ring

/-- The covariance `(2 D / c) δ_{ab} = (4 D / 5) δ_{ab}` of the heat-flux noise, contracted with `k ζ`:
`∑_{a,b} (k_a ζ) conj(k_b ζ) ((2 D / c) δ_{ab}) = (4 D / 5) |k|² ‖ζ‖²`. -/
theorem landauLifshitz_heat_fdt (D : ℝ) (k : Vec3) (ζ : ℂ) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      ((k a : ℂ) * ζ) * starRingEnd ℂ ((k b : ℂ) * ζ) *
        (((2 * D / thermalHeatCapacity) * kroneckerDelta a b : ℝ) : ℂ)) =
      (((4 * D / 5) * normSq3 k * ‖ζ‖ ^ 2 : ℝ) : ℂ) := by
  have hinner : ∀ a : Fin 3,
      (∑ b : Fin 3, ((k a : ℂ) * ζ) * starRingEnd ℂ ((k b : ℂ) * ζ) *
        (((2 * D / thermalHeatCapacity) * kroneckerDelta a b : ℝ) : ℂ)) =
      ((2 * D / thermalHeatCapacity : ℝ) : ℂ) * ((k a : ℂ) * (k a : ℂ)) * (ζ * starRingEnd ℂ ζ) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [kroneckerDelta, ↓reduceIte, mul_one, map_mul, Complex.conj_ofReal]; ring
    · intro b _ hb; simp [kroneckerDelta, Ne.symm hb]
    · intro h; exact (h (Finset.mem_univ a)).elim
  simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  have hNormK : (∑ a : Fin 3, (k a : ℂ) * (k a : ℂ)) = (normSq3 k : ℂ) := by
    unfold normSq3 dot3; push_cast; rfl
  rw [hNormK, Complex.mul_conj']
  unfold thermalHeatCapacity; push_cast; ring

/-! ### The equilibrium field `(U₁, U₂, U₃, Θ)`, and its splitting into initial and noise parts -/

/-- Causal exponential factor `1_{τ ≤ t} √(2 α |k|²) exp(-α |k|² (t - τ))` on `ℝ³ × ℝ`. -/
noncomputable def causalExpFactor (α t : ℝ) (p : Vec3 × ℝ) : ℝ :=
  if p.2 ≤ t then Real.sqrt (2 * α * normSq3 p.1) * Real.exp (-(α * normSq3 p.1 * (t - p.2)))
  else 0

private lemma causalExpFactor_nonneg (α t : ℝ) (p : Vec3 × ℝ) : 0 ≤ causalExpFactor α t p := by
  unfold causalExpFactor; split_ifs <;> positivity

private lemma causalExpFactor_measurable (α t : ℝ) : Measurable (causalExpFactor α t) := by
  unfold causalExpFactor
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const) ?_ measurable_const
  have hc : Continuous fun p : Vec3 × ℝ =>
      Real.sqrt (2 * α * normSq3 p.1) * Real.exp (-(α * normSq3 p.1 * (t - p.2))) := by
    unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
  exact hc.measurable

/-- Inner product in time of two causal factors at a fixed `k ≠ 0`, for `α > 0` and real `t, s`:
`∫ causalExpFactor α t (k, τ) * causalExpFactor α s (k, τ) dτ = exp(-α |k|² |t - s|)`. -/
private lemma causalExp_time_integral_univ {α : ℝ} (hα : 0 < α) {k : Vec3} (hk : k ≠ 0) (t s : ℝ) :
    Integrable (fun τ : ℝ => causalExpFactor α t (k, τ) * causalExpFactor α s (k, τ)) volume ∧
    (∫ τ : ℝ, causalExpFactor α t (k, τ) * causalExpFactor α s (k, τ)) =
      Real.exp (-(α * normSq3 k * |t - s|)) := by
  have hr : 0 < α * normSq3 k := mul_pos hα (normSq3_pos_of_ne_zero_ef hk)
  have hIic := integral_Iic_exp_two_rate (u := t) (v := s) hr
  have hEq : (fun τ : ℝ => causalExpFactor α t (k, τ) * causalExpFactor α s (k, τ)) =
      (Set.Iic (min t s)).indicator (fun τ =>
        (2 * (α * normSq3 k)) * Real.exp (-(α * normSq3 k * (t + s - 2 * τ)))) := by
    funext τ
    by_cases hτ : τ ≤ min t s
    · have ht : τ ≤ t := le_trans hτ (min_le_left _ _)
      have hs : τ ≤ s := le_trans hτ (min_le_right _ _)
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr hτ)]
      unfold causalExpFactor; simp only [ht, hs, ↓reduceIte]
      have hsq : Real.sqrt (2 * α * normSq3 k) * Real.sqrt (2 * α * normSq3 k) = 2 * (α * normSq3 k) := by
        have hqnn : 0 ≤ normSq3 k := normSq3_nonneg_ef k
        rw [Real.mul_self_sqrt (by positivity)]; ring
      have hexp : Real.exp (-(α * normSq3 k * (t - τ))) * Real.exp (-(α * normSq3 k * (s - τ))) =
          Real.exp (-(α * normSq3 k * (t + s - 2 * τ))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.sqrt (2 * α * normSq3 k) * Real.exp (-(α * normSq3 k * (t - τ))) *
            (Real.sqrt (2 * α * normSq3 k) * Real.exp (-(α * normSq3 k * (s - τ))))
          = (Real.sqrt (2 * α * normSq3 k) * Real.sqrt (2 * α * normSq3 k)) *
            (Real.exp (-(α * normSq3 k * (t - τ))) * Real.exp (-(α * normSq3 k * (s - τ)))) := by ring
        _ = _ := by rw [hsq, hexp]
    · rw [Set.indicator_of_notMem (by simpa using hτ)]
      have hnot : ¬ τ ≤ t ∨ ¬ τ ≤ s := by
        by_contra hall; push Not at hall; exact hτ (le_min hall.1 hall.2)
      unfold causalExpFactor
      rcases hnot with ht' | hs'
      · simp [ht']
      · simp [hs']
  rw [hEq, integrable_indicator_iff measurableSet_Iic, integral_indicator measurableSet_Iic]
  exact hIic

private lemma causalExp_time_integral_Ioc {α : ℝ} (hα : 0 < α) {k : Vec3} (hk : k ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in Set.Ioc (0 : ℝ) t, (causalExpFactor α t (k, τ)) ^ 2) =
      1 - Real.exp (-(2 * α * normSq3 k * t)) := by
  have hr : 0 < α * normSq3 k := mul_pos hα (normSq3_pos_of_ne_zero_ef hk)
  have hqnn : 0 ≤ normSq3 k := normSq3_nonneg_ef k
  have hEq : ∀ τ ∈ Set.Ioc (0 : ℝ) t,
      (causalExpFactor α t (k, τ)) ^ 2 =
        (2 * (α * normSq3 k)) * Real.exp (-(2 * (α * normSq3 k) * (t - τ))) := fun τ hτ => by
    unfold causalExpFactor
    simp only [hτ.2, ↓reduceIte, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * α * normSq3 k),
      ← Real.exp_nat_mul]
    rw [show 2 * α * normSq3 k = 2 * (α * normSq3 k) by ring]
    congr 1; congr 1; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hEq, ← intervalIntegral.integral_of_le ht]
  have hDeriv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => Real.exp (-(2 * (α * normSq3 k) * (t - x))))
        ((2 * (α * normSq3 k)) * Real.exp (-(2 * (α * normSq3 k) * (t - τ)))) τ := fun τ _ => by
    have h1 : HasDerivAt (fun x : ℝ => -(2 * (α * normSq3 k) * (t - x))) (2 * (α * normSq3 k)) τ := by
      have ha : HasDerivAt (fun x : ℝ => t - x) (0 - 1) τ :=
        (hasDerivAt_const τ t).sub (hasDerivAt_id τ)
      convert (ha.const_mul (2 * (α * normSq3 k))).neg using 1; ring
    convert h1.exp using 1; ring
  have hInt : IntervalIntegrable
      (fun τ : ℝ => (2 * (α * normSq3 k)) * Real.exp (-(2 * (α * normSq3 k) * (t - τ)))) volume 0 t :=
    (by fun_prop : Continuous fun τ : ℝ =>
      (2 * (α * normSq3 k)) * Real.exp (-(2 * (α * normSq3 k) * (t - τ)))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, sub_zero]
  have harg : -(2 * (α * normSq3 k) * t) = -(2 * α * normSq3 k * t) := by ring
  rw [harg]

lemma causalExp_memLp_of_L2 {α : ℝ} (hα : 0 < α) (t : ℝ)
    {g : Vec3 → ℝ} (hg : MemLp g 2 volume) :
    MemLp (fun p : Vec3 × ℝ => g p.1 * causalExpFactor α t p) 2 (volume.prod volume) := by
  have hMeas : AEStronglyMeasurable (fun p : Vec3 × ℝ => g p.1 * causalExpFactor α t p)
      (volume.prod volume) :=
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (causalExpFactor_measurable α t).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hMeas]
  have hgSq : Integrable (fun k : Vec3 => (g k) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hSqMeas : AEStronglyMeasurable (fun p : Vec3 × ℝ => (g p.1 * causalExpFactor α t p) ^ 2)
      (volume.prod volume) := hMeas.pow 2
  rw [integrable_prod_iff hSqMeas]
  have hAeNe : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  refine ⟨?_, ?_⟩
  · filter_upwards [hAeNe] with k hk
    have hT := (causalExp_time_integral_univ hα hk t t).1
    have hEq : (fun τ : ℝ => (g k * causalExpFactor α t (k, τ)) ^ 2) =
        fun τ => (g k) ^ 2 * (causalExpFactor α t (k, τ) * causalExpFactor α t (k, τ)) := by
      funext τ; ring
    rw [hEq]; exact hT.const_mul _
  · refine hgSq.congr ?_
    filter_upwards [hAeNe] with k hk
    have hT := (causalExp_time_integral_univ hα hk t t).2
    have hEq : (fun τ : ℝ => ‖(g k * causalExpFactor α t (k, τ)) ^ 2‖) =
        fun τ => (g k) ^ 2 * (causalExpFactor α t (k, τ) * causalExpFactor α t (k, τ)) := by
      funext τ; rw [Real.norm_of_nonneg (sq_nonneg _)]; ring
    rw [hEq, integral_const_mul, hT, sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]

private lemma causalExp_inner_of_L2 {α : ℝ} (hα : 0 < α) (t s : ℝ)
    {g₁ g₂ : Vec3 → ℝ} (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume) :
    inner ℝ ((causalExp_memLp_of_L2 hα t hg₁).toLp (fun p => g₁ p.1 * causalExpFactor α t p))
      ((causalExp_memLp_of_L2 hα s hg₂).toLp (fun p => g₂ p.1 * causalExpFactor α s p)) =
      ∫ k : Vec3, g₁ k * g₂ k * Real.exp (-(α * normSq3 k * |t - s|)) := by
  rw [L2.inner_def]
  have h1 := (causalExp_memLp_of_L2 hα t hg₁).coeFn_toLp
  have h2 := (causalExp_memLp_of_L2 hα s hg₂).coeFn_toLp
  have hAe : (fun p : Vec3 × ℝ =>
      inner ℝ ((causalExp_memLp_of_L2 hα t hg₁).toLp (fun p => g₁ p.1 * causalExpFactor α t p) p)
        ((causalExp_memLp_of_L2 hα s hg₂).toLp (fun p => g₂ p.1 * causalExpFactor α s p) p)) =ᵐ[volume.prod volume]
      fun p => (g₁ p.1 * causalExpFactor α t p) * (g₂ p.1 * causalExpFactor α s p) := by
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hAe]
  have hProdInt : Integrable (fun p : Vec3 × ℝ =>
      (g₁ p.1 * causalExpFactor α t p) * (g₂ p.1 * causalExpFactor α s p)) (volume.prod volume) :=
    (causalExp_memLp_of_L2 hα t hg₁).integrable_mul (causalExp_memLp_of_L2 hα s hg₂)
  rw [MeasureTheory.integral_prod _ hProdInt]
  have hAeNe : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  refine integral_congr_ae ?_
  filter_upwards [hAeNe] with k hk
  have hSlice : (fun τ : ℝ => (g₁ k * causalExpFactor α t (k, τ)) * (g₂ k * causalExpFactor α s (k, τ))) =
      fun τ => (g₁ k * g₂ k) * (causalExpFactor α t (k, τ) * causalExpFactor α s (k, τ)) := by
    funext τ; ring
  rw [hSlice, integral_const_mul, (causalExp_time_integral_univ hα hk t s).2]

/-- The restriction of an element of `BulkL2` to `τ ≤ 0` is in `L²`. It defines `initPartL2`. The restriction to `0 < τ` is
`fluxPartL2`. -/
lemma initPart_memLp (x : BulkL2) :
    MemLp (fun p : Vec3 × ℝ => if p.2 ≤ 0 then x p else 0) 2 (volume.prod volume) := by
  have hMeas : AEStronglyMeasurable (fun p : Vec3 × ℝ => if p.2 ≤ 0 then x p else 0)
      (volume.prod volume) := by
    have hEq : (fun p : Vec3 × ℝ => if p.2 ≤ 0 then x p else 0) =
        ({p : Vec3 × ℝ | p.2 ≤ 0}).indicator x := by
      funext p; simp [Set.indicator]
    rw [hEq]
    exact (Lp.memLp x).aestronglyMeasurable.indicator (measurableSet_le measurable_snd measurable_const)
  exact (Lp.memLp x).mono hMeas (ae_of_all _ fun p => by
    split_ifs <;> simp)

lemma fluxPart_memLp (x : BulkL2) :
    MemLp (fun p : Vec3 × ℝ => if 0 < p.2 then x p else 0) 2 (volume.prod volume) := by
  have hMeas : AEStronglyMeasurable (fun p : Vec3 × ℝ => if 0 < p.2 then x p else 0)
      (volume.prod volume) := by
    have hEq : (fun p : Vec3 × ℝ => if 0 < p.2 then x p else 0) =
        ({p : Vec3 × ℝ | 0 < p.2}).indicator x := by
      funext p; simp [Set.indicator]
    rw [hEq]
    exact (Lp.memLp x).aestronglyMeasurable.indicator (measurableSet_lt measurable_const measurable_snd)
  exact (Lp.memLp x).mono hMeas (ae_of_all _ fun p => by
    split_ifs <;> simp)

noncomputable def initPartL2 (x : BulkL2) : BulkL2 :=
  (initPart_memLp x).toLp (fun p : Vec3 × ℝ => if p.2 ≤ 0 then x p else 0)

noncomputable def fluxPartL2 (x : BulkL2) : BulkL2 :=
  (fluxPart_memLp x).toLp (fun p : Vec3 × ℝ => if 0 < p.2 then x p else 0)

lemma initPartL2_add_fluxPartL2 (x : BulkL2) :
    initPartL2 x + fluxPartL2 x = x := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (initPartL2 x) (fluxPartL2 x),
    (initPart_memLp x).coeFn_toLp, (fluxPart_memLp x).coeFn_toLp] with p h1 h2 h3
  dsimp only [initPartL2, fluxPartL2] at h1 ⊢
  rw [h1, Pi.add_apply, h2, h3]
  by_cases hp : p.2 ≤ 0
  · have hn : ¬ 0 < p.2 := not_lt.mpr hp; simp [hp, hn]
  · have hpos : 0 < p.2 := lt_of_not_ge hp; simp [hp, hpos]

lemma initPartL2_orth_fluxPartL2 (x y : BulkL2) :
    inner ℝ (initPartL2 x) (fluxPartL2 y) = 0 := by
  rw [L2.inner_def]
  have hAe : (fun p : Vec3 × ℝ => inner ℝ (initPartL2 x p) (fluxPartL2 y p)) =ᵐ[volume.prod volume]
      fun _ => (0 : ℝ) := by
    filter_upwards [(initPart_memLp x).coeFn_toLp, (fluxPart_memLp y).coeFn_toLp] with p h1 h2
    dsimp only [initPartL2, fluxPartL2]
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
    split_ifs with hle hlt
    · exfalso; linarith
    · ring
    · ring
    · ring
  rw [integral_congr_ae hAe, integral_zero]

/-- Each component `(P_k (ℱ w)(k))_a` of the projected Fourier transform is in `L²`. -/
lemma lerayFourier_memLp (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (a : Fin 3) :
    MemLp (fun k : Vec3 => lerayProjC k (fun b => fourierL2 (w b) k) a) 2 volume := by
  have hMeas : AEStronglyMeasurable (fun k : Vec3 => lerayProjC k (fun b => fourierL2 (w b) k) a) volume := by
    unfold lerayProjC
    have hns : Measurable (fun k : Vec3 => normSq3 k) := by
      unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
    have hSet : MeasurableSet {k : Vec3 | normSq3 k = 0} :=
      hns (measurableSet_singleton (0 : ℝ))
    have hEq : (fun k : Vec3 => if normSq3 k = 0 then (0 : ℂ) else
        fourierL2 (w a) k - (∑ b : Fin 3, (k b : ℂ) * fourierL2 (w b) k) / (normSq3 k : ℂ) * (k a : ℂ)) =
        ({k : Vec3 | normSq3 k = 0}ᶜ).indicator (fun k =>
          fourierL2 (w a) k - (∑ b : Fin 3, (k b : ℂ) * fourierL2 (w b) k) * ((normSq3 k : ℂ)⁻¹) * (k a : ℂ)) := by
      funext k; by_cases h : normSq3 k = 0 <;> simp [Set.indicator, h, div_eq_mul_inv]
    rw [hEq]
    refine AEStronglyMeasurable.indicator ?_ hSet.compl
    have hSum : AEStronglyMeasurable (fun k : Vec3 => ∑ b : Fin 3, (k b : ℂ) * fourierL2 (w b) k) volume :=
      Finset.aestronglyMeasurable_sum Finset.univ fun b _ =>
        (Complex.continuous_ofReal.comp (continuous_apply b)).aestronglyMeasurable.mul
          (Lp.memLp (fourierL2 (w b))).aestronglyMeasurable
    have hInv : AEStronglyMeasurable (fun k : Vec3 => (normSq3 k : ℂ)⁻¹) volume :=
      (measurable_inv.comp (Complex.continuous_ofReal.measurable.comp hns)).aestronglyMeasurable
    exact (Lp.memLp (fourierL2 (w a))).aestronglyMeasurable.sub
      ((hSum.mul hInv).mul
        (Complex.continuous_ofReal.comp (continuous_apply a)).aestronglyMeasurable)
  rw [memLp_two_iff_integrable_sq_norm hMeas]
  have hSumSq : Integrable (fun k : Vec3 => ∑ b : Fin 3, ‖fourierL2 (w b) k‖ ^ 2) volume :=
    integrable_finsetSum Finset.univ fun b _ =>
      (memLp_two_iff_integrable_sq_norm (Lp.memLp (fourierL2 (w b))).aestronglyMeasurable).mp (Lp.memLp _)
  refine hSumSq.mono' (hMeas.norm.pow 2) (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖lerayProjC k (fun b => fourierL2 (w b) k) a‖ ^ 2
      ≤ ∑ c : Fin 3, ‖lerayProjC k (fun b => fourierL2 (w b) k) c‖ ^ 2 :=
        Finset.single_le_sum (f := fun c : Fin 3 => ‖lerayProjC k (fun b => fourierL2 (w b) k) c‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    _ ≤ ∑ b : Fin 3, ‖fourierL2 (w b) k‖ ^ 2 := lerayProjC_norm_sq_le k _

lemma lerayFourier_re_memLp (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (a : Fin 3) :
    MemLp (fun k : Vec3 => (lerayProjC k (fun b => fourierL2 (w b) k) a).re) 2 volume :=
  (lerayFourier_memLp w a).mono
    (Complex.continuous_re.comp_aestronglyMeasurable (lerayFourier_memLp w a).aestronglyMeasurable)
    (ae_of_all _ fun _ => Complex.abs_re_le_norm _)

lemma lerayFourier_im_memLp (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (a : Fin 3) :
    MemLp (fun k : Vec3 => (lerayProjC k (fun b => fourierL2 (w b) k) a).im) 2 volume :=
  (lerayFourier_memLp w a).mono
    (Complex.continuous_im.comp_aestronglyMeasurable (lerayFourier_memLp w a).aestronglyMeasurable)
    (ae_of_all _ fun _ => Complex.abs_im_le_norm _)

lemma tempFourier_re_memLp (ψ : Lp ℝ 2 (volume : Measure Vec3)) :
    MemLp (fun k : Vec3 => (1 / Real.sqrt thermalHeatCapacity) * (fourierL2 ψ k).re) 2 volume :=
  ((Lp.memLp (fourierL2 ψ)).mono
    (Complex.continuous_re.comp_aestronglyMeasurable (Lp.memLp (fourierL2 ψ)).aestronglyMeasurable)
    (ae_of_all _ fun _ => Complex.abs_re_le_norm _)).const_mul _

lemma tempFourier_im_memLp (ψ : Lp ℝ 2 (volume : Measure Vec3)) :
    MemLp (fun k : Vec3 => (1 / Real.sqrt thermalHeatCapacity) * (fourierL2 ψ k).im) 2 volume :=
  ((Lp.memLp (fourierL2 ψ)).mono
    (Complex.continuous_im.comp_aestronglyMeasurable (Lp.memLp (fourierL2 ψ)).aestronglyMeasurable)
    (ae_of_all _ fun _ => Complex.abs_im_le_norm _)).const_mul _

/-- The velocity feature `velFeature8 ν hν t w : Fin 8 → BulkL2`. It uses only the slots `0..5`. -/
noncomputable def velFeature8 (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) : Fin 8 → BulkL2
  | ⟨0, _⟩ => (causalExp_memLp_of_L2 hν t (lerayFourier_re_memLp w 0)).toLp
      (fun p => (lerayProjC p.1 (fun b => fourierL2 (w b) p.1) 0).re * causalExpFactor ν t p)
  | ⟨1, _⟩ => (causalExp_memLp_of_L2 hν t (lerayFourier_im_memLp w 0)).toLp
      (fun p => (lerayProjC p.1 (fun b => fourierL2 (w b) p.1) 0).im * causalExpFactor ν t p)
  | ⟨2, _⟩ => (causalExp_memLp_of_L2 hν t (lerayFourier_re_memLp w 1)).toLp
      (fun p => (lerayProjC p.1 (fun b => fourierL2 (w b) p.1) 1).re * causalExpFactor ν t p)
  | ⟨3, _⟩ => (causalExp_memLp_of_L2 hν t (lerayFourier_im_memLp w 1)).toLp
      (fun p => (lerayProjC p.1 (fun b => fourierL2 (w b) p.1) 1).im * causalExpFactor ν t p)
  | ⟨4, _⟩ => (causalExp_memLp_of_L2 hν t (lerayFourier_re_memLp w 2)).toLp
      (fun p => (lerayProjC p.1 (fun b => fourierL2 (w b) p.1) 2).re * causalExpFactor ν t p)
  | ⟨5, _⟩ => (causalExp_memLp_of_L2 hν t (lerayFourier_im_memLp w 2)).toLp
      (fun p => (lerayProjC p.1 (fun b => fourierL2 (w b) p.1) 2).im * causalExpFactor ν t p)
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 0

/-- The temperature feature `tempFeature8 D hD t ψ : Fin 8 → BulkL2`. It uses only the slots `6, 7`. -/
noncomputable def tempFeature8 (D : ℝ) (hD : 0 < D) (t : ℝ)
    (ψ : Lp ℝ 2 (volume : Measure Vec3)) : Fin 8 → BulkL2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => (causalExp_memLp_of_L2 hD t (tempFourier_re_memLp ψ)).toLp
      (fun p => ((1 / Real.sqrt thermalHeatCapacity) * (fourierL2 ψ p.1).re) * causalExpFactor D t p)
  | ⟨7, _⟩ => (causalExp_memLp_of_L2 hD t (tempFourier_im_memLp ψ)).toLp
      (fun p => ((1 / Real.sqrt thermalHeatCapacity) * (fourierL2 ψ p.1).im) * causalExpFactor D t p)

/-- The initial part (`τ ≤ 0`) of `velFeature8`. The next three definitions are the flux-noise part (`0 < τ`) of `velFeature8` and
the two parts of `tempFeature8`. -/
noncomputable def velInitFeature8 (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) : Fin 8 → BulkL2 :=
  fun r => initPartL2 (velFeature8 ν hν t w r)

noncomputable def velFluxFeature8 (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) : Fin 8 → BulkL2 :=
  fun r => fluxPartL2 (velFeature8 ν hν t w r)

noncomputable def tempInitFeature8 (D : ℝ) (hD : 0 < D) (t : ℝ)
    (ψ : Lp ℝ 2 (volume : Measure Vec3)) : Fin 8 → BulkL2 :=
  fun r => initPartL2 (tempFeature8 D hD t ψ r)

noncomputable def tempFluxFeature8 (D : ℝ) (hD : 0 < D) (t : ℝ)
    (ψ : Lp ℝ 2 (volume : Measure Vec3)) : Fin 8 → BulkL2 :=
  fun r => fluxPartL2 (tempFeature8 D hD t ψ r)

lemma velFeature8_eq_init_add_flux (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) :
    velFeature8 ν hν t w = velInitFeature8 ν hν t w + velFluxFeature8 ν hν t w := by
  funext r
  exact (initPartL2_add_fluxPartL2 _).symm

lemma tempFeature8_eq_init_add_flux (D : ℝ) (hD : 0 < D) (t : ℝ)
    (ψ : Lp ℝ 2 (volume : Measure Vec3)) :
    tempFeature8 D hD t ψ = tempInitFeature8 D hD t ψ + tempFluxFeature8 D hD t ψ := by
  funext r
  exact (initPartL2_add_fluxPartL2 _).symm

lemma velFeature8_orth_tempFeature8 (ν D : ℝ) (hν : 0 < ν) (hD : 0 < D) (t s : ℝ)
    (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (ψ : Lp ℝ 2 (volume : Measure Vec3)) :
    (∑ r : Fin 8, inner ℝ (velFeature8 ν hν t w r) (tempFeature8 D hD s ψ r)) = 0 := by
  rw [Fin.sum_univ_eight]
  simp [velFeature8, tempFeature8]

private lemma initPartL2_zero : initPartL2 0 = 0 := by
  apply Lp.ext
  filter_upwards [(initPart_memLp 0).coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.prod volume)] with p h1 h0
  dsimp only [initPartL2]; rw [h1, h0]; simp

private lemma fluxPartL2_zero : fluxPartL2 0 = 0 := by
  apply Lp.ext
  filter_upwards [(fluxPart_memLp 0).coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.prod volume)] with p h1 h0
  dsimp only [fluxPartL2]; rw [h1, h0]; simp

/-- Covariance of the velocity at two times, for `w₁, w₂ ∈ (L²(ℝ³))³` and `t, s ∈ ℝ`. -/
lemma velFeature8_inner {ν : ℝ} (hν : 0 < ν) (t s : ℝ)
    (w₁ w₂ : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) :
    (∑ r : Fin 8, inner ℝ (velFeature8 ν hν t w₁ r) (velFeature8 ν hν s w₂ r)) =
      ∫ k : Vec3,
        (∑ a : Fin 3,
          (lerayProjC k (fun b => fourierL2 (w₁ b) k) a *
            starRingEnd ℂ (lerayProjC k (fun b => fourierL2 (w₂ b) k) a)).re) *
          Real.exp (-(ν * normSq3 k * |t - s|)) := by
  rw [Fin.sum_univ_eight]
  simp only [velFeature8, inner_zero_right, add_zero]
  rw [causalExp_inner_of_L2 hν t s (lerayFourier_re_memLp w₁ 0) (lerayFourier_re_memLp w₂ 0),
    causalExp_inner_of_L2 hν t s (lerayFourier_im_memLp w₁ 0) (lerayFourier_im_memLp w₂ 0),
    causalExp_inner_of_L2 hν t s (lerayFourier_re_memLp w₁ 1) (lerayFourier_re_memLp w₂ 1),
    causalExp_inner_of_L2 hν t s (lerayFourier_im_memLp w₁ 1) (lerayFourier_im_memLp w₂ 1),
    causalExp_inner_of_L2 hν t s (lerayFourier_re_memLp w₁ 2) (lerayFourier_re_memLp w₂ 2),
    causalExp_inner_of_L2 hν t s (lerayFourier_im_memLp w₁ 2) (lerayFourier_im_memLp w₂ 2)]
  have hInt : ∀ (a : Fin 3),
      Integrable (fun k : Vec3 =>
        (lerayProjC k (fun b => fourierL2 (w₁ b) k) a).re *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) a).re *
          Real.exp (-(ν * normSq3 k * |t - s|))) volume ∧
      Integrable (fun k : Vec3 =>
        (lerayProjC k (fun b => fourierL2 (w₁ b) k) a).im *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) a).im *
          Real.exp (-(ν * normSq3 k * |t - s|))) volume := fun a => by
    have hExpLe : ∀ k : Vec3, |Real.exp (-(ν * normSq3 k * |t - s|))| ≤ 1 := fun k => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hν.le (normSq3_nonneg_ef k)) (abs_nonneg _)))
    have hExpMeas : AEStronglyMeasurable (fun k : Vec3 => Real.exp (-(ν * normSq3 k * |t - s|))) volume := by
      have hc : Continuous fun k : Vec3 => Real.exp (-(ν * normSq3 k * |t - s|)) := by
        unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
      exact hc.aestronglyMeasurable
    constructor
    · exact ((lerayFourier_re_memLp w₁ a).integrable_mul (lerayFourier_re_memLp w₂ a)).norm.mono'
        (((lerayFourier_re_memLp w₁ a).aestronglyMeasurable.mul
          (lerayFourier_re_memLp w₂ a).aestronglyMeasurable).mul hExpMeas)
        (ae_of_all _ fun k => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hExpLe k))
    · exact ((lerayFourier_im_memLp w₁ a).integrable_mul (lerayFourier_im_memLp w₂ a)).norm.mono'
        (((lerayFourier_im_memLp w₁ a).aestronglyMeasurable.mul
          (lerayFourier_im_memLp w₂ a).aestronglyMeasurable).mul hExpMeas)
        (ae_of_all _ fun k => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hExpLe k))
  have hSumA : ∀ a : Fin 3,
      Integrable (fun k : Vec3 =>
        ((lerayProjC k (fun b => fourierL2 (w₁ b) k) a *
          starRingEnd ℂ (lerayProjC k (fun b => fourierL2 (w₂ b) k) a)).re) *
          Real.exp (-(ν * normSq3 k * |t - s|))) volume ∧
      (∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) a).re *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) a).re *
          Real.exp (-(ν * normSq3 k * |t - s|))) +
      (∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) a).im *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) a).im *
          Real.exp (-(ν * normSq3 k * |t - s|))) =
      ∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w₁ b) k) a *
          starRingEnd ℂ (lerayProjC k (fun b => fourierL2 (w₂ b) k) a)).re) *
          Real.exp (-(ν * normSq3 k * |t - s|)) := fun a => by
    have hEq : (fun k : Vec3 =>
        (lerayProjC k (fun b => fourierL2 (w₁ b) k) a).re *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) a).re *
          Real.exp (-(ν * normSq3 k * |t - s|)) +
        (lerayProjC k (fun b => fourierL2 (w₁ b) k) a).im *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) a).im *
          Real.exp (-(ν * normSq3 k * |t - s|))) =
        fun k => ((lerayProjC k (fun b => fourierL2 (w₁ b) k) a *
          starRingEnd ℂ (lerayProjC k (fun b => fourierL2 (w₂ b) k) a)).re) *
          Real.exp (-(ν * normSq3 k * |t - s|)) := by
      funext k; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    refine ⟨((hInt a).1.add (hInt a).2).congr (ae_of_all _ fun k => congrFun hEq k), ?_⟩
    rw [← integral_add (hInt a).1 (hInt a).2, hEq]
  have hGrouped :
      ((∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 0).re *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 0).re *
          Real.exp (-(ν * normSq3 k * |t - s|))) +
       (∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 0).im *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 0).im *
          Real.exp (-(ν * normSq3 k * |t - s|)))) +
      ((∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 1).re *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 1).re *
          Real.exp (-(ν * normSq3 k * |t - s|))) +
       (∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 1).im *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 1).im *
          Real.exp (-(ν * normSq3 k * |t - s|)))) +
      ((∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 2).re *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 2).re *
          Real.exp (-(ν * normSq3 k * |t - s|))) +
       (∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 2).im *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 2).im *
          Real.exp (-(ν * normSq3 k * |t - s|)))) =
      ∑ a : Fin 3, ∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w₁ b) k) a *
          starRingEnd ℂ (lerayProjC k (fun b => fourierL2 (w₂ b) k) a)).re) *
          Real.exp (-(ν * normSq3 k * |t - s|)) := by
    rw [Fin.sum_univ_three, (hSumA 0).2, (hSumA 1).2, (hSumA 2).2]
  have hAddAssoc :
      (∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 0).re *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 0).re *
          Real.exp (-(ν * normSq3 k * |t - s|))) +
      (∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 0).im *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 0).im *
          Real.exp (-(ν * normSq3 k * |t - s|))) +
      (∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 1).re *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 1).re *
          Real.exp (-(ν * normSq3 k * |t - s|))) +
      (∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 1).im *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 1).im *
          Real.exp (-(ν * normSq3 k * |t - s|))) +
      (∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 2).re *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 2).re *
          Real.exp (-(ν * normSq3 k * |t - s|))) +
      (∫ k : Vec3, (lerayProjC k (fun b => fourierL2 (w₁ b) k) 2).im *
          (lerayProjC k (fun b => fourierL2 (w₂ b) k) 2).im *
          Real.exp (-(ν * normSq3 k * |t - s|))) =
      ∑ a : Fin 3, ∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w₁ b) k) a *
          starRingEnd ℂ (lerayProjC k (fun b => fourierL2 (w₂ b) k) a)).re) *
          Real.exp (-(ν * normSq3 k * |t - s|)) := by linarith [hGrouped]
  rw [hAddAssoc, ← integral_finsetSum Finset.univ fun a _ => (hSumA a).1]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only; rw [Finset.sum_mul]

/-- Covariance of the temperature at two times, for `ψ₁, ψ₂ ∈ L²(ℝ³)` and `t, s ∈ ℝ`. -/
lemma tempFeature8_inner {D : ℝ} (hD : 0 < D) (t s : ℝ)
    (ψ₁ ψ₂ : Lp ℝ 2 (volume : Measure Vec3)) :
    (∑ r : Fin 8, inner ℝ (tempFeature8 D hD t ψ₁ r) (tempFeature8 D hD s ψ₂ r)) =
      (1 / thermalHeatCapacity) *
        ∫ k : Vec3,
          (fourierL2 ψ₁ k * starRingEnd ℂ (fourierL2 ψ₂ k)).re *
            Real.exp (-(D * normSq3 k * |t - s|)) := by
  have hc_pos : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  rw [Fin.sum_univ_eight]
  simp only [tempFeature8, inner_zero_right, zero_add]
  rw [causalExp_inner_of_L2 hD t s (tempFourier_re_memLp ψ₁) (tempFourier_re_memLp ψ₂),
    causalExp_inner_of_L2 hD t s (tempFourier_im_memLp ψ₁) (tempFourier_im_memLp ψ₂)]
  have hExpLe : ∀ k : Vec3, |Real.exp (-(D * normSq3 k * |t - s|))| ≤ 1 := fun k => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hD.le (normSq3_nonneg_ef k)) (abs_nonneg _)))
  have hExpMeas : AEStronglyMeasurable (fun k : Vec3 => Real.exp (-(D * normSq3 k * |t - s|))) volume := by
    have hc : Continuous fun k : Vec3 => Real.exp (-(D * normSq3 k * |t - s|)) := by
      unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
    exact hc.aestronglyMeasurable
  have hIntRe : Integrable (fun k : Vec3 =>
      (1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ₁ k).re) *
      (1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ₂ k).re) *
      Real.exp (-(D * normSq3 k * |t - s|))) volume :=
    ((tempFourier_re_memLp ψ₁).integrable_mul (tempFourier_re_memLp ψ₂)).norm.mono'
      (((tempFourier_re_memLp ψ₁).aestronglyMeasurable.mul
        (tempFourier_re_memLp ψ₂).aestronglyMeasurable).mul hExpMeas)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hExpLe k))
  have hIntIm : Integrable (fun k : Vec3 =>
      (1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ₁ k).im) *
      (1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ₂ k).im) *
      Real.exp (-(D * normSq3 k * |t - s|))) volume :=
    ((tempFourier_im_memLp ψ₁).integrable_mul (tempFourier_im_memLp ψ₂)).norm.mono'
      (((tempFourier_im_memLp ψ₁).aestronglyMeasurable.mul
        (tempFourier_im_memLp ψ₂).aestronglyMeasurable).mul hExpMeas)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hExpLe k))
  rw [← integral_add hIntRe hIntIm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have hsqC : (1 / Real.sqrt thermalHeatCapacity) * (1 / Real.sqrt thermalHeatCapacity) =
      1 / thermalHeatCapacity := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hc_pos.le]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  calc 1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ₁ k).re *
        (1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ₂ k).re) * Real.exp (-(D * normSq3 k * |t - s|)) +
        1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ₁ k).im *
        (1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ₂ k).im) * Real.exp (-(D * normSq3 k * |t - s|))
      = ((1 / Real.sqrt thermalHeatCapacity) * (1 / Real.sqrt thermalHeatCapacity)) *
        (((fourierL2 ψ₁ k).re * (fourierL2 ψ₂ k).re - (fourierL2 ψ₁ k).im * -(fourierL2 ψ₂ k).im) *
          Real.exp (-(D * normSq3 k * |t - s|))) := by ring
    _ = _ := by rw [hsqC]

/-- Squared norm of the noise part of the velocity for `t ≥ 0`:
`∫_{ℝ³} (∑_a ‖(P_k ℱw)_a‖²) (1 - e^{-2 ν |k|² t}) dk`. -/
lemma velFluxFeature8_norm_sq {ν : ℝ} (hν : 0 < ν) {t : ℝ} (ht : 0 ≤ t)
    (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) :
    (∑ r : Fin 8, ‖velFluxFeature8 ν hν t w r‖ ^ 2) =
      ∫ k : Vec3, (∑ a : Fin 3, ‖lerayProjC k (fun b => fourierL2 (w b) k) a‖ ^ 2) *
        (1 - Real.exp (-(2 * ν * normSq3 k * t))) := by
  have hFluxNorm : ∀ {g : Vec3 → ℝ} (hg : MemLp g 2 volume),
      ‖fluxPartL2 ((causalExp_memLp_of_L2 hν t hg).toLp (fun p => g p.1 * causalExpFactor ν t p))‖ ^ 2 =
        ∫ k : Vec3, (g k) ^ 2 * (1 - Real.exp (-(2 * ν * normSq3 k * t))) := by
    intro g hg
    set x := (causalExp_memLp_of_L2 hν t hg).toLp (fun p => g p.1 * causalExpFactor ν t p)
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hAe : (fun p : Vec3 × ℝ => inner ℝ (fluxPartL2 x p) (fluxPartL2 x p)) =ᵐ[volume.prod volume]
        fun p => if 0 < p.2 then (g p.1 * causalExpFactor ν t p) ^ 2 else 0 := by
      filter_upwards [(fluxPart_memLp x).coeFn_toLp, (causalExp_memLp_of_L2 hν t hg).coeFn_toLp] with p h1 h2
      dsimp only [fluxPartL2, x]
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      split_ifs <;> ring
    rw [integral_congr_ae hAe]
    have hProdInt : Integrable (fun p : Vec3 × ℝ =>
        if 0 < p.2 then (g p.1 * causalExpFactor ν t p) ^ 2 else 0) (volume.prod volume) := by
      have hSq := (memLp_two_iff_integrable_sq (Lp.memLp (fluxPartL2 x)).aestronglyMeasurable).mp (Lp.memLp _)
      refine hSq.congr ?_
      filter_upwards [(fluxPart_memLp x).coeFn_toLp, (causalExp_memLp_of_L2 hν t hg).coeFn_toLp] with p h1 h2
      dsimp only [fluxPartL2, x] at h1 ⊢
      rw [h1, h2]; split_ifs <;> ring
    rw [MeasureTheory.integral_prod _ hProdInt]
    have hAeNe : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
    refine integral_congr_ae ?_
    filter_upwards [hAeNe] with k hk
    have hInd : (fun τ : ℝ => if 0 < τ then (g k * causalExpFactor ν t (k, τ)) ^ 2 else 0) =
        (Set.Ioc (0 : ℝ) t).indicator (fun τ => (g k) ^ 2 * (causalExpFactor ν t (k, τ)) ^ 2) := by
      funext τ
      by_cases hτ : τ ∈ Set.Ioc (0 : ℝ) t
      · rw [Set.indicator_of_mem hτ, ite_eq_left hτ.1]; ring
      · rw [Set.indicator_of_notMem hτ]
        by_cases h0 : 0 < τ
        · have hnt : ¬ τ ≤ t := fun h => hτ ⟨h0, h⟩
          rw [ite_eq_left h0]; unfold causalExpFactor; simp [hnt]
        · rw [ite_eq_right h0]
    rw [hInd, integral_indicator measurableSet_Ioc, integral_const_mul,
      causalExp_time_integral_Ioc hν hk ht]
  rw [Fin.sum_univ_eight]
  simp only [velFluxFeature8, velFeature8, fluxPartL2_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  rw [hFluxNorm (lerayFourier_re_memLp w 0), hFluxNorm (lerayFourier_im_memLp w 0),
    hFluxNorm (lerayFourier_re_memLp w 1), hFluxNorm (lerayFourier_im_memLp w 1),
    hFluxNorm (lerayFourier_re_memLp w 2), hFluxNorm (lerayFourier_im_memLp w 2)]
  have hInt : ∀ a : Fin 3,
      Integrable (fun k : Vec3 => ((lerayProjC k (fun b => fourierL2 (w b) k) a).re) ^ 2 *
        (1 - Real.exp (-(2 * ν * normSq3 k * t)))) volume ∧
      Integrable (fun k : Vec3 => ((lerayProjC k (fun b => fourierL2 (w b) k) a).im) ^ 2 *
        (1 - Real.exp (-(2 * ν * normSq3 k * t)))) volume := fun a => by
    have hFacBd : ∀ k : Vec3, |1 - Real.exp (-(2 * ν * normSq3 k * t))| ≤ 1 := fun k => by
      have h1 : Real.exp (-(2 * ν * normSq3 k * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) (normSq3_nonneg_ef k)) ht))
      rw [abs_of_nonneg (by linarith)]; linarith [Real.exp_pos (-(2 * ν * normSq3 k * t))]
    have hFacMeas : AEStronglyMeasurable (fun k : Vec3 => 1 - Real.exp (-(2 * ν * normSq3 k * t))) volume := by
      have hc : Continuous fun k : Vec3 => 1 - Real.exp (-(2 * ν * normSq3 k * t)) := by
        unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
      exact hc.aestronglyMeasurable
    constructor
    · exact ((memLp_two_iff_integrable_sq (lerayFourier_re_memLp w a).aestronglyMeasurable).mp
        (lerayFourier_re_memLp w a)).mono' (((lerayFourier_re_memLp w a).aestronglyMeasurable.pow 2).mul hFacMeas)
        (ae_of_all _ fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_right (sq_nonneg _) (hFacBd k))
    · exact ((memLp_two_iff_integrable_sq (lerayFourier_im_memLp w a).aestronglyMeasurable).mp
        (lerayFourier_im_memLp w a)).mono' (((lerayFourier_im_memLp w a).aestronglyMeasurable.pow 2).mul hFacMeas)
        (ae_of_all _ fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_right (sq_nonneg _) (hFacBd k))
  have hSumA : ∀ a : Fin 3,
      Integrable (fun k : Vec3 =>
        ‖lerayProjC k (fun b => fourierL2 (w b) k) a‖ ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) volume ∧
      (∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) a).re) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) +
      (∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) a).im) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) =
      ∫ k : Vec3, ‖lerayProjC k (fun b => fourierL2 (w b) k) a‖ ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t))) := fun a => by
    have hEq : (fun k : Vec3 =>
        ((lerayProjC k (fun b => fourierL2 (w b) k) a).re) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t))) +
        ((lerayProjC k (fun b => fourierL2 (w b) k) a).im) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) =
        fun k => ‖lerayProjC k (fun b => fourierL2 (w b) k) a‖ ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t))) := by
      funext k; simp only [Complex.sq_norm, Complex.normSq_apply]; ring
    refine ⟨((hInt a).1.add (hInt a).2).congr (ae_of_all _ fun k => congrFun hEq k), ?_⟩
    rw [← integral_add (hInt a).1 (hInt a).2, hEq]
  have hGrouped :
      ((∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 0).re) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) +
       (∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 0).im) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t))))) +
      ((∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 1).re) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) +
       (∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 1).im) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t))))) +
      ((∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 2).re) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) +
       (∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 2).im) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t))))) =
      ∑ a : Fin 3, ∫ k : Vec3, ‖lerayProjC k (fun b => fourierL2 (w b) k) a‖ ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t))) := by
    rw [Fin.sum_univ_three, (hSumA 0).2, (hSumA 1).2, (hSumA 2).2]
  have hAddAssoc :
      (∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 0).re) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) +
      (∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 0).im) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) +
      (∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 1).re) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) +
      (∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 1).im) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) +
      (∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 2).re) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) +
      (∫ k : Vec3, ((lerayProjC k (fun b => fourierL2 (w b) k) 2).im) ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t)))) =
      ∑ a : Fin 3, ∫ k : Vec3, ‖lerayProjC k (fun b => fourierL2 (w b) k) a‖ ^ 2 *
          (1 - Real.exp (-(2 * ν * normSq3 k * t))) := by linarith [hGrouped]
  rw [hAddAssoc, ← integral_finsetSum Finset.univ fun a _ => (hSumA a).1]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only; rw [Finset.sum_mul]

/-- Squared norm of the noise part of the temperature for `t ≥ 0`:
`(1 / c) ∫_{ℝ³} ‖ℱ ψ(k)‖² (1 - e^{-2 D |k|² t}) dk`. -/
lemma tempFluxFeature8_norm_sq {D : ℝ} (hD : 0 < D) {t : ℝ} (ht : 0 ≤ t)
    (ψ : Lp ℝ 2 (volume : Measure Vec3)) :
    (∑ r : Fin 8, ‖tempFluxFeature8 D hD t ψ r‖ ^ 2) =
      (1 / thermalHeatCapacity) *
        ∫ k : Vec3, ‖fourierL2 ψ k‖ ^ 2 * (1 - Real.exp (-(2 * D * normSq3 k * t))) := by
  have hc_pos : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  have hFluxNorm : ∀ {g : Vec3 → ℝ} (hg : MemLp g 2 volume),
      ‖fluxPartL2 ((causalExp_memLp_of_L2 hD t hg).toLp (fun p => g p.1 * causalExpFactor D t p))‖ ^ 2 =
        ∫ k : Vec3, (g k) ^ 2 * (1 - Real.exp (-(2 * D * normSq3 k * t))) := by
    intro g hg
    set x := (causalExp_memLp_of_L2 hD t hg).toLp (fun p => g p.1 * causalExpFactor D t p)
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hAe : (fun p : Vec3 × ℝ => inner ℝ (fluxPartL2 x p) (fluxPartL2 x p)) =ᵐ[volume.prod volume]
        fun p => if 0 < p.2 then (g p.1 * causalExpFactor D t p) ^ 2 else 0 := by
      filter_upwards [(fluxPart_memLp x).coeFn_toLp, (causalExp_memLp_of_L2 hD t hg).coeFn_toLp] with p h1 h2
      dsimp only [fluxPartL2, x]
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      split_ifs <;> ring
    rw [integral_congr_ae hAe]
    have hProdInt : Integrable (fun p : Vec3 × ℝ =>
        if 0 < p.2 then (g p.1 * causalExpFactor D t p) ^ 2 else 0) (volume.prod volume) := by
      have hSq := (memLp_two_iff_integrable_sq (Lp.memLp (fluxPartL2 x)).aestronglyMeasurable).mp (Lp.memLp _)
      refine hSq.congr ?_
      filter_upwards [(fluxPart_memLp x).coeFn_toLp, (causalExp_memLp_of_L2 hD t hg).coeFn_toLp] with p h1 h2
      dsimp only [fluxPartL2, x] at h1 ⊢
      rw [h1, h2]; split_ifs <;> ring
    rw [MeasureTheory.integral_prod _ hProdInt]
    have hAeNe : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
    refine integral_congr_ae ?_
    filter_upwards [hAeNe] with k hk
    have hInd : (fun τ : ℝ => if 0 < τ then (g k * causalExpFactor D t (k, τ)) ^ 2 else 0) =
        (Set.Ioc (0 : ℝ) t).indicator (fun τ => (g k) ^ 2 * (causalExpFactor D t (k, τ)) ^ 2) := by
      funext τ
      by_cases hτ : τ ∈ Set.Ioc (0 : ℝ) t
      · rw [Set.indicator_of_mem hτ, ite_eq_left hτ.1]; ring
      · rw [Set.indicator_of_notMem hτ]
        by_cases h0 : 0 < τ
        · have hnt : ¬ τ ≤ t := fun h => hτ ⟨h0, h⟩
          rw [ite_eq_left h0]; unfold causalExpFactor; simp [hnt]
        · rw [ite_eq_right h0]
    rw [hInd, integral_indicator measurableSet_Ioc, integral_const_mul,
      causalExp_time_integral_Ioc hD hk ht]
  rw [Fin.sum_univ_eight]
  simp only [tempFluxFeature8, tempFeature8, fluxPartL2_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  rw [hFluxNorm (tempFourier_re_memLp ψ), hFluxNorm (tempFourier_im_memLp ψ)]
  have hFacBd : ∀ k : Vec3, |1 - Real.exp (-(2 * D * normSq3 k * t))| ≤ 1 := fun k => by
    have h1 : Real.exp (-(2 * D * normSq3 k * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) (normSq3_nonneg_ef k)) ht))
    rw [abs_of_nonneg (by linarith)]; linarith [Real.exp_pos (-(2 * D * normSq3 k * t))]
  have hFacMeas : AEStronglyMeasurable (fun k : Vec3 => 1 - Real.exp (-(2 * D * normSq3 k * t))) volume := by
    have hc : Continuous fun k : Vec3 => 1 - Real.exp (-(2 * D * normSq3 k * t)) := by
      unfold normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
    exact hc.aestronglyMeasurable
  have hIntRe : Integrable (fun k : Vec3 =>
      (1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ k).re) ^ 2 *
        (1 - Real.exp (-(2 * D * normSq3 k * t)))) volume :=
    ((memLp_two_iff_integrable_sq (tempFourier_re_memLp ψ).aestronglyMeasurable).mp
      (tempFourier_re_memLp ψ)).mono' (((tempFourier_re_memLp ψ).aestronglyMeasurable.pow 2).mul hFacMeas)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (hFacBd k))
  have hIntIm : Integrable (fun k : Vec3 =>
      (1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ k).im) ^ 2 *
        (1 - Real.exp (-(2 * D * normSq3 k * t)))) volume :=
    ((memLp_two_iff_integrable_sq (tempFourier_im_memLp ψ).aestronglyMeasurable).mp
      (tempFourier_im_memLp ψ)).mono' (((tempFourier_im_memLp ψ).aestronglyMeasurable.pow 2).mul hFacMeas)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (hFacBd k))
  rw [← integral_add hIntRe hIntIm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  have hsqC : (1 / Real.sqrt thermalHeatCapacity) ^ 2 = 1 / thermalHeatCapacity := by
    rw [div_pow, one_pow, Real.sq_sqrt hc_pos.le]
  rw [Complex.sq_norm, Complex.normSq_apply]
  calc (1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ k).re) ^ 2 *
          (1 - Real.exp (-(2 * D * normSq3 k * t))) +
        (1 / Real.sqrt thermalHeatCapacity * (fourierL2 ψ k).im) ^ 2 *
          (1 - Real.exp (-(2 * D * normSq3 k * t)))
      = (1 / Real.sqrt thermalHeatCapacity) ^ 2 *
        (((fourierL2 ψ k).re * (fourierL2 ψ k).re + (fourierL2 ψ k).im * (fourierL2 ψ k).im) *
          (1 - Real.exp (-(2 * D * normSq3 k * t)))) := by ring
    _ = _ := by rw [hsqC]

/-- The velocity `U` of the stationary equilibrium field on `(ℕ → ℝ, stdGaussianSeqMeasure)`. The next definitions are the
temperature `Θ` and the parts `U_init`, `N_U`, `Θ_init`, `N_Θ`. -/
noncomputable def eqFluidVel (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) : (ℕ → ℝ) → ℝ :=
  eqFluidNoise (velFeature8 ν hν t w)

noncomputable def eqFluidTemp (D : ℝ) (hD : 0 < D) (t : ℝ)
    (ψ : Lp ℝ 2 (volume : Measure Vec3)) : (ℕ → ℝ) → ℝ :=
  eqFluidNoise (tempFeature8 D hD t ψ)

noncomputable def eqFluidVelInit (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) : (ℕ → ℝ) → ℝ :=
  eqFluidNoise (velInitFeature8 ν hν t w)

noncomputable def eqFluidVelFlux (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) : (ℕ → ℝ) → ℝ :=
  eqFluidNoise (velFluxFeature8 ν hν t w)

noncomputable def eqFluidTempInit (D : ℝ) (hD : 0 < D) (t : ℝ)
    (ψ : Lp ℝ 2 (volume : Measure Vec3)) : (ℕ → ℝ) → ℝ :=
  eqFluidNoise (tempInitFeature8 D hD t ψ)

noncomputable def eqFluidTempFlux (D : ℝ) (hD : 0 < D) (t : ℝ)
    (ψ : Lp ℝ 2 (volume : Measure Vec3)) : (ℕ → ℝ) → ℝ :=
  eqFluidNoise (tempFluxFeature8 D hD t ψ)

/-! ### The ground Hermite mode `ψ₀(x) = π^{-3/4} exp(-|x|² / 2)` -/

/-- The ground Hermite function `ψ₀(x) = π^{-3/4} exp(-|x|² / 2)` on `ℝ³`. Its `L²` norm is one. -/
noncomputable def groundHermite3D (x : Vec3) : ℝ :=
  Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-(normSq3 x / 2))

lemma groundHermite3D_integrable : Integrable groundHermite3D volume := by
  have h1D : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hEq : groundHermite3D = fun x =>
      Real.pi ^ (-(3 : ℝ) / 4) * ∏ i : Fin 3, Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2) := by
    funext x; unfold groundHermite3D
    rw [normSq3_eq_sum_ef, Fin.sum_univ_three, Fin.prod_univ_three,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  rw [hEq]
  exact (Integrable.fintype_prod fun _ => h1D).const_mul _

lemma groundHermite3D_memLp : MemLp groundHermite3D 2 volume := by
  have hCont : Continuous groundHermite3D := by
    unfold groundHermite3D normSq3 dot3; simp only [Fin.sum_univ_three]; fun_prop
  rw [memLp_two_iff_integrable_sq hCont.aestronglyMeasurable]
  have h1D : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) volume := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq zero_lt_one
  have hEq : (fun x : Vec3 => (groundHermite3D x) ^ 2) = fun x =>
      Real.pi ^ (-(3 : ℝ) / 2) * ∏ i : Fin 3, Real.exp (-(x i) ^ 2) := by
    funext x; unfold groundHermite3D
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.exp_nat_mul, normSq3_eq_sum_ef, Fin.sum_univ_three, Fin.prod_univ_three,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    · congr 1; norm_num
    · congr 1; ring
  rw [hEq]
  exact (Integrable.fintype_prod fun _ => h1D).const_mul _

noncomputable def groundHermite3DL2 : Lp ℝ 2 (volume : Measure Vec3) :=
  groundHermite3D_memLp.toLp groundHermite3D

lemma groundHermite3DL2_norm_eq_one : ‖groundHermite3DL2‖ = 1 := by
  have hSq : ‖groundHermite3DL2‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hAe : (fun x : Vec3 => inner ℝ (groundHermite3DL2 x) (groundHermite3DL2 x)) =ᵐ[volume]
        fun x => Real.pi ^ (-(3 : ℝ) / 2) * ∏ i : Fin 3, Real.exp (-(x i) ^ 2) := by
      filter_upwards [groundHermite3D_memLp.coeFn_toLp] with x hx
      dsimp only [groundHermite3DL2]
      rw [hx, RCLike.inner_apply, conj_trivial]
      unfold groundHermite3D
      rw [← mul_assoc, mul_assoc (Real.pi ^ _), mul_comm (Real.exp _), ← mul_assoc,
        ← Real.rpow_add Real.pi_pos, mul_assoc, ← Real.exp_add, normSq3_eq_sum_ef,
        Fin.sum_univ_three, Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add]
      congr 1
      · congr 1; norm_num
      · congr 1; ring
    rw [integral_congr_ae hAe, integral_const_mul]
    have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
    rw [hVol, MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin 3) (u : ℝ) =>
      Real.exp (-u ^ 2))]
    have h1D : (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi := by
      simpa [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
    simp only [h1D, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_add Real.pi_pos]
    norm_num
  nlinarith [norm_nonneg groundHermite3DL2]

lemma fourierL2_groundHermite3DL2 :
    (fourierL2 groundHermite3DL2 : Vec3 → ℂ) =ᵐ[volume]
      fun k : Vec3 => ((Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-(normSq3 k / 2)) : ℝ) : ℂ) := by
  filter_upwards [fourierL2_eq_of_L1_L2 groundHermite3D_integrable groundHermite3D_memLp] with k hk
  dsimp only [groundHermite3DL2]
  rw [hk]
  -- Compute fourierTransform3D groundHermite3D k via 1D Gaussian cosine/sine integral
  have hFT : fourierTransform3D groundHermite3D k =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) * Real.pi ^ (-(3 : ℝ) / 4) *
        Real.exp (-(normSq3 k / 2)) : ℝ) : ℂ) := by
    unfold fourierTransform3D groundHermite3D
    have hFac : (fun x : Vec3 =>
        Complex.exp (-(Complex.I * (dot3 k x : ℂ))) *
          ((Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-(normSq3 x / 2)) : ℝ) : ℂ)) =
        fun x => ((Real.pi ^ (-(3 : ℝ) / 4) : ℝ) : ℂ) *
          ∏ i : Fin 3, ((Real.exp (-((1 / 2 : ℝ) * (x i) ^ 2)) : ℂ) *
            Complex.exp (-(Complex.I * ((x i * k i : ℝ) : ℂ)))) := by
      funext x
      rw [Finset.prod_mul_distrib, normSq3_eq_sum_ef, dot3,
        Fin.sum_univ_three, Fin.sum_univ_three, Fin.prod_univ_three, Fin.prod_univ_three,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]
      have h1 : -((1 / 2 : ℝ) * x 0 ^ 2) + -((1 / 2 : ℝ) * x 1 ^ 2) + -((1 / 2 : ℝ) * x 2 ^ 2) =
          -((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 2) := by ring
      have h2 : -(Complex.I * ((x 0 * k 0 : ℝ) : ℂ)) + -(Complex.I * ((x 1 * k 1 : ℝ) : ℂ)) +
          -(Complex.I * ((x 2 * k 2 : ℝ) : ℂ)) =
          -(Complex.I * ((k 0 * x 0 + k 1 * x 1 + k 2 * x 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [h1, h2]; push_cast; ring
    rw [hFac, integral_const_mul]
    have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
    rw [hVol, MeasureTheory.integral_fintype_prod_eq_prod (f := fun (i : Fin 3) (u : ℝ) =>
      (Real.exp (-((1 / 2 : ℝ) * u ^ 2)) : ℂ) * Complex.exp (-(Complex.I * ((u * k i : ℝ) : ℂ))))]
    have h1D : ∀ u : ℝ,
        (∫ x : ℝ, (Real.exp (-((1 / 2 : ℝ) * x ^ 2)) : ℂ) *
          Complex.exp (-(Complex.I * ((x * u : ℝ) : ℂ)))) =
        ((Real.sqrt (2 * Real.pi) * Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) := by
      intro u
      have hInt : Integrable (fun x : ℝ => (Real.exp (-((1 / 2 : ℝ) * x ^ 2)) : ℂ) *
          Complex.exp (-(Complex.I * ((x * u : ℝ) : ℂ)))) volume :=
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mono' (by fun_prop)
          (ae_of_all _ fun x => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
              show -(Complex.I * ((x * u : ℝ) : ℂ)) = ((-(x * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact le_of_eq (by congr 1; ring))
      apply Complex.ext
      · rw [Complex.ofReal_re, ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hInt]
        have hre : (fun x : ℝ => Complex.reCLM ((Real.exp (-((1 / 2 : ℝ) * x ^ 2)) : ℂ) *
            Complex.exp (-(Complex.I * ((x * u : ℝ) : ℂ))))) =
            fun x => Real.exp (-((1 / 2 : ℝ) * x ^ 2)) * Real.cos (x * u) := by
          funext x
          rw [Complex.reCLM_apply,
            show -(Complex.I * ((x * u : ℝ) : ℂ)) = ((-(x * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
          ring
        rw [hre, integral_exp_neg_sq_mul_cos (by norm_num : (0 : ℝ) < 1 / 2) u]
        have h1 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
        have h2 : -(u ^ 2) / (4 * (1 / 2 : ℝ)) = -(u ^ 2 / 2) := by ring
        rw [h1, h2]
      · rw [Complex.ofReal_im, ← Complex.imCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hInt]
        have him : (fun x : ℝ => Complex.imCLM ((Real.exp (-((1 / 2 : ℝ) * x ^ 2)) : ℂ) *
            Complex.exp (-(Complex.I * ((x * u : ℝ) : ℂ))))) =
            fun x => -(Real.exp (-((1 / 2 : ℝ) * x ^ 2)) * Real.sin (x * u)) := by
          funext x
          rw [Complex.imCLM_apply,
            show -(Complex.I * ((x * u : ℝ) : ℂ)) = ((-(x * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
          ring
        rw [him, integral_neg]
        have hOdd : (∫ x : ℝ, Real.exp (-((1 / 2 : ℝ) * x ^ 2)) * Real.sin (x * u)) = 0 := by
          have hneg := integral_neg_eq_self (fun x : ℝ => Real.exp (-((1 / 2 : ℝ) * x ^ 2)) * Real.sin (x * u)) volume
          have heq : (fun x : ℝ => Real.exp (-((1 / 2 : ℝ) * (-x) ^ 2)) * Real.sin ((-x) * u)) =
              fun x => -(Real.exp (-((1 / 2 : ℝ) * x ^ 2)) * Real.sin (x * u)) := by
            funext x; rw [neg_sq, neg_mul, Real.sin_neg]; ring
          rw [heq, integral_neg] at hneg; linarith
        rw [hOdd, neg_zero]
    simp_rw [h1D]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_mul]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add, normSq3_eq_sum_ef, Fin.sum_univ_three,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    have h32 : ((1 : ℝ) / 2) * (3 : ℕ) = (3 : ℝ) / 2 := by norm_num
    have hexp : -(k 0 ^ 2 / 2) + -(k 1 ^ 2 / 2) + -(k 2 ^ 2 / 2) =
        -((k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) / 2) := by ring
    rw [h32, hexp]; ring
  rw [hFT, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add (by positivity)]
  norm_num

end EqFluidField

/-! ### The equilibrium field of Section 6 (`equilibrium_fluid_field_realization_exists_proof`) -/

open scoped BigOperators ENNReal NNReal in
open MeasureTheory ProbabilityTheory Filter Topology Set EqFluidField in

/-- Section 6, the stationary Gaussian solution `(U, Θ)` of (6.3)-(6.4) for the fluid in equilibrium, for `D > 0` and `ν > 0`,
on the product space `(ℕ → ℝ, N(0, 1)^ℕ)`. It is defined for all times `t ∈ ℝ` and all tests `w ∈ L²(ℝ³)³`, `ψ ∈ L²(ℝ³)`.
1. `ℱ` is a linear isometry on `L²(ℝ³)`. On `L¹ ∩ L²` it is `(2π)^{-3/2}` times `fourierTransform3D`.
2. Every finite linear combination of values of `U` and `Θ` is centered Gaussian.
3. `U` has the covariance `∫ Re ((P_k ℱw₁) · conj (P_k ℱw₂)) e^{-ν |k|² |t - s|} dk`. Its variance is `∑_a ‖w_a‖²` for a test
   without divergence, and `U_t(w) = 0` almost surely for a gradient `w`.
4. `Θ` has the covariance `(1/c) ∫ Re (ℱψ₁ conj ℱψ₂) e^{-D |k|² |t - s|} dk` and the variance `(1/c) ‖ψ‖²`, which is `2/5` for
   `‖ψ‖ = 1`. On `L¹ ∩ L²` the covariance is `eqCrossCovFourier`. For some `ψ₀` of norm one it is `eqGroundTempCov`.
5. `U` and `Θ` are uncorrelated. Almost surely `U_t = U_init(t) + N_U(t)` and `Θ_t = Θ_init(t) + N_Θ(t)`, and the four
   parts are independent on all finite lists of tests and times. For `t ≥ 0` the variances of `N_U(t)` and `N_Θ(t)` have the
   factors `1 - e^{-2ν|k|²t}` and `1 - e^{-2D|k|²t}`.
6. The last part is algebra in `k`: the flux covariances of Theorem 6.1, contracted with `k`, give `2ν |k|² |P_k z|²` and
   `(4D/5) |k|² |ζ|²`.

The convergence of the kinetic field to the solution for a moving background is `fluctuation_convergence` in
`Paper/FluctuationTheorem.lean`. That the kinetic field is the limit of the hard-sphere gas is `volume_limit` in
`Paper/VolumeTheorem.lean`, which takes the published results of `Defs/HardSphereInputs.lean` and
`Defs/ExpansionInputs.lean` as hypotheses. -/
theorem equilibrium_fluid_field_realization_exists_proof
    {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
    let P_leray : Vec3 → (Fin 3 → ℂ) → Fin 3 → ℂ := fun k z a =>
      if normSq3 k = 0 then 0
      else z a - ((∑ b : Fin 3, (k b : ℂ) * z b) / (normSq3 k : ℂ)) * (k a : ℂ)
    ∃ (ℱ : Lp ℝ 2 (volume : Measure Vec3) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure Vec3))
      (U U_init N_U : ℝ → (Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) → (ℕ → ℝ) → ℝ)
      (Θ Θ_init N_Θ : ℝ → Lp ℝ 2 (volume : Measure Vec3) → (ℕ → ℝ) → ℝ),
      -- (1) The isometry ℱ agrees with (2π)^{-3/2} fourierTransform3D on L¹ ∩ L²
      (∀ (φ : Vec3 → ℝ), Integrable φ volume → ∀ (hφ2 : MemLp φ 2 volume),
        (ℱ (hφ2.toLp φ) : Vec3 → ℂ) =ᵐ[volume]
          fun k : Vec3 => (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D φ k) ∧
      -- (2) Finite linear combinations of velocity and temperature are centered Gaussian
      (∀ (m₁ m₂ : ℕ) (t₁ : Fin m₁ → ℝ) (ws : Fin m₁ → Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (c₁ : Fin m₁ → ℝ)
         (t₂ : Fin m₂ → ℝ) (ψs : Fin m₂ → Lp ℝ 2 (volume : Measure Vec3)) (c₂ : Fin m₂ → ℝ),
        ∃ v : NNReal,
          ProbabilityTheory.HasLaw
            (fun ω => (∑ i : Fin m₁, c₁ i * U (t₁ i) (ws i) ω) +
                      (∑ j : Fin m₂, c₂ j * Θ (t₂ j) (ψs j) ω))
            (ProbabilityTheory.gaussianReal 0 v) μ) ∧
      -- (3) Velocity U: mean, covariance, variance for tests without divergence, gradient tests
      (∀ (t s : ℝ) (w₁ w₂ : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)),
        Integrable (U t w₁) μ ∧
        (∫ ω, U t w₁ ω ∂μ) = 0 ∧
        Integrable (fun ω => U t w₁ ω * U s w₂ ω) μ ∧
        (∫ ω, U t w₁ ω * U s w₂ ω ∂μ) =
          ∫ k : Vec3,
            (∑ a : Fin 3,
              (P_leray k (fun b => ℱ (w₁ b) k) a *
                starRingEnd ℂ (P_leray k (fun b => ℱ (w₂ b) k) a)).re) *
              Real.exp (-(ν * normSq3 k * |t - s|))) ∧
      (∀ (t : ℝ) (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)),
        (∀ᵐ k : Vec3 ∂volume, (∑ a : Fin 3, (k a : ℂ) * ℱ (w a) k) = 0) →
        (∫ ω, (U t w ω) ^ 2 ∂μ) = ∑ a : Fin 3, ‖w a‖ ^ 2) ∧
      (∀ (t : ℝ) (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (ζ : Vec3 → ℂ),
        (∀ᵐ k : Vec3 ∂volume, ∀ a : Fin 3, ℱ (w a) k = (k a : ℂ) * ζ k) →
        (∫ ω, (U t w ω) ^ 2 ∂μ) = 0 ∧ (∀ᵐ ω ∂μ, U t w ω = 0)) ∧
      -- (4) Temperature Θ: mean, covariance, variance, agreement with eqCrossCovFourier on L¹ ∩ L², ground mode
      (∀ (t s : ℝ) (ψ₁ ψ₂ : Lp ℝ 2 (volume : Measure Vec3)),
        Integrable (Θ t ψ₁) μ ∧
        (∫ ω, Θ t ψ₁ ω ∂μ) = 0 ∧
        Integrable (fun ω => Θ t ψ₁ ω * Θ s ψ₂ ω) μ ∧
        (∫ ω, Θ t ψ₁ ω * Θ s ψ₂ ω ∂μ) =
          (1 / thermalHeatCapacity) *
            ∫ k : Vec3, (ℱ ψ₁ k * starRingEnd ℂ (ℱ ψ₂ k)).re *
              Real.exp (-(D * normSq3 k * |t - s|))) ∧
      (∀ (t : ℝ) (ψ : Lp ℝ 2 (volume : Measure Vec3)),
        (∫ ω, (Θ t ψ ω) ^ 2 ∂μ) = (1 / thermalHeatCapacity) * ‖ψ‖ ^ 2 ∧
        (‖ψ‖ = 1 → (∫ ω, (Θ t ψ ω) ^ 2 ∂μ) = 2 / 5)) ∧
      (∀ (t s : ℝ) (φ₁ φ₂ : Vec3 → ℝ),
         Integrable φ₁ volume → ∀ (h2₁ : MemLp φ₁ 2 volume),
         Integrable φ₂ volume → ∀ (h2₂ : MemLp φ₂ 2 volume),
        (∫ ω, Θ t (h2₁.toLp φ₁) ω * Θ s (h2₂.toLp φ₂) ω ∂μ) =
          eqCrossCovFourier D
            (fun k => (fourierTransform3D φ₁ k * starRingEnd ℂ (fourierTransform3D φ₂ k)).re) t s) ∧
      (∃ ψ₀ : Lp ℝ 2 (volume : Measure Vec3), ‖ψ₀‖ = 1 ∧
        ∀ t s : ℝ, (∫ ω, Θ t ψ₀ ω * Θ s ψ₀ ω ∂μ) = eqGroundTempCov D t s) ∧
      -- (5) U and Θ are uncorrelated; initial and noise parts, their independence and variances; the flux covariances
      (∀ (t s : ℝ) (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (ψ : Lp ℝ 2 (volume : Measure Vec3)),
        (∫ ω, U t w ω * Θ s ψ ω ∂μ) = 0) ∧
      (∀ (t : ℝ) (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (ψ : Lp ℝ 2 (volume : Measure Vec3)),
        (∀ᵐ ω ∂μ, U t w ω = U_init t w ω + N_U t w ω) ∧
        (∀ᵐ ω ∂μ, Θ t ψ ω = Θ_init t ψ ω + N_Θ t ψ ω)) ∧
      (∀ (m : Fin 4 → ℕ)
         (tU0 : Fin (m 0) → ℝ) (wU0 : Fin (m 0) → Fin 3 → Lp ℝ 2 (volume : Measure Vec3))
         (tT0 : Fin (m 1) → ℝ) (ψT0 : Fin (m 1) → Lp ℝ 2 (volume : Measure Vec3))
         (tUF : Fin (m 2) → ℝ) (wUF : Fin (m 2) → Fin 3 → Lp ℝ 2 (volume : Measure Vec3))
         (tTF : Fin (m 3) → ℝ) (ψTF : Fin (m 3) → Lp ℝ 2 (volume : Measure Vec3)),
        let X : ∀ b : Fin 4, (ℕ → ℝ) → Fin (m b) → ℝ := fun b ω =>
          match b with
          | ⟨0, _⟩ => fun i => U_init (tU0 i) (wU0 i) ω
          | ⟨1, _⟩ => fun i => Θ_init (tT0 i) (ψT0 i) ω
          | ⟨2, _⟩ => fun i => N_U (tUF i) (wUF i) ω
          | ⟨3, _⟩ => fun i => N_Θ (tTF i) (ψTF i) ω
        ProbabilityTheory.iIndepFun X μ) ∧
      (∀ (t : ℝ), 0 ≤ t →
        (∀ w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3),
          Integrable (U_init t w) μ ∧ (∫ ω, U_init t w ω ∂μ) = 0 ∧
          Integrable (N_U t w) μ ∧ (∫ ω, N_U t w ω ∂μ) = 0 ∧
          (∫ ω, (N_U t w ω) ^ 2 ∂μ) =
            ∫ k : Vec3, (∑ a : Fin 3, ‖P_leray k (fun b => ℱ (w b) k) a‖ ^ 2) *
              (1 - Real.exp (-(2 * ν * normSq3 k * t)))) ∧
        (∀ ψ : Lp ℝ 2 (volume : Measure Vec3),
          Integrable (Θ_init t ψ) μ ∧ (∫ ω, Θ_init t ψ ω ∂μ) = 0 ∧
          Integrable (N_Θ t ψ) μ ∧ (∫ ω, N_Θ t ψ ω ∂μ) = 0 ∧
          (∫ ω, (N_Θ t ψ ω) ^ 2 ∂μ) =
            (1 / thermalHeatCapacity) *
              ∫ k : Vec3, ‖ℱ ψ k‖ ^ 2 * (1 - Real.exp (-(2 * D * normSq3 k * t))))) ∧
      (∀ (k : Vec3) (z : Fin 3 → ℂ) (ζ : ℂ),
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          P_leray k z a * (k b : ℂ) * starRingEnd ℂ (P_leray k z c) * (k d : ℂ) *
            ((2 * ν * isotropicRank4 a b c d : ℝ) : ℂ)) =
          ((2 * ν * normSq3 k * (∑ a : Fin 3, ‖P_leray k z a‖ ^ 2) : ℝ) : ℂ) ∧
        (∑ a : Fin 3, ∑ b : Fin 3,
          ((k a : ℂ) * ζ) * starRingEnd ℂ ((k b : ℂ) * ζ) *
            (((2 * D / thermalHeatCapacity) * kroneckerDelta a b : ℝ) : ℂ)) =
          (((4 * D / 5) * normSq3 k * ‖ζ‖ ^ 2 : ℝ) : ℂ)) := by
  dsimp only
  have hμEq : Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1) =
      stdGaussianSeqMeasure := rfl
  rw [hμEq]
  refine ⟨fourierL2,
    eqFluidVel ν hν, eqFluidVelInit ν hν, eqFluidVelFlux ν hν,
    eqFluidTemp D hD, eqFluidTempInit D hD, eqFluidTempFlux D hD,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) fourierL2 on L¹ ∩ L²
    intro φ hφ1 hφ2
    exact fourierL2_eq_of_L1_L2 hφ1 hφ2
  · -- (2) Finite linear combinations are centered Gaussian
    intro m₁ m₂ t₁ ws c₁ t₂ ψs c₂
    let cs : Fin (m₁ + m₂) → ℝ := Fin.append c₁ c₂
    let xs : Fin (m₁ + m₂) → Fin 8 → BulkL2 :=
      Fin.append (fun i => velFeature8 ν hν (t₁ i) (ws i))
        (fun j => tempFeature8 D hD (t₂ j) (ψs j))
    obtain ⟨v, _, hL⟩ := eqFluidNoise_linearComb_hasLaw cs xs
    refine ⟨v, ?_⟩
    have hFunEq : (fun ω : ℕ → ℝ => ∑ k : Fin (m₁ + m₂), cs k * eqFluidNoise (xs k) ω) =
        fun ω => (∑ i : Fin m₁, c₁ i * eqFluidVel ν hν (t₁ i) (ws i) ω) +
                 (∑ j : Fin m₂, c₂ j * eqFluidTemp D hD (t₂ j) (ψs j) ω) := by
      funext ω
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [cs, xs, eqFluidVel]
      · refine Finset.sum_congr rfl fun j _ => by simp [cs, xs, eqFluidTemp]
    rwa [hFunEq] at hL
  · -- (3a) Mean and covariance of the velocity
    intro t s w₁ w₂
    obtain ⟨h1, h2, h3, h4⟩ := eqFluidNoise_centered_and_cov (velFeature8 ν hν t w₁) (velFeature8 ν hν s w₂)
    exact ⟨h1, h2, h3, h4.trans (velFeature8_inner hν t s w₁ w₂)⟩
  · -- (3b) Variance of the velocity for tests without divergence
    intro t w hdiv
    have hCov := (eqFluidNoise_centered_and_cov (velFeature8 ν hν t w) (velFeature8 ν hν t w)).2.2.2
    rw [velFeature8_inner hν t t w w] at hCov
    unfold eqFluidVel
    have hSq : (∫ ω, (eqFluidNoise (velFeature8 ν hν t w) ω) ^ 2 ∂stdGaussianSeqMeasure) =
        ∫ ω, eqFluidNoise (velFeature8 ν hν t w) ω * eqFluidNoise (velFeature8 ν hν t w) ω ∂stdGaussianSeqMeasure := by
      simp_rw [sq]
    rw [hSq, hCov]
    have hAeNe : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
    have hAe : (fun k : Vec3 =>
        (∑ a : Fin 3, (lerayProjC k (fun b => fourierL2 (w b) k) a *
          starRingEnd ℂ (lerayProjC k (fun b => fourierL2 (w b) k) a)).re) *
          Real.exp (-(ν * normSq3 k * |t - t|))) =ᵐ[volume]
        fun k => ∑ a : Fin 3, (fourierL2 (w a) k * starRingEnd ℂ (fourierL2 (w a) k)).re := by
      filter_upwards [hAeNe, hdiv] with k hk hdk
      rw [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one,
        lerayProjC_eq_self_of_div_free (normSq3_pos_of_ne_zero_ef hk).ne' hdk]
    rw [integral_congr_ae hAe,
      integral_finsetSum Finset.univ fun a _ => (fourierL2_inner_re (w a) (w a)).1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(fourierL2_inner_re (w a) (w a)).2, real_inner_self_eq_norm_sq]
  · -- (3c) Gradient tests
    intro t w ζ hgrad
    have hCov := (eqFluidNoise_centered_and_cov (velFeature8 ν hν t w) (velFeature8 ν hν t w)).2.2.2
    rw [velFeature8_inner hν t t w w] at hCov
    unfold eqFluidVel
    have hVar0 : (∫ ω, (eqFluidNoise (velFeature8 ν hν t w) ω) ^ 2 ∂stdGaussianSeqMeasure) = 0 := by
      have hSq : (∫ ω, (eqFluidNoise (velFeature8 ν hν t w) ω) ^ 2 ∂stdGaussianSeqMeasure) =
          ∫ ω, eqFluidNoise (velFeature8 ν hν t w) ω * eqFluidNoise (velFeature8 ν hν t w) ω ∂stdGaussianSeqMeasure := by simp_rw [sq]
      rw [hSq, hCov]
      have hAe : (fun k : Vec3 =>
          (∑ a : Fin 3, (lerayProjC k (fun b => fourierL2 (w b) k) a *
            starRingEnd ℂ (lerayProjC k (fun b => fourierL2 (w b) k) a)).re) *
            Real.exp (-(ν * normSq3 k * |t - t|))) =ᵐ[volume] fun _ => (0 : ℝ) := by
        filter_upwards [hgrad] with k hk
        have hEq : (fun b : Fin 3 => fourierL2 (w b) k) = fun b => (k b : ℂ) * ζ k := funext hk
        rw [hEq, lerayProjC_of_gradient]; simp
      rw [integral_congr_ae hAe, integral_zero]
    refine ⟨hVar0, ?_⟩
    have hIntSq : Integrable (fun ω => (eqFluidNoise (velFeature8 ν hν t w) ω) ^ 2) stdGaussianSeqMeasure := by
      simpa only [sq] using (eqFluidNoise_centered_and_cov (velFeature8 ν hν t w) (velFeature8 ν hν t w)).2.2.1
    have hAe0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hIntSq).mp hVar0
    filter_upwards [hAe0] with ω hω
    exact sq_eq_zero_iff.mp hω
  · -- (4a) Mean and covariance of the temperature
    intro t s ψ₁ ψ₂
    obtain ⟨h1, h2, h3, h4⟩ := eqFluidNoise_centered_and_cov (tempFeature8 D hD t ψ₁) (tempFeature8 D hD s ψ₂)
    exact ⟨h1, h2, h3, h4.trans (tempFeature8_inner hD t s ψ₁ ψ₂)⟩
  · -- (4b) Temperature equal-time variance (1/c) ‖ψ‖² and unit-L² = 2/5
    intro t ψ
    have hCov := (eqFluidNoise_centered_and_cov (tempFeature8 D hD t ψ) (tempFeature8 D hD t ψ)).2.2.2
    rw [tempFeature8_inner hD t t ψ ψ] at hCov
    unfold eqFluidTemp
    have hEq : (∫ ω, (eqFluidNoise (tempFeature8 D hD t ψ) ω) ^ 2 ∂stdGaussianSeqMeasure) =
        (1 / thermalHeatCapacity) * ‖ψ‖ ^ 2 := by
      have hSq : (∫ ω, (eqFluidNoise (tempFeature8 D hD t ψ) ω) ^ 2 ∂stdGaussianSeqMeasure) =
          ∫ ω, eqFluidNoise (tempFeature8 D hD t ψ) ω * eqFluidNoise (tempFeature8 D hD t ψ) ω ∂stdGaussianSeqMeasure := by simp_rw [sq]
      rw [hSq, hCov]
      simp only [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      rw [(fourierL2_inner_re ψ ψ).2, real_inner_self_eq_norm_sq]
    refine ⟨hEq, fun h1 => ?_⟩
    rw [hEq, h1, one_pow, mul_one]; unfold thermalHeatCapacity; norm_num
  · -- (4c) Agreement with eqCrossCovFourier on L¹ ∩ L²
    intro t s φ₁ φ₂ h1₁ h2₁ h1₂ h2₂
    have hCov := (eqFluidNoise_centered_and_cov (tempFeature8 D hD t (h2₁.toLp φ₁))
      (tempFeature8 D hD s (h2₂.toLp φ₂))).2.2.2
    rw [tempFeature8_inner hD t s (h2₁.toLp φ₁) (h2₂.toLp φ₂)] at hCov
    unfold eqFluidTemp
    rw [hCov]
    unfold eqCrossCovFourier integral3D
    rw [mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [fourierL2_eq_of_L1_L2 h1₁ h2₁, fourierL2_eq_of_L1_L2 h1₂ h2₂] with k hk1 hk2
    rw [hk1, hk2, map_mul, Complex.conj_ofReal]
    have hPow : ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) =
        (2 * Real.pi) ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    have hRe : ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D φ₁ k *
        ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * starRingEnd ℂ (fourierTransform3D φ₂ k))).re =
        (2 * Real.pi) ^ (-(3 : ℝ)) * (fourierTransform3D φ₁ k * starRingEnd ℂ (fourierTransform3D φ₂ k)).re := by
      have hC : (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D φ₁ k *
          ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * starRingEnd ℂ (fourierTransform3D φ₂ k)) =
          (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
            (fourierTransform3D φ₁ k * starRingEnd ℂ (fourierTransform3D φ₂ k)) := by
        rw [← hPow]; push_cast; ring
      rw [hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hRe]; ring
  · -- (4d) The covariance eqGroundTempCov for the ground Hermite mode ψ₀
    refine ⟨groundHermite3DL2, groundHermite3DL2_norm_eq_one, fun t s => ?_⟩
    have hCov := (eqFluidNoise_centered_and_cov (tempFeature8 D hD t groundHermite3DL2)
      (tempFeature8 D hD s groundHermite3DL2)).2.2.2
    rw [tempFeature8_inner hD t s groundHermite3DL2 groundHermite3DL2] at hCov
    unfold eqFluidTemp
    rw [hCov, ← integral_const_mul]
    have hSpec := (eqGroundTempCov_spectral_identity hD t s).2
    rw [← hSpec]
    refine integral_congr_ae ?_
    filter_upwards [fourierL2_groundHermite3DL2] with k hk
    rw [hk, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hPi : Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) = Real.pi ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_add Real.pi_pos]; congr 1; norm_num
    have hExp : Real.exp (-(normSq3 k / 2)) * Real.exp (-(normSq3 k / 2)) = Real.exp (-normSq3 k) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 1 / thermalHeatCapacity *
          (Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-(normSq3 k / 2)) *
            (Real.pi ^ (-(3 : ℝ) / 4) * Real.exp (-(normSq3 k / 2))) *
            Real.exp (-(D * normSq3 k * |t - s|)))
        = 1 / thermalHeatCapacity * (Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4)) *
            (Real.exp (-(normSq3 k / 2)) * Real.exp (-(normSq3 k / 2))) *
            Real.exp (-(D * normSq3 k * |t - s|)) := by ring
      _ = _ := by rw [hPi, hExp]
  · -- (5a) U and Θ are uncorrelated
    intro t s w ψ
    exact (eqFluidNoise_centered_and_cov (velFeature8 ν hν t w) (tempFeature8 D hD s ψ)).2.2.2.trans
      (velFeature8_orth_tempFeature8 ν D hν hD t s w ψ)
  · -- (5b) Mild splitting U = U_init + N_U and Θ = Θ_init + N_Θ a.e.
    intro t w ψ
    constructor
    · have h := eqFluidNoise_finset_sum (Finset.univ : Finset (Fin 2)) (fun _ => (1 : ℝ))
        ![velInitFeature8 ν hν t w, velFluxFeature8 ν hν t w]
      have hSum : (∑ i : Fin 2, (1 : ℝ) • (![velInitFeature8 ν hν t w, velFluxFeature8 ν hν t w] i)) =
          velFeature8 ν hν t w := by
        rw [Fin.sum_univ_two]; simp [velFeature8_eq_init_add_flux]
      rw [hSum] at h
      filter_upwards [h] with ω hω
      simpa [Fin.sum_univ_two, eqFluidVel, eqFluidVelInit, eqFluidVelFlux] using hω
    · have h := eqFluidNoise_finset_sum (Finset.univ : Finset (Fin 2)) (fun _ => (1 : ℝ))
        ![tempInitFeature8 D hD t ψ, tempFluxFeature8 D hD t ψ]
      have hSum : (∑ i : Fin 2, (1 : ℝ) • (![tempInitFeature8 D hD t ψ, tempFluxFeature8 D hD t ψ] i)) =
          tempFeature8 D hD t ψ := by
        rw [Fin.sum_univ_two]; simp [tempFeature8_eq_init_add_flux]
      rw [hSum] at h
      filter_upwards [h] with ω hω
      simpa [Fin.sum_univ_two, eqFluidTemp, eqFluidTempInit, eqFluidTempFlux] using hω
  · -- (5c) Independence of the four parts (U_init, Θ_init, N_U, N_Θ) on finite lists
    intro m tU0 wU0 tT0 ψT0 tUF wUF tTF ψTF
    let xs : ∀ b : Fin 4, Fin (m b) → Fin 8 → BulkL2 := fun b =>
      match b with
      | ⟨0, _⟩ => fun i => velInitFeature8 ν hν (tU0 i) (wU0 i)
      | ⟨1, _⟩ => fun i => tempInitFeature8 D hD (tT0 i) (ψT0 i)
      | ⟨2, _⟩ => fun i => velFluxFeature8 ν hν (tUF i) (wUF i)
      | ⟨3, _⟩ => fun i => tempFluxFeature8 D hD (tTF i) (ψTF i)
    have hOrth : ∀ b₁ b₂ : Fin 4, b₁ ≠ b₂ →
        ∀ (i : Fin (m b₁)) (j : Fin (m b₂)), ∑ r : Fin 8, inner ℝ (xs b₁ i r) (xs b₂ j r) = 0 := by
      intro b₁ b₂ hb i j
      fin_cases b₁ <;> fin_cases b₂
      · exact (hb rfl).elim
      · dsimp [xs, velInitFeature8, tempInitFeature8]
        rw [Fin.sum_univ_eight]; simp [velFeature8, tempFeature8, initPartL2_zero]
      · dsimp [xs, velInitFeature8, velFluxFeature8]
        exact Finset.sum_eq_zero fun r _ => initPartL2_orth_fluxPartL2 _ _
      · dsimp [xs, velInitFeature8, tempFluxFeature8]
        exact Finset.sum_eq_zero fun r _ => initPartL2_orth_fluxPartL2 _ _
      · dsimp [xs, tempInitFeature8, velInitFeature8]
        rw [Fin.sum_univ_eight]; simp [velFeature8, tempFeature8, initPartL2_zero]
      · exact (hb rfl).elim
      · dsimp [xs, tempInitFeature8, velFluxFeature8]
        exact Finset.sum_eq_zero fun r _ => initPartL2_orth_fluxPartL2 _ _
      · dsimp [xs, tempInitFeature8, tempFluxFeature8]
        exact Finset.sum_eq_zero fun r _ => initPartL2_orth_fluxPartL2 _ _
      · dsimp [xs, velFluxFeature8, velInitFeature8]
        exact Finset.sum_eq_zero fun r _ => by rw [real_inner_comm]; exact initPartL2_orth_fluxPartL2 _ _
      · dsimp [xs, velFluxFeature8, tempInitFeature8]
        exact Finset.sum_eq_zero fun r _ => by rw [real_inner_comm]; exact initPartL2_orth_fluxPartL2 _ _
      · exact (hb rfl).elim
      · dsimp [xs, velFluxFeature8, tempFluxFeature8]
        rw [Fin.sum_univ_eight]; simp [velFeature8, tempFeature8, fluxPartL2_zero]
      · dsimp [xs, tempFluxFeature8, velInitFeature8]
        exact Finset.sum_eq_zero fun r _ => by rw [real_inner_comm]; exact initPartL2_orth_fluxPartL2 _ _
      · dsimp [xs, tempFluxFeature8, tempInitFeature8]
        exact Finset.sum_eq_zero fun r _ => by rw [real_inner_comm]; exact initPartL2_orth_fluxPartL2 _ _
      · dsimp [xs, tempFluxFeature8, velFluxFeature8]
        rw [Fin.sum_univ_eight]; simp [velFeature8, tempFeature8, fluxPartL2_zero]
      · exact (hb rfl).elim
    have hInd := eqFluidNoise_iIndepFun_tuples m xs hOrth
    have hEqX : (fun (b : Fin 4) (ω : ℕ → ℝ) (i : Fin (m b)) => eqFluidNoise (xs b i) ω) =
        fun b ω =>
          match b with
          | ⟨0, _⟩ => fun i => eqFluidVelInit ν hν (tU0 i) (wU0 i) ω
          | ⟨1, _⟩ => fun i => eqFluidTempInit D hD (tT0 i) (ψT0 i) ω
          | ⟨2, _⟩ => fun i => eqFluidVelFlux ν hν (tUF i) (wUF i) ω
          | ⟨3, _⟩ => fun i => eqFluidTempFlux D hD (tTF i) (ψTF i) ω := by
      funext b ω i; fin_cases b <;> rfl
    rwa [hEqX] at hInd
  · -- (5d) Means, and variances of the noise parts for t ≥ 0
    intro t ht
    constructor
    · intro w
      have hUI := eqFluidNoise_centered_and_cov (velInitFeature8 ν hν t w) (velInitFeature8 ν hν t w)
      have hUF := eqFluidNoise_centered_and_cov (velFluxFeature8 ν hν t w) (velFluxFeature8 ν hν t w)
      have hV := hUF.2.2.2
      simp_rw [real_inner_self_eq_norm_sq] at hV
      exact ⟨hUI.1, hUI.2.1, hUF.1, hUF.2.1,
        by simpa only [sq, eqFluidVelFlux, lerayProjC] using hV.trans (velFluxFeature8_norm_sq hν ht w)⟩
    · intro ψ
      have hTI := eqFluidNoise_centered_and_cov (tempInitFeature8 D hD t ψ) (tempInitFeature8 D hD t ψ)
      have hTF := eqFluidNoise_centered_and_cov (tempFluxFeature8 D hD t ψ) (tempFluxFeature8 D hD t ψ)
      have hV := hTF.2.2.2
      simp_rw [real_inner_self_eq_norm_sq] at hV
      exact ⟨hTI.1, hTI.2.1, hTF.1, hTF.2.1,
        by simpa only [sq, eqFluidTempFlux] using hV.trans (tempFluxFeature8_norm_sq hD ht ψ)⟩
  · -- (5e) The covariances of the stress and heat-flux noise, contracted with k
    intro k z ζ
    exact ⟨landauLifshitz_stress_fdt ν k z, landauLifshitz_heat_fdt D k ζ⟩

end HardSphereFluctuations.Proofs
