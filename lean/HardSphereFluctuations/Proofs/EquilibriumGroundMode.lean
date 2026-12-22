-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import HardSphereFluctuations.Proofs.GaussianCoupling
public import HardSphereFluctuations.Proofs.FluidAndCoupling
public import HardSphereFluctuations.Proofs.GaussianPathRealization
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

/-! ### Elementary inequalities, and the covariance of the ground mode as an integral over `k` -/

private lemma normSq3_nonneg_eq (x : Vec3) : 0 ≤ normSq3 x := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma normSq3_eq_sum_eq (x : Vec3) : normSq3 x = ∑ i : Fin 3, (x i) ^ 2 := by
  unfold normSq3 dot3
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

private lemma normSq3_pos_of_ne_zero_eq {k : Vec3} (hk : k ≠ 0) : 0 < normSq3 k := by
  refine lt_of_le_of_ne (normSq3_nonneg_eq k) (Ne.symm fun h0 => hk ?_)
  rw [normSq3_eq_sum_eq, Fin.sum_univ_three] at h0
  funext i; fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]

lemma eqGroundTempCov_diag (D t : ℝ) :
    eqGroundTempCov D t t = 2 / 5 := by
  unfold eqGroundTempCov thermalHeatCapacity
  simp only [sub_self, abs_zero, mul_zero, add_zero, Real.one_rpow, mul_one]
  norm_num

lemma eqGroundTempCov_symm (D t s : ℝ) :
    eqGroundTempCov D t s = eqGroundTempCov D s t := by
  unfold eqGroundTempCov
  rw [abs_sub_comm]

lemma eqGroundTempCov_le_diag {D : ℝ} (hD : 0 < D) (t s : ℝ) :
    eqGroundTempCov D t s ≤ eqGroundTempCov D 0 0 := by
  unfold eqGroundTempCov
  have hc : 0 < 1 / thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  have h1 : (1 : ℝ) ≤ 1 + D * |t - s| := by linarith [mul_nonneg hD.le (abs_nonneg (t - s))]
  have hpow : (1 + D * |t - s|) ^ (-(3 : ℝ) / 2) ≤ (1 : ℝ) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by norm_num)
  simp only [sub_self, abs_zero, mul_zero, add_zero]
  exact mul_le_mul_of_nonneg_left hpow hc.le

lemma eqGroundTempCov_nonneg {D : ℝ} (hD : 0 < D) (t s : ℝ) :
    0 ≤ eqGroundTempCov D t s := by
  unfold eqGroundTempCov thermalHeatCapacity
  have h1 : 0 < 1 + D * |t - s| := by linarith [mul_nonneg hD.le (abs_nonneg (t - s))]
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg h1.le _)

/-- `K_D(h)² < K_D(2h) K_D(0)` for `D > 0` and `h > 0`, with `K_D(h) = eqGroundTempCov D h 0`. For the covariance of an
Ornstein-Uhlenbeck process the two sides are equal. -/
theorem eqGroundTempCov_strict_non_ou {D h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    (eqGroundTempCov D h 0) ^ 2 < eqGroundTempCov D (2 * h) 0 * eqGroundTempCov D 0 0 := by
  unfold eqGroundTempCov
  have hc : 0 < 1 / thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  have hDh : 0 < D * h := mul_pos hD hh
  have habs1 : |h - 0| = h := by rw [sub_zero, abs_of_pos hh]
  have habs2 : |2 * h - 0| = 2 * h := by rw [sub_zero, abs_of_pos (by linarith)]
  rw [habs1, habs2, sub_self, abs_zero, mul_zero, add_zero, Real.one_rpow, mul_one]
  have hL : ((1 / thermalHeatCapacity) * (1 + D * h) ^ (-(3 : ℝ) / 2)) ^ 2 =
      (1 / thermalHeatCapacity) ^ 2 * ((1 + D * h) ^ 2) ^ (-(3 : ℝ) / 2) := by
    rw [mul_pow, ← Real.rpow_natCast ((1 + D * h) ^ (-(3 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by linarith), ← Real.rpow_natCast (1 + D * h) 2,
      ← Real.rpow_mul (by linarith)]
    congr 2; ring
  have hR : (1 / thermalHeatCapacity) * (1 + D * (2 * h)) ^ (-(3 : ℝ) / 2) *
      (1 / thermalHeatCapacity) =
      (1 / thermalHeatCapacity) ^ 2 * (1 + D * (2 * h)) ^ (-(3 : ℝ) / 2) := by ring
  rw [hL, hR]
  refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos hc)
  refine Real.rpow_lt_rpow_of_neg (by linarith) ?_ (by norm_num)
  nlinarith [sq_pos_of_pos hDh]

/-- `1 - (1 + x)^{-3/2} ≤ (3/2) x` for `x ≥ 0`. -/
private lemma one_sub_rpow_neg_three_halves_le {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 + x) ^ (-(3 : ℝ) / 2) ≤ (3 / 2 : ℝ) * x := by
  let f : ℝ → ℝ := fun u => (1 + u) ^ (-(3 : ℝ) / 2) + (3 / 2 : ℝ) * u
  have hDeriv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (-(3 / 2 : ℝ) * (1 + u) ^ (-(5 : ℝ) / 2) + 3 / 2) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith [Set.mem_Ici.mp hu]
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ (-(3 : ℝ) / 2))
        (1 * (-(3 : ℝ) / 2) * (1 + u) ^ (-(3 : ℝ) / 2 - 1)) u := by
      simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).rpow_const (p := -(3 : ℝ) / 2) (Or.inl hu1.ne')
    have h2 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * t) (3 / 2) u := by
      simpa using (hasDerivAt_id u).const_mul (3 / 2 : ℝ)
    convert h1.add h2 using 1
    have hexp : -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 := by norm_num
    rw [hexp]; ring
  have hMono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu => (hDeriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hDeriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hDeriv u hu0).deriv]
      have hpow : (1 + u) ^ (-(5 : ℝ) / 2) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + u)
          (by norm_num : (-(5 : ℝ) / 2) ≤ 0)
      linarith
  have h0x := hMono Set.self_mem_Ici hx hx
  dsimp [f] at h0x
  norm_num at h0x
  linarith

/-- The remainder in this bound is at most quadratic:
`(3/2) x - (1 - (1 + x)^{-3/2}) ≤ (15/8) x²` for `x ≥ 0`. -/
private lemma residual_rpow_neg_three_halves_le {x : ℝ} (hx : 0 ≤ x) :
    (3 / 2 : ℝ) * x - (1 - (1 + x) ^ (-(3 : ℝ) / 2)) ≤ (15 / 8 : ℝ) * x ^ 2 := by
  let g1 : ℝ → ℝ := fun u => (15 / 4 : ℝ) * u - 3 / 2 + (3 / 2 : ℝ) * (1 + u) ^ (-(5 : ℝ) / 2)
  have hDeriv1 : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt g1 ((15 / 4 : ℝ) - (15 / 4 : ℝ) * (1 + u) ^ (-(7 : ℝ) / 2)) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith [Set.mem_Ici.mp hu]
    have hpow : HasDerivAt (fun t : ℝ => (1 + t) ^ (-(5 : ℝ) / 2))
        (1 * (-(5 : ℝ) / 2) * (1 + u) ^ (-(5 : ℝ) / 2 - 1)) u := by
      simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).rpow_const (p := -(5 : ℝ) / 2) (Or.inl hu1.ne')
    have hlin : HasDerivAt (fun t : ℝ => (15 / 4 : ℝ) * t - 3 / 2) (15 / 4) u := by
      have h1 : HasDerivAt (fun t : ℝ => (15 / 4 : ℝ) * t) (15 / 4) u := by
        simpa using (hasDerivAt_id u).const_mul (15 / 4 : ℝ)
      exact h1.sub_const (3 / 2 : ℝ)
    convert hlin.add (hpow.const_mul (3 / 2 : ℝ)) using 1
    have hexp : -(5 : ℝ) / 2 - 1 = -(7 : ℝ) / 2 := by norm_num
    rw [hexp]; ring
  have hMono1 : MonotoneOn g1 (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu => (hDeriv1 u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hDeriv1 u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hDeriv1 u hu0).deriv]
      have hpow : (1 + u) ^ (-(7 : ℝ) / 2) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + u)
          (by norm_num : (-(7 : ℝ) / 2) ≤ 0)
      linarith
  have hg1_nn : ∀ u ∈ Set.Ici (0 : ℝ), 0 ≤ g1 u := fun u hu => by
    have h := hMono1 Set.self_mem_Ici hu hu
    dsimp [g1] at h ⊢; norm_num at h; linarith
  let g : ℝ → ℝ := fun u => (15 / 8 : ℝ) * u ^ 2 - (3 / 2 : ℝ) * u + 1 - (1 + u) ^ (-(3 : ℝ) / 2)
  have hDeriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (g1 u) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith [Set.mem_Ici.mp hu]
    have hpow : HasDerivAt (fun t : ℝ => (1 + t) ^ (-(3 : ℝ) / 2))
        (1 * (-(3 : ℝ) / 2) * (1 + u) ^ (-(3 : ℝ) / 2 - 1)) u := by
      simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).rpow_const (p := -(3 : ℝ) / 2) (Or.inl hu1.ne')
    have hpoly : HasDerivAt (fun t : ℝ => (15 / 8 : ℝ) * t ^ 2 - (3 / 2 : ℝ) * t + 1)
        ((15 / 4 : ℝ) * u - 3 / 2) u := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have hlin : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * t) (3 / 2) u := by
        simpa using (hasDerivAt_id u).const_mul (3 / 2 : ℝ)
      convert ((hsq.const_mul (15 / 8 : ℝ)).sub hlin).add (hasDerivAt_const u (1 : ℝ)) using 1
      ring
    convert hpoly.sub hpow using 1
    dsimp [g1]
    have hexp : -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 := by norm_num
    rw [hexp]; ring
  have hMono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu => (hDeriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hDeriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hDeriv u hu0).deriv]
      exact hg1_nn u hu0
  have h0x := hMono Set.self_mem_Ici hx hx
  dsimp [g] at h0x
  norm_num at h0x
  linarith

/-- Gaussian integral on `ℝ³`: `∫_{ℝ³} exp(-a |k|²) dk = (π / a)^{3/2}` for `a > 0`. -/
private lemma integral_exp_neg_mul_normSq3_exact {a : ℝ} (ha : 0 < a) :
    Integrable (fun k : Vec3 => Real.exp (-a * normSq3 k)) volume ∧
    (∫ k : Vec3, Real.exp (-a * normSq3 k)) = (Real.pi / a) ^ ((3 : ℝ) / 2) := by
  have hEq : (fun k : Vec3 => Real.exp (-a * normSq3 k)) =
      fun k => ∏ i : Fin 3, Real.exp (-a * (k i) ^ 2) := by
    funext k
    rw [normSq3_eq_sum_eq, Fin.sum_univ_three, Fin.prod_univ_three,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have h1D_int : Integrable (fun u : ℝ => Real.exp (-a * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq ha
  have h1D_val : (∫ u : ℝ, Real.exp (-a * u ^ 2)) = Real.sqrt (Real.pi / a) :=
    integral_gaussian a
  rw [hEq]
  refine ⟨Integrable.fintype_prod (f := fun (_ : Fin 3) (u : ℝ) => Real.exp (-a * u ^ 2))
    (fun _ => h1D_int), ?_⟩
  have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
  rw [hVol, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : Fin 3) (u : ℝ) => Real.exp (-a * u ^ 2))]
  simp only [h1D_val, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.pi / a) ^ _) 3,
    ← Real.rpow_mul (by positivity)]
  congr 1; norm_num

/-- The covariance of the ground mode as an integral over `k`:
`(1/c) ∫_{ℝ³} π^{-3/2} exp(-|k|²) exp(-D |k|² |t - s|) dk = eqGroundTempCov D t s`. -/
theorem eqGroundTempCov_spectral_identity {D : ℝ} (hD : 0 < D) (t s : ℝ) :
    Integrable (fun k : Vec3 =>
      (1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
        Real.exp (-normSq3 k) * Real.exp (-(D * normSq3 k * |t - s|))) volume ∧
    (∫ k : Vec3,
      (1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
        Real.exp (-normSq3 k) * Real.exp (-(D * normSq3 k * |t - s|))) =
      eqGroundTempCov D t s := by
  set a : ℝ := 1 + D * |t - s|
  have ha : 0 < a := by dsimp [a]; linarith [mul_nonneg hD.le (abs_nonneg (t - s))]
  have hG := integral_exp_neg_mul_normSq3_exact ha
  have hEq : (fun k : Vec3 =>
      (1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
        Real.exp (-normSq3 k) * Real.exp (-(D * normSq3 k * |t - s|))) =
      fun k => ((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2)) *
        Real.exp (-a * normSq3 k) := by
    funext k
    rw [mul_assoc _ (Real.exp _), ← Real.exp_add]
    congr 2; dsimp [a]; ring
  rw [hEq]
  refine ⟨hG.1.const_mul _, ?_⟩
  rw [integral_const_mul, hG.2]
  unfold eqGroundTempCov
  have haPow : a ^ (-(3 : ℝ) / 2) = (a ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg ha.le]
  have hPi : Real.pi ^ (-(3 : ℝ) / 2) * Real.pi ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos]; norm_num
  rw [Real.div_rpow Real.pi_pos.le ha.le]
  change 1 / thermalHeatCapacity * Real.pi ^ (-(3 : ℝ) / 2) * (Real.pi ^ ((3 : ℝ) / 2) / a ^ ((3 : ℝ) / 2)) =
    1 / thermalHeatCapacity * a ^ (-(3 : ℝ) / 2)
  rw [haPow, div_eq_mul_inv (Real.pi ^ ((3 : ℝ) / 2)), mul_assoc (1 / thermalHeatCapacity),
    ← mul_assoc (Real.pi ^ (-(3 : ℝ) / 2)), hPi, one_mul]

/-- Second moment of a Gaussian on `ℝ`: `∫ u² exp(-u²) du = √π / 2`. -/
private lemma integral_sq_mul_exp_neg_sq :
    Integrable (fun u : ℝ => u ^ 2 * Real.exp (-u ^ 2)) volume ∧
    (∫ u : ℝ, u ^ 2 * Real.exp (-u ^ 2)) = Real.sqrt Real.pi / 2 := by
  have hExpHalf : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hInt : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-u ^ 2)) volume := by
    refine (hExpHalf.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by linarith [Real.add_one_le_exp (u ^ 2 / 2)]
    calc u ^ 2 * Real.exp (-u ^ 2)
        ≤ (2 * Real.exp (u ^ 2 / 2)) * Real.exp (-u ^ 2) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hBaseInt : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) volume := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq (zero_lt_one)
  have hBaseVal : (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi := by
    simpa [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  have hDeriv : ∀ u : ℝ,
      HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x * Real.exp (-x ^ 2))
        ((u ^ 2 - 1 / 2) * Real.exp (-u ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x) (-(1 / 2 : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (-(1 / 2 : ℝ))
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) ((-2 * u) * Real.exp (-u ^ 2)) u := by
      have hs : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * u)) u := by
        convert (hasDerivAt_pow 2 u).neg using 1; ring
      convert hs.exp using 1; ring
    convert h1.mul h2 using 1; ring
  have hBoundZero : ∀ u : ℝ, |-(1 / 2 : ℝ) * u * Real.exp (-u ^ 2)| ≤ Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    intro u
    rw [abs_mul, abs_mul, abs_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0),
      abs_of_pos (Real.exp_pos _)]
    have h1 : (1 / 2 : ℝ) * |u| ≤ Real.exp (u ^ 2 / 2) := by
      have hsq : |u| ≤ 1 + u ^ 2 / 2 := by nlinarith [sq_nonneg (|u| - 1), sq_abs u]
      have hexp := Real.add_one_le_exp (u ^ 2 / 2)
      linarith [abs_nonneg u]
    calc -(-(1 / 2 : ℝ)) * |u| * Real.exp (-u ^ 2)
        ≤ Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hLimTop : Tendsto (fun u : ℝ => -(1 / 2 : ℝ) * u * Real.exp (-u ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm hBoundZero ?_
    have h1 : Tendsto (fun u : ℝ => -(1 / 2 : ℝ) * u ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_pow_atTop (by norm_num))
    exact Real.tendsto_exp_atBot.comp h1
  have hLimBot : Tendsto (fun u : ℝ => -(1 / 2 : ℝ) * u * Real.exp (-u ^ 2)) atBot (𝓝 0) := by
    refine squeeze_zero_norm hBoundZero ?_
    have h1 : Tendsto (fun u : ℝ => -(1 / 2 : ℝ) * u ^ 2) atBot atBot := by
      have hsq : Tendsto (fun u : ℝ => u ^ 2) atBot atTop :=
        ((tendsto_pow_atTop (n := 2) (by norm_num)).comp tendsto_neg_atBot_atTop).congr fun u => neg_sq u
      exact Tendsto.const_mul_atTop_of_neg (by norm_num) hsq
    exact Real.tendsto_exp_atBot.comp h1
  have hDiffInt : Integrable (fun u : ℝ => (u ^ 2 - 1 / 2) * Real.exp (-u ^ 2)) volume := by
    have hEq : (fun u : ℝ => (u ^ 2 - 1 / 2) * Real.exp (-u ^ 2)) =
        fun u => u ^ 2 * Real.exp (-u ^ 2) - (1 / 2 : ℝ) * Real.exp (-u ^ 2) := by
      funext u; ring
    rw [hEq]
    exact hInt.sub (hBaseInt.const_mul _)
  have hFTC := integral_of_hasDerivAt_of_tendsto hDeriv hDiffInt hLimBot hLimTop
  have hSub : (∫ u : ℝ, (u ^ 2 - 1 / 2) * Real.exp (-u ^ 2)) =
      (∫ u : ℝ, u ^ 2 * Real.exp (-u ^ 2)) - (1 / 2 : ℝ) * (∫ u : ℝ, Real.exp (-u ^ 2)) := by
    have hEq : (fun u : ℝ => (u ^ 2 - 1 / 2) * Real.exp (-u ^ 2)) =
        fun u => u ^ 2 * Real.exp (-u ^ 2) - (1 / 2 : ℝ) * Real.exp (-u ^ 2) := by
      funext u; ring
    rw [hEq, integral_sub hInt (hBaseInt.const_mul _), integral_const_mul]
  rw [hSub, hBaseVal, sub_self] at hFTC
  exact ⟨hInt, by linarith⟩

/-- Second moment of a Gaussian on `ℝ³`:
`∫_{ℝ³} π^{-3/2} exp(-|k|²) |k|² dk = 3 / 2`. -/
private lemma integral_normSq3_spectral_eq :
    Integrable (fun k : Vec3 => Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-normSq3 k) * normSq3 k) volume ∧
    (∫ k : Vec3, Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-normSq3 k) * normSq3 k) = 3 / 2 := by
  have h1D_base_int : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) volume := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq zero_lt_one
  have h1D_base_val : (∫ u : ℝ, Real.exp (-u ^ 2)) = Real.sqrt Real.pi := by
    simpa [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  have h1D_sq := integral_sq_mul_exp_neg_sq
  have hCoord : ∀ j : Fin 3,
      Integrable (fun k : Vec3 => Real.exp (-normSq3 k) * (k j) ^ 2) volume ∧
      (∫ k : Vec3, Real.exp (-normSq3 k) * (k j) ^ 2) = Real.pi ^ ((3 : ℝ) / 2) / 2 := by
    intro j
    let f : Fin 3 → ℝ → ℝ := fun i u =>
      if i = j then u ^ 2 * Real.exp (-u ^ 2) else Real.exp (-u ^ 2)
    have hEq : (fun k : Vec3 => Real.exp (-normSq3 k) * (k j) ^ 2) =
        fun k => ∏ i : Fin 3, f i (k i) := by
      funext k
      rw [normSq3_eq_sum_eq, Fin.sum_univ_three, Fin.prod_univ_three]
      have hexp : Real.exp (-((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2)) =
          Real.exp (-(k 0) ^ 2) * Real.exp (-(k 1) ^ 2) * Real.exp (-(k 2) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp]
      fin_cases j <;> simp [f] <;> ring
    have hfInt : ∀ i : Fin 3, Integrable (f i) volume := fun i => by
      dsimp [f]; split_ifs
      · exact h1D_sq.1
      · exact h1D_base_int
    rw [hEq]
    refine ⟨Integrable.fintype_prod hfInt, ?_⟩
    have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
    rw [hVol, MeasureTheory.integral_fintype_prod_eq_prod]
    rw [Fin.prod_univ_three]
    have hPow : Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos, ← Real.rpow_add Real.pi_pos]
      congr 1; norm_num
    fin_cases j <;> simp [f, h1D_sq.2, h1D_base_val] <;> linarith [hPow]
  have hSumEq : (fun k : Vec3 => Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-normSq3 k) * normSq3 k) =
      fun k => Real.pi ^ (-(3 : ℝ) / 2) * ∑ j : Fin 3, Real.exp (-normSq3 k) * (k j) ^ 2 := by
    funext k; rw [normSq3_eq_sum_eq, mul_assoc, Finset.mul_sum]
  rw [hSumEq]
  have hSumInt : Integrable (fun k : Vec3 => ∑ j : Fin 3, Real.exp (-normSq3 k) * (k j) ^ 2) volume :=
    integrable_finsetSum _ fun j _ => (hCoord j).1
  refine ⟨hSumInt.const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (hCoord j).1]
  simp_rw [(hCoord _).2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show Real.pi ^ (-(3 : ℝ) / 2) * (3 * (Real.pi ^ ((3 : ℝ) / 2) / 2)) =
      (Real.pi ^ (-(3 : ℝ) / 2) * Real.pi ^ ((3 : ℝ) / 2)) * (3 / 2) by ring,
    ← Real.rpow_add Real.pi_pos]
  norm_num

/-! ### Feature functions in `L²(ℝ³ × ℝ)` for the process and for its short-time blocks -/

private lemma integral_Iic_exp_two_rate_eq {r u v : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ => (2 * r) * Real.exp (-(r * (u + v - 2 * τ)))) (Set.Iic (min u v)) ∧
    (∫ τ in Set.Iic (min u v), (2 * r) * Real.exp (-(r * (u + v - 2 * τ)))) =
      Real.exp (-(r * |u - v|)) := by
  set m : ℝ := min u v
  have hrew : ∀ τ : ℝ, (2 * r) * Real.exp (-(r * (u + v - 2 * τ))) =
      ((2 * r) * Real.exp (-(r * (u + v)))) * Real.exp ((2 * r) * τ) := by
    intro τ; rw [mul_assoc (2 * r), ← Real.exp_add]; congr 2; ring
  have hint_pos : IntegrableOn (fun x : ℝ => Real.exp (-(2 * r) * x)) (Set.Ioi (-m)) :=
    integrableOn_exp_mul_Ioi (by linarith) (-m)
  have hint_iio : IntegrableOn (fun τ : ℝ => Real.exp ((2 * r) * τ)) (Set.Iio m) := by
    have hcomp := hint_pos.comp_neg
    have hpre : -(Set.Ioi (-m)) = Set.Iio m := by ext x; simp
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun τ _ => ?_) measurableSet_Iio
    dsimp only; congr 1; ring
  have hint_iic : IntegrableOn (fun τ : ℝ => Real.exp ((2 * r) * τ)) (Set.Iic m) :=
    hint_iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hint : IntegrableOn (fun τ : ℝ => (2 * r) * Real.exp (-(r * (u + v - 2 * τ)))) (Set.Iic m) := by
    refine (hint_iic.const_mul ((2 * r) * Real.exp (-(r * (u + v))))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with τ _
    exact (hrew τ).symm
  refine ⟨hint, ?_⟩
  have hderiv : ∀ τ ∈ Set.Iic m,
      HasDerivAt (fun x : ℝ => Real.exp (-(r * (u + v - 2 * x))))
        ((2 * r) * Real.exp (-(r * (u + v - 2 * τ)))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun x : ℝ => -(r * (u + v - 2 * x))) (2 * r) τ := by
      have ha : HasDerivAt (fun x : ℝ => u + v - 2 * x) (0 - 2 * 1) τ :=
        (hasDerivAt_const τ (u + v)).sub ((hasDerivAt_id τ).const_mul 2)
      convert (ha.const_mul r).neg using 1; ring
    convert h1.exp using 1; ring
  have htend : Tendsto (fun x : ℝ => Real.exp (-(r * (u + v - 2 * x)))) atBot (nhds 0) := by
    have hlin : Tendsto (fun x : ℝ => -(r * (u + v - 2 * x))) atBot atBot := by
      have h1 : Tendsto (fun x : ℝ => (2 * r) * x) atBot atBot :=
        Tendsto.const_mul_atBot (by positivity) tendsto_id
      have h2 := h1.atBot_add (tendsto_const_nhds (x := -(r * (u + v))))
      refine h2.congr fun x => by ring
    exact Real.tendsto_exp_atBot.comp hlin
  have hval := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [sub_zero] at hval
  rw [hval]
  congr 2
  rcases le_total u v with h | h
  · rw [show m = u from min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [show m = v from min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma integral_Ioc_exp_block {r a b : ℝ} (_hr : 0 < r) (hab : a ≤ b) :
    (∫ τ in Set.Ioc a b, (2 * r) * Real.exp (-(r * (b - τ)))) =
      2 * (1 - Real.exp (-(r * (b - a)))) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hDeriv : ∀ τ ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => 2 * Real.exp (-(r * (b - x))))
        ((2 * r) * Real.exp (-(r * (b - τ)))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun x : ℝ => -(r * (b - x))) r τ := by
      have ha : HasDerivAt (fun x : ℝ => b - x) (0 - 1) τ :=
        (hasDerivAt_const τ b).sub (hasDerivAt_id τ)
      convert (ha.const_mul r).neg using 1; ring
    convert (h1.exp).const_mul 2 using 1; ring
  have hInt : IntervalIntegrable (fun τ : ℝ => (2 * r) * Real.exp (-(r * (b - τ)))) volume a b :=
    (by fun_prop : Continuous fun τ : ℝ => (2 * r) * Real.exp (-(r * (b - τ)))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- Feature function of the process on `ℝ³ × ℝ`:
`Φ_D(t)(k, τ) = c^{-1/2} π^{-3/4} exp(-|k|²/2) √(2 D |k|²) exp(-D |k|² (t - τ)) 1_{τ ≤ t}`. -/
noncomputable def eqGroundKernel (D : ℝ) (t : ℝ) (p : Vec3 × ℝ) : ℝ :=
  if p.2 ≤ t then
    (1 / Real.sqrt thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 4) *
      Real.exp (-(normSq3 p.1 / 2)) * Real.sqrt (2 * D * normSq3 p.1) *
      Real.exp (-(D * normSq3 p.1 * (t - p.2)))
  else 0

/-- Feature function of a short-time block on `ℝ³ × ℝ`:
`β_D(a, b)(k, τ) = c^{-1/2} π^{-3/4} exp(-|k|²/2) √(2 D |k|²) 1_{a < τ ≤ b}`. -/
noncomputable def eqGroundBlockKernel (D : ℝ) (a b : ℝ) (p : Vec3 × ℝ) : ℝ :=
  if a < p.2 ∧ p.2 ≤ b then
    (1 / Real.sqrt thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 4) *
      Real.exp (-(normSq3 p.1 / 2)) * Real.sqrt (2 * D * normSq3 p.1)
  else 0

private lemma eqGroundKernel_nonneg (D t : ℝ) (p : Vec3 × ℝ) : 0 ≤ eqGroundKernel D t p := by
  unfold eqGroundKernel
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg Real.pi_pos.le _)) (Real.exp_nonneg _)) (Real.sqrt_nonneg _))
      (Real.exp_nonneg _)
  · exact le_rfl

private lemma eqGroundBlockKernel_nonneg (D a b : ℝ) (p : Vec3 × ℝ) :
    0 ≤ eqGroundBlockKernel D a b p := by
  unfold eqGroundBlockKernel
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg Real.pi_pos.le _)) (Real.exp_nonneg _)) (Real.sqrt_nonneg _)
  · exact le_rfl

private lemma eqGroundKernel_measurable (D t : ℝ) : Measurable (eqGroundKernel D t) := by
  unfold eqGroundKernel
  refine Measurable.ite (measurableSet_le measurable_snd measurable_const) ?_ measurable_const
  have hCont : Continuous (fun p : Vec3 × ℝ =>
      (1 / Real.sqrt thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 4) *
        Real.exp (-(normSq3 p.1 / 2)) * Real.sqrt (2 * D * normSq3 p.1) *
        Real.exp (-(D * normSq3 p.1 * (t - p.2)))) := by
    unfold normSq3 dot3; fun_prop
  exact hCont.measurable

private lemma eqGroundBlockKernel_measurable (D a b : ℝ) :
    Measurable (eqGroundBlockKernel D a b) := by
  unfold eqGroundBlockKernel
  refine Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) ?_ measurable_const
  have hCont : Continuous (fun p : Vec3 × ℝ =>
      (1 / Real.sqrt thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 4) *
        Real.exp (-(normSq3 p.1 / 2)) * Real.sqrt (2 * D * normSq3 p.1)) := by
    unfold normSq3 dot3; fun_prop
  exact hCont.measurable

private lemma eqGroundKernel_inner_exact {D : ℝ} (hD : 0 < D) (t s : ℝ) :
    Integrable (fun p : Vec3 × ℝ => eqGroundKernel D t p * eqGroundKernel D s p)
      ((volume : Measure Vec3).prod (volume : Measure ℝ)) ∧
    (∫ p : Vec3 × ℝ, eqGroundKernel D t p * eqGroundKernel D s p
      ∂((volume : Measure Vec3).prod (volume : Measure ℝ))) = eqGroundTempCov D t s := by
  set μP : Measure (Vec3 × ℝ) := (volume : Measure Vec3).prod (volume : Measure ℝ)
  have hc_pos : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  have hProdMeas : Measurable (fun p : Vec3 × ℝ => eqGroundKernel D t p * eqGroundKernel D s p) :=
    (eqGroundKernel_measurable D t).mul (eqGroundKernel_measurable D s)
  have hProdNN : ∀ p : Vec3 × ℝ, 0 ≤ eqGroundKernel D t p * eqGroundKernel D s p := fun p =>
    mul_nonneg (eqGroundKernel_nonneg D t p) (eqGroundKernel_nonneg D s p)
  -- Compute Tonelli lintegral: integrate τ first, then k
  have hInner : ∀ k : Vec3, k ≠ 0 →
      (∫⁻ τ : ℝ, ENNReal.ofReal (eqGroundKernel D t (k, τ) * eqGroundKernel D s (k, τ))) =
      ENNReal.ofReal ((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
        Real.exp (-normSq3 k) * Real.exp (-(D * normSq3 k * |t - s|))) := by
    intro k hk
    have hq : 0 < normSq3 k := normSq3_pos_of_ne_zero_eq hk
    have hr : 0 < D * normSq3 k := mul_pos hD hq
    have hEqτ : (fun τ : ℝ => ENNReal.ofReal (eqGroundKernel D t (k, τ) * eqGroundKernel D s (k, τ))) =
        (Set.Iic (min t s)).indicator (fun τ =>
          ENNReal.ofReal (((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
            Real.exp (-normSq3 k)) *
            ((2 * (D * normSq3 k)) * Real.exp (-(D * normSq3 k * (t + s - 2 * τ)))))) := by
      funext τ
      by_cases hτ : τ ≤ min t s
      · have ht : τ ≤ t := le_trans hτ (min_le_left _ _)
        have hs : τ ≤ s := le_trans hτ (min_le_right _ _)
        rw [Set.indicator_of_mem (Set.mem_Iic.mpr hτ)]
        unfold eqGroundKernel
        simp only [ht, hs, ↓reduceIte]
        congr 1
        have hsqC : (1 / Real.sqrt thermalHeatCapacity) * (1 / Real.sqrt thermalHeatCapacity) =
            1 / thermalHeatCapacity := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt hc_pos.le]
        have hsqPi : Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) =
            Real.pi ^ (-(3 : ℝ) / 2) := by
          rw [← Real.rpow_add Real.pi_pos]; congr 1; norm_num
        have hsqE : Real.exp (-(normSq3 k / 2)) * Real.exp (-(normSq3 k / 2)) =
            Real.exp (-normSq3 k) := by
          rw [← Real.exp_add]; congr 1; ring
        have hsqR : Real.sqrt (2 * D * normSq3 k) * Real.sqrt (2 * D * normSq3 k) =
            2 * (D * normSq3 k) := by
          rw [Real.mul_self_sqrt (by positivity)]; ring
        have hsqT : Real.exp (-(D * normSq3 k * (t - τ))) * Real.exp (-(D * normSq3 k * (s - τ))) =
            Real.exp (-(D * normSq3 k * (t + s - 2 * τ))) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (1 / Real.sqrt thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 4) *
              Real.exp (-(normSq3 k / 2)) * Real.sqrt (2 * D * normSq3 k) *
              Real.exp (-(D * normSq3 k * (t - τ))) *
              ((1 / Real.sqrt thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 4) *
              Real.exp (-(normSq3 k / 2)) * Real.sqrt (2 * D * normSq3 k) *
              Real.exp (-(D * normSq3 k * (s - τ))))
            = ((1 / Real.sqrt thermalHeatCapacity) * (1 / Real.sqrt thermalHeatCapacity)) *
              (Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4)) *
              (Real.exp (-(normSq3 k / 2)) * Real.exp (-(normSq3 k / 2))) *
              (Real.sqrt (2 * D * normSq3 k) * Real.sqrt (2 * D * normSq3 k)) *
              (Real.exp (-(D * normSq3 k * (t - τ))) * Real.exp (-(D * normSq3 k * (s - τ)))) := by ring
          _ = _ := by rw [hsqC, hsqPi, hsqE, hsqR, hsqT]; ring
      · rw [Set.indicator_of_notMem (by simpa using hτ)]
        have hnot : ¬ τ ≤ t ∨ ¬ τ ≤ s := by
          by_contra hall; push Not at hall; exact hτ (le_min hall.1 hall.2)
        unfold eqGroundKernel
        rcases hnot with ht | hs
        · simp [ht]
        · simp [hs]
    rw [hEqτ, lintegral_indicator measurableSet_Iic]
    have hIic := integral_Iic_exp_two_rate_eq (u := t) (v := s) hr
    have hPrefNN : 0 ≤ (1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-normSq3 k) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg Real.pi_pos.le _)) (Real.exp_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hIic.1.const_mul _)
      (ae_of_all _ fun _ => mul_nonneg hPrefNN (by positivity)),
      integral_const_mul, hIic.2]
  have hAeNe : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by
    rw [ae_iff]; simp
  have hTonelli : (∫⁻ p : Vec3 × ℝ, ENNReal.ofReal (eqGroundKernel D t p * eqGroundKernel D s p) ∂μP) =
      ENNReal.ofReal (eqGroundTempCov D t s) := by
    dsimp only [μP]
    rw [lintegral_prod (f := fun p : Vec3 × ℝ => ENNReal.ofReal (eqGroundKernel D t p * eqGroundKernel D s p))
      (ENNReal.measurable_ofReal.comp hProdMeas).aemeasurable]
    have hSpec := eqGroundTempCov_spectral_identity hD t s
    have hAeEq : (fun k : Vec3 =>
        ∫⁻ τ : ℝ, ENNReal.ofReal (eqGroundKernel D t (k, τ) * eqGroundKernel D s (k, τ))) =ᵐ[volume]
        fun k : Vec3 => ENNReal.ofReal ((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
          Real.exp (-normSq3 k) * Real.exp (-(D * normSq3 k * |t - s|))) := by
      filter_upwards [hAeNe] with k hk using hInner k hk
    rw [lintegral_congr_ae hAeEq,
      ← ofReal_integral_eq_lintegral_ofReal hSpec.1
        (ae_of_all _ fun k => mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg Real.pi_pos.le _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)),
      hSpec.2]
  have hInt : Integrable (fun p : Vec3 × ℝ => eqGroundKernel D t p * eqGroundKernel D s p) μP := by
    refine ⟨hProdMeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hProdNN), hTonelli]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  have hEqOf := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hProdNN)
  rw [hTonelli] at hEqOf
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hProdNN) (eqGroundTempCov_nonneg hD t s)).mp hEqOf

lemma eqGroundKernel_memLp {D : ℝ} (hD : 0 < D) (t : ℝ) :
    MemLp (eqGroundKernel D t) 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
  have hInt := (eqGroundKernel_inner_exact hD t t).1
  refine (memLp_two_iff_integrable_sq (eqGroundKernel_measurable D t).aestronglyMeasurable).mpr ?_
  simpa only [sq] using hInt

noncomputable def eqGroundFeatureL2 (D : ℝ) (hD : 0 < D) (t : ℝ) :
    Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) :=
  (eqGroundKernel_memLp hD t).toLp (eqGroundKernel D t)

private lemma eqGroundFeatureL2_inner {D : ℝ} (hD : 0 < D) (t s : ℝ) :
    inner ℝ (eqGroundFeatureL2 D hD t) (eqGroundFeatureL2 D hD s) = eqGroundTempCov D t s := by
  rw [L2.inner_def]
  have h1 := (eqGroundKernel_memLp hD t).coeFn_toLp
  have h2 := (eqGroundKernel_memLp hD s).coeFn_toLp
  have hAe : (fun p => inner ℝ ((eqGroundFeatureL2 D hD t) p) ((eqGroundFeatureL2 D hD s) p)) =ᵐ[
      (volume : Measure Vec3).prod (volume : Measure ℝ)]
      fun p => eqGroundKernel D t p * eqGroundKernel D s p := by
    filter_upwards [h1, h2] with p hp1 hp2
    dsimp only [eqGroundFeatureL2]
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hAe, (eqGroundKernel_inner_exact hD t s).2]

private lemma eqGroundFeatureL2_sub_norm_sq {D : ℝ} (hD : 0 < D) (t s : ℝ) :
    ‖eqGroundFeatureL2 D hD t - eqGroundFeatureL2 D hD s‖ ^ 2 =
      2 * (eqGroundTempCov D 0 0 - eqGroundTempCov D t s) := by
  rw [norm_sub_sq_real]
  have h1 : ‖eqGroundFeatureL2 D hD t‖ ^ 2 = eqGroundTempCov D 0 0 := by
    rw [← real_inner_self_eq_norm_sq, eqGroundFeatureL2_inner hD t t,
      eqGroundTempCov_diag, eqGroundTempCov_diag]
  have h2 : ‖eqGroundFeatureL2 D hD s‖ ^ 2 = eqGroundTempCov D 0 0 := by
    rw [← real_inner_self_eq_norm_sq, eqGroundFeatureL2_inner hD s s,
      eqGroundTempCov_diag, eqGroundTempCov_diag]
  rw [eqGroundFeatureL2_inner hD t s, h1, h2]; ring

private lemma eqGroundFeatureL2_sub_norm_sq_le {D : ℝ} (hD : 0 < D) (t s : ℝ) :
    ‖eqGroundFeatureL2 D hD t - eqGroundFeatureL2 D hD s‖ ^ 2 ≤
      (3 * D / thermalHeatCapacity) * |t - s| := by
  rw [eqGroundFeatureL2_sub_norm_sq hD t s]
  unfold eqGroundTempCov
  simp only [sub_self, abs_zero, mul_zero, add_zero, Real.one_rpow, mul_one]
  have hc : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  have h1 := one_sub_rpow_neg_three_halves_le (mul_nonneg hD.le (abs_nonneg (t - s)))
  have hEq : 2 * (1 / thermalHeatCapacity - 1 / thermalHeatCapacity * (1 + D * |t - s|) ^ (-(3 : ℝ) / 2)) =
      (2 / thermalHeatCapacity) * (1 - (1 + D * |t - s|) ^ (-(3 : ℝ) / 2)) := by ring
  rw [hEq]
  calc (2 / thermalHeatCapacity) * (1 - (1 + D * |t - s|) ^ (-(3 : ℝ) / 2))
      ≤ (2 / thermalHeatCapacity) * ((3 / 2 : ℝ) * (D * |t - s|)) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_two hc.le)
    _ = (3 * D / thermalHeatCapacity) * |t - s| := by ring

private lemma eqGroundBlockKernel_sq_exact {D a b : ℝ} (hD : 0 < D) (hab : a ≤ b) :
    Integrable (fun p : Vec3 × ℝ => eqGroundBlockKernel D a b p * eqGroundBlockKernel D a b p)
      ((volume : Measure Vec3).prod (volume : Measure ℝ)) ∧
    (∫ p : Vec3 × ℝ, eqGroundBlockKernel D a b p * eqGroundBlockKernel D a b p
      ∂((volume : Measure Vec3).prod (volume : Measure ℝ))) =
      (3 * D / thermalHeatCapacity) * (b - a) := by
  set μP : Measure (Vec3 × ℝ) := (volume : Measure Vec3).prod (volume : Measure ℝ)
  have hc_pos : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  have hEq : (fun p : Vec3 × ℝ => eqGroundBlockKernel D a b p * eqGroundBlockKernel D a b p) =
      fun p => ((2 * D / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
          Real.exp (-normSq3 p.1) * normSq3 p.1) *
        (if a < p.2 ∧ p.2 ≤ b then (1 : ℝ) else 0) := by
    funext p
    unfold eqGroundBlockKernel
    split_ifs with h
    · have hsqC : (1 / Real.sqrt thermalHeatCapacity) * (1 / Real.sqrt thermalHeatCapacity) =
          1 / thermalHeatCapacity := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hc_pos.le]
      have hsqPi : Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) =
          Real.pi ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_add Real.pi_pos]; congr 1; norm_num
      have hsqE : Real.exp (-(normSq3 p.1 / 2)) * Real.exp (-(normSq3 p.1 / 2)) =
          Real.exp (-normSq3 p.1) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsqR : Real.sqrt (2 * D * normSq3 p.1) * Real.sqrt (2 * D * normSq3 p.1) =
          2 * D * normSq3 p.1 :=
        Real.mul_self_sqrt (mul_nonneg (by positivity) (normSq3_nonneg_eq p.1))
      calc (1 / Real.sqrt thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 4) *
            Real.exp (-(normSq3 p.1 / 2)) * Real.sqrt (2 * D * normSq3 p.1) *
            ((1 / Real.sqrt thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 4) *
            Real.exp (-(normSq3 p.1 / 2)) * Real.sqrt (2 * D * normSq3 p.1))
          = ((1 / Real.sqrt thermalHeatCapacity) * (1 / Real.sqrt thermalHeatCapacity)) *
            (Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4)) *
            (Real.exp (-(normSq3 p.1 / 2)) * Real.exp (-(normSq3 p.1 / 2))) *
            (Real.sqrt (2 * D * normSq3 p.1) * Real.sqrt (2 * D * normSq3 p.1)) := by ring
        _ = _ := by rw [hsqC, hsqPi, hsqE, hsqR]; ring
    · simp
  have hSpec := integral_normSq3_spectral_eq
  have h1Int : Integrable (fun k : Vec3 => (2 * D / thermalHeatCapacity) *
      Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-normSq3 k) * normSq3 k) volume := by
    have hE : (fun k : Vec3 => (2 * D / thermalHeatCapacity) *
        Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-normSq3 k) * normSq3 k) =
        fun k => (2 * D / thermalHeatCapacity) *
          (Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-normSq3 k) * normSq3 k) := by
      funext k; ring
    rw [hE]; exact hSpec.1.const_mul _
  have h2Int : Integrable (fun τ : ℝ => if a < τ ∧ τ ≤ b then (1 : ℝ) else 0) volume := by
    have hInd : (fun τ : ℝ => if a < τ ∧ τ ≤ b then (1 : ℝ) else 0) =
        (Set.Ioc a b).indicator (fun _ => (1 : ℝ)) := by
      funext τ; simp [Set.indicator, Set.mem_Ioc]
    rw [hInd]
    exact integrable_indicator_iff measurableSet_Ioc |>.mpr
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  rw [hEq]
  refine ⟨h1Int.mul_prod h2Int, ?_⟩
  dsimp only [μP]
  rw [integral_prod_mul (f := fun k : Vec3 => (2 * D / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
      Real.exp (-normSq3 k) * normSq3 k) (g := fun τ : ℝ => if a < τ ∧ τ ≤ b then (1 : ℝ) else 0)]
  have hVal1 : (∫ k : Vec3, (2 * D / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
      Real.exp (-normSq3 k) * normSq3 k) = 3 * D / thermalHeatCapacity := by
    have hE : (fun k : Vec3 => (2 * D / thermalHeatCapacity) *
        Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-normSq3 k) * normSq3 k) =
        fun k => (2 * D / thermalHeatCapacity) *
          (Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-normSq3 k) * normSq3 k) := by
      funext k; ring
    rw [hE, integral_const_mul, hSpec.2]; ring
  have hVal2 : (∫ τ : ℝ, if a < τ ∧ τ ≤ b then (1 : ℝ) else 0) = b - a := by
    have hInd : (fun τ : ℝ => if a < τ ∧ τ ≤ b then (1 : ℝ) else 0) =
        (Set.Ioc a b).indicator (fun _ => (1 : ℝ)) := by
      funext τ; simp [Set.indicator, Set.mem_Ioc]
    rw [hInd, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab)]
  rw [hVal1, hVal2]

private lemma eqGroundBlockKernel_memLp {D a b : ℝ} (hD : 0 < D) (hab : a ≤ b) :
    MemLp (eqGroundBlockKernel D a b) 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) := by
  have hInt := (eqGroundBlockKernel_sq_exact hD hab).1
  refine (memLp_two_iff_integrable_sq (eqGroundBlockKernel_measurable D a b).aestronglyMeasurable).mpr ?_
  simpa only [sq] using hInt

private noncomputable def eqGroundBlockL2 (D : ℝ) (hD : 0 < D) {a b : ℝ} (hab : a ≤ b) :
    Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) :=
  (eqGroundBlockKernel_memLp hD hab).toLp (eqGroundBlockKernel D a b)

private lemma eqGroundBlockL2_norm_sq {D a b : ℝ} (hD : 0 < D) (hab : a ≤ b) :
    inner ℝ (eqGroundBlockL2 D hD hab) (eqGroundBlockL2 D hD hab) =
      (3 * D / thermalHeatCapacity) * (b - a) := by
  rw [L2.inner_def]
  have h1 := (eqGroundBlockKernel_memLp hD hab).coeFn_toLp
  have hAe : (fun p => inner ℝ ((eqGroundBlockL2 D hD hab) p) ((eqGroundBlockL2 D hD hab) p)) =ᵐ[
      (volume : Measure Vec3).prod (volume : Measure ℝ)]
      fun p => eqGroundBlockKernel D a b p * eqGroundBlockKernel D a b p := by
    filter_upwards [h1] with p hp
    dsimp only [eqGroundBlockL2]
    rw [hp, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae hAe, (eqGroundBlockKernel_sq_exact hD hab).2]

private lemma eqGroundBlockL2_orth_of_disjoint {D a₁ b₁ a₂ b₂ : ℝ} (hD : 0 < D)
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (hDisj : b₁ ≤ a₂ ∨ b₂ ≤ a₁) :
    inner ℝ (eqGroundBlockL2 D hD h1) (eqGroundBlockL2 D hD h2) = 0 := by
  rw [L2.inner_def]
  have hcoe1 := (eqGroundBlockKernel_memLp hD h1).coeFn_toLp
  have hcoe2 := (eqGroundBlockKernel_memLp hD h2).coeFn_toLp
  have hAe : (fun p => inner ℝ ((eqGroundBlockL2 D hD h1) p) ((eqGroundBlockL2 D hD h2) p)) =ᵐ[
      (volume : Measure Vec3).prod (volume : Measure ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [hcoe1, hcoe2] with p hp1 hp2
    dsimp only [eqGroundBlockL2]
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial]
    unfold eqGroundBlockKernel
    split_ifs with ha hb
    · exfalso; rcases hDisj with hd | hd <;> linarith [ha.1, ha.2, hb.1, hb.2]
    · ring
    · ring
    · ring
  rw [integral_congr_ae hAe, integral_zero]

private lemma eqGroundBlockL2_inner_inc {D a b : ℝ} (hD : 0 < D) (hab : a ≤ b) :
    inner ℝ (eqGroundBlockL2 D hD hab) (eqGroundFeatureL2 D hD b - eqGroundFeatureL2 D hD a) =
      2 * (eqGroundTempCov D 0 0 - eqGroundTempCov D b a) := by
  set μP : Measure (Vec3 × ℝ) := (volume : Measure Vec3).prod (volume : Measure ℝ)
  have hc_pos : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  -- The block kernel vanishes for τ ≤ a, so its inner product with Φ(a) is 0
  have hOrthA : inner ℝ (eqGroundBlockL2 D hD hab) (eqGroundFeatureL2 D hD a) = 0 := by
    rw [L2.inner_def]
    have h1 := (eqGroundBlockKernel_memLp hD hab).coeFn_toLp
    have h2 := (eqGroundKernel_memLp hD a).coeFn_toLp
    have hAe : (fun p => inner ℝ ((eqGroundBlockL2 D hD hab) p) ((eqGroundFeatureL2 D hD a) p)) =ᵐ[μP]
        fun _ => (0 : ℝ) := by
      filter_upwards [h1, h2] with p hp1 hp2
      dsimp only [eqGroundBlockL2, eqGroundFeatureL2]
      rw [hp1, hp2, RCLike.inner_apply, conj_trivial]
      unfold eqGroundBlockKernel eqGroundKernel
      by_cases h1' : a < p.2 ∧ p.2 ≤ b <;> by_cases h2' : p.2 ≤ a
      · exfalso; linarith [h1'.1]
      · simp [h1', h2']
      · simp [h1', h2']
      · simp [h1', h2']
    rw [integral_congr_ae hAe, integral_zero]
  rw [inner_sub_right, hOrthA, sub_zero, L2.inner_def]
  have h1 := (eqGroundBlockKernel_memLp hD hab).coeFn_toLp
  have h2 := (eqGroundKernel_memLp hD b).coeFn_toLp
  have hAe : (fun p => inner ℝ ((eqGroundBlockL2 D hD hab) p) ((eqGroundFeatureL2 D hD b) p)) =ᵐ[μP]
      fun p => eqGroundBlockKernel D a b p * eqGroundKernel D b p := by
    filter_upwards [h1, h2] with p hp1 hp2
    dsimp only [eqGroundBlockL2, eqGroundFeatureL2]
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hAe]
  have hProdMeas : Measurable (fun p : Vec3 × ℝ => eqGroundBlockKernel D a b p * eqGroundKernel D b p) :=
    (eqGroundBlockKernel_measurable D a b).mul (eqGroundKernel_measurable D b)
  have hProdNN : ∀ p : Vec3 × ℝ, 0 ≤ eqGroundBlockKernel D a b p * eqGroundKernel D b p := fun p =>
    mul_nonneg (eqGroundBlockKernel_nonneg D a b p) (eqGroundKernel_nonneg D b p)
  have hProdInt : Integrable (fun p : Vec3 × ℝ => eqGroundBlockKernel D a b p * eqGroundKernel D b p) μP := by
    have hL2 := ((eqGroundBlockKernel_memLp hD hab).integrable_mul (eqGroundKernel_memLp hD b))
    exact hL2
  have hInnerK : ∀ k : Vec3, k ≠ 0 →
      (∫⁻ τ : ℝ, ENNReal.ofReal (eqGroundBlockKernel D a b (k, τ) * eqGroundKernel D b (k, τ))) =
      ENNReal.ofReal (2 * ((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
        Real.exp (-normSq3 k) * (1 - Real.exp (-(D * normSq3 k * (b - a)))))) := by
    intro k hk
    have hq : 0 < normSq3 k := normSq3_pos_of_ne_zero_eq hk
    have hr : 0 < D * normSq3 k := mul_pos hD hq
    have hEqτ : (fun τ : ℝ => ENNReal.ofReal (eqGroundBlockKernel D a b (k, τ) * eqGroundKernel D b (k, τ))) =
        (Set.Ioc a b).indicator (fun τ =>
          ENNReal.ofReal (((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
            Real.exp (-normSq3 k)) *
            ((2 * (D * normSq3 k)) * Real.exp (-(D * normSq3 k * (b - τ)))))) := by
      funext τ
      by_cases hτ : a < τ ∧ τ ≤ b
      · rw [Set.indicator_of_mem (show τ ∈ Set.Ioc a b from hτ)]
        unfold eqGroundBlockKernel eqGroundKernel
        simp only [hτ, and_self, ↓reduceIte]
        congr 1
        have hsqC : (1 / Real.sqrt thermalHeatCapacity) * (1 / Real.sqrt thermalHeatCapacity) =
            1 / thermalHeatCapacity := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt hc_pos.le]
        have hsqPi : Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4) =
            Real.pi ^ (-(3 : ℝ) / 2) := by
          rw [← Real.rpow_add Real.pi_pos]; congr 1; norm_num
        have hsqE : Real.exp (-(normSq3 k / 2)) * Real.exp (-(normSq3 k / 2)) =
            Real.exp (-normSq3 k) := by
          rw [← Real.exp_add]; congr 1; ring
        have hsqR : Real.sqrt (2 * D * normSq3 k) * Real.sqrt (2 * D * normSq3 k) =
            2 * (D * normSq3 k) := by
          rw [Real.mul_self_sqrt (by positivity)]; ring
        calc (1 / Real.sqrt thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 4) *
              Real.exp (-(normSq3 k / 2)) * Real.sqrt (2 * D * normSq3 k) *
              ((1 / Real.sqrt thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 4) *
              Real.exp (-(normSq3 k / 2)) * Real.sqrt (2 * D * normSq3 k) *
              Real.exp (-(D * normSq3 k * (b - τ))))
            = ((1 / Real.sqrt thermalHeatCapacity) * (1 / Real.sqrt thermalHeatCapacity)) *
              (Real.pi ^ (-(3 : ℝ) / 4) * Real.pi ^ (-(3 : ℝ) / 4)) *
              (Real.exp (-(normSq3 k / 2)) * Real.exp (-(normSq3 k / 2))) *
              (Real.sqrt (2 * D * normSq3 k) * Real.sqrt (2 * D * normSq3 k)) *
              Real.exp (-(D * normSq3 k * (b - τ))) := by ring
          _ = _ := by rw [hsqC, hsqPi, hsqE, hsqR]; ring
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioc] using hτ)]
        unfold eqGroundBlockKernel
        simp [hτ]
    rw [hEqτ, lintegral_indicator measurableSet_Ioc]
    have hIntIoc : IntegrableOn (fun τ : ℝ =>
        ((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-normSq3 k)) *
        ((2 * (D * normSq3 k)) * Real.exp (-(D * normSq3 k * (b - τ))))) (Set.Ioc a b) :=
      ((by fun_prop : Continuous fun τ : ℝ =>
        ((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) * Real.exp (-normSq3 k)) *
        ((2 * (D * normSq3 k)) * Real.exp (-(D * normSq3 k * (b - τ))))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hIntIoc
        (ae_of_all _ fun _ => mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg Real.pi_pos.le _)) (Real.exp_nonneg _)) (by positivity)),
      integral_const_mul, integral_Ioc_exp_block hr hab]
    congr 1; ring
  have hAeNe : ∀ᵐ k : Vec3 ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  have hSpec0 := eqGroundTempCov_spectral_identity hD 0 0
  have hSpecBA := eqGroundTempCov_spectral_identity hD b a
  have hTonelli : (∫⁻ p : Vec3 × ℝ, ENNReal.ofReal (eqGroundBlockKernel D a b p * eqGroundKernel D b p) ∂μP) =
      ENNReal.ofReal (2 * (eqGroundTempCov D 0 0 - eqGroundTempCov D b a)) := by
    dsimp only [μP]
    rw [lintegral_prod (f := fun p : Vec3 × ℝ => ENNReal.ofReal (eqGroundBlockKernel D a b p * eqGroundKernel D b p))
      (ENNReal.measurable_ofReal.comp hProdMeas).aemeasurable]
    have hAeEq : (fun k : Vec3 =>
        ∫⁻ τ : ℝ, ENNReal.ofReal (eqGroundBlockKernel D a b (k, τ) * eqGroundKernel D b (k, τ))) =ᵐ[volume]
        fun k : Vec3 => ENNReal.ofReal (2 * ((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
          Real.exp (-normSq3 k) * (1 - Real.exp (-(D * normSq3 k * (b - a)))))) := by
      filter_upwards [hAeNe] with k hk using hInnerK k hk
    rw [lintegral_congr_ae hAeEq]
    have hDiffEq : (fun k : Vec3 => 2 * ((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
        Real.exp (-normSq3 k) * (1 - Real.exp (-(D * normSq3 k * (b - a)))))) =
        fun k => 2 * (((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
          Real.exp (-normSq3 k) * Real.exp (-(D * normSq3 k * |(0 : ℝ) - 0|))) -
          ((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
          Real.exp (-normSq3 k) * Real.exp (-(D * normSq3 k * |b - a|)))) := by
      funext k
      rw [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one,
        abs_of_nonneg (sub_nonneg.mpr hab)]
      ring
    have hNN : ∀ k : Vec3, 0 ≤ 2 * ((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
        Real.exp (-normSq3 k) * (1 - Real.exp (-(D * normSq3 k * (b - a))))) := fun k => by
      have hexp : Real.exp (-(D * normSq3 k * (b - a))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (mul_nonneg hD.le (normSq3_nonneg_eq k)) (sub_nonneg.mpr hab)])
      exact mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg Real.pi_pos.le _)) (Real.exp_nonneg _)) (by linarith))
    have hIntK : Integrable (fun k : Vec3 => 2 * ((1 / thermalHeatCapacity) * Real.pi ^ (-(3 : ℝ) / 2) *
        Real.exp (-normSq3 k) * (1 - Real.exp (-(D * normSq3 k * (b - a)))))) volume := by
      rw [hDiffEq]; exact (hSpec0.1.sub hSpecBA.1).const_mul 2
    rw [← ofReal_integral_eq_lintegral_ofReal hIntK (ae_of_all _ hNN), hDiffEq,
      integral_const_mul, integral_sub hSpec0.1 hSpecBA.1, hSpec0.2, hSpecBA.2]
  have hEqOf := ofReal_integral_eq_lintegral_ofReal hProdInt (ae_of_all _ hProdNN)
  rw [hTonelli] at hEqOf
  have hRHS_nn : 0 ≤ 2 * (eqGroundTempCov D 0 0 - eqGroundTempCov D b a) := by
    linarith [eqGroundTempCov_le_diag hD b a]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hProdNN) hRHS_nn).mp hEqOf

/-- The remainder of an increment after its block is taken off:
`‖(Φ_D(b) - Φ_D(a)) - β_D(a, b)‖² ≤ (15 D² / (4 c)) (b - a)²`. -/
private lemma eqGroundResidualL2_norm_sq_le {D a b : ℝ} (hD : 0 < D) (hab : a ≤ b) :
    ‖(eqGroundFeatureL2 D hD b - eqGroundFeatureL2 D hD a) - eqGroundBlockL2 D hD hab‖ ^ 2 ≤
      (15 * D ^ 2 / (4 * thermalHeatCapacity)) * (b - a) ^ 2 := by
  rw [norm_sub_sq_real, eqGroundFeatureL2_sub_norm_sq hD b a,
    real_inner_comm (eqGroundBlockL2 D hD hab),
    eqGroundBlockL2_inner_inc hD hab, ← real_inner_self_eq_norm_sq (eqGroundBlockL2 D hD hab),
    eqGroundBlockL2_norm_sq hD hab]
  have hSimpl : 2 * (eqGroundTempCov D 0 0 - eqGroundTempCov D b a) -
      2 * (2 * (eqGroundTempCov D 0 0 - eqGroundTempCov D b a)) +
      3 * D / thermalHeatCapacity * (b - a) =
      (2 / thermalHeatCapacity) *
        ((3 / 2 : ℝ) * (D * (b - a)) - (1 - (1 + D * (b - a)) ^ (-(3 : ℝ) / 2))) := by
    unfold eqGroundTempCov
    rw [sub_self, abs_zero, mul_zero, add_zero, Real.one_rpow, mul_one,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    ring
  rw [hSimpl]
  have hRes := residual_rpow_neg_three_halves_le (mul_nonneg hD.le (sub_nonneg.mpr hab))
  have hc_pos : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
  calc (2 / thermalHeatCapacity) *
        ((3 / 2 : ℝ) * (D * (b - a)) - (1 - (1 + D * (b - a)) ^ (-(3 : ℝ) / 2)))
      ≤ (2 / thermalHeatCapacity) * ((15 / 8 : ℝ) * (D * (b - a)) ^ 2) :=
        mul_le_mul_of_nonneg_left hRes (by positivity)
    _ = (15 * D ^ 2 / (4 * thermalHeatCapacity)) * (b - a) ^ 2 := by ring

/-! ### Coordinates in a countable orthonormal basis, and Gaussian series on `stdGaussianSeqMeasure` -/

private lemma countable_of_hilbertBasis_secondCountable_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] {w : Type*} (b : HilbertBasis w ℝ E) :
    Countable w := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense E
  have hpick : ∀ i : w, ∃ x ∈ s, dist x (b i) < 1 / 2 := fun i => by
    have hne : (Metric.ball (b i) (1 / 2) ∩ s).Nonempty :=
      hs_dense.inter_open_nonempty _ Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
    rcases hne with ⟨x, hxB, hxs⟩
    exact ⟨x, hxs, Metric.mem_ball.mp hxB⟩
  choose f hfs hfdist using hpick
  have hinj : Function.Injective (fun i : w => (⟨f i, hfs i⟩ : s)) := by
    intro i j hij
    have hfeq : f i = f j := congrArg Subtype.val hij
    by_contra hne
    have hdist : dist (b i) (b j) = Real.sqrt 2 := by
      rw [dist_eq_norm]
      have hsq : ‖b i - b j‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hne]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg (b i - b j)), hsq]
    have htri : dist (b i) (b j) ≤ dist (b i) (f i) + dist (f i) (b j) := dist_triangle _ _ _
    rw [dist_comm (b i) (f i), hfeq] at htri
    have hlt : dist (b i) (b j) < 1 := by linarith [hfdist i, hfdist j, hfeq ▸ hfdist i]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith [hdist, hlt, h1]
  have : Countable s := hs_count.to_subtype
  exact Function.Injective.countable hinj

lemma exists_hilbert_coord_map_L2 :
    ∃ coord : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) → ℕ → ℝ,
      (∀ x y, HasSum (fun n => coord x n * coord y n) (inner ℝ x y)) ∧
      (∀ x y n, coord (x + y) n = coord x n + coord y n) ∧
      (∀ x y n, coord (x - y) n = coord x n - coord y n) ∧
      (∀ (c : ℝ) x n, coord (c • x) n = c * coord x n) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ))) :=
    inferInstance
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)))
  have : Countable w := countable_of_hilbertBasis_secondCountable_eq b
  let : Encodable w := Encodable.ofCountable w
  let coord : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) → ℕ → ℝ := fun x n =>
    match Encodable.decode₂ w n with
    | some i => inner ℝ (b i) x
    | none => 0
  refine ⟨coord, ?_, ?_, ?_, ?_⟩
  · intro x y
    have hBase : HasSum (fun i : w => inner ℝ (b i) x * inner ℝ (b i) y) (inner ℝ x y) := by
      have h := b.hasSum_inner_mul_inner x y
      refine h.congr_fun fun i => ?_
      rw [real_inner_comm (b i) x]
    have hComp : (fun i : w => coord x (Encodable.encode i) * coord y (Encodable.encode i)) =
        fun i : w => inner ℝ (b i) x * inner ℝ (b i) y := by
      funext i; simp [coord, Encodable.decode₂_encode]
    rw [← hComp] at hBase
    refine (Function.Injective.hasSum_iff Encodable.encode_injective ?_).mp hBase
    intro n hn
    cases hdec : Encodable.decode₂ w n with
    | none => simp [coord, hdec]
    | some i => exfalso; apply hn; exact ⟨i, Encodable.decode₂_eq_some.mp hdec⟩
  · intro x y n; dsimp [coord]; cases Encodable.decode₂ w n <;> simp [inner_add_right]
  · intro x y n; dsimp [coord]; cases Encodable.decode₂ w n <;> simp [inner_sub_right]
  · intro c x n; dsimp [coord]; cases Encodable.decode₂ w n <;> simp [inner_smul_right]

private lemma eq_finsetSum_hasLaw (u : ℕ → ℝ) (s : Finset ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ∑ n ∈ s, u n * ω n)
      (gaussianReal 0 (NNReal.mk (∑ n ∈ s, (u n) ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      stdGaussianSeqMeasure := by
  have hMeas : Measurable (fun ω : ℕ → ℝ => ∑ n ∈ s, u n * ω n) :=
    Finset.measurable_sum s fun n _ => (measurable_const_mul (u n)).comp (measurable_pi_apply n)
  refine ⟨hMeas.aemeasurable, ?_⟩
  have _ : IsProbabilityMeasure (stdGaussianSeqMeasure.map (fun ω => ∑ n ∈ s, u n * ω n)) :=
    ⟨by rw [Measure.map_apply hMeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  set v : NNReal := NNReal.mk (∑ n ∈ s, (u n) ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have _ : IsProbabilityMeasure (gaussianReal 0 v) := inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [stdGaussianSeqMeasure_finsetSum_charFun s u t, charFun_gaussianReal]
  congr 1
  have hv : (v : ℂ) = ((∑ n ∈ s, (u n) ^ 2 : ℝ) : ℂ) := congrArg Complex.ofReal rfl
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [hv]; ring

private lemma integral_abs_le_sqrt_integral_sq_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf1 : Integrable (fun ω => |f ω|) μ) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ) :
    (∫ ω, |f ω| ∂μ) ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  have hv_nn : 0 ≤ ∫ ω, (f ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hQuad : ∀ t : ℝ, 0 ≤ t → 2 * t * (∫ ω, |f ω| ∂μ) ≤ (∫ ω, (f ω) ^ 2 ∂μ) + t ^ 2 := fun t _ => by
    have h12 : Integrable (fun ω => (f ω) ^ 2 + t ^ 2) μ := hf2.add (integrable_const (t ^ 2))
    have hnn : 0 ≤ ∫ ω, ((f ω) ^ 2 + t ^ 2 - (2 * t) * |f ω|) ∂μ :=
      integral_nonneg (μ := μ) fun ω =>
        show (0 : ℝ) ≤ (f ω) ^ 2 + t ^ 2 - (2 * t) * |f ω| by
          nlinarith [sq_nonneg (|f ω| - t), sq_abs (f ω)]
    rw [integral_sub h12 (hf1.const_mul (2 * t)),
      integral_add hf2 (integrable_const (t ^ 2)), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
    linarith
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · rw [← hv0, Real.sqrt_zero]
    by_contra hgt; push Not at hgt
    have h := hQuad (∫ ω, |f ω| ∂μ) hgt.le
    rw [← hv0, zero_add] at h
    nlinarith
  · have h := hQuad (Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ)) (Real.sqrt_nonneg _)
    have hsq : Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := Real.sq_sqrt hv_nn
    rw [hsq] at h
    have hpos : 0 < Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := Real.sqrt_pos.mpr hv_pos
    nlinarith

private lemma eq_finsetSum_abs_integral_le (u : ℕ → ℝ) (s : Finset ℕ) :
    Integrable (fun ω : ℕ → ℝ => |∑ n ∈ s, u n * ω n|) stdGaussianSeqMeasure ∧
    (∫ ω, |∑ n ∈ s, u n * ω n| ∂stdGaussianSeqMeasure) ≤ Real.sqrt (∑ n ∈ s, (u n) ^ 2) := by
  have hL := eq_finsetSum_hasLaw u s
  set v : ℝ≥0 := NNReal.mk (∑ n ∈ s, (u n) ^ 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hAbs : Integrable (fun ω : ℕ → ℝ => |∑ n ∈ s, u n * ω n|) stdGaussianSeqMeasure := by
    have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) :=
      ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl).norm
    rw [← hL.map_eq] at h1
    exact h1.comp_aemeasurable hL.aemeasurable
  have hSq : Integrable (fun ω : ℕ → ℝ => (∑ n ∈ s, u n * ω n) ^ 2) stdGaussianSeqMeasure := by
    have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
    rw [← hL.map_eq] at h1
    exact h1.comp_aemeasurable hL.aemeasurable
  have hSqVal : (∫ ω, (∑ n ∈ s, u n * ω n) ^ 2 ∂stdGaussianSeqMeasure) = ∑ n ∈ s, (u n) ^ 2 := by
    have hEq := integral_map hL.aemeasurable
      (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
    rw [hL.map_eq] at hEq
    have hVar := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at hVar
    have hInt0 : (∫ x : ℝ, x ∂gaussianReal 0 v) = 0 := integral_id_gaussianReal
    simp only [id_eq, hInt0, sub_zero] at hVar
    rw [← hEq, hVar]; rfl
  refine ⟨hAbs, ?_⟩
  have hcs := integral_abs_le_sqrt_integral_sq_eq stdGaussianSeqMeasure hAbs hSq
  rwa [hSqVal] at hcs

lemma exists_tail_lt_quarter_pow_eq {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2)) (k : ℕ) :
    ∃ N : ℕ, ∀ A B : ℕ, N ≤ A → A ≤ B →
      ∑ n ∈ Finset.Ico A B, (u n) ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
  have hTend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (u n) ^ 2) atTop
      (𝓝 (∑' n, (u n) ^ 2)) := hu.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hTend.cauchySeq) ((1 / 4 : ℝ) ^ k) (by positivity)
  refine ⟨N, fun A B hNA hAB => ?_⟩
  have hSumDiff : ∑ n ∈ Finset.Ico A B, (u n) ^ 2 =
      (∑ n ∈ Finset.range B, (u n) ^ 2) - (∑ n ∈ Finset.range A, (u n) ^ 2) := by
    have hsplit : Finset.range B = Finset.range A ∪ Finset.Ico A B := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun n hn1 hn2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hn1 hn2; omega)]; ring
  rw [hSumDiff]
  have hd := hN B (le_trans hNA hAB) A hNA
  rw [Real.dist_eq] at hd
  exact (le_abs_self _).trans hd.le

noncomputable def eqFastIdx (u : ℕ → ℝ) (hu : Summable (fun n => (u n) ^ 2)) (k : ℕ) : ℕ :=
  Classical.choose (exists_tail_lt_quarter_pow_eq hu k)

private lemma eqFastIdx_spec {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2)) (k A B : ℕ)
    (hA : eqFastIdx u hu k ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ico A B, (u n) ^ 2 ≤ (1 / 4 : ℝ) ^ k :=
  Classical.choose_spec (exists_tail_lt_quarter_pow_eq hu k) A B hA hAB

noncomputable def eqFastIdxMono (u : ℕ → ℝ) (hu : Summable (fun n => (u n) ^ 2)) : ℕ → ℕ
  | 0 => eqFastIdx u hu 0
  | k + 1 => max (eqFastIdxMono u hu k) (eqFastIdx u hu (k + 1))

private lemma eqFastIdxMono_ge {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2)) (k : ℕ) :
    eqFastIdx u hu k ≤ eqFastIdxMono u hu k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

private lemma eqFastIdxMono_le_succ {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2)) (k : ℕ) :
    eqFastIdxMono u hu k ≤ eqFastIdxMono u hu (k + 1) := le_max_left _ _

private lemma ae_summable_of_integral_abs_le_half_pow_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℕ → Ω → ℝ)
    (hF : ∀ k : ℕ, Integrable (fun ω => |F k ω|) μ ∧ (∫ ω, |F k ω| ∂μ) ≤ (1 / 2 : ℝ) ^ k) :
    ∀ᵐ ω ∂μ, Summable (fun k => |F k ω|) := by
  have hLsum : (∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal |F k ω| ∂μ) < ⊤ := by
    rw [lintegral_tsum (f := fun k ω => ENNReal.ofReal |F k ω|)
      (fun k => ENNReal.measurable_ofReal.comp_aemeasurable (hF k).1.aemeasurable)]
    have hEach : ∀ k : ℕ, (∫⁻ ω, ENNReal.ofReal |F k ω| ∂μ) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hF k).1 (ae_of_all _ fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hF k).2
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hEach) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  have hMeas : AEMeasurable (fun ω => ∑' k : ℕ, ENNReal.ofReal |F k ω|) μ :=
    AEMeasurable.tsum fun k => ENNReal.measurable_ofReal.comp_aemeasurable (hF k).1.aemeasurable
  filter_upwards [ae_lt_top' hMeas hLsum.ne] with ω hω
  have h := ENNReal.summable_toReal hω.ne
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h

open Classical in
noncomputable def eqGaussSum (u : ℕ → ℝ) (hu : Summable (fun n => (u n) ^ 2))
    (ω : ℕ → ℝ) : ℝ :=
  if h : ∃ y : ℝ, Tendsto (fun k => ∑ n ∈ Finset.range (eqFastIdxMono u hu k), u n * ω n) atTop (𝓝 y)
  then Classical.choose h else 0

private lemma eqGaussSum_tendsto_of_ge {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2))
    (M : ℕ → ℕ) (hM : ∀ k, eqFastIdxMono u hu k ≤ M k) :
    ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun k => ∑ n ∈ Finset.range (M k), u n * ω n) atTop (𝓝 (eqGaussSum u hu ω)) := by
  classical
  have hDiffIco : ∀ (A B : ℕ) (hAB : A ≤ B) (k : ℕ), eqFastIdx u hu k ≤ A →
      Integrable (fun ω : ℕ → ℝ =>
        |(∑ n ∈ Finset.range B, u n * ω n) - (∑ n ∈ Finset.range A, u n * ω n)|) stdGaussianSeqMeasure ∧
      (∫ ω, |(∑ n ∈ Finset.range B, u n * ω n) - (∑ n ∈ Finset.range A, u n * ω n)| ∂stdGaussianSeqMeasure) ≤
        (1 / 2 : ℝ) ^ k := by
    intro A B hAB k hA
    have hEq : (fun ω : ℕ → ℝ =>
        |(∑ n ∈ Finset.range B, u n * ω n) - (∑ n ∈ Finset.range A, u n * ω n)|) =
        fun ω => |∑ n ∈ Finset.Ico A B, u n * ω n| := by
      funext ω
      have hsplit : Finset.range B = Finset.range A ∪ Finset.Ico A B := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun n hn1 hn2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hn1 hn2; omega)]; congr 1; ring
    rw [hEq]
    obtain ⟨hInt, hLe⟩ := eq_finsetSum_abs_integral_le u (Finset.Ico A B)
    refine ⟨hInt, hLe.trans ?_⟩
    have hTail := eqFastIdx_spec hu k A B hA hAB
    have hSqrt : Real.sqrt ((1 / 4 : ℝ) ^ k) = (1 / 2 : ℝ) ^ k := by
      rw [show (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        Real.sqrt_sq (by positivity)]
    exact (Real.sqrt_le_sqrt hTail).trans_eq hSqrt
  have hSumm1 := ae_summable_of_integral_abs_le_half_pow_eq stdGaussianSeqMeasure
    (fun k ω => (∑ n ∈ Finset.range (eqFastIdxMono u hu (k + 1)), u n * ω n) -
      (∑ n ∈ Finset.range (eqFastIdxMono u hu k), u n * ω n))
    (fun k => hDiffIco _ _ (eqFastIdxMono_le_succ hu k) k (eqFastIdxMono_ge hu k))
  have hSumm2 := ae_summable_of_integral_abs_le_half_pow_eq stdGaussianSeqMeasure
    (fun k ω => (∑ n ∈ Finset.range (M k), u n * ω n) -
      (∑ n ∈ Finset.range (eqFastIdxMono u hu k), u n * ω n))
    (fun k => hDiffIco _ _ (hM k) k (eqFastIdxMono_ge hu k))
  filter_upwards [hSumm1, hSumm2] with ω hS1 hS2
  have hStep : ∀ k : ℕ, dist (∑ n ∈ Finset.range (eqFastIdxMono u hu k), u n * ω n)
      (∑ n ∈ Finset.range (eqFastIdxMono u hu (k + 1)), u n * ω n) ≤
      |(∑ n ∈ Finset.range (eqFastIdxMono u hu (k + 1)), u n * ω n) -
       (∑ n ∈ Finset.range (eqFastIdxMono u hu k), u n * ω n)| := fun k => by
    rw [dist_comm, Real.dist_eq]
  have hEx := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hStep hS1)
  have hBase : Tendsto (fun k => ∑ n ∈ Finset.range (eqFastIdxMono u hu k), u n * ω n) atTop
      (𝓝 (eqGaussSum u hu ω)) := by
    unfold eqGaussSum; rw [dite_eq_left hEx]; exact Classical.choose_spec hEx
  have hDiffZero : Tendsto (fun k =>
      (∑ n ∈ Finset.range (M k), u n * ω n) -
      (∑ n ∈ Finset.range (eqFastIdxMono u hu k), u n * ω n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hS2.tendsto_atTop_zero
  simpa using hBase.add hDiffZero

/-- Limits of centered Gaussian variables: if `Z_m ~ N(0, v_m)`, `Z_m → Z` almost everywhere, and `v_m → v`, then
`Z ~ N(0, v)`. -/
private lemma hasLaw_gaussianReal_of_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z_seq : ℕ → Ω → ℝ} {v_seq : ℕ → NNReal} {v : NNReal} {Z : Ω → ℝ}
    (hLaw : ∀ m, HasLaw (Z_seq m) (gaussianReal 0 (v_seq m)) μ)
    (hLim : ∀ᵐ ω ∂μ, Tendsto (fun m => Z_seq m ω) atTop (𝓝 (Z ω)))
    (hVarLim : Tendsto (fun m => (v_seq m : ℝ)) atTop (𝓝 (v : ℝ))) :
    HasLaw Z (gaussianReal 0 v) μ := by
  have hAEM : AEMeasurable Z μ :=
    aemeasurable_of_tendsto_metrizable_ae' (fun m => (hLaw m).aemeasurable) hLim
  refine ⟨hAEM, ?_⟩
  have _ : IsProbabilityMeasure (μ.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hAEM MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (gaussianReal 0 v) := inferInstance
  apply Measure.ext_of_charFun
  ext r
  have hLim1 : Tendsto (fun m => charFun (μ.map (Z_seq m)) r) atTop (𝓝 (charFun (gaussianReal 0 v) r)) := by
    have hEqM : ∀ m, charFun (μ.map (Z_seq m)) r =
        Complex.exp (-(((v_seq m : ℝ) : ℂ) * (r : ℂ) ^ 2 / 2)) := fun m => by
      rw [(hLaw m).map_eq, charFun_gaussianReal]; simp
    simp_rw [hEqM]
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    exact (Complex.continuous_exp.tendsto _).comp
      ((((Complex.continuous_ofReal.tendsto _).comp hVarLim).mul_const ((r : ℂ) ^ 2)).div_const 2).neg
  have hLim2 : Tendsto (fun m => charFun (μ.map (Z_seq m)) r) atTop (𝓝 (charFun (μ.map Z) r)) := by
    have hIntM : ∀ m, charFun (μ.map (Z_seq m)) r =
        ∫ ω, Complex.exp (((r * Z_seq m ω : ℝ) : ℂ) * Complex.I) ∂μ := fun m => by
      rw [charFun_apply_real, integral_map (hLaw m).aemeasurable
        (by fun_prop : Continuous fun x : ℝ => Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
      simp [Complex.ofReal_mul]
    have hIntZ : charFun (μ.map Z) r =
        ∫ ω, Complex.exp (((r * Z ω : ℝ) : ℂ) * Complex.I) ∂μ := by
      rw [charFun_apply_real, integral_map hAEM
        (by fun_prop : Continuous fun x : ℝ => Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable]
      simp [Complex.ofReal_mul]
    simp_rw [hIntM]
    rw [hIntZ]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
    · intro m
      exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)).measurable.comp_aemeasurable
        (hLaw m).aemeasurable).aestronglyMeasurable
    · intro m; exact ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hLim] with ω hω
      exact (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp (hω.const_mul r)).mul_const Complex.I)
  exact tendsto_nhds_unique hLim2 hLim1

private lemma eqGaussSum_hasLaw {u : ℕ → ℝ} (hu : Summable (fun n => (u n) ^ 2)) :
    HasLaw (eqGaussSum u hu)
      (gaussianReal 0 (NNReal.mk (∑' n, (u n) ^ 2) (tsum_nonneg fun _ => sq_nonneg _)))
      stdGaussianSeqMeasure := by
  have hConv := eqGaussSum_tendsto_of_ge hu (eqFastIdxMono u hu) (fun _ => le_rfl)
  have hVarLim : Tendsto (fun k : ℕ => ∑ n ∈ Finset.range (eqFastIdxMono u hu k), (u n) ^ 2) atTop
      (𝓝 (∑' n, (u n) ^ 2)) := by
    have hBase := hu.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1))) (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk => ?_⟩
    have hSub : ∑' n, (u n) ^ 2 - ∑ n ∈ Finset.range (eqFastIdxMono u hu k), (u n) ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
      have hLimDiff := hBase.sub (tendsto_const_nhds (x := ∑ n ∈ Finset.range (eqFastIdxMono u hu k), (u n) ^ 2))
      refine le_of_tendsto hLimDiff ?_
      filter_upwards [eventually_ge_atTop (eqFastIdxMono u hu k)] with B hB
      have hsplit : Finset.range B = Finset.range (eqFastIdxMono u hu k) ∪ Finset.Ico (eqFastIdxMono u hu k) B := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hEqD : (∑ n ∈ Finset.range B, (u n) ^ 2) - ∑ n ∈ Finset.range (eqFastIdxMono u hu k), (u n) ^ 2 =
          ∑ n ∈ Finset.Ico (eqFastIdxMono u hu k) B, (u n) ^ 2 := by
        rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun n hn1 hn2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at hn1 hn2; omega)]; ring
      rw [hEqD]; exact eqFastIdx_spec hu k _ B (eqFastIdxMono_ge hu k) hB
    have hLe : ∑ n ∈ Finset.range (eqFastIdxMono u hu k), (u n) ^ 2 ≤ ∑' n, (u n) ^ 2 :=
      hu.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hLe), neg_sub]
    have hlt := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
    linarith
  exact hasLaw_gaussianReal_of_tendsto_ae stdGaussianSeqMeasure
    (fun k => eq_finsetSum_hasLaw u (Finset.range (eqFastIdxMono u hu k))) hConv hVarLim

private lemma eqGaussSum_finset_sum {m : ℕ} (cs : Fin m → ℝ) (us : Fin m → ℕ → ℝ)
    (hus : ∀ i : Fin m, Summable (fun n => (us i n) ^ 2))
    (hSum : Summable (fun n => (∑ i : Fin m, cs i * us i n) ^ 2)) :
    eqGaussSum (fun n => ∑ i : Fin m, cs i * us i n) hSum =ᵐ[stdGaussianSeqMeasure]
      fun ω => ∑ i : Fin m, cs i * eqGaussSum (us i) (hus i) ω := by
  let M : ℕ → ℕ := fun k =>
    max (eqFastIdxMono (fun n => ∑ i : Fin m, cs i * us i n) hSum k)
      ((Finset.univ : Finset (Fin m)).sup (fun i => eqFastIdxMono (us i) (hus i) k))
  have hConvSum := eqGaussSum_tendsto_of_ge hSum M (fun k => le_max_left _ _)
  have hConvEach : ∀ i : Fin m, ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun k => ∑ n ∈ Finset.range (M k), us i n * ω n) atTop
        (𝓝 (eqGaussSum (us i) (hus i) ω)) := fun i =>
    eqGaussSum_tendsto_of_ge (hus i) M (fun k =>
      le_trans (Finset.le_sup (f := fun j => eqFastIdxMono (us j) (hus j) k) (Finset.mem_univ i))
        (le_max_right _ _))
  filter_upwards [hConvSum, ae_all_iff.mpr hConvEach] with ω hS hE
  have hLin : Tendsto (fun k => ∑ i : Fin m, cs i * ∑ n ∈ Finset.range (M k), us i n * ω n) atTop
      (𝓝 (∑ i : Fin m, cs i * eqGaussSum (us i) (hus i) ω)) :=
    tendsto_finsetSum Finset.univ fun i _ => (hE i).const_mul (cs i)
  have hEqK : ∀ k : ℕ,
      (∑ n ∈ Finset.range (M k), (∑ i : Fin m, cs i * us i n) * ω n) =
      ∑ i : Fin m, cs i * ∑ n ∈ Finset.range (M k), us i n * ω n := fun k => by
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  exact tendsto_nhds_unique (hS.congr hEqK) hLin

private lemma eqGaussSum_iIndepFun_of_orthogonal {m : ℕ}
    {us : Fin m → ℕ → ℝ} (hus : ∀ i : Fin m, Summable (fun n => (us i n) ^ 2))
    (hOrth : ∀ i j : Fin m, i ≠ j → ∑' n, us i n * us j n = 0) :
    ProbabilityTheory.iIndepFun (fun i => eqGaussSum (us i) (hus i)) stdGaussianSeqMeasure := by
  have hXmeas : ∀ i : Fin m, AEMeasurable (eqGaussSum (us i) (hus i)) stdGaussianSeqMeasure :=
    fun i => (eqGaussSum_hasLaw (hus i)).aemeasurable
  rw [ProbabilityTheory.iIndepFun_iff_charFunDual_pi hXmeas]
  intro L
  let cs : Fin m → ℝ := fun i => L (Pi.single i 1)
  have hL_eq : ∀ x : Fin m → ℝ, L x = ∑ i : Fin m, cs i * x i := by
    intro x
    have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hProdSumm : ∀ i j : Fin m, Summable (fun n => us i n * us j n) := by
    intro i j
    refine Summable.of_norm_bounded (g := fun n => ((us i n) ^ 2 + (us j n) ^ 2) / 2)
      (((hus i).add (hus j)).div_const 2) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|us i n| - |us j n|), sq_abs (us i n), sq_abs (us j n)]
  have hcSq_eq : ∀ n : ℕ, (∑ i : Fin m, cs i * us i n) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, (cs i * cs j) * (us i n * us j n) := fun n => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hcSumm : Summable (fun n => (∑ i : Fin m, cs i * us i n) ^ 2) := by
    simp_rw [hcSq_eq]
    exact summable_sum fun i _ => summable_sum fun j _ => (hProdSumm i j).mul_left _
  have hcTsum : (∑' n, (∑ i : Fin m, cs i * us i n) ^ 2) =
      ∑ i : Fin m, (cs i) ^ 2 * (∑' n, (us i n) ^ 2) := by
    simp_rw [hcSq_eq]
    rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => (hProdSumm i j).mul_left _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun j _ => (hProdSumm i j).mul_left _]
    rw [Finset.sum_eq_single i]
    · rw [tsum_mul_left]; simp_rw [← sq]
    · intro j _ hji; rw [tsum_mul_left, hOrth i j hji.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hMeasVec : AEMeasurable (fun ω i => eqGaussSum (us i) (hus i) ω) stdGaussianSeqMeasure :=
    aemeasurable_pi_iff.mpr hXmeas
  have hAeL : (fun ω => L (fun i => eqGaussSum (us i) (hus i) ω)) =ᵐ[stdGaussianSeqMeasure]
      eqGaussSum (fun n => ∑ i : Fin m, cs i * us i n) hcSumm := by
    filter_upwards [eqGaussSum_finset_sum cs us hus hcSumm] with ω hω
    rw [hL_eq, hω]
  have hLawL := (eqGaussSum_hasLaw hcSumm).congr hAeL
  rw [charFunDual_eq_charFun_map_one, AEMeasurable.map_map_of_aemeasurable
    L.continuous.measurable.aemeasurable hMeasVec]
  change charFun (stdGaussianSeqMeasure.map (fun ω => L (fun i => eqGaussSum (us i) (hus i) ω))) 1 = _
  let vc : NNReal := ⟨∑' n, (∑ i : Fin m, cs i * us i n) ^ 2, tsum_nonneg fun _ => sq_nonneg _⟩
  rw [hLawL.map_eq, charFun_gaussianReal]
  have hLHS : Complex.exp (((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - (vc : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2) =
      Complex.exp (-((∑ i : Fin m, (cs i) ^ 2 * (∑' n, (us i n) ^ 2) : ℝ) : ℂ) / 2) := by
    congr 1
    have hv : (vc : ℂ) = ((∑' n, (∑ i : Fin m, cs i * us i n) ^ 2 : ℝ) : ℂ) := congrArg Complex.ofReal rfl
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, one_pow, mul_one]
    rw [hv, hcTsum]; ring
  change Complex.exp (((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - (vc : ℂ) * ((1 : ℝ) : ℂ) ^ 2 / 2) = _
  rw [hLHS]
  have hRHS : ∀ i : Fin m,
      charFunDual (stdGaussianSeqMeasure.map (eqGaussSum (us i) (hus i)))
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℝ) i)) =
      Complex.exp (-(((cs i) ^ 2 * ∑' n, (us i n) ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    rw [charFunDual_eq_charFun_map_one, AEMeasurable.map_map_of_aemeasurable
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℝ) i)).continuous.measurable.aemeasurable
      (hXmeas i)]
    have hCompEq : ((L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℝ) i)) ∘
        eqGaussSum (us i) (hus i)) = (fun x : ℝ => cs i * x) ∘ eqGaussSum (us i) (hus i) := by
      funext ω
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, cs]
      have hsm : Pi.single i (eqGaussSum (us i) (hus i) ω) =
          eqGaussSum (us i) (hus i) ω • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
      rw [hsm, map_smul, smul_eq_mul, mul_comm]
    rw [hCompEq, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (cs i)).aemeasurable
      (hXmeas i), (eqGaussSum_hasLaw (hus i)).map_eq,
      gaussianReal_map_const_mul (cs i)]
    simp only [mul_zero]
    rw [charFun_gaussianReal]
    congr 1
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, one_pow, mul_one]
    have hvc : ((((NNReal.mk ((cs i) ^ 2) (sq_nonneg _) *
        NNReal.mk (∑' n, (us i n) ^ 2) (tsum_nonneg fun _ => sq_nonneg _) : NNReal) : ℝ) : ℂ)) =
        (((cs i) ^ 2 * ∑' n, (us i n) ^ 2 : ℝ) : ℂ) := rfl
    rw [hvc]; ring
  rw [Finset.prod_congr rfl fun i _ => hRHS i, ← Complex.exp_sum]
  congr 1; simp only [Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

/-! ### Dyadic hat interpolation on `[0, 5/4]`, and uniform convergence of the covariances -/

noncomputable def eqWinLen : ℝ := 5 / 4

lemma eqWinLen_pos : (0 : ℝ) < eqWinLen := by unfold eqWinLen; norm_num

noncomputable def eqDyadPt (m j : ℕ) : ℝ :=
  ((j : ℝ) / (2 : ℝ) ^ m) * eqWinLen

lemma eqDyadPt_mem (m : ℕ) {j : ℕ} (hj : j ≤ 2 ^ m) :
    eqDyadPt m j ∈ Set.Icc (0 : ℝ) eqWinLen := by
  unfold eqDyadPt
  refine ⟨mul_nonneg (by positivity) eqWinLen_pos.le, ?_⟩
  have hle : (j : ℝ) / (2 : ℝ) ^ m ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hj
  nlinarith [eqWinLen_pos]

noncomputable def eqDyadIcc (m j : ℕ) (hj : j ≤ 2 ^ m) : Set.Icc (0 : ℝ) eqWinLen :=
  ⟨eqDyadPt m j, eqDyadPt_mem m hj⟩

def eqHat1D (x : ℝ) : ℝ := max 0 (1 - |x|)

private lemma eqHat1D_nonneg (x : ℝ) : 0 ≤ eqHat1D x := le_max_left _ _

private lemma eqHat1D_le_one (x : ℝ) : eqHat1D x ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg x])

private lemma eqHat1D_zero : eqHat1D 0 = 1 := by norm_num [eqHat1D]

private lemma eqHat1D_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : eqHat1D x = 0 :=
  max_eq_left (by linarith)

private lemma eqHat1D_refinement (x : ℝ) :
    eqHat1D x = eqHat1D (2 * x) + (1 / 2 : ℝ) * eqHat1D (2 * x - 1) + (1 / 2 : ℝ) * eqHat1D (2 * x + 1) := by
  unfold eqHat1D
  rcases le_or_gt x (-1) with h1 | h1
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : 2 * x ≤ 0),
      abs_of_nonpos (by linarith : 2 * x - 1 ≤ 0), abs_of_nonpos (by linarith : 2 * x + 1 ≤ 0),
      max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rcases le_or_gt x (-(1 / 2 : ℝ)) with h2 | h2
    · rw [abs_of_nonpos (by linarith : x ≤ 0), abs_of_nonpos (by linarith : 2 * x ≤ 0),
        abs_of_nonpos (by linarith : 2 * x - 1 ≤ 0), abs_of_nonpos (by linarith : 2 * x + 1 ≤ 0),
        max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rcases le_or_gt x 0 with h3 | h3
      · rw [abs_of_nonpos (by linarith : x ≤ 0), abs_of_nonpos (by linarith : 2 * x ≤ 0),
          abs_of_nonpos (by linarith : 2 * x - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 2 * x + 1),
          max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rcases le_or_gt x (1 / 2 : ℝ) with h4 | h4
        · rw [abs_of_nonneg (by linarith : 0 ≤ x), abs_of_nonneg (by linarith : 0 ≤ 2 * x),
            abs_of_nonpos (by linarith : 2 * x - 1 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 2 * x + 1),
            max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rcases le_or_gt x 1 with h5 | h5
          · rw [abs_of_nonneg (by linarith : 0 ≤ x), abs_of_nonneg (by linarith : 0 ≤ 2 * x),
              abs_of_nonneg (by linarith : 0 ≤ 2 * x - 1), abs_of_nonneg (by linarith : 0 ≤ 2 * x + 1),
              max_eq_right (by linarith), max_eq_left (by linarith),
              max_eq_right (by linarith), max_eq_left (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith : 0 ≤ x), abs_of_nonneg (by linarith : 0 ≤ 2 * x),
              abs_of_nonneg (by linarith : 0 ≤ 2 * x - 1), abs_of_nonneg (by linarith : 0 ≤ 2 * x + 1),
              max_eq_left (by linarith), max_eq_left (by linarith),
              max_eq_left (by linarith), max_eq_left (by linarith)]; ring

private lemma eq_sum_odd_hat1D_le_one (N : ℕ) (v : ℝ) :
    (∑ j ∈ Finset.range N, eqHat1D (v - (2 * j + 1 : ℕ))) ≤ 1 := by
  by_cases hex : ∃ j ∈ Finset.range N, 0 < eqHat1D (v - (2 * j + 1 : ℕ))
  · rcases hex with ⟨j₀, hj₀, hpos⟩
    have hlt1 : |v - ((2 * j₀ + 1 : ℕ) : ℝ)| < 1 := by
      by_contra hge; push Not at hge
      rw [eqHat1D_eq_zero_of_one_le hge] at hpos; exact lt_irrefl 0 hpos
    have hother : ∀ j ∈ Finset.range N, j ≠ j₀ → eqHat1D (v - (2 * j + 1 : ℕ)) = 0 := by
      intro j _ hne
      apply eqHat1D_eq_zero_of_one_le
      have hsep : (2 : ℝ) ≤ |((2 * j + 1 : ℕ) : ℝ) - ((2 * j₀ + 1 : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hnat : 2 * j + 1 + 2 ≤ 2 * j₀ + 1 := by omega
          have hcast : ((2 * j + 1 : ℕ) : ℝ) + 2 ≤ ((2 * j₀ + 1 : ℕ) : ℝ) := by
            have h' : ((2 * j + 1 + 2 : ℕ) : ℝ) ≤ ((2 * j₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_add, Nat.cast_ofNat] at h'; exact h'
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hnat : 2 * j₀ + 1 + 2 ≤ 2 * j + 1 := by omega
          have hcast : ((2 * j₀ + 1 : ℕ) : ℝ) + 2 ≤ ((2 * j + 1 : ℕ) : ℝ) := by
            have h' : ((2 * j₀ + 1 + 2 : ℕ) : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_add, Nat.cast_ofNat] at h'; exact h'
          rw [abs_of_nonneg (by linarith)]; linarith
      have htri : |((2 * j + 1 : ℕ) : ℝ) - ((2 * j₀ + 1 : ℕ) : ℝ)| ≤
          |v - ((2 * j₀ + 1 : ℕ) : ℝ)| + |v - ((2 * j + 1 : ℕ) : ℝ)| := by
        have hEq : ((2 * j + 1 : ℕ) : ℝ) - ((2 * j₀ + 1 : ℕ) : ℝ) =
            (v - ((2 * j₀ + 1 : ℕ) : ℝ)) - (v - ((2 * j + 1 : ℕ) : ℝ)) := by ring
        rw [hEq]; exact abs_sub _ _
      linarith
    rw [Finset.sum_eq_single j₀ hother (fun h => absurd hj₀ h)]
    exact eqHat1D_le_one _
  · push Not at hex
    rw [Finset.sum_eq_zero fun j hj => le_antisymm (hex j hj) (eqHat1D_nonneg _)]
    exact zero_le_one

private lemma eq_hat_interp_refinement_sub (N : ℕ) (f : ℕ → ℝ) (u : ℝ) (hu0 : 0 ≤ u) (huN : u ≤ N) :
    (∑ k ∈ Finset.range (2 * N + 1), f k * eqHat1D (2 * u - k)) -
      (∑ j ∈ Finset.range (N + 1), f (2 * j) * eqHat1D (u - j)) =
    ∑ j ∈ Finset.range N,
      (f (2 * j + 1) - (f (2 * j) + f (2 * j + 2)) / 2) * eqHat1D (2 * u - (2 * j + 1 : ℕ)) := by
  have hEvenOdd : ∀ (g : ℕ → ℝ) (M : ℕ),
      (∑ k ∈ Finset.range (2 * M + 1), g k) =
        (∑ j ∈ Finset.range (M + 1), g (2 * j)) + (∑ j ∈ Finset.range M, g (2 * j + 1)) := by
    intro g M
    induction M with
    | zero => simp
    | succ n ih =>
      have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
      have h2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, h2,
        Finset.sum_range_succ (fun j => g (2 * j)) (n + 1),
        Finset.sum_range_succ (fun j => g (2 * j + 1)) n]; ring
  rw [hEvenOdd (fun k => f k * eqHat1D (2 * u - k)) N]
  have hCoarse : (∑ j ∈ Finset.range (N + 1), f (2 * j) * eqHat1D (u - j)) =
      (∑ j ∈ Finset.range (N + 1), f (2 * j) * eqHat1D (2 * u - (2 * j : ℕ))) +
      (∑ j ∈ Finset.range N, ((f (2 * j) + f (2 * j + 2)) / 2) * eqHat1D (2 * u - (2 * j + 1 : ℕ))) := by
    have hExp : ∀ j : ℕ, f (2 * j) * eqHat1D (u - j) =
        f (2 * j) * eqHat1D (2 * u - (2 * j : ℕ)) +
        (1 / 2 : ℝ) * f (2 * j) * eqHat1D (2 * u - (2 * j + 1 : ℕ)) +
        (1 / 2 : ℝ) * f (2 * j) * eqHat1D (2 * u - ((2 * j : ℝ) - 1)) := by
      intro j
      have hr := eqHat1D_refinement (u - (j : ℝ))
      have h1 : 2 * (u - (j : ℝ)) = 2 * u - ((2 * j : ℕ) : ℝ) := by push_cast; ring
      have h2 : 2 * (u - (j : ℝ)) - 1 = 2 * u - ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
      have h3 : 2 * (u - (j : ℝ)) + 1 = 2 * u - ((2 * j : ℝ) - 1) := by ring
      rw [h2, h3, h1] at hr; rw [hr]; ring
    simp_rw [hExp, Finset.sum_add_distrib]
    have hRightEnd : eqHat1D (2 * u - ((2 * N + 1 : ℕ) : ℝ)) = 0 := by
      apply eqHat1D_eq_zero_of_one_le; push_cast; rw [abs_of_nonpos (by linarith)]; linarith
    have hLeftEnd : eqHat1D (2 * u - ((2 * (0 : ℕ) : ℝ) - 1)) = 0 := by
      apply eqHat1D_eq_zero_of_one_le
      simp only [Nat.cast_zero, mul_zero, zero_sub, sub_neg_eq_add]
      rw [abs_of_nonneg (by linarith)]; linarith
    have hSum1 : (∑ j ∈ Finset.range (N + 1),
        (1 / 2 : ℝ) * f (2 * j) * eqHat1D (2 * u - ((2 * j + 1 : ℕ) : ℝ))) =
        ∑ j ∈ Finset.range N, (1 / 2 : ℝ) * f (2 * j) * eqHat1D (2 * u - ((2 * j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ, hRightEnd, mul_zero, add_zero]
    have hSum2 : (∑ j ∈ Finset.range (N + 1),
        (1 / 2 : ℝ) * f (2 * j) * eqHat1D (2 * u - ((2 * j : ℝ) - 1))) =
        ∑ j ∈ Finset.range N, (1 / 2 : ℝ) * f (2 * j + 2) * eqHat1D (2 * u - ((2 * j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ', hLeftEnd, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (2 * (j + 1) : ℕ) = 2 * j + 2 by omega,
        show (2 * ((j + 1 : ℕ) : ℝ) - 1) = ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring]
    rw [hSum1, hSum2, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hCoarse]
  have hCancel : (∑ j ∈ Finset.range (N + 1), f (2 * j) * eqHat1D (2 * u - (2 * j : ℕ))) +
      (∑ j ∈ Finset.range N, f (2 * j + 1) * eqHat1D (2 * u - (2 * j + 1 : ℕ))) -
      ((∑ j ∈ Finset.range (N + 1), f (2 * j) * eqHat1D (2 * u - (2 * j : ℕ))) +
      (∑ j ∈ Finset.range N, ((f (2 * j) + f (2 * j + 2)) / 2) * eqHat1D (2 * u - (2 * j + 1 : ℕ)))) =
      (∑ j ∈ Finset.range N, f (2 * j + 1) * eqHat1D (2 * u - (2 * j + 1 : ℕ))) -
      (∑ j ∈ Finset.range N, ((f (2 * j) + f (2 * j + 2)) / 2) * eqHat1D (2 * u - (2 * j + 1 : ℕ))) := by
    ring
  rw [hCancel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Partition of unity for the hat basis on `[0, N]`: `∑_{j=0}^N eqHat1D (u - j) = 1`. -/
private lemma eq_sum_hat1D_eq_one (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (huN : u ≤ N) :
    (∑ j ∈ Finset.range (N + 1), eqHat1D (u - j)) = 1 := by
  by_cases htop : u = N
  · subst htop
    rw [Finset.sum_eq_single N]
    · rw [sub_self, eqHat1D_zero]
    · intro j hj hne
      have hjlt : j < N := by have := Finset.mem_range.mp hj; omega
      apply eqHat1D_eq_zero_of_one_le
      have h1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hjlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h
  · have huLt : u < N := lt_of_le_of_ne huN htop
    set k : ℕ := Nat.floor u
    have hk_le : (k : ℝ) ≤ u := Nat.floor_le hu0
    have hk_gt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
    have hk_ltN : k < N := by
      have : (k : ℝ) < (N : ℝ) := lt_of_le_of_lt hk_le huLt
      exact_mod_cast this
    have hOther : ∀ j ∈ Finset.range (N + 1), j ≠ k → j ≠ k + 1 → eqHat1D (u - j) = 0 := by
      intro j _ h1 h2
      apply eqHat1D_eq_zero_of_one_le
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hnat : j + 1 ≤ k := hlt
        have hcast : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hnat : k + 2 ≤ j := by omega
        have hcast : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hnat
        rw [abs_of_nonpos (by linarith)]; linarith
    have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hk1_mem : k + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hSplit : (∑ j ∈ Finset.range (N + 1), eqHat1D (u - j)) =
        eqHat1D (u - k) + eqHat1D (u - (k + 1 : ℕ)) := by
      have hPair : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hPair (fun j hj hnot => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hOther j hj hnot.1 hnot.2),
        Finset.sum_pair (by omega : k ≠ k + 1)]
    rw [hSplit]
    unfold eqHat1D
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

noncomputable def eqDyadHat (m j : ℕ) : C(Set.Icc (0 : ℝ) eqWinLen, ℝ) :=
  ⟨fun t => eqHat1D (((2 : ℝ) ^ m / eqWinLen) * (t : ℝ) - (j : ℝ)),
    continuous_const.max (continuous_const.sub (continuous_abs.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)))⟩

private lemma eqDyadHat_eval_grid (m j k : ℕ) (hk : k ≤ 2 ^ m) :
    eqDyadHat m j (eqDyadIcc m k hk) = if j = k then 1 else 0 := by
  change eqHat1D (((2 : ℝ) ^ m / eqWinLen) * (((k : ℝ) / (2 : ℝ) ^ m) * eqWinLen) - (j : ℝ)) =
    if j = k then 1 else 0
  have hmul : (2 : ℝ) ^ m / eqWinLen * ((k : ℝ) / (2 : ℝ) ^ m * eqWinLen) = (k : ℝ) := by
    field_simp [eqWinLen_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
  rw [hmul]
  by_cases hjk : j = k
  · subst hjk; rw [ite_eq_left rfl, sub_self, eqHat1D_zero]
  · rw [ite_eq_right hjk]
    apply eqHat1D_eq_zero_of_one_le
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith

private lemma eqDyadHat_sum_one (m : ℕ) (t : Set.Icc (0 : ℝ) eqWinLen) :
    (∑ j ∈ Finset.range (2 ^ m + 1), eqDyadHat m j t) = 1 := by
  set u : ℝ := ((2 : ℝ) ^ m / eqWinLen) * (t : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg (div_nonneg (by positivity) eqWinLen_pos.le) t.2.1
  have huN : u ≤ (2 ^ m : ℕ) := by
    dsimp [u]; push_cast
    have hle : (t : ℝ) / eqWinLen ≤ 1 := (div_le_one eqWinLen_pos).mpr t.2.2
    calc (2 : ℝ) ^ m / eqWinLen * (t : ℝ) = (2 : ℝ) ^ m * ((t : ℝ) / eqWinLen) := by ring
      _ ≤ (2 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 : ℝ) ^ m := mul_one _
  exact eq_sum_hat1D_eq_one (2 ^ m) hu0 huN

private lemma eqDyadHat_support_dist (m j : ℕ) (t : Set.Icc (0 : ℝ) eqWinLen)
    (hpos : 0 < eqDyadHat m j t) :
    |(t : ℝ) - eqDyadPt m j| ≤ eqWinLen / (2 : ℝ) ^ m := by
  have hlt1 : |((2 : ℝ) ^ m / eqWinLen) * (t : ℝ) - (j : ℝ)| < 1 := by
    by_contra hge; push Not at hge
    have h0 : eqDyadHat m j t = 0 := eqHat1D_eq_zero_of_one_le hge
    linarith
  have hFactor : ((2 : ℝ) ^ m / eqWinLen) * (t : ℝ) - (j : ℝ) =
      ((2 : ℝ) ^ m / eqWinLen) * ((t : ℝ) - eqDyadPt m j) := by
    unfold eqDyadPt
    field_simp [eqWinLen_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
  rw [hFactor, abs_mul, abs_of_pos (div_pos (by positivity) eqWinLen_pos)] at hlt1
  have hle : |(t : ℝ) - eqDyadPt m j| ≤ 1 / ((2 : ℝ) ^ m / eqWinLen) :=
    (le_div_iff₀' (div_pos (by positivity) eqWinLen_pos)).mpr hlt1.le
  simpa [one_div, inv_div] using hle

noncomputable def eqDyadInterp {Ω : Type*}
    (X : Set.Icc (0 : ℝ) eqWinLen → Ω → ℝ) (m : ℕ) (ω : Ω) : C(Set.Icc (0 : ℝ) eqWinLen, ℝ) :=
  ∑ j ∈ Finset.range (2 ^ m + 1),
    (if hj : j ≤ 2 ^ m then X (eqDyadIcc m j hj) ω else 0) • eqDyadHat m j

private lemma eqDyadInterp_eval_grid {Ω : Type*}
    (X : Set.Icc (0 : ℝ) eqWinLen → Ω → ℝ) (m k : ℕ) (hk : k ≤ 2 ^ m) (ω : Ω) :
    eqDyadInterp X m ω (eqDyadIcc m k hk) = X (eqDyadIcc m k hk) ω := by
  unfold eqDyadInterp
  rw [ContinuousMap.coe_sum, Finset.sum_apply]
  have hk_mem : k ∈ Finset.range (2 ^ m + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single k]
  · simp only [ContinuousMap.smul_apply, smul_eq_mul, eqDyadHat_eval_grid m k k hk,
      dite_eq_left hk, ite_true, mul_one]
  · intro j _ hne
    simp only [ContinuousMap.smul_apply, smul_eq_mul, eqDyadHat_eval_grid m j k hk,
      ite_eq_right hne, mul_zero]
  · intro hnot; exact absurd hk_mem hnot

private lemma eqDyadInterp_succ_norm_le {Ω : Type*}
    (X : Set.Icc (0 : ℝ) eqWinLen → Ω → ℝ) (m : ℕ) (ω : Ω) :
    ‖eqDyadInterp X (m + 1) ω - eqDyadInterp X m ω‖ ≤
      (Finset.range (2 ^ m)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
        (fun j => |if hj : j < 2 ^ m then
          X (eqDyadIcc (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
            (X (eqDyadIcc m j (by omega)) ω +
             X (eqDyadIcc m (j + 1) (by omega)) ω) / 2 else 0|) := by
  set M : ℝ := (Finset.range (2 ^ m)).sup' (Finset.nonempty_range_iff.mpr (by positivity))
    (fun j => |if hj : j < 2 ^ m then
      X (eqDyadIcc (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
        (X (eqDyadIcc m j (by omega)) ω +
         X (eqDyadIcc m (j + 1) (by omega)) ω) / 2 else 0|)
  have hM_nn : 0 ≤ M := by
    have h0 : (0 : ℕ) ∈ Finset.range (2 ^ m) := Finset.mem_range.mpr (by positivity)
    exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j => |if hj : j < 2 ^ m then
      X (eqDyadIcc (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
        (X (eqDyadIcc m j (by omega)) ω +
         X (eqDyadIcc m (j + 1) (by omega)) ω) / 2 else 0|) h0)
  rw [ContinuousMap.norm_le _ hM_nn]
  intro t
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  let f : ℕ → ℝ := fun k => if hk : k ≤ 2 ^ (m + 1) then X (eqDyadIcc (m + 1) k hk) ω else 0
  set u : ℝ := ((2 : ℝ) ^ m / eqWinLen) * (t : ℝ)
  have hu0 : 0 ≤ u := mul_nonneg (div_nonneg (by positivity) eqWinLen_pos.le) t.2.1
  have huN : u ≤ (2 ^ m : ℕ) := by
    dsimp only [u]; push_cast
    have hle : (t : ℝ) / eqWinLen ≤ 1 := (div_le_one eqWinLen_pos).mpr t.2.2
    calc (2 : ℝ) ^ m / eqWinLen * (t : ℝ) = (2 : ℝ) ^ m * ((t : ℝ) / eqWinLen) := by ring
      _ ≤ (2 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 : ℝ) ^ m := mul_one _
  have h2u : 2 * u = ((2 : ℝ) ^ (m + 1) / eqWinLen) * (t : ℝ) := by
    dsimp only [u]; rw [pow_succ]; ring
  have hPtEq : ∀ (j : ℕ) (hj : j ≤ 2 ^ m),
      eqDyadIcc (m + 1) (2 * j) (by rw [pow_succ]; omega) = eqDyadIcc m j hj := by
    intro j hj; ext
    simp only [eqDyadIcc, eqDyadPt, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']
  have hLHS1 : eqDyadInterp X (m + 1) ω t =
      ∑ k ∈ Finset.range (2 * 2 ^ m + 1), f k * eqHat1D (2 * u - k) := by
    unfold eqDyadInterp; rw [ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr (by congr 1; rw [pow_succ]; ring) fun k _ => ?_
    change (if hk : k ≤ 2 ^ (m + 1) then X (eqDyadIcc (m + 1) k hk) ω else 0) *
      eqHat1D (((2 : ℝ) ^ (m + 1) / eqWinLen) * (t : ℝ) - (k : ℝ)) = f k * eqHat1D (2 * u - k)
    rw [h2u]
  have hLHS2 : eqDyadInterp X m ω t =
      ∑ j ∈ Finset.range (2 ^ m + 1), f (2 * j) * eqHat1D (u - j) := by
    unfold eqDyadInterp; rw [ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if hj : j ≤ 2 ^ m then X (eqDyadIcc m j hj) ω else 0) *
      eqHat1D (u - (j : ℝ)) = f (2 * j) * eqHat1D (u - (j : ℝ))
    congr 1
    by_cases hj : j ≤ 2 ^ m
    · have h2j : 2 * j ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
      dsimp only [f]; rw [dite_eq_left hj, dite_eq_left h2j, hPtEq j hj]
    · have h2j : ¬ 2 * j ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
      dsimp only [f]; rw [dite_eq_right hj, dite_eq_right h2j]
  rw [hLHS1, hLHS2, eq_hat_interp_refinement_sub (2 ^ m) f u hu0 huN]
  calc |∑ j ∈ Finset.range (2 ^ m),
          (f (2 * j + 1) - (f (2 * j) + f (2 * j + 2)) / 2) * eqHat1D (2 * u - (2 * j + 1 : ℕ))|
      ≤ ∑ j ∈ Finset.range (2 ^ m),
          |(f (2 * j + 1) - (f (2 * j) + f (2 * j + 2)) / 2) * eqHat1D (2 * u - (2 * j + 1 : ℕ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (2 ^ m), M * eqHat1D (2 * u - (2 * j + 1 : ℕ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjlt : j < 2 ^ m := Finset.mem_range.mp hj
        rw [abs_mul, abs_of_nonneg (eqHat1D_nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (eqHat1D_nonneg _)
        have hEqTerm : f (2 * j + 1) - (f (2 * j) + f (2 * j + 2)) / 2 =
            if hj' : j < 2 ^ m then
              X (eqDyadIcc (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
                (X (eqDyadIcc m j (by omega)) ω +
                 X (eqDyadIcc m (j + 1) (by omega)) ω) / 2 else 0 := by
          have h1 : 2 * j + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
          have h2 : 2 * j ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
          have h3 : 2 * j + 2 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
          have h2j2 : eqDyadIcc (m + 1) (2 * j + 2) h3 = eqDyadIcc m (j + 1) (by omega) := by
            simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using hPtEq (j + 1) (by omega)
          simp only [f, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left hjlt,
            hPtEq j (by omega), h2j2]
        rw [hEqTerm]
        exact Finset.le_sup' (f := fun j => |if hj : j < 2 ^ m then
          X (eqDyadIcc (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
            (X (eqDyadIcc m j (by omega)) ω +
             X (eqDyadIcc m (j + 1) (by omega)) ω) / 2 else 0|) hj
    _ = M * ∑ j ∈ Finset.range (2 ^ m), eqHat1D (2 * u - (2 * j + 1 : ℕ)) := by rw [← Finset.mul_sum]
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left (eq_sum_odd_hat1D_le_one (2 ^ m) (2 * u)) hM_nn
    _ = M := mul_one M

/-- The dyadic hat interpolants of `eqGroundTempCov D` in both variables converge uniformly on `[0, 5/4]²`. -/
private lemma eqGroundTempCov_bilinear_interp_uniform {D : ℝ} (hD : 0 < D) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ u v : Set.Icc (0 : ℝ) eqWinLen,
      |((∑ p ∈ Finset.range (2 ^ m + 1), ∑ q ∈ Finset.range (2 ^ m + 1),
          eqDyadHat m p u * eqDyadHat m q v * eqGroundTempCov D (eqDyadPt m p) (eqDyadPt m q)) -
        eqGroundTempCov D (u : ℝ) (v : ℝ))| < ε := by
  -- Use Lipschitz property of `eqGroundTempCov D`: |K(a) - K(b)| ≤ (3 D / (2 c)) |a - b|
  have hLip : ∀ a b : ℝ, |eqGroundTempCov D a b - eqGroundTempCov D 0 0| ≤
      (3 * D / (2 * thermalHeatCapacity)) * |a - b| := by
    intro a b
    have hle := eqGroundTempCov_le_diag hD a b
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    have h1 := one_sub_rpow_neg_three_halves_le (mul_nonneg hD.le (abs_nonneg (a - b)))
    unfold eqGroundTempCov
    simp only [sub_self, abs_zero, mul_zero, add_zero, Real.one_rpow, mul_one]
    have hc : 0 < thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
    have hEq : 1 / thermalHeatCapacity - 1 / thermalHeatCapacity * (1 + D * |a - b|) ^ (-(3 : ℝ) / 2) =
        (1 / thermalHeatCapacity) * (1 - (1 + D * |a - b|) ^ (-(3 : ℝ) / 2)) := by ring
    rw [hEq]
    calc (1 / thermalHeatCapacity) * (1 - (1 + D * |a - b|) ^ (-(3 : ℝ) / 2))
        ≤ (1 / thermalHeatCapacity) * ((3 / 2 : ℝ) * (D * |a - b|)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (3 * D / (2 * thermalHeatCapacity)) * |a - b| := by ring
  have hLip2 : ∀ x₁ y₁ x₂ y₂ : ℝ,
      |eqGroundTempCov D x₁ y₁ - eqGroundTempCov D x₂ y₂| ≤
        (3 * D / (2 * thermalHeatCapacity)) * (|x₁ - x₂| + |y₁ - y₂|) := by
    intro x₁ y₁ x₂ y₂
    unfold eqGroundTempCov
    have hc : 0 < 1 / thermalHeatCapacity := by unfold thermalHeatCapacity; norm_num
    have hSub : (1 / thermalHeatCapacity) * (1 + D * |x₁ - y₁|) ^ (-(3 : ℝ) / 2) -
        (1 / thermalHeatCapacity) * (1 + D * |x₂ - y₂|) ^ (-(3 : ℝ) / 2) =
        (1 / thermalHeatCapacity) *
          ((1 + D * |x₁ - y₁|) ^ (-(3 : ℝ) / 2) - (1 + D * |x₂ - y₂|) ^ (-(3 : ℝ) / 2)) := by ring
    rw [hSub, abs_mul, abs_of_pos hc]
    -- MVT on g(r) = (1 + r)^{-3/2} for r ≥ 0: |g(r₁) - g(r₂)| ≤ (3/2) |r₁ - r₂|
    have hG : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → 0 ≤ r₂ →
        |(1 + r₁) ^ (-(3 : ℝ) / 2) - (1 + r₂) ^ (-(3 : ℝ) / 2)| ≤ (3 / 2 : ℝ) * |r₁ - r₂| := by
      intro r₁ r₂ hr₁ hr₂
      wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
      · rw [abs_sub_comm, abs_sub_comm r₁ r₂]; exact this r₂ r₁ hr₂ hr₁ (le_of_not_ge hle)
      have hDec : (1 + r₂) ^ (-(3 : ℝ) / 2) ≤ (1 + r₁) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      rw [abs_of_nonneg (sub_nonneg.mpr hDec), abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      -- (1 + r₁)^{-3/2} - (1 + r₂)^{-3/2} = (1 + r₁)^{-3/2} * (1 - (1 + (r₂-r₁)/(1+r₁))^{-3/2})
      -- ≤ 1 * (3/2) * (r₂ - r₁) / (1 + r₁) ≤ (3/2) * (r₂ - r₁)
      have h1 : 0 < 1 + r₁ := by linarith
      have hd : 0 ≤ (r₂ - r₁) / (1 + r₁) := div_nonneg (sub_nonneg.mpr hle) h1.le
      have hRatio : 1 + r₂ = (1 + r₁) * (1 + (r₂ - r₁) / (1 + r₁)) := by field_simp [h1.ne']; ring
      have hPow1 : (1 + r₁) ^ (-(3 : ℝ) / 2) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + r₁) (by norm_num)
      rw [hRatio, Real.mul_rpow h1.le (by linarith : 0 ≤ 1 + (r₂ - r₁) / (1 + r₁)),
        show (1 + r₁) ^ (-(3 : ℝ) / 2) - (1 + r₁) ^ (-(3 : ℝ) / 2) * (1 + (r₂ - r₁) / (1 + r₁)) ^ (-(3 : ℝ) / 2) =
          (1 + r₁) ^ (-(3 : ℝ) / 2) * (1 - (1 + (r₂ - r₁) / (1 + r₁)) ^ (-(3 : ℝ) / 2)) by ring]
      have hStep1 := one_sub_rpow_neg_three_halves_le hd
      have hStep2 : (r₂ - r₁) / (1 + r₁) ≤ r₂ - r₁ := div_le_self (sub_nonneg.mpr hle) (by linarith)
      have hNN : 0 ≤ 1 - (1 + (r₂ - r₁) / (1 + r₁)) ^ (-(3 : ℝ) / 2) := by
        have : (1 + (r₂ - r₁) / (1 + r₁)) ^ (-(3 : ℝ) / 2) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + (r₂ - r₁) / (1 + r₁)) (by norm_num)
        linarith
      calc (1 + r₁) ^ (-(3 : ℝ) / 2) * (1 - (1 + (r₂ - r₁) / (1 + r₁)) ^ (-(3 : ℝ) / 2))
          ≤ 1 * ((3 / 2 : ℝ) * ((r₂ - r₁) / (1 + r₁))) :=
            mul_le_mul hPow1 hStep1 hNN zero_le_one
        _ ≤ (3 / 2 : ℝ) * (r₂ - r₁) := by linarith
    have hGapp := hG (D * |x₁ - y₁|) (D * |x₂ - y₂|)
      (mul_nonneg hD.le (abs_nonneg _)) (mul_nonneg hD.le (abs_nonneg _))
    have hAbsDiff : abs (D * |x₁ - y₁| - D * |x₂ - y₂|) ≤ D * (|x₁ - x₂| + |y₁ - y₂|) := by
      rw [← mul_sub, abs_mul, abs_of_pos hD]
      refine mul_le_mul_of_nonneg_left ?_ hD.le
      calc abs (|x₁ - y₁| - |x₂ - y₂|) ≤ |(x₁ - y₁) - (x₂ - y₂)| := abs_abs_sub_abs_le _ _
        _ = |(x₁ - x₂) - (y₁ - y₂)| := by ring_nf
        _ ≤ |x₁ - x₂| + |y₁ - y₂| := abs_sub _ _
    calc (1 / thermalHeatCapacity) * |(1 + D * |x₁ - y₁|) ^ (-(3 : ℝ) / 2) - (1 + D * |x₂ - y₂|) ^ (-(3 : ℝ) / 2)|
        ≤ (1 / thermalHeatCapacity) * ((3 / 2 : ℝ) * (D * (|x₁ - x₂| + |y₁ - y₂|))) :=
          mul_le_mul_of_nonneg_left (hGapp.trans (mul_le_mul_of_nonneg_left hAbsDiff (by norm_num))) hc.le
      _ = (3 * D / (2 * thermalHeatCapacity)) * (|x₁ - x₂| + |y₁ - y₂|) := by ring
  intro ε hε
  set L : ℝ := 3 * D * eqWinLen / thermalHeatCapacity
  have hL_pos : 0 < L := by dsimp [L]; unfold thermalHeatCapacity eqWinLen; positivity
  have hLim : Tendsto (fun m : ℕ => L / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul L
    simpa [div_eq_mul_inv, one_div, inv_pow, mul_zero] using h
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hLim) ε hε
  refine ⟨N, fun m hm u v => ?_⟩
  have hSumOne : (∑ p ∈ Finset.range (2 ^ m + 1), ∑ q ∈ Finset.range (2 ^ m + 1),
      eqDyadHat m p u * eqDyadHat m q v) = 1 := by
    have hFact : (∑ p ∈ Finset.range (2 ^ m + 1), ∑ q ∈ Finset.range (2 ^ m + 1),
        eqDyadHat m p u * eqDyadHat m q v) =
        (∑ p ∈ Finset.range (2 ^ m + 1), eqDyadHat m p u) *
        (∑ q ∈ Finset.range (2 ^ m + 1), eqDyadHat m q v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
    rw [hFact, eqDyadHat_sum_one m u, eqDyadHat_sum_one m v, mul_one]
  have hRewrite : (∑ p ∈ Finset.range (2 ^ m + 1), ∑ q ∈ Finset.range (2 ^ m + 1),
        eqDyadHat m p u * eqDyadHat m q v * eqGroundTempCov D (eqDyadPt m p) (eqDyadPt m q)) -
      eqGroundTempCov D (u : ℝ) (v : ℝ) =
      ∑ p ∈ Finset.range (2 ^ m + 1), ∑ q ∈ Finset.range (2 ^ m + 1),
        eqDyadHat m p u * eqDyadHat m q v *
          (eqGroundTempCov D (eqDyadPt m p) (eqDyadPt m q) - eqGroundTempCov D (u : ℝ) (v : ℝ)) := by
    conv_lhs => rw [← one_mul (eqGroundTempCov D (u : ℝ) (v : ℝ)), ← hSumOne, Finset.sum_mul]
    simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hRewrite]
  have hBound : |∑ p ∈ Finset.range (2 ^ m + 1), ∑ q ∈ Finset.range (2 ^ m + 1),
      eqDyadHat m p u * eqDyadHat m q v *
        (eqGroundTempCov D (eqDyadPt m p) (eqDyadPt m q) - eqGroundTempCov D (u : ℝ) (v : ℝ))| ≤
      L / (2 : ℝ) ^ m := by
    calc _ ≤ ∑ p ∈ Finset.range (2 ^ m + 1), ∑ q ∈ Finset.range (2 ^ m + 1),
            |eqDyadHat m p u * eqDyadHat m q v *
              (eqGroundTempCov D (eqDyadPt m p) (eqDyadPt m q) - eqGroundTempCov D (u : ℝ) (v : ℝ))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ p ∈ Finset.range (2 ^ m + 1), ∑ q ∈ Finset.range (2 ^ m + 1),
            eqDyadHat m p u * eqDyadHat m q v * (L / (2 : ℝ) ^ m) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          have hp_nn : 0 ≤ eqDyadHat m p u := eqHat1D_nonneg _
          have hq_nn : 0 ≤ eqDyadHat m q v := eqHat1D_nonneg _
          rw [abs_mul, abs_of_nonneg (mul_nonneg hp_nn hq_nn)]
          by_cases hpos : 0 < eqDyadHat m p u ∧ 0 < eqDyadHat m q v
          · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hp_nn hq_nn)
            have hd1 := eqDyadHat_support_dist m p u hpos.1
            have hd2 := eqDyadHat_support_dist m q v hpos.2
            rw [abs_sub_comm] at hd1 hd2
            have hL2 := hLip2 (eqDyadPt m p) (eqDyadPt m q) (u : ℝ) (v : ℝ)
            calc |eqGroundTempCov D (eqDyadPt m p) (eqDyadPt m q) - eqGroundTempCov D (u : ℝ) (v : ℝ)|
                ≤ (3 * D / (2 * thermalHeatCapacity)) * (eqWinLen / (2 : ℝ) ^ m + eqWinLen / (2 : ℝ) ^ m) :=
                  hL2.trans (mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) (by unfold thermalHeatCapacity; positivity))
              _ = L / (2 : ℝ) ^ m := by dsimp [L]; ring
          · have h0 : eqDyadHat m p u * eqDyadHat m q v = 0 := by
              by_cases hp0 : eqDyadHat m p u = 0
              · simp [hp0]
              · have hq0 : eqDyadHat m q v = 0 := by
                  by_contra hqne; exact hpos ⟨lt_of_le_of_ne hp_nn (Ne.symm hp0), lt_of_le_of_ne hq_nn (Ne.symm hqne)⟩
                simp [hq0]
            simp [h0]
      _ = (∑ p ∈ Finset.range (2 ^ m + 1), ∑ q ∈ Finset.range (2 ^ m + 1),
            eqDyadHat m p u * eqDyadHat m q v) * (L / (2 : ℝ) ^ m) := by
          simp_rw [← Finset.sum_mul]
      _ = L / (2 : ℝ) ^ m := by rw [hSumOne, one_mul]
  have hlt := hN m hm
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt
  exact lt_of_le_of_lt hBound hlt

private lemma eq_summable_dyadic_chaining_half :
    Summable (fun m : ℕ =>
      ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m + 1) * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ)))) := by
  set q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
  have hq_sq : q * q = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [q]; rw [← Real.rpow_add zero_lt_two]; congr 1; norm_num
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog_inv_pos : 0 < Real.log (q⁻¹) := Real.log_pos ((one_lt_inv₀ hq_pos).mpr hq_lt1)
  have hBound : ∀ m : ℕ,
      ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m + 1) * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ))) ≤
        (2 / Real.log (q⁻¹)) * q ^ m := by
    intro m
    have hLogEq : Real.log (2 * ((2 ^ m : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hpow : 2 * ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) := by push_cast; rw [pow_succ]; ring
      rw [hpow, Real.log_pow]
    have hSqrtLe : Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ))) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
      rw [hLogEq]
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hExp : ((m + 1 : ℕ) : ℝ) * Real.log (q⁻¹) ≤ (q⁻¹) ^ (m + 1) := by
      have h1 := Real.add_one_le_exp (((m + 1 : ℕ) : ℝ) * Real.log (q⁻¹))
      have h2 : Real.exp (((m + 1 : ℕ) : ℝ) * Real.log (q⁻¹)) = (q⁻¹) ^ (m + 1) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos (inv_pos.mpr hq_pos) _)]
      linarith
    have hqm : q ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ≤ (Real.log (q⁻¹))⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hExp (pow_nonneg hq_pos.le (m + 1))
      have hcancel : q ^ (m + 1) * (q⁻¹) ^ (m + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow]
      rw [← one_div, le_div_iff₀ hlog_inv_pos]
      nlinarith
    have hPowSplit : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m + 1) = q ^ (m + 1) * q ^ (m + 1) := by
      rw [← hq_sq, mul_pow]
    have hqle : q ^ (m + 1) ≤ q ^ m := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq_pos.le m) hq_lt1.le
    calc ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m + 1) * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ)))
        ≤ (q ^ (m + 1) * q ^ (m + 1)) * (2 * ((m + 1 : ℕ) : ℝ)) := by
          rw [hPowSplit]; exact mul_le_mul_of_nonneg_left hSqrtLe (by positivity)
      _ = 2 * (q ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) * q ^ (m + 1) := by ring
      _ ≤ 2 * (Real.log (q⁻¹))⁻¹ * q ^ m :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqm zero_le_two) hqle (pow_nonneg hq_pos.le _) (by positivity)
      _ = (2 / Real.log (q⁻¹)) * q ^ m := by ring
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hBound
    ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _)

/-! ### The equilibrium process with continuous paths on `[-1/4, 1]`, and its moving average -/

noncomputable def eqHilbertCoord :
    Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) → ℕ → ℝ :=
  Classical.choose exists_hilbert_coord_map_L2

private lemma eqHilbertCoord_hasSum (x y : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ))) :
    HasSum (fun n => eqHilbertCoord x n * eqHilbertCoord y n) (inner ℝ x y) :=
  (Classical.choose_spec exists_hilbert_coord_map_L2).1 x y

private lemma eqHilbertCoord_add (x y : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ))) (n : ℕ) :
    eqHilbertCoord (x + y) n = eqHilbertCoord x n + eqHilbertCoord y n :=
  (Classical.choose_spec exists_hilbert_coord_map_L2).2.1 x y n

private lemma eqHilbertCoord_sub (x y : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ))) (n : ℕ) :
    eqHilbertCoord (x - y) n = eqHilbertCoord x n - eqHilbertCoord y n :=
  (Classical.choose_spec exists_hilbert_coord_map_L2).2.2.1 x y n

private lemma eqHilbertCoord_smul (c : ℝ) (x : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ))) (n : ℕ) :
    eqHilbertCoord (c • x) n = c * eqHilbertCoord x n :=
  (Classical.choose_spec exists_hilbert_coord_map_L2).2.2.2 c x n

private lemma eqHilbertCoord_finset_sum {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ))) (n : ℕ) :
    eqHilbertCoord (∑ i ∈ s, c i • f i) n = ∑ i ∈ s, c i * eqHilbertCoord (f i) n := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : eqHilbertCoord 0 n = 0 := by
      have h := eqHilbertCoord_smul 0 (0 : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ))) n
      simpa using h
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, eqHilbertCoord_add, eqHilbertCoord_smul, ih, Finset.sum_insert ha]

lemma eqHilbertCoord_summable_sq (x : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ))) :
    Summable (fun n => (eqHilbertCoord x n) ^ 2) := by
  simpa only [sq] using (eqHilbertCoord_hasSum x x).summable

private lemma eqHilbertCoord_tsum_sq (x : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ))) :
    (∑' n, (eqHilbertCoord x n) ^ 2) = ‖x‖ ^ 2 := by
  have h := (eqHilbertCoord_hasSum x x).tsum_eq
  rw [real_inner_self_eq_norm_sq] at h
  simpa only [sq] using h

noncomputable def eqGroundRaw (D : ℝ) (hD : 0 < D) (u : ℝ) : (ℕ → ℝ) → ℝ :=
  eqGaussSum (eqHilbertCoord (eqGroundFeatureL2 D hD u))
    (eqHilbertCoord_summable_sq (eqGroundFeatureL2 D hD u))

private lemma eqGroundRaw_linComb_hasLaw {D : ℝ} (hD : 0 < D)
    {m : ℕ} (us : Fin m → ℝ) (cs : Fin m → ℝ) :
    ∃ v : NNReal,
      (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * eqGroundTempCov D (us i) (us j) ∧
      HasLaw (fun ω => ∑ i : Fin m, cs i * eqGroundRaw D hD (us i) ω)
        (gaussianReal 0 v) stdGaussianSeqMeasure := by
  let vec : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) :=
    ∑ i : Fin m, cs i • eqGroundFeatureL2 D hD (us i)
  have hCoordEq : ∀ n, (∑ i : Fin m, cs i * eqHilbertCoord (eqGroundFeatureL2 D hD (us i)) n) =
      eqHilbertCoord vec n := fun n => (eqHilbertCoord_finset_sum Finset.univ cs _ n).symm
  have hSumm : Summable (fun n => (∑ i : Fin m, cs i * eqHilbertCoord (eqGroundFeatureL2 D hD (us i)) n) ^ 2) := by
    simp_rw [hCoordEq]; exact eqHilbertCoord_summable_sq vec
  have hInnerVec : ‖vec‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * eqGroundTempCov D (us i) (us j) := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [vec]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, conj_trivial, eqGroundFeatureL2_inner hD (us i) (us j)]
    ring
  have hTsum : (∑' n, (∑ i : Fin m, cs i * eqHilbertCoord (eqGroundFeatureL2 D hD (us i)) n) ^ 2) =
      ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * eqGroundTempCov D (us i) (us j) := by
    simp_rw [hCoordEq]; rw [eqHilbertCoord_tsum_sq vec, hInnerVec]
  refine ⟨⟨∑' n, (∑ i : Fin m, cs i * eqHilbertCoord (eqGroundFeatureL2 D hD (us i)) n) ^ 2,
      tsum_nonneg fun _ => sq_nonneg _⟩, hTsum, ?_⟩
  have hAe := eqGaussSum_finset_sum cs (fun i => eqHilbertCoord (eqGroundFeatureL2 D hD (us i)))
    (fun i => eqHilbertCoord_summable_sq _) hSumm
  exact (eqGaussSum_hasLaw hSumm).congr hAe.symm

private lemma eqGroundRaw_sub_hasLaw {D : ℝ} (hD : 0 < D) (u v : ℝ) :
    ∃ var : NNReal, (var : ℝ) ≤ (3 * D / thermalHeatCapacity) * |u - v| ∧
      HasLaw (fun ω => eqGroundRaw D hD u ω - eqGroundRaw D hD v ω)
        (gaussianReal 0 var) stdGaussianSeqMeasure := by
  obtain ⟨var, hvar, hLaw⟩ := eqGroundRaw_linComb_hasLaw hD ![u, v] ![1, -1]
  have hFun : (fun ω => ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i * eqGroundRaw D hD (![u, v] i) ω) =
      fun ω => eqGroundRaw D hD u ω - eqGroundRaw D hD v ω := by
    funext ω; simp [Fin.sum_univ_two]; ring
  rw [hFun] at hLaw
  refine ⟨var, ?_, hLaw⟩
  have hExp : (var : ℝ) = 2 * (eqGroundTempCov D 0 0 - eqGroundTempCov D u v) := by
    rw [hvar]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      eqGroundTempCov_diag, eqGroundTempCov_symm D v u]; ring
  rw [hExp, ← eqGroundFeatureL2_sub_norm_sq hD u v]
  exact eqGroundFeatureL2_sub_norm_sq_le hD u v

/-- There is a measurable version `Xwin` of `eqGroundRaw D hD` with continuous paths on `[0, 5/4]`, on
`(ℕ → ℝ, stdGaussianSeqMeasure)`. It is almost surely the limit of the dyadic interpolants. -/
lemma exists_eqGroundWinCont_core {D : ℝ} (hD : 0 < D) :
    letI : MeasurableSpace (C(Set.Icc (0 : ℝ) eqWinLen, ℝ)) := borel _
    ∃ Xwin : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) eqWinLen, ℝ),
      Measurable Xwin ∧
      (∀ᵐ ω ∂stdGaussianSeqMeasure,
        Tendsto (fun m => eqDyadInterp (fun (u : Set.Icc (0 : ℝ) eqWinLen) => eqGroundRaw D hD (u : ℝ)) m ω)
          atTop (𝓝 (Xwin ω))) ∧
      (∀ u : Set.Icc (0 : ℝ) eqWinLen,
        (fun ω => Xwin ω u) =ᵐ[stdGaussianSeqMeasure] eqGroundRaw D hD (u : ℝ)) := by
  classical
  let _ : MeasurableSpace (C(Set.Icc (0 : ℝ) eqWinLen, ℝ)) := borel _
  have _ : BorelSpace (C(Set.Icc (0 : ℝ) eqWinLen, ℝ)) := ⟨rfl⟩
  set X : Set.Icc (0 : ℝ) eqWinLen → (ℕ → ℝ) → ℝ := fun u => eqGroundRaw D hD (u : ℝ)
  set C_inc : ℝ := 3 * D / thermalHeatCapacity
  have hC_pos : 0 < C_inc := by dsimp [C_inc]; unfold thermalHeatCapacity; positivity
  let Y : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun m j ω =>
    if hj : j < 2 ^ m then
      X (eqDyadIcc (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)) ω -
        (X (eqDyadIcc m j (by omega)) ω + X (eqDyadIcc m (j + 1) (by omega)) ω) / 2
    else 0
  have hY_law : ∀ (m j : ℕ), j < 2 ^ m →
      ∃ v : NNReal,
        (v : ℝ) ≤ (Real.sqrt (C_inc * eqWinLen) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m + 1)) ^ 2 ∧
        HasLaw (Y m j) (gaussianReal 0 v) stdGaussianSeqMeasure := by
    intro m j hj
    set tM := eqDyadIcc (m + 1) (2 * j + 1) (by rw [pow_succ]; omega)
    set tL := eqDyadIcc m j (by omega)
    set tR := eqDyadIcc m (j + 1) (by omega)
    let us : Fin 3 → ℝ := ![(tM : ℝ), (tL : ℝ), (tR : ℝ)]
    let cs : Fin 3 → ℝ := ![1, -(1 / 2 : ℝ), -(1 / 2 : ℝ)]
    obtain ⟨v, hvEq, hLaw⟩ := eqGroundRaw_linComb_hasLaw hD us cs
    have hFunEq : Y m j = fun ω => ∑ i : Fin 3, cs i * eqGroundRaw D hD (us i) ω := by
      funext ω; simp only [Y, X, dite_eq_left hj, Fin.sum_univ_three, cs, us,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; ring
    rw [← hFunEq] at hLaw
    have hDistL : |(tM : ℝ) - (tL : ℝ)| = eqWinLen / (2 : ℝ) ^ (m + 1) := by
      have hEq : (tM : ℝ) - (tL : ℝ) = eqWinLen / (2 : ℝ) ^ (m + 1) := by
        simp only [tM, tL, eqDyadIcc, eqDyadPt, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, pow_succ]
        field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']; ring
      rw [hEq, abs_of_pos (div_pos eqWinLen_pos (by positivity))]
    have hDistR : |(tM : ℝ) - (tR : ℝ)| = eqWinLen / (2 : ℝ) ^ (m + 1) := by
      have hEq : (tM : ℝ) - (tR : ℝ) = -(eqWinLen / (2 : ℝ) ^ (m + 1)) := by
        simp only [tM, tR, eqDyadIcc, eqDyadPt, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, pow_succ]
        field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m).ne']; ring
      rw [hEq, abs_neg, abs_of_pos (div_pos eqWinLen_pos (by positivity))]
    -- Express v as ‖(Φ(tM) - Φ(tL))/2 + (Φ(tM) - Φ(tR))/2‖² ≤ (1/2)‖Φ(tM)-Φ(tL)‖² + (1/2)‖Φ(tM)-Φ(tR)‖²
    let vL := eqGroundFeatureL2 D hD (tM : ℝ) - eqGroundFeatureL2 D hD (tL : ℝ)
    let vR := eqGroundFeatureL2 D hD (tM : ℝ) - eqGroundFeatureL2 D hD (tR : ℝ)
    have hvNorm : (v : ℝ) = ‖(1 / 2 : ℝ) • vL + (1 / 2 : ℝ) • vR‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      have hVec : (1 / 2 : ℝ) • vL + (1 / 2 : ℝ) • vR =
          ∑ i : Fin 3, cs i • eqGroundFeatureL2 D hD (us i) := by
        simp only [vL, vR, Fin.sum_univ_three, cs, us, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_smul, neg_smul, smul_sub]
        have hHalf : (1 / 2 : ℝ) • eqGroundFeatureL2 D hD (tM : ℝ) +
            (1 / 2 : ℝ) • eqGroundFeatureL2 D hD (tM : ℝ) = eqGroundFeatureL2 D hD (tM : ℝ) := by
          rw [← add_smul]; norm_num
        rw [sub_add_sub_comm, hHalf]
        abel
      rw [hVec, sum_inner]
      rw [hvEq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, conj_trivial, eqGroundFeatureL2_inner hD]; ring
    have hvLe : (v : ℝ) ≤ C_inc * (eqWinLen / (2 : ℝ) ^ (m + 1)) := by
      rw [hvNorm]
      have hPar : ‖(1 / 2 : ℝ) • vL + (1 / 2 : ℝ) • vR‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖vL‖ ^ 2 + (1 / 2 : ℝ) * ‖vR‖ ^ 2 := by
        have h1 : 0 ≤ ‖(1 / 2 : ℝ) • vL - (1 / 2 : ℝ) • vR‖ ^ 2 := sq_nonneg _
        have h2 := parallelogram_law_with_norm ℝ ((1 / 2 : ℝ) • vL) ((1 / 2 : ℝ) • vR)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h2
        nlinarith [sq_nonneg ‖vL‖, sq_nonneg ‖vR‖]
      have hL := (eqGroundFeatureL2_sub_norm_sq_le hD (tM : ℝ) (tL : ℝ)).trans_eq (by rw [hDistL])
      have hR := (eqGroundFeatureL2_sub_norm_sq_le hD (tM : ℝ) (tR : ℝ)).trans_eq (by rw [hDistR])
      dsimp only [vL, vR] at hPar
      linarith
    have hSqEq : (Real.sqrt (C_inc * eqWinLen) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m + 1)) ^ 2 =
        C_inc * (eqWinLen / (2 : ℝ) ^ (m + 1)) := by
      have h2 : (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m + 1)) ^ 2 = ((2 : ℝ) ^ (m + 1))⁻¹ := by
        rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ((m + 1) * 2),
          ← Real.rpow_mul zero_le_two,
          show -(1 / 2 : ℝ) * (((m + 1) * 2 : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg zero_le_two, Real.rpow_natCast]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hC_pos.le eqWinLen_pos.le), h2, div_eq_mul_inv, mul_assoc]
    exact ⟨v, hvLe.trans_eq hSqEq.symm, hLaw⟩
  let M_seq : ℕ → (ℕ → ℝ) → ℝ := fun m ω =>
    (Finset.range (2 ^ m)).sup' (Finset.nonempty_range_iff.mpr (by positivity)) (fun j => |Y m j ω|)
  have hM_bound : ∀ m : ℕ,
      Integrable (M_seq m) stdGaussianSeqMeasure ∧
      (∫ ω, M_seq m ω ∂stdGaussianSeqMeasure) ≤
        Real.sqrt (C_inc * eqWinLen) *
          (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m + 1) * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ)))) := by
    intro m
    set σ_m : ℝ := Real.sqrt (C_inc * eqWinLen) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m + 1)
    have hσ_pos : 0 < σ_m := mul_pos (Real.sqrt_pos.mpr (mul_pos hC_pos eqWinLen_pos)) (by positivity)
    let v_m : ℕ → NNReal := fun j => if hj : j < 2 ^ m then Classical.choose (hY_law m j hj) else 0
    have hv_m : ∀ j ∈ Finset.range (2 ^ m), (v_m j : ℝ) ≤ σ_m ^ 2 := fun j hj => by
      have hj' := Finset.mem_range.mp hj
      dsimp only [v_m]; rw [dite_eq_left hj']; exact (Classical.choose_spec (hY_law m j hj')).1
    have hL_m : ∀ j ∈ Finset.range (2 ^ m), HasLaw (Y m j) (gaussianReal 0 (v_m j)) stdGaussianSeqMeasure :=
      fun j hj => by
        have hj' := Finset.mem_range.mp hj
        dsimp only [v_m]; rw [dite_eq_left hj']; exact (Classical.choose_spec (hY_law m j hj')).2
    have hMax := finite_gaussian_max_upper_bound_proof stdGaussianSeqMeasure (Finset.range (2 ^ m))
      (Finset.nonempty_range_iff.mpr (by positivity)) σ_m hσ_pos v_m hv_m (Y m) hL_m
    refine ⟨hMax.1, ?_⟩
    have hMax2 := hMax.2.1
    rw [Finset.card_range] at hMax2
    linarith [hMax2, show σ_m * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ))) =
      Real.sqrt (C_inc * eqWinLen) *
        (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m + 1) * Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ)))) by
      dsimp [σ_m]; ring]
  have hM_nn : ∀ m ω, 0 ≤ M_seq m ω := fun m ω =>
    le_trans (abs_nonneg _) (Finset.le_sup' (f := fun j => |Y m j ω|) (Finset.mem_range.mpr (by positivity)))
  have hSumM_ae : ∀ᵐ ω ∂stdGaussianSeqMeasure, Summable (fun m => M_seq m ω) := by
    have hLsum_lt_top : (∫⁻ ω, ∑' m : ℕ, ENNReal.ofReal (M_seq m ω) ∂stdGaussianSeqMeasure) < ⊤ := by
      rw [lintegral_tsum (f := fun m ω => ENNReal.ofReal (M_seq m ω))
        (fun m => ENNReal.measurable_ofReal.comp_aemeasurable (hM_bound m).1.aemeasurable)]
      have hEach : ∀ m : ℕ, (∫⁻ ω, ENNReal.ofReal (M_seq m ω) ∂stdGaussianSeqMeasure) ≤
          ENNReal.ofReal (Real.sqrt (C_inc * eqWinLen) *
            (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (m + 1) *
              Real.sqrt (2 * Real.log (2 * ((2 ^ m : ℕ) : ℝ))))) := fun m => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hM_bound m).1 (ae_of_all _ (hM_nn m))]
        exact ENNReal.ofReal_le_ofReal (hM_bound m).2
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hEach) ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        (eq_summable_dyadic_chaining_half.mul_left _)]
      exact ENNReal.ofReal_lt_top
    have hMeasSum : AEMeasurable (fun ω => ∑' m : ℕ, ENNReal.ofReal (M_seq m ω)) stdGaussianSeqMeasure :=
      AEMeasurable.tsum fun m => ENNReal.measurable_ofReal.comp_aemeasurable (hM_bound m).1.aemeasurable
    filter_upwards [ae_lt_top' hMeasSum hLsum_lt_top.ne] with ω hω
    simpa only [ENNReal.toReal_ofReal (hM_nn _ ω)] using ENNReal.summable_toReal hω.ne
  have hCauchy_ae : ∀ᵐ ω ∂stdGaussianSeqMeasure,
      ∃ f : C(Set.Icc (0 : ℝ) eqWinLen, ℝ), Tendsto (fun m => eqDyadInterp X m ω) atTop (𝓝 f) := by
    filter_upwards [hSumM_ae] with ω hSumm
    have hStep : ∀ m : ℕ, dist (eqDyadInterp X m ω) (eqDyadInterp X (m + 1) ω) ≤ M_seq m ω := fun m => by
      rw [dist_comm, dist_eq_norm]; exact eqDyadInterp_succ_norm_le X m ω
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable (fun m => M_seq m ω) hStep hSumm)
  let R_raw : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) eqWinLen, ℝ) := fun ω =>
    if h : ∃ f : C(Set.Icc (0 : ℝ) eqWinLen, ℝ), Tendsto (fun m => eqDyadInterp X m ω) atTop (𝓝 f)
    then Classical.choose h else 0
  have hR_raw_tendsto : ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun m => eqDyadInterp X m ω) atTop (𝓝 (R_raw ω)) := by
    filter_upwards [hCauchy_ae] with ω hω
    dsimp only [R_raw]; rw [dite_eq_left hω]; exact Classical.choose_spec hω
  have hInterpAEM : ∀ m : ℕ, AEMeasurable (eqDyadInterp X m) stdGaussianSeqMeasure := by
    intro m
    have hTerm : ∀ j ∈ Finset.range (2 ^ m + 1),
        AEMeasurable (fun ω : ℕ → ℝ =>
          (if hj : j ≤ 2 ^ m then X (eqDyadIcc m j hj) ω else 0) • eqDyadHat m j)
          stdGaussianSeqMeasure := fun j _ => by
      by_cases hj : j ≤ 2 ^ m
      · simp only [dite_eq_left hj]
        have hX_aem : AEMeasurable (X (eqDyadIcc m j hj)) stdGaussianSeqMeasure :=
          (eqGaussSum_hasLaw (eqHilbertCoord_summable_sq _)).aemeasurable
        exact (continuous_id.smul continuous_const).measurable.comp_aemeasurable hX_aem
      · simp only [dite_eq_right hj, zero_smul]; exact aemeasurable_const
    have hSumAEM : ∀ s : Finset ℕ,
        (∀ j ∈ s, AEMeasurable (fun ω : ℕ → ℝ =>
          (if hj : j ≤ 2 ^ m then X (eqDyadIcc m j hj) ω else 0) • eqDyadHat m j) stdGaussianSeqMeasure) →
        AEMeasurable (fun ω : ℕ → ℝ => ∑ j ∈ s,
          (if hj : j ≤ 2 ^ m then X (eqDyadIcc m j hj) ω else 0) • eqDyadHat m j) stdGaussianSeqMeasure := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp only [Finset.sum_empty]; exact aemeasurable_const
      | insert a s ha ih =>
        intro hall
        have h1 := hall a (Finset.mem_insert_self a s)
        have h2 := ih fun j hj => hall j (Finset.mem_insert_of_mem hj)
        have hEq : (fun ω : ℕ → ℝ => ∑ j ∈ insert a s,
            (if hj : j ≤ 2 ^ m then X (eqDyadIcc m j hj) ω else 0) • eqDyadHat m j) =
            fun ω => ((if hj : a ≤ 2 ^ m then X (eqDyadIcc m a hj) ω else 0) • eqDyadHat m a) +
              ∑ j ∈ s, (if hj : j ≤ 2 ^ m then X (eqDyadIcc m j hj) ω else 0) • eqDyadHat m j := by
          funext ω; exact Finset.sum_insert ha
        rw [hEq]; exact continuous_add.measurable.comp_aemeasurable (h1.prodMk h2)
    exact hSumAEM (Finset.range (2 ^ m + 1)) hTerm
  have hR_raw_aem : AEMeasurable R_raw stdGaussianSeqMeasure :=
    aemeasurable_of_tendsto_metrizable_ae' hInterpAEM hR_raw_tendsto
  -- Take a measurable version `Xwin : (ℕ → ℝ) → C([0, 5/4], ℝ)` with `AEMeasurable.mk`
  let Xwin : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) eqWinLen, ℝ) := hR_raw_aem.mk R_raw
  have hXwin_meas : Measurable Xwin := hR_raw_aem.measurable_mk
  have hXwin_ae : R_raw =ᵐ[stdGaussianSeqMeasure] Xwin := hR_raw_aem.ae_eq_mk
  have hXwin_tendsto : ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun m => eqDyadInterp X m ω) atTop (𝓝 (Xwin ω)) := by
    filter_upwards [hR_raw_tendsto, hXwin_ae] with ω hω heq
    rwa [← heq]
  have hXwin_mod : ∀ u : Set.Icc (0 : ℝ) eqWinLen,
      (fun ω => Xwin ω u) =ᵐ[stdGaussianSeqMeasure] eqGroundRaw D hD (u : ℝ) := by
    intro u
    have hDyad_ae : ∀ (m k : ℕ) (hk : k ≤ 2 ^ m),
        ∀ᵐ ω ∂stdGaussianSeqMeasure, Xwin ω (eqDyadIcc m k hk) = X (eqDyadIcc m k hk) ω := by
      intro m k hk
      filter_upwards [hXwin_tendsto] with ω hω
      have hContEv : Continuous (fun f : C(Set.Icc (0 : ℝ) eqWinLen, ℝ) => f (eqDyadIcc m k hk)) :=
        (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
          simpa [one_mul, dist_eq_norm] using ContinuousMap.norm_coe_le_norm (f - g) (eqDyadIcc m k hk)).continuous
      have hEval := (hContEv.tendsto _).comp hω
      have hConst : ∀ n : ℕ, m ≤ n →
          eqDyadInterp X n ω (eqDyadIcc m k hk) = X (eqDyadIcc m k hk) ω := by
        intro n hmn
        have hk' : k * 2 ^ (n - m) ≤ 2 ^ n := by
          have hpow : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
          calc k * 2 ^ (n - m) ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_right _ hk
            _ = 2 ^ n := hpow
        have hPt : eqDyadIcc m k hk = eqDyadIcc n (k * 2 ^ (n - m)) hk' := by
          ext; simp only [eqDyadIcc, eqDyadPt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
            rw [← pow_add, Nat.add_sub_of_le hmn]
          rw [hpow]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) m).ne',
            (pow_pos (by norm_num : (0 : ℝ) < 2) (n - m)).ne']
        rw [hPt, eqDyadInterp_eval_grid X n (k * 2 ^ (n - m)) hk' ω]
      exact tendsto_nhds_unique hEval (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop m] with n hmn; exact (hConst n hmn).symm))
    let k_n : ℕ → ℕ := fun n => min (2 ^ n) (Nat.floor (((2 : ℝ) ^ n / eqWinLen) * (u : ℝ)))
    have hk_le : ∀ n : ℕ, k_n n ≤ 2 ^ n := fun n => min_le_left _ _
    let d_n : ℕ → Set.Icc (0 : ℝ) eqWinLen := fun n => eqDyadIcc n (k_n n) (hk_le n)
    have hd_dist : ∀ n : ℕ, |(d_n n : ℝ) - (u : ℝ)| ≤ eqWinLen / (2 : ℝ) ^ n := by
      intro n
      set w : ℝ := ((2 : ℝ) ^ n / eqWinLen) * (u : ℝ)
      have hw0 : 0 ≤ w := mul_nonneg (div_nonneg (by positivity) eqWinLen_pos.le) u.2.1
      have hwN : w ≤ (2 ^ n : ℕ) := by
        dsimp [w]; push_cast
        have hle : (u : ℝ) / eqWinLen ≤ 1 := (div_le_one eqWinLen_pos).mpr u.2.2
        calc (2 : ℝ) ^ n / eqWinLen * (u : ℝ) = (2 : ℝ) ^ n * ((u : ℝ) / eqWinLen) := by ring
          _ ≤ (2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (2 : ℝ) ^ n := mul_one _
      have hk_eq : k_n n = Nat.floor w := min_eq_right (Nat.floor_le_of_le hwN)
      have hfl1 : (Nat.floor w : ℝ) ≤ w := Nat.floor_le hw0
      have hfl2 : w < (Nat.floor w : ℝ) + 1 := Nat.lt_floor_add_one w
      have hsub : (d_n n : ℝ) - (u : ℝ) = (((k_n n : ℝ) - w) / (2 : ℝ) ^ n) * eqWinLen := by
        simp only [d_n, eqDyadIcc, eqDyadPt, w]
        field_simp [eqWinLen_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
      rw [hsub, hk_eq, abs_mul, abs_div, abs_of_pos eqWinLen_pos,
        abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n), abs_of_nonpos (sub_nonpos.mpr hfl1), neg_sub]
      have hw1 : w - (Nat.floor w : ℝ) ≤ 1 := by linarith
      calc (w - (Nat.floor w : ℝ)) / (2 : ℝ) ^ n * eqWinLen
          ≤ 1 / (2 : ℝ) ^ n * eqWinLen :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw1 (by positivity)) eqWinLen_pos.le
        _ = eqWinLen / (2 : ℝ) ^ n := by ring
    have hd_tendsto : Tendsto d_n atTop (𝓝 u) := by
      rw [tendsto_subtype_rng, Metric.tendsto_atTop]
      intro ε hε
      have hlim : Tendsto (fun n : ℕ => eqWinLen / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul eqWinLen
        simpa [div_eq_mul_inv, one_div, inv_pow, mul_zero] using h
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos eqWinLen_pos (by positivity))] at hlt
      exact lt_of_le_of_lt (hd_dist n) hlt
    have hXdn_to_Xwin : ∀ᵐ ω ∂stdGaussianSeqMeasure, Tendsto (fun n => X (d_n n) ω) atTop (𝓝 (Xwin ω u)) := by
      have hAll := ae_all_iff.mpr fun n => hDyad_ae n (k_n n) (hk_le n)
      filter_upwards [hAll] with ω hω
      exact ((Xwin ω).continuous.tendsto u |>.comp hd_tendsto).congr fun n => hω n
    have hXdn_to_X : ∀ᵐ ω ∂stdGaussianSeqMeasure, Tendsto (fun n => X (d_n n) ω) atTop (𝓝 (X u ω)) := by
      have hL1 : ∀ n : ℕ,
          Integrable (fun ω => |X (d_n n) ω - X u ω|) stdGaussianSeqMeasure ∧
          (∫ ω, |X (d_n n) ω - X u ω| ∂stdGaussianSeqMeasure) ≤
            Real.sqrt (C_inc * eqWinLen) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := by
        intro n
        obtain ⟨v, hvLe, hLaw⟩ := eqGroundRaw_sub_hasLaw hD (d_n n : ℝ) (u : ℝ)
        have hInt : Integrable (fun ω => |X (d_n n) ω - X u ω|) stdGaussianSeqMeasure := by
          have h1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) :=
            ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl).norm
          rw [← hLaw.map_eq] at h1; exact h1.comp_aemeasurable hLaw.aemeasurable
        have hSqInt : Integrable (fun ω => (X (d_n n) ω - X u ω) ^ 2) stdGaussianSeqMeasure := by
          have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
            (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
          rw [← hLaw.map_eq] at h1; exact h1.comp_aemeasurable hLaw.aemeasurable
        have hSqVal : (∫ ω, (X (d_n n) ω - X u ω) ^ 2 ∂stdGaussianSeqMeasure) = (v : ℝ) := by
          have hEq := integral_map hLaw.aemeasurable
            (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
          rw [hLaw.map_eq] at hEq
          have hVar := variance_id_gaussianReal (μ := 0) (v := v)
          rw [variance_eq_integral measurable_id.aemeasurable] at hVar
          simp only [id_eq, integral_id_gaussianReal, sub_zero] at hVar
          rw [← hEq, hVar]
        have hCS := integral_abs_le_sqrt_integral_sq_eq stdGaussianSeqMeasure hInt hSqInt
        rw [hSqVal] at hCS
        have hv_dist : (v : ℝ) ≤ C_inc * (eqWinLen / (2 : ℝ) ^ n) :=
          hvLe.trans (mul_le_mul_of_nonneg_left (hd_dist n) hC_pos.le)
        have hRHS_sq : (Real.sqrt (C_inc * eqWinLen) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n) ^ 2 =
            C_inc * (eqWinLen / (2 : ℝ) ^ n) := by
          have h2 : (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
            rw [← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) (n * 2),
              ← Real.rpow_mul zero_le_two,
              show -(1 / 2 : ℝ) * ((n * 2 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring,
              Real.rpow_neg zero_le_two, Real.rpow_natCast]
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hC_pos.le eqWinLen_pos.le), h2, div_eq_mul_inv, mul_assoc]
        refine ⟨hInt, hCS.trans ((Real.sqrt_le_sqrt hv_dist).trans_eq ?_)⟩
        rw [← hRHS_sq, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by positivity))]
      have hSummR : Summable (fun n : ℕ => Real.sqrt (C_inc * eqWinLen) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n) := by
        have hr_lt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
          rw [Real.rpow_neg zero_le_two]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
        exact (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hr_lt).mul_left _
      have hLsum_lt : (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal |X (d_n n) ω - X u ω| ∂stdGaussianSeqMeasure) < ⊤ := by
        rw [lintegral_tsum (f := fun n ω => ENNReal.ofReal |X (d_n n) ω - X u ω|)
          (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hL1 n).1.aemeasurable)]
        have hEach : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal |X (d_n n) ω - X u ω| ∂stdGaussianSeqMeasure) ≤
            ENNReal.ofReal (Real.sqrt (C_inc * eqWinLen) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n) := fun n => by
          rw [← ofReal_integral_eq_lintegral_ofReal (hL1 n).1 (ae_of_all _ fun _ => abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hL1 n).2
        refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hEach) ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hSummR]
        exact ENNReal.ofReal_lt_top
      have hMeasSum : AEMeasurable (fun ω => ∑' n : ℕ, ENNReal.ofReal |X (d_n n) ω - X u ω|) stdGaussianSeqMeasure :=
        AEMeasurable.tsum fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hL1 n).1.aemeasurable
      filter_upwards [ae_lt_top' hMeasSum hLsum_lt.ne] with ω hω
      have hS : Summable (fun n => |X (d_n n) ω - X u ω|) := by
        simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal hω.ne
      have hDiff : Tendsto (fun n => X (d_n n) ω - X u ω) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hS.tendsto_atTop_zero
      simpa using hDiff.add (tendsto_const_nhds (x := X u ω))
    filter_upwards [hXdn_to_Xwin, hXdn_to_X] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  exact ⟨Xwin, hXwin_meas, hXwin_tendsto, hXwin_mod⟩

/-- The equilibrium ground-mode process with continuous paths on `[0, 5/4]`, measurable in `ω`. The variable `u = t + 1/4` stands
for the time `t ∈ [-1/4, 1]`. -/
noncomputable def eqGroundWinCont (D : ℝ) (hD : 0 < D) :
    (ℕ → ℝ) → C(Set.Icc (0 : ℝ) eqWinLen, ℝ) :=
  Classical.choose (exists_eqGroundWinCont_core hD)

private lemma eqGroundWinCont_measurable {D : ℝ} (hD : 0 < D) :
    letI : MeasurableSpace (C(Set.Icc (0 : ℝ) eqWinLen, ℝ)) := borel _
    Measurable (eqGroundWinCont D hD) :=
  (Classical.choose_spec (exists_eqGroundWinCont_core hD)).1

private lemma eqGroundWinCont_tendsto_ae {D : ℝ} (hD : 0 < D) :
    ∀ᵐ ω ∂stdGaussianSeqMeasure,
      Tendsto (fun m => eqDyadInterp (fun (u : Set.Icc (0 : ℝ) eqWinLen) => eqGroundRaw D hD (u : ℝ)) m ω)
        atTop (𝓝 (eqGroundWinCont D hD ω)) :=
  (Classical.choose_spec (exists_eqGroundWinCont_core hD)).2.1

private lemma eqGroundWinCont_mod {D : ℝ} (hD : 0 < D) (u : Set.Icc (0 : ℝ) eqWinLen) :
    (fun ω => eqGroundWinCont D hD ω u) =ᵐ[stdGaussianSeqMeasure] eqGroundRaw D hD (u : ℝ) :=
  (Classical.choose_spec (exists_eqGroundWinCont_core hD)).2.2 u

noncomputable def clampToWin (t : ℝ) : Set.Icc (0 : ℝ) eqWinLen :=
  ⟨max 0 (min eqWinLen (t + 1 / 4)),
    le_max_left _ _,
    max_le eqWinLen_pos.le (min_le_left _ _)⟩

private lemma clampToWin_continuous : Continuous clampToWin :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min (continuous_id.add continuous_const))) _

private lemma clampToWin_val_of_mem {t : ℝ} (ht1 : -(1 / 4 : ℝ) ≤ t) (ht2 : t ≤ 1) :
    (clampToWin t : ℝ) = t + 1 / 4 := by
  unfold clampToWin eqWinLen
  simp only
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The equilibrium ground-mode temperature `X_eq` as a function of `t ∈ ℝ`. On `[-1/4, 1]` it has the covariance
`eqGroundTempCov D t s = (2/5)(1 + D |t - s|)^{-3/2}`. Outside this interval the paths are constant. -/
noncomputable def eqGroundPath (D : ℝ) (hD : 0 < D) (ω : ℕ → ℝ) (t : ℝ) : ℝ :=
  eqGroundWinCont D hD ω (clampToWin t)

/-- The average of `eqGroundPath` over the last time `κ²`:
`M_κ(ω, t) = (1 / κ²) ∫_{t - κ²}^t X_eq(ω, r) dr`. -/
noncomputable def mollEqGroundPath (D : ℝ) (hD : 0 < D) (κ : ℝ) (ω : ℕ → ℝ) (t : ℝ) : ℝ :=
  (1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, eqGroundPath D hD ω r

lemma eqGroundPath_continuous {D : ℝ} (hD : 0 < D) (ω : ℕ → ℝ) :
    Continuous (eqGroundPath D hD ω) :=
  (eqGroundWinCont D hD ω).continuous.comp clampToWin_continuous

lemma mollEqGroundPath_continuous {D : ℝ} (hD : 0 < D) (κ : ℝ) (ω : ℕ → ℝ) :
    Continuous (mollEqGroundPath D hD κ ω) := by
  unfold mollEqGroundPath
  have hCont := eqGroundPath_continuous hD ω
  have hInt : Continuous (fun t : ℝ => ∫ r in (t - κ ^ 2)..t, eqGroundPath D hD ω r) := by
    have hSplit : ∀ t : ℝ, (∫ r in (t - κ ^ 2)..t, eqGroundPath D hD ω r) =
        (∫ r in (0 : ℝ)..t, eqGroundPath D hD ω r) -
        (∫ r in (0 : ℝ)..(t - κ ^ 2), eqGroundPath D hD ω r) := fun t => by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hCont.intervalIntegrable (μ := volume) (0 : ℝ) (t - κ ^ 2))
        (hCont.intervalIntegrable (μ := volume) (t - κ ^ 2) t)
      linarith
    simp_rw [hSplit]
    have hPrim : Continuous (fun x : ℝ => ∫ r in (0 : ℝ)..x, eqGroundPath D hD ω r) :=
      intervalIntegral.continuous_primitive (fun a b => hCont.intervalIntegrable (μ := volume) a b) 0
    exact hPrim.sub (hPrim.comp (continuous_id.sub continuous_const))
  exact continuous_const.mul hInt

lemma eqGroundPath_measurable_at {D : ℝ} (hD : 0 < D) (t : ℝ) :
    Measurable (fun ω : ℕ → ℝ => eqGroundPath D hD ω t) := by
  let _ : MeasurableSpace (C(Set.Icc (0 : ℝ) eqWinLen, ℝ)) := borel _
  have _ : BorelSpace (C(Set.Icc (0 : ℝ) eqWinLen, ℝ)) := ⟨rfl⟩
  have hEv : Continuous (fun f : C(Set.Icc (0 : ℝ) eqWinLen, ℝ) => f (clampToWin t)) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
      simpa [NNReal.coe_one, one_mul, dist_eq_norm] using ContinuousMap.norm_coe_le_norm (f - g) (clampToWin t)).continuous
  exact hEv.measurable.comp (eqGroundWinCont_measurable hD)

lemma mollEqGroundPath_measurable_at {D : ℝ} (hD : 0 < D) {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    Measurable (fun ω : ℕ → ℝ => mollEqGroundPath D hD κ ω t) := by
  let _ : MeasurableSpace (C(Set.Icc (0 : ℝ) eqWinLen, ℝ)) := borel _
  have _ : BorelSpace (C(Set.Icc (0 : ℝ) eqWinLen, ℝ)) := ⟨rfl⟩
  let F : C(Set.Icc (0 : ℝ) eqWinLen, ℝ) → ℝ := fun f =>
    (1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, f (clampToWin r)
  have hF_cont : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
    simp only [NNReal.coe_one, one_mul]
    rw [Real.dist_eq, dist_eq_norm]
    dsimp only [F]
    have hle : t - κ ^ 2 ≤ t := by nlinarith
    have hSubInt : (∫ r in (t - κ ^ 2)..t, f (clampToWin r)) -
        (∫ r in (t - κ ^ 2)..t, g (clampToWin r)) =
        ∫ r in (t - κ ^ 2)..t, (f (clampToWin r) - g (clampToWin r)) :=
      (intervalIntegral.integral_sub
        (f.continuous.comp clampToWin_continuous |>.intervalIntegrable (μ := volume) _ _)
        (g.continuous.comp clampToWin_continuous |>.intervalIntegrable (μ := volume) _ _)).symm
    rw [← mul_sub, hSubInt, abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hκ))]
    have hBound := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hle
      (f := fun r => f (clampToWin r) - g (clampToWin r))
    have hDom : (∫ r in (t - κ ^ 2)..t, |f (clampToWin r) - g (clampToWin r)|) ≤
        ∫ _ in (t - κ ^ 2)..t, ‖f - g‖ := by
      refine intervalIntegral.integral_mono_on hle
        ((continuous_abs.comp ((f.continuous.comp clampToWin_continuous).sub
          (g.continuous.comp clampToWin_continuous))).intervalIntegrable (μ := volume) _ _)
        intervalIntegrable_const fun r _ => ?_
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - g) (clampToWin r)
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at hDom
    calc (1 / κ ^ 2) * |∫ r in (t - κ ^ 2)..t, (f (clampToWin r) - g (clampToWin r))|
        ≤ (1 / κ ^ 2) * (κ ^ 2 * ‖f - g‖) :=
          mul_le_mul_of_nonneg_left (hBound.trans hDom) (by positivity)
      _ = ‖f - g‖ := by field_simp [(sq_pos_of_pos hκ).ne']
  exact hF_cont.measurable.comp (eqGroundWinCont_measurable hD)

/-- Every finite linear combination of values of `eqGroundPath` on `[-1/4, 1]` is centered Gaussian, with the variance given by
the covariance `eqGroundTempCov D (ts i) (ts j) = (2/5)(1 + D |ts i - ts j|)^{-3/2}`. -/
theorem eqGroundPath_hasLaw_linearComb {D : ℝ} (hD : 0 < D)
    (m : ℕ) (ts : Fin m → Set.Icc (-(1 / 4 : ℝ)) 1) (cs : Fin m → ℝ) :
    ∃ v : NNReal,
      (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
        cs i * cs j * eqGroundTempCov D (ts i : ℝ) (ts j : ℝ) ∧
      HasLaw (fun ω => ∑ i : Fin m, cs i * eqGroundPath D hD ω (ts i : ℝ))
        (gaussianReal 0 v) stdGaussianSeqMeasure := by
  let us : Fin m → ℝ := fun i => (clampToWin (ts i : ℝ) : ℝ)
  obtain ⟨v, hvEq, hLaw⟩ := eqGroundRaw_linComb_hasLaw hD us cs
  have hCovShift : ∀ i j : Fin m, eqGroundTempCov D (us i) (us j) =
      eqGroundTempCov D (ts i : ℝ) (ts j : ℝ) := fun i j => by
    dsimp only [us]
    rw [clampToWin_val_of_mem (ts i).2.1 (ts i).2.2, clampToWin_val_of_mem (ts j).2.1 (ts j).2.2]
    unfold eqGroundTempCov
    rw [show ((ts i : ℝ) + 1 / 4) - ((ts j : ℝ) + 1 / 4) = (ts i : ℝ) - (ts j : ℝ) by ring]
  simp_rw [hCovShift] at hvEq
  refine ⟨v, hvEq, hLaw.congr ?_⟩
  have hAll : ∀ᵐ ω ∂stdGaussianSeqMeasure, ∀ i : Fin m,
      eqGroundRaw D hD (us i) ω = eqGroundPath D hD ω (ts i : ℝ) :=
    ae_all_iff.mpr fun i => (eqGroundWinCont_mod hD (clampToWin (ts i : ℝ))).symm
  filter_upwards [hAll] with ω hω
  exact Finset.sum_congr rfl fun i _ => by rw [hω i]

/-- On `[-1/4, 1]` the process `eqGroundPath` is a Gaussian process (`IsGaussianProcess`), it is centered, and its covariance is
`(2/5)(1 + D |t - s|)^{-3/2}`. -/
theorem eqGroundPath_isGaussianProcess_and_cov {D : ℝ} (hD : 0 < D) :
    IsGaussianProcess (fun (t : Set.Icc (-(1 / 4 : ℝ)) 1) ω => eqGroundPath D hD ω (t : ℝ))
      stdGaussianSeqMeasure ∧
    (∀ t : Set.Icc (-(1 / 4 : ℝ)) 1,
      Integrable (fun ω => eqGroundPath D hD ω (t : ℝ)) stdGaussianSeqMeasure ∧
      (∫ ω, eqGroundPath D hD ω (t : ℝ) ∂stdGaussianSeqMeasure) = 0) ∧
    (∀ t s : Set.Icc (-(1 / 4 : ℝ)) 1,
      Integrable (fun ω => eqGroundPath D hD ω (t : ℝ) * eqGroundPath D hD ω (s : ℝ))
        stdGaussianSeqMeasure ∧
      (∫ ω, eqGroundPath D hD ω (t : ℝ) * eqGroundPath D hD ω (s : ℝ) ∂stdGaussianSeqMeasure) =
        eqGroundTempCov D (t : ℝ) (s : ℝ)) := by
  have hSingle : ∀ t : Set.Icc (-(1 / 4 : ℝ)) 1,
      ∃ v : NNReal, (v : ℝ) = eqGroundTempCov D (t : ℝ) (t : ℝ) ∧
        HasLaw (fun ω => eqGroundPath D hD ω (t : ℝ)) (gaussianReal 0 v) stdGaussianSeqMeasure := fun t => by
    obtain ⟨v, hv, hL⟩ := eqGroundPath_hasLaw_linearComb hD 1 (fun _ => t) (fun _ => 1)
    simp only [Fin.sum_univ_one, one_mul] at hv hL
    exact ⟨v, hv, hL⟩
  have hGP : IsGaussianProcess (fun (t : Set.Icc (-(1 / 4 : ℝ)) 1) ω => eqGroundPath D hD ω (t : ℝ))
      stdGaussianSeqMeasure := by
    refine ⟨fun I => ?_⟩
    have hAEM_I : AEMeasurable (fun ω => I.restrict (fun t => eqGroundPath D hD ω (t : ℝ)))
        stdGaussianSeqMeasure :=
      aemeasurable_pi_iff.mpr fun i => (eqGroundPath_measurable_at hD (i.1 : ℝ)).aemeasurable
    refine ⟨hAEM_I, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
    let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    let ts : Fin (Fintype.card I) → Set.Icc (-(1 / 4 : ℝ)) 1 := fun i => (e i).1
    let cs : Fin (Fintype.card I) → ℝ := fun i => L (Pi.single (e i) 1)
    obtain ⟨v, _, hL⟩ := eqGroundPath_hasLaw_linearComb hD (Fintype.card I) ts cs
    refine ⟨0, v, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hAEM_I]
    have hComp : L ∘ (fun ω => I.restrict (fun t => eqGroundPath D hD ω (t : ℝ))) =
        fun ω => ∑ i : Fin (Fintype.card I), cs i * eqGroundPath D hD ω (ts i : ℝ) := by
      funext ω; dsimp only [Function.comp_def]
      have hx : I.restrict (fun t => eqGroundPath D hD ω (t : ℝ)) =
          ∑ j : I, eqGroundPath D hD ω (j.1 : ℝ) • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum]
      have h1 : (∑ j : I, L (eqGroundPath D hD ω (j.1 : ℝ) • Pi.single j (1 : ℝ))) =
          ∑ j : I, L (Pi.single j (1 : ℝ)) * eqGroundPath D hD ω (j.1 : ℝ) :=
        Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [h1]
      exact (Equiv.sum_comp e (fun j : I => L (Pi.single j (1 : ℝ)) * eqGroundPath D hD ω (j.1 : ℝ))).symm
    rw [hComp]; exact hL.map_eq
  have hCent : ∀ t : Set.Icc (-(1 / 4 : ℝ)) 1,
      Integrable (fun ω => eqGroundPath D hD ω (t : ℝ)) stdGaussianSeqMeasure ∧
      (∫ ω, eqGroundPath D hD ω (t : ℝ) ∂stdGaussianSeqMeasure) = 0 := fun t => by
    obtain ⟨v, _, hL⟩ := hSingle t
    have hInt : Integrable (fun ω => eqGroundPath D hD ω (t : ℝ)) stdGaussianSeqMeasure := by
      have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
        (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
      rw [← hL.map_eq] at h1; exact h1.comp_aemeasurable hL.aemeasurable
    have hVal : (∫ ω, eqGroundPath D hD ω (t : ℝ) ∂stdGaussianSeqMeasure) = 0 := by
      have hEq := integral_map hL.aemeasurable measurable_id.aestronglyMeasurable
      simp only [id_eq] at hEq; rw [hL.map_eq, integral_id_gaussianReal] at hEq; exact hEq.symm
    exact ⟨hInt, hVal⟩
  have hSq : ∀ t : Set.Icc (-(1 / 4 : ℝ)) 1,
      Integrable (fun ω => (eqGroundPath D hD ω (t : ℝ)) ^ 2) stdGaussianSeqMeasure ∧
      (∫ ω, (eqGroundPath D hD ω (t : ℝ)) ^ 2 ∂stdGaussianSeqMeasure) = eqGroundTempCov D (t : ℝ) (t : ℝ) := fun t => by
    obtain ⟨v, hv, hL⟩ := hSingle t
    have hInt : Integrable (fun ω => (eqGroundPath D hD ω (t : ℝ)) ^ 2) stdGaussianSeqMeasure := by
      have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
        (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
      rw [← hL.map_eq] at h1; exact h1.comp_aemeasurable hL.aemeasurable
    have hVal : (∫ ω, (eqGroundPath D hD ω (t : ℝ)) ^ 2 ∂stdGaussianSeqMeasure) = eqGroundTempCov D (t : ℝ) (t : ℝ) := by
      have hEq := integral_map hL.aemeasurable
        (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
      rw [hL.map_eq] at hEq
      have hVar := variance_id_gaussianReal (μ := 0) (v := v)
      rw [variance_eq_integral measurable_id.aemeasurable] at hVar
      simp only [integral_id_gaussianReal, id_eq, sub_zero] at hVar
      rw [← hEq, hVar, hv]
    exact ⟨hInt, hVal⟩
  have hCov : ∀ t s : Set.Icc (-(1 / 4 : ℝ)) 1,
      Integrable (fun ω => eqGroundPath D hD ω (t : ℝ) * eqGroundPath D hD ω (s : ℝ))
        stdGaussianSeqMeasure ∧
      (∫ ω, eqGroundPath D hD ω (t : ℝ) * eqGroundPath D hD ω (s : ℝ) ∂stdGaussianSeqMeasure) =
        eqGroundTempCov D (t : ℝ) (s : ℝ) := fun t s => by
    obtain ⟨vPlus, hvPlus, hLPlus⟩ := eqGroundPath_hasLaw_linearComb hD 2 ![t, s] ![1, 1]
    have hPlusEq : (fun ω => ∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * eqGroundPath D hD ω ((![t, s] i : Set.Icc _ _) : ℝ)) =
        fun ω => eqGroundPath D hD ω (t : ℝ) + eqGroundPath D hD ω (s : ℝ) := by
      funext ω; simp [Fin.sum_univ_two]
    rw [hPlusEq] at hLPlus
    have hPlusSqInt : Integrable (fun ω => (eqGroundPath D hD ω (t : ℝ) + eqGroundPath D hD ω (s : ℝ)) ^ 2)
        stdGaussianSeqMeasure := by
      have h1 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 vPlus) :=
        (memLp_id_gaussianReal (μ := 0) (v := vPlus) 2).integrable_sq
      rw [← hLPlus.map_eq] at h1; exact h1.comp_aemeasurable hLPlus.aemeasurable
    have hPlusSqVal : (∫ ω, (eqGroundPath D hD ω (t : ℝ) + eqGroundPath D hD ω (s : ℝ)) ^ 2 ∂stdGaussianSeqMeasure) =
        (vPlus : ℝ) := by
      have hEq := integral_map hLPlus.aemeasurable
        (by fun_prop : Continuous fun x : ℝ => x ^ 2).aestronglyMeasurable
      rw [hLPlus.map_eq] at hEq
      have hVar := variance_id_gaussianReal (μ := 0) (v := vPlus)
      rw [variance_eq_integral measurable_id.aemeasurable] at hVar
      simp only [integral_id_gaussianReal, id_eq, sub_zero] at hVar
      rw [← hEq, hVar]
    have hvPlusExp : (vPlus : ℝ) = eqGroundTempCov D (t : ℝ) (t : ℝ) +
        2 * eqGroundTempCov D (t : ℝ) (s : ℝ) + eqGroundTempCov D (s : ℝ) (s : ℝ) := by
      rw [hvPlus]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      rw [eqGroundTempCov_symm D (s : ℝ) (t : ℝ)]; ring
    have hMulEq : (fun ω => eqGroundPath D hD ω (t : ℝ) * eqGroundPath D hD ω (s : ℝ)) =
        fun ω => (1 / 2 : ℝ) * ((eqGroundPath D hD ω (t : ℝ) + eqGroundPath D hD ω (s : ℝ)) ^ 2 -
          (eqGroundPath D hD ω (t : ℝ)) ^ 2 - (eqGroundPath D hD ω (s : ℝ)) ^ 2) := by
      funext ω; ring
    have h12Int : Integrable (fun ω => (eqGroundPath D hD ω (t : ℝ) + eqGroundPath D hD ω (s : ℝ)) ^ 2 -
        (eqGroundPath D hD ω (t : ℝ)) ^ 2) stdGaussianSeqMeasure := hPlusSqInt.sub (hSq t).1
    refine ⟨by rw [hMulEq]; exact (h12Int.sub (hSq s).1).const_mul (1 / 2), ?_⟩
    rw [hMulEq, integral_const_mul,
      integral_sub h12Int (hSq s).1, integral_sub hPlusSqInt (hSq t).1,
      hPlusSqVal, (hSq t).2, (hSq s).2, hvPlusExp]; ring
  exact ⟨hGP, hCent, hCov⟩

/-! ### The law of integrals of the process, and variance bounds for the moving average -/

/-- If two continuous functions on the plane differ by at most `M`, then their double integrals over `[A, B]²` differ by at most
`(B - A)² M`. -/
private lemma double_intervalIntegral_diff_bound {A B M : ℝ} (hAB : A ≤ B)
    {F₁ F₂ : ℝ → ℝ → ℝ}
    (hF₁ : Continuous (fun p : ℝ × ℝ => F₁ p.1 p.2))
    (hF₂ : Continuous (fun p : ℝ × ℝ => F₂ p.1 p.2))
    (hPt : ∀ u v : ℝ, |F₁ u v - F₂ u v| ≤ M) :
    |(∫ u in A..B, ∫ v in A..B, F₁ u v) - (∫ u in A..B, ∫ v in A..B, F₂ u v)| ≤
      (B - A) ^ 2 * M := by
  have hOut1 : Continuous (fun u => ∫ v in A..B, F₁ u v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF₁ A B
  have hOut2 : Continuous (fun u => ∫ v in A..B, F₂ u v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF₂ A B
  have hSubOut : (∫ u in A..B, ∫ v in A..B, F₁ u v) - (∫ u in A..B, ∫ v in A..B, F₂ u v) =
      ∫ u in A..B, ((∫ v in A..B, F₁ u v) - (∫ v in A..B, F₂ u v)) :=
    (intervalIntegral.integral_sub (hOut1.intervalIntegrable (μ := volume) A B)
      (hOut2.intervalIntegrable (μ := volume) A B)).symm
  rw [hSubOut]
  have hIn : ∀ u : ℝ, |(∫ v in A..B, F₁ u v) - (∫ v in A..B, F₂ u v)| ≤ (B - A) * M := fun u => by
    have hc1 : Continuous (fun v => F₁ u v) := hF₁.comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun v => F₂ u v) := hF₂.comp (continuous_const.prodMk continuous_id)
    have hSubIn : (∫ v in A..B, F₁ u v) - (∫ v in A..B, F₂ u v) = ∫ v in A..B, (F₁ u v - F₂ u v) :=
      (intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) A B)
        (hc2.intervalIntegrable (μ := volume) A B)).symm
    rw [hSubIn]
    refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hAB).trans ?_
    have hM : (∫ v in A..B, |F₁ u v - F₂ u v|) ≤ ∫ _ in A..B, M :=
      intervalIntegral.integral_mono_on hAB ((continuous_abs.comp (hc1.sub hc2)).intervalIntegrable (μ := volume) A B)
        intervalIntegrable_const fun v _ => hPt u v
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hM
  refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume) hAB).trans ?_
  have hM : (∫ u in A..B, |(∫ v in A..B, F₁ u v) - (∫ v in A..B, F₂ u v)|) ≤
      ∫ _ in A..B, ((B - A) * M) :=
    intervalIntegral.integral_mono_on hAB
      ((continuous_abs.comp (hOut1.sub hOut2)).intervalIntegrable (μ := volume) A B)
      intervalIntegrable_const fun u _ => hIn u
  rw [intervalIntegral.integral_const, smul_eq_mul] at hM
  exact hM.trans_eq (by ring)

/-- The law of an integral of the process along continuous curves `γ_i`. For `α ≥ 0` and `A ≤ B` the variable
`Z(ω) = α ∫_A^B (∑_{i : Fin p} c_i * eqGroundWinCont D hD ω (γ_i u)) du` is centered Gaussian. Its variance is `α²` times the
double integral of the covariance. -/
private lemma integral_linComb_eqGroundWin_hasLaw {D : ℝ} (hD : 0 < D)
    {p : ℕ} (α A B : ℝ) (hα : 0 ≤ α) (hAB : A ≤ B)
    (cs : Fin p → ℝ) (γ : Fin p → ℝ → Set.Icc (0 : ℝ) eqWinLen)
    (hγ : ∀ i : Fin p, Continuous (γ i)) :
    let G : ℝ → ℝ → ℝ := fun u v =>
      ∑ i : Fin p, ∑ j : Fin p, cs i * cs j * eqGroundTempCov D (γ i u : ℝ) (γ j v : ℝ)
    let v_lim : ℝ := α ^ 2 * ∫ u in A..B, ∫ v in A..B, G u v
    0 ≤ v_lim ∧
    HasLaw
      (fun ω => α * ∫ u in A..B, ∑ i : Fin p, cs i * eqGroundWinCont D hD ω (γ i u))
      (gaussianReal 0 ⟨max 0 v_lim, le_max_left _ _⟩) stdGaussianSeqMeasure := by
  intro G v_lim
  let X : Set.Icc (0 : ℝ) eqWinLen → (ℕ → ℝ) → ℝ := fun u => eqGroundRaw D hD (u : ℝ)
  let Z : (ℕ → ℝ) → ℝ := fun ω =>
    α * ∫ u in A..B, ∑ i : Fin p, cs i * eqGroundWinCont D hD ω (γ i u)
  let Z_m : ℕ → (ℕ → ℝ) → ℝ := fun m ω =>
    α * ∫ u in A..B, ∑ i : Fin p, cs i * eqDyadInterp X m ω (γ i u)
  -- Step 1: Z_m ω → Z ω for a.e. ω (from uniform convergence of eqDyadInterp X m ω → eqGroundWinCont ω)
  have hZ_lim : ∀ᵐ ω ∂stdGaussianSeqMeasure, Tendsto (fun m => Z_m m ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [eqGroundWinCont_tendsto_ae hD] with ω hω
    set C_sum : ℝ := ∑ i : Fin p, |cs i|
    have hC_nn : 0 ≤ C_sum := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [Metric.tendsto_atTop]
    intro ε hε
    set scale : ℝ := α * (B - A) * C_sum + 1
    have hscale_pos : 0 < scale := by
      dsimp [scale]; nlinarith [mul_nonneg (mul_nonneg hα (sub_nonneg.mpr hAB)) hC_nn]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hω) (ε / scale) (div_pos hε hscale_pos)
    refine ⟨N, fun m hm => ?_⟩
    have hDist := hN m hm
    rw [dist_eq_norm] at hDist
    rw [Real.dist_eq]
    dsimp only [Z_m, Z]
    have hCont1 : Continuous (fun u => ∑ i : Fin p, cs i * eqDyadInterp X m ω (γ i u)) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((eqDyadInterp X m ω).continuous.comp (hγ i))
    have hCont2 : Continuous (fun u => ∑ i : Fin p, cs i * eqGroundWinCont D hD ω (γ i u)) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((eqGroundWinCont D hD ω).continuous.comp (hγ i))
    rw [← mul_sub, ← intervalIntegral.integral_sub (hCont1.intervalIntegrable A B) (hCont2.intervalIntegrable A B),
      abs_mul, abs_of_nonneg hα]
    have hIntLe : |∫ u in A..B, ((∑ i : Fin p, cs i * eqDyadInterp X m ω (γ i u)) -
          (∑ i : Fin p, cs i * eqGroundWinCont D hD ω (γ i u)))| ≤
        (B - A) * (C_sum * ‖eqDyadInterp X m ω - eqGroundWinCont D hD ω‖) := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hAB
        (f := fun u => (∑ i : Fin p, cs i * eqDyadInterp X m ω (γ i u)) -
          (∑ i : Fin p, cs i * eqGroundWinCont D hD ω (γ i u)))
      have h2 : (∫ u in A..B, |(∑ i : Fin p, cs i * eqDyadInterp X m ω (γ i u)) -
            (∑ i : Fin p, cs i * eqGroundWinCont D hD ω (γ i u))|) ≤
          ∫ _ in A..B, (C_sum * ‖eqDyadInterp X m ω - eqGroundWinCont D hD ω‖) := by
        refine intervalIntegral.integral_mono_on hAB
          ((continuous_abs.comp (hCont1.sub hCont2)).intervalIntegrable A B)
          intervalIntegrable_const fun u _ => ?_
        rw [← Finset.sum_sub_distrib]
        calc |∑ i : Fin p, (cs i * eqDyadInterp X m ω (γ i u) - cs i * eqGroundWinCont D hD ω (γ i u))|
            ≤ ∑ i : Fin p, |cs i * (eqDyadInterp X m ω (γ i u) - eqGroundWinCont D hD ω (γ i u))| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              exact Finset.sum_congr rfl fun i _ => by ring_nf
          _ ≤ ∑ i : Fin p, |cs i| * ‖eqDyadInterp X m ω - eqGroundWinCont D hD ω‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have hNormPt : |eqDyadInterp X m ω (γ i u) - eqGroundWinCont D hD ω (γ i u)| ≤
                  ‖eqDyadInterp X m ω - eqGroundWinCont D hD ω‖ := by
                simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
                  (eqDyadInterp X m ω - eqGroundWinCont D hD ω) (γ i u)
              exact mul_le_mul_of_nonneg_left hNormPt (abs_nonneg _)
          _ = C_sum * ‖eqDyadInterp X m ω - eqGroundWinCont D hD ω‖ := by rw [← Finset.sum_mul]
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      exact h1.trans h2
    calc α * |∫ u in A..B, ((∑ i : Fin p, cs i * eqDyadInterp X m ω (γ i u)) -
            (∑ i : Fin p, cs i * eqGroundWinCont D hD ω (γ i u)))|
        ≤ α * ((B - A) * (C_sum * ‖eqDyadInterp X m ω - eqGroundWinCont D hD ω‖)) :=
          mul_le_mul_of_nonneg_left hIntLe hα
      _ = (α * (B - A) * C_sum) * ‖eqDyadInterp X m ω - eqGroundWinCont D hD ω‖ := by ring
      _ ≤ scale * ‖eqDyadInterp X m ω - eqGroundWinCont D hD ω‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [scale]; linarith) (norm_nonneg _)
      _ < scale * (ε / scale) := mul_lt_mul_of_pos_left hDist hscale_pos
      _ = ε := mul_div_cancel₀ ε hscale_pos.ne'
  -- Step 2: Each Z_m is a finite linear combination of `eqGroundRaw`, so Z_m ~ N(0, v_m)
  let W : ∀ m : ℕ, Fin (2 ^ m + 1) → ℝ := fun m q =>
    α * ∫ u in A..B, ∑ i : Fin p, cs i * eqDyadHat m (q : ℕ) (γ i u)
  have hZm_eq : ∀ m ω, Z_m m ω =
      ∑ q : Fin (2 ^ m + 1), W m q * eqGroundRaw D hD (eqDyadPt m (q : ℕ)) ω := by
    intro m ω
    dsimp only [Z_m, W, eqDyadInterp]
    have hSwap : ∀ u : ℝ,
        (∑ i : Fin p, cs i * (∑ q ∈ Finset.range (2 ^ m + 1),
          (if hq : q ≤ 2 ^ m then X (eqDyadIcc m q hq) ω else 0) • eqDyadHat m q) (γ i u)) =
        ∑ q : Fin (2 ^ m + 1),
          (∑ i : Fin p, cs i * eqDyadHat m (q : ℕ) (γ i u)) * eqGroundRaw D hD (eqDyadPt m (q : ℕ)) ω := by
      intro u
      simp_rw [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hq : (q : ℕ) ≤ 2 ^ m := Nat.lt_succ_iff.mp q.2
      simp only [dite_eq_left hq, X, eqDyadIcc]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hSwap]
    have hIntSum : (∫ u in A..B, ∑ q : Fin (2 ^ m + 1),
        (∑ i : Fin p, cs i * eqDyadHat m (q : ℕ) (γ i u)) * eqGroundRaw D hD (eqDyadPt m (q : ℕ)) ω) =
        ∑ q : Fin (2 ^ m + 1), ∫ u in A..B,
          (∑ i : Fin p, cs i * eqDyadHat m (q : ℕ) (γ i u)) * eqGroundRaw D hD (eqDyadPt m (q : ℕ)) ω :=
      intervalIntegral.integral_finsetSum fun q _ =>
        ((continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((eqDyadHat m (q : ℕ)).continuous.comp (hγ i))).mul
          continuous_const).intervalIntegrable (μ := volume) A B
    rw [hIntSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [intervalIntegral.integral_mul_const]; ring
  have hZm_law : ∀ m : ℕ, ∃ v : NNReal,
      (v : ℝ) = α ^ 2 * ∫ u in A..B, ∫ v' in A..B,
        (∑ i : Fin p, ∑ j : Fin p, cs i * cs j *
          ∑ q ∈ Finset.range (2 ^ m + 1), ∑ q' ∈ Finset.range (2 ^ m + 1),
            eqDyadHat m q (γ i u) * eqDyadHat m q' (γ j v') *
              eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q')) ∧
      HasLaw (Z_m m) (gaussianReal 0 v) stdGaussianSeqMeasure := by
    intro m
    obtain ⟨v, hvEq, hLaw⟩ := eqGroundRaw_linComb_hasLaw hD (fun q : Fin (2 ^ m + 1) => eqDyadPt m (q : ℕ)) (W m)
    have hFun : (fun ω => ∑ q : Fin (2 ^ m + 1), W m q * eqGroundRaw D hD (eqDyadPt m (q : ℕ)) ω) = Z_m m :=
      funext fun ω => (hZm_eq m ω).symm
    rw [hFun] at hLaw
    refine ⟨v, ?_, hLaw⟩
    rw [hvEq]
    -- Write `∑_{q, q'} W m q * W m q' * K(t_q, t_q')` as the double interval integral
    let fQ : ℕ → ℝ → ℝ := fun q u => ∑ i : Fin p, cs i * eqDyadHat m q (γ i u)
    have hfQ_cont : ∀ q, Continuous (fQ q) := fun q =>
      continuous_finsetSum _ fun i _ => continuous_const.mul ((eqDyadHat m q).continuous.comp (hγ i))
    have hExpand : ∀ u v' : ℝ,
        (∑ i : Fin p, ∑ j : Fin p, cs i * cs j *
          ∑ q ∈ Finset.range (2 ^ m + 1), ∑ q' ∈ Finset.range (2 ^ m + 1),
            eqDyadHat m q (γ i u) * eqDyadHat m q' (γ j v') *
              eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q')) =
        ∑ q : Fin (2 ^ m + 1), ∑ q' : Fin (2 ^ m + 1),
          fQ (q : ℕ) u * fQ (q' : ℕ) v' * eqGroundTempCov D (eqDyadPt m (q : ℕ)) (eqDyadPt m (q' : ℕ)) := by
      intro u v'
      have h1 : ∀ q q' : ℕ, fQ q u * fQ q' v' * eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q') =
          ∑ i : Fin p, ∑ j : Fin p, cs i * cs j *
            (eqDyadHat m q (γ i u) * eqDyadHat m q' (γ j v') * eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q')) := by
        intro q q'; dsimp [fQ]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      calc (∑ i : Fin p, ∑ j : Fin p, cs i * cs j *
              ∑ q ∈ Finset.range (2 ^ m + 1), ∑ q' ∈ Finset.range (2 ^ m + 1),
                eqDyadHat m q (γ i u) * eqDyadHat m q' (γ j v') *
                  eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q'))
          = ∑ i : Fin p, ∑ j : Fin p, ∑ q ∈ Finset.range (2 ^ m + 1), ∑ q' ∈ Finset.range (2 ^ m + 1),
              cs i * cs j * (eqDyadHat m q (γ i u) * eqDyadHat m q' (γ j v') *
                eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q')) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ => Finset.mul_sum _ _ _
        _ = ∑ q ∈ Finset.range (2 ^ m + 1), ∑ i : Fin p, ∑ j : Fin p, ∑ q' ∈ Finset.range (2 ^ m + 1),
              cs i * cs j * (eqDyadHat m q (γ i u) * eqDyadHat m q' (γ j v') *
                eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q')) := by
            trans (∑ i : Fin p, ∑ q ∈ Finset.range (2 ^ m + 1), ∑ j : Fin p, ∑ q' ∈ Finset.range (2 ^ m + 1),
                cs i * cs j * (eqDyadHat m q (γ i u) * eqDyadHat m q' (γ j v') *
                  eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q')))
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ q ∈ Finset.range (2 ^ m + 1), ∑ q' ∈ Finset.range (2 ^ m + 1), ∑ i : Fin p, ∑ j : Fin p,
              cs i * cs j * (eqDyadHat m q (γ i u) * eqDyadHat m q' (γ j v') *
                eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q')) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            trans (∑ i : Fin p, ∑ q' ∈ Finset.range (2 ^ m + 1), ∑ j : Fin p,
                cs i * cs j * (eqDyadHat m q (γ i u) * eqDyadHat m q' (γ j v') *
                  eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q')))
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · exact Finset.sum_comm
        _ = ∑ q ∈ Finset.range (2 ^ m + 1), ∑ q' ∈ Finset.range (2 ^ m + 1),
              fQ q u * fQ q' v' * eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q') := by
            exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => (h1 q q').symm
        _ = ∑ q : Fin (2 ^ m + 1), ∑ q' : Fin (2 ^ m + 1),
              fQ (q : ℕ) u * fQ (q' : ℕ) v' * eqGroundTempCov D (eqDyadPt m (q : ℕ)) (eqDyadPt m (q' : ℕ)) := by
            rw [← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun q _ => (Fin.sum_univ_eq_sum_range _ _).symm
    simp_rw [hExpand]
    have hInnerInt : ∀ u : ℝ,
        (∫ v' in A..B, ∑ q : Fin (2 ^ m + 1), ∑ q' : Fin (2 ^ m + 1),
          fQ (q : ℕ) u * fQ (q' : ℕ) v' * eqGroundTempCov D (eqDyadPt m (q : ℕ)) (eqDyadPt m (q' : ℕ))) =
        ∑ q : Fin (2 ^ m + 1), ∑ q' : Fin (2 ^ m + 1),
          fQ (q : ℕ) u * (∫ v' in A..B, fQ (q' : ℕ) v') *
            eqGroundTempCov D (eqDyadPt m (q : ℕ)) (eqDyadPt m (q' : ℕ)) := fun u => by
      have hOutS := intervalIntegral.integral_finsetSum (μ := volume) (a := A) (b := B)
        (s := (Finset.univ : Finset (Fin (2 ^ m + 1))))
        (f := fun q v' => ∑ q' : Fin (2 ^ m + 1),
          fQ (q : ℕ) u * fQ (q' : ℕ) v' * eqGroundTempCov D (eqDyadPt m (q : ℕ)) (eqDyadPt m (q' : ℕ)))
        (fun q _ => (continuous_finsetSum (Finset.univ : Finset (Fin (2 ^ m + 1))) fun q' _ =>
          ((continuous_const.mul (hfQ_cont (q' : ℕ))).mul continuous_const)).intervalIntegrable A B)
      rw [hOutS]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hInS := intervalIntegral.integral_finsetSum (μ := volume) (a := A) (b := B)
        (s := (Finset.univ : Finset (Fin (2 ^ m + 1))))
        (f := fun q' v' => fQ (q : ℕ) u * fQ (q' : ℕ) v' * eqGroundTempCov D (eqDyadPt m (q : ℕ)) (eqDyadPt m (q' : ℕ)))
        (fun q' _ => ((continuous_const.mul (hfQ_cont (q' : ℕ))).mul continuous_const).intervalIntegrable A B)
      rw [hInS]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    simp_rw [hInnerInt]
    have hOutS2 := intervalIntegral.integral_finsetSum (μ := volume) (a := A) (b := B)
      (s := (Finset.univ : Finset (Fin (2 ^ m + 1))))
      (f := fun q u => ∑ q' : Fin (2 ^ m + 1),
        fQ (q : ℕ) u * (∫ v' in A..B, fQ (q' : ℕ) v') * eqGroundTempCov D (eqDyadPt m (q : ℕ)) (eqDyadPt m (q' : ℕ)))
      (fun q _ => (continuous_finsetSum (Finset.univ : Finset (Fin (2 ^ m + 1))) fun q' _ =>
        (((hfQ_cont (q : ℕ)).mul continuous_const).mul continuous_const)).intervalIntegrable A B)
    rw [hOutS2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hInS2 := intervalIntegral.integral_finsetSum (μ := volume) (a := A) (b := B)
      (s := (Finset.univ : Finset (Fin (2 ^ m + 1))))
      (f := fun q' u => fQ (q : ℕ) u * (∫ v' in A..B, fQ (q' : ℕ) v') * eqGroundTempCov D (eqDyadPt m (q : ℕ)) (eqDyadPt m (q' : ℕ)))
      (fun q' _ => (((hfQ_cont (q : ℕ)).mul continuous_const).mul continuous_const).intervalIntegrable A B)
    rw [hInS2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    dsimp only [W, fQ]; ring
  -- Step 3: v_m → v_lim by uniform convergence of the bilinear covariance interpolant
  choose v_seq hv_seq hLaw_seq using hZm_law
  have hVarLim : Tendsto (fun m => (v_seq m : ℝ)) atTop (𝓝 v_lim) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C_sum : ℝ := ∑ i : Fin p, |cs i|
    have hC_nn : 0 ≤ C_sum := Finset.sum_nonneg fun _ _ => abs_nonneg _
    set scale : ℝ := α ^ 2 * (B - A) ^ 2 * C_sum ^ 2 + 1
    have hscale_pos : 0 < scale := by dsimp [scale]; positivity
    obtain ⟨N, hN⟩ := eqGroundTempCov_bilinear_interp_uniform hD (ε / scale) (div_pos hε hscale_pos)
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq, hv_seq m]
    dsimp only [v_lim]
    let K_m : Set.Icc (0 : ℝ) eqWinLen → Set.Icc (0 : ℝ) eqWinLen → ℝ := fun u v =>
      ∑ q ∈ Finset.range (2 ^ m + 1), ∑ q' ∈ Finset.range (2 ^ m + 1),
        eqDyadHat m q u * eqDyadHat m q' v * eqGroundTempCov D (eqDyadPt m q) (eqDyadPt m q')
    let Gm : ℝ → ℝ → ℝ := fun u v' =>
      ∑ i : Fin p, ∑ j : Fin p, cs i * cs j * K_m (γ i u) (γ j v')
    have hKm_cont : ∀ i j : Fin p, Continuous (fun p' : ℝ × ℝ => K_m (γ i p'.1) (γ j p'.2)) := fun i j =>
      continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun q' _ =>
        (((eqDyadHat m q).continuous.comp ((hγ i).comp continuous_fst)).mul
         ((eqDyadHat m q').continuous.comp ((hγ j).comp continuous_snd))).mul continuous_const
    have hK_cont : ∀ i j : Fin p, Continuous (fun p' : ℝ × ℝ => eqGroundTempCov D (γ i p'.1 : ℝ) (γ j p'.2 : ℝ)) := by
      intro i j
      unfold eqGroundTempCov
      refine continuous_const.mul (Continuous.rpow_const ?_ (fun p' => Or.inl ?_))
      · exact continuous_const.add (continuous_const.mul (continuous_abs.comp
          ((continuous_subtype_val.comp ((hγ i).comp continuous_fst)).sub
           (continuous_subtype_val.comp ((hγ j).comp continuous_snd)))))
      · linarith [mul_nonneg hD.le (abs_nonneg ((γ i p'.1 : ℝ) - (γ j p'.2 : ℝ)))]
    have hGm_cont : Continuous (fun p' : ℝ × ℝ => Gm p'.1 p'.2) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hKm_cont i j)
    have hG_cont : Continuous (fun p' : ℝ × ℝ => G p'.1 p'.2) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hK_cont i j)
    have hPtDiff : ∀ u v' : ℝ, |Gm u v' - G u v'| ≤ C_sum ^ 2 * (ε / scale) := fun u v' => by
      dsimp only [Gm, G]
      simp_rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin p, ∑ j : Fin p, (cs i * cs j * K_m (γ i u) (γ j v') -
              cs i * cs j * eqGroundTempCov D (γ i u : ℝ) (γ j v' : ℝ))|
          ≤ ∑ i : Fin p, ∑ j : Fin p, |cs i * cs j| *
              |K_m (γ i u) (γ j v') - eqGroundTempCov D (γ i u : ℝ) (γ j v' : ℝ)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun j _ => by rw [← mul_sub, abs_mul]))
        _ ≤ ∑ i : Fin p, ∑ j : Fin p, |cs i| * |cs j| * (ε / scale) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hN m hm (γ i u) (γ j v')).le (by positivity)
        _ = C_sum ^ 2 * (ε / scale) := by
            simp_rw [← Finset.sum_mul, sq]
            congr 1; dsimp [C_sum]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have hDbl := double_intervalIntegral_diff_bound hAB hGm_cont hG_cont hPtDiff
    change |α ^ 2 * (∫ u in A..B, ∫ v' in A..B, Gm u v') - α ^ 2 * (∫ u in A..B, ∫ v' in A..B, G u v')| < ε
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg α)]
    calc α ^ 2 * |(∫ u in A..B, ∫ v' in A..B, Gm u v') - (∫ u in A..B, ∫ v' in A..B, G u v')|
        ≤ α ^ 2 * ((B - A) ^ 2 * (C_sum ^ 2 * (ε / scale))) :=
          mul_le_mul_of_nonneg_left hDbl (sq_nonneg α)
      _ = (α ^ 2 * (B - A) ^ 2 * C_sum ^ 2) * (ε / scale) := by ring
      _ < scale * (ε / scale) := mul_lt_mul_of_pos_right (by dsimp [scale]; linarith) (div_pos hε hscale_pos)
      _ = ε := mul_div_cancel₀ ε hscale_pos.ne'
  have hv_lim_nn : 0 ≤ v_lim := ge_of_tendsto hVarLim (Eventually.of_forall fun m => (v_seq m).coe_nonneg)
  refine ⟨hv_lim_nn, ?_⟩
  have hVarLimNN : Tendsto (fun m => (v_seq m : ℝ)) atTop
      (𝓝 ((⟨max 0 v_lim, le_max_left _ _⟩ : NNReal) : ℝ)) := by
    simpa only [NNReal.coe_mk, max_eq_right hv_lim_nn] using hVarLim
  exact hasLaw_gaussianReal_of_tendsto_ae stdGaussianSeqMeasure hLaw_seq hZ_lim hVarLimNN

/-- Error of the moving average at one time: `mollEqGroundPath D hD κ ω t - eqGroundPath D hD ω t` is centered Gaussian with
variance at most `(3 D / (2 c)) κ²`, for `0 < κ ≤ 1/2` and `t ∈ [0, 1]`. -/
theorem mollEqGroundPath_diff_margin_hasLaw {D κ t : ℝ} (hD : 0 < D)
    (hκ : 0 < κ) (hκle : κ ≤ (2 : ℝ)⁻¹) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v : NNReal, (v : ℝ) ≤ (3 * D / (2 * thermalHeatCapacity)) * κ ^ 2 ∧
      HasLaw (fun ω => mollEqGroundPath D hD κ ω t - eqGroundPath D hD ω t)
        (gaussianReal 0 v) stdGaussianSeqMeasure := by
  let γ : Fin 2 → ℝ → Set.Icc (0 : ℝ) eqWinLen :=
    ![fun u => clampToWin (t - u), fun _ => clampToWin t]
  have hγ : ∀ i : Fin 2, Continuous (γ i) := fun i => by
    fin_cases i
    · exact clampToWin_continuous.comp (continuous_const.sub continuous_id)
    · exact continuous_const
  obtain ⟨hv_nn, hLaw⟩ := integral_linComb_eqGroundWin_hasLaw hD (1 / κ ^ 2) 0 (κ ^ 2)
    (by positivity) (sq_nonneg κ) ![1, -1] γ hγ
  have hFunEq : (fun ω => (1 / κ ^ 2) * ∫ u in (0 : ℝ)..(κ ^ 2),
      ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i * eqGroundWinCont D hD ω (γ i u)) =
      fun ω => mollEqGroundPath D hD κ ω t - eqGroundPath D hD ω t := by
    funext ω
    have hSimpl : (fun u : ℝ => ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i * eqGroundWinCont D hD ω (γ i u)) =
        fun u => eqGroundPath D hD ω (t - u) - eqGroundPath D hD ω t := by
      funext u; dsimp only [γ]; simp [Fin.sum_univ_two, eqGroundPath]; ring
    have hInt1 : IntervalIntegrable (fun u : ℝ => eqGroundPath D hD ω (t - u)) volume 0 (κ ^ 2) :=
      ((eqGroundPath_continuous hD ω).comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (κ ^ 2)
    rw [hSimpl, intervalIntegral.integral_sub hInt1 intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hCh := intervalIntegral.integral_comp_sub_left (eqGroundPath D hD ω) t (a := (0 : ℝ)) (b := κ ^ 2)
    rw [sub_zero] at hCh
    rw [hCh, mul_sub]
    unfold mollEqGroundPath
    congr 1; field_simp [(sq_pos_of_pos hκ).ne']
  -- Bound v_lim ≤ (3 D / (2 c)) κ²
  have hκ2_le : κ ^ 2 ≤ 1 / 4 := by nlinarith
  have hClamp : ∀ u ∈ Set.Icc (0 : ℝ) (κ ^ 2), (clampToWin (t - u) : ℝ) = t - u + 1 / 4 := fun u hu =>
    clampToWin_val_of_mem (by linarith [ht.1, hu.2]) (by linarith [ht.2, hu.1])
  have hClampT : (clampToWin t : ℝ) = t + 1 / 4 := clampToWin_val_of_mem (by linarith [ht.1]) ht.2
  have hG_le : ∀ u ∈ Set.Icc (0 : ℝ) (κ ^ 2), ∀ v' ∈ Set.Icc (0 : ℝ) (κ ^ 2),
      (∑ i : Fin 2, ∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j *
        eqGroundTempCov D (γ i u : ℝ) (γ j v' : ℝ)) ≤
      (3 * D / (2 * thermalHeatCapacity)) * (u + v') := by
    intro u hu v' hv'
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, γ,
      one_mul, neg_mul, mul_neg, mul_one, neg_neg]
    rw [hClamp u hu, hClamp v' hv', hClampT]
    have h1 : eqGroundTempCov D (t - u + 1 / 4) (t - v' + 1 / 4) ≤ eqGroundTempCov D 0 0 :=
      eqGroundTempCov_le_diag hD _ _
    have h2 : eqGroundTempCov D (t + 1 / 4) (t + 1 / 4) = eqGroundTempCov D 0 0 := by
      rw [eqGroundTempCov_diag, eqGroundTempCov_diag]
    have hCovSub : ∀ w : ℝ, 0 ≤ w →
        eqGroundTempCov D 0 0 - eqGroundTempCov D (t - w + 1 / 4) (t + 1 / 4) ≤
          (3 * D / (2 * thermalHeatCapacity)) * w := fun w hw => by
      have hS := eqGroundFeatureL2_sub_norm_sq_le hD (t - w + 1 / 4) (t + 1 / 4)
      rw [eqGroundFeatureL2_sub_norm_sq hD,
        show (t - w + 1 / 4) - (t + 1 / 4) = -w by ring, abs_neg, abs_of_nonneg hw] at hS
      have hHalf : 3 * D / (2 * thermalHeatCapacity) * w = (3 * D / thermalHeatCapacity * w) / 2 := by ring
      linarith
    have hSym : eqGroundTempCov D (t + 1 / 4) (t - v' + 1 / 4) =
        eqGroundTempCov D (t - v' + 1 / 4) (t + 1 / 4) := eqGroundTempCov_symm D _ _
    have hCu := hCovSub u hu.1
    have hCv := hCovSub v' hv'.1
    linarith
  have hContG : Continuous (fun p' : ℝ × ℝ =>
      ∑ i : Fin 2, ∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j *
        eqGroundTempCov D (γ i p'.1 : ℝ) (γ j p'.2 : ℝ)) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_const.mul (Continuous.rpow_const ?_ fun p' => Or.inl ?_))
    · exact continuous_const.add (continuous_const.mul (continuous_abs.comp
        ((continuous_subtype_val.comp ((hγ i).comp continuous_fst)).sub
         (continuous_subtype_val.comp ((hγ j).comp continuous_snd)))))
    · linarith [mul_nonneg hD.le (abs_nonneg ((γ i p'.1 : ℝ) - (γ j p'.2 : ℝ)))]
  have hDouble : (∫ u in (0 : ℝ)..(κ ^ 2), ∫ v' in (0 : ℝ)..(κ ^ 2),
      ∑ i : Fin 2, ∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j *
        eqGroundTempCov D (γ i u : ℝ) (γ j v' : ℝ)) ≤
      (3 * D / (2 * thermalHeatCapacity)) * κ ^ 6 := by
    have hIn : ∀ u ∈ Set.Icc (0 : ℝ) (κ ^ 2),
        (∫ v' in (0 : ℝ)..(κ ^ 2),
          ∑ i : Fin 2, ∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j *
            eqGroundTempCov D (γ i u : ℝ) (γ j v' : ℝ)) ≤
        (3 * D / (2 * thermalHeatCapacity)) * (u * κ ^ 2 + κ ^ 4 / 2) := fun u hu => by
      have hle := intervalIntegral.integral_mono_on (sq_nonneg κ)
        ((hContG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 (κ ^ 2))
        ((continuous_const.mul (continuous_const.add continuous_id)).intervalIntegrable (μ := volume) 0 (κ ^ 2))
        fun v' hv' => hG_le u hu v' hv'
      have hRHS_eval : (∫ v' in (0 : ℝ)..(κ ^ 2), (3 * D / (2 * thermalHeatCapacity)) * (u + v')) =
          (3 * D / (2 * thermalHeatCapacity)) * (u * κ ^ 2 + κ ^ 4 / 2) := by
        rw [intervalIntegral.integral_const_mul]
        have hAdd : (∫ v' in (0 : ℝ)..(κ ^ 2), (u + v')) =
            (∫ _ in (0 : ℝ)..(κ ^ 2), u) + (∫ v' in (0 : ℝ)..(κ ^ 2), v') :=
          intervalIntegral.integral_add intervalIntegrable_const (continuous_id.intervalIntegrable (μ := volume) 0 (κ ^ 2))
        rw [hAdd, intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_id]
        ring
      exact hle.trans_eq hRHS_eval
    have hOut := intervalIntegral.integral_mono_on (sq_nonneg κ)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hContG 0 (κ ^ 2)).intervalIntegrable (μ := volume) 0 (κ ^ 2))
      ((continuous_const.mul ((continuous_id.mul continuous_const).add continuous_const)).intervalIntegrable (μ := volume) 0 (κ ^ 2))
      hIn
    have hRHS_out : (∫ u in (0 : ℝ)..(κ ^ 2), (3 * D / (2 * thermalHeatCapacity)) * (u * κ ^ 2 + κ ^ 4 / 2)) =
        (3 * D / (2 * thermalHeatCapacity)) * κ ^ 6 := by
      rw [intervalIntegral.integral_const_mul]
      have hAdd : (∫ u in (0 : ℝ)..(κ ^ 2), (u * κ ^ 2 + κ ^ 4 / 2)) =
          (∫ u in (0 : ℝ)..(κ ^ 2), u * κ ^ 2) + (∫ _ in (0 : ℝ)..(κ ^ 2), κ ^ 4 / 2) :=
        intervalIntegral.integral_add ((continuous_id.mul continuous_const).intervalIntegrable (μ := volume) 0 (κ ^ 2)) intervalIntegrable_const
      rw [hAdd, intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    exact hOut.trans_eq hRHS_out
  refine ⟨⟨max 0 _, le_max_left _ _⟩, ?_, hFunEq ▸ hLaw⟩
  simp only [max_eq_right hv_nn]
  calc (1 / κ ^ 2) ^ 2 * (∫ u in (0 : ℝ)..(κ ^ 2), ∫ v' in (0 : ℝ)..(κ ^ 2),
        ∑ i : Fin 2, ∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j *
          eqGroundTempCov D (γ i u : ℝ) (γ j v' : ℝ))
      ≤ (1 / κ ^ 2) ^ 2 * ((3 * D / (2 * thermalHeatCapacity)) * κ ^ 6) :=
        mul_le_mul_of_nonneg_left hDouble (by positivity)
    _ = (3 * D / (2 * thermalHeatCapacity)) * κ ^ 2 := by field_simp [hκ.ne']

/-- Increments of this error: `(M_κ(t) - X_eq(t)) - (M_κ(s) - X_eq(s))` is centered Gaussian with variance at most
`(4 * (3 D / c)) * |t - s|`, for `0 < κ ≤ 1/2` and `s, t ∈ [0, 1]`. -/
theorem mollEqGroundPath_diff_inc_hasLaw {D κ s t : ℝ} (hD : 0 < D)
    (hκ : 0 < κ) (hκle : κ ≤ (2 : ℝ)⁻¹) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v : NNReal, (v : ℝ) ≤ (4 * (3 * D / thermalHeatCapacity)) * |t - s| ∧
      HasLaw (fun ω => (mollEqGroundPath D hD κ ω t - eqGroundPath D hD ω t) -
          (mollEqGroundPath D hD κ ω s - eqGroundPath D hD ω s))
        (gaussianReal 0 v) stdGaussianSeqMeasure := by
  let γ : Fin 4 → ℝ → Set.Icc (0 : ℝ) eqWinLen :=
    ![fun u => clampToWin (t - u), fun _ => clampToWin t,
      fun u => clampToWin (s - u), fun _ => clampToWin s]
  let cs : Fin 4 → ℝ := ![1, -1, -1, 1]
  have hγ : ∀ i : Fin 4, Continuous (γ i) := fun i => by
    fin_cases i
    · exact clampToWin_continuous.comp (continuous_const.sub continuous_id)
    · exact continuous_const
    · exact clampToWin_continuous.comp (continuous_const.sub continuous_id)
    · exact continuous_const
  obtain ⟨hv_nn, hLaw⟩ := integral_linComb_eqGroundWin_hasLaw hD (1 / κ ^ 2) 0 (κ ^ 2)
    (by positivity) (sq_nonneg κ) cs γ hγ
  have hFunEq : (fun ω => (1 / κ ^ 2) * ∫ u in (0 : ℝ)..(κ ^ 2),
      ∑ i : Fin 4, cs i * eqGroundWinCont D hD ω (γ i u)) =
      fun ω => (mollEqGroundPath D hD κ ω t - eqGroundPath D hD ω t) -
        (mollEqGroundPath D hD κ ω s - eqGroundPath D hD ω s) := by
    funext ω
    have hSimpl : (fun u : ℝ => ∑ i : Fin 4, cs i * eqGroundWinCont D hD ω (γ i u)) =
        fun u => (eqGroundPath D hD ω (t - u) - eqGroundPath D hD ω t) -
          (eqGroundPath D hD ω (s - u) - eqGroundPath D hD ω s) := by
      funext u; dsimp only [γ]; simp only [Fin.sum_univ_four, cs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, eqGroundPath]; ring
    have hIntOne : ∀ x : ℝ, (1 / κ ^ 2) * ∫ u in (0 : ℝ)..(κ ^ 2),
        (eqGroundPath D hD ω (x - u) - eqGroundPath D hD ω x) =
        mollEqGroundPath D hD κ ω x - eqGroundPath D hD ω x := fun x => by
      have hI1 : IntervalIntegrable (fun u : ℝ => eqGroundPath D hD ω (x - u)) volume 0 (κ ^ 2) :=
        ((eqGroundPath_continuous hD ω).comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (κ ^ 2)
      rw [intervalIntegral.integral_sub hI1 intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hCh := intervalIntegral.integral_comp_sub_left (eqGroundPath D hD ω) x (a := (0 : ℝ)) (b := κ ^ 2)
      rw [sub_zero] at hCh; rw [hCh, mul_sub]; unfold mollEqGroundPath
      congr 1; field_simp [(sq_pos_of_pos hκ).ne']
    have hIT : IntervalIntegrable (fun u : ℝ => eqGroundPath D hD ω (t - u) - eqGroundPath D hD ω t) volume 0 (κ ^ 2) :=
      (((eqGroundPath_continuous hD ω).comp (continuous_const.sub continuous_id)).sub continuous_const).intervalIntegrable 0 (κ ^ 2)
    have hIS : IntervalIntegrable (fun u : ℝ => eqGroundPath D hD ω (s - u) - eqGroundPath D hD ω s) volume 0 (κ ^ 2) :=
      (((eqGroundPath_continuous hD ω).comp (continuous_const.sub continuous_id)).sub continuous_const).intervalIntegrable 0 (κ ^ 2)
    rw [hSimpl, intervalIntegral.integral_sub hIT hIS, mul_sub, hIntOne t, hIntOne s]
  rw [hFunEq] at hLaw
  -- Bound G(u, v') = ⟨Ψ(u), Ψ(v')⟩ ≤ (‖Ψ(u)‖² + ‖Ψ(v')‖²)/2 ≤ 4 (3 D / c) |t - s|
  have hκ2_le : κ ^ 2 ≤ 1 / 4 := by nlinarith
  have hG_le : ∀ u ∈ Set.Icc (0 : ℝ) (κ ^ 2), ∀ v' ∈ Set.Icc (0 : ℝ) (κ ^ 2),
      (∑ i : Fin 4, ∑ j : Fin 4, cs i * cs j * eqGroundTempCov D (γ i u : ℝ) (γ j v' : ℝ)) ≤
      4 * (3 * D / thermalHeatCapacity) * |t - s| := by
    intro u hu v' hv'
    let Ψ : ℝ → Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) := fun w =>
      ∑ i : Fin 4, cs i • eqGroundFeatureL2 D hD (γ i w : ℝ)
    have hInnerG : (∑ i : Fin 4, ∑ j : Fin 4, cs i * cs j * eqGroundTempCov D (γ i u : ℝ) (γ j v' : ℝ)) =
        inner ℝ (Ψ u) (Ψ v') := by
      dsimp only [Ψ]; rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, conj_trivial, eqGroundFeatureL2_inner hD]; ring
    have hNormLe : ∀ w ∈ Set.Icc (0 : ℝ) (κ ^ 2), ‖Ψ w‖ ^ 2 ≤ 4 * (3 * D / thermalHeatCapacity) * |t - s| := by
      intro w hw
      have hSplit : Ψ w =
          (eqGroundFeatureL2 D hD (γ 0 w : ℝ) - eqGroundFeatureL2 D hD (γ 2 w : ℝ)) -
          (eqGroundFeatureL2 D hD (γ 1 w : ℝ) - eqGroundFeatureL2 D hD (γ 3 w : ℝ)) := by
        dsimp only [Ψ]; simp only [Fin.sum_univ_four, cs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_smul, neg_smul]
        abel
      have hPar : ‖Ψ w‖ ^ 2 ≤
          2 * ‖eqGroundFeatureL2 D hD (γ 0 w : ℝ) - eqGroundFeatureL2 D hD (γ 2 w : ℝ)‖ ^ 2 +
          2 * ‖eqGroundFeatureL2 D hD (γ 1 w : ℝ) - eqGroundFeatureL2 D hD (γ 3 w : ℝ)‖ ^ 2 := by
        rw [hSplit]
        have h1 := parallelogram_law_with_norm ℝ
          (eqGroundFeatureL2 D hD (γ 0 w : ℝ) - eqGroundFeatureL2 D hD (γ 2 w : ℝ))
          (eqGroundFeatureL2 D hD (γ 1 w : ℝ) - eqGroundFeatureL2 D hD (γ 3 w : ℝ))
        nlinarith [sq_nonneg ‖(eqGroundFeatureL2 D hD (γ 0 w : ℝ) - eqGroundFeatureL2 D hD (γ 2 w : ℝ)) +
          (eqGroundFeatureL2 D hD (γ 1 w : ℝ) - eqGroundFeatureL2 D hD (γ 3 w : ℝ))‖]
      have hd02 : |(γ 0 w : ℝ) - (γ 2 w : ℝ)| = |t - s| := by
        have h0 : (γ 0 w : ℝ) = t - w + 1 / 4 :=
          clampToWin_val_of_mem (by linarith [ht.1, hw.2]) (by linarith [ht.2, hw.1])
        have h2 : (γ 2 w : ℝ) = s - w + 1 / 4 :=
          clampToWin_val_of_mem (by linarith [hs.1, hw.2]) (by linarith [hs.2, hw.1])
        rw [h0, h2]; congr 1; ring
      have hd13 : |(γ 1 w : ℝ) - (γ 3 w : ℝ)| = |t - s| := by
        have h1 : (γ 1 w : ℝ) = t + 1 / 4 := clampToWin_val_of_mem (by linarith [ht.1]) ht.2
        have h3 : (γ 3 w : ℝ) = s + 1 / 4 := clampToWin_val_of_mem (by linarith [hs.1]) hs.2
        rw [h1, h3]; congr 1; ring
      have hb1 := (eqGroundFeatureL2_sub_norm_sq_le hD (γ 0 w : ℝ) (γ 2 w : ℝ)).trans_eq (by rw [hd02])
      have hb2 := (eqGroundFeatureL2_sub_norm_sq_le hD (γ 1 w : ℝ) (γ 3 w : ℝ)).trans_eq (by rw [hd13])
      linarith
    rw [hInnerG]
    have hCS : inner ℝ (Ψ u) (Ψ v') ≤ (‖Ψ u‖ ^ 2 + ‖Ψ v'‖ ^ 2) / 2 := by
      have h0 : 0 ≤ ‖Ψ u - Ψ v'‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at h0; linarith
    linarith [hNormLe u hu, hNormLe v' hv']
  have hContG : Continuous (fun p' : ℝ × ℝ =>
      ∑ i : Fin 4, ∑ j : Fin 4, cs i * cs j * eqGroundTempCov D (γ i p'.1 : ℝ) (γ j p'.2 : ℝ)) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_const.mul (Continuous.rpow_const ?_ fun p' => Or.inl ?_))
    · exact continuous_const.add (continuous_const.mul (continuous_abs.comp
        ((continuous_subtype_val.comp ((hγ i).comp continuous_fst)).sub
         (continuous_subtype_val.comp ((hγ j).comp continuous_snd)))))
    · linarith [mul_nonneg hD.le (abs_nonneg ((γ i p'.1 : ℝ) - (γ j p'.2 : ℝ)))]
  have hDouble : (∫ u in (0 : ℝ)..(κ ^ 2), ∫ v' in (0 : ℝ)..(κ ^ 2),
      ∑ i : Fin 4, ∑ j : Fin 4, cs i * cs j * eqGroundTempCov D (γ i u : ℝ) (γ j v' : ℝ)) ≤
      κ ^ 4 * (4 * (3 * D / thermalHeatCapacity) * |t - s|) := by
    have hIn : ∀ u ∈ Set.Icc (0 : ℝ) (κ ^ 2),
        (∫ v' in (0 : ℝ)..(κ ^ 2),
          ∑ i : Fin 4, ∑ j : Fin 4, cs i * cs j * eqGroundTempCov D (γ i u : ℝ) (γ j v' : ℝ)) ≤
        κ ^ 2 * (4 * (3 * D / thermalHeatCapacity) * |t - s|) := fun u hu => by
      have h := intervalIntegral.integral_mono_on (sq_nonneg κ)
        ((hContG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) 0 (κ ^ 2))
        intervalIntegrable_const fun v' hv' => hG_le u hu v' hv'
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
      exact h
    have hOut := intervalIntegral.integral_mono_on (sq_nonneg κ)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hContG 0 (κ ^ 2)).intervalIntegrable (μ := volume) 0 (κ ^ 2))
      intervalIntegrable_const hIn
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hOut
    linarith [hOut, show κ ^ 2 * (κ ^ 2 * (4 * (3 * D / thermalHeatCapacity) * |t - s|)) =
      κ ^ 4 * (4 * (3 * D / thermalHeatCapacity) * |t - s|) by ring]
  refine ⟨⟨max 0 _, le_max_left _ _⟩, ?_, hLaw⟩
  simp only [max_eq_right hv_nn]
  calc (1 / κ ^ 2) ^ 2 * (∫ u in (0 : ℝ)..(κ ^ 2), ∫ v' in (0 : ℝ)..(κ ^ 2),
        ∑ i : Fin 4, ∑ j : Fin 4, cs i * cs j * eqGroundTempCov D (γ i u : ℝ) (γ j v' : ℝ))
      ≤ (1 / κ ^ 2) ^ 2 * (κ ^ 4 * (4 * (3 * D / thermalHeatCapacity) * |t - s|)) :=
        mul_le_mul_of_nonneg_left hDouble (by positivity)
    _ = 4 * (3 * D / thermalHeatCapacity) * |t - s| := by field_simp [hκ.ne']

/-- Increments of the moving average: `M_κ(b) - M_κ(a)` is centered Gaussian with variance at most `(3 D / c) * ((b - a) / κ)²`,
for `0 < κ ≤ 1/2` and `0 ≤ a ≤ b ≤ 1`. -/
theorem mollEqGroundPath_inc_hasLaw {D κ a b : ℝ} (hD : 0 < D)
    (hκ : 0 < κ) (hκle : κ ≤ (2 : ℝ)⁻¹) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ v : NNReal, (v : ℝ) ≤ (3 * D / thermalHeatCapacity) * ((b - a) / κ) ^ 2 ∧
      HasLaw (fun ω => mollEqGroundPath D hD κ ω b - mollEqGroundPath D hD κ ω a)
        (gaussianReal 0 v) stdGaussianSeqMeasure := by
  let γ : Fin 2 → ℝ → Set.Icc (0 : ℝ) eqWinLen :=
    ![fun r => clampToWin r, fun r => clampToWin (r - κ ^ 2)]
  have hγ : ∀ i : Fin 2, Continuous (γ i) := fun i => by
    fin_cases i
    · exact clampToWin_continuous
    · exact clampToWin_continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨hv_nn, hLaw⟩ := integral_linComb_eqGroundWin_hasLaw hD (1 / κ ^ 2) a b
    (by positivity) hab ![1, -1] γ hγ
  have hFunEq : (fun ω => (1 / κ ^ 2) * ∫ r in a..b,
      ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i * eqGroundWinCont D hD ω (γ i r)) =
      fun ω => mollEqGroundPath D hD κ ω b - mollEqGroundPath D hD κ ω a := by
    funext ω
    have hf := eqGroundPath_continuous hD ω
    have hSimpl : (fun r : ℝ => ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i * eqGroundWinCont D hD ω (γ i r)) =
        fun r => eqGroundPath D hD ω r - eqGroundPath D hD ω (r - κ ^ 2) := by
      funext r; dsimp only [γ]; simp [Fin.sum_univ_two, eqGroundPath]; ring
    rw [hSimpl]
    unfold mollEqGroundPath
    rw [← mul_sub]
    congr 1
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (a - κ ^ 2) (b - κ ^ 2)) (hf.intervalIntegrable (μ := volume) (b - κ ^ 2) b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (a - κ ^ 2) a) (hf.intervalIntegrable (μ := volume) a b)
    have hShift := intervalIntegral.integral_comp_sub_right (eqGroundPath D hD ω) (κ ^ 2) (a := a) (b := b)
    have hSub : (∫ r in a..b, (eqGroundPath D hD ω r - eqGroundPath D hD ω (r - κ ^ 2))) =
        (∫ r in a..b, eqGroundPath D hD ω r) - (∫ r in a..b, eqGroundPath D hD ω (r - κ ^ 2)) :=
      intervalIntegral.integral_sub (hf.intervalIntegrable (μ := volume) a b)
        ((hf.comp (continuous_id.sub continuous_const)).intervalIntegrable (μ := volume) a b)
    rw [hSub, hShift]
    linarith
  rw [hFunEq] at hLaw
  have hκ2_le : κ ^ 2 ≤ 1 / 4 := by nlinarith
  have hG_le : ∀ r ∈ Set.Icc a b, ∀ r' ∈ Set.Icc a b,
      (∑ i : Fin 2, ∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j *
        eqGroundTempCov D (γ i r : ℝ) (γ j r' : ℝ)) ≤
      (3 * D / thermalHeatCapacity) * κ ^ 2 := by
    intro r hr r' hr'
    let Ψ : ℝ → Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) := fun w =>
      eqGroundFeatureL2 D hD (γ 0 w : ℝ) - eqGroundFeatureL2 D hD (γ 1 w : ℝ)
    have hInnerG : (∑ i : Fin 2, ∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j *
        eqGroundTempCov D (γ i r : ℝ) (γ j r' : ℝ)) = inner ℝ (Ψ r) (Ψ r') := by
      dsimp only [Ψ]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        eqGroundFeatureL2_inner hD, eqGroundFeatureL2_inner hD,
        eqGroundFeatureL2_inner hD, eqGroundFeatureL2_inner hD]
      simp [Fin.sum_univ_two]; ring
    have hNormLe : ∀ w ∈ Set.Icc a b, ‖Ψ w‖ ^ 2 ≤ (3 * D / thermalHeatCapacity) * κ ^ 2 := by
      intro w hw
      have hd : |(γ 0 w : ℝ) - (γ 1 w : ℝ)| = κ ^ 2 := by
        have h0 : (γ 0 w : ℝ) = w + 1 / 4 :=
          clampToWin_val_of_mem (by linarith [ha, hw.1]) (by linarith [hb, hw.2])
        have h1 : (γ 1 w : ℝ) = w - κ ^ 2 + 1 / 4 :=
          clampToWin_val_of_mem (by linarith [ha, hw.1]) (by linarith [hb, hw.2, sq_nonneg κ])
        rw [h0, h1, show (w + 1 / 4) - (w - κ ^ 2 + 1 / 4) = κ ^ 2 by ring, abs_of_nonneg (sq_nonneg κ)]
      exact (eqGroundFeatureL2_sub_norm_sq_le hD (γ 0 w : ℝ) (γ 1 w : ℝ)).trans_eq (by rw [hd])
    rw [hInnerG]
    have hCS : inner ℝ (Ψ r) (Ψ r') ≤ (‖Ψ r‖ ^ 2 + ‖Ψ r'‖ ^ 2) / 2 := by
      have h0 : 0 ≤ ‖Ψ r - Ψ r'‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at h0; linarith
    linarith [hNormLe r hr, hNormLe r' hr']
  have hContG : Continuous (fun p' : ℝ × ℝ =>
      ∑ i : Fin 2, ∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j *
        eqGroundTempCov D (γ i p'.1 : ℝ) (γ j p'.2 : ℝ)) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_const.mul (Continuous.rpow_const ?_ fun p' => Or.inl ?_))
    · exact continuous_const.add (continuous_const.mul (continuous_abs.comp
        ((continuous_subtype_val.comp ((hγ i).comp continuous_fst)).sub
         (continuous_subtype_val.comp ((hγ j).comp continuous_snd)))))
    · linarith [mul_nonneg hD.le (abs_nonneg ((γ i p'.1 : ℝ) - (γ j p'.2 : ℝ)))]
  have hDouble : (∫ r in a..b, ∫ r' in a..b,
      ∑ i : Fin 2, ∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j *
        eqGroundTempCov D (γ i r : ℝ) (γ j r' : ℝ)) ≤
      (b - a) ^ 2 * ((3 * D / thermalHeatCapacity) * κ ^ 2) := by
    have hIn : ∀ r ∈ Set.Icc a b,
        (∫ r' in a..b, ∑ i : Fin 2, ∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j *
          eqGroundTempCov D (γ i r : ℝ) (γ j r' : ℝ)) ≤
        (b - a) * ((3 * D / thermalHeatCapacity) * κ ^ 2) := fun r hr => by
      have h := intervalIntegral.integral_mono_on hab
        ((hContG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (μ := volume) a b)
        intervalIntegrable_const fun r' hr' => hG_le r hr r' hr'
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      exact h
    have hOut := intervalIntegral.integral_mono_on hab
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hContG a b).intervalIntegrable (μ := volume) a b)
      intervalIntegrable_const hIn
    rw [intervalIntegral.integral_const, smul_eq_mul] at hOut
    linarith [hOut, show (b - a) * ((b - a) * ((3 * D / thermalHeatCapacity) * κ ^ 2)) =
      (b - a) ^ 2 * ((3 * D / thermalHeatCapacity) * κ ^ 2) by ring]
  refine ⟨⟨max 0 _, le_max_left _ _⟩, ?_, hLaw⟩
  simp only [max_eq_right hv_nn]
  calc (1 / κ ^ 2) ^ 2 * (∫ r in a..b, ∫ r' in a..b,
        ∑ i : Fin 2, ∑ j : Fin 2, (![1, -1] : Fin 2 → ℝ) i * (![1, -1] : Fin 2 → ℝ) j *
          eqGroundTempCov D (γ i r : ℝ) (γ j r' : ℝ))
      ≤ (1 / κ ^ 2) ^ 2 * ((b - a) ^ 2 * ((3 * D / thermalHeatCapacity) * κ ^ 2)) :=
        mul_le_mul_of_nonneg_left hDouble (by positivity)
    _ = (3 * D / thermalHeatCapacity) * ((b - a) / κ) ^ 2 := by field_simp [hκ.ne']

/-! ### Short-time blocks, and the paths in `HermitePath4` -/

/-- Increments of `eqGroundPath` over intervals of length `ℓ ≤ 1`: `X_eq(kℓ + ℓ) - X_eq(kℓ) = B_k + R_k`. The `B_k` are
independent with the law `N(0, (3 D / c) ℓ)`, and `R_k` is centered Gaussian with variance at most `(15 D² / (4 c)) ℓ²`. -/
theorem eqGroundPath_short_time_blocks {D ℓ : ℝ} (hD : 0 < D) (hℓ : 0 < ℓ) (_hℓ1 : ℓ ≤ 1) :
    let m₀ : ℕ := Nat.floor (1 / ℓ)
    ∃ (B R : Fin m₀ → (ℕ → ℝ) → ℝ),
      (∀ ω : ℕ → ℝ, ∀ k : Fin m₀,
        eqGroundPath D hD ω (((k : ℕ) : ℝ) * ℓ + ℓ) -
          eqGroundPath D hD ω (((k : ℕ) : ℝ) * ℓ) = B k ω + R k ω) ∧
      ProbabilityTheory.iIndepFun B stdGaussianSeqMeasure ∧
      (∀ k : Fin m₀,
        ProbabilityTheory.HasLaw (B k)
          (ProbabilityTheory.gaussianReal 0
            ⟨(3 * D / thermalHeatCapacity) * ℓ, by unfold thermalHeatCapacity; positivity⟩)
          stdGaussianSeqMeasure) ∧
      (∀ k : Fin m₀, ∃ v : NNReal, (v : ℝ) ≤ (15 * D ^ 2 / (4 * thermalHeatCapacity)) * ℓ ^ 2 ∧
        ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure) := by
  set m₀ : ℕ := Nat.floor (1 / ℓ)
  have hEnd : ∀ k : Fin m₀, (((k : ℕ) : ℝ) * ℓ + ℓ) ≤ 1 := fun k => by
    have hk : (k : ℕ) + 1 ≤ m₀ := k.2
    have h1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / ℓ :=
      le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
    push_cast at h1
    have h2 := (le_div_iff₀ hℓ).mp h1
    linarith
  have hStepLe : ∀ k : Fin m₀, ((k : ℕ) : ℝ) * ℓ + 1 / 4 ≤ ((k : ℕ) : ℝ) * ℓ + ℓ + 1 / 4 :=
    fun _ => by linarith
  let β : Fin m₀ → Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) := fun k =>
    eqGroundBlockL2 D hD (hStepLe k)
  let B : Fin m₀ → (ℕ → ℝ) → ℝ := fun k =>
    eqGaussSum (eqHilbertCoord (β k)) (eqHilbertCoord_summable_sq (β k))
  let R : Fin m₀ → (ℕ → ℝ) → ℝ := fun k ω =>
    (eqGroundPath D hD ω (((k : ℕ) : ℝ) * ℓ + ℓ) - eqGroundPath D hD ω (((k : ℕ) : ℝ) * ℓ)) - B k ω
  refine ⟨B, R, fun ω k => by dsimp only [R]; ring, ?_, ?_, ?_⟩
  · -- The blocks B_k are independent
    refine eqGaussSum_iIndepFun_of_orthogonal (fun k => eqHilbertCoord_summable_sq (β k)) ?_
    intro i j hij
    rw [(eqHilbertCoord_hasSum (β i) (β j)).tsum_eq]
    refine eqGroundBlockL2_orth_of_disjoint hD (hStepLe i) (hStepLe j) ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · left
      have hnat : (i : ℕ) + 1 ≤ (j : ℕ) := hlt
      have hcast : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hnat
      nlinarith
    · right
      have hnat : (j : ℕ) + 1 ≤ (i : ℕ) := hgt
      have hcast : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hnat
      nlinarith
  · -- The variance of B_k is (3 D / c) ℓ
    intro k
    have hL := eqGaussSum_hasLaw (eqHilbertCoord_summable_sq (β k))
    have hVar : (∑' n, (eqHilbertCoord (β k) n) ^ 2) = (3 * D / thermalHeatCapacity) * ℓ := by
      rw [eqHilbertCoord_tsum_sq, ← real_inner_self_eq_norm_sq, eqGroundBlockL2_norm_sq hD (hStepLe k)]
      ring
    convert hL using 1; congr 1; exact Subtype.ext hVar.symm
  · -- The quadratic bound for the remainder R_k
    intro k
    let a_k : ℝ := ((k : ℕ) : ℝ) * ℓ + 1 / 4
    let b_k : ℝ := ((k : ℕ) : ℝ) * ℓ + ℓ + 1 / 4
    let resVec : Lp ℝ 2 ((volume : Measure Vec3).prod (volume : Measure ℝ)) :=
      (eqGroundFeatureL2 D hD b_k - eqGroundFeatureL2 D hD a_k) - β k
    have hResBound : ‖resVec‖ ^ 2 ≤ (15 * D ^ 2 / (4 * thermalHeatCapacity)) * ℓ ^ 2 := by
      have h := eqGroundResidualL2_norm_sq_le hD (hStepLe k)
      have hsub : b_k - a_k = ℓ := by dsimp [a_k, b_k]; ring
      simpa only [resVec, β, a_k, b_k, hsub] using h
    -- Express R k as a.e. equal to `eqGaussSum (eqHilbertCoord resVec)`
    let us : Fin 3 → ℕ → ℝ :=
      ![eqHilbertCoord (eqGroundFeatureL2 D hD b_k),
        eqHilbertCoord (eqGroundFeatureL2 D hD a_k),
        eqHilbertCoord (β k)]
    let cs : Fin 3 → ℝ := ![1, -1, -1]
    have hCoordEq : ∀ n, (∑ i : Fin 3, cs i * us i n) = eqHilbertCoord resVec n := fun n => by
      simp only [Fin.sum_univ_three, cs, us, resVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, eqHilbertCoord_sub]
      ring
    have hSumm3 : Summable (fun n => (∑ i : Fin 3, cs i * us i n) ^ 2) := by
      simp_rw [hCoordEq]; exact eqHilbertCoord_summable_sq resVec
    have hAeComb := eqGaussSum_finset_sum cs us
      (fun i => by fin_cases i <;> exact eqHilbertCoord_summable_sq _) hSumm3
    have hModB := eqGroundWinCont_mod hD (clampToWin (((k : ℕ) : ℝ) * ℓ + ℓ))
    have hModA := eqGroundWinCont_mod hD (clampToWin (((k : ℕ) : ℝ) * ℓ))
    have hClampB : (clampToWin (((k : ℕ) : ℝ) * ℓ + ℓ) : ℝ) = b_k :=
      clampToWin_val_of_mem (by linarith [mul_nonneg (Nat.cast_nonneg (k : ℕ)) hℓ.le]) (hEnd k)
    have hClampA : (clampToWin (((k : ℕ) : ℝ) * ℓ) : ℝ) = a_k :=
      clampToWin_val_of_mem (by linarith [mul_nonneg (Nat.cast_nonneg (k : ℕ)) hℓ.le]) (by linarith [hEnd k])
    have hAeRes : eqGaussSum (fun n => ∑ i : Fin 3, cs i * us i n) hSumm3 =ᵐ[stdGaussianSeqMeasure] R k := by
      filter_upwards [hAeComb, hModB, hModA] with ω hC hMB hMA
      rw [hC, Fin.sum_univ_three]
      simp only [cs, us, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, one_mul, neg_mul]
      dsimp only [R, B, eqGroundPath]
      rw [hMB, hMA, hClampB, hClampA]
      unfold eqGroundRaw; ring
    refine ⟨⟨∑' n, (∑ i : Fin 3, cs i * us i n) ^ 2, tsum_nonneg fun _ => sq_nonneg _⟩, ?_,
      (eqGaussSum_hasLaw hSumm3).congr hAeRes.symm⟩
    change (∑' n, (∑ i : Fin 3, cs i * us i n) ^ 2) ≤ _
    simp_rw [hCoordEq]
    rw [eqHilbertCoord_tsum_sq resVec]
    exact hResBound

/-- The path in `HermitePath4` whose ground temperature mode is `eqGroundPath`. All other modes are `0`. -/
noncomputable def eqGroundHermitePath (D : ℝ) (hD : 0 < D) (ω : ℕ → ℝ) : HermitePath4 :=
  fun t j c => if j = 0 ∧ c = tempCoord then eqGroundPath D hD ω t else 0

/-- The path in `HermitePath4` whose ground temperature mode is `mollEqGroundPath`. All other modes are `0`. -/
noncomputable def mollEqGroundHermitePath (D : ℝ) (hD : 0 < D) (κ : ℝ) (ω : ℕ → ℝ) : HermitePath4 :=
  fun t j c => if j = 0 ∧ c = tempCoord then mollEqGroundPath D hD κ ω t else 0

lemma eqGroundHermitePath_measurable {D : ℝ} (hD : 0 < D) : Measurable (eqGroundHermitePath D hD) := by
  refine measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun c => ?_
  unfold eqGroundHermitePath
  split_ifs
  · exact eqGroundPath_measurable_at hD t
  · exact measurable_const

lemma mollEqGroundHermitePath_measurable {D κ : ℝ} (hD : 0 < D) (hκ : 0 < κ) :
    Measurable (mollEqGroundHermitePath D hD κ) := by
  refine measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun c => ?_
  unfold mollEqGroundHermitePath
  split_ifs
  · exact mollEqGroundPath_measurable_at hD hκ t
  · exact measurable_const

lemma eqGroundHermitePath_continuousOnH10 {D : ℝ} (hD : 0 < D) (ω : ℕ → ℝ) :
    ContinuousOnH10 1 (eqGroundHermitePath D hD ω) :=
  continuousOnH10_single_mode_real (eqGroundPath D hD ω) (eqGroundPath_continuous hD ω).continuousOn

lemma mollEqGroundHermitePath_continuousOnH10 {D : ℝ} (hD : 0 < D) (κ : ℝ) (ω : ℕ → ℝ) :
    ContinuousOnH10 1 (mollEqGroundHermitePath D hD κ ω) :=
  continuousOnH10_single_mode_real (mollEqGroundPath D hD κ ω)
    (mollEqGroundPath_continuous hD κ ω).continuousOn

lemma eqGroundPath_maxAbsInc_integrable {D ℓ : ℝ} (hD : 0 < D) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    Integrable (fun ω => maxAbsInc 1 ℓ (fun t => eqGroundHermitePath D hD ω t 0 tempCoord))
      stdGaussianSeqMeasure := by
  unfold maxAbsInc
  split_ifs with h
  · set m₀ : ℕ := Nat.floor (1 / ℓ)
    have hm₀ : 0 < m₀ := Nat.floor_pos.mpr ((one_le_div hℓ).mpr hℓ1)
    have hne : (Finset.univ : Finset (Fin m₀)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm₀)
    have hEach : ∀ k : Fin m₀, ∃ v : NNReal, (v : ℝ) ≤ (3 * D / thermalHeatCapacity) * ℓ ∧
        HasLaw (fun ω => eqGroundPath D hD ω ((((k : ℕ) : ℝ) + 1) * ℓ) -
            eqGroundPath D hD ω (((k : ℕ) : ℝ) * ℓ))
          (gaussianReal 0 v) stdGaussianSeqMeasure := fun k => by
      have hk1 : (((k : ℕ) : ℝ) + 1) * ℓ ≤ 1 := by
        have hk : (k : ℕ) + 1 ≤ m₀ := k.2
        have h1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / ℓ :=
          le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
        push_cast at h1; exact (le_div_iff₀ hℓ).mp h1
      let ts : Fin 2 → Set.Icc (-(1 / 4 : ℝ)) 1 :=
        ![⟨(((k : ℕ) : ℝ) + 1) * ℓ, by linarith [mul_nonneg (Nat.cast_nonneg (k : ℕ)) hℓ.le], hk1⟩,
          ⟨((k : ℕ) : ℝ) * ℓ, by linarith [mul_nonneg (Nat.cast_nonneg (k : ℕ)) hℓ.le], by linarith⟩]
      obtain ⟨v, hvEq, hLaw⟩ := eqGroundPath_hasLaw_linearComb hD 2 ts ![1, -1]
      have hFun : (fun ω => ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i * eqGroundPath D hD ω (ts i : ℝ)) =
          fun ω => eqGroundPath D hD ω ((((k : ℕ) : ℝ) + 1) * ℓ) -
            eqGroundPath D hD ω (((k : ℕ) : ℝ) * ℓ) := by
        funext ω; simp [Fin.sum_univ_two, ts]; ring
      rw [hFun] at hLaw
      refine ⟨v, ?_, hLaw⟩
      have hExp : (v : ℝ) = 2 * (eqGroundTempCov D 0 0 -
          eqGroundTempCov D ((((k : ℕ) : ℝ) + 1) * ℓ) (((k : ℕ) : ℝ) * ℓ)) := by
        rw [hvEq]; dsimp only [ts]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          eqGroundTempCov_diag, eqGroundTempCov_symm D (((k : ℕ) : ℝ) * ℓ)]; ring
      rw [hExp, ← eqGroundFeatureL2_sub_norm_sq hD]
      have hd : |(((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ| = ℓ := by
        rw [show (((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ = ℓ by ring, abs_of_pos hℓ]
      exact (eqGroundFeatureL2_sub_norm_sq_le hD _ _).trans_eq (by rw [hd])
    choose v hv hLaw using hEach
    set σ : ℝ := Real.sqrt ((3 * D / thermalHeatCapacity) * ℓ)
    have hσ : 0 < σ := Real.sqrt_pos.mpr (by unfold thermalHeatCapacity; positivity)
    have hBound := finite_gaussian_max_upper_bound_proof stdGaussianSeqMeasure
      (Finset.univ : Finset (Fin m₀)) hne σ hσ v
      (fun k _ => (hv k).trans_eq (Real.sq_sqrt (by unfold thermalHeatCapacity; positivity)).symm)
      (fun k ω => eqGroundPath D hD ω ((((k : ℕ) : ℝ) + 1) * ℓ) - eqGroundPath D hD ω (((k : ℕ) : ℝ) * ℓ))
      (fun k _ => hLaw k)
    refine hBound.1.congr (Eventually.of_forall fun ω => le_antisymm ?_ ?_)
    · refine Finset.sup'_le hne _ fun k _ => ?_
      have hle := Finset.le_sup' (f := fun j : ℕ =>
        |eqGroundHermitePath D hD ω (((j : ℝ) + 1) * ℓ) 0 tempCoord -
          eqGroundHermitePath D hD ω ((j : ℝ) * ℓ) 0 tempCoord|) (Finset.mem_range.mpr k.2)
      simpa only [eqGroundHermitePath, and_self, ↓reduceIte] using hle
    · refine Finset.sup'_le _ _ fun k hk => ?_
      have hle := Finset.le_sup' (f := fun j : Fin m₀ =>
        |eqGroundPath D hD ω ((((j : ℕ) : ℝ) + 1) * ℓ) - eqGroundPath D hD ω (((j : ℕ) : ℝ) * ℓ)|)
        (Finset.mem_univ ⟨k, Finset.mem_range.mp hk⟩)
      simpa only [eqGroundHermitePath, and_self, ↓reduceIte] using hle
  · exact integrable_const 0

lemma mollEqGroundPath_maxAbsInc_integrable {D κ ℓ : ℝ} (hD : 0 < D)
    (hκ : 0 < κ) (hκle : κ ≤ (2 : ℝ)⁻¹) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    Integrable (fun ω => maxAbsInc 1 ℓ (fun t => mollEqGroundHermitePath D hD κ ω t 0 tempCoord))
      stdGaussianSeqMeasure := by
  unfold maxAbsInc
  split_ifs with h
  · set m₀ : ℕ := Nat.floor (1 / ℓ)
    have hm₀ : 0 < m₀ := Nat.floor_pos.mpr ((one_le_div hℓ).mpr hℓ1)
    have hne : (Finset.univ : Finset (Fin m₀)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm₀)
    have hEach : ∀ k : Fin m₀, ∃ v : NNReal, (v : ℝ) ≤ (3 * D / thermalHeatCapacity) * (ℓ / κ) ^ 2 ∧
        HasLaw (fun ω => mollEqGroundPath D hD κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) -
            mollEqGroundPath D hD κ ω (((k : ℕ) : ℝ) * ℓ))
          (gaussianReal 0 v) stdGaussianSeqMeasure := fun k => by
      have hk1 : (((k : ℕ) : ℝ) + 1) * ℓ ≤ 1 := by
        have hk : (k : ℕ) + 1 ≤ m₀ := k.2
        have h1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / ℓ :=
          le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
        push_cast at h1; exact (le_div_iff₀ hℓ).mp h1
      have hL := mollEqGroundPath_inc_hasLaw hD hκ hκle
        (a := ((k : ℕ) : ℝ) * ℓ) (b := (((k : ℕ) : ℝ) + 1) * ℓ) (by positivity) (by nlinarith) hk1
      simpa only [show (((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ = ℓ by ring] using hL
    choose v hv hLaw using hEach
    set σ : ℝ := Real.sqrt (3 * D / thermalHeatCapacity) * (ℓ / κ)
    have hσ : 0 < σ := mul_pos (Real.sqrt_pos.mpr (by unfold thermalHeatCapacity; positivity)) (div_pos hℓ hκ)
    have hBound := finite_gaussian_max_upper_bound_proof stdGaussianSeqMeasure
      (Finset.univ : Finset (Fin m₀)) hne σ hσ v
      (fun k _ => by
        refine (hv k).trans_eq ?_
        dsimp only [σ]; rw [mul_pow, Real.sq_sqrt (by unfold thermalHeatCapacity; positivity)])
      (fun k ω => mollEqGroundPath D hD κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) -
        mollEqGroundPath D hD κ ω (((k : ℕ) : ℝ) * ℓ))
      (fun k _ => hLaw k)
    refine hBound.1.congr (Eventually.of_forall fun ω => le_antisymm ?_ ?_)
    · refine Finset.sup'_le hne _ fun k _ => ?_
      have hle := Finset.le_sup' (f := fun j : ℕ =>
        |mollEqGroundHermitePath D hD κ ω (((j : ℝ) + 1) * ℓ) 0 tempCoord -
          mollEqGroundHermitePath D hD κ ω ((j : ℝ) * ℓ) 0 tempCoord|) (Finset.mem_range.mpr k.2)
      simpa only [mollEqGroundHermitePath, and_self, ↓reduceIte] using hle
    · refine Finset.sup'_le _ _ fun k hk => ?_
      have hle := Finset.le_sup' (f := fun j : Fin m₀ =>
        |mollEqGroundPath D hD κ ω ((((j : ℕ) : ℝ) + 1) * ℓ) -
          mollEqGroundPath D hD κ ω (((j : ℕ) : ℝ) * ℓ)|)
        (Finset.mem_univ ⟨k, Finset.mem_range.mp hk⟩)
      simpa only [mollEqGroundHermitePath, and_self, ↓reduceIte] using hle
  · exact integrable_const 0

/-- Section 6.5, an example with the temperature of the equilibrium fluid in the ground Hermite mode, for `D > 0` and
`T = 1`. On `(ℕ → ℝ, N(0, 1)^ℕ)` there is a path `X_fl` whose ground temperature mode on `[-1/4, 1]` is a centered Gaussian
process with the covariance `(2/5) (1 + D |t - s|)^{-3/2}` (`eqGroundTempCov`), so its variance at `t = 0` is `2/5`. This
covariance `K` satisfies `K(h)² < K(2h) K(0)` for `h > 0`, so the process is not an Ornstein-Uhlenbeck process.

The path `X_kin κ` has as its ground temperature mode the average of that of `X_fl` over `[t - κ², t]`. It is a model and
not the kinetic field. For `0 < κ ≤ 1/2` the difference of the two modes has variance at most `(3D/(2c)) κ²`. Over short
intervals of length `ℓ` the increments of `X_fl` are sums of independent variables of variance `(3D/c) ℓ` and remainders
of variance at most `15 D² ℓ² / (4c)`. For small `κ` the pair is an `IsPathCoupling` with error at most
`C_T κ √(log(1/κ))`, and every `IsPathCoupling` of the same laws has error at least `c_T κ √(log(1/κ))`. For the kinetic
field, all modes and moving backgrounds the theorem is `fluctuation_coupling_rate` in `Paper/FluctuationTheorem.lean`. -/
theorem equilibrium_ground_mode_path_coupling_realization_exists_proof
    {D : ℝ} (hD : 0 < D) :
    let T : ℝ := 1
    let κ₁ : ℝ := (2 : ℝ)⁻¹
    let σ_D : ℝ := Real.sqrt (3 * D / thermalHeatCapacity)
    let C_rem : ℝ := Real.sqrt (15 / (4 * thermalHeatCapacity)) * D
    let X_fl := eqGroundHermitePath D hD
    let X_kin := mollEqGroundHermitePath D hD
    let flPathLaw : Measure HermitePath4 := stdGaussianSeqMeasure.map X_fl
    let kinPathLaw : ℝ → Measure HermitePath4 := fun κ => stdGaussianSeqMeasure.map (X_kin κ)
    let fluidMax : ℝ → ℝ := fun ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂flPathLaw
    let kinMax : ℝ → ℝ → ℝ := fun κ ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂(kinPathLaw κ)
    IsGaussianProcess (fun (t : Set.Icc (-(1 / 4 : ℝ)) 1) ω => X_fl ω (t : ℝ) 0 tempCoord)
      stdGaussianSeqMeasure ∧
    (∀ t s : Set.Icc (-(1 / 4 : ℝ)) 1,
      Integrable (fun ω => X_fl ω (t : ℝ) 0 tempCoord) stdGaussianSeqMeasure ∧
      (∫ ω, X_fl ω (t : ℝ) 0 tempCoord ∂stdGaussianSeqMeasure) = 0 ∧
      Integrable (fun ω => X_fl ω (t : ℝ) 0 tempCoord * X_fl ω (s : ℝ) 0 tempCoord)
        stdGaussianSeqMeasure ∧
      (∫ ω, X_fl ω (t : ℝ) 0 tempCoord * X_fl ω (s : ℝ) 0 tempCoord ∂stdGaussianSeqMeasure) =
        eqGroundTempCov D (t : ℝ) (s : ℝ)) ∧
    (∫ ω, (X_fl ω 0 0 tempCoord) ^ 2 ∂stdGaussianSeqMeasure) = 2 / 5 ∧
    (∀ h : ℝ, 0 < h →
      (eqGroundTempCov D h 0) ^ 2 < eqGroundTempCov D (2 * h) 0 * eqGroundTempCov D 0 0) ∧
    (∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
      (∀ ω t, X_kin κ ω t 0 tempCoord =
        (1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, X_fl ω r 0 tempCoord) ∧
      Measurable (X_kin κ) ∧
      Measurable X_fl ∧
      (∀ ω, ContinuousOnH10 T (X_kin κ ω)) ∧
      (∀ ω, ContinuousOnH10 T (X_fl ω)) ∧
      (∀ t ∈ Set.Icc 0 T,
        ∃ v : NNReal, (v : ℝ) ≤ (σ_D ^ 2 / 2) * κ ^ 2 ∧
          ProbabilityTheory.HasLaw (fun ω => X_kin κ ω t 0 tempCoord - X_fl ω t 0 tempCoord)
            (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure) ∧
      (∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        ∃ v : NNReal, (v : ℝ) ≤ (2 * σ_D) ^ 2 * |t - s| ∧
          ProbabilityTheory.HasLaw
            (fun ω => (X_kin κ ω t 0 tempCoord - X_fl ω t 0 tempCoord) -
              (X_kin κ ω s 0 tempCoord - X_fl ω s 0 tempCoord))
            (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure) ∧
      (∀ (ℓ : ℝ) (hℓ : 0 < ℓ), ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
        ∃ (B R : Fin (Nat.floor (T / ℓ)) → (ℕ → ℝ) → ℝ),
          (∀ ω : ℕ → ℝ, ∀ k : Fin (Nat.floor (T / ℓ)),
            X_fl ω (((k : ℕ) : ℝ) * ℓ + ℓ) 0 tempCoord -
              X_fl ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord = B k ω + R k ω) ∧
          ProbabilityTheory.iIndepFun B stdGaussianSeqMeasure ∧
          (∀ k : Fin (Nat.floor (T / ℓ)),
            ProbabilityTheory.HasLaw (B k)
              (ProbabilityTheory.gaussianReal 0 ⟨σ_D ^ 2 * ℓ, mul_nonneg (sq_nonneg _) hℓ.le⟩)
              stdGaussianSeqMeasure) ∧
          (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_rem * ℓ) ^ 2 ∧
            ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure) ∧
          (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (σ_D * (ℓ / κ)) ^ 2 ∧
            ProbabilityTheory.HasLaw
              (fun ω => X_kin κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) 0 tempCoord -
                X_kin κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord)
              (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure))) ∧
    (∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        let supCost₀ : (ℕ → ℝ) → ℝ := fun ω =>
          sSup ((fun t => hermiteDistNeg10 (X_kin κ ω t) (X_fl ω t)) '' Set.Icc 0 T)
        IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax
          (ℕ → ℝ) stdGaussianSeqMeasure (X_kin κ) X_fl supCost₀ ∧
        (Integrable (fun ω => (supCost₀ ω) ^ 2) stdGaussianSeqMeasure ∧
         Real.sqrt (∫ ω, (supCost₀ ω) ^ 2 ∂stdGaussianSeqMeasure) ≤
           C_T * κ * Real.sqrt (Real.log (1 / κ))) ∧
        (∀ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω)
          (Y_kin Y_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax Ω ν Y_kin Y_fl E_sup →
          let supCost : Ω → ℝ := fun ω =>
            sSup ((fun t => hermiteDistNeg10 (Y_kin ω t) (Y_fl ω t)) '' Set.Icc 0 T)
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤
            Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂ν))) := by
  set σ_D : ℝ := Real.sqrt (3 * D / thermalHeatCapacity)
  set C_rem : ℝ := Real.sqrt (15 / (4 * thermalHeatCapacity)) * D
  have hσ_pos : 0 < σ_D := Real.sqrt_pos.mpr (by unfold thermalHeatCapacity; positivity)
  have hCrem_pos : 0 < C_rem := mul_pos (Real.sqrt_pos.mpr (by unfold thermalHeatCapacity; positivity)) hD
  have hσ_sq : σ_D ^ 2 = 3 * D / thermalHeatCapacity :=
    Real.sq_sqrt (by unfold thermalHeatCapacity; positivity)
  have hCrem_sq : C_rem ^ 2 = 15 * D ^ 2 / (4 * thermalHeatCapacity) := by
    dsimp only [C_rem]
    rw [mul_pow, Real.sq_sqrt (by unfold thermalHeatCapacity; positivity)]; ring
  obtain ⟨hGP, hCent, hCov⟩ := eqGroundPath_isGaussianProcess_and_cov hD
  have hDiffMargin : ∀ κ : ℝ, 0 < κ → κ ≤ min (2 : ℝ)⁻¹ (2 : ℝ)⁻¹ →
      ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (2 * σ_D * N5 * κ) ^ 2 ∧
          ProbabilityTheory.HasLaw
            (fun ω => mollEqGroundHermitePath D hD κ ω t j c - eqGroundHermitePath D hD ω t j c)
            (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure := by
    intro κ hκ hκle j c t ht N5
    by_cases hjc : j = 0 ∧ c = tempCoord
    · obtain ⟨hj, hc⟩ := hjc; subst hj hc
      have hN5 : N5 = 1 := by dsimp [N5]; simp
      obtain ⟨v, hv, hLaw⟩ := mollEqGroundPath_diff_margin_hasLaw hD hκ (by linarith [min_le_left (2 : ℝ)⁻¹ (2 : ℝ)⁻¹]) ht
      refine ⟨v, ?_, by simpa [mollEqGroundHermitePath, eqGroundHermitePath] using hLaw⟩
      rw [hN5]
      have h2 : (3 * D / (2 * thermalHeatCapacity)) * κ ^ 2 = (σ_D ^ 2 / 2) * κ ^ 2 := by rw [hσ_sq]; ring
      nlinarith [sq_nonneg σ_D, sq_nonneg κ]
    · refine ⟨0, by positivity, ?_⟩
      have hFun : (fun ω => mollEqGroundHermitePath D hD κ ω t j c - eqGroundHermitePath D hD ω t j c) =
          fun _ => 0 := by
        funext ω; unfold mollEqGroundHermitePath eqGroundHermitePath
        rw [ite_eq_right hjc, ite_eq_right hjc, sub_self]
      rw [hFun, gaussianReal_zero_var]; exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  have hDiffInc : ∀ κ : ℝ, 0 < κ → κ ≤ min (2 : ℝ)⁻¹ (2 : ℝ)⁻¹ →
      ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (2 * σ_D * N5) ^ 2 * |t - s| ∧
          ProbabilityTheory.HasLaw
            (fun ω => (mollEqGroundHermitePath D hD κ ω t j c - eqGroundHermitePath D hD ω t j c) -
              (mollEqGroundHermitePath D hD κ ω s j c - eqGroundHermitePath D hD ω s j c))
            (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure := by
    intro κ hκ hκle j c s hs t ht N5
    by_cases hjc : j = 0 ∧ c = tempCoord
    · obtain ⟨hj, hc⟩ := hjc; subst hj hc
      have hN5 : N5 = 1 := by dsimp [N5]; simp
      obtain ⟨v, hv, hLaw⟩ := mollEqGroundPath_diff_inc_hasLaw hD hκ (by linarith [min_le_left (2 : ℝ)⁻¹ (2 : ℝ)⁻¹]) hs ht
      refine ⟨v, ?_, by simpa [mollEqGroundHermitePath, eqGroundHermitePath] using hLaw⟩
      rw [hN5, mul_one, mul_pow, hσ_sq]; norm_num at hv ⊢; exact hv
    · refine ⟨0, by positivity, ?_⟩
      have hFun : (fun ω => (mollEqGroundHermitePath D hD κ ω t j c - eqGroundHermitePath D hD ω t j c) -
          (mollEqGroundHermitePath D hD κ ω s j c - eqGroundHermitePath D hD ω s j c)) = fun _ => 0 := by
        funext ω; unfold mollEqGroundHermitePath eqGroundHermitePath
        rw [ite_eq_right hjc, ite_eq_right hjc, ite_eq_right hjc, ite_eq_right hjc]; ring
      rw [hFun, gaussianReal_zero_var]; exact ⟨aemeasurable_const, by simp [Measure.map_const]⟩
  have hShortTime : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ (2 : ℝ)⁻¹ → (hℓ : 0 < ℓ) → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ 1 →
      ∃ (B R : Fin (Nat.floor (1 / ℓ)) → (ℕ → ℝ) → ℝ),
        (∀ ω : ℕ → ℝ, ∀ k : Fin (Nat.floor (1 / ℓ)),
          eqGroundHermitePath D hD ω (((k : ℕ) : ℝ) * ℓ + ℓ) 0 tempCoord -
            eqGroundHermitePath D hD ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord = B k ω + R k ω) ∧
        ProbabilityTheory.iIndepFun B stdGaussianSeqMeasure ∧
        (∀ k : Fin (Nat.floor (1 / ℓ)),
          ProbabilityTheory.HasLaw (B k)
            (ProbabilityTheory.gaussianReal 0 ⟨σ_D ^ 2 * ℓ, mul_nonneg (sq_nonneg _) hℓ.le⟩)
            stdGaussianSeqMeasure) ∧
        (∀ k : Fin (Nat.floor (1 / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_rem * ℓ) ^ 2 ∧
          ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure) ∧
        (∀ k : Fin (Nat.floor (1 / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (σ_D * (ℓ / κ)) ^ 2 ∧
          ProbabilityTheory.HasLaw
            (fun ω => mollEqGroundHermitePath D hD κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) 0 tempCoord -
              mollEqGroundHermitePath D hD κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord)
            (ProbabilityTheory.gaussianReal 0 v) stdGaussianSeqMeasure) := by
    intro κ ℓ hκ hκle hℓ _ h4ℓ
    obtain ⟨B, R, hDec, hInd, hBlaw, hRlaw⟩ := eqGroundPath_short_time_blocks hD hℓ (by linarith)
    refine ⟨B, R, fun ω k => by simpa [eqGroundHermitePath] using hDec ω k, hInd, ?_, ?_, ?_⟩
    · intro k
      have hVarEq : (⟨σ_D ^ 2 * ℓ, mul_nonneg (sq_nonneg _) hℓ.le⟩ : NNReal) =
          ⟨(3 * D / thermalHeatCapacity) * ℓ, by unfold thermalHeatCapacity; positivity⟩ :=
        Subtype.ext (by change σ_D ^ 2 * ℓ = _; rw [hσ_sq])
      rw [hVarEq]; exact hBlaw k
    · intro k
      obtain ⟨v, hv, hL⟩ := hRlaw k
      refine ⟨v, ?_, hL⟩
      rw [mul_pow, hCrem_sq]; exact hv
    · intro k
      have hk1 : (((k : ℕ) : ℝ) + 1) * ℓ ≤ 1 := by
        have hk : (k : ℕ) + 1 ≤ Nat.floor (1 / ℓ) := k.2
        have h1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ 1 / ℓ :=
          le_trans (by exact_mod_cast hk) (Nat.floor_le (by positivity))
        push_cast at h1; exact (le_div_iff₀ hℓ).mp h1
      obtain ⟨v, hv, hL⟩ := mollEqGroundPath_inc_hasLaw hD hκ hκle
        (a := ((k : ℕ) : ℝ) * ℓ) (b := (((k : ℕ) : ℝ) + 1) * ℓ) (by positivity) (by nlinarith) hk1
      refine ⟨v, ?_, by simpa [mollEqGroundHermitePath] using hL⟩
      rw [mul_pow, hσ_sq]
      simpa only [show (((k : ℕ) : ℝ) + 1) * ℓ - ((k : ℕ) : ℝ) * ℓ = ℓ by ring] using hv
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
  refine ⟨by simpa [eqGroundHermitePath] using hGP,
    fun t s => by simpa [eqGroundHermitePath] using ⟨(hCent t).1, (hCent t).2, (hCov t s).1, (hCov t s).2⟩,
    ?_,
    fun h hh => eqGroundTempCov_strict_non_ou hD hh,
    fun κ hκ hκle => ⟨fun ω t => by simp [mollEqGroundHermitePath, eqGroundHermitePath, mollEqGroundPath],
      mollEqGroundHermitePath_measurable hD hκ, eqGroundHermitePath_measurable hD,
      mollEqGroundHermitePath_continuousOnH10 hD κ, eqGroundHermitePath_continuousOnH10 hD,
      fun t ht => by
        obtain ⟨v, hv, hL⟩ := mollEqGroundPath_diff_margin_hasLaw hD hκ hκle ht
        refine ⟨v, ?_, by simpa [mollEqGroundHermitePath, eqGroundHermitePath] using hL⟩
        rw [hσ_sq]; exact hv.trans_eq (by ring),
      fun s hs t ht => by
        obtain ⟨v, hv, hL⟩ := mollEqGroundPath_diff_inc_hasLaw hD hκ hκle hs ht
        refine ⟨v, ?_, by simpa [mollEqGroundHermitePath, eqGroundHermitePath] using hL⟩
        rw [mul_pow, hσ_sq]; norm_num at hv ⊢; exact hv,
      fun ℓ hℓ hℓk h4ℓ => hShortTime κ ℓ hκ hκle hℓ hℓk h4ℓ⟩,
    ?_⟩
  · -- The variance at t = 0 is 2/5
    have h0 := (hCov ⟨0, by norm_num, zero_le_one⟩ ⟨0, by norm_num, zero_le_one⟩).2
    rw [eqGroundTempCov_diag] at h0
    simpa only [eqGroundHermitePath, and_self, ↓reduceIte, sq] using h0
  · -- Both bounds of the coupling error, and IsPathCoupling for the pair
    obtain ⟨c_T, C_T, κ_star, hcT, hCT, hκs, hκs_le, hMain⟩ :=
      flu_main_coupling_rate_from_literal_gaussian_paths_proof
        zero_lt_one (by norm_num) (mul_pos zero_lt_two hσ_pos) hσ_pos hCrem_pos hσ_pos
        (stdGaussianSeqMeasure.map (eqGroundHermitePath D hD))
        (fun κ => stdGaussianSeqMeasure.map (mollEqGroundHermitePath D hD κ))
        (fun _ => ℕ → ℝ) (fun _ => inferInstance) (fun _ => stdGaussianSeqMeasure)
        (fun _ _ _ => inferInstance)
        (mollEqGroundHermitePath D hD) (fun _ => eqGroundHermitePath D hD)
        (fun κ hκ _ => mollEqGroundHermitePath_measurable hD hκ)
        (fun _ _ _ => eqGroundHermitePath_measurable hD)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun κ _ _ => mollEqGroundHermitePath_continuousOnH10 hD κ)
        (fun _ _ _ => eqGroundHermitePath_continuousOnH10 hD)
        hDiffMargin hDiffInc hShortTime
    refine ⟨c_T, C_T, κ_star, hcT, hCT, hκs, hκs_le, fun κ hκ hκle => ?_⟩
    obtain ⟨⟨hSupSqInt, hSupUp⟩, hLow⟩ := hMain κ hκ hκle
    set supCost₀ : (ℕ → ℝ) → ℝ := exactH10Sup 1 (mollEqGroundHermitePath D hD κ) (eqGroundHermitePath D hD)
    have hSupNN : ∀ ω, 0 ≤ supCost₀ ω := fun ω => by
      have hBdd : BddAbove ((fun t => hermiteDistNeg10 (mollEqGroundHermitePath D hD κ ω t)
          (eqGroundHermitePath D hD ω t)) '' Set.Icc 0 1) :=
        (isCompact_Icc.image_of_continuousOn
          (continuousOnH10_sub_and_dist (mollEqGroundHermitePath_continuousOnH10 hD κ ω)
            (eqGroundHermitePath_continuousOnH10 hD ω)).2).bddAbove
      exact le_trans (Real.sqrt_nonneg _) (le_csSup hBdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    have hSupAEM : AEStronglyMeasurable supCost₀ stdGaussianSeqMeasure := by
      have hEq : supCost₀ = fun ω => Real.sqrt ((supCost₀ ω) ^ 2) := by
        funext ω; exact (Real.sqrt_sq (hSupNN ω)).symm
      rw [hEq]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hSupSqInt.aestronglyMeasurable
    have hSupInt : Integrable supCost₀ stdGaussianSeqMeasure :=
      ((integrable_const (1 : ℝ)).add hSupSqInt).mono hSupAEM
        (Eventually.of_forall fun ω => by
          simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (hSupNN ω)]
          rw [abs_of_nonneg (by positivity)]
          nlinarith [sq_nonneg (supCost₀ ω - 1)])
    have hCoup : IsPathCoupling 1 κ (stdGaussianSeqMeasure.map (eqGroundHermitePath D hD))
        (fun κ' => stdGaussianSeqMeasure.map (mollEqGroundHermitePath D hD κ'))
        (fun ℓ => ∫ p, maxAbsInc 1 ℓ (fun t => p t 0 tempCoord) ∂(stdGaussianSeqMeasure.map (eqGroundHermitePath D hD)))
        (fun κ' ℓ => ∫ p, maxAbsInc 1 ℓ (fun t => p t 0 tempCoord) ∂(stdGaussianSeqMeasure.map (mollEqGroundHermitePath D hD κ')))
        (ℕ → ℝ) stdGaussianSeqMeasure (mollEqGroundHermitePath D hD κ) (eqGroundHermitePath D hD) supCost₀ :=
      { isProb := inferInstance
        eSupNonneg := hSupNN
        eSupSqIntegrable := hSupSqInt
        eSupIntegrable := hSupInt
        diffSummable := fun ω t ht0 ht1 =>
          (continuousOnH10_sub_and_dist (mollEqGroundHermitePath_continuousOnH10 hD κ ω)
            (eqGroundHermitePath_continuousOnH10 hD ω)).1.1 t ⟨ht0, ht1⟩
        eSupBoundsFinset := fun ω t ht0 ht1 S => by
          have hDiffS := (continuousOnH10_sub_and_dist (mollEqGroundHermitePath_continuousOnH10 hD κ ω)
            (eqGroundHermitePath_continuousOnH10 hD ω)).1.1 t ⟨ht0, ht1⟩
          have hBdd : BddAbove ((fun s => hermiteDistNeg10 (mollEqGroundHermitePath D hD κ ω s)
              (eqGroundHermitePath D hD ω s)) '' Set.Icc 0 1) :=
            (isCompact_Icc.image_of_continuousOn
              (continuousOnH10_sub_and_dist (mollEqGroundHermitePath_continuousOnH10 hD κ ω)
                (eqGroundHermitePath_continuousOnH10 hD ω)).2).bddAbove
          have hLeDist : Real.sqrt (∑ j ∈ S, hermiteWeight10 j *
              ∑ c : Fin 4, (mollEqGroundHermitePath D hD κ ω t j c - eqGroundHermitePath D hD ω t j c) ^ 2) ≤
              hermiteDistNeg10 (mollEqGroundHermitePath D hD κ ω t) (eqGroundHermitePath D hD ω t) := by
            unfold hermiteDistNeg10 hermiteNormNeg10Sq
            exact Real.sqrt_le_sqrt (hDiffS.sum_le_tsum S fun j _ =>
              mul_nonneg (by unfold hermiteWeight10; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          exact hLeDist.trans (le_csSup hBdd ⟨t, ⟨ht0, ht1⟩, rfl⟩)
        eSupBoundsNorm := fun ω t ht0 ht1 => by
          have hBdd : BddAbove ((fun s => hermiteDistNeg10 (mollEqGroundHermitePath D hD κ ω s)
              (eqGroundHermitePath D hD ω s)) '' Set.Icc 0 1) :=
            (isCompact_Icc.image_of_continuousOn
              (continuousOnH10_sub_and_dist (mollEqGroundHermitePath_continuousOnH10 hD κ ω)
                (eqGroundHermitePath_continuousOnH10 hD ω)).2).bddAbove
          exact le_csSup hBdd ⟨t, ⟨ht0, ht1⟩, rfl⟩
        flIncIntegrable := fun ℓ hℓ hℓ1 => eqGroundPath_maxAbsInc_integrable hD hℓ hℓ1
        kinIncIntegrable := fun ℓ hℓ hℓ1 =>
          mollEqGroundPath_maxAbsInc_integrable hD hκ (le_trans hκle hκs_le) hℓ hℓ1
        flMarginalMatch := fun ℓ _ _ =>
          (integral_map (eqGroundHermitePath_measurable hD).aemeasurable
            (hMeasMax ℓ).aestronglyMeasurable).symm
        kinMarginalMatch := fun ℓ _ _ =>
          (integral_map (mollEqGroundHermitePath_measurable hD hκ).aemeasurable
            (hMeasMax ℓ).aestronglyMeasurable).symm
        kinMeas := mollEqGroundHermitePath_measurable hD hκ
        flMeas := eqGroundHermitePath_measurable hD
        kinLawEq := rfl
        flLawEq := rfl
        kinContH10 := mollEqGroundHermitePath_continuousOnH10 hD κ
        flContH10 := eqGroundHermitePath_continuousOnH10 hD
        eSupBoundsSup := fun _ => le_rfl }
    exact ⟨hCoup, ⟨hSupSqInt, hSupUp⟩, hLow⟩

end HardSphereFluctuations.Proofs
