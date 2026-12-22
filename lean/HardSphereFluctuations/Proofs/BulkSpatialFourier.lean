-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import HardSphereFluctuations.Proofs.BulkHeatAndPath
public import HardSphereFluctuations.Proofs.BulkSpectra
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace HardSphereFluctuations.Proofs

open scoped BigOperators
open MeasureTheory Set Filter Topology Real

/-! ### Helpers for the Fourier transform and the Laplacian on `ℝ³` -/

private lemma norm_cexp_neg_I_mul_real (θ : ℝ) :
    ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
  have h : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-θ)

private lemma normSq3_eq_sum_sf (x : Vec3) : normSq3 x = ∑ i : Fin 3, (x i) ^ 2 := by
  simp only [normSq3, dot3]; refine Finset.sum_congr rfl fun i _ => by ring

private lemma dot3_eq_sum_sf (x y : Vec3) : dot3 x y = ∑ i : Fin 3, x i * y i := rfl

private lemma continuous_normSq3_sf : Continuous normSq3 := by
  have h : normSq3 = fun x : Vec3 => x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
    funext x; simp [normSq3, dot3, Fin.sum_univ_three]
  rw [h]; fun_prop

private lemma integrable_exp_neg_c_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-(c * x ^ 2))) volume := by
  simpa [neg_mul] using integrable_exp_neg_mul_sq hc

private lemma prod_le_pow_card_nonneg {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (B : ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfb : ∀ i ∈ s, f i ≤ B) :
    ∏ i ∈ s, f i ≤ B ^ s.card := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hfab : f a ≤ B := hfb a (Finset.mem_insert_self a s)
    have hB : 0 ≤ B := le_trans hfa0 hfab
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfb i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfab ih' hs0 hB

/-! ### One-dimensional Gaussian moments and cosine integrals -/

private lemma exp_neg_mul_pow_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ^ n * Real.exp (-(c * x ^ 2)) ≤ C * Real.exp (-((c / 2) * x ^ 2)) := by
  have hhalf : 0 < c / 2 := half_pos hc
  refine ⟨((2 * (n : ℝ) / c) ^ ((n : ℝ) / 2)) + 1, by positivity, fun x => ?_⟩
  have hsplit : Real.exp (-(c * x ^ 2)) =
      Real.exp (-((c / 2) * x ^ 2)) * Real.exp (-((c / 2) * x ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have hu : 0 ≤ (c / 2) * x ^ 2 := by positivity
  by_cases hx : |x| ≤ 1
  · calc |x| ^ n * Real.exp (-((c / 2) * x ^ 2))
        ≤ 1 ^ n * 1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx n)
          (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_nonneg _) (by positivity)
      _ = 1 := by simp
      _ ≤ ((2 * (n : ℝ) / c) ^ ((n : ℝ) / 2)) + 1 := by
          linarith [show (0 : ℝ) ≤ (2 * (n : ℝ) / c) ^ ((n : ℝ) / 2) by positivity]
  · push Not at hx
    have hxn : |x| ^ n = ((|x| ^ 2) ^ ((n : ℝ) / 2)) := by
      rw [← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]
      have h2 : ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by push_cast; ring
      rw [h2, Real.rpow_natCast]
    have h2u : |x| ^ 2 = (2 / c) * ((c / 2) * x ^ 2) := by
      rw [sq_abs]; field_simp [hc.ne']
    have hpow : ∀ y : ℝ, 0 ≤ y → y ^ ((n : ℝ) / 2) * Real.exp (-y) ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
      intro y hy
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
        exact Real.exp_le_one_iff.mpr (by linarith)
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        by_cases hy0 : y = 0
        · subst hy0
          rw [Real.zero_rpow (by positivity), zero_mul]
          positivity
        · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
          have hlog : Real.log (y / (n : ℝ)) ≤ y / (n : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hy_pos hn_pos)
          have h1 : ((n : ℝ) / 2) * Real.log (y / (n : ℝ)) ≤ y := by
            have hmul : ((n : ℝ) / 2) * Real.log (y / (n : ℝ)) ≤ ((n : ℝ) / 2) * (y / (n : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
            have hsimp : ((n : ℝ) / 2) * (y / (n : ℝ) - 1) = y / 2 - (n : ℝ) / 2 := by
              field_simp [hn_pos.ne']
            linarith
          have hexp : (y / (n : ℝ)) ^ ((n : ℝ) / 2) ≤ Real.exp y := by
            rw [Real.rpow_def_of_pos (div_pos hy_pos hn_pos), mul_comm]
            exact Real.exp_le_exp.mpr h1
          rw [Real.div_rpow hy_pos.le hn_pos.le] at hexp
          have hmul2 := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hexp
          have hmul3 := mul_le_mul_of_nonneg_right hmul2 (Real.exp_nonneg (-y))
          have hcancel : Real.exp y * (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-y) = (n : ℝ) ^ ((n : ℝ) / 2) := by
            calc Real.exp y * (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-y)
                = (Real.exp y * Real.exp (-y)) * (n : ℝ) ^ ((n : ℝ) / 2) := by ring
              _ = (n : ℝ) ^ ((n : ℝ) / 2) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          linarith
    have hres := hpow ((c / 2) * x ^ 2) hu
    rw [hxn, h2u, Real.mul_rpow (by positivity) hu, mul_assoc]
    have hmul4 := mul_le_mul_of_nonneg_left hres (by positivity : (0 : ℝ) ≤ (2 / c) ^ ((n : ℝ) / 2))
    rw [← Real.mul_rpow (by positivity) (by positivity)] at hmul4
    have harg : (2 / c) * (n : ℝ) = 2 * (n : ℝ) / c := by ring
    rw [harg] at hmul4
    linarith

private lemma integrable_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-(c * x ^ 2))) volume := by
  obtain ⟨C, _hC, hle⟩ := exp_neg_mul_pow_le hc n
  have hdom : Integrable (fun x : ℝ => C * Real.exp (-((c / 2) * x ^ 2))) volume :=
    (integrable_exp_neg_c_sq (half_pos hc)).const_mul C
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_nonneg _)]
  exact hle x

private lemma tendsto_pow_mul_exp_neg_sq_atTop {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-(c * x ^ 2))) atTop (𝓝 0) := by
  obtain ⟨C, _hC, hle⟩ := exp_neg_mul_pow_le hc n
  have hlim : Tendsto (fun x : ℝ => C * Real.exp (-((c / 2) * x ^ 2))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hneg : Tendsto (fun x : ℝ => -((c / 2) * x ^ 2)) atTop atBot := by
      simpa [neg_mul] using Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hc)) hsq
    simpa [mul_zero] using (tendsto_exp_atBot.comp hneg).const_mul C
  refine squeeze_zero_norm (fun x => ?_) hlim
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_nonneg _)]
  exact hle x

private lemma tendsto_pow_mul_exp_neg_sq_atBot {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-(c * x ^ 2))) atBot (𝓝 0) := by
  obtain ⟨C, _hC, hle⟩ := exp_neg_mul_pow_le hc n
  have hlim : Tendsto (fun x : ℝ => C * Real.exp (-((c / 2) * x ^ 2))) atBot (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
      have hneg' : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
      have h := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hneg'
      exact h.congr fun x => by simp
    have hneg : Tendsto (fun x : ℝ => -((c / 2) * x ^ 2)) atBot atBot := by
      simpa [neg_mul] using Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hc)) hsq
    simpa [mul_zero] using (tendsto_exp_atBot.comp hneg).const_mul C
  refine squeeze_zero_norm (fun x => ?_) hlim
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Real.exp_nonneg _)]
  exact hle x

private lemma integral_odd_pow_mul_exp_neg_sq {c : ℝ} (_hc : 0 < c) (m : ℕ) :
    (∫ x : ℝ, x ^ (2 * m + 1) * Real.exp (-(c * x ^ 2))) = 0 := by
  have hneg := integral_neg_eq_self (fun x : ℝ => x ^ (2 * m + 1) * Real.exp (-(c * x ^ 2))) volume
  have heq : (fun x : ℝ => (-x) ^ (2 * m + 1) * Real.exp (-(c * (-x) ^ 2))) =
      fun x => -(x ^ (2 * m + 1) * Real.exp (-(c * x ^ 2))) := by
    funext x
    rw [Odd.neg_pow ⟨m, rfl⟩, neg_sq]; ring
  rw [heq, integral_neg] at hneg
  linarith

private lemma integral_sq_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-(c * x ^ 2))) = (1 / (2 * c)) * Real.sqrt (Real.pi / c) := by
  let F : ℝ → ℝ := fun x => -(1 / (2 * c)) * x * Real.exp (-(c * x ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (x ^ 2 * Real.exp (-(c * x ^ 2)) - (1 / (2 * c)) * Real.exp (-(c * x ^ 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * c)) * t) (-(1 / (2 * c))) x := by
      simpa using (hasDerivAt_id x).const_mul (-(1 / (2 * c)))
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(c * t ^ 2)))
        (Real.exp (-(c * x ^ 2)) * (-(2 * c * x))) x := by
      have ha : HasDerivAt (fun t : ℝ => -(c * t ^ 2)) (-(2 * c * x)) x := by
        convert ((hasDerivAt_pow 2 x).const_mul c).neg using 1; ring
      exact ha.exp
    convert h1.mul h2 using 1
    field_simp [hc.ne']; ring
  have hI0 := integrable_exp_neg_c_sq hc
  have hint : Integrable (fun x : ℝ =>
      x ^ 2 * Real.exp (-(c * x ^ 2)) - (1 / (2 * c)) * Real.exp (-(c * x ^ 2))) volume :=
    (integrable_pow_mul_exp_neg_sq hc 2).sub (hI0.const_mul _)
  have htop : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atTop hc 1).const_mul (-(1 / (2 * c)))
    simpa [F, pow_one, mul_assoc, mul_zero] using h
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atBot hc 1).const_mul (-(1 / (2 * c)))
    simpa [F, pow_one, mul_assoc, mul_zero] using h
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [sub_self, integral_sub (integrable_pow_mul_exp_neg_sq hc 2) (hI0.const_mul _),
    integral_const_mul] at hzero
  have h0 : (∫ x : ℝ, Real.exp (-(c * x ^ 2))) = Real.sqrt (Real.pi / c) := by
    simpa [neg_mul] using integral_gaussian c
  rw [h0] at hzero
  linarith

private lemma integral_pow4_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    (∫ x : ℝ, x ^ 4 * Real.exp (-(c * x ^ 2))) = (3 / (4 * c ^ 2)) * Real.sqrt (Real.pi / c) := by
  let F : ℝ → ℝ := fun x => -(1 / (2 * c)) * x ^ 3 * Real.exp (-(c * x ^ 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (x ^ 4 * Real.exp (-(c * x ^ 2)) - (3 / (2 * c)) * (x ^ 2 * Real.exp (-(c * x ^ 2)))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * c)) * t ^ 3) (-(3 / (2 * c)) * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (-(1 / (2 * c))) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(c * t ^ 2)))
        (Real.exp (-(c * x ^ 2)) * (-(2 * c * x))) x := by
      have ha : HasDerivAt (fun t : ℝ => -(c * t ^ 2)) (-(2 * c * x)) x := by
        convert ((hasDerivAt_pow 2 x).const_mul c).neg using 1; ring
      exact ha.exp
    convert h1.mul h2 using 1
    field_simp [hc.ne']; ring
  have hint : Integrable (fun x : ℝ =>
      x ^ 4 * Real.exp (-(c * x ^ 2)) - (3 / (2 * c)) * (x ^ 2 * Real.exp (-(c * x ^ 2)))) volume :=
    (integrable_pow_mul_exp_neg_sq hc 4).sub ((integrable_pow_mul_exp_neg_sq hc 2).const_mul _)
  have htop : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atTop hc 3).const_mul (-(1 / (2 * c)))
    simpa [F, mul_assoc, mul_zero] using h
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_sq_atBot hc 3).const_mul (-(1 / (2 * c)))
    simpa [F, mul_assoc, mul_zero] using h
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [sub_self, integral_sub (integrable_pow_mul_exp_neg_sq hc 4)
    ((integrable_pow_mul_exp_neg_sq hc 2).const_mul _),
    integral_const_mul, integral_sq_mul_exp_neg_sq hc] at hzero
  have hmul : (3 / (2 * c)) * ((1 / (2 * c)) * Real.sqrt (Real.pi / c)) =
      (3 / (4 * c ^ 2)) * Real.sqrt (Real.pi / c) := by field_simp [hc.ne']; ring
  linarith

/-- One-dimensional cosine integral of a Gaussian. The proof uses a differential equation in `x`:
`∫_{k : ℝ} exp(-a k²) cos(k x) dk = √(π / a) exp(-x² / (4 a))`. -/
lemma integral_exp_neg_sq_mul_cos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ k : ℝ, Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) =
      Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a)) := by
  let F : ℝ → ℝ := fun u => ∫ k : ℝ, Real.exp (-(a * k ^ 2)) * Real.cos (k * u)
  have hIntCos : ∀ u : ℝ, Integrable (fun k : ℝ => Real.exp (-(a * k ^ 2)) * Real.cos (k * u)) volume :=
    fun u => (integrable_exp_neg_c_sq ha).mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _))
  have hIntKSin : ∀ u : ℝ, Integrable (fun k : ℝ => k * Real.exp (-(a * k ^ 2)) * Real.sin (k * u)) volume :=
    fun u => (integrable_pow_mul_exp_neg_sq ha 1).norm.mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg k) (Real.exp_nonneg _))
          (Real.abs_sin_le_one _))
  have hIBP : ∀ u : ℝ,
      (∫ k : ℝ, k * Real.exp (-(a * k ^ 2)) * Real.sin (k * u)) = (u / (2 * a)) * F u := by
    intro u
    let G : ℝ → ℝ := fun k => -(1 / (2 * a)) * Real.exp (-(a * k ^ 2)) * Real.sin (k * u)
    have hGderiv : ∀ k : ℝ, HasDerivAt G
        (k * Real.exp (-(a * k ^ 2)) * Real.sin (k * u) -
          (u / (2 * a)) * (Real.exp (-(a * k ^ 2)) * Real.cos (k * u))) k := by
      intro k
      have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * Real.exp (-(a * t ^ 2)))
          (k * Real.exp (-(a * k ^ 2))) k := by
        have ha' : HasDerivAt (fun t : ℝ => -(a * t ^ 2)) (-(2 * a * k)) k := by
          convert ((hasDerivAt_pow 2 k).const_mul a).neg using 1; ring
        convert (ha'.exp).const_mul (-(1 / (2 * a))) using 1
        field_simp [ha.ne']
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (t * u)) (Real.cos (k * u) * u) k := by
        have hm : HasDerivAt (fun t : ℝ => t * u) u k := by simpa using (hasDerivAt_id k).mul_const u
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (k * u)).comp k hm
      convert h1.mul h2 using 1
      field_simp [ha.ne']; ring
    have hGtop : Tendsto G atTop (𝓝 0) := by
      have hbase : Tendsto (fun k : ℝ => (1 / (2 * a)) * Real.exp (-(a * k ^ 2))) atTop (𝓝 0) := by
        have h := (tendsto_pow_mul_exp_neg_sq_atTop ha 0).const_mul (1 / (2 * a))
        simpa [pow_zero, one_mul, mul_zero] using h
      refine squeeze_zero_norm (fun k => ?_) hbase
      dsimp [G]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)),
        abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hGbot : Tendsto G atBot (𝓝 0) := by
      have hbase : Tendsto (fun k : ℝ => (1 / (2 * a)) * Real.exp (-(a * k ^ 2))) atBot (𝓝 0) := by
        have h := (tendsto_pow_mul_exp_neg_sq_atBot ha 0).const_mul (1 / (2 * a))
        simpa [pow_zero, one_mul, mul_zero] using h
      refine squeeze_zero_norm (fun k => ?_) hbase
      dsimp [G]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)),
        abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have hGint : Integrable (fun k : ℝ =>
        k * Real.exp (-(a * k ^ 2)) * Real.sin (k * u) -
          (u / (2 * a)) * (Real.exp (-(a * k ^ 2)) * Real.cos (k * u))) volume :=
      (hIntKSin u).sub ((hIntCos u).const_mul _)
    have hzero := integral_of_hasDerivAt_of_tendsto hGderiv hGint hGbot hGtop
    rw [sub_self, integral_sub (hIntKSin u) ((hIntCos u).const_mul _), integral_const_mul] at hzero
    dsimp [F]; linarith
  have hFderiv : ∀ u : ℝ, HasDerivAt F (-(u / (2 * a)) * F u) u := by
    intro u
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hRewrite : ∀ h : ℝ, h ≠ 0 →
        h⁻¹ • (F (u + h) - F u) =
          ∫ k : ℝ, Real.exp (-(a * k ^ 2)) * ((Real.cos (k * (u + h)) - Real.cos (k * u)) / h) := by
      intro h hh
      dsimp [F]
      rw [← integral_sub (hIntCos (u + h)) (hIntCos u), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      dsimp only; field_simp [hh]
    have hLim : Tendsto (fun h : ℝ =>
        ∫ k : ℝ, Real.exp (-(a * k ^ 2)) * ((Real.cos (k * (u + h)) - Real.cos (k * u)) / h))
        (𝓝[≠] 0) (𝓝 (∫ k : ℝ, -(k * Real.exp (-(a * k ^ 2)) * Real.sin (k * u)))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun k : ℝ => |k| * Real.exp (-(a * k ^ 2))) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun h => (by fun_prop : Continuous fun k : ℝ =>
          Real.exp (-(a * k ^ 2)) * ((Real.cos (k * (u + h)) - Real.cos (k * u)) / h)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with h hh
        refine ae_of_all _ fun k => ?_
        have hlip : |Real.cos (k * (u + h)) - Real.cos (k * u)| ≤ |k| * |h| := by
          have h1 := Real.abs_cos_sub_cos_le (k * (u + h)) (k * u)
          have h2 : k * (u + h) - k * u = k * h := by ring
          rwa [h2, abs_mul] at h1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_div]
        have hdiv : |Real.cos (k * (u + h)) - Real.cos (k * u)| / |h| ≤ |k| := by
          rw [div_le_iff₀ (abs_pos.mpr hh)]
          exact hlip
        have hmul := mul_le_mul_of_nonneg_left hdiv (Real.exp_nonneg (-(a * k ^ 2)))
        linarith
      · exact (integrable_pow_mul_exp_neg_sq ha 1).norm.congr (ae_of_all _ fun k => by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, pow_one, abs_of_nonneg (Real.exp_nonneg _)])
      · refine ae_of_all _ fun k => ?_
        have hd : HasDerivAt (fun t : ℝ => Real.cos (k * t)) (-Real.sin (k * u) * k) u := by
          have hm : HasDerivAt (fun t : ℝ => k * t) k u := by simpa using (hasDerivAt_id u).const_mul k
          simpa [Function.comp_def] using (Real.hasDerivAt_cos (k * u)).comp u hm
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
        have hslope' : Tendsto (fun h : ℝ => (Real.cos (k * (u + h)) - Real.cos (k * u)) / h)
            (𝓝[≠] 0) (𝓝 (-Real.sin (k * u) * k)) := by
          refine hslope.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with h _hh
          simp [smul_eq_mul, div_eq_inv_mul]
        have hmul := hslope'.const_mul (Real.exp (-(a * k ^ 2)))
        convert hmul using 2; ring
    have hVal : (∫ k : ℝ, -(k * Real.exp (-(a * k ^ 2)) * Real.sin (k * u))) = -(u / (2 * a)) * F u := by
      rw [integral_neg, hIBP u]; ring
    rw [hVal] at hLim
    refine hLim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hRewrite h hh).symm
  let H : ℝ → ℝ := fun u => Real.exp (u ^ 2 / (4 * a)) * F u
  have hHderiv : ∀ u : ℝ, HasDerivAt H 0 u := by
    intro u
    have he : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / (4 * a)))
        (Real.exp (u ^ 2 / (4 * a)) * (u / (2 * a))) u := by
      have ha' : HasDerivAt (fun t : ℝ => t ^ 2 / (4 * a)) (u / (2 * a)) u := by
        convert (hasDerivAt_pow 2 u).div_const (4 * a) using 1
        field_simp [ha.ne']; ring
      exact ha'.exp
    convert he.mul (hFderiv u) using 1; ring
  have hHconst : H x = H 0 := is_const_of_deriv_eq_zero (fun u => (hHderiv u).differentiableAt)
    (fun u => (hHderiv u).deriv) x 0
  have hH0 : H 0 = Real.sqrt (Real.pi / a) := by
    dsimp [H, F]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero,
      one_mul, mul_zero, Real.cos_zero, mul_one]
    simpa [neg_mul] using integral_gaussian a
  rw [hH0] at hHconst
  have hmul := congrArg (fun z => Real.exp (-(x ^ 2) / (4 * a)) * z) hHconst
  dsimp only [H] at hmul
  rw [← mul_assoc, ← Real.exp_add] at hmul
  have hexp0 : -(x ^ 2) / (4 * a) + x ^ 2 / (4 * a) = 0 := by ring
  rw [hexp0, Real.exp_zero, one_mul] at hmul
  simpa [F, mul_comm] using hmul

private lemma integral_exp_neg_sq_mul_sin_zero {a : ℝ} (_ha : 0 < a) (x : ℝ) :
    (∫ k : ℝ, Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) = 0 := by
  have hneg := integral_neg_eq_self (fun k : ℝ => Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) volume
  have heq : (fun k : ℝ => Real.exp (-(a * (-k) ^ 2)) * Real.sin ((-k) * x)) =
      fun k => -(Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) := by
    funext k; rw [neg_sq, neg_mul, Real.sin_neg]; ring
  rw [heq, integral_neg] at hneg
  linarith

/-- The same integral with the factor `k²`, by two integrations by parts:
`∫_{k : ℝ} k² exp(-a k²) cos(k x) dk = (1/(2a) - x²/(4a²)) √(π/a) exp(-x²/(4a))`. -/
lemma integral_sq_exp_neg_sq_mul_cos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ k : ℝ, k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) =
      (1 / (2 * a) - x ^ 2 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a)) := by
  have hIntCos : Integrable (fun k : ℝ => Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) volume :=
    (integrable_exp_neg_c_sq ha).mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _))
  have hIntKSin : Integrable (fun k : ℝ => k * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) volume :=
    (integrable_pow_mul_exp_neg_sq ha 1).norm.mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg k) (Real.exp_nonneg _))
          (Real.abs_sin_le_one _))
  have hIntK2Cos : Integrable (fun k : ℝ => k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) volume :=
    (integrable_pow_mul_exp_neg_sq ha 2).norm.mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
          (Real.abs_cos_le_one _))
  have hIBP1 : (∫ k : ℝ, k * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) =
      (x / (2 * a)) * (∫ k : ℝ, Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) := by
    let G : ℝ → ℝ := fun k => -(1 / (2 * a)) * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)
    have hGd : ∀ k : ℝ, HasDerivAt G
        (k * Real.exp (-(a * k ^ 2)) * Real.sin (k * x) -
          (x / (2 * a)) * (Real.exp (-(a * k ^ 2)) * Real.cos (k * x))) k := by
      intro k
      have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * Real.exp (-(a * t ^ 2)))
          (k * Real.exp (-(a * k ^ 2))) k := by
        have ha' : HasDerivAt (fun t : ℝ => -(a * t ^ 2)) (-(2 * a * k)) k := by
          convert ((hasDerivAt_pow 2 k).const_mul a).neg using 1; ring
        convert (ha'.exp).const_mul (-(1 / (2 * a))) using 1; field_simp [ha.ne']
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (t * x)) (Real.cos (k * x) * x) k := by
        have hm : HasDerivAt (fun t : ℝ => t * x) x k := by simpa using (hasDerivAt_id k).mul_const x
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (k * x)).comp k hm
      convert h1.mul h2 using 1; field_simp [ha.ne']; ring
    have hGt : Tendsto G atTop (𝓝 0) := by
      have hbase : Tendsto (fun k : ℝ => (1 / (2 * a)) * Real.exp (-(a * k ^ 2))) atTop (𝓝 0) := by
        have h := (tendsto_pow_mul_exp_neg_sq_atTop ha 0).const_mul (1 / (2 * a))
        rw [mul_zero] at h
        exact h.congr fun k => by rw [pow_zero, one_mul]
      refine squeeze_zero_norm (fun k => ?_) hbase
      dsimp [G]; rw [abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)), abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.exp_nonneg _)) (Real.abs_sin_le_one _)
    have hGb : Tendsto G atBot (𝓝 0) := by
      have hbase : Tendsto (fun k : ℝ => (1 / (2 * a)) * Real.exp (-(a * k ^ 2))) atBot (𝓝 0) := by
        have h := (tendsto_pow_mul_exp_neg_sq_atBot ha 0).const_mul (1 / (2 * a))
        rw [mul_zero] at h
        exact h.congr fun k => by rw [pow_zero, one_mul]
      refine squeeze_zero_norm (fun k => ?_) hbase
      dsimp [G]; rw [abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)), abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.exp_nonneg _)) (Real.abs_sin_le_one _)
    have hz := integral_of_hasDerivAt_of_tendsto hGd (hIntKSin.sub (hIntCos.const_mul _)) hGb hGt
    rw [sub_self, integral_sub hIntKSin (hIntCos.const_mul _), integral_const_mul] at hz
    linarith
  let H : ℝ → ℝ := fun k => -(1 / (2 * a)) * k * Real.exp (-(a * k ^ 2)) * Real.cos (k * x)
  have hHd : ∀ k : ℝ, HasDerivAt H
      (k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x) -
        ((1 / (2 * a)) * (Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) -
          (x / (2 * a)) * (k * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)))) k := by
    intro k
    have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * t * Real.exp (-(a * t ^ 2)))
        (k ^ 2 * Real.exp (-(a * k ^ 2)) - (1 / (2 * a)) * Real.exp (-(a * k ^ 2))) k := by
      have ha1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * t) (-(1 / (2 * a))) k := by
        simpa using (hasDerivAt_id k).const_mul (-(1 / (2 * a)))
      have ha2 : HasDerivAt (fun t : ℝ => Real.exp (-(a * t ^ 2)))
          (Real.exp (-(a * k ^ 2)) * (-(2 * a * k))) k := by
        have ha' : HasDerivAt (fun t : ℝ => -(a * t ^ 2)) (-(2 * a * k)) k := by
          convert ((hasDerivAt_pow 2 k).const_mul a).neg using 1; ring
        exact ha'.exp
      convert ha1.mul ha2 using 1; field_simp [ha.ne']; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (t * x)) (-Real.sin (k * x) * x) k := by
      have hm : HasDerivAt (fun t : ℝ => t * x) x k := by simpa using (hasDerivAt_id k).mul_const x
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (k * x)).comp k hm
    convert h1.mul h2 using 1; field_simp [ha.ne']; ring
  have hHt : Tendsto H atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℝ => (1 / (2 * a)) * (|k| * Real.exp (-(a * k ^ 2)))) atTop (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_sq_atTop ha 1).norm.const_mul (1 / (2 * a))
      rw [norm_zero, mul_zero] at h
      exact h.congr fun k => by rw [Real.norm_eq_abs, abs_mul, pow_one, abs_of_nonneg (Real.exp_nonneg _)]
    refine squeeze_zero_norm (fun k => ?_) hlim
    dsimp [H]; rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)), abs_of_nonneg (Real.exp_nonneg _)]
    calc 1 / (2 * a) * |k| * Real.exp (-(a * k ^ 2)) * |Real.cos (k * x)|
        ≤ 1 / (2 * a) * |k| * Real.exp (-(a * k ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = 1 / (2 * a) * (|k| * Real.exp (-(a * k ^ 2))) := by ring
  have hHb : Tendsto H atBot (𝓝 0) := by
    have hlim : Tendsto (fun k : ℝ => (1 / (2 * a)) * (|k| * Real.exp (-(a * k ^ 2)))) atBot (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_sq_atBot ha 1).norm.const_mul (1 / (2 * a))
      rw [norm_zero, mul_zero] at h
      exact h.congr fun k => by rw [Real.norm_eq_abs, abs_mul, pow_one, abs_of_nonneg (Real.exp_nonneg _)]
    refine squeeze_zero_norm (fun k => ?_) hlim
    dsimp [H]; rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)), abs_of_nonneg (Real.exp_nonneg _)]
    calc 1 / (2 * a) * |k| * Real.exp (-(a * k ^ 2)) * |Real.cos (k * x)|
        ≤ 1 / (2 * a) * |k| * Real.exp (-(a * k ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = 1 / (2 * a) * (|k| * Real.exp (-(a * k ^ 2))) := by ring
  have hIntRHS : Integrable (fun k : ℝ =>
      (1 / (2 * a)) * (Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) -
        (x / (2 * a)) * (k * Real.exp (-(a * k ^ 2)) * Real.sin (k * x))) volume :=
    (hIntCos.const_mul _).sub (hIntKSin.const_mul _)
  have hz := integral_of_hasDerivAt_of_tendsto hHd (hIntK2Cos.sub hIntRHS) hHb hHt
  rw [sub_self, integral_sub hIntK2Cos hIntRHS,
    integral_sub (hIntCos.const_mul _) (hIntKSin.const_mul _),
    integral_const_mul, integral_const_mul, hIBP1, integral_exp_neg_sq_mul_cos ha x] at hz
  have halg : (1 / (2 * a)) * (Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a))) -
      (x / (2 * a)) * ((x / (2 * a)) * (Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a)))) =
      (1 / (2 * a) - x ^ 2 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a)) := by
    field_simp [ha.ne']; ring
  linarith

/-- The same integral with the factor `k⁴`, by two further integrations by parts:
`∫_{k : ℝ} k⁴ exp(-a k²) cos(k x) dk = (3/(4a²) - 3x²/(4a³) + x⁴/(16a⁴)) √(π/a) exp(-x²/(4a))`. -/
lemma integral_pow4_exp_neg_sq_mul_cos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ k : ℝ, k ^ 4 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) =
      (3 / (4 * a ^ 2) - 3 * x ^ 2 / (4 * a ^ 3) + x ^ 4 / (16 * a ^ 4)) *
        Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a)) := by
  have hIntCos : Integrable (fun k : ℝ => Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) volume :=
    (integrable_exp_neg_c_sq ha).mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _))
  have hIntK1Sin : Integrable (fun k : ℝ => k * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) volume :=
    (integrable_pow_mul_exp_neg_sq ha 1).norm.mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_one, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg k) (Real.exp_nonneg _))
          (Real.abs_sin_le_one _))
  have hIntK2Cos : Integrable (fun k : ℝ => k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) volume :=
    (integrable_pow_mul_exp_neg_sq ha 2).norm.mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
          (Real.abs_cos_le_one _))
  have hIntK3Sin : Integrable (fun k : ℝ => k ^ 3 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) volume :=
    (integrable_pow_mul_exp_neg_sq ha 3).norm.mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
          (Real.abs_sin_le_one _))
  have hIntK4Cos : Integrable (fun k : ℝ => k ^ 4 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) volume :=
    (integrable_pow_mul_exp_neg_sq ha 4).norm.mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))
          (Real.abs_cos_le_one _))
  have hIBP1 : (∫ k : ℝ, k * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) =
      (x / (2 * a)) * (Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a))) := by
    let G : ℝ → ℝ := fun k => -(1 / (2 * a)) * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)
    have hGd : ∀ k : ℝ, HasDerivAt G
        (k * Real.exp (-(a * k ^ 2)) * Real.sin (k * x) -
          (x / (2 * a)) * (Real.exp (-(a * k ^ 2)) * Real.cos (k * x))) k := by
      intro k
      have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * Real.exp (-(a * t ^ 2)))
          (k * Real.exp (-(a * k ^ 2))) k := by
        have ha' : HasDerivAt (fun t : ℝ => -(a * t ^ 2)) (-(2 * a * k)) k := by
          convert ((hasDerivAt_pow 2 k).const_mul a).neg using 1; ring
        convert (ha'.exp).const_mul (-(1 / (2 * a))) using 1; field_simp [ha.ne']
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (t * x)) (Real.cos (k * x) * x) k := by
        have hm : HasDerivAt (fun t : ℝ => t * x) x k := by simpa using (hasDerivAt_id k).mul_const x
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (k * x)).comp k hm
      convert h1.mul h2 using 1; field_simp [ha.ne']; ring
    have hGt : Tendsto G atTop (𝓝 0) := by
      have hbase : Tendsto (fun k : ℝ => (1 / (2 * a)) * Real.exp (-(a * k ^ 2))) atTop (𝓝 0) := by
        have h := (tendsto_pow_mul_exp_neg_sq_atTop ha 0).const_mul (1 / (2 * a))
        rw [mul_zero] at h
        exact h.congr fun k => by rw [pow_zero, one_mul]
      refine squeeze_zero_norm (fun k => ?_) hbase
      dsimp [G]; rw [abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)), abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.exp_nonneg _)) (Real.abs_sin_le_one _)
    have hGb : Tendsto G atBot (𝓝 0) := by
      have hbase : Tendsto (fun k : ℝ => (1 / (2 * a)) * Real.exp (-(a * k ^ 2))) atBot (𝓝 0) := by
        have h := (tendsto_pow_mul_exp_neg_sq_atBot ha 0).const_mul (1 / (2 * a))
        rw [mul_zero] at h
        exact h.congr fun k => by rw [pow_zero, one_mul]
      refine squeeze_zero_norm (fun k => ?_) hbase
      dsimp [G]; rw [abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)), abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.exp_nonneg _)) (Real.abs_sin_le_one _)
    have hz := integral_of_hasDerivAt_of_tendsto hGd (hIntK1Sin.sub (hIntCos.const_mul _)) hGb hGt
    rw [sub_self, integral_sub hIntK1Sin (hIntCos.const_mul _), integral_const_mul,
      integral_exp_neg_sq_mul_cos ha x] at hz
    linarith
  have hIBP3 : (∫ k : ℝ, k ^ 3 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) =
      (1 / a) * (∫ k : ℝ, k * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) +
      (x / (2 * a)) * (∫ k : ℝ, k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) := by
    let G3 : ℝ → ℝ := fun k => -(1 / (2 * a)) * k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)
    have hG3d : ∀ k : ℝ, HasDerivAt G3
        (k ^ 3 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x) -
          ((1 / a) * (k * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) +
            (x / (2 * a)) * (k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x)))) k := by
      intro k
      have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * t ^ 2 * Real.exp (-(a * t ^ 2)))
          (k ^ 3 * Real.exp (-(a * k ^ 2)) - (1 / a) * (k * Real.exp (-(a * k ^ 2)))) k := by
        have ha1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * t ^ 2) (-(1 / a) * k) k := by
          convert (hasDerivAt_pow 2 k).const_mul (-(1 / (2 * a))) using 1; field_simp [ha.ne']; ring
        have ha2 : HasDerivAt (fun t : ℝ => Real.exp (-(a * t ^ 2)))
            (Real.exp (-(a * k ^ 2)) * (-(2 * a * k))) k := by
          have ha' : HasDerivAt (fun t : ℝ => -(a * t ^ 2)) (-(2 * a * k)) k := by
            convert ((hasDerivAt_pow 2 k).const_mul a).neg using 1; ring
          exact ha'.exp
        convert ha1.mul ha2 using 1; field_simp [ha.ne']; ring
      have h2 : HasDerivAt (fun t : ℝ => Real.sin (t * x)) (Real.cos (k * x) * x) k := by
        have hm : HasDerivAt (fun t : ℝ => t * x) x k := by simpa using (hasDerivAt_id k).mul_const x
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (k * x)).comp k hm
      convert h1.mul h2 using 1; field_simp [ha.ne']; ring
    have hG3t : Tendsto G3 atTop (𝓝 0) := by
      have hlim : Tendsto (fun k : ℝ => (1 / (2 * a)) * (|k ^ 2| * Real.exp (-(a * k ^ 2)))) atTop (𝓝 0) := by
        have h := (tendsto_pow_mul_exp_neg_sq_atTop ha 2).norm.const_mul (1 / (2 * a))
        rw [norm_zero, mul_zero] at h
        exact h.congr fun k => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      refine squeeze_zero_norm (fun k => ?_) hlim
      dsimp [G3]; rw [abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)), abs_of_nonneg (Real.exp_nonneg _)]
      calc 1 / (2 * a) * |k ^ 2| * Real.exp (-(a * k ^ 2)) * |Real.sin (k * x)|
          ≤ 1 / (2 * a) * |k ^ 2| * Real.exp (-(a * k ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = 1 / (2 * a) * (|k ^ 2| * Real.exp (-(a * k ^ 2))) := by ring
    have hG3b : Tendsto G3 atBot (𝓝 0) := by
      have hlim : Tendsto (fun k : ℝ => (1 / (2 * a)) * (|k ^ 2| * Real.exp (-(a * k ^ 2)))) atBot (𝓝 0) := by
        have h := (tendsto_pow_mul_exp_neg_sq_atBot ha 2).norm.const_mul (1 / (2 * a))
        rw [norm_zero, mul_zero] at h
        exact h.congr fun k => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      refine squeeze_zero_norm (fun k => ?_) hlim
      dsimp [G3]; rw [abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)), abs_of_nonneg (Real.exp_nonneg _)]
      calc 1 / (2 * a) * |k ^ 2| * Real.exp (-(a * k ^ 2)) * |Real.sin (k * x)|
          ≤ 1 / (2 * a) * |k ^ 2| * Real.exp (-(a * k ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = 1 / (2 * a) * (|k ^ 2| * Real.exp (-(a * k ^ 2))) := by ring
    have hRHS3 : Integrable (fun k : ℝ =>
        (1 / a) * (k * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) +
        (x / (2 * a)) * (k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x))) volume :=
      (hIntK1Sin.const_mul (1 / a)).add (hIntK2Cos.const_mul (x / (2 * a)))
    have hz := integral_of_hasDerivAt_of_tendsto hG3d (hIntK3Sin.sub hRHS3) hG3b hG3t
    rw [sub_self, integral_sub hIntK3Sin hRHS3,
      integral_add (hIntK1Sin.const_mul _) (hIntK2Cos.const_mul _),
      integral_const_mul, integral_const_mul] at hz
    linarith
  let G4 : ℝ → ℝ := fun k => -(1 / (2 * a)) * k ^ 3 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x)
  have hG4d : ∀ k : ℝ, HasDerivAt G4
      (k ^ 4 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x) -
        ((3 / (2 * a)) * (k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) -
          (x / (2 * a)) * (k ^ 3 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)))) k := by
    intro k
    have h1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * t ^ 3 * Real.exp (-(a * t ^ 2)))
        (k ^ 4 * Real.exp (-(a * k ^ 2)) - (3 / (2 * a)) * (k ^ 2 * Real.exp (-(a * k ^ 2)))) k := by
      have ha1 : HasDerivAt (fun t : ℝ => -(1 / (2 * a)) * t ^ 3) (-(3 / (2 * a)) * k ^ 2) k := by
        convert (hasDerivAt_pow 3 k).const_mul (-(1 / (2 * a))) using 1; ring
      have ha2 : HasDerivAt (fun t : ℝ => Real.exp (-(a * t ^ 2)))
          (Real.exp (-(a * k ^ 2)) * (-(2 * a * k))) k := by
        have ha' : HasDerivAt (fun t : ℝ => -(a * t ^ 2)) (-(2 * a * k)) k := by
          convert ((hasDerivAt_pow 2 k).const_mul a).neg using 1; ring
        exact ha'.exp
      convert ha1.mul ha2 using 1; field_simp [ha.ne']; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (t * x)) (-Real.sin (k * x) * x) k := by
      have hm : HasDerivAt (fun t : ℝ => t * x) x k := by simpa using (hasDerivAt_id k).mul_const x
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (k * x)).comp k hm
    convert h1.mul h2 using 1; field_simp [ha.ne']; ring
  have hG4t : Tendsto G4 atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℝ => (1 / (2 * a)) * (|k ^ 3| * Real.exp (-(a * k ^ 2)))) atTop (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_sq_atTop ha 3).norm.const_mul (1 / (2 * a))
      rw [norm_zero, mul_zero] at h
      exact h.congr fun k => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    refine squeeze_zero_norm (fun k => ?_) hlim
    dsimp [G4]; rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)), abs_of_nonneg (Real.exp_nonneg _)]
    calc 1 / (2 * a) * |k ^ 3| * Real.exp (-(a * k ^ 2)) * |Real.cos (k * x)|
        ≤ 1 / (2 * a) * |k ^ 3| * Real.exp (-(a * k ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = 1 / (2 * a) * (|k ^ 3| * Real.exp (-(a * k ^ 2))) := by ring
  have hG4b : Tendsto G4 atBot (𝓝 0) := by
    have hlim : Tendsto (fun k : ℝ => (1 / (2 * a)) * (|k ^ 3| * Real.exp (-(a * k ^ 2)))) atBot (𝓝 0) := by
      have h := (tendsto_pow_mul_exp_neg_sq_atBot ha 3).norm.const_mul (1 / (2 * a))
      rw [norm_zero, mul_zero] at h
      exact h.congr fun k => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    refine squeeze_zero_norm (fun k => ?_) hlim
    dsimp [G4]; rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * a)), abs_of_nonneg (Real.exp_nonneg _)]
    calc 1 / (2 * a) * |k ^ 3| * Real.exp (-(a * k ^ 2)) * |Real.cos (k * x)|
        ≤ 1 / (2 * a) * |k ^ 3| * Real.exp (-(a * k ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = 1 / (2 * a) * (|k ^ 3| * Real.exp (-(a * k ^ 2))) := by ring
  have hRHS4 : Integrable (fun k : ℝ =>
      (3 / (2 * a)) * (k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.cos (k * x)) -
      (x / (2 * a)) * (k ^ 3 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x))) volume :=
    (hIntK2Cos.const_mul (3 / (2 * a))).sub (hIntK3Sin.const_mul (x / (2 * a)))
  have hz := integral_of_hasDerivAt_of_tendsto hG4d (hIntK4Cos.sub hRHS4) hG4b hG4t
  rw [sub_self, integral_sub hIntK4Cos hRHS4,
    integral_sub (hIntK2Cos.const_mul _) (hIntK3Sin.const_mul _),
    integral_const_mul, integral_const_mul, hIBP3, hIBP1,
    integral_sq_exp_neg_sq_mul_cos ha x] at hz
  have halg : (3 / (2 * a)) * ((1 / (2 * a) - x ^ 2 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a) *
      Real.exp (-(x ^ 2) / (4 * a))) -
      (x / (2 * a)) * ((1 / a) * ((x / (2 * a)) * (Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a)))) +
        (x / (2 * a)) * ((1 / (2 * a) - x ^ 2 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a) *
          Real.exp (-(x ^ 2) / (4 * a)))) =
      (3 / (4 * a ^ 2) - 3 * x ^ 2 / (4 * a ^ 3) + x ^ 4 / (16 * a ^ 4)) *
        Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a)) := by
    field_simp [ha.ne']; ring
  linarith

/-! ### Fourier inversion for Gaussians in one and three dimensions -/

private lemma ofReal_mul_cexp_re_im (r θ : ℝ) :
    ((r : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))).re = r * Real.cos θ ∧
    ((r : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))).im = -(r * Real.sin θ) := by
  have he : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he]
  constructor
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring

private lemma integral_cexp_gaussian_1D {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ k : ℝ, (Real.exp (-(a * k ^ 2)) : ℂ) * Complex.exp (-(Complex.I * ((k * x : ℝ) : ℂ)))) =
      ((Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a)) : ℝ) : ℂ) := by
  have hInt : Integrable (fun k : ℝ =>
      (Real.exp (-(a * k ^ 2)) : ℂ) * Complex.exp (-(Complex.I * ((k * x : ℝ) : ℂ)))) volume :=
    (integrable_exp_neg_c_sq ha).mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
          norm_cexp_neg_I_mul_real, mul_one])
  apply Complex.ext
  · rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hInt]
    simp only [Complex.reCLM_apply, (ofReal_mul_cexp_re_im _ _).1, integral_exp_neg_sq_mul_cos ha x]
  · rw [Complex.ofReal_im, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hInt]
    simp only [Complex.imCLM_apply, (ofReal_mul_cexp_re_im _ _).2, integral_neg,
      integral_exp_neg_sq_mul_sin_zero ha x, neg_zero]

private lemma integral_sq_cexp_gaussian_1D {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ k : ℝ, ((k ^ 2 * Real.exp (-(a * k ^ 2)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((k * x : ℝ) : ℂ)))) =
      (((1 / (2 * a) - x ^ 2 / (4 * a ^ 2)) *
        Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a)) : ℝ) : ℂ) := by
  have hInt : Integrable (fun k : ℝ =>
      ((k ^ 2 * Real.exp (-(a * k ^ 2)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((k * x : ℝ) : ℂ)))) volume :=
    (integrable_pow_mul_exp_neg_sq ha 2).mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [norm_mul, Complex.norm_real, norm_cexp_neg_I_mul_real, mul_one,
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))])
  have hSinZero : (∫ k : ℝ, k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) = 0 := by
    have hneg := integral_neg_eq_self (fun k : ℝ => k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) volume
    have heq : (fun k : ℝ => (-k) ^ 2 * Real.exp (-(a * (-k) ^ 2)) * Real.sin ((-k) * x)) =
        fun k => -(k ^ 2 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) := by
      funext k; rw [neg_sq, neg_mul, Real.sin_neg]; ring
    rw [heq, integral_neg] at hneg; linarith
  apply Complex.ext
  · rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hInt]
    simp only [Complex.reCLM_apply, (ofReal_mul_cexp_re_im _ _).1, integral_sq_exp_neg_sq_mul_cos ha x]
  · rw [Complex.ofReal_im, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hInt]
    simp only [Complex.imCLM_apply, (ofReal_mul_cexp_re_im _ _).2, integral_neg, hSinZero, neg_zero]

private lemma integral_pow4_cexp_gaussian_1D {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∫ k : ℝ, ((k ^ 4 * Real.exp (-(a * k ^ 2)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((k * x : ℝ) : ℂ)))) =
      (((3 / (4 * a ^ 2) - 3 * x ^ 2 / (4 * a ^ 3) + x ^ 4 / (16 * a ^ 4)) *
        Real.sqrt (Real.pi / a) * Real.exp (-(x ^ 2) / (4 * a)) : ℝ) : ℂ) := by
  have hInt : Integrable (fun k : ℝ =>
      ((k ^ 4 * Real.exp (-(a * k ^ 2)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * ((k * x : ℝ) : ℂ)))) volume :=
    (integrable_pow_mul_exp_neg_sq ha 4).mono' (by fun_prop)
      (ae_of_all _ fun k => by
        rw [norm_mul, Complex.norm_real, norm_cexp_neg_I_mul_real, mul_one,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _))])
  have hSinZero : (∫ k : ℝ, k ^ 4 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) = 0 := by
    have hneg := integral_neg_eq_self (fun k : ℝ => k ^ 4 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) volume
    have heq : (fun k : ℝ => (-k) ^ 4 * Real.exp (-(a * (-k) ^ 2)) * Real.sin ((-k) * x)) =
        fun k => -(k ^ 4 * Real.exp (-(a * k ^ 2)) * Real.sin (k * x)) := by
      funext k
      have h4 : (-k) ^ 4 = k ^ 4 := by ring
      rw [h4, neg_sq, neg_mul, Real.sin_neg]; ring
    rw [heq, integral_neg] at hneg; linarith
  apply Complex.ext
  · rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hInt]
    simp only [Complex.reCLM_apply, (ofReal_mul_cexp_re_im _ _).1, integral_pow4_exp_neg_sq_mul_cos ha x]
  · rw [Complex.ofReal_im, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hInt]
    simp only [Complex.imCLM_apply, (ofReal_mul_cexp_re_im _ _).2, integral_neg, hSinZero, neg_zero]

/-- Fourier inversion for the heat kernel `heatKernel3D b h`:
`(heatKernel3D b h : ℂ) = ((2π)^{-3} : ℝ) * ∫_{k ∈ ℝ³} e^{-b |k|²} e^{-i k·h} dk`. -/
lemma heatKernel3D_eq_fourier_inversion {b : ℝ} (hb : 0 < b) (h : Vec3) :
    ((heatKernel3D b h : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
        ∫ k : Vec3, (Real.exp (-(b * normSq3 k)) : ℂ) *
          Complex.exp (-(Complex.I * (dot3 k h : ℂ))) := by
  let fn : Fin 3 → ℝ → ℂ := fun i u =>
    (Real.exp (-(b * u ^ 2)) : ℂ) * Complex.exp (-(Complex.I * (((u * h i : ℝ) : ℂ))))
  have hFac : (fun k : Vec3 => (Real.exp (-(b * normSq3 k)) : ℂ) *
        Complex.exp (-(Complex.I * (dot3 k h : ℂ)))) =
      fun k => ∏ i : Fin 3, fn i (k i) := by
    funext k
    dsimp only [fn]
    rw [Finset.prod_mul_distrib, normSq3_eq_sum_sf, Finset.mul_sum, ← Finset.sum_neg_distrib,
      Real.exp_sum, Complex.ofReal_prod, dot3_eq_sum_sf, Complex.ofReal_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, Complex.exp_sum]
  have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
  rw [hFac, hVol, MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw [fn, integral_cexp_gaussian_1D hb]
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, ← normSq3_eq_sum_sf]
  unfold heatKernel3D
  rw [← mul_assoc]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
  have h32 : ((1 : ℝ) / 2) * (3 : ℕ) = (3 : ℝ) / 2 := by norm_num
  rw [h32, Real.div_rpow Real.pi_pos.le hb.le]
  have h1 : (2 * Real.pi) ^ (-(3 : ℝ)) = ((4 * Real.pi) ^ ((3 : ℝ) / 2) * Real.pi ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [← Real.mul_rpow (by positivity) Real.pi_pos.le,
      show 4 * Real.pi * Real.pi = (2 * Real.pi) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    congr 1; norm_num
  rw [h1, Real.rpow_neg (by positivity),
    show 4 * Real.pi * b = (4 * Real.pi) * b by ring,
    Real.mul_rpow (by positivity) hb.le]
  have hpi : (Real.pi ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h4pi : ((4 * Real.pi) ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hb' : (b ^ ((3 : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  field_simp [hpi, h4pi, hb']

/-! ### Plancherel's formula for `heatConv3D` -/

private lemma fourierTransform3D_bound (φ : Vec3 → ℝ) (k : Vec3) :
    ‖fourierTransform3D φ k‖ ≤ ∫ x : Vec3, |φ x| := by
  unfold fourierTransform3D
  calc ‖∫ x : Vec3, Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)‖
      ≤ ∫ x : Vec3, ‖Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : Vec3, |φ x| := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [norm_mul, norm_cexp_neg_I_mul_real, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma fourierTransform3D_continuous (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    Continuous (fourierTransform3D φ) := by
  rw [continuous_iff_continuousAt]
  intro k₀
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun x : Vec3 => |φ x|) ?_ ?_ hφ.norm ?_
  · exact Eventually.of_forall fun k =>
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (by unfold dot3; simp only [Fin.sum_univ_three]; fun_prop : Continuous fun x : Vec3 => dot3 k x))).neg).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable)
  · exact Eventually.of_forall fun k => ae_of_all _ fun x => by
      rw [norm_mul, norm_cexp_neg_I_mul_real, one_mul, Complex.norm_real, Real.norm_eq_abs]
  · exact ae_of_all _ fun x => by
      have hc : Continuous fun k : Vec3 => Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ) := by
        refine (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp ?_)).neg).mul continuous_const
        unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
      exact hc.continuousAt

/-- Plancherel's formula for `p_a * φ = heatConv3D a φ`, for `a > 0` and `φ ∈ L¹(ℝ³)`:
`∫_{ℝ³} (p_a * φ)(x)² dx = (2π)^{-3} ∫_{ℝ³} ‖φ̂(k)‖² e^{-2 a |k|²} dk`. -/
theorem heatConv3D_L2_eq_fourier_plancherel
    {a : ℝ} (ha : 0 < a) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    Integrable (fun x : Vec3 => (heatConv3D a φ x) ^ 2) volume ∧
    Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume ∧
    (∫ x : Vec3, (heatConv3D a φ x) ^ 2) =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) := by
  have h2a : 0 < 2 * a := by positivity
  have hPhiHatLe := fourierTransform3D_bound φ
  have hPhiHatCont := fourierTransform3D_continuous φ hφ
  have hGauss3D : Integrable (fun k : Vec3 => Real.exp (-(2 * a * normSq3 k))) volume := by
    let fn : Fin 3 → ℝ → ℝ := fun _ u => Real.exp (-(2 * a * u ^ 2))
    have hEq : (fun k : Vec3 => Real.exp (-(2 * a * normSq3 k))) = fun k => ∏ i : Fin 3, fn i (k i) := by
      funext k; dsimp only [fn]
      rw [normSq3_eq_sum_sf, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    rw [hEq]
    exact Integrable.fintype_prod (fun _ => integrable_exp_neg_c_sq h2a)
  have hIntRHS : Integrable (fun k : Vec3 =>
      ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume := by
    refine (hGauss3D.const_mul ((∫ x : Vec3, |φ x|) ^ 2)).mono'
      (((hPhiHatCont.norm.pow 2).mul (Real.continuous_exp.comp
        ((continuous_normSq3_sf.const_mul (2 * a)).neg))).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hPhiHatLe k) 2) (Real.exp_nonneg _)
  have hKerCont : Continuous (heatKernel3D a) := by
    unfold heatKernel3D
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_normSq3_sf.neg.div_const _))
  have hKerNonneg : ∀ u : Vec3, 0 ≤ heatKernel3D a u := fun u => by
    unfold heatKernel3D; positivity
  have hKerInt_yz : ∀ y z : Vec3,
      Integrable (fun x : Vec3 => heatKernel3D a (sub3 x y) * heatKernel3D a (sub3 x z)) volume ∧
      (∫ x : Vec3, heatKernel3D a (sub3 x y) * heatKernel3D a (sub3 x z)) =
        heatKernel3D (2 * a) (sub3 y z) := by
    intro y z
    have hshift := heatKernel3D_inner_shift ha (y - z)
    have hEq : (fun x : Vec3 => heatKernel3D a (sub3 x y) * heatKernel3D a (sub3 x z)) =
        fun x => heatKernel3D a ((x - z) - (y - z)) * heatKernel3D a (x - z) := by
      funext x
      have h1 : sub3 x y = (x - z) - (y - z) := by funext i; simp [sub3]
      have h2 : sub3 x z = x - z := by funext i; simp [sub3]
      rw [h1, h2]
    rw [hEq]
    refine ⟨hshift.1.comp_sub_right z, ?_⟩
    rw [integral_sub_right_eq_self (f := fun u : Vec3 => heatKernel3D a (u - (y - z)) * heatKernel3D a u),
      hshift.2]
    unfold heatKernel3D
    have hsub : y - z = sub3 y z := rfl
    rw [hsub, show 4 * Real.pi * (2 * a) = 8 * Real.pi * a by ring,
      show 4 * (2 * a) = 8 * a by ring]
  let F3 : Vec3 × (Vec3 × Vec3) → ℝ := fun p =>
    heatKernel3D a (sub3 p.1 p.2.1) * φ p.2.1 * (heatKernel3D a (sub3 p.1 p.2.2) * φ p.2.2)
  have hF3_meas : AEStronglyMeasurable F3 (volume.prod (volume.prod volume)) := by
    have hm1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => heatKernel3D a (sub3 p.1 p.2.1))
        (volume.prod (volume.prod volume)) :=
      (hKerCont.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => heatKernel3D a (sub3 p.1 p.2.2))
        (volume.prod (volume.prod volume)) :=
      (hKerCont.comp (continuous_fst.sub (continuous_snd.comp continuous_snd))).aestronglyMeasurable
    have hφ1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => φ p.2.1)
        (volume.prod (volume.prod volume)) :=
      hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
    have hφ2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => φ p.2.2)
        (volume.prod (volume.prod volume)) :=
      hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
    exact (hm1.mul hφ1).mul (hm2.mul hφ2)
  have hF3_prod : Integrable F3 (volume.prod (volume.prod volume)) := by
    rw [integrable_prod_iff' hF3_meas]
    refine ⟨ae_of_all _ fun yz => ?_, ?_⟩
    · have heq : (fun x : Vec3 => F3 (x, yz)) =
          fun x => (φ yz.1 * φ yz.2) * (heatKernel3D a (sub3 x yz.1) * heatKernel3D a (sub3 x yz.2)) := by
        funext x; dsimp [F3]; ring
      rw [heq]; exact (hKerInt_yz yz.1 yz.2).1.const_mul _
    · have hSlice : (fun yz : Vec3 × Vec3 => ∫ x : Vec3, ‖F3 (x, yz)‖) =
          fun yz => |φ yz.1| * |φ yz.2| * heatKernel3D (2 * a) (sub3 yz.1 yz.2) := by
        funext yz
        have heq : (fun x : Vec3 => ‖F3 (x, yz)‖) =
            fun x => (|φ yz.1| * |φ yz.2|) * (heatKernel3D a (sub3 x yz.1) * heatKernel3D a (sub3 x yz.2)) := by
          funext x; dsimp [F3]
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (hKerNonneg _), abs_of_nonneg (hKerNonneg _)]; ring
        rw [heq, integral_const_mul, (hKerInt_yz yz.1 yz.2).2]
      rw [hSlice]
      have hProdPhi : Integrable (fun yz : Vec3 × Vec3 => |φ yz.1| * |φ yz.2|) (volume.prod volume) :=
        hφ.norm.mul_prod hφ.norm
      refine (hProdPhi.const_mul ((4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)))).mono' ?_ ?_
      · exact ((hφ.norm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          (hφ.norm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
          ((by unfold heatKernel3D; exact continuous_const.mul (Real.continuous_exp.comp
            (continuous_normSq3_sf.neg.div_const _)) : Continuous (heatKernel3D (2 * a))).comp
            (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      · refine ae_of_all _ fun yz => ?_
        have hKle : heatKernel3D (2 * a) (sub3 yz.1 yz.2) ≤ (4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)) := by
          unfold heatKernel3D
          have h1 : Real.exp (-(normSq3 (sub3 yz.1 yz.2)) / (4 * (2 * a))) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
              (by rw [normSq3_eq_sum_sf]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
          exact mul_le_of_le_one_right (by positivity) h1
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (by unfold heatKernel3D; positivity))]
        have hmul := mul_le_mul_of_nonneg_left hKle (mul_nonneg (abs_nonneg (φ yz.1)) (abs_nonneg (φ yz.2)))
        linarith
  have hSpatialEq : Integrable (fun x : Vec3 => (heatConv3D a φ x) ^ 2) volume ∧
      (∫ x : Vec3, (heatConv3D a φ x) ^ 2) =
        ∫ yz : Vec3 × Vec3, φ yz.1 * φ yz.2 * heatKernel3D (2 * a) (sub3 yz.1 yz.2) ∂(volume.prod volume) := by
    have hXslice : ∀ x : Vec3,
        (∫ yz : Vec3 × Vec3, F3 (x, yz) ∂(volume.prod volume)) = (heatConv3D a φ x) ^ 2 := by
      intro x
      have hmul := MeasureTheory.integral_prod_mul (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
        (f := fun y : Vec3 => heatKernel3D a (sub3 x y) * φ y)
        (g := fun z : Vec3 => heatKernel3D a (sub3 x z) * φ z)
      simpa [F3, heatConv3D, sq] using hmul
    have hYZslice : ∀ yz : Vec3 × Vec3,
        (∫ x : Vec3, F3 (x, yz)) = φ yz.1 * φ yz.2 * heatKernel3D (2 * a) (sub3 yz.1 yz.2) := by
      intro yz
      have heq : (fun x : Vec3 => F3 (x, yz)) =
          fun x => (φ yz.1 * φ yz.2) * (heatKernel3D a (sub3 x yz.1) * heatKernel3D a (sub3 x yz.2)) := by
        funext x; dsimp [F3]; ring
      rw [heq, integral_const_mul, (hKerInt_yz yz.1 yz.2).2]
    refine ⟨(hF3_prod.integral_prod_left).congr (ae_of_all _ hXslice), ?_⟩
    calc ∫ x : Vec3, (heatConv3D a φ x) ^ 2
        = ∫ x : Vec3, (∫ yz : Vec3 × Vec3, F3 (x, yz) ∂(volume.prod volume)) :=
          integral_congr_ae (ae_of_all _ fun x => (hXslice x).symm)
      _ = ∫ yz : Vec3 × Vec3, (∫ x : Vec3, F3 (x, yz)) ∂(volume.prod volume) :=
          MeasureTheory.integral_integral_swap hF3_prod
      _ = ∫ yz : Vec3 × Vec3, φ yz.1 * φ yz.2 * heatKernel3D (2 * a) (sub3 yz.1 yz.2) ∂(volume.prod volume) :=
          integral_congr_ae (ae_of_all _ hYZslice)
  refine ⟨hSpatialEq.1, hIntRHS, ?_⟩
  apply Complex.ofReal_injective
  rw [hSpatialEq.2, Complex.ofReal_mul]
  have hOfL : ((∫ yz : Vec3 × Vec3, φ yz.1 * φ yz.2 * heatKernel3D (2 * a) (sub3 yz.1 yz.2) ∂(volume.prod volume) : ℝ) : ℂ) =
      ∫ yz : Vec3 × Vec3, ((φ yz.1 * φ yz.2 * heatKernel3D (2 * a) (sub3 yz.1 yz.2) : ℝ) : ℂ) ∂(volume.prod volume) :=
    integral_ofReal.symm
  have hOfR : ((∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) =
      ∫ k : Vec3, ((‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) :=
    integral_ofReal.symm
  rw [hOfL, hOfR]
  let G3 : Vec3 × (Vec3 × Vec3) → ℂ := fun p =>
    (Real.exp (-(2 * a * normSq3 p.1)) : ℂ) *
      (Complex.exp (-(Complex.I * (dot3 p.1 p.2.1 : ℂ))) * (φ p.2.1 : ℂ)) *
      (Complex.exp (Complex.I * (dot3 p.1 p.2.2 : ℂ)) * (φ p.2.2 : ℂ))
  have hG3_meas : AEStronglyMeasurable G3 (volume.prod (volume.prod volume)) := by
    have hdot1 : Continuous fun p : Vec3 × (Vec3 × Vec3) => dot3 p.1 p.2.1 := by
      unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
    have hdot2 : Continuous fun p : Vec3 × (Vec3 × Vec3) => dot3 p.1 p.2.2 := by
      unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
    have he0 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) =>
        (Real.exp (-(2 * a * normSq3 p.1)) : ℂ)) (volume.prod (volume.prod volume)) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (((continuous_normSq3_sf.comp continuous_fst).const_mul (2 * a)).neg))).aestronglyMeasurable
    have he1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) =>
        Complex.exp (-(Complex.I * (dot3 p.1 p.2.1 : ℂ)))) (volume.prod (volume.prod volume)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot1)).neg).aestronglyMeasurable
    have he2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) =>
        Complex.exp (Complex.I * (dot3 p.1 p.2.2 : ℂ))) (volume.prod (volume.prod volume)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot2))).aestronglyMeasurable
    have hφ1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => (φ p.2.1 : ℂ))
        (volume.prod (volume.prod volume)) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
    have hφ2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => (φ p.2.2 : ℂ))
        (volume.prod (volume.prod volume)) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
    exact (he0.mul (he1.mul hφ1)).mul (he2.mul hφ2)
  have hG3_int : Integrable G3 (volume.prod (volume.prod volume)) := by
    have hdom : Integrable (fun p : Vec3 × (Vec3 × Vec3) =>
        Real.exp (-(2 * a * normSq3 p.1)) * (|φ p.2.1| * |φ p.2.2|))
        (volume.prod (volume.prod volume)) :=
      hGauss3D.mul_prod (hφ.norm.mul_prod hφ.norm)
    refine hdom.mono' hG3_meas (ae_of_all _ fun p => ?_)
    dsimp [G3]
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
      norm_cexp_neg_I_mul_real,
      show Complex.I * (dot3 p.1 p.2.2 : ℂ) = ((dot3 p.1 p.2.2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [show Real.exp (-(2 * a * normSq3 p.1)) * (1 * |φ p.2.1|) * (1 * |φ p.2.2|) =
        Real.exp (-(2 * a * normSq3 p.1)) * (|φ p.2.1| * |φ p.2.2|) by ring]
  have hLHS_G3 : (∫ yz : Vec3 × Vec3,
      ((φ yz.1 * φ yz.2 * heatKernel3D (2 * a) (sub3 yz.1 yz.2) : ℝ) : ℂ) ∂(volume.prod volume)) =
      (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
        ∫ yz : Vec3 × Vec3, (∫ k : Vec3, G3 (k, yz)) ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun yz => ?_)
    dsimp only
    push_cast
    rw [heatKernel3D_eq_fourier_inversion h2a (sub3 yz.1 yz.2)]
    rw [show (φ yz.1 : ℂ) * (φ yz.2 : ℂ) *
          ((((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
            ∫ k : Vec3, (Real.exp (-(2 * a * normSq3 k)) : ℂ) *
              Complex.exp (-(Complex.I * (dot3 k (sub3 yz.1 yz.2) : ℂ)))) =
        (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
          (((φ yz.1 : ℂ) * (φ yz.2 : ℂ)) *
            ∫ k : Vec3, (Real.exp (-(2 * a * normSq3 k)) : ℂ) *
              Complex.exp (-(Complex.I * (dot3 k (sub3 yz.1 yz.2) : ℂ)))) by ring]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only [G3]
    have hdot_sub : dot3 k (sub3 yz.1 yz.2) = dot3 k yz.1 - dot3 k yz.2 := by
      simp only [dot3, sub3, Fin.sum_univ_three]; ring
    rw [hdot_sub, Complex.ofReal_sub, mul_sub, neg_sub,
      show Complex.I * (dot3 k yz.2 : ℂ) - Complex.I * (dot3 k yz.1 : ℂ) =
        -(Complex.I * (dot3 k yz.1 : ℂ)) + Complex.I * (dot3 k yz.2 : ℂ) by ring,
      Complex.exp_add]
    ring
  have hRHS_G3 : (∫ k : Vec3, (∫ yz : Vec3 × Vec3, G3 (k, yz) ∂(volume.prod volume))) =
      ∫ k : Vec3, ((‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    have hfac : (fun yz : Vec3 × Vec3 => G3 (k, yz)) =
        fun yz => (Real.exp (-(2 * a * normSq3 k)) : ℂ) *
          ((Complex.exp (-(Complex.I * (dot3 k yz.1 : ℂ))) * (φ yz.1 : ℂ)) *
           (Complex.exp (Complex.I * (dot3 k yz.2 : ℂ)) * (φ yz.2 : ℂ))) := by
      funext yz; dsimp [G3]; ring
    rw [hfac, integral_const_mul,
      MeasureTheory.integral_prod_mul
        (f := fun y : Vec3 => Complex.exp (-(Complex.I * (dot3 k y : ℂ))) * (φ y : ℂ))
        (g := fun z : Vec3 => Complex.exp (Complex.I * (dot3 k z : ℂ)) * (φ z : ℂ))]
    have hconj : (∫ z : Vec3, Complex.exp (Complex.I * (dot3 k z : ℂ)) * (φ z : ℂ)) =
        starRingEnd ℂ (fourierTransform3D φ k) := by
      unfold fourierTransform3D
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_I]
    rw [hconj]
    change (Real.exp (-(2 * a * normSq3 k)) : ℂ) * (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D φ k)) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [hLHS_G3, ← MeasureTheory.integral_integral_swap hG3_int, hRHS_G3]

/-! ### Scaling limit of the excess covariance for two tests -/

/-- Corollary 7.2, the scaling limit of the excess covariance for two tests `φ, ψ ∈ L¹(ℝ³)`. The function `Re (φ̂ conj ψ̂)` is
continuous, at most `‖φ‖_{L¹} ‖ψ‖_{L¹}`, and equal to `(∫ φ)(∫ ψ)` at `k = 0`. The excess covariance at the times `A t`,
`A s`, divided by `√A`, converges to `(∫ φ)(∫ ψ) C(t, s)` as `A → ∞`, with `C = bulkTwoTimeCov`. -/
theorem spatial_bulk_two_time_covariance_scaling_proof
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (φ ψ : Vec3 → ℝ) (hφ : Integrable φ volume) (hψ : Integrable ψ volume) :
    let phiPsiHatRe : Vec3 → ℝ := fun k =>
      (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re
    Continuous phiPsiHatRe ∧
    (∀ k : Vec3, |phiPsiHatRe k| ≤ (∫ x : Vec3, |φ x|) * (∫ x : Vec3, |ψ x|)) ∧
    phiPsiHatRe 0 = (∫ x : Vec3, φ x) * (∫ x : Vec3, ψ x) ∧
    Tendsto (fun A : ℝ =>
        A ^ (-((1 : ℝ) / 2)) * excessCrossCovFourier D ν g phiPsiHatRe (A * t) (A * s))
      atTop (nhds ((∫ x : Vec3, φ x) * (∫ x : Vec3, ψ x) * bulkTwoTimeCov D ν g t s)) := by
  have hZeroFT : ∀ f : Vec3 → ℝ, fourierTransform3D f 0 = ((∫ x : Vec3, f x : ℝ) : ℂ) := fun f => by
    unfold fourierTransform3D
    have hdot0 : ∀ x : Vec3, dot3 0 x = 0 := fun x => by simp [dot3]
    simp_rw [hdot0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul]
    exact integral_ofReal
  intro phiPsiHatRe
  have hCont : Continuous phiPsiHatRe :=
    Complex.continuous_re.comp ((fourierTransform3D_continuous φ hφ).mul
      (Complex.continuous_conj.comp (fourierTransform3D_continuous ψ hψ)))
  have hBnd : ∀ k : Vec3, |phiPsiHatRe k| ≤ (∫ x : Vec3, |φ x|) * (∫ x : Vec3, |ψ x|) := fun k => by
    dsimp [phiPsiHatRe]
    calc |(fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re|
        ≤ ‖fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)‖ := Complex.abs_re_le_norm _
      _ = ‖fourierTransform3D φ k‖ * ‖fourierTransform3D ψ k‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ (∫ x : Vec3, |φ x|) * (∫ x : Vec3, |ψ x|) :=
          mul_le_mul (fourierTransform3D_bound φ k) (fourierTransform3D_bound ψ k) (norm_nonneg _)
            (integral_nonneg fun _ => abs_nonneg _)
  have hZero : phiPsiHatRe 0 = (∫ x : Vec3, φ x) * (∫ x : Vec3, ψ x) := by
    dsimp [phiPsiHatRe]
    rw [hZeroFT φ, hZeroFT ψ, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hLim := (bulk_two_time_parabolic_covariance_scaling_proof D ν g hD hν hg).2.2.1
    t s phiPsiHatRe ht hs hCont.measurable
    ⟨(∫ x : Vec3, |φ x|) * (∫ x : Vec3, |ψ x|),
      mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _),
      hBnd⟩
    hCont.continuousAt
  rw [hZero] at hLim
  exact ⟨hCont, hBnd, hZero, hLim⟩

/-! ### Decay of the heat flow in `L²` for integral zero -/

/-- Theorem 7.1, decay of the heat flow in `L²`. Let `φ ∈ L¹(ℝ³)` have integral zero, let `|x| φ` be integrable and `φ̂ ∈ L²`.
Then `‖p_{Dr} * φ‖_{L²(ℝ³)} ≤ C (1 + r)^{-5/4}` for `r > 0`. -/
theorem spatial_mean_zero_heat_decay_L2_proof
    {D : ℝ} (hD : 0 < D) (φ : Vec3 → ℝ)
    (hφ : Integrable φ volume)
    (hMeanZero : (∫ x : Vec3, φ x) = 0)
    (hFirstMom : Integrable (fun x : Vec3 => norm3 x * |φ x|) volume)
    (hL2Hat : Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      Integrable (fun x : Vec3 => (heatConv3D (D * r) φ x) ^ 2) volume ∧
      Real.sqrt (∫ x : Vec3, (heatConv3D (D * r) φ x) ^ 2) ≤ C * (1 + r) ^ (-((5 : ℝ) / 4)) := by
  set C₀ : ℝ := (∫ x : Vec3, norm3 x * |φ x|) ^ 2
  have hC₀ : 0 ≤ C₀ := sq_nonneg _
  have hBound : ∀ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 ≤ C₀ * normSq3 k := fun k =>
    mean_zero_fourier_first_moment_bound φ hφ hMeanZero hFirstMom k
  obtain ⟨C, hC, hDecay⟩ := mean_zero_heat_decay_L2_proof hD hC₀
    (fun k => ‖fourierTransform3D φ k‖ ^ 2) (fun _ => sq_nonneg _) hL2Hat hBound
  refine ⟨C, hC, fun r hr => ?_⟩
  have hP := heatConv3D_L2_eq_fourier_plancherel (mul_pos hD hr) φ hφ
  refine ⟨hP.1, ?_⟩
  rw [hP.2.2]
  have hEq : (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * (D * r) * normSq3 k))) =
      fun k => ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * D * r * normSq3 k)) := by
    funext k; congr 2; ring
  rw [hEq]
  exact (hDecay r hr.le).2

/-! ### Gradient and Laplacian of `heatConv3D` -/

private noncomputable def heatKernel1D (a u : ℝ) : ℝ :=
  (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * Real.exp (-(u ^ 2) / (4 * a))

private lemma heatKernel3D_eq_prod_1D {a : ℝ} (ha : 0 < a) (x : Vec3) :
    heatKernel3D a x = ∏ i : Fin 3, heatKernel1D a (x i) := by
  unfold heatKernel3D heatKernel1D
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, ← normSq3_eq_sum_sf]
  congr 1
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
  congr 1; norm_num

private lemma heatKernel1D_pos {a : ℝ} (ha : 0 < a) (u : ℝ) : 0 < heatKernel1D a u := by
  unfold heatKernel1D; positivity

private lemma heatKernel1D_deriv {a : ℝ} (ha : 0 < a) (u : ℝ) :
    HasDerivAt (heatKernel1D a) ((-(u) / (2 * a)) * heatKernel1D a u) u := by
  unfold heatKernel1D
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / (4 * a)) (-(u) / (2 * a)) u := by
    convert ((hasDerivAt_pow 2 u).neg).div_const (4 * a) using 1
    field_simp [ha.ne']; ring
  convert (h1.exp).const_mul ((4 * Real.pi * a) ^ (-((1 : ℝ) / 2))) using 1; ring

private lemma heatKernel1D_pow_bound {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ^ n * heatKernel1D a u ≤ C := by
  obtain ⟨C₀, hC₀, hle⟩ := exp_neg_mul_pow_le (c := 1 / (4 * a)) (by positivity) n
  refine ⟨(4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * C₀, by positivity, fun u => ?_⟩
  unfold heatKernel1D
  have hexp : -(u ^ 2) / (4 * a) = -((1 / (4 * a)) * u ^ 2) := by ring
  rw [hexp, show |u| ^ n * ((4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * Real.exp (-((1 / (4 * a)) * u ^ 2))) =
      (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * (|u| ^ n * Real.exp (-((1 / (4 * a)) * u ^ 2))) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnonpos : -((1 / (4 * a) / 2) * u ^ 2) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (by positivity) (sq_nonneg u))
  calc |u| ^ n * Real.exp (-((1 / (4 * a)) * u ^ 2))
      ≤ C₀ * Real.exp (-((1 / (4 * a) / 2) * u ^ 2)) := hle u
    _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hnonpos) hC₀
    _ = C₀ := mul_one C₀

private noncomputable def gradHeatKernel (a : ℝ) (u : Vec3) (i : Fin 3) : ℝ :=
  (-(u i) / (2 * a)) * heatKernel3D a u

private noncomputable def hessHeatKernel (a : ℝ) (u : Vec3) (i j : Fin 3) : ℝ :=
  (if i = j then (u i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a) else (u i * u j) / (4 * a ^ 2)) *
    heatKernel3D a u

private noncomputable def laplacianHeatKernel (a : ℝ) (u : Vec3) : ℝ :=
  (normSq3 u / (4 * a ^ 2) - 3 / (2 * a)) * heatKernel3D a u

private lemma laplacianHeatKernel_eq_sum_diag (a : ℝ) (u : Vec3) :
    laplacianHeatKernel a u = ∑ i : Fin 3, ((u i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel3D a u := by
  unfold laplacianHeatKernel
  rw [normSq3_eq_sum_sf, Fin.sum_univ_three, Fin.sum_univ_three]; ring

private lemma gradHeatKernel_hasDerivAt_line {a : ℝ} (ha : 0 < a) (u h : Vec3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => heatKernel3D a (u + s • h))
      (∑ i : Fin 3, gradHeatKernel a (u + t • h) i * h i) t := by
  have hEq : (fun s : ℝ => heatKernel3D a (u + s • h)) =
      fun s => ∏ i : Fin 3, heatKernel1D a (u i + s * h i) := by
    funext s; rw [heatKernel3D_eq_prod_1D ha]; rfl
  rw [hEq]
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      HasDerivAt (fun s : ℝ => heatKernel1D a (u i + s * h i))
        ((-(u i + t * h i) / (2 * a)) * heatKernel1D a (u i + t * h i) * h i) t := by
    intro i _
    have hlin : HasDerivAt (fun s : ℝ => u i + s * h i) (h i) t := by
      simpa using ((hasDerivAt_id t).mul_const (h i)).const_add (u i)
    simpa [Function.comp_def] using (heatKernel1D_deriv ha (u i + t * h i)).comp t hlin
  have hp := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin 3))) hd
  simp only [smul_eq_mul] at hp
  have hEqVal : (∑ i : Fin 3,
      (∏ j ∈ Finset.univ.erase i, heatKernel1D a (u j + t * h j)) *
        ((-(u i + t * h i) / (2 * a)) * heatKernel1D a (u i + t * h i) * h i)) =
      ∑ i : Fin 3, gradHeatKernel a (u + t • h) i * h i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [gradHeatKernel]
    rw [heatKernel3D_eq_prod_1D ha (u + t • h),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    change (∏ j ∈ Finset.univ.erase i, heatKernel1D a (u j + t * h j)) *
        ((-(u i + t * h i) / (2 * a)) * heatKernel1D a (u i + t * h i) * h i) =
      (-(u i + t * h i) / (2 * a)) *
        (heatKernel1D a (u i + t * h i) * ∏ j ∈ Finset.univ.erase i, heatKernel1D a (u j + t * h j)) * h i
    ring
  rwa [hEqVal] at hp

private lemma hessHeatKernel_hasDerivAt_line {a : ℝ} (ha : 0 < a) (u h : Vec3) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gradHeatKernel a (u + s • h) i)
      (∑ j : Fin 3, hessHeatKernel a (u + t • h) i j * h j) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(u i + s * h i) / (2 * a)) (-(h i) / (2 * a)) t := by
    have hlin : HasDerivAt (fun s : ℝ => u i + s * h i) (h i) t := by
      simpa using ((hasDerivAt_id t).mul_const (h i)).const_add (u i)
    convert (hlin.neg).div_const (2 * a) using 1
  have h2 := gradHeatKernel_hasDerivAt_line ha u h t
  have hprod : HasDerivAt (fun s : ℝ => gradHeatKernel a (u + s • h) i)
      ((-(h i) / (2 * a)) * heatKernel3D a (u + t • h) +
        (-(u i + t * h i) / (2 * a)) * (∑ j : Fin 3, gradHeatKernel a (u + t • h) j * h j)) t :=
    h1.mul h2
  have hEqVal : (-(h i) / (2 * a)) * heatKernel3D a (u + t • h) +
      (-(u i + t * h i) / (2 * a)) * (∑ j : Fin 3, gradHeatKernel a (u + t • h) j * h j) =
      ∑ j : Fin 3, hessHeatKernel a (u + t • h) i j * h j := by
    rw [Finset.mul_sum]
    have hsingle : (-(h i) / (2 * a)) * heatKernel3D a (u + t • h) =
        ∑ j : Fin 3, (if i = j then (-(1 / (2 * a)) * heatKernel3D a (u + t • h)) * h j else 0) := by
      rw [Finset.sum_ite_eq Finset.univ i]; simp; ring
    rw [hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [hessHeatKernel, gradHeatKernel]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ha.ne']; ring
    · simp only [hij, ↓reduceIte, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ha.ne']; ring
  rwa [hEqVal] at hprod

private lemma hessHeatKernel_uniform_bound {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Vec3, ∀ i j : Fin 3, |hessHeatKernel a u i j| ≤ M := by
  obtain ⟨C0, hC0, h0⟩ := heatKernel1D_pow_bound ha 0
  obtain ⟨C1, _hC1, h1⟩ := heatKernel1D_pow_bound ha 1
  obtain ⟨C2, _hC2, h2⟩ := heatKernel1D_pow_bound ha 2
  set B0 : ℝ := max C0 (max C1 C2)
  have hB0 : 0 ≤ B0 := le_trans hC0 (le_max_left _ _)
  have h0' : ∀ t, heatKernel1D a t ≤ B0 := fun t => by
    have := h0 t; simp only [pow_zero, one_mul] at this
    exact le_trans this (le_max_left _ _)
  have h1' : ∀ t, |t| * heatKernel1D a t ≤ B0 := fun t => by
    have := h1 t; simp only [pow_one] at this
    exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2' : ∀ t, |t| ^ 2 * heatKernel1D a t ≤ B0 := fun t =>
    le_trans (h2 t) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨(1 / (4 * a ^ 2) + 1 / (2 * a)) * B0 ^ 3, by positivity, fun u i j => ?_⟩
  dsimp only [hessHeatKernel]
  rw [heatKernel3D_eq_prod_1D ha u, abs_mul, abs_of_pos (Finset.prod_pos fun _ _ => heatKernel1D_pos ha _)]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hcard : (Finset.univ.erase i : Finset (Fin 3)).card = 2 := by simp
    have hprod2 : ∏ k ∈ Finset.univ.erase i, heatKernel1D a (u k) ≤ B0 ^ 2 := by
      simpa [hcard] using prod_le_pow_card_nonneg (Finset.univ.erase i) (fun k => heatKernel1D a (u k)) B0
        (fun k _ => (heatKernel1D_pos ha _).le) (fun k _ => h0' (u k))
    have htri : |(u i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| * heatKernel1D a (u i) ≤
        (1 / (4 * a ^ 2) + 1 / (2 * a)) * B0 := by
      have ht : |(u i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| ≤ (u i) ^ 2 / (4 * a ^ 2) + 1 / (2 * a) := by
        calc |(u i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)|
            ≤ |(u i) ^ 2 / (4 * a ^ 2)| + |1 / (2 * a)| := abs_sub _ _
          _ = (u i) ^ 2 / (4 * a ^ 2) + 1 / (2 * a) := by
              rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      calc |(u i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| * heatKernel1D a (u i)
          ≤ ((u i) ^ 2 / (4 * a ^ 2) + 1 / (2 * a)) * heatKernel1D a (u i) :=
            mul_le_mul_of_nonneg_right ht (heatKernel1D_pos ha _).le
        _ = (1 / (4 * a ^ 2)) * (|u i| ^ 2 * heatKernel1D a (u i)) + (1 / (2 * a)) * heatKernel1D a (u i) := by
            rw [sq_abs]; ring
        _ ≤ (1 / (4 * a ^ 2)) * B0 + (1 / (2 * a)) * B0 := by
            gcongr; exact h2' (u i); exact h0' (u i)
        _ = (1 / (4 * a ^ 2) + 1 / (2 * a)) * B0 := by ring
    calc |(u i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| * (heatKernel1D a (u i) * ∏ k ∈ Finset.univ.erase i, heatKernel1D a (u k))
        = (|(u i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| * heatKernel1D a (u i)) *
            ∏ k ∈ Finset.univ.erase i, heatKernel1D a (u k) := by ring
      _ ≤ ((1 / (4 * a ^ 2) + 1 / (2 * a)) * B0) * B0 ^ 2 :=
          mul_le_mul htri hprod2 (Finset.prod_nonneg fun _ _ => (heatKernel1D_pos ha _).le) (by positivity)
      _ = (1 / (4 * a ^ 2) + 1 / (2 * a)) * B0 ^ 3 := by ring
  · simp only [hij, ↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hcard : ((Finset.univ.erase i).erase j : Finset (Fin 3)).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]; simp
    have hprod1 : ∏ k ∈ (Finset.univ.erase i).erase j, heatKernel1D a (u k) ≤ B0 := by
      simpa [hcard, pow_one] using prod_le_pow_card_nonneg ((Finset.univ.erase i).erase j)
        (fun k => heatKernel1D a (u k)) B0
        (fun k _ => (heatKernel1D_pos ha _).le) (fun k _ => h0' (u k))
    have habs : |(u i * u j) / (4 * a ^ 2)| = (1 / (4 * a ^ 2)) * (|u i| * |u j|) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * a ^ 2)]; ring
    rw [habs]
    have h2prod : (|u i| * heatKernel1D a (u i)) * (|u j| * heatKernel1D a (u j)) ≤ B0 * B0 :=
      mul_le_mul (h1' (u i)) (h1' (u j)) (mul_nonneg (abs_nonneg _) (heatKernel1D_pos ha _).le) hB0
    have h3prod : ((|u i| * heatKernel1D a (u i)) * (|u j| * heatKernel1D a (u j))) *
        ∏ k ∈ (Finset.univ.erase i).erase j, heatKernel1D a (u k) ≤ (B0 * B0) * B0 :=
      mul_le_mul h2prod hprod1 (Finset.prod_nonneg fun _ _ => (heatKernel1D_pos ha _).le) (mul_nonneg hB0 hB0)
    calc (1 / (4 * a ^ 2)) * (|u i| * |u j|) *
          (heatKernel1D a (u i) * (heatKernel1D a (u j) * ∏ k ∈ (Finset.univ.erase i).erase j, heatKernel1D a (u k)))
        = (1 / (4 * a ^ 2)) * (((|u i| * heatKernel1D a (u i)) * (|u j| * heatKernel1D a (u j))) *
            ∏ k ∈ (Finset.univ.erase i).erase j, heatKernel1D a (u k)) := by ring
      _ ≤ (1 / (4 * a ^ 2)) * ((B0 * B0) * B0) := mul_le_mul_of_nonneg_left h3prod (by positivity)
      _ ≤ (1 / (4 * a ^ 2) + 1 / (2 * a)) * B0 ^ 3 := by
          have h1 : B0 * B0 * B0 = B0 ^ 3 := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) < 1 / (2 * a) by positivity]) (by positivity)

private lemma heatKernel3D_taylor2_bound {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u h : Vec3,
      |heatKernel3D a (u + h) - heatKernel3D a u - ∑ i : Fin 3, gradHeatKernel a u i * h i| ≤
        K * ‖h‖ ^ 2 := by
  obtain ⟨M, hM, hHess⟩ := hessHeatKernel_uniform_bound ha
  refine ⟨9 * M, by positivity, fun u h => ?_⟩
  let ψ : ℝ → ℝ := fun s => heatKernel3D a (u + s • h) - heatKernel3D a u -
    s * ∑ i : Fin 3, gradHeatKernel a u i * h i
  have hψd : ∀ s : ℝ, HasDerivAt ψ
      (∑ i : Fin 3, (gradHeatKernel a (u + s • h) i - gradHeatKernel a u i) * h i) s := by
    intro s
    have h1 := (gradHeatKernel_hasDerivAt_line ha u h s).sub_const (heatKernel3D a u)
    have h2 : HasDerivAt (fun t : ℝ => t * ∑ i : Fin 3, gradHeatKernel a u i * h i)
        (∑ i : Fin 3, gradHeatKernel a u i * h i) s := by
      simpa using (hasDerivAt_id s).mul_const (∑ i : Fin 3, gradHeatKernel a u i * h i)
    convert h1.sub h2 using 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hCont : ContinuousOn ψ (Set.Icc 0 1) := fun s _ => (hψd s).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ zero_lt_one hCont (fun s _ => hψd s)
  have hψ1 : ψ 1 - ψ 0 = heatKernel3D a (u + h) - heatKernel3D a u - ∑ i : Fin 3, gradHeatKernel a u i * h i := by
    simp [ψ]
  rw [sub_zero, div_one, hψ1] at hslope
  rw [← hslope]
  have hgi : ∀ i : Fin 3, |gradHeatKernel a (u + c • h) i - gradHeatKernel a u i| ≤ 3 * M * ‖h‖ := by
    intro i
    have hContG : ContinuousOn (fun s : ℝ => gradHeatKernel a (u + s • h) i) (Set.Icc 0 c) :=
      fun s _ => (hessHeatKernel_hasDerivAt_line ha u h i s).continuousAt.continuousWithinAt
    obtain ⟨c', _hc', hslopeG⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => gradHeatKernel a (u + s • h) i)
      (fun s => ∑ j : Fin 3, hessHeatKernel a (u + s • h) i j * h j) hc.1 hContG
      (fun s _ => hessHeatKernel_hasDerivAt_line ha u h i s)
    have hdiff : gradHeatKernel a (u + c • h) i - gradHeatKernel a u i =
        c * ∑ j : Fin 3, hessHeatKernel a (u + c' • h) i j * h j := by
      simp only [zero_smul, add_zero, sub_zero] at hslopeG
      have hm := congrArg (fun z => c * z) hslopeG
      rw [mul_div_cancel₀ _ hc.1.ne'] at hm
      exact hm.symm
    rw [hdiff, abs_mul, abs_of_pos hc.1]
    have hsum : |∑ j : Fin 3, hessHeatKernel a (u + c' • h) i j * h j| ≤ 3 * M * ‖h‖ := by
      calc |∑ j : Fin 3, hessHeatKernel a (u + c' • h) i j * h j|
          ≤ ∑ j : Fin 3, |hessHeatKernel a (u + c' • h) i j * h j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, M * ‖h‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hHess _ i j) (norm_le_pi_norm h j) (abs_nonneg _) hM
        _ = 3 * M * ‖h‖ := by simp; ring
    calc c * |∑ j : Fin 3, hessHeatKernel a (u + c' • h) i j * h j|
        ≤ 1 * (3 * M * ‖h‖) := mul_le_mul hc.2.le hsum (abs_nonneg _) zero_le_one
      _ = 3 * M * ‖h‖ := one_mul _
  calc |∑ i : Fin 3, (gradHeatKernel a (u + c • h) i - gradHeatKernel a u i) * h i|
      ≤ ∑ i : Fin 3, |(gradHeatKernel a (u + c • h) i - gradHeatKernel a u i) * h i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, (3 * M * ‖h‖) * ‖h‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hgi i) (norm_le_pi_norm h i) (abs_nonneg _) (by positivity)
    _ = 9 * M * ‖h‖ ^ 2 := by simp; ring

private lemma gradHeatKernel_uniform_bound {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Vec3, ∀ i : Fin 3, |gradHeatKernel a u i| ≤ M := by
  obtain ⟨C0, hC0, h0⟩ := heatKernel1D_pow_bound ha 0
  obtain ⟨C1, _hC1, h1⟩ := heatKernel1D_pow_bound ha 1
  set B0 : ℝ := max C0 C1
  have hB0 : 0 ≤ B0 := le_trans hC0 (le_max_left _ _)
  refine ⟨(1 / (2 * a)) * B0 ^ 3, by positivity, fun u i => ?_⟩
  dsimp only [gradHeatKernel]
  rw [heatKernel3D_eq_prod_1D ha u, abs_mul, abs_div, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * a),
    abs_of_pos (Finset.prod_pos fun _ _ => heatKernel1D_pos ha _)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h1' : |u i| * heatKernel1D a (u i) ≤ B0 := by
    have := h1 (u i); simp only [pow_one] at this; exact le_trans this (le_max_right _ _)
  have h0' : ∀ t, heatKernel1D a t ≤ B0 := fun t => by
    have := h0 t; simp only [pow_zero, one_mul] at this; exact le_trans this (le_max_left _ _)
  have hcard : (Finset.univ.erase i : Finset (Fin 3)).card = 2 := by simp
  have hprod2 : ∏ k ∈ Finset.univ.erase i, heatKernel1D a (u k) ≤ B0 ^ 2 := by
    simpa [hcard] using prod_le_pow_card_nonneg (Finset.univ.erase i) (fun k => heatKernel1D a (u k)) B0
      (fun k _ => (heatKernel1D_pos ha _).le) (fun k _ => h0' (u k))
  have hmul := mul_le_mul h1' hprod2 (Finset.prod_nonneg fun _ _ => (heatKernel1D_pos ha _).le) hB0
  calc |u i| / (2 * a) * (heatKernel1D a (u i) * ∏ k ∈ Finset.univ.erase i, heatKernel1D a (u k))
      = (1 / (2 * a)) * ((|u i| * heatKernel1D a (u i)) * ∏ k ∈ Finset.univ.erase i, heatKernel1D a (u k)) := by ring
    _ ≤ (1 / (2 * a)) * (B0 * B0 ^ 2) := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (1 / (2 * a)) * B0 ^ 3 := by ring

private lemma gradScalar3D_heatConv3D_eq {a : ℝ} (ha : 0 < a) (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (x : Vec3) (i : Fin 3) :
    gradScalar3D (heatConv3D a φ) x i = ∫ y : Vec3, gradHeatKernel a (sub3 x y) i * φ y := by
  let gVal : Fin 3 → ℝ := fun j => ∫ y : Vec3, gradHeatKernel a (sub3 x y) j * φ y
  let L : Vec3 →L[ℝ] ℝ := ∑ j : Fin 3, gVal j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
  have hL_apply : ∀ h : Vec3, L h = ∑ j : Fin 3, gVal j * h j := fun h => by
    simp [L, Fin.sum_univ_three]
  obtain ⟨K, hK, hTay⟩ := heatKernel3D_taylor2_bound ha
  obtain ⟨Mg, _hMg, hGbnd⟩ := gradHeatKernel_uniform_bound ha
  have hKerCont : Continuous (heatKernel3D a) := by
    unfold heatKernel3D
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_normSq3_sf.neg.div_const _))
  have hIntP : ∀ z : Vec3, Integrable (fun y : Vec3 => heatKernel3D a (sub3 z y) * φ y) volume := fun z => by
    refine (hφ.norm.const_mul ((4 * Real.pi * a) ^ (-((3 : ℝ) / 2)))).mono'
      ((hKerCont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold heatKernel3D; positivity)]
    have hle : heatKernel3D a (sub3 z y) ≤ (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) := by
      unfold heatKernel3D
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (by rw [normSq3_eq_sum_sf]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)))
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hIntG : ∀ j : Fin 3, Integrable (fun y : Vec3 => gradHeatKernel a (sub3 x y) j * φ y) volume := fun j => by
    have hGcont : Continuous (fun y : Vec3 => gradHeatKernel a (sub3 x y) j) := by
      unfold gradHeatKernel
      exact (((continuous_const.sub (continuous_apply j)).neg).div_const (2 * a)).mul
        (hKerCont.comp (continuous_const.sub continuous_id))
    refine (hφ.norm.const_mul Mg).mono' (hGcont.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hGbnd (sub3 x y) j) (abs_nonneg _)
  have hHasF : HasFDerivAt (heatConv3D a φ) L x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    set Ctot : ℝ := K * ∫ y : Vec3, |φ y|
    have hCtot : 0 ≤ Ctot := mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _)
    let δ : ℝ := if Ctot = 0 then 1 else c / (2 * Ctot)
    have hδ : 0 < δ := by
      dsimp [δ]; split_ifs with h0
      · exact zero_lt_one
      · exact div_pos hc (by positivity : 0 < 2 * Ctot)
    filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hSub : heatConv3D a φ (x + h) - heatConv3D a φ x - L h =
        ∫ y : Vec3, (heatKernel3D a (sub3 x y + h) - heatKernel3D a (sub3 x y) -
          ∑ j : Fin 3, gradHeatKernel a (sub3 x y) j * h j) * φ y := by
      unfold heatConv3D
      rw [hL_apply h, ← integral_sub (hIntP (x + h)) (hIntP x)]
      have hDiffInt : Integrable (fun y : Vec3 =>
          heatKernel3D a (sub3 (x + h) y) * φ y - heatKernel3D a (sub3 x y) * φ y) volume :=
        (hIntP (x + h)).sub (hIntP x)
      have hSumInt : Integrable (fun y : Vec3 => (∑ j : Fin 3, gradHeatKernel a (sub3 x y) j * h j) * φ y) volume := by
        have hEq : (fun y : Vec3 => (∑ j : Fin 3, gradHeatKernel a (sub3 x y) j * h j) * φ y) =
            fun y => ∑ j : Fin 3, h j * (gradHeatKernel a (sub3 x y) j * φ y) := by
          funext y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hEq]; exact integrable_finsetSum _ fun j _ => (hIntG j).const_mul _
      have hLh : ∑ j : Fin 3, gVal j * h j =
          ∫ y : Vec3, (∑ j : Fin 3, gradHeatKernel a (sub3 x y) j * h j) * φ y := by
        have hEq : (fun y : Vec3 => (∑ j : Fin 3, gradHeatKernel a (sub3 x y) j * h j) * φ y) =
            fun y => ∑ j : Fin 3, h j * (gradHeatKernel a (sub3 x y) j * φ y) := by
          funext y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hEq, integral_finsetSum _ fun j _ => (hIntG j).const_mul _]
        refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; dsimp [gVal]; ring
      rw [hLh, ← integral_sub hDiffInt hSumInt]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      have hxy : sub3 (x + h) y = sub3 x y + h := by funext k; simp [sub3]; ring
      rw [hxy]; ring
    rw [hSub, Real.norm_eq_abs]
    have hBound : |∫ y : Vec3, (heatKernel3D a (sub3 x y + h) - heatKernel3D a (sub3 x y) -
          ∑ j : Fin 3, gradHeatKernel a (sub3 x y) j * h j) * φ y| ≤ Ctot * ‖h‖ ^ 2 := by
      calc |∫ y : Vec3, (heatKernel3D a (sub3 x y + h) - heatKernel3D a (sub3 x y) -
              ∑ j : Fin 3, gradHeatKernel a (sub3 x y) j * h j) * φ y|
          ≤ ∫ y : Vec3, |(heatKernel3D a (sub3 x y + h) - heatKernel3D a (sub3 x y) -
              ∑ j : Fin 3, gradHeatKernel a (sub3 x y) j * h j) * φ y| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y : Vec3, (K * ‖h‖ ^ 2) * |φ y| := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
              (hφ.norm.const_mul _) (ae_of_all _ fun y => ?_)
            dsimp only
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hTay (sub3 x y) h) (abs_nonneg _)
        _ = Ctot * ‖h‖ ^ 2 := by rw [integral_const_mul]; dsimp [Ctot]; ring
    refine le_trans hBound ?_
    by_cases hC0 : Ctot = 0
    · rw [hC0, zero_mul]; exact mul_nonneg hc.le (norm_nonneg h)
    · have hCpos : 0 < Ctot := lt_of_le_of_ne hCtot (Ne.symm hC0)
      have hlt : ‖h‖ < c / (2 * Ctot) := by simpa [δ, hC0] using hh
      have h1 : Ctot * ‖h‖ ≤ c := by
        have hm := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Ctot)).mp hlt
        linarith
      calc Ctot * ‖h‖ ^ 2 = (Ctot * ‖h‖) * ‖h‖ := by ring
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
  have hfd : fderiv ℝ (heatConv3D a φ) x = L := hHasF.fderiv
  dsimp only [gradScalar3D]
  rw [hfd, hL_apply, Finset.sum_eq_single i]
  · simp [gVal]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma thirdDeriv_bound_1D {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Vec3, ∀ i j k : Fin 3,
      |((if i = j then
          (if j = k then 3 * u i / (4 * a ^ 2) - (u i) ^ 3 / (8 * a ^ 3)
           else (-(u k) / (2 * a)) * ((u i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)))
        else
          (if i = k then (-(u j) / (2 * a)) * ((u i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a))
           else if j = k then (-(u i) / (2 * a)) * ((u j) ^ 2 / (4 * a ^ 2) - 1 / (2 * a))
           else (-(u i * u j * u k) / (8 * a ^ 3)))) * heatKernel3D a u)| ≤ M := by
  obtain ⟨C0, hC0, h0⟩ := heatKernel1D_pow_bound ha 0
  obtain ⟨C1, _hC1, h1⟩ := heatKernel1D_pow_bound ha 1
  obtain ⟨C2, _hC2, h2⟩ := heatKernel1D_pow_bound ha 2
  obtain ⟨C3, _hC3, h3⟩ := heatKernel1D_pow_bound ha 3
  set B : ℝ := max (max C0 C1) (max C2 C3)
  have hB : 0 ≤ B := le_trans hC0 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hb0 : ∀ t, heatKernel1D a t ≤ B := fun t => by
    have := h0 t; simp only [pow_zero, one_mul] at this
    exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
  have hb1 : ∀ t, |t| * heatKernel1D a t ≤ B := fun t => by
    have := h1 t; simp only [pow_one] at this
    exact le_trans this (le_trans (le_max_right _ _) (le_max_left _ _))
  have hb2 : ∀ t, |t| ^ 2 * heatKernel1D a t ≤ B := fun t =>
    le_trans (h2 t) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hb3 : ∀ t, |t| ^ 3 * heatKernel1D a t ≤ B := fun t =>
    le_trans (h3 t) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨(1 / (8 * a ^ 3) + 1 / (a ^ 2)) * B ^ 3, by positivity, fun u i j k => ?_⟩
  rw [heatKernel3D_eq_prod_1D ha u, abs_mul, abs_of_pos (Finset.prod_pos fun _ _ => heatKernel1D_pos ha _)]
  have hprod_all : ∀ s : Finset (Fin 3), ∏ m ∈ s, heatKernel1D a (u m) ≤ B ^ s.card := fun s =>
    prod_le_pow_card_nonneg s (fun m => heatKernel1D a (u m)) B
      (fun m _ => (heatKernel1D_pos ha _).le) (fun m _ => hb0 (u m))
  have h1D_21 : ∀ p q : Fin 3, p ≠ q →
      |(-(u q) / (2 * a)) * ((u p) ^ 2 / (4 * a ^ 2) - 1 / (2 * a))| *
        (∏ m : Fin 3, heatKernel1D a (u m)) ≤ (1 / (8 * a ^ 3) + 1 / (a ^ 2)) * B ^ 3 := by
    intro p q hpq
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
      ← Finset.mul_prod_erase (Finset.univ.erase p) _ (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩),
      abs_mul, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * a)]
    have hc1 : ((Finset.univ.erase p).erase q : Finset (Fin 3)).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩)]; simp
    have hpr : ∏ m ∈ (Finset.univ.erase p).erase q, heatKernel1D a (u m) ≤ B := by
      simpa [hc1, pow_one] using hprod_all ((Finset.univ.erase p).erase q)
    have htri : |(u p) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| * heatKernel1D a (u p) ≤
        (1 / (4 * a ^ 2) + 1 / (2 * a)) * B := by
      have ht : |(u p) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| ≤ (u p) ^ 2 / (4 * a ^ 2) + 1 / (2 * a) := by
        calc |(u p) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)|
            ≤ |(u p) ^ 2 / (4 * a ^ 2)| + |1 / (2 * a)| := abs_sub _ _
          _ = (u p) ^ 2 / (4 * a ^ 2) + 1 / (2 * a) := by
              rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      calc |(u p) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| * heatKernel1D a (u p)
          ≤ ((u p) ^ 2 / (4 * a ^ 2) + 1 / (2 * a)) * heatKernel1D a (u p) :=
            mul_le_mul_of_nonneg_right ht (heatKernel1D_pos ha _).le
        _ = (1 / (4 * a ^ 2)) * (|u p| ^ 2 * heatKernel1D a (u p)) + (1 / (2 * a)) * heatKernel1D a (u p) := by
            rw [sq_abs]; ring
        _ ≤ (1 / (4 * a ^ 2)) * B + (1 / (2 * a)) * B := by gcongr; exact hb2 (u p); exact hb0 (u p)
        _ = (1 / (4 * a ^ 2) + 1 / (2 * a)) * B := by ring
    have h12 : (|(u p) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| * heatKernel1D a (u p)) * (|u q| * heatKernel1D a (u q)) ≤
        ((1 / (4 * a ^ 2) + 1 / (2 * a)) * B) * B :=
      mul_le_mul htri (hb1 (u q)) (mul_nonneg (abs_nonneg _) (heatKernel1D_pos ha _).le) (by positivity)
    have h123 : ((|(u p) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| * heatKernel1D a (u p)) * (|u q| * heatKernel1D a (u q))) *
        ∏ m ∈ (Finset.univ.erase p).erase q, heatKernel1D a (u m) ≤ (((1 / (4 * a ^ 2) + 1 / (2 * a)) * B) * B) * B :=
      mul_le_mul h12 hpr (Finset.prod_nonneg fun _ _ => (heatKernel1D_pos ha _).le) (by positivity)
    calc |u q| / (2 * a) * |(u p) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| *
          (heatKernel1D a (u p) * (heatKernel1D a (u q) * ∏ m ∈ (Finset.univ.erase p).erase q, heatKernel1D a (u m)))
        = (1 / (2 * a)) * (((|(u p) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)| * heatKernel1D a (u p)) *
            (|u q| * heatKernel1D a (u q))) * ∏ m ∈ (Finset.univ.erase p).erase q, heatKernel1D a (u m)) := by ring
      _ ≤ (1 / (2 * a)) * ((((1 / (4 * a ^ 2) + 1 / (2 * a)) * B) * B) * B) :=
          mul_le_mul_of_nonneg_left h123 (by positivity)
      _ ≤ (1 / (8 * a ^ 3) + 1 / (a ^ 2)) * B ^ 3 := by
          have halg : (1 / (2 * a)) * ((((1 / (4 * a ^ 2) + 1 / (2 * a)) * B) * B) * B) =
              (1 / (8 * a ^ 3) + 1 / (4 * a ^ 2)) * B ^ 3 := by field_simp [ha.ne']; ring
          rw [halg]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h4 : 1 / (4 * a ^ 2) ≤ 1 / (a ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos ha]
          linarith
  split_ifs with hij hjk hik hjk2
  · subst hij; subst hjk
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hc2 : (Finset.univ.erase i : Finset (Fin 3)).card = 2 := by simp
    have hpr : ∏ m ∈ Finset.univ.erase i, heatKernel1D a (u m) ≤ B ^ 2 := by
      simpa [hc2] using hprod_all (Finset.univ.erase i)
    have htri : |3 * u i / (4 * a ^ 2) - (u i) ^ 3 / (8 * a ^ 3)| * heatKernel1D a (u i) ≤
        (1 / (8 * a ^ 3) + 1 / (a ^ 2)) * B := by
      have ht : |3 * u i / (4 * a ^ 2) - (u i) ^ 3 / (8 * a ^ 3)| ≤
          (3 / (4 * a ^ 2)) * |u i| + (1 / (8 * a ^ 3)) * |u i| ^ 3 := by
        calc |3 * u i / (4 * a ^ 2) - (u i) ^ 3 / (8 * a ^ 3)|
            ≤ |3 * u i / (4 * a ^ 2)| + |(u i) ^ 3 / (8 * a ^ 3)| := abs_sub _ _
          _ = (3 / (4 * a ^ 2)) * |u i| + (1 / (8 * a ^ 3)) * |u i| ^ 3 := by
              rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
                abs_of_pos (by positivity : (0 : ℝ) < 4 * a ^ 2),
                abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 8 * a ^ 3)]; ring
      calc |3 * u i / (4 * a ^ 2) - (u i) ^ 3 / (8 * a ^ 3)| * heatKernel1D a (u i)
          ≤ ((3 / (4 * a ^ 2)) * |u i| + (1 / (8 * a ^ 3)) * |u i| ^ 3) * heatKernel1D a (u i) :=
            mul_le_mul_of_nonneg_right ht (heatKernel1D_pos ha _).le
        _ = (3 / (4 * a ^ 2)) * (|u i| * heatKernel1D a (u i)) +
            (1 / (8 * a ^ 3)) * (|u i| ^ 3 * heatKernel1D a (u i)) := by ring
        _ ≤ (3 / (4 * a ^ 2)) * B + (1 / (8 * a ^ 3)) * B := by gcongr; exact hb1 (u i); exact hb3 (u i)
        _ ≤ (1 / (8 * a ^ 3) + 1 / (a ^ 2)) * B := by
            have h34 : 3 / (4 * a ^ 2) ≤ 1 / (a ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos ha]
            nlinarith
    calc |3 * u i / (4 * a ^ 2) - (u i) ^ 3 / (8 * a ^ 3)| *
          (heatKernel1D a (u i) * ∏ m ∈ Finset.univ.erase i, heatKernel1D a (u m))
        = (|3 * u i / (4 * a ^ 2) - (u i) ^ 3 / (8 * a ^ 3)| * heatKernel1D a (u i)) *
            ∏ m ∈ Finset.univ.erase i, heatKernel1D a (u m) := by ring
      _ ≤ ((1 / (8 * a ^ 3) + 1 / (a ^ 2)) * B) * B ^ 2 :=
          mul_le_mul htri hpr (Finset.prod_nonneg fun _ _ => (heatKernel1D_pos ha _).le) (by positivity)
      _ = (1 / (8 * a ^ 3) + 1 / (a ^ 2)) * B ^ 3 := by ring
  · subst hij; exact h1D_21 i k hjk
  · subst hik; exact h1D_21 i j hij
  · subst hjk2; exact h1D_21 j i (Ne.symm hij)
  · have hsp : (∏ m : Fin 3, heatKernel1D a (u m)) =
        heatKernel1D a (u i) * heatKernel1D a (u j) * heatKernel1D a (u k) := by
      have hcard : ({i, j, k} : Finset (Fin 3)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
          Finset.card_insert_of_notMem (by simp [hjk2]), Finset.card_singleton]
      have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, k} :=
        (Finset.eq_univ_of_card _ (by simpa using hcard)).symm
      rw [huniv, Finset.prod_insert (by simp [hij, hik]),
        Finset.prod_insert (by simp [hjk2]), Finset.prod_singleton]; ring
    rw [hsp, abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * a ^ 3)]
    have h12 : (|u i| * heatKernel1D a (u i)) * (|u j| * heatKernel1D a (u j)) ≤ B * B :=
      mul_le_mul (hb1 (u i)) (hb1 (u j)) (mul_nonneg (abs_nonneg _) (heatKernel1D_pos ha _).le) hB
    have h123 : ((|u i| * heatKernel1D a (u i)) * (|u j| * heatKernel1D a (u j))) * (|u k| * heatKernel1D a (u k)) ≤
        (B * B) * B :=
      mul_le_mul h12 (hb1 (u k)) (mul_nonneg (abs_nonneg _) (heatKernel1D_pos ha _).le) (mul_nonneg hB hB)
    calc |u i| * |u j| * |u k| / (8 * a ^ 3) * (heatKernel1D a (u i) * heatKernel1D a (u j) * heatKernel1D a (u k))
        = (1 / (8 * a ^ 3)) * (((|u i| * heatKernel1D a (u i)) * (|u j| * heatKernel1D a (u j))) *
            (|u k| * heatKernel1D a (u k))) := by ring
      _ ≤ (1 / (8 * a ^ 3)) * ((B * B) * B) := mul_le_mul_of_nonneg_left h123 (by positivity)
      _ ≤ (1 / (8 * a ^ 3) + 1 / (a ^ 2)) * B ^ 3 := by
          have h1 : B * B * B = B ^ 3 := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) < 1 / (a ^ 2) by positivity]) (by positivity)

private lemma gradHeatKernel_taylor2_bound {a : ℝ} (ha : 0 < a) (i : Fin 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u h : Vec3,
      |gradHeatKernel a (u + h) i - gradHeatKernel a u i - ∑ j : Fin 3, hessHeatKernel a u i j * h j| ≤
        K * ‖h‖ ^ 2 := by
  obtain ⟨M3, hM3, hThird⟩ := thirdDeriv_bound_1D ha
  refine ⟨9 * M3, by positivity, fun u h => ?_⟩
  let ψ : ℝ → ℝ := fun s => gradHeatKernel a (u + s • h) i - gradHeatKernel a u i -
    s * ∑ j : Fin 3, hessHeatKernel a u i j * h j
  have hψd : ∀ s : ℝ, HasDerivAt ψ
      (∑ j : Fin 3, (hessHeatKernel a (u + s • h) i j - hessHeatKernel a u i j) * h j) s := by
    intro s
    have h1 := (hessHeatKernel_hasDerivAt_line ha u h i s).sub_const (gradHeatKernel a u i)
    have h2 : HasDerivAt (fun t : ℝ => t * ∑ j : Fin 3, hessHeatKernel a u i j * h j)
        (∑ j : Fin 3, hessHeatKernel a u i j * h j) s := by
      simpa using (hasDerivAt_id s).mul_const (∑ j : Fin 3, hessHeatKernel a u i j * h j)
    convert h1.sub h2 using 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hCont : ContinuousOn ψ (Set.Icc 0 1) := fun s _ => (hψd s).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ zero_lt_one hCont (fun s _ => hψd s)
  have hψ1 : ψ 1 - ψ 0 = gradHeatKernel a (u + h) i - gradHeatKernel a u i - ∑ j : Fin 3, hessHeatKernel a u i j * h j := by
    simp [ψ]
  rw [sub_zero, div_one, hψ1] at hslope
  rw [← hslope]
  have hHessLine : ∀ j : Fin 3, ∀ s : ℝ,
      HasDerivAt (fun t : ℝ => hessHeatKernel a (u + t • h) i j)
        (∑ k : Fin 3, ((if i = j then
          (if j = k then 3 * (u + s • h) i / (4 * a ^ 2) - ((u + s • h) i) ^ 3 / (8 * a ^ 3)
           else (-((u + s • h) k) / (2 * a)) * (((u + s • h) i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)))
        else
          (if i = k then (-((u + s • h) j) / (2 * a)) * (((u + s • h) i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a))
           else if j = k then (-((u + s • h) i) / (2 * a)) * (((u + s • h) j) ^ 2 / (4 * a ^ 2) - 1 / (2 * a))
           else (-((u + s • h) i * (u + s • h) j * (u + s • h) k) / (8 * a ^ 3)))) *
          heatKernel3D a (u + s • h)) * h k) s := by
    intro j s
    dsimp only [hessHeatKernel]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have h1 : HasDerivAt (fun t : ℝ => (u i + t * h i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a))
          ((u i + s * h i) / (2 * a ^ 2) * h i) s := by
        have hlin : HasDerivAt (fun t : ℝ => u i + t * h i) (h i) s := by
          simpa using ((hasDerivAt_id s).mul_const (h i)).const_add (u i)
        convert (((hlin.pow 2).div_const (4 * a ^ 2)).sub_const (1 / (2 * a))) using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [ha.ne']; ring
      have hprod := h1.mul (gradHeatKernel_hasDerivAt_line ha u h s)
      convert hprod using 1
      rw [Finset.mul_sum]
      have hsingle : (u i + s * h i) / (2 * a ^ 2) * h i * heatKernel3D a (u + s • h) =
          ∑ k : Fin 3, (if i = k then (u i + s * h i) / (2 * a ^ 2) * heatKernel3D a (u + s • h) * h k else 0) := by
        rw [Finset.sum_ite_eq Finset.univ i]; simp; ring
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [gradHeatKernel]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [ha.ne']; ring
      · simp only [hik, ↓reduceIte, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [ha.ne']
    · simp only [hij, ↓reduceIte]
      have h1 : HasDerivAt (fun t : ℝ => (u i + t * h i) * (u j + t * h j) / (4 * a ^ 2))
          ((h i * (u j + s * h j) + (u i + s * h i) * h j) / (4 * a ^ 2)) s := by
        have hi : HasDerivAt (fun t : ℝ => u i + t * h i) (h i) s := by
          simpa using ((hasDerivAt_id s).mul_const (h i)).const_add (u i)
        have hj : HasDerivAt (fun t : ℝ => u j + t * h j) (h j) s := by
          simpa using ((hasDerivAt_id s).mul_const (h j)).const_add (u j)
        exact (hi.mul hj).div_const (4 * a ^ 2)
      have hprod := h1.mul (gradHeatKernel_hasDerivAt_line ha u h s)
      convert hprod using 1
      rw [Finset.mul_sum]
      have htwo : (h i * (u j + s * h j) + (u i + s * h i) * h j) / (4 * a ^ 2) * heatKernel3D a (u + s • h) =
          ∑ k : Fin 3, (if i = k then (u j + s * h j) / (4 * a ^ 2) * heatKernel3D a (u + s • h) * h k
            else if j = k then (u i + s * h i) / (4 * a ^ 2) * heatKernel3D a (u + s • h) * h k else 0) := by
        have hsplit : (∑ k : Fin 3, (if i = k then (u j + s * h j) / (4 * a ^ 2) * heatKernel3D a (u + s • h) * h k
            else if j = k then (u i + s * h i) / (4 * a ^ 2) * heatKernel3D a (u + s • h) * h k else 0)) =
            (∑ k : Fin 3, if i = k then (u j + s * h j) / (4 * a ^ 2) * heatKernel3D a (u + s • h) * h k else 0) +
            (∑ k : Fin 3, if j = k then (u i + s * h i) / (4 * a ^ 2) * heatKernel3D a (u + s • h) * h k else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hik : i = k
          · subst hik; simp [Ne.symm hij]
          · simp [hik]
        rw [hsplit, Finset.sum_ite_eq Finset.univ i, Finset.sum_ite_eq Finset.univ j]
        simp; ring
      rw [htwo, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [gradHeatKernel]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [ha.ne']; ring
      · by_cases hjk : j = k
        · subst hjk; simp only [hik, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [ha.ne']; ring
        · simp only [hik, hjk, ↓reduceIte, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [ha.ne']; ring
  have hhj : ∀ j : Fin 3, |hessHeatKernel a (u + c • h) i j - hessHeatKernel a u i j| ≤ 3 * M3 * ‖h‖ := by
    intro j
    have hContH : ContinuousOn (fun s : ℝ => hessHeatKernel a (u + s • h) i j) (Set.Icc 0 c) :=
      fun s _ => (hHessLine j s).continuousAt.continuousWithinAt
    obtain ⟨c', _hc', hslopeH⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => hessHeatKernel a (u + s • h) i j)
      _ hc.1 hContH (fun s _ => hHessLine j s)
    have hdiff : hessHeatKernel a (u + c • h) i j - hessHeatKernel a u i j =
        c * ∑ k : Fin 3, ((if i = j then
          (if j = k then 3 * (u + c' • h) i / (4 * a ^ 2) - ((u + c' • h) i) ^ 3 / (8 * a ^ 3)
           else (-((u + c' • h) k) / (2 * a)) * (((u + c' • h) i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)))
        else
          (if i = k then (-((u + c' • h) j) / (2 * a)) * (((u + c' • h) i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a))
           else if j = k then (-((u + c' • h) i) / (2 * a)) * (((u + c' • h) j) ^ 2 / (4 * a ^ 2) - 1 / (2 * a))
           else (-((u + c' • h) i * (u + c' • h) j * (u + c' • h) k) / (8 * a ^ 3)))) *
          heatKernel3D a (u + c' • h)) * h k := by
      simp only [zero_smul, add_zero, sub_zero] at hslopeH
      have hm := congrArg (fun z => c * z) hslopeH
      rw [mul_div_cancel₀ _ hc.1.ne'] at hm
      exact hm.symm
    rw [hdiff, abs_mul, abs_of_pos hc.1]
    have hsum : |∑ k : Fin 3, ((if i = j then
          (if j = k then 3 * (u + c' • h) i / (4 * a ^ 2) - ((u + c' • h) i) ^ 3 / (8 * a ^ 3)
           else (-((u + c' • h) k) / (2 * a)) * (((u + c' • h) i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)))
        else
          (if i = k then (-((u + c' • h) j) / (2 * a)) * (((u + c' • h) i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a))
           else if j = k then (-((u + c' • h) i) / (2 * a)) * (((u + c' • h) j) ^ 2 / (4 * a ^ 2) - 1 / (2 * a))
           else (-((u + c' • h) i * (u + c' • h) j * (u + c' • h) k) / (8 * a ^ 3)))) *
          heatKernel3D a (u + c' • h)) * h k| ≤ 3 * M3 * ‖h‖ := by
      calc _ ≤ ∑ k : Fin 3, |_ * h k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 3, M3 * ‖h‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hThird (u + c' • h) i j k) (norm_le_pi_norm h k) (abs_nonneg _) hM3
        _ = 3 * M3 * ‖h‖ := by simp; ring
    calc c * _ ≤ 1 * (3 * M3 * ‖h‖) := mul_le_mul hc.2.le hsum (abs_nonneg _) zero_le_one
      _ = 3 * M3 * ‖h‖ := one_mul _
  calc |∑ j : Fin 3, (hessHeatKernel a (u + c • h) i j - hessHeatKernel a u i j) * h j|
      ≤ ∑ j : Fin 3, |(hessHeatKernel a (u + c • h) i j - hessHeatKernel a u i j) * h j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, (3 * M3 * ‖h‖) * ‖h‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hhj j) (norm_le_pi_norm h j) (abs_nonneg _) (by positivity)
    _ = 9 * M3 * ‖h‖ ^ 2 := by simp; ring

private lemma laplacian3D_heatConv3D_eq {a : ℝ} (ha : 0 < a) (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (x : Vec3) :
    laplacian3D (heatConv3D a φ) x = ∫ y : Vec3, laplacianHeatKernel a (sub3 x y) * φ y := by
  obtain ⟨Mh, _hMh, hHbnd⟩ := hessHeatKernel_uniform_bound ha
  obtain ⟨Mg, _hMg, hGbnd⟩ := gradHeatKernel_uniform_bound ha
  have hKerCont : Continuous (heatKernel3D a) := by
    unfold heatKernel3D
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_normSq3_sf.neg.div_const _))
  have hIntH : ∀ (i j : Fin 3), Integrable (fun y : Vec3 => hessHeatKernel a (sub3 x y) i j * φ y) volume :=
    fun i j => by
      have hHcont : Continuous (fun y : Vec3 => hessHeatKernel a (sub3 x y) i j) := by
        unfold hessHeatKernel
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          exact ((((continuous_const.sub (continuous_apply i)).pow 2).div_const (4 * a ^ 2)).sub continuous_const).mul
            (hKerCont.comp (continuous_const.sub continuous_id))
        · simp only [hij, ↓reduceIte]
          exact (((continuous_const.sub (continuous_apply i)).mul
            (continuous_const.sub (continuous_apply j))).div_const (4 * a ^ 2)).mul
            (hKerCont.comp (continuous_const.sub continuous_id))
      refine (hφ.norm.const_mul Mh).mono' (hHcont.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hHbnd (sub3 x y) i j) (abs_nonneg _)
  have hEach : ∀ i : Fin 3,
      fderiv ℝ (fun z => gradScalar3D (heatConv3D a φ) z i) x (Pi.single i (1 : ℝ)) =
        ∫ y : Vec3, hessHeatKernel a (sub3 x y) i i * φ y := by
    intro i
    let hVal : Fin 3 → ℝ := fun j => ∫ y : Vec3, hessHeatKernel a (sub3 x y) i j * φ y
    let L : Vec3 →L[ℝ] ℝ := ∑ j : Fin 3, hVal j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
    have hL_apply : ∀ h : Vec3, L h = ∑ j : Fin 3, hVal j * h j := fun h => by
      simp [L, Fin.sum_univ_three]
    obtain ⟨K, hK, hTay⟩ := gradHeatKernel_taylor2_bound ha i
    have hIntG : ∀ z : Vec3, Integrable (fun y : Vec3 => gradHeatKernel a (sub3 z y) i * φ y) volume := fun z => by
      have hGcont : Continuous (fun y : Vec3 => gradHeatKernel a (sub3 z y) i) := by
        unfold gradHeatKernel
        exact (((continuous_const.sub (continuous_apply i)).neg).div_const (2 * a)).mul
          (hKerCont.comp (continuous_const.sub continuous_id))
      refine (hφ.norm.const_mul Mg).mono' (hGcont.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hGbnd (sub3 z y) i) (abs_nonneg _)
    have hHasF : HasFDerivAt (fun z => gradScalar3D (heatConv3D a φ) z i) L x := by
      have hEqFn : (fun z => gradScalar3D (heatConv3D a φ) z i) =
          fun z => ∫ y : Vec3, gradHeatKernel a (sub3 z y) i * φ y :=
        funext fun z => gradScalar3D_heatConv3D_eq ha φ hφ z i
      rw [hEqFn, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      set Ctot : ℝ := K * ∫ y : Vec3, |φ y|
      have hCtot : 0 ≤ Ctot := mul_nonneg hK (integral_nonneg fun _ => abs_nonneg _)
      let δ : ℝ := if Ctot = 0 then 1 else c / (2 * Ctot)
      have hδ : 0 < δ := by
        dsimp [δ]; split_ifs with h0
        · exact zero_lt_one
        · exact div_pos hc (by positivity : 0 < 2 * Ctot)
      filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hδ] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hSub : (∫ y : Vec3, gradHeatKernel a (sub3 (x + h) y) i * φ y) -
            (∫ y : Vec3, gradHeatKernel a (sub3 x y) i * φ y) - L h =
          ∫ y : Vec3, (gradHeatKernel a (sub3 x y + h) i - gradHeatKernel a (sub3 x y) i -
            ∑ j : Fin 3, hessHeatKernel a (sub3 x y) i j * h j) * φ y := by
        rw [hL_apply h, ← integral_sub (hIntG (x + h)) (hIntG x)]
        have hDiffInt : Integrable (fun y : Vec3 =>
            gradHeatKernel a (sub3 (x + h) y) i * φ y - gradHeatKernel a (sub3 x y) i * φ y) volume :=
          (hIntG (x + h)).sub (hIntG x)
        have hSumInt : Integrable (fun y : Vec3 => (∑ j : Fin 3, hessHeatKernel a (sub3 x y) i j * h j) * φ y) volume := by
          have hEq : (fun y : Vec3 => (∑ j : Fin 3, hessHeatKernel a (sub3 x y) i j * h j) * φ y) =
              fun y => ∑ j : Fin 3, h j * (hessHeatKernel a (sub3 x y) i j * φ y) := by
            funext y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hEq]; exact integrable_finsetSum _ fun j _ => (hIntH i j).const_mul _
        have hLh : ∑ j : Fin 3, hVal j * h j =
            ∫ y : Vec3, (∑ j : Fin 3, hessHeatKernel a (sub3 x y) i j * h j) * φ y := by
          have hEq : (fun y : Vec3 => (∑ j : Fin 3, hessHeatKernel a (sub3 x y) i j * h j) * φ y) =
              fun y => ∑ j : Fin 3, h j * (hessHeatKernel a (sub3 x y) i j * φ y) := by
            funext y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
          rw [hEq, integral_finsetSum _ fun j _ => (hIntH i j).const_mul _]
          refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; dsimp [hVal]; ring
        rw [hLh, ← integral_sub hDiffInt hSumInt]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        have hxy : sub3 (x + h) y = sub3 x y + h := by funext k; simp [sub3]; ring
        rw [hxy]; ring
      rw [hSub, Real.norm_eq_abs]
      have hBound : |∫ y : Vec3, (gradHeatKernel a (sub3 x y + h) i - gradHeatKernel a (sub3 x y) i -
            ∑ j : Fin 3, hessHeatKernel a (sub3 x y) i j * h j) * φ y| ≤ Ctot * ‖h‖ ^ 2 := by
        calc _ ≤ ∫ y : Vec3, |(gradHeatKernel a (sub3 x y + h) i - gradHeatKernel a (sub3 x y) i -
                ∑ j : Fin 3, hessHeatKernel a (sub3 x y) i j * h j) * φ y| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y : Vec3, (K * ‖h‖ ^ 2) * |φ y| := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (hφ.norm.const_mul _) (ae_of_all _ fun y => ?_)
              dsimp only
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hTay (sub3 x y) h) (abs_nonneg _)
          _ = Ctot * ‖h‖ ^ 2 := by rw [integral_const_mul]; dsimp [Ctot]; ring
      refine le_trans hBound ?_
      by_cases hC0 : Ctot = 0
      · rw [hC0, zero_mul]; exact mul_nonneg hc.le (norm_nonneg h)
      · have hCpos : 0 < Ctot := lt_of_le_of_ne hCtot (Ne.symm hC0)
        have hlt : ‖h‖ < c / (2 * Ctot) := by simpa [δ, hC0] using hh
        have h1 : Ctot * ‖h‖ ≤ c := by
          have hm := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Ctot)).mp hlt
          linarith
        calc Ctot * ‖h‖ ^ 2 = (Ctot * ‖h‖) * ‖h‖ := by ring
          _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
    rw [hHasF.fderiv, hL_apply, Finset.sum_eq_single i]
    · simp [hVal]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  unfold laplacian3D
  simp_rw [hEach]
  rw [← integral_finsetSum _ fun i _ => hIntH i i]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [laplacianHeatKernel_eq_sum_diag, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by simp [hessHeatKernel]

/-! ### Overlap integrals of one-dimensional Gaussian kernels, and Plancherel's formulas for the gradient and the Laplacian -/

private lemma heatKernel1D_overlap_const {a : ℝ} (ha : 0 < a) :
    (4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.sqrt (Real.pi / (1 / (2 * a))) =
      (4 * Real.pi * (2 * a)) ^ (-((1 : ℝ) / 2)) := by
  have harg : Real.pi / (1 / (2 * a)) = (4 * Real.pi * a) / 2 := by field_simp [ha.ne']; ring
  rw [harg, Real.rpow_neg_one, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity),
    show 4 * Real.pi * (2 * a) = 2 * (4 * Real.pi * a) by ring,
    Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow (by positivity) (by positivity)]
  have h1 : (4 * Real.pi * a) ^ ((1 : ℝ) / 2) * (4 * Real.pi * a) ^ ((1 : ℝ) / 2) = 4 * Real.pi * a := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have h4 : (4 * Real.pi * a) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp [h2, h4]; linarith

private lemma heatKernel1D_overlap_0 {a : ℝ} (ha : 0 < a) (y z : ℝ) :
    Integrable (fun x : ℝ => heatKernel1D a (x - y) * heatKernel1D a (x - z)) volume ∧
    (∫ x : ℝ, heatKernel1D a (x - y) * heatKernel1D a (x - z)) = heatKernel1D (2 * a) (y - z) := by
  have hFactor : ∀ x : ℝ, heatKernel1D a (x - y) * heatKernel1D a (x - z) =
      ((4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.exp (-((y - z) ^ 2) / (8 * a))) *
        Real.exp (-((1 / (2 * a)) * (x - (y + z) / 2) ^ 2)) := by
    intro x; unfold heatKernel1D
    have hpow : (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) =
        (4 * Real.pi * a) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
    have hexp : Real.exp (-((x - y) ^ 2) / (4 * a)) * Real.exp (-((x - z) ^ 2) / (4 * a)) =
        Real.exp (-((y - z) ^ 2) / (8 * a)) * Real.exp (-((1 / (2 * a)) * (x - (y + z) / 2) ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
    calc (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * Real.exp (-((x - y) ^ 2) / (4 * a)) *
          ((4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * Real.exp (-((x - z) ^ 2) / (4 * a)))
        = ((4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * (4 * Real.pi * a) ^ (-((1 : ℝ) / 2))) *
          (Real.exp (-((x - y) ^ 2) / (4 * a)) * Real.exp (-((x - z) ^ 2) / (4 * a))) := by ring
      _ = _ := by rw [hpow, hexp]; ring
  have hBase := integrable_exp_neg_c_sq (by positivity : (0 : ℝ) < 1 / (2 * a))
  have hShift : Integrable (fun x : ℝ => Real.exp (-((1 / (2 * a)) * (x - (y + z) / 2) ^ 2))) volume :=
    hBase.comp_sub_right ((y + z) / 2)
  rw [show (fun x : ℝ => heatKernel1D a (x - y) * heatKernel1D a (x - z)) = _ from funext hFactor]
  refine ⟨hShift.const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (f := fun w : ℝ => Real.exp (-((1 / (2 * a)) * w ^ 2)))]
  have hG : (∫ w : ℝ, Real.exp (-((1 / (2 * a)) * w ^ 2))) = Real.sqrt (Real.pi / (1 / (2 * a))) := by
    simpa [neg_mul] using integral_gaussian (1 / (2 * a))
  rw [hG]
  unfold heatKernel1D
  calc (4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.exp (-((y - z) ^ 2) / (8 * a)) * Real.sqrt (Real.pi / (1 / (2 * a)))
      = ((4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.sqrt (Real.pi / (1 / (2 * a)))) * Real.exp (-((y - z) ^ 2) / (8 * a)) := by ring
    _ = (4 * Real.pi * (2 * a)) ^ (-((1 : ℝ) / 2)) * Real.exp (-((y - z) ^ 2) / (4 * (2 * a))) := by
        rw [heatKernel1D_overlap_const ha, show 4 * (2 * a) = 8 * a by ring]

private lemma heatKernel1D_overlap_11 {a : ℝ} (ha : 0 < a) (y z : ℝ) :
    Integrable (fun x : ℝ => (-(x - y) / (2 * a)) * heatKernel1D a (x - y) *
      ((-(x - z) / (2 * a)) * heatKernel1D a (x - z))) volume ∧
    (∫ x : ℝ, (-(x - y) / (2 * a)) * heatKernel1D a (x - y) *
      ((-(x - z) / (2 * a)) * heatKernel1D a (x - z))) =
      (1 / (4 * a) - (y - z) ^ 2 / (16 * a ^ 2)) * heatKernel1D (2 * a) (y - z) := by
  set h : ℝ := y - z
  set m : ℝ := (y + z) / 2
  set C0 : ℝ := (4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.exp (-(h ^ 2) / (8 * a))
  have hc : 0 < 1 / (2 * a) := by positivity
  have hFac : ∀ x : ℝ,
      (-(x - y) / (2 * a)) * heatKernel1D a (x - y) *
        ((-(x - z) / (2 * a)) * heatKernel1D a (x - z)) =
      (C0 / (4 * a ^ 2)) * (((x - m) ^ 2 - h ^ 2 / 4) * Real.exp (-((1 / (2 * a)) * (x - m) ^ 2))) := by
    intro x
    have hP : heatKernel1D a (x - y) * heatKernel1D a (x - z) =
        C0 * Real.exp (-((1 / (2 * a)) * (x - m) ^ 2)) := by
      unfold heatKernel1D; dsimp [C0, h, m]
      have hpow : (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) =
          (4 * Real.pi * a) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
      have hexp : Real.exp (-((x - y) ^ 2) / (4 * a)) * Real.exp (-((x - z) ^ 2) / (4 * a)) =
          Real.exp (-((y - z) ^ 2) / (8 * a)) * Real.exp (-((1 / (2 * a)) * (x - (y + z) / 2) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
      calc (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * Real.exp (-((x - y) ^ 2) / (4 * a)) *
            ((4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * Real.exp (-((x - z) ^ 2) / (4 * a)))
          = ((4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * (4 * Real.pi * a) ^ (-((1 : ℝ) / 2))) *
            (Real.exp (-((x - y) ^ 2) / (4 * a)) * Real.exp (-((x - z) ^ 2) / (4 * a))) := by ring
        _ = _ := by rw [hpow, hexp]; ring
    have hxy : (x - y) * (x - z) = (x - m) ^ 2 - h ^ 2 / 4 := by dsimp [h, m]; ring
    calc (-(x - y) / (2 * a)) * heatKernel1D a (x - y) * ((-(x - z) / (2 * a)) * heatKernel1D a (x - z))
        = ((x - y) * (x - z) / (4 * a ^ 2)) * (heatKernel1D a (x - y) * heatKernel1D a (x - z)) := by ring
      _ = (((x - m) ^ 2 - h ^ 2 / 4) / (4 * a ^ 2)) * (C0 * Real.exp (-((1 / (2 * a)) * (x - m) ^ 2))) := by
          rw [hxy, hP]
      _ = _ := by ring
  have hI2 := integrable_pow_mul_exp_neg_sq hc 2
  have hI0 := integrable_exp_neg_c_sq hc
  have hBaseEq : (fun w : ℝ => (w ^ 2 - h ^ 2 / 4) * Real.exp (-((1 / (2 * a)) * w ^ 2))) =
      fun w => w ^ 2 * Real.exp (-((1 / (2 * a)) * w ^ 2)) - (h ^ 2 / 4) * Real.exp (-((1 / (2 * a)) * w ^ 2)) := by
    funext w; ring
  have hBase : Integrable (fun w : ℝ => (w ^ 2 - h ^ 2 / 4) * Real.exp (-((1 / (2 * a)) * w ^ 2))) volume := by
    rw [hBaseEq]; exact hI2.sub (hI0.const_mul _)
  rw [show (fun x : ℝ => (-(x - y) / (2 * a)) * heatKernel1D a (x - y) *
        ((-(x - z) / (2 * a)) * heatKernel1D a (x - z))) = _ from funext hFac]
  refine ⟨(hBase.comp_sub_right m).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (f := fun w : ℝ => (w ^ 2 - h ^ 2 / 4) * Real.exp (-((1 / (2 * a)) * w ^ 2))),
    hBaseEq, integral_sub hI2 (hI0.const_mul _), integral_const_mul, integral_sq_mul_exp_neg_sq hc]
  have hG0 : (∫ w : ℝ, Real.exp (-((1 / (2 * a)) * w ^ 2))) = Real.sqrt (Real.pi / (1 / (2 * a))) := by
    simpa [neg_mul] using integral_gaussian (1 / (2 * a))
  rw [hG0]
  have hP2a : C0 * Real.sqrt (Real.pi / (1 / (2 * a))) = heatKernel1D (2 * a) h := by
    dsimp [C0]; unfold heatKernel1D
    calc (4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.exp (-(h ^ 2) / (8 * a)) * Real.sqrt (Real.pi / (1 / (2 * a)))
        = ((4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.sqrt (Real.pi / (1 / (2 * a)))) * Real.exp (-(h ^ 2) / (8 * a)) := by ring
      _ = (4 * Real.pi * (2 * a)) ^ (-((1 : ℝ) / 2)) * Real.exp (-(h ^ 2) / (4 * (2 * a))) := by
          rw [heatKernel1D_overlap_const ha, show 4 * (2 * a) = 8 * a by ring]
  have hcoeff : 1 / (2 * (1 / (2 * a))) = a := by field_simp [ha.ne']
  rw [hcoeff, ← hP2a]; field_simp [ha.ne']; ring

private lemma heatKernel1D_overlap_20 {a : ℝ} (ha : 0 < a) (y z : ℝ) :
    Integrable (fun x : ℝ => ((x - y) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - y) *
      heatKernel1D a (x - z)) volume ∧
    (∫ x : ℝ, ((x - y) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - y) *
      heatKernel1D a (x - z)) =
      -(1 / (4 * a) - (y - z) ^ 2 / (16 * a ^ 2)) * heatKernel1D (2 * a) (y - z) := by
  set h : ℝ := y - z
  set m : ℝ := (y + z) / 2
  set C0 : ℝ := (4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.exp (-(h ^ 2) / (8 * a))
  have hc : 0 < 1 / (2 * a) := by positivity
  have hFac : ∀ x : ℝ,
      ((x - y) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - y) * heatKernel1D a (x - z) =
      (C0 / (4 * a ^ 2)) * (((x - m) ^ 2 - h * (x - m) + (h ^ 2 / 4 - 2 * a)) *
        Real.exp (-((1 / (2 * a)) * (x - m) ^ 2))) := by
    intro x
    have hP : heatKernel1D a (x - y) * heatKernel1D a (x - z) =
        C0 * Real.exp (-((1 / (2 * a)) * (x - m) ^ 2)) := by
      unfold heatKernel1D; dsimp [C0, h, m]
      have hpow : (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) =
          (4 * Real.pi * a) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
      have hexp : Real.exp (-((x - y) ^ 2) / (4 * a)) * Real.exp (-((x - z) ^ 2) / (4 * a)) =
          Real.exp (-((y - z) ^ 2) / (8 * a)) * Real.exp (-((1 / (2 * a)) * (x - (y + z) / 2) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
      calc (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * Real.exp (-((x - y) ^ 2) / (4 * a)) *
            ((4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * Real.exp (-((x - z) ^ 2) / (4 * a)))
          = ((4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * (4 * Real.pi * a) ^ (-((1 : ℝ) / 2))) *
            (Real.exp (-((x - y) ^ 2) / (4 * a)) * Real.exp (-((x - z) ^ 2) / (4 * a))) := by ring
        _ = _ := by rw [hpow, hexp]; ring
    have hxy : (x - y) ^ 2 - 2 * a = (x - m) ^ 2 - h * (x - m) + (h ^ 2 / 4 - 2 * a) := by dsimp [h, m]; ring
    rw [mul_assoc, hP]
    have hdiv : (x - y) ^ 2 / (4 * a ^ 2) - 1 / (2 * a) = ((x - y) ^ 2 - 2 * a) / (4 * a ^ 2) := by
      field_simp [ha.ne']; ring
    rw [hdiv, hxy]; ring
  have hI2 := integrable_pow_mul_exp_neg_sq hc 2
  have hI1 := integrable_pow_mul_exp_neg_sq hc 1
  have hI0 := integrable_exp_neg_c_sq hc
  have hI21 : Integrable (fun w : ℝ =>
      w ^ 2 * Real.exp (-((1 / (2 * a)) * w ^ 2)) - h * (w ^ 1 * Real.exp (-((1 / (2 * a)) * w ^ 2)))) volume :=
    hI2.sub (hI1.const_mul h)
  have hBaseEq : (fun w : ℝ => (w ^ 2 - h * w + (h ^ 2 / 4 - 2 * a)) * Real.exp (-((1 / (2 * a)) * w ^ 2))) =
      fun w => (w ^ 2 * Real.exp (-((1 / (2 * a)) * w ^ 2)) - h * (w ^ 1 * Real.exp (-((1 / (2 * a)) * w ^ 2)))) +
        (h ^ 2 / 4 - 2 * a) * Real.exp (-((1 / (2 * a)) * w ^ 2)) := by funext w; ring
  have hBase : Integrable (fun w : ℝ => (w ^ 2 - h * w + (h ^ 2 / 4 - 2 * a)) * Real.exp (-((1 / (2 * a)) * w ^ 2))) volume := by
    rw [hBaseEq]; exact hI21.add (hI0.const_mul _)
  rw [show (fun x : ℝ => ((x - y) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - y) *
        heatKernel1D a (x - z)) = _ from funext hFac]
  refine ⟨(hBase.comp_sub_right m).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (f := fun w : ℝ => (w ^ 2 - h * w + (h ^ 2 / 4 - 2 * a)) * Real.exp (-((1 / (2 * a)) * w ^ 2))),
    hBaseEq, integral_add hI21 (hI0.const_mul _),
    integral_sub hI2 (hI1.const_mul _), integral_const_mul, integral_const_mul,
    integral_sq_mul_exp_neg_sq hc, integral_odd_pow_mul_exp_neg_sq hc 0]
  have hG0 : (∫ w : ℝ, Real.exp (-((1 / (2 * a)) * w ^ 2))) = Real.sqrt (Real.pi / (1 / (2 * a))) := by
    simpa [neg_mul] using integral_gaussian (1 / (2 * a))
  rw [hG0]
  have hP2a : C0 * Real.sqrt (Real.pi / (1 / (2 * a))) = heatKernel1D (2 * a) h := by
    dsimp [C0]; unfold heatKernel1D
    calc (4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.exp (-(h ^ 2) / (8 * a)) * Real.sqrt (Real.pi / (1 / (2 * a)))
        = ((4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.sqrt (Real.pi / (1 / (2 * a)))) * Real.exp (-(h ^ 2) / (8 * a)) := by ring
      _ = (4 * Real.pi * (2 * a)) ^ (-((1 : ℝ) / 2)) * Real.exp (-(h ^ 2) / (4 * (2 * a))) := by
          rw [heatKernel1D_overlap_const ha, show 4 * (2 * a) = 8 * a by ring]
  have hcoeff : 1 / (2 * (1 / (2 * a))) = a := by field_simp [ha.ne']
  rw [hcoeff, ← hP2a]; field_simp [ha.ne']; ring

private lemma heatKernel1D_overlap_22 {a : ℝ} (ha : 0 < a) (y z : ℝ) :
    Integrable (fun x : ℝ => (((x - y) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - y)) *
      (((x - z) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - z))) volume ∧
    (∫ x : ℝ, (((x - y) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - y)) *
      (((x - z) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - z))) =
      (3 / (16 * a ^ 2) - 3 * (y - z) ^ 2 / (32 * a ^ 3) + (y - z) ^ 4 / (256 * a ^ 4)) *
        heatKernel1D (2 * a) (y - z) := by
  set h : ℝ := y - z
  set m : ℝ := (y + z) / 2
  set C0 : ℝ := (4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.exp (-(h ^ 2) / (8 * a))
  have hc : 0 < 1 / (2 * a) := by positivity
  have hFac : ∀ x : ℝ,
      (((x - y) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - y)) *
        (((x - z) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - z)) =
      (C0 / (16 * a ^ 4)) *
        (((x - m) ^ 4 + (-(h ^ 2 / 2) - 4 * a) * (x - m) ^ 2 + (h ^ 4 / 16 - a * h ^ 2 + 4 * a ^ 2)) *
          Real.exp (-((1 / (2 * a)) * (x - m) ^ 2))) := by
    intro x
    have hP : heatKernel1D a (x - y) * heatKernel1D a (x - z) =
        C0 * Real.exp (-((1 / (2 * a)) * (x - m) ^ 2)) := by
      unfold heatKernel1D; dsimp [C0, h, m]
      have hpow : (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) =
          (4 * Real.pi * a) ^ (-(1 : ℝ)) := by rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
      have hexp : Real.exp (-((x - y) ^ 2) / (4 * a)) * Real.exp (-((x - z) ^ 2) / (4 * a)) =
          Real.exp (-((y - z) ^ 2) / (8 * a)) * Real.exp (-((1 / (2 * a)) * (x - (y + z) / 2) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
      calc (4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * Real.exp (-((x - y) ^ 2) / (4 * a)) *
            ((4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * Real.exp (-((x - z) ^ 2) / (4 * a)))
          = ((4 * Real.pi * a) ^ (-((1 : ℝ) / 2)) * (4 * Real.pi * a) ^ (-((1 : ℝ) / 2))) *
            (Real.exp (-((x - y) ^ 2) / (4 * a)) * Real.exp (-((x - z) ^ 2) / (4 * a))) := by ring
        _ = _ := by rw [hpow, hexp]; ring
    have hpoly : ((x - y) ^ 2 - 2 * a) * ((x - z) ^ 2 - 2 * a) =
        (x - m) ^ 4 + (-(h ^ 2 / 2) - 4 * a) * (x - m) ^ 2 + (h ^ 4 / 16 - a * h ^ 2 + 4 * a ^ 2) := by
      dsimp [h, m]; ring
    have h1 : (x - y) ^ 2 / (4 * a ^ 2) - 1 / (2 * a) = ((x - y) ^ 2 - 2 * a) / (4 * a ^ 2) := by
      field_simp [ha.ne']; ring
    have h2 : (x - z) ^ 2 / (4 * a ^ 2) - 1 / (2 * a) = ((x - z) ^ 2 - 2 * a) / (4 * a ^ 2) := by
      field_simp [ha.ne']; ring
    calc (((x - y) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - y)) *
          (((x - z) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - z))
        = (((x - y) ^ 2 - 2 * a) * ((x - z) ^ 2 - 2 * a) / (16 * a ^ 4)) *
            (heatKernel1D a (x - y) * heatKernel1D a (x - z)) := by rw [h1, h2]; ring
      _ = _ := by rw [hpoly, hP]; ring
  have hI4 := integrable_pow_mul_exp_neg_sq hc 4
  have hI2 := integrable_pow_mul_exp_neg_sq hc 2
  have hI0 := integrable_exp_neg_c_sq hc
  have hI42 : Integrable (fun w : ℝ =>
      w ^ 4 * Real.exp (-((1 / (2 * a)) * w ^ 2)) +
      (-(h ^ 2 / 2) - 4 * a) * (w ^ 2 * Real.exp (-((1 / (2 * a)) * w ^ 2)))) volume :=
    hI4.add (hI2.const_mul _)
  have hBaseEq : (fun w : ℝ =>
        (w ^ 4 + (-(h ^ 2 / 2) - 4 * a) * w ^ 2 + (h ^ 4 / 16 - a * h ^ 2 + 4 * a ^ 2)) *
          Real.exp (-((1 / (2 * a)) * w ^ 2))) =
      fun w => (w ^ 4 * Real.exp (-((1 / (2 * a)) * w ^ 2)) +
          (-(h ^ 2 / 2) - 4 * a) * (w ^ 2 * Real.exp (-((1 / (2 * a)) * w ^ 2)))) +
        (h ^ 4 / 16 - a * h ^ 2 + 4 * a ^ 2) * Real.exp (-((1 / (2 * a)) * w ^ 2)) := by funext w; ring
  have hBase : Integrable (fun w : ℝ =>
      (w ^ 4 + (-(h ^ 2 / 2) - 4 * a) * w ^ 2 + (h ^ 4 / 16 - a * h ^ 2 + 4 * a ^ 2)) *
        Real.exp (-((1 / (2 * a)) * w ^ 2))) volume := by
    rw [hBaseEq]; exact hI42.add (hI0.const_mul _)
  rw [show (fun x : ℝ => (((x - y) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - y)) *
        (((x - z) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (x - z))) = _ from funext hFac]
  refine ⟨(hBase.comp_sub_right m).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (f := fun w : ℝ =>
        (w ^ 4 + (-(h ^ 2 / 2) - 4 * a) * w ^ 2 + (h ^ 4 / 16 - a * h ^ 2 + 4 * a ^ 2)) *
          Real.exp (-((1 / (2 * a)) * w ^ 2))),
    hBaseEq, integral_add hI42 (hI0.const_mul _),
    integral_add hI4 (hI2.const_mul _), integral_const_mul, integral_const_mul,
    integral_pow4_mul_exp_neg_sq hc, integral_sq_mul_exp_neg_sq hc]
  have hG0 : (∫ w : ℝ, Real.exp (-((1 / (2 * a)) * w ^ 2))) = Real.sqrt (Real.pi / (1 / (2 * a))) := by
    simpa [neg_mul] using integral_gaussian (1 / (2 * a))
  rw [hG0]
  have hP2a : C0 * Real.sqrt (Real.pi / (1 / (2 * a))) = heatKernel1D (2 * a) h := by
    dsimp [C0]; unfold heatKernel1D
    calc (4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.exp (-(h ^ 2) / (8 * a)) * Real.sqrt (Real.pi / (1 / (2 * a)))
        = ((4 * Real.pi * a) ^ (-(1 : ℝ)) * Real.sqrt (Real.pi / (1 / (2 * a)))) * Real.exp (-(h ^ 2) / (8 * a)) := by ring
      _ = (4 * Real.pi * (2 * a)) ^ (-((1 : ℝ) / 2)) * Real.exp (-(h ^ 2) / (4 * (2 * a))) := by
          rw [heatKernel1D_overlap_const ha, show 4 * (2 * a) = 8 * a by ring]
  have hc1 : 1 / (2 * (1 / (2 * a))) = a := by field_simp [ha.ne']
  have hc2 : 3 / (4 * (1 / (2 * a)) ^ 2) = 3 * a ^ 2 := by field_simp [ha.ne']; ring
  rw [hc1, hc2, ← hP2a]; field_simp [ha.ne']; ring

private lemma twoPi_inv_sqrt_pi_div {b : ℝ} (hb : 0 < b) :
    (2 * Real.pi) ^ (-(1 : ℝ)) * Real.sqrt (Real.pi / b) =
      (4 * Real.pi * b) ^ (-((1 : ℝ) / 2)) := by
  rw [Real.rpow_neg_one, Real.sqrt_eq_rpow, Real.div_rpow Real.pi_pos.le hb.le,
    Real.rpow_neg (by positivity),
    show 4 * Real.pi * b = (4 * Real.pi) * b by ring,
    Real.mul_rpow (by positivity) hb.le]
  have h4pi : (4 * Real.pi) ^ ((1 : ℝ) / 2) = 2 * Real.pi ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) Real.pi_pos.le, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hpi : Real.pi ^ ((1 : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2) = Real.pi := by
    rw [← Real.rpow_add Real.pi_pos]; norm_num
  have hpi_ne : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hb_ne : b ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  rw [h4pi]; field_simp [hpi_ne, hb_ne]; linarith

private lemma gradHeatKernel_overlap_fourier {a : ℝ} (ha : 0 < a) (i : Fin 3) (y z : Vec3) :
    Integrable (fun x : Vec3 => gradHeatKernel a (sub3 x y) i * gradHeatKernel a (sub3 x z) i) volume ∧
    ((∫ x : Vec3, gradHeatKernel a (sub3 x y) i * gradHeatKernel a (sub3 x z) i : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
        ∫ k : Vec3, (((k i) ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (dot3 k (sub3 y z) : ℂ))) := by
  have h2a : 0 < 2 * a := by positivity
  let fx : Fin 3 → ℝ → ℝ := fun m u =>
    if m = i then (-(u - y m) / (2 * a)) * heatKernel1D a (u - y m) *
        ((-(u - z m) / (2 * a)) * heatKernel1D a (u - z m))
    else heatKernel1D a (u - y m) * heatKernel1D a (u - z m)
  have hFacX : (fun x : Vec3 => gradHeatKernel a (sub3 x y) i * gradHeatKernel a (sub3 x z) i) =
      fun x => ∏ m : Fin 3, fx m (x m) := by
    funext x; dsimp only [gradHeatKernel]
    rw [heatKernel3D_eq_prod_1D ha, heatKernel3D_eq_prod_1D ha,
      ← Finset.mul_prod_erase Finset.univ (fun m => fx m (x m)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun m => heatKernel1D a (sub3 x y m)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun m => heatKernel1D a (sub3 x z m)) (Finset.mem_univ i)]
    have hrest : (∏ m ∈ Finset.univ.erase i, fx m (x m)) =
        (∏ m ∈ Finset.univ.erase i, heatKernel1D a (x m - y m)) *
        (∏ m ∈ Finset.univ.erase i, heatKernel1D a (x m - z m)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m hm => by dsimp only [fx]; simp [(Finset.mem_erase.mp hm).1]
    rw [hrest]
    dsimp only [fx]; simp only [↓reduceIte, sub3]; ring
  have hIntX : Integrable (fun x : Vec3 => gradHeatKernel a (sub3 x y) i * gradHeatKernel a (sub3 x z) i) volume := by
    rw [hFacX]
    refine Integrable.fintype_prod fun m => ?_
    dsimp only [fx]
    by_cases hm : m = i
    · subst hm; simp only [↓reduceIte]; exact (heatKernel1D_overlap_11 ha (y m) (z m)).1
    · simp only [hm, ↓reduceIte]; exact (heatKernel1D_overlap_0 ha (y m) (z m)).1
  refine ⟨hIntX, ?_⟩
  have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
  have hValX : (∫ x : Vec3, gradHeatKernel a (sub3 x y) i * gradHeatKernel a (sub3 x z) i) =
      (1 / (4 * a) - (y i - z i) ^ 2 / (16 * a ^ 2)) * heatKernel3D (2 * a) (sub3 y z) := by
    rw [hFacX, hVol, MeasureTheory.integral_fintype_prod_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hiVal : (∫ u : ℝ, fx i u) =
        (1 / (4 * a) - (y i - z i) ^ 2 / (16 * a ^ 2)) * heatKernel1D (2 * a) (y i - z i) := by
      dsimp only [fx]; simp only [↓reduceIte]; exact (heatKernel1D_overlap_11 ha (y i) (z i)).2
    have hrest : (∏ m ∈ Finset.univ.erase i, ∫ u : ℝ, fx m u) =
        ∏ m ∈ Finset.univ.erase i, heatKernel1D (2 * a) (y m - z m) :=
      Finset.prod_congr rfl fun m hm => by
        dsimp only [fx]; simp only [(Finset.mem_erase.mp hm).1, ↓reduceIte]
        exact (heatKernel1D_overlap_0 ha (y m) (z m)).2
    rw [hiVal, hrest, heatKernel3D_eq_prod_1D h2a (sub3 y z),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [sub3]; ring
  rw [hValX]
  let fk : Fin 3 → ℝ → ℂ := fun m u =>
    if m = i then ((u ^ 2 * Real.exp (-(2 * a * u ^ 2)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (((u * (y m - z m) : ℝ) : ℂ))))
    else (Real.exp (-(2 * a * u ^ 2)) : ℂ) *
        Complex.exp (-(Complex.I * (((u * (y m - z m) : ℝ) : ℂ))))
  have hFacK : (fun k : Vec3 => (((k i) ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (dot3 k (sub3 y z) : ℂ)))) =
      fun k => ∏ m : Fin 3, fk m (k m) := by
    funext k; dsimp only [fk]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : (∏ m ∈ Finset.univ.erase i,
        if m = i then (((k m) ^ 2 * Real.exp (-(2 * a * (k m) ^ 2)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (((k m * (y m - z m) : ℝ) : ℂ))))
        else (Real.exp (-(2 * a * (k m) ^ 2)) : ℂ) *
            Complex.exp (-(Complex.I * (((k m * (y m - z m) : ℝ) : ℂ))))) =
        ∏ m ∈ Finset.univ.erase i, ((Real.exp (-(2 * a * (k m) ^ 2)) : ℂ) *
            Complex.exp (-(Complex.I * (((k m * (y m - z m) : ℝ) : ℂ))))) :=
      Finset.prod_congr rfl fun m hm => by simp [(Finset.mem_erase.mp hm).1]
    rw [hrest, Finset.prod_mul_distrib,
      normSq3_eq_sum_sf, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      dot3_eq_sum_sf, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Complex.exp_sum,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [sub3, Complex.ofReal_mul, Complex.ofReal_prod]
    ring
  rw [hFacK, hVol, MeasureTheory.integral_fintype_prod_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hki : (∫ u : ℝ, fk i u) =
      (((1 / (2 * (2 * a)) - (y i - z i) ^ 2 / (4 * (2 * a) ^ 2)) *
        Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y i - z i) ^ 2) / (4 * (2 * a))) : ℝ) : ℂ) := by
    dsimp only [fk]; simp only [↓reduceIte]; exact integral_sq_cexp_gaussian_1D h2a (y i - z i)
  have hrestK : (∏ m ∈ Finset.univ.erase i, ∫ u : ℝ, fk m u) =
      ∏ m ∈ Finset.univ.erase i,
        ((Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y m - z m) ^ 2) / (4 * (2 * a))) : ℝ) : ℂ) :=
    Finset.prod_congr rfl fun m hm => by
      dsimp only [fk]; simp only [(Finset.mem_erase.mp hm).1, ↓reduceIte]
      exact integral_cexp_gaussian_1D h2a (y m - z m)
  rw [hki, hrestK, ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hcoeff : 1 / (2 * (2 * a)) - (y i - z i) ^ 2 / (4 * (2 * a) ^ 2) =
      1 / (4 * a) - (y i - z i) ^ 2 / (16 * a ^ 2) := by field_simp [ha.ne']; ring
  have h1DConst := twoPi_inv_sqrt_pi_div h2a
  rw [hcoeff, heatKernel3D_eq_prod_1D h2a (sub3 y z),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h3pow : (2 * Real.pi) ^ (-(3 : ℝ)) =
      (2 * Real.pi) ^ (-(1 : ℝ)) * ((2 * Real.pi) ^ (-(1 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    congr 1; norm_num
  have hcard : (Finset.univ.erase i : Finset (Fin 3)).card = 2 := by simp
  have hmul_prod : ((2 * Real.pi) ^ (-(1 : ℝ))) ^ 2 *
      ∏ m ∈ Finset.univ.erase i, (Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y m - z m) ^ 2) / (4 * (2 * a)))) =
      ∏ m ∈ Finset.univ.erase i, heatKernel1D (2 * a) (sub3 y z m) := by
    have hc : ((2 * Real.pi) ^ (-(1 : ℝ))) ^ 2 = ∏ _m ∈ Finset.univ.erase i, (2 * Real.pi) ^ (-(1 : ℝ)) := by
      rw [Finset.prod_const, hcard]
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← mul_assoc, h1DConst]; rfl
  rw [h3pow]
  calc (1 / (4 * a) - (y i - z i) ^ 2 / (16 * a ^ 2)) *
        (heatKernel1D (2 * a) (sub3 y z i) * ∏ m ∈ Finset.univ.erase i, heatKernel1D (2 * a) (sub3 y z m))
      = (1 / (4 * a) - (y i - z i) ^ 2 / (16 * a ^ 2)) *
        (((2 * Real.pi) ^ (-(1 : ℝ)) * Real.sqrt (Real.pi / (2 * a))) *
          Real.exp (-((y i - z i) ^ 2) / (4 * (2 * a)))) *
        (((2 * Real.pi) ^ (-(1 : ℝ))) ^ 2 *
          ∏ m ∈ Finset.univ.erase i, (Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y m - z m) ^ 2) / (4 * (2 * a))))) := by
        rw [h1DConst, hmul_prod]; change _ = _ * heatKernel1D (2 * a) (sub3 y z i) * _; ring
    _ = _ := by ring

private lemma laplacianHeatKernel_overlap_fourier {a : ℝ} (ha : 0 < a) (y z : Vec3) :
    Integrable (fun x : Vec3 => laplacianHeatKernel a (sub3 x y) * laplacianHeatKernel a (sub3 x z)) volume ∧
    ((∫ x : Vec3, laplacianHeatKernel a (sub3 x y) * laplacianHeatKernel a (sub3 x z) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
        ∫ k : Vec3, (((normSq3 k) ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (dot3 k (sub3 y z) : ℂ))) := by
  have h2a : 0 < 2 * a := by positivity
  have hVol : (volume : Measure Vec3) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
  let D2 : Fin 3 → Vec3 → ℝ := fun i u => ((u i) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel3D a u
  have h1DConst := twoPi_inv_sqrt_pi_div h2a
  have h3pow : (2 * Real.pi) ^ (-(3 : ℝ)) =
      (2 * Real.pi) ^ (-(1 : ℝ)) * ((2 * Real.pi) ^ (-(1 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    congr 1; norm_num
  have hPair : ∀ i j : Fin 3,
      Integrable (fun x : Vec3 => D2 i (sub3 x y) * D2 j (sub3 x z)) volume ∧
      ((∫ x : Vec3, D2 i (sub3 x y) * D2 j (sub3 x z) : ℝ) : ℂ) =
        (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
          ∫ k : Vec3, ((((k i) ^ 2 * (k j) ^ 2) * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (dot3 k (sub3 y z) : ℂ))) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      let fx : Fin 3 → ℝ → ℝ := fun m u =>
        if m = i then (((u - y m) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (u - y m)) *
          (((u - z m) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (u - z m))
        else heatKernel1D a (u - y m) * heatKernel1D a (u - z m)
      have hFacX : (fun x : Vec3 => D2 i (sub3 x y) * D2 i (sub3 x z)) = fun x => ∏ m : Fin 3, fx m (x m) := by
        funext x; dsimp only [D2]
        rw [heatKernel3D_eq_prod_1D ha, heatKernel3D_eq_prod_1D ha,
          ← Finset.mul_prod_erase Finset.univ (fun m => fx m (x m)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun m => heatKernel1D a (sub3 x y m)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun m => heatKernel1D a (sub3 x z m)) (Finset.mem_univ i)]
        have hrest : (∏ m ∈ Finset.univ.erase i, fx m (x m)) =
            (∏ m ∈ Finset.univ.erase i, heatKernel1D a (x m - y m)) *
            (∏ m ∈ Finset.univ.erase i, heatKernel1D a (x m - z m)) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun m hm => by dsimp only [fx]; simp [(Finset.mem_erase.mp hm).1]
        rw [hrest]
        dsimp only [fx]; simp only [↓reduceIte, sub3]; ring
      have hIntX : Integrable (fun x : Vec3 => D2 i (sub3 x y) * D2 i (sub3 x z)) volume := by
        rw [hFacX]; refine Integrable.fintype_prod fun m => ?_
        dsimp only [fx]
        by_cases hm : m = i
        · subst hm; simp only [↓reduceIte]; exact (heatKernel1D_overlap_22 ha (y m) (z m)).1
        · simp only [hm, ↓reduceIte]; exact (heatKernel1D_overlap_0 ha (y m) (z m)).1
      refine ⟨hIntX, ?_⟩
      have hValX : (∫ x : Vec3, D2 i (sub3 x y) * D2 i (sub3 x z)) =
          (3 / (16 * a ^ 2) - 3 * (y i - z i) ^ 2 / (32 * a ^ 3) + (y i - z i) ^ 4 / (256 * a ^ 4)) *
            heatKernel3D (2 * a) (sub3 y z) := by
        rw [hFacX, hVol, MeasureTheory.integral_fintype_prod_eq_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hiV : (∫ u : ℝ, fx i u) =
            (3 / (16 * a ^ 2) - 3 * (y i - z i) ^ 2 / (32 * a ^ 3) + (y i - z i) ^ 4 / (256 * a ^ 4)) *
              heatKernel1D (2 * a) (y i - z i) := by
          dsimp only [fx]; simp only [↓reduceIte]; exact (heatKernel1D_overlap_22 ha (y i) (z i)).2
        have hrest : (∏ m ∈ Finset.univ.erase i, ∫ u : ℝ, fx m u) =
            ∏ m ∈ Finset.univ.erase i, heatKernel1D (2 * a) (y m - z m) :=
          Finset.prod_congr rfl fun m hm => by
            dsimp only [fx]; simp only [(Finset.mem_erase.mp hm).1, ↓reduceIte]
            exact (heatKernel1D_overlap_0 ha (y m) (z m)).2
        rw [hiV, hrest, heatKernel3D_eq_prod_1D h2a (sub3 y z),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [sub3]; ring
      rw [hValX]
      let fk : Fin 3 → ℝ → ℂ := fun m u =>
        if m = i then ((u ^ 4 * Real.exp (-(2 * a * u ^ 2)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (((u * (y m - z m) : ℝ) : ℂ))))
        else (Real.exp (-(2 * a * u ^ 2)) : ℂ) *
            Complex.exp (-(Complex.I * (((u * (y m - z m) : ℝ) : ℂ))))
      have hFacK : (fun k : Vec3 => ((((k i) ^ 2 * (k i) ^ 2) * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (dot3 k (sub3 y z) : ℂ)))) = fun k => ∏ m : Fin 3, fk m (k m) := by
        funext k; dsimp only [fk]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hrest : (∏ m ∈ Finset.univ.erase i,
            if m = i then (((k m) ^ 4 * Real.exp (-(2 * a * (k m) ^ 2)) : ℝ) : ℂ) *
                Complex.exp (-(Complex.I * (((k m * (y m - z m) : ℝ) : ℂ))))
            else (Real.exp (-(2 * a * (k m) ^ 2)) : ℂ) *
                Complex.exp (-(Complex.I * (((k m * (y m - z m) : ℝ) : ℂ))))) =
            ∏ m ∈ Finset.univ.erase i, ((Real.exp (-(2 * a * (k m) ^ 2)) : ℂ) *
                Complex.exp (-(Complex.I * (((k m * (y m - z m) : ℝ) : ℂ))))) :=
          Finset.prod_congr rfl fun m hm => by simp [(Finset.mem_erase.mp hm).1]
        rw [hrest, Finset.prod_mul_distrib,
          normSq3_eq_sum_sf, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          dot3_eq_sum_sf, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Complex.exp_sum,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [sub3, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
        ring
      rw [hFacK, hVol, MeasureTheory.integral_fintype_prod_eq_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hki : (∫ u : ℝ, fk i u) =
          (((3 / (4 * (2 * a) ^ 2) - 3 * (y i - z i) ^ 2 / (4 * (2 * a) ^ 3) +
              (y i - z i) ^ 4 / (16 * (2 * a) ^ 4)) *
            Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y i - z i) ^ 2) / (4 * (2 * a))) : ℝ) : ℂ) := by
        dsimp only [fk]; simp only [↓reduceIte]; exact integral_pow4_cexp_gaussian_1D h2a (y i - z i)
      have hrestK : (∏ m ∈ Finset.univ.erase i, ∫ u : ℝ, fk m u) =
          ∏ m ∈ Finset.univ.erase i,
            ((Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y m - z m) ^ 2) / (4 * (2 * a))) : ℝ) : ℂ) :=
        Finset.prod_congr rfl fun m hm => by
          dsimp only [fk]; simp only [(Finset.mem_erase.mp hm).1, ↓reduceIte]
          exact integral_cexp_gaussian_1D h2a (y m - z m)
      rw [hki, hrestK, ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hcoeff : 3 / (4 * (2 * a) ^ 2) - 3 * (y i - z i) ^ 2 / (4 * (2 * a) ^ 3) +
          (y i - z i) ^ 4 / (16 * (2 * a) ^ 4) =
          3 / (16 * a ^ 2) - 3 * (y i - z i) ^ 2 / (32 * a ^ 3) + (y i - z i) ^ 4 / (256 * a ^ 4) := by
        field_simp [ha.ne']; ring
      rw [hcoeff, heatKernel3D_eq_prod_1D h2a (sub3 y z),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hcard : (Finset.univ.erase i : Finset (Fin 3)).card = 2 := by simp
      have hmul_prod : ((2 * Real.pi) ^ (-(1 : ℝ))) ^ 2 *
          ∏ m ∈ Finset.univ.erase i, (Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y m - z m) ^ 2) / (4 * (2 * a)))) =
          ∏ m ∈ Finset.univ.erase i, heatKernel1D (2 * a) (sub3 y z m) := by
        have hc : ((2 * Real.pi) ^ (-(1 : ℝ))) ^ 2 = ∏ _m ∈ Finset.univ.erase i, (2 * Real.pi) ^ (-(1 : ℝ)) := by
          rw [Finset.prod_const, hcard]
        rw [hc, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ => ?_
        rw [← mul_assoc, h1DConst]; rfl
      rw [h3pow]
      calc (3 / (16 * a ^ 2) - 3 * (y i - z i) ^ 2 / (32 * a ^ 3) + (y i - z i) ^ 4 / (256 * a ^ 4)) *
            (heatKernel1D (2 * a) (sub3 y z i) * ∏ m ∈ Finset.univ.erase i, heatKernel1D (2 * a) (sub3 y z m))
          = (3 / (16 * a ^ 2) - 3 * (y i - z i) ^ 2 / (32 * a ^ 3) + (y i - z i) ^ 4 / (256 * a ^ 4)) *
            (((2 * Real.pi) ^ (-(1 : ℝ)) * Real.sqrt (Real.pi / (2 * a))) *
              Real.exp (-((y i - z i) ^ 2) / (4 * (2 * a)))) *
            (((2 * Real.pi) ^ (-(1 : ℝ))) ^ 2 *
              ∏ m ∈ Finset.univ.erase i, (Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y m - z m) ^ 2) / (4 * (2 * a))))) := by
            rw [h1DConst, hmul_prod]; unfold heatKernel1D; simp only [sub3]; ring
        _ = _ := by ring
    · let fx : Fin 3 → ℝ → ℝ := fun m u =>
        if m = i then ((u - y m) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (u - y m) * heatKernel1D a (u - z m)
        else if m = j then ((u - z m) ^ 2 / (4 * a ^ 2) - 1 / (2 * a)) * heatKernel1D a (u - z m) * heatKernel1D a (u - y m)
        else heatKernel1D a (u - y m) * heatKernel1D a (u - z m)
      have hFacX : (fun x : Vec3 => D2 i (sub3 x y) * D2 j (sub3 x z)) = fun x => ∏ m : Fin 3, fx m (x m) := by
        funext x; dsimp only [D2]
        rw [heatKernel3D_eq_prod_1D ha, heatKernel3D_eq_prod_1D ha,
          ← Finset.mul_prod_erase Finset.univ (fun m => fx m (x m)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun m => fx m (x m))
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
          ← Finset.mul_prod_erase Finset.univ (fun m => heatKernel1D a (sub3 x y m)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun m => heatKernel1D a (sub3 x y m))
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
          ← Finset.mul_prod_erase Finset.univ (fun m => heatKernel1D a (sub3 x z m)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun m => heatKernel1D a (sub3 x z m))
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hrest : (∏ m ∈ (Finset.univ.erase i).erase j, fx m (x m)) =
            (∏ m ∈ (Finset.univ.erase i).erase j, heatKernel1D a (x m - y m)) *
            (∏ m ∈ (Finset.univ.erase i).erase j, heatKernel1D a (x m - z m)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun m hm => ?_
          dsimp only [fx]
          have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
          have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp [hmi, hmj]
        rw [hrest]
        dsimp only [fx]; simp only [↓reduceIte, Ne.symm hij, sub3]; ring
      have hIntX : Integrable (fun x : Vec3 => D2 i (sub3 x y) * D2 j (sub3 x z)) volume := by
        rw [hFacX]; refine Integrable.fintype_prod fun m => ?_
        dsimp only [fx]
        by_cases hmi : m = i
        · subst hmi; simp only [↓reduceIte]; exact (heatKernel1D_overlap_20 ha (y m) (z m)).1
        · by_cases hmj : m = j
          · subst hmj; simp only [hmi, ↓reduceIte]; exact (heatKernel1D_overlap_20 ha (z m) (y m)).1
          · simp only [hmi, hmj, ↓reduceIte]; exact (heatKernel1D_overlap_0 ha (y m) (z m)).1
      refine ⟨hIntX, ?_⟩
      have hValX : (∫ x : Vec3, D2 i (sub3 x y) * D2 j (sub3 x z)) =
          (1 / (4 * a) - (y i - z i) ^ 2 / (16 * a ^ 2)) *
          (1 / (4 * a) - (y j - z j) ^ 2 / (16 * a ^ 2)) *
          heatKernel3D (2 * a) (sub3 y z) := by
        rw [hFacX, hVol, MeasureTheory.integral_fintype_prod_eq_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hiV : (∫ u : ℝ, fx i u) = -(1 / (4 * a) - (y i - z i) ^ 2 / (16 * a ^ 2)) * heatKernel1D (2 * a) (y i - z i) := by
          dsimp only [fx]; simp only [↓reduceIte]; exact (heatKernel1D_overlap_20 ha (y i) (z i)).2
        have hjV : (∫ u : ℝ, fx j u) = -(1 / (4 * a) - (y j - z j) ^ 2 / (16 * a ^ 2)) * heatKernel1D (2 * a) (y j - z j) := by
          dsimp only [fx]; simp only [Ne.symm hij, ↓reduceIte]
          rw [(heatKernel1D_overlap_20 ha (z j) (y j)).2]
          have hsym : heatKernel1D (2 * a) (z j - y j) = heatKernel1D (2 * a) (y j - z j) := by
            unfold heatKernel1D; congr 2; ring
          have hsq : (z j - y j) ^ 2 = (y j - z j) ^ 2 := by ring
          rw [hsym, hsq]
        have hrest : (∏ m ∈ (Finset.univ.erase i).erase j, ∫ u : ℝ, fx m u) =
            ∏ m ∈ (Finset.univ.erase i).erase j, heatKernel1D (2 * a) (y m - z m) :=
          Finset.prod_congr rfl fun m hm => by
            dsimp only [fx]
            have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
            have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            simp only [hmi, hmj, ↓reduceIte]
            exact (heatKernel1D_overlap_0 ha (y m) (z m)).2
        rw [hiV, hjV, hrest, heatKernel3D_eq_prod_1D h2a (sub3 y z),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        simp only [sub3]; ring
      rw [hValX]
      let fk : Fin 3 → ℝ → ℂ := fun m u =>
        if m = i then ((u ^ 2 * Real.exp (-(2 * a * u ^ 2)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (((u * (y m - z m) : ℝ) : ℂ))))
        else if m = j then ((u ^ 2 * Real.exp (-(2 * a * u ^ 2)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (((u * (y m - z m) : ℝ) : ℂ))))
        else (Real.exp (-(2 * a * u ^ 2)) : ℂ) *
            Complex.exp (-(Complex.I * (((u * (y m - z m) : ℝ) : ℂ))))
      have hFacK : (fun k : Vec3 => ((((k i) ^ 2 * (k j) ^ 2) * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (dot3 k (sub3 y z) : ℂ)))) = fun k => ∏ m : Fin 3, fk m (k m) := by
        funext k; dsimp only [fk]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        simp only [↓reduceIte, Ne.symm hij]
        have hrest : (∏ m ∈ (Finset.univ.erase i).erase j,
            if m = i then (((k m) ^ 2 * Real.exp (-(2 * a * (k m) ^ 2)) : ℝ) : ℂ) *
                Complex.exp (-(Complex.I * (((k m * (y m - z m) : ℝ) : ℂ))))
            else if m = j then (((k m) ^ 2 * Real.exp (-(2 * a * (k m) ^ 2)) : ℝ) : ℂ) *
                Complex.exp (-(Complex.I * (((k m * (y m - z m) : ℝ) : ℂ))))
            else (Real.exp (-(2 * a * (k m) ^ 2)) : ℂ) *
                Complex.exp (-(Complex.I * (((k m * (y m - z m) : ℝ) : ℂ))))) =
            ∏ m ∈ (Finset.univ.erase i).erase j, ((Real.exp (-(2 * a * (k m) ^ 2)) : ℂ) *
                Complex.exp (-(Complex.I * (((k m * (y m - z m) : ℝ) : ℂ))))) :=
          Finset.prod_congr rfl fun m hm => by
            have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
            have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            simp [hmi, hmj]
        rw [hrest, Finset.prod_mul_distrib,
          normSq3_eq_sum_sf, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
          dot3_eq_sum_sf, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Complex.exp_sum,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        simp only [sub3, Complex.ofReal_mul, Complex.ofReal_prod]
        ring
      rw [hFacK, hVol, MeasureTheory.integral_fintype_prod_eq_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hki : (∫ u : ℝ, fk i u) =
          (((1 / (2 * (2 * a)) - (y i - z i) ^ 2 / (4 * (2 * a) ^ 2)) *
            Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y i - z i) ^ 2) / (4 * (2 * a))) : ℝ) : ℂ) := by
        dsimp only [fk]; simp only [↓reduceIte]; exact integral_sq_cexp_gaussian_1D h2a (y i - z i)
      have hkj : (∫ u : ℝ, fk j u) =
          (((1 / (2 * (2 * a)) - (y j - z j) ^ 2 / (4 * (2 * a) ^ 2)) *
            Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y j - z j) ^ 2) / (4 * (2 * a))) : ℝ) : ℂ) := by
        dsimp only [fk]; simp only [Ne.symm hij, ↓reduceIte]; exact integral_sq_cexp_gaussian_1D h2a (y j - z j)
      have hrestK : (∏ m ∈ (Finset.univ.erase i).erase j, ∫ u : ℝ, fk m u) =
          ∏ m ∈ (Finset.univ.erase i).erase j,
            ((Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y m - z m) ^ 2) / (4 * (2 * a))) : ℝ) : ℂ) :=
        Finset.prod_congr rfl fun m hm => by
          dsimp only [fk]
          have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
          have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          simp only [hmi, hmj, ↓reduceIte]
          exact integral_cexp_gaussian_1D h2a (y m - z m)
      rw [hki, hkj, hrestK, ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hci : 1 / (2 * (2 * a)) - (y i - z i) ^ 2 / (4 * (2 * a) ^ 2) =
          1 / (4 * a) - (y i - z i) ^ 2 / (16 * a ^ 2) := by field_simp [ha.ne']; ring
      have hcj : 1 / (2 * (2 * a)) - (y j - z j) ^ 2 / (4 * (2 * a) ^ 2) =
          1 / (4 * a) - (y j - z j) ^ 2 / (16 * a ^ 2) := by field_simp [ha.ne']; ring
      rw [hci, hcj, heatKernel3D_eq_prod_1D h2a (sub3 y z),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hcard : ((Finset.univ.erase i).erase j : Finset (Fin 3)).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]; simp
      have hmul_prod : (2 * Real.pi) ^ (-(1 : ℝ)) *
          ∏ m ∈ (Finset.univ.erase i).erase j, (Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y m - z m) ^ 2) / (4 * (2 * a)))) =
          ∏ m ∈ (Finset.univ.erase i).erase j, heatKernel1D (2 * a) (sub3 y z m) := by
        have hc : (2 * Real.pi) ^ (-(1 : ℝ)) = ∏ _m ∈ (Finset.univ.erase i).erase j, (2 * Real.pi) ^ (-(1 : ℝ)) := by
          rw [Finset.prod_const, hcard, pow_one]
        rw [hc, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ => ?_
        rw [← mul_assoc, h1DConst]; rfl
      rw [h3pow]
      calc (1 / (4 * a) - (y i - z i) ^ 2 / (16 * a ^ 2)) * (1 / (4 * a) - (y j - z j) ^ 2 / (16 * a ^ 2)) *
            (heatKernel1D (2 * a) (sub3 y z i) * (heatKernel1D (2 * a) (sub3 y z j) *
            ∏ m ∈ (Finset.univ.erase i).erase j, heatKernel1D (2 * a) (sub3 y z m)))
          = (1 / (4 * a) - (y i - z i) ^ 2 / (16 * a ^ 2)) * (1 / (4 * a) - (y j - z j) ^ 2 / (16 * a ^ 2)) *
            ((((2 * Real.pi) ^ (-(1 : ℝ)) * Real.sqrt (Real.pi / (2 * a))) *
              Real.exp (-((y i - z i) ^ 2) / (4 * (2 * a)))) *
            ((((2 * Real.pi) ^ (-(1 : ℝ)) * Real.sqrt (Real.pi / (2 * a))) *
              Real.exp (-((y j - z j) ^ 2) / (4 * (2 * a)))) *
            ((2 * Real.pi) ^ (-(1 : ℝ)) *
              ∏ m ∈ (Finset.univ.erase i).erase j, (Real.sqrt (Real.pi / (2 * a)) * Real.exp (-((y m - z m) ^ 2) / (4 * (2 * a))))))) := by
            rw [h1DConst, hmul_prod]; unfold heatKernel1D; simp only [sub3]
        _ = _ := by ring
  have hExpand : (fun x : Vec3 => laplacianHeatKernel a (sub3 x y) * laplacianHeatKernel a (sub3 x z)) =
      fun x => ∑ i : Fin 3, ∑ j : Fin 3, D2 i (sub3 x y) * D2 j (sub3 x z) := by
    funext x
    rw [laplacianHeatKernel_eq_sum_diag, laplacianHeatKernel_eq_sum_diag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hIntLap : Integrable (fun x : Vec3 => laplacianHeatKernel a (sub3 x y) * laplacianHeatKernel a (sub3 x z)) volume := by
    rw [hExpand]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hPair i j).1
  refine ⟨hIntLap, ?_⟩
  have hIntKij : ∀ i j : Fin 3, Integrable (fun k : Vec3 =>
      ((((k i) ^ 2 * (k j) ^ 2) * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (dot3 k (sub3 y z) : ℂ)))) volume := fun i j => by
    have hdom : Integrable (fun k : Vec3 => (k i) ^ 2 * (k j) ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume := by
      by_cases hij : i = j
      · subst hij
        let fn : Fin 3 → ℝ → ℝ := fun m u =>
          if m = i then u ^ 4 * Real.exp (-(2 * a * u ^ 2)) else Real.exp (-(2 * a * u ^ 2))
        have hEq : (fun k : Vec3 => (k i) ^ 2 * (k i) ^ 2 * Real.exp (-(2 * a * normSq3 k))) =
            fun k => ∏ m : Fin 3, fn m (k m) := by
          funext k; dsimp only [fn]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hr : (∏ m ∈ Finset.univ.erase i, if m = i then (k m) ^ 4 * Real.exp (-(2 * a * (k m) ^ 2))
              else Real.exp (-(2 * a * (k m) ^ 2))) = ∏ m ∈ Finset.univ.erase i, Real.exp (-(2 * a * (k m) ^ 2)) :=
            Finset.prod_congr rfl fun m hm => by simp [(Finset.mem_erase.mp hm).1]
          rw [hr, normSq3_eq_sum_sf, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          ring
        rw [hEq]; refine Integrable.fintype_prod fun m => ?_
        dsimp only [fn]
        by_cases hm : m = i
        · simp only [hm, ↓reduceIte]; exact integrable_pow_mul_exp_neg_sq h2a 4
        · simp only [hm, ↓reduceIte]; exact integrable_exp_neg_c_sq h2a
      · let fn : Fin 3 → ℝ → ℝ := fun m u =>
          if m = i then u ^ 2 * Real.exp (-(2 * a * u ^ 2))
          else if m = j then u ^ 2 * Real.exp (-(2 * a * u ^ 2))
          else Real.exp (-(2 * a * u ^ 2))
        have hEq : (fun k : Vec3 => (k i) ^ 2 * (k j) ^ 2 * Real.exp (-(2 * a * normSq3 k))) =
            fun k => ∏ m : Fin 3, fn m (k m) := by
          funext k; dsimp only [fn]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
          simp only [↓reduceIte, Ne.symm hij]
          have hr : (∏ m ∈ (Finset.univ.erase i).erase j, if m = i then (k m) ^ 2 * Real.exp (-(2 * a * (k m) ^ 2))
              else if m = j then (k m) ^ 2 * Real.exp (-(2 * a * (k m) ^ 2))
              else Real.exp (-(2 * a * (k m) ^ 2))) =
              ∏ m ∈ (Finset.univ.erase i).erase j, Real.exp (-(2 * a * (k m) ^ 2)) :=
            Finset.prod_congr rfl fun m hm => by
              have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
              have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
              simp [hmi, hmj]
          rw [hr, normSq3_eq_sum_sf, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
          ring
        rw [hEq]; refine Integrable.fintype_prod fun m => ?_
        dsimp only [fn]
        by_cases hmi : m = i
        · simp only [hmi, ↓reduceIte]; exact integrable_pow_mul_exp_neg_sq h2a 2
        · by_cases hmj : m = j
          · simp only [hmj, ↓reduceIte, ite_self]; exact integrable_pow_mul_exp_neg_sq h2a 2
          · simp only [hmi, hmj, ↓reduceIte]; exact integrable_exp_neg_c_sq h2a
    refine hdom.mono' ?_ (ae_of_all _ fun k => ?_)
    · have hdot : Continuous fun k : Vec3 => dot3 k (sub3 y z) := by
        unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
      exact ((Complex.continuous_ofReal.comp (((continuous_apply i).pow 2).mul ((continuous_apply j).pow 2) |>.mul
        (Real.continuous_exp.comp ((continuous_normSq3_sf.const_mul (2 * a)).neg)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot)).neg)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, norm_cexp_neg_I_mul_real, mul_one,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_nonneg _))]
  rw [hExpand, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hPair i j).1]
  simp_rw [integral_finsetSum _ fun j _ => (hPair _ j).1, Complex.ofReal_sum, (hPair _ _).2]
  simp_rw [← Finset.mul_sum]
  congr 1
  simp_rw [← integral_finsetSum _ fun j _ => hIntKij _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hIntKij i j]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  have hsq : (normSq3 k) ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (k i) ^ 2 * (k j) ^ 2 := by
    rw [normSq3_eq_sum_sf, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_mul, hsq]

/-- Plancherel's formula for the gradient of `p_a * φ`, for `a > 0` and `φ ∈ L¹(ℝ³)`:
`∫_{ℝ³} |∇(p_a * φ)(x)|² dx = (2π)^{-3} ∫_{ℝ³} |k|² ‖φ̂(k)‖² e^{-2 a |k|²} dk`. -/
theorem gradHeatConv3D_L2_eq_fourier_plancherel
    {a : ℝ} (ha : 0 < a) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    Integrable (fun x : Vec3 => normSq3 (gradScalar3D (heatConv3D a φ) x)) volume ∧
    Integrable (fun k : Vec3 => normSq3 k * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume ∧
    (∫ x : Vec3, normSq3 (gradScalar3D (heatConv3D a φ) x)) =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, normSq3 k * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) := by
  have h2a : 0 < 2 * a := by positivity
  have hPhiHatLe := fourierTransform3D_bound φ
  have hPhiHatCont := fourierTransform3D_continuous φ hφ
  have hKiGauss : ∀ i : Fin 3, Integrable (fun k : Vec3 => (k i) ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume := fun i => by
    let fn : Fin 3 → ℝ → ℝ := fun m u =>
      if m = i then u ^ 2 * Real.exp (-(2 * a * u ^ 2)) else Real.exp (-(2 * a * u ^ 2))
    have hEq : (fun k : Vec3 => (k i) ^ 2 * Real.exp (-(2 * a * normSq3 k))) = fun k => ∏ m : Fin 3, fn m (k m) := by
      funext k; dsimp only [fn]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hr : (∏ m ∈ Finset.univ.erase i, if m = i then (k m) ^ 2 * Real.exp (-(2 * a * (k m) ^ 2))
          else Real.exp (-(2 * a * (k m) ^ 2))) = ∏ m ∈ Finset.univ.erase i, Real.exp (-(2 * a * (k m) ^ 2)) :=
        Finset.prod_congr rfl fun m hm => by simp [(Finset.mem_erase.mp hm).1]
      rw [hr, normSq3_eq_sum_sf, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      ring
    rw [hEq]; refine Integrable.fintype_prod fun m => ?_
    dsimp only [fn]
    by_cases hm : m = i
    · simp only [hm, ↓reduceIte]; exact integrable_pow_mul_exp_neg_sq h2a 2
    · simp only [hm, ↓reduceIte]; exact integrable_exp_neg_c_sq h2a
  have hEachCoord : ∀ i : Fin 3,
      Integrable (fun x : Vec3 => (gradScalar3D (heatConv3D a φ) x i) ^ 2) volume ∧
      Integrable (fun k : Vec3 => (k i) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume ∧
      (∫ x : Vec3, (gradScalar3D (heatConv3D a φ) x i) ^ 2) =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, (k i) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) := by
    intro i
    have hIntRHS_i : Integrable (fun k : Vec3 =>
        (k i) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume := by
      refine ((hKiGauss i).const_mul ((∫ x : Vec3, |φ x|) ^ 2)).mono'
        ((((continuous_apply i).pow 2).mul (hPhiHatCont.norm.pow 2) |>.mul
          (Real.continuous_exp.comp ((continuous_normSq3_sf.const_mul (2 * a)).neg))).aestronglyMeasurable)
        (ae_of_all _ fun k => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_nonneg _))]
      have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hPhiHatLe k) 2) (sq_nonneg (k i))
      have hm2 := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg (-(2 * a * normSq3 k)))
      linarith
    have hKerCont : Continuous (heatKernel3D a) := by
      unfold heatKernel3D
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_normSq3_sf.neg.div_const _))
    have hGCont : Continuous (fun u : Vec3 => gradHeatKernel a u i) := by
      unfold gradHeatKernel
      exact (((continuous_apply i).neg).div_const (2 * a)).mul hKerCont
    let F3 : Vec3 × (Vec3 × Vec3) → ℝ := fun p =>
      gradHeatKernel a (sub3 p.1 p.2.1) i * φ p.2.1 * (gradHeatKernel a (sub3 p.1 p.2.2) i * φ p.2.2)
    have hF3_meas : AEStronglyMeasurable F3 (volume.prod (volume.prod volume)) := by
      have hm1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => gradHeatKernel a (sub3 p.1 p.2.1) i)
          (volume.prod (volume.prod volume)) :=
        (hGCont.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => gradHeatKernel a (sub3 p.1 p.2.2) i)
          (volume.prod (volume.prod volume)) :=
        (hGCont.comp (continuous_fst.sub (continuous_snd.comp continuous_snd))).aestronglyMeasurable
      have hφ1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => φ p.2.1)
          (volume.prod (volume.prod volume)) :=
        hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
      have hφ2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => φ p.2.2)
          (volume.prod (volume.prod volume)) :=
        hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      exact (hm1.mul hφ1).mul (hm2.mul hφ2)
    have hG_sq_int : Integrable (fun x : Vec3 => (gradHeatKernel a x i) ^ 2) volume := by
      refine (gradHeatKernel_overlap_fourier ha i 0 0).1.congr (ae_of_all _ fun x => ?_)
      dsimp only
      have h0 : sub3 x 0 = x := by funext m; simp [sub3]
      rw [h0, sq]
    have hF3_prod : Integrable F3 (volume.prod (volume.prod volume)) := by
      rw [integrable_prod_iff' hF3_meas]
      refine ⟨ae_of_all _ fun yz => ?_, ?_⟩
      · have heq : (fun x : Vec3 => F3 (x, yz)) =
            fun x => (φ yz.1 * φ yz.2) * (gradHeatKernel a (sub3 x yz.1) i * gradHeatKernel a (sub3 x yz.2) i) := by
          funext x; dsimp [F3]; ring
        rw [heq]; exact (gradHeatKernel_overlap_fourier ha i yz.1 yz.2).1.const_mul _
      · have hSliceLe : ∀ yz : Vec3 × Vec3,
            (∫ x : Vec3, ‖F3 (x, yz)‖) ≤ (∫ x : Vec3, (gradHeatKernel a x i) ^ 2) * (|φ yz.1| * |φ yz.2|) := by
          intro yz
          have heq : (fun x : Vec3 => ‖F3 (x, yz)‖) =
              fun x => (|φ yz.1| * |φ yz.2|) * (|gradHeatKernel a (sub3 x yz.1) i| * |gradHeatKernel a (sub3 x yz.2) i|) := by
            funext x; dsimp [F3]; rw [abs_mul, abs_mul, abs_mul]; ring
          rw [heq, integral_const_mul]
          have hAMGM : (∫ x : Vec3, |gradHeatKernel a (sub3 x yz.1) i| * |gradHeatKernel a (sub3 x yz.2) i|) ≤
              ∫ x : Vec3, (gradHeatKernel a x i) ^ 2 := by
            have hi1 : Integrable (fun x : Vec3 => (gradHeatKernel a (sub3 x yz.1) i) ^ 2) volume :=
              hG_sq_int.comp_sub_right yz.1
            have hi2 : Integrable (fun x : Vec3 => (gradHeatKernel a (sub3 x yz.2) i) ^ 2) volume :=
              hG_sq_int.comp_sub_right yz.2
            have hi12 : Integrable (fun x : Vec3 =>
                ((gradHeatKernel a (sub3 x yz.1) i) ^ 2 + (gradHeatKernel a (sub3 x yz.2) i) ^ 2) / 2) volume :=
              (hi1.add hi2).div_const 2
            have hv1 : (∫ x : Vec3, (gradHeatKernel a (sub3 x yz.1) i) ^ 2) = ∫ x : Vec3, (gradHeatKernel a x i) ^ 2 :=
              integral_sub_right_eq_self (f := fun x : Vec3 => (gradHeatKernel a x i) ^ 2) yz.1
            have hv2 : (∫ x : Vec3, (gradHeatKernel a (sub3 x yz.2) i) ^ 2) = ∫ x : Vec3, (gradHeatKernel a x i) ^ 2 :=
              integral_sub_right_eq_self (f := fun x : Vec3 => (gradHeatKernel a x i) ^ 2) yz.2
            have hle := integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
              hi12 (ae_of_all _ fun x => by
                change |gradHeatKernel a (sub3 x yz.1) i| * |gradHeatKernel a (sub3 x yz.2) i| ≤
                  ((gradHeatKernel a (sub3 x yz.1) i) ^ 2 + (gradHeatKernel a (sub3 x yz.2) i) ^ 2) / 2
                nlinarith [sq_nonneg (|gradHeatKernel a (sub3 x yz.1) i| - |gradHeatKernel a (sub3 x yz.2) i|),
                  sq_abs (gradHeatKernel a (sub3 x yz.1) i), sq_abs (gradHeatKernel a (sub3 x yz.2) i)])
            rw [integral_div, integral_add hi1 hi2, hv1, hv2] at hle
            linarith
          have hm := mul_le_mul_of_nonneg_left hAMGM (mul_nonneg (abs_nonneg (φ yz.1)) (abs_nonneg (φ yz.2)))
          linarith
        refine ((hφ.norm.mul_prod hφ.norm).const_mul (∫ x : Vec3, (gradHeatKernel a x i) ^ 2)).mono'
          ((hF3_meas.norm.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right')
          (ae_of_all _ fun yz => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hSliceLe yz
    have hXslice : ∀ x : Vec3,
        (∫ yz : Vec3 × Vec3, F3 (x, yz) ∂(volume.prod volume)) = (gradScalar3D (heatConv3D a φ) x i) ^ 2 := by
      intro x
      rw [gradScalar3D_heatConv3D_eq ha φ hφ x i]
      have hmul := MeasureTheory.integral_prod_mul (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
        (f := fun y : Vec3 => gradHeatKernel a (sub3 x y) i * φ y)
        (g := fun z : Vec3 => gradHeatKernel a (sub3 x z) i * φ z)
      simpa [F3, sq] using hmul
    refine ⟨(hF3_prod.integral_prod_left).congr (ae_of_all _ hXslice), hIntRHS_i, ?_⟩
    apply Complex.ofReal_injective
    have hSwap : (∫ x : Vec3, (gradScalar3D (heatConv3D a φ) x i) ^ 2) =
        ∫ yz : Vec3 × Vec3, (φ yz.1 * φ yz.2) *
          (∫ x : Vec3, gradHeatKernel a (sub3 x yz.1) i * gradHeatKernel a (sub3 x yz.2) i) ∂(volume.prod volume) := by
      calc ∫ x : Vec3, (gradScalar3D (heatConv3D a φ) x i) ^ 2
          = ∫ x : Vec3, (∫ yz : Vec3 × Vec3, F3 (x, yz) ∂(volume.prod volume)) :=
            integral_congr_ae (ae_of_all _ fun x => (hXslice x).symm)
        _ = ∫ yz : Vec3 × Vec3, (∫ x : Vec3, F3 (x, yz)) ∂(volume.prod volume) :=
            MeasureTheory.integral_integral_swap hF3_prod
        _ = _ := integral_congr_ae (ae_of_all _ fun yz => by
            dsimp only
            have heq : (fun x : Vec3 => F3 (x, yz)) =
                fun x => (φ yz.1 * φ yz.2) * (gradHeatKernel a (sub3 x yz.1) i * gradHeatKernel a (sub3 x yz.2) i) := by
              funext x; dsimp [F3]; ring
            rw [heq, integral_const_mul])
    rw [hSwap, Complex.ofReal_mul]
    have hOfL : ((∫ yz : Vec3 × Vec3, (φ yz.1 * φ yz.2) *
          (∫ x : Vec3, gradHeatKernel a (sub3 x yz.1) i * gradHeatKernel a (sub3 x yz.2) i) ∂(volume.prod volume) : ℝ) : ℂ) =
        ∫ yz : Vec3 × Vec3, (((φ yz.1 * φ yz.2) *
          (∫ x : Vec3, gradHeatKernel a (sub3 x yz.1) i * gradHeatKernel a (sub3 x yz.2) i) : ℝ) : ℂ) ∂(volume.prod volume) :=
      integral_ofReal.symm
    have hOfR : ((∫ k : Vec3, (k i) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) =
        ∫ k : Vec3, (((k i) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [hOfL, hOfR]
    let G3 : Vec3 × (Vec3 × Vec3) → ℂ := fun p =>
      (((p.1 i) ^ 2 * Real.exp (-(2 * a * normSq3 p.1)) : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (dot3 p.1 p.2.1 : ℂ))) * (φ p.2.1 : ℂ)) *
        (Complex.exp (Complex.I * (dot3 p.1 p.2.2 : ℂ)) * (φ p.2.2 : ℂ))
    have hG3_int : Integrable G3 (volume.prod (volume.prod volume)) := by
      have hdom : Integrable (fun p : Vec3 × (Vec3 × Vec3) =>
          ((p.1 i) ^ 2 * Real.exp (-(2 * a * normSq3 p.1))) * (|φ p.2.1| * |φ p.2.2|))
          (volume.prod (volume.prod volume)) :=
        (hKiGauss i).mul_prod (hφ.norm.mul_prod hφ.norm)
      refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
      · have hdot1 : Continuous fun p : Vec3 × (Vec3 × Vec3) => dot3 p.1 p.2.1 := by
          unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
        have hdot2 : Continuous fun p : Vec3 × (Vec3 × Vec3) => dot3 p.1 p.2.2 := by
          unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
        have he0 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) =>
            (((p.1 i) ^ 2 * Real.exp (-(2 * a * normSq3 p.1)) : ℝ) : ℂ)) (volume.prod (volume.prod volume)) :=
          (Complex.continuous_ofReal.comp ((((continuous_apply i).comp continuous_fst).pow 2).mul
            (Real.continuous_exp.comp (((continuous_normSq3_sf.comp continuous_fst).const_mul (2 * a)).neg)))).aestronglyMeasurable
        have he1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) =>
            Complex.exp (-(Complex.I * (dot3 p.1 p.2.1 : ℂ)))) (volume.prod (volume.prod volume)) :=
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot1)).neg).aestronglyMeasurable
        have he2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) =>
            Complex.exp (Complex.I * (dot3 p.1 p.2.2 : ℂ))) (volume.prod (volume.prod volume)) :=
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot2))).aestronglyMeasurable
        have hφ1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => (φ p.2.1 : ℂ))
            (volume.prod (volume.prod volume)) :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
        have hφ2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => (φ p.2.2 : ℂ))
            (volume.prod (volume.prod volume)) :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
        exact (he0.mul (he1.mul hφ1)).mul (he2.mul hφ2)
      · dsimp [G3]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)),
          norm_cexp_neg_I_mul_real,
          show Complex.I * (dot3 p.1 p.2.2 : ℂ) = ((dot3 p.1 p.2.2 : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [show (p.1 i) ^ 2 * Real.exp (-(2 * a * normSq3 p.1)) * (1 * |φ p.2.1|) * (1 * |φ p.2.2|) =
            (p.1 i) ^ 2 * Real.exp (-(2 * a * normSq3 p.1)) * (|φ p.2.1| * |φ p.2.2|) by ring]
    have hLHS : (∫ yz : Vec3 × Vec3,
        (((φ yz.1 * φ yz.2) * (∫ x : Vec3, gradHeatKernel a (sub3 x yz.1) i * gradHeatKernel a (sub3 x yz.2) i) : ℝ) : ℂ)
        ∂(volume.prod volume)) =
        (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) * ∫ yz : Vec3 × Vec3, (∫ k : Vec3, G3 (k, yz)) ∂(volume.prod volume) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun yz => ?_)
      dsimp only
      push_cast
      rw [(gradHeatKernel_overlap_fourier ha i yz.1 yz.2).2]
      set I := ∫ k : Vec3, (((k i) ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (dot3 k (sub3 yz.1 yz.2) : ℂ)))
      have hcomm : (φ yz.1 : ℂ) * (φ yz.2 : ℂ) * ((((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) * I) =
          (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) * (((φ yz.1 : ℂ) * (φ yz.2 : ℂ)) * I) := by ring
      rw [hcomm]; congr 1
      dsimp only [I]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      dsimp only [G3]
      have hdot_sub : dot3 k (sub3 yz.1 yz.2) = dot3 k yz.1 - dot3 k yz.2 := by
        simp only [dot3, sub3, Fin.sum_univ_three]; ring
      rw [hdot_sub, Complex.ofReal_sub, mul_sub, neg_sub,
        show Complex.I * (dot3 k yz.2 : ℂ) - Complex.I * (dot3 k yz.1 : ℂ) =
          -(Complex.I * (dot3 k yz.1 : ℂ)) + Complex.I * (dot3 k yz.2 : ℂ) by ring,
        Complex.exp_add]
      ring
    have hRHS : (∫ k : Vec3, (∫ yz : Vec3 × Vec3, G3 (k, yz) ∂(volume.prod volume))) =
        ∫ k : Vec3, (((k i) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) := by
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      dsimp only
      have hfac : (fun yz : Vec3 × Vec3 => G3 (k, yz)) =
          fun yz => (((k i) ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
            ((Complex.exp (-(Complex.I * (dot3 k yz.1 : ℂ))) * (φ yz.1 : ℂ)) *
             (Complex.exp (Complex.I * (dot3 k yz.2 : ℂ)) * (φ yz.2 : ℂ))) := by
        funext yz; dsimp [G3]; ring
      rw [hfac, integral_const_mul,
        MeasureTheory.integral_prod_mul
          (f := fun y : Vec3 => Complex.exp (-(Complex.I * (dot3 k y : ℂ))) * (φ y : ℂ))
          (g := fun z : Vec3 => Complex.exp (Complex.I * (dot3 k z : ℂ)) * (φ z : ℂ))]
      have hconj : (∫ z : Vec3, Complex.exp (Complex.I * (dot3 k z : ℂ)) * (φ z : ℂ)) =
          starRingEnd ℂ (fourierTransform3D φ k) := by
        unfold fourierTransform3D; rw [← integral_conj]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp [Complex.conj_I]
      rw [hconj]
      change (((k i) ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
          (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D φ k)) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [hLHS, ← MeasureTheory.integral_integral_swap hG3_int, hRHS]
  have hSumX : (fun x : Vec3 => normSq3 (gradScalar3D (heatConv3D a φ) x)) =
      fun x => ∑ i : Fin 3, (gradScalar3D (heatConv3D a φ) x i) ^ 2 := funext fun x => normSq3_eq_sum_sf _
  have hSumK : (fun k : Vec3 => normSq3 k * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) =
      fun k => ∑ i : Fin 3, (k i) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) := by
    funext k; rw [normSq3_eq_sum_sf, Finset.sum_mul, Finset.sum_mul]
  rw [hSumX, hSumK]
  refine ⟨integrable_finsetSum _ fun i _ => (hEachCoord i).1,
    integrable_finsetSum _ fun i _ => (hEachCoord i).2.1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hEachCoord i).1,
    integral_finsetSum _ fun i _ => (hEachCoord i).2.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hEachCoord i).2.2

/-- Plancherel's formula for the Laplacian of `p_a * φ`, for `a > 0` and `φ ∈ L¹(ℝ³)`:
`∫_{ℝ³} (Δ(p_a * φ)(x))² dx = (2π)^{-3} ∫_{ℝ³} |k|⁴ ‖φ̂(k)‖² e^{-2 a |k|²} dk`. -/
theorem laplacianHeatConv3D_L2_eq_fourier_plancherel
    {a : ℝ} (ha : 0 < a) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    Integrable (fun x : Vec3 => (laplacian3D (heatConv3D a φ) x) ^ 2) volume ∧
    Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume ∧
    (∫ x : Vec3, (laplacian3D (heatConv3D a φ) x) ^ 2) =
      (2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) := by
  have h2a : 0 < 2 * a := by positivity
  have hPhiHatLe := fourierTransform3D_bound φ
  have hPhiHatCont := fourierTransform3D_continuous φ hφ
  have hK4Gauss : Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume := by
    have hEq : (fun k : Vec3 => (normSq3 k) ^ 2 * Real.exp (-(2 * a * normSq3 k))) =
        fun k => ∑ i : Fin 3, ∑ j : Fin 3, (k i) ^ 2 * (k j) ^ 2 * Real.exp (-(2 * a * normSq3 k)) := by
      funext k; rw [normSq3_eq_sum_sf, sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.sum_mul]
    rw [hEq]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      let fn : Fin 3 → ℝ → ℝ := fun m u =>
        if m = i then u ^ 4 * Real.exp (-(2 * a * u ^ 2)) else Real.exp (-(2 * a * u ^ 2))
      have h1 : (fun k : Vec3 => (k i) ^ 2 * (k i) ^ 2 * Real.exp (-(2 * a * normSq3 k))) =
          fun k => ∏ m : Fin 3, fn m (k m) := by
        funext k; dsimp only [fn]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hr : (∏ m ∈ Finset.univ.erase i, if m = i then (k m) ^ 4 * Real.exp (-(2 * a * (k m) ^ 2))
            else Real.exp (-(2 * a * (k m) ^ 2))) = ∏ m ∈ Finset.univ.erase i, Real.exp (-(2 * a * (k m) ^ 2)) :=
          Finset.prod_congr rfl fun m hm => by simp [(Finset.mem_erase.mp hm).1]
        rw [hr, normSq3_eq_sum_sf, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; ring
      rw [h1]; refine Integrable.fintype_prod fun m => ?_
      dsimp only [fn]
      by_cases hm : m = i
      · simp only [hm, ↓reduceIte]; exact integrable_pow_mul_exp_neg_sq h2a 4
      · simp only [hm, ↓reduceIte]; exact integrable_exp_neg_c_sq h2a
    · let fn : Fin 3 → ℝ → ℝ := fun m u =>
        if m = i then u ^ 2 * Real.exp (-(2 * a * u ^ 2))
        else if m = j then u ^ 2 * Real.exp (-(2 * a * u ^ 2))
        else Real.exp (-(2 * a * u ^ 2))
      have h1 : (fun k : Vec3 => (k i) ^ 2 * (k j) ^ 2 * Real.exp (-(2 * a * normSq3 k))) =
          fun k => ∏ m : Fin 3, fn m (k m) := by
        funext k; dsimp only [fn]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        simp only [↓reduceIte, Ne.symm hij]
        have hr : (∏ m ∈ (Finset.univ.erase i).erase j, if m = i then (k m) ^ 2 * Real.exp (-(2 * a * (k m) ^ 2))
            else if m = j then (k m) ^ 2 * Real.exp (-(2 * a * (k m) ^ 2))
            else Real.exp (-(2 * a * (k m) ^ 2))) =
            ∏ m ∈ (Finset.univ.erase i).erase j, Real.exp (-(2 * a * (k m) ^ 2)) :=
          Finset.prod_congr rfl fun m hm => by
            have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
            have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            simp [hmi, hmj]
        rw [hr, normSq3_eq_sum_sf, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]; ring
      rw [h1]; refine Integrable.fintype_prod fun m => ?_
      dsimp only [fn]
      by_cases hmi : m = i
      · simp only [hmi, ↓reduceIte]; exact integrable_pow_mul_exp_neg_sq h2a 2
      · by_cases hmj : m = j
        · simp only [hmj, ↓reduceIte, ite_self]; exact integrable_pow_mul_exp_neg_sq h2a 2
        · simp only [hmi, hmj, ↓reduceIte]; exact integrable_exp_neg_c_sq h2a
  have hIntRHS : Integrable (fun k : Vec3 =>
      (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume := by
    refine (hK4Gauss.const_mul ((∫ x : Vec3, |φ x|) ^ 2)).mono'
      (((continuous_normSq3_sf.pow 2).mul (hPhiHatCont.norm.pow 2) |>.mul
        (Real.continuous_exp.comp ((continuous_normSq3_sf.const_mul (2 * a)).neg))).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_nonneg _))]
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hPhiHatLe k) 2) (sq_nonneg (normSq3 k))
    have hm2 := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg (-(2 * a * normSq3 k)))
    linarith
  have hKerCont : Continuous (heatKernel3D a) := by
    unfold heatKernel3D
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_normSq3_sf.neg.div_const _))
  have hLCont : Continuous (laplacianHeatKernel a) := by
    unfold laplacianHeatKernel
    exact ((continuous_normSq3_sf.div_const (4 * a ^ 2)).sub continuous_const).mul hKerCont
  let F3 : Vec3 × (Vec3 × Vec3) → ℝ := fun p =>
    laplacianHeatKernel a (sub3 p.1 p.2.1) * φ p.2.1 * (laplacianHeatKernel a (sub3 p.1 p.2.2) * φ p.2.2)
  have hF3_meas : AEStronglyMeasurable F3 (volume.prod (volume.prod volume)) := by
    have hm1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => laplacianHeatKernel a (sub3 p.1 p.2.1))
        (volume.prod (volume.prod volume)) :=
      (hLCont.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => laplacianHeatKernel a (sub3 p.1 p.2.2))
        (volume.prod (volume.prod volume)) :=
      (hLCont.comp (continuous_fst.sub (continuous_snd.comp continuous_snd))).aestronglyMeasurable
    have hφ1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => φ p.2.1)
        (volume.prod (volume.prod volume)) :=
      hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
    have hφ2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => φ p.2.2)
        (volume.prod (volume.prod volume)) :=
      hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
    exact (hm1.mul hφ1).mul (hm2.mul hφ2)
  have hL_sq_int : Integrable (fun x : Vec3 => (laplacianHeatKernel a x) ^ 2) volume := by
    refine (laplacianHeatKernel_overlap_fourier ha 0 0).1.congr (ae_of_all _ fun x => ?_)
    dsimp only
    have h0 : sub3 x 0 = x := by funext m; simp [sub3]
    rw [h0, sq]
  have hF3_prod : Integrable F3 (volume.prod (volume.prod volume)) := by
    rw [integrable_prod_iff' hF3_meas]
    refine ⟨ae_of_all _ fun yz => ?_, ?_⟩
    · have heq : (fun x : Vec3 => F3 (x, yz)) =
          fun x => (φ yz.1 * φ yz.2) * (laplacianHeatKernel a (sub3 x yz.1) * laplacianHeatKernel a (sub3 x yz.2)) := by
        funext x; dsimp [F3]; ring
      rw [heq]; exact (laplacianHeatKernel_overlap_fourier ha yz.1 yz.2).1.const_mul _
    · have hSliceLe : ∀ yz : Vec3 × Vec3,
          (∫ x : Vec3, ‖F3 (x, yz)‖) ≤ (∫ x : Vec3, (laplacianHeatKernel a x) ^ 2) * (|φ yz.1| * |φ yz.2|) := by
        intro yz
        have heq : (fun x : Vec3 => ‖F3 (x, yz)‖) =
            fun x => (|φ yz.1| * |φ yz.2|) * (|laplacianHeatKernel a (sub3 x yz.1)| * |laplacianHeatKernel a (sub3 x yz.2)|) := by
          funext x; dsimp [F3]; rw [abs_mul, abs_mul, abs_mul]; ring
        rw [heq, integral_const_mul]
        have hi1 : Integrable (fun x : Vec3 => (laplacianHeatKernel a (sub3 x yz.1)) ^ 2) volume :=
          hL_sq_int.comp_sub_right yz.1
        have hi2 : Integrable (fun x : Vec3 => (laplacianHeatKernel a (sub3 x yz.2)) ^ 2) volume :=
          hL_sq_int.comp_sub_right yz.2
        have hi12 : Integrable (fun x : Vec3 =>
            ((laplacianHeatKernel a (sub3 x yz.1)) ^ 2 + (laplacianHeatKernel a (sub3 x yz.2)) ^ 2) / 2) volume :=
          (hi1.add hi2).div_const 2
        have hv1 : (∫ x : Vec3, (laplacianHeatKernel a (sub3 x yz.1)) ^ 2) = ∫ x : Vec3, (laplacianHeatKernel a x) ^ 2 :=
          integral_sub_right_eq_self (f := fun x : Vec3 => (laplacianHeatKernel a x) ^ 2) yz.1
        have hv2 : (∫ x : Vec3, (laplacianHeatKernel a (sub3 x yz.2)) ^ 2) = ∫ x : Vec3, (laplacianHeatKernel a x) ^ 2 :=
          integral_sub_right_eq_self (f := fun x : Vec3 => (laplacianHeatKernel a x) ^ 2) yz.2
        have hAMGM := integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
          hi12 (ae_of_all _ fun x => by
            change |laplacianHeatKernel a (sub3 x yz.1)| * |laplacianHeatKernel a (sub3 x yz.2)| ≤
              ((laplacianHeatKernel a (sub3 x yz.1)) ^ 2 + (laplacianHeatKernel a (sub3 x yz.2)) ^ 2) / 2
            nlinarith [sq_nonneg (|laplacianHeatKernel a (sub3 x yz.1)| - |laplacianHeatKernel a (sub3 x yz.2)|),
              sq_abs (laplacianHeatKernel a (sub3 x yz.1)), sq_abs (laplacianHeatKernel a (sub3 x yz.2))])
        rw [integral_div, integral_add hi1 hi2, hv1, hv2] at hAMGM
        have hm := mul_le_mul_of_nonneg_left (show (∫ x : Vec3, |laplacianHeatKernel a (sub3 x yz.1)| *
            |laplacianHeatKernel a (sub3 x yz.2)|) ≤ ∫ x : Vec3, (laplacianHeatKernel a x) ^ 2 by linarith)
          (mul_nonneg (abs_nonneg (φ yz.1)) (abs_nonneg (φ yz.2)))
        linarith
      refine ((hφ.norm.mul_prod hφ.norm).const_mul (∫ x : Vec3, (laplacianHeatKernel a x) ^ 2)).mono'
        ((hF3_meas.norm.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving).integral_prod_right')
        (ae_of_all _ fun yz => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hSliceLe yz
  have hXslice : ∀ x : Vec3,
      (∫ yz : Vec3 × Vec3, F3 (x, yz) ∂(volume.prod volume)) = (laplacian3D (heatConv3D a φ) x) ^ 2 := by
    intro x
    rw [laplacian3D_heatConv3D_eq ha φ hφ x]
    have hmul := MeasureTheory.integral_prod_mul (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
      (f := fun y : Vec3 => laplacianHeatKernel a (sub3 x y) * φ y)
      (g := fun z : Vec3 => laplacianHeatKernel a (sub3 x z) * φ z)
    simpa [F3, sq] using hmul
  refine ⟨(hF3_prod.integral_prod_left).congr (ae_of_all _ hXslice), hIntRHS, ?_⟩
  apply Complex.ofReal_injective
  have hSwap : (∫ x : Vec3, (laplacian3D (heatConv3D a φ) x) ^ 2) =
      ∫ yz : Vec3 × Vec3, (φ yz.1 * φ yz.2) *
        (∫ x : Vec3, laplacianHeatKernel a (sub3 x yz.1) * laplacianHeatKernel a (sub3 x yz.2)) ∂(volume.prod volume) := by
    calc ∫ x : Vec3, (laplacian3D (heatConv3D a φ) x) ^ 2
        = ∫ x : Vec3, (∫ yz : Vec3 × Vec3, F3 (x, yz) ∂(volume.prod volume)) :=
          integral_congr_ae (ae_of_all _ fun x => (hXslice x).symm)
      _ = ∫ yz : Vec3 × Vec3, (∫ x : Vec3, F3 (x, yz)) ∂(volume.prod volume) :=
          MeasureTheory.integral_integral_swap hF3_prod
      _ = _ := integral_congr_ae (ae_of_all _ fun yz => by
          dsimp only
          have heq : (fun x : Vec3 => F3 (x, yz)) =
              fun x => (φ yz.1 * φ yz.2) * (laplacianHeatKernel a (sub3 x yz.1) * laplacianHeatKernel a (sub3 x yz.2)) := by
            funext x; dsimp [F3]; ring
          rw [heq, integral_const_mul])
  rw [hSwap, Complex.ofReal_mul]
  have hOfL : ((∫ yz : Vec3 × Vec3, (φ yz.1 * φ yz.2) *
        (∫ x : Vec3, laplacianHeatKernel a (sub3 x yz.1) * laplacianHeatKernel a (sub3 x yz.2)) ∂(volume.prod volume) : ℝ) : ℂ) =
      ∫ yz : Vec3 × Vec3, (((φ yz.1 * φ yz.2) *
        (∫ x : Vec3, laplacianHeatKernel a (sub3 x yz.1) * laplacianHeatKernel a (sub3 x yz.2)) : ℝ) : ℂ) ∂(volume.prod volume) :=
    integral_ofReal.symm
  have hOfR : ((∫ k : Vec3, (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) =
      ∫ k : Vec3, (((normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) :=
    integral_ofReal.symm
  rw [hOfL, hOfR]
  let G3 : Vec3 × (Vec3 × Vec3) → ℂ := fun p =>
    (((normSq3 p.1) ^ 2 * Real.exp (-(2 * a * normSq3 p.1)) : ℝ) : ℂ) *
      (Complex.exp (-(Complex.I * (dot3 p.1 p.2.1 : ℂ))) * (φ p.2.1 : ℂ)) *
      (Complex.exp (Complex.I * (dot3 p.1 p.2.2 : ℂ)) * (φ p.2.2 : ℂ))
  have hG3_int : Integrable G3 (volume.prod (volume.prod volume)) := by
    have hdom : Integrable (fun p : Vec3 × (Vec3 × Vec3) =>
        ((normSq3 p.1) ^ 2 * Real.exp (-(2 * a * normSq3 p.1))) * (|φ p.2.1| * |φ p.2.2|))
        (volume.prod (volume.prod volume)) :=
      hK4Gauss.mul_prod (hφ.norm.mul_prod hφ.norm)
    refine hdom.mono' ?_ (ae_of_all _ fun p => ?_)
    · have hdot1 : Continuous fun p : Vec3 × (Vec3 × Vec3) => dot3 p.1 p.2.1 := by
        unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
      have hdot2 : Continuous fun p : Vec3 × (Vec3 × Vec3) => dot3 p.1 p.2.2 := by
        unfold dot3; simp only [Fin.sum_univ_three]; fun_prop
      have he0 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) =>
          (((normSq3 p.1) ^ 2 * Real.exp (-(2 * a * normSq3 p.1)) : ℝ) : ℂ)) (volume.prod (volume.prod volume)) :=
        (Complex.continuous_ofReal.comp (((continuous_normSq3_sf.comp continuous_fst).pow 2).mul
          (Real.continuous_exp.comp (((continuous_normSq3_sf.comp continuous_fst).const_mul (2 * a)).neg)))).aestronglyMeasurable
      have he1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) =>
          Complex.exp (-(Complex.I * (dot3 p.1 p.2.1 : ℂ)))) (volume.prod (volume.prod volume)) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot1)).neg).aestronglyMeasurable
      have he2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) =>
          Complex.exp (Complex.I * (dot3 p.1 p.2.2 : ℂ))) (volume.prod (volume.prod volume)) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot2))).aestronglyMeasurable
      have hφ1 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => (φ p.2.1 : ℂ))
          (volume.prod (volume.prod volume)) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
      have hφ2 : AEStronglyMeasurable (fun p : Vec3 × (Vec3 × Vec3) => (φ p.2.2 : ℂ))
          (volume.prod (volume.prod volume)) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      exact (he0.mul (he1.mul hφ1)).mul (he2.mul hφ2)
    · dsimp [G3]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)),
        norm_cexp_neg_I_mul_real,
        show Complex.I * (dot3 p.1 p.2.2 : ℂ) = ((dot3 p.1 p.2.2 : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [show (normSq3 p.1) ^ 2 * Real.exp (-(2 * a * normSq3 p.1)) * (1 * |φ p.2.1|) * (1 * |φ p.2.2|) =
          (normSq3 p.1) ^ 2 * Real.exp (-(2 * a * normSq3 p.1)) * (|φ p.2.1| * |φ p.2.2|) by ring]
  have hLHS : (∫ yz : Vec3 × Vec3,
      (((φ yz.1 * φ yz.2) * (∫ x : Vec3, laplacianHeatKernel a (sub3 x yz.1) * laplacianHeatKernel a (sub3 x yz.2)) : ℝ) : ℂ)
      ∂(volume.prod volume)) =
      (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) * ∫ yz : Vec3 × Vec3, (∫ k : Vec3, G3 (k, yz)) ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun yz => ?_)
    dsimp only
    push_cast
    rw [(laplacianHeatKernel_overlap_fourier ha yz.1 yz.2).2]
    set I := ∫ k : Vec3, (((normSq3 k) ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (dot3 k (sub3 yz.1 yz.2) : ℂ)))
    have hcomm : (φ yz.1 : ℂ) * (φ yz.2 : ℂ) * ((((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) * I) =
        (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) * (((φ yz.1 : ℂ) * (φ yz.2 : ℂ)) * I) := by ring
    rw [hcomm]; congr 1
    dsimp only [I]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only [G3]
    have hdot_sub : dot3 k (sub3 yz.1 yz.2) = dot3 k yz.1 - dot3 k yz.2 := by
      simp only [dot3, sub3, Fin.sum_univ_three]; ring
    rw [hdot_sub, Complex.ofReal_sub, mul_sub, neg_sub,
      show Complex.I * (dot3 k yz.2 : ℂ) - Complex.I * (dot3 k yz.1 : ℂ) =
        -(Complex.I * (dot3 k yz.1 : ℂ)) + Complex.I * (dot3 k yz.2 : ℂ) by ring,
      Complex.exp_add]
    ring
  have hRHS : (∫ k : Vec3, (∫ yz : Vec3 × Vec3, G3 (k, yz) ∂(volume.prod volume))) =
      ∫ k : Vec3, (((normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    have hfac : (fun yz : Vec3 × Vec3 => G3 (k, yz)) =
        fun yz => (((normSq3 k) ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
          ((Complex.exp (-(Complex.I * (dot3 k yz.1 : ℂ))) * (φ yz.1 : ℂ)) *
           (Complex.exp (Complex.I * (dot3 k yz.2 : ℂ)) * (φ yz.2 : ℂ))) := by
      funext yz; dsimp [G3]; ring
    rw [hfac, integral_const_mul,
      MeasureTheory.integral_prod_mul
        (f := fun y : Vec3 => Complex.exp (-(Complex.I * (dot3 k y : ℂ))) * (φ y : ℂ))
        (g := fun z : Vec3 => Complex.exp (Complex.I * (dot3 k z : ℂ)) * (φ z : ℂ))]
    have hconj : (∫ z : Vec3, Complex.exp (Complex.I * (dot3 k z : ℂ)) * (φ z : ℂ)) =
        starRingEnd ℂ (fourierTransform3D φ k) := by
      unfold fourierTransform3D; rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp [Complex.conj_I]
    rw [hconj]
    change (((normSq3 k) ^ 2 * Real.exp (-(2 * a * normSq3 k)) : ℝ) : ℂ) *
        (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D φ k)) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [hLHS, ← MeasureTheory.integral_integral_swap hG3_int, hRHS]

/-- Theorem 7.1, decay of the Laplacian of the heat flow in `L²`, for `φ ∈ L¹(ℝ³)` and `r > 0`. If `|k|² φ̂ ∈ L²`, then
`‖Δ(p_{Dr} * φ)‖_{L²(ℝ³)} ≤ C (1 + r)^{-7/4}`. If also `φ` has integral zero and `|x| φ` is integrable, the bound is
`C (1 + r)^{-9/4}`. -/
theorem spatial_laplacian_heat_decay_L2_proof
    {D : ℝ} (hD : 0 < D) (φ : Vec3 → ℝ)
    (hφ : Integrable φ volume)
    (hIntLap : Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2) volume) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      Integrable (fun x : Vec3 => (laplacian3D (heatConv3D (D * r) φ) x) ^ 2) volume ∧
      Real.sqrt (∫ x : Vec3, (laplacian3D (heatConv3D (D * r) φ) x) ^ 2) ≤
        C * (1 + r) ^ (-((7 : ℝ) / 4))) ∧
    ((∫ x : Vec3, φ x) = 0 →
      Integrable (fun x : Vec3 => norm3 x * |φ x|) volume →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ r : ℝ, 0 < r →
        Real.sqrt (∫ x : Vec3, (laplacian3D (heatConv3D (D * r) φ) x) ^ 2) ≤
          C' * (1 + r) ^ (-((9 : ℝ) / 4))) := by
  have hPhiHatLe : ∀ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 ≤ (∫ x : Vec3, |φ x|) ^ 2 := fun k =>
    pow_le_pow_left₀ (norm_nonneg _) (fourierTransform3D_bound φ k) 2
  have hLap := laplacian_heat_decay_L2_proof hD (sq_nonneg (∫ x : Vec3, |φ x|))
    (fun k => ‖fourierTransform3D φ k‖ ^ 2) (fun _ => sq_nonneg _) hPhiHatLe hIntLap
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, hDec⟩ := hLap.1
    refine ⟨C, hC, fun r hr => ?_⟩
    have hP := laplacianHeatConv3D_L2_eq_fourier_plancherel (mul_pos hD hr) φ hφ
    refine ⟨hP.1, ?_⟩
    rw [hP.2.2]
    have hEq : (fun k : Vec3 => (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * (D * r) * normSq3 k))) =
        fun k => (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * D * r * normSq3 k)) := by
      funext k; congr 2; ring
    rw [hEq]
    exact (hDec r hr.le).2
  · intro hMeanZero hFirstMom
    set C₀ : ℝ := (∫ x : Vec3, norm3 x * |φ x|) ^ 2
    have hBound : ∀ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 ≤ C₀ * normSq3 k := fun k =>
      mean_zero_fourier_first_moment_bound φ hφ hMeanZero hFirstMom k
    obtain ⟨C', hC', hDec'⟩ := hLap.2 C₀ (sq_nonneg _) hBound
    refine ⟨C', hC', fun r hr => ?_⟩
    have hP := laplacianHeatConv3D_L2_eq_fourier_plancherel (mul_pos hD hr) φ hφ
    rw [hP.2.2]
    have hEq : (fun k : Vec3 => (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * (D * r) * normSq3 k))) =
        fun k => (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * D * r * normSq3 k)) := by
      funext k; congr 2; ring
    rw [hEq]
    exact hDec' r hr.le

end HardSphereFluctuations.Proofs
