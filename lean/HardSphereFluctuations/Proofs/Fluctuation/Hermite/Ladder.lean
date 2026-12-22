-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.FluctuatingFluid
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Ladder relations of the Hermite functions

The Gaussian is a Schwartz function, and `x_i ψ_j - ∂_i ψ_j = √(2 (j_i + 1)) ψ_{j + e_i}`,
`x_i ψ_j + ∂_i ψ_j = √(2 j_i) ψ_{j - e_i}`. So all Hermite functions are Schwartz functions.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.HermiteAux

open scoped BigOperators LineDeriv SchwartzMap ContDiff
open MeasureTheory Polynomial

/-! ### One variable -/

/-- `He_{n+1}' = (n + 1) He_n`. -/
lemma derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = ((n : ℤ[X]) + 1) * hermite n := by
  induction n with
  | zero => simp [hermite_succ]
  | succ n ih =>
    have h1 : derivative (derivative (hermite (n + 1))) = ((n : ℤ[X]) + 1) * derivative (hermite n) := by
      rw [ih]; simp
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, h1, ih, one_mul,
      hermite_succ n]
    push_cast
    ring

/-- The value of `He_n`. -/
noncomputable def He (n : ℕ) (y : ℝ) : ℝ := aeval y (hermite n)

lemma He_succ (n : ℕ) (y : ℝ) : He (n + 1) y = y * He n y - aeval y (derivative (hermite n)) := by
  unfold He; rw [hermite_succ]; simp

lemma aeval_derivative_hermite (n : ℕ) (y : ℝ) :
    aeval y (derivative (hermite n)) = (n : ℝ) * He (n - 1) y := by
  cases n with
  | zero => simp
  | succ n => rw [derivative_hermite_succ]; simp [He]

/-- The normalization of `hermiteFn`. -/
noncomputable def cn (n : ℕ) : ℝ := (Real.sqrt (n.factorial * Real.sqrt Real.pi))⁻¹

lemma cn_succ (n : ℕ) : cn n = Real.sqrt (n + 1) * cn (n + 1) := by
  unfold cn
  have h0 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h1 : Real.sqrt ((n + 1).factorial * Real.sqrt Real.pi) =
      Real.sqrt (n + 1) * Real.sqrt (n.factorial * Real.sqrt Real.pi) := by
    rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ]
    push_cast; ring_nf
  rw [h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]

lemma hermiteFn_eq (n : ℕ) (x : ℝ) :
    hermiteFn n x = cn n * He n (Real.sqrt 2 * x) * Real.exp (-(x ^ 2) / 2) := rfl

lemma hasDerivAt_hermiteFn (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFn n) (cn n * (Real.sqrt 2 * (n * He (n - 1) (Real.sqrt 2 * x)) -
      x * He n (Real.sqrt 2 * x)) * Real.exp (-(x ^ 2) / 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.sqrt 2 * x) (Real.sqrt 2) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.sqrt 2)
  have h2 : HasDerivAt (fun x : ℝ => He n (Real.sqrt 2 * x))
      ((n * He (n - 1) (Real.sqrt 2 * x)) * Real.sqrt 2) x := by
    rw [← aeval_derivative_hermite]
    exact ((hermite n).hasDerivAt_aeval (Real.sqrt 2 * x)).comp x h1
  have h3 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
    have h : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-x) x := by
      have := ((hasDerivAt_pow 2 x).neg.div_const 2)
      refine this.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    exact h.exp
  have h := (h2.const_mul (cn n)).mul h3
  refine h.congr_deriv ?_
  ring

lemma sqrt_two_mul (a : ℝ) : Real.sqrt (2 * a) = Real.sqrt 2 * Real.sqrt a :=
  Real.sqrt_mul (by norm_num) a

lemma sqrt_two_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- `x ψ_n - ψ_n' = √(2 (n + 1)) ψ_{n+1}`. -/
lemma hermiteFn_raise (n : ℕ) (x : ℝ) :
    x * hermiteFn n x - deriv (hermiteFn n) x = Real.sqrt (2 * (n + 1)) * hermiteFn (n + 1) x := by
  rw [(hasDerivAt_hermiteFn n x).deriv, hermiteFn_eq, hermiteFn_eq, He_succ, aeval_derivative_hermite,
    sqrt_two_mul, cn_succ n]
  linear_combination (-(Real.sqrt (n + 1) * cn (n + 1) * x * He n (Real.sqrt 2 * x) *
    Real.exp (-(x ^ 2) / 2))) * sqrt_two_sq

/-- `x ψ_n + ψ_n' = √(2 n) ψ_{n-1}`. -/
lemma hermiteFn_lower (n : ℕ) (x : ℝ) :
    x * hermiteFn n x + deriv (hermiteFn n) x = Real.sqrt (2 * n) * hermiteFn (n - 1) x := by
  rw [(hasDerivAt_hermiteFn n x).deriv, hermiteFn_eq, hermiteFn_eq]
  cases n with
  | zero => simp; ring
  | succ n =>
    have h : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = n + 1 := Real.mul_self_sqrt (by positivity)
    rw [Nat.add_sub_cancel, sqrt_two_mul, cn_succ n]
    push_cast
    linear_combination (-(Real.sqrt 2 * cn (n + 1) * He n (Real.sqrt 2 * x) *
      Real.exp (-(x ^ 2) / 2))) * h

/-! ### The Gaussian -/

/-- The Gaussian exponent. -/
noncomputable def gaussExp (x : Vec3) : ℝ := -(∑ i : Fin 3, x i ^ 2) / 2

lemma gaussExp_temperate : gaussExp.HasTemperateGrowth := by
  have h : ∀ i : Fin 3, (fun x : Vec3 => x i).HasTemperateGrowth := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasTemperateGrowth
  have h1 : gaussExp = fun x : Vec3 => (-(1 / 2 : ℝ)) * ∑ i : Fin 3, (x i) ^ 2 := by
    funext x; unfold gaussExp; ring
  rw [h1]
  exact (Function.HasTemperateGrowth.const _).mul
    (Function.HasTemperateGrowth.sum fun i _ => (h i).pow 2)

lemma gaussExp_le (x : Vec3) : gaussExp x ≤ -‖x‖ ^ 2 / 2 := by
  have h : ‖x‖ ≤ Real.sqrt (∑ i : Fin 3, x i ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i))
  have h2 : ‖x‖ ^ 2 ≤ ∑ i : Fin 3, x i ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Real.sq_sqrt ?_).le
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold gaussExp
  linarith

/-- The Gaussian decays faster than any power. -/
lemma pow_mul_gauss_le (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ m * Real.exp (-r ^ 2 / 2) ≤ m.factorial * Real.exp 2 := by
  have h1 : (1 + r) ^ m ≤ m.factorial * Real.exp (1 + r) := by
    have h := Real.pow_div_factorial_le_exp (1 + r) (by positivity) m
    rwa [div_le_iff₀ (by positivity), mul_comm] at h
  calc (1 + r) ^ m * Real.exp (-r ^ 2 / 2)
      ≤ m.factorial * Real.exp (1 + r) * Real.exp (-r ^ 2 / 2) := by gcongr
    _ = m.factorial * Real.exp (1 + r + -r ^ 2 / 2) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ m.factorial * Real.exp 2 := by
        gcongr
        nlinarith [sq_nonneg (r - 1)]

lemma gauss_decay (k n : ℕ) :
    ∃ C : ℝ, ∀ x : Vec3, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Real.exp ∘ gaussExp) x‖ ≤ C := by
  obtain ⟨m, K, hK, hb⟩ := gaussExp_temperate.norm_iteratedFDeriv_le_uniform n
  refine ⟨n.factorial * (K + 1) ^ n * ((k + m * n).factorial * Real.exp 2), fun x => ?_⟩
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have h1x : 1 ≤ 1 + ‖x‖ := by linarith
  set D : ℝ := (K + 1) * (1 + ‖x‖) ^ m with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h1x)
  have h1 : ‖iteratedFDeriv ℝ n (Real.exp ∘ gaussExp) x‖ ≤ n.factorial * Real.exp (gaussExp x) * D ^ n := by
    refine norm_iteratedFDeriv_comp_le (N := ∞) Real.contDiff_exp gaussExp_temperate.1
      (by exact_mod_cast le_top) x (fun i _ => ?_) (fun i hi1 hin => ?_)
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_eq_abs, Real.abs_exp]
    · calc ‖iteratedFDeriv ℝ i gaussExp x‖ ≤ K * (1 + ‖x‖) ^ m := hb i hin x
        _ ≤ D := by rw [hD]; gcongr; linarith
        _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (Real.exp ∘ gaussExp) x‖
      ≤ (1 + ‖x‖) ^ k * (n.factorial * Real.exp (-‖x‖ ^ 2 / 2) * D ^ n) := by
        gcongr
        · linarith
        · refine h1.trans ?_
          gcongr
          exact gaussExp_le x
    _ = n.factorial * (K + 1) ^ n * ((1 + ‖x‖) ^ (k + m * n) * Real.exp (-‖x‖ ^ 2 / 2)) := by
        rw [hD, mul_pow, pow_add, pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_mul_gauss_le _ _ hx) (by positivity)

/-- The Gaussian `e^{-|x|²/2}` as a Schwartz function. -/
noncomputable def gaussS : 𝓢(Vec3, ℝ) where
  toFun := Real.exp ∘ gaussExp
  smooth' := Real.contDiff_exp.comp gaussExp_temperate.1
  decay' := gauss_decay

lemma gaussS_apply (x : Vec3) : gaussS x = Real.exp (gaussExp x) := rfl

/-! ### Operators on Schwartz functions -/

/-- The partial derivative `∂_i`. -/
noncomputable def dX (i : Fin 3) : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ) :=
  (LineDeriv.lineDerivOpCLM ℝ 𝓢(Vec3, ℝ) (Pi.single i 1 : Vec3)).toLinearMap

/-- Multiplication with `x_i`. -/
noncomputable def mulX (i : Fin 3) : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ) :=
  (SchwartzMap.smulLeftCLM ℝ (fun x : Vec3 => x i)).toLinearMap

lemma dX_eq (i : Fin 3) (f : 𝓢(Vec3, ℝ)) : dX i f = ∂_{(Pi.single i 1 : Vec3)} f := rfl

lemma mulX_apply (i : Fin 3) (f : 𝓢(Vec3, ℝ)) (x : Vec3) : mulX i f x = x i * f x := by
  have h : (fun x : Vec3 => x i).HasTemperateGrowth :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasTemperateGrowth
  change SchwartzMap.smulLeftCLM ℝ (fun x : Vec3 => x i) f x = _
  rw [SchwartzMap.smulLeftCLM_apply_apply h, smul_eq_mul]

/-- The raising operator `x_i - ∂_i`. -/
noncomputable def up (i : Fin 3) : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ) := mulX i - dX i

/-- The lowering operator `x_i + ∂_i`. -/
noncomputable def dn (i : Fin 3) : 𝓢(Vec3, ℝ) →ₗ[ℝ] 𝓢(Vec3, ℝ) := mulX i + dX i

lemma up_apply (i : Fin 3) (f : 𝓢(Vec3, ℝ)) (x : Vec3) : up i f x = x i * f x - dX i f x := by
  rw [← mulX_apply]; rfl

lemma dn_apply (i : Fin 3) (f : 𝓢(Vec3, ℝ)) (x : Vec3) : dn i f x = x i * f x + dX i f x := by
  rw [← mulX_apply]; rfl

/-! ### Three variables -/

/-- The factors of `ψ_j` in the other variables. -/
noncomputable def rest (i : Fin 3) (j : Fin 3 → ℕ) (x : Vec3) : ℝ :=
  ∏ k ∈ Finset.univ.erase i, hermiteFn (j k) (x k)

lemma hermiteFn3_split (i : Fin 3) (j : Fin 3 → ℕ) (x : Vec3) :
    hermiteFn3 j x = hermiteFn (j i) (x i) * rest i j x :=
  (Finset.mul_prod_erase Finset.univ (fun k => hermiteFn (j k) (x k)) (Finset.mem_univ i)).symm

lemma rest_congr {i : Fin 3} {j k : Fin 3 → ℕ} (h : ∀ l, l ≠ i → j l = k l) (x : Vec3) :
    rest i j x = rest i k x :=
  Finset.prod_congr rfl fun l hl => by rw [h l (Finset.ne_of_mem_erase hl)]

lemma rest_line (i : Fin 3) (j : Fin 3 → ℕ) (x : Vec3) (t : ℝ) :
    rest i j (x + t • (Pi.single i 1 : Vec3)) = rest i j x :=
  Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]

lemma dX_of_eq_hermiteFn3 {ψ : 𝓢(Vec3, ℝ)} {j : Fin 3 → ℕ} (h : ∀ x, ψ x = hermiteFn3 j x)
    (i : Fin 3) (x : Vec3) : dX i ψ x = deriv (hermiteFn (j i)) (x i) * rest i j x := by
  rw [dX_eq, SchwartzMap.lineDerivOp_apply, lineDeriv]
  have h1 : (fun t : ℝ => ψ (x + t • (Pi.single i 1 : Vec3))) =
      fun t : ℝ => hermiteFn (j i) (x i + t) * rest i j x := by
    funext t
    rw [h, hermiteFn3_split i, rest_line]
    simp
  rw [h1]
  have h2 : HasDerivAt (fun t : ℝ => hermiteFn (j i) (x i + t)) (deriv (hermiteFn (j i)) (x i)) 0 := by
    have h3 := (hasDerivAt_hermiteFn (j i) (x i + 0)).comp_const_add (x i) 0
    rw [add_zero] at h3
    rwa [(hasDerivAt_hermiteFn (j i) (x i)).deriv]
  exact (h2.mul_const _).deriv

lemma up_of_eq_hermiteFn3 {ψ : 𝓢(Vec3, ℝ)} {j : Fin 3 → ℕ} (h : ∀ x, ψ x = hermiteFn3 j x)
    (i : Fin 3) (x : Vec3) :
    up i ψ x = Real.sqrt (2 * (j i + 1)) * hermiteFn3 (j + Pi.single i 1) x := by
  rw [up_apply, dX_of_eq_hermiteFn3 h, h, hermiteFn3_split i j, hermiteFn3_split i (j + Pi.single i 1),
    rest_congr (j := j + Pi.single i 1) (k := j) (fun l hl => by simp [hl])]
  have h1 := hermiteFn_raise (j i) (x i)
  simp only [Pi.add_apply, Pi.single_eq_same]
  linear_combination rest i j x * h1

lemma dn_of_eq_hermiteFn3 {ψ : 𝓢(Vec3, ℝ)} {j : Fin 3 → ℕ} (h : ∀ x, ψ x = hermiteFn3 j x)
    (i : Fin 3) (x : Vec3) :
    dn i ψ x = Real.sqrt (2 * j i) * hermiteFn3 (j - Pi.single i 1) x := by
  rw [dn_apply, dX_of_eq_hermiteFn3 h, h, hermiteFn3_split i j, hermiteFn3_split i (j - Pi.single i 1),
    rest_congr (j := j - Pi.single i 1) (k := j) (fun l hl => by simp [hl])]
  have h1 := hermiteFn_lower (j i) (x i)
  simp only [Pi.sub_apply, Pi.single_eq_same]
  linear_combination rest i j x * h1

/-- Induction over multi-indices. -/
lemma index_induction {P : (Fin 3 → ℕ) → Prop} (h0 : P 0)
    (hs : ∀ j i, P j → P (j + Pi.single i 1)) (j : Fin 3 → ℕ) : P j := by
  have h : ∀ n : ℕ, ∀ j : Fin 3 → ℕ, ∑ i, j i = n → P j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have : j = 0 := funext fun i => by simpa using (Finset.sum_eq_zero_iff.mp hj) i (Finset.mem_univ i)
      rwa [this]
    | succ n ih =>
      intro j hj
      obtain ⟨i, hi⟩ : ∃ i, j i ≠ 0 := by
        by_contra hc
        push Not at hc
        simp [hc] at hj
      have hle : (Pi.single i 1 : Fin 3 → ℕ) ≤ j := by
        intro l
        by_cases hl : l = i
        · subst hl; simpa using Nat.one_le_iff_ne_zero.mpr hi
        · simp [hl]
      have e : j - Pi.single i 1 + Pi.single i 1 = j := funext fun l => Nat.sub_add_cancel (hle l)
      have hsum : ∑ l, (j - Pi.single i 1 : Fin 3 → ℕ) l = n := by
        have h1 : ∑ l, j l = ∑ l, (j - Pi.single i 1 : Fin 3 → ℕ) l + ∑ l, (Pi.single i 1 : Fin 3 → ℕ) l := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => (congrFun e l).symm
        rw [hj, Finset.sum_pi_single' ] at h1
        simpa using h1.symm
      rw [← e]
      exact hs _ i (ih _ hsum)
  exact h _ j rfl

lemma hermiteFn3_zero (x : Vec3) : hermiteFn3 0 x = cn 0 ^ 3 * Real.exp (gaussExp x) := by
  unfold hermiteFn3
  simp only [Pi.zero_apply, hermiteFn_eq, He, hermite_zero, map_one, mul_one]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  unfold gaussExp
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

lemma sqrt_raise_ne_zero (n : ℕ) : Real.sqrt (2 * ((n : ℝ) + 1)) ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

theorem exists_hermiteS (j : Fin 3 → ℕ) : ∃ ψ : 𝓢(Vec3, ℝ), ∀ x : Vec3, ψ x = hermiteFn3 j x := by
  refine index_induction (P := fun j => ∃ ψ : 𝓢(Vec3, ℝ), ∀ x : Vec3, ψ x = hermiteFn3 j x) ?_ ?_ j
  · refine ⟨cn 0 ^ 3 • gaussS, fun x => ?_⟩
    rw [hermiteFn3_zero]; rfl
  · rintro j i ⟨ψ, hψ⟩
    refine ⟨(Real.sqrt (2 * (j i + 1)))⁻¹ • up i ψ, fun x => ?_⟩
    change (Real.sqrt (2 * (j i + 1)))⁻¹ * up i ψ x = _
    rw [up_of_eq_hermiteFn3 hψ, ← mul_assoc, inv_mul_cancel₀ (sqrt_raise_ne_zero (j i)), one_mul]

/-- `ψ_j` as a Schwartz function. -/
noncomputable def hS (j : Fin 3 → ℕ) : 𝓢(Vec3, ℝ) := (exists_hermiteS j).choose

lemma hS_apply (j : Fin 3 → ℕ) (x : Vec3) : hS j x = hermiteFn3 j x := (exists_hermiteS j).choose_spec x

lemma up_hS (i : Fin 3) (j : Fin 3 → ℕ) :
    up i (hS j) = Real.sqrt (2 * (j i + 1)) • hS (j + Pi.single i 1) := by
  ext x
  rw [up_of_eq_hermiteFn3 (hS_apply j)]
  change _ = Real.sqrt (2 * (j i + 1)) * hS (j + Pi.single i 1) x
  rw [hS_apply]

lemma dn_hS (i : Fin 3) (j : Fin 3 → ℕ) :
    dn i (hS j) = Real.sqrt (2 * j i) • hS (j - Pi.single i 1) := by
  ext x
  rw [dn_of_eq_hermiteFn3 (hS_apply j)]
  change _ = Real.sqrt (2 * j i) * hS (j - Pi.single i 1) x
  rw [hS_apply]

end HardSphereFluctuations.Proofs.Fluctuation.HermiteAux
