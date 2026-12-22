-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.DiagramBound.Defs
public import HardSphereFluctuations.Proofs.Kinetic.ChordTools
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-!
# The integral over the velocities

The power `E^{s/2}` of the energy costs `(1 + s)^{s/2}` against the Gaussian. No decomposition into energy bins is needed,
since the bound for the positions holds with the exact energy.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace VelocitiesAux

open ChordToolsAux

lemma energy_nonneg {ι : Type*} [Fintype ι] (v : ι → Vec3) : 0 ≤ energy v :=
  Finset.sum_nonneg fun l _ => by
    unfold normSq3 dot3
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v l i)

/-- A power of the root as a real power. -/
lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √x ^ n = x ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

/-- `√x ^ (s + k)` against the exponential, with the power `k` of `1 + s` in front. -/
lemma sqrt_pow_le_exp {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (s k : ℕ) :
    √x ^ (s + k) ≤ dyadicConst b k * max 1 (8 / b) ^ s * ((1 + s : ℝ) ^ k * (1 + s : ℝ) ^ ((s : ℝ) / 2)) *
      Real.exp (b * x / 4) := by
  have hs : (1 : ℝ) ≤ 1 + s := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hD : 0 ≤ dyadicConst b k := by unfold dyadicConst; positivity
  have h1 : (1 + s : ℝ) ^ (((s + k : ℕ) : ℝ) / 2) ≤ (1 + s : ℝ) ^ k * (1 + s : ℝ) ^ ((s : ℝ) / 2) := by
    rw [← Real.rpow_natCast _ k, ← Real.rpow_add (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hs ?_
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [sqrt_pow_eq hx]
  exact (rpow_le_exp hb hx s k).trans (by gcongr)

/-- The part of the constant that depends on the power `j`. -/
noncomputable def velocityConst (b : ℝ) (j : ℕ) : ℝ := 2 ^ j * (dyadicConst b 0 + dyadicConst b j)

lemma velocityConst_nonneg {b : ℝ} (hb : 0 < b) (j : ℕ) : 0 ≤ velocityConst b j := by
  unfold velocityConst dyadicConst; positivity

/-- The powers of the root of the energy against the exponential. -/
lemma sqrt_pow_mul_le_exp {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (s j : ℕ) :
    √x ^ s * (1 + √x) ^ j ≤ velocityConst b j * max 1 (8 / b) ^ s *
      ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2)) * Real.exp (b * x / 4) := by
  have hs : (1 : ℝ) ≤ 1 + s := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hD : 0 ≤ dyadicConst b 0 := by unfold dyadicConst; positivity
  have h1 : (1 + √x) ^ j ≤ 2 ^ j * (1 + √x ^ j) := by
    refine (add_pow_le zero_le_one (Real.sqrt_nonneg x) j).trans ?_
    rw [one_pow]
    have : (2 : ℝ) ^ (j - 1) ≤ 2 ^ j := pow_le_pow_right₀ one_le_two (Nat.sub_le j 1)
    gcongr
  have h2 : √x ^ s ≤ dyadicConst b 0 * max 1 (8 / b) ^ s * ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2)) *
      Real.exp (b * x / 4) := by
    have h := sqrt_pow_le_exp hb hx s 0
    rw [add_zero, pow_zero] at h
    exact h.trans (by gcongr; exact one_le_pow₀ hs)
  have h3 := sqrt_pow_le_exp hb hx s j
  calc √x ^ s * (1 + √x) ^ j ≤ √x ^ s * (2 ^ j * (1 + √x ^ j)) := by gcongr
    _ = 2 ^ j * (√x ^ s + √x ^ (s + j)) := by rw [pow_add]; ring
    _ ≤ 2 ^ j * (dyadicConst b 0 * max 1 (8 / b) ^ s * ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2)) *
          Real.exp (b * x / 4) + dyadicConst b j * max 1 (8 / b) ^ s *
          ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2)) * Real.exp (b * x / 4)) := by gcongr
    _ = _ := by unfold velocityConst; ring

/-- The Gaussian of the energy is a product over the lines and the coordinates. -/
lemma exp_energy_eq {ι : Type*} [Fintype ι] (a : ℝ) (v : ι → Vec3) :
    Real.exp (-(a * energy v)) = ∏ l, ∏ i, Real.exp (-a * v l i ^ 2) := by
  simp only [← Real.exp_sum]
  congr 1
  simp only [energy, normSq3, dot3, Finset.mul_sum, neg_mul, ← Finset.sum_neg_distrib, sq]

/-- The integral of the Gaussian of the energy. -/
lemma lintegral_exp_energy {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) :
    ∫⁻ v : ι → Vec3, ENNReal.ofReal (Real.exp (-(a * energy v))) =
      ENNReal.ofReal ((√(Real.pi / a) ^ 3) ^ Fintype.card ι) := by
  have h1 : Integrable fun x : Vec3 => ∏ i, Real.exp (-a * x i ^ 2) :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq ha
  have h2 : Integrable fun v : ι → Vec3 => ∏ l, ∏ i, Real.exp (-a * v l i ^ 2) :=
    Integrable.fintype_prod (f := fun _ (x : Vec3) => ∏ i, Real.exp (-a * x i ^ 2)) fun _ => h1
  simp only [exp_energy_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (.of_forall fun v =>
    Finset.prod_nonneg fun l _ => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  rw [integral_fintype_prod_volume_eq_pow (fun x : Vec3 => ∏ i, Real.exp (-a * x i ^ 2)),
    integral_fintype_prod_volume_eq_pow (fun x : ℝ => Real.exp (-a * x ^ 2)), integral_gaussian, Fintype.card_fin]

/-- The pointwise bound: a constant times a Gaussian of the energy. -/
lemma integrand_le {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b) (s j : ℕ) (v : ι → Vec3) :
    Real.exp (-(b * energy v)) * (√(energy v) ^ s * (1 + √(energy v)) ^ j) ≤
      velocityConst b j * max 1 (8 / b) ^ s * ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2)) *
        Real.exp (-(3 * b / 4 * energy v)) := by
  refine (mul_le_mul_of_nonneg_left (sqrt_pow_mul_le_exp hb (energy_nonneg v) s j) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

end VelocitiesAux

open VelocitiesAux

/-- The base `c` depends on `b` only. The power `j` of `1 + √E` only changes the constant and the degree. -/
theorem lintegral_energy_le {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] (s : ℕ),
      ∫⁻ v : ι → Vec3, ENNReal.ofReal (Real.exp (-(b * energy v)) * (√(energy v) ^ s * (1 + √(energy v)) ^ j)) ≤
        ENNReal.ofReal (C * c ^ (Fintype.card ι + s) * ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2))) := by
  set M : ℝ := max 1 (8 / b)
  set G : ℝ := max 1 (√(Real.pi / (3 * b / 4)) ^ 3) with hG
  have hM1 : 1 ≤ M := le_max_left _ _
  have hG1 : 1 ≤ G := le_max_left _ _
  refine ⟨M * G, one_le_mul_of_one_le_of_one_le hM1 hG1, fun j =>
    ⟨velocityConst b j, velocityConst_nonneg hb j, fun ι _ s => ?_⟩⟩
  have hC := velocityConst_nonneg hb j
  have hK : 0 ≤ velocityConst b j * M ^ s * ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2)) := by positivity
  have hpow : M ^ s * (√(Real.pi / (3 * b / 4)) ^ 3) ^ Fintype.card ι ≤ (M * G) ^ (Fintype.card ι + s) := by
    calc M ^ s * (√(Real.pi / (3 * b / 4)) ^ 3) ^ Fintype.card ι
        ≤ (M * G) ^ s * (M * G) ^ Fintype.card ι := by
          gcongr
          · exact le_mul_of_one_le_right (by positivity) hG1
          · exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) hM1)
      _ = _ := by rw [← pow_add, add_comm]
  calc _ ≤ ∫⁻ v : ι → Vec3, ENNReal.ofReal (velocityConst b j * M ^ s *
          ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2))) * ENNReal.ofReal (Real.exp (-(3 * b / 4 * energy v))) := by
        refine lintegral_mono fun v => ?_
        rw [← ENNReal.ofReal_mul hK]
        exact ENNReal.ofReal_le_ofReal (integrand_le hb s j v)
    _ = ENNReal.ofReal (velocityConst b j * M ^ s * ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2)) *
          (√(Real.pi / (3 * b / 4)) ^ 3) ^ Fintype.card ι) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_energy (by positivity),
          ENNReal.ofReal_mul hK]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ = velocityConst b j * (M ^ s * (√(Real.pi / (3 * b / 4)) ^ 3) ^ Fintype.card ι) *
              ((1 + s : ℝ) ^ j * (1 + s : ℝ) ^ ((s : ℝ) / 2)) := by ring
          _ ≤ _ := by gcongr

end HardSphereFluctuations.Proofs.Kinetic
