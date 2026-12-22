-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Partition

@[expose] public section

/-!
# Bounds on sums of cumulants

`u_i`, `i ∈ s`, are the coordinates of a vector of length at most `G`. Sums over the coordinates of integrals
against `c_r` are contracted under the integral, so the number of coordinates does not enter.
-/

namespace HardSphereFluctuations.Proofs.Kinetic.CumulantsAux

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

/-! ### Contractions -/

section Contraction

variable {ι R : Type*} {s : Finset ι} {u : ι → R → ℝ} {G : R → ℝ}

theorem abs_sum_mul_le (hG : ∀ x, 0 ≤ G x) (hu : ∀ x, ∑ i ∈ s, u i x ^ 2 ≤ G x ^ 2) (x y : R) :
    |∑ i ∈ s, u i x * u i y| ≤ G x * G y := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (hG x) (hG y))
  calc (∑ i ∈ s, u i x * u i y) ^ 2 ≤ (∑ i ∈ s, u i x ^ 2) * ∑ i ∈ s, u i y ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ G x ^ 2 * G y ^ 2 :=
      mul_le_mul (hu x) (hu y) (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
    _ = (G x * G y) ^ 2 := by ring

theorem abs_sum_four_le (hG : ∀ x, 0 ≤ G x) (hu : ∀ x, ∑ i ∈ s, u i x ^ 2 ≤ G x ^ 2) (x y x' y' : R) :
    |∑ p ∈ s ×ˢ s, u p.1 x * u p.1 y * (u p.2 x' * u p.2 y')| ≤ G x * G y * (G x' * G y') := by
  rw [Finset.sum_product, ← Finset.sum_mul_sum s s (fun i => u i x * u i y) fun j => u j x' * u j y', abs_mul]
  exact mul_le_mul (abs_sum_mul_le hG hu x y) (abs_sum_mul_le hG hu x' y') (abs_nonneg _)
    (mul_nonneg (hG x) (hG y))

theorem abs_sum_matrix_le (hG : ∀ x, 0 ≤ G x) (hu : ∀ x, ∑ i ∈ s, u i x ^ 2 ≤ G x ^ 2) (B : ι × ι → ℝ)
    (x y : R) : |∑ p ∈ s ×ˢ s, B p * (u p.1 x * u p.2 y)| ≤ √(∑ p ∈ s ×ˢ s, B p ^ 2) * (G x * G y) := by
  have hQ : 0 ≤ ∑ p ∈ s ×ˢ s, B p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hG x) (hG y)))
  have hprod : ∑ p ∈ s ×ˢ s, (u p.1 x * u p.2 y) ^ 2 ≤ G x ^ 2 * G y ^ 2 := by
    have h : ∑ p ∈ s ×ˢ s, (u p.1 x * u p.2 y) ^ 2 = (∑ i ∈ s, u i x ^ 2) * ∑ j ∈ s, u j y ^ 2 := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_pow _ _ _
    rw [h]
    exact mul_le_mul (hu x) (hu y) (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
  calc (∑ p ∈ s ×ˢ s, B p * (u p.1 x * u p.2 y)) ^ 2
      ≤ (∑ p ∈ s ×ˢ s, B p ^ 2) * ∑ p ∈ s ×ˢ s, (u p.1 x * u p.2 y) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ p ∈ s ×ˢ s, B p ^ 2) * (G x ^ 2 * G y ^ 2) := mul_le_mul_of_nonneg_left hprod hQ
    _ = (√(∑ p ∈ s ×ˢ s, B p ^ 2) * (G x * G y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hQ, mul_pow]

end Contraction

/-! ### Sums of integrals against one cumulant -/

variable {R : Type*} [MeasurableSpace R] {F : ∀ n : ℕ, Measure (Fin n → R)}

theorem signedIntegral_finsetSum {α J : Type*} [MeasurableSpace α] (c : SignedMeasure α) (t : Finset J)
    (e : J → ℝ) {h : J → α → ℝ} (hh : ∀ j, Integrable (h j) c.totalVariation) :
    signedIntegral c (fun a => ∑ j ∈ t, e j * h j a) = ∑ j ∈ t, e j * signedIntegral c (h j) := by
  have hp : ∀ j ∈ t, Integrable (fun a => e j * h j a) c.toJordanDecomposition.posPart := fun j _ =>
    ((hh j).mono_measure (Measure.le_add_right le_rfl)).const_mul _
  have hn : ∀ j ∈ t, Integrable (fun a => e j * h j a) c.toJordanDecomposition.negPart := fun j _ =>
    ((hh j).mono_measure (Measure.le_add_left le_rfl)).const_mul _
  simp only [signedIntegral]
  rw [integral_finsetSum _ hp, integral_finsetSum _ hn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_const_mul, mul_sub]

/-- The bound `m` for the integrals of the products of powers of `G` against the cumulants, in real numbers. -/
def RealEnvelope (F : ∀ n : ℕ, Measure (Fin n → R)) (μ : ℝ) (G : R → ℝ) (m : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ n : Fin r → ℕ, (∀ i, 1 ≤ n i) → ∑ i, n i ≤ 4 →
    ENNReal.ofReal (μ ^ r) *
      ∫⁻ q, ∏ i, ENNReal.ofReal (G (q i)) ^ n i ∂(factorialCumulant F r).totalVariation ≤ ENNReal.ofReal m

variable {μ m : ℝ} {G : R → ℝ}

theorem abs_sum_cumInt_le (hμ : 0 < μ) (hm : 0 ≤ m) (hG : ∀ x, 0 ≤ G x) (hE : RealEnvelope F μ G m) {J : Type*}
    (t : Finset J) (e : J → ℝ) {k : ℕ} (hk : 1 ≤ k) (w : J → Fin k → R → ℝ) (hw : ∀ j i, IsBM (w j i))
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) (hn4 : ∑ i, n i ≤ 4) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ q : Fin k → R, |∑ j ∈ t, e j * ∏ i, w j i (q i)| ≤ K * ∏ i, G (q i) ^ n i) :
    |μ ^ k * ∑ j ∈ t, e j * cumInt F (w j)| ≤ K * m := by
  have hμk : 0 ≤ μ ^ k := (pow_pos hμ k).le
  have hsum : ∑ j ∈ t, e j * cumInt F (w j) =
      signedIntegral (factorialCumulant F k) fun q => ∑ j ∈ t, e j * ∏ i, w j i (q i) :=
    (signedIntegral_finsetSum _ t e fun j => integrable_prod (hw j) _).symm
  have hpt : ∀ q : Fin k → R, ‖∑ j ∈ t, e j * ∏ i, w j i (q i)‖ₑ ≤
      ENNReal.ofReal K * ∏ i, ENNReal.ofReal (G (q i)) ^ n i := by
    intro q
    rw [Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal (hb q)).trans_eq ?_
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (hG _) _]
    congr 1
    exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_pow (hG _) _
  have hmain : ENNReal.ofReal |μ ^ k * ∑ j ∈ t, e j * cumInt F (w j)| ≤ ENNReal.ofReal (K * m) := by
    rw [abs_mul, abs_of_nonneg hμk, ENNReal.ofReal_mul hμk, ENNReal.ofReal_mul hK, ← Real.enorm_eq_ofReal_abs, hsum]
    calc ENNReal.ofReal (μ ^ k) *
          ‖signedIntegral (factorialCumulant F k) fun q => ∑ j ∈ t, e j * ∏ i, w j i (q i)‖ₑ
        ≤ ENNReal.ofReal (μ ^ k) * ∫⁻ q, ENNReal.ofReal K * ∏ i, ENNReal.ofReal (G (q i)) ^ n i
            ∂(factorialCumulant F k).totalVariation :=
          mul_le_mul_right ((enorm_signedIntegral_le _ _).trans (lintegral_mono hpt)) _
      _ = ENNReal.ofReal K * (ENNReal.ofReal (μ ^ k) * ∫⁻ q, ∏ i, ENNReal.ofReal (G (q i)) ^ n i
            ∂(factorialCumulant F k).totalVariation) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal m := mul_le_mul_right (hE k hk n hn hn4) _
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hm)).1 hmain

end HardSphereFluctuations.Proofs.Kinetic.CumulantsAux
