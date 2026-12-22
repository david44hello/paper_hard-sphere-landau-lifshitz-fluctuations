-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.FluidRest.Transform
public import HardSphereFluctuations.Defs.FluctuatingFluid
import HardSphereFluctuations.Proofs.BulkField.Covariance.Source

@[expose] public section

/-!
# The projection on solenoidal fields in `H^n(ℝ³)`

The projection `P` has the symbol `δ_{li} - k_l k_i / |k|²`. It fixes solenoidal fields, removes gradients, and commutes with
the heat flow.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-! ### Equality from the transform -/

lemma hatFn_ext {n : ℕ} {f g : Hs n} (h : hatFn f =ᵐ[volume] hatFn g) : f = g := by
  refine symbol_ext ?_
  filter_upwards [h] with k hk
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (wt_pos n k).ne') hk

lemma hatFn_zero {n : ℕ} : hatFn (0 : Hs n) =ᵐ[volume] fun _ => 0 := by
  filter_upwards [hatFn_smul (0 : ℝ) (0 : Hs n)] with k hk
  rw [zero_smul] at hk
  rw [hk, Complex.ofReal_zero, zero_mul]

lemma hatFn_sum_three {n : ℕ} (g : Fin 3 → Hs n) :
    hatFn (∑ i : Fin 3, g i) =ᵐ[volume] fun k => ∑ i : Fin 3, hatFn (g i) k := by
  rw [Fin.sum_univ_three]
  filter_upwards [hatFn_add (g 0 + g 1) (g 2), hatFn_add (g 0) (g 1)] with k h1 h2
  rw [h1, h2, Fin.sum_univ_three]

/-- Two integrable functions with the same Fourier integral agree almost everywhere. -/
lemma ae_eq_of_expInt {g h : Vec3 → ℂ} (hg : Integrable g) (hh : Integrable h)
    (heq : ∀ x, expInt g x = expInt h x) : g =ᵐ[volume] h := by
  have hi : Integrable (fun k => g k + (-1 : ℂ) * h k) := hg.add (hh.const_mul _)
  have hm := hi.aestronglyMeasurable
  have h1 := ae_zero_of_expInt hm.stronglyMeasurable_mk.measurable (hi.congr hm.ae_eq_mk) fun x => by
    rw [← expInt_congr hm.ae_eq_mk x, expInt_add hg (hh.const_mul _), expInt_const_mul, heq x]
    ring
  filter_upwards [h1, hm.ae_eq_mk] with k hk hk'
  rw [hk, Pi.zero_apply] at hk'
  linear_combination hk'

/-! ### The projection -/

/-- The symbol `δ_{li} - k_l k_i / |k|²`. -/
noncomputable def lerayM (l i : Fin 3) (k : Vec3) : ℂ :=
  ((kroneckerDelta l i - k l * k i / normSq3 k : ℝ) : ℂ)

lemma abs_coord_mul_le (k : Vec3) (l i : Fin 3) : |k l * k i| ≤ normSq3 k := by
  rw [abs_mul]
  refine le_trans ?_ (norm_sq_le_normSq3 k)
  rw [sq]
  exact mul_le_mul (norm_le_pi_norm k l) (norm_le_pi_norm k i) (abs_nonneg _) (norm_nonneg _)

lemma lerayM_isMultiplier (l i : Fin 3) : IsMultiplier (lerayM l i) 2 where
  meas := Complex.measurable_ofReal.comp (measurable_const.sub
    (((measurable_pi_apply l).mul (measurable_pi_apply i)).div continuous_normSq3_sa.measurable))
  bound k := by
    have h1 : |kroneckerDelta l i| ≤ 1 := by unfold kroneckerDelta; split_ifs <;> simp
    have h2 : |k l * k i / normSq3 k| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (normSq3_nonneg_sa k)]
      exact div_le_one_of_le₀ (abs_coord_mul_le k l i) (normSq3_nonneg_sa k)
    rw [lerayM, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith)
  herm k := by
    rw [lerayM, lerayM, normSq3_neg_sa, Complex.conj_ofReal, Pi.neg_apply, Pi.neg_apply, neg_mul_neg]

lemma transverseProjC_eq_sum (k : Vec3) (v : Fin 3 → ℂ) (l : Fin 3) :
    transverseProjC k v l = ∑ i : Fin 3, lerayM l i k * v i := by
  have h : ∀ i : Fin 3, lerayM l i k * v i =
      (if l = i then v i else 0) - (k i : ℂ) * v i / (normSq3 k : ℂ) * (k l : ℂ) := fun i => by
    unfold lerayM kroneckerDelta
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, Finset.sum_ite_eq, ← Finset.sum_mul,
    ← Finset.sum_div]
  simp [transverseProjC]

/-- The component `l` of the projection of a field with the components `F i`. -/
noncomputable def projSum {n : ℕ} (l : Fin 3) (F : Fin 3 → Hs n) : Hs n :=
  ∑ i : Fin 3, (lerayM_isMultiplier l i).clm n n (F i)

lemma hatFn_projSum {n : ℕ} (l : Fin 3) (F : Fin 3 → Hs n) :
    hatFn (projSum l F) =ᵐ[volume] fun k => transverseProjC k (fun i => hatFn (F i) k) l := by
  have h : ∀ᵐ k : Vec3, ∀ i : Fin 3,
      hatFn ((lerayM_isMultiplier l i).clm n n (F i)) k = lerayM l i k * hatFn (F i) k :=
    ae_all_iff.mpr fun i => hatFn_clm (lerayM_isMultiplier l i) (F i)
  filter_upwards [hatFn_sum_three fun i => (lerayM_isMultiplier l i).clm n n (F i), h] with k h1 h2
  rw [projSum, h1, transverseProjC_eq_sum]
  exact Finset.sum_congr rfl fun i _ => h2 i

lemma projSum_add {n : ℕ} (l : Fin 3) (F G : Fin 3 → Hs n) :
    projSum l (fun i => F i + G i) = projSum l F + projSum l G := by
  simp only [projSum, map_add, Finset.sum_add_distrib]

/-- The projection fixes solenoidal fields. -/
lemma projSum_of_divFree {n : ℕ} (l : Fin 3) (F : Fin 3 → Hs n)
    (h : ∀ᵐ k : Vec3, ∑ i : Fin 3, (k i : ℂ) * hatFn (F i) k = 0) : projSum l F = F l := by
  refine hatFn_ext ?_
  filter_upwards [hatFn_projSum l F, h] with k h1 h2
  rw [h1, transverseProjC, h2, zero_div, zero_mul, sub_zero]

lemma normSq3_ne_zero {k : Vec3} (hk : k ≠ 0) : (normSq3 k : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  intro h
  have h1 := norm_sq_le_normSq3 k
  rw [h] at h1
  exact hk (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))))

/-- The projection removes gradients. -/
lemma projSum_grad {n : ℕ} (l : Fin 3) (q : Hs (n + 1)) : projSum l (fun i => derivL n i q) = 0 := by
  refine hatFn_ext ?_
  have h : ∀ᵐ k : Vec3, ∀ i : Fin 3, hatFn (derivL n i q) k = Complex.I * (k i : ℂ) * hatFn q k :=
    ae_all_iff.mpr fun i => hatFn_derivL i q
  filter_upwards [hatFn_projSum l fun i => derivL n i q, h, hatFn_zero (n := n), BulkField.Cov.ae_ne_zero]
    with k h1 h2 h3 h4
  have h5 : ∑ j : Fin 3, (k j : ℂ) * (Complex.I * (k j : ℂ) * hatFn q k) =
      Complex.I * hatFn q k * (normSq3 k : ℂ) := by
    simp only [normSq3, dot3, Fin.sum_univ_three]
    push_cast
    ring
  rw [h1, h3, transverseProjC]
  simp only [h2]
  rw [h5, mul_div_cancel_right₀ _ (normSq3_ne_zero h4)]
  ring

/-- The projection commutes with the heat flow. -/
lemma projSum_heatS {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (l : Fin 3) (r : ℝ) (F : Fin 3 → Hs n) :
    projSum l (fun i => heatS hc n r (F i)) = heatS hc n r (projSum l F) := by
  refine hatFn_ext ?_
  have h : ∀ᵐ k : Vec3, ∀ i : Fin 3, hatFn (heatS hc n r (F i)) k = heatM c r k * hatFn (F i) k :=
    ae_all_iff.mpr fun i => hatFn_heatS hc r (F i)
  filter_upwards [hatFn_projSum l fun i => heatS hc n r (F i), h, hatFn_heatS hc r (projSum l F), hatFn_projSum l F]
    with k h1 h2 h3 h4
  rw [h1, h3, h4, transverseProjC_eq_sum, transverseProjC_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2 i]
  ring

lemma continuousOn_projSum {n : ℕ} (l : Fin 3) {F : Fin 3 → ℝ → Hs n} {S : Set ℝ} (hF : ∀ i, ContinuousOn (F i) S) :
    ContinuousOn (fun r => projSum l fun i => F i r) S :=
  continuousOn_finsetSum _ fun i _ =>
    ((lerayM_isMultiplier l i).clm n n).continuous.comp_continuousOn (hF i)

lemma projSum_integral {n : ℕ} (l : Fin 3) {F : Fin 3 → ℝ → Hs n} {a b : ℝ}
    (hF : ∀ i, IntervalIntegrable (F i) volume a b) :
    projSum l (fun i => ∫ r in a..b, F i r) = ∫ r in a..b, projSum l fun i => F i r := by
  have h : ∀ i : Fin 3, IntervalIntegrable (fun r => (lerayM_isMultiplier l i).clm n n (F i r)) volume a b :=
    fun i => ⟨((lerayM_isMultiplier l i).clm n n).integrable_comp (hF i).1,
      ((lerayM_isMultiplier l i).clm n n).integrable_comp (hF i).2⟩
  simp only [projSum]
  rw [intervalIntegral.integral_finsetSum fun i _ => h i]
  exact Finset.sum_congr rfl fun i _ =>
    (((lerayM_isMultiplier l i).clm n n).intervalIntegral_comp_comm (hF i)).symm

end HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux
