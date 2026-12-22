-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import HardSphereFluctuations.Proofs.BulkField.Features.Analysis
import HardSphereFluctuations.Proofs.BulkVelocityHeatIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# The symbols of `ℙ w` and `φ`

For a Schwartz function `φ` the function `(2π)^{-3/2} (1 + |k|²)^{n/2} φ̂(k)` is square integrable for every `n`.
So `φ` and the components of `ℙ w` are values of elements of `H^n(ℝ³)` for every `n`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.TestsAux

open scoped BigOperators ENNReal LineDeriv SchwartzMap FourierTransform
open MeasureTheory Filter
open HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-! ### Elements with a rapidly decreasing transform -/

/-- `h` is the transform of a real function, and all its moments in `L²` are finite. -/
structure IsRapidHat (h : Vec3 → ℂ) : Prop where
  meas : Measurable h
  herm : ∀ k, h (-k) = starRingEnd ℂ (h k)
  moment : ∀ n : ℕ, Integrable fun k : Vec3 => (1 + normSq3 k) ^ n * ‖h k‖ ^ 2

/-- The symbol `(2π)^{-3/2} (1 + |k|²)^{n/2} h(k)`. -/
noncomputable def symFn (n : ℕ) (h : Vec3 → ℂ) (k : Vec3) : ℂ := ((cF * (wt n k)⁻¹ : ℝ) : ℂ) * h k

lemma cF_sq : cF ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
  rw [cF, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma wt_inv_sq (n : ℕ) (k : Vec3) : ((wt n k)⁻¹) ^ 2 = (1 + normSq3 k) ^ n := by
  have h := one_add_normSq3_pos k
  rw [wt, ← Real.rpow_neg h.le, ← Real.rpow_natCast, ← Real.rpow_mul h.le, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

lemma norm_symFn_sq (n : ℕ) (h : Vec3 → ℂ) (k : Vec3) :
    ‖symFn n h k‖ ^ 2 = cF ^ 2 * ((1 + normSq3 k) ^ n * ‖h k‖ ^ 2) := by
  rw [symFn, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, wt_inv_sq, mul_assoc]

lemma wt_mul_symFn (n : ℕ) (h : Vec3 → ℂ) (k : Vec3) : (wt n k : ℂ) * symFn n h k = (cF : ℂ) * h k := by
  have h0 : (wt n k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (wt_pos n k).ne'
  rw [symFn]
  push_cast
  field_simp

section Element

variable {h : Vec3 → ℂ}

lemma IsRapidHat.measurable_symFn (hh : IsRapidHat h) (n : ℕ) : Measurable (symFn n h) :=
  (Complex.measurable_ofReal.comp ((continuous_wt n).measurable.inv.const_mul cF)).mul hh.meas

lemma IsRapidHat.memLp (hh : IsRapidHat h) (n : ℕ) : MemLp (symFn n h) 2 (volume : Measure Vec3) := by
  refine (memLp_two_iff_integrable_sq_norm (hh.measurable_symFn n).aestronglyMeasurable).mpr ?_
  simp only [norm_symFn_sq]
  exact (hh.moment n).const_mul _

lemma IsRapidHat.symFn_neg (hh : IsRapidHat h) (n : ℕ) (k : Vec3) :
    symFn n h (-k) = starRingEnd ℂ (symFn n h k) := by
  rw [symFn, symFn, hh.herm, wt_neg, map_mul, Complex.conj_ofReal]

/-- The element of `H^n` whose transform is `(2π)^{-3/2} h`. -/
noncomputable def IsRapidHat.elt (hh : IsRapidHat h) (n : ℕ) : Hs n :=
  ofSymbol n (symFn n h) (hh.memLp n) (ae_of_all _ (hh.symFn_neg n))

lemma IsRapidHat.symbol_elt (hh : IsRapidHat h) (n : ℕ) : (hh.elt n).symbol =ᵐ[volume] symFn n h :=
  symbol_ofSymbol n _ (hh.memLp n) (ae_of_all _ (hh.symFn_neg n))

lemma IsRapidHat.hatFn_elt (hh : IsRapidHat h) (n : ℕ) :
    hatFn (hh.elt n) =ᵐ[volume] fun k => (cF : ℂ) * h k := by
  filter_upwards [hh.symbol_elt n] with k hk
  rw [hatFn, hk, wt_mul_symFn]

/-- The value is the inverse Fourier transform of `h`. -/
lemma IsRapidHat.eval_elt (hh : IsRapidHat h) (n : ℕ) (x : Vec3) :
    (hh.elt n).eval x = (2 * Real.pi) ^ (-(3 : ℝ)) * (expInt h x).re := by
  rw [eval_eq, expInt_congr (hh.hatFn_elt n), expInt_const_mul, Complex.re_ofReal_mul, ← cF_sq]
  ring

lemma IsRapidHat.norm_elt_sq (hh : IsRapidHat h) (n : ℕ) :
    ‖hh.elt n‖ ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, (1 + normSq3 k) ^ n * ‖h k‖ ^ 2 := by
  rw [norm_sq_eq, ← cF_sq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hh.symbol_elt n] with k hk
  rw [hk, norm_symFn_sq]

lemma IsRapidHat.integrable (hh : IsRapidHat h) : Integrable h := by
  have h1 := (hatFn_integrable le_rfl (hh.elt 2)).congr (hh.hatFn_elt 2)
  refine (h1.const_mul ((cF : ℂ)⁻¹)).congr (ae_of_all _ fun k => ?_)
  have h0 : (cF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cF_pos.ne'
  change (cF : ℂ)⁻¹ * ((cF : ℂ) * h k) = h k
  field_simp

end Element

/-! ### Schwartz functions -/

/-- One more power of the weight costs one derivative. -/
lemma weight_succ_mul (φ : SchwartzMap Vec3 ℝ) (n : ℕ) (k : Vec3) :
    (1 + normSq3 k) ^ (n + 1) * ‖fourierTransform3D (fun x => φ x) k‖ ^ 2 =
      (1 + normSq3 k) ^ n * ‖fourierTransform3D (fun x => φ x) k‖ ^ 2 +
        ∑ i : Fin 3, (1 + normSq3 k) ^ n *
          ‖fourierTransform3D (fun x => (∂_{(Pi.single i 1 : Vec3)} φ) x) k‖ ^ 2 := by
  have h1 : ∀ i : Fin 3, ‖fourierTransform3D (fun x => (∂_{(Pi.single i 1 : Vec3)} φ) x) k‖ ^ 2 =
      k i ^ 2 * ‖fourierTransform3D (fun x => φ x) k‖ ^ 2 := fun i => by
    rw [BulkField.FeatureAux.ft_partial, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [h1, normSq3, dot3, Fin.sum_univ_three]
  ring

lemma schwartz_moment (n : ℕ) : ∀ φ : SchwartzMap Vec3 ℝ,
    Integrable fun k : Vec3 => (1 + normSq3 k) ^ n * ‖fourierTransform3D (fun x => φ x) k‖ ^ 2 := by
  induction n with
  | zero =>
    intro φ
    simpa using BulkField.FeatureAux.ft_sq_integrable φ.integrable (φ.memLp 2)
  | succ n ih =>
    intro φ
    simp only [weight_succ_mul]
    exact (ih φ).add (integrable_finsetSum Finset.univ fun i _ => ih (∂_{(Pi.single i 1 : Vec3)} φ))

lemma ft_add_schwartz (φ ψ : SchwartzMap Vec3 ℝ) (k : Vec3) :
    fourierTransform3D (fun x => (φ + ψ) x) k =
      fourierTransform3D (fun x => φ x) k + fourierTransform3D (fun x => ψ x) k := by
  unfold fourierTransform3D
  rw [← integral_add (BulkField.FeatureAux.fourierIntegrand_integrable φ.integrable k)
    (BulkField.FeatureAux.fourierIntegrand_integrable ψ.integrable k)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change _ * (((φ x + ψ x : ℝ)) : ℂ) = _
  push_cast
  ring

lemma ft_neg (f : Vec3 → ℝ) (k : Vec3) :
    fourierTransform3D f (-k) = starRingEnd ℂ (fourierTransform3D f k) := by
  unfold fourierTransform3D
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change _ * _ = starRingEnd ℂ (_ * _)
  rw [map_mul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
    dot3_neg_left]
  push_cast
  ring_nf

lemma isRapidHat_schwartz (φ : SchwartzMap Vec3 ℝ) : IsRapidHat (fourierTransform3D fun x => φ x) where
  meas := (BulkField.FeatureAux.ft_continuous φ.integrable).measurable
  herm := ft_neg _
  moment n := schwartz_moment n φ

/-! ### Fourier inversion -/

/-- The function on the Euclidean space. -/
noncomputable def euclFn (φ : SchwartzMap Vec3 ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℂ := (φ (WithLp.ofLp y) : ℂ)

lemma inner_eq_dot3 (y z : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ y z = dot3 (WithLp.ofLp z) (WithLp.ofLp y) := by
  simp [PiLp.inner_apply, dot3]

lemma integral_ofLp (g : Vec3 → ℂ) :
    ∫ y : EuclideanSpace ℝ (Fin 3), g (WithLp.ofLp y) = ∫ x : Vec3, g x :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp' g

lemma integrable_ofLp {g : Vec3 → ℂ} (hg : Integrable g) :
    Integrable fun y : EuclideanSpace ℝ (Fin 3) => g (WithLp.ofLp y) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integrable_comp_of_integrable hg

lemma fourier_euclFn (φ : SchwartzMap Vec3 ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (euclFn φ) z = fourierTransform3D (fun x => φ x) ((2 * Real.pi) • WithLp.ofLp z) := by
  rw [Real.fourier_eq', fourierTransform3D, ← integral_ofLp]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change _ • euclFn φ y = _
  rw [euclFn, smul_eq_mul, inner_eq_dot3]
  congr 2
  simp only [dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  push_cast
  ring

/-- Fourier inversion for Schwartz functions, with the constants of `fourierTransform3D`. -/
lemma expInt_ft (φ : SchwartzMap Vec3 ℝ) (x : Vec3) :
    (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) * expInt (fourierTransform3D fun y => φ y) x = (φ x : ℂ) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hc : Continuous (euclFn φ) :=
    Complex.continuous_ofReal.comp (φ.continuous.comp (PiLp.continuous_ofLp 2 _))
  have hi : Integrable (euclFn φ) := integrable_ofLp (g := fun x => (φ x : ℂ)) φ.integrable.ofReal
  have hF : 𝓕 (euclFn φ) = fun z =>
      fourierTransform3D (fun x => φ x) ((2 * Real.pi) • WithLp.ofLp z) := funext (fourier_euclFn φ)
  have hFi : Integrable (𝓕 (euclFn φ)) := by
    rw [hF]
    exact integrable_ofLp (g := fun k => fourierTransform3D (fun x => φ x) ((2 * Real.pi) • k))
      ((isRapidHat_schwartz φ).integrable.comp_smul hpi)
  have h1 := congrFun (hc.fourierInv_fourier_eq hi hFi) (WithLp.toLp 2 x)
  rw [Real.fourierInv_eq', hF] at h1
  have h2 : (∫ z : EuclideanSpace ℝ (Fin 3), Complex.exp (((2 * Real.pi * inner ℝ z (WithLp.toLp 2 x) : ℝ) : ℂ) *
      Complex.I) • fourierTransform3D (fun x => φ x) ((2 * Real.pi) • WithLp.ofLp z)) =
      ∫ k : Vec3, (fun l : Vec3 => Complex.exp (Complex.I * (dot3 l x : ℂ)) *
        fourierTransform3D (fun y => φ y) l) ((2 * Real.pi) • k) := by
    rw [← integral_ofLp]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change _ • _ = _ * _
    rw [smul_eq_mul, inner_eq_dot3]
    congr 2
    simp only [dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    push_cast
    ring
  have h3 : |((2 * Real.pi) ^ Module.finrank ℝ Vec3)⁻¹| = (2 * Real.pi) ^ (-(3 : ℝ)) := by
    rw [abs_of_nonneg (by positivity), Real.rpow_neg (by positivity)]
    congr 1
    simp only [Module.finrank_fin_fun]
    norm_cast
  have h4 := Measure.integral_comp_smul (volume : Measure Vec3) (fun l : Vec3 =>
    Complex.exp (Complex.I * (dot3 l x : ℂ)) * fourierTransform3D (fun y => φ y) l) (2 * Real.pi)
  rw [h3, Complex.real_smul] at h4
  exact h4.symm.trans (h2.symm.trans h1)

lemma eval_schwartz (φ : SchwartzMap Vec3 ℝ) (n : ℕ) (x : Vec3) :
    ((isRapidHat_schwartz φ).elt n).eval x = φ x := by
  have h := congrArg Complex.re (expInt_ft φ x)
  rw [Complex.re_ofReal_mul, Complex.ofReal_re] at h
  rw [IsRapidHat.eval_elt, h]

/-! ### The projected field -/

lemma transverseProjC_neg (k : Vec3) (a : Fin 3 → ℂ) :
    transverseProjC (-k) (fun j => starRingEnd ℂ (a j)) = fun i => starRingEnd ℂ (transverseProjC k a i) := by
  funext i
  simp only [transverseProjC, normSq3_neg_sa, Pi.neg_apply, map_sub, map_mul, map_div₀, map_sum,
    Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- The projected vector is orthogonal to `k`. -/
lemma sum_mul_transverseProjC (k : Vec3) (a : Fin 3 → ℂ) : ∑ i : Fin 3, (k i : ℂ) * transverseProjC k a i = 0 := by
  rcases eq_or_ne (normSq3 k) 0 with hk | hk
  · have h1 : ∀ i, k i = 0 := fun i => by
      have h2 := norm_sq_le_normSq3 k
      have h3 : ‖k‖ = 0 := by nlinarith [norm_nonneg k]
      rw [norm_eq_zero.mp h3, Pi.zero_apply]
    simp [h1]
  · have hk' : (normSq3 k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hq : (normSq3 k : ℂ) = ∑ i : Fin 3, (k i : ℂ) * (k i : ℂ) := by
      simp only [normSq3, dot3]; push_cast; rfl
    have h1 : ∑ i : Fin 3, (k i : ℂ) * transverseProjC k a i = (∑ j : Fin 3, (k j : ℂ) * a j) -
        (∑ j : Fin 3, (k j : ℂ) * a j) / (normSq3 k : ℂ) * ∑ i : Fin 3, (k i : ℂ) * (k i : ℂ) := by
      simp only [transverseProjC, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← hq, div_mul_cancel₀ _ hk', sub_self]

lemma measurable_transverseProjC {a : Vec3 → Fin 3 → ℂ} (ha : ∀ j, Measurable fun k => a k j) (i : Fin 3) :
    Measurable fun k => transverseProjC k (a k) i := by
  have hc : ∀ j : Fin 3, Measurable fun k : Vec3 => (k j : ℂ) := fun j =>
    Complex.measurable_ofReal.comp (measurable_pi_apply j)
  have hq : Measurable fun k : Vec3 => (normSq3 k : ℂ) :=
    Complex.measurable_ofReal.comp continuous_normSq3_sa.measurable
  unfold transverseProjC
  exact (ha i).sub (((Finset.measurable_sum _ fun j _ => (hc j).mul (ha j)).div hq).mul (hc i))

/-- The transform `P_k ŵ(k)` of the component `i` of `ℙ w`. -/
noncomputable def lerayHat (f : FluidTest) (i : Fin 3) (k : Vec3) : ℂ :=
  transverseProjC k (vecFourierTransform3D f.w k) i

lemma vecFT_eq (f : FluidTest) (k : Vec3) (j : Fin 3) :
    vecFourierTransform3D f.w k j = fourierTransform3D (fun x => f.vel j x) k := rfl

lemma norm_lerayHat_sq_le (f : FluidTest) (i : Fin 3) (k : Vec3) :
    ‖lerayHat f i k‖ ^ 2 ≤ ∑ j : Fin 3, ‖fourierTransform3D (fun x => f.vel j x) k‖ ^ 2 :=
  (Finset.single_le_sum (f := fun j => ‖lerayHat f j k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (BulkVelHeat.transverseProjC_norm_sq_le k (vecFourierTransform3D f.w k))

lemma weight_nonneg (n : ℕ) (k : Vec3) : 0 ≤ (1 + normSq3 k) ^ n := pow_nonneg (one_add_normSq3_pos k).le n

lemma measurable_lerayHat (f : FluidTest) (i : Fin 3) : Measurable (lerayHat f i) :=
  measurable_transverseProjC (fun j => (isRapidHat_schwartz (f.vel j)).meas) i

lemma isRapidHat_leray (f : FluidTest) (i : Fin 3) : IsRapidHat (lerayHat f i) where
  meas := measurable_lerayHat f i
  herm k := by
    have h : vecFourierTransform3D f.w (-k) = fun j => starRingEnd ℂ (vecFourierTransform3D f.w k j) :=
      funext fun j => ft_neg _ k
    rw [lerayHat, h, transverseProjC_neg, lerayHat]
  moment n := by
    have h1 : Integrable fun k : Vec3 => ∑ j : Fin 3,
        (1 + normSq3 k) ^ n * ‖fourierTransform3D (fun x => f.vel j x) k‖ ^ 2 :=
      integrable_finsetSum Finset.univ fun j _ => schwartz_moment n (f.vel j)
    refine h1.mono' (((continuous_const.add continuous_normSq3_sa).pow n).measurable.mul
      ((measurable_lerayHat f i).norm.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg n k) (sq_nonneg _)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_lerayHat_sq_le f i k) (weight_nonneg n k)

/-- The component `i` of `ℙ w` in `H^n`. -/
noncomputable def lerayElt (f : FluidTest) (n : ℕ) (i : Fin 3) : Hs n := (isRapidHat_leray f i).elt n

/-- The temperature test in `H^n`. -/
noncomputable def tempElt (f : FluidTest) (n : ℕ) : Hs n := (isRapidHat_schwartz f.temp).elt n

lemma eval_lerayElt (f : FluidTest) (n : ℕ) (i : Fin 3) (x : Vec3) :
    (lerayElt f n i).eval x = lerayField f.w x i := by
  rw [lerayElt, IsRapidHat.eval_elt]
  rfl

lemma eval_tempElt (f : FluidTest) (n : ℕ) (x : Vec3) : (tempElt f n).eval x = f.φ x :=
  eval_schwartz f.temp n x

/-! ### The norms -/

/-- `N₅(f)²` is the sum of the squared norms of the four components. -/
lemma testNorm5_sq (f : FluidTest) : testNorm5 f ^ 2 =
    (2 * Real.pi) ^ (-(3 : ℝ)) * (∑ j : Fin 3,
      ∫ k : Vec3, (1 + normSq3 k) ^ 5 * ‖fourierTransform3D (fun x => f.vel j x) k‖ ^ 2) +
    (2 * Real.pi) ^ (-(3 : ℝ)) *
      ∫ k : Vec3, (1 + normSq3 k) ^ 5 * ‖fourierTransform3D (fun x => f.temp x) k‖ ^ 2 := by
  have h0 : ∀ g : Vec3 → ℂ, 0 ≤ ∫ k : Vec3, (1 + normSq3 k) ^ 5 * ‖g k‖ ^ 2 := fun g =>
    integral_nonneg fun k => mul_nonneg (weight_nonneg 5 k) (sq_nonneg _)
  rw [testNorm5, Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (h0 _)),
    Fin.sum_univ_castSucc, Finset.mul_sum]
  simp only [FluidTest.component, Fin.snoc_castSucc, Fin.snoc_last]

lemma moment_mono {h : Vec3 → ℂ} (hh : IsRapidHat h) {m n : ℕ} (hmn : m ≤ n) :
    ∫ k : Vec3, (1 + normSq3 k) ^ m * ‖h k‖ ^ 2 ≤ ∫ k : Vec3, (1 + normSq3 k) ^ n * ‖h k‖ ^ 2 :=
  integral_mono (hh.moment m) (hh.moment n) fun k => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [normSq3_nonneg_sa k]) hmn) (sq_nonneg _)

lemma norm_tempElt_le (f : FluidTest) {n : ℕ} (hn : n ≤ 5) : ‖tempElt f n‖ ≤ testNorm5 f := by
  refine le_of_sq_le_sq ?_ (testNorm5_nonneg f)
  have h0 : 0 ≤ ∑ j : Fin 3,
      ∫ k : Vec3, (1 + normSq3 k) ^ 5 * ‖fourierTransform3D (fun x => f.vel j x) k‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun k => mul_nonneg (weight_nonneg 5 k) (sq_nonneg _)
  have hc : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(3 : ℝ)) := by positivity
  rw [tempElt, IsRapidHat.norm_elt_sq, testNorm5_sq]
  exact (mul_le_mul_of_nonneg_left (moment_mono (isRapidHat_schwartz f.temp) hn) hc).trans
    (le_add_of_nonneg_left (mul_nonneg hc h0))

lemma norm_lerayElt_le (f : FluidTest) {n : ℕ} (hn : n ≤ 5) (i : Fin 3) : ‖lerayElt f n i‖ ≤ testNorm5 f := by
  refine le_of_sq_le_sq ?_ (testNorm5_nonneg f)
  have hc : (0 : ℝ) ≤ (2 * Real.pi) ^ (-(3 : ℝ)) := by positivity
  have h0 : 0 ≤ ∫ k : Vec3, (1 + normSq3 k) ^ 5 * ‖fourierTransform3D (fun x => f.temp x) k‖ ^ 2 :=
    integral_nonneg fun k => mul_nonneg (weight_nonneg 5 k) (sq_nonneg _)
  rw [lerayElt, IsRapidHat.norm_elt_sq, testNorm5_sq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) (le_add_of_nonneg_right (mul_nonneg hc h0))
  refine (moment_mono (isRapidHat_leray f i) hn).trans ?_
  rw [← integral_finsetSum _ fun j _ => schwartz_moment 5 (f.vel j)]
  refine integral_mono ((isRapidHat_leray f i).moment 5)
    (integrable_finsetSum Finset.univ fun j _ => schwartz_moment 5 (f.vel j)) fun k => ?_
  change _ ≤ ∑ j : Fin 3, _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_lerayHat_sq_le f i k) (weight_nonneg 5 k)

/-! ### The divergence -/

lemma sum_derivL_lerayElt (f : FluidTest) (n : ℕ) :
    derivL n 0 (lerayElt f (n + 1) 0) + derivL n 1 (lerayElt f (n + 1) 1) +
      derivL n 2 (lerayElt f (n + 1) 2) = 0 := by
  refine symbol_ext ?_
  have hz : (0 : Hs n).symbol =ᵐ[volume] (0 : Vec3 → ℂ) := Lp.coeFn_zero ℂ 2 (volume : Measure Vec3)
  filter_upwards [symbol_add (derivL n 0 (lerayElt f (n + 1) 0) + derivL n 1 (lerayElt f (n + 1) 1))
      (derivL n 2 (lerayElt f (n + 1) 2)),
    symbol_add (derivL n 0 (lerayElt f (n + 1) 0)) (derivL n 1 (lerayElt f (n + 1) 1)),
    symbol_derivL 0 (lerayElt f (n + 1) 0), symbol_derivL 1 (lerayElt f (n + 1) 1),
    symbol_derivL 2 (lerayElt f (n + 1) 2), (isRapidHat_leray f 0).symbol_elt (n + 1),
    (isRapidHat_leray f 1).symbol_elt (n + 1), (isRapidHat_leray f 2).symbol_elt (n + 1), hz]
    with k h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h := sum_mul_transverseProjC k (vecFourierTransform3D f.w k)
  rw [Fin.sum_univ_three] at h
  rw [h1, h2, h3, h4, h5, h9, lerayElt, lerayElt, lerayElt, h6, h7, h8, Pi.zero_apply]
  simp only [symFn, derivM, lerayHat]
  push_cast
  linear_combination (Complex.I * (wt 1 k : ℂ) * ((cF : ℂ) * ((wt (n + 1) k : ℂ))⁻¹)) * h

end HardSphereFluctuations.Proofs.Fluctuation.TestsAux
