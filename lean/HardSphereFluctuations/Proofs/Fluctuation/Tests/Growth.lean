-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Fluctuation.Setting
public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
import HardSphereFluctuations.Proofs.BulkField.Features.Analysis

@[expose] public section

/-!
# Gaussian growth of curves in `H³(ℝ³)`

A continuous function `G` of the velocity with values in `H³(ℝ³)` and `‖G(v)‖ ≤ B e^{b |v|²}` gives a function
`G(v)(x)` of Gaussian growth, with a constant that is a multiple of `B`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.TestsAux

open scoped BigOperators ENNReal
open MeasureTheory Filter
open HardSphereFluctuations.Lemma62
open HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-! ### The norm of the values in `L²` -/

section Values

variable {s : ℕ}

lemma norm_hatFn_le (r : Hs s) (k : Vec3) : ‖hatFn r k‖ ≤ ‖r.symbol k‖ := by
  rw [hatFn, norm_mul, Complex.norm_of_nonneg (wt_pos s k).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (wt_le_one s k)

lemma hatFn_memLp (r : Hs s) : MemLp (hatFn r) 2 (volume : Measure Vec3) :=
  (symbol_memLp r).of_le (hatFn_measurable r).aestronglyMeasurable (ae_of_all _ (norm_hatFn_le r))

lemma integral_hatFn_sq_le (r : Hs s) : ∫ k : Vec3, ‖hatFn r k‖ ^ 2 ≤ ‖r‖ ^ 2 := by
  rw [norm_sq_eq]
  exact integral_mono ((hatFn_memLp r).integrable_norm_pow (by norm_num))
    ((symbol_memLp r).integrable_norm_pow (by norm_num))
    fun k => pow_le_pow_left₀ (norm_nonneg _) (norm_hatFn_le r k) 2

/-- The Fourier integral in terms of the transforms of the real and the imaginary part. -/
lemma expInt_eq_ft {h : Vec3 → ℂ} (hh : Integrable h) (x : Vec3) :
    expInt h x = fourierTransform3D (fun k => (h k).re) (-x) +
      Complex.I * fourierTransform3D (fun k => (h k).im) (-x) := by
  have hre : Integrable fun k => (h k).re := hh.re
  have him : Integrable fun k => (h k).im := hh.im
  unfold fourierTransform3D
  rw [← integral_const_mul, ← integral_add (BulkField.FeatureAux.fourierIntegrand_integrable hre (-x))
    ((BulkField.FeatureAux.fourierIntegrand_integrable him (-x)).const_mul _), expInt]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  have h1 : dot3 (-x) k = -dot3 k x := by
    simp only [dot3, Pi.neg_apply, Fin.sum_univ_three]; ring
  have h2 : -(Complex.I * ((-dot3 k x : ℝ) : ℂ)) = Complex.I * (dot3 k x : ℂ) := by push_cast; ring
  change Complex.exp (Complex.I * (dot3 k x : ℂ)) * h k =
    Complex.exp (-(Complex.I * (dot3 (-x) k : ℂ))) * ((h k).re : ℂ) +
      Complex.I * (Complex.exp (-(Complex.I * (dot3 (-x) k : ℂ))) * ((h k).im : ℂ))
  rw [h1, h2]
  conv_lhs => rw [← Complex.re_add_im (h k)]
  ring

/-- The square of the value is at most twice the squares of the two transforms. -/
lemma eval_sq_le (hs : 2 ≤ s) (r : Hs s) (x : Vec3) : r.eval x ^ 2 ≤
    2 * (cF ^ 2 * ‖fourierTransform3D (fun k => (hatFn r k).re) (-x)‖ ^ 2) +
      2 * (cF ^ 2 * ‖fourierTransform3D (fun k => (hatFn r k).im) (-x)‖ ^ 2) := by
  set a := ‖fourierTransform3D (fun k => (hatFn r k).re) (-x)‖
  set b := ‖fourierTransform3D (fun k => (hatFn r k).im) (-x)‖
  have h1 : |(expInt (hatFn r) x).re| ≤ a + b := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [expInt_eq_ft (hatFn_integrable hs r)]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_I, one_mul]
  have h2 : (expInt (hatFn r) x).re ^ 2 ≤ (a + b) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  rw [eval_eq, mul_pow]
  calc cF ^ 2 * (expInt (hatFn r) x).re ^ 2 ≤ cF ^ 2 * (2 * a ^ 2 + 2 * b ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg _)
    _ = _ := by ring

/-- For `s ≥ 2` the values are square integrable, with a norm of at most `√2` times the norm of the element. -/
lemma eval_sq_integral (hs : 2 ≤ s) (r : Hs s) :
    Integrable (fun x => r.eval x ^ 2) ∧ ∫ x : Vec3, r.eval x ^ 2 ≤ 2 * ‖r‖ ^ 2 := by
  have hre : Integrable fun k => (hatFn r k).re := (hatFn_integrable hs r).re
  have him : Integrable fun k => (hatFn r k).im := (hatFn_integrable hs r).im
  have mre : MemLp (fun k => (hatFn r k).re) 2 := (hatFn_memLp r).re
  have mim : MemLp (fun k => (hatFn r k).im) 2 := (hatFn_memLp r).im
  have hc : cF ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
    rw [cF, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have ia := (BulkField.FeatureAux.ft_sq_integrable hre mre).comp_neg
  have ib := (BulkField.FeatureAux.ft_sq_integrable him mim).comp_neg
  have ja := (ia.const_mul (cF ^ 2)).const_mul 2
  have jb := (ib.const_mul (cF ^ 2)).const_mul 2
  have h1 : Integrable (fun x => r.eval x ^ 2) := by
    refine (ja.add jb).mono' ((continuous_eval_point hs r).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact eval_sq_le hs r x
  refine ⟨h1, (integral_mono h1 (ja.add jb) (eval_sq_le hs r)).trans ?_⟩
  have pa := BulkField.FeatureAux.ft_plancherel hre mre
  have pb := BulkField.FeatureAux.ft_plancherel him mim
  have ea := integral_neg_eq_self (fun x => ‖fourierTransform3D (fun k => (hatFn r k).re) x‖ ^ 2) volume
  have eb := integral_neg_eq_self (fun x => ‖fourierTransform3D (fun k => (hatFn r k).im) x‖ ^ 2) volume
  have h2 : ∫ k : Vec3, ‖hatFn r k‖ ^ 2 = (∫ k : Vec3, (hatFn r k).re ^ 2) + ∫ k : Vec3, (hatFn r k).im ^ 2 := by
    rw [← integral_add mre.integrable_sq mim.integrable_sq]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change ‖hatFn r k‖ ^ 2 = (hatFn r k).re ^ 2 + (hatFn r k).im ^ 2
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h3 := integral_hatFn_sq_le r
  rw [integral_add' ja jb, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, ea, eb,
    hc, pa, pb]
  linarith

end Values

/-! ### Values and derivatives of an element of `H³` -/

lemma contDiff_eval {n : ℕ} (hn : 2 ≤ n) (r : Hs (n + 1)) : ContDiff ℝ 1 r.eval := by
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨_, ?_, hasFDerivAt_eval hn r⟩
  exact continuous_finsetSum _ fun i _ => (continuous_eval_point hn (derivL n i r)).smul continuous_const

lemma fderiv_eval {n : ℕ} (hn : 2 ≤ n) (r : Hs (n + 1)) (x : Vec3) (j : Fin 3) :
    fderiv ℝ r.eval x (Pi.single j 1) = (derivL n j r).eval x := by
  rw [(hasFDerivAt_eval hn r x).fderiv]
  simp [sum_apply, Pi.single_apply]

lemma norm_derivL_le {n : ℕ} (j : Fin 3) (r : Hs (n + 1)) : ‖derivL n j r‖ ≤ ‖r‖ :=
  ((derivM_isMultiplier j).norm_apply_le r).trans_eq (one_mul _)

lemma norm_inclL_le {n : ℕ} (r : Hs (n + 1)) : ‖inclL n r‖ ≤ ‖r‖ :=
  (inclM_isMultiplier.norm_apply_le r).trans_eq (one_mul _)

lemma gradX_eval {n : ℕ} (hn : 2 ≤ n) (G : Vec3 → Hs (n + 1)) (j : Fin 3) (x v : Vec3) :
    gradX (fun x v => (G v).eval x) j x v = (derivL n j (G v)).eval x := fderiv_eval hn (G v) x j

/-! ### Gaussian growth -/

/-- The constant of the growth bound. -/
noncomputable def growthC : ℝ := 3 + cF * wtNorm 2 + cF * wtNorm 3

lemma growthC_bounds : 3 ≤ growthC ∧ cF * wtNorm 2 ≤ growthC ∧ cF * wtNorm 3 ≤ growthC := by
  have h2 := cF_mul_wtNorm_nonneg 2
  have h3 := cF_mul_wtNorm_nonneg 3
  unfold growthC
  exact ⟨by linarith, by linarith, by linarith⟩

lemma growthC_nonneg : 0 ≤ growthC := by linarith [growthC_bounds.1]

/-- A curve in `H³` of Gaussian growth in the velocity gives a function of Gaussian growth. -/
theorem growth_of_curve {G : Vec3 → Hs 3} (hG : Continuous G) {b B : ℝ}
    (hB : ∀ v, ‖G v‖ ≤ B * Real.exp (b * normSq3 v)) :
    HasGaussianGrowth b (growthC * B) (fun x v => (G v).eval x) := by
  have hC := growthC_bounds
  have h23 : 2 ≤ 3 := by norm_num
  have hD : ∀ j v, ‖derivL 2 j (G v)‖ ≤ B * Real.exp (b * normSq3 v) := fun j v =>
    (norm_derivL_le j (G v)).trans (hB v)
  have hsmall : ∀ {a : ℝ} (y : ℝ) (v : Vec3), 0 ≤ y → a ≤ growthC → y ≤ B * Real.exp (b * normSq3 v) →
      a * y ≤ growthC * B * Real.exp (b * normSq3 v) := fun y v hy ha h => by
    rw [mul_assoc]
    exact mul_le_mul ha h hy growthC_nonneg
  have hgrad : ∀ j : Fin 3, gradX (fun x v => (G v).eval x) j = fun x v => (derivL 2 j (G v)).eval x :=
    fun j => funext fun x => funext fun v => gradX_eval le_rfl G j x v
  refine ⟨?_, fun v => contDiff_eval le_rfl (G v), fun j => ?_, fun x v => ?_, fun j x v => ?_, fun v => ?_,
    fun j v => ?_, fun v => ?_⟩
  · exact (continuous_eval_uncurry h23).comp ((hG.comp continuous_snd).prodMk continuous_fst)
  · rw [hgrad j]
    exact (continuous_eval_uncurry le_rfl).comp
      ((((derivL 2 j).continuous.comp hG).comp continuous_snd).prodMk continuous_fst)
  · exact (abs_eval_le h23 (G v) x).trans (hsmall _ v (norm_nonneg _) hC.2.2 (hB v))
  · rw [hgrad j]
    exact (abs_eval_le le_rfl _ x).trans (hsmall _ v (norm_nonneg _) hC.2.1 (hD j v))
  · exact (eval_sq_integral h23 (G v)).1
  · rw [hgrad j]
    exact (eval_sq_integral le_rfl _).1
  · have h1 := (eval_sq_integral h23 (G v)).2
    have h2 := fun j => (eval_sq_integral le_rfl (derivL 2 j (G v))).2
    have h3 : ∀ j, ‖derivL 2 j (G v)‖ ^ 2 ≤ ‖G v‖ ^ 2 := fun j =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_derivL_le j (G v)) 2
    have h4 := pow_le_pow_left₀ (by positivity) (hsmall _ v (norm_nonneg _) hC.1 (hB v)) 2
    rw [Fin.sum_univ_three]
    simp only [hgrad]
    refine le_trans ?_ h4
    nlinarith [h2 0, h2 1, h2 2, h3 0, h3 1, h3 2, sq_nonneg ‖G v‖]

/-- The transport of the values of a curve in `H⁴` is a curve in `H³`. -/
noncomputable def transportCurve (G : Vec3 → Hs 4) (v : Vec3) : Hs 3 := ∑ j : Fin 3, v j • derivL 3 j (G v)

lemma eval_transportCurve (G : Vec3 → Hs 4) (x v : Vec3) :
    (transportCurve G v).eval x = freeTransport (fun x v => (G v).eval x) x v := by
  have h3 : 2 ≤ 3 := by norm_num
  rw [transportCurve, ← evalL_apply h3, map_sum, freeTransport]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, evalL_apply, gradX_eval h3, smul_eq_mul]

lemma continuous_transportCurve {G : Vec3 → Hs 4} (hG : Continuous G) : Continuous (transportCurve G) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).smul ((derivL 3 j).continuous.comp hG)

lemma norm_transportCurve_le (G : Vec3 → Hs 4) (v : Vec3) : ‖transportCurve G v‖ ≤ (∑ j : Fin 3, |v j|) * ‖G v‖ := by
  rw [transportCurve, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_derivL_le j (G v)) (abs_nonneg _)

end HardSphereFluctuations.Proofs.Fluctuation.TestsAux
