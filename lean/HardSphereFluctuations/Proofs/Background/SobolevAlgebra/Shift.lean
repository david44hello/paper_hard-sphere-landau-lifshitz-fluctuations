-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra.Unique
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Translations and derivatives in `H^s(ℝ³)`
-/

namespace HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter

/-! ### Translations -/

/-- The multiplier `e^{-i k·y}` of the translation by `y`. -/
noncomputable def shiftM (y k : Vec3) : ℂ := Complex.exp (Complex.I * ((-dot3 k y : ℝ) : ℂ))

lemma norm_shiftM (y k : Vec3) : ‖shiftM y k‖ = 1 := by
  rw [shiftM, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma shiftM_isMultiplier (y : Vec3) : IsMultiplier (shiftM y) 1 where
  meas := (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_dot3_left y).neg))).measurable
  bound k := (norm_shiftM y k).le
  herm k := by
    rw [shiftM, shiftM, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, dot3_neg_left]
    push_cast
    ring_nf

lemma norm_shift_clm {s : ℕ} (y : Vec3) (f : Hs s) : ‖(shiftM_isMultiplier y).clm s s f‖ = ‖f‖ := by
  rw [norm_eq, norm_eq, eLpNorm_congr_ae ((shiftM_isMultiplier y).symbol_clm f)]
  congr 1
  refine eLpNorm_congr_norm_ae ?_ ?_ ?_
  · exact ((shiftM_isMultiplier y).meas.mul (symbol_measurable f)).aestronglyMeasurable
  · exact (symbol_measurable f).aestronglyMeasurable
  · exact Eventually.of_forall fun k => by rw [norm_mul, norm_shiftM, one_mul]

/-- The translation `f(· - y)` as a linear isometry. -/
noncomputable def shiftL (s : ℕ) (y : Vec3) : Hs s →ₗᵢ[ℝ] Hs s where
  toLinearMap := ((shiftM_isMultiplier y).clm s s).toLinearMap
  norm_map' f := norm_shift_clm y f

lemma symbol_shiftL {s : ℕ} (y : Vec3) (f : Hs s) :
    (shiftL s y f).symbol =ᵐ[volume] fun k => shiftM y k * f.symbol k :=
  (shiftM_isMultiplier y).symbol_clm f

lemma exp_mul_shiftM (k x y : Vec3) :
    Complex.exp (Complex.I * (dot3 k x : ℂ)) * shiftM y k =
      Complex.exp (Complex.I * (dot3 k (x - y) : ℂ)) := by
  rw [shiftM, ← Complex.exp_add, dot3_sub_right]
  push_cast
  ring_nf

lemma eval_shiftL {s : ℕ} (y : Vec3) (f : Hs s) (x : Vec3) :
    (shiftL s y f).eval x = f.eval (x - y) := by
  rw [eval_eq, eval_eq]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [symbol_shiftL y f] with k hk
  rw [hatFn, hk, hatFn, ← exp_mul_shiftM k x y]
  ring

lemma continuous_shiftM (k : Vec3) : Continuous fun y : Vec3 => shiftM y k :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_dot3_right k).neg))

lemma continuous_shiftL {s : ℕ} (f : Hs s) : Continuous fun y : Vec3 => shiftL s y f := by
  refine continuous_iff_continuousAt.mpr fun y₀ => ?_
  refine tendsto_sub_nhds_zero_iff.mp ?_
  refine tendsto_zero_of_symbol f (fun y k => shiftM y k - shiftM y₀ k) _ 2 (fun y => ?_)
    (Eventually.of_forall fun y k => ?_) fun k => ?_
  · filter_upwards [symbol_sub (shiftL s y f) (shiftL s y₀ f), symbol_shiftL y f, symbol_shiftL y₀ f]
      with k h1 h2 h3
    rw [h1, h2, h3, sub_mul]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_shiftM, norm_shiftM]
    norm_num
  · exact tendsto_sub_nhds_zero_iff.mpr (continuous_shiftM k).continuousAt

/-! ### The inclusion and the partial derivatives -/

/-- The multiplier `(1 + |k|²)^{-1/2}` of the inclusion `H^{n+1} → H^n`. -/
noncomputable def inclM (k : Vec3) : ℂ := (wt 1 k : ℂ)

lemma inclM_isMultiplier : IsMultiplier inclM 1 where
  meas := (Complex.continuous_ofReal.comp (continuous_wt 1)).measurable
  bound k := by
    rw [inclM, Complex.norm_of_nonneg (wt_pos 1 k).le]
    exact wt_le_one 1 k
  herm k := by rw [inclM, inclM, wt_neg, Complex.conj_ofReal]

/-- The multiplier `i k_j (1 + |k|²)^{-1/2}` of the partial derivative `∂_j : H^{n+1} → H^n`. -/
noncomputable def derivM (j : Fin 3) (k : Vec3) : ℂ := Complex.I * ((k j * wt 1 k : ℝ) : ℂ)

lemma derivM_isMultiplier (j : Fin 3) : IsMultiplier (derivM j) 1 where
  meas := (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_apply j).mul (continuous_wt 1)))).measurable
  bound k := by
    rw [derivM, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (wt_pos 1 k)]
    exact wt_one_mul_abs_le k j
  herm k := by
    rw [derivM, derivM, wt_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Pi.neg_apply]
    push_cast
    ring

/-- The inclusion `H^{n+1} → H^n`. -/
noncomputable def inclL (n : ℕ) : Hs (n + 1) →L[ℝ] Hs n := inclM_isMultiplier.clm (n + 1) n

/-- The partial derivative `∂_j : H^{n+1} → H^n`. -/
noncomputable def derivL (n : ℕ) (j : Fin 3) : Hs (n + 1) →L[ℝ] Hs n :=
  (derivM_isMultiplier j).clm (n + 1) n

lemma symbol_inclL {n : ℕ} (f : Hs (n + 1)) :
    (inclL n f).symbol =ᵐ[volume] fun k => inclM k * f.symbol k := inclM_isMultiplier.symbol_clm f

lemma symbol_derivL {n : ℕ} (j : Fin 3) (f : Hs (n + 1)) :
    (derivL n j f).symbol =ᵐ[volume] fun k => derivM j k * f.symbol k :=
  (derivM_isMultiplier j).symbol_clm f

lemma hatFn_inclL {n : ℕ} (f : Hs (n + 1)) : hatFn (inclL n f) =ᵐ[volume] hatFn f := by
  filter_upwards [symbol_inclL f] with k hk
  rw [hatFn, hk, hatFn, inclM, wt_add]
  push_cast
  ring

lemma hatFn_derivL {n : ℕ} (j : Fin 3) (f : Hs (n + 1)) :
    hatFn (derivL n j f) =ᵐ[volume] fun k => Complex.I * (k j : ℂ) * hatFn f k := by
  filter_upwards [symbol_derivL j f] with k hk
  rw [hatFn, hk, hatFn, derivM, wt_add]
  push_cast
  ring

lemma eval_inclL {n : ℕ} (f : Hs (n + 1)) (x : Vec3) : (inclL n f).eval x = f.eval x := by
  rw [eval_eq, eval_eq, expInt_congr (hatFn_inclL f)]

/-! ### The derivative of the value -/

/-- The linear form `y ↦ k · y`. -/
noncomputable def dotL (k : Vec3) : Vec3 →L[ℝ] ℝ :=
  ∑ j : Fin 3, k j • (ContinuousLinearMap.proj j : Vec3 →L[ℝ] ℝ)

lemma dotL_apply (k y : Vec3) : dotL k y = dot3 k y := by
  simp [dotL, dot3]

lemma continuous_dotL : Continuous dotL := by
  unfold dotL
  fun_prop

lemma norm_dotL_le (k : Vec3) : ‖dotL k‖ ≤ ∑ j : Fin 3, |k j| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul]; exact norm_le_pi_norm y j

/-- The derivative of `x ↦ e^{i k·x} z`. -/
noncomputable def expD (z : ℂ) (x k : Vec3) : Vec3 →L[ℝ] ℂ :=
  (dotL k).smulRight (Complex.exp (Complex.I * (dot3 k x : ℂ)) * (Complex.I * z))

lemma hasFDerivAt_exp_dot (z : ℂ) (x k : Vec3) :
    HasFDerivAt (fun y : Vec3 => Complex.exp (Complex.I * (dot3 k y : ℂ)) * z) (expD z x k) x := by
  have h1 : HasFDerivAt (fun y : Vec3 => (dotL k y : ℂ)) (Complex.ofRealCLM.comp (dotL k)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (dotL k).hasFDerivAt
  have h2 := ((h1.const_mul Complex.I).cexp).mul_const z
  simp only [dotL_apply] at h2
  refine h2.congr_fderiv ?_
  ext y
  simp [expD, dotL_apply]
  ring

lemma norm_expD_le (z : ℂ) (x k : Vec3) : ‖expD z x k‖ ≤ (∑ j : Fin 3, |k j|) * ‖z‖ := by
  rw [expD, ContinuousLinearMap.norm_smulRight_apply, norm_mul, norm_exp_dot, one_mul, norm_mul,
    Complex.norm_I, one_mul]
  exact mul_le_mul_of_nonneg_right (norm_dotL_le k) (norm_nonneg _)

lemma integrable_coord_mul_hatFn {n : ℕ} (hn : 2 ≤ n) (f : Hs (n + 1)) (j : Fin 3) :
    Integrable fun k : Vec3 => Complex.I * (k j : ℂ) * hatFn f k :=
  (hatFn_integrable hn (derivL n j f)).congr (hatFn_derivL j f)

lemma integrable_expD_bound {n : ℕ} (hn : 2 ≤ n) (f : Hs (n + 1)) :
    Integrable fun k : Vec3 => (∑ j : Fin 3, |k j|) * ‖hatFn f k‖ := by
  simp only [Finset.sum_mul]
  refine integrable_finsetSum _ fun j _ => ?_
  refine (integrable_coord_mul_hatFn hn f j).norm.congr (Eventually.of_forall fun k => ?_)
  change ‖Complex.I * (k j : ℂ) * hatFn f k‖ = _
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma measurable_expD {h : Vec3 → ℂ} (hh : Measurable h) (x : Vec3) :
    AEStronglyMeasurable (fun k : Vec3 => expD (h k) x k) (volume : Measure Vec3) := by
  have h1 : AEStronglyMeasurable (fun k : Vec3 =>
      Complex.exp (Complex.I * (dot3 k x : ℂ)) * (Complex.I * h k)) volume :=
    ((continuous_exp_dot x).measurable.mul (measurable_const.mul hh)).aestronglyMeasurable
  exact (ContinuousLinearMap.smulRightL ℝ Vec3 ℂ).aestronglyMeasurable_comp₂
    continuous_dotL.aestronglyMeasurable h1

lemma hasFDerivAt_expInt {n : ℕ} (hn : 2 ≤ n) (f : Hs (n + 1)) (x : Vec3) :
    HasFDerivAt (expInt (hatFn f)) (∫ k : Vec3, expD (hatFn f k) x k) x := by
  have hn' : 2 ≤ n + 1 := by omega
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
    (F' := fun y k => expD (hatFn f k) y k) univ_mem
    (Eventually.of_forall fun y => (integrable_exp_mul (hatFn_integrable hn' f) y).aestronglyMeasurable)
    (integrable_exp_mul (hatFn_integrable hn' f) x) (measurable_expD (hatFn_measurable f) x)
    (Eventually.of_forall fun k y _ => norm_expD_le _ y k) (integrable_expD_bound hn f)
    (Eventually.of_forall fun k y _ => hasFDerivAt_exp_dot (hatFn f k) y k)

lemma integral_expD_apply {n : ℕ} (hn : 2 ≤ n) (f : Hs (n + 1)) (x y : Vec3) :
    (∫ k : Vec3, expD (hatFn f k) x k) y = ∑ j : Fin 3, (y j : ℂ) * expInt (hatFn (derivL n j f)) x := by
  have hi : Integrable fun k : Vec3 => expD (hatFn f k) x k :=
    (integrable_expD_bound hn f).mono' (measurable_expD (hatFn_measurable f) x)
      (Eventually.of_forall fun k => norm_expD_le _ x k)
  rw [ContinuousLinearMap.integral_apply hi]
  have h1 : ∀ j : Fin 3, (y j : ℂ) * expInt (hatFn (derivL n j f)) x =
      ∫ k : Vec3, (y j : ℂ) * (Complex.exp (Complex.I * (dot3 k x : ℂ)) *
        (Complex.I * (k j : ℂ) * hatFn f k)) := fun j => by
    rw [expInt_congr (hatFn_derivL j f), expInt, ← integral_const_mul]
  simp only [h1]
  rw [← integral_finsetSum _ fun j _ =>
    (integrable_exp_mul (integrable_coord_mul_hatFn hn f j) x).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  change expD (hatFn f k) x k y = ∑ j : Fin 3, (y j : ℂ) * (Complex.exp (Complex.I * (dot3 k x : ℂ)) *
        (Complex.I * (k j : ℂ) * hatFn f k))
  rw [expD, ContinuousLinearMap.smulRight_apply, dotL_apply, Complex.real_smul]
  simp only [dot3, Fin.sum_univ_three]
  push_cast
  ring

lemma hasFDerivAt_eval {n : ℕ} (hn : 2 ≤ n) (f : Hs (n + 1)) (x : Vec3) :
    HasFDerivAt f.eval
      (∑ i : Fin 3, (derivL n i f).eval x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x := by
  have h : f.eval = fun y => cF * (expInt (hatFn f) y).re := funext fun y => eval_eq f y
  have h1 := (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_expInt hn f x)).const_mul cF
  rw [h]
  refine h1.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun y => ?_
  rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, integral_expD_apply hn f x y,
    map_sum, _root_.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, eval_eq,
    Complex.reCLM_apply, Complex.re_ofReal_mul]
  ring

/-! ### The derivative of the translates -/

/-- The multiplier of the difference quotient minus its limit. -/
noncomputable def quotM (y : Vec3) (r : ℝ) (k : Vec3) : ℂ :=
  ((r⁻¹ : ℝ) : ℂ) * (shiftM (r • y) k - 1) + Complex.I * (dot3 k y : ℂ)

lemma dot3_smul_right (k y : Vec3) (r : ℝ) : dot3 k (r • y) = r * dot3 k y := by
  simp only [dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma norm_quotM_le (y : Vec3) (r : ℝ) (k : Vec3) : ‖quotM y r k‖ ≤ 2 * |dot3 k y| := by
  have h1 : ‖shiftM (r • y) k - 1‖ ≤ |r| * |dot3 k y| := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_neg, dot3_smul_right, abs_mul]
  have h2 : ‖((r⁻¹ : ℝ) : ℂ) * (shiftM (r • y) k - 1)‖ ≤ |dot3 k y| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · rw [inv_mul_le_iff₀ (abs_pos.mpr hr)]
      exact h1
  have h3 : ‖Complex.I * (dot3 k y : ℂ)‖ = |dot3 k y| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖quotM y r k‖ ≤ _ := norm_add_le _ _
    _ ≤ _ := by rw [h3]; linarith

lemma tendsto_quotM (y k : Vec3) : Tendsto (fun r : ℝ => quotM y r k) (𝓝[≠] 0) (𝓝 0) := by
  have h0 : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * ((-(r * dot3 k y) : ℝ) : ℂ)))
      (-(Complex.I * (dot3 k y : ℂ))) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => ((-(r * dot3 k y) : ℝ) : ℂ)) ((-(1 * dot3 k y) : ℝ) : ℂ) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (dot3 k y)).neg).ofReal_comp
    have h2 := (h1.const_mul Complex.I).cexp
    refine h2.congr_deriv ?_
    simp
  have h3 := (hasDerivAt_iff_tendsto_slope_zero.mp h0).add_const (Complex.I * (dot3 k y : ℂ))
  rw [neg_add_cancel] at h3
  refine h3.congr fun r => ?_
  rw [quotM, shiftM, dot3_smul_right]
  simp

lemma abs_dot3_mul_wt_le (k y : Vec3) : |dot3 k y| * wt 1 k ≤ ∑ j : Fin 3, |y j| := by
  calc |dot3 k y| * wt 1 k ≤ (∑ j : Fin 3, |k j * y j|) * wt 1 k :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (wt_pos 1 k).le
    _ = ∑ j : Fin 3, |k j| * wt 1 k * |y j| := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [abs_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
        mul_le_of_le_one_left (abs_nonneg _) (wt_one_mul_abs_le k j)

lemma symbol_grad_sum {n : ℕ} (y : Vec3) (f : Hs (n + 1)) :
    (∑ i : Fin 3, y i • derivL n i f).symbol =ᵐ[volume]
      fun k => Complex.I * (dot3 k y : ℂ) * inclM k * f.symbol k := by
  rw [Fin.sum_univ_three]
  filter_upwards [symbol_add (y 0 • derivL n 0 f + y 1 • derivL n 1 f) (y 2 • derivL n 2 f),
    symbol_add (y 0 • derivL n 0 f) (y 1 • derivL n 1 f), symbol_smul (y 0) (derivL n 0 f),
    symbol_smul (y 1) (derivL n 1 f), symbol_smul (y 2) (derivL n 2 f), symbol_derivL 0 f,
    symbol_derivL 1 f, symbol_derivL 2 f] with k h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [derivM, inclM, dot3, Fin.sum_univ_three]
  push_cast
  ring

lemma symbol_quot {n : ℕ} (y : Vec3) (r : ℝ) (f : Hs (n + 1)) :
    (r⁻¹ • (shiftL n (r • y) (inclL n f) - inclL n f) + ∑ i : Fin 3, y i • derivL n i f).symbol
      =ᵐ[volume] fun k => (quotM y r k * inclM k) * f.symbol k := by
  filter_upwards [symbol_add (r⁻¹ • (shiftL n (r • y) (inclL n f) - inclL n f))
      (∑ i : Fin 3, y i • derivL n i f), symbol_smul r⁻¹ (shiftL n (r • y) (inclL n f) - inclL n f),
    symbol_sub (shiftL n (r • y) (inclL n f)) (inclL n f), symbol_shiftL (r • y) (inclL n f),
    symbol_inclL f, symbol_grad_sum y f] with k h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6, quotM]
  ring

/-- The translates are differentiable in the norm of `H^n`. -/
lemma hasDerivAt_shiftL {n : ℕ} (f : Hs (n + 1)) (y : Vec3) :
    HasDerivAt (fun r : ℝ => shiftL n (r • y) (inclL n f)) (-∑ i : Fin 3, y i • derivL n i f) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h0 : shiftL n ((0 : ℝ) • y) (inclL n f) = inclL n f := by
    refine symbol_ext ?_
    filter_upwards [symbol_shiftL ((0 : ℝ) • y) (inclL n f)] with k hk
    rw [hk, shiftM, dot3_smul_right]
    simp
  rw [← tendsto_sub_nhds_zero_iff]
  simp only [zero_add, h0, sub_neg_eq_add]
  refine tendsto_zero_of_symbol f (fun r k => quotM y r k * inclM k) _ (2 * ∑ j : Fin 3, |y j|)
    (fun r => symbol_quot y r f) (Eventually.of_forall fun r k => ?_) fun k => ?_
  · rw [norm_mul, inclM, Complex.norm_of_nonneg (wt_pos 1 k).le]
    calc ‖quotM y r k‖ * wt 1 k ≤ 2 * |dot3 k y| * wt 1 k :=
          mul_le_mul_of_nonneg_right (norm_quotM_le y r k) (wt_pos 1 k).le
      _ = 2 * (|dot3 k y| * wt 1 k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_dot3_mul_wt_le k y) zero_le_two
  · simpa using (tendsto_quotM y k).mul_const (inclM k)

end HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux
