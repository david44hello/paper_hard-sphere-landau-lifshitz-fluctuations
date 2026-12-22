-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra.Symbol
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

@[expose] public section

/-!
# Values of elements of `H^s(ℝ³)`, `s ≥ 2`
-/

namespace HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter

/-! ### The Euclidean pairing and the weight -/

lemma normSq3_nonneg_sa (k : Vec3) : 0 ≤ normSq3 k := by
  unfold normSq3 dot3
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (k i)

lemma continuous_normSq3_sa : Continuous normSq3 := by
  unfold normSq3 dot3
  fun_prop

lemma continuous_dot3_sa : Continuous fun q : Vec3 × Vec3 => dot3 q.1 q.2 := by
  unfold dot3
  fun_prop

lemma continuous_dot3_left (x : Vec3) : Continuous fun k : Vec3 => dot3 k x := by
  unfold dot3
  fun_prop

lemma continuous_dot3_right (k : Vec3) : Continuous fun x : Vec3 => dot3 k x := by
  unfold dot3
  fun_prop

lemma normSq3_neg_sa (k : Vec3) : normSq3 (-k) = normSq3 k := by
  simp [normSq3, dot3]

lemma dot3_neg_left (k x : Vec3) : dot3 (-k) x = -dot3 k x := by
  simp [dot3]

lemma dot3_add_left (k l x : Vec3) : dot3 (k + l) x = dot3 k x + dot3 l x := by
  simp [dot3, add_mul, Finset.sum_add_distrib]

lemma dot3_sub_right (k x y : Vec3) : dot3 k (x - y) = dot3 k x - dot3 k y := by
  simp [dot3, mul_sub, Finset.sum_sub_distrib]

lemma norm_sq_le_normSq3 (k : Vec3) : ‖k‖ ^ 2 ≤ normSq3 k := by
  have h : ‖k‖ ≤ Real.sqrt (normSq3 k) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    refine Real.abs_le_sqrt ?_
    have := Finset.single_le_sum (f := fun j : Fin 3 => k j * k j)
      (fun j _ => mul_self_nonneg (k j)) (Finset.mem_univ i)
    simpa [normSq3, dot3, sq] using this
  calc ‖k‖ ^ 2 ≤ Real.sqrt (normSq3 k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = normSq3 k := Real.sq_sqrt (normSq3_nonneg_sa k)

/-- The weight `(1 + |k|²)^{-s/2}`. -/
noncomputable def wt (s : ℕ) (k : Vec3) : ℝ := (1 + normSq3 k) ^ (-((s : ℝ) / 2))

lemma one_add_normSq3_pos (k : Vec3) : 0 < 1 + normSq3 k := by
  linarith [normSq3_nonneg_sa k]

lemma wt_pos (s : ℕ) (k : Vec3) : 0 < wt s k := Real.rpow_pos_of_pos (one_add_normSq3_pos k) _

lemma wt_le_one (s : ℕ) (k : Vec3) : wt s k ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [normSq3_nonneg_sa k])
    (neg_nonpos.mpr (by positivity))

lemma continuous_wt (s : ℕ) : Continuous (wt s) :=
  (continuous_const.add continuous_normSq3_sa).rpow_const fun k => Or.inl (one_add_normSq3_pos k).ne'

lemma wt_neg (s : ℕ) (k : Vec3) : wt s (-k) = wt s k := by rw [wt, wt, normSq3_neg_sa]

lemma wt_add (s t : ℕ) (k : Vec3) : wt (s + t) k = wt s k * wt t k := by
  rw [wt, wt, wt, ← Real.rpow_add (one_add_normSq3_pos k)]
  congr 1
  push_cast
  ring

lemma wt_one_mul_abs_le (k : Vec3) (i : Fin 3) : |k i| * wt 1 k ≤ 1 := by
  have h1 : wt 1 k = (Real.sqrt (1 + normSq3 k))⁻¹ := by
    rw [wt, Real.rpow_neg (one_add_normSq3_pos k).le, Real.sqrt_eq_rpow]
    norm_num
  have h2 : |k i| ≤ Real.sqrt (1 + normSq3 k) := by
    refine Real.abs_le_sqrt ?_
    have h3 := norm_sq_le_normSq3 k
    have h4 : |k i| ≤ ‖k‖ := norm_le_pi_norm k i
    have h5 : k i ^ 2 ≤ ‖k‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
    linarith
  rw [h1, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ h2 (Real.sqrt_nonneg _)

lemma wt_memLp {s : ℕ} (hs : 2 ≤ s) : MemLp (wt s) 2 (volume : Measure Vec3) := by
  refine (memLp_two_iff_integrable_sq (continuous_wt s).aestronglyMeasurable).mpr ?_
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have h := integrable_rpow_neg_one_add_norm_sq (E := Vec3) (μ := volume) (r := 2 * s)
    (by simp; linarith)
  refine h.mono' ((continuous_wt s).pow 2).aestronglyMeasurable (Eventually.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (by positivity), wt, ← Real.rpow_natCast, ← Real.rpow_mul (one_add_normSq3_pos k).le]
  have he : -((s : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(2 * s) / 2 := by push_cast; ring
  rw [he]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_sq_le_normSq3 k]) (by linarith)

/-! ### The transform and the value -/

/-- The Fourier transform `(1 + |k|²)^{-s/2} φ(k)` of an element. -/
noncomputable def hatFn {s : ℕ} (f : Hs s) (k : Vec3) : ℂ := (wt s k : ℂ) * f.symbol k

/-- `∫ e^{i k·x} h(k) dk`. -/
noncomputable def expInt (h : Vec3 → ℂ) (x : Vec3) : ℂ :=
  ∫ k : Vec3, Complex.exp (Complex.I * (dot3 k x : ℂ)) * h k

/-- `(2π)^{-3/2}`. -/
noncomputable def cF : ℝ := (2 * Real.pi) ^ (-((3 : ℝ) / 2))

lemma cF_pos : 0 < cF := Real.rpow_pos_of_pos (by positivity) _

lemma eval_eq {s : ℕ} (f : Hs s) (x : Vec3) : f.eval x = cF * (expInt (hatFn f) x).re := by
  simp only [Hs.eval, cF, expInt, hatFn, wt, mul_assoc]

lemma norm_exp_dot (k x : Vec3) : ‖Complex.exp (Complex.I * (dot3 k x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_exp_dot (x : Vec3) :
    Continuous fun k : Vec3 => Complex.exp (Complex.I * (dot3 k x : ℂ)) :=
  Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_dot3_left x)))

lemma integrable_exp_mul {h : Vec3 → ℂ} (hh : Integrable h) (x : Vec3) :
    Integrable fun k : Vec3 => Complex.exp (Complex.I * (dot3 k x : ℂ)) * h k := by
  refine hh.norm.mono' ((continuous_exp_dot x).aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (Eventually.of_forall fun k => ?_)
  rw [norm_mul, norm_exp_dot, one_mul]

lemma hatFn_measurable {s : ℕ} (f : Hs s) : Measurable (hatFn f) :=
  (Complex.measurable_ofReal.comp (continuous_wt s).measurable).mul (symbol_measurable f)

lemma hatFn_integrable {s : ℕ} (hs : 2 ≤ s) (f : Hs s) : Integrable (hatFn f) :=
  MemLp.integrable_mul (p := 2) (q := 2) (wt_memLp hs).ofReal (symbol_memLp f)

lemma hatFn_neg {s : ℕ} (f : Hs s) : ∀ᵐ k : Vec3, hatFn f (-k) = starRingEnd ℂ (hatFn f k) := by
  filter_upwards [symbol_neg f] with k hk
  rw [hatFn, hatFn, hk, wt_neg, map_mul, Complex.conj_ofReal]

lemma expInt_congr {g h : Vec3 → ℂ} (hgh : g =ᵐ[volume] h) (x : Vec3) : expInt g x = expInt h x := by
  refine integral_congr_ae ?_
  filter_upwards [hgh] with k hk
  rw [hk]

lemma expInt_add {g h : Vec3 → ℂ} (hg : Integrable g) (hh : Integrable h) (x : Vec3) :
    expInt (fun k => g k + h k) x = expInt g x + expInt h x := by
  rw [expInt, expInt, expInt, ← integral_add (integrable_exp_mul hg x) (integrable_exp_mul hh x)]
  simp only [mul_add]

lemma expInt_const_mul (c : ℂ) (h : Vec3 → ℂ) (x : Vec3) :
    expInt (fun k => c * h k) x = c * expInt h x := by
  rw [expInt, expInt, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  change _ * (c * h k) = c * (_ * h k)
  ring

/-- The integral of a function with `h(-k) = conj h(k)` is real. -/
lemma expInt_im {h : Vec3 → ℂ} (hh : ∀ᵐ k : Vec3, h (-k) = starRingEnd ℂ (h k)) (x : Vec3) :
    (expInt h x).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [expInt, ← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae ?_
  have h' := (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae hh
  filter_upwards [h'] with k hk
  rw [map_mul, ← Complex.exp_conj, ← hk, neg_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
    dot3_neg_left]
  push_cast
  ring_nf

lemma expInt_hatFn_re {s : ℕ} (f : Hs s) (x : Vec3) :
    ((expInt (hatFn f) x).re : ℂ) = expInt (hatFn f) x :=
  Complex.ext rfl (by rw [Complex.ofReal_im, expInt_im (hatFn_neg f)])

/-! ### The bound of the value -/

/-- The `L²` norm of the weight. -/
noncomputable def wtNorm (s : ℕ) : ℝ := (eLpNorm (wt s) 2 (volume : Measure Vec3)).toReal

lemma lintegral_hatFn_le {s : ℕ} (hs : 2 ≤ s) (f : Hs s) :
    ∫⁻ k : Vec3, ‖hatFn f k‖ₑ ≤ ENNReal.ofReal (wtNorm s) * ‖f‖ₑ := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (wt_memLp hs).aestronglyMeasurable (symbol_memLp f).aestronglyMeasurable
  have hm : AEStronglyMeasurable (wt s • f.symbol) (volume : Measure Vec3) :=
    (wt_memLp hs).aestronglyMeasurable.smul (symbol_memLp f).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hm, ← enorm_eq] at h
  rw [wtNorm, ENNReal.ofReal_toReal (wt_memLp hs).eLpNorm_ne_top]
  refine le_trans (le_of_eq (lintegral_congr fun k => ?_)) h
  simp [hatFn]

lemma integral_norm_hatFn_le {s : ℕ} (hs : 2 ≤ s) (f : Hs s) :
    ∫ k : Vec3, ‖hatFn f k‖ ≤ wtNorm s * ‖f‖ := by
  have h0 : 0 ≤ wtNorm s := ENNReal.toReal_nonneg
  rw [integral_norm_eq_lintegral_enorm (hatFn_measurable f).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul h0, ofReal_norm]
  exact lintegral_hatFn_le hs f

lemma norm_expInt_le (h : Vec3 → ℂ) (x : Vec3) : ‖expInt h x‖ ≤ ∫ k : Vec3, ‖h k‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
  refine Eventually.of_forall fun k => ?_
  change ‖_ * h k‖ = ‖h k‖
  rw [norm_mul, norm_exp_dot, one_mul]

lemma abs_eval_le {s : ℕ} (hs : 2 ≤ s) (f : Hs s) (x : Vec3) :
    |f.eval x| ≤ cF * wtNorm s * ‖f‖ := by
  rw [eval_eq, abs_mul, abs_of_pos cF_pos, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ cF_pos.le
  exact (Complex.abs_re_le_norm _).trans ((norm_expInt_le _ x).trans (integral_norm_hatFn_le hs f))

lemma hatFn_add {s : ℕ} (f g : Hs s) : hatFn (f + g) =ᵐ[volume] fun k => hatFn f k + hatFn g k := by
  filter_upwards [symbol_add f g] with k hk
  rw [hatFn, hk, mul_add, hatFn, hatFn]

lemma hatFn_smul {s : ℕ} (c : ℝ) (f : Hs s) :
    hatFn (c • f) =ᵐ[volume] fun k => (c : ℂ) * hatFn f k := by
  filter_upwards [symbol_smul c f] with k hk
  rw [hatFn, hk, hatFn]
  ring

lemma eval_add {s : ℕ} (hs : 2 ≤ s) (f g : Hs s) (x : Vec3) :
    (f + g).eval x = f.eval x + g.eval x := by
  rw [eval_eq, eval_eq, eval_eq, expInt_congr (hatFn_add f g),
    expInt_add (hatFn_integrable hs f) (hatFn_integrable hs g), Complex.add_re, mul_add]

lemma eval_smul {s : ℕ} (c : ℝ) (f : Hs s) (x : Vec3) : (c • f).eval x = c * f.eval x := by
  rw [eval_eq, eval_eq, expInt_congr (hatFn_smul c f), expInt_const_mul, Complex.re_ofReal_mul]
  ring

/-- The value at `x` as a bounded linear functional. -/
noncomputable def evalL {s : ℕ} (hs : 2 ≤ s) (x : Vec3) : Hs s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f.eval x
      map_add' := fun f g => eval_add hs f g x
      map_smul' := fun c f => eval_smul c f x } (cF * wtNorm s) fun f => abs_eval_le hs f x

lemma evalL_apply {s : ℕ} (hs : 2 ≤ s) (x : Vec3) (f : Hs s) : evalL hs x f = f.eval x := rfl

lemma cF_mul_wtNorm_nonneg (s : ℕ) : 0 ≤ cF * wtNorm s := mul_nonneg cF_pos.le ENNReal.toReal_nonneg

lemma norm_evalL_le {s : ℕ} (hs : 2 ≤ s) (x : Vec3) : ‖evalL hs x‖ ≤ cF * wtNorm s :=
  LinearMap.mkContinuous_norm_le _ (cF_mul_wtNorm_nonneg s) _

/-! ### Continuity of the value -/

lemma continuous_expInt {h : Vec3 → ℂ} (hh : Integrable h) : Continuous (expInt h) := by
  refine continuous_of_dominated (bound := fun k => ‖h k‖)
    (fun x => (integrable_exp_mul hh x).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun k => ?_) hh.norm (Eventually.of_forall fun k => ?_)
  · rw [norm_mul, norm_exp_dot, one_mul]
  · exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_dot3_right k)))).mul continuous_const

lemma continuous_eval_point {s : ℕ} (hs : 2 ≤ s) (f : Hs s) : Continuous f.eval := by
  have h : f.eval = fun x => cF * (expInt (hatFn f) x).re := funext fun x => eval_eq f x
  rw [h]
  exact continuous_const.mul (Complex.continuous_re.comp (continuous_expInt (hatFn_integrable hs f)))

lemma continuous_eval_uncurry {s : ℕ} (hs : 2 ≤ s) :
    Continuous (fun q : Hs s × Vec3 => q.1.eval q.2) := by
  refine continuous_prod_of_continuous_lipschitzWith _ ⟨cF * wtNorm s, cF_mul_wtNorm_nonneg s⟩
    (fun f => continuous_eval_point hs f) fun x => ?_
  exact (evalL hs x).lipschitzWith.weaken (NNReal.coe_le_coe.mp (norm_evalL_le hs x))

end HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux
