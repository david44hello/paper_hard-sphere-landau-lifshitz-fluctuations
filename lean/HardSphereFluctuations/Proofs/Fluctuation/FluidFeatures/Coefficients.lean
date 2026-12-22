-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
public import HardSphereFluctuations.Proofs.Background.FluidFields
public import HardSphereFluctuations.Proofs.Fluctuation.Setting
import HardSphereFluctuations.Proofs.BulkField.Features.Analysis
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-!
# Square integrability of Sobolev functions and their gradients

An element of `H^n(ℝ³)`, `n ≥ 2`, has values in `L²(dx)` with `∫ f² ≤ 2 ‖f‖²`. The gradient of a smooth function is
bounded in `L²(dx)` by the norm in `H²`. For a curve of such functions the same holds in `L²(dr dx)`.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux

open scoped BigOperators ENNReal
open MeasureTheory Set
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux
open HardSphereFluctuations.Proofs.BulkField.FeatureAux (ft_sq_integrable ft_plancherel fourierIntegrand_integrable)

/-! ### The norm in `L²` of the values -/

lemma norm_hatFn_le {n : ℕ} (r : Hs n) (k : Vec3) : ‖hatFn r k‖ ≤ ‖r.symbol k‖ := by
  rw [hatFn, norm_mul, Complex.norm_of_nonneg (wt_pos n k).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (wt_le_one n k)

lemma hatFn_memLp {n : ℕ} (r : Hs n) : MemLp (hatFn r) 2 (volume : Measure Vec3) :=
  (symbol_memLp r).mono (hatFn_measurable r).aestronglyMeasurable (Filter.Eventually.of_forall (norm_hatFn_le r))

lemma expInt_eq_ft {h : Vec3 → ℂ} (hi : Integrable h) (x : Vec3) :
    expInt h x = fourierTransform3D (fun k => (h k).re) (-x) +
      Complex.I * fourierTransform3D (fun k => (h k).im) (-x) := by
  have hre : Integrable (fun k => (h k).re) := hi.re
  have him : Integrable (fun k => (h k).im) := hi.im
  unfold fourierTransform3D
  rw [← integral_const_mul, ← integral_add (fourierIntegrand_integrable hre (-x))
    ((fourierIntegrand_integrable him (-x)).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have h1 : -(Complex.I * (dot3 (-x) k : ℂ)) = Complex.I * (dot3 k x : ℂ) := by
    simp only [dot3, Fin.sum_univ_three, Pi.neg_apply]
    push_cast
    ring
  change _ * h k = _ * (((h k).re : ℝ) : ℂ) + Complex.I * (_ * (((h k).im : ℝ) : ℂ))
  rw [h1]
  conv_lhs => rw [← Complex.re_add_im (h k)]
  ring

lemma eval_sq_le {n : ℕ} (hn : 2 ≤ n) (r : Hs n) (x : Vec3) :
    r.eval x ^ 2 ≤ 2 * ((2 * Real.pi) ^ (-(3 : ℝ)) *
      (‖fourierTransform3D (fun k => (hatFn r k).re) (-x)‖ ^ 2 +
        ‖fourierTransform3D (fun k => (hatFn r k).im) (-x)‖ ^ 2)) := by
  have hc : cF ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
    rw [cF, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [eval_eq, mul_pow, hc, expInt_eq_ft (hatFn_integrable hn r) x]
  set a := fourierTransform3D (fun k => (hatFn r k).re) (-x)
  set b := fourierTransform3D (fun k => (hatFn r k).im) (-x)
  have h1 : (a + Complex.I * b).re ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    refine sq_le_sq' ?_ ?_
    · refine (abs_le.mp ((Complex.abs_re_le_norm (a + Complex.I * b)).trans (norm_add_le _ _ |>.trans ?_))).1
      rw [norm_mul, Complex.norm_I, one_mul]
    · refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_))
      rw [norm_mul, Complex.norm_I, one_mul]
  have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h3 : 0 ≤ (2 * Real.pi) ^ (-(3 : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) h3]

/-- The values are square integrable, with at most twice the integral of the square of the transform. -/
theorem eval_memLp_and_le {n : ℕ} (hn : 2 ≤ n) (r : Hs n) :
    MemLp r.eval 2 (volume : Measure Vec3) ∧ ∫ x : Vec3, r.eval x ^ 2 ≤ 2 * ∫ k : Vec3, ‖hatFn r k‖ ^ 2 := by
  have hi := hatFn_integrable hn r
  have hL := hatFn_memLp r
  have ha1 : Integrable (fun k => (hatFn r k).re) := hi.re
  have hb1 : Integrable (fun k => (hatFn r k).im) := hi.im
  have ha2 : MemLp (fun k => (hatFn r k).re) 2 (volume : Measure Vec3) := hL.re
  have hb2 : MemLp (fun k => (hatFn r k).im) 2 (volume : Measure Vec3) := hL.im
  have ia := (ft_sq_integrable ha1 ha2).comp_neg
  have ib := (ft_sq_integrable hb1 hb2).comp_neg
  have hmaj := ((ia.add ib).const_mul ((2 * Real.pi) ^ (-(3 : ℝ)))).const_mul 2
  have hmeas : AEStronglyMeasurable r.eval (volume : Measure Vec3) := (continuous_eval_point hn r).aestronglyMeasurable
  have hsq : Integrable (fun x => r.eval x ^ 2) := by
    refine hmaj.mono' (hmeas.pow 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact eval_sq_le hn r x
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hsq, ?_⟩
  refine (integral_mono hsq hmaj fun x => eval_sq_le hn r x).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul]
  congr 1
  have e1 := integral_neg_eq_self (fun x : Vec3 => ‖fourierTransform3D (fun k => (hatFn r k).re) x‖ ^ 2) volume
  have e2 := integral_neg_eq_self (fun x : Vec3 => ‖fourierTransform3D (fun k => (hatFn r k).im) x‖ ^ 2) volume
  have e3 : ∫ x : Vec3, ((fun x : Vec3 => ‖fourierTransform3D (fun k => (hatFn r k).re) (-x)‖ ^ 2) +
      fun x : Vec3 => ‖fourierTransform3D (fun k => (hatFn r k).im) (-x)‖ ^ 2) x = _ := integral_add ia ib
  rw [e3, e1, e2, mul_add, ft_plancherel ha1 ha2, ft_plancherel hb1 hb2,
    ← integral_add ha2.integrable_sq hb2.integrable_sq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change (hatFn r k).re ^ 2 + (hatFn r k).im ^ 2 = ‖hatFn r k‖ ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma integral_sq_le_of_hatFn {n m : ℕ} (hn : 2 ≤ n) (r : Hs n) (r' : Hs m)
    (h : ∀ᵐ k : Vec3, ‖hatFn r k‖ ≤ ‖r'.symbol k‖) : ∫ x : Vec3, r.eval x ^ 2 ≤ 2 * ‖r'‖ ^ 2 := by
  refine (eval_memLp_and_le hn r).2.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [norm_sq_eq]
  refine integral_mono_ae ((hatFn_memLp r).integrable_norm_pow two_ne_zero)
    ((symbol_memLp r').integrable_norm_pow two_ne_zero) ?_
  filter_upwards [h] with k hk
  exact pow_le_pow_left₀ (norm_nonneg _) hk 2

/-! ### Bounds of functions and gradients by the norm in `H²` -/

lemma gradScalar3D_eval {n : ℕ} (hn : 2 ≤ n) (r : Hs (n + 1)) (x : Vec3) (j : Fin 3) :
    gradScalar3D r.eval x j = (derivL n j r).eval x :=
  FluidFieldsAux.gradScalar3D_eq (c := fun i => (derivL n i r).eval x) (hasFDerivAt_eval hn r x) j

lemma integral_sq_le {f : Vec3 → ℝ} {C : ℝ} (hf : SobolevSize 2 f C) : ∫ x : Vec3, f x ^ 2 ≤ 2 * C ^ 2 := by
  obtain ⟨r, hr, hC⟩ := hf
  have h := integral_sq_le_of_hatFn le_rfl r r (Filter.Eventually.of_forall (norm_hatFn_le r))
  simp only [hr] at h
  exact h.trans (by nlinarith [norm_nonneg r])

lemma integral_grad_sq_le {f : Vec3 → ℝ} {C C' : ℝ} (hf : SobolevSize 2 f C) (hf' : SobolevSize 3 f C') (j : Fin 3) :
    ∫ x : Vec3, gradScalar3D f x j ^ 2 ≤ 2 * C ^ 2 := by
  obtain ⟨r, hr, hC⟩ := hf
  obtain ⟨q, hq, -⟩ := hf'
  have hq' : q.eval = f := funext hq
  have hrq : inclL 2 q = r := eval_inj le_rfl fun x => by rw [eval_inclL, hq, hr]
  have h1 : hatFn q =ᵐ[volume] hatFn r := by rw [← hrq]; exact (hatFn_inclL q).symm
  have h2 : ∀ᵐ k : Vec3, ‖hatFn (derivL 2 j q) k‖ ≤ ‖r.symbol k‖ := by
    filter_upwards [hatFn_derivL j q, h1] with k e1 e2
    rw [e1, e2, hatFn, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_of_nonneg (wt_pos 2 k).le, wt_add 1 1 k, ← mul_assoc, ← mul_assoc]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    exact (mul_le_of_le_one_left (wt_pos 1 k).le (wt_one_mul_abs_le k j)).trans (wt_le_one 1 k)
  have h := integral_sq_le_of_hatFn le_rfl (derivL 2 j q) r h2
  rw [← hq']
  simp only [gradScalar3D_eval le_rfl]
  exact h.trans (by nlinarith [norm_nonneg r])

lemma SobolevSize.nonneg {n : ℕ} {f : Vec3 → ℝ} {C : ℝ} (hf : SobolevSize n f C) : 0 ≤ C := by
  obtain ⟨r, -, hC⟩ := hf
  exact (norm_nonneg r).trans hC

lemma SobolevSize.mono {n : ℕ} {f : Vec3 → ℝ} {C C' : ℝ} (hf : SobolevSize n f C) (h : C ≤ C') :
    SobolevSize n f C' := by
  obtain ⟨r, hr, hC⟩ := hf
  exact ⟨r, hr, hC.trans h⟩

lemma SobolevSize.lower {n : ℕ} {f : Vec3 → ℝ} {C : ℝ} (hf : SobolevSize (n + 1) f C) : SobolevSize n f C := by
  obtain ⟨r, hr, hC⟩ := hf
  refine ⟨inclL n r, fun x => (eval_inclL r x).trans (hr x), (inclM_isMultiplier.norm_apply_le r).trans ?_⟩
  rwa [one_mul]

lemma PairSize.nonneg {n : ℕ} {w : Vec3 → Vec3} {φ : Vec3 → ℝ} {C : ℝ} (h : PairSize n w φ C) : 0 ≤ C :=
  SobolevSize.nonneg h.2

lemma PairSize.mono {n : ℕ} {w : Vec3 → Vec3} {φ : Vec3 → ℝ} {C C' : ℝ} (h : PairSize n w φ C) (hC : C ≤ C') :
    PairSize n w φ C' := ⟨fun i => SobolevSize.mono (h.1 i) hC, SobolevSize.mono h.2 hC⟩

lemma PairSize.lower {n : ℕ} {w : Vec3 → Vec3} {φ : Vec3 → ℝ} {C : ℝ} (h : PairSize (n + 1) w φ C) :
    PairSize n w φ C := ⟨fun i => SobolevSize.lower (h.1 i), SobolevSize.lower h.2⟩

/-! ### Functions that lie in all Sobolev spaces -/

/-- `f` lies in the Sobolev spaces of all orders. -/
def IsSmoothFn (f : Vec3 → ℝ) : Prop := ∀ n : ℕ, ∃ r : Hs n, r.eval = f

lemma IsSmoothFn.memLp {f : Vec3 → ℝ} (hf : IsSmoothFn f) : MemLp f 2 (volume : Measure Vec3) := by
  obtain ⟨r, rfl⟩ := hf 2
  exact (eval_memLp_and_le le_rfl r).1

lemma IsSmoothFn.grad {f : Vec3 → ℝ} (hf : IsSmoothFn f) (j : Fin 3) :
    IsSmoothFn (fun x => gradScalar3D f x j) := fun n => by
  obtain ⟨r, rfl⟩ := hf (n + 2 + 1)
  have h : (derivL (n + 2) j r).eval = fun x => gradScalar3D r.eval x j :=
    funext fun x => (gradScalar3D_eval (by omega) r x j).symm
  refine ⟨inclL n (inclL (n + 1) (derivL (n + 2) j r)), ?_⟩
  rw [← h]
  exact funext fun x => by rw [eval_inclL, eval_inclL]

lemma IsSmoothFn.differentiable {f : Vec3 → ℝ} (hf : IsSmoothFn f) : Differentiable ℝ f := by
  obtain ⟨r, rfl⟩ := hf 3
  exact fun x => (hasFDerivAt_eval le_rfl r x).differentiableAt

lemma IsSmoothFn.continuous {f : Vec3 → ℝ} (hf : IsSmoothFn f) : Continuous f := hf.differentiable.continuous

lemma IsSmoothFn.size {f : Vec3 → ℝ} (hf : IsSmoothFn f) (n : ℕ) : ∃ C : ℝ, SobolevSize n f C := by
  obtain ⟨r, rfl⟩ := hf n
  exact ⟨‖r‖, r, fun _ => rfl, le_rfl⟩

lemma IsSmoothFn.integrable_mul {f g : Vec3 → ℝ} (hf : IsSmoothFn f) (hg : IsSmoothFn g) :
    Integrable (fun x => f x * g x) := hf.memLp.integrable_mul hg.memLp

lemma IsSmoothFn.integral_grad_sq_le {f : Vec3 → ℝ} (hf : IsSmoothFn f) {C : ℝ} (h : SobolevSize 2 f C) (j : Fin 3) :
    ∫ x : Vec3, gradScalar3D f x j ^ 2 ≤ 2 * C ^ 2 := by
  obtain ⟨C', h'⟩ := hf.size 3
  exact FluidFeaturesAux.integral_grad_sq_le h h' j

/-- Integration by parts. -/
lemma IsSmoothFn.integral_mul_grad {f g : Vec3 → ℝ} (hf : IsSmoothFn f) (hg : IsSmoothFn g) (j : Fin 3) :
    ∫ x : Vec3, f x * gradScalar3D g x j = -∫ x : Vec3, gradScalar3D f x j * g x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ((hf.grad j).integrable_mul hg)
    (hf.integrable_mul (hg.grad j)) (hf.integrable_mul hg) (fun x _ => hf.differentiable x)
    fun x _ => hg.differentiable x

/-- The derivative is given by the partial derivatives. -/
lemma IsSmoothFn.hasFDerivAt {f : Vec3 → ℝ} (hf : IsSmoothFn f) (y : Vec3) :
    HasFDerivAt f (FluidFieldsAux.gradForm fun i => gradScalar3D f y i) y := by
  obtain ⟨r, rfl⟩ := hf 3
  have h := hasFDerivAt_eval le_rfl r y
  have e : (fun i => gradScalar3D r.eval y i) = fun i => (derivL 2 i r).eval y :=
    funext fun i => gradScalar3D_eval le_rfl r y i
  rw [e]; exact h

/-- Second partial derivatives commute. -/
lemma IsSmoothFn.grad_comm {f : Vec3 → ℝ} (hf : IsSmoothFn f) (i j : Fin 3) (x : Vec3) :
    gradScalar3D (fun y => gradScalar3D f y i) x j = gradScalar3D (fun y => gradScalar3D f y j) x i :=
  FluidFieldsAux.partial_symm (g := fun i y => gradScalar3D f y i)
    (h := fun j k => gradScalar3D (fun y => gradScalar3D f y j) x k) hf.hasFDerivAt
    (fun j => (hf.grad j).hasFDerivAt x) i j

/-- For a divergence-free `g` the integral of `∇f_i · ∂_i g` over all `i` vanishes. -/
lemma integral_transpose_eq_zero {f g : Fin 3 → Vec3 → ℝ} (hf : ∀ i, IsSmoothFn (f i)) (hg : ∀ i, IsSmoothFn (g i))
    (hdiv : ∀ x, ∑ j : Fin 3, gradScalar3D (g j) x j = 0) :
    ∫ x : Vec3, ∑ i : Fin 3, ∑ j : Fin 3, gradScalar3D (f i) x j * gradScalar3D (g j) x i = 0 := by
  have h1 : ∀ i j : Fin 3, Integrable (fun x => gradScalar3D (f i) x j * gradScalar3D (g j) x i) := fun i j =>
    ((hf i).grad j).integrable_mul ((hg j).grad i)
  have h2 : ∀ i j : Fin 3, Integrable (fun x => f i x * gradScalar3D (fun y => gradScalar3D (g j) y i) x j) :=
    fun i j => (hf i).integrable_mul (((hg j).grad i).grad j)
  have h3 : ∀ i x, ∑ j : Fin 3, gradScalar3D (fun y => gradScalar3D (g j) y i) x j = 0 := fun i x => by
    have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin 3) _ => ((hg j).grad j).hasFDerivAt x
    simp only [hdiv] at hs
    have h0 := congrArg (fun L => L (Pi.single i 1)) (hs.unique (hasFDerivAt_const (0 : ℝ) x))
    simp only [sum_apply, FluidFieldsAux.gradForm_single, zero_apply] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ => (hg j).grad_comm i j x
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h1 i j]
  have h4 : ∀ j : Fin 3, ∫ x, gradScalar3D (f i) x j * gradScalar3D (g j) x i =
      -∫ x, f i x * gradScalar3D (fun y => gradScalar3D (g j) y i) x j := fun j => by
    rw [(hf i).integral_mul_grad ((hg j).grad i) j, neg_neg]
  simp only [h4]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ => h2 i j]
  simp only [← Finset.mul_sum, h3, mul_zero, integral_zero, neg_zero]

/-- The gradient of a function that is not constant has a positive norm. -/
lemma IsSmoothFn.integral_grad_pos {f : Vec3 → ℝ} (hf : IsSmoothFn f) {a b : Vec3} (hab : f a ≠ f b) :
    0 < ∫ x : Vec3, ∑ j : Fin 3, gradScalar3D f x j ^ 2 := by
  have h0 : 0 ≤ fun x : Vec3 => ∑ j : Fin 3, gradScalar3D f x j ^ 2 := fun x =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hI : Integrable (fun x : Vec3 => ∑ j : Fin 3, gradScalar3D f x j ^ 2) :=
    integrable_finsetSum _ fun j _ => (hf.grad j).memLp.integrable_sq
  have hc : Continuous (fun x : Vec3 => ∑ j : Fin 3, gradScalar3D f x j ^ 2) :=
    continuous_finsetSum _ fun j _ => (hf.grad j).continuous.pow 2
  refine lt_of_le_of_ne (integral_nonneg h0) fun h => hab ?_
  have h1 := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg h0 hI).mp h.symm) hc continuous_zero
  have h2 : ∀ x j, gradScalar3D f x j = 0 := fun x j =>
    pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp (congrFun h1 x) j (Finset.mem_univ j))
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) hf.differentiable (fun x => ?_) a b
  rw [(hf.hasFDerivAt x).fderiv]
  simp [FluidFieldsAux.gradForm, h2]

/-! ### Curves -/

/-- The gradient of a combination. -/
lemma IsSmoothFn.grad_comb {f g : Vec3 → ℝ} (hf : IsSmoothFn f) (hg : IsSmoothFn g) (a b : ℝ) (x : Vec3) (j : Fin 3) :
    gradScalar3D (fun y => a * f y + b * g y) x j = a * gradScalar3D f x j + b * gradScalar3D g x j := by
  have h := ((hf.differentiable x).hasFDerivAt.const_mul a).add ((hg.differentiable x).hasFDerivAt.const_mul b)
  unfold gradScalar3D
  rw [show (fun y => a * f y + b * g y) = (fun y => a * f y) + fun y => b * g y from rfl, h.fderiv]
  simp

lemma curve_smooth {t : ℝ} {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve t f) {s : ℝ} (hs : s ∈ Icc 0 t) :
    IsSmoothFn (f s) := fun n => by
  obtain ⟨U, -, hU⟩ := hf n
  exact ⟨U s, funext (hU s hs)⟩

lemma curve_const (t : ℝ) {f : Vec3 → ℝ} (hf : IsSmoothFn f) : IsSobolevCurve t (fun _ => f) := fun n => by
  obtain ⟨r, rfl⟩ := hf n
  exact ⟨fun _ => r, contDiffOn_const, fun _ _ _ => rfl⟩

lemma curve_comb {t : ℝ} {f g : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve t f) (hg : IsSobolevCurve t g) (a b : ℝ) :
    IsSobolevCurve t (fun s x => a * f s x + b * g s x) := fun n => by
  obtain ⟨U, hU, hUe⟩ := hf (n + 2)
  obtain ⟨V, hV, hVe⟩ := hg (n + 2)
  refine ⟨fun s => inclL n (inclL (n + 1) (a • U s + b • V s)),
    (inclL n).contDiff.comp_contDiffOn ((inclL (n + 1)).contDiff.comp_contDiffOn
      ((hU.const_smul a).add (hV.const_smul b))), fun s hs x => ?_⟩
  rw [eval_inclL, eval_inclL, eval_add (by omega), eval_smul, eval_smul, hUe s hs, hVe s hs]

lemma curve_mono {t s : ℝ} (hst : s ≤ t) {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve t f) :
    IsSobolevCurve s f := fun n => by
  obtain ⟨U, hU, he⟩ := hf n
  exact ⟨U, hU.mono (Icc_subset_Icc_right hst), fun r hr => he r (Icc_subset_Icc_right hst hr)⟩

lemma curve_continuousOn_grad {t : ℝ} {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve t f) (j : Fin 3) :
    ContinuousOn (fun y : ℝ × Vec3 => gradScalar3D (f y.1) y.2 j) (Icc 0 t ×ˢ univ) := by
  obtain ⟨U, hU, hUe⟩ := hf 3
  have h1 : ContinuousOn (fun y : ℝ × Vec3 => (derivL 2 j (U y.1), y.2)) (Icc 0 t ×ˢ univ) :=
    ((derivL 2 j).continuous.comp_continuousOn
      (hU.continuousOn.comp continuousOn_fst fun y hy => hy.1)).prodMk continuousOn_snd
  refine ((continuous_eval le_rfl).comp_continuousOn h1).congr fun y hy => ?_
  change _ = (derivL 2 j (U y.1)).eval y.2
  rw [← gradScalar3D_eval le_rfl, show (U y.1).eval = f y.1 from funext (hUe y.1 hy.1)]

/-- The bound in `H²` along a curve. -/
lemma curve_size {t : ℝ} {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve t f) :
    ∃ C : ℝ, ∀ s ∈ Icc 0 t, SobolevSize 2 (f s) C := by
  obtain ⟨U, hU, hUe⟩ := hf 2
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hU.continuousOn
  exact ⟨R, fun s hs => ⟨U s, hUe s hs, hR s hs⟩⟩

/-! ### Square integrability in space and time -/

/-- The measure `dr dx` on the times in `J`. -/
noncomputable abbrev stVol (J : Set ℝ) : Measure (ℝ × Vec3) := (volume.restrict J).prod (volume : Measure Vec3)

lemma stVol_eq (J : Set ℝ) : stVol J = ((volume : Measure ℝ).prod (volume : Measure Vec3)).restrict (J ×ˢ univ) := by
  rw [stVol, ← Measure.prod_restrict, Measure.restrict_univ]

lemma memLp_spaceTime {J : Set ℝ} (hJ : MeasurableSet J) (hfin : volume J ≠ ⊤) {g : ℝ × Vec3 → ℝ}
    (hg : ContinuousOn g (J ×ˢ univ)) {K : ℝ}
    (hK : ∀ s ∈ J, Integrable (fun x : Vec3 => g (s, x) ^ 2) ∧ ∫ x : Vec3, g (s, x) ^ 2 ≤ K) :
    MemLp g 2 (stVol J) ∧ ∫ y, g y ^ 2 ∂(stVol J) ≤ K * (volume J).toReal := by
  have hm : AEStronglyMeasurable g (stVol J) := by
    rw [stVol_eq]
    exact hg.aestronglyMeasurable (hJ.prod MeasurableSet.univ)
  have hae : ∀ᵐ s ∂(volume.restrict J), s ∈ J := ae_restrict_mem hJ
  have hc : Integrable (fun _ : ℝ => K) (volume.restrict J) := by
    have : IsFiniteMeasure (volume.restrict J) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    exact integrable_const K
  have hnn : ∀ s, ∫ x : Vec3, ‖g (s, x) ^ 2‖ = ∫ x : Vec3, g (s, x) ^ 2 := fun s =>
    integral_congr_ae (Filter.Eventually.of_forall fun x => Real.norm_of_nonneg (sq_nonneg _))
  have hI : Integrable (fun y => g y ^ 2) (stVol J) := by
    refine (integrable_prod_iff (hm.pow 2)).mpr ⟨?_, ?_⟩
    · filter_upwards [hae] with s hs using (hK s hs).1
    · refine hc.mono' (hm.pow 2).norm.integral_prod_right' ?_
      filter_upwards [hae] with s hs
      change ‖∫ x : Vec3, ‖g (s, x) ^ 2‖‖ ≤ K
      rw [hnn, Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
      exact (hK s hs).2
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hI, ?_⟩
  rw [integral_prod _ hI]
  calc ∫ s, ∫ x : Vec3, g (s, x) ^ 2 ∂volume ∂(volume.restrict J) ≤ ∫ _ : ℝ, K ∂(volume.restrict J) := by
        refine integral_mono_ae hI.integral_prod_left hc ?_
        filter_upwards [hae] with s hs using (hK s hs).2
    _ = K * (volume J).toReal := by
        rw [integral_const, smul_eq_mul, mul_comm, measureReal_def, Measure.restrict_apply_univ]

lemma curve_grad_memLp {t : ℝ} {f : ℝ → Vec3 → ℝ} (hf : IsSobolevCurve t f) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJt : J ⊆ Icc 0 t) {N : ℝ} (hN : ∀ s ∈ J, SobolevSize 2 (f s) N) (j : Fin 3) :
    MemLp (fun y : ℝ × Vec3 => gradScalar3D (f y.1) y.2 j) 2 (stVol J) ∧
      ∫ y, gradScalar3D (f y.1) y.2 j ^ 2 ∂(stVol J) ≤ 2 * N ^ 2 * (volume J).toReal :=
  memLp_spaceTime hJ (measure_ne_top_of_subset hJt measure_Icc_lt_top.ne)
    ((curve_continuousOn_grad hf j).mono (prod_mono hJt subset_rfl)) fun s hs =>
    ⟨((curve_smooth hf (hJt hs)).grad j).memLp.integrable_sq,
      (curve_smooth hf (hJt hs)).integral_grad_sq_le (hN s hs) j⟩

end HardSphereFluctuations.Proofs.Fluctuation.FluidFeaturesAux
