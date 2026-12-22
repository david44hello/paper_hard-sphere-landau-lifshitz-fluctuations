-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
public import HardSphereFluctuations.Defs.RestFluid
import HardSphereFluctuations.Proofs.EquilibriumFluidField
import HardSphereFluctuations.Proofs.BulkField.Features.Analysis

@[expose] public section

/-!
# The Parseval identity for the values of `H^s(ℝ³)`, `s ≥ 2`

The transform `h` of a real function has an even real part and an odd imaginary part. The Plancherel identity for
integrable real functions, applied to both parts, gives the identity for the values.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-! ### Symmetry of the transform -/

lemma integral_add_three {α : Type} [MeasurableSpace α] {μ : Measure α} {a b c : α → ℝ} (ha : Integrable a μ)
    (hb : Integrable b μ) (hc : Integrable c μ) :
    ∫ x, (a x + b x + c x) ∂μ = ∫ x, a x ∂μ + ∫ x, b x ∂μ + ∫ x, c x ∂μ :=
  (integral_add (f := fun x => a x + b x) (ha.add hb) hc).trans (by rw [integral_add ha hb])

lemma dot3_neg_right_fr (k x : Vec3) : dot3 k (-x) = -dot3 k x := by simp [dot3]

lemma dot3_comm_fr (k x : Vec3) : dot3 k x = dot3 x k := by simp [dot3, mul_comm]

lemma ft_congr_ae {f g : Vec3 → ℝ} (h : f =ᵐ[volume] g) (y : Vec3) :
    fourierTransform3D f y = fourierTransform3D g y := by
  refine integral_congr_ae ?_
  filter_upwards [h] with k hk
  rw [hk]

lemma ft_neg_arg (f : Vec3 → ℝ) (y : Vec3) :
    fourierTransform3D f (-y) = starRingEnd ℂ (fourierTransform3D f y) := by
  rw [fourierTransform3D, fourierTransform3D, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [map_mul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal, dot3_neg_left]
  push_cast
  ring_nf

lemma ft_comp_neg (f : Vec3 → ℝ) (y : Vec3) :
    fourierTransform3D (fun k => f (-k)) y = fourierTransform3D f (-y) := by
  have h := integral_neg_eq_self
    (fun x : Vec3 => Complex.exp (-(Complex.I * (dot3 (-y) x : ℂ))) * (f x : ℂ)) volume
  rw [fourierTransform3D, fourierTransform3D, ← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [dot3_neg_left, dot3_neg_right_fr, neg_neg]

lemma ft_even {f : Vec3 → ℝ} (h : ∀ᵐ k : Vec3, f (-k) = f k) (y : Vec3) :
    fourierTransform3D f (-y) = fourierTransform3D f y := by
  rw [← ft_comp_neg]
  exact ft_congr_ae h y

lemma ft_odd {f : Vec3 → ℝ} (h : ∀ᵐ k : Vec3, f (-k) = -f k) (y : Vec3) :
    fourierTransform3D f (-y) = -fourierTransform3D f y := by
  rw [← ft_comp_neg, ft_congr_ae h, fourierTransform3D, fourierTransform3D, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  push_cast
  ring

lemma ft_even_im {f : Vec3 → ℝ} (h : ∀ᵐ k : Vec3, f (-k) = f k) (y : Vec3) :
    (fourierTransform3D f y).im = 0 :=
  Complex.conj_eq_iff_im.mp ((ft_neg_arg f y).symm.trans (ft_even h y))

lemma ft_odd_re {f : Vec3 → ℝ} (h : ∀ᵐ k : Vec3, f (-k) = -f k) (y : Vec3) :
    (fourierTransform3D f y).re = 0 := by
  have h1 := congrArg Complex.re ((ft_neg_arg f y).symm.trans (ft_odd h y))
  rw [Complex.conj_re, Complex.neg_re] at h1
  linarith

/-! ### The two parts of the transform of a real function -/

lemma hatFn_memLp {s : ℕ} (f : Hs s) : MemLp (hatFn f) 2 (volume : Measure Vec3) := by
  refine (symbol_memLp f).of_le (hatFn_measurable f).aestronglyMeasurable (ae_of_all _ fun k => ?_)
  rw [hatFn, norm_mul, Complex.norm_of_nonneg (wt_pos s k).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (wt_le_one s k)

lemma expInt_split {h : Vec3 → ℂ} (hh : Integrable h) (x : Vec3) :
    expInt h x = fourierTransform3D (fun k => (h k).re) (-x) +
      Complex.I * fourierTransform3D (fun k => (h k).im) (-x) := by
  have h1 : Integrable fun k : Vec3 =>
      Complex.exp (-(Complex.I * (dot3 (-x) k : ℂ))) * (((h k).re : ℝ) : ℂ) :=
    BulkField.FeatureAux.fourierIntegrand_integrable hh.re (-x)
  have h2 : Integrable fun k : Vec3 =>
      Complex.exp (-(Complex.I * (dot3 (-x) k : ℂ))) * (((h k).im : ℝ) : ℂ) :=
    BulkField.FeatureAux.fourierIntegrand_integrable hh.im (-x)
  rw [expInt, fourierTransform3D, fourierTransform3D, ← integral_const_mul,
    ← integral_add h1 (h2.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  have h3 : -(Complex.I * ((dot3 (-x) k : ℝ) : ℂ)) = Complex.I * ((dot3 k x : ℝ) : ℂ) := by
    rw [dot3_neg_left, dot3_comm_fr x k]
    push_cast
    ring
  rw [h3]
  conv_lhs => rw [← Complex.re_add_im (h k)]
  change _ = _ * (((h k).re : ℝ) : ℂ) + Complex.I * (_ * (((h k).im : ℝ) : ℂ))
  ring

section Parts

variable {s : ℕ} (f : Hs s)

/-- The even part of the value, without the constant. -/
noncomputable def evenPart (x : Vec3) : ℝ := (fourierTransform3D (fun k => (hatFn f k).re) (-x)).re

/-- The odd part of the value, without the constant. -/
noncomputable def oddPart (x : Vec3) : ℝ := -(fourierTransform3D (fun k => (hatFn f k).im) (-x)).im

lemma hatFn_re_even : ∀ᵐ k : Vec3, (hatFn f (-k)).re = (hatFn f k).re := by
  filter_upwards [hatFn_neg f] with k hk
  rw [hk, Complex.conj_re]

lemma hatFn_im_odd : ∀ᵐ k : Vec3, (hatFn f (-k)).im = -(hatFn f k).im := by
  filter_upwards [hatFn_neg f] with k hk
  rw [hk, Complex.conj_im]

lemma eval_eq_parts (hs : 2 ≤ s) (x : Vec3) : f.eval x = cF * (evenPart f x + oddPart f x) := by
  rw [eval_eq, expInt_split (hatFn_integrable hs f), Complex.add_re, Complex.I_mul_re]
  rfl

lemma evenPart_neg (x : Vec3) : evenPart f (-x) = evenPart f x := by
  rw [evenPart, evenPart, ft_even (hatFn_re_even f)]

lemma oddPart_neg (x : Vec3) : oddPart f (-x) = -oddPart f x := by
  rw [oddPart, oddPart, ft_odd (hatFn_im_odd f), Complex.neg_im]

lemma evenPart_sq (x : Vec3) :
    evenPart f x ^ 2 = ‖fourierTransform3D (fun k => (hatFn f k).re) (-x)‖ ^ 2 := by
  rw [evenPart, Complex.sq_norm, Complex.normSq_apply, ft_even_im (hatFn_re_even f)]
  ring

lemma oddPart_sq (x : Vec3) :
    oddPart f x ^ 2 = ‖fourierTransform3D (fun k => (hatFn f k).im) (-x)‖ ^ 2 := by
  rw [oddPart, Complex.sq_norm, Complex.normSq_apply, ft_odd_re (hatFn_im_odd f)]
  ring

lemma ft_neg_continuous {g : Vec3 → ℝ} (hg : Integrable g) :
    Continuous fun x : Vec3 => fourierTransform3D g (-x) :=
  (BulkField.FeatureAux.ft_continuous hg).comp continuous_neg

/-- The Plancherel identity at the reflected point. -/
lemma plancherel_neg {g : Vec3 → ℝ} (hg : Integrable g) (hg2 : MemLp g 2) :
    Integrable (fun x : Vec3 => ‖fourierTransform3D g (-x)‖ ^ 2) ∧
      cF ^ 2 * ∫ x : Vec3, ‖fourierTransform3D g (-x)‖ ^ 2 = ∫ k : Vec3, g k ^ 2 := by
  have h1 := BulkField.FeatureAux.ft_sq_integrable hg hg2
  have h2 := BulkField.FeatureAux.ft_plancherel hg hg2
  refine ⟨h1.comp_neg, ?_⟩
  rw [integral_neg_eq_self (fun x : Vec3 => ‖fourierTransform3D g x‖ ^ 2) volume, ← h2]
  congr 1
  rw [cF, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma evenPart_memLp (hs : 2 ≤ s) : MemLp (evenPart f) 2 (volume : Measure Vec3) := by
  have hc : Continuous (evenPart f) :=
    Complex.continuous_re.comp (ft_neg_continuous (hatFn_integrable hs f).re)
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
  simp only [evenPart_sq]
  exact (plancherel_neg (hatFn_integrable hs f).re (hatFn_memLp f).re).1

lemma oddPart_memLp (hs : 2 ≤ s) : MemLp (oddPart f) 2 (volume : Measure Vec3) := by
  have hc : Continuous (oddPart f) :=
    (Complex.continuous_im.comp (ft_neg_continuous (hatFn_integrable hs f).im)).neg
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr ?_
  simp only [oddPart_sq]
  exact (plancherel_neg (hatFn_integrable hs f).im (hatFn_memLp f).im).1

lemma integral_even_mul_odd : ∫ x : Vec3, evenPart f x * oddPart f x = 0 := by
  have h := integral_neg_eq_self (fun x : Vec3 => evenPart f x * oddPart f x) volume
  simp only [evenPart_neg, oddPart_neg, mul_neg, integral_neg] at h
  linarith

/-- The values of an element of `H^s` are square integrable. -/
lemma eval_memLp (hs : 2 ≤ s) : MemLp f.eval 2 (volume : Measure Vec3) := by
  have h : f.eval = fun x => cF * (evenPart f x + oddPart f x) := funext (eval_eq_parts f hs)
  rw [h]
  exact ((evenPart_memLp f hs).add (oddPart_memLp f hs)).const_mul cF

/-- The Plancherel identity for the values. -/
lemma integral_eval_sq (hs : 2 ≤ s) : ∫ x : Vec3, f.eval x ^ 2 = ∫ k : Vec3, ‖hatFn f k‖ ^ 2 := by
  have hU := evenPart_memLp f hs
  have hV := oddPart_memLp f hs
  have hUV : Integrable fun x : Vec3 => evenPart f x * oddPart f x := hU.integrable_mul hV
  have h1 := (plancherel_neg (hatFn_integrable hs f).re (hatFn_memLp f).re).2
  have h2 := (plancherel_neg (hatFn_integrable hs f).im (hatFn_memLp f).im).2
  have e1 : ∫ x : Vec3, evenPart f x ^ 2 =
      ∫ x : Vec3, ‖fourierTransform3D (fun k => (hatFn f k).re) (-x)‖ ^ 2 := by simp only [evenPart_sq]
  have e2 : ∫ x : Vec3, oddPart f x ^ 2 =
      ∫ x : Vec3, ‖fourierTransform3D (fun k => (hatFn f k).im) (-x)‖ ^ 2 := by simp only [oddPart_sq]
  have h3 : ∀ x : Vec3, f.eval x ^ 2 = cF ^ 2 * evenPart f x ^ 2 + cF ^ 2 * oddPart f x ^ 2 +
      2 * cF ^ 2 * (evenPart f x * oddPart f x) := fun x => by rw [eval_eq_parts f hs]; ring
  have h4 : ∀ k : Vec3, ‖hatFn f k‖ ^ 2 = (hatFn f k).re ^ 2 + (hatFn f k).im ^ 2 := fun k => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have i1 : Integrable fun k : Vec3 => (hatFn f k).re ^ 2 := (hatFn_memLp f).re.integrable_sq
  have i2 : Integrable fun k : Vec3 => (hatFn f k).im ^ 2 := (hatFn_memLp f).im.integrable_sq
  simp only [h3, h4]
  rw [integral_add_three (hU.integrable_sq.const_mul _) (hV.integrable_sq.const_mul _) (hUV.const_mul _),
    integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_even_mul_odd, e1, e2]
  have h1' : cF ^ 2 * ∫ x : Vec3, ‖fourierTransform3D (fun k => (hatFn f k).re) (-x)‖ ^ 2 =
      ∫ k : Vec3, (hatFn f k).re ^ 2 := h1
  have h2' : cF ^ 2 * ∫ x : Vec3, ‖fourierTransform3D (fun k => (hatFn f k).im) (-x)‖ ^ 2 =
      ∫ k : Vec3, (hatFn f k).im ^ 2 := h2
  rw [h1', h2', mul_zero, add_zero]

end Parts

/-! ### Polarization -/

lemma integrable_eval_mul {s : ℕ} (hs : 2 ≤ s) (f g : Hs s) :
    Integrable fun x : Vec3 => f.eval x * g.eval x := (eval_memLp f hs).integrable_mul (eval_memLp g hs)

lemma integrable_hatFn_mul_conj {s : ℕ} (f g : Hs s) :
    Integrable fun k : Vec3 => hatFn f k * starRingEnd ℂ (hatFn g k) :=
  (hatFn_memLp f).integrable_mul (hatFn_memLp g).star

/-- The Parseval identity for the values of two elements of `H^s`. -/
theorem integral_eval_mul {s : ℕ} (hs : 2 ≤ s) (f g : Hs s) :
    ∫ x : Vec3, f.eval x * g.eval x = ∫ k : Vec3, (hatFn f k * starRingEnd ℂ (hatFn g k)).re := by
  have hf := (eval_memLp f hs).integrable_sq
  have hg := (eval_memLp g hs).integrable_sq
  have hfg := integrable_eval_mul hs f g
  have hf' : Integrable fun k : Vec3 => ‖hatFn f k‖ ^ 2 := (hatFn_memLp f).integrable_norm_pow (by norm_num)
  have hg' : Integrable fun k : Vec3 => ‖hatFn g k‖ ^ 2 := (hatFn_memLp g).integrable_norm_pow (by norm_num)
  have hfg' : Integrable fun k : Vec3 => (hatFn f k * starRingEnd ℂ (hatFn g k)).re :=
    (integrable_hatFn_mul_conj f g).re
  have h := integral_eval_sq (f + g) hs
  have e1 : ∀ x, (f + g).eval x ^ 2 = f.eval x ^ 2 + g.eval x ^ 2 + 2 * (f.eval x * g.eval x) := fun x => by
    rw [eval_add hs]; ring
  have e2 : (fun k : Vec3 => ‖hatFn (f + g) k‖ ^ 2) =ᵐ[volume] fun k =>
      ‖hatFn f k‖ ^ 2 + ‖hatFn g k‖ ^ 2 + 2 * (hatFn f k * starRingEnd ℂ (hatFn g k)).re := by
    filter_upwards [hatFn_add f g] with k hk
    rw [hk, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  simp only [e1] at h
  rw [integral_congr_ae e2, integral_add_three hf hg (hfg.const_mul 2),
    integral_add_three hf' hg' (hfg'.const_mul 2), integral_const_mul,
    integral_const_mul, integral_eval_sq f hs, integral_eval_sq g hs] at h
  linarith

end HardSphereFluctuations.Proofs.Fluctuation.FluidRestAux
