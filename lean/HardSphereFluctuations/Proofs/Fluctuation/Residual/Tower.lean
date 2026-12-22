-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.FluidFields
public import HardSphereFluctuations.Proofs.Fluctuation.Setting
import HardSphereFluctuations.Proofs.EquilibriumFluidField

@[expose] public section

/-!
# Functions with representatives in `H^n(ℝ³)` for every `n`

A tower is the compatible family of the representatives `R n ∈ H^n` of one function. It gives the orders `0` and `1`
a meaning, where the values of a single element of `H^n` are not defined pointwise. A function with a tower is `C¹`, and
`‖f‖_{H¹} ≤ 3 ‖R 1‖` for its classical derivatives.
-/

namespace HardSphereFluctuations.Proofs.Fluctuation.ResidualAux

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Proofs.Background HardSphereFluctuations.Proofs.Background.SobolevAlgebraAux

/-! ### The `L²` norm of a Fourier integral -/

lemma cF_sq : cF ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
  rw [cF, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma expInt_eq_transforms {h : Vec3 → ℂ} (hi : Integrable h) (x : Vec3) :
    expInt h x = starRingEnd ℂ (fourierTransform3D (fun k => (h k).re) x) +
      Complex.I * starRingEnd ℂ (fourierTransform3D (fun k => (h k).im) x) := by
  have e : ∀ a : Vec3 → ℝ, starRingEnd ℂ (fourierTransform3D a x) = expInt (fun k => (a k : ℂ)) x := fun a => by
    rw [fourierTransform3D, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
    have h1 : dot3 x k = dot3 k x := by simp only [dot3, mul_comm]
    rw [h1]
    ring_nf
  have ha : Integrable fun k => ((h k).re : ℂ) := hi.re.ofReal
  have hb : Integrable fun k => Complex.I * ((h k).im : ℂ) := hi.im.ofReal.const_mul _
  rw [e, e, ← expInt_const_mul, ← expInt_add ha hb]
  congr 1
  funext k
  rw [mul_comm]
  exact (Complex.re_add_im (h k)).symm

lemma sq_expInt_le {h : Vec3 → ℂ} (hi : Integrable h) (x : Vec3) :
    (cF * (expInt h x).re) ^ 2 ≤ 2 * (cF ^ 2 * ‖fourierTransform3D (fun k => (h k).re) x‖ ^ 2 +
      cF ^ 2 * ‖fourierTransform3D (fun k => (h k).im) x‖ ^ 2) := by
  set a := ‖fourierTransform3D (fun k => (h k).re) x‖
  set b := ‖fourierTransform3D (fun k => (h k).im) x‖
  have h1 : |(expInt h x).re| ≤ a + b := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [expInt_eq_transforms hi]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj, RCLike.norm_conj]
  have h2 : (expInt h x).re ^ 2 ≤ (a + b) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  calc (cF * (expInt h x).re) ^ 2 = cF ^ 2 * (expInt h x).re ^ 2 := by ring
    _ ≤ cF ^ 2 * (2 * (a ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg _)
    _ = _ := by ring

/-- The values `(2π)^{-3/2} Re ∫ e^{i k·x} h(k) dk` are bounded in `L²(dx)` by `h` in `L²(dk)`. -/
lemma integral_sq_expInt_le {h : Vec3 → ℂ} (hi : Integrable h) (h2 : MemLp h 2 (volume : Measure Vec3)) :
    Integrable (fun x : Vec3 => (cF * (expInt h x).re) ^ 2) ∧
      ∫ x : Vec3, (cF * (expInt h x).re) ^ 2 ≤ 2 * ∫ k : Vec3, ‖h k‖ ^ 2 := by
  have i1 : Integrable fun k => (h k).re := hi.re
  have i2 : Integrable fun k => (h k).im := hi.im
  have m1 : MemLp (fun k => (h k).re) 2 (volume : Measure Vec3) := h2.re
  have m2 : MemLp (fun k => (h k).im) 2 (volume : Measure Vec3) := h2.im
  obtain ⟨-, ia, ea⟩ := EqFluidField.fourierTransform3D_plancherel_L1_L2 i1 m1
  obtain ⟨-, ib, eb⟩ := EqFluidField.fourierTransform3D_plancherel_L1_L2 i2 m2
  have hd : Integrable (fun x : Vec3 => 2 * (cF ^ 2 * ‖fourierTransform3D (fun k => (h k).re) x‖ ^ 2 +
      cF ^ 2 * ‖fourierTransform3D (fun k => (h k).im) x‖ ^ 2)) :=
    ((ia.const_mul _).add (ib.const_mul _)).const_mul 2
  have hc : Continuous fun x : Vec3 => (cF * (expInt h x).re) ^ 2 :=
    (continuous_const.mul (Complex.continuous_re.comp (continuous_expInt hi))).pow 2
  have hI : Integrable (fun x : Vec3 => (cF * (expInt h x).re) ^ 2) := by
    refine hd.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_expInt_le hi x
  refine ⟨hI, (integral_mono hI hd fun x => sq_expInt_le hi x).trans (le_of_eq ?_)⟩
  have e1 : ∫ k : Vec3, ‖h k‖ ^ 2 = (∫ k : Vec3, (h k).re ^ 2) + ∫ k : Vec3, (h k).im ^ 2 := by
    rw [← integral_add m1.integrable_sq m2.integrable_sq]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change ‖h k‖ ^ 2 = (h k).re ^ 2 + (h k).im ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [integral_const_mul, integral_add (ia.const_mul _) (ib.const_mul _), integral_const_mul, integral_const_mul,
    cF_sq, e1]
  exact congrArg _ (congrArg₂ _ ea eb)

/-! ### Towers -/

/-- The representatives `R n ∈ H^n` of one function `f` at all orders. -/
structure IsTower (R : ∀ n, Hs n) (f : Vec3 → ℝ) : Prop where
  incl : ∀ n, inclL n (R (n + 1)) = R n
  eval : ∀ n x, (R n).eval x = f x

lemma norm_inclL_le {n : ℕ} (r : Hs (n + 1)) : ‖inclL n r‖ ≤ ‖r‖ := by
  have h := inclM_isMultiplier.norm_apply_le (t := n) r
  rwa [one_mul] at h

lemma norm_derivL_le {n : ℕ} (j : Fin 3) (r : Hs (n + 1)) : ‖derivL n j r‖ ≤ ‖r‖ := by
  have h := (derivM_isMultiplier j).norm_apply_le (t := n) r
  rwa [one_mul] at h

lemma inclL_derivL {n : ℕ} (j : Fin 3) (r : Hs (n + 1 + 1)) :
    inclL n (derivL (n + 1) j r) = derivL n j (inclL (n + 1) r) := by
  refine symbol_ext ?_
  filter_upwards [symbol_inclL (derivL (n + 1) j r), symbol_derivL j r, symbol_derivL j (inclL (n + 1) r),
    symbol_inclL r] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

section Tower

variable {R S : ∀ n, Hs n} {f g : Vec3 → ℝ}

lemma eval_eq_zero_order (h : ∀ n, inclL n (R (n + 1)) = R n) (n : ℕ) (x : Vec3) :
    (R n).eval x = (R 0).eval x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih, ← h n, eval_inclL]

/-- It suffices to know the values at one order. -/
lemma IsTower.of_incl (h : ∀ n, inclL n (R (n + 1)) = R n) (m : ℕ) (he : ∀ x, (R m).eval x = f x) :
    IsTower R f :=
  ⟨h, fun n x => by rw [eval_eq_zero_order h n, ← eval_eq_zero_order h m, he]⟩

lemma IsTower.unique (hR : IsTower R f) (hS : IsTower S f) (n : ℕ) : R n = S n := by
  have h : R (n + 1 + 1) = S (n + 1 + 1) :=
    eval_inj (by omega) fun x => by rw [hR.eval, hS.eval]
  rw [← hR.incl n, ← hR.incl (n + 1), h, hS.incl, hS.incl]

lemma IsTower.norm_mono (hR : IsTower R f) : Monotone fun n => ‖R n‖ :=
  monotone_nat_of_le_succ fun n => by rw [← hR.incl n]; exact norm_inclL_le _

lemma IsTower.norm_le_of_sobolevSize (hR : IsTower R f) {n : ℕ} (hn : 2 ≤ n) {C : ℝ}
    (h : SobolevSize n f C) : ‖R n‖ ≤ C := by
  obtain ⟨r, hr, hC⟩ := h
  rwa [eval_inj hn fun x => (hR.eval n x).trans (hr x).symm]

lemma IsTower.congr (hR : IsTower R f) (h : ∀ x, f x = g x) : IsTower R g :=
  ⟨hR.incl, fun n x => (hR.eval n x).trans (h x)⟩

lemma IsTower.add (hR : IsTower R f) (hS : IsTower S g) :
    IsTower (fun n => R n + S n) (fun x => f x + g x) :=
  .of_incl (fun n => by rw [map_add, hR.incl, hS.incl]) 2 fun x => by
    rw [eval_add le_rfl, hR.eval, hS.eval]

lemma IsTower.const_mul (hR : IsTower R f) (c : ℝ) : IsTower (fun n => c • R n) (fun x => c * f x) :=
  .of_incl (fun n => by rw [map_smul, hR.incl]) 2 fun x => by rw [eval_smul, hR.eval]

lemma IsTower.sub (hR : IsTower R f) (hS : IsTower S g) :
    IsTower (fun n => R n - S n) (fun x => f x - g x) := by
  have h := (hR.add (hS.const_mul (-1))).congr (g := fun x => f x - g x) fun x => by ring
  have e : (fun n => R n + (-1 : ℝ) • S n) = fun n => R n - S n :=
    funext fun n => by rw [neg_one_smul, sub_eq_add_neg]
  rwa [e] at h

lemma IsTower.hasFDerivAt (hR : IsTower R f) (x : Vec3) :
    HasFDerivAt f (FluidFieldsAux.gradForm fun i => (derivL 2 i (R 3)).eval x) x := by
  have h := hasFDerivAt_eval (n := 2) le_rfl (R 3) x
  rwa [show (R 3).eval = f from funext (hR.eval 3)] at h

lemma IsTower.grad (hR : IsTower R f) (j : Fin 3) :
    IsTower (fun n => derivL n j (R (n + 1))) (fun x => gradScalar3D f x j) :=
  .of_incl (fun n => by rw [inclL_derivL, hR.incl]) 2 fun x =>
    (FluidFieldsAux.gradScalar3D_eq (hR.hasFDerivAt x) j).symm

/-- The representatives of a product. -/
noncomputable def mulT (R S : ∀ n, Hs n) (n : ℕ) : Hs n :=
  inclL n (inclL (n + 1) (prodL (by omega : 2 ≤ n + 1 + 1) (R (n + 1 + 1)) (S (n + 1 + 1))))

lemma IsTower.mulT_eq (hR : IsTower R f) (hS : IsTower S g) {n : ℕ} (hn : 2 ≤ n) :
    mulT R S n = prodL hn (R n) (S n) :=
  eval_inj hn fun x => by
    rw [mulT, eval_inclL, eval_inclL, eval_prodL, eval_prodL, hR.eval, hS.eval, hR.eval, hS.eval]

lemma IsTower.mul (hR : IsTower R f) (hS : IsTower S g) : IsTower (mulT R S) (fun x => f x * g x) := by
  refine .of_incl (fun n => ?_) 2 fun x => by rw [hR.mulT_eq hS le_rfl, eval_prodL, hR.eval, hS.eval]
  have h : inclL (n + 1 + 1) (prodL (by omega : 2 ≤ n + 1 + 1 + 1) (R (n + 1 + 1 + 1)) (S (n + 1 + 1 + 1))) =
      prodL (by omega : 2 ≤ n + 1 + 1) (R (n + 1 + 1)) (S (n + 1 + 1)) :=
    eval_inj (by omega) fun x => by
      rw [eval_inclL, eval_prodL, eval_prodL, hR.eval, hS.eval, hR.eval, hS.eval]
  rw [mulT, mulT, h]

lemma IsTower.norm_mulT_le (hR : IsTower R f) (hS : IsTower S g) {n : ℕ} (hn : 2 ≤ n) :
    ‖mulT R S n‖ ≤ cM n * ‖R n‖ * ‖S n‖ := by
  rw [hR.mulT_eq hS hn]
  exact norm_prodEl_le hn _ _

end Tower

/-! ### Coefficients in `H¹` with classical derivatives -/

/-- `c` is `C¹`, bounded with its gradient, and `‖c‖² + ‖∇c‖² ≤ C²` in `L²(dx)`. -/
structure IsCoef (C : ℝ) (c : Vec3 → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 c
  bdd : ∃ K : ℝ, ∀ x, |c x| ≤ K ∧ ∀ j : Fin 3, |gradScalar3D c x j| ≤ K
  sq : Integrable fun x : Vec3 => c x ^ 2
  sq_grad : ∀ j : Fin 3, Integrable fun x : Vec3 => gradScalar3D c x j ^ 2
  bound : (∫ x : Vec3, c x ^ 2) + ∑ j : Fin 3, ∫ x : Vec3, gradScalar3D c x j ^ 2 ≤ C ^ 2

section Coef

variable {R : ∀ n, Hs n} {f : Vec3 → ℝ}

lemma IsTower.abs_le (hR : IsTower R f) (x : Vec3) : |f x| ≤ cF * wtNorm 2 * ‖R 2‖ := by
  rw [← hR.eval 2]; exact abs_eval_le le_rfl _ x

lemma IsTower.continuous (hR : IsTower R f) : Continuous f := by
  rw [← show (R 2).eval = f from funext (hR.eval 2)]
  exact continuous_eval_point le_rfl _

lemma IsTower.contDiff (hR : IsTower R f) : ContDiff ℝ 1 f := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (hR.hasFDerivAt x).differentiableAt, ?_⟩
  rw [show fderiv ℝ f = fun x => FluidFieldsAux.gradForm fun i => (derivL 2 i (R 3)).eval x from
    funext fun x => (hR.hasFDerivAt x).fderiv]
  unfold FluidFieldsAux.gradForm
  exact continuous_finsetSum _ fun i _ => (continuous_eval_point le_rfl _).smul continuous_const

lemma IsTower.sq_le (hR : IsTower R f) :
    Integrable (fun x : Vec3 => f x ^ 2) ∧ ∫ x : Vec3, f x ^ 2 ≤ 2 * ‖R 0‖ ^ 2 := by
  have e : f = fun x => cF * (expInt (hatFn (R 2)) x).re :=
    funext fun x => by rw [← eval_eq, hR.eval]
  have h1 : hatFn (R 2) =ᵐ[volume] (R 0).symbol := by
    have a1 : hatFn (R 1) =ᵐ[volume] hatFn (R 2) := by rw [← hR.incl 1]; exact hatFn_inclL _
    have a0 : hatFn (R 0) =ᵐ[volume] hatFn (R 1) := by rw [← hR.incl 0]; exact hatFn_inclL _
    filter_upwards [a1, a0] with k h1 h0
    rw [← h1, ← h0, hatFn, wt]
    simp
  have hm : MemLp (hatFn (R 2)) 2 (volume : Measure Vec3) := (memLp_congr_ae h1).mpr (symbol_memLp _)
  obtain ⟨hI, hle⟩ := integral_sq_expInt_le (hatFn_integrable le_rfl (R 2)) hm
  rw [e]
  refine ⟨hI, hle.trans (le_of_eq ?_)⟩
  rw [norm_sq_eq]
  exact congrArg _ (integral_congr_ae (h1.mono fun k hk => congrArg (fun z : ℂ => ‖z‖ ^ 2) hk))

lemma IsTower.isCoef (hR : IsTower R f) : IsCoef (3 * ‖R 1‖) f where
  contDiff := hR.contDiff
  bdd := by
    refine ⟨cF * wtNorm 2 * ‖R 3‖, fun x => ⟨(hR.abs_le x).trans ?_, fun j => ((hR.grad j).abs_le x).trans ?_⟩⟩
    · exact mul_le_mul_of_nonneg_left (hR.norm_mono (by norm_num)) (cF_mul_wtNorm_nonneg 2)
    · exact mul_le_mul_of_nonneg_left (norm_derivL_le j _) (cF_mul_wtNorm_nonneg 2)
  sq := hR.sq_le.1
  sq_grad j := (hR.grad j).sq_le.1
  bound := by
    have h0 : ‖R 0‖ ^ 2 ≤ ‖R 1‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR.norm_mono zero_le_one) 2
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ∫ x : Vec3, gradScalar3D f x j ^ 2 ≤ 2 * ‖R 1‖ ^ 2 :=
      fun j _ => (hR.grad j).sq_le.2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_derivL_le j _) 2) zero_le_two)
    have h1 := Finset.sum_le_sum hj
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := hR.sq_le.2
    push_cast at h1
    nlinarith [sq_nonneg ‖R 1‖]

lemma IsCoef.mono {C C' : ℝ} {c : Vec3 → ℝ} (h : IsCoef C c) (h0 : 0 ≤ C) (hC : C ≤ C') : IsCoef C' c :=
  ⟨h.contDiff, h.bdd, h.sq, h.sq_grad, h.bound.trans (pow_le_pow_left₀ h0 hC 2)⟩

end Coef

end HardSphereFluctuations.Proofs.Fluctuation.ResidualAux
