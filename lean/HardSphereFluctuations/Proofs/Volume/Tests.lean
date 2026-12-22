-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.Setting
import HardSphereFluctuations.Proofs.Background.SobolevAlgebra
import HardSphereFluctuations.Proofs.EquilibriumFluidField
import HardSphereFluctuations.Proofs.Kinetic.Observable
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

@[expose] public section

/-!
# The tests of Proposition 5.1

Functions in every `H^n(ℝ³)` are smooth, vanish at infinity together with their derivatives, and are square
integrable. So the tests `a(x) + b(x) · v + d(x) |v|²` satisfy (2.2), also after a dilation in `x`, and they grow more
slowly than every Gaussian.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators ContDiff
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Proofs.Background
open HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

/-! ### Functions in every Sobolev space -/

/-- It is enough to have the property for large `n`. -/
lemma isSobolevSmooth_of_large {w : Vec3 → ℝ} (h : ∀ n : ℕ, 2 ≤ n → ∃ U : Hs n, ∀ x : Vec3, U.eval x = w x) :
    IsSobolevSmooth w := by
  have hdown : ∀ n : ℕ, (∃ U : Hs (n + 1), ∀ x : Vec3, U.eval x = w x) → ∃ U : Hs n, ∀ x : Vec3, U.eval x = w x :=
    fun n ⟨U, hU⟩ => ⟨SobolevAlgebraAux.inclL n U, fun x => (SobolevAlgebraAux.eval_inclL U x).trans (hU x)⟩
  intro n
  match n with
  | 0 => exact hdown 0 (hdown 1 (h 2 le_rfl))
  | 1 => exact hdown 1 (h 2 le_rfl)
  | n + 2 => exact h (n + 2) (by omega)

/-- The derivative of a function in every Sobolev space. -/
lemma IsSobolevSmooth.hasFDerivAt {w : Vec3 → ℝ} (hw : IsSobolevSmooth w) :
    ∃ dw : Fin 3 → Vec3 → ℝ, (∀ i, IsSobolevSmooth (dw i)) ∧
      ∀ x, HasFDerivAt w (∑ i : Fin 3, dw i x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x := by
  have key : ∀ n : ℕ, 2 ≤ n → ∃ dU : Fin 3 → Hs n, ∀ x,
      HasFDerivAt w (∑ i : Fin 3, (dU i).eval x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x := by
    intro n hn
    obtain ⟨U, hU⟩ := hw (n + 1)
    obtain ⟨-, dx, -, hdx, -⟩ := exists_derivCLM hn
    refine ⟨fun i => dx i U, fun x => ?_⟩
    have h := hdx U x
    rwa [show U.eval = w from funext hU] at h
  obtain ⟨dU, hdU⟩ := key 2 le_rfl
  refine ⟨fun i => (dU i).eval, fun i => isSobolevSmooth_of_large fun n hn => ?_, hdU⟩
  obtain ⟨dV, hdV⟩ := key n hn
  refine ⟨dV i, fun x => ?_⟩
  have h := congrArg (fun L : Vec3 →L[ℝ] ℝ => L (Pi.single i 1)) ((hdV x).unique (hdU x))
  simpa [Pi.single_apply] using h

lemma IsSobolevSmooth.gradScalar_eq {w : Vec3 → ℝ} {dw : Fin 3 → Vec3 → ℝ}
    (h : ∀ x, HasFDerivAt w (∑ i : Fin 3, dw i x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x) (x : Vec3)
    (i : Fin 3) : gradScalar3D w x i = dw i x := by
  unfold gradScalar3D
  rw [(h x).fderiv]
  simp [Pi.single_apply]

theorem IsSobolevSmooth.gradient {w : Vec3 → ℝ} (hw : IsSobolevSmooth w) (i : Fin 3) :
    IsSobolevSmooth fun x => gradScalar3D w x i := by
  obtain ⟨dw, hdw, h⟩ := IsSobolevSmooth.hasFDerivAt hw
  have e : (fun x => gradScalar3D w x i) = dw i := funext fun x => IsSobolevSmooth.gradScalar_eq h x i
  rw [e]
  exact hdw i

theorem IsSobolevSmooth.contDiff {w : Vec3 → ℝ} (hw : IsSobolevSmooth w) : ContDiff ℝ ∞ w := by
  refine contDiff_infty.mpr fun n => ?_
  induction n generalizing w with
  | zero =>
      obtain ⟨dw, -, h⟩ := IsSobolevSmooth.hasFDerivAt hw
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt)
  | succ n ih =>
      obtain ⟨dw, hdw, h⟩ := IsSobolevSmooth.hasFDerivAt hw
      have hf : fderiv ℝ w = fun x => ∑ i : Fin 3, dw i x • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ) :=
        funext fun x => (h x).fderiv
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (h x).differentiableAt, fun hω => absurd hω (by simp), ?_⟩
      rw [hf]
      exact ContDiff.sum fun i _ => (ih (hdw i)).smul contDiff_const

theorem IsSobolevSmooth.tendsto_zero {w : Vec3 → ℝ} (hw : IsSobolevSmooth w) :
    Tendsto w (cocompact Vec3) (𝓝 0) := by
  obtain ⟨U, hU⟩ := hw 3
  rw [← show U.eval = w from funext hU]
  exact Kinetic.hs_eval_vanishes U

theorem IsSobolevSmooth.bounded {w : Vec3 → ℝ} (hw : IsSobolevSmooth w) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |w x| ≤ C := by
  obtain ⟨U, hU⟩ := hw 2
  refine ⟨SobolevAlgebraAux.cF * SobolevAlgebraAux.wtNorm 2 * ‖U‖, mul_nonneg
    (SobolevAlgebraAux.cF_mul_wtNorm_nonneg 2) (norm_nonneg _), fun x => ?_⟩
  rw [← hU x]
  exact SobolevAlgebraAux.abs_eval_le le_rfl U x

/-- The inversion integral is a combination of two Fourier transforms of real functions. -/
private lemma expInt_eq_fourier {f : Vec3 → ℂ} (hf : Integrable f) (x : Vec3) : SobolevAlgebraAux.expInt f x =
    fourierTransform3D (fun k => (f k).re) (-x) + Complex.I * fourierTransform3D (fun k => (f k).im) (-x) := by
  have hre : Integrable fun k => ((f k).re : ℂ) := hf.re.ofReal
  have him : Integrable fun k => ((f k).im : ℂ) := hf.im.ofReal
  have hd : ∀ k, dot3 (-x) k = -dot3 k x := fun k => by
    simp only [dot3, Pi.neg_apply, Fin.sum_univ_three]
    ring
  have he : ∀ k, Complex.exp (-(Complex.I * (dot3 (-x) k : ℂ))) = Complex.exp (Complex.I * (dot3 k x : ℂ)) :=
    fun k => by rw [hd]; push_cast; ring_nf
  unfold fourierTransform3D SobolevAlgebraAux.expInt
  simp only [he]
  rw [← integral_const_mul, ← integral_add (SobolevAlgebraAux.integrable_exp_mul hre x)
    ((SobolevAlgebraAux.integrable_exp_mul him x).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  change _ * f k = _ * ((f k).re : ℂ) + Complex.I * (_ * ((f k).im : ℂ))
  conv_lhs => rw [← Complex.re_add_im (f k)]
  ring

/-- Plancherel's theorem: the values of an element of `H^2(ℝ³)` are square integrable. -/
theorem hs_eval_integrable_sq (U : Hs 2) : Integrable fun x => U.eval x ^ 2 := by
  have hf1 := SobolevAlgebraAux.hatFn_integrable le_rfl U
  have hf2 : MemLp (SobolevAlgebraAux.hatFn U) 2 volume := by
    refine (SobolevAlgebraAux.symbol_memLp U).mono (SobolevAlgebraAux.hatFn_measurable U).aestronglyMeasurable
      (ae_of_all _ fun k => ?_)
    rw [SobolevAlgebraAux.hatFn, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (SobolevAlgebraAux.wt_pos 2 k).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (SobolevAlgebraAux.wt_le_one 2 k)
  have h1 := (EqFluidField.fourierTransform3D_plancherel_L1_L2 hf1.re hf2.re).2.1.comp_neg
  have h2 := (EqFluidField.fourierTransform3D_plancherel_L1_L2 hf1.im hf2.im).2.1.comp_neg
  refine ((h1.add h2).const_mul (SobolevAlgebraAux.cF ^ 2 * 2)).mono'
    ((SobolevAlgebraAux.continuous_eval_point le_rfl U).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), SobolevAlgebraAux.eval_eq, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h3 : (SobolevAlgebraAux.expInt (SobolevAlgebraAux.hatFn U) x).re ^ 2 ≤
      ‖SobolevAlgebraAux.expInt (SobolevAlgebraAux.hatFn U) x‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  refine h3.trans ?_
  rw [expInt_eq_fourier hf1]
  have h4 := norm_add_le (fourierTransform3D (fun k => (SobolevAlgebraAux.hatFn U k).re) (-x))
    (Complex.I * fourierTransform3D (fun k => (SobolevAlgebraAux.hatFn U k).im) (-x))
  rw [norm_mul, Complex.norm_I, one_mul] at h4
  refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
  exact add_sq_le

theorem IsSobolevSmooth.integrable_sq {w : Vec3 → ℝ} (hw : IsSobolevSmooth w) :
    Integrable fun x => w x ^ 2 := by
  obtain ⟨U, hU⟩ := hw 2
  simpa only [hU] using hs_eval_integrable_sq U

theorem IsSobolevSmooth.add {w w' : Vec3 → ℝ} (hw : IsSobolevSmooth w) (hw' : IsSobolevSmooth w') :
    IsSobolevSmooth fun x => w x + w' x :=
  isSobolevSmooth_of_large fun n hn => by
    obtain ⟨U, hU⟩ := hw n
    obtain ⟨V, hV⟩ := hw' n
    exact ⟨U + V, fun x => by rw [SobolevAlgebraAux.eval_add hn, hU, hV]⟩

theorem IsSobolevSmooth.const_mul {w : Vec3 → ℝ} (hw : IsSobolevSmooth w) (c : ℝ) :
    IsSobolevSmooth fun x => c * w x := fun n => by
  obtain ⟨U, hU⟩ := hw n
  exact ⟨c • U, fun x => by rw [SobolevAlgebraAux.eval_smul, hU]⟩

/-! ### Finite sums of products -/

/-- A finite sum of slowly growing functions of `v` times functions in every Sobolev space. -/
theorem slowGrowth_sum {ι : Type*} [Fintype ι] {b : ℝ} {q A : ι → Vec3 → ℝ} (hq : ∀ i, Continuous (q i))
    (hqb : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ v, |q i v| ≤ K * Real.exp (b * normSq3 v)) (hA : ∀ i, IsSobolevSmooth (A i)) :
    ∃ C : ℝ, HasSlowGrowth b C fun x v => ∑ i, q i v * A i x := by
  choose K hK0 hK using hqb
  choose B hB0 hB using fun i => IsSobolevSmooth.bounded (hA i)
  have hAc : ∀ i, Continuous (A i) := fun i => (IsSobolevSmooth.contDiff (hA i)).continuous
  set I : ι → ℝ := fun i => ∫ x, A i x ^ 2 with hI
  have hI0 : ∀ i, 0 ≤ I i := fun i => integral_nonneg fun x => sq_nonneg _
  set S₁ : ℝ := ∑ i, K i * B i with hS₁
  set S₂ : ℝ := (Fintype.card ι : ℝ) * ∑ i, K i ^ 2 * I i with hS₂
  have h1 : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => mul_nonneg (hK0 i) (hB0 i)
  have h2 : 0 ≤ S₂ := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (sq_nonneg _) (hI0 i))
  have hcs : ∀ x v, (∑ i, q i v * A i x) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (q i v * A i x) ^ 2 := fun x v => by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => q i v * A i x)
  have hint : ∀ v, Integrable fun x => (Fintype.card ι : ℝ) * ∑ i, (q i v * A i x) ^ 2 := fun v => by
    refine (integrable_finsetSum _ fun i _ => ?_).const_mul _
    simp only [mul_pow]
    exact (IsSobolevSmooth.integrable_sq (hA i)).const_mul _
  have hcont : Continuous (Function.uncurry fun x v : Vec3 => ∑ i, q i v * A i x) :=
    continuous_finsetSum _ fun i _ => ((hq i).comp continuous_snd).mul ((hAc i).comp continuous_fst)
  have hsqi : ∀ v, Integrable fun x => (∑ i, q i v * A i x) ^ 2 := fun v => by
    refine (hint v).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((hcont.comp (continuous_id.prodMk continuous_const)).pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hcs x v
  refine ⟨1 + S₁ + S₂, hcont, fun x v => ?_, hsqi, fun v => ?_⟩
  · calc |∑ i, q i v * A i x| ≤ ∑ i, |q i v * A i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, K i * B i * Real.exp (b * normSq3 v) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          calc |q i v| * |A i x| ≤ K i * Real.exp (b * normSq3 v) * B i :=
                mul_le_mul (hK i v) (hB i x) (abs_nonneg _) (mul_nonneg (hK0 i) (Real.exp_pos _).le)
            _ = _ := by ring
      _ = S₁ * Real.exp (b * normSq3 v) := by rw [← Finset.sum_mul]
      _ ≤ (1 + S₁ + S₂) * Real.exp (b * normSq3 v) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · have hE : 0 ≤ Real.exp (b * normSq3 v) ^ 2 := sq_nonneg _
    calc ∫ x, (∑ i, q i v * A i x) ^ 2 ≤ ∫ x, (Fintype.card ι : ℝ) * ∑ i, (q i v * A i x) ^ 2 :=
          integral_mono (hsqi v) (hint v) fun x => hcs x v
      _ = (Fintype.card ι : ℝ) * ∑ i, q i v ^ 2 * I i := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => by
            simp only [mul_pow]; exact (IsSobolevSmooth.integrable_sq (hA i)).const_mul _]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by simp only [mul_pow]; rw [integral_const_mul]
      _ ≤ (Fintype.card ι : ℝ) * ∑ i, K i ^ 2 * I i * Real.exp (b * normSq3 v) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
          have h3 : q i v ^ 2 ≤ (K i * Real.exp (b * normSq3 v)) ^ 2 := sq_le_sq' (abs_le.mp (hK i v)).1
            (abs_le.mp (hK i v)).2
          calc q i v ^ 2 * I i ≤ (K i * Real.exp (b * normSq3 v)) ^ 2 * I i :=
                mul_le_mul_of_nonneg_right h3 (hI0 i)
            _ = _ := by ring
      _ = S₂ * Real.exp (b * normSq3 v) ^ 2 := by rw [← Finset.sum_mul, ← mul_assoc]
      _ ≤ (1 + S₁ + S₂) ^ 2 * Real.exp (b * normSq3 v) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) hE
      _ = _ := by ring

/-! ### Polynomials in the velocity -/

lemma one_le_one_add_norm3 (v : Vec3) : 1 ≤ 1 + norm3 v := by linarith [nrm_nonneg v]

/-- `(1 + |v|)³` grows more slowly than every Gaussian. -/
lemma exists_cubic_le {b : ℝ} (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : Vec3, (1 + norm3 v) ^ 3 ≤ K * Real.exp (b * normSq3 v) := by
  refine ⟨(1 + (Real.sqrt (b / 3))⁻¹) ^ 3, by positivity, fun v => ?_⟩
  have h := pow_le_pow_left₀ (by linarith [nrm_nonneg v]) (one_add_nrm_le (Δ := b / 3) (by positivity) v) 3
  rw [mul_pow, ← Real.exp_nat_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  push_cast
  ring

lemma abs_coord_le (v : Vec3) (i : Fin 3) : |v i| ≤ norm3 v := by
  refine Real.abs_le_sqrt ?_
  have h := Finset.single_le_sum (f := fun j : Fin 3 => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  simpa [normSq3, dot3, sq] using h

lemma abs_velocityMoment_le (v : Vec3) (j : Fin 5) : |velocityMoment v j| ≤ (1 + norm3 v) ^ 2 := by
  have h0 := nrm_nonneg v
  have hc := abs_coord_le v
  have h1 : ∀ i, |v i| ≤ (1 + norm3 v) ^ 2 := fun i => (hc i).trans (by nlinarith)
  fin_cases j
  · simpa [velocityMoment] using one_le_pow₀ (one_le_one_add_norm3 v) (n := 2)
  · exact h1 0
  · exact h1 1
  · exact h1 2
  · change |normSq3 v| ≤ _
    rw [← nrm_sq, abs_of_nonneg (sq_nonneg _)]
    nlinarith

lemma continuous_velocityMoment (j : Fin 5) : Continuous fun v => velocityMoment v j := by
  have h := continuous_nsq
  fin_cases j <;> simp [velocityMoment] <;> fun_prop

/-! ### The tests -/

variable {h : Vec3 → Vec3 → ℝ}

/-- The difference of a collision vanishes on the tests. -/
theorem IsInvariantTest.pairDiff_eq_zero (hh : IsInvariantTest h) (x v vStar : Vec3) (σ : UnitSphere3) :
    pairDiff (h x) v vStar (WithLp.ofLp σ.1) = 0 := by
  obtain ⟨A, -, hA⟩ := hh
  have hσ : normSq3 (WithLp.ofLp σ.1) = 1 := Lemma62.H3.sphere_normSq σ
  have hE := energy_conserved v vStar (WithLp.ofLp σ.1) hσ
  have hm : ∀ i, postCollisionV v vStar (WithLp.ofLp σ.1) i + postCollisionVStar v vStar (WithLp.ofLp σ.1) i =
      v i + vStar i := fun i => by
    simp only [postCollisionV, postCollisionVStar]
    ring
  unfold pairDiff
  simp only [hA, Fin.sum_univ_five]
  change (1 * A 0 x + _ * A 1 x + _ * A 2 x + _ * A 3 x + normSq3 _ * A 4 x) +
    (1 * A 0 x + _ * A 1 x + _ * A 2 x + _ * A 3 x + normSq3 _ * A 4 x) -
    (1 * A 0 x + v 0 * A 1 x + v 1 * A 2 x + v 2 * A 3 x + normSq3 v * A 4 x) -
    (1 * A 0 x + vStar 0 * A 1 x + vStar 1 * A 2 x + vStar 2 * A 3 x + normSq3 vStar * A 4 x) = 0
  change (1 * A 0 x + postCollisionV v vStar (WithLp.ofLp σ.1) 0 * A 1 x +
      postCollisionV v vStar (WithLp.ofLp σ.1) 1 * A 2 x + postCollisionV v vStar (WithLp.ofLp σ.1) 2 * A 3 x +
      normSq3 (postCollisionV v vStar (WithLp.ofLp σ.1)) * A 4 x) +
    (1 * A 0 x + postCollisionVStar v vStar (WithLp.ofLp σ.1) 0 * A 1 x +
      postCollisionVStar v vStar (WithLp.ofLp σ.1) 1 * A 2 x +
      postCollisionVStar v vStar (WithLp.ofLp σ.1) 2 * A 3 x +
      normSq3 (postCollisionVStar v vStar (WithLp.ofLp σ.1)) * A 4 x) - _ - _ = 0
  linear_combination A 1 x * hm 0 + A 2 x * hm 1 + A 3 x * hm 2 + A 4 x * hE

theorem IsInvariantTest.slowGrowth (hh : IsInvariantTest h) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, HasSlowGrowth b C h := by
  obtain ⟨A, hA, hhA⟩ := hh
  obtain ⟨K, hK0, hK⟩ := exists_cubic_le hb
  have e : h = fun x v => ∑ j, velocityMoment v j * A j x := funext fun x => funext fun v => hhA x v
  rw [e]
  refine slowGrowth_sum continuous_velocityMoment (fun j => ⟨K, hK0, fun v => ?_⟩) hA
  exact (abs_velocityMoment_le v j).trans
    ((pow_le_pow_right₀ (one_le_one_add_norm3 v) (by norm_num : 2 ≤ 3)).trans (hK v))

/-- The gradient in `x` of a test is a test. -/
theorem IsInvariantTest.gradX (hh : IsInvariantTest h) (i : Fin 3) : IsInvariantTest (Lemma62.gradX h i) := by
  obtain ⟨A, hA, hhA⟩ := hh
  refine ⟨fun j x => gradScalar3D (A j) x i, fun j => IsSobolevSmooth.gradient (hA j) i, fun x v => ?_⟩
  have e : (fun y => h y v) = fun y => ∑ j, velocityMoment v j * A j y := funext fun y => hhA y v
  have hd : ∀ j, DifferentiableAt ℝ (A j) x := fun j =>
    (IsSobolevSmooth.contDiff (hA j)).differentiable (by simp) x
  unfold Lemma62.gradX
  rw [e, fderiv_fun_sum fun j _ => (hd j).const_mul _]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [fderiv_const_mul (hd j)]; rfl

/-- The derivative `v · ∇_x h` along free flight. -/
theorem IsInvariantTest.slowGrowth_transport (hh : IsInvariantTest h) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, HasSlowGrowth b C (Lemma62.freeTransport h) := by
  choose A hA hhA using fun i => IsInvariantTest.gradX hh i
  obtain ⟨K, hK0, hK⟩ := exists_cubic_le hb
  have e : Lemma62.freeTransport h = fun x v => ∑ p : Fin 3 × Fin 5, v p.1 * velocityMoment v p.2 * A p.1 p.2 x := by
    funext x v
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hhA i x v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rw [e]
  refine slowGrowth_sum (fun p => (continuous_apply p.1).mul (continuous_velocityMoment p.2))
    (fun p => ⟨K, hK0, fun v => ?_⟩) fun p => hA p.1 p.2
  rw [abs_mul]
  calc |v p.1| * |velocityMoment v p.2| ≤ (1 + norm3 v) * (1 + norm3 v) ^ 2 :=
        mul_le_mul ((abs_coord_le v p.1).trans (by linarith)) (abs_velocityMoment_le v p.2) (abs_nonneg _)
          (by linarith [nrm_nonneg v])
    _ = (1 + norm3 v) ^ 3 := by ring
    _ ≤ _ := hK v

/-- The derivative of a dilated function in every Sobolev space is bounded. -/
lemma IsSobolevSmooth.fderiv_dilated {w : Vec3 → ℝ} (hw : IsSobolevSmooth w) (l : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, DifferentiableAt ℝ (fun y => w (l⁻¹ • y)) x ∧
      ‖fderiv ℝ (fun y => w (l⁻¹ • y)) x‖ ≤ D := by
  obtain ⟨dw, hdw, hd⟩ := IsSobolevSmooth.hasFDerivAt hw
  choose B hB0 hB using fun i => IsSobolevSmooth.bounded (hdw i)
  have hS : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB0 i
  have hproj : ∀ i, ‖(ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)‖ ≤ 1 := fun i =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact norm_le_pi_norm x i
  refine ⟨(∑ i, B i) * |l⁻¹|, mul_nonneg hS (abs_nonneg _), fun x => ?_⟩
  have h1 : HasFDerivAt (fun y : Vec3 => l⁻¹ • y) (l⁻¹ • ContinuousLinearMap.id ℝ Vec3) x :=
    (hasFDerivAt_id x).const_smul l⁻¹
  have h2 := (hd (l⁻¹ • x)).comp x h1
  refine ⟨h2.differentiableAt, ?_⟩
  have h3 := h2.fderiv
  change fderiv ℝ (fun y => w (l⁻¹ • y)) x = _ at h3
  rw [h3]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hS)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hB i _) (hproj i) (norm_nonneg _) (hB0 i)).trans (le_of_eq (mul_one _))
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans (le_of_eq (mul_one _))

/-- A function in every Sobolev space is small outside a ball, also after a dilation. -/
lemma IsSobolevSmooth.small_outside {w : Vec3 → ℝ} (hw : IsSobolevSmooth w) {l : ℝ} (hl : 0 < l) {δ : ℝ}
    (hδ : 0 < δ) : ∃ R : ℝ, ∀ x : Vec3, R < norm3 x → |w (l⁻¹ • x)| ≤ δ := by
  have h1 : ∀ᶠ y in cocompact Vec3, |w y| < δ := by
    have h := (IsSobolevSmooth.tendsto_zero hw).eventually (Metric.ball_mem_nhds 0 hδ)
    filter_upwards [h] with y hy
    simpa [Real.dist_eq] using hy
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp h1
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  refine ⟨2 * (l * max r 0), fun x hx => ?_⟩
  refine (hKs (a := l⁻¹ • x) fun hmem => ?_).le
  have h2 : ‖l⁻¹ • x‖ ≤ max r 0 := (hr _ hmem).trans (le_max_left _ _)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le, inv_mul_le_iff₀ hl] at h2
  have h3 : norm3 x ≤ 2 * ‖x‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hc : ∀ i, x i * x i ≤ ‖x‖ ^ 2 := fun i => by
      have h := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at h
      nlinarith [abs_nonneg (x i), abs_mul_abs_self (x i)]
    simp only [normSq3, dot3, Fin.sum_univ_three]
    nlinarith [hc 0, hc 1, hc 2, sq_nonneg ‖x‖]
  linarith

/-- The tests satisfy (2.2) in the rescaled variables, so Theorem 2.1 applies to them directly. -/
theorem IsInvariantTest.isFieldTest (hh : IsInvariantTest h) {l : ℝ} (hl : 0 < l) :
    IsFieldTest (scaledObs l fun z : Phase => h z.1 z.2) := by
  obtain ⟨A, hA, hhA⟩ := hh
  have e : (scaledObs l fun z : Phase => h z.1 z.2) = fun z => ∑ j, velocityMoment z.2 j * A j (l⁻¹ • z.1) :=
    funext fun z => hhA _ _
  rw [e]
  refine ⟨?_, ?_, fun δ hδ => ?_⟩
  · refine ContDiff.sum fun j _ => ContDiff.mul ?_ ((IsSobolevSmooth.contDiff (hA j)).comp
      (by fun_prop : ContDiff ℝ ∞ fun z : Phase => l⁻¹ • z.1))
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : Phase => z.2 i := fun i =>
      contDiff_pi.mp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Phase → Vec3)) i
    fin_cases j
    · exact contDiff_const
    · exact hc 0
    · exact hc 1
    · exact hc 2
    · change ContDiff ℝ ∞ fun z : Phase => normSq3 z.2
      unfold normSq3 dot3
      exact ContDiff.sum fun i _ => (hc i).mul (hc i)
  · choose B hB0 hB using fun j => IsSobolevSmooth.bounded (hA j)
    choose D hD0 hD using fun j => IsSobolevSmooth.fderiv_dilated (hA j) l
    refine ⟨∑ j, B j + ∑ j, D j, fun x v => ?_⟩
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)) ?_
    · rw [abs_mul, mul_comm (B j)]
      exact mul_le_mul (abs_velocityMoment_le v j) (hB j _) (abs_nonneg _) (sq_nonneg _)
    · change ‖fderiv ℝ (fun y => ∑ j, velocityMoment v j * A j (l⁻¹ • y)) x‖ ≤ _
      rw [fderiv_fun_sum fun j _ => ((hD j x).1).const_mul _]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [fderiv_const_mul (hD j x).1, norm_smul, Real.norm_eq_abs, mul_comm (D j)]
      exact mul_le_mul (abs_velocityMoment_le v j) (hD j x).2 (norm_nonneg _) (sq_nonneg _)
  · choose R hR using fun j => IsSobolevSmooth.small_outside (hA j) hl (δ := δ / 5) (by positivity)
    refine ⟨∑ j, |R j|, fun x v hx => ?_⟩
    have hRj : ∀ j, R j < norm3 x := fun j => (le_abs_self _).trans_lt
      ((Finset.single_le_sum (fun i _ => abs_nonneg (R i)) (Finset.mem_univ j)).trans_lt hx)
    calc |∑ j, velocityMoment v j * A j (l⁻¹ • x)| ≤ ∑ j, |velocityMoment v j * A j (l⁻¹ • x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 5, (1 + norm3 v) ^ 2 * (δ / 5) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_velocityMoment_le v j) (hR j x (hRj j)) (abs_nonneg _) (sq_nonneg _)
      _ = δ * (1 + norm3 v) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring

/-- The tests are tests of the kinetic field. -/
theorem IsInvariantTest.isKineticTest (hh : IsInvariantTest h) : IsKineticTest h := by
  obtain ⟨C, hC⟩ := IsInvariantTest.slowGrowth hh (b := 1 / 16) (by norm_num)
  choose D hD using fun j => IsInvariantTest.slowGrowth (IsInvariantTest.gradX hh j) (b := 1 / 16) (by norm_num)
  obtain ⟨A, hA, hhA⟩ := hh
  have hC0 := hC.nonneg
  have hD0 := fun j => (hD j).nonneg
  have hS := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hD0 j
  have hle : ∀ j, D j ≤ C + ∑ i, D i := fun j =>
    (Finset.single_le_sum (fun i _ => hD0 i) (Finset.mem_univ j)).trans (by linarith)
  refine ⟨1 / 16, C + ∑ j, D j, by norm_num, hC.continuous, fun v => ?_, fun j => (hD j).continuous,
    fun x v => ?_, fun j x v => ?_, hC.integrable_sq, fun j => (hD j).integrable_sq, fun v => ?_⟩
  · have e : (fun y => h y v) = fun y => ∑ j, velocityMoment v j * A j y := funext fun y => hhA y v
    rw [e]
    exact ContDiff.sum fun j _ => contDiff_const.mul ((IsSobolevSmooth.contDiff (hA j)).of_le (by simp))
  · exact (hC.bound x v).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · exact ((hD j).bound x v).trans (mul_le_mul_of_nonneg_right (hle j) (Real.exp_pos _).le)
  · have h1 := hC.bound_sq v
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hD j).bound_sq v
    refine (add_le_add h1 h2).trans ?_
    simp only [mul_pow, ← Finset.sum_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [Fin.sum_univ_three] at hS ⊢
    nlinarith [hD0 0, hD0 1, hD0 2, mul_nonneg (hD0 0) (hD0 1), mul_nonneg (hD0 0) (hD0 2),
      mul_nonneg (hD0 1) (hD0 2), mul_nonneg hC0 (hD0 0), mul_nonneg hC0 (hD0 1), mul_nonneg hC0 (hD0 2)]

/-- The tests `v · w(x) + e(v) φ(x) / c`. -/
theorem isInvariantTest_hydroTest {w : Vec3 → Vec3} {φ : Vec3 → ℝ} (hw : ∀ i, IsSobolevSmooth fun x => w x i)
    (hφ : IsSobolevSmooth φ) : IsInvariantTest fun x v => hydroTest (w x) (φ x) v := by
  refine ⟨![fun x => -1 * φ x, fun x => w x 0, fun x => w x 1, fun x => w x 2, fun x => 1 / 5 * φ x],
    fun j => ?_, fun x v => ?_⟩
  · fin_cases j
    · exact IsSobolevSmooth.const_mul hφ (-1)
    · exact hw 0
    · exact hw 1
    · exact hw 2
    · exact IsSobolevSmooth.const_mul hφ (1 / 5)
  · rw [Fin.sum_univ_five]
    change hydroTest (w x) (φ x) v = 1 * (-1 * φ x) + v 0 * w x 0 + v 1 * w x 1 + v 2 * w x 2 +
      normSq3 v * (1 / 5 * φ x)
    simp only [hydroTest, energyMode, thermalHeatCapacity, dot3, Fin.sum_univ_three]
    ring

end HardSphereFluctuations.Proofs.Volume
