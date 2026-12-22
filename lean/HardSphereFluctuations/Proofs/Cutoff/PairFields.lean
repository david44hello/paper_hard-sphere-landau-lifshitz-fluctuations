-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Cutoff.PairBounds
import HardSphereFluctuations.Lemma62.H2_Basic
import HardSphereFluctuations.Lemma62.H2_LinBoltz
import HardSphereFluctuations.Proofs.Background.Positivity.Products
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bilinear collision integral of two fields

For fields with a bound `B e^{-|v|²/10}` the integral `𝒬(f, g)(t, x, v)` is jointly continuous, and it has continuous
derivatives in `x` when `f` and `g` do.
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped BigOperators
open MeasureTheory Set HardSphereFluctuations.Lemma62
open HardSphereFluctuations.Proofs.Background

/-- `𝒬(f, g)` is jointly continuous. -/
theorem jointCont_pair {T B : ℝ} {f g : Field} (hf : JointCont T f) (hg : JointCont T g)
    (hbf : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |f t x v| ≤ B * gauss (1 / 10) v)
    (hbg : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |g t x v| ≤ B * gauss (1 / 10) v) :
    JointCont T (fun t x v => pairIntegral (f t x) (g t x) v) := by
  rintro ⟨t₀, x₀, v₀⟩ hq₀
  have hB : 0 ≤ B := const_nonneg_of_bound (hbf t₀ hq₀.1 x₀)
  have hcm : Continuous weightM := Real.continuous_sqrt.comp (continuous_const.add H2.continuous_normSq3)
  have hm : ∀ᶠ q : ℝ × Vec3 × Vec3 in nhdsWithin (t₀, x₀, v₀) (Icc 0 T ×ˢ univ),
      weightM q.2.2 < weightM v₀ + 1 := by
    refine nhdsWithin_le_nhds ?_
    exact (hcm.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually
      (gt_mem_nhds (show weightM v₀ < weightM v₀ + 1 by linarith))
  refine continuousWithinAt_of_dominated (bound := fun p : Vec3 × UnitSphere3 =>
    4 * (B * B) * (weightM v₀ + 1) * (weightM p.1 * Real.exp (-(1 / 10 * normSq3 p.1)))) ?_ ?_
    (PositivityAux.integrable_weight_exp_prod.const_mul _) ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (continuous_pairIntegrand (hf.continuous_velocity hq.1 _) (hg.continuous_velocity hq.1 _)
      _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, hm] with q hq hqm
    refine ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans
      ((abs_pairIntegrand_le le_rfl (hbf q.1 hq.1 q.2.1) (hbg q.1 hq.1 q.2.1) q.2.2 p).trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_nonneg (weightM_pos _).le (Real.exp_pos _).le)
    calc weightM q.2.2 * gauss (1 / 10) q.2.2 ≤ weightM q.2.2 * 1 :=
          mul_le_mul_of_nonneg_left (gauss_le_one (by norm_num) _) (weightM_pos _).le
      _ ≤ weightM v₀ + 1 := by linarith
  · refine ae_of_all _ fun p => ?_
    have hK : Continuous (fun q : ℝ × Vec3 × Vec3 => collisionKernelB q.2.2 p.1 (WithLp.ofLp p.2.1)) := by
      unfold collisionKernelB dot3 sub3; fun_prop
    have h1 : Continuous (fun q : ℝ × Vec3 × Vec3 => (q.1, q.2.1, postCollisionV q.2.2 p.1 (WithLp.ofLp p.2.1))) := by
      unfold postCollisionV dot3 sub3; fun_prop
    have h2 : Continuous (fun q : ℝ × Vec3 × Vec3 =>
        (q.1, q.2.1, postCollisionVStar q.2.2 p.1 (WithLp.ofLp p.2.1))) := by
      unfold postCollisionVStar dot3 sub3; fun_prop
    have h3 : Continuous (fun q : ℝ × Vec3 × Vec3 => (q.1, q.2.1, p.1)) := by fun_prop
    have hall : ContinuousOn (fun q : ℝ × Vec3 × Vec3 => pairIntegrand (f q.1 q.2.1) (g q.1 q.2.1) q.2.2 p)
        (Icc 0 T ×ˢ univ) := by
      unfold pairIntegrand
      exact hK.continuousOn.mul (((hf.comp h1.continuousOn fun q hq => ⟨hq.1, mem_univ _⟩).mul
        (hg.comp h2.continuousOn fun q hq => ⟨hq.1, mem_univ _⟩)).sub
        (hf.mul (hg.comp h3.continuousOn fun q hq => ⟨hq.1, mem_univ _⟩)))
    exact hall _ hq₀

/-- The product rule for the integrand. -/
lemma hasFDerivAt_pairIntegrand {f g : Vec3 → Vec3 → ℝ} {df dg : Fin 3 → Vec3 → Vec3 → ℝ} {x : Vec3}
    (hf : ∀ v, HasFDerivAt (fun y => f y v)
      (∑ i : Fin 3, df i x v • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x)
    (hg : ∀ v, HasFDerivAt (fun y => g y v)
      (∑ i : Fin 3, dg i x v • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x)
    (v : Vec3) (p : Vec3 × UnitSphere3) :
    HasFDerivAt (fun y => pairIntegrand (f y) (g y) v p)
      (∑ i : Fin 3, (pairIntegrand (df i x) (g x) v p + pairIntegrand (f x) (dg i x) v p) •
        (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x := by
  unfold pairIntegrand
  refine ((((hf _).fun_mul (hg _)).fun_sub ((hf v).fun_mul (hg p.1))).const_mul _).congr_fderiv ?_
  ext e
  simp only [Fin.sum_univ_three, add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

lemma norm_proj_le (i : Fin 3) : ‖(ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_le_pi_norm x i

/-- The product rule for `𝒬(f, g)` in the space variable. -/
theorem isSpaceC1_pair {T B : ℝ} {f g : Field} {df dg : Fin 3 → Field} (hf : IsSpaceC1 T f df)
    (hg : IsSpaceC1 T g dg)
    (hbf : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |f t x v| ≤ B * gauss (1 / 10) v)
    (hbg : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |g t x v| ≤ B * gauss (1 / 10) v)
    (hbdf : ∀ i, ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |df i t x v| ≤ B * gauss (1 / 10) v)
    (hbdg : ∀ i, ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |dg i t x v| ≤ B * gauss (1 / 10) v) :
    IsSpaceC1 T (fun t x v => pairIntegral (f t x) (g t x) v)
      (fun i t x v => pairIntegral (df i t x) (g t x) v + pairIntegral (f t x) (dg i t x) v) := by
  refine ⟨jointCont_pair hf.cont hg.cont hbf hbg, fun i =>
    (jointCont_pair (hf.cont_grad i) hg.cont (hbdf i) hbg).add
      (jointCont_pair hf.cont (hg.cont_grad i) hbf (hbdg i)), fun t ht x v => ?_⟩
  have hB : 0 ≤ B := const_nonneg_of_bound (hbf t ht x)
  have cf := fun y => hf.cont.continuous_velocity ht y
  have cg := fun y => hg.cont.continuous_velocity ht y
  have cdf := fun i y => (hf.cont_grad i).continuous_velocity ht y
  have cdg := fun i y => (hg.cont_grad i).continuous_velocity ht y
  have hterm : ∀ (i : Fin 3) (y : Vec3) (p : Vec3 × UnitSphere3),
      ‖(pairIntegrand (df i t y) (g t y) v p + pairIntegrand (f t y) (dg i t y) v p) •
        (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)‖ ≤
      2 * (4 * (B * B) * (weightM v * gauss (1 / 10) v) *
        (weightM p.1 * Real.exp (-(1 / 10 * normSq3 p.1)))) := fun i y p => by
    have h1 := abs_pairIntegrand_le le_rfl (hbdf i t ht y) (hbg t ht y) v p
    have h2 := abs_pairIntegrand_le le_rfl (hbf t ht y) (hbdg i t ht y) v p
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (norm_proj_le i)).trans ((abs_add_le _ _).trans ?_)
    linarith
  have hint : ∀ i : Fin 3, Integrable (fun p => pairIntegrand (df i t x) (g t x) v p +
      pairIntegrand (f t x) (dg i t x) v p) ((volume : Measure Vec3).prod sphereMeasure3) := fun i =>
    (IsGauss.integrable ⟨cdf i x, B, hbdf i t ht x⟩ ⟨cg x, B, hbg t ht x⟩ v).add
      (IsGauss.integrable ⟨cf x, B, hbf t ht x⟩ ⟨cdg i x, B, hbdg i t ht x⟩ v)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (μ := (volume : Measure Vec3).prod sphereMeasure3) (s := univ) (x₀ := x)
    (F := fun y p => pairIntegrand (f t y) (g t y) v p)
    (F' := fun y p => ∑ i : Fin 3, (pairIntegrand (df i t y) (g t y) v p + pairIntegrand (f t y) (dg i t y) v p) •
        (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ))
    (bound := fun p => 3 * (2 * (4 * (B * B) * (weightM v * gauss (1 / 10) v) *
        (weightM p.1 * Real.exp (-(1 / 10 * normSq3 p.1)))))) Filter.univ_mem
    (Filter.Eventually.of_forall fun y => (continuous_pairIntegrand (cf y) (cg y) v).aestronglyMeasurable)
    (IsGauss.integrable ⟨cf x, B, hbf t ht x⟩ ⟨cg x, B, hbg t ht x⟩ v)
    (Continuous.aestronglyMeasurable (continuous_finsetSum _ fun i _ =>
      ((continuous_pairIntegrand (cdf i x) (cg x) v).add
        (continuous_pairIntegrand (cf x) (cdg i x) v)).smul continuous_const))
    (ae_of_all _ fun p y _ => by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i y p).trans (le_of_eq ?_))
      simp)
    (((PositivityAux.integrable_weight_exp_prod.const_mul _).const_mul 2).const_mul 3)
    (ae_of_all _ fun p y _ => hasFDerivAt_pairIntegrand (fun w => hf.hasGrad t ht y w)
      (fun w => hg.hasGrad t ht y w) v p)
  refine key.congr_fderiv ?_
  rw [integral_finsetSum _ fun i _ => (hint i).smul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_const, integral_add
    (IsGauss.integrable ⟨cdf i x, B, hbdf i t ht x⟩ ⟨cg x, B, hbg t ht x⟩ v)
    (IsGauss.integrable ⟨cf x, B, hbf t ht x⟩ ⟨cdg i x, B, hbdg i t ht x⟩ v)]
  rfl

end HardSphereFluctuations.Proofs.Cutoff
