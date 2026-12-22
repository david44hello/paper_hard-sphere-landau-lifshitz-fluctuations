-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MovingTests.ProductRule
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

@[expose] public section

/-!
# The functionals of the weak equation

`uFun` is the pairing with a vector, and `lFun` is the right side of the weak equation as a functional
of the pair (test, transport of the test). Both are bounded, and `lFun` is weakly measurable in time.
-/

namespace HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux

open MeasureTheory Set Filter Topology

variable {V HA HB HC : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [NormedAddCommGroup HB] [NormedSpace ℝ HB]
  [NormedAddCommGroup HC] [InnerProductSpace ℝ HC]
  (TA : V →L[ℝ] HA) (TB : V →L[ℝ] HB) (TC : V →L[ℝ] HC)

/-- The pairing of a test with `a`. -/
noncomputable def uFun (a : HA) : StrongDual ℝ V := (innerSL ℝ a).comp TA

lemma uFun_apply (a : HA) (ψ : V) : uFun TA a ψ = inner ℝ a (TA ψ) := rfl

lemma uFun_norm_le (a : HA) : ‖uFun TA a‖ ≤ ‖a‖ * ‖TA‖ := by
  refine ((innerSL ℝ a).opNorm_comp_le TA).trans (le_of_eq ?_)
  rw [innerSL_apply_norm]

lemma uFun_continuousOn {I : Set ℝ} {a : ℝ → HA} (ha : ContinuousOn a I) :
    ContinuousOn (fun s => uFun TA (a s)) I :=
  ((innerSL ℝ).continuous.comp_continuousOn ha).clm_comp continuousOn_const

/-- The right side of the weak equation. -/
noncomputable def lFun (κ : ℝ) (b : HB →L[ℝ] HB →L[ℝ] ℝ) (a : HA) (q : HB) (p : HA) (r : HC) :
    StrongDual ℝ (V × V) :=
  κ⁻¹ • (uFun TA a).comp (ContinuousLinearMap.snd ℝ V V) -
    (κ ^ 2)⁻¹ • ((b q).comp TB).comp (ContinuousLinearMap.fst ℝ V V) -
    (uFun TA p + uFun TC r).comp (ContinuousLinearMap.fst ℝ V V)

lemma lFun_apply (κ : ℝ) (b : HB →L[ℝ] HB →L[ℝ] ℝ) (a : HA) (q : HB) (p : HA) (r : HC) (ψ θ : V) :
    lFun TA TB TC κ b a q p r (ψ, θ) = κ⁻¹ * inner ℝ a (TA θ) - (κ ^ 2)⁻¹ * b q (TB ψ) -
      (inner ℝ p (TA ψ) + inner ℝ r (TC ψ)) := rfl

lemma comp_fst_norm_le (f : StrongDual ℝ V) : ‖f.comp (ContinuousLinearMap.fst ℝ V V)‖ ≤ ‖f‖ :=
  (f.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ V V))

lemma comp_snd_norm_le (f : StrongDual ℝ V) : ‖f.comp (ContinuousLinearMap.snd ℝ V V)‖ ≤ ‖f‖ :=
  (f.opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ V V))

lemma lFun_norm_le {κ K : ℝ} (hK : 0 ≤ K) {b : HB →L[ℝ] HB →L[ℝ] ℝ}
    (hb : ∀ x y, |b x y| ≤ K * ‖x‖ * ‖y‖) (a : HA) (q : HB) (p : HA) (r : HC) :
    ‖lFun TA TB TC κ b a q p r‖ ≤ |κ⁻¹| * ‖TA‖ * ‖a‖ + |(κ ^ 2)⁻¹| * K * ‖TB‖ * ‖q‖ +
      (‖TA‖ * ‖p‖ + ‖TC‖ * ‖r‖) := by
  have h1 : ‖κ⁻¹ • (uFun TA a).comp (ContinuousLinearMap.snd ℝ V V)‖ ≤ |κ⁻¹| * ‖TA‖ * ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [mul_comm]
    exact (comp_snd_norm_le _).trans (uFun_norm_le TA a)
  have h2 : ‖(κ ^ 2)⁻¹ • ((b q).comp TB).comp (ContinuousLinearMap.fst ℝ V V)‖ ≤
      |(κ ^ 2)⁻¹| * K * ‖TB‖ * ‖q‖ := by
    have h3 : ‖b q‖ ≤ K * ‖q‖ := (b q).opNorm_le_bound (by positivity) (hb q)
    rw [norm_smul, Real.norm_eq_abs, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (comp_fst_norm_le _).trans (((b q).opNorm_comp_le TB).trans ?_)
    exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans (le_of_eq (by ring))
  have h4 : ‖(uFun TA p + uFun TC r).comp (ContinuousLinearMap.fst ℝ V V)‖ ≤
      ‖TA‖ * ‖p‖ + ‖TC‖ * ‖r‖ := by
    refine (comp_fst_norm_le _).trans ((norm_add_le _ _).trans ?_)
    have h5 := uFun_norm_le TA p
    have h6 := uFun_norm_le TC r
    linarith
  unfold lFun
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h4)

section time

variable {μ : Measure ℝ} {κ K : ℝ} {b : ℝ → HB →L[ℝ] HB →L[ℝ] ℝ} {a p : ℝ → HA} {q : ℝ → HB}
  {r : ℝ → HC}

lemma lFun_meas (hb : ∀ x y, AEStronglyMeasurable (fun s => b s x y) μ)
    (ha : AEStronglyMeasurable a μ) (hq : AEStronglyMeasurable q μ) (hp : AEStronglyMeasurable p μ)
    (hr : AEStronglyMeasurable r μ) (w : V × V) :
    AEStronglyMeasurable (fun s => lFun TA TB TC κ (b s) (a s) (q s) (p s) (r s) w) μ := by
  have h1 : AEStronglyMeasurable (fun s => b s (q s) (TB w.1)) μ :=
    aesm_apply (l := fun s => (b s).flip (TB w.1)) (fun x => hb x (TB w.1)) hq
  exact (((ha.inner aestronglyMeasurable_const).const_mul _).sub (h1.const_mul _)).sub
    ((hp.inner aestronglyMeasurable_const).add (hr.inner aestronglyMeasurable_const))

/-- The integrable bound of the norms of the functionals. -/
noncomputable def lBound (κ K : ℝ) (a p : ℝ → HA) (q : ℝ → HB) (r : ℝ → HC) (s : ℝ) : ℝ :=
  |κ⁻¹| * ‖TA‖ * ‖a s‖ + |(κ ^ 2)⁻¹| * K * ‖TB‖ * ‖q s‖ + (‖TA‖ * ‖p s‖ + ‖TC‖ * ‖r s‖)

lemma lBound_integrable [IsFiniteMeasure μ] (ha : MemLp a 2 μ) (hq : MemLp q 2 μ) (hp : MemLp p 2 μ)
    (hr : MemLp r 2 μ) : Integrable (lBound TA TB TC κ K a p q r) μ :=
  (((ha.integrable one_le_two).norm.const_mul _).add
    ((hq.integrable one_le_two).norm.const_mul _)).add
    (((hp.integrable one_le_two).norm.const_mul _).add ((hr.integrable one_le_two).norm.const_mul _))

end time

end HardSphereFluctuations.Lemma62.FunctionSolutions.MovingTestsAux
