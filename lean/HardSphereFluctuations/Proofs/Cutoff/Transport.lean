-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Cutoff.Basic
import HardSphereFluctuations.Proofs.Background.Positivity.Gronwall
import HardSphereFluctuations.Proofs.Background.Positivity.Transport
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The transport integral

`u = ∫_0^t S(s, x - (t - s) v / κ, v) ds` solves `∂_t u + κ⁻¹ v · ∇u = S` classically when `S` has continuous space
derivatives. In the weight `e^{λ t} e^{-α(t) |v|²}` it gains the factor `m(v)` and, for large `λ`, a small constant:
`m(v) ∫_0^t e^{-λ (t - s) - (t - s) |v|² / (10 T)} ds ≤ m(v) / (λ + |v|² / (10 T))`.
-/

namespace HardSphereFluctuations.Proofs.Cutoff

open scoped BigOperators
open MeasureTheory Set
open HardSphereFluctuations.Proofs.Background

/-! ### Continuation in time -/

/-- The field with the time clipped to `[0, T]`. -/
noncomputable def clip (T : ℝ) (f : Field) : Field := fun t => f (max 0 (min T t))

lemma clip_mem {T : ℝ} (hT : 0 < T) (t : ℝ) : max 0 (min T t) ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩

lemma clip_eq {T : ℝ} (f : Field) {t : ℝ} (ht : t ∈ Icc 0 T) : clip T f t = f t := by
  unfold clip
  rw [min_eq_right ht.2, max_eq_right ht.1]

lemma continuous_clip {T : ℝ} (hT : 0 < T) {f : Field} (hf : JointCont T f) :
    Continuous (fun q : ℝ × Vec3 × Vec3 => clip T f q.1 q.2.1 q.2.2) :=
  ContinuousOn.comp_continuous (f := fun q : ℝ × Vec3 × Vec3 => (max 0 (min T q.1), q.2.1, q.2.2)) hf
    (by fun_prop) fun q => ⟨clip_mem hT q.1, mem_univ _⟩

lemma duhamel_clip (κ : ℝ) {T : ℝ} (S : Field) {t : ℝ} (ht : t ∈ Icc 0 T) (x v : Vec3) :
    duhamel κ (clip T S) t x v = duhamel κ S t x v := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  simp only [clip_eq S ⟨hs.1, hs.2.trans ht.2⟩]

lemma jointCont_duhamel {κ T : ℝ} (hT : 0 < T) {S : Field} (hS : JointCont T S) : JointCont T (duhamel κ S) := by
  have hc := continuous_clip hT hS
  have h1 : Continuous (fun q : ℝ × Vec3 × Vec3 => ∫ s in (0 : ℝ)..q.1,
      clip T S s (q.2.1 - ((q.1 - s) / κ) • q.2.2) q.2.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × Vec3 × Vec3) s => clip T S s (q.2.1 - ((q.1 - s) / κ) • q.2.2) q.2.2)
      (hc.comp (f := fun r : (ℝ × Vec3 × Vec3) × ℝ =>
        (r.2, r.1.2.1 - ((r.1.1 - r.2) / κ) • r.1.2.2, r.1.2.2)) (by fun_prop)) continuous_fst
  exact h1.continuousOn.congr fun q hq => (duhamel_clip κ S hq.1 _ _).symm

/-- The derivative of an integral of translates. -/
lemma hasFDerivAt_shift_integral {T : ℝ} (hT : 0 < T) {S : Field} {dS : Fin 3 → Field} (hS : IsSpaceC1 T S dS)
    {c : ℝ → Vec3} (hc : Continuous c) (t : ℝ) (x v : Vec3) :
    HasFDerivAt (fun y => ∫ s in (0 : ℝ)..t, clip T S s (y + c s) v)
      (∑ i : Fin 3, (∫ s in (0 : ℝ)..t, clip T (dS i) s (x + c s) v) •
        (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x := by
  have h0 := continuous_clip hT hS.cont
  have h1 := fun i => continuous_clip hT (hS.cont_grad i)
  have hF' : Continuous (fun q : Vec3 × ℝ => ∑ i : Fin 3, clip T (dS i) q.2 (q.1 + c q.2) v •
      (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) :=
    continuous_finsetSum _ fun i _ => Continuous.smul
      ((h1 i).comp (f := fun q : Vec3 × ℝ => (q.2, q.1 + c q.2, v)) (by fun_prop)) continuous_const
  obtain ⟨K, hK⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := 0) (b := t))).exists_bound_of_continuousOn
    hF'.continuousOn
  have key := (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (a := 0) (b := t) (x₀ := x) (s := Metric.closedBall x 1) (bound := fun _ => K)
    (F := fun y s => clip T S s (y + c s) v)
    (F' := fun y s => ∑ i : Fin 3, clip T (dS i) s (y + c s) v • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ))
    (Metric.closedBall_mem_nhds x one_pos)
    (Filter.Eventually.of_forall fun y => Continuous.aestronglyMeasurable
      (h0.comp (f := fun s : ℝ => (s, y + c s, v)) (by fun_prop)))
    (Continuous.intervalIntegrable (h0.comp (f := fun s : ℝ => (s, x + c s, v)) (by fun_prop)) _ _)
    (Continuous.aestronglyMeasurable (hF'.comp (f := fun s : ℝ => (x, s)) (by fun_prop)))
    (ae_of_all _ fun s hs y hy => hK (y, s) ⟨hy, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const
    (ae_of_all _ fun s _ y _ => by
      have h2 := hS.hasGrad _ (clip_mem hT s) (y + c s) v
      exact (hasFDerivAt_comp_add_right (c s)).mpr h2))
  refine key.congr_fderiv ?_
  have hi : ∀ i : Fin 3, Continuous (fun s : ℝ => clip T (dS i) s (x + c s) v) := fun i =>
    (h1 i).comp (f := fun s : ℝ => (s, x + c s, v)) (by fun_prop)
  rw [intervalIntegral.integral_finsetSum (f := fun (i : Fin 3) (s : ℝ) => clip T (dS i) s (x + c s) v •
    (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) fun i _ =>
    Continuous.intervalIntegrable ((hi i).smul continuous_const) _ _]
  exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_smul_const _ _

/-- The transport integral has continuous space derivatives, the transport integrals of the derivatives. -/
theorem isSpaceC1_duhamel {κ T : ℝ} (hT : 0 < T) {S : Field} {dS : Fin 3 → Field} (hS : IsSpaceC1 T S dS) :
    IsSpaceC1 T (duhamel κ S) (fun i => duhamel κ (dS i)) := by
  refine ⟨jointCont_duhamel hT hS.cont, fun i => jointCont_duhamel hT (hS.cont_grad i), fun t ht x v => ?_⟩
  have h := hasFDerivAt_shift_integral hT hS (c := fun s => -(((t - s) / κ) • v)) (by fun_prop) t x v
  have e1 : (fun y => duhamel κ S t y v) =
      fun y => ∫ s in (0 : ℝ)..t, clip T S s (y + -(((t - s) / κ) • v)) v := funext fun y => by
    rw [← duhamel_clip κ S ht]
    simp only [duhamel, sub_eq_add_neg]
  have e2 : ∀ i, duhamel κ (dS i) t x v =
      ∫ s in (0 : ℝ)..t, clip T (dS i) s (x + -(((t - s) / κ) • v)) v := fun i => by
    rw [← duhamel_clip κ (dS i) ht]
    simp only [duhamel, sub_eq_add_neg]
  simp only [e1, e2]
  exact h

/-- The transport equation at a fixed point `(x, v)`, with one-sided derivatives at `0` and `T`. -/
theorem duhamel_equation {κ T : ℝ} (hT : 0 < T) {S : Field} {dS : Fin 3 → Field} (hS : IsSpaceC1 T S dS) :
    ∀ t ∈ Icc 0 T, ∀ x v : Vec3, HasDerivWithinAt (fun r => duhamel κ S r x v)
      (S t x v - κ⁻¹ * dot3 v (fun i => duhamel κ (dS i) t x v)) (Icc 0 T) t := by
  intro t ht x v
  have h0 := continuous_clip hT hS.cont
  have h1 := fun i => continuous_clip hT (hS.cont_grad i)
  -- the integral in the moving frame
  have hframe : ∀ (f : Field), ∀ r ∈ Icc 0 T, duhamel κ f r x v =
      ∫ s in (0 : ℝ)..r, clip T f s (x + r • (-κ⁻¹) • v + (s / κ) • v) v := fun f r hr => by
    rw [← duhamel_clip κ f hr]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have e : x - ((r - s) / κ) • v = x + r • (-κ⁻¹) • v + (s / κ) • v := by
      rw [smul_smul, add_assoc, ← add_smul, sub_eq_add_neg, ← neg_smul]
      congr 2; ring
    simp only [e]
  have hfx : ContinuousOn (fun q : ℝ × Vec3 => ∑ i : Fin 3,
      (∫ s in (0 : ℝ)..q.1, clip T (dS i) s (q.2 + (s / κ) • v) v) •
        (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) (Icc 0 T ×ˢ univ) := by
    have hi : ∀ i : Fin 3, Continuous (fun q : ℝ × Vec3 =>
        ∫ s in (0 : ℝ)..q.1, clip T (dS i) s (q.2 + (s / κ) • v) v) := fun i =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (q : ℝ × Vec3) s => clip T (dS i) s (q.2 + (s / κ) • v) v)
        ((h1 i).comp (f := fun r : (ℝ × Vec3) × ℝ => (r.2, r.1.2 + (r.2 / κ) • v, v)) (by fun_prop)) continuous_fst
    exact (continuous_finsetSum _ fun i _ => (hi i).smul continuous_const).continuousOn
  have hline := PositivityAux.hasDerivWithinAt_line (T := T)
    (f := fun r y => ∫ s in (0 : ℝ)..r, clip T S s (y + (s / κ) • v) v)
    (ft := fun r y => clip T S r (y + (r / κ) • v) v) hfx
    (fun r _ y => by
      have hc : Continuous (fun s : ℝ => clip T S s (y + (s / κ) • v) v) :=
        h0.comp (f := fun s : ℝ => (s, y + (s / κ) • v, v)) (by fun_prop)
      exact (hc.integral_hasStrictDerivAt 0 r).hasDerivAt.hasDerivWithinAt)
    (fun r _ y => hasFDerivAt_shift_integral hT hS (c := fun s => (s / κ) • v) (by fun_prop) r y v)
    x ((-κ⁻¹) • v) ht
  have hback : x + t • (-κ⁻¹) • v + (t / κ) • v = x := by
    rw [smul_smul, add_assoc, ← add_smul, show t * -κ⁻¹ + t / κ = 0 by ring, zero_smul, add_zero]
  refine (hline.congr_deriv ?_).congr (fun r hr => hframe S r hr) (hframe S t ht)
  rw [hback, clip_eq S ht]
  simp only [← hframe _ t ht, dot3, Fin.sum_univ_three, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- The transport integral is additive on continuous fields. -/
theorem duhamel_sub {κ T : ℝ} {S₁ S₂ : Field} (h₁ : JointCont T S₁) (h₂ : JointCont T S₂) :
    ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      duhamel κ (fun s y w => S₁ s y w - S₂ s y w) t x v = duhamel κ S₁ t x v - duhamel κ S₂ t x v := by
  intro t ht x v
  have hi : ∀ {S : Field}, JointCont T S →
      IntervalIntegrable (fun s => S s (x - ((t - s) / κ) • v) v) volume 0 t := fun {S} hS => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.1]
    exact ContinuousOn.comp (g := fun q : ℝ × Vec3 × Vec3 => S q.1 q.2.1 q.2.2)
      (f := fun s : ℝ => (s, x - ((t - s) / κ) • v, v)) hS (by fun_prop)
      fun s hs => ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ _⟩
  exact intervalIntegral.integral_sub (hi h₁) (hi h₂)

/-- The gain in the weight: for every `θ > 0` there is `λ ≥ 0` with
`|S| ≤ N m(v) e^{λ s} e^{-α(s) |v|²}` on `[0, T]` implies `|∫ S| ≤ θ N e^{λ t} e^{-α(t) |v|²}`. -/
theorem duhamel_weight_bound {T θ : ℝ} (hT : 0 < T) (hθ : 0 < θ) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ (κ : ℝ) (S : Field) (N : ℝ), 0 ≤ N →
      (∀ s ∈ Icc 0 T, ∀ x v : Vec3, |S s x v| ≤ N * (weightM v * wt T lam s v)) →
      ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |duhamel κ S t x v| ≤ θ * N * wt T lam t v := by
  set β : ℝ := 1 / (10 * T) with hβ
  have hβ0 : 0 < β := by positivity
  set lam : ℝ := (1 / (4 * (θ * β)) + θ * β) / θ with hlam
  have hlam0 : 0 < lam := by positivity
  refine ⟨lam, hlam0.le, fun κ S N hN hS t ht x v => ?_⟩
  set q := normSq3 v with hq
  have hq0 : 0 ≤ q := normSq3_nonneg v
  set μ : ℝ := lam + β * q with hμ
  have hμ0 : 0 < μ := by positivity
  -- the weight at an earlier time
  have hwt : ∀ s : ℝ, wt T lam s v = wt T lam t v * Real.exp (-(1 * (t - s) * μ)) := fun s => by
    unfold wt gauss expo
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← hq, hμ, hβ]
    congr 1
    field_simp
    ring
  -- `m(v) ≤ θ μ`
  have hm : weightM v ≤ θ * μ := by
    have h1 : weightM v ^ 2 = 1 + q := Real.sq_sqrt (by linarith)
    have hc : 0 < θ * β := by positivity
    have h2 : θ * μ = 1 / (4 * (θ * β)) + θ * β * weightM v ^ 2 := by
      rw [h1, hμ, hlam]; field_simp; ring
    have h3 : 0 ≤ θ * β * (weightM v - 1 / (2 * (θ * β))) ^ 2 := by positivity
    have h4 : θ * β * (weightM v - 1 / (2 * (θ * β))) ^ 2 =
        θ * β * weightM v ^ 2 - weightM v + 1 / (4 * (θ * β)) := by field_simp; ring
    linarith
  have hI := PositivityAux.mul_integral_exp_le 1 μ 0 t
  set I := ∫ s in (0 : ℝ)..t, Real.exp (-(1 * (t - s) * μ)) with hIdef
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg ht.1 fun _ _ => (Real.exp_pos _).le
  have hmI : weightM v * I ≤ θ := by
    calc weightM v * I ≤ θ * μ * I := mul_le_mul_of_nonneg_right hm hI0
      _ = θ * (1 * μ * I) := by ring
      _ ≤ θ := mul_le_of_le_one_right hθ.le hI
  have hc : Continuous (fun s : ℝ => N * (weightM v * (wt T lam t v * Real.exp (-(1 * (t - s) * μ))))) := by fun_prop
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1
    (f := fun s => S s (x - ((t - s) / κ) • v) v)
    (g := fun s => N * (weightM v * (wt T lam t v * Real.exp (-(1 * (t - s) * μ)))))
    (ae_of_all _ fun s hs => by
      have h2 := hS s ⟨hs.1.le, hs.2.trans ht.2⟩ (x - ((t - s) / κ) • v) v
      rwa [hwt s] at h2) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← hIdef] at h1
  refine h1.trans ?_
  calc N * (weightM v * (wt T lam t v * I)) = N * wt T lam t v * (weightM v * I) := by ring
    _ ≤ N * wt T lam t v * θ := mul_le_mul_of_nonneg_left hmI (mul_nonneg hN (wt_pos _ _ _ _).le)
    _ = θ * N * wt T lam t v := by ring

end HardSphereFluctuations.Proofs.Cutoff
