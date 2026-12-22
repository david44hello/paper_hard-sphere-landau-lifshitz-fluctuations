-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

/-!
# The product rule for primitives with values in a Hilbert space

For integrable curves `p`, `q` the scalar product of `c + ∫ p` and `d + ∫ q` is the integral of its
derivative, which exists almost everywhere.
-/

namespace HardSphereFluctuations.Proofs.LionsTheorem

open MeasureTheory Set Filter Topology

/-- A curve whose increments are bounded by those of an absolutely continuous curve is absolutely
continuous. -/
lemma absolutelyContinuous_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : ℝ → X} {g : ℝ → Y} {a b : ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := hg ε hε
  refine ⟨δ, hδ, fun E hE hs => (Finset.sum_le_sum fun i hi => ?_).trans_lt (h1 E hE hs)⟩
  exact h _ (hE.1 i hi).1 _ (hE.1 i hi).2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Splitting a primitive at an intermediate point. -/
lemma primitive_split {p : ℝ → V} {a b : ℝ} (hp : IntervalIntegrable p volume a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (∫ r in a..x, p r) + ∫ r in x..y, p r = ∫ r in a..y, p r := by
  have hab : a ≤ b := hx.1.trans hx.2
  have h1 : a ∈ uIcc a b := left_mem_uIcc
  rw [← uIcc_of_le hab] at hx hy
  exact intervalIntegral.integral_add_adjacent_intervals (hp.mono_set (uIcc_subset_uIcc h1 hx))
    (hp.mono_set (uIcc_subset_uIcc hx hy))

/-- A primitive is continuous on the closed interval. -/
lemma continuousOn_primitive_add {p : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hp : IntervalIntegrable p volume a b) (c : V) :
    ContinuousOn (fun x => c + ∫ r in a..x, p r) (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (a := a) hp left_mem_uIcc
  rw [uIcc_of_le hab] at h
  exact continuousOn_const.add h

/-- The scalar product of an integrable and a continuous curve is integrable. -/
lemma intervalIntegrable_inner_left {p Q : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hp : IntervalIntegrable p volume a b) (hQ : ContinuousOn Q (Icc a b)) :
    IntervalIntegrable (fun r => inner ℝ (p r) (Q r)) volume a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hp ⊢
  refine (hp.norm.mul_const C).mono'
    (hp.aestronglyMeasurable.inner (hQ.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC r hr) (norm_nonneg _))

/-- The scalar product of a continuous and an integrable curve is integrable. -/
lemma intervalIntegrable_inner_right {p Q : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hp : IntervalIntegrable p volume a b) (hQ : ContinuousOn Q (Icc a b)) :
    IntervalIntegrable (fun r => inner ℝ (Q r) (p r)) volume a b := by
  simpa only [real_inner_comm] using intervalIntegrable_inner_left hab hp hQ

/-- The increment of a primitive is bounded by the increment of the primitive of a majorant. -/
lemma dist_primitive_le {p : ℝ → V} {m : ℝ → ℝ} {a b : ℝ} (hp : IntervalIntegrable p volume a b)
    (hm : IntervalIntegrable m volume a b) (hpm : ∀ r, ‖p r‖ ≤ m r) (c : V)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist (c + ∫ r in a..x, p r) (c + ∫ r in a..y, p r) ≤
      dist (∫ r in a..x, m r) (∫ r in a..y, m r) := by
  have h1 := primitive_split hp hy hx
  have h2 := primitive_split hm hy hx
  have hab : a ≤ b := hx.1.trans hx.2
  have hmxy : IntervalIntegrable m volume y x := by
    rw [← uIcc_of_le hab] at hx hy
    exact hm.mono_set (uIcc_subset_uIcc hy hx)
  rw [dist_add_left, dist_eq_norm, Real.dist_eq, ← h1, ← h2, add_sub_cancel_left, add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_abs_of_norm_le (ae_of_all _ hpm) hmxy

/-- The scalar product of two primitives is absolutely continuous. -/
lemma absolutelyContinuous_inner {p q : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hp : IntervalIntegrable p volume a b) (hq : IntervalIntegrable q volume a b) (c d : V) :
    AbsolutelyContinuousOnInterval
      (fun x => inner ℝ (c + ∫ r in a..x, p r) (d + ∫ r in a..x, q r)) a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_primitive_add hab hp c)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_primitive_add hab hq d)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a (left_mem_Icc.mpr hab))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD a (left_mem_Icc.mpr hab))
  set m : ℝ → ℝ := fun r => ‖p r‖ + ‖q r‖ with hm
  have hmi : IntervalIntegrable m volume a b := hp.norm.add hq.norm
  have hac := (hmi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc).const_mul
    (C + D)
  refine absolutelyContinuous_of_dist_le hac fun x hx y hy => ?_
  rw [uIcc_of_le hab] at hx hy
  have h1 := dist_primitive_le hp hmi (fun r => le_add_of_nonneg_right (norm_nonneg _)) c hx hy
  have h2 := dist_primitive_le hq hmi (fun r => le_add_of_nonneg_left (norm_nonneg _)) d hx hy
  set P := fun x => c + ∫ r in a..x, p r
  set Q := fun x => d + ∫ r in a..x, q r
  set R := fun x => ∫ r in a..x, m r
  have e1 : inner ℝ (P x) (Q x) - inner ℝ (P y) (Q y) =
      inner ℝ (P x) (Q x - Q y) + inner ℝ (P x - P y) (Q y) := by
    rw [inner_sub_right, inner_sub_left]; ring
  have e2 : dist ((C + D) * R x) ((C + D) * R y) = C * dist (R x) (R y) + dist (R x) (R y) * D := by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]; ring
  change dist (inner ℝ (P x) (Q x)) (inner ℝ (P y) (Q y)) ≤ dist ((C + D) * R x) ((C + D) * R y)
  rw [e2, dist_eq_norm, e1]
  change dist (P x) (P y) ≤ dist (R x) (R y) at h1
  change dist (Q x) (Q y) ≤ dist (R x) (R y) at h2
  rw [dist_eq_norm] at h1 h2
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul (hC x hx) h2 (norm_nonneg _) hC0)
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul h1 (hD y hy) (norm_nonneg _) dist_nonneg)

variable [CompleteSpace V]

/-- **Product rule** for two primitives. -/
theorem inner_primitives {p q : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hp : IntervalIntegrable p volume a b) (hq : IntervalIntegrable q volume a b) (c d : V) :
    inner ℝ (c + ∫ r in a..b, p r) (d + ∫ r in a..b, q r) - inner ℝ c d =
      ∫ r in a..b, (inner ℝ (c + ∫ s in a..r, p s) (q r) + inner ℝ (p r) (d + ∫ s in a..r, q s)) := by
  set k : ℝ → ℝ := fun r =>
    inner ℝ (c + ∫ s in a..r, p s) (q r) + inner ℝ (p r) (d + ∫ s in a..r, q s) with hk
  have hki : IntervalIntegrable k volume a b :=
    (intervalIntegrable_inner_right hab hq (continuousOn_primitive_add hab hp c)).add
      (intervalIntegrable_inner_left hab hp (continuousOn_primitive_add hab hq d))
  have hac := (absolutelyContinuous_inner hab hp hq c d).sub
    (hki.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
  obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hp.ae_hasDerivAt_integral, hq.ae_hasDerivAt_integral, hki.ae_hasDerivAt_integral]
      with x h1 h2 h3 hx
    have h4 := ((h1 hx a left_mem_uIcc).const_add c).inner ℝ ((h2 hx a left_mem_uIcc).const_add d)
    have h5 := h4.sub (h3 hx a left_mem_uIcc)
    rw [sub_self] at h5
    exact h5)
  have h1 : inner ℝ (c + ∫ r in a..a, p r) (d + ∫ r in a..a, q r) - ∫ r in a..a, k r = C :=
    hC a left_mem_uIcc
  have h2 : inner ℝ (c + ∫ r in a..b, p r) (d + ∫ r in a..b, q r) - ∫ r in a..b, k r = C :=
    hC b right_mem_uIcc
  simp only [intervalIntegral.integral_same, add_zero, sub_zero] at h1
  linarith

/-- Product rule for the quadratic form of a symmetric operator along a primitive. -/
theorem quadratic_primitive {z : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hz : IntervalIntegrable z volume a b) (c : V) (S : V →L[ℝ] V)
    (hS : ∀ x y, inner ℝ (S x) y = inner ℝ x (S y)) :
    inner ℝ (c + ∫ r in a..b, z r) (S (c + ∫ r in a..b, z r)) - inner ℝ c (S c) =
      ∫ r in a..b, 2 * inner ℝ (z r) (S (c + ∫ s in a..r, z s)) := by
  have hSz : IntervalIntegrable (fun r => S (z r)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hz ⊢
    exact S.integrable_comp hz
  have hcomm : ∀ x ∈ Icc a b, S (c + ∫ r in a..x, z r) = S c + ∫ r in a..x, S (z r) := by
    intro x hx
    rw [map_add, S.intervalIntegral_comp_comm]
    exact hz.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
  rw [hcomm b (right_mem_Icc.mpr hab), inner_primitives hab hz hSz c (S c)]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hab] at hr
  have e : inner ℝ (c + ∫ s in a..r, z s) (S (z r)) = inner ℝ (z r) (S (c + ∫ s in a..r, z s)) := by
    rw [← hS, real_inner_comm]
  rw [← hcomm r hr, e, two_mul]

end HardSphereFluctuations.Proofs.LionsTheorem
