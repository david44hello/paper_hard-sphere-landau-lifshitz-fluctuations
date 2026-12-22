-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Lemma62.MildEstimates.Average
public import HardSphereFluctuations.Lemma62.MildEstimates.CollisionGrowth
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

@[expose] public section

/-!
# Sums of functions with Gaussian growth

A series of functions with summable growth constants has Gaussian growth, is jointly continuous, and
may be exchanged with the collision integral.
-/

namespace HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux

open scoped BigOperators
open MeasureTheory Set Filter Topology
open HardSphereFluctuations.Lemma62

lemma integral_count_nat {φ : ℕ → ℝ} (hφ : Summable φ) :
    ∫ n, φ n ∂(Measure.count : Measure ℕ) = ∑' n, φ n := by
  have hi : Integrable φ (Measure.count : Measure ℕ) := integrable_count_iff.mpr hφ.abs
  rw [integral_countable hi]
  simp [Measure.real]

section Growth

variable {b : ℝ} {a : ℕ → ℝ} {H : ℕ → Vec3 → Vec3 → ℝ}

lemma summable_of_bound (ha : Summable a) {φ : ℕ → ℝ} {c : ℝ} (h : ∀ n, |φ n| ≤ a n * c) :
    Summable φ :=
  Summable.of_norm_bounded (ha.mul_right c) h

/-- A series with summable growth constants has Gaussian growth. -/
lemma growth_tsum (ha : Summable a) (hH : ∀ n, HasGaussianGrowth b (a n) (H n)) :
    HasGaussianGrowth b (2 * ∑' n, a n) fun x v => ∑' n, H n x v := by
  have hi : Integrable a (Measure.count : Measure ℕ) := integrable_count_iff.mpr ha.abs
  have h1 := (growth_average (ν := (Measure.count : Measure ℕ)) (b := b) (H := H) hi
    (measurable_of_countable a) hH
    (measurable_from_prod_countable_right fun n => (hH n).continuous.measurable)
    (fun j => measurable_from_prod_countable_right fun n =>
      ((hH n).continuous_grad j).measurable)).1
  rw [integral_count_nat ha] at h1
  have h2 : (fun x v => ∑' n, H n x v) =
      fun x v => ∫ n, H n x v ∂(Measure.count : Measure ℕ) :=
    funext fun x => funext fun v =>
      (integral_count_nat (summable_of_bound ha fun n => (hH n).bound x v)).symm
  rwa [h2]

/-- Joint continuity of the sum on a space-time slab. -/
lemma continuousOn_tsum_growth {I : Set ℝ} (ha : Summable a) {h : ℕ → ℝ → Vec3 → Vec3 → ℝ}
    (hc : ∀ n, ContinuousOn (fun q : ℝ × Vec3 × Vec3 => h n q.1 q.2.1 q.2.2) (I ×ˢ univ))
    (hb : ∀ n, ∀ r ∈ I, ∀ x v, |h n r x v| ≤ a n * Real.exp (b * normSq3 v)) :
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => ∑' n, h n q.1 q.2.1 q.2.2) (I ×ˢ univ) := by
  intro q₀ hq₀
  have ha0 : ∀ n, 0 ≤ a n := fun n =>
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb n q₀.1 hq₀.1 0 0)) (Real.exp_pos _)
  have hE : Continuous fun q : ℝ × Vec3 × Vec3 => Real.exp (b * normSq3 q.2.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_nsq.comp (by fun_prop)))
  set R : ℝ := Real.exp (b * normSq3 q₀.2.2) + 1 with hR
  have hO : {q : ℝ × Vec3 × Vec3 | Real.exp (b * normSq3 q.2.2) < R} ∈ 𝓝 q₀ :=
    hE.continuousAt.eventually_lt_const (lt_add_one _)
  have h1 : ContinuousOn (fun q : ℝ × Vec3 × Vec3 => ∑' n, h n q.1 q.2.1 q.2.2)
      ((I ×ˢ univ) ∩ {q : ℝ × Vec3 × Vec3 | Real.exp (b * normSq3 q.2.2) < R}) := by
    refine continuousOn_tsum (fun n => (hc n).mono inter_subset_left) (ha.mul_right R)
      fun n q hq => ?_
    exact (hb n q.1 hq.1.1 q.2.1 q.2.2).trans
      (mul_le_mul_of_nonneg_left (le_of_lt hq.2) (ha0 n))
  exact (continuousWithinAt_inter hO).mp (h1 q₀ ⟨hq₀, mem_of_mem_nhds hO⟩)

end Growth

/-! ### Exchange of the sum and the collision integral -/

/-- Exchange of a sum and an integral under a product bound. -/
lemma hasSum_integral_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : ℕ → α → ℝ}
    {f : α → ℝ} {a : ℕ → ℝ} {g : α → ℝ} (ha : Summable a) (hg : Integrable g μ)
    (hm : ∀ n, AEStronglyMeasurable (φ n) μ) (hb : ∀ n, ∀ᵐ y ∂μ, |φ n y| ≤ a n * g y)
    (hs : ∀ᵐ y ∂μ, HasSum (fun n => φ n y) (f y)) :
    HasSum (fun n => ∫ y, φ n y ∂μ) (∫ y, f y ∂μ) := by
  refine hasSum_integral_of_dominated_convergence (fun n y => a n * g y) hm hb
    (ae_of_all _ fun y => ha.mul_right (g y)) ?_ hs
  simp only [tsum_mul_right]
  exact hg.const_mul _

section Exchange

variable {A b : ℝ} {a : ℕ → ℝ} {F : Vec3 → Vec3 → ℝ} {h : ℕ → Vec3 → Vec3 → ℝ}

lemma colK_eq (A b M : ℝ) (v w : Vec3) : colK A b M v w = M * colK A b 1 v w := by
  unfold colK
  ring

lemma colN_eq (A b M : ℝ) (v : Vec3) : colN A b M v = M * colN A b 1 v := by
  unfold colN
  ring

variable (ha : Summable a) (H : ∀ n, ColHyp A b (a n) F (h n))
include ha H

lemma hasSum_values (x v : Vec3) : HasSum (fun n => h n x v) (∑' n, h n x v) :=
  (summable_of_bound ha fun n => (H n).boundh x v).hasSum

lemma hasSum_colI (x v w : Vec3) (ω : UnitSphere3) :
    HasSum (fun n => colI F (h n) x v w ω) (colI F (fun y u => ∑' n, h n y u) x v w ω) := by
  have hs := hasSum_values ha H x
  exact ((((hs _).add (hs _)).sub (hs v)).sub (hs w)).mul_left _

lemma hasSum_colJ (x v w : Vec3) :
    HasSum (fun n => colJ F (h n) x v w) (colJ F (fun y u => ∑' n, h n y u) x v w) := by
  refine hasSum_integral_of_bound (μ := sphereMeasure3)
    (g := fun ω => collisionKernelB v w (WithLp.ofLp ω.1) * colK A b 1 v w) ha
    ((integrable_kernelB v w).mul_const _)
    (fun n => (integrable_colI (H n) x v w).aestronglyMeasurable)
    (fun n => ae_of_all _ fun ω => (abs_colI_le (H n) x v w ω).trans (le_of_eq ?_))
    (ae_of_all _ fun ω => hasSum_colI ha H x v w ω)
  rw [colK_eq]
  ring

/-- The collision operator acts term by term on the series. -/
lemma hasSum_adjointCollision (x v : Vec3) :
    HasSum (fun n => adjointCollision F (h n) x v)
      (adjointCollision F (fun y u => ∑' n, h n y u) x v) := by
  refine hasSum_integral_of_bound (μ := (volume : Measure Vec3))
    (g := fun w => colN A b 1 v * speedGauss w) ha (integrable_speedGauss.const_mul _)
    (fun n => (integrable_colJ (H n) x v).aestronglyMeasurable)
    (fun n => ae_of_all _ fun w => (abs_colJ_le (H n) x v w).trans (le_of_eq ?_))
    (ae_of_all _ fun w => hasSum_colJ ha H x v w)
  rw [colN_eq]
  ring

end Exchange

end HardSphereFluctuations.Lemma62.MildEvolution.MildEstimatesAux
