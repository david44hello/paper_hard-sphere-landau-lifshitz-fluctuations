-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Measurable families of coercive forms

A family of bounded forms on a separable Hilbert space, measurable in time for fixed arguments, is
given by a family of operators. The operators map square integrable curves to square
integrable curves.
-/

namespace HardSphereFluctuations.Proofs.LionsTheorem

open MeasureTheory Set Filter Topology ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthonormal set in a separable space is countable. -/
lemma countable_of_orthonormal [TopologicalSpace.SeparableSpace V] {s : Set V}
    (hs : Orthonormal ℝ ((↑) : s → V)) : s.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun x : V => Metric.ball x (1 / 2)) ?_
    (fun _ _ => Metric.isOpen_ball) (fun x _ => ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  intro x hx y hy hxy
  refine Metric.ball_disjoint_ball ?_
  have h1 : inner ℝ x y = 0 := hs.2 (i := ⟨x, hx⟩) (j := ⟨y, hy⟩) (by simpa using hxy)
  have h2 : ‖x‖ = 1 := hs.1 ⟨x, hx⟩
  have h3 : ‖y‖ = 1 := hs.1 ⟨y, hy⟩
  have h4 : ‖x - y‖ ^ 2 = 2 := by rw [norm_sub_sq_real, h1, h2, h3]; norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

variable [CompleteSpace V]

/-- A weakly measurable curve in a separable Hilbert space is measurable. -/
lemma aestronglyMeasurable_of_inner [TopologicalSpace.SeparableSpace V] {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {g : α → V}
    (h : ∀ w : V, AEStronglyMeasurable (fun r => inner ℝ w (g r)) μ) :
    AEStronglyMeasurable g μ := by
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℝ V
  have hs : s.Countable := countable_of_orthonormal (by rw [← hb]; exact b.orthonormal)
  have := hs.to_subtype
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset s))
    (f := fun F r => ∑ i ∈ F, inner ℝ (b i) (g r) • b i) (fun F => ?_) (ae_of_all _ fun r => ?_)
  · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (h (b i)).smul_const (b i)
  · have h1 := b.hasSum_repr (g r)
    simp only [b.repr_apply_apply] at h1
    exact h1

/-- Bounded measurable operators `A r` with `α ‖u‖² ≤ ⟪A r u, u⟫ + ω ‖ι u‖²` on `[0, t]`. -/
structure CoerciveFamily (ι : V →L[ℝ] H) (t : ℝ) (A : ℝ → V →L[ℝ] V) (M α ω : ℝ) : Prop where
  pos : 0 < α
  nonneg : 0 ≤ M
  meas : ∀ v w : V, Measurable fun r => inner ℝ (A r v) w
  bound : ∀ r ∈ Icc (0 : ℝ) t, ∀ v : V, ‖A r v‖ ≤ M * ‖v‖
  coercive : ∀ r ∈ Icc (0 : ℝ) t, ∀ v : V, α * ‖v‖ ^ 2 ≤ inner ℝ (A r v) v + ω * ‖ι v‖ ^ 2

namespace CoerciveFamily

variable {ι : V →L[ℝ] H} {t : ℝ} {A : ℝ → V →L[ℝ] V} {M α ω : ℝ}

/-- The adjoint operators have the same bound. -/
lemma adjoint_bound (h : CoerciveFamily ι t A M α ω) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) (v : V) :
    ‖adjoint (A r) v‖ ≤ M * ‖v‖ := by
  refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [LinearIsometryEquiv.norm_map]
  exact opNorm_le_bound _ h.nonneg (h.bound r hr)

variable [TopologicalSpace.SeparableSpace V]

lemma aesm_apply_const (h : CoerciveFamily ι t A M α ω) (μ : Measure ℝ) (v : V) :
    AEStronglyMeasurable (fun r => A r v) μ :=
  aestronglyMeasurable_of_inner fun w => by
    simpa only [real_inner_comm] using (h.meas v w).aestronglyMeasurable

lemma aesm_adjoint_const (h : CoerciveFamily ι t A M α ω) (μ : Measure ℝ) (v : V) :
    AEStronglyMeasurable (fun r => adjoint (A r) v) μ :=
  aestronglyMeasurable_of_inner fun w => by
    simpa only [adjoint_inner_right] using (h.meas w v).aestronglyMeasurable

/-- The operators applied to a measurable curve. -/
lemma aesm_apply (h : CoerciveFamily ι t A M α ω) {μ : Measure ℝ} {u : ℝ → V}
    (hu : AEStronglyMeasurable u μ) : AEStronglyMeasurable (fun r => A r (u r)) μ :=
  aestronglyMeasurable_of_inner fun w => by
    simpa only [adjoint_inner_left] using (h.aesm_adjoint_const μ w).inner (𝕜 := ℝ) hu

lemma aesm_adjoint (h : CoerciveFamily ι t A M α ω) {μ : Measure ℝ} {u : ℝ → V}
    (hu : AEStronglyMeasurable u μ) : AEStronglyMeasurable (fun r => adjoint (A r) (u r)) μ :=
  aestronglyMeasurable_of_inner fun w => by
    simpa only [adjoint_inner_right] using (h.aesm_apply_const μ w).inner (𝕜 := ℝ) hu

/-- The operators map square integrable curves to square integrable curves. -/
lemma memLp_apply (h : CoerciveFamily ι t A M α ω) {u : ℝ → V}
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) :
    MemLp (fun r => A r (u r)) 2 (volume.restrict (Icc 0 t)) := by
  refine hu.of_le_mul (c := M) (h.aesm_apply hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr using h.bound r hr _

lemma memLp_adjoint (h : CoerciveFamily ι t A M α ω) {u : ℝ → V}
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) :
    MemLp (fun r => adjoint (A r) (u r)) 2 (volume.restrict (Icc 0 t)) := by
  refine hu.of_le_mul (c := M) (h.aesm_adjoint hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr using h.adjoint_bound hr _

/-- The operators are bounded on square integrable curves. -/
lemma eLpNorm_apply_le (h : CoerciveFamily ι t A M α ω) {u : ℝ → V}
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) :
    eLpNorm (fun r => A r (u r)) 2 (volume.restrict (Icc 0 t)) ≤
      ENNReal.ofReal M * eLpNorm u 2 (volume.restrict (Icc 0 t)) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h.aesm_apply hu.aestronglyMeasurable) ?_ 2
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr using h.bound r hr _

end CoerciveFamily

end HardSphereFluctuations.Proofs.LionsTheorem
