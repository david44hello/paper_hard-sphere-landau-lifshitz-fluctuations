-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.LionsTheorem.Primitives
public import HardSphereFluctuations.Proofs.LionsTheorem.Resolvents
import Mathlib.Tactic

@[expose] public section

/-!
# The energy identity in a Hilbert triple

Let `u` and `z` be square integrable with values in `V` and suppose `ι† ι u` is a primitive of `z`. Then
the square of the norm of `u` in `H` is a primitive of `2 ⟪z, u⟫`. The proof applies the
product rule to the regular curves `(ι† ι + ε)⁻¹ ι† ι u` and lets `ε` tend to zero.
-/

namespace HardSphereFluctuations.Proofs.LionsTheorem

open MeasureTheory Set Filter Topology ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ V] in
/-- A square integrable curve on an interval is integrable. -/
lemma intervalIntegrable_of_memLp {g : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hg : MemLp g 2 (volume.restrict (Icc a b))) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact hg.integrable one_le_two

omit [InnerProductSpace ℝ V] in
/-- The product of the norms of two square integrable curves is integrable. -/
lemma intervalIntegrable_norm_mul {g h : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hg : MemLp g 2 (volume.restrict (Icc a b))) (hh : MemLp h 2 (volume.restrict (Icc a b))) :
    IntervalIntegrable (fun r => ‖g r‖ * ‖h r‖) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact hg.norm.integrable_mul hh.norm

/-- The scalar product of two square integrable curves is integrable. -/
lemma intervalIntegrable_inner {g h : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hg : MemLp g 2 (volume.restrict (Icc a b))) (hh : MemLp h 2 (volume.restrict (Icc a b))) :
    IntervalIntegrable (fun r => inner ℝ (g r) (h r)) volume a b := by
  have h1 := intervalIntegrable_norm_mul hab hg hh
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at h1 ⊢
  exact h1.mono' (hg.aestronglyMeasurable.inner hh.aestronglyMeasurable)
    (ae_of_all _ fun r => norm_inner_le_norm _ _)

/-- Almost everywhere on a closed interval gives almost everywhere on the half-open one. -/
lemma ae_uIoc_of_ae_Icc {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ᵐ r ∂(volume.restrict (Icc a b)), P r) : ∀ᵐ r, r ∈ uIoc a b → P r := by
  rw [ae_restrict_iff' measurableSet_Icc] at h
  filter_upwards [h] with r hr h1
  rw [uIoc_of_le hab] at h1
  exact hr (Ioc_subset_Icc_self h1)

variable [CompleteSpace V] [CompleteSpace H]

/-- **Energy identity** on one interval. -/
theorem energy_identity (ι : V →L[ℝ] H) (hd : DenseRange ι) (hι : Function.Injective ι)
    {a b : ℝ} (hab : a ≤ b) {u z : ℝ → V} {y₁ y₂ : H}
    (hu : MemLp u 2 (volume.restrict (Icc a b))) (hz : MemLp z 2 (volume.restrict (Icc a b)))
    (hae : ∀ᵐ r ∂(volume.restrict (Icc a b)),
      adjoint ι (ι (u r)) = adjoint ι y₁ + ∫ s in a..r, z s)
    (hend : adjoint ι y₂ = adjoint ι y₁ + ∫ s in a..b, z s) :
    ‖y₂‖ ^ 2 - ‖y₁‖ ^ 2 = 2 * ∫ r in a..b, inner ℝ (z r) (u r) := by
  obtain ⟨S, hS, hb, hV, hH⟩ := exists_approximate_inverse ι hd hι
  have hzi := intervalIntegrable_of_memLp hab hz
  have key : ∀ n, inner ℝ y₂ (ι (S n (adjoint ι y₂))) - inner ℝ y₁ (ι (S n (adjoint ι y₁))) =
      ∫ r in a..b, 2 * inner ℝ (z r) (S n (adjoint ι (ι (u r)))) := by
    intro n
    have h1 := quadratic_primitive hab hzi (adjoint ι y₁) (S n) (hS n)
    rw [← hend, adjoint_inner_left, adjoint_inner_left] at h1
    rw [h1]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_uIoc_of_ae_Icc hab hae] with r hr h2
    rw [hr h2]
  have hL : Tendsto (fun n => inner ℝ y₂ (ι (S n (adjoint ι y₂))) -
      inner ℝ y₁ (ι (S n (adjoint ι y₁)))) atTop (𝓝 (‖y₂‖ ^ 2 - ‖y₁‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact (tendsto_const_nhds.inner (hH y₂)).sub (tendsto_const_nhds.inner (hH y₁))
  have hR : Tendsto (fun n => ∫ r in a..b, 2 * inner ℝ (z r) (S n (adjoint ι (ι (u r))))) atTop
      (𝓝 (∫ r in a..b, 2 * inner ℝ (z r) (u r))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun r => 4 * (‖z r‖ * ‖u r‖)) (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => ae_of_all _ fun r _ => ?_)
      ((intervalIntegrable_norm_mul hab hz hu).const_mul 4) (ae_of_all _ fun r _ => ?_)
    · rw [uIoc_of_le hab]
      have hm : AEStronglyMeasurable (fun r => 2 * inner ℝ (z r) (S n (adjoint ι (ι (u r)))))
          (volume.restrict (Icc a b)) :=
        (hz.aestronglyMeasurable.inner ((S n ∘L adjoint ι ∘L ι).continuous.comp_aestronglyMeasurable
          hu.aestronglyMeasurable)).const_mul 2
      exact hm.mono_set Ioc_subset_Icc_self
    · rw [norm_mul, Real.norm_of_nonneg zero_le_two]
      have h1 := norm_inner_le_norm (𝕜 := ℝ) (z r) (S n (adjoint ι (ι (u r))))
      have h2 := mul_le_mul_of_nonneg_left (hb n (u r)) (norm_nonneg (z r))
      linarith
    · exact (tendsto_const_nhds.inner (hV (u r))).const_mul 2
  rw [← intervalIntegral.integral_const_mul]
  exact tendsto_nhds_unique (hL.congr key) hR

end HardSphereFluctuations.Proofs.LionsTheorem
