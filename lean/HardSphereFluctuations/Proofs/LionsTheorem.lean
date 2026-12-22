-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.LionsTheorem.Existence
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Part2
import Mathlib.Tactic

@[expose] public section

/-!
# Lions' theorem for coercive forms in a Hilbert triple

Existence, uniqueness, continuity into `H` and the energy identity for `u' + a(τ; u, ·) = f` with
measurable bounded forms that satisfy a Gårding inequality.

The proof has four steps.
1. The energy identity holds for every weak solution (`energy_identity`): apply the product rule to
   `(ι† ι + ε)⁻¹ ι† ι u` and let `ε` tend to zero.
2. Gronwall's lemma bounds a solution by its data (`IsWeakSolution.estimate`), hence uniqueness.
3. Curves `x + ∫₀ p` solve the equation for a dense set of data (`exists_regularSource_near`), as a curve
   orthogonal to these data solves the adjoint equation backwards from zero.
4. The estimate carries existence from dense data to all data (`exists_isWeakSolution`).
-/

namespace HardSphereFluctuations.Proofs.LionsTheorem

open MeasureTheory Set Filter Topology ContinuousLinearMap
open HardSphereFluctuations.Lemma62

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The operator of a bounded form. -/
noncomputable def formOperator (b : V →L[ℝ] V →L[ℝ] ℝ) : V →L[ℝ] V :=
  InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) b

lemma inner_formOperator (b : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    inner ℝ (formOperator b v) w = b v w :=
  InnerProductSpace.continuousLinearMapOfBilin_apply (𝕜 := ℝ) b v w

/-- The vector of a functional. -/
noncomputable def rieszVector (φ : StrongDual ℝ V) : V := (InnerProductSpace.toDual ℝ V).symm φ

lemma inner_rieszVector (φ : StrongDual ℝ V) (w : V) : inner ℝ (rieszVector φ) w = φ w :=
  InnerProductSpace.toDual_symm_apply

omit [CompleteSpace H] in
/-- The operators of a measurable, bounded, coercive family of forms. -/
lemma coerciveFamily_formOperator {ι : V →L[ℝ] H} {t : ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {M α ω : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α) (hmeas : ∀ u w : V, Measurable fun τ => a τ u w)
    (hbound : ∀ τ ∈ Icc (0 : ℝ) t, ∀ u w : V, |a τ u w| ≤ M * ‖u‖ * ‖w‖)
    (hcoer : ∀ τ ∈ Icc (0 : ℝ) t, ∀ u : V, α * ‖u‖ ^ 2 ≤ a τ u u + ω * ‖ι u‖ ^ 2) :
    CoerciveFamily ι t (fun τ => formOperator (a τ)) M α ω where
  pos := hα
  nonneg := hM
  meas v w := by simpa only [inner_formOperator] using hmeas v w
  bound r hr v := by
    have h1 := (le_abs_self _).trans (hbound r hr v (formOperator (a r) v))
    rw [← inner_formOperator, real_inner_self_eq_norm_sq] at h1
    rcases (norm_nonneg (formOperator (a r) v)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by rw [← sq]; exact h1) h0
  coercive r hr v := by simpa only [inner_formOperator] using hcoer r hr v

/-- The vectors of a square integrable family of functionals. -/
lemma memLp_rieszVector {t : ℝ} {f : ℝ → StrongDual ℝ V}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) t))) :
    MemLp (fun r => rieszVector (f r)) 2 (volume.restrict (Icc (0 : ℝ) t)) :=
  hf.of_le ((InnerProductSpace.toDual ℝ V).symm.continuous.comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (ae_of_all _ fun r =>
      ((InnerProductSpace.toDual ℝ V).symm.norm_map (f r)).le)

section translation

variable [TopologicalSpace.SeparableSpace V] {ι : V →L[ℝ] H} {t : ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
  {f : ℝ → StrongDual ℝ V} {M α ω : ℝ}

omit [CompleteSpace H] in
/-- Testing the source of the operator equation with a square integrable curve. -/
lemma integral_inner_source (h : CoerciveFamily ι t (fun τ => formOperator (a τ)) M α ω)
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) t))) {u w : ℝ → V}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) t)))
    (hw : MemLp w 2 (volume.restrict (Icc (0 : ℝ) t)))
    {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) :
    ∫ r in τ₁..τ₂, inner ℝ (rieszVector (f r) - formOperator (a r) (u r)) (w r) =
      (∫ r in Icc τ₁ τ₂, f r (w r)) - ∫ r in Icc τ₁ τ₂, a r (u r) (w r) := by
  have hwi := memLp_sub hw h1 h2
  have i1 := intervalIntegrable_inner h12 (memLp_sub (memLp_rieszVector hf) h1 h2) hwi
  have i2 := intervalIntegrable_inner h12 (memLp_sub (h.memLp_apply hu) h1 h2) hwi
  simp only [inner_sub_left]
  rw [intervalIntegral.integral_sub i1 i2]
  simp only [inner_rieszVector, inner_formOperator]
  rw [intervalIntegral.integral_of_le h12, intervalIntegral.integral_of_le h12,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]

omit [CompleteSpace H] in
/-- Testing the source of the operator equation with a fixed vector. -/
lemma inner_integral_source (h : CoerciveFamily ι t (fun τ => formOperator (a τ)) M α ω)
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) t))) {u : ℝ → V}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) t))) (w : V)
    {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) :
    inner ℝ (∫ r in τ₁..τ₂, (rieszVector (f r) - formOperator (a r) (u r))) w =
      (∫ r in Icc τ₁ τ₂, f r w) - ∫ r in Icc τ₁ τ₂, a r (u r) w := by
  have hz := intervalIntegrable_of_memLp h12
    (memLp_sub ((memLp_rieszVector hf).sub (h.memLp_apply hu)) h1 h2)
  rw [← integral_inner_source h hf hu (memLp_const w) h1 h12 h2, real_inner_comm]
  have e := (innerSL ℝ w).intervalIntegral_comp_comm hz
  simp only [innerSL_apply_apply, Pi.sub_apply] at e
  rw [← e]
  simp only [real_inner_comm]

/-- A solution of the weak equation solves the operator equation. -/
lemma isWeakSolution_of_weakEquation (h : CoerciveFamily ι t (fun τ => formOperator (a τ)) M α ω)
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) t))) {u : ℝ → V} {y : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) t))) (hy : ContinuousOn y (Icc 0 t))
    (hc : ∀ᵐ τ ∂(volume.restrict (Icc (0 : ℝ) t)), ι (u τ) = y τ)
    (hweak : ∀ w : V, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
      inner ℝ (y τ₂) (ι w) - inner ℝ (y τ₁) (ι w) +
        ∫ r in Icc τ₁ τ₂, a r (u r) w = ∫ r in Icc τ₁ τ₂, f r w) :
    IsWeakSolution ι t (fun τ => formOperator (a τ)) (y 0) (fun r => rieszVector (f r)) u y := by
  refine ⟨hu, hy, hc, fun τ hτ => ext_inner_right ℝ fun w => ?_⟩
  rw [inner_add_left, inner_integral_source h hf hu w le_rfl hτ.1 hτ.2, adjoint_inner_left,
    adjoint_inner_left]
  linarith [hweak w 0 τ le_rfl hτ.1 hτ.2]

/-- A solution of the operator equation solves the weak equation. -/
lemma IsWeakSolution.weakEquation (h : CoerciveFamily ι t (fun τ => formOperator (a τ)) M α ω)
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) t))) {u : ℝ → V} {y : ℝ → H} {y₀ : H}
    (s : IsWeakSolution ι t (fun τ => formOperator (a τ)) y₀ (fun r => rieszVector (f r)) u y)
    (w : V) {τ₁ τ₂ : ℝ} (h1 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2 : τ₂ ≤ t) :
    inner ℝ (y τ₂) (ι w) - inner ℝ (y τ₁) (ι w) + ∫ r in Icc τ₁ τ₂, a r (u r) w =
      ∫ r in Icc τ₁ τ₂, f r w := by
  have e := s.eq_sub ((memLp_rieszVector hf).sub (h.memLp_apply s.memLp)) h1 h12 h2
  have e2 := congrArg (fun x => inner ℝ x w) e
  simp only [inner_add_left] at e2
  rw [inner_integral_source h hf s.memLp w h1 h12 h2, adjoint_inner_left, adjoint_inner_left] at e2
  linarith

end translation

/-- **Lions' theorem** for measurable coercive forms in a Hilbert triple. -/
theorem lions_triple_input : HardSphereFluctuations.Lemma62.Assembly.LionsTripleInput := by
  intro V H _ _ _ _ _ _ _ _ ι t a f hd hι ht hform hf
  obtain ⟨M, α, ω, hM, hα, hmeas, hbound, hcoer⟩ := hform
  have h := coerciveFamily_formOperator hM hα hmeas hbound hcoer
  have hF := memLp_rieszVector hf
  refine ⟨⟨hd, hι, ht, M, α, ω, hM, hα, hmeas, hbound, hcoer, hf, fun u₀ => ?_⟩⟩
  obtain ⟨u, y, s⟩ := exists_isWeakSolution h hd hι ht.le u₀ hF
  have hy0 := s.initial hd ht.le
  refine ⟨y, u, s.memLp, s.cont, hy0, s.compat, fun w τ₁ τ₂ h1 h12 h2 =>
    s.weakEquation h hf w h1 h12 h2, fun τ₁ τ₂ h1 h12 h2 => ?_, fun y' u' hu' hy' hy0' hc' hw' => ?_⟩
  · have e := s.energy h hd hι hF h1 h12 h2
    rw [integral_inner_source h hf s.memLp s.memLp h1 h12 h2] at e
    linarith
  · have s' := isWeakSolution_of_weakEquation h hf hu' hy' hc' hw'
    rw [hy0'] at s'
    exact s'.unique s h hd hι hF ht.le

end HardSphereFluctuations.Proofs.LionsTheorem
