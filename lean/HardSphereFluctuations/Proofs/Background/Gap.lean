-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Background.CollisionBounds
import HardSphereFluctuations.Proofs.Background.Gap.Parseval
import HardSphereFluctuations.Proofs.Background.Gap.Scalar

@[expose] public section

/-!
# The spectral gap for functions with values in a Hilbert space
-/

namespace HardSphereFluctuations.Proofs.Background

open scoped BigOperators ZeroAtInfty
open MeasureTheory Set
open GapAux

/-- The scalar gap in the form used here: `∫ f 𝓛 f dv ≥ c₀ ∫ λ |𝒬 f|² dv` for continuous `f` with
`m⁴ f ∈ C₀(ℝ³)`. -/
theorem scalar_gap : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ F : VelY ℝ,
    Integrable (fun v => velFn F v * (collisionFreq v * velFn F v - kernelOp (velFn F) v)) ∧
    c₀ * normXlSq (fun v => velFn F v - invProj (velFn F) v) ≤
      ∫ v : Vec3, velFn F v * (collisionFreq v * velFn F v - kernelOp (velFn F) v) := by
  obtain ⟨c₀, hc₀, hgap⟩ := form_coercive
  obtain ⟨P, hP⟩ := invProj_on_Y (H := ℝ)
  refine ⟨c₀, hc₀, fun F => ⟨form_integrable F F, ?_⟩⟩
  have hQ : velFn (F - P F) = fun v => velFn F v - invProj (velFn F) v := by
    funext v
    rw [velFn_sub, hP]
  rw [form_reduce (hP F), ← hQ]
  exact hgap (F - P F) fun v => by rw [hQ]; exact proj_relFn_sub F v

/-- The spectral gap for `H`-valued functions, with the scalar constant. -/
theorem hilbert_gap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ F : VelY H,
    c₀ * normXlSq (fun v => velFn F v - invProj (velFn F) v) ≤
      ∫ v : Vec3, inner ℝ (velFn F v) (collisionFreq v • velFn F v - kernelOp (velFn F) v) := by
  obtain ⟨c₀, hc₀, hgap⟩ := scalar_gap
  obtain ⟨P, hP⟩ := invProj_on_Y (H := H)
  obtain ⟨K, hK, -⟩ := kernelOp_on_Y (H := H)
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
  have : Countable ι := countable_index b
  refine ⟨c₀, hc₀, fun F => ?_⟩
  have hQ : ∀ v, velFn (F - P F) v = velFn F v - invProj (velFn F) v := fun v => by
    rw [velFn_sub, hP]
  have hl : normXlSq (fun v => velFn F v - invProj (velFn F) v) =
      ∫ v : Vec3, collisionFreq v * inner ℝ (velFn (F - P F) v) (velFn (F - P F) v) := by
    simp only [normXlSq, real_inner_self_eq_norm_sq, hQ]
  have hr : (∫ v : Vec3, inner ℝ (velFn F v) (collisionFreq v • velFn F v - kernelOp (velFn F) v)) =
      (∫ v : Vec3, collisionFreq v * inner ℝ (velFn F v) (velFn F v)) -
        ∫ v : Vec3, inner ℝ (velFn F v) (velFn (K F) v) := by
    rw [← integral_sub (integrable_freq_inner_velFn F F) (integrable_inner_velFn F (K F))]
    simp only [inner_sub_right, inner_smul_right, hK]
  rw [hl, hr]
  refine hasSum_le (fun i => ?_) ((hasSum_freq_velFn b (F - P F) (F - P F)).mul_left c₀)
    ((hasSum_freq_velFn b F F).sub (hasSum_velFn b F (K F)))
  have h := (hgap (compY (b i) F)).2
  rw [form_integral] at h
  simp only [normXlSq, Real.norm_eq_abs, sq_abs, kernelOp_compY, invProj_compY] at h
  simp only [velFn_compY, hQ, hK, inner_sub_right] at h ⊢
  simpa only [← sq] using h

end HardSphereFluctuations.Proofs.Background
