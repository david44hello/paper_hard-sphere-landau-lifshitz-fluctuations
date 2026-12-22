-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
import HardSphereFluctuations.Proofs.BulkHeatAndPath
import HardSphereFluctuations.Proofs.BulkSpatialFourier
import HardSphereFluctuations.Proofs.BulkSpectra
import HardSphereFluctuations.Proofs.BulkField.Limits.Gradient
import HardSphereFluctuations.Proofs.BulkField.Limits.Increment
import HardSphereFluctuations.Proofs.BulkField.Limits.Response

@[expose] public section

/-!
# Increments and limits of the response (proof of Theorem 7.1)
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

/-- Increments of the response. The constant depends on the gradient only through its bound `M` and not on
the time shift `t₀`. -/
theorem driftG_increment_le {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) (hM : 0 ≤ M)
    (φ : SchwartzMap Vec3 ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : ℝ → Vec3 → Vec3, IsGradField M G → ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
        ‖driftG D ν G (fun x => φ x) t₀ t - driftG D ν G (fun x => φ x) t₀ s‖ ≤ C * |t - s| :=
  driftG_increment_le_proof hD hν hM φ

theorem velG_increment_le {ν : ℝ} (hν : 0 < ν) (f : FluidTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, ‖velG ν f.w t - velG ν f.w s‖ ^ 2 ≤ C * |t - s| :=
  velG_increment_le_proof hν f

theorem eqTempG_increment_le {D : ℝ} (hD : 0 < D) (φ : SchwartzMap Vec3 ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      ‖eqTempG D (fun x => φ x) t - eqTempG D (fun x => φ x) s‖ ^ 2 ≤ C * |t - s| :=
  eqTempG_increment_le_proof hD φ

/-- Increments of the tested field on `[0, T]`, uniform in the shift and in the gradient. -/
theorem fluidG_increment_le {D ν M T : ℝ} (hD : 0 < D) (hν : 0 < ν) (hM : 0 ≤ M) (_hT : 0 < T)
    {m : ℕ} (f : Fin m → FluidTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : ℝ → Vec3 → Vec3, IsGradField M G → ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
        ‖fluidG D ν G t₀ (t, f j) - fluidG D ν G t₀ (s, f j)‖ ^ 2 ≤ C * Real.sqrt |t - s| :=
  fluidG_increment_le_proof hD hν hM f

/-- The limit of the transient response when the gradients converge pointwise. -/
theorem driftG_tendsto {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) {ι : Type} {l : Filter ι}
    [l.IsCountablyGenerated] {G : ι → ℝ → Vec3 → Vec3} (hG : ∀ i, IsGradField M (G i)) (g : Vec3)
    (hlim : ∀ s : ℝ, 0 ≤ s → ∀ (x : Vec3) (a : Fin 3), Tendsto (fun i => G i s x a) l (𝓝 (g a)))
    (φ : SchwartzMap Vec3 ℝ) {t : ℝ} (_ht : 0 ≤ t) :
    Tendsto (fun i => driftG D ν (G i) (fun x => φ x) 0 t) l
      (𝓝 (driftG D ν (fun _ _ => g) (fun x => φ x) 0 t)) :=
  driftG_tendsto_proof hD hν hG g hlim φ t

/-- The late-time limit on tests of integral zero. -/
theorem driftG_tendsto_stationary {D ν M : ℝ} (hD : 0 < D) (hν : 0 < ν) {ι : Type} {l : Filter ι}
    [l.IsCountablyGenerated] {G : ι → ℝ → Vec3 → Vec3} (hG : ∀ i, IsGradField M (G i)) (g : Vec3)
    {t₀ : ι → ℝ} (_ht₀pos : ∀ i, 0 ≤ t₀ i) (ht₀ : Tendsto t₀ l atTop)
    (hlim : ∀ (u : ℝ) (x : Vec3) (a : Fin 3), Tendsto (fun i => G i (t₀ i + u) x a) l (𝓝 (g a)))
    (φ : SchwartzMap Vec3 ℝ) (hφ : ∫ x : Vec3, φ x = 0) {t : ℝ} (_ht : 0 ≤ t) :
    Tendsto (fun i => driftG D ν (G i) (fun x => φ x) (t₀ i) t) l
      (𝓝 (driftInfG D ν g (fun x => φ x) t)) :=
  driftG_tendsto_stationary_proof hD hν hG g ht₀ hlim φ hφ t

/-- The background gradients form a bounded family of continuous fields. -/
theorem isGradField_restGrad {D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → IsGradField M (restGrad D b R) :=
  isGradField_restGrad_proof hD hb hbc

/-- Pointwise limit of the background gradients along `R → ∞` with `t₀ / R² → α`. -/
theorem restGrad_tendsto {D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {R t₀ : ι → ℝ}
    (hR : Tendsto R l atTop) {α : ℝ} (hα : 0 ≤ α)
    (hrat : Tendsto (fun i => t₀ i / R i ^ 2) l (𝓝 α)) (u : ℝ) (x : Vec3) (a : Fin 3) :
    Tendsto (fun i => restGrad D b (R i) (t₀ i + u) x a) l
      (𝓝 (heatEvolvedGrad D α (gradScalar3D b) a)) :=
  restGrad_tendsto_proof hD hb hbc hR hα hrat u x a

end HardSphereFluctuations.Proofs.BulkField
