-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.BulkField.Features
import HardSphereFluctuations.Proofs.BulkField.Limits
import HardSphereFluctuations.Proofs.BulkField.Covariance.Hilbert
import HardSphereFluctuations.Proofs.BulkField.Covariance.Noise
import HardSphereFluctuations.Proofs.BulkSpatialFourier

@[expose] public section

/-!
# The Gaussian solution around the gas at rest has the response representation (7.3)

The paper defines the solution by the backward tests `(w_s, φ_s)`. The proof of Theorem 7.1 uses one
two-sided stationary velocity and the response (7.3). Both have the same covariance.
-/

namespace HardSphereFluctuations.Proofs.BulkField

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology Set

/-- The gradient of the background temperature. -/
theorem gradScalar3D_restTemperature {D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) (x : Vec3) :
    gradScalar3D (restTemperature D b R s) x = restGrad D b R s x :=
  Cov.gradScalar3D_restTemperature' hD hb hbc hR hs x

/-- `P_k (θ ∇ψ)^ = - P_k (ψ ∇θ)^`, because `θ ∇ψ + ψ ∇θ` is a gradient. Here `ψ = e^{a Δ} φ`. -/
theorem transverse_source_eq {D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) {a : ℝ} (ha : 0 ≤ a)
    (φ : SchwartzMap Vec3 ℝ) {k : Vec3} (hk : k ≠ 0) (i : Fin 3) :
    transverseProjC k (vecFourierTransform3D
        (fun x => smul3 (restTemperature D b R s x) (gradScalar3D (heatEvol a (fun x => φ x)) x)) k) i =
      -transverseProjC k (vecFourierTransform3D (gradProbe (restGrad D b R s) a (fun x => φ x)) k) i :=
  Cov.transverse_source_eq' hD hb hbc hR hs a φ hk i

/-- The integrals in the covariance of the Gaussian solution converge. -/
theorem rest_fluid_cov_integrable_proof {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {p q : ℝ × FluidTest}
    (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    Integrable (restInitialIntegrand D ν (restTemperature D b R) p q) ∧
    (∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) (min p.1 q.1))),
      Integrable (restNoiseIntegrand D ν (restTemperature D b R) p q s)) ∧
    IntegrableOn (restNoiseDensity D ν (restTemperature D b R) p q)
      (Ioo (0 : ℝ) (min p.1 q.1)) :=
  Cov.rest_fluid_cov_integrable' hD hν hb hbc hR hp hq

/-- The covariance of the Gaussian solution is the inner product of the features. -/
theorem fluidG_restGrad_inner {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {p q : ℝ × FluidTest}
    (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    inner ℝ (fluidG D ν (restGrad D b R) 0 p) (fluidG D ν (restGrad D b R) 0 q) =
      restFluidCov D ν (restTemperature D b R) p q := by
  obtain ⟨M, _, hG⟩ := isGradField_restGrad hD hb hbc
  rw [Cov.fluidG_inner_eq hD hν hb hbc hR (hG R hR) hp hq,
    Cov.restFluidCov_eq hD hν hb hbc hR hp hq]

end HardSphereFluctuations.Proofs.BulkField
