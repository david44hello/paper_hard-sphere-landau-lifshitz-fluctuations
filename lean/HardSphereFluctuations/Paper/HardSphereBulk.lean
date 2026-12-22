-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Paper.BulkTheorems
public import HardSphereFluctuations.Paper.BackgroundTheorem

@[expose] public section

/-!
# Section 7 with the coefficients of the hard-sphere gas

The theorems of Section 7 hold for all `D, ν > 0`. The viscosity and the heat diffusivity of the hard-sphere
gas, defined through `L⁻¹`, are positive by `hard_sphere_coefficients`. So the theorems apply to the gas.
-/

namespace HardSphereFluctuations

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology

/-- The fields of Theorem 7.1 exist for the coefficients of the hard-sphere gas. -/
theorem hard_sphere_bulk_fields_exist {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) (g : Vec3) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℝ → ℝ × FluidTest → Ω → ℝ) (Ytr Yst : ℝ × FluidTest → Ω → ℝ),
      (∀ R, 0 < R → IsRestFluidSolution hardSphereDiffusivity hardSphereViscosity
        (restTemperature hardSphereDiffusivity b R) μ (Y R)) ∧
      IsCenteredGaussianFamily μ {p | 0 ≤ p.1}
        (transientCov hardSphereDiffusivity hardSphereViscosity g) Ytr ∧
      IsCenteredGaussianFamily μ {p | p.2.MeanZero}
        (stationaryCov hardSphereDiffusivity hardSphereViscosity g) Yst := by
  obtain ⟨-, -, -, hν, hD⟩ := hard_sphere_coefficients
  obtain ⟨Ω, mΩ, μ, hμ, Y, Ytr, Yst, h₁, h₂, h₃, -⟩ := bulk_fields_exist hD hν hb hbc g
  exact ⟨Ω, mΩ, μ, hμ, Y, Ytr, Yst, h₁, h₂, h₃⟩

/-- Corollary 7.2 for the coefficients of the hard-sphere gas and a constant gradient `g ≠ 0`: the variance of the
temperature tested with `φ` at time `t`, divided by `√t`, tends to `C_g |∫ φ|²` with `0 < C_g`. -/
theorem hard_sphere_variance_growth {g : Vec3} (hg : g ≠ 0)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℝ × FluidTest → Ω → ℝ)
    (hY : IsCenteredGaussianFamily μ {p | 0 ≤ p.1}
      (transientCov hardSphereDiffusivity hardSphereViscosity g) Y)
    (φ : SchwartzMap Vec3 ℝ) :
    0 < bulkVarianceConstant hardSphereDiffusivity hardSphereViscosity g ∧
    Tendsto (fun t : ℝ => (∫ ω, Y (t, FluidTest.ofTemp φ) ω ^ 2 ∂μ) / Real.sqrt t) atTop
      (𝓝 (bulkVarianceConstant hardSphereDiffusivity hardSphereViscosity g *
        (∫ x : Vec3, φ x) ^ 2)) := by
  obtain ⟨-, -, -, hν, hD⟩ := hard_sphere_coefficients
  obtain ⟨h₁, h₂, -⟩ := bulk_variance_growth hD hν hg μ Y hY φ
  exact ⟨h₁.1, h₂⟩

end HardSphereFluctuations
