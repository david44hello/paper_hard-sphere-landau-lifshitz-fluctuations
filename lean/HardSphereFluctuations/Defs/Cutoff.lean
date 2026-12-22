-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background

@[expose] public section

/-!
# The spatial cutoff of the background (Section 5)

The cutoff `ρ_R(x) = ρ(x / R)`, and the properties of the background `F` that the comparison of the solution with
the datum `ρ_R F(0)` and `ρ_R F` uses.
-/

namespace HardSphereFluctuations

open scoped ContDiff
open Set

/-- The cutoff `ρ` of Section 5: smooth, between `0` and `1`, equal to `1` on the unit ball and to `0` outside the
ball of radius two. -/
structure IsCutoffProfile (ρ : Vec3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  nonneg : ∀ x : Vec3, 0 ≤ ρ x
  le_one : ∀ x : Vec3, ρ x ≤ 1
  eq_one : ∀ x : Vec3, norm3 x ≤ 1 → ρ x = 1
  eq_zero : ∀ x : Vec3, 2 ≤ norm3 x → ρ x = 0

/-- The rescaled cutoff `ρ_R(x) = ρ(x / R)`. -/
noncomputable def cutoffAt (ρ : Vec3 → ℝ) (R : ℝ) (x : Vec3) : ℝ := ρ (R⁻¹ • x)

/-- `F` is a nonnegative classical solution of (4.1) on `[0, T]` with `|F| ≤ A √M` and `|∂_{x_j} F| ≤ A √M`, and
`F → M` as `|x| → ∞`, uniformly in `t` and in `v` with the weight `1/√M`. -/
structure IsDecayingBackground (κ T A : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  solution : IsClassicalBoltzmannSolution κ T F
  nonneg : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F t x v
  bound : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F t x v| ≤ A * Real.sqrt (unitMaxwellian v)
  grad_bound : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, ∀ j : Fin 3,
    |gradScalar3D (fun y => F t y v) x j| ≤ A * Real.sqrt (unitMaxwellian v)
  decay : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ t ∈ Icc 0 T, ∀ x : Vec3, R₀ ≤ norm3 x → ∀ v : Vec3,
    |F t x v - unitMaxwellian v| ≤ ε * Real.sqrt (unitMaxwellian v)

end HardSphereFluctuations
