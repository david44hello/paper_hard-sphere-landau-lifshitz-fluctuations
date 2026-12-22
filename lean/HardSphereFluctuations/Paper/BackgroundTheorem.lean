-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
import HardSphereFluctuations.Proofs.Background.Main
import HardSphereFluctuations.Proofs.Background.Uniform

@[expose] public section

/-!
# Theorem 4.1 for the hard-sphere Boltzmann equation itself

The statements concern the collision integral over `ℝ³ × S²`, the coefficients `ν` and `D` of the hard-sphere
gas, and any strong solution of the fluid system (4.2) on a closed interval `[0, T]`.
-/

namespace HardSphereFluctuations

open scoped ZeroAtInfty
open MeasureTheory Set

/-- Theorem 4.1. Let `(u, θ, p)` be a strong solution of (4.2) on `[0, T]` with the hard-sphere coefficients.
For every integer `s ≥ 5` there are `κ₀ > 0` and `C` such that for `0 < κ ≤ κ₀` the Boltzmann equation
(4.1) has a nonnegative classical solution `F = M + κ √M g` on `[0, T]` with the initial density (4.3). It
satisfies `m(v)⁴ ‖g(t, ·, v) - √M(v) a(t, ·, v)‖_{H^s} ≤ C κ` for all `t` and `v`, which is (4.4), and `m⁴ g` is a
continuous path in `C₀(ℝ³_v, H^s_x)`. -/
theorem background_theorem {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p)
    {s : ℕ} (hs : 5 ≤ s) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ F g : ℝ → Vec3 → Vec3 → ℝ,
      IsClassicalBoltzmannSolution κ T F ∧
      (∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F t x v) ∧
      (∀ x v : Vec3, F 0 x v =
        unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
      (∀ t ∈ Icc 0 T, ∀ x v : Vec3,
        F t x v = unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * g t x v) ∧
      (∀ t ∈ Icc 0 T, ∀ v : Vec3, ∃ r : Hs s,
        (∀ x : Vec3, r.eval x =
          g t x v - Real.sqrt (unitMaxwellian v) * hydroAmplitude (u t x) (θ t x) v) ∧
        weightM v ^ 4 * ‖r‖ ≤ C * κ) ∧
      ∃ G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs s)), ∀ (t : Icc (0 : ℝ) T) (x v : Vec3),
        (G t v).eval x = weightM v ^ 4 * g t x v :=
  Proofs.Background.background_theorem_proof hT hfluid hs

/-- The solution in Theorem 4.1 is unique among the classical solutions with a Gaussian bound
`|F| ≤ C √M`. So it does not depend on the Sobolev order `s`. -/
theorem background_unique {κ T C : ℝ} (hκ : 0 < κ) (hT : 0 < T) {F₁ F₂ : ℝ → Vec3 → Vec3 → ℝ}
    (h₁ : IsClassicalBoltzmannSolution κ T F₁) (h₂ : IsClassicalBoltzmannSolution κ T F₂)
    (hb₁ : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F₁ t x v| ≤ C * Real.sqrt (unitMaxwellian v))
    (hb₂ : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F₂ t x v| ≤ C * Real.sqrt (unitMaxwellian v))
    (h0 : ∀ x v : Vec3, F₁ 0 x v = F₂ 0 x v) :
    ∀ t ∈ Icc 0 T, ∀ x v : Vec3, F₁ t x v = F₂ t x v :=
  Proofs.Background.background_unique_proof hκ hT h₁ h₂ hb₁ hb₂ h0

/-- Theorem 4.1 with one solution for all Sobolev orders: for small `κ` there is one classical solution
`F = M + κ √M g` with the initial density (4.3), and for every integer `s ≥ 5` it satisfies the bound (4.4) and has
`m⁴ g` continuous in `C₀(ℝ³_v, H^s_x)`, as soon as `κ` is small depending on `s`. -/
theorem background_theorem_uniform {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ (κ₁ : ℝ) (F g : ℝ → ℝ → Vec3 → Vec3 → ℝ), 0 < κ₁ ∧
      (∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
        IsClassicalBoltzmannSolution κ T (F κ) ∧
        (∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F κ t x v) ∧
        (∀ x v : Vec3, F κ 0 x v =
          unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
        (∀ t ∈ Icc 0 T, ∀ x v : Vec3,
          F κ t x v = unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * g κ t x v)) ∧
      ∀ s : ℕ, 5 ≤ s → ∃ κ₀ C : ℝ, 0 < κ₀ ∧ κ₀ ≤ κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        (∀ t ∈ Icc 0 T, ∀ v : Vec3, ∃ r : Hs s,
          (∀ x : Vec3, r.eval x =
            g κ t x v - Real.sqrt (unitMaxwellian v) * hydroAmplitude (u t x) (θ t x) v) ∧
          weightM v ^ 4 * ‖r‖ ≤ C * κ) ∧
        ∃ G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs s)), ∀ (t : Icc (0 : ℝ) T) (x v : Vec3),
          (G t v).eval x = weightM v ^ 4 * g κ t x v :=
  Proofs.Background.background_theorem_uniform_proof hT hfluid

/-- The coefficients are well defined and positive: `L⁻¹` exists on the components of `A` and `J`, it is
unique up to null sets, and `ν > 0`, `D > 0`. -/
theorem hard_sphere_coefficients :
    (∀ i j : Fin 3, ∃ χ, IsLinearizedInverse χ (fun v => tracelessStress v i j)) ∧
    (∀ i : Fin 3, ∃ χ, IsLinearizedInverse χ (fun v => heatFluxMode v i)) ∧
    (∀ f χ₁ χ₂ : Vec3 → ℝ, IsLinearizedInverse χ₁ f → IsLinearizedInverse χ₂ f →
      χ₁ =ᵐ[volume] χ₂) ∧
    0 < hardSphereViscosity ∧ 0 < hardSphereDiffusivity :=
  Proofs.Background.hard_sphere_coefficients_proof

end HardSphereFluctuations
