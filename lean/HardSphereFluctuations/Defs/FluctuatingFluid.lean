-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
public import HardSphereFluctuations.Defs.KineticField
public import HardSphereFluctuations.Defs.RestFluid
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

/-!
# The fluctuating fluid around a moving background (Section 6)

This file writes down the objects of Theorem 6.1. The tests `H(ℙ w, φ)` of the kinetic field, the backward
equations (6.12)-(6.13), the covariance of the Gaussian solution `(U, Θ)` of (6.3)-(6.4), the space `𝓗₋₁₀` with
the norm (6.2), paths in `𝓗₋₁₀`, and the optimal coupling error of two path laws in (6.5).
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal
open MeasureTheory Set

/-! ### The background -/

/-- `F` is the solution `F_κ` of Theorem 4.1 on `[0, T]` for the fluid fields `(u, θ)`: a classical solution of
the Boltzmann equation with the initial density (4.3), bounded by a multiple of `√M`. For given data there is at
most one such solution on `[0, T]`, and for small `κ` it exists. -/
structure IsFluidBackground (κ T : ℝ) (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ)
    (F : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  classical : IsClassicalBoltzmannSolution κ T F
  initial : ∀ x v : Vec3, F 0 x v =
    unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)
  bounded : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F t x v| ≤ C * Real.sqrt (unitMaxwellian v)

/-! ### The tests -/

/-- The projection `ℙ w` of a vector field on solenoidal fields, by its Fourier transform:
`(ℙ w)(x) = (2π)⁻³ ∫ e^{i k·x} (ŵ(k) - k (k · ŵ(k)) / |k|²) dk`. -/
noncomputable def lerayField (w : Vec3 → Vec3) (x : Vec3) : Vec3 := fun a =>
  (2 * Real.pi) ^ (-(3 : ℝ)) *
    (∫ k : Vec3, Complex.exp (Complex.I * (dot3 k x : ℂ)) *
      transverseProjC k (vecFourierTransform3D w k) a).re

/-- The test `H(ℙ w, φ)(x, v) = v · (ℙ w)(x) + e(v) φ(x) / c` of the kinetic field. -/
noncomputable def hydroKineticTest (f : FluidTest) : Vec3 → Vec3 → ℝ := fun x v =>
  hydroTest (lerayField f.w x) (f.φ x) v

/-! ### The backward equations -/

/-- A time-dependent pair `(w, φ)` with the pressure `q` that enters the projection in (6.12). -/
structure BackwardPair where
  /-- The velocity test. -/
  w : ℝ → Vec3 → Vec3
  /-- The temperature test. -/
  φ : ℝ → Vec3 → ℝ
  /-- The pressure. -/
  q : ℝ → Vec3 → ℝ

/-- `z = (w, φ)` solves the backward equations (6.12)-(6.13) on `[0, t]` with the terminal value `(w₁, φ₁)`:
`-∂_s w = ν Δ w + ℙ{(u · ∇) w + (∇w)ᵀ u + θ ∇φ}`, `∇ · w = 0`, `-∂_s φ = D Δ φ + u · ∇φ`.
The projection is written with a pressure, `ℙ G = G + ∇q`. All fields are bounded with their first time derivative
in the spatial Sobolev norms of all orders. The pressure lies in `L²`, so it is determined for `t > 0`. For `t = 0` the
equations hold trivially at the only time, and only `w` and `φ` are determined. -/
structure IsBackwardFluid (ν D : ℝ) (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ) (t : ℝ)
    (w₁ : Vec3 → Vec3) (φ₁ : Vec3 → ℝ) (z : BackwardPair) : Prop where
  sobolev_w : ∀ i : Fin 3, IsSobolevCurve t (fun s x => z.w s x i)
  sobolev_φ : IsSobolevCurve t z.φ
  sobolev_q : IsSobolevCurve t z.q
  terminal_w : ∀ x : Vec3, z.w t x = w₁ x
  terminal_φ : ∀ x : Vec3, z.φ t x = φ₁ x
  divergence_free : ∀ s ∈ Icc 0 t, ∀ x : Vec3, ∑ i : Fin 3, gradScalar3D (fun y => z.w s y i) x i = 0
  velocity : ∀ s ∈ Icc 0 t, ∀ (x : Vec3) (i : Fin 3),
    HasDerivWithinAt (fun r => z.w r x i)
      (-(ν * laplacian3D (fun y => z.w s y i) x +
        ∑ j : Fin 3, u s x j * gradScalar3D (fun y => z.w s y i) x j +
        ∑ j : Fin 3, gradScalar3D (fun y => z.w s y j) x i * u s x j +
        θ s x * gradScalar3D (z.φ s) x i + gradScalar3D (z.q s) x i)) (Icc 0 t) s
  temperature : ∀ s ∈ Icc 0 t, ∀ x : Vec3,
    HasDerivWithinAt (fun r => z.φ r x)
      (-(D * laplacian3D (z.φ s) x + dot3 (u s x) (gradScalar3D (z.φ s) x))) (Icc 0 t) s

open Classical in
/-- The solution of (6.12)-(6.13) on `[0, t]` with the terminal value `(ℙ w, φ)`, or `0` if there is none. If `ν > 0`,
`D > 0` and `(u, θ)` is a strong solution of (4.2) on `[0, T]` with `0 ≤ t ≤ T`, it exists, and `w` and `φ` are unique on
`[0, t]` (`backward_fluid_wellposed`). -/
noncomputable def backwardFluid (ν D : ℝ) (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ) (t : ℝ)
    (f : FluidTest) : BackwardPair :=
  if h : ∃ z, IsBackwardFluid ν D u θ t (lerayField f.w) f.φ z then h.choose else ⟨0, 0, 0⟩

/-! ### The Gaussian solution of (6.3)-(6.4) -/

/-- Covariance of the initial fields tested with `(w₀, φ₀)`: independent spatial white noises of intensities `1`
and `1 / c`. The projection of the first one is already in `w₀`. -/
noncomputable def fluidInitialCov (a b : BackwardPair) : ℝ :=
  ∫ x : Vec3, (dot3 (a.w 0 x) (b.w 0 x) + 1 / thermalHeatCapacity * (a.φ 0 x * b.φ 0 x))

/-- The covariance density at the point `x` of the stress and heat-flux noises tested with `-∇w, -∇φ`. The stress
has the covariance `2ν (δ_{ik} δ_{jl} + δ_{il} δ_{jk} - (2/3) δ_{ij} δ_{kl})` and the heat flux `(2D/c) δ_{ij}`. -/
noncomputable def fluxNoiseIntegrand (ν D : ℝ) (a b : BackwardPair) (s : ℝ) (x : Vec3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, 2 * ν * isotropicRank4 i j k l *
      gradScalar3D (fun y => a.w s y i) x j * gradScalar3D (fun y => b.w s y k) x l) +
    ∑ i : Fin 3, ∑ j : Fin 3, 2 * D / thermalHeatCapacity * kroneckerDelta i j *
      gradScalar3D (a.φ s) x i * gradScalar3D (b.φ s) x j

/-- Covariance of the tested fields `U_t(w) + Θ_t(φ)` and `U_{t'}(w') + Θ_{t'}(φ')`: the initial fields are tested
with the backward solutions at time `0`, and the independent space-time white noises are integrated against
`-∇w, -∇φ` up to the smaller time. -/
noncomputable def fluidCov (ν D : ℝ) (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest) : ℝ :=
  fluidInitialCov (backwardFluid ν D u θ p.1 p.2) (backwardFluid ν D u θ q.1 q.2) +
    ∫ s in Ioo (0 : ℝ) (min p.1 q.1), ∫ x : Vec3,
      fluxNoiseIntegrand ν D (backwardFluid ν D u θ p.1 p.2) (backwardFluid ν D u θ q.1 q.2) s x

/-- `Y (t, (w, φ)) = U_t(w) + Θ_t(φ)` is the centered Gaussian solution of (6.3)-(6.4) on the times `0 ≤ t ≤ T`
around the background `(u, θ)`. -/
def IsFluctuatingFluid {Ω : Type*} [MeasurableSpace Ω] (ν D T : ℝ) (u : ℝ → Vec3 → Vec3)
    (θ : ℝ → Vec3 → ℝ) (μ : Measure Ω) (Y : ℝ × FluidTest → Ω → ℝ) : Prop :=
  IsCenteredGaussianFamily μ {p | p.1 ∈ Icc (0 : ℝ) T} (fluidCov ν D u θ) Y

/-! ### Hermite functions and the space `𝓗₋₁₀` -/

/-- The orthonormal Hermite function `(n! √π)^{-1/2} He_n(√2 x) e^{-x²/2}` on `ℝ`. -/
noncomputable def hermiteFn (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (n.factorial * Real.sqrt Real.pi))⁻¹ *
    Polynomial.aeval (Real.sqrt 2 * x) (Polynomial.hermite n) * Real.exp (-(x ^ 2) / 2)

/-- The scalar orthonormal Hermite basis `ψ_j(x) = ψ_{j₁}(x₁) ψ_{j₂}(x₂) ψ_{j₃}(x₃)` on `ℝ³`. -/
noncomputable def hermiteFn3 (j : Fin 3 → ℕ) (x : Vec3) : ℝ := ∏ i : Fin 3, hermiteFn (j i) (x i)

/-- The four components `(w₁, w₂, w₃, φ)` of a test. -/
noncomputable def FluidTest.component (f : FluidTest) (i : Fin 4) : SchwartzMap Vec3 ℝ :=
  Fin.snoc (α := fun _ => SchwartzMap Vec3 ℝ) f.vel f.temp i

/-- Hermite coefficient of a component of a test. -/
noncomputable def hermiteCoeff (f : FluidTest) (i : (Fin 3 → ℕ) × Fin 4) : ℝ :=
  ∫ x : Vec3, hermiteFn3 i.1 x * f.component i.2 x

/-- The Hilbert space `𝓗₋₁₀` of (6.2). An element stands for the four-component field `Y` with the coefficients
`Y_j = (1 + |j|)⁵ y_j` at `ψ_j`, where `y` is square summable. -/
abbrev HermiteNeg10 := lp (fun _ : (Fin 3 → ℕ) × Fin 4 => ℝ) 2

/-- The coefficient of the component `i.2` at `ψ_j`, `j = i.1`. -/
noncomputable def hermiteCoord (y : HermiteNeg10) (i : (Fin 3 → ℕ) × Fin 4) : ℝ :=
  (1 + ((i.1 0 + i.1 1 + i.1 2 : ℕ) : ℝ)) ^ 5 * y i

/-- The element `y` of `𝓗₋₁₀` as a distribution, tested with the pair `(w, φ)` of Schwartz functions. -/
noncomputable def testPairing (f : FluidTest) (y : HermiteNeg10) : ℝ :=
  ∑' i : (Fin 3 → ℕ) × Fin 4, hermiteCoord y i * hermiteCoeff f i

/-- `X` is a random path in `C([0, T], 𝓗₋₁₀)` for the field `Y`: at every time `t` and for every pair of
Schwartz tests `f` the distribution `X_t` tested with `f` is `Y (t, f)` almost surely. -/
def IsFieldPath {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : ℝ) (Y : ℝ × FluidTest → Ω → ℝ)
    (X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10)) : Prop :=
  AEMeasurable X μ ∧ ∀ (t : Icc (0 : ℝ) T) (f : FluidTest),
    (fun ω => testPairing f (X ω t)) =ᵐ[μ] Y ((t : ℝ), f)

/-- The projected momentum and temperature fields `U^κ_t(w) + Θ^κ_t(φ) = Z^κ_t(H(ℙ w, φ))` of Theorem 6.1. -/
noncomputable def hydroField {Ω : Type*} (Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ) : ℝ × FluidTest → Ω → ℝ :=
  fun p => Z (p.1, hydroKineticTest p.2)

/-! ### Couplings -/

/-- The optimal root mean square distance `inf (E ‖X - Y‖²)^{1/2}` of two laws `P` and `Q` on a normed space. The
infimum runs over all couplings, that is all joint laws with the marginals `P` and `Q`. On the path space
`C([0, T], 𝓗₋₁₀)` the norm is `sup_{t ≤ T} ‖X_t‖₋₁₀`. -/
noncomputable def couplingError {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (P Q : Measure E) :
    ℝ≥0∞ :=
  ⨅ (π : Measure (E × E)) (_ : π.map Prod.fst = P) (_ : π.map Prod.snd = Q),
    (∫⁻ p : E × E, ‖p.1 - p.2‖ₑ ^ 2 ∂π) ^ (1 / 2 : ℝ)

end HardSphereFluctuations
