-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.FluidBulkInterfaces
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# The fluctuating fluid around a gas at rest (Sections 6 and 7)

Section 7 takes `u = 0` and `θ(s) = e^{D s Δ} θ₀` with `θ₀(x) = R b(x / R)`. This file writes down, for
this background, the centered Gaussian solution of (6.3)-(6.4) as the paper defines it: the
initial fields are tested with the backward solution `(w₀, φ₀)` of (6.12)-(6.13), and the independent
stress and heat-flux noises are integrated against `-∇w, -∇φ` on `[0, t]`. It also writes down the
covariances of the limit fields in Theorem 7.1 and Corollary 7.2.
-/

namespace HardSphereFluctuations

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

/-! ### Tests and Gaussian families -/

/-- A pair `(w, φ)` of a Schwartz vector test for the velocity and a Schwartz scalar test for the
temperature. The tested field is `U_t(w) + Θ_t(φ)`. -/
structure FluidTest where
  /-- The three components of the velocity test. -/
  vel : Fin 3 → SchwartzMap Vec3 ℝ
  /-- The temperature test. -/
  temp : SchwartzMap Vec3 ℝ

/-- The velocity test as a vector field on `ℝ³`. -/
noncomputable def FluidTest.w (f : FluidTest) : Vec3 → Vec3 := fun x a => f.vel a x

/-- The temperature test as a function on `ℝ³`. -/
noncomputable def FluidTest.φ (f : FluidTest) : Vec3 → ℝ := fun x => f.temp x

/-- The test `(0, φ)` that sees the temperature only. -/
noncomputable def FluidTest.ofTemp (φ : SchwartzMap Vec3 ℝ) : FluidTest := ⟨fun _ => 0, φ⟩

/-- `Y` is, on the index set `S`, a centered Gaussian family, and its covariance is the symmetric part
`(C(x, y) + C(y, x)) / 2` of `C`, so `C` itself if `C` is symmetric: every finite linear combination `∑ cᵢ Y(xᵢ)` has the
law `N(0, ∑ cᵢ cⱼ C(xᵢ, xⱼ))`. The definition uses `C` only through this quadratic form. -/
def IsCenteredGaussianFamily {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Set ι)
    (C : ι → ι → ℝ) (Y : ι → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → ι) (c : Fin n → ℝ), (∀ i, x i ∈ S) →
    ∃ v : ℝ≥0, (v : ℝ) = ∑ i : Fin n, ∑ j : Fin n, c i * c j * C (x i) (x j) ∧
      HasLaw (fun ω => ∑ i : Fin n, c i * Y (x i) ω) (gaussianReal 0 v) μ

/-- `X` is a version with continuous paths, on the time interval `[0, T]`, of the finite list of real
processes `Z j`. -/
def IsPathVersion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : ℝ) {m : ℕ}
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))]
    (Z : Fin m → ℝ → Ω → ℝ) (X : Ω → C(Set.Icc (0 : ℝ) T, Fin m → ℝ)) : Prop :=
  AEMeasurable X μ ∧ ∀ (j : Fin m) (t : Set.Icc (0 : ℝ) T), (fun ω => X ω t j) =ᵐ[μ] Z j t

/-! ### The background and the backward tests -/

/-- Heat evolution `e^{a Δ} f` on `ℝ³`, equal to `f` at `a = 0`. -/
noncomputable def heatEvol (a : ℝ) (f : Vec3 → ℝ) : Vec3 → ℝ :=
  if a ≤ 0 then f else heatConv3D a f

/-- The background temperature `θ(s) = e^{D s Δ} θ₀` with `θ₀(x) = R b(x / R)`. -/
noncomputable def restTemperature (D : ℝ) (b : Vec3 → ℝ) (R s : ℝ) : Vec3 → ℝ :=
  heatEvol (D * s) (fun x => R * b (smul3 R⁻¹ x))

/-- The backward temperature test `φ_s = e^{D (t - s) Δ} φ`, the solution of (6.13) for `u = 0`. -/
noncomputable def backwardTemp (D t : ℝ) (φ : Vec3 → ℝ) (s : ℝ) : Vec3 → ℝ :=
  heatEvol (D * (t - s)) φ

/-- The Fourier transform of the backward velocity test `w_s`, the solution of (6.12) for `u = 0`:
`-∂_s w = ν Δ w + P(θ ∇φ)` with `w_t = P w`, that is
`ŵ_s = e^{-ν |k|² (t - s)} P_k ŵ + ∫_s^t e^{-ν |k|² (r - s)} P_k (θ(r) ∇φ_r)^ dr`. -/
noncomputable def backwardVelHat (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (t : ℝ) (f : FluidTest)
    (s : ℝ) (k : Vec3) (a : Fin 3) : ℂ :=
  (Real.exp (-(ν * normSq3 k * (t - s))) : ℂ) * transverseProjC k (vecFourierTransform3D f.w k) a +
    ∫ r in Set.Ioo s t, (Real.exp (-(ν * normSq3 k * (r - s))) : ℂ) *
      transverseProjC k
        (vecFourierTransform3D
          (fun x => smul3 (θ r x) (gradScalar3D (backwardTemp D t f.φ r) x)) k) a

/-! ### The Gaussian solution of (6.3)-(6.4) for the background at rest -/

/-- Integrand in the wave vector `k` of the covariance of the initial fields. -/
noncomputable def restInitialIntegrand (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest)
    (k : Vec3) : ℝ :=
  (∑ a : Fin 3, backwardVelHat D ν θ p.1 p.2 0 k a *
      starRingEnd ℂ (backwardVelHat D ν θ q.1 q.2 0 k a)).re +
    (1 / thermalHeatCapacity) *
      (fourierTransform3D (backwardTemp D p.1 p.2.φ 0) k *
        starRingEnd ℂ (fourierTransform3D (backwardTemp D q.1 q.2.φ 0) k)).re

/-- Covariance of the initial fields tested with `(w₀, φ₀)`: white noises of intensities `1`
(projected on solenoidal fields) and `1 / c`. -/
noncomputable def restInitialCov (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, restInitialIntegrand D ν θ p q k

/-- Integrand in the wave vector `k` of the noise covariance at time `s`. The flux noises are tested
with `-∇w_s, -∇φ_s`. The stress has the covariance
`2ν (δ_{ik} δ_{jl} + δ_{il} δ_{jk} - (2/3) δ_{ij} δ_{kl})` and the heat flux `(2D/c) δ_{ij}`. -/
noncomputable def restNoiseIntegrand (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest) (s : ℝ)
    (k : Vec3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, ∑ i' : Fin 3, ∑ j' : Fin 3,
      ((2 * ν * isotropicRank4 i j i' j' : ℝ) : ℂ) *
        ((k j : ℂ) * backwardVelHat D ν θ p.1 p.2 s k i) *
        starRingEnd ℂ ((k j' : ℂ) * backwardVelHat D ν θ q.1 q.2 s k i')).re +
    (∑ i : Fin 3, ∑ j : Fin 3,
      ((2 * D / thermalHeatCapacity * kroneckerDelta i j : ℝ) : ℂ) *
        ((k i : ℂ) * fourierTransform3D (backwardTemp D p.1 p.2.φ s) k) *
        starRingEnd ℂ ((k j : ℂ) * fourierTransform3D (backwardTemp D q.1 q.2.φ s) k)).re

/-- Covariance density of the flux noises at time `s`. -/
noncomputable def restNoiseDensity (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest) (s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, restNoiseIntegrand D ν θ p q s k

/-- Covariance of the tested fields `U_t(w) + Θ_t(φ)` and `U_{t'}(w') + Θ_{t'}(φ')`. -/
noncomputable def restFluidCov (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest) : ℝ :=
  restInitialCov D ν θ p q + ∫ s in Set.Ioo (0 : ℝ) (min p.1 q.1), restNoiseDensity D ν θ p q s

/-- `Y (t, (w, φ)) = U_t(w) + Θ_t(φ)` is the centered Gaussian solution of (6.3)-(6.4), on times
`t ≥ 0`, for the background velocity `0` and the background temperature `θ`. -/
def IsRestFluidSolution {Ω : Type*} [MeasurableSpace Ω] (D ν : ℝ) (θ : ℝ → Vec3 → ℝ)
    (μ : Measure Ω) (Y : ℝ × FluidTest → Ω → ℝ) : Prop :=
  IsCenteredGaussianFamily μ {p | 0 ≤ p.1} (restFluidCov D ν θ) Y

/-! ### The limit fields of Section 7 -/

/-- `Re(φ̂ conj ψ̂)`. -/
noncomputable def testPairHat (φ ψ : Vec3 → ℝ) (k : Vec3) : ℝ :=
  (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re

/-- Covariance of the limit field for the constant gradient `g` (Theorem 7.1). The velocity has
the multiplier `P_k e^{-ν |k|² |t - s|}`. The temperature has the equilibrium part
`c⁻¹ e^{-D |k|² |t - s|}` and an excess with the spectral density (7.1). -/
noncomputable def transientCov (D ν : ℝ) (g : Vec3) (p q : ℝ × FluidTest) : ℝ :=
  solenoidalVelCrossCov ν p.2.w q.2.w p.1 q.1 +
    eqCrossCovFourier D (testPairHat p.2.φ q.2.φ) p.1 q.1 +
    excessCrossCovFourier D ν g (testPairHat p.2.φ q.2.φ) p.1 q.1 -
    velTempMixedCrossCov D ν g p.2.φ q.2.w p.1 q.1 -
    velTempMixedCrossCov D ν g q.2.φ p.2.w q.1 p.1

/-- Excess temperature covariance with the space-time spectral density `S^{ex}(k, ω)` of (7.2):
`(2π)^{-4} ∫∫ Re(φ̂ conj ψ̂)(k) cos(ω τ) S^{ex}(k, ω) dω dk` at the time lag `τ`. The density is even
in `ω`, so the sine part is zero. -/
noncomputable def stationaryExcessCov (D ν : ℝ) (g : Vec3) (φ ψ : Vec3 → ℝ) (τ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, testPairHat φ ψ k *
    ((2 * Real.pi)⁻¹ * ∫ ω : ℝ, Real.cos (ω * τ) * dynamicExcessSpectrum D ν k g ω)

/-- Covariance of the stationary excess temperature, tested with `φ` at time `t`, and the velocity,
tested with `w` at time `s`, up to the sign: `τ = t - s` and the response is integrated over all ages. -/
noncomputable def stationaryMixedCov (D ν : ℝ) (g : Vec3) (φ : Vec3 → ℝ) (w : Vec3 → Vec3)
    (τ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3,
    (fourierTransform3D φ k *
      ∑ a : Fin 3, (transverseProj k g a : ℂ) *
        starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) a)).re *
      ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(D * normSq3 k * r + ν * normSq3 k * |τ - r|))

/-- Covariance of the stationary limit field (Theorem 7.1) for the constant gradient `g`, on
temperature tests of integral zero. -/
noncomputable def stationaryCov (D ν : ℝ) (g : Vec3) (p q : ℝ × FluidTest) : ℝ :=
  solenoidalVelCrossCov ν p.2.w q.2.w p.1 q.1 +
    eqCrossCovFourier D (testPairHat p.2.φ q.2.φ) p.1 q.1 +
    stationaryExcessCov D ν g p.2.φ q.2.φ (p.1 - q.1) -
    stationaryMixedCov D ν g p.2.φ q.2.w (p.1 - q.1) -
    stationaryMixedCov D ν g q.2.φ p.2.w (q.1 - p.1)

/-- Tests whose temperature part has integral zero. -/
def FluidTest.MeanZero (f : FluidTest) : Prop := ∫ x : Vec3, f.φ x = 0

/-- `U` is the stationary solenoidal velocity field on all of `ℝ`, with values in `L²(Ω)`: a centered
Gaussian family with covariance multiplier `P_k e^{-ν |k|² |t - s|}`. -/
def IsStationaryVelocity {Ω : Type*} [MeasurableSpace Ω] (ν : ℝ) (μ : Measure Ω)
    (U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ) : Prop :=
  IsCenteredGaussianFamily μ {p : ℝ × (Vec3 → Vec3) | AdmissibleVecProbe p.2}
    (fun p q => solenoidalVelCrossCov ν p.2 q.2 p.1 q.1) (fun p ω => U p.1 p.2 ω)

/-- `X` is a continuous version on `[0, T]` of `t ↦ ∫_0^t U_{t-r}(g p_{D r}) dr` (Corollary 7.2),
where `p_{D r}` is the heat kernel and the integral is a Bochner integral in `L²(Ω)`. -/
def IsHeatResponse {Ω : Type*} [MeasurableSpace Ω] (D : ℝ) (g : Vec3) (μ : Measure Ω)
    (U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ) (T : ℝ)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T, ℝ))] (X : Ω → C(Set.Icc (0 : ℝ) T, ℝ)) : Prop :=
  AEMeasurable X μ ∧ ∀ t : Set.Icc (0 : ℝ) T,
    (fun ω => X ω t) =ᵐ[μ]
      (∫ r in Set.Ioo (0 : ℝ) (t : ℝ), U ((t : ℝ) - r) (fun x a => heatKernel3D (D * r) x * g a) :
        Lp ℝ 2 μ)

end HardSphereFluctuations
