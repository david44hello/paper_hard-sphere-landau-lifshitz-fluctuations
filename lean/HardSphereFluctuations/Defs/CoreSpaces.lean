-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace HardSphereFluctuations

open scoped BigOperators
open MeasureTheory

/-! ### Three-dimensional Euclidean and collision primitives (Sections 1, 3, 6, 7) -/

/-- Three-dimensional real vector representing position, velocity, or wave vector. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Euclidean inner product on `ℝ³`. -/
def dot3 (u v : Vec3) : ℝ := ∑ i : Fin 3, u i * v i

/-- Squared Euclidean norm `|v|²` on `ℝ³`. -/
def normSq3 (v : Vec3) : ℝ := dot3 v v

/-- Euclidean norm `|v|` on `ℝ³`. -/
noncomputable def norm3 (v : Vec3) : ℝ := Real.sqrt (normSq3 v)

/-- Vector addition on `ℝ³`. -/
def add3 (u v : Vec3) : Vec3 := fun i => u i + v i

/-- Vector subtraction on `ℝ³`. -/
def sub3 (u v : Vec3) : Vec3 := fun i => u i - v i

/-- Scalar multiplication on `ℝ³`. -/
def smul3 (c : ℝ) (v : Vec3) : Vec3 := fun i => c * v i

/-- Kronecker delta `δ_{ij}` on `Fin 3`. -/
def kroneckerDelta (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- Traceless symmetric isotropic rank-4 tensor
`δ_{ik} δ_{jl} + δ_{il} δ_{jk} - (2/3) δ_{ij} δ_{kl}` appearing in (3.2) and Theorem 6.1. -/
noncomputable def isotropicRank4 (i j k l : Fin 3) : ℝ :=
  kroneckerDelta i k * kroneckerDelta j l +
  kroneckerDelta i l * kroneckerDelta j k -
  (2 / 3 : ℝ) * kroneckerDelta i j * kroneckerDelta k l

/-- One-dimensional standard Gaussian density `(2π)^{-1/2} exp(-x²/2)`. -/
noncomputable def unitMaxwellian1D (x : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / 2)

/-- Three-dimensional unit Maxwellian `M(v) = (2π)^{-3/2} exp(-|v|²/2)`. -/
noncomputable def unitMaxwellian (v : Vec3) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 v) / 2)

/-- Gaussian expectation `∫ h(x) M₁(x) dx` in one dimension. -/
noncomputable def gaussianExpect1D (h : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, h x * unitMaxwellian1D x

/-- Gaussian expectation `⟨h⟩ = ∫ h(v) M(v) dv` in three dimensions via iterated Lebesgue integral. -/
noncomputable def gaussianExpect3D (h : Vec3 → ℝ) : ℝ :=
  ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]

/-- Energy collision invariant `e(v) = (|v|² - 5)/2` with `⟨e⟩ = -1` and `⟨e²⟩ = 5/2`. -/
noncomputable def energyMode (v : Vec3) : ℝ := (normSq3 v - 5) / 2

/-- Equilibrium thermal heat capacity `c = ⟨e²⟩ = 5/2`. -/
noncomputable def thermalHeatCapacity : ℝ := 5 / 2

/-- Polynomial velocity weight `m(v) = (1 + |v|²)^{1/2}`. -/
noncomputable def weightM (v : Vec3) : ℝ := Real.sqrt (1 + normSq3 v)

/-- Post-collision velocity `v' = v - [(v - v_*) · ω] ω`. -/
def postCollisionV (v vStar ω : Vec3) : Vec3 :=
  fun i => v i - dot3 (sub3 v vStar) ω * ω i

/-- Post-collision partner velocity `v_*' = v_* + [(v - v_*) · ω] ω`. -/
def postCollisionVStar (v vStar ω : Vec3) : Vec3 :=
  fun i => vStar i + dot3 (sub3 v vStar) ω * ω i

/-- Collision pair difference `Δh = h(v') + h(v_*') - h(v) - h(v_*)`. -/
def pairDiff (h : Vec3 → ℝ) (v vStar ω : Vec3) : ℝ :=
  h (postCollisionV v vStar ω) + h (postCollisionVStar v vStar ω) - h v - h vStar

/-- Collision invariant space `N = span{1, v₁, v₂, v₃, e}` parametrized by `(α, b, d)`. -/
noncomputable def collisionInvariant (α : ℝ) (b : Vec3) (d : ℝ) (v : Vec3) : ℝ :=
  α + dot3 b v + d * energyMode v

/-- Traceless stress polynomial `A_{ij}(v) = v_i v_j - (1/3) |v|² δ_{ij}`. -/
noncomputable def tracelessStress (v : Vec3) (i j : Fin 3) : ℝ :=
  v i * v j - (normSq3 v / 3) * kroneckerDelta i j

/-- Heat flux polynomial `J_i(v) = v_i e(v)`. -/
noncomputable def heatFluxMode (v : Vec3) (i : Fin 3) : ℝ :=
  v i * energyMode v

/-- Dual hydrodynamic velocity test `H(w, φ)(v) = v · w + e(v) φ / c`. -/
noncomputable def hydroTest (w : Vec3) (φ : ℝ) (v : Vec3) : ℝ :=
  dot3 v w + energyMode v * φ / thermalHeatCapacity

/-- Negative Hermite weight `(1 + |j|)^{-10}` for `j ∈ ℕ₀³` in (6.2). -/
noncomputable def hermiteWeight10 (j : Fin 3 → ℕ) : ℝ :=
  ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (10 : ℕ))⁻¹

/-- Second-order positive initial background factor `1 + κ a₀ + (1/2) κ² a₀²` in (4.3). -/
noncomputable def secondOrderFactor (κ a₀ : ℝ) : ℝ :=
  1 + κ * a₀ + (1 / 2 : ℝ) * κ ^ 2 * a₀ ^ 2

/-! ### Bulk spectral primitives (Section 7) -/

/-- Transverse projection `P_k g = g - ((k · g) / |k|²) k` orthogonal to `k ∈ ℝ³ \ {0}`. -/
noncomputable def transverseProj (k g : Vec3) : Vec3 :=
  fun i => g i - (dot3 k g / normSq3 k) * k i

/-- Transient excess temperature spectral time integral
`∫_0^t ∫_0^s exp(-D q (r + r') - ν q |(t - r) - (s - r')|) dr' dr`. -/
noncomputable def transientExcessKernel (D ν q t s : ℝ) : ℝ :=
  ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) s,
    Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))

/-- Transient excess temperature spectral density `S^{ex}_{t,s}(k)` in (7.1). -/
noncomputable def transientExcessSpectrum (D ν : ℝ) (k g : Vec3) (t s : ℝ) : ℝ :=
  normSq3 (transverseProj k g) * transientExcessKernel D ν (normSq3 k) t s

/-- Stationary equal-time double integral
`∫_0^∞ ∫_0^∞ exp(-D q (r + r') - ν q |r - r'|) dr' dr`. -/
noncomputable def stationaryEqualTimeKernel (D ν q : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), ∫ r' in Set.Ioi (0 : ℝ),
    Real.exp (-(D * q * (r + r') + ν * q * |r - r'|))

/-- Stationary equal-time excess temperature spectral density `S^{ex}(k)` in (7.2). -/
noncomputable def stationaryExcessSpectrum (D ν : ℝ) (k g : Vec3) : ℝ :=
  normSq3 (transverseProj k g) / (D * (D + ν) * (normSq3 k) ^ 2)

/-- Stationary space-time excess temperature spectral density `S^{ex}(k, ω)` in (7.2). -/
noncomputable def dynamicExcessSpectrum (D ν : ℝ) (k g : Vec3) (ω : ℝ) : ℝ :=
  2 * ν * normSq3 k * normSq3 (transverseProj k g) /
    ((ω ^ 2 + (ν * normSq3 k) ^ 2) * (ω ^ 2 + (D * normSq3 k) ^ 2))

end HardSphereFluctuations
