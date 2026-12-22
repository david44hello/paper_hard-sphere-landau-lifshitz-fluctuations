-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace HardSphereFluctuations

open scoped BigOperators
open MeasureTheory

/-! ### Vectors in `ℝ³`, the Maxwellian and collisions (Sections 1, 3, 6, 7) -/

/-- A vector in `ℝ³`: a position, a velocity or a wave vector. -/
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

/-- The product `R v` of a real `3 × 3` matrix and a vector. -/
def applyMat3 (R : Fin 3 → Fin 3 → ℝ) (v : Vec3) : Vec3 :=
  fun i => ∑ j : Fin 3, R i j * v j

/-- `R` is an orthogonal matrix: it preserves the inner product of `ℝ³`. -/
def IsOrthogonal3 (R : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ u v : Vec3, dot3 (applyMat3 R u) (applyMat3 R v) = dot3 u v

/-- Kronecker's `δ_{ij}` for `i, j` in `Fin 3`. -/
def kroneckerDelta (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- The tensor `δ_{ik} δ_{jl} + δ_{il} δ_{jk} - (2/3) δ_{ij} δ_{kl}` in (3.2) and Theorem 6.1. It is symmetric and traceless in
`(i, j)` and in `(k, l)`. -/
noncomputable def isotropicRank4 (i j k l : Fin 3) : ℝ :=
  kroneckerDelta i k * kroneckerDelta j l +
  kroneckerDelta i l * kroneckerDelta j k -
  (2 / 3 : ℝ) * kroneckerDelta i j * kroneckerDelta k l

/-- The standard Gaussian density `(2π)^{-1/2} exp(-x²/2)` on `ℝ`. -/
noncomputable def unitMaxwellian1D (x : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / 2)

/-- The unit Maxwellian `M(v) = (2π)^{-3/2} exp(-|v|²/2)` on `ℝ³`. -/
noncomputable def unitMaxwellian (v : Vec3) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 v) / 2)

/-- The Gaussian mean `∫ h(x) M₁(x) dx` in one dimension. -/
noncomputable def gaussianExpect1D (h : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, h x * unitMaxwellian1D x

/-- The Gaussian mean `⟨h⟩ = ∫ h(v) M(v) dv` in three dimensions, written as an iterated integral. -/
noncomputable def gaussianExpect3D (h : Vec3 → ℝ) : ℝ :=
  ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]

/-- The Lebesgue integral over `ℝ³`. -/
noncomputable def integral3D (f : Vec3 → ℝ) : ℝ :=
  ∫ k : Vec3, f k

/-- The energy invariant `e(v) = (|v|² - 5)/2`, with `⟨e⟩ = -1` and `⟨e²⟩ = 5/2`. -/
noncomputable def energyMode (v : Vec3) : ℝ := (normSq3 v - 5) / 2

/-- The heat capacity `c = ⟨e²⟩ = 5/2`. -/
noncomputable def thermalHeatCapacity : ℝ := 5 / 2

/-- The weight `m(v) = (1 + |v|²)^{1/2}`. -/
noncomputable def weightM (v : Vec3) : ℝ := Real.sqrt (1 + normSq3 v)

/-- The collision frequency `λ(v) = π ∫ |v - v_*| M(v_*) dv_*` of hard spheres (Section 3). -/
noncomputable def collisionFreq (v : Vec3) : ℝ :=
  Real.pi * gaussianExpect3D (fun vStar => norm3 (sub3 v vStar))

/-- The hard-sphere collision kernel `B(v, v_*, ω) = ((v - v_*) · ω)₊`. -/
noncomputable def collisionKernelB (v vStar ω : Vec3) : ℝ :=
  max 0 (dot3 (sub3 v vStar) ω)

/-- The velocity `v' = v - ((v - v_*) · ω) ω` after a collision. -/
def postCollisionV (v vStar ω : Vec3) : Vec3 :=
  fun i => v i - dot3 (sub3 v vStar) ω * ω i

/-- The velocity `v_*' = v_* + ((v - v_*) · ω) ω` of the other particle after a collision. -/
def postCollisionVStar (v vStar ω : Vec3) : Vec3 :=
  fun i => vStar i + dot3 (sub3 v vStar) ω * ω i

/-- The collision map `(v, v_*) ↦ (v', v_*')` for a fixed `ω`. It is its own inverse if `|ω| = 1`. -/
def collisionSwap (ω : Vec3) (p : Vec3 × Vec3) : Vec3 × Vec3 :=
  (postCollisionV p.1 p.2 ω, postCollisionVStar p.1 p.2 ω)

/-- The exchange `(v, v_*) ↦ (v_*, v)` of the two particles. -/
def particleExchange (p : Vec3 × Vec3) : Vec3 × Vec3 :=
  (p.2, p.1)

/-- The collision difference `Δh = h(v') + h(v_*') - h(v) - h(v_*)`. -/
def pairDiff (h : Vec3 → ℝ) (v vStar ω : Vec3) : ℝ :=
  h (postCollisionV v vStar ω) + h (postCollisionVStar v vStar ω) - h v - h vStar

/-- The collision invariant `α + b · v + d e(v)`. These functions form the space `N = span{1, v₁, v₂, v₃, e}`. -/
noncomputable def collisionInvariant (α : ℝ) (b : Vec3) (d : ℝ) (v : Vec3) : ℝ :=
  α + dot3 b v + d * energyMode v

/-- `f` is orthogonal to `N = span{1, v₁, v₂, v₃, e}`: `⟨f h⟩ = 0` for every `h ∈ N`. -/
def IsOrthToInvariants (f : Vec3 → ℝ) : Prop :=
  ∀ α d : ℝ, ∀ b : Vec3,
    gaussianExpect3D (fun v => f v * collisionInvariant α b d v) = 0

/-- The stress polynomial `A_{ij}(v) = v_i v_j - (1/3) |v|² δ_{ij}`. -/
noncomputable def tracelessStress (v : Vec3) (i j : Fin 3) : ℝ :=
  v i * v j - (normSq3 v / 3) * kroneckerDelta i j

/-- The heat-flux polynomial `J_i(v) = v_i e(v)`. -/
noncomputable def heatFluxMode (v : Vec3) (i : Fin 3) : ℝ :=
  v i * energyMode v

/-- The hydrodynamic test `H(w, φ)(v) = v · w + e(v) φ / c`. -/
noncomputable def hydroTest (w : Vec3) (φ : ℝ) (v : Vec3) : ℝ :=
  dot3 v w + energyMode v * φ / thermalHeatCapacity

/-- The weight `(1 + |j|)^{-10}`, `j ∈ ℕ³`, in the norm (6.2). -/
noncomputable def hermiteWeight10 (j : Fin 3 → ℕ) : ℝ :=
  ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (10 : ℕ))⁻¹

/-- The factor `1 + κ a₀ + (1/2) κ² a₀²` in the initial density (4.3). -/
noncomputable def secondOrderFactor (κ a₀ : ℝ) : ℝ :=
  1 + κ * a₀ + (1 / 2 : ℝ) * κ ^ 2 * a₀ ^ 2

/-- The sum of the ratios of boundary to volume in Section 2.1 (Lemma 2.2), for a product of ordered time simplexes of length
`τ` and dimensions `a i`, and of `p` balls of radius `R ε` with the relative velocities `relVel j`. -/
noncomputable def incomingBoundaryWeightRatio
    (τ R ε : ℝ) {m p : ℕ} (a : Fin m → ℕ) (relVel : Fin p → Vec3) : ℝ :=
  (∑ i : Fin m, (a i : ℝ) / τ) +
    ∑ j : Fin p, 3 * norm3 (relVel j) / (4 * R * ε)

/-! ### Spectral densities and Gaussian quantities of Section 7 -/

/-- The projection `P_k g = g - ((k · g) / |k|²) k` onto the plane orthogonal to `k ≠ 0`. -/
noncomputable def transverseProj (k g : Vec3) : Vec3 :=
  fun i => g i - (dot3 k g / normSq3 k) * k i

/-- The time integral `∫_0^t ∫_0^s exp(-D q (r + r') - ν q |(t - r) - (s - r')|) dr' dr` in (7.1), with `q = |k|²`. -/
noncomputable def transientExcessKernel (D ν q t s : ℝ) : ℝ :=
  ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) s,
    Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))

/-- The spectral density `S^{ex}_{t,s}(k)` of the excess temperature in (7.1). -/
noncomputable def transientExcessSpectrum (D ν : ℝ) (k g : Vec3) (t s : ℝ) : ℝ :=
  normSq3 (transverseProj k g) * transientExcessKernel D ν (normSq3 k) t s

/-- The time integral `∫_0^∞ ∫_0^∞ exp(-D q (r + r') - ν q |r - r'|) dr' dr` for the stationary field at equal times. -/
noncomputable def stationaryEqualTimeKernel (D ν q : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), ∫ r' in Set.Ioi (0 : ℝ),
    Real.exp (-(D * q * (r + r') + ν * q * |r - r'|))

/-- The spectral density `S^{ex}(k) = |P_k g|² / (D (D + ν) |k|⁴)` of the stationary excess at equal times in (7.2). -/
noncomputable def stationaryExcessSpectrum (D ν : ℝ) (k g : Vec3) : ℝ :=
  normSq3 (transverseProj k g) / (D * (D + ν) * (normSq3 k) ^ 2)

/-- The space-time spectral density `S^{ex}(k, ω)` of the stationary excess in (7.2). -/
noncomputable def dynamicExcessSpectrum (D ν : ℝ) (k g : Vec3) (ω : ℝ) : ℝ :=
  2 * ν * normSq3 k * normSq3 (transverseProj k g) /
    ((ω ^ 2 + (ν * normSq3 k) ^ 2) * (ω ^ 2 + (D * normSq3 k) ^ 2))

/-- The constant `C_g = (2π)^{-3} ∫ S^{ex}_{1,1}(k) dk` of Corollary 7.2. -/
noncomputable def bulkVarianceConstant (D ν : ℝ) (g : Vec3) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * integral3D (fun k => transientExcessSpectrum D ν k g 1 1)

/-- The gradient `g_α = (e^{D α Δ} ∇b)(0)` of Theorem 7.1. It is `∇b(0)` for `α ≤ 0`. -/
noncomputable def heatEvolvedGrad (D α : ℝ) (gradB : Vec3 → Vec3) : Vec3 :=
  if α ≤ 0 then gradB 0
  else fun i =>
    (4 * Real.pi * D * α) ^ (-(3 : ℝ) / 2) *
      integral3D (fun y => Real.exp (-(normSq3 y) / (4 * D * α)) * gradB y i)

/-- The equilibrium variance `‖φ‖² / c = (1/c) (2π)^{-3} ∫ |φ̂(k)|² dk` of the temperature tested with `φ`, as a function of
`phiHatSq = |φ̂|²`. It is `2/5` for `φ` of norm one in `L²(ℝ³)`. -/
noncomputable def eqVarianceFourier (phiHatSq : Vec3 → ℝ) : ℝ :=
  (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) * integral3D phiHatSq

/-- The largest increment `max_{0 ≤ k < ⌊T/ℓ⌋} |f((k + 1) ℓ) - f(k ℓ)|` over the disjoint intervals of length `ℓ` (Section 6.5).
It is zero if `⌊T/ℓ⌋ = 0`. -/
noncomputable def maxAbsInc (T ℓ : ℝ) (f : ℝ → ℝ) : ℝ :=
  if h : 0 < Nat.floor (T / ℓ) then
    (Finset.range (Nat.floor (T / ℓ))).sup'
      (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt h))
      (fun k => |f (((k : ℝ) + 1) * ℓ) - f ((k : ℝ) * ℓ)|)
  else 0

/-- The variance `(2π)^{-3} ∫ |φ̂(k)|² S^{ex}_{t,t}(k) dk` of the excess temperature tested with `φ` at time `t` (Section 7), as a
function of `phiHatSq = |φ̂|²`. -/
noncomputable def excessVarianceFourier (D ν : ℝ) (g : Vec3) (phiHatSq : Vec3 → ℝ) (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) *
    integral3D (fun k => phiHatSq k * transientExcessSpectrum D ν k g t t)

/-- The probability `P(|X| ≤ M) = ∫_{-M}^{M} (2π v)^{-1/2} exp(-x²/(2v)) dx` for `X` of law `N(0, v)`, `v > 0`. -/
noncomputable def centeredGaussianBallProb (v M : ℝ) : ℝ :=
  ∫ x in Set.Icc (-M) M,
    (2 * Real.pi * v) ^ (-(1 : ℝ) / 2) * Real.exp (-(x ^ 2) / (2 * v))

end HardSphereFluctuations
