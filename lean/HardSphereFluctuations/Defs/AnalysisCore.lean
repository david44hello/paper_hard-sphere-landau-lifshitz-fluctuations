-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace HardSphereFluctuations

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- A real Banach space as one object: the type together with its norm and its completeness. -/
structure BanachSpaceR where
  Carrier : Type
  [normedAddCommGroup : NormedAddCommGroup Carrier]
  [normedSpace : NormedSpace ℝ Carrier]
  [completeSpace : CompleteSpace Carrier]

attribute [instance] BanachSpaceR.normedAddCommGroup BanachSpaceR.normedSpace BanachSpaceR.completeSpace

/-- The Hilbert space `L²(ℝ³)` with the Lebesgue measure. -/
noncomputable abbrev L2Vec3 := MeasureTheory.Lp ℝ 2 (volume : Measure Vec3)

/-- An orthonormal basis of `N = span{1, v₁, v₂, v₃, e}` in `L²(M)`: `1`, the three components of `v`, and
`√(2/3) (e(v) + 1)`. The function `e + 1` is orthogonal to `1`, and `⟨(e + 1)²⟩ = 3/2`. -/
noncomputable def invBasis (i : Fin 5) (v : Vec3) : ℝ :=
  match i with
  | 0 => 1
  | 1 => v 0
  | 2 => v 1
  | 3 => v 2
  | 4 => Real.sqrt (2 / 3 : ℝ) * (energyMode v + 1)

/-- The index `3` of the temperature in `(U₁, U₂, U₃, Θ)`. -/
def tempCoord : Fin 4 := 3

/-- The Hermite coefficients `j ↦ (U_j, Θ_j)`, `j ∈ ℕ³`, of a field `(U, Θ)` with values in `ℝ³ × ℝ` (6.2). -/
abbrev HermiteState4 := (Fin 3 → ℕ) → (Fin 4 → ℝ)

/-- A function of time with values in the arrays of Hermite coefficients. No continuity is assumed here. -/
abbrev HermitePath4 := ℝ → HermiteState4

/-- The square `∑_{j ∈ ℕ³} (1 + |j|)^{-10} |x_j|²` of the norm (6.2) for the field `x = (U, Θ)`. -/
noncomputable def hermiteNormNeg10Sq (x : HermiteState4) : ℝ :=
  ∑' j : Fin 3 → ℕ, hermiteWeight10 j * ∑ c : Fin 4, (x j c) ^ 2

/-- The distance `‖x - y‖_{-10}` in the norm (6.2). -/
noncomputable def hermiteDistNeg10 (x y : HermiteState4) : ℝ :=
  Real.sqrt (hermiteNormNeg10Sq (fun j c => x j c - y j c))

/-- The path `X` lies in `C([0, T], H_{-10})`: for every `t` in `[0, T]` the sum in (6.2) for `X t` is finite, and `X` is
continuous on `[0, T]` in the distance `hermiteDistNeg10`. -/
def ContinuousOnH10 (T : ℝ) (X : HermitePath4) : Prop :=
  (∀ t ∈ Set.Icc 0 T, Summable (fun j : Fin 3 → ℕ =>
    hermiteWeight10 j * ∑ c : Fin 4, (X t j c) ^ 2)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ s ∈ Set.Icc 0 T, |s - t| < δ → hermiteDistNeg10 (X s) (X t) < ε)

/-- The constant `(2π)^{-1/2} e^{-3/2}` in a lower bound of the standard normal tail for `t ≥ 1`. The bound comes from the
interval `[t, t + 1/t]`. -/
noncomputable def stdNormalTailConst : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(3 : ℝ) / 2)

/-- The mean `E max_{i < m} |Z_i|` for `m` independent standard normal variables, as an integral over the product measure on
`ℝ^m`. It is zero for `m = 0`. -/
noncomputable def stdNormalMaxExpect (m : ℕ) : ℝ :=
  if h : 0 < m then
    ∫ x : Fin m → ℝ,
      (Finset.univ : Finset (Fin m)).sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h)) (fun i => |x i|)
      ∂(Measure.pi (fun _ : Fin m => gaussianReal 0 1))
  else 0

/-- The kernel `K_b(v, w)` of (3.3):
`(2 / (√(2π) r)) exp(-(b (v · n)² + (2 - b) (w · n)²)/4) - π r M(v)^{b/2} M(w)^{1 - b/2}` with `r = |v - w|` and
`n = (v - w) / r`. On the diagonal `v = w` it is set to zero. -/
noncomputable def carlemanKernel (b : ℝ) (v w : Vec3) : ℝ :=
  if v = w then 0
  else
    let r := norm3 (sub3 v w)
    let n := smul3 r⁻¹ (sub3 v w)
    (2 / (Real.sqrt (2 * Real.pi) * r)) *
      Real.exp (-((b * (dot3 v n) ^ 2 + (2 - b) * (dot3 w n) ^ 2) / 4)) -
    Real.pi * r * (unitMaxwellian v) ^ (b / 2) * (unitMaxwellian w) ^ (1 - b / 2)

/-- The part of `K_b(v, w)` with `|v| ≤ R` and `|w| ≤ R`. -/
noncomputable def carlemanKernelTrunc (b R : ℝ) (v w : Vec3) : ℝ :=
  if norm3 v ≤ R ∧ norm3 w ≤ R then carlemanKernel b v w else 0

/-- The rest of `K_b(v, w)`: zero for `|v| ≤ R` and `|w| ≤ R`, and `K_b(v, w)` otherwise. -/
noncomputable def carlemanKernelTail (b R : ℝ) (v w : Vec3) : ℝ :=
  carlemanKernel b v w - carlemanKernelTrunc b R v w

/-- The gradient `∇b(x)` of a function on `ℝ³`, given by the Fréchet derivative in the three coordinate directions. -/
noncomputable def gradScalar3D (b : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  fun i => fderiv ℝ b x (Pi.single i (1 : ℝ))

/-- The heat kernel `p_a(x) = (4π a)^{-3/2} exp(-|x|² / (4a))` on `ℝ³`, for `a > 0`. -/
noncomputable def heatKernel3D (a : ℝ) (x : Vec3) : ℝ :=
  (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * Real.exp (-(normSq3 x) / (4 * a))

/-- The rescaled test `φ_A(y) = A^{3/2} φ(√A y)` of Corollary 7.2. -/
noncomputable def phiRescaled3D (A : ℝ) (φ : Vec3 → ℝ) (y : Vec3) : ℝ :=
  A ^ ((3 : ℝ) / 2) * φ (smul3 (Real.sqrt A) y)

/-- The convolution `(p_a * f)(x) = ∫ p_a(x - y) f(y) dy` with the heat kernel. -/
noncomputable def heatConv3D (a : ℝ) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ∫ y : Vec3, heatKernel3D a (sub3 x y) * f y

/-- The unit sphere `S²` for the Euclidean norm of `ℝ³`. -/
abbrev UnitSphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The surface measure on `S²`. -/
noncomputable def sphereMeasure3 : Measure UnitSphere3 :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- The product measure `dv dv_* dω` on `ℝ³ × ℝ³ × S²`. -/
noncomputable def collisionMeasure3 : Measure (Vec3 × Vec3 × UnitSphere3) :=
  (volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereMeasure3)

/-- The integrand `B(v, v_*, ω) M(v) M(v_*) (Δh)²` of the collision form on `ℝ³ × ℝ³ × S²`. -/
noncomputable def collisionDirichletIntegrand (h : Vec3 → ℝ)
    (p : Vec3 × Vec3 × UnitSphere3) : ℝ :=
  let v := p.1
  let vStar := p.2.1
  let ω : Vec3 := WithLp.ofLp p.2.2.1
  max 0 (dot3 (sub3 v vStar) ω) * unitMaxwellian v * unitMaxwellian vStar *
    (pairDiff h v vStar ω) ^ 2

/-- The Fourier transform `φ̂(k) = ∫ e^{-i k · x} φ(x) dx` on `ℝ³`. -/
noncomputable def fourierTransform3D (φ : Vec3 → ℝ) (k : Vec3) : ℂ :=
  ∫ x : Vec3, Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)

/-- The Laplacian `Δf(x) = ∑ᵢ ∂ᵢ(∂ᵢ f)(x)` on `ℝ³`, given by Fréchet derivatives in the coordinate directions. -/
noncomputable def laplacian3D (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun z => gradScalar3D f z i) x (Pi.single i (1 : ℝ))

end HardSphereFluctuations
