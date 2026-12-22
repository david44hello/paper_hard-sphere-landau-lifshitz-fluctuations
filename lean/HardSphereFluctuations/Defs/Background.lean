-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.Sobolev
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

/-!
# The moving background (Section 4)

The hard-sphere Boltzmann equation (4.1) in fluid units, the coefficients (3.1), the strong solutions of the
fluid system (4.2), and the hydrodynamic amplitude `a = u · v + θ e`.
-/

namespace HardSphereFluctuations

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Set

/-! ### The collision integral and the Boltzmann equation -/

/-- Integrand of the hard-sphere collision integral `𝒞(F, F)(v)` over `(v_*, ω) ∈ ℝ³ × S²`:
`B (F(v') F(v_*') - F(v) F(v_*))`. -/
noncomputable def collisionIntegrand (F : Vec3 → ℝ) (v : Vec3) (p : Vec3 × UnitSphere3) : ℝ :=
  collisionKernelB v p.1 (WithLp.ofLp p.2.1) *
    (F (postCollisionV v p.1 (WithLp.ofLp p.2.1)) * F (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) -
      F v * F p.1)

/-- The hard-sphere collision integral `𝒞(F, F)(v) = ∫ B (F' F_*' - F F_*) dv_* dω`. -/
noncomputable def collisionIntegral (F : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ p : Vec3 × UnitSphere3, collisionIntegrand F v p ∂((volume : Measure Vec3).prod sphereMeasure3)

/-- `F(t, x, v)` is a classical solution on `[0, T]` of the Boltzmann equation (4.1)
`∂_t F + κ⁻¹ v · ∇_x F = κ⁻² 𝒞(F, F)`: `F` is continuous, it has continuous derivatives `Ft` in `t`
(one-sided at `0` and `T`) and `Fx` in `x`, the collision integral converges at every point, and the equation
holds at every point. -/
structure IsClassicalBoltzmannSolution (κ T : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × Vec3 × Vec3 => F q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ)
  integrable : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
    Integrable (collisionIntegrand (F t x) v) ((volume : Measure Vec3).prod sphereMeasure3)
  equation : ∃ (Ft : ℝ → Vec3 → Vec3 → ℝ) (Fx : ℝ → Vec3 → Vec3 → Vec3),
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => Ft q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => Fx q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) ∧
    ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      HasDerivWithinAt (fun r => F r x v) (Ft t x v) (Icc 0 T) t ∧
      HasFDerivAt (fun y => F t y v)
        (∑ i : Fin 3, Fx t x v i • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x ∧
      Ft t x v + κ⁻¹ * dot3 v (Fx t x v) = (κ ^ 2)⁻¹ * collisionIntegral (F t x) v

/-! ### The transport coefficients -/

/-- Integrand of the linearized collision operator, `-B M_* (h' + h_*' - h - h_*)`. -/
noncomputable def linearizedIntegrand (h : Vec3 → ℝ) (v : Vec3) (p : Vec3 × UnitSphere3) : ℝ :=
  -(collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
    pairDiff h v p.1 (WithLp.ofLp p.2.1))

/-- The linearized hard-sphere operator `L h = -∫ B M_* (h' + h_*' - h - h_*) dv_* dω` of Section 3. -/
noncomputable def linearizedCollision (h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ p : Vec3 × UnitSphere3, linearizedIntegrand h v p ∂((volume : Measure Vec3).prod sphereMeasure3)

/-- `χ = L⁻¹ f`: `χ` lies in the domain `λ χ ∈ L²(M)` of `L`, it is orthogonal to the collision invariants
in `L²(M)`, and `L χ = f` almost everywhere. Two such functions agree almost everywhere. -/
structure IsLinearizedInverse (χ f : Vec3 → ℝ) : Prop where
  memDomain : MemLp (fun v => collisionFreq v * Real.sqrt (unitMaxwellian v) * χ v) 2 volume
  orth : IsOrthToInvariants χ
  equation : ∀ᵐ v : Vec3, Integrable (linearizedIntegrand χ v) ((volume : Measure Vec3).prod sphereMeasure3) ∧
    linearizedCollision χ v = f v

open Classical in
/-- The inverse `L⁻¹ f` on the orthogonal complement of the collision invariants. -/
noncomputable def linearizedInverse (f : Vec3 → ℝ) : Vec3 → ℝ :=
  if h : ∃ χ, IsLinearizedInverse χ f then h.choose else 0

/-- Kinematic viscosity of the hard-sphere gas, `ν = (1/10) ⟨A : L⁻¹ A⟩` of (3.1). -/
noncomputable def hardSphereViscosity : ℝ :=
  (1 / 10 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, gaussianExpect3D (fun v =>
    tracelessStress v i j * linearizedInverse (fun w => tracelessStress w i j) v)

/-- Thermal diffusivity of the hard-sphere gas, `D = (1 / (3c)) ⟨J · L⁻¹ J⟩` of (3.1). -/
noncomputable def hardSphereDiffusivity : ℝ :=
  (1 / (3 * thermalHeatCapacity)) * ∑ i : Fin 3, gaussianExpect3D (fun v =>
    heatFluxMode v i * linearizedInverse (fun w => heatFluxMode w i) v)

/-! ### The fluid system -/

/-- The scalar field `f(t, x)` is, for every `n`, a continuously differentiable curve of functions in
`H^n(ℝ³)` on `[0, T]`. So `f` and `∂_t f` are bounded in all spatial Sobolev norms. -/
def IsSobolevCurve (T : ℝ) (f : ℝ → Vec3 → ℝ) : Prop :=
  ∀ n : ℕ, ∃ U : ℝ → Hs n, ContDiffOn ℝ 1 U (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, ∀ x : Vec3, (U t).eval x = f t x

/-- A strong solution `(u, θ, p)` on `[0, T]` of the fluid system (4.2),
`∂_t u + u · ∇u + ∇p = ν Δu`, `∇ · u = 0`, `∂_t θ + u · ∇θ = D Δθ`,
with smooth compactly supported data, bounded with its first time derivative in the spatial Sobolev norms of
all orders. The pressure lies in `L²`, so the equations determine it: it is the double Riesz
transform of `u ⊗ u`. -/
structure IsStrongFluidSolution (ν D T : ℝ) (u : ℝ → Vec3 → Vec3) (θ p : ℝ → Vec3 → ℝ) : Prop where
  smooth_velocity : ContDiff ℝ ∞ (u 0)
  compact_velocity : HasCompactSupport (u 0)
  smooth_temperature : ContDiff ℝ ∞ (θ 0)
  compact_temperature : HasCompactSupport (θ 0)
  sobolev_velocity : ∀ i : Fin 3, IsSobolevCurve T (fun t x => u t x i)
  sobolev_temperature : IsSobolevCurve T θ
  sobolev_pressure : IsSobolevCurve T p
  divergence_free : ∀ t ∈ Icc 0 T, ∀ x : Vec3, ∑ i : Fin 3, gradScalar3D (fun y => u t y i) x i = 0
  momentum : ∀ t ∈ Icc 0 T, ∀ (x : Vec3) (i : Fin 3),
    HasDerivWithinAt (fun r => u r x i)
      (ν * laplacian3D (fun y => u t y i) x - dot3 (u t x) (gradScalar3D (fun y => u t y i) x) -
        gradScalar3D (p t) x i) (Icc 0 T) t
  heat : ∀ t ∈ Icc 0 T, ∀ x : Vec3,
    HasDerivWithinAt (fun r => θ r x)
      (D * laplacian3D (θ t) x - dot3 (u t x) (gradScalar3D (θ t) x)) (Icc 0 T) t

/-- The hydrodynamic amplitude `a = u · v + θ e(v)`. -/
noncomputable def hydroAmplitude (u : Vec3) (θ : ℝ) (v : Vec3) : ℝ := dot3 u v + θ * energyMode v

end HardSphereFluctuations
