-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Order.Cadlag

/-! # Hard spheres, Landau--Lifshitz fluid noise and giant temperature fluctuations: six compared statements

Theorems of the paper *Newtonian Hard Spheres Generate Landau--Lifshitz Fluid Noise and Giant Temperature Fluctuations*,
with all their definitions. The file imports only Mathlib. The proofs are in the library.

* `particles_to_fluid` goes from the moving hard spheres to the fluctuating fluid (Proposition 5.1, then Theorem 6.1).
  It takes 13 published results as hypotheses. They are defined below as **Published result 1** to **13**.
* The other five theorems take no published result as a hypothesis: `rest_isStrongFluidSolution` and `rest_fluidCov` for
  the gas at rest, `bulk_transient_limit` (Theorem 7.1, first part), `bulk_variance_growth` (Corollary 7.2) and
  `hard_sphere_coefficients` (the viscosity and the heat diffusivity are positive).

[O] is the preprint "Hard-sphere fluctuations on the regular Boltzmann lifespan" (September 23, 2026). [DHM] is Deng,
Hani, Ma, arXiv:2408.07818v3. Numbers without a source are those of the paper. The definitions are copies of those in
`HardSphereFluctuations/Defs/`. The lines `local instance ..._proof_N` state small facts such as `2 ≤ 1 + 1` under the
names that Lean gives them there. So both copies agree term by term, and the comparator checks this. -/

@[expose] public noncomputable section
namespace HardSphereFluctuations
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter
/-! ## Vectors in `ℝ³` (`Defs/CoreSpaces.lean`) -/
/-- A vector in `ℝ³`. -/ abbrev Vec3 := Fin 3 → ℝ
/-- The inner product `u · v`. -/ def dot3 (u v : Vec3) : ℝ := ∑ i : Fin 3, u i * v i
/-- `|v|²`. -/ def normSq3 (v : Vec3) : ℝ := dot3 v v
/-- `|v|`. -/ def norm3 (v : Vec3) : ℝ := Real.sqrt (normSq3 v)
/-- `u - v`. -/ def sub3 (u v : Vec3) : Vec3 := fun i => u i - v i
/-- `c v`. -/ def smul3 (c : ℝ) (v : Vec3) : Vec3 := fun i => c * v i
/-! ## Sobolev spaces (`Defs/Sobolev.lean`) -/
/-- The functions `φ ∈ L²(ℝ³; ℂ)` with `φ(-k) = conj φ(k)`: the Fourier transforms of real functions. -/
def hermitianL2 : Submodule ℝ (Lp ℂ 2 (volume : Measure Vec3)) where
  carrier := {φ | ∀ᵐ k : Vec3, φ (-k) = starRingEnd ℂ (φ k)}
  zero_mem' := by
    have h := Lp.coeFn_zero ℂ 2 (volume : Measure Vec3)
    have h' := (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae h
    filter_upwards [h, h'] with k h1 h2; rw [h1, h2]; simp
  add_mem' := by
    intro φ ψ hφ hψ; have h := Lp.coeFn_add φ ψ
    have h' := (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae h
    change ∀ᵐ k : Vec3, (φ + ψ) (-k) = starRingEnd ℂ ((φ + ψ) k)
    filter_upwards [h, h', hφ, hψ] with k h1 h2 h3 h4; rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, map_add]
  smul_mem' := by
    intro c φ hφ; have h := Lp.coeFn_smul c φ
    have h' := (Measure.measurePreserving_neg (volume : Measure Vec3)).quasiMeasurePreserving.ae h
    change ∀ᵐ k : Vec3, (c • φ) (-k) = starRingEnd ℂ ((c • φ) k)
    filter_upwards [h, h', hφ] with k h1 h2 h3; rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]; simp
/-- The Sobolev space `H^s(ℝ³)` of real functions `f`. Its element `φ` stands for `f̂(k) = (1 + |k|²)^{-s/2} φ(k)`. -/
def Hs (_s : ℕ) : Type := hermitianL2
instance (s : ℕ) : NormedAddCommGroup (Hs s) := inferInstanceAs (NormedAddCommGroup hermitianL2)
instance (s : ℕ) : InnerProductSpace ℝ (Hs s) := inferInstanceAs (InnerProductSpace ℝ hermitianL2)
/-- The function `φ`. -/ def Hs.symbol {s : ℕ} (f : Hs s) : Vec3 → ℂ := (Subtype.val f : Lp ℂ 2 (volume : Measure Vec3))
/-- The value `f(x)`, by Fourier inversion, for `s ≥ 2`. -/ def Hs.eval {s : ℕ} (f : Hs s) (x : Vec3) : ℝ :=
  (2 * Real.pi) ^ (-((3 : ℝ) / 2)) * (∫ k : Vec3, Complex.exp (Complex.I * (dot3 k x : ℂ)) *
      (((1 + normSq3 k) ^ (-((s : ℝ) / 2)) : ℝ) : ℂ) * f.symbol k).re
/-! ## Collisions and spectra (`Defs/CoreSpaces.lean`) -/
section
local instance isotropicRank4._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance isotropicRank4._proof_2 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
/-- `δ_{ij}`. -/ def kroneckerDelta (i j : Fin 3) : ℝ := if i = j then 1 else 0
/-- `δ_{ik} δ_{jl} + δ_{il} δ_{jk} - (2/3) δ_{ij} δ_{kl}`, see (3.2). -/ def isotropicRank4 (i j k l : Fin 3) : ℝ :=
  kroneckerDelta i k * kroneckerDelta j l + kroneckerDelta i l * kroneckerDelta j k -
  (2 / 3 : ℝ) * kroneckerDelta i j * kroneckerDelta k l
/-- The unit Maxwellian `M(v) = (2π)^{-3/2} exp(-|v|²/2)`. -/
def unitMaxwellian (v : Vec3) : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-(normSq3 v) / 2)
/-- The mean `⟨h⟩ = ∫ h(v) M(v) dv`. -/
def gaussianExpect3D (h : Vec3 → ℝ) : ℝ := ∫ v₀ : ℝ, ∫ v₁ : ℝ, ∫ v₂ : ℝ, h ![v₀, v₁, v₂] * unitMaxwellian ![v₀, v₁, v₂]
/-- The integral over `ℝ³`. -/ def integral3D (f : Vec3 → ℝ) : ℝ := ∫ k : Vec3, f k
/-- `e(v) = (|v|² - 5)/2`. -/ def energyMode (v : Vec3) : ℝ := (normSq3 v - 5) / 2
/-- The heat capacity `c = ⟨e²⟩`. -/ def thermalHeatCapacity : ℝ := 5 / 2
/-- The collision frequency `λ(v) = π ∫ |v - v_*| M(v_*) dv_*`. -/
def collisionFreq (v : Vec3) : ℝ := Real.pi * gaussianExpect3D (fun vStar => norm3 (sub3 v vStar))
/-- The kernel `B = ((v - v_*) · ω)₊`. -/ def collisionKernelB (v vStar ω : Vec3) : ℝ := max 0 (dot3 (sub3 v vStar) ω)
/-- The new velocity `v'`. -/ def postCollisionV (v vStar ω : Vec3) : Vec3 := fun i => v i - dot3 (sub3 v vStar) ω * ω i
/-- The velocity `v_*'` of the other particle. -/
def postCollisionVStar (v vStar ω : Vec3) : Vec3 := fun i => vStar i + dot3 (sub3 v vStar) ω * ω i
/-- `Δh = h(v') + h(v_*') - h(v) - h(v_*)`. -/ def pairDiff (h : Vec3 → ℝ) (v vStar ω : Vec3) : ℝ :=
  h (postCollisionV v vStar ω) + h (postCollisionVStar v vStar ω) - h v - h vStar
/-- An invariant. -/ def collisionInvariant (α : ℝ) (b : Vec3) (d : ℝ) (v : Vec3) : ℝ := α + dot3 b v + d * energyMode v
/-- `⟨f h⟩ = 0` for every collision invariant `h`. -/ def IsOrthToInvariants (f : Vec3 → ℝ) : Prop :=
  ∀ α d : ℝ, ∀ b : Vec3, gaussianExpect3D (fun v => f v * collisionInvariant α b d v) = 0
/-- `A_{ij}(v)`. -/ def tracelessStress (v : Vec3) (i j : Fin 3) : ℝ := v i * v j - (normSq3 v / 3) * kroneckerDelta i j
/-- The heat flux `J_i(v)`. -/ def heatFluxMode (v : Vec3) (i : Fin 3) : ℝ := v i * energyMode v
/-- The test `H(w, φ)(v) = v · w + e(v) φ / c`. -/
def hydroTest (w : Vec3) (φ : ℝ) (v : Vec3) : ℝ := dot3 v w + energyMode v * φ / thermalHeatCapacity
/-- The factor in (4.3). -/ def secondOrderFactor (κ a₀ : ℝ) : ℝ := 1 + κ * a₀ + (1 / 2 : ℝ) * κ ^ 2 * a₀ ^ 2
/-- The projection `P_k g`. -/ def transverseProj (k g : Vec3) : Vec3 := fun i => g i - (dot3 k g / normSq3 k) * k i
/-- The time integral in (7.1), with `q = |k|²`. -/ def transientExcessKernel (D ν q t s : ℝ) : ℝ :=
  ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) s, Real.exp (-(D * q * (r + r') + ν * q * |(t - r) - (s - r')|))
/-- The density `S^{ex}_{t,s}(k)` of (7.1). -/ def transientExcessSpectrum (D ν : ℝ) (k g : Vec3) (t s : ℝ) : ℝ :=
  normSq3 (transverseProj k g) * transientExcessKernel D ν (normSq3 k) t s
/-- `C_g = (2π)^{-3} ∫ S^{ex}_{1,1}(k) dk` of Corollary 7.2. -/ def bulkVarianceConstant (D ν : ℝ) (g : Vec3) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * integral3D (fun k => transientExcessSpectrum D ν k g 1 1)
end
/-! ## Calculus on `ℝ³` and the sphere (`Defs/AnalysisCore.lean`) -/
/-- The gradient. -/ def gradScalar3D (b : Vec3 → ℝ) (x : Vec3) : Vec3 := fun i => fderiv ℝ b x (Pi.single i (1 : ℝ))
local instance L2Vec3._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1 in
local instance invBasis._proof_2 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2 in
local instance carlemanKernel._proof_1 : Nat.AtLeastTwo (3 + 1) := Nat.instAtLeastTwoHAddOfNat 3 in
/-- The heat kernel `p_a(x) = (4π a)^{-3/2} exp(-|x|² / (4a))`, for `a > 0`. -/
def heatKernel3D (a : ℝ) (x : Vec3) : ℝ := (4 * Real.pi * a) ^ (-((3 : ℝ) / 2)) * Real.exp (-(normSq3 x) / (4 * a))
/-- `p_a * f`. -/ def heatConv3D (a : ℝ) (f : Vec3 → ℝ) (x : Vec3) : ℝ := ∫ y : Vec3, heatKernel3D a (sub3 x y) * f y
/-- The unit sphere `S²`. -/ abbrev UnitSphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- The surface measure on `S²`. -/
def sphereMeasure3 : Measure UnitSphere3 := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
/-- The Fourier transform `φ̂(k) = ∫ e^{-i k · x} φ(x) dx`. -/ def fourierTransform3D (φ : Vec3 → ℝ) (k : Vec3) : ℂ :=
  ∫ x : Vec3, Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)
/-- The Laplacian. -/ def laplacian3D (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun z => gradScalar3D f z i) x (Pi.single i (1 : ℝ))
/-! ## The Boltzmann equation, its coefficients and the fluid system (`Defs/Background.lean`) -/
/-- `B (F' F_*' - F F_*)`. -/ def collisionIntegrand (F : Vec3 → ℝ) (v : Vec3) (p : Vec3 × UnitSphere3) : ℝ :=
  collisionKernelB v p.1 (WithLp.ofLp p.2.1) *
    (F (postCollisionV v p.1 (WithLp.ofLp p.2.1)) * F (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - F v * F p.1)
/-- The integral `𝒞(F, F)(v)` over `(v_*, ω) ∈ ℝ³ × S²`. -/ def collisionIntegral (F : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ p : Vec3 × UnitSphere3, collisionIntegrand F v p ∂((volume : Measure Vec3).prod sphereMeasure3)
/-- `F(t, x, v)` is a classical solution on `[0, T]` of the Boltzmann equation (4.1),
`∂_t F + κ⁻¹ v · ∇_x F = κ⁻² 𝒞(F, F)`. It has continuous derivatives in `t` and `x`. -/
structure IsClassicalBoltzmannSolution (κ T : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × Vec3 × Vec3 => F q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ)
  integrable : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
    Integrable (collisionIntegrand (F t x) v) ((volume : Measure Vec3).prod sphereMeasure3)
  equation : ∃ (Ft : ℝ → Vec3 → Vec3 → ℝ) (Fx : ℝ → Vec3 → Vec3 → Vec3),
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => Ft q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × Vec3 × Vec3 => Fx q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ) ∧ ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      HasDerivWithinAt (fun r => F r x v) (Ft t x v) (Icc 0 T) t ∧ HasFDerivAt (fun y => F t y v)
        (∑ i : Fin 3, Fx t x v i • (ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ)) x ∧
      Ft t x v + κ⁻¹ * dot3 v (Fx t x v) = (κ ^ 2)⁻¹ * collisionIntegral (F t x) v
/-- `-B M_* (h' + h_*' - h - h_*)`. -/ def linearizedIntegrand (h : Vec3 → ℝ) (v : Vec3) (p : Vec3 × UnitSphere3) : ℝ :=
  -(collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * pairDiff h v p.1 (WithLp.ofLp p.2.1))
/-- The linearized collision operator `L h` of Section 3. -/ def linearizedCollision (h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ p : Vec3 × UnitSphere3, linearizedIntegrand h v p ∂((volume : Measure Vec3).prod sphereMeasure3)
/-- `χ = L⁻¹ f`: `χ` is in the domain of `L` and orthogonal to the invariants, and `L χ = f` almost everywhere. -/
structure IsLinearizedInverse (χ f : Vec3 → ℝ) : Prop where
  memDomain : MemLp (fun v => collisionFreq v * Real.sqrt (unitMaxwellian v) * χ v) 2 volume
  orth : IsOrthToInvariants χ
  equation : ∀ᵐ v : Vec3, Integrable (linearizedIntegrand χ v) ((volume : Measure Vec3).prod sphereMeasure3) ∧
    linearizedCollision χ v = f v
open Classical in
/-- `L⁻¹ f`, or zero if there is no such function. -/
def linearizedInverse (f : Vec3 → ℝ) : Vec3 → ℝ := if h : ∃ χ, IsLinearizedInverse χ f then h.choose else 0
/-- The kinematic viscosity `ν = (1/10) ⟨A : L⁻¹ A⟩` of (3.1). -/ def hardSphereViscosity : ℝ :=
  (1 / 10 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, gaussianExpect3D (fun v =>
    tracelessStress v i j * linearizedInverse (fun w => tracelessStress w i j) v)
local instance hardSphereDiffusivity._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2 in
/-- The heat diffusivity `D = (1 / (3c)) ⟨J · L⁻¹ J⟩` of (3.1). -/ def hardSphereDiffusivity : ℝ :=
  (1 / (3 * thermalHeatCapacity)) * ∑ i : Fin 3, gaussianExpect3D (fun v =>
    heatFluxMode v i * linearizedInverse (fun w => heatFluxMode w i) v)
/-- `f` is on `[0, T]` a `C¹` curve in every `H^n(ℝ³)`. -/ def IsSobolevCurve (T : ℝ) (f : ℝ → Vec3 → ℝ) : Prop :=
  ∀ n : ℕ, ∃ U : ℝ → Hs n, ContDiffOn ℝ 1 U (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, ∀ x : Vec3, (U t).eval x = f t x
open scoped ContDiff in
/-- A strong solution `(u, θ, p)` on `[0, T]` of the fluid system (4.2), `∂_t u + u · ∇u + ∇p = ν Δu`, `∇ · u = 0`,
`∂_t θ + u · ∇θ = D Δθ`, with smooth compactly supported data and bounds in all Sobolev norms. -/
structure IsStrongFluidSolution (ν D T : ℝ) (u : ℝ → Vec3 → Vec3) (θ p : ℝ → Vec3 → ℝ) : Prop where
  smooth_velocity : ContDiff ℝ ∞ (u 0)
  compact_velocity : HasCompactSupport (u 0)
  smooth_temperature : ContDiff ℝ ∞ (θ 0)
  compact_temperature : HasCompactSupport (θ 0)
  sobolev_velocity : ∀ i : Fin 3, IsSobolevCurve T (fun t x => u t x i)
  sobolev_temperature : IsSobolevCurve T θ
  sobolev_pressure : IsSobolevCurve T p
  divergence_free : ∀ t ∈ Icc 0 T, ∀ x : Vec3, ∑ i : Fin 3, gradScalar3D (fun y => u t y i) x i = 0
  momentum : ∀ t ∈ Icc 0 T, ∀ (x : Vec3) (i : Fin 3), HasDerivWithinAt (fun r => u r x i)
      (ν * laplacian3D (fun y => u t y i) x - dot3 (u t x) (gradScalar3D (fun y => u t y i) x) -
        gradScalar3D (p t) x i) (Icc 0 T) t
  heat : ∀ t ∈ Icc 0 T, ∀ x : Vec3, HasDerivWithinAt (fun r => θ r x)
      (D * laplacian3D (θ t) x - dot3 (u t x) (gradScalar3D (θ t) x)) (Icc 0 T) t
/-- `u · v + θ e(v)`. -/ def hydroAmplitude (u : Vec3) (θ : ℝ) (v : Vec3) : ℝ := dot3 u v + θ * energyMode v
/-! ## Covariances of Section 7 (`Defs/FluidBulkInterfaces.lean`) -/
open scoped ContDiff in
/-- `b` is a `C^∞` function. -/ def IsSmoothScalar3D (b : Vec3 → ℝ) : Prop := ContDiff ℝ ∞ b
section
local instance eqGroundTempCov._proof_2 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance eqGroundTempCov._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
/-- The equilibrium temperature covariance `c⁻¹ (2π)^{-3} ∫ h(k) e^{-D |k|² |t - s|} dk`, with `h = Re(φ̂ conj ψ̂)`. -/
def eqCrossCovFourier (D : ℝ) (phiPsiHatRe : Vec3 → ℝ) (t s : ℝ) : ℝ :=
  (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) *
    integral3D (fun k => phiPsiHatRe k * Real.exp (-(D * normSq3 k * |t - s|)))
/-- The excess temperature covariance `(2π)^{-3} ∫ h(k) S^{ex}_{t,s}(k) dk`, with `h = Re(φ̂ conj ψ̂)`. -/
def excessCrossCovFourier (D ν : ℝ) (g : Vec3) (phiPsiHatRe : Vec3 → ℝ) (t s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * integral3D (fun k => phiPsiHatRe k * transientExcessSpectrum D ν k g t s)
/-- The projection `P_k v` for `v ∈ ℂ³`. -/ def transverseProjC (k : Vec3) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => v i - ((∑ j : Fin 3, (k j : ℂ) * v j) / (normSq3 k : ℂ)) * (k i : ℂ)
/-- The Fourier transform of a vector field. -/
def vecFourierTransform3D (w : Vec3 → Vec3) (k : Vec3) : Fin 3 → ℂ := fun α => fourierTransform3D (fun x => w x α) k
/-- The velocity covariance `(2π)^{-3} ∫ Re((P_k ŵ₁) · conj (P_k ŵ₂)) e^{-ν |k|² |t - s|} dk`. -/
def solenoidalVelCrossCov (ν : ℝ) (w₁ w₂ : Vec3 → Vec3) (t s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * integral3D (fun k => (∑ α : Fin 3, transverseProjC k (vecFourierTransform3D w₁ k) α *
        starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w₂ k) α)).re *
      Real.exp (-(ν * normSq3 k * |t - s|)))
/-- `∫_0^t exp(-D q r - ν q |(t - r) - s|) dr`, with `q = |k|²`. -/
def velRespKernel (D ν q t s : ℝ) : ℝ := ∫ r in Set.Icc (0 : ℝ) t, Real.exp (-(D * q * r + ν * q * |(t - r) - s|))
/-- Minus the covariance of the temperature (test `φ`, time `t`) and the velocity (test `w`, time `s`). -/
def velTempMixedCrossCov (D ν : ℝ) (g : Vec3) (φ : Vec3 → ℝ) (w : Vec3 → Vec3) (t s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * integral3D (fun k => (fourierTransform3D φ k * ∑ α : Fin 3, (transverseProj k g α : ℂ) *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) α)).re *
      velRespKernel D ν (normSq3 k) t s)
/-! ## The fluctuating fluid around a gas at rest (`Defs/RestFluid.lean`) -/
/-- Schwartz tests `(w, φ)` for the velocity and the temperature in `U_t(w) + Θ_t(φ)`. -/ structure FluidTest where
  vel : Fin 3 → SchwartzMap Vec3 ℝ
  temp : SchwartzMap Vec3 ℝ
/-- The velocity test `w`. -/ def FluidTest.w (f : FluidTest) : Vec3 → Vec3 := fun x a => f.vel a x
/-- The temperature test `φ`. -/ def FluidTest.φ (f : FluidTest) : Vec3 → ℝ := fun x => f.temp x
/-- The test `(0, φ)`. -/ def FluidTest.ofTemp (φ : SchwartzMap Vec3 ℝ) : FluidTest := ⟨fun _ => 0, φ⟩
/-- On `S`, `Y` is centered Gaussian, and its covariance is the symmetric part of `C`, so `C` itself if `C` is
symmetric: every sum `∑ cᵢ Y(xᵢ)` has the law `N(0, ∑ cᵢ cⱼ C(xᵢ, xⱼ))`. -/
def IsCenteredGaussianFamily {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Set ι)
    (C : ι → ι → ℝ) (Y : ι → Ω → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → ι) (c : Fin n → ℝ), (∀ i, x i ∈ S) →
    ∃ v : ℝ≥0, (v : ℝ) = ∑ i : Fin n, ∑ j : Fin n, c i * c j * C (x i) (x j) ∧
      HasLaw (fun ω => ∑ i : Fin n, c i * Y (x i) ω) (gaussianReal 0 v) μ
/-- `X` is a version of the finite list `Z` of processes with continuous paths on `[0, T]`. -/
def IsPathVersion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : ℝ) {m : ℕ}
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))]
    (Z : Fin m → ℝ → Ω → ℝ) (X : Ω → C(Set.Icc (0 : ℝ) T, Fin m → ℝ)) : Prop :=
  AEMeasurable X μ ∧ ∀ (j : Fin m) (t : Set.Icc (0 : ℝ) T), (fun ω => X ω t j) =ᵐ[μ] Z j t
/-- The heat flow `e^{a Δ} f`. -/ def heatEvol (a : ℝ) (f : Vec3 → ℝ) : Vec3 → ℝ := if a ≤ 0 then f else heatConv3D a f
/-- The temperature `θ(s) = e^{D s Δ} θ₀` with `θ₀(x) = R b(x / R)`. -/
def restTemperature (D : ℝ) (b : Vec3 → ℝ) (R s : ℝ) : Vec3 → ℝ := heatEvol (D * s) (fun x => R * b (smul3 R⁻¹ x))
/-- `φ_s = e^{D (t - s) Δ} φ`, the solution of (6.13) for `u = 0`. -/
def backwardTemp (D t : ℝ) (φ : Vec3 → ℝ) (s : ℝ) : Vec3 → ℝ := heatEvol (D * (t - s)) φ
/-- The Fourier transform of the solution `w_s` of (6.12) for `u = 0`:
`ŵ_s = e^{-ν |k|² (t - s)} P_k ŵ + ∫_s^t e^{-ν |k|² (r - s)} P_k (θ(r) ∇φ_r)^ dr`. -/
def backwardVelHat (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (t : ℝ) (f : FluidTest) (s : ℝ) (k : Vec3) (a : Fin 3) : ℂ :=
  (Real.exp (-(ν * normSq3 k * (t - s))) : ℂ) * transverseProjC k (vecFourierTransform3D f.w k) a +
    ∫ r in Set.Ioo s t, (Real.exp (-(ν * normSq3 k * (r - s))) : ℂ) * transverseProjC k (vecFourierTransform3D
          (fun x => smul3 (θ r x) (gradScalar3D (backwardTemp D t f.φ r) x)) k) a
local instance restInitialCov._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance restInitialCov._proof_2 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
def restInitialIntegrand (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest) (k : Vec3) : ℝ :=
  (∑ a : Fin 3, backwardVelHat D ν θ p.1 p.2 0 k a * starRingEnd ℂ (backwardVelHat D ν θ q.1 q.2 0 k a)).re +
    (1 / thermalHeatCapacity) * (fourierTransform3D (backwardTemp D p.1 p.2.φ 0) k *
        starRingEnd ℂ (fourierTransform3D (backwardTemp D q.1 q.2.φ 0) k)).re
/-- The covariance of the initial white noises, of intensities `1` and `1 / c`, tested with `(w₀, φ₀)`. -/
def restInitialCov (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, restInitialIntegrand D ν θ p q k
def restNoiseIntegrand (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest) (s : ℝ) (k : Vec3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, ∑ i' : Fin 3, ∑ j' : Fin 3, ((2 * ν * isotropicRank4 i j i' j' : ℝ) : ℂ) *
        ((k j : ℂ) * backwardVelHat D ν θ p.1 p.2 s k i) *
        starRingEnd ℂ ((k j' : ℂ) * backwardVelHat D ν θ q.1 q.2 s k i')).re +
    (∑ i : Fin 3, ∑ j : Fin 3, ((2 * D / thermalHeatCapacity * kroneckerDelta i j : ℝ) : ℂ) *
        ((k i : ℂ) * fourierTransform3D (backwardTemp D p.1 p.2.φ s) k) *
        starRingEnd ℂ ((k j : ℂ) * fourierTransform3D (backwardTemp D q.1 q.2.φ s) k)).re
/-- The covariance of the stress and heat-flux noises at time `s`, tested with `-∇w_s, -∇φ_s`. -/
def restNoiseDensity (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest) (s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, restNoiseIntegrand D ν θ p q s k
end
/-- The covariance of the tested fields `U_t(w) + Θ_t(φ)` and `U_{t'}(w') + Θ_{t'}(φ')`. -/
def restFluidCov (D ν : ℝ) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest) : ℝ :=
  restInitialCov D ν θ p q + ∫ s in Set.Ioo (0 : ℝ) (min p.1 q.1), restNoiseDensity D ν θ p q s
/-- `Y (t, (w, φ)) = U_t(w) + Θ_t(φ)` is the Gaussian solution of (6.3)-(6.4) for `t ≥ 0`, `u = 0` and the given `θ`. -/
def IsRestFluidSolution {Ω : Type*} [MeasurableSpace Ω] (D ν : ℝ) (θ : ℝ → Vec3 → ℝ)
    (μ : Measure Ω) (Y : ℝ × FluidTest → Ω → ℝ) : Prop :=
  IsCenteredGaussianFamily μ {p | 0 ≤ p.1} (restFluidCov D ν θ) Y
/-- `Re(φ̂ conj ψ̂)`. -/
def testPairHat (φ ψ : Vec3 → ℝ) (k : Vec3) : ℝ := (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re
/-- The covariance of the limit in Theorem 7.1. -/ def transientCov (D ν : ℝ) (g : Vec3) (p q : ℝ × FluidTest) : ℝ :=
  solenoidalVelCrossCov ν p.2.w q.2.w p.1 q.1 + eqCrossCovFourier D (testPairHat p.2.φ q.2.φ) p.1 q.1 +
    excessCrossCovFourier D ν g (testPairHat p.2.φ q.2.φ) p.1 q.1 - velTempMixedCrossCov D ν g p.2.φ q.2.w p.1 q.1 -
    velTempMixedCrossCov D ν g q.2.φ p.2.w q.1 p.1
/-! ## The path space `D([0, T], E)` with the Skorokhod `J₁` topology (`Defs/PathSpace.lean`) -/
/-- The space `D([0, T], E)` of the right-continuous paths with left limits. -/
def CadlagPath (T : ℝ) (E : Type*) [TopologicalSpace E] : Type _ := {x : Icc (0 : ℝ) T → E // IsCadlag x}
namespace CadlagPath
variable {T : ℝ} {E : Type*}
section
variable [TopologicalSpace E]
instance : CoeFun (CadlagPath T E) fun _ => Icc (0 : ℝ) T → E := ⟨Subtype.val⟩
/-- A continuous path. -/ def ofContinuous (x : C(Icc (0 : ℝ) T, E)) : CadlagPath T E := ⟨x, x.continuous.isCadlag⟩
open Classical in
/-- A function as an element of `D([0, T], E)`, or the zero path if the function is not càdlàg. -/
def ofFun [Zero E] (x : Icc (0 : ℝ) T → E) : CadlagPath T E :=
  if h : IsCadlag x then ⟨x, h⟩ else ⟨fun _ => 0, IsCadlag.const⟩
end
variable [PseudoEMetricSpace E]
/-- The size `max (sup_t |σ(t) - t|, sup_t |x(t) - y(σ(t))|)` of a time change `σ` between two paths. -/
def timeChangeCost (x y : CadlagPath T E) (σ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) : ℝ≥0∞ :=
  max (⨆ t, edist (σ t) t) (⨆ t, edist (x t) (y (σ t)))
lemma timeChangeCost_symm (x y : CadlagPath T E) (σ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) :
    timeChangeCost y x σ.symm = timeChangeCost x y σ := by
  unfold timeChangeCost; congr 1
  · refine (Equiv.iSup_congr σ.toEquiv fun t => ?_).symm; simp [edist_comm]
  · refine (Equiv.iSup_congr σ.toEquiv fun t => ?_).symm; simp [edist_comm]
lemma timeChangeCost_trans (x y z : CadlagPath T E) (σ ρ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T) :
    timeChangeCost x z (σ.trans ρ) ≤ timeChangeCost x y σ + timeChangeCost y z ρ := by
  unfold timeChangeCost; refine max_le (iSup_le fun t => ?_) (iSup_le fun t => ?_)
  · rw [add_comm]; refine (edist_triangle _ (σ t) _).trans (add_le_add ?_ ?_)
    · exact le_trans (le_iSup (fun t => edist (ρ t) t) (σ t)) (le_max_left _ _)
    · exact le_trans (le_iSup (fun t => edist (σ t) t) t) (le_max_left _ _)
  · refine (edist_triangle _ (y (σ t)) _).trans (add_le_add ?_ ?_)
    · exact le_trans (le_iSup (fun t => edist (x t) (y (σ t))) t) (le_max_right _ _)
    · exact le_trans (le_iSup (fun t => edist (y t) (z (ρ t))) (σ t)) (le_max_right _ _)
/-- The Skorokhod distance. It generates the `J₁` topology. -/ instance : PseudoEMetricSpace (CadlagPath T E) where
  edist x y := ⨅ σ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T, timeChangeCost x y σ
  edist_self x := le_antisymm (iInf_le_of_le (OrderIso.refl _) (by simp [timeChangeCost])) bot_le
  edist_comm x y := by
    refine le_antisymm (le_iInf fun σ => ?_) (le_iInf fun σ => ?_)
    · exact iInf_le_of_le σ.symm (timeChangeCost_symm y x σ).le
    · exact iInf_le_of_le σ.symm (timeChangeCost_symm x y σ).le
  edist_triangle x y z := by
    refine ENNReal.le_iInf_add_iInf fun σ ρ => ?_; exact iInf_le_of_le (σ.trans ρ) (timeChangeCost_trans x y z σ ρ)
/-- The Borel sets of the `J₁` topology. -/ instance : MeasurableSpace (CadlagPath T E) := borel _
instance : BorelSpace (CadlagPath T E) := ⟨rfl⟩
end CadlagPath
/-! ## The hard-sphere gas and its pasted dynamics (`Defs/HardSphereGas.lean`) -/
/-- The phase space of one particle, `z = (x, v)`. -/ abbrev Phase := Vec3 × Vec3
/-- A configuration: `N ≥ 0` particles and their phase points. -/ abbrev Config := Σ N : ℕ, (Fin N → Phase)
/-- The activity `μ = ε⁻²`. -/ def activity (ε : ℝ) : ℝ := (ε ^ 2)⁻¹
/-- The configurations of `N` spheres without overlaps. -/ def nonOverlapping (ε : ℝ) (N : ℕ) : Set (Fin N → Phase) :=
  {z | ∀ i j : Fin N, i ≠ j → ε < norm3 (sub3 (z i).1 (z j).1)}
/-- The weight `(μ^N / N!) 1_{no overlap} ∏ f₀(z_i) dz_i` in (2.1). -/
def ensembleWeight (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (N : ℕ) : Measure (Fin N → Phase) :=
  ENNReal.ofReal (activity ε ^ N / N.factorial) •
    ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)).withDensity
      fun z => ENNReal.ofReal (∏ i, f₀ (z i).1 (z i).2)
/-- The normalizing constant of (2.1). -/
def partitionFunction (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) : ℝ≥0∞ := ∑' N : ℕ, ensembleWeight ε f₀ N univ
/-- (2.1) for `N` particles. -/ def ensemblePart (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (N : ℕ) : Measure (Fin N → Phase) :=
  (partitionFunction ε f₀)⁻¹ • ensembleWeight ε f₀ N
/-- The grand-canonical law (2.1). -/ def grandCanonicalLaw (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) : Measure Config :=
  Measure.sum fun N : ℕ => (ensemblePart ε f₀ N).map (Sigma.mk N)
/-- The velocity of particle `i` just before time `t`. -/
def preVelocity {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i : Fin N) : Vec3 := limUnder (𝓝[<] t) fun s => (Z s i).2
/-- At time `t > 0` the centers of `i ≠ j` have distance `ε`, and the two particles approach each other. -/
def IsIncomingContact (ε : ℝ) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i j : Fin N) : Prop :=
  0 < t ∧ i ≠ j ∧ norm3 (sub3 (Z t i).1 (Z t j).1) = ε ∧
    dot3 (sub3 (preVelocity Z t i) (preVelocity Z t j)) (sub3 (Z t i).1 (Z t j).1) < 0
/-- A collision rule says which incoming contacts `(t, i, j)` of a motion are elastic collisions. -/
abbrev CollisionRule := ∀ N : ℕ, (ℝ → Fin N → Phase) → ℝ → Fin N → Fin N → Prop
/-- `Z` is the motion on `[0, T]` from `z` under a collision rule. At all other contacts both spheres go straight on. -/
structure IsSphereMotion (ε T : ℝ) (rule : CollisionRule) {N : ℕ} (z : Fin N → Phase)
    (Z : ℝ → Fin N → Phase) : Prop where
  initial : Z 0 = z
  continuous_position : ∀ i, ContinuousOn (fun t => (Z t i).1) (Icc 0 T)
  finite_contacts : {p : ℝ × Fin N × Fin N | p.1 ∈ Icc 0 T ∧ IsIncomingContact ε Z p.1 p.2.1 p.2.2}.Finite
  /-- A particle has at most one incoming contact at a time. -/
  binary : ∀ t ∈ Icc 0 T, ∀ i j k, IsIncomingContact ε Z t i j → IsIncomingContact ε Z t i k → j = k
  /-- Free flight of a particle over a time interval `(s, t]` without a collision of this particle. -/
  flight : ∀ (i : Fin N) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
    (∀ r ∈ Ioc s t, ∀ j, IsIncomingContact ε Z r i j → ¬ rule N Z r i j) →
    Z t i = ((Z s i).1 + (t - s) • (Z s i).2, (Z s i).2)
  /-- Elastic collision: `v_i' = v_i - ((v_i - v_j) · n) n` with `n = (x_i - x_j) / ε`. -/
  collision : ∀ t ∈ Icc 0 T, ∀ i j, IsIncomingContact ε Z t i j → rule N Z t i j →
    (Z t i).2 = postCollisionV (preVelocity Z t i) (preVelocity Z t j) (smul3 ε⁻¹ (sub3 (Z t i).1 (Z t j).1))
/-- The motion of every configuration. -/ abbrev Dynamics := ∀ N : ℕ, (Fin N → Phase) → ℝ → Fin N → Phase
open Classical in
/-- The dynamics of a rule. A configuration without a motion in the sense of `IsSphereMotion` moves by free flight. -/
def sphereDynamics (ε T : ℝ) (rule : CollisionRule) : Dynamics := fun _ z =>
  if h : ∃ Z, IsSphereMotion ε T rule z Z then h.choose else fun t i => ((z i).1 + t • (z i).2, (z i).2)
/-- Hard spheres: every incoming contact is a collision. -/ def hardSphereRule : CollisionRule := fun _ _ _ _ _ => True
/-- The hard-sphere motion. -/ def hardSphereDynamics (ε T : ℝ) : Dynamics := sphereDynamics ε T hardSphereRule
/-- The particle cap `Λ_i` of slab `i ≤ L`: `A_L = ⌈|log ε|⌉`, `Λ_i = A_i³⁰`, `A_{i-1} = Λ_i³⁰`. -/
def sizeCap (ε : ℝ) (L i : ℕ) : ℕ := ⌈|Real.log ε|⌉₊ ^ (30 * 900 ^ (L - i))
/-- The number `i ≥ 1` of the slab `((i - 1) τ, i τ]` of `t`. -/ def slabIndex (τ t : ℝ) : ℕ := ⌈t / τ⌉₊
/-- The incoming contact is an elastic collision: the velocity jumps. -/
def IsCollision (ε : ℝ) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i j : Fin N) : Prop :=
  IsIncomingContact ε Z t i j ∧ (Z t i).2 ≠ preVelocity Z t i
/-- The collisions `(s, a, b)`, `a < b`, before the time `t` in the slab of `t`. -/
def slabCollisions (ε τ : ℝ) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) : Set (ℝ × Fin N × Fin N) :=
  {e | ((slabIndex τ t : ℝ) - 1) * τ < e.1 ∧ e.1 < t ∧ e.2.1 < e.2.2 ∧ IsCollision ε Z e.1 e.2.1 e.2.2}
/-- The particles that are connected with `i` by these collisions and the new contact `(t, i, j)`. -/
def mergedCluster (ε τ : ℝ) {N : ℕ} (Z : ℝ → Fin N → Phase) (t : ℝ) (i j : Fin N) : Set (Fin N) :=
  {k | Relation.EqvGen (fun a b => (a = i ∧ b = j) ∨ ∃ s, (s, a, b) ∈ slabCollisions ε τ Z t) i k}
/-- The pasted rule [O, Section 3.1]: a contact is a collision if its component keeps at most `Λ_i` particles and excess
at most `Γ`. The excess of `b` edges on `n` particles is `b - n + 1`. In each slab the count starts anew. -/
def pastedRule (ε τ : ℝ) (Γ L : ℕ) : CollisionRule := fun _ Z t i j =>
  (mergedCluster ε τ Z t i j).ncard ≤ sizeCap ε L (slabIndex τ t) ∧
    {e ∈ slabCollisions ε τ Z t | e.2.1 ∈ mergedCluster ε τ Z t i j}.ncard + 2 ≤ Γ + (mergedCluster ε τ Z t i j).ncard
/-- The pasted dynamics on `[0, T]` with `L` slabs. Overlaps are allowed. -/
def pastedDynamics (ε T : ℝ) (Γ L : ℕ) : Dynamics := sphereDynamics ε T (pastedRule ε (T / L) Γ L)
def particleSum {E : Type*} [AddCommMonoid E] (Φ : Dynamics) (Ψ : Phase → E) (t : ℝ) (ω : Config) : E :=
  ∑ i : Fin ω.1, Ψ (Φ ω.1 ω.2 t i)
/-- The centered field `ζ^ε_t(Ψ) = μ^{-1/2} (∑_j Ψ(z_j(t)) - 𝔼 ∑_j Ψ(z_j(t)))`, with `μ^{-1/2} = ε`. -/
def centeredField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ)
    (f₀ : Vec3 → Vec3 → ℝ) (Φ : Dynamics) (Ψ : Phase → E) (t : ℝ) (ω : Config) : E :=
  ε • (particleSum Φ Ψ t ω - ∫ ω', particleSum Φ Ψ t ω' ∂(grandCanonicalLaw ε f₀))
open scoped ContDiff in
/-- [O, Assumption 1.1] on `[0, T]`: `f₀` is a smooth probability density, `f` is a nonnegative classical solution of
`∂_t f + v · ∇_x f = 𝒞(f, f)` with this datum, and both decay like `e^{-2β|v|²}`. -/
structure IsRegularBoltzmannFlow (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  beta_pos : 0 < β
  time_pos : 0 < T
  smooth : ContDiff ℝ ∞ fun z : Phase => f₀ z.1 z.2
  datum_nonneg : ∀ x v, 0 ≤ f₀ x v
  datum_mass : ∫ z : Phase, f₀ z.1 z.2 = 1
  datum_decay : ∃ S : (Fin 3 → ℤ) → ℝ, Summable S ∧
    ∀ (a : Fin 3 → ℤ) (x v : Vec3), norm3 (sub3 x fun i => (a i : ℝ)) ≤ 1 →
      Real.exp (2 * β * normSq3 v) * (f₀ x v + norm3 (gradScalar3D (fun y => f₀ y v) x)) ≤ S a
  classical : IsClassicalBoltzmannSolution 1 T f
  initial : f 0 = f₀
  nonneg : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v
  decay : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x v, Real.exp (2 * β * normSq3 v) * f t x v ≤ M
/-- `Δh` for a test `h` on phase space. -/ def testDiff (h : Phase → ℝ) (z : Phase) (p : Vec3 × UnitSphere3) : ℝ :=
  pairDiff (fun w => h (z.1, w)) z.2 p.1 (WithLp.ofLp p.2.1)
/-- The operator `K h` of [O, (1.9)]. -/ def backwardCollision (F : Vec3 → Vec3 → ℝ) (h : Phase → ℝ) (z : Phase) : ℝ :=
  ∫ p : Vec3 × UnitSphere3, collisionKernelB z.2 p.1 (WithLp.ofLp p.2.1) * F z.1 p.1 * testDiff h z p
    ∂((volume : Measure Vec3).prod sphereMeasure3)
local instance noiseCovariance._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1 in
/-- The collision covariance [O, (1.10)]: `C(h, k) = (1/2) ∫ B F(x, v) F(x, v_*) Δh Δk dx dv dv_* dω`. -/
def noiseCovariance (F : Vec3 → Vec3 → ℝ) (h k : Phase → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ q : Phase × Vec3 × UnitSphere3,
    collisionKernelB q.1.2 q.2.1 (WithLp.ofLp q.2.2.1) * F q.1.1 q.1.2 * F q.1.1 q.2.1 *
      testDiff h q.1 q.2 * testDiff k q.1 q.2
    ∂((volume : Measure Phase).prod ((volume : Measure Vec3).prod sphereMeasure3))
/-- The term with `n` collision operators in the series for `U(r, t) h`. -/
noncomputable def backwardTerm (f : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (h : Phase → ℝ) : ℕ → ℝ → Phase → ℝ
  | 0, r, z => h (z.1 + (t - r) • z.2, z.2)
  | n + 1, r, z => ∫ s in Ioo r t, backwardCollision (f s) (backwardTerm f t h n s) (z.1 + (s - r) • z.2, z.2)
/-- The backward propagator `U(r, t) h` of [O, Lemma 2.4]. -/
def backwardPropagator (f : ℝ → Vec3 → Vec3 → ℝ) (r t : ℝ) (h : Phase → ℝ) (z : Phase) : ℝ :=
  ∑' n : ℕ, backwardTerm f t h n r z
/-- The covariance [O, (2.23)]: `∫ f₀ U(0, t)φ U(0, s)ψ dz + ∫_0^{min(s, t)} C_r(U(r, t)φ, U(r, s)ψ) dr`. -/
def fluctuationCov (f : ℝ → Vec3 → Vec3 → ℝ) (p q : ℝ × (Phase → ℝ)) : ℝ :=
  (∫ z : Phase, f 0 z.1 z.2 * backwardPropagator f 0 p.1 p.2 z * backwardPropagator f 0 q.1 q.2 z) +
    ∫ r in Ioo (0 : ℝ) (min p.1 q.1),
      noiseCovariance (f r) (backwardPropagator f r p.1 p.2) (backwardPropagator f r q.1 q.2)
/-- A rule that gives each particle a record. -/ abbrev RecordRule (R : Type*) := ∀ N : ℕ, (Fin N → Phase) → Fin N → R
/-- The factorial measure of order `r`, over `μ^r`: the mean sum of the point masses on `r`-tuples of distinct
particles. -/
def factorialMeasure (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) {R : Type*} [MeasurableSpace R]
    (ρ : RecordRule R) (r : ℕ) : Measure (Fin r → R) :=
  (ENNReal.ofReal (activity ε ^ r))⁻¹ •
    Measure.sum fun N : ℕ => ∑ e : Fin r ↪ Fin N, (ensemblePart ε f₀ N).map fun z k => ρ N z (e k)
/-- The product `⊗_{D ∈ π} F_{|D|}`, each factor on the coordinates of its block `D`. -/
def partitionProduct {R : Type*} [MeasurableSpace R] (F : ∀ n : ℕ, Measure (Fin n → R))
    {r : ℕ} (π : Finpartition (Finset.univ : Finset (Fin r))) : Measure (Fin r → R) :=
  (Measure.pi fun D : {D // D ∈ π.parts} => F D.1.card).map fun y i => y ⟨π.part i, π.part_mem.2 (Finset.mem_univ i)⟩
      (((π.part i).orderIsoOfFin rfl).symm ⟨i, π.mem_part (Finset.mem_univ i)⟩)
open Classical in
/-- Finite `m` as a signed measure. -/ def toSigned {α : Type*} [MeasurableSpace α] (m : Measure α) : SignedMeasure α :=
  if _h : IsFiniteMeasure m then m.toSignedMeasure else 0
/-- The factorial cumulants `c_r = ∑_π (-1)^{|π| - 1} (|π| - 1)! ⊗_{D ∈ π} F_{|D|}`. -/
def factorialCumulant {R : Type*} [MeasurableSpace R] (F : ∀ n : ℕ, Measure (Fin n → R))
    (r : ℕ) : SignedMeasure (Fin r → R) :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin r)),
    ((-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ)) • toSigned (partitionProduct F π)
/-- The integral `∫ g dc`. -/
def signedIntegral {α : Type*} [MeasurableSpace α] (c : SignedMeasure α) (g : α → ℝ) : ℝ :=
  ∫ a, g a ∂c.toJordanDecomposition.posPart - ∫ a, g a ∂c.toJordanDecomposition.negPart
/-- The record of the phase points of a particle at the times `obs`. -/
def phaseRecord (Φ : Dynamics) {m : ℕ} (obs : Fin m → ℝ) : RecordRule (Fin m → Phase) := fun N z i k => Φ N z (obs k) i
/-! ## Published results 1 to 6 (`Defs/HardSphereInputs.lean`)

"Choose `Γ` large and then `L` large" in [O] is `∀ᶠ Γ in atTop, ∀ᶠ L in atTop`. -/
/-- **Published result 1.** Alexander's theorem (thesis, Berkeley 1975), as stated in [DHM, Proposition 1.2]. For almost
every configuration without overlaps the hard-sphere motion exists on `[0, T]`, and at each time it is an almost
everywhere measurable function of the configuration. -/
def HardSphereFlowExists : Prop :=
  ∀ ε T : ℝ, 0 < ε → 0 < T → ∀ N : ℕ, (∀ᵐ z ∂((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)),
      ∃ Z, IsSphereMotion ε T hardSphereRule z Z) ∧
    ∀ t ∈ Icc 0 T, AEMeasurable (fun z => hardSphereDynamics ε T N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N))
/-- **Published result 2** [O, Section 3.1], from [DHM, Definition 4.3, Proposition 4.5 and Appendix A]. The same for
the pasted motion, from almost every configuration, overlaps allowed. -/
def PastedFlowExists : Prop :=
  ∀ (ε T : ℝ) (Γ L : ℕ), 0 < ε → 0 < T → 0 < L → ∀ N : ℕ,
    (∀ᵐ z : Fin N → Phase, ∃ Z, IsSphereMotion ε T (pastedRule ε (T / L) Γ L) z Z) ∧
    ∀ t ∈ Icc 0 T, AEMeasurable (fun z : Fin N → Phase => pastedDynamics ε T Γ L N z t)
/-- The test space of [O, (2.18)]: `h` is continuous, and `e^{-a|v|²} h(x, v)` vanishes at infinity. -/
structure IsGrowthTest (a : ℝ) (h : Phase → ℝ) : Prop where
  continuous : Continuous h
  decay : Tendsto (fun z : Phase => Real.exp (-(a * normSq3 z.2)) * h z) (cocompact Phase) (𝓝 0)
/-- The norm `sup e^{-a|v|²} |h(x, v)|`. -/
def growthNorm (a : ℝ) (h : Phase → ℝ) : ℝ := ⨆ z : Phase, Real.exp (-(a * normSq3 z.2)) * |h z|
/-- **Published result 3** [O, Proposition 2.5]. The centered Gaussian field with the covariance (2.23) exists. It is
linear in the test and bounded in mean square by the norm of the test, uniformly in time. -/
def GaussianTarget : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ζ : ℝ → (Phase → ℝ) → Ω → ℝ),
      IsCenteredGaussianFamily P {p | p.1 ∈ Icc 0 T ∧ ∃ a ∈ Ico 0 β, IsGrowthTest a p.2} (fluctuationCov f)
        (fun p => ζ p.1 p.2) ∧
      (∀ t ∈ Icc 0 T, ∀ a ∈ Ico 0 β, ∀ (c : ℝ) (h k : Phase → ℝ), IsGrowthTest a h → IsGrowthTest a k →
        ζ t (c • h + k) =ᵐ[P] c • ζ t h + ζ t k) ∧
      ∀ a ∈ Ico 0 β, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ h : Phase → ℝ, IsGrowthTest a h →
        ∫ ω, ζ t h ω ^ 2 ∂P ≤ C * growthNorm a h ^ 2
/-- The factorial cumulant of the phase points at the times `obs`, for the pasted dynamics. -/
def phaseCumulant (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) {m : ℕ} (obs : Fin m → ℝ) (r : ℕ) :
    SignedMeasure (Fin r → Fin m → Phase) :=
  factorialCumulant (factorialMeasure ε f₀ (phaseRecord (pastedDynamics ε T Γ L) obs)) r
/-- **Published result 4** [O, Theorem 5.1]. The cumulants of the pasted gas have total variation at most `C_r μ^{1-r}`.
For `r = 1, 2` the measures `μ^{r-1} c_r^ε` converge against bounded continuous functions. -/
def SharpCumulantLimits : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∀ (m : ℕ) (obs : Fin m → ℝ), (∀ k, obs k ∈ Icc 0 T) →
      (∀ r : ℕ, 1 ≤ r → ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, (phaseCumulant ε T f₀ Γ L obs r).totalVariation univ ≤
          ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹)) ∧
      ∀ r ∈ Icc 1 2, ∃ ν : SignedMeasure (Fin r → Fin m → Phase), ∀ g : (Fin r → Fin m → Phase) →ᵇ ℝ,
        Tendsto (fun ε => activity ε ^ (r - 1) * signedIntegral (phaseCumulant ε T f₀ Γ L obs r) g)
          (𝓝[>] 0) (𝓝 (signedIntegral ν g))
/-- `∑_k ζ_{t_k}(φ_k)` for the pasted dynamics converges in law to `N(0, v)`, with `v` from the covariance (2.23). -/
def PastedFddLimit (T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ) (Γ L : ℕ) {m : ℕ} (obs : Fin m → ℝ)
    (φ : Fin m → Phase → ℝ) : Prop :=
  ∃ v : ℝ≥0, (v : ℝ) = ∑ i, ∑ j, fluctuationCov f (obs i, φ i) (obs j, φ j) ∧
    ∀ g : ℝ →ᵇ ℝ, Tendsto (fun ε => ∫ ω, g (∑ k, centeredField ε f₀ (pastedDynamics ε T Γ L) (φ k) (obs k) ω)
      ∂(grandCanonicalLaw ε f₀)) (𝓝[>] 0) (𝓝 (∫ x, g x ∂(gaussianReal 0 v)))
open scoped ContDiff in
/-- **Published result 5** [O, Proposition 6.2]: this limit for all `C_c^∞` tests. -/ def PastedGaussianLimit : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∀ (m : ℕ) (obs : Fin m → ℝ) (φ : Fin m → Phase → ℝ),
      (∀ k, obs k ∈ Icc 0 T) → (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k)) → PastedFddLimit T f₀ f Γ L obs φ
/-- **Published result 6** [O, Proposition 7.1]. The hard-sphere motion and the pasted motion from the same
configuration differ at some time in `[0, T]` with probability at most `C ε^{1+η}`, for some `η > 0`. -/
def DiscrepancyBound : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      grandCanonicalLaw ε f₀ {ω | ∃ t ∈ Icc 0 T, hardSphereDynamics ε T ω.1 ω.2 t ≠ pastedDynamics ε T Γ L ω.1 ω.2 t} ≤
        ENNReal.ofReal (C * ε ^ (1 + η))
/-! ## Collision histories (`Defs/CollisionDiagram.lean`) -/
namespace Proofs.Kinetic
/-- The discriminant. -/ def crossingDisc (ε : ℝ) (d u : Vec3) : ℝ := dot3 d u ^ 2 - normSq3 u * (normSq3 d - ε ^ 2)
/-- The first time when two flights `t ↦ x + t v` have distance `ε`, if their velocities differ and
`crossingDisc ≥ 0`. -/ def crossingTime (ε : ℝ) (a b : Phase) : ℝ :=
  (-dot3 (sub3 a.1 b.1) (sub3 a.2 b.2) - Real.sqrt (crossingDisc ε (sub3 a.1 b.1) (sub3 a.2 b.2))) /
    normSq3 (sub3 a.2 b.2)
/-- The flight through `y` at time `t`. -/ def flightThrough (t : ℝ) (y v : Vec3) : Phase := (y - t • v, v)
open Classical in
/-- One contact `(i, j, scatter)`: its time and the new flights, or nothing without a transversal incoming crossing. -/
def contactStep {ι : Type*} [DecidableEq ι] (ε : ℝ) (c : ι × ι × Bool) (F : ι → Phase) : Option (ℝ × (ι → Phase)) :=
  if 0 < crossingDisc ε (sub3 (F c.1).1 (F c.2.1).1) (sub3 (F c.1).2 (F c.2.1).2) ∧
      0 < normSq3 (sub3 (F c.1).2 (F c.2.1).2) then
    let t := crossingTime ε (F c.1) (F c.2.1)
    let y := (F c.1).1 + t • (F c.1).2
    let y' := (F c.2.1).1 + t • (F c.2.1).2
    let k := smul3 ε⁻¹ (sub3 y y')
    some (t, if c.2.2 then
      Function.update (Function.update F c.1 (flightThrough t y (postCollisionV (F c.1).2 (F c.2.1).2 k))) c.2.1
        (flightThrough t y' (postCollisionVStar (F c.1).2 (F c.2.1).2 k))
      else F)
  else none
/-- A prescribed list of contacts, one after the other: the contact times and the final flights. -/
noncomputable def runHistory {ι : Type*} [DecidableEq ι] (ε : ℝ) :
    List (ι × ι × Bool) → (ι → Phase) → Option (List ℝ × (ι → Phase))
  | [], F => some ([], F)
  | c :: cs, F => (contactStep ε c F).bind fun p => (runHistory ε cs p.2).map fun q => (p.1 :: q.1, q.2)
/-- A history of contacts in `L` slabs with `r` root lines [O, Definition 3.2]. A line starts at the lower end of a
slab. -/
structure Diagram (L r : ℕ) where
  /-- The number of the other lines whose last slab is `i`. -/ fresh : Fin L → ℕ
  /-- The first slab of each line. -/ birth : Fin r ⊕ (Σ i : Fin L, Fin (fresh i)) → Fin L
  /-- The contacts in each slab in a prescribed order. `Realizes` asks that it is the order in time. -/
  contacts : Fin L → List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × Bool)
  /-- The initial links. -/ links : List ((Fin r ⊕ Σ i : Fin L, Fin (fresh i)) × (Fin r ⊕ Σ i : Fin L, Fin (fresh i)))
namespace Diagram
variable {L r : ℕ} (G : Diagram L r)
/-- The lines: the roots and the fresh lines. -/ abbrev Line : Type := Fin r ⊕ Σ i : Fin L, Fin (G.fresh i)
/-- The line is present in slab `i`. -/ def IsPresent (i : Fin L) : G.Line → Prop
  | .inl a => G.birth (.inl a) ≤ i
  | .inr p => G.birth (.inr p) ≤ i ∧ i ≤ p.1
/-- The line is present in slab `i`, and it continues above it or is a root. -/ def IsTop (i : Fin L) : G.Line → Prop
  | .inl a => G.birth (.inl a) ≤ i
  | .inr p => G.birth (.inr p) ≤ i ∧ i < p.1
/-- The number of lines in slab `i`. -/ def lineCount (i : Fin L) : ℕ := Nat.card {l : G.Line // G.IsPresent i l}
/-- Two lines touch in slab `i`. -/ def Touches (i : Fin L) (a b : G.Line) : Prop := ∃ s, (a, b, s) ∈ G.contacts i
/-- All contacts in the prescribed order, each with its slab. -/ def timeline : List (Fin L × G.Line × G.Line × Bool) :=
  (List.finRange L).flatMap fun i => (G.contacts i).map fun c => (i, c)
/-- The flights from the states `z` at the start. -/ def startFlights (τ : ℝ) (z : G.Line → Phase) : G.Line → Phase :=
  fun l => flightThrough ((G.birth l : ℕ) * τ) (z l).1 (z l).2
/-- From the states `z` the contacts happen at the times `ts`, one after the other, each in its slab. -/
def Realizes (ε τ : ℝ) (z : G.Line → Phase) (ts : List ℝ) : Prop :=
  (runHistory ε (G.timeline.map Prod.snd) (G.startFlights τ z)).map Prod.fst = some ts ∧ ts.Pairwise (· < ·) ∧
    List.Forall₂ (fun t c => ((c.1 : ℕ) : ℝ) * τ < t ∧ t < ((c.1 : ℕ) + 1 : ℝ) * τ) ts G.timeline
end Diagram
/-- The starting densities have the Gaussian bound `∑_a sup_{|x - a| ≤ 1, v} e^{b|v|²} g_i(x, v) ≤ B` of [O, (4.16)]. -/
def IsBirthFamily {L : ℕ} (b B : ℝ) (g : Fin L → Phase → ℝ≥0∞) : Prop :=
  ∀ i, Measurable (g i) ∧ ∃ S : (Fin 3 → ℤ) → ℝ, (∀ a, 0 ≤ S a) ∧ HasSum S B ∧
    ∀ (a : Fin 3 → ℤ) (x v : Vec3), norm3 (sub3 x fun k => (a k : ℝ)) ≤ 1 →
      g i (x, v) ≤ ENNReal.ofReal (S a * Real.exp (-(b * normSq3 v)))
end Proofs.Kinetic
/-! ## The collision expansion and published results 7 to 13 (`Defs/ExpansionInputs.lean`) -/
section
open Finset Classical
variable {V : Type} [Finite V]
/-- The cap `A_i` of [O, (3.1)] for lines. -/ def rootCap (ε : ℝ) (L i : ℕ) : ℕ := ⌈|Real.log ε|⌉₊ ^ (900 ^ (L - i))
/-- Diameter `ε`, length `τ`, particle cap `Λ`, excess cap `Γ` and cluster cap `M` of a slab. -/ structure Slab where
  ε : ℝ
  τ : ℝ
  Λ : ℕ
  Γ : ℕ
  M : ℕ
/-- Slab `i` of the pasted dynamics, counted from `0`. -/
def slabOf (ε T : ℝ) (Γ L i : ℕ) : Slab := ⟨ε, T / L, sizeCap ε L (i + 1), Γ, sizeCap ε L (i + 1) / 2⟩
/-- The pasted rule on one slab `[0, τ]` with a constant particle cap. -/
def slabRule (ε τ : ℝ) (Λ Γ : ℕ) : CollisionRule := fun _ Z t i j => (mergedCluster ε τ Z t i j).ncard ≤ Λ ∧
    {e ∈ slabCollisions ε τ Z t | e.2.1 ∈ mergedCluster ε τ Z t i j}.ncard + 2 ≤ Γ + (mergedCluster ε τ Z t i j).ncard
/-- Lebesgue measure on the points of the labels `V`. -/ def phaseVolume (V : Type) [Finite V] : Measure (V → Phase) :=
  letI := Fintype.ofFinite V
  volume
/-- A motion of the labels `V` as a motion of `Fin |V|`. -/
def onFin (Z : ℝ → V → Phase) : ℝ → Fin (Nat.card V) → Phase := fun t k => Z t ((Finite.equivFin V).symm k)
/-- `a` and `b` have an incoming contact at time `t`. -/
def Meets (ε : ℝ) (Z : ℝ → V → Phase) (t : ℝ) (a b : V) : Prop :=
  IsIncomingContact ε (onFin Z) t (Finite.equivFin V a) (Finite.equivFin V b)
/-- `a` and `b` have an elastic collision at `t`. -/
def Scatters (ε : ℝ) (Z : ℝ → V → Phase) (t : ℝ) (a b : V) : Prop :=
  IsCollision ε (onFin Z) t (Finite.equivFin V a) (Finite.equivFin V b)
/-- The class `q` of a partition, as a type of labels. -/
abbrev ClassOf {V : Type} (π : Setoid V) (q : Quotient π) : Type := {l : V // Quotient.mk π l = q}
/-- The connected graph sum [O, (4.4)], `∑_G ∏_{e ∈ E(G)} (-a_e)` over the connected graphs on `W`. -/
def ursell {W : Type} [Finite W] (a : W → W → Prop) : ℤ :=
  ∑ᶠ G : SimpleGraph W, if G.Connected ∧ ∀ x y, G.Adj x y → a x y then (-1) ^ Nat.card G.edgeSet else 0
/-- A partition of `V` into blocks and of each block into clusters. -/
abbrev Layer (V : Type) : Type := Σ 𝓑 : Setoid V, ∀ b : Quotient 𝓑, Setoid (ClassOf 𝓑 b)
/-- Every block contains a root. -/
def Layer.IsRooted {S J : Type} (y : Layer (S ⊕ J)) : Prop := ∀ b : Quotient y.1, ∃ a : S, Quotient.mk y.1 (.inl a) = b
/-- The stopped forests of [O, Lemma 4.2] for the cap `M`. -/
structure IsStoppedForest {W : Type} (M : ℕ) (root : W → Prop) (F : SimpleGraph W) : Prop where
  acyclic : F.IsAcyclic
  rooted : ∀ c : F.ConnectedComponent, ∃ w, root w ∧ F.connectedComponentMk w = c
  one_large : ∃ c₀ : F.ConnectedComponent, M ≤ c₀.supp.ncard ∧ c₀.supp.ncard ≤ 2 * M - 2 ∧
    ∀ c : F.ConnectedComponent, c ≠ c₀ → c.supp.ncard < M
namespace Slab
variable (Q : Slab)
/-- The rule of the slab accepts the contact `(t, a, b)`. -/ def Accepts (Z : ℝ → V → Phase) (t : ℝ) (a b : V) : Prop :=
  slabRule Q.ε Q.τ Q.Λ Q.Γ _ (onFin Z) t (Finite.equivFin V a) (Finite.equivFin V b)
/-- The motion of the labels `V` alone on the slab, at time `t`. -/ def flow (X : V → Phase) (t : ℝ) (l : V) : Phase :=
  sphereDynamics Q.ε Q.τ (slabRule Q.ε Q.τ Q.Λ Q.Γ) (Nat.card V) (fun k => X ((Finite.equivFin V).symm k)) t
    (Finite.equivFin V l)
/-- `κ_V = 1`: the collisions of this motion connect all labels of `V`. -/ def IsCluster (X : V → Phase) : Prop :=
  ∀ a b : V, Relation.EqvGen (fun a b => ∃ t ∈ Ioc 0 Q.τ, Scatters Q.ε (Q.flow X) t a b) a b
/-- Each class of `𝒞` moves as if alone. -/ def clusterFlow (𝒞 : Setoid V) (X : V → Phase) (t : ℝ) (l : V) : Phase :=
  Q.flow (V := ClassOf 𝒞 (Quotient.mk 𝒞 l)) (fun k => X k) t ⟨l, rfl⟩
/-- `a(C, D) = 1` for two classes: in this motion they have an incoming contact that the rule would accept. -/
def Clash (𝒞 : Setoid V) (X : V → Phase) (q q' : Quotient 𝒞) : Prop :=
  q ≠ q' ∧ ∃ t ∈ Ioc 0 Q.τ, ∃ a b : V, Quotient.mk 𝒞 a = q ∧ Quotient.mk 𝒞 b = q' ∧
    Meets Q.ε (Q.clusterFlow 𝒞 X) t a b ∧ Q.Accepts (Q.clusterFlow 𝒞 X) t a b
/-- The summand of [O, (4.2)] for the partition `𝒞` is one. -/ def IsAutonomous (𝒞 : Setoid V) (X : V → Phase) : Prop :=
  (∀ q, Q.IsCluster fun k : ClassOf 𝒞 q => X k) ∧ ∀ q q', ¬ Q.Clash 𝒞 X q q'
/-- `∏_C κ_C u(B)` for a block with fewer than `M` clusters. -/ def blockWeight (𝒞 : Setoid V) (X : V → Phase) : ℤ :=
  if (∀ q, Q.IsCluster fun k : ClassOf 𝒞 q => X k) ∧ Nat.card (Quotient 𝒞) < Q.M then ursell (Q.Clash 𝒞 X) else 0
/-- The weight of a layer in [O, (4.9)]. -/
def layerWeight (y : Layer V) (X : V → Phase) : ℤ := ∏ᶠ b, Q.blockWeight (y.2 b) fun k => X k
/-- The motion of a layer. -/ def layerFlow (y : Layer V) (X : V → Phase) (t : ℝ) (l : V) : Phase :=
  Q.clusterFlow (y.2 (Quotient.mk y.1 l)) (fun k => X k) t ⟨l, rfl⟩
/-- The kernel [O, (4.9)] with the roots `S` and the fresh labels `J`, applied to a function `φ` of the roots. -/
def kernel (S J : Type) [Finite S] [Finite J] (φ : (S → Phase) → ℝ) (X : S ⊕ J → Phase) : ℝ :=
  ∑ᶠ y : Layer (S ⊕ J), if y.IsRooted then (Q.layerWeight y X : ℝ) * φ (fun a => Q.layerFlow y X Q.τ (.inl a)) else 0
/-- The stopped kernel of [O, Section 4.2], applied to a function `φ` of the roots. -/
def stoppedKernel (S J : Type) [Finite S] [Finite J] (φ : (S → Phase) → ℝ) (X : S ⊕ J → Phase) : ℝ :=
  ∑ᶠ p : Σ 𝒞 : Setoid (S ⊕ J), SimpleGraph (Quotient 𝒞), if (∀ q, Q.IsCluster fun k : ClassOf p.1 q => X k) ∧
        IsStoppedForest Q.M (fun q => ∃ a : S, Quotient.mk p.1 (.inl a) = q) p.2 ∧
        ∀ q q', p.2.Adj q q' → Q.Clash p.1 X q q'
    then φ fun a => Q.clusterFlow p.1 X Q.τ (.inl a) else 0
/-- A bound for the number of fresh labels. -/ def freshBound (s : ℕ) : ℕ := (s + 1) * (Q.M - 1) * Q.Λ
end Slab
/-- The integral of `φ` against the initial factorial measure [O, (2.1)]. -/
def initialIntegral (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (V : Type) [Finite V] (φ : (V → Phase) → ℝ) : ℝ :=
  ∫ z, φ (fun l => z (Finite.equivFin V l)) ∂(factorialMeasure ε f₀ (fun _ z k => z k) (Nat.card V))
/-- The retained hierarchy `F̂_i = ℒ_i ⋯ ℒ_1 F_0` of [O, (4.17)], as a functional of `φ`. -/
noncomputable def retained (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) :
    ℕ → ∀ (V : Type) [Finite V], ((V → Phase) → ℝ) → ℝ
  | 0, V, _, φ => initialIntegral ε f₀ V φ
  | i + 1, V, _, φ => ∑ j ∈ range ((slabOf ε T Γ L i).freshBound (Nat.card V) + 1),
      activity ε ^ j / j.factorial * retained ε T f₀ Γ L i (V ⊕ Fin j) ((slabOf ε T Γ L i).kernel V (Fin j) φ)
/-- The stopped operator `ℰ_{i+1}` of [O, (4.11), (4.12)], applied to `F̂_i`. -/
def stoppedRetained (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L i : ℕ) (V : Type) [Finite V] (φ : (V → Phase) → ℝ) : ℝ :=
  ∑ j ∈ range ((slabOf ε T Γ L i).freshBound (Nat.card V) + 1), activity ε ^ j / j.factorial *
      retained ε T f₀ Γ L i (V ⊕ Fin j) ((slabOf ε T Γ L i).stoppedKernel V (Fin j) φ)
/-- The densities `g_0, ..., g_L` of [O, (4.15)]: `g_0` belongs to the first factorial measure,
`g_{i+1} = ℒ_{i+1,1}((g_i^{⊗q})_q)`. -/
def IsIndependentFamily (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) (g : ℕ → Phase → ℝ) : Prop :=
  (∀ i ≤ L, Measurable (g i)) ∧ (∀ φ : Phase → ℝ, Measurable φ → (∃ C, ∀ z, |φ z| ≤ C) →
    ∫ z, g 0 z * φ z = initialIntegral ε f₀ Unit fun y => φ (y ())) ∧
  ∀ i < L, ∀ φ : Phase → ℝ, Measurable φ → (∃ C, ∀ z, |φ z| ≤ C) →
    ∫ z, g (i + 1) z * φ z = ∑ j ∈ range ((slabOf ε T Γ L i).freshBound 1 + 1), activity ε ^ j / j.factorial *
      ∫ z : Unit ⊕ Fin j → Phase, (∏ l, g i (z l)) * (slabOf ε T Γ L i).kernel Unit (Fin j) (fun y => φ (y ())) z
/-- The link kernel `1{|x - x'| ≤ ρ} + δ`. -/
def linkKernel (ρ δ : ℝ) (z z' : Phase) : ℝ := (open Classical in if norm3 (sub3 z.1 z'.1) ≤ ρ then 1 else 0) + δ
/-- The weight [O, (3.4)] of an initial link. -/
def historyLink (ε : ℝ) (z z' : Phase) : ℝ := if norm3 (sub3 z.1 z'.1) ≤ ε then 1 else ε ^ (1 / 81 : ℝ)
/-- `∑_t ∏_{(p, q) ∈ t} k(z_p, z_q)` over the trees `t` on `V`. -/
def treeSum (k : Phase → Phase → ℝ) (z : V → Phase) : ℝ :=
  ∑ᶠ t : SimpleGraph V, if t.IsTree then ∏ᶠ e : t.edgeSet, k (z (Quot.out e.1).1) (z (Quot.out e.1).2) else 0
/-- The function `c_h`, `h = |V|`, on the labels. -/
def onLabels (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) (z : V → Phase) : ℝ :=
  c (Nat.card V) fun k => z ((Finite.equivFin V).symm k)
/-- `c_h` are the densities of the initial factorial cumulants [O, (2.2)]. -/
structure IsInitialCumulant (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (c : ∀ h : ℕ, (Fin h → Phase) → ℝ) : Prop where
  measurable : ∀ h, Measurable (c h)
  symmetric : ∀ h (σ : Equiv.Perm (Fin h)) z, c h (z ∘ σ) = c h z
  expansion : ∀ h, ∀ φ : (Fin h → Phase) → ℝ, Measurable φ → (∃ C, ∀ z, |φ z| ≤ C) → initialIntegral ε f₀ (Fin h) φ =
      ∫ z : Fin h → Phase, φ z * ∑ᶠ π : Setoid (Fin h), ∏ᶠ q : Quotient π, onLabels c fun l : ClassOf π q => z l
namespace Proofs.Kinetic.Diagram
variable {L r : ℕ} (G : Diagram L r)
/-- The lines connected with `l` by the elastic collisions of slab `i`. -/
def clusterOf (i : Fin L) (l : G.Line) : Set G.Line :=
  {k | Relation.EqvGen (fun a b => (a, b, true) ∈ G.contacts i) l k}
/-- The lines connected with `l` by the contacts of slab `i`. -/
def componentOf (i : Fin L) (l : G.Line) : Set G.Line := {k | Relation.EqvGen (G.Touches i) l k}
/-- The lines that are present in slab `i`. -/ def present (i : Fin L) : Set G.Line := {l | G.IsPresent i l}
/-- The cycle excess of slab `i`: contacts minus lines plus components. -/
def excess (i : Fin L) : ℕ := (G.contacts i).length + (G.componentOf i '' G.present i).ncard - G.lineCount i
/-- The complexity [O, (3.5)]. `tied` are the lines that depend on another line at time zero. -/
def complexity (tied : G.Line → Prop) : ℕ := Nat.card {l // tied l} + ∑ i, (Nat.card {l // G.IsTop i l} + G.excess i)
/-- The line has an initial link. -/ def IsLinked (l : G.Line) : Prop := ∃ e ∈ G.links, e.1 = l ∨ e.2 = l
/-- Conditions (i), (ii), (iv) of [O, Definition 3.2]. All `r` roots continue to time zero, see [O, Lemma 3.4 (iii)]. -/
structure IsLayered (ε : ℝ) (Γ : ℕ) (tied : G.Line → Prop) : Prop where
  root_birth : ∀ a : Fin r, (G.birth (.inl a) : ℕ) = 0
  birth_le : ∀ p : (Σ i : Fin L, Fin (G.fresh i)), G.birth (.inr p) ≤ p.1
  contacts_present : ∀ i, ∀ c ∈ G.contacts i, G.IsPresent i c.1 ∧ G.IsPresent i c.2.1 ∧ c.1 ≠ c.2.1
  /-- (ii): every component contains a line that continues above the slab. -/
  rooted : ∀ i l, G.IsPresent i l → ∃ l', G.IsTop i l' ∧ Relation.EqvGen (G.Touches i) l l'
  /-- (i): at most `A_i` lines continue above the slab, with room for `r` more lines. -/
  top_le : ∀ i : Fin L, Nat.card {l // G.IsTop i l} + r ≤ rootCap ε L (i + 1)
  /-- (i): a cluster has at most `Λ_i` lines and excess at most `Γ`, and a component has fewer than `Λ_i` clusters. -/
  cluster_le : ∀ (i : Fin L) l, (G.clusterOf i l).ncard ≤ sizeCap ε L (i + 1)
  cluster_excess_le : ∀ (i : Fin L) l,
    ((G.contacts i).filter fun c => c.2.2 = true ∧ c.1 ∈ G.clusterOf i l).length + 1 ≤ Γ + (G.clusterOf i l).ncard
  component_lt : ∀ (i : Fin L) l, (G.clusterOf i '' G.componentOf i l).ncard < sizeCap ε L (i + 1)
  /-- (ii): the contacts without scattering form a forest on the clusters. -/
  forest : ∀ i, ((G.contacts i).filter fun c => c.2.2 = false).length + (G.componentOf i '' G.present i).ncard =
    (G.clusterOf i '' G.present i).ncard
  /-- (iv): a fresh line that continues above slab `i` is connected in the slab with another such line, or with a line
  that comes from below, or, in the first slab, with a tied line or a root. -/
  continued : ∀ (i : Fin L) (p : Σ i : Fin L, Fin (G.fresh i)), G.IsTop i (.inr p) →
    (∃ l', l' ≠ .inr p ∧ G.IsTop i l' ∧ l' ∈ G.componentOf i (.inr p)) ∨
      ∃ l' ∈ G.componentOf i (.inr p), G.IsPresent i l' ∧
        (G.birth l' < i ∨ ((i : ℕ) = 0 ∧ (tied l' ∨ ∃ a, l' = .inl a)))
/-- (iii): the initial links form a forest on lines that start at time zero. -/ structure HasForestLinks : Prop where
  links_birth : ∀ e ∈ G.links, (G.birth e.1 : ℕ) = 0 ∧ (G.birth e.2 : ℕ) = 0
  links_forest : ∀ (before after : List (G.Line × G.Line)) (e : G.Line × G.Line), G.links = before ++ e :: after →
    ¬ Relation.EqvGen (fun a b => (a, b) ∈ before) e.1 e.2
/-- The normalized positive integral [O, (3.9)] of a history with the starting densities `g`. -/
def historyIntegral (ε τ : ℝ) (g : Fin L → Phase → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (activity ε ^ (∑ i, G.fresh i)) * ∫⁻ z in {z | ∃ ts, G.Realizes ε τ z ts}, (∏ l, g (G.birth l) (z l)) *
      (G.links.map fun e => ENNReal.ofReal (historyLink ε (z e.1) (z e.2))).prod
end Proofs.Kinetic.Diagram
local instance historySum._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
open Proofs.Kinetic in
/-- The sum in [O, Theorem 3.3 (a)] over the histories with `r` designated roots, `n` contacts and complexity `ρ`. The
factor in front removes the count of the labellings. -/
def historySum (ε T : ℝ) (Γ L r n ρ : ℕ) (g : Fin L → Phase → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' G : Diagram L r, if G.IsLayered ε Γ G.IsLinked ∧ G.HasForestLinks ∧ ∑ i, (G.contacts i).length = n ∧
      G.complexity G.IsLinked = ρ then
    (2 ^ G.links.length * (G.links.length.factorial : ℝ≥0∞) * ∏ i, ((G.fresh i).factorial : ℝ≥0∞))⁻¹ *
      G.historyIntegral ε (T / L) g else 0
local instance TruncatedFlowRegular._proof_1 (N : ℕ) :
    OuterMeasureClass (@Measure (Fin N → Phase) MeasureSpace.toMeasurableSpace) (Fin N → Phase) :=
  Measure.instOuterMeasureClass
/-- **Published result 7** [O, Section 3.1], from [DHM, Definition 4.3 and Proposition 4.5]. On one slab the capped
motion exists for almost every configuration, and no two incoming contacts happen at the same time. At each time the
flow map is almost everywhere measurable, and preimages of null sets are null sets. This last clause follows from [DHM,
(4.4)] and is not printed there. -/
def TruncatedFlowRegular : Prop :=
  ∀ (ε τ : ℝ) (Λ Γ N : ℕ), 0 < ε → 0 < τ → (∀ᵐ z : Fin N → Phase, ∃ Z, IsSphereMotion ε τ (slabRule ε τ Λ Γ) z Z ∧
      ∀ t ∈ Icc 0 τ, ∀ i j k l, IsIncomingContact ε Z t i j → IsIncomingContact ε Z t k l →
        (k = i ∧ l = j) ∨ (k = j ∧ l = i)) ∧
    ∀ t ∈ Icc 0 τ, AEMeasurable (fun z : Fin N → Phase => sphereDynamics ε τ (slabRule ε τ Λ Γ) N z t) ∧
      (volume : Measure (Fin N → Phase)).map (fun z => sphereDynamics ε τ (slabRule ε τ Λ Γ) N z t) ≪ volume
/-- **Published result 8** [O, Lemma 4.1]. For almost every configuration exactly one partition has the summand one in
[O, (4.2)], and each of its classes moves as if it were alone. -/
def AutonomousPartition : Prop :=
  ∀ Q : Slab, 0 < Q.ε → 0 < Q.τ → ∀ (V : Type) [Finite V], ∀ᵐ X ∂(phaseVolume V),
    ∃ 𝒞 : Setoid V, Q.IsAutonomous 𝒞 X ∧ (∀ 𝒞', Q.IsAutonomous 𝒞' X → 𝒞' = 𝒞) ∧
      ∀ t ∈ Icc 0 Q.τ, ∀ l, Q.clusterFlow 𝒞 X t l = Q.flow X t l
/-- The Gaussian norm of `g` in [O, (1.1)] is at most `B`. -/ def HasGaussianBound (b B : ℝ) (g : Phase → ℝ) : Prop :=
  ∃ S : (Fin 3 → ℤ) → ℝ, (∀ a, 0 ≤ S a) ∧ HasSum S B ∧
    ∀ (a : Fin 3 → ℤ) (x v : Vec3), norm3 (sub3 x fun k => (a k : ℝ)) ≤ 1 →
      |g (x, v)| ≤ S a * Real.exp (-(b * normSq3 v))
local instance slabExponent._proof_1 : Nat.AtLeastTwo (9 + 1) := Nat.instAtLeastTwoHAddOfNat 9
/-- `β_i` of [O, (3.2)]. -/ def slabExponent (β : ℝ) (L i : ℕ) : ℝ := (1 - i / (10 * L)) * (β / 2)
local instance slabGain._proof_1 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2 in
/-- `θ_i` of [O, (3.2)]. -/ def slabGain (L i : ℕ) : ℝ := (1 - i / (10 * L)) * (1 / 3 ^ 11)
/-- **Published result 9** [O, Lemma 3.1, (3.3)]: a Gaussian bound, uniform in time. -/ def KineticEnvelope : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, HasGaussianBound β B fun z => f t z.1 z.2
/-- **Published result 10** [O, Proposition 4.5, (4.16)]. The `g_i` differ from the Boltzmann solution
at the time `i T / L` by at most `ε^{θ_i}`, in the Gaussian norm with the exponent `β_i`. -/
def IndependentFactors : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      ∃ g : ℕ → Phase → ℝ, IsIndependentFamily ε T f₀ Γ L g ∧ ∀ i ≤ L,
        HasGaussianBound (slabExponent β L i) (ε ^ slabGain L i) fun z => g i z - f (i * (T / L)) z.1 z.2
/-- **Published result 11** [O, Proposition 2.1 (i), (ii)]. Sums over trees of links bound the initial cumulants. -/
def InitialCumulants : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∃ (C : ℕ) (ε₀ : ℝ) (c : ℝ → ∀ h : ℕ, (Fin h → Phase) → ℝ), 0 < ε₀ ∧ (∀ ε ∈ Ioc 0 ε₀, IsInitialCumulant ε f₀ (c ε) ∧
        (∀ z, 0 ≤ c ε 1 z ∧ c ε 1 z ≤ f₀ (z 0).1 (z 0).2) ∧
        ∀ h, 2 ≤ h → ∀ z, |c ε h z| ≤ ((C * h : ℕ) : ℝ) ^ (C * h) * (∏ k, f₀ (z k).1 (z k).2) *
          treeSum (linkKernel ε (ε ^ (1 / 81 : ℝ))) z) ∧
      ∀ h D : ℕ, 2 ≤ h → ∃ R : ℝ, 0 ≤ R ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ z,
        |c ε h z| ≤ R * (∏ k, f₀ (z k).1 (z k).2) * treeSum (linkKernel (R * ε) (ε ^ D)) z
/-- **Published result 12** [O, (4.24)], from the proof of [O, Lemma 4.8]. The stopped sum is at most
`e^{-c Λ_{i+1}}`. -/
def StoppedSumBound : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∀ i < L, ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      ∀ (V : Type) [Finite V], 2 * Nat.card V ≤ rootCap ε L (i + 1) →
        ∀ φ : (V → Phase) → ℝ, Measurable φ → (∀ y, |φ y| ≤ 1) →
          |stoppedRetained ε T f₀ Γ L i V φ| ≤ Real.exp (-(c * sizeCap ε L (i + 1)))
/-- **Published result 13** [O, Theorem 3.3 (a), (3.10)] with [O, Lemma 3.4 (iii)]. This joins two printed statements.
The sum over the histories with `n` contacts and complexity `ρ` is at most `C^n τ^{n/10} ε^{c ρ} |log ε|^{C₁ ρ}`, up to
a constant and a factor `ε^{-r/81}` for the `r` designated roots. -/
def CoarseHistoryBound : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∀ b B : ℝ, 0 < b → ∀ᶠ Γ : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ r : ℕ, ∃ c C₁ ε₀ : ℝ,
      0 < c ∧ 0 ≤ C₁ ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ g : Fin L → Phase → ℝ≥0∞, Proofs.Kinetic.IsBirthFamily b B g →
        ∀ n ρ : ℕ, historySum ε T Γ L r n ρ g ≤
          ENNReal.ofReal (C₁ * (C ^ n * (T / L) ^ (n / 10 : ℝ)) * (ε ^ (c * ρ) * |Real.log ε| ^ (C₁ * ρ)) *
            ε ^ (-(r / 81 : ℝ)))
end
/-! ## The fluctuating fluid around a moving background (`Defs/FluctuatingFluid.lean`) -/
/-- `F` is the solution of Theorem 4.1 for `(u, θ)`: a classical solution of (4.1) with the initial density (4.3)
and a bound `C √M`. -/
structure IsFluidBackground (κ T : ℝ) (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  classical : IsClassicalBoltzmannSolution κ T F
  initial : ∀ x v : Vec3, F 0 x v = unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)
  bounded : ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F t x v| ≤ C * Real.sqrt (unitMaxwellian v)
section
local instance lerayField._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1
local instance lerayField._proof_2 : Nat.AtLeastTwo (2 + 1) := Nat.instAtLeastTwoHAddOfNat 2
/-- The projection `ℙ w` on solenoidal fields, by its Fourier transform. -/
def lerayField (w : Vec3 → Vec3) (x : Vec3) : Vec3 := fun a => (2 * Real.pi) ^ (-(3 : ℝ)) *
    (∫ k : Vec3, Complex.exp (Complex.I * (dot3 k x : ℂ)) * transverseProjC k (vecFourierTransform3D w k) a).re
/-- The test `H(ℙ w, φ)(x, v) = v · (ℙ w)(x) + e(v) φ(x) / c`. -/
def hydroKineticTest (f : FluidTest) : Vec3 → Vec3 → ℝ := fun x v => hydroTest (lerayField f.w x) (f.φ x) v
/-- A time-dependent pair `(w, φ)` with the pressure `q` of the projection in (6.12). -/ structure BackwardPair where
  w : ℝ → Vec3 → Vec3
  φ : ℝ → Vec3 → ℝ
  q : ℝ → Vec3 → ℝ
/-- `z` solves the backward equations (6.12)-(6.13) on `[0, t]` with the terminal value `(w₁, φ₁)`: `∇ · w = 0`,
`-∂_s w = ν Δ w + ℙ{(u · ∇) w + (∇w)ᵀ u + θ ∇φ}`, `-∂_s φ = D Δ φ + u · ∇φ`, where `ℙ G = G + ∇q`. -/
structure IsBackwardFluid (ν D : ℝ) (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ) (t : ℝ)
    (w₁ : Vec3 → Vec3) (φ₁ : Vec3 → ℝ) (z : BackwardPair) : Prop where
  sobolev_w : ∀ i : Fin 3, IsSobolevCurve t (fun s x => z.w s x i)
  sobolev_φ : IsSobolevCurve t z.φ
  sobolev_q : IsSobolevCurve t z.q
  terminal_w : ∀ x : Vec3, z.w t x = w₁ x
  terminal_φ : ∀ x : Vec3, z.φ t x = φ₁ x
  divergence_free : ∀ s ∈ Icc 0 t, ∀ x : Vec3, ∑ i : Fin 3, gradScalar3D (fun y => z.w s y i) x i = 0
  velocity : ∀ s ∈ Icc 0 t, ∀ (x : Vec3) (i : Fin 3), HasDerivWithinAt (fun r => z.w r x i)
      (-(ν * laplacian3D (fun y => z.w s y i) x + ∑ j : Fin 3, u s x j * gradScalar3D (fun y => z.w s y i) x j +
        ∑ j : Fin 3, gradScalar3D (fun y => z.w s y j) x i * u s x j +
        θ s x * gradScalar3D (z.φ s) x i + gradScalar3D (z.q s) x i)) (Icc 0 t) s
  temperature : ∀ s ∈ Icc 0 t, ∀ x : Vec3, HasDerivWithinAt (fun r => z.φ r x)
      (-(D * laplacian3D (z.φ s) x + dot3 (u s x) (gradScalar3D (z.φ s) x))) (Icc 0 t) s
open Classical in
/-- The solution of (6.12)-(6.13) with the terminal value `(ℙ w, φ)`, or `0` if there is none. It exists if `ν > 0`,
`D > 0` and `(u, θ)` is a strong solution of (4.2) on `[0, T]` with `0 ≤ t ≤ T`. -/
def backwardFluid (ν D : ℝ) (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ) (t : ℝ) (f : FluidTest) : BackwardPair :=
  if h : ∃ z, IsBackwardFluid ν D u θ t (lerayField f.w) f.φ z then h.choose else ⟨0, 0, 0⟩
/-- The covariance of the initial white noises tested with `(w₀, φ₀)`. -/
def fluidInitialCov (a b : BackwardPair) : ℝ :=
  ∫ x : Vec3, (dot3 (a.w 0 x) (b.w 0 x) + 1 / thermalHeatCapacity * (a.φ 0 x * b.φ 0 x))
/-- The covariance density at `x` of the stress and heat-flux noises, tested with `-∇w, -∇φ`. -/
def fluxNoiseIntegrand (ν D : ℝ) (a b : BackwardPair) (s : ℝ) (x : Vec3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, 2 * ν * isotropicRank4 i j k l *
      gradScalar3D (fun y => a.w s y i) x j * gradScalar3D (fun y => b.w s y k) x l) +
    ∑ i : Fin 3, ∑ j : Fin 3, 2 * D / thermalHeatCapacity * kroneckerDelta i j *
      gradScalar3D (a.φ s) x i * gradScalar3D (b.φ s) x j
/-- The covariance of `U_t(w) + Θ_t(φ)` and `U_{t'}(w') + Θ_{t'}(φ')` for the Gaussian solution of (6.3)-(6.4). -/
def fluidCov (ν D : ℝ) (u : ℝ → Vec3 → Vec3) (θ : ℝ → Vec3 → ℝ) (p q : ℝ × FluidTest) : ℝ :=
  fluidInitialCov (backwardFluid ν D u θ p.1 p.2) (backwardFluid ν D u θ q.1 q.2) +
    ∫ s in Ioo (0 : ℝ) (min p.1 q.1), ∫ x : Vec3,
      fluxNoiseIntegrand ν D (backwardFluid ν D u θ p.1 p.2) (backwardFluid ν D u θ q.1 q.2) s x
end
/-! ## Finite clouds of spheres (`Defs/Cutoff.lean`, `Defs/VolumeLimit.lean`) -/
open scoped ContDiff in
/-- The cutoff `ρ` of Section 5. -/ structure IsCutoffProfile (ρ : Vec3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  nonneg : ∀ x : Vec3, 0 ≤ ρ x
  le_one : ∀ x : Vec3, ρ x ≤ 1
  eq_one : ∀ x : Vec3, norm3 x ≤ 1 → ρ x = 1
  eq_zero : ∀ x : Vec3, 2 ≤ norm3 x → ρ x = 0
/-- `ρ_R(x) = ρ(x / R)`. -/ def cutoffAt (ρ : Vec3 → ℝ) (R : ℝ) (x : Vec3) : ℝ := ρ (R⁻¹ • x)
/-- The activity `η = 1 / (κ d²)`. -/ def cloudActivity (κ d : ℝ) : ℝ := (κ * d ^ 2)⁻¹
/-- The intensity `ρ(x / R) F_{κ,0}(x, v)`. -/
def cutoffDatum (ρ : Vec3 → ℝ) (R : ℝ) (F₀ : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ := cutoffAt ρ R x * F₀ x v
local instance (priority := high) cloudWeight._proof_1 : type_of% (@IsScalarTower.right ℝ≥0∞ ℝ≥0∞ _ _ _) :=
  IsScalarTower.right
/-- The weight `(η^N / N!) 1_{no overlaps} ∏_j G(x_j, v_j) dx_j dv_j` in (5.1). -/
def cloudWeight (κ d : ℝ) (G : Vec3 → Vec3 → ℝ) (N : ℕ) : Measure (Fin N → Phase) :=
  ENNReal.ofReal (cloudActivity κ d ^ N / N.factorial) •
    ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping d N)).withDensity
      fun z => ENNReal.ofReal (∏ j, G (z j).1 (z j).2)
/-- The law (5.1) for spheres of diameter `d`. -/ def cloudLaw (κ d : ℝ) (G : Vec3 → Vec3 → ℝ) : Measure Config :=
  Measure.sum fun N : ℕ => ((∑' n : ℕ, cloudWeight κ d G n univ)⁻¹ • cloudWeight κ d G N).map (Sigma.mk N)
/-- The sum `∑_j Ψ(z_j(t / κ))` at the physical time `t / κ`. -/
def cloudSum {E : Type*} [AddCommMonoid E] (κ T d : ℝ) (Ψ : Phase → E) (t : ℝ) (ω : Config) : E :=
  particleSum (hardSphereDynamics d (T / κ)) Ψ (t / κ) ω
/-- The field `Z^{d,R,κ}_t(Ψ) = η^{-1/2} (∑_j Ψ(z_j(t / κ)) - 𝔼 ∑_j Ψ(z_j(t / κ)))`. -/
def cloudField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (κ T d : ℝ)
    (G : Vec3 → Vec3 → ℝ) (Ψ : Phase → E) (t : ℝ) (ω : Config) : E :=
  (Real.sqrt (cloudActivity κ d))⁻¹ • (cloudSum κ T d Ψ t ω - ∫ ω', cloudSum κ T d Ψ t ω' ∂(cloudLaw κ d G))
/-- The path `t ↦ (Z_t(h_1), ..., Z_t(h_m))` on `[0, T]` for a list of tests. -/
def cloudPath (κ T d : ℝ) (G : Vec3 → Vec3 → ℝ) {m : ℕ} (h : Fin m → Vec3 → Vec3 → ℝ)
    (ω : Config) : Icc (0 : ℝ) T → Fin m → ℝ :=
  fun t j => cloudField κ T d G (fun z : Phase => h j z.1 z.2) t ω
/-! ## The compared theorems -/

/-- **From the hard spheres to the fluctuating fluid: Proposition 5.1 and Theorem 6.1, one after the other.** Let
`(u, θ, p)` be a strong solution of the fluid system (4.2) on `[0, T]` with the coefficients of the gas. For small `κ`
let `F_κ` be the solution of Theorem 4.1, and let `ρ` be a cutoff. The gas is the cloud (5.1) of hard spheres of
diameter `d` with the intensity `ρ(x / R) F_κ(0)`. Observe the paths of `Z^{d,R,κ}(H(ℙ w_j, φ_j))`, `j ≤ m`, on
`[0, T]`. There is a bound `R₀ κ`, which depends on the `F_κ` and on `ρ` but not on the tests, such that for every fixed
`R ≥ R₀ κ` they converge in law in `D([0, T], ℝ^m)` to `QR κ R` as `d → 0`. As `R → ∞`, `QR κ R` converges weakly to
`Qκ κ`. As `κ → 0`, `Qκ κ` converges weakly to `Q`, the law of the Gaussian solution of the fluctuating fluid equations
(6.3)-(6.4). The strong solution and the 13 published results are hypotheses. -/
theorem particles_to_fluid {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p)
    (hHS : HardSphereFlowExists) (hPD : PastedFlowExists) (hGT : GaussianTarget) (h51 : SharpCumulantLimits)
    (h62 : PastedGaussianLimit) (h71 : DiscrepancyBound)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hKE : KineticEnvelope) (hIF : IndependentFactors)
    (hIC : InitialCumulants) (hST : StoppedSumBound) (hCB : CoarseHistoryBound) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ (∀ κ ∈ Ioc 0 κ₀, ∃ F, IsFluidBackground κ T u θ F) ∧
      ∀ F : ℝ → ℝ → Vec3 → Vec3 → ℝ, (∀ κ ∈ Ioc 0 κ₀, IsFluidBackground κ T u θ (F κ)) →
      ∀ ρ : Vec3 → ℝ, IsCutoffProfile ρ →
      ∃ R₀ : ℝ → ℝ, (∀ κ ∈ Ioc 0 κ₀, 0 < R₀ κ) ∧
        ∀ (m : ℕ) (f : Fin m → FluidTest)
          [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)],
          (∀ κ ∈ Ioc 0 κ₀, ∀ R : ℝ, R₀ κ ≤ R → ∀ d : ℝ, 0 < d →
            IsProbabilityMeasure (cloudLaw κ d (cutoffDatum ρ R (F κ 0))) ∧
            ∀ᵐ ω ∂(cloudLaw κ d (cutoffDatum ρ R (F κ 0))),
              IsCadlag (cloudPath κ T d (cutoffDatum ρ R (F κ 0)) (fun j => hydroKineticTest (f j)) ω)) ∧
          ∃ (QR : ℝ → ℝ → Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : ∀ κ R, IsProbabilityMeasure (QR κ R))
            (Qκ : ℝ → Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : ∀ κ, IsProbabilityMeasure (Qκ κ))
            (Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : IsProbabilityMeasure Q),
            (∀ κ ∈ Ioc 0 κ₀, ∀ R : ℝ, R₀ κ ≤ R →
              ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {d : ι → ℝ}, (∀ i, 0 < d i) →
                Tendsto d l (𝓝 0) → ∀ [∀ i, IsProbabilityMeasure (cloudLaw κ (d i) (cutoffDatum ρ R (F κ 0)))],
                  TendstoInDistribution
                    (fun i ω => CadlagPath.ofFun
                      (cloudPath κ T (d i) (cutoffDatum ρ R (F κ 0)) (fun j => hydroKineticTest (f j)) ω)) l
                    CadlagPath.ofContinuous (fun i => cloudLaw κ (d i) (cutoffDatum ρ R (F κ 0))) (QR κ R)) ∧
            (∀ κ ∈ Ioc 0 κ₀, ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {R : ι → ℝ},
              (∀ i, R₀ κ ≤ R i) → Tendsto R l atTop →
                TendstoInDistribution (fun _ x => x) l (fun x => x) (fun i => QR κ (R i)) (Qκ κ)) ∧
            (∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {κ : ι → ℝ}, (∀ i, κ i ∈ Ioc 0 κ₀) →
              Tendsto κ l (𝓝 0) →
                TendstoInDistribution (fun _ x => x) l (fun x => x) (fun i => Qκ (κ i)) Q) ∧
            IsCenteredGaussianFamily Q univ
              (fun p q : Icc (0 : ℝ) T × Fin m =>
                fluidCov hardSphereViscosity hardSphereDiffusivity u θ (p.1, f p.2) (q.1, f q.2))
              (fun p x => x p.1 p.2) := by sorry

/-- **The gas at rest.** `u = 0`, `p = 0` and `θ(t) = e^{D t Δ} θ₀` with `θ₀(x) = L b(x / L)` is a strong solution of
(4.2) on every `[0, T]`, for every smooth `b` with compact support. So `particles_to_fluid` applies to the temperature
profiles of Section 7. -/
theorem rest_isStrongFluidSolution {ν D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    IsStrongFluidSolution ν D T (fun _ _ => 0) (restTemperature D b L) (fun _ _ => 0) := by sorry

/-- For the gas at rest the covariance of the limit in `particles_to_fluid` is the covariance of the Gaussian solution
with which Theorem 7.1 starts. -/
theorem rest_fluidCov {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T)
    (hq' : q'.1 ∈ Icc 0 T) :
    fluidCov ν D (fun _ _ => 0) (restTemperature D b L) q q' = restFluidCov D ν (restTemperature D b L) q q' := by sorry

/-- **Theorem 7.1, first part.** For the profiles `θ₀(x) = R b(x / R)` the fields converge as `R → ∞`, jointly on every
finite list of Schwartz tests, in continuous paths on `[0, T]`. The limit is the Gaussian field for the constant
gradient `g = ∇b(0)`, and its excess temperature covariance has the spectral density (7.1). -/
theorem bulk_transient_limit {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {R : ι → ℝ} (hRpos : ∀ i, 0 < R i) (hR : Tendsto R l atTop)
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Y : ∀ i, ℝ × FluidTest → Ω i → ℝ)
    (hY : ∀ i, IsRestFluidSolution D ν (restTemperature D b (R i)) (μ i) (Y i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ'] (Y' : ℝ × FluidTest → Ω' → ℝ)
    (hY' : IsCenteredGaussianFamily μ' {p | 0 ≤ p.1} (transientCov D ν (gradScalar3D b 0)) Y')
    {m : ℕ} (f : Fin m → FluidTest) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))]
    (X : ∀ i, Ω i → C(Set.Icc (0 : ℝ) T, Fin m → ℝ)) (hX : ∀ i, IsPathVersion (μ i) T (fun j t => Y i (t, f j)) (X i))
    (X' : Ω' → C(Set.Icc (0 : ℝ) T, Fin m → ℝ)) (hX' : IsPathVersion μ' T (fun j t => Y' (t, f j)) X') :
    TendstoInDistribution X l X' μ μ' := by sorry

/-- **Corollary 7.2, variance growth: the giant temperature fluctuations of the title**, for the constant gradient
`g ≠ 0`. The variance of the temperature tested with `φ` at time `t`, divided by `√t`, tends to `C_g |∫ φ|²`, with
`0 < C_g < ∞`. If `∫ φ ≠ 0`, the probability of every bounded set tends to zero. So there is no limit law as
`t → ∞`: "no stationary thermal law" in the paper. -/
theorem bulk_variance_growth {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : g ≠ 0)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℝ × FluidTest → Ω → ℝ)
    (hY : IsCenteredGaussianFamily μ {p | 0 ≤ p.1} (transientCov D ν g) Y) (φ : SchwartzMap Vec3 ℝ) :
    (0 < bulkVarianceConstant D ν g ∧
      Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g 1 1)) ∧
    Tendsto (fun t : ℝ => (∫ ω, Y (t, FluidTest.ofTemp φ) ω ^ 2 ∂μ) / Real.sqrt t) atTop
      (𝓝 (bulkVarianceConstant D ν g * (∫ x : Vec3, φ x) ^ 2)) ∧
    ((∫ x : Vec3, φ x) ≠ 0 → ∀ M : ℝ,
      Tendsto (fun t : ℝ => μ.real {ω | |Y (t, FluidTest.ofTemp φ) ω| ≤ M}) atTop (𝓝 0)) := by sorry

/-- **The coefficients (3.1) are well defined and positive.** `L⁻¹` exists on the components of `A` and `J` and is
unique up to null sets, and `ν > 0`, `D > 0`. -/
theorem hard_sphere_coefficients :
    (∀ i j : Fin 3, ∃ χ, IsLinearizedInverse χ (fun v => tracelessStress v i j)) ∧
    (∀ i : Fin 3, ∃ χ, IsLinearizedInverse χ (fun v => heatFluxMode v i)) ∧
    (∀ f χ₁ χ₂ : Vec3 → ℝ, IsLinearizedInverse χ₁ f → IsLinearizedInverse χ₂ f →
      χ₁ =ᵐ[volume] χ₂) ∧
    0 < hardSphereViscosity ∧ 0 < hardSphereDiffusivity := by sorry
end HardSphereFluctuations
