-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.KineticField

@[expose] public section

/-!
# Two-weight energy solutions of the adjoint equation (Section 6.1)

The data and the solutions of Lemma 6.2 are functions of `(x, v)` and `(s, x, v)`. The squared norms take
values in `[0, ∞]`, and the squared Sobolev norm of a function without a weak gradient in `x` is `∞`.
So "finite" always means that the function lies in the space, and no value is hidden by a convention for
divergent integrals. An energy solution solves `-(∂_s + 𝒜_s) h = R` in the sense of distributions in
`(x, v)`, integrated in time.
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology HardSphereFluctuations.Lemma62

/-! ### Weighted norms -/

/-- Test functions: `C¹` with compact support in `(x, v)`. -/
def IsTestFunction (φ : Vec3 → Vec3 → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry φ) ∧ HasCompactSupport (Function.uncurry φ)

/-- `D` is the weak gradient in `x` of `h`. -/
structure IsWeakGradX (h : Vec3 → Vec3 → ℝ) (D : Fin 3 → Vec3 → Vec3 → ℝ) : Prop where
  measurable : ∀ j : Fin 3, Measurable (Function.uncurry (D j))
  locallyIntegrable : LocallyIntegrable (Function.uncurry h) phaseVol
  locallyIntegrable_grad : ∀ j : Fin 3, LocallyIntegrable (Function.uncurry (D j)) phaseVol
  integral_eq : ∀ φ : Vec3 → Vec3 → ℝ, IsTestFunction φ → ∀ j : Fin 3,
    ∫ p : Vec3 × Vec3, h p.1 p.2 * gradX φ j p.1 p.2 ∂phaseVol =
      -∫ p : Vec3 × Vec3, D j p.1 p.2 * φ p.1 p.2 ∂phaseVol

/-- `‖h‖²` in `L²(W dx dv)`, with values in `[0, ∞]`. -/
noncomputable def weightedSqNorm (W : Vec3 → ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Vec3 × Vec3, ENNReal.ofReal (W p.2 * h p.1 p.2 ^ 2) ∂phaseVol

/-- `‖h‖² + ‖∇ₓ h‖²` in `L²(W dx dv)` with the weak gradient in `x`. The value is `∞` if there is no weak
gradient. -/
noncomputable def weightedH1SqNorm (W : Vec3 → ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ≥0∞ :=
  ⨅ (D : Fin 3 → Vec3 → Vec3 → ℝ) (_ : IsWeakGradX h D),
    weightedSqNorm W h + ∑ j : Fin 3, weightedSqNorm W (D j)

/-- The energy `ℰ(h) = ‖h‖²_{H_M^1} + δ ‖Q h‖²_{H_ϖ}`. -/
noncomputable def adjointEnergy (δ : ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ≥0∞ :=
  weightedH1SqNorm unitMaxwellian h +
    ENNReal.ofReal δ * weightedSqNorm halfMaxwellian (projOrthXV h)

/-- The dissipation `𝒟(h) = ‖Q h‖²_{V_M^1} + δ ‖Q h‖²_{V_ϖ}`. -/
noncomputable def adjointDissipation (δ : ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ≥0∞ :=
  weightedH1SqNorm (fun v => collisionFreq v * unitMaxwellian v) (projOrthXV h) +
    ENNReal.ofReal δ *
      weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h)

/-- The cost of the source on the right of (6.8):
`∫_0^t ‖P R‖²_{H_M^1} ds + κ² ∫_0^t (‖Q R‖²_{(V_M')^1} + ‖Q R‖²_{V_ϖ'}) ds`. -/
noncomputable def adjointSourceCost (κ t : ℝ) (R : ℝ → Vec3 → Vec3 → ℝ) : ℝ≥0∞ :=
  (∫⁻ s in Set.Icc (0 : ℝ) t, weightedH1SqNorm unitMaxwellian (projInvariantsXV (R s))) +
    ENNReal.ofReal (κ ^ 2) * ∫⁻ s in Set.Icc (0 : ℝ) t,
      (weightedH1SqNorm (fun v => unitMaxwellian v / collisionFreq v) (projOrthXV (R s)) +
        weightedSqNorm (fun v => halfMaxwellian v / collisionFreq v) (projOrthXV (R s)))

/-! ### Energy solutions -/

/-- `h` is measurable on `[0, t] × ℝ³ × ℝ³`. -/
def IsMeasurableOn (t : ℝ) (h : ℝ → Vec3 → Vec3 → ℝ) : Prop :=
  Measurable fun q : Set.Icc (0 : ℝ) t × Vec3 × Vec3 => h q.1 q.2.1 q.2.2

/-- `h` is an energy solution on `[0, t]` of `-(∂_s + 𝒜_s) h = R` with terminal value `f` at time `t`:
it is continuous in time for the energy norm, its dissipation is integrable, and for every test
function `φ`
`d/ds ∫ h φ = κ⁻¹ ∫ h v · ∇ₓ φ - κ⁻² ∫ (∫ B F_* Δh dv_* dω) φ - ∫ R φ`.
For `F = M + κ √M g` the collision term is `κ⁻¹ B_g h - κ⁻² L h`, as in (6.6). -/
structure IsEnergySolution (κ t δ : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (f : Vec3 → Vec3 → ℝ)
    (R h : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  measurable : IsMeasurableOn t h
  energy_lt_top : ∀ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s) < ⊤
  continuous : ∀ s₀ ∈ Set.Icc (0 : ℝ) t,
    Tendsto (fun s => adjointEnergy δ fun x v => h s x v - h s₀ x v)
      (𝓝[Set.Icc (0 : ℝ) t] s₀) (𝓝 0)
  dissipation_lt_top : ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) < ⊤
  terminal : Function.uncurry (h t) =ᵐ[phaseVol] Function.uncurry f
  weak : ∀ φ : Vec3 → Vec3 → ℝ, IsTestFunction φ → ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t →
    (∫ p : Vec3 × Vec3, h s₂ p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
        ∫ p : Vec3 × Vec3, h s₁ p.1 p.2 * φ p.1 p.2 ∂phaseVol =
      ∫ s in Set.Icc s₁ s₂,
        (κ⁻¹ * (∫ p : Vec3 × Vec3, h s p.1 p.2 * freeTransport φ p.1 p.2 ∂phaseVol) -
          (κ ^ 2)⁻¹ * (∫ p : Vec3 × Vec3, adjointCollision (F s) (h s) p.1 p.2 * φ p.1 p.2 ∂phaseVol) -
          ∫ p : Vec3 × Vec3, R s p.1 p.2 * φ p.1 p.2 ∂phaseVol)

/-- The integrand of the instantaneous bracket (6.7) on `(x, v, v_*, ω)`, without the factor
`1 / (2 κ²)`. -/
noncomputable def bracketDensity (F₀ h k : Vec3 → Vec3 → ℝ)
    (q : (Vec3 × Vec3) × (Vec3 × UnitSphere3)) : ℝ :=
  collisionKernelB q.1.2 q.2.1 (WithLp.ofLp q.2.2.1) * F₀ q.1.1 q.1.2 * F₀ q.1.1 q.2.1 *
    pairDiff (h q.1.1) q.1.2 q.2.1 (WithLp.ofLp q.2.2.1) *
    pairDiff (k q.1.1) q.1.2 q.2.1 (WithLp.ofLp q.2.2.1)

/-! ### The energy evolution and its covariance -/

/-- The evolution `𝒰^κ(s, t) f` of Lemma 6.2: the energy solution without source with terminal value `f`
at time `t`. It is `0` if there is none. For small `κ` the solution exists and is unique up to null
sets whenever the energy of `f` is finite. -/
noncomputable def energyEvolution (κ δ : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (f : Vec3 → Vec3 → ℝ) :
    ℝ → Vec3 → Vec3 → ℝ :=
  open Classical in
  if H : ∃ h, IsEnergySolution κ t δ F f 0 h then Classical.choose H else 0

/-- The covariance formula (5.2) along the energy evolution. -/
noncomputable def energyCov (κ δ : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (p q : ℝ × (Vec3 → Vec3 → ℝ)) : ℝ :=
  evolutionCov κ F (fun a => energyEvolution κ δ F a.1 a.2) p q

/-- Times in `[0, T]` and measurable tests of finite energy. -/
def finiteEnergyTests (T δ : ℝ) : Set (ℝ × (Vec3 → Vec3 → ℝ)) :=
  {p | p.1 ∈ Set.Icc (0 : ℝ) T ∧ Measurable (Function.uncurry p.2) ∧ adjointEnergy δ p.2 < ⊤}

end HardSphereFluctuations
