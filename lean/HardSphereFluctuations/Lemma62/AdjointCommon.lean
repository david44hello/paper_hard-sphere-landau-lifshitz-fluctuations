-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

namespace HardSphereFluctuations.Lemma62

open scoped BigOperators
open MeasureTheory Set

/-! ### Definitions for Lemma 6.2

All collision integrals use `sphereMeasure3` (`volume.toSphere`), the surface area on `S²` without a factor `4π`.
So `∫ ω, collisionKernelB v vStar ω ∂sphereMeasure3 = π |v - v_*|`, as in `CarlemanCollisionIdentity.lean`. -/

/-- Half-Maxwellian velocity weight `ϖ(v) = √(M(v))`. -/
noncomputable def halfMaxwellian (v : Vec3) : ℝ :=
  Real.sqrt (unitMaxwellian v)

/-- Centered unit-`L²(M)` fifth collision-invariant basis vector `e_⊥(v) = (|v|² - 3) / √6`,
orthogonal to `{1, v₁, v₂, v₃}` in `L²(M dv)` and spanning `N = span{1, v₁, v₂, v₃, e}` with them. -/
noncomputable def invBasisE (v : Vec3) : ℝ :=
  (normSq3 v - 3) / Real.sqrt 6

/-- `L²(M dv)` orthogonal projection `P` onto the 5-dimensional collision-invariant space
`N = span{1, v₁, v₂, v₃, e}`. -/
noncomputable def projInvariants (h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  (∫ u : Vec3, h u * unitMaxwellian u) +
  (∑ i : Fin 3, (∫ u : Vec3, h u * u i * unitMaxwellian u) * v i) +
  (∫ u : Vec3, h u * invBasisE u * unitMaxwellian u) * invBasisE v

/-- Complementary projection `Q h = h - P h` onto `N^⊥` in `L²(M dv)`. -/
noncomputable def projOrth (h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  h v - projInvariants h v

/-- Fiberwise phase-space projections `P` and `Q` acting in velocity `v` at each `x ∈ ℝ³`. -/
noncomputable def projInvariantsXV (h : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  projInvariants (h x) v

noncomputable def projOrthXV (h : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  projOrth (h x) v

/-- Concrete spatial partial derivative `∂_{x_j} h(x, v)` via Fréchet derivative in `x`. -/
noncomputable def gradX (h : Vec3 → Vec3 → ℝ) (j : Fin 3) (x v : Vec3) : ℝ :=
  fderiv ℝ (fun y : Vec3 => h y v) x (Pi.single j (1 : ℝ))

/-- Free transport operator `T_v h(x, v) = v · ∇_x h(x, v)`. -/
noncomputable def freeTransport (h : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  ∑ j : Fin 3, v j * gradX h j x v

/-- Translating-frame conjugation `(Φ_τ h)(x, v) = h(x - (τ / κ) v, v)`.
For `τ = t - s`, `d/dτ [Φ_τ (h τ)] = Φ_τ (∂_τ h - κ⁻¹ T_v h)`. -/
noncomputable def transportConj (κ τ : ℝ) (h : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  h (x - (τ / κ) • v) v

/-- Velocity weighted squared norms `‖h‖_{H_W}²`, `‖h‖_{V_W}²`, `‖h‖_{V_W'}²`. -/
noncomputable def velNormSq (W : Vec3 → ℝ) (h : Vec3 → ℝ) : ℝ :=
  ∫ v : Vec3, W v * (h v) ^ 2

noncomputable def velVNormSq (W : Vec3 → ℝ) (h : Vec3 → ℝ) : ℝ :=
  ∫ v : Vec3, collisionFreq v * W v * (h v) ^ 2

noncomputable def velVDualNormSq (W : Vec3 → ℝ) (h : Vec3 → ℝ) : ℝ :=
  ∫ v : Vec3, (W v / collisionFreq v) * (h v) ^ 2

/-- Phase-space weighted squared norms `‖h‖_{H_W}²`, `‖h‖_{V_W}²`, `‖h‖_{V_W'}²`, as integrals for the product
measure on `ℝ³_x × ℝ³_v`, which the shears `Φ_τ` preserve, and their first-order spatial Sobolev
counterparts `H_W^1`, `V_W^1`, `(V_W')^1`. -/
noncomputable def phaseNormSq (W : Vec3 → ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ :=
  ∫ p : Vec3 × Vec3, W p.2 * (h p.1 p.2) ^ 2 ∂((volume : Measure Vec3).prod (volume : Measure Vec3))

noncomputable def phaseVNormSq (W : Vec3 → ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ :=
  ∫ p : Vec3 × Vec3, collisionFreq p.2 * W p.2 * (h p.1 p.2) ^ 2
    ∂((volume : Measure Vec3).prod (volume : Measure Vec3))

noncomputable def phaseVDualNormSq (W : Vec3 → ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ :=
  ∫ p : Vec3 × Vec3, (W p.2 / collisionFreq p.2) * (h p.1 p.2) ^ 2
    ∂((volume : Measure Vec3).prod (volume : Measure Vec3))

noncomputable def phaseH1NormSq (W : Vec3 → ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ :=
  phaseNormSq W h + ∑ j : Fin 3, phaseNormSq W (gradX h j)

noncomputable def phaseV1NormSq (W : Vec3 → ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ :=
  phaseVNormSq W h + ∑ j : Fin 3, phaseVNormSq W (gradX h j)

noncomputable def phaseVDual1NormSq (W : Vec3 → ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ :=
  phaseVDualNormSq W h + ∑ j : Fin 3, phaseVDualNormSq W (gradX h j)

/-- Two-weight energy `ℰ_δ(h) = ‖h‖_{H_M^1}² + δ ‖Q h‖_{H_ϖ}²` and dissipation
`𝒟_δ(h) = ‖Q h‖_{V_M^1}² + δ ‖Q h‖_{V_ϖ}²`. -/
noncomputable def twoWeightEnergy (δ : ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ :=
  phaseH1NormSq unitMaxwellian h + δ * phaseNormSq halfMaxwellian (projOrthXV h)

noncomputable def twoWeightDiss (δ : ℝ) (h : Vec3 → Vec3 → ℝ) : ℝ :=
  phaseV1NormSq unitMaxwellian (projOrthXV h) + δ * phaseVNormSq halfMaxwellian (projOrthXV h)

/-- Concrete adjoint perturbation operator
`(B_g h)(v) = ∫_{ℝ³} ∫_{S²} B(v, v_*, ω) ϖ(v_*) g(v_*) Δh(v, v_*, ω) dσ(ω) dv_*`. -/
noncomputable def adjointPerturbVel (g h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ∫ vStar : Vec3, ∫ ω : UnitSphere3,
    collisionKernelB v vStar (WithLp.ofLp ω.1) * halfMaxwellian vStar * g vStar *
      pairDiff h v vStar (WithLp.ofLp ω.1) ∂sphereMeasure3

noncomputable def adjointPerturbXV (g h : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  adjointPerturbVel (g x) (h x) v

/-- Concrete linearized hard-sphere collision operator
`(L h)(v) = -∫_{ℝ³} ∫_{S²} B(v, v_*, ω) M(v_*) Δh(v, v_*, ω) dσ(ω) dv_*` (`L = λ - K`,
nonnegative self-adjoint in `L²(M dv)` with `⟨L h, h⟩_{H_M} = (1/4) ∫ B M M_* (Δh)²`). -/
noncomputable def linBoltzOpVel (h : Vec3 → ℝ) (v : Vec3) : ℝ :=
  -(∫ vStar : Vec3, ∫ ω : UnitSphere3,
    collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
      pairDiff h v vStar (WithLp.ofLp ω.1) ∂sphereMeasure3)

noncomputable def linBoltzOpXV (h : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  linBoltzOpVel (h x) v

/-- Concrete instantaneous bracket
`C^κ(F; h, k) = (2 κ²)⁻¹ ∫ B F(x,v) F(x,v_*) Δh Δk dσ dv_* dv dx` (eq. `(6.7)`). -/
noncomputable def instantBracket (κ : ℝ) (F h k : Vec3 → Vec3 → ℝ) : ℝ :=
  (1 / (2 * κ ^ 2)) *
    ∫ x : Vec3, ∫ v : Vec3, ∫ vStar : Vec3, ∫ ω : UnitSphere3,
      collisionKernelB v vStar (WithLp.ofLp ω.1) * F x v * F x vStar *
        pairDiff (h x) v vStar (WithLp.ofLp ω.1) *
        pairDiff (k x) v vStar (WithLp.ofLp ω.1) ∂sphereMeasure3

/-- Lions' theorem for one Hilbert triple `ι : V → H`, one form `a` and one forcing `f`
(Arendt–Dier–Ouhabaz, arXiv:1303.1167, §1 (1.1)–(1.4) and Lemma 2.3 with the closed convex set `{0}`;
Lions–Magenes, Vol. 1, Ch. 3, Thm 4.1).
The fields are the hypotheses on the form (measurable, bounded, coercive up to a multiple of `‖ι u‖²`) and the
conclusion: for every initial value there is a unique weak solution, with a continuous representative `uH` in `H`,
an `L²(0, t; V)` representative `uV` with `ι (uV τ) = uH τ` a.e. on `[0, t]`, and the energy identity on every
subinterval. The map `ι` need not be surjective. -/
structure CitedLionsHilbertTriple
    (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ι : V →L[ℝ] H) (t : ℝ)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (f : ℝ → StrongDual ℝ V) where
  hDense : DenseRange ι
  hInj : Function.Injective ι
  ht : 0 < t
  M : ℝ
  α : ℝ
  ω : ℝ
  hM : 0 ≤ M
  hα : 0 < α
  haMeas : ∀ u w : V, Measurable (fun τ : ℝ => a τ u w)
  haBound : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u w : V, |a τ u w| ≤ M * ‖u‖ * ‖w‖
  haGarding : ∀ τ ∈ Set.Icc (0 : ℝ) t, ∀ u : V, α * ‖u‖ ^ 2 ≤ a τ u u + ω * ‖ι u‖ ^ 2
  hfMemLp : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) t))
  exists_unique_weak_sol : ∀ u₀ : H,
    ∃ (uH : ℝ → H) (uV : ℝ → V),
      MemLp uV 2 (volume.restrict (Set.Icc (0 : ℝ) t)) ∧
      ContinuousOn uH (Set.Icc (0 : ℝ) t) ∧
      uH 0 = u₀ ∧
      (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι (uV τ) = uH τ) ∧
      (∀ w : V, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        inner ℝ (uH τ₂) (ι w) - inner ℝ (uH τ₁) (ι w) +
          ∫ r in Set.Icc τ₁ τ₂, a r (uV r) w = ∫ r in Set.Icc τ₁ τ₂, f r w) ∧
      (∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
        ‖uH τ₂‖ ^ 2 - ‖uH τ₁‖ ^ 2 +
          2 * ∫ r in Set.Icc τ₁ τ₂, a r (uV r) (uV r) =
          2 * ∫ r in Set.Icc τ₁ τ₂, f r (uV r)) ∧
      (∀ (uH' : ℝ → H) (uV' : ℝ → V),
        MemLp uV' 2 (volume.restrict (Set.Icc (0 : ℝ) t)) →
        ContinuousOn uH' (Set.Icc (0 : ℝ) t) →
        uH' 0 = u₀ →
        (∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) t)), ι (uV' τ) = uH' τ) →
        (∀ w : V, ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → τ₂ ≤ t →
          inner ℝ (uH' τ₂) (ι w) - inner ℝ (uH' τ₁) (ι w) +
            ∫ r in Set.Icc τ₁ τ₂, a r (uV' r) w = ∫ r in Set.Icc τ₁ τ₂, f r w) →
        ∀ τ ∈ Set.Icc (0 : ℝ) t, uH' τ = uH τ)

end HardSphereFluctuations.Lemma62
