-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.RestFluid
public import HardSphereFluctuations.Lemma62.AdjointCommon

@[expose] public section

/-!
# The Gaussian kinetic field at a fixed mean free path (Proposition 5.1)

The field `Z^κ` of a background `F_κ` on the whole space is the centered Gaussian family with the
covariance (5.2). The backward evolution in (5.2) is the iterated free-flight formula for

`𝒜_r h = κ⁻¹ v · ∇ₓ h + κ⁻² ∫ B F_κ(r, x, v_*) Δh dv_* dω`,

written out here as a series of explicit terms. The tests are functions of `(x, v)` with one continuous
derivative in `x` and with growth slower than `e^{|v|²/8}`, bounded and square integrable in `x`. They
include the `C¹` functions of compact support and the polynomials `v · w(x) + e(v) φ(x) / c` with smooth
decaying coefficients.
-/

namespace HardSphereFluctuations

open scoped BigOperators
open MeasureTheory HardSphereFluctuations.Lemma62

/-- Lebesgue measure `dx dv` on phase space. -/
noncomputable abbrev phaseVol : Measure (Vec3 × Vec3) :=
  (volume : Measure Vec3).prod (volume : Measure Vec3)

/-! ### Tests -/

/-- `f` is continuous with a continuous gradient in `x`, and `f` and `∇ₓ f` are at most `C e^{b |v|²}`
pointwise and in the norm of `L²(dx)` at every velocity. -/
structure HasGaussianGrowth (b C : ℝ) (f : Vec3 → Vec3 → ℝ) : Prop where
  continuous : Continuous (Function.uncurry f)
  contDiff : ∀ v : Vec3, ContDiff ℝ 1 (fun x : Vec3 => f x v)
  continuous_grad : ∀ j : Fin 3, Continuous (Function.uncurry (gradX f j))
  bound : ∀ x v : Vec3, |f x v| ≤ C * Real.exp (b * normSq3 v)
  bound_grad : ∀ (j : Fin 3) (x v : Vec3), |gradX f j x v| ≤ C * Real.exp (b * normSq3 v)
  integrable_sq : ∀ v : Vec3, Integrable (fun x : Vec3 => f x v ^ 2)
  integrable_sq_grad : ∀ (j : Fin 3) (v : Vec3), Integrable (fun x : Vec3 => gradX f j x v ^ 2)
  bound_sq : ∀ v : Vec3, (∫ x : Vec3, f x v ^ 2) + ∑ j : Fin 3, ∫ x : Vec3, gradX f j x v ^ 2 ≤
    (C * Real.exp (b * normSq3 v)) ^ 2

/-- Tests of the kinetic field: Gaussian growth with an exponent `b < 1/8`. Then `2 b` is less than the
decay exponent `1/4` of the background. -/
def IsKineticTest (f : Vec3 → Vec3 → ℝ) : Prop :=
  ∃ b C : ℝ, b < 1 / 8 ∧ HasGaussianGrowth b C f

/-! ### The backward evolution -/

/-- The collision part of the adjoint for the density `F`:
`∫ B(v, v_*, ω) F(x, v_*) Δh(x, v, v_*, ω) dω dv_*`. -/
noncomputable def adjointCollision (F h : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  ∫ vStar : Vec3, ∫ ω : UnitSphere3,
    collisionKernelB v vStar (WithLp.ofLp ω.1) * F x vStar *
      pairDiff (h x) v vStar (WithLp.ofLp ω.1) ∂sphereMeasure3

/-- The `n`-th term of the iterated free-flight formula with terminal value `f` at time `t`: the
contribution of exactly `n` collisions between the times `r` and `t`. -/
noncomputable def mildTerm (κ : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (f : Vec3 → Vec3 → ℝ) :
    ℕ → ℝ → Vec3 → Vec3 → ℝ
  | 0 => fun r x v => f (x + ((t - r) / κ) • v) v
  | n + 1 => fun r x v => (κ ^ 2)⁻¹ * ∫ s in Set.Icc r t,
      adjointCollision (F s) (mildTerm κ F t f n s) (x + ((s - r) / κ) • v) v

/-- The mild backward evolution `𝒰_F(r, t) f`, at the time `r ≤ t`. -/
noncomputable def mildEvolution (κ : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (f : Vec3 → Vec3 → ℝ)
    (r : ℝ) (x v : Vec3) : ℝ :=
  ∑' n : ℕ, mildTerm κ F t f n r x v

/-! ### The covariance (5.2) and the field -/

/-- The right side of (5.2) for a given backward evolution `U`, where `U (t, f) r` is the value at time
`r` of the evolution with terminal value `f` at time `t`:
`∫ F₀ h₀ k₀ dx dv + ∫_0^{t ∧ s} C_r(h_r, k_r) dr` with the instantaneous bracket `C_r` of (6.7). -/
noncomputable def evolutionCov (κ : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ)
    (U : ℝ × (Vec3 → Vec3 → ℝ) → ℝ → Vec3 → Vec3 → ℝ) (p q : ℝ × (Vec3 → Vec3 → ℝ)) : ℝ :=
  (∫ z : Vec3 × Vec3, F 0 z.1 z.2 * U p 0 z.1 z.2 * U q 0 z.1 z.2 ∂phaseVol) +
    ∫ r in Set.Ioo (0 : ℝ) (min p.1 q.1), instantBracket κ (F r) (U p r) (U q r)

/-- The covariance (5.2) of `Z^κ_t(f)` and `Z^κ_s(k)`, with the mild backward evolution. -/
noncomputable def kineticCov (κ : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ)
    (p q : ℝ × (Vec3 → Vec3 → ℝ)) : ℝ :=
  evolutionCov κ F (fun a => mildEvolution κ F a.1 a.2) p q

/-- `Z (t, f) = Z^κ_t(f)` is the centered Gaussian kinetic field of Proposition 5.1 on the times
`0 ≤ t ≤ T`, for the background `F`. -/
def IsKineticField {Ω : Type*} [MeasurableSpace Ω] (κ T : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ)
    (μ : Measure Ω) (Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ) : Prop :=
  IsCenteredGaussianFamily μ {p | p.1 ∈ Set.Icc (0 : ℝ) T ∧ IsKineticTest p.2} (kineticCov κ F) Z

end HardSphereFluctuations
