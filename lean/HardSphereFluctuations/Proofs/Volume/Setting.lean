-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.VolumeLimit
public import HardSphereFluctuations.Lemma62.FieldFeatures.FeatureSpace
public import HardSphereFluctuations.Lemma62.MildEstimates.Sums

@[expose] public section

/-!
# Densities with a Gaussian bound and one majorant for all of them

The densities `F_{κ,R}` and `F_κ` are nonnegative, continuous and at most `A e^{-γ |v|²}` with common constants `A`, `γ`.
The iterated free-flight formula for any such density is dominated, term by term and pointwise, by one series that
depends on `A`, `γ`, `κ` and the test only. So all limits `R → ∞` follow from dominated convergence at single points.
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators
open MeasureTheory Set

/-- `G` is continuous and nonnegative on `[0, T] × ℝ³ × ℝ³` with `G ≤ A e^{-γ |v|²}`. -/
structure IsGaussianDensity (T γ A : ℝ) (G : ℝ → Vec3 → Vec3 → ℝ) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × Vec3 × Vec3 => G q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ)
  nonneg : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ G t x v
  bound : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, G t x v ≤ A * Real.exp (-(γ * normSq3 v))

/-- `f` is continuous and at most `C e^{b |v|²}`, pointwise and in the norm of `L²(dx)` at every velocity. -/
structure HasSlowGrowth (b C : ℝ) (f : Vec3 → Vec3 → ℝ) : Prop where
  continuous : Continuous (Function.uncurry f)
  bound : ∀ x v : Vec3, |f x v| ≤ C * Real.exp (b * normSq3 v)
  integrable_sq : ∀ v : Vec3, Integrable fun x : Vec3 => f x v ^ 2
  bound_sq : ∀ v : Vec3, ∫ x : Vec3, f x v ^ 2 ≤ (C * Real.exp (b * normSq3 v)) ^ 2

lemma HasSlowGrowth.nonneg {b C : ℝ} {f : Vec3 → Vec3 → ℝ} (hf : HasSlowGrowth b C f) : 0 ≤ C := by
  have h := (abs_nonneg _).trans (hf.bound 0 0)
  exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)

lemma cloudScale_pos {κ : ℝ} {G : Vec3 → Vec3 → ℝ} (hκ : 0 < κ) (hm : 0 < cloudMass G) : 0 < cloudScale κ G :=
  Real.sqrt_pos.mpr (div_pos hκ hm)

lemma cloudMass_mul_scale_sq {κ : ℝ} {G : Vec3 → Vec3 → ℝ} (hκ : 0 < κ) (hm : 0 < cloudMass G) :
    cloudMass G * cloudScale κ G ^ 2 = κ := by
  rw [cloudScale, Real.sq_sqrt (div_pos hκ hm).le, mul_div_cancel₀ _ hm.ne']

/-- The collision operator with the density `A e^{-γ |v_*|²}` and absolute values in place of the difference:
`∫ B A e^{-γ |v_*|²} (|g(v')| + |g(v_*')| + |g(v)| + |g(v_*)|) dω dv_*`. -/
noncomputable def majorantCollision (γ A : ℝ) (g : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  ∫ vStar : Vec3, ∫ ω : UnitSphere3,
    collisionKernelB v vStar (WithLp.ofLp ω.1) * (A * Real.exp (-(γ * normSq3 vStar))) *
      (|g x (postCollisionV v vStar (WithLp.ofLp ω.1))| + |g x (postCollisionVStar v vStar (WithLp.ofLp ω.1))| +
        |g x v| + |g x vStar|) ∂sphereMeasure3

/-- The terms of the majorant series: the recursion of `mildTerm` with `majorantCollision`. -/
noncomputable def majorantTerm (κ γ A t : ℝ) (f : Vec3 → Vec3 → ℝ) : ℕ → ℝ → Vec3 → Vec3 → ℝ
  | 0 => fun r x v => |f (x + ((t - r) / κ) • v) v|
  | n + 1 => fun r x v => (κ ^ 2)⁻¹ * ∫ s in Icc r t,
      majorantCollision γ A (majorantTerm κ γ A t f n s) (x + ((s - r) / κ) • v) v

/-- The feature in `L² × L²` of the test `f` at the terminal time `t` for the density `G`: the pair of the isonormal
integrands `√G₀ h_{0,t}` and `𝟏_{r < t} (B G_r G_{r,*} / 2)^{1/2} Δh_{r,t} / κ`. -/
noncomputable def cloudFeature (κ : ℝ) (G : ℝ → Vec3 → Vec3 → ℝ) (t : ℝ) (f : Vec3 → Vec3 → ℝ) :
    Lemma62.FunctionSolutions.FieldFeaturesAux.FeatureSpace :=
  Lemma62.FunctionSolutions.FieldFeaturesAux.feature κ t G (mildEvolution κ G t f)

end HardSphereFluctuations.Proofs.Volume
