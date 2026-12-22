-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Cutoff
public import HardSphereFluctuations.Defs.HardSphereGas
public import HardSphereFluctuations.Defs.KineticField

@[expose] public section

/-!
# Finite clouds of spheres at a fixed mean free path (Section 5)

Spheres of diameter `d` with the grand-canonical law (5.1): the activity is `η = 1 / (κ d²)` and the intensity is
`F_{κ,R,0} = ρ_R F_{κ,0}`. They move by Newton's laws up to the physical time `t / κ`. The field `Z^{d,R,κ}_t` is the sum
of the observations at that time minus its expectation, divided by `√η`. Everything is written in the variables
`(x, v)` of the background. The file also defines the tests of Proposition 5.1.
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal
open MeasureTheory Set

/-! ### The law (5.1) -/

/-- The activity `η = 1 / (κ d²)`. -/
noncomputable def cloudActivity (κ d : ℝ) : ℝ := (κ * d ^ 2)⁻¹

/-- The intensity `F_{κ,R,0}(x, v) = ρ(x / R) F_{κ,0}(x, v)`. -/
noncomputable def cutoffDatum (ρ : Vec3 → ℝ) (R : ℝ) (F₀ : Vec3 → Vec3 → ℝ) (x v : Vec3) : ℝ :=
  cutoffAt ρ R x * F₀ x v

/-- The weight `(η^N / N!) 1_{no overlaps} ∏_j G(x_j, v_j) dx_j dv_j` of `N` spheres of diameter `d` in (5.1). -/
noncomputable def cloudWeight (κ d : ℝ) (G : Vec3 → Vec3 → ℝ) (N : ℕ) : Measure (Fin N → Phase) :=
  ENNReal.ofReal (cloudActivity κ d ^ N / N.factorial) •
    ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping d N)).withDensity
      fun z => ENNReal.ofReal (∏ j, G (z j).1 (z j).2)

/-- The law (5.1): the weights, normalized by the sum of the integrals. -/
noncomputable def cloudLaw (κ d : ℝ) (G : Vec3 → Vec3 → ℝ) : Measure Config :=
  Measure.sum fun N : ℕ => ((∑' n : ℕ, cloudWeight κ d G n univ)⁻¹ • cloudWeight κ d G N).map (Sigma.mk N)

/-! ### The field -/

/-- The sum `∑_j Ψ(z_j(t / κ))` of the observations at the physical time `t / κ`, for `0 ≤ t ≤ T`. The spheres have
the diameter `d` and move freely between elastic collisions. -/
noncomputable def cloudSum {E : Type*} [AddCommMonoid E] (κ T d : ℝ) (Ψ : Phase → E) (t : ℝ) (ω : Config) : E :=
  particleSum (hardSphereDynamics d (T / κ)) Ψ (t / κ) ω

/-- The field `Z^{d,R,κ}_t(Ψ) = η^{-1/2} (∑_j Ψ(z_j(t / κ)) - 𝔼 ∑_j Ψ(z_j(t / κ)))` for the intensity
`G = F_{κ,R,0}`. The expectation is taken under (5.1). -/
noncomputable def cloudField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (κ T d : ℝ)
    (G : Vec3 → Vec3 → ℝ) (Ψ : Phase → E) (t : ℝ) (ω : Config) : E :=
  (Real.sqrt (cloudActivity κ d))⁻¹ • (cloudSum κ T d Ψ t ω - ∫ ω', cloudSum κ T d Ψ t ω' ∂(cloudLaw κ d G))

/-- The joint path `t ↦ (Z^{d,R,κ}_t(h_1), ..., Z^{d,R,κ}_t(h_m))` on `[0, T]` for a finite list of tests. -/
noncomputable def cloudPath (κ T d : ℝ) (G : Vec3 → Vec3 → ℝ) {m : ℕ} (h : Fin m → Vec3 → Vec3 → ℝ)
    (ω : Config) : Icc (0 : ℝ) T → Fin m → ℝ :=
  fun t j => cloudField κ T d G (fun z : Phase => h j z.1 z.2) t ω

/-! ### The tests -/

/-- `w` is a smooth function that belongs to the spatial Sobolev space `H^n(ℝ³)` for every `n`. -/
def IsSobolevSmooth (w : Vec3 → ℝ) : Prop := ∀ n : ℕ, ∃ U : Hs n, ∀ x : Vec3, U.eval x = w x

/-- The tests of Proposition 5.1: `h(x, v) = a(x) + b(x) · v + d(x) |v|²` with coefficients in every spatial Sobolev
space. They include `v · w(x) + e(v) φ(x) / c`. -/
def IsInvariantTest (h : Vec3 → Vec3 → ℝ) : Prop :=
  ∃ A : Fin 5 → Vec3 → ℝ, (∀ j, IsSobolevSmooth (A j)) ∧
    ∀ x v : Vec3, h x v = ∑ j, velocityMoment v j * A j x

/-! ### The rescaling to the units of Section 2

With `m = ∫ F_{κ,R,0}` and `l = (κ / m)^{1/2}` put `y = l x`, `τ = l t / κ` and `ε = l d`. -/

/-- The dilation `y = l x` of all positions of a configuration. -/
def dilateConfig (l : ℝ) (ω : Config) : Config := ⟨ω.1, fun j => (l • (ω.2 j).1, (ω.2 j).2)⟩

/-- `f₀(y, v) = (κ l)⁻¹ G(y / l, v)`. -/
noncomputable def scaledDatum (κ l : ℝ) (G : Vec3 → Vec3 → ℝ) (y v : Vec3) : ℝ := (κ * l)⁻¹ * G (l⁻¹ • y) v

/-- `f(τ, y, v) = (κ l)⁻¹ F(κ τ / l, y / l, v)`. -/
noncomputable def scaledFlow (κ l : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (τ : ℝ) (y v : Vec3) : ℝ :=
  (κ * l)⁻¹ * F (κ / l * τ) (l⁻¹ • y) v

/-- The observable `Ψ(y / l, v)` in the rescaled variables. -/
noncomputable def scaledObs {E : Type*} (l : ℝ) (Ψ : Phase → E) (z : Phase) : E := Ψ (l⁻¹ • z.1, z.2)

/-- The mass `m = ∫ G dx dv` of the intensity. -/
noncomputable def cloudMass (G : Vec3 → Vec3 → ℝ) : ℝ := ∫ z : Phase, G z.1 z.2

/-- The length scale `l = (κ / m)^{1/2}`. -/
noncomputable def cloudScale (κ : ℝ) (G : Vec3 → Vec3 → ℝ) : ℝ := Real.sqrt (κ / cloudMass G)

end HardSphereFluctuations
