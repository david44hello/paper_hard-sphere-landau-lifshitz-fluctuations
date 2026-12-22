-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Paper.EnergyForBackground
import HardSphereFluctuations.Proofs.LionsTheorem

@[expose] public section

/-!
# Lemma 6.2 without an outside input

The existence theorem of Lions for coercive forms in a Hilbert triple is proved in `Proofs/LionsTheorem.lean`. So
Lemma 6.2, the existence of the kinetic field, and the version for the solution of Theorem 4.1 hold as printed.
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

/-- Lemma 6.2. For small `κ`:

(a) for `0 < t ≤ T`, every terminal value and every source of finite cost have an energy solution, which
is unique up to null sets, and every energy solution satisfies the estimate (6.8);

(b) the instantaneous bracket converges absolutely and is at most `C κ⁻² ‖Q h‖²_{V_ϖ}` for
`Q h ∈ V_ϖ`;

(c) the kinetic field extends by density to all tests `f` of finite energy, as a centered Gaussian family
with the covariance formula (5.2) along the energy evolution, and
`E |Z^κ_t(f)|² ≤ C ℰ(f)` for all `0 ≤ t ≤ T`. -/
theorem two_weight_energy {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F) :
    ∃ δ κ₀ C : ℝ, 0 < δ ∧ 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ F g : ℝ → Vec3 → Vec3 → ℝ, IsTheorem41Background T G C_F κ F g →
      (∀ t : ℝ, 0 < t → t ≤ T → ∀ (f : Vec3 → Vec3 → ℝ) (R : ℝ → Vec3 → Vec3 → ℝ),
        Measurable (Function.uncurry f) → IsMeasurableOn t R →
        (adjointEnergy δ f + adjointSourceCost κ t R < ⊤ →
          (∃ h, IsEnergySolution κ t δ F f R h) ∧
          ∀ h h', IsEnergySolution κ t δ F f R h → IsEnergySolution κ t δ F f R h' →
            ∀ s ∈ Set.Icc (0 : ℝ) t, Function.uncurry (h s) =ᵐ[phaseVol] Function.uncurry (h' s)) ∧
        ∀ h, IsEnergySolution κ t δ F f R h →
          (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
              ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
            ENNReal.ofReal C * (adjointEnergy δ f + adjointSourceCost κ t R)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ h : Vec3 → Vec3 → ℝ, Measurable (Function.uncurry h) →
        weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h) < ⊤ →
        Integrable (bracketDensity (F s) h h)
            (phaseVol.prod ((volume : Measure Vec3).prod sphereMeasure3)) ∧
          ENNReal.ofReal (instantBracket κ (F s) h h) ≤ ENNReal.ofReal (C * (κ ^ 2)⁻¹) *
            weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ), IsKineticField κ T F μ Z →
        ∃ Z' : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ,
          IsCenteredGaussianFamily μ (finiteEnergyTests T δ) (energyCov κ δ F) Z' ∧
          (∀ p, p.1 ∈ Set.Icc (0 : ℝ) T → IsKineticTest p.2 → Z' p =ᵐ[μ] Z p) ∧
          (∀ p ∈ finiteEnergyTests T δ,
            ∫⁻ ω, ENNReal.ofReal (Z' p ω ^ 2) ∂μ ≤ ENNReal.ofReal C * adjointEnergy δ p.2) ∧
          ∀ (t : ℝ) (f : Vec3 → Vec3 → ℝ) (φ : ℕ → Vec3 → Vec3 → ℝ),
            (t, f) ∈ finiteEnergyTests T δ → (∀ n, IsKineticTest (φ n)) →
            Tendsto (fun n => adjointEnergy δ fun x v => φ n x v - f x v) atTop (𝓝 0) →
            Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((Z (t, φ n) ω - Z' (t, f) ω) ^ 2) ∂μ)
              atTop (𝓝 0) :=
  adjoint_two_weight_energy hT hG hCF Proofs.LionsTheorem.lions_triple_input

/-- For small `κ` the kinetic field of Proposition 5.1 exists. -/
theorem kineticField_exists {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ F g : ℝ → Vec3 → Vec3 → ℝ,
      IsTheorem41Background T G C_F κ F g →
      ∃ Z : ℝ × (Vec3 → Vec3 → ℝ) → (ℕ → ℝ) → ℝ,
        IsKineticField κ T F (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) Z :=
  exists_kineticField hT hG hCF Proofs.LionsTheorem.lions_triple_input

/-- Lemma 6.2 for the background of Theorem 4.1. For small `κ` there is a classical solution `F` of the
Boltzmann equation with the initial density (4.3) such that every terminal value and source of finite cost
have an energy solution, unique up to null sets, with the estimate (6.8), and such that the kinetic field
`Z^κ` of `F` exists and has an extension to all tests of finite energy with `E |Z^κ_t(f)|² ≤ C ℰ(f)`. -/
theorem two_weight_energy_for_background {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ δ κ₀ C : ℝ, 0 < δ ∧ 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ F : ℝ → Vec3 → Vec3 → ℝ,
      IsClassicalBoltzmannSolution κ T F ∧
      (∀ x v : Vec3, F 0 x v =
        unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
      (∀ t : ℝ, 0 < t → t ≤ T → ∀ (f : Vec3 → Vec3 → ℝ) (R : ℝ → Vec3 → Vec3 → ℝ),
        Measurable (Function.uncurry f) → IsMeasurableOn t R →
        adjointEnergy δ f + adjointSourceCost κ t R < ⊤ →
          ∃ h, IsEnergySolution κ t δ F f R h ∧
            (∀ h', IsEnergySolution κ t δ F f R h' →
              ∀ s ∈ Set.Icc (0 : ℝ) t, Function.uncurry (h s) =ᵐ[phaseVol] Function.uncurry (h' s)) ∧
            (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
                ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
              ENNReal.ofReal C * (adjointEnergy δ f + adjointSourceCost κ t R)) ∧
      ∃ Z Z' : ℝ × (Vec3 → Vec3 → ℝ) → (ℕ → ℝ) → ℝ,
        IsKineticField κ T F (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) Z ∧
        IsCenteredGaussianFamily (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
          (finiteEnergyTests T δ) (energyCov κ δ F) Z' ∧
        (∀ q, q.1 ∈ Set.Icc (0 : ℝ) T → IsKineticTest q.2 →
          Z' q =ᵐ[Measure.infinitePi fun _ : ℕ => gaussianReal 0 1] Z q) ∧
        ∀ q ∈ finiteEnergyTests T δ,
          ∫⁻ ω, ENNReal.ofReal (Z' q ω ^ 2) ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) ≤
            ENNReal.ofReal C * adjointEnergy δ q.2 :=
  adjoint_energy_for_background hT hfluid Proofs.LionsTheorem.lions_triple_input

end HardSphereFluctuations
