-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.KineticField
public import HardSphereFluctuations.Defs.EnergySolution
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Part2
public import Mathlib.Probability.ProductMeasure
import HardSphereFluctuations.Lemma62.FullAssembly

@[expose] public section

/-!
# Lemma 6.2: the estimate in two velocity weights

The background `F = M + κ √M g` has the properties that Theorem 4.1 provides. The classical existence
theorem for coercive forms in a Hilbert triple enters as the hypothesis `LionsTripleInput`. All norms take
values in `[0, ∞]`, and the constants are chosen before `κ`, the background, the time and the data.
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
theorem adjoint_two_weight_energy {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F)
    (hLions : LionsTripleInput) :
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
              atTop (𝓝 0) := by
  obtain ⟨δ, κ₀, C, hδ, hκ₀, hC, h⟩ :=
    FunctionSolutions.two_weight_energy_and_field hT hG hCF hLions
  refine ⟨δ, κ₀, C, hδ, hκ₀, hC, fun κ hκ hκle F g hBG => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := h κ hκ hκle F g hBG
  exact ⟨h1, h2, h3⟩

/-- For small `κ` the kinetic field of Proposition 5.1 exists. -/
theorem exists_kineticField {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F)
    (hLions : LionsTripleInput) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ F g : ℝ → Vec3 → Vec3 → ℝ,
      IsTheorem41Background T G C_F κ F g →
      ∃ Z : ℝ × (Vec3 → Vec3 → ℝ) → (ℕ → ℝ) → ℝ,
        IsKineticField κ T F (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) Z := by
  obtain ⟨δ, κ₀, C, -, hκ₀, -, h⟩ :=
    FunctionSolutions.two_weight_energy_and_field.{0} hT hG hCF hLions
  exact ⟨κ₀, hκ₀, fun κ hκ hκle F g hBG => (h κ hκ hκle F g hBG).2.2.2⟩

end HardSphereFluctuations
