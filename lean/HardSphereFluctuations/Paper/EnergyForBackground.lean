-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Paper.EnergyTheorem
public import HardSphereFluctuations.Paper.FluctuationBackground

@[expose] public section

/-!
# Lemma 6.2 for the solution of Theorem 4.1

The constants `G` and `C_F` of the background do not depend on `κ`. So Lemma 6.2 applies to the solutions of
Theorem 4.1 with one choice of `δ`, `κ₀` and `C`, and their kinetic fields exist.
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

/-- Lemma 6.2 for the background of Theorem 4.1. For small `κ` there is a classical solution `F` of the
Boltzmann equation with the initial density (4.3) such that every terminal value and source of finite cost
have an energy solution, unique up to null sets, with the estimate (6.8), and such that the kinetic field
`Z^κ` of `F` exists and has an extension to all tests of finite energy with `E |Z^κ_t(f)|² ≤ C ℰ(f)`. -/
theorem adjoint_energy_for_background {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p)
    (hLions : LionsTripleInput) :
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
            ENNReal.ofReal C * adjointEnergy δ q.2 := by
  obtain ⟨κ₁, G, C_F, C₁, hκ₁, hG, hCF, -, hback⟩ := fluctuation_background hT hfluid
  obtain ⟨δ, κ₂, C, hδ, hκ₂, hC, henergy⟩ := adjoint_two_weight_energy hT hG hCF hLions
  obtain ⟨κ₃, hκ₃, hfield⟩ := exists_kineticField hT hG hCF hLions
  refine ⟨δ, min κ₁ (min κ₂ κ₃), C, hδ, lt_min hκ₁ (lt_min hκ₂ hκ₃), hC, fun κ hκ hle => ?_⟩
  obtain ⟨F, g, hcl, hini, hBG, -⟩ := hback κ hκ (hle.trans (min_le_left _ _))
  obtain ⟨ha, -, hc⟩ := henergy κ hκ (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) F g hBG
  obtain ⟨Z, hZ⟩ := hfield κ hκ (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) F g hBG
  obtain ⟨Z', hZ', heq, hvar, -⟩ := hc (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) Z hZ
  refine ⟨F, hcl, hini, fun t ht htT f R hf hR hfin => ?_, Z, Z', hZ, hZ', heq, hvar⟩
  obtain ⟨hex, hest⟩ := ha t ht htT f R hf hR
  obtain ⟨⟨h, hh⟩, huniq⟩ := hex hfin
  exact ⟨h, hh, fun h' hh' => huniq h h' hh hh', hest h hh⟩

end HardSphereFluctuations
