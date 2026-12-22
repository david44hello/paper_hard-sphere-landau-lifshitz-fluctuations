-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Cutoff
import HardSphereFluctuations.Proofs.Background.Main
import HardSphereFluctuations.Proofs.Cutoff.Main
import HardSphereFluctuations.Proofs.Cutoff.PathDecay
import HardSphereFluctuations.Proofs.Cutoff.Profile

@[expose] public section

/-!
# The background with a spatial cutoff (Section 5, "Cutoff at fixed mean free path")

At fixed `κ` the Boltzmann equation with the datum `ρ_R F(0)` has a classical solution on the interval `[0, T]` of the
background `F` for all large `R`, and it is close to `ρ_R F` with a Gaussian weight.
-/

namespace HardSphereFluctuations

open scoped ZeroAtInfty
open MeasureTheory Set

/-- There is a cutoff `ρ` as in Section 5. -/
theorem exists_isCutoffProfile : ∃ ρ : Vec3 → ℝ, IsCutoffProfile ρ :=
  Proofs.Cutoff.exists_profile

/-- Let `F` be a nonnegative classical solution of (4.1) on `[0, T]` with the properties `IsDecayingBackground`. There
are `γ > 0`, `C` and `R₀` such that for all `R ≥ R₀` the equation (4.1) has a nonnegative classical solution `F_R` on
`[0, T]` with the datum `ρ_R F(0)` and the bound `C e^{-γ |v|²}`, and
`sup_{t, x, v} e^{γ |v|²} |F_R - ρ_R F| → 0` as `R → ∞`. -/
theorem cutoff_background {κ T A : ℝ} (hκ : 0 < κ) (hT : 0 < T) {F : ℝ → Vec3 → Vec3 → ℝ}
    (hF : IsDecayingBackground κ T A F) {ρ : Vec3 → ℝ} (hρ : IsCutoffProfile ρ) :
    ∃ (γ C R₀ : ℝ) (FR : ℝ → ℝ → Vec3 → Vec3 → ℝ), 0 < γ ∧ 0 < R₀ ∧
      (∀ R : ℝ, R₀ ≤ R → IsClassicalBoltzmannSolution κ T (FR R) ∧
        (∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ FR R t x v) ∧
        (∀ x v : Vec3, FR R 0 x v = cutoffAt ρ R x * F 0 x v) ∧
        ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |FR R t x v| ≤ C * Real.exp (-(γ * normSq3 v))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
        Real.exp (γ * normSq3 v) * |FR R t x v - cutoffAt ρ R x * F t x v| ≤ ε :=
  Proofs.Cutoff.cutoff_background_proof hκ hT hF hρ

/-- The solution `F = M + κ √M g` of Theorem 4.1 has the properties `IsDecayingBackground`: `m⁴ g` is a continuous
path in `C₀(ℝ³_v, H^s_x)`, so its values form a compact family in `H^s` and tend to zero uniformly as `|x| → ∞`. -/
theorem background_isDecaying {κ T : ℝ} {s : ℕ} (hs : 5 ≤ s) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hF : IsClassicalBoltzmannSolution κ T F)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F t x v)
    (hexp : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      F t x v = unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * g t x v)
    (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs s)))
    (hG : ∀ (t : Icc (0 : ℝ) T) (x v : Vec3), (G t v).eval x = weightM v ^ 4 * g t x v) :
    ∃ A : ℝ, IsDecayingBackground κ T A F :=
  Proofs.Cutoff.isDecayingBackground_of_path (by omega) hF hpos hexp G hG

/-- The cutoff at fixed `κ` for the solution of Theorem 4.1. For small `κ` the equation (4.1) has a nonnegative
classical solution `F` on `[0, T]` with the initial density (4.3), and for every cutoff `ρ` the solutions `F_R` with the
data `ρ_R F(0)` exist on `[0, T]` for large `R`, with a common Gaussian bound, and
`sup_{t, x, v} e^{γ |v|²} |F_R - ρ_R F| → 0` as `R → ∞`. -/
theorem cutoff_background_of_fluid {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ (A : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ),
      IsDecayingBackground κ T A F ∧
      (∀ x v : Vec3, F 0 x v =
        unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
      ∀ ρ : Vec3 → ℝ, IsCutoffProfile ρ → ∃ (γ C R₀ : ℝ) (FR : ℝ → ℝ → Vec3 → Vec3 → ℝ), 0 < γ ∧ 0 < R₀ ∧
        (∀ R : ℝ, R₀ ≤ R → IsClassicalBoltzmannSolution κ T (FR R) ∧
          (∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ FR R t x v) ∧
          (∀ x v : Vec3, FR R 0 x v = cutoffAt ρ R x * F 0 x v) ∧
          ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |FR R t x v| ≤ C * Real.exp (-(γ * normSq3 v))) ∧
        ∀ ε : ℝ, 0 < ε → ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
          Real.exp (γ * normSq3 v) * |FR R t x v - cutoffAt ρ R x * F t x v| ≤ ε := by
  obtain ⟨κ₀, _, hκ₀, h⟩ := Proofs.Background.background_theorem_proof hT hfluid (s := 5) le_rfl
  refine ⟨κ₀, hκ₀, fun κ hκ hκle => ?_⟩
  obtain ⟨F, g, hF, hpos, hinit, hexp, -, G, hG⟩ := h κ hκ hκle
  obtain ⟨A, hA⟩ := background_isDecaying le_rfl hF hpos hexp G hG
  exact ⟨A, F, hA, hinit, fun ρ hρ => cutoff_background hκ hT hA hρ⟩

end HardSphereFluctuations
