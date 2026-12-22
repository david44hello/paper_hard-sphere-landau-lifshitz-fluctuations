-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.Background
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Part2
import HardSphereFluctuations.Proofs.Background.Bridge

@[expose] public section

/-!
# The background of Section 6 exists

Lemma 6.2 and Theorem 6.1 take a background `F = M + κ √M g` with the properties collected in
`IsTheorem41Background`. They hold for the solution of Theorem 4.1, uniformly in small `κ`.
-/

namespace HardSphereFluctuations

open MeasureTheory Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

/-- Theorem 4.1 in the form used in Section 6: for small `κ` the Boltzmann equation has a classical solution
`F = M + κ √M g` with the initial density (4.3) and the properties `IsTheorem41Background`, with constants
independent of `κ`. Moreover (6.1) holds: `g → √M a` uniformly on `[0, T] × ℝ⁶` with the weight `(1 + |v|)⁴`, also
after one spatial derivative, with the error `O(κ)`. -/
theorem fluctuation_background {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ κ₀ G C_F C : ℝ, 0 < κ₀ ∧ 0 ≤ G ∧ 0 ≤ C_F ∧ 0 ≤ C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ F g : ℝ → Vec3 → Vec3 → ℝ,
        IsClassicalBoltzmannSolution κ T F ∧
        (∀ x v : Vec3, F 0 x v =
          unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
        IsTheorem41Background T G C_F κ F g ∧
        ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
          (1 + norm3 v) ^ 4 * |g t x v - halfMaxwellian v * hydroAmplitude (u t x) (θ t x) v| ≤ C * κ ∧
          ∀ j : Fin 3, (1 + norm3 v) ^ 4 * |gradX (g t) j x v -
            halfMaxwellian v * gradX (fun y w => hydroAmplitude (u t y) (θ t y) w) j x v| ≤ C * κ :=
  Proofs.Background.fluctuation_background_proof hT hfluid

end HardSphereFluctuations
