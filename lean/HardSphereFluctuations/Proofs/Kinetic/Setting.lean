-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.HardSphereInputs

@[expose] public section

/-!
# Shared definitions for the proof of Theorem 2.1

The proof works with an observable `Ψ` with values in any separable real Hilbert space `E`. Only
`Proofs/Kinetic/Observable.lean` sees the concrete space `𝓗` of the paper.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

/-- What the proof needs from the observable `Ψ`: continuity, quadratic velocity growth, Lipschitz dependence along
free flight, and decay in `x` of each scalar test `⟪e, Ψ⟫`. -/
structure IsKineticObservable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ψ : Phase → E) :
    Prop where
  continuous : Continuous Ψ
  growth : ∃ C : ℝ, ∀ x v : Vec3, ‖Ψ (x, v)‖ ≤ C * (1 + norm3 v) ^ 2
  transport : ∃ C : ℝ, ∀ (x v : Vec3) (s : ℝ), ‖Ψ (x + s • v, v) - Ψ (x, v)‖ ≤ C * |s| * (1 + norm3 v) ^ 3
  decay : ∀ e : E, ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, ∀ x v : Vec3, R < norm3 x →
    |⟪Ψ (x, v), e⟫_ℝ| ≤ δ * (1 + norm3 v) ^ 2

/-- A continuous scalar test with `|q(x, v)| / (1 + |v|)³ → 0` at infinity in `(x, v)`. These are the limits of
smooth compactly supported tests in the norm `sup (1 + |v|)⁻³ |q|`. -/
structure IsTameTest (q : Phase → ℝ) : Prop where
  continuous : Continuous q
  decay : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, ∀ z : Phase, R < ‖z‖ → |q z| ≤ δ * (1 + norm3 z.2) ^ 3

/-- The bounds (2.3) of Lemma 2.2 for the pasted dynamics with the cutoffs `Γ`, `L`. -/
def MarkBounds (T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) : Prop :=
  ∀ (r : ℕ) (hr : 1 ≤ r), r ≤ 4 → ∀ d A : ℝ, 0 ≤ d → 0 < A → ∀ m : ℕ,
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ T →
      ∀ obs : Fin m → ℝ, (∀ k, obs k ∈ Icc 0 T) →
        ∫⁻ q, ENNReal.ofReal (speedWeight d q)
            ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤
          ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹) ∧
        ∫⁻ q, ENNReal.ofReal ((q ⟨0, hr⟩).2.2 * speedWeight d q)
            ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤
          ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹ * (w - u + ε ^ A))

/-- The conserved quantity `Y = N + ∑_j |v_j|²` of a configuration. -/
noncomputable def particleEnergy (ω : Config) : ℝ := ∑ i : Fin ω.1, (1 + normSq3 (ω.2 i).2)

/-- `∑_j g(ρ_j)` for a function `g` of the particle records. -/
def markSum {R E : Type*} [AddCommMonoid E] (ρ : RecordRule R) (g : R → E) (ω : Config) : E :=
  ∑ i : Fin ω.1, g (ρ ω.1 ω.2 i)

/-- A collision rule is fair if it treats the two particles alike and only looks at the past. -/
structure IsFairRule (rule : CollisionRule) : Prop where
  symm : ∀ N Z t i j, rule N Z t i j → rule N Z t j i
  causal : ∀ N Z Z' t, 0 < t → (∀ s ∈ Ico 0 t, Z s = Z' s) → ∀ i j, rule N Z t i j → rule N Z' t i j

end HardSphereFluctuations.Proofs.Kinetic
