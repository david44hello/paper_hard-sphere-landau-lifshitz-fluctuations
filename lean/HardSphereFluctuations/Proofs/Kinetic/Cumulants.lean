-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Second
public import HardSphereFluctuations.Proofs.Kinetic.Cumulants.Truncation

@[expose] public section

/-!
# Moments of sums over particles from factorial cumulants, formula (2.6)

`ρ` is any measurable record of the particles and `c_r` are its factorial cumulants. For values in a Hilbert space
the ordinary cumulants are contracted in pairs of coordinates.
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

variable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ} {R : Type*} [MeasurableSpace R]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

theorem CumulantsAux.isFinite_factorialMeasure (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε)
    (ρ : RecordRule R) (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N))
    (r : ℕ) : IsFiniteMeasure (factorialMeasure ε f₀ ρ r) :=
  ⟨(factorialMeasure_univ_le hf hε ρ hρ r).trans_lt ENNReal.one_lt_top⟩

/-- (2.6) for two factors:
`𝔼‖S - 𝔼S‖² = μ ∫ ‖g‖² dc₁ + μ² ∫ ⟪g(ρ₁), g(ρ₂)⟫ dc₂` with `S = ∑_j g(ρ_j)`. -/
theorem second_central_moment (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε) (ρ : RecordRule R)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (g : R → E)
    (hg : StronglyMeasurable g)
    (h1 : ∫⁻ q, ‖g (q 0)‖ₑ ^ 2 ∂(factorialMeasure ε f₀ ρ 1) < ∞)
    (h2 : ∫⁻ q, ‖g (q 0)‖ₑ * ‖g (q 1)‖ₑ ∂(factorialMeasure ε f₀ ρ 2) < ∞) :
    ∫ ω, ‖markSum ρ g ω - ∫ ω', markSum ρ g ω' ∂(grandCanonicalLaw ε f₀)‖ ^ 2 ∂(grandCanonicalLaw ε f₀) =
      activity ε * signedIntegral (factorialCumulant (factorialMeasure ε f₀ ρ) 1) (fun q => ‖g (q 0)‖ ^ 2) +
        activity ε ^ 2 *
          signedIntegral (factorialCumulant (factorialMeasure ε f₀ ρ) 2) (fun q => ⟪g (q 0), g (q 1)⟫_ℝ) := by
  have hF := CumulantsAux.isFinite_factorialMeasure hf hε ρ hρ
  have hP := grandCanonicalLaw_isProbabilityMeasure hf hε
  exact CumulantsAux.second_central_aux hε hρ hg h1 h2

/-- The size of the terms in (2.6) up to order four for the envelope `G`: a bound `M` for
`μ^r ∫ ∏_i G(ρ_i)^{k_i} d|c_r|` over all `k_1, ..., k_r ≥ 1` with `∑ k_i ≤ 4`. -/
def CumulantEnvelope (ε : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (ρ : RecordRule R) (G : R → ℝ≥0∞) (M : ℝ≥0∞) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ k : Fin r → ℕ, (∀ i, 1 ≤ k i) → ∑ i, k i ≤ 4 →
    ENNReal.ofReal (activity ε ^ r) *
      ∫⁻ q, ∏ i, G (q i) ^ k i ∂(factorialCumulant (factorialMeasure ε f₀ ρ) r).totalVariation ≤ M

/-- The fourth central moment of `∑_j g(ρ_j)`: one fourth cumulant and three products of two second cumulants. -/
theorem fourth_central_moment_le (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε) (ρ : RecordRule R)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N)) (g : R → E)
    (hg : StronglyMeasurable g) {G : R → ℝ≥0∞} (hG : Measurable G) (hgG : ∀ q, ‖g q‖ₑ ≤ G q) {M : ℝ≥0∞}
    (hM : CumulantEnvelope ε f₀ ρ G M) :
    ∫⁻ ω, ‖markSum ρ g ω - ∫ ω', markSum ρ g ω' ∂(grandCanonicalLaw ε f₀)‖ₑ ^ 4 ∂(grandCanonicalLaw ε f₀) ≤
      100 * (M + M ^ 2) := by
  by_cases hMtop : M = ∞
  · rw [hMtop, top_add, ENNReal.mul_top (by norm_num)]
    exact le_top
  · have hF := CumulantsAux.isFinite_factorialMeasure hf hε ρ hρ
    have hP := grandCanonicalLaw_isProbabilityMeasure hf hε
    exact CumulantsAux.fourth_central_aux hε hρ hg hG hgG hMtop hM

/-- The fourth moment of the sum of the envelopes. -/
theorem fourth_moment_le (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε) (ρ : RecordRule R)
    (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N))
    {G : R → ℝ≥0∞} (hG : Measurable G) {M : ℝ≥0∞} (hM : CumulantEnvelope ε f₀ ρ G M) :
    ∫⁻ ω, markSum ρ G ω ^ 4 ∂(grandCanonicalLaw ε f₀) ≤ 100 * (M + M ^ 2 + M ^ 3 + M ^ 4) := by
  by_cases hMtop : M = ∞
  · rw [hMtop, top_add, top_add, top_add, ENNReal.mul_top (by norm_num)]
    exact le_top
  · have hF := CumulantsAux.isFinite_factorialMeasure hf hε ρ hρ
    exact CumulantsAux.fourth_moment_aux hε hρ hG hMtop hM

/-- The cumulants of a function of the records are the images of the cumulants of the records. So the variation
only decreases. -/
theorem totalVariation_cumulant_map_le (hf : IsRegularBoltzmannFlow β T f₀ f) {ε : ℝ} (hε : 0 < ε)
    (ρ : RecordRule R) (hρ : ∀ (N : ℕ) (i : Fin N), AEMeasurable (fun z => ρ N z i) (ensemblePart ε f₀ N))
    {S : Type*} [MeasurableSpace S] {p : R → S} (hp : Measurable p) (r : ℕ) :
    (factorialCumulant (factorialMeasure ε f₀ fun N z i => p (ρ N z i)) r).totalVariation ≤
      (factorialCumulant (factorialMeasure ε f₀ ρ) r).totalVariation.map fun q i => p (q i) := by
  have hF := CumulantsAux.isFinite_factorialMeasure hf hε ρ hρ
  have hmap : (factorialMeasure ε f₀ fun N z i => p (ρ N z i)) =
      fun n => (factorialMeasure ε f₀ ρ n).map fun q i => p (q i) :=
    funext fun n => CumulantsAux.factorialMeasure_map hρ hp n
  rw [hmap, CumulantsAux.factorialCumulant_map _ hp]
  exact CumulantsAux.totalVariation_map_le _ _

end HardSphereFluctuations.Proofs.Kinetic
