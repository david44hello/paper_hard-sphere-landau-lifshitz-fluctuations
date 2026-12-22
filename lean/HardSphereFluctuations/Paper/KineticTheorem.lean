-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.ExpansionInputs
public import HardSphereFluctuations.Defs.HardSphereInputs
import HardSphereFluctuations.Proofs.Kinetic.KineticSpaceLimit
import HardSphereFluctuations.Proofs.Kinetic.SumIntegrable

@[expose] public section

/-!
# Theorem 2.1 and Lemma 2.2: the kinetic process on the regular lifespan

The objects are those of `Defs/HardSphereGas.lean`: the grand-canonical law (2.1) of `N` hard spheres of diameter `ε`, their
deterministic motion with outgoing velocities at collisions, the centered field `ζ^ε`, and the Hilbert space
`𝓗 = H⁻⁵(ℝ⁶) ⊕ H⁻³(ℝ³)⁵ ⊕ ℝᵇ`. The hypotheses are [O, Assumption 1.1], the tests (2.2), and the published results listed in
`Defs/HardSphereInputs.lean` and `Defs/ExpansionInputs.lean`. The second file has the results about the collision expansion
of particles without records; the passage to the records of Lemma 2.2 is proved.
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Set Filter

/-- **Theorem 2.1.** Let `f₀`, `f` satisfy [O, Assumption 1.1] on `[0, T]` and let `φ_1, ..., φ_b` be tests as in (2.2).
There is a centered Gaussian process with continuous paths in `𝓗`, given by its law `Q` on `C([0, T], 𝓗)`, such that
`ζ^ε(Ψ)` converges to it in law in `D([0, T], 𝓗)` with the Skorokhod `J₁` topology, along every sequence of diameters
`ε → 0`.

The covariance of `Q` is [O, (2.23)]: tested with `(g, w, c)` at time `t`, the process is the fluctuating Boltzmann
field at time `t`, tested with `g(x, v) + ∑_j χ_j(v) w_j(x) + ∑_j c_j φ_j(x, v)`. This is for `g ∈ H⁵(ℝ⁶)`, `w_j ∈ H³(ℝ³)`
and `c ∈ ℝᵇ`.

The first two parts say that (2.1) is a probability law and that the paths of `ζ^ε(Ψ)` lie almost surely in
`D([0, T], 𝓗)`. -/
theorem kinetic_process_limit {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j))
    (hHS : HardSphereFlowExists) (hPD : PastedFlowExists) (hGT : GaussianTarget) (h51 : SharpCumulantLimits)
    (h62 : PastedGaussianLimit) (h71 : DiscrepancyBound)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hKE : KineticEnvelope) (hIF : IndependentFactors)
    (hIC : InitialCumulants) (hST : StoppedSumBound) (hCB : CoarseHistoryBound)
    [MeasurableSpace C(Icc (0 : ℝ) T, KineticSpace b)] [BorelSpace C(Icc (0 : ℝ) T, KineticSpace b)] :
    (∀ ε : ℝ, 0 < ε → IsProbabilityMeasure (grandCanonicalLaw ε f₀)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂(grandCanonicalLaw ε f₀),
      IsCadlag (fieldPath ε T f₀ (hardSphereDynamics ε T) (kineticObservable φ) ω)) ∧
    ∃ (Q : Measure C(Icc (0 : ℝ) T, KineticSpace b)) (_ : IsProbabilityMeasure Q),
      IsCenteredGaussianFamily Q univ
        (fun p q : Icc (0 : ℝ) T × PhaseHs 5 × (Fin 5 → Hs 3) × (Fin b → ℝ) =>
          fluctuationCov f (p.1, kineticTestFn φ p.2.1 p.2.2.1 p.2.2.2)
            (q.1, kineticTestFn φ q.2.1 q.2.2.1 q.2.2.2))
        (fun p x => ⟪x p.1, KineticSpace.mk p.2.1 p.2.2.1 p.2.2.2⟫_ℝ) ∧
      ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {ε : ι → ℝ}, (∀ i, 0 < ε i) → Tendsto ε l (𝓝 0) →
        ∀ [∀ i, IsProbabilityMeasure (grandCanonicalLaw (ε i) f₀)],
          TendstoInDistribution
            (fun i ω => CadlagPath.ofFun
              (fieldPath (ε i) T f₀ (hardSphereDynamics (ε i) T) (kineticObservable φ) ω)) l
            CadlagPath.ofContinuous (fun i => grandCanonicalLaw (ε i) f₀) Q :=
  Proofs.Kinetic.kinetic_process_limit_proof hf hφ hHS hPD hGT h51 h62 h71 hTR hAP hKE hIF hIC hST hCB

/-- **Lemma 2.2.** For the pasted dynamics with `Γ` large and then `L` large, let `c_r^ε` be the factorial cumulants of
the particle records: the phase points at `m` times, the largest speed `V` on `[0, T]`, and the indicator `B_I` of a
collision in `I = (u, w]`. For `1 ≤ r ≤ 4`, `d ≥ 0`, `A > 0` and all small `ε`,
`∫ W_d d|c_r^ε| ≤ C μ^{1-r}` and `∫ B_{I,1} W_d d|c_r^ε| ≤ C μ^{1-r} (w - u + ε^A)`, with `W_d = ∏_j (1 + V_j)^d`. The constants depend
on neither the interval nor the times. -/
theorem marked_cumulant_bounds {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hKE : KineticEnvelope) (hIF : IndependentFactors)
    (hIC : InitialCumulants) (hST : StoppedSumBound) (hCB : CoarseHistoryBound) :
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      ∀ (r : ℕ) (hr : 1 ≤ r), r ≤ 4 → ∀ d A : ℝ, 0 ≤ d → 0 < A → ∀ m : ℕ,
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ T →
          ∀ obs : Fin m → ℝ, (∀ k, obs k ∈ Icc 0 T) →
            ∫⁻ q, ENNReal.ofReal (speedWeight d q)
                ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤
              ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹) ∧
            ∫⁻ q, ENNReal.ofReal ((q ⟨0, hr⟩).2.2 * speedWeight d q)
                ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤
              ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹ * (w - u + ε ^ A)) :=
  Proofs.Kinetic.markBounds_eventually hf hPD hTR hAP hKE hIF hIC hST hCB

/-- The observable `Ψ` of Theorem 2.1 on the Hilbert space `𝓗`: `Ψ(z)` acts on a test `(g, w, c)` by
`g(z) + ∑_j χ_j(v) w_j(x) + ∑_j c_j φ_j(z)`. -/
theorem kineticObservable_apply {b : ℕ} (φ : Fin b → Phase → ℝ) (g : PhaseHs 5) (w : Fin 5 → Hs 3)
    (c : Fin b → ℝ) (z : Phase) :
    ⟪kineticObservable φ z, KineticSpace.mk g w c⟫_ℝ =
      g.eval z + ∑ j, velocityMoment z.2 j * (w j).eval z.1 + ∑ j, c j * φ j z :=
  inner_kineticObservable φ g w c z

/-- The expectation in the field `ζ^ε_t(Ψ)` of Theorem 2.1 exists: `∑_j Ψ(z_j(t))` is integrable under the law (2.1). -/
theorem kineticObservable_sum_integrable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j))
    (hHS : HardSphereFlowExists) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleSum (hardSphereDynamics ε T) (kineticObservable φ) t) (grandCanonicalLaw ε f₀) :=
  Proofs.Kinetic.particleSum_integrable hf hHS (Proofs.Kinetic.kineticObservable_isKineticObservable hφ) hε ht

end HardSphereFluctuations
