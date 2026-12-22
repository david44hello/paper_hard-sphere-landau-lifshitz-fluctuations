-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Kinetic.Main
public import HardSphereFluctuations.Proofs.Kinetic.Marks

@[expose] public section

/-!
# Theorem 2.1 for the concrete space `𝓗`
-/

namespace HardSphereFluctuations.Proofs.Kinetic

open scoped BigOperators ENNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Set Filter

/-- A Gaussian family stays Gaussian when its index set is pulled back. -/
lemma gaussianFamily_comp {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ι → ι → ℝ} {Y : ι → Ω → ℝ}
    (h : IsCenteredGaussianFamily P univ K Y) (p : κ → ι) :
    IsCenteredGaussianFamily P univ (fun a b => K (p a) (p b)) (fun a => Y (p a)) :=
  fun n x c _ => h n (fun i => p (x i)) c fun _ => mem_univ _

theorem kinetic_process_limit_proof {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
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
            CadlagPath.ofContinuous (fun i => grandCanonicalLaw (ε i) f₀) Q := by
  have hΨ := kineticObservable_isKineticObservable hφ
  refine ⟨fun ε hε => grandCanonicalLaw_isProbabilityMeasure hf hε, fun ε hε => Eventually.of_forall fun ω =>
    fieldPath_cadlag hf hε hardSphereRule_fair (fun N t ht => (hHS ε T hε hf.time_pos N).2 t ht) hΨ ω, ?_⟩
  obtain ⟨Q, hQ, hG, hlim⟩ :=
    observable_path_limit hf hHS hPD hGT h51 h62 h71
      (markBounds_eventually hf hPD hTR hAP hKE hIF hIC hST hCB) hΨ
  refine ⟨Q, hQ, ?_, hlim⟩
  have h := gaussianFamily_comp hG
    (fun p : Icc (0 : ℝ) T × PhaseHs 5 × (Fin 5 → Hs 3) × (Fin b → ℝ) =>
      (p.1, KineticSpace.mk p.2.1 p.2.2.1 p.2.2.2))
  simp only [observableCov, inner_kineticObservable] at h
  exact h

end HardSphereFluctuations.Proofs.Kinetic
