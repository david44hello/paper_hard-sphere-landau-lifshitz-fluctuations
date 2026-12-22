-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.ExpansionInputs
public import HardSphereFluctuations.Defs.FluctuatingFluid
public import HardSphereFluctuations.Defs.HardSphereInputs
public import HardSphereFluctuations.Defs.VolumeLimit
import HardSphereFluctuations.Paper.EnergyComplete
import HardSphereFluctuations.Paper.FluctuationTheorem
import HardSphereFluctuations.Paper.VolumeTheorem
import HardSphereFluctuations.Proofs.BulkField.PathLimit
import HardSphereFluctuations.Proofs.Fluctuation.Main
import HardSphereFluctuations.Proofs.Fluctuation.Tests

@[expose] public section

/-!
# From the particles to the fluctuating fluid

Proposition 5.1 and Theorem 6.1 put together: first the diameter `d → 0`, then the cutoff radius `R → ∞`, then `κ → 0`.
-/

namespace HardSphereFluctuations.Proofs.FluidLimit

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

/-- The tests of Theorem 6.1 are tests of Proposition 5.1. -/
theorem hydroKineticTest_isInvariantTest_proof (f : FluidTest) : IsInvariantTest (hydroKineticTest f) := by
  have h := (Fluctuation.lerayField_smooth f).1
  refine hydroTest_isInvariantTest (w := lerayField f.w) (φ := f.φ) (fun i n => ?_) fun n => ?_
  · obtain ⟨C, hw, -⟩ := h n
    obtain ⟨U, hU, -⟩ := hw i
    exact ⟨U, hU⟩
  · obtain ⟨C, -, U, hU, -⟩ := h n
    exact ⟨U, hU⟩

namespace ChainAux

/-- Convergence in distribution depends only on the laws. -/
lemma tendsto_of_laws {E Ω' ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω'] {l : Filter ι} {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {V : ∀ i, Ω i → E} {V' : Ω' → E}
    (h : TendstoInDistribution V l V' μ μ') {P : ι → Measure E} [∀ i, IsProbabilityMeasure (P i)]
    {Q : Measure E} [IsProbabilityMeasure Q] (hP : ∀ i, (μ i).map (V i) = P i) (hQ : μ'.map V' = Q) :
    TendstoInDistribution (fun _ x => x) l (fun x => x) P Q where
  forall_aemeasurable _ := aemeasurable_id'
  aemeasurable_limit := aemeasurable_id'
  tendsto := by
    have h1 := h.tendsto
    simp only [hP, hQ] at h1
    simpa only [Measure.map_id'] using h1

/-- The law of a continuous version of a centered Gaussian family is a centered Gaussian law on the path space. -/
lemma family_map {T : ℝ} {m : ℕ} [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)]
    [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {C : ℝ × FluidTest → ℝ × FluidTest → ℝ} {Y : ℝ × FluidTest → Ω → ℝ}
    (hY : IsCenteredGaussianFamily μ {p | p.1 ∈ Icc (0 : ℝ) T} C Y) (f : Fin m → FluidTest)
    {V : Ω → C(Icc (0 : ℝ) T, Fin m → ℝ)} (hV : IsPathVersion μ T (fun j t => Y (t, f j)) V) :
    IsCenteredGaussianFamily (μ.map V) univ
      (fun p q : Icc (0 : ℝ) T × Fin m => C (p.1, f p.2) (q.1, f q.2)) (fun p x => x p.1 p.2) := by
  have h1 : IsCenteredGaussianFamily μ univ
      (fun p q : Icc (0 : ℝ) T × Fin m => C (p.1, f p.2) (q.1, f q.2)) fun p ω => V ω p.1 p.2 :=
    BulkField.IsCenteredGaussianFamily.congr_ae
      (BulkField.IsCenteredGaussianFamily.reindex hY (fun p : Icc (0 : ℝ) T × Fin m => ((p.1 : ℝ), f p.2))
        (fun p _ => p.1.2) fun _ _ _ _ => rfl)
      fun p _ => hV.2 p.2 p.1
  intro n x c hx
  obtain ⟨v, hv, hL⟩ := h1 n x c hx
  refine ⟨v, hv, ?_⟩
  have hc : Continuous fun y : C(Icc (0 : ℝ) T, Fin m → ℝ) => ∑ i, c i * y (x i).1 (x i).2 :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply (x i).2).comp (continuous_eval_const (x i).1))
  exact HasLaw.comp_of_hasLaw_comp (f := fun y : C(Icc (0 : ℝ) T, Fin m → ℝ) => ∑ i, c i * y (x i).1 (x i).2)
    hc.measurable.aemeasurable (hasLaw_map hV.1) HasLaw.id hL

/-- The first two limits at a fixed `κ`: the laws `QR R` for `d → 0`, and their limit `Q` for `R → ∞`, which is the law of
the kinetic field with the tests `H(ℙ w_j, φ_j)`. -/
def AreVolumeLaws (κ T : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (ρ : Vec3 → ℝ) (R₀ : ℝ) {m : ℕ} (f : Fin m → FluidTest)
    [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)]
    (QR : ℝ → Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) [∀ R, IsProbabilityMeasure (QR R)]
    (Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) [IsProbabilityMeasure Q] : Prop :=
  (∀ R : ℝ, R₀ ≤ R →
    ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {d : ι → ℝ}, (∀ i, 0 < d i) →
      Tendsto d l (𝓝 0) → ∀ [∀ i, IsProbabilityMeasure (cloudLaw κ (d i) (cutoffDatum ρ R (F 0)))],
        TendstoInDistribution
          (fun i ω => CadlagPath.ofFun
            (cloudPath κ T (d i) (cutoffDatum ρ R (F 0)) (fun j => hydroKineticTest (f j)) ω)) l
          CadlagPath.ofContinuous (fun i => cloudLaw κ (d i) (cutoffDatum ρ R (F 0))) (QR R)) ∧
  IsCenteredGaussianFamily Q univ
    (fun p q : Icc (0 : ℝ) T × Fin m =>
      kineticCov κ F (p.1, hydroKineticTest (f p.2)) (q.1, hydroKineticTest (f q.2)))
    (fun p x => x p.1 p.2) ∧
  ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {R : ι → ℝ},
    (∀ i, R₀ ≤ R i) → Tendsto R l atTop →
      TendstoInDistribution (fun _ x => x) l (fun x => x) (fun i => QR (R i)) Q

/-- Proposition 5.1 for all finite lists of tests `H(ℙ w, φ)`, with one radius `R₀`. -/
def VolumeLimits (κ T : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ) (ρ : Vec3 → ℝ) (R₀ : ℝ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → FluidTest)
    [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)],
    (∀ R : ℝ, R₀ ≤ R → ∀ d : ℝ, 0 < d →
      IsProbabilityMeasure (cloudLaw κ d (cutoffDatum ρ R (F 0))) ∧
      ∀ᵐ ω ∂(cloudLaw κ d (cutoffDatum ρ R (F 0))),
        IsCadlag (cloudPath κ T d (cutoffDatum ρ R (F 0)) (fun j => hydroKineticTest (f j)) ω)) ∧
    ∃ (QR : ℝ → Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : ∀ R, IsProbabilityMeasure (QR R))
      (Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : IsProbabilityMeasure Q),
      AreVolumeLaws κ T F ρ R₀ f QR Q

section Fluid

variable {T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}

/-- The last limit `κ → 0`, for the laws of the tested kinetic fields. -/
theorem exists_fluid_law (hT : 0 < T)
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∀ κ₀ ≤ κ₂, ∀ F : ℝ → ℝ → Vec3 → Vec3 → ℝ,
      (∀ κ ∈ Ioc 0 κ₀, IsFluidBackground κ T u θ (F κ)) → ∀ (m : ℕ) (f : Fin m → FluidTest)
        [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)],
        ∃ (Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : IsProbabilityMeasure Q),
          IsCenteredGaussianFamily Q univ
            (fun p q : Icc (0 : ℝ) T × Fin m =>
              fluidCov hardSphereViscosity hardSphereDiffusivity u θ (p.1, f p.2) (q.1, f q.2))
            (fun p x => x p.1 p.2) ∧
          ∀ (Qκ : ℝ → Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) [∀ κ, IsProbabilityMeasure (Qκ κ)],
            (∀ κ ∈ Ioc 0 κ₀, IsCenteredGaussianFamily (Qκ κ) univ
              (fun p q : Icc (0 : ℝ) T × Fin m =>
                kineticCov κ (F κ) (p.1, hydroKineticTest (f p.2)) (q.1, hydroKineticTest (f q.2)))
              (fun p x => x p.1 p.2)) →
            ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {κ : ι → ℝ}, (∀ i, κ i ∈ Ioc 0 κ₀) →
              Tendsto κ l (𝓝 0) →
                TendstoInDistribution (fun _ x => x) l (fun x => x) (fun i => Qκ (κ i)) Q := by
  obtain ⟨⟨Ω', mΩ', μ', hμ', Y, X', hY, hX'⟩, κ₂, hκ₂, hex⟩ := fluctuation_fields_exist hT hfluid
  refine ⟨κ₂, hκ₂, fun κ₀ hle F hF m f ms hb => ?_⟩
  obtain rfl : ms = ContinuousMap.measurableSpace := hb.measurable_eq.trans BorelSpace.measurable_eq.symm
  obtain ⟨L, hL⟩ := Fluctuation.exists_testPath T f
  have hV' := Fluctuation.pathVersion_of_fieldPath hX' hL
  have hprob : IsProbabilityMeasure (μ'.map fun ω => L (X' ω)) :=
    (Measure.isProbabilityMeasure_map_iff hV'.1).2 hμ'
  refine ⟨μ'.map fun ω => L (X' ω), hprob, family_map hY f hV', ?_⟩
  intro Qκ _ hQκ ι l _ κ hκ hlim
  choose Ω mΩ μ hμ Z X hZ hX using fun i => (hex (κ i) (hκ i).1 ((hκ i).2.trans hle)).2 (F (κ i)) (hF (κ i) (hκ i))
  have hV := fun i => Fluctuation.pathVersion_of_fieldPath (hX i) hL
  have hconv := fluctuation_convergence_tests hT hfluid (fun i => (hκ i).1) hlim (fun i => hF (κ i) (hκ i)) μ Z hZ
    μ' Y hY f (fun i ω => L (X i ω)) hV (fun ω => L (X' ω)) hV'
  exact tendsto_of_laws hconv (fun i => volume_limit_isKineticField
    (h := fun j => hydroKineticTest (f j)) (fun j => hydroKineticTest_isInvariantTest_proof (f j))
    (hQκ (κ i) (hκ i)) (hZ i) (hV i)) rfl

end Fluid

end ChainAux

/-- The three limits, one after the other. -/
theorem particles_to_fluid_proof {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p)
    (hHS : HardSphereFlowExists) (hPD : PastedFlowExists) (hGT : GaussianTarget) (h51 : SharpCumulantLimits)
    (h62 : PastedGaussianLimit) (h71 : DiscrepancyBound)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hKE : KineticEnvelope) (hIF : IndependentFactors)
    (hIC : InitialCumulants) (hST : StoppedSumBound) (hCB : CoarseHistoryBound) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ (∀ κ ∈ Ioc 0 κ₀, ∃ F, IsFluidBackground κ T u θ F) ∧
      ∀ F : ℝ → ℝ → Vec3 → Vec3 → ℝ, (∀ κ ∈ Ioc 0 κ₀, IsFluidBackground κ T u θ (F κ)) →
      ∀ ρ : Vec3 → ℝ, IsCutoffProfile ρ →
      ∃ R₀ : ℝ → ℝ, (∀ κ ∈ Ioc 0 κ₀, 0 < R₀ κ) ∧
        ∀ (m : ℕ) (f : Fin m → FluidTest)
          [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)],
          (∀ κ ∈ Ioc 0 κ₀, ∀ R : ℝ, R₀ κ ≤ R → ∀ d : ℝ, 0 < d →
            IsProbabilityMeasure (cloudLaw κ d (cutoffDatum ρ R (F κ 0))) ∧
            ∀ᵐ ω ∂(cloudLaw κ d (cutoffDatum ρ R (F κ 0))),
              IsCadlag (cloudPath κ T d (cutoffDatum ρ R (F κ 0)) (fun j => hydroKineticTest (f j)) ω)) ∧
          ∃ (QR : ℝ → ℝ → Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : ∀ κ R, IsProbabilityMeasure (QR κ R))
            (Qκ : ℝ → Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : ∀ κ, IsProbabilityMeasure (Qκ κ))
            (Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : IsProbabilityMeasure Q),
            (∀ κ ∈ Ioc 0 κ₀, ∀ R : ℝ, R₀ κ ≤ R →
              ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {d : ι → ℝ}, (∀ i, 0 < d i) →
                Tendsto d l (𝓝 0) → ∀ [∀ i, IsProbabilityMeasure (cloudLaw κ (d i) (cutoffDatum ρ R (F κ 0)))],
                  TendstoInDistribution
                    (fun i ω => CadlagPath.ofFun
                      (cloudPath κ T (d i) (cutoffDatum ρ R (F κ 0)) (fun j => hydroKineticTest (f j)) ω)) l
                    CadlagPath.ofContinuous (fun i => cloudLaw κ (d i) (cutoffDatum ρ R (F κ 0))) (QR κ R)) ∧
            (∀ κ ∈ Ioc 0 κ₀, ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {R : ι → ℝ},
              (∀ i, R₀ κ ≤ R i) → Tendsto R l atTop →
                TendstoInDistribution (fun _ x => x) l (fun x => x) (fun i => QR κ (R i)) (Qκ κ)) ∧
            (∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {κ : ι → ℝ}, (∀ i, κ i ∈ Ioc 0 κ₀) →
              Tendsto κ l (𝓝 0) →
                TendstoInDistribution (fun _ x => x) l (fun x => x) (fun i => Qκ (κ i)) Q) ∧
            IsCenteredGaussianFamily Q univ
              (fun p q : Icc (0 : ℝ) T × Fin m =>
                fluidCov hardSphereViscosity hardSphereDiffusivity u θ (p.1, f p.2) (q.1, f q.2))
              (fun p x => x p.1 p.2) := by
  obtain ⟨κ₁, hκ₁, hvol⟩ := volume_limit hT hfluid hHS hPD hGT h51 h62 h71 hTR hAP hKE hIF hIC hST hCB
  obtain ⟨κ₂, hκ₂, hlast⟩ := ChainAux.exists_fluid_law hT hfluid
  have h1 : ∀ κ ∈ Ioc 0 (min κ₁ κ₂), κ ∈ Ioc 0 κ₁ := fun κ hκ => ⟨hκ.1, hκ.2.trans (min_le_left _ _)⟩
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ => (hvol κ hκ.1 (h1 κ hκ).2).1, fun F hF ρ hρ => ?_⟩
  have hrad : ∀ κ : ℝ, ∃ R₀ : ℝ, κ ∈ Ioc 0 (min κ₁ κ₂) → 0 < R₀ ∧
      ChainAux.VolumeLimits κ T (F κ) ρ R₀ := fun κ => by
    by_cases hκ : κ ∈ Ioc 0 (min κ₁ κ₂)
    · obtain ⟨γ, A, R₀, FR, -, hR₀, -, -, h⟩ := (hvol κ hκ.1 (h1 κ hκ).2).2 (F κ) (hF κ hκ) ρ hρ
      refine ⟨R₀, fun _ => ⟨hR₀, fun m f _ _ => ?_⟩⟩
      obtain ⟨hpath, QR, hQR, Q, hQ, hfirst, hcov, hsecond⟩ :=
        h m (fun j => hydroKineticTest (f j)) fun j => hydroKineticTest_isInvariantTest_proof (f j)
      exact ⟨hpath, QR, hQR, Q, hQ, fun R hR => (hfirst R hR).2, hcov, hsecond⟩
    · exact ⟨1, fun h => absurd h hκ⟩
  choose R₀ hR₀ using hrad
  refine ⟨R₀, fun κ hκ => (hR₀ κ hκ).1, fun m f _ _ => ⟨fun κ hκ => ((hR₀ κ hκ).2 m f).1, ?_⟩⟩
  have hlaws : ∀ κ : ℝ, ∃ (QR : ℝ → Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : ∀ R, IsProbabilityMeasure (QR R))
      (Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : IsProbabilityMeasure Q),
      κ ∈ Ioc 0 (min κ₁ κ₂) → ChainAux.AreVolumeLaws κ T (F κ) ρ (R₀ κ) f QR Q := fun κ => by
    by_cases hκ : κ ∈ Ioc 0 (min κ₁ κ₂)
    · obtain ⟨-, QR, hQR, Q, hQ, h⟩ := (hR₀ κ hκ).2 m f
      exact ⟨QR, hQR, Q, hQ, fun _ => h⟩
    · exact ⟨fun _ => Measure.dirac 0, fun _ => inferInstance, Measure.dirac 0, inferInstance, fun h => absurd h hκ⟩
  choose QR hQR Qκ hQκ hlim using hlaws
  obtain ⟨Q, hQ, hcov, hthird⟩ := hlast (min κ₁ κ₂) (min_le_right _ _) F hF m f
  exact ⟨QR, hQR, Qκ, hQκ, Q, hQ, fun κ hκ => (hlim κ hκ).1, fun κ hκ => (hlim κ hκ).2.2,
    hthird Qκ fun κ hκ => (hlim κ hκ).2.1, hcov⟩

end HardSphereFluctuations.Proofs.FluidLimit
