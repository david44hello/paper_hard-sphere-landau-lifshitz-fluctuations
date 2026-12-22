-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.ExpansionInputs
public import HardSphereFluctuations.Defs.FluctuatingFluid
public import HardSphereFluctuations.Defs.HardSphereInputs
public import HardSphereFluctuations.Defs.VolumeLimit
import HardSphereFluctuations.Proofs.Volume.Main
import HardSphereFluctuations.Proofs.Volume.SumIntegrable

@[expose] public section

/-!
# Proposition 5.1: from finite clouds to the whole-space field

The gas is the grand-canonical gas (5.1) of hard spheres with its deterministic motion (`Defs/VolumeLimit.lean`). The
background `F` is the solution of Theorem 4.1 for a strong solution of the fluid system (4.2). The published results listed in
`Defs/HardSphereInputs.lean` and `Defs/ExpansionInputs.lean`, which Theorem 2.1 uses, are the only other hypotheses.
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

/-- **Proposition 5.1.** Let `κ` be small as in Theorem 4.1, let `F` be the solution of that theorem on `[0, T]`, which
exists, and let `ρ` be a cutoff. For all `R ≥ R₀` the Boltzmann equation (4.1) has a solution `F_R` on `[0, T]` with the datum `ρ_R F(0)`; the
`F_R` have a common Gaussian bound, and `F_R - ρ_R F → 0` uniformly with a Gaussian weight.

Let `h_1, ..., h_m` be tests `a(x) + b(x) · v + d(x) |v|²` with coefficients in every spatial Sobolev space.

(a) For `R ≥ R₀` and `d > 0`, (5.1) is a probability law and the paths of `(Z^{d,R,κ}(h_1), ..., Z^{d,R,κ}(h_m))` lie
almost surely in `D([0, T], ℝ^m)`.

(b) As `d ↓ 0` at fixed `R ≥ R₀`, these paths converge in law in `D([0, T], ℝ^m)` with the Skorokhod `J₁` topology to a
continuous centered Gaussian process. Its law on `C([0, T], ℝ^m)` is `Q_R`, and its covariance is (5.2) for `F_R`.

(c) As `R → ∞`, the laws `Q_R` converge weakly on `C([0, T], ℝ^m)` to the law `Q` of a centered Gaussian process with the
covariance (5.2) for `F`. -/
theorem volume_limit {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p)
    (hHS : HardSphereFlowExists) (hPD : PastedFlowExists) (hGT : GaussianTarget) (h51 : SharpCumulantLimits)
    (h62 : PastedGaussianLimit) (h71 : DiscrepancyBound)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hKE : KineticEnvelope) (hIF : IndependentFactors)
    (hIC : InitialCumulants) (hST : StoppedSumBound) (hCB : CoarseHistoryBound) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → (∃ F, IsFluidBackground κ T u θ F) ∧
      ∀ F : ℝ → Vec3 → Vec3 → ℝ, IsFluidBackground κ T u θ F → ∀ ρ : Vec3 → ℝ, IsCutoffProfile ρ →
      ∃ (γ A R₀ : ℝ) (FR : ℝ → ℝ → Vec3 → Vec3 → ℝ), 0 < γ ∧ 0 < R₀ ∧
        (∀ R : ℝ, R₀ ≤ R → IsClassicalBoltzmannSolution κ T (FR R) ∧ FR R 0 = cutoffDatum ρ R (F 0) ∧
          ∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ FR R t x v ∧ FR R t x v ≤ A * Real.exp (-(γ * normSq3 v))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
          Real.exp (γ * normSq3 v) * |FR R t x v - cutoffAt ρ R x * F t x v| ≤ ε) ∧
        ∀ (m : ℕ) (h : Fin m → Vec3 → Vec3 → ℝ), (∀ j, IsInvariantTest (h j)) →
          ∀ [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)],
          (∀ R : ℝ, R₀ ≤ R → ∀ d : ℝ, 0 < d →
            IsProbabilityMeasure (cloudLaw κ d (cutoffDatum ρ R (F 0))) ∧
            ∀ᵐ ω ∂(cloudLaw κ d (cutoffDatum ρ R (F 0))),
              IsCadlag (cloudPath κ T d (cutoffDatum ρ R (F 0)) h ω)) ∧
          ∃ (QR : ℝ → Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : ∀ R, IsProbabilityMeasure (QR R))
            (Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : IsProbabilityMeasure Q),
            (∀ R : ℝ, R₀ ≤ R →
              IsCenteredGaussianFamily (QR R) univ
                (fun p q : Icc (0 : ℝ) T × Fin m => kineticCov κ (FR R) (p.1, h p.2) (q.1, h q.2))
                (fun p x => x p.1 p.2) ∧
              ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {d : ι → ℝ}, (∀ i, 0 < d i) →
                Tendsto d l (𝓝 0) → ∀ [∀ i, IsProbabilityMeasure (cloudLaw κ (d i) (cutoffDatum ρ R (F 0)))],
                  TendstoInDistribution
                    (fun i ω => CadlagPath.ofFun (cloudPath κ T (d i) (cutoffDatum ρ R (F 0)) h ω)) l
                    CadlagPath.ofContinuous (fun i => cloudLaw κ (d i) (cutoffDatum ρ R (F 0))) (QR R)) ∧
            IsCenteredGaussianFamily Q univ
              (fun p q : Icc (0 : ℝ) T × Fin m => kineticCov κ F (p.1, h p.2) (q.1, h q.2))
              (fun p x => x p.1 p.2) ∧
            ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {R : ι → ℝ}, (∀ i, R₀ ≤ R i) →
              Tendsto R l atTop → TendstoInDistribution (fun _ x => x) l (fun x => x) (fun i => QR (R i)) Q :=
  Proofs.Volume.volume_limit_proof hT hfluid hHS hPD hGT h51 h62 h71 hTR hAP hKE hIF hIC hST hCB

/-- The tests `v · w(x) + e(v) φ(x) / c` with `w`, `φ` in every spatial Sobolev space are tests of Proposition 5.1. -/
theorem hydroTest_isInvariantTest {w : Vec3 → Vec3} {φ : Vec3 → ℝ} (hw : ∀ i, IsSobolevSmooth fun x => w x i)
    (hφ : IsSobolevSmooth φ) : IsInvariantTest fun x v => hydroTest (w x) (φ x) v :=
  Proofs.Volume.isInvariantTest_hydroTest hw hφ

/-- The limit in Proposition 5.1 is the kinetic field `Z^κ` of Section 6: the law `Q` is the law of every version with
continuous paths of `(Z^κ(h_1), ..., Z^κ(h_m))`. -/
theorem volume_limit_isKineticField {κ T : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {m : ℕ} {h : Fin m → Vec3 → Vec3 → ℝ}
    (hh : ∀ j, IsInvariantTest (h j)) [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)]
    [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] {Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)} [IsProbabilityMeasure Q]
    (hQ : IsCenteredGaussianFamily Q univ
      (fun p q : Icc (0 : ℝ) T × Fin m => kineticCov κ F (p.1, h p.2) (q.1, h q.2)) (fun p x => x p.1 p.2))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ}
    (hZ : IsKineticField κ T F μ Z) {X : Ω → C(Icc (0 : ℝ) T, Fin m → ℝ)}
    (hX : IsPathVersion μ T (fun j t => Z (t, h j)) X) : μ.map X = Q :=
  Proofs.Volume.volume_limit_isKineticField_proof hh hQ hZ hX

/-- In the variables `y = l x`, `τ = l t / κ`, `ε = l d` with `l = (κ / m)^{1/2}` and `m = ∫ F_{κ,R,0} > 0`, the law (5.1) is
the law (2.1) for `f₀ = (κ l)⁻¹ F_{κ,R,0}(y / l, v)`, and the field of the cloud is `√m` times the field of Section 2. -/
theorem cloud_rescaling {κ d T : ℝ} (hκ : 0 < κ) (hd : 0 < d) {G : Vec3 → Vec3 → ℝ}
    (hm : 0 < cloudMass G) :
    (cloudLaw κ d G).map (dilateConfig (cloudScale κ G)) =
        grandCanonicalLaw (cloudScale κ G * d) (scaledDatum κ (cloudScale κ G) G) ∧
      ∀ (h : Vec3 → Vec3 → ℝ), ∀ t ∈ Icc 0 T, ∀ ω : Config,
        cloudField κ T d G (fun z => h z.1 z.2) t ω = Real.sqrt (cloudMass G) *
          centeredField (cloudScale κ G * d) (scaledDatum κ (cloudScale κ G) G)
            (hardSphereDynamics (cloudScale κ G * d) (cloudScale κ G * (T / κ)))
            (scaledObs (cloudScale κ G) fun z => h z.1 z.2) (cloudScale κ G * (t / κ))
            (dilateConfig (cloudScale κ G) ω) :=
  ⟨Proofs.Volume.cloudLaw_map_dilate hκ hd (Proofs.Volume.cloudScale_pos hκ hm),
    fun h _ ht ω => Proofs.Volume.cloudField_eq hκ hd hm (fun z => h z.1 z.2) ht ω⟩

/-- The expectation in the field `Z^{d,R,κ}_t(h)` of Proposition 5.1 exists: `∑_j h(z_j(t / κ))` is integrable under the law
(5.1). The intensity `G = F_{κ,R,0}` has a Gaussian bound and vanishes for `|x| ≥ 2 R`. -/
theorem cloudSum_integrable (hHS : HardSphereFlowExists) {κ d T : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hT : 0 < T)
    {G : Vec3 → Vec3 → ℝ} (hG : Measurable fun z : Phase => G z.1 z.2) {A γ R : ℝ} (hγ : 0 < γ)
    (hGb : ∀ x v, 0 ≤ G x v ∧ G x v ≤ A * Real.exp (-(γ * normSq3 v))) (hGs : ∀ x v, R < norm3 x → G x v = 0)
    {h : Vec3 → Vec3 → ℝ} (hh : IsInvariantTest h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (cloudSum κ T d (fun z : Phase => h z.1 z.2) t) (cloudLaw κ d G) :=
  Proofs.Volume.cloudSum_integrable hHS hκ hd hT hG hγ hGb hGs hh ht

end HardSphereFluctuations
