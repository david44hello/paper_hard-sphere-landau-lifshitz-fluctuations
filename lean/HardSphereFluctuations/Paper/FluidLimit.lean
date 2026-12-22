-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.ExpansionInputs
public import HardSphereFluctuations.Defs.FluctuatingFluid
public import HardSphereFluctuations.Defs.HardSphereInputs
public import HardSphereFluctuations.Defs.RestFluid
public import HardSphereFluctuations.Defs.VolumeLimit
import HardSphereFluctuations.Proofs.FluidLimit.Chain
import HardSphereFluctuations.Proofs.FluidLimit.Equilibrium
import HardSphereFluctuations.Proofs.FluidLimit.Rest

@[expose] public section

/-!
# From the particles to the fluctuating fluid

Proposition 5.1 and Theorem 6.1 in one statement, and the gas at rest, with which Section 7 starts.
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set Filter

/-- **The limits of Proposition 5.1 and Theorem 6.1, one after the other.** Let `(u, θ, p)` be a strong solution of the fluid
system (4.2) on `[0, T]` with the coefficients of the hard-sphere gas. For small `κ` let `F_κ` be the solution of Theorem 4.1, and
let `ρ` be a cutoff. The gas is the grand-canonical cloud (5.1) of hard spheres of diameter `d` with the intensity
`ρ(x / R) F_κ(0)`. Let `f_1, ..., f_m` be pairs of Schwartz tests `(w_j, φ_j)`, and observe the paths of
`Z^{d,R,κ}(H(ℙ w_j, φ_j))`, `j ≤ m`, on `[0, T]`.

1. As `d → 0` at fixed `κ` and `R ≥ R₀ κ`, they converge in law in `D([0, T], ℝ^m)` to a law `QR κ R` on continuous paths.
   The bound `R₀ κ` depends on the `F_κ` and on `ρ`, but not on the tests.
2. As `R → ∞` at fixed `κ`, `QR κ R` converges weakly to a law `Qκ κ`.
3. As `κ → 0`, `Qκ κ` converges weakly to `Q`.

`Q` is the law of the centered Gaussian solution of the fluctuating fluid equations (6.3)-(6.4), tested with
`f_1, ..., f_m`. The published results are those of Proposition 5.1. -/
theorem particles_to_fluid {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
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
              (fun p x => x p.1 p.2) :=
  Proofs.FluidLimit.particles_to_fluid_proof hT hfluid hHS hPD hGT h51 h62 h71 hTR hAP hKE hIF hIC hST hCB

/-- The tests `H(ℙ w, φ)` of Theorem 6.1, for Schwartz functions `w` and `φ`, are tests of Proposition 5.1. -/
theorem hydroKineticTest_isInvariantTest (f : FluidTest) : IsInvariantTest (hydroKineticTest f) :=
  Proofs.FluidLimit.hydroKineticTest_isInvariantTest_proof f

/-- **The gas at rest.** `u = 0`, `p = 0` and `θ(t) = e^{D t Δ} θ₀` with `θ₀(x) = L b(x / L)` is a strong solution of the fluid
system (4.2) on every interval `[0, T]`, for every smooth `b` with compact support. With the coefficients `ν` and `D` of the
hard-sphere gas, which are positive by `hard_sphere_coefficients`, Theorems 4.1 and 6.1 and Proposition 5.1 apply to the profiles
of Section 7. -/
theorem rest_isStrongFluidSolution {ν D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    IsStrongFluidSolution ν D T (fun _ _ => 0) (restTemperature D b L) (fun _ _ => 0) :=
  Proofs.FluidLimit.rest_isStrongFluidSolution_proof hD hb hbc hL hT

/-- For the gas at rest the covariance of the limit in Theorem 6.1 is the covariance of the Gaussian solution with which
Theorem 7.1 starts. The time `T` is arbitrary, so this covers all times `t ≥ 0`. -/
theorem rest_fluidCov {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T)
    (hq' : q'.1 ∈ Icc 0 T) :
    fluidCov ν D (fun _ _ => 0) (restTemperature D b L) q q' = restFluidCov D ν (restTemperature D b L) q q' :=
  Proofs.FluidLimit.rest_fluidCov_proof hν hD hb hbc hL hT hq hq'

/-- At equilibrium (`u = 0`, `θ = 0`) the temperature in the limit of Theorem 6.1, tested with a Schwartz function `φ`, has the
variance `(2/5) ∫ φ²` at every time. So it is `2/5` for every Schwartz test of unit norm in `L²(ℝ³)`. -/
theorem equilibrium_thermal_variance {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) {t : ℝ} (ht : 0 ≤ t)
    (φ : SchwartzMap Vec3 ℝ) :
    fluidCov ν D (fun _ _ => 0) (fun _ _ => 0) (t, FluidTest.ofTemp φ) (t, FluidTest.ofTemp φ) =
      2 / 5 * ∫ x : Vec3, φ x ^ 2 :=
  Proofs.FluidLimit.equilibrium_thermal_variance_proof hν hD ht φ

end HardSphereFluctuations
