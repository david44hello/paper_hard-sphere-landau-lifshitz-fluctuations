-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.HardSphereGas
public import HardSphereFluctuations.Defs.RestFluid
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

@[expose] public section

/-!
# The published results that Section 2 uses

Each result is a named proposition about the objects of `Defs/HardSphereGas.lean`, with its number in the source.
[O] is "Hard-sphere fluctuations on the regular Boltzmann lifespan". The phrase "choose `Γ` large and then `L` large"
of [O] is `∀ᶠ Γ in atTop, ∀ᶠ L in atTop`. The limit `ε ↓ 0` is the filter `𝓝[>] 0`.
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Set Filter

/-! ### Existence of the two dynamics -/

/-- **Alexander's theorem** (R. K. Alexander, thesis, Berkeley 1975), as stated in Deng, Hani, Ma, arXiv:2408.07818v3,
Proposition 1.2, which [O, Section 1.2] cites. For almost every configuration of `N`
non-overlapping spheres the hard-sphere motion exists on `[0, T]`, with finitely many collisions, all of them
between two particles. At every fixed time `t ∈ [0, T]` the flow map is almost everywhere measurable
(`AEMeasurable`) for the Lebesgue measure on the non-overlapping configurations. -/
def HardSphereFlowExists : Prop :=
  ∀ ε T : ℝ, 0 < ε → 0 < T → ∀ N : ℕ,
    (∀ᵐ z ∂((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N)),
      ∃ Z, IsSphereMotion ε T hardSphereRule z Z) ∧
    ∀ t ∈ Icc 0 T, AEMeasurable (fun z => hardSphereDynamics ε T N z t)
      ((volume : Measure (Fin N → Phase)).restrict (nonOverlapping ε N))

/-- **Existence of the pasted dynamics**, [O, Section 3.1], from Deng, Hani, Ma, arXiv:2408.07818v3,
Definition 4.3, Proposition 4.5 (1), (4) and Appendix A.
For almost every configuration of `N` particles, overlaps allowed, the pasted motion exists on `[0, T]`. At every
fixed time `t ∈ [0, T]` the flow map is almost everywhere measurable (`AEMeasurable`) for the Lebesgue measure on
all configurations. -/
def PastedFlowExists : Prop :=
  ∀ (ε T : ℝ) (Γ L : ℕ), 0 < ε → 0 < T → 0 < L → ∀ N : ℕ,
    (∀ᵐ z : Fin N → Phase, ∃ Z, IsSphereMotion ε T (pastedRule ε (T / L) Γ L) z Z) ∧
    ∀ t ∈ Icc 0 T, AEMeasurable (fun z : Fin N → Phase => pastedDynamics ε T Γ L N z t)

/-! ### The Gaussian limit field -/

/-- The test space `E⁰_a` of [O, (2.18)]: continuous `h` such that `e^{-a|v|²} h(x, v)` vanishes at infinity. -/
structure IsGrowthTest (a : ℝ) (h : Phase → ℝ) : Prop where
  continuous : Continuous h
  decay : Tendsto (fun z : Phase => Real.exp (-(a * normSq3 z.2)) * h z) (cocompact Phase) (𝓝 0)

/-- The norm `sup e^{-a|v|²} |h(x, v)|` of [O, (2.18)]. -/
noncomputable def growthNorm (a : ℝ) (h : Phase → ℝ) : ℝ :=
  ⨆ z : Phase, Real.exp (-(a * normSq3 z.2)) * |h z|

/-- **[O, Proposition 2.5].** Under [O, Assumption 1.1] there is a centered Gaussian field `ζ_t(h)`, `t ∈ [0, T]`,
`h ∈ E⁰_a`, `0 ≤ a < β`, with the covariance (2.23). It is linear in `h` and continuous from `E⁰_a` to `L²`, uniformly
in `t`. -/
def GaussianTarget : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ζ : ℝ → (Phase → ℝ) → Ω → ℝ),
      IsCenteredGaussianFamily P {p | p.1 ∈ Icc 0 T ∧ ∃ a ∈ Ico 0 β, IsGrowthTest a p.2} (fluctuationCov f)
        (fun p => ζ p.1 p.2) ∧
      (∀ t ∈ Icc 0 T, ∀ a ∈ Ico 0 β, ∀ (c : ℝ) (h k : Phase → ℝ), IsGrowthTest a h → IsGrowthTest a k →
        ζ t (c • h + k) =ᵐ[P] c • ζ t h + ζ t k) ∧
      ∀ a ∈ Ico 0 β, ∃ C : ℝ, ∀ t ∈ Icc 0 T, ∀ h : Phase → ℝ, IsGrowthTest a h →
        ∫ ω, ζ t h ω ^ 2 ∂P ≤ C * growthNorm a h ^ 2

/-! ### The pasted dynamics -/

/-- The factorial cumulant of order `r` of the phase points of the particles at the times `obs`, for the pasted
dynamics. -/
noncomputable def phaseCumulant (ε T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (Γ L : ℕ) {m : ℕ} (obs : Fin m → ℝ) (r : ℕ) :
    SignedMeasure (Fin r → Fin m → Phase) :=
  factorialCumulant (factorialMeasure ε f₀ (phaseRecord (pastedDynamics ε T Γ L) obs)) r

/-- **[O, Theorem 5.1]**, bound (5.2) and limits. The cumulants `c_r^ε` of the pasted process have total variation at
most `C_r μ^{1-r}`. For `r = 1, 2` the measures `μ^{r-1} c_r^ε` converge against bounded continuous functions of the
records. The source also writes the limit as a sum over collision trees; here it is a finite signed measure. -/
def SharpCumulantLimits : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∀ (m : ℕ) (obs : Fin m → ℝ), (∀ k, obs k ∈ Icc 0 T) →
      (∀ r : ℕ, 1 ≤ r → ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
        (phaseCumulant ε T f₀ Γ L obs r).totalVariation univ ≤
          ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹)) ∧
      ∀ r ∈ Icc 1 2, ∃ ν : SignedMeasure (Fin r → Fin m → Phase), ∀ g : (Fin r → Fin m → Phase) →ᵇ ℝ,
        Tendsto (fun ε => activity ε ^ (r - 1) * signedIntegral (phaseCumulant ε T f₀ Γ L obs r) g)
          (𝓝[>] 0) (𝓝 (signedIntegral ν g))

/-- The law of the tested pasted field `∑_k ζ_{t_k}(φ_k)` converges to the centered Gaussian law with the variance
given by the covariance (2.23). -/
def PastedFddLimit (T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ) (Γ L : ℕ) {m : ℕ} (obs : Fin m → ℝ)
    (φ : Fin m → Phase → ℝ) : Prop :=
  ∃ v : ℝ≥0, (v : ℝ) = ∑ i, ∑ j, fluctuationCov f (obs i, φ i) (obs j, φ j) ∧
    ∀ g : ℝ →ᵇ ℝ, Tendsto (fun ε => ∫ ω, g (∑ k, centeredField ε f₀ (pastedDynamics ε T Γ L) (φ k) (obs k) ω)
      ∂(grandCanonicalLaw ε f₀)) (𝓝[>] 0) (𝓝 (∫ x, g x ∂(gaussianReal 0 v)))

open scoped ContDiff in
/-- **[O, Proposition 6.2].** For smooth compactly supported tests `φ_k` and times `t_k`, the sum `∑_k ζ_{t_k}(φ_k)` of
the pasted dynamics converges in law to the centered Gaussian variable with the variance given by (2.23). The
source also states the convergence of all moments. -/
def PastedGaussianLimit : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∀ (m : ℕ) (obs : Fin m → ℝ) (φ : Fin m → Phase → ℝ),
      (∀ k, obs k ∈ Icc 0 T) → (∀ k, ContDiff ℝ ∞ (φ k) ∧ HasCompactSupport (φ k)) →
      PastedFddLimit T f₀ f Γ L obs φ

/-- **[O, Proposition 7.1].** The hard-sphere motion and the pasted motion from the same initial configuration differ
at some time in `[0, T]` with probability at most `C ε^{1+η}`, for some `η > 0`. -/
def DiscrepancyBound : Prop :=
  ∀ (β T : ℝ) (f₀ : Vec3 → Vec3 → ℝ) (f : ℝ → Vec3 → Vec3 → ℝ), IsRegularBoltzmannFlow β T f₀ f →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀,
      grandCanonicalLaw ε f₀ {ω | ∃ t ∈ Icc 0 T,
        hardSphereDynamics ε T ω.1 ω.2 t ≠ pastedDynamics ε T Γ L ω.1 ω.2 t} ≤
        ENNReal.ofReal (C * ε ^ (1 + η))

end HardSphereFluctuations
