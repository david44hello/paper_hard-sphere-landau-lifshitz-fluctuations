-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.RestFluid
import HardSphereFluctuations.Proofs.BulkField.Main
import HardSphereFluctuations.Proofs.BulkField.Growth

@[expose] public section

/-!
# Theorem 7.1 and Corollary 7.2 for the Gaussian solution itself

Every statement quantifies over all probability spaces, all Gaussian solutions and all versions with
continuous paths. The limits are taken along any countably generated filter `l` on any index set `ι`, so
sequences and real parameters tending to infinity are both covered.
-/

namespace HardSphereFluctuations

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Topology

/-- Theorem 7.1, first part. The fields for the profiles `θ₀(x) = R b(x / R)` converge, as `R → ∞`,
jointly on every finite list of Schwartz tests in continuous paths on `[0, T]`. The limit is the
Gaussian field with constant gradient `g = ∇b(0)`, whose excess temperature covariance has the
spectral density (7.1). The paper takes `g ≠ 0`, which is not needed here. -/
theorem bulk_transient_limit {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {R : ι → ℝ} (hRpos : ∀ i, 0 < R i) (hR : Tendsto R l atTop)
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Y : ∀ i, ℝ × FluidTest → Ω i → ℝ)
    (hY : ∀ i, IsRestFluidSolution D ν (restTemperature D b (R i)) (μ i) (Y i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Y' : ℝ × FluidTest → Ω' → ℝ)
    (hY' : IsCenteredGaussianFamily μ' {p | 0 ≤ p.1} (transientCov D ν (gradScalar3D b 0)) Y')
    {m : ℕ} (f : Fin m → FluidTest) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))]
    (X : ∀ i, Ω i → C(Set.Icc (0 : ℝ) T, Fin m → ℝ))
    (hX : ∀ i, IsPathVersion (μ i) T (fun j t => Y i (t, f j)) (X i))
    (X' : Ω' → C(Set.Icc (0 : ℝ) T, Fin m → ℝ))
    (hX' : IsPathVersion μ' T (fun j t => Y' (t, f j)) X') :
    TendstoInDistribution X l X' μ μ' :=
  Proofs.BulkField.bulk_transient_limit_proof hD hν hb hbc hRpos hR μ Y hY μ' Y' hY' f hT X hX X' hX'

/-- Theorem 7.1, second part. For the constant gradient `g` and temperature tests of integral zero, the
field observed on `[t₀, t₀ + T]` converges, as `t₀ → ∞`, to the stationary field whose excess has the
space-time spectral density (7.2). -/
theorem bulk_stationary_limit {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {t₀ : ι → ℝ} (ht₀pos : ∀ i, 0 ≤ t₀ i) (ht₀ : Tendsto t₀ l atTop)
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Y : ∀ i, ℝ × FluidTest → Ω i → ℝ)
    (hY : ∀ i, IsCenteredGaussianFamily (μ i) {p | 0 ≤ p.1} (transientCov D ν g) (Y i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Y' : ℝ × FluidTest → Ω' → ℝ)
    (hY' : IsCenteredGaussianFamily μ' {p | p.2.MeanZero} (stationaryCov D ν g) Y')
    {m : ℕ} (f : Fin m → FluidTest) (hf : ∀ j, (f j).MeanZero) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))]
    (X : ∀ i, Ω i → C(Set.Icc (0 : ℝ) T, Fin m → ℝ))
    (hX : ∀ i, IsPathVersion (μ i) T (fun j t => Y i (t₀ i + t, f j)) (X i))
    (X' : Ω' → C(Set.Icc (0 : ℝ) T, Fin m → ℝ))
    (hX' : IsPathVersion μ' T (fun j t => Y' (t, f j)) X') :
    TendstoInDistribution X l X' μ μ' :=
  Proofs.BulkField.bulk_stationary_limit_proof hD hν g ht₀pos ht₀ μ Y hY μ' Y' hY' f hf hT X hX X' hX'

/-- Theorem 7.1, third part. The same stationary limit holds directly after the fluid limit along
`R, t₀ → ∞` with `t₀ / R² → α ∈ [0, ∞)`, with `g` replaced by `g_α = (e^{D α Δ} ∇b)(0)`. -/
theorem bulk_diagonal_limit {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) {α : ℝ} (hα : 0 ≤ α)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {R t₀ : ι → ℝ} (hRpos : ∀ i, 0 < R i) (ht₀pos : ∀ i, 0 ≤ t₀ i)
    (hR : Tendsto R l atTop) (ht₀ : Tendsto t₀ l atTop)
    (hrat : Tendsto (fun i => t₀ i / R i ^ 2) l (𝓝 α))
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Y : ∀ i, ℝ × FluidTest → Ω i → ℝ)
    (hY : ∀ i, IsRestFluidSolution D ν (restTemperature D b (R i)) (μ i) (Y i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Y' : ℝ × FluidTest → Ω' → ℝ)
    (hY' : IsCenteredGaussianFamily μ' {p | p.2.MeanZero}
      (stationaryCov D ν (heatEvolvedGrad D α (gradScalar3D b))) Y')
    {m : ℕ} (f : Fin m → FluidTest) (hf : ∀ j, (f j).MeanZero) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))]
    (X : ∀ i, Ω i → C(Set.Icc (0 : ℝ) T, Fin m → ℝ))
    (hX : ∀ i, IsPathVersion (μ i) T (fun j t => Y i (t₀ i + t, f j)) (X i))
    (X' : Ω' → C(Set.Icc (0 : ℝ) T, Fin m → ℝ))
    (hX' : IsPathVersion μ' T (fun j t => Y' (t, f j)) X') :
    TendstoInDistribution X l X' μ μ' :=
  Proofs.BulkField.bulk_diagonal_limit_proof hD hν hb hbc hα hRpos ht₀pos hR ht₀ hrat μ Y hY μ' Y' hY' f hf hT X hX
    X' hX'

/-- Theorem 7.1, the spectral densities (7.2). For `k ≠ 0` the space-time density, integrated over the
frequency and divided by `2π`, is the equal-time density `|P_k g|² / (D (D + ν) |k|⁴)`. On tests of
integral zero the excess covariance at equal times has this density. -/
theorem bulk_stationary_densities {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) :
    (∀ k : Vec3, k ≠ 0 →
      Integrable (fun ω : ℝ => dynamicExcessSpectrum D ν k g ω) ∧
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, dynamicExcessSpectrum D ν k g ω = stationaryExcessSpectrum D ν k g) ∧
    (∀ f₁ f₂ : FluidTest, f₁.MeanZero → f₂.MeanZero →
      Integrable (fun k : Vec3 => testPairHat f₁.φ f₂.φ k * stationaryExcessSpectrum D ν k g) ∧
      stationaryExcessCov D ν g f₁.φ f₂.φ 0 =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, testPairHat f₁.φ f₂.φ k * stationaryExcessSpectrum D ν k g) :=
  Proofs.BulkField.bulk_stationary_densities_proof hD hν g

/-- The fields in Theorem 7.1 exist, with continuous versions on every bounded interval for every finite
list of tests: the solution for each profile, the limit field with constant gradient, and the
stationary field (for tests with temperature part of integral zero).
The gradient `g` may be zero here, since `g_α` can vanish at a positive age `α`. -/
theorem bulk_fields_exist {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) (g : Vec3) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℝ → ℝ × FluidTest → Ω → ℝ) (Ytr Yst : ℝ × FluidTest → Ω → ℝ),
      (∀ R, 0 < R → IsRestFluidSolution D ν (restTemperature D b R) μ (Y R)) ∧
      IsCenteredGaussianFamily μ {p | 0 ≤ p.1} (transientCov D ν g) Ytr ∧
      IsCenteredGaussianFamily μ {p | p.2.MeanZero} (stationaryCov D ν g) Yst ∧
      ∀ (m : ℕ) (f : Fin m → FluidTest) (T : ℝ), 0 < T →
        ∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))]
          [BorelSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))],
          (∀ R, 0 < R → ∃ X, IsPathVersion μ T (fun j t => Y R (t, f j)) X) ∧
          (∃ X, IsPathVersion μ T (fun j t => Ytr (t, f j)) X) ∧
          ((∀ j, (f j).MeanZero) → ∃ X, IsPathVersion μ T (fun j t => Yst (t, f j)) X) :=
  Proofs.BulkField.bulk_fields_exist_proof hD hν hb hbc g

/-- Corollary 7.2, variance growth, for the constant gradient `g ≠ 0`. The variance of the temperature tested with
`φ` at time `t`, divided by `√t`, converges to `C_g |∫ φ|²` as `t → ∞`, with `0 < C_g < ∞`. If `∫ φ ≠ 0`, the
variance therefore grows like `√t`, and the probability of every bounded set tends to zero, so there is no
limit law as `t → ∞` (in the paper: no stationary thermal law). If `∫ φ = 0`, the limit is zero and the
theorem says nothing about growth. -/
theorem bulk_variance_growth {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : g ≠ 0)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℝ × FluidTest → Ω → ℝ)
    (hY : IsCenteredGaussianFamily μ {p | 0 ≤ p.1} (transientCov D ν g) Y)
    (φ : SchwartzMap Vec3 ℝ) :
    (0 < bulkVarianceConstant D ν g ∧
      Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g 1 1)) ∧
    Tendsto (fun t : ℝ => (∫ ω, Y (t, FluidTest.ofTemp φ) ω ^ 2 ∂μ) / Real.sqrt t) atTop
      (𝓝 (bulkVarianceConstant D ν g * (∫ x : Vec3, φ x) ^ 2)) ∧
    ((∫ x : Vec3, φ x) ≠ 0 → ∀ M : ℝ,
      Tendsto (fun t : ℝ => μ.real {ω | |Y (t, FluidTest.ofTemp φ) ω| ≤ M}) atTop (𝓝 0)) :=
  Proofs.BulkField.bulk_variance_growth_proof hD hν hg μ Y hY φ

/-- Corollary 7.2, the scaling limit, for the constant gradient `g ≠ 0`. Jointly on every finite list of Schwartz tests,
`A^{-1/4} Θ_{A t}(φ)` converges as `A → ∞` in continuous paths on `[0, T]` to
`-(∫ φ) ∫_0^t U_{t-r}(g p_{D r}) dr`, with the same stationary velocity `U` for all the tests. -/
theorem bulk_parabolic_limit {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : g ≠ 0)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {A : ι → ℝ} (hApos : ∀ i, 0 < A i) (hA : Tendsto A l atTop)
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (Y : ∀ i, ℝ × FluidTest → Ω i → ℝ)
    (hY : ∀ i, IsCenteredGaussianFamily (μ i) {p | 0 ≤ p.1} (transientCov D ν g) (Y i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ') (hU : IsStationaryVelocity ν μ' U)
    {m : ℕ} (φ : Fin m → SchwartzMap Vec3 ℝ) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))] [BorelSpace (C(Set.Icc (0 : ℝ) T, Fin m → ℝ))]
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T, ℝ))] [BorelSpace (C(Set.Icc (0 : ℝ) T, ℝ))]
    (X : ∀ i, Ω i → C(Set.Icc (0 : ℝ) T, Fin m → ℝ))
    (hX : ∀ i, IsPathVersion (μ i) T
      (fun j t ω => A i ^ (-((1 : ℝ) / 4)) * Y i (A i * t, FluidTest.ofTemp (φ j)) ω) (X i))
    (V : Ω' → C(Set.Icc (0 : ℝ) T, ℝ)) (hV : IsHeatResponse D g μ' U T V) :
    TendstoInDistribution X l
      (fun ω => (⟨fun t j => -(∫ x : Vec3, φ j x) * V ω t,
        continuous_pi fun _ => continuous_const.mul (V ω).continuous⟩ :
          C(Set.Icc (0 : ℝ) T, Fin m → ℝ))) μ μ' :=
  Proofs.BulkField.bulk_parabolic_limit_proof hD hν hg hApos hA μ Y hY μ' U hU φ hT X hX V hV

/-- The Bochner integral `∫_0^t U_{t-r}(g p_{D r}) dr` in Corollary 7.2 converges in `L²(Ω)` for every
stationary velocity field. -/
theorem bulk_response_integrable {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ} (hU : IsStationaryVelocity ν μ U) (t : ℝ) :
    IntegrableOn (fun r : ℝ => U (t - r) (fun x a => heatKernel3D (D * r) x * g a))
      (Set.Ioo (0 : ℝ) t) :=
  Proofs.BulkField.bulk_response_integrable_proof hD hν g hU t

/-- The velocity part of the Gaussian solution of (6.3)-(6.4) at rest is the stationary solenoidal velocity
with the covariance multiplier `P_k e^{-ν |k|² |t - s|}` that the limit fields use. -/
theorem rest_fluid_velocity_cov {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (w₁ w₂ : Fin 3 → SchwartzMap Vec3 ℝ) :
    restFluidCov D ν (restTemperature D b R) (t, ⟨w₁, 0⟩) (s, ⟨w₂, 0⟩) =
      solenoidalVelCrossCov ν (fun x a => w₁ a x) (fun x a => w₂ a x) t s :=
  Proofs.BulkField.rest_fluid_velocity_cov_proof hD hν hb hbc hR ht hs w₁ w₂

/-- The integrals in the covariance of the Gaussian solution converge: over the wave vector, for the noise at almost every
time, and over time. -/
theorem rest_fluid_cov_integrable {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {p q : ℝ × FluidTest}
    (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    Integrable (restInitialIntegrand D ν (restTemperature D b R) p q) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) (min p.1 q.1))),
      Integrable (restNoiseIntegrand D ν (restTemperature D b R) p q s)) ∧
    IntegrableOn (restNoiseDensity D ν (restTemperature D b R) p q)
      (Set.Ioo (0 : ℝ) (min p.1 q.1)) :=
  Proofs.BulkField.rest_fluid_cov_integrable_proof hD hν hb hbc hR hp hq

/-- The stationary velocity and its heat response in Corollary 7.2 exist. -/
theorem bulk_response_exists {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : g ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ), IsStationaryVelocity ν μ U ∧
      ∀ (T : ℝ), 0 < T → ∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T, ℝ))]
        [BorelSpace (C(Set.Icc (0 : ℝ) T, ℝ))], ∃ V, IsHeatResponse D g μ U T V :=
  Proofs.BulkField.bulk_response_exists_proof hD hν hg

end HardSphereFluctuations
