-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.FluctuatingFluid
public import HardSphereFluctuations.Lemma62.AdjointEnergyAssembly_Part2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import HardSphereFluctuations.Proofs.Fluctuation.Main
import HardSphereFluctuations.Proofs.LionsTheorem

@[expose] public section

/-!
# Theorem 6.1 for the Gaussian kinetic field itself

The background is the solution of Theorem 4.1 for a strong solution `(u, θ, p)` of the fluid system (4.2) with the
coefficients of the hard-sphere gas. The statements quantify over all probability spaces, all Gaussian fields with the
covariances of the paper, and all their paths in `C([0, T], 𝓗₋₁₀)`.
-/

namespace HardSphereFluctuations

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Filter Topology
open HardSphereFluctuations.Lemma62.Assembly

section

variable {T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}

/-- Theorem 6.1, the convergence. The projected momentum and temperature fields
`U^κ_t(w) + Θ^κ_t(φ) = Z^κ_t(H(ℙ w, φ))` converge in law in `C([0, T], 𝓗₋₁₀)` as `κ ↓ 0`, along any countably generated
filter. The limit is the centered Gaussian solution of (6.3)-(6.4). -/
theorem fluctuation_convergence (hT : 0 < T)
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {κ : ι → ℝ} (hκpos : ∀ i, 0 < κ i) (hκ : Tendsto κ l (𝓝 0))
    {F : ι → ℝ → Vec3 → Vec3 → ℝ} (hF : ∀ i, IsFluidBackground (κ i) T u θ (F i))
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (Z : ∀ i, ℝ × (Vec3 → Vec3 → ℝ) → Ω i → ℝ) (hZ : ∀ i, IsKineticField (κ i) T (F i) (μ i) (Z i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ'] (Y : ℝ × FluidTest → Ω' → ℝ)
    (hY : IsFluctuatingFluid hardSphereViscosity hardSphereDiffusivity T u θ μ' Y)
    (X : ∀ i, Ω i → C(Icc (0 : ℝ) T, HermiteNeg10)) (hX : ∀ i, IsFieldPath (μ i) T (hydroField (Z i)) (X i))
    (X' : Ω' → C(Icc (0 : ℝ) T, HermiteNeg10)) (hX' : IsFieldPath μ' T Y X') :
    TendstoInDistribution X l X' μ μ' :=
  Proofs.Fluctuation.fluctuation_convergence_proof hT hfluid Proofs.LionsTheorem.lions_triple_input hκpos hκ hF μ Z hZ μ' Y hY X hX X' hX'

/-- Theorem 6.1, the joint convergence on any finite list of Schwartz tests, for all continuous versions of the
tested fields. -/
theorem fluctuation_convergence_tests (hT : 0 < T)
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p)
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {κ : ι → ℝ} (hκpos : ∀ i, 0 < κ i) (hκ : Tendsto κ l (𝓝 0))
    {F : ι → ℝ → Vec3 → Vec3 → ℝ} (hF : ∀ i, IsFluidBackground (κ i) T u θ (F i))
    {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (Z : ∀ i, ℝ × (Vec3 → Vec3 → ℝ) → Ω i → ℝ) (hZ : ∀ i, IsKineticField (κ i) T (F i) (μ i) (Z i))
    {Ω' : Type} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ'] (Y : ℝ × FluidTest → Ω' → ℝ)
    (hY : IsFluctuatingFluid hardSphereViscosity hardSphereDiffusivity T u θ μ' Y) {m : ℕ} (f : Fin m → FluidTest)
    (V : ∀ i, Ω i → C(Icc (0 : ℝ) T, Fin m → ℝ))
    (hV : ∀ i, IsPathVersion (μ i) T (fun j t => hydroField (Z i) (t, f j)) (V i))
    (V' : Ω' → C(Icc (0 : ℝ) T, Fin m → ℝ)) (hV' : IsPathVersion μ' T (fun j t => Y (t, f j)) V') :
    TendstoInDistribution V l V' μ μ' :=
  Proofs.Fluctuation.fluctuation_convergence_tests_proof hT hfluid Proofs.LionsTheorem.lions_triple_input hκpos hκ hF μ Z hZ μ' Y hY f V hV V' hV'

/-- Theorem 6.1, the optimal coupling error (6.5). There are `0 < c ≤ C` such that for all small `κ`
`c κ (log (1/κ))^{1/2} ≤ inf (E sup_{t ≤ T} ‖Y^κ_t - Y_t‖²₋₁₀)^{1/2} ≤ C κ (log (1/κ))^{1/2}`,
where the infimum runs over all couplings of the two path laws, jointly Gaussian or not. -/
theorem fluctuation_coupling_rate (hT : 0 < T)
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ κ₀ c C : ℝ, 0 < κ₀ ∧ 0 < c ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ F : ℝ → Vec3 → Vec3 → ℝ,
      IsFluidBackground κ T u θ F →
      ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (μ' : Measure Ω')
        [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ)
        (Y : ℝ × FluidTest → Ω' → ℝ) (X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10))
        (X' : Ω' → C(Icc (0 : ℝ) T, HermiteNeg10)),
        IsKineticField κ T F μ Z → IsFluctuatingFluid hardSphereViscosity hardSphereDiffusivity T u θ μ' Y →
        IsFieldPath μ T (hydroField Z) X → IsFieldPath μ' T Y X' →
        ENNReal.ofReal (c * κ * Real.sqrt (Real.log (1 / κ))) ≤ couplingError (μ.map X) (μ'.map X') ∧
          couplingError (μ.map X) (μ'.map X') ≤ ENNReal.ofReal (C * κ * Real.sqrt (Real.log (1 / κ))) :=
  Proofs.Fluctuation.fluctuation_coupling_rate_proof hT hfluid Proofs.LionsTheorem.lions_triple_input

/-- The fields in Theorem 6.1 exist, with paths in `C([0, T], 𝓗₋₁₀)`: the Gaussian solution of (6.3)-(6.4), and for all
small `κ` the background of Theorem 4.1 and its Gaussian kinetic field. -/
theorem fluctuation_fields_exist (hT : 0 < T)
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℝ × FluidTest → Ω → ℝ) (X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10)),
      IsFluctuatingFluid hardSphereViscosity hardSphereDiffusivity T u θ μ Y ∧ IsFieldPath μ T Y X) ∧
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → (∃ F, IsFluidBackground κ T u θ F) ∧
      ∀ F, IsFluidBackground κ T u θ F →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ) (X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10)),
          IsKineticField κ T F μ Z ∧ IsFieldPath μ T (hydroField Z) X :=
  Proofs.Fluctuation.fluctuation_fields_exist_proof hT hfluid Proofs.LionsTheorem.lions_triple_input

end

/-! ### The definitions of the fluid field are the intended ones -/

section

variable {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}

/-- The backward equations (6.12)-(6.13) with the terminal value `(ℙ w, φ)` have a solution on `[0, t]` that is bounded in all
spatial Sobolev norms, namely `backwardFluid`. Its velocity `w` and its temperature `φ` are unique on `[0, t]`. Nothing is said
about the pressure. -/
theorem backward_fluid_wellposed (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p) {t : ℝ}
    (ht : t ∈ Icc 0 T) (f : FluidTest) :
    IsBackwardFluid ν D u θ t (lerayField f.w) f.φ (backwardFluid ν D u θ t f) ∧
      ∀ z, IsBackwardFluid ν D u θ t (lerayField f.w) f.φ z → ∀ s ∈ Icc 0 t,
        z.w s = (backwardFluid ν D u θ t f).w s ∧ z.φ s = (backwardFluid ν D u θ t f).φ s :=
  ⟨Proofs.Fluctuation.backwardFluid_spec hν hD hfluid ht f, fun _ hz s hs =>
    have h := Proofs.Fluctuation.backward_unique hν hD hfluid ht hz
      (Proofs.Fluctuation.backwardFluid_spec hν hD hfluid ht f) s hs
    ⟨h.1, h.2.1⟩⟩

/-- The integrals in the covariance of the Gaussian solution converge. -/
theorem fluid_cov_integrable (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T) (hq' : q'.1 ∈ Icc 0 T) :
    Integrable (fun x : Vec3 => dot3 ((backwardFluid ν D u θ q.1 q.2).w 0 x) ((backwardFluid ν D u θ q'.1 q'.2).w 0 x) +
      1 / thermalHeatCapacity * ((backwardFluid ν D u θ q.1 q.2).φ 0 x * (backwardFluid ν D u θ q'.1 q'.2).φ 0 x)) ∧
    Integrable (fun y : ℝ × Vec3 =>
        fluxNoiseIntegrand ν D (backwardFluid ν D u θ q.1 q.2) (backwardFluid ν D u θ q'.1 q'.2) y.1 y.2)
      ((volume.restrict (Ioo (0 : ℝ) (min q.1 q'.1))).prod volume) :=
  Proofs.Fluctuation.fluidCov_integrable_proof hν hD hfluid hq hq'

/-- The covariance in the form of (6.18): the noise contributes `2 ∫∫ (ν ∇w : ∇w' + (D/c) ∇φ · ∇φ') dx ds`. -/
theorem fluid_cov_simple (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T) (hq' : q'.1 ∈ Icc 0 T) :
    fluidCov ν D u θ q q' =
      fluidInitialCov (backwardFluid ν D u θ q.1 q.2) (backwardFluid ν D u θ q'.1 q'.2) +
        2 * ∫ s in Ioo (0 : ℝ) (min q.1 q'.1), ∫ x : Vec3,
          (ν * ∑ i : Fin 3, dot3 (gradScalar3D (fun y => (backwardFluid ν D u θ q.1 q.2).w s y i) x)
              (gradScalar3D (fun y => (backwardFluid ν D u θ q'.1 q'.2).w s y i) x) +
            D / thermalHeatCapacity * dot3 (gradScalar3D ((backwardFluid ν D u θ q.1 q.2).φ s) x)
              (gradScalar3D ((backwardFluid ν D u θ q'.1 q'.2).φ s) x)) :=
  Proofs.Fluctuation.fluidCov_simple_proof hν hD hfluid hq hq'

/-- For a gas at rest the Gaussian solution is the one of Section 7. -/
theorem fluid_cov_rest (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T (fun _ _ => 0) θ p)
    {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T) (hq' : q'.1 ∈ Icc 0 T) :
    fluidCov ν D (fun _ _ => 0) θ q q' = restFluidCov D ν θ q q' :=
  Proofs.Fluctuation.fluidCov_rest_proof hν hD hfluid hq hq'

/-- The Hermite functions are orthonormal in `L²(ℝ³)`, and the norm of `𝓗₋₁₀` is (6.2). -/
theorem hermite_space_norm :
    (∀ j k : Fin 3 → ℕ, ∫ x : Vec3, hermiteFn3 j x * hermiteFn3 k x = if j = k then 1 else 0) ∧
      ∀ y : HermiteNeg10, ‖y‖ ^ 2 =
        ∑' j : Fin 3 → ℕ, hermiteWeight10 j * ∑ c : Fin 4, hermiteCoord y (j, c) ^ 2 :=
  ⟨Proofs.Fluctuation.hermiteFn3_orthonormal, Proofs.Fluctuation.hermiteNeg10_norm_sq⟩

end

end HardSphereFluctuations
