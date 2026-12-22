-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace HardSphereFluctuations

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 5: an abstract record for the limits of Proposition 5.1 -/

/-- An abstract form of Section 5. The record holds data and laws. No law ties the data to the gas. The laws stand for steps
in the proof of Proposition 5.1: the limit `d ↓ 0` at fixed `R`, the bootstrap for the spatial cutoff, the series for the
covariances with a summable bound, the bound of the increments, and the passage to the limit `R → ∞` in `D([0, T])`.
`FixedRDiluteLimit` and `VolumeLimitInD` are arbitrary propositions that stand for the two limits. `vol_prop` in
`Paper/Statements.lean` deduces the abstract form of the proposition. The theorem for the hard-sphere gas itself is
`volume_limit` in `Paper/VolumeTheorem.lean`. -/
structure VolumeSystem where
  T : ℝ
  hT : 0 < T
  κ : ℝ
  hκ : 0 < κ
  b₀ : ℝ
  b₁ : ℝ
  hb₀ : 0 < b₀
  hb₀₁ : b₀ < b₁
  C_κ : ℝ
  hCκ : 0 ≤ C_κ
  R₀ : ℝ
  hR₀ : 0 < R₀
  cloudMass : ℝ → ℝ
  hCloudMassPos : ∀ R : ℝ, R₀ ≤ R → 0 < cloudMass R
  N_sub : ℕ
  cutoffDiff : ℝ → ℕ → ℝ
  cutoffResidual : ℝ → ℝ
  hCutoffResidualNonneg : ∀ R : ℝ, 0 ≤ cutoffResidual R
  cutoffResidualVanishes : Tendsto cutoffResidual atTop (nhds 0)
  cutoffDiffZero : ∀ R : ℝ, R₀ ≤ R → cutoffDiff R 0 = 0
  cutoffDiffNonneg : ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, 0 ≤ cutoffDiff R k
  cutoffBootstrapStep :
    ∀ R : ℝ, R₀ ≤ R → ∀ k : ℕ, k < N_sub →
      cutoffDiff R (k + 1) ≤ cutoffDiff R k + cutoffResidual R + (1 / 2 : ℝ) * cutoffDiff R (k + 1)
  InvariantTest : Type
  IsHydroTest : InvariantTest → Prop
  initCovTerm : ℝ → InvariantTest → ℝ → InvariantTest → ℝ
  unscaledBracket : ℝ → ℝ → InvariantTest → ℝ → InvariantTest → ℝ
  finiteCloudCov : ℝ → ℝ → InvariantTest → ℝ → InvariantTest → ℝ
  mildCovTermR : ℝ → ℝ → InvariantTest → ℝ → InvariantTest → ℕ → ℝ
  mildCovTermLim : ℝ → InvariantTest → ℝ → InvariantTest → ℕ → ℝ
  wholeSpaceCov : ℝ → InvariantTest → ℝ → InvariantTest → ℝ
  FixedRDiluteLimit : ℝ → List InvariantTest → Prop
  VolumeLimitInD : List InvariantTest → Prop
  fixedRLimitFromRescaling :
    ∀ R : ℝ, R₀ ≤ R →
      (∀ d : ℝ, 0 < d →
        let mR := cloudMass R
        let l := Real.sqrt (κ / mR)
        let η := (κ * d ^ 2)⁻¹
        let ε := l * d
        let μ := (ε ^ 2)⁻¹
        μ = η * mR ∧ mR * l ^ 3 * (l / κ) * (κ * l)⁻¹ ^ 2 = (κ ^ 2)⁻¹) →
      ∀ L : List InvariantTest, FixedRDiluteLimit R L
  finiteCloudCovEqSeries :
    ∀ R t s : ℝ, R₀ ≤ R → 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T → ∀ h k : InvariantTest,
      finiteCloudCov R t h s k = ∑' n : ℕ, mildCovTermR R t h s k n
  wholeSpaceCovEqSeries :
    ∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T → ∀ h k : InvariantTest,
      wholeSpaceCov t h s k = ∑' n : ℕ, mildCovTermLim t h s k n ∧
      wholeSpaceCov t h s k =
        initCovTerm t h s k +
        ∫ r in Set.Icc (0 : ℝ) (min t s),
          (1 / (2 * κ ^ 2)) * unscaledBracket r t h s k
  mildCovDominated :
    ∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T → ∀ h k : InvariantTest,
      ∃ C_hk : ℝ, 0 ≤ C_hk ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ n : ℕ,
          |mildCovTermR R t h s k n| ≤
            C_hk * ((C_κ * T) ^ n / (n.factorial : ℝ) *
              (1 + Real.sqrt ((n : ℝ) / (b₁ - b₀))) ^ n)
  mildCovTermwiseLimit :
    Tendsto (fun R => cutoffDiff R N_sub) atTop (nhds 0) →
    ∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T → ∀ h k : InvariantTest, ∀ n : ℕ,
      Tendsto (fun R => mildCovTermR R t h s k n) atTop (nhds (mildCovTermLim t h s k n))
  testH1Norm : InvariantTest → ℝ
  hTestH1Nonneg : ∀ h : InvariantTest, 0 ≤ testH1Norm h
  hCovIncNonneg : ∀ R t s : ℝ, R₀ ≤ R → 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T → ∀ h : InvariantTest,
    0 ≤ finiteCloudCov R t h t h + finiteCloudCov R s h s h - 2 * finiteCloudCov R t h s h
  invariantIncrementBound :
    ∃ C_inc : ℝ, 0 ≤ C_inc ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T → ∀ h : InvariantTest,
        finiteCloudCov R t h t h + finiteCloudCov R s h s h - 2 * finiteCloudCov R t h s h ≤
          (C_inc * testH1Norm h * |t - s|) ^ 2
  volumeLimitFromCovAndTightness :
    (∀ R : ℝ, R₀ ≤ R → ∀ L : List InvariantTest, FixedRDiluteLimit R L) →
    (∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T → ∀ h k : InvariantTest,
      Tendsto (fun R => finiteCloudCov R t h s k) atTop (nhds (wholeSpaceCov t h s k))) →
    (∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T →
      ∀ h : InvariantTest,
        3 * (finiteCloudCov R t h t h + finiteCloudCov R s h s h - 2 * finiteCloudCov R t h s h) ^ 2 ≤
          C₄ * (testH1Norm h) ^ 4 * |t - s| ^ 4) →
    ∀ L : List InvariantTest, VolumeLimitInD L

/-! ### Section 6: couplings of paths, and an abstract record for Lemma 6.2 and Theorem 6.1 -/

/-- Two random paths `X_kin`, `X_fl` on one probability space, with a square integrable random variable `E_sup` that bounds
the distance `‖X_kin(t) - X_fl(t)‖_{-10}` for all `t` in `[0, T]`. The expected largest increments of the temperature
coordinate of the ground mode `j = 0` over intervals of length `ℓ` are the given functions `fluidMax ℓ` and `kinMax κ ℓ`.
The paths need not be Gaussian, and their laws are not fixed. The weighted sum in the distance converges, and the largest
increments are integrable. That the paths are measurable or lie in `H_{-10}` is not part of it, see `IsPathCoupling`. -/
structure IsIncrementCoupling (T κ : ℝ) (fluidMax : ℝ → ℝ) (kinMax : ℝ → ℝ → ℝ)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  eSupNonneg : ∀ ω : Ω, 0 ≤ E_sup ω
  eSupSqIntegrable : Integrable (fun ω => (E_sup ω) ^ 2) μ
  eSupIntegrable : Integrable E_sup μ
  diffSummable : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → t ≤ T →
    Summable (fun j : Fin 3 → ℕ =>
      hermiteWeight10 j * ∑ c : Fin 4, (X_kin ω t j c - X_fl ω t j c) ^ 2)
  eSupBoundsFinset : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ F : Finset (Fin 3 → ℕ),
    Real.sqrt (∑ j ∈ F, hermiteWeight10 j * ∑ c : Fin 4, (X_kin ω t j c - X_fl ω t j c) ^ 2) ≤
      E_sup ω
  eSupBoundsNorm : ∀ ω : Ω, ∀ t : ℝ, 0 ≤ t → t ≤ T →
    Real.sqrt (hermiteNormNeg10Sq (fun j c => X_kin ω t j c - X_fl ω t j c)) ≤ E_sup ω
  flIncIntegrable : ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ T →
    Integrable (fun ω => maxAbsInc T ℓ (fun t => X_fl ω t 0 tempCoord)) μ
  kinIncIntegrable : ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ T →
    Integrable (fun ω => maxAbsInc T ℓ (fun t => X_kin ω t 0 tempCoord)) μ
  flMarginalMatch : ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ T →
    (∫ ω, maxAbsInc T ℓ (fun t => X_fl ω t 0 tempCoord) ∂μ) = fluidMax ℓ
  kinMarginalMatch : ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ T →
    (∫ ω, maxAbsInc T ℓ (fun t => X_kin ω t 0 tempCoord) ∂μ) = kinMax κ ℓ

/-- A coupling of two path laws: `X_kin` has the law `kinPathLaw κ` and `X_fl` the law `flPathLaw`. All paths lie in
`C([0, T], H_{-10})` (`ContinuousOnH10`), and `E_sup` bounds `sup_{t ≤ T} ‖X_kin(t) - X_fl(t)‖_{-10}`. The coupling need not
be Gaussian. The conditions of `IsIncrementCoupling` hold too. -/
structure IsPathCoupling (T κ : ℝ) (flPathLaw : Measure HermitePath4)
    (kinPathLaw : ℝ → Measure HermitePath4) (fluidMax : ℝ → ℝ) (kinMax : ℝ → ℝ → ℝ)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ) : Prop
    extends IsIncrementCoupling T κ fluidMax kinMax Ω μ X_kin X_fl E_sup where
  kinMeas : Measurable X_kin
  flMeas : Measurable X_fl
  kinLawEq : Measure.map X_kin μ = kinPathLaw κ
  flLawEq : Measure.map X_fl μ = flPathLaw
  kinContH10 : ∀ ω : Ω, ContinuousOnH10 T (X_kin ω)
  flContH10 : ∀ ω : Ω, ContinuousOnH10 T (X_fl ω)
  eSupBoundsSup : ∀ ω : Ω,
    sSup ((fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) '' Set.Icc 0 T) ≤ E_sup ω

/-- An abstract form of Section 6. The record holds data and laws. No law ties the data to the kinetic field or to the
fluid. The laws stand for:
1. the differential inequalities behind the estimate (6.8) for smooth data, and the passage to all data
   (`energyDiffSystem`, `completionFromSmoothData`);
2. the bounds (6.9) of the bracket and of the field variance (`bracketBound`, `fieldVarFromMildCov`);
3. the passage from these estimates to the convergence in Theorem 6.1 (`convergenceFromEnergyAndTightness`);
4. for every `0 < κ ≤ κ₁` one pair of paths `(isoKin κ, isoFl κ)` with the two path laws, with Gaussian bounds for the
   differences of the coefficients if also `κ ≤ 1/2`, and a decomposition of the increments of the ground temperature mode over
   short times.

`flu_energy`, `flu_main_convergence` and `flu_main_coupling_rate` in `Paper/Statements.lean` deduce the abstract forms of
Lemma 6.2 and Theorem 6.1. The direct theorems are `two_weight_energy` in `Paper/EnergyComplete.lean`, and
`fluctuation_convergence` and `fluctuation_coupling_rate` in `Paper/FluctuationTheorem.lean`. -/
structure FluidSystem where
  T : ℝ
  hT : 0 < T
  ν : ℝ
  D : ℝ
  hν : 0 < ν
  hD : 0 < D
  b_coer : ℝ
  C_coer : ℝ
  C_p1 : ℝ
  C_p2 : ℝ
  C_p3 : ℝ
  hb_coer : 0 < b_coer
  hC_coer : 0 ≤ C_coer
  hC_p1 : 0 ≤ C_p1
  hC_p2 : 0 ≤ C_p2
  hC_p3 : 0 ≤ C_p3
  κ₁ : ℝ
  hκ₁ : 0 < κ₁
  AdjointData : Type
  adjTime : AdjointData → ℝ
  hAdjTimePos : ∀ d : AdjointData, 0 < adjTime d
  hAdjTimeLe : ∀ d : AdjointData, adjTime d ≤ T
  BracketTest : Type
  EnergyTest : Type
  SchwartzTestList : Type
  eHM1 : ℝ → AdjointData → ℝ → ℝ
  eQHvarpi : ℝ → AdjointData → ℝ → ℝ
  dVM1 : ℝ → AdjointData → ℝ → ℝ
  dVvarpi : ℝ → AdjointData → ℝ → ℝ
  srcPR : AdjointData → ℝ → ℝ
  srcQR_VM : AdjointData → ℝ → ℝ
  srcQR_Vvarpi : AdjointData → ℝ → ℝ
  termHM1Sq : AdjointData → ℝ
  termQHvarpiSq : AdjointData → ℝ
  intSourcePR : AdjointData → ℝ
  intSourceQR : AdjointData → ℝ
  HasUniqueEnergySol : ℝ → ℝ → AdjointData → Prop
  adjSub : AdjointData → AdjointData → AdjointData
  adjSub_self_zero : ∀ d : AdjointData,
    adjTime (adjSub d d) = adjTime d ∧
    termHM1Sq (adjSub d d) = 0 ∧ termQHvarpiSq (adjSub d d) = 0 ∧
    intSourcePR (adjSub d d) = 0 ∧ intSourceQR (adjSub d d) = 0
  hAdjointNonempty : Nonempty AdjointData
  IsSmoothData : AdjointData → Prop
  isSmoothData_dense :
    ∀ d : AdjointData, ∀ ε : ℝ, 0 < ε →
      ∃ d' : AdjointData, IsSmoothData d' ∧ adjTime d' = adjTime d ∧
        termHM1Sq (adjSub d' d) < ε ∧
        termQHvarpiSq (adjSub d' d) < ε ∧
        intSourcePR (adjSub d' d) < ε ∧
        intSourceQR (adjSub d' d) < ε
  energyDiffSystem :
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ d : AdjointData, IsSmoothData d →
      eHM1 κ d 0 = termHM1Sq d ∧
      eQHvarpi κ d 0 = termQHvarpiSq d ∧
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ adjTime d →
        0 ≤ eHM1 κ d τ ∧ 0 ≤ eQHvarpi κ d τ ∧ 0 ≤ dVM1 κ d τ ∧ 0 ≤ dVvarpi κ d τ ∧
        0 ≤ srcPR d τ ∧ 0 ≤ srcQR_VM d τ ∧ 0 ≤ srcQR_Vvarpi d τ) ∧
      IntegrableOn (dVM1 κ d) (Set.Icc 0 (adjTime d)) ∧
      IntegrableOn (dVvarpi κ d) (Set.Icc 0 (adjTime d)) ∧
      IntegrableOn (srcPR d) (Set.Icc 0 (adjTime d)) ∧
      IntegrableOn (fun τ => srcQR_VM d τ + srcQR_Vvarpi d τ) (Set.Icc 0 (adjTime d)) ∧
      (∫ τ in Set.Icc 0 (adjTime d), srcPR d τ) = intSourcePR d ∧
      (∫ τ in Set.Icc 0 (adjTime d), (srcQR_VM d τ + srcQR_Vvarpi d τ)) = intSourceQR d ∧
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ adjTime d →
        ∃ d1 d2 : ℝ,
          HasDerivAt (eHM1 κ d) d1 τ ∧
          HasDerivAt (eQHvarpi κ d) d2 τ ∧
          d1 + (2 * b_coer / κ ^ 2) * dVM1 κ d τ ≤
            (C_p1 / κ) * (dVM1 κ d τ + Real.sqrt (dVM1 κ d τ * eHM1 κ d τ)) +
            eHM1 κ d τ + srcPR d τ +
            (b_coer / (2 * κ ^ 2)) * dVM1 κ d τ + (2 * κ ^ 2 / b_coer) * srcQR_VM d τ ∧
          d2 + (1 / κ ^ 2) * dVvarpi κ d τ ≤
            (2 * C_coer / κ ^ 2) * dVM1 κ d τ +
            (C_p2 / κ) * Real.sqrt (dVvarpi κ d τ * eHM1 κ d τ) +
            (C_p3 / κ) * dVvarpi κ d τ +
            (1 / (4 * κ ^ 2)) * dVvarpi κ d τ + 4 * κ ^ 2 * srcQR_Vvarpi d τ)
  completionFromSmoothData :
    ∀ δ C_E κ : ℝ, 0 < δ → 0 < C_E → 0 < κ → κ ≤ κ₁ →
      (∀ d : AdjointData, ∀ ε : ℝ, 0 < ε →
        ∃ d' : AdjointData, IsSmoothData d' ∧ adjTime d' = adjTime d ∧
          termHM1Sq (adjSub d' d) < ε ∧
          termQHvarpiSq (adjSub d' d) < ε ∧
          intSourcePR (adjSub d' d) < ε ∧
          intSourceQR (adjSub d' d) < ε) →
      (∀ d : AdjointData, IsSmoothData d →
        (∀ τ : ℝ, 0 ≤ τ → τ ≤ adjTime d →
          eHM1 κ d τ + δ * eQHvarpi κ d τ ≤
            C_E * ((termHM1Sq d + δ * termQHvarpiSq d) + intSourcePR d + κ ^ 2 * intSourceQR d)) ∧
        (κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 (adjTime d), (dVM1 κ d τ + δ * dVvarpi κ d τ) ≤
          C_E * ((termHM1Sq d + δ * termQHvarpiSq d) + intSourcePR d + κ ^ 2 * intSourceQR d)) →
      ∀ d : AdjointData,
        HasUniqueEnergySol δ κ d ∧
        (∀ τ : ℝ, 0 ≤ τ → τ ≤ adjTime d →
          0 ≤ eHM1 κ d τ ∧ 0 ≤ eQHvarpi κ d τ ∧ 0 ≤ dVM1 κ d τ ∧ 0 ≤ dVvarpi κ d τ) ∧
        IntegrableOn (dVM1 κ d) (Set.Icc 0 (adjTime d)) ∧
        IntegrableOn (dVvarpi κ d) (Set.Icc 0 (adjTime d)) ∧
        0 ≤ termHM1Sq d ∧ 0 ≤ termQHvarpiSq d ∧
        (∀ τ : ℝ, 0 ≤ τ → τ ≤ adjTime d →
          eHM1 κ d τ + δ * eQHvarpi κ d τ ≤
            C_E * ((termHM1Sq d + δ * termQHvarpiSq d) + intSourcePR d + κ ^ 2 * intSourceQR d)) ∧
        (κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 (adjTime d), (dVM1 κ d τ + δ * dVvarpi κ d τ) ≤
          C_E * ((termHM1Sq d + δ * termQHvarpiSq d) + intSourcePR d + κ ^ 2 * intSourceQR d)
  bracketVal : ℝ → ℝ → BracketTest → ℝ
  qVvarpiSq : BracketTest → ℝ
  bracketBound :
    ∃ C_br : ℝ, 0 < C_br ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ s : ℝ, 0 ≤ s → s ≤ T → ∀ h : BracketTest,
        bracketVal κ s h ≤ C_br * (κ ^ 2)⁻¹ * qVvarpiSq h
  fieldVarAt : ℝ → ℝ → EnergyTest → ℝ
  fieldVarSup : ℝ → EnergyTest → ℝ
  fieldVarSup_le_of_bound :
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ f : EnergyTest, ∀ B : ℝ,
      (∀ t : ℝ, 0 ≤ t → t ≤ T → fieldVarAt κ t f ≤ B) →
      fieldVarSup κ f ≤ B
  testHM1Sq : EnergyTest → ℝ
  testQHvarpiSq : EnergyTest → ℝ
  homAdjoint : ℝ → EnergyTest → AdjointData
  homAdjointData :
    ∀ t : ℝ, 0 < t → t ≤ T → ∀ f : EnergyTest,
      adjTime (homAdjoint t f) = t ∧
      termHM1Sq (homAdjoint t f) = testHM1Sq f ∧
      termQHvarpiSq (homAdjoint t f) = testQHvarpiSq f ∧
      intSourcePR (homAdjoint t f) = 0 ∧
      intSourceQR (homAdjoint t f) = 0
  fieldVarFromMildCov :
    ∃ C_cov : ℝ, 0 < C_cov ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ f : EnergyTest,
        fieldVarAt κ 0 f ≤ C_cov * (testHM1Sq f + testQHvarpiSq f) ∧
        ∀ t : ℝ, 0 < t → t ≤ T →
          let d := homAdjoint t f
          fieldVarAt κ t f ≤
            C_cov * (eHM1 κ d t + eQHvarpi κ d t +
              (κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 t, dVvarpi κ d τ)
  limitInitVelIntensity : ℝ
  limitInitTempIntensity : ℝ
  limitStressNoiseCov : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  limitHeatFluxNoiseCov : Fin 3 → Fin 3 → ℝ
  ConvergesInCH10ToNSF : Prop
  JointSchwartzConvergence : SchwartzTestList → Prop
  InitialAndFluxNoisesIndependent : Prop
  convergenceFromEnergyAndTightness :
    (∃ δ C_T C_br κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < C_br ∧ 0 < κ_e ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_e →
        (∀ d : AdjointData,
          HasUniqueEnergySol δ κ d ∧
          (∀ τ : ℝ, 0 ≤ τ → τ ≤ adjTime d →
            eHM1 κ d τ + δ * eQHvarpi κ d τ ≤
              C_T * ((termHM1Sq d + δ * termQHvarpiSq d) + intSourcePR d + κ ^ 2 * intSourceQR d)) ∧
          (κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 (adjTime d), (dVM1 κ d τ + δ * dVvarpi κ d τ) ≤
            C_T * ((termHM1Sq d + δ * termQHvarpiSq d) + intSourcePR d + κ ^ 2 * intSourceQR d)) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ T → ∀ h : BracketTest,
          bracketVal κ s h ≤ C_br * (κ ^ 2)⁻¹ * qVvarpiSq h) ∧
        (∀ f : EnergyTest, fieldVarSup κ f ≤ C_T * (testHM1Sq f + δ * testQHvarpiSq f))) →
    (1 / thermalHeatCapacity = 2 / 5 ∧ 2 * D / thermalHeatCapacity = 4 * D / 5) →
    (∀ κ ℓ : ℝ, 0 < κ → 0 ≤ ℓ → ℓ ≤ κ ^ 2 → ℓ / κ ≤ Real.sqrt ℓ) →
    (∀ κ ℓ : ℝ, 0 < κ → κ ^ 2 ≤ ℓ → ℓ ≤ T → ℓ + Real.sqrt ℓ + κ ≤ (2 + Real.sqrt T) * Real.sqrt ℓ) →
    ConvergesInCH10ToNSF ∧
      (∀ L : SchwartzTestList, JointSchwartzConvergence L) ∧
      InitialAndFluxNoisesIndependent ∧
      limitInitVelIntensity = 1 ∧
      limitInitTempIntensity = 1 / thermalHeatCapacity ∧
      (∀ i j k l : Fin 3, limitStressNoiseCov i j k l = 2 * ν * isotropicRank4 i j k l) ∧
      (∀ i j : Fin 3, limitHeatFluxNoiseCov i j = (2 * D / thermalHeatCapacity) * kroneckerDelta i j)
  σ_bm : ℝ
  C_rem : ℝ
  C_kin : ℝ
  C_chain : ℝ
  hσ_bm : 0 < σ_bm
  hC_rem : 0 < C_rem
  hC_kin : 0 < C_kin
  hC_chain : 0 < C_chain
  /-- The two path laws. They stand for the laws of the fluid path `Y` and of the kinetic path `Y^κ`. -/
  flPathLaw : Measure HermitePath4
  kinPathLaw : ℝ → Measure HermitePath4
  /-- For `0 < κ ≤ κ₁` a probability space with two paths `isoKin κ`, `isoFl κ` in `C([0, T], H_{-10})` that have the two path
  laws. For `κ ≤ min κ₁ (1/2)` the differences of their coefficients are centered Gaussian with the bounds `hIsoDiffMargin` and
  `hIsoDiffInc`. The increments of the ground temperature mode over times `ℓ ≤ κ²` with `4 ℓ ≤ T` split as in
  `hIsoShortTimeBlocks`. -/
  isoΩ : ℝ → Type
  isoMeas : ∀ κ : ℝ, MeasurableSpace (isoΩ κ)
  isoLaw : ∀ κ : ℝ, @Measure (isoΩ κ) (isoMeas κ)
  hIsoProb : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @IsProbabilityMeasure (isoΩ κ) (isoMeas κ) (isoLaw κ)
  isoKin : ∀ κ : ℝ, isoΩ κ → HermitePath4
  isoFl : ∀ κ : ℝ, isoΩ κ → HermitePath4
  hIsoKinMeas : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @Measurable (isoΩ κ) HermitePath4 (isoMeas κ) _ (isoKin κ)
  hIsoFlMeas : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @Measurable (isoΩ κ) HermitePath4 (isoMeas κ) _ (isoFl κ)
  hIsoKinLaw : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → Measure.map (isoKin κ) (isoLaw κ) = kinPathLaw κ
  hIsoFlLaw : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → Measure.map (isoFl κ) (isoLaw κ) = flPathLaw
  hIsoKinCont : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ ω : isoΩ κ, ContinuousOnH10 T (isoKin κ ω)
  hIsoFlCont : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ ω : isoΩ κ, ContinuousOnH10 T (isoFl κ ω)
  hIsoFlIncInt : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ T →
    let _ : MeasurableSpace (isoΩ κ) := isoMeas κ
    Integrable (fun ω => maxAbsInc T ℓ (fun t => isoFl κ ω t 0 tempCoord)) (isoLaw κ)
  hIsoKinIncInt : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ T →
    let _ : MeasurableSpace (isoΩ κ) := isoMeas κ
    Integrable (fun ω => maxAbsInc T ℓ (fun t => isoKin κ ω t 0 tempCoord)) (isoLaw κ)
  hIsoDiffMargin : ∀ κ : ℝ, 0 < κ → κ ≤ min κ₁ (2 : ℝ)⁻¹ →
    ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc 0 T,
      let _ : MeasurableSpace (isoΩ κ) := isoMeas κ
      let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
      ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5 * κ) ^ 2 ∧
        ProbabilityTheory.HasLaw (fun ω => isoKin κ ω t j c - isoFl κ ω t j c)
          (ProbabilityTheory.gaussianReal 0 v) (isoLaw κ)
  hIsoDiffInc : ∀ κ : ℝ, 0 < κ → κ ≤ min κ₁ (2 : ℝ)⁻¹ →
    ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      let _ : MeasurableSpace (isoΩ κ) := isoMeas κ
      let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
      ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5) ^ 2 * |t - s| ∧
        ProbabilityTheory.HasLaw
          (fun ω => (isoKin κ ω t j c - isoFl κ ω t j c) - (isoKin κ ω s j c - isoFl κ ω s j c))
          (ProbabilityTheory.gaussianReal 0 v) (isoLaw κ)
  hIsoShortTimeBlocks : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → (hℓ : 0 < ℓ) → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
    let _ : MeasurableSpace (isoΩ κ) := isoMeas κ
    ∃ (B R : Fin (Nat.floor (T / ℓ)) → isoΩ κ → ℝ),
      (∀ ω : isoΩ κ, ∀ k : Fin (Nat.floor (T / ℓ)),
        isoFl κ ω (((k : ℕ) : ℝ) * ℓ + ℓ) 0 tempCoord - isoFl κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord =
          B k ω + R k ω) ∧
      ProbabilityTheory.iIndepFun B (isoLaw κ) ∧
      (∀ k : Fin (Nat.floor (T / ℓ)),
        ProbabilityTheory.HasLaw (B k)
          (ProbabilityTheory.gaussianReal 0 ⟨σ_bm ^ 2 * ℓ, mul_nonneg (sq_nonneg _) hℓ.le⟩) (isoLaw κ)) ∧
      (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_rem * ℓ) ^ 2 ∧
        ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) (isoLaw κ)) ∧
      (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_kin * (ℓ / κ)) ^ 2 ∧
        ProbabilityTheory.HasLaw
          (fun ω => isoKin κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) 0 tempCoord -
            isoKin κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord)
          (ProbabilityTheory.gaussianReal 0 v) (isoLaw κ))

/-- The expected largest increment, over intervals of length `ℓ`, of the ground temperature mode under `F.flPathLaw`. -/
noncomputable def FluidSystem.fluidMaxInc (F : FluidSystem) (ℓ : ℝ) : ℝ :=
  ∫ p, maxAbsInc F.T ℓ (fun t => p t 0 tempCoord) ∂F.flPathLaw

/-- The expected largest increment, over intervals of length `ℓ`, of the ground temperature mode under `F.kinPathLaw κ`. -/
noncomputable def FluidSystem.kineticMaxInc (F : FluidSystem) (κ ℓ : ℝ) : ℝ :=
  ∫ p, maxAbsInc F.T ℓ (fun t => p t 0 tempCoord) ∂(F.kinPathLaw κ)

/-- The covariance of the equilibrium temperature tested with the ground Hermite function `ψ₀(x) = π^{-3/4} exp(-|x|²/2)`:
`(1/c) ∫ exp(-D |k|² |t - s|) π^{-3/2} exp(-|k|²) dk = (2/5) (1 + D |t - s|)^{-3/2}` with `c = 5/2`. The definition is the
right side. -/
noncomputable def eqGroundTempCov (D : ℝ) (t s : ℝ) : ℝ :=
  (1 / thermalHeatCapacity) * (1 + D * |t - s|) ^ (-(3 : ℝ) / 2)

/-! ### Section 7: covariances of the limit fields -/

section SmoothScalarDef
open scoped ContDiff
/-- `b` is a `C^∞` function on `ℝ³`. -/
def IsSmoothScalar3D (b : Vec3 → ℝ) : Prop := ContDiff ℝ ∞ b
end SmoothScalarDef

/-- The covariance `(2π)^{-3} ∫ S^{ex}_{t,s}(k) dk` of the limit process in Corollary 7.2, with the density (7.1). At
`t = s = 1` it is `C_g` (`bulkVarianceConstant`). -/
noncomputable def bulkTwoTimeCov (D ν : ℝ) (g : Vec3) (t s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) * integral3D (fun k => transientExcessSpectrum D ν k g t s)

/-- The equilibrium covariance `c⁻¹ (2π)^{-3} ∫ Re(φ̂ conj ψ̂)(k) e^{-D |k|² |t - s|} dk` of the temperature (Section 7),
tested with `φ` at time `t` and with `ψ` at time `s`. It is a function of `phiPsiHatRe = Re(φ̂ conj ψ̂)`. For `φ = ψ` and
`t = s` it is `eqVarianceFourier`. -/
noncomputable def eqCrossCovFourier
    (D : ℝ) (phiPsiHatRe : Vec3 → ℝ) (t s : ℝ) : ℝ :=
  (1 / thermalHeatCapacity) * (2 * Real.pi) ^ (-(3 : ℝ)) *
    integral3D (fun k => phiPsiHatRe k * Real.exp (-(D * normSq3 k * |t - s|)))

/-- The excess covariance `(2π)^{-3} ∫ Re(φ̂ conj ψ̂)(k) S^{ex}_{t,s}(k) dk` of the temperature, with the density (7.1), as a
function of `phiPsiHatRe = Re(φ̂ conj ψ̂)`. For `φ = ψ` and `t = s` it is `excessVarianceFourier`. -/
noncomputable def excessCrossCovFourier
    (D ν : ℝ) (g : Vec3) (phiPsiHatRe : Vec3 → ℝ) (t s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) *
    integral3D (fun k => phiPsiHatRe k * transientExcessSpectrum D ν k g t s)

/-- The gradient `(e^{D τ Δ} ∇b)(x)` at the point `x` and the age `τ` (Section 7). It is `∇b(x)` for `τ ≤ 0`. -/
noncomputable def heatEvolvedGradAt (D τ : ℝ) (gradB : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  if τ ≤ 0 then gradB x
  else fun i => ∫ y : Vec3, heatKernel3D (D * τ) y * gradB (sub3 x y) i

/-- The projection `P_k v = v - ((k · v) / |k|²) k` for complex vectors `v ∈ ℂ³`. For `k = 0` it gives `v`. -/
noncomputable def transverseProjC (k : Vec3) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => v i - ((∑ j : Fin 3, (k j : ℂ) * v j) / (normSq3 k : ℂ)) * (k i : ℂ)

/-- The Fourier transform of a vector field on `ℝ³`, in each component. -/
noncomputable def vecFourierTransform3D (w : Vec3 → Vec3) (k : Vec3) : Fin 3 → ℂ :=
  fun α => fourierTransform3D (fun x => w x α) k

/-- The vector tests for the stationary velocity: each component `w_α` is integrable, and so is `|ŵ_α|²`. -/
def AdmissibleVecProbe (w : Vec3 → Vec3) : Prop :=
  ∀ α : Fin 3, Integrable (fun x : Vec3 => w x α) volume ∧
    Integrable (fun k : Vec3 => ‖fourierTransform3D (fun x : Vec3 => w x α) k‖ ^ 2) volume

/-- The temperature tests in the scaling limit: `φ`, `|φ̂|²` and `|k| |φ̂|²` are integrable. -/
def AdmissibleScalarProbe (φ : Vec3 → ℝ) : Prop :=
  Integrable φ volume ∧
    Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume ∧
    Integrable (fun k : Vec3 => Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) volume

/-- The covariance `(2π)^{-3} ∫ Re((P_k ŵ₁) · conj (P_k ŵ₂)) e^{-ν |k|² |t - s|} dk` of the stationary solenoidal velocity
(Section 7), tested with `w₁` at time `t` and with `w₂` at time `s`. -/
noncomputable def solenoidalVelCrossCov
    (ν : ℝ) (w₁ w₂ : Vec3 → Vec3) (t s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) *
    integral3D (fun k =>
      (∑ α : Fin 3,
        transverseProjC k (vecFourierTransform3D w₁ k) α *
        starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w₂ k) α)).re *
      Real.exp (-(ν * normSq3 k * |t - s|)))

/-- The time integral `∫_0^t exp(-D q r - ν q |(t - r) - s|) dr` in the two covariances below, with `q = |k|²`. -/
noncomputable def velRespKernel (D ν q t s : ℝ) : ℝ :=
  ∫ r in Set.Icc (0 : ℝ) t, Real.exp (-(D * q * r + ν * q * |(t - r) - s|))

/-- The covariance of the response `R_t = ∫_0^t U(p_{Dr} g, t - r) dr` and the velocity `U(w, s)`:
`(2π)^{-3} ∫ Re((P_k g) · conj (P_k ŵ)) velRespKernel D ν |k|² t s dk`. -/
noncomputable def velRespCrossCov
    (D ν : ℝ) (g : Vec3) (w : Vec3 → Vec3) (t s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) *
    integral3D (fun k =>
      (∑ α : Fin 3,
        (transverseProj k g α : ℂ) *
        starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) α)).re *
      velRespKernel D ν (normSq3 k) t s)

/-- The covariance of the temperature, tested with `φ` at time `t`, and the velocity, tested with `w` at time `s`, up to the sign:
`(2π)^{-3} ∫ Re(φ̂ (P_k g) · conj (P_k ŵ)) velRespKernel D ν |k|² t s dk`. The covariance itself is minus this integral. -/
noncomputable def velTempMixedCrossCov
    (D ν : ℝ) (g : Vec3) (φ : Vec3 → ℝ) (w : Vec3 → Vec3) (t s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ)) *
    integral3D (fun k =>
      (fourierTransform3D φ k *
        ∑ α : Fin 3,
          (transverseProj k g α : ℂ) *
          starRingEnd ℂ (transverseProjC k (vecFourierTransform3D w k) α)).re *
      velRespKernel D ν (normSq3 k) t s)

end HardSphereFluctuations
