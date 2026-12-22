-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace HardSphereFluctuations

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 2: an abstract record for the kinetic process -/

/-- An abstract form of Section 2. The record holds data and laws. No law ties the data to the spheres. The names and the
comments say what the data stand for in the gas.

The laws stand for results of [O] that Section 2 uses, and for some steps in the proofs of Theorem 2.1 and Lemma 2.2: the
bounds of the cumulants by connected diagrams, the fourth moments of the increments, tightness, the limits of the
finite-dimensional laws, and the comparison of the two dynamics. `kin_main` and `kin_mark` in `Paper/Statements.lean`
deduce the abstract forms of the two results. The theorems for the hard-sphere gas itself are `kinetic_process_limit` and
`marked_cumulant_bounds` in `Paper/KineticTheorem.lean`.

[O] is the reference "Hard-sphere fluctuations on the regular Boltzmann lifespan". Below `μ = ε⁻²`. -/
structure KineticSystem where
  /-- The end `T > 0` of the time interval on which the Boltzmann solution is regular. -/
  T : ℝ
  hT : 0 < T
  /-- The rate `β > 0` of the Gaussian decay in [O, Assumption 1.1]. -/
  β : ℝ
  hβ : 0 < β
  /-- The exponent `η > 0` in the bound `P(E_ε) = O(ε^{1+η})` of [O, Proposition 7.1]. -/
  η : ℝ
  hη : 0 < η
  /-- The number `b` of the tests `φ_1, ..., φ_b` in (2.2). -/
  b : ℕ
  /-- Any type. It stands for the finite lists of observation times in `[0, T]`. -/
  ObsTimes : Type
  /-- Any type. It stands for the tests on phase space that satisfy (2.2). -/
  AdmissibleTest : Type
  /-- Stands for the image of the variation `|c_r^ε|` of the factorial cumulant under `V = ∏_{j ≤ r} (1 + V_j) - 1`. -/
  unmarkedSpeedMeasure : ℕ → ObsTimes → ℝ → Measure ℝ
  /-- Stands for the image of the marked variation `B_{I,1} |c_r^ε|` under the same function `V`. -/
  markedSpeedMeasure : ℕ → ObsTimes → ℝ → ℝ → ℝ → Measure ℝ
  /-- All powers `(1 + V)^k` are integrable on `[0, ∞)` for both families of measures. -/
  unmarkedIntegrable :
    ∀ r k : ℕ, ∀ ts : ObsTimes, ∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun V : ℝ => (1 + V) ^ k) (Set.Ici (0 : ℝ)) (unmarkedSpeedMeasure r ts ε)
  markedIntegrable :
    ∀ r k : ℕ, ∀ ts : ObsTimes, ∀ u w ε : ℝ, 0 ≤ u → u ≤ w → w ≤ T → 0 < ε →
      IntegrableOn (fun V : ℝ => (1 + V) ^ k) (Set.Ici (0 : ℝ)) (markedSpeedMeasure r ts u w ε)
  /-- Three errors: the tail of the speed cutoff, the truncation of the complexity in [O, Theorem 4.9], and the tail of the
  initial trees. -/
  speedCutoffErr : ℕ → ℕ → ℝ → ObsTimes → ℝ → ℝ
  complexityTruncErr : ℕ → ℕ → ℝ → ObsTimes → ℝ → ℝ
  initialTreeTailErr : ℕ → ℕ → ℝ → ObsTimes → ℝ → ℝ
  /-- Stands for the variation of the diagrams that are kept, for unmarked records. -/
  retainedUnmarkedVar : ℕ → ℕ → ℝ → ObsTimes → ℝ → ℝ
  /-- Stands for the variation of the diagrams that are kept, for records marked on `I = (u, w]`. -/
  retainedMarkedVar : ℕ → ℕ → ℝ → ObsTimes → ℝ → ℝ → ℝ → ℝ
  /-- Stand for the second and fourth cumulants of an increment of the pasted process on `[u, w]`. -/
  incCum2 : ℝ → ℝ → ℝ → ℝ
  incCum4 : ℝ → ℝ → ℝ → ℝ
  /-- Stands for the fourth moment `E ‖X_w^ε - X_u^ε‖_H⁴` of an increment of the pasted process. -/
  fourthMomentIncrement : ℝ → ℝ → ℝ → ℝ
  /-- Stands for the same moment of the piecewise linear interpolation on `⌈T μ⌉` equal cells. -/
  interpFourthMoment : ℝ → ℝ → ℝ → ℝ
  /-- Stands for a bound of the fourth moment of the oscillation in one cell. No law uses it. -/
  cellOscFourthMoment : ℝ → ℝ
  /-- Stands for the probability that the pasted process and its interpolation differ by more than `δ` at some time. -/
  interpDistTailProb : ℝ → ℝ → ℝ
  /-- Stands for the limit as `ε → 0` of `E ‖(1 - Π_J) X_t^ε‖_H²`, where `Π_J` are projections of finite rank. -/
  fixedTimeProjTail : ℝ → ℕ → ℝ
  /-- Stands for the covariance `Cov(X_t^ε(φ), X_s^ε(ψ))` of the pasted process. -/
  pastedCov : ℝ → ℝ → AdmissibleTest → ℝ → AdmissibleTest → ℝ
  /-- Stands for a sequence of smooth compactly supported tests that approximates a test. -/
  compactApprox : AdmissibleTest → ℕ → AdmissibleTest
  /-- Stands for the error of this approximation, in the weighted norms of (2.2) and of [O, (2.18)]. -/
  compactApproxErr : AdmissibleTest → ℕ → ℝ
  /-- Stands for the covariance [O, (2.23)] of the pairs `(t, φ)` and `(s, ψ)`. -/
  openAICov223 : ℝ → AdmissibleTest → ℝ → AdmissibleTest → ℝ
  /-- Stands for the covariance of the limit process. -/
  limitJointCov : ℝ → AdmissibleTest → ℝ → AdmissibleTest → ℝ
  /-- For every `ε` a law on `ℝ × Bool`. It stands for the joint law of the energy `Y / μ` and of the event `E_ε` on which the two
  dynamics differ ([O, Proposition 7.1]). -/
  jointEnergyLaw : ℝ → Measure (ℝ × Bool)
  hJointEnergyLawProb : ∀ ε : ℝ, 0 < ε → IsProbabilityMeasure (jointEnergyLaw ε)
  /-- Stands for the difference of the centerings of the pasted and the true dynamics. -/
  centeringShift : ℝ → ℝ
  /-- A proposition. It stands for the tightness of the pasted process in `D([0, T], H)`, with continuous limits. -/
  PastedTightInJ1 : Prop
  /-- A proposition. It stands for [O, Proposition 6.2]: Gaussian limits of the finite-dimensional laws of the pasted process,
  for compactly supported tests. -/
  PastedCompactFddLimit : Prop
  /-- A proposition. It stands for the same limits for all tests (2.2). -/
  PastedExtendedFddLimit : Prop
  /-- A proposition. It stands for the convergence in law of `ζ^ε(Ψ)` in `D([0, T], H)` with the Skorokhod `J₁` topology to the
  Gaussian limit with continuous paths. -/
  TrueConvergesInJ1 : Prop
  /-- The variations with integer weights are at most the diagrams that are kept plus the three errors. -/
  cumulantDecomposition :
    ∀ r k : ℕ, 1 ≤ r → r ≤ 4 → ∀ A : ℝ, 0 < A →
      ∀ ts : ObsTimes, ∀ u w ε : ℝ, 0 ≤ u → u ≤ w → w ≤ T → 0 < ε →
        (∫ V in Set.Ici (0 : ℝ), (1 + V) ^ k ∂(unmarkedSpeedMeasure r ts ε)) ≤
          retainedUnmarkedVar r k A ts ε + speedCutoffErr r k A ts ε +
            complexityTruncErr r k A ts ε + initialTreeTailErr r k A ts ε ∧
        (∫ V in Set.Ici (0 : ℝ), (1 + V) ^ k ∂(markedSpeedMeasure r ts u w ε)) ≤
          retainedMarkedVar r k A ts u w ε + speedCutoffErr r k A ts ε +
            complexityTruncErr r k A ts ε + initialTreeTailErr r k A ts ε
  /-- The exponential moment behind (2.4). For every `r` the record has a measurable space, a family of measures and a function
  `expCopyEnergy r ε ≥ 0`, which stands for the sum of the energies of `r` independent copies. The laws below ask that
  `E exp(a Y) ≤ exp(r μ Λ)` for `1 ≤ r ≤ 4` and `0 < ε ≤ 1`, with `a = expCopyA` and `Λ = expCopyLam`. The bound of the tail
  follows from them by `speed_cutoff_tail_from_exp_moment`. -/
  expCopyΩ : ℕ → Type
  expCopyMeas : ∀ r : ℕ, MeasurableSpace (expCopyΩ r)
  expCopyLaw : ∀ r : ℕ, ℝ → @Measure (expCopyΩ r) (expCopyMeas r)
  expCopyEnergy : ∀ r : ℕ, ℝ → expCopyΩ r → ℝ
  expCopyA : ℝ
  expCopyLam : ℝ
  hExpCopyA : 0 < expCopyA
  hExpCopyLam : 0 ≤ expCopyLam
  hExpCopyNonneg : ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∀ ω : expCopyΩ r, 0 ≤ expCopyEnergy r ε ω
  hExpCopyMeas : ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → @Measurable (expCopyΩ r) ℝ (expCopyMeas r) _ (expCopyEnergy r ε)
  hExpCopyInt : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    letI : MeasurableSpace (expCopyΩ r) := expCopyMeas r
    Integrable (fun ω => Real.exp (expCopyA * expCopyEnergy r ε ω)) (expCopyLaw r ε)
  hExpCopyBound : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    letI : MeasurableSpace (expCopyΩ r) := expCopyMeas r
    (∫ ω, Real.exp (expCopyA * expCopyEnergy r ε ω) ∂(expCopyLaw r ε)) ≤
      Real.exp ((r : ℝ) * (ε ^ 2)⁻¹ * expCopyLam)
  /-- The error of the speed cutoff is at most a constant times the integral of `(1 + Y)^m` over `Y > C₀² μ`. -/
  speedCutoffDom :
    ∀ r k : ℕ, 1 ≤ r → r ≤ 4 → ∀ A : ℝ, 0 < A →
      ∃ (m : ℕ) (C_w C₀ ε_sc : ℝ), 0 ≤ C_w ∧ 0 < ε_sc ∧ ε_sc ≤ 1 ∧
        (2 * (r : ℝ) * expCopyLam + 2) / expCopyA ≤ C₀ ^ 2 ∧
        ∀ ts : ObsTimes, ∀ ε : ℝ, 0 < ε → ε ≤ ε_sc →
          letI : MeasurableSpace (expCopyΩ r) := expCopyMeas r
          speedCutoffErr r k A ts ε ≤
            C_w * ∫ ω in {ω | C₀ ^ 2 * (ε ^ 2)⁻¹ < expCopyEnergy r ε ω},
              (1 + expCopyEnergy r ε ω) ^ m ∂(expCopyLaw r ε)
  /-- The error of the complexity is at most `C μ^{r k/2} ε^{A_tr}` with some `A_tr ≥ A + 2(r - 1) + r k`, as in
  [O, Theorem 4.9], and that of the initial trees is at most `C (ε²)^{r-1} ε^A`. -/
  complexityAndTreeBounds :
    ∀ r k : ℕ, 1 ≤ r → r ≤ 4 → ∀ A : ℝ, 0 < A →
      ∃ C_cplx C_tree A_tr ε_ct : ℝ,
        0 ≤ C_cplx ∧ 0 ≤ C_tree ∧ 0 < ε_ct ∧ ε_ct ≤ 1 ∧
        A + 2 * ((r - 1 : ℕ) : ℝ) + (r : ℝ) * (k : ℝ) ≤ A_tr ∧
        ∀ ts : ObsTimes, ∀ ε : ℝ, 0 < ε → ε ≤ ε_ct →
          complexityTruncErr r k A ts ε ≤ C_cplx * ((ε ^ 2)⁻¹) ^ (((r : ℝ) * (k : ℝ)) / 2) * ε ^ A_tr ∧
          initialTreeTailErr r k A ts ε ≤ C_tree * (ε ^ 2) ^ (r - 1) * ε ^ A
  /-- The diagrams that are kept cost at most `C μ^{1-r}`, and at most `C μ^{1-r} (w - u)` if they are marked, as in
  [O, Lemmas 5.2-5.4] with the chord integral (2.5). -/
  retainedChordBounds :
    ∀ r k : ℕ, 1 ≤ r → r ≤ 4 → ∀ A : ℝ, 0 < A →
      ∃ C_un C_mk ε_ch : ℝ, 0 ≤ C_un ∧ 0 ≤ C_mk ∧ 0 < ε_ch ∧
        ∀ ts : ObsTimes, ∀ u w ε : ℝ, 0 ≤ u → u ≤ w → w ≤ T → 0 < ε → ε ≤ ε_ch →
          retainedUnmarkedVar r k A ts ε ≤ C_un * (ε ^ 2) ^ (r - 1) ∧
          retainedMarkedVar r k A ts u w ε ≤ C_mk * (ε ^ 2) ^ (r - 1) * (w - u)
  /-- Stands for the list of the two times `u`, `w`. -/
  obsTimesPair : ℝ → ℝ → ObsTimes
  /-- The fourth moment of an increment is at most `μ⁻² (|κ₄| + 3 κ₂²)` with the two cumulants of the increment. These are at
  most sums of `μ^r v_r`, as in (2.6)-(2.8), where `v_r` is formed from the two variations with the weight `(1 + V)^12`. -/
  fourthMomentCumulantSplit :
    ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ u w ε : ℝ, 0 ≤ u → u ≤ w → w ≤ T → 0 < ε →
        let μ := (ε ^ 2)⁻¹
        let h := w - u
        let ts := obsTimesPair u w
        let v1 := h * (∫ V in Set.Ici (0 : ℝ), (1 + V) ^ (12 : ℝ) ∂(unmarkedSpeedMeasure 1 ts ε)) +
          (∫ V in Set.Ici (0 : ℝ), (1 + V) ^ (12 : ℝ) ∂(markedSpeedMeasure 1 ts u w ε))
        let v2 := h * (∫ V in Set.Ici (0 : ℝ), (1 + V) ^ (12 : ℝ) ∂(unmarkedSpeedMeasure 2 ts ε)) +
          (∫ V in Set.Ici (0 : ℝ), (1 + V) ^ (12 : ℝ) ∂(markedSpeedMeasure 2 ts u w ε))
        let v3 := h * (∫ V in Set.Ici (0 : ℝ), (1 + V) ^ (12 : ℝ) ∂(unmarkedSpeedMeasure 3 ts ε)) +
          (∫ V in Set.Ici (0 : ℝ), (1 + V) ^ (12 : ℝ) ∂(markedSpeedMeasure 3 ts u w ε))
        let v4 := h * (∫ V in Set.Ici (0 : ℝ), (1 + V) ^ (12 : ℝ) ∂(unmarkedSpeedMeasure 4 ts ε)) +
          (∫ V in Set.Ici (0 : ℝ), (1 + V) ^ (12 : ℝ) ∂(markedSpeedMeasure 4 ts u w ε))
        fourthMomentIncrement u w ε ≤ μ⁻¹ ^ 2 * (|incCum4 u w ε| + 3 * (incCum2 u w ε) ^ 2) ∧
        |incCum2 u w ε| ≤ C_p * (μ * v1 + μ ^ 2 * v2) ∧
        |incCum4 u w ε| ≤ C_p * (μ * v1 + μ ^ 2 * v2 + μ ^ 3 * v3 + μ ^ 4 * v4)
  /-- If the fourth moment of the increments over at least one cell is at most `C' (w - u)²`, the interpolation has such a bound
  for all increments. -/
  interpFromMeshBound :
    (∃ C' ε₂ : ℝ, 0 ≤ C' ∧ 0 < ε₂ ∧
      ∀ u w ε : ℝ, 0 ≤ u → w ≤ T → 0 < ε → ε ≤ ε₂ → (T / (Nat.ceil (T / ε ^ 2) : ℝ)) ≤ w - u →
        fourthMomentIncrement u w ε ≤ C' * (w - u) ^ 2) →
    ∃ C_int ε₃ : ℝ, 0 ≤ C_int ∧ 0 < ε₃ ∧
      ∀ u w ε : ℝ, 0 ≤ u → u ≤ w → w ≤ T → 0 < ε → ε ≤ ε₃ →
        interpFourthMoment u w ε ≤ C_int * (w - u) ^ 2
  /-- The probability of a distance above `δ` is at most the number of cells times `C ε⁴ / δ⁴`. -/
  cellOscBound :
    ∃ C_osc ε_osc : ℝ, 0 ≤ C_osc ∧ 0 < ε_osc ∧
      ∀ ε δ : ℝ, 0 < ε → ε ≤ ε_osc → 0 < δ →
        0 ≤ interpDistTailProb ε δ ∧
        interpDistTailProb ε δ ≤ (Nat.ceil (T / ε ^ 2) : ℝ) * (C_osc * (ε ^ 2) ^ 2) / δ ^ 4
  /-- At every fixed time the tail of the projections tends to zero. -/
  fixedTimeProjTailVanishes :
    ∀ t : ℝ, 0 ≤ t → t ≤ T → Tendsto (fixedTimeProjTail t) atTop (nhds 0)
  /-- The passage from the three previous bounds to tightness in `D([0, T], H)`. -/
  tightnessFromInterpAndTail :
    (∃ C_int ε₃ : ℝ, 0 ≤ C_int ∧ 0 < ε₃ ∧
      ∀ u w ε : ℝ, 0 ≤ u → u ≤ w → w ≤ T → 0 < ε → ε ≤ ε₃ →
        interpFourthMoment u w ε ≤ C_int * (w - u) ^ 2) →
    (∀ δ : ℝ, 0 < δ → Tendsto (fun ε => interpDistTailProb ε δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) →
    (∀ t : ℝ, 0 ≤ t → t ≤ T → Tendsto (fixedTimeProjTail t) atTop (nhds 0)) →
    PastedTightInJ1
  /-- The limits of [O, Proposition 6.2] hold for compactly supported tests, with the covariance [O, (2.23)]. -/
  pastedCompactFdd : PastedCompactFddLimit
  pastedCompactCovConverges :
    ∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T →
      ∀ φ ψ : AdmissibleTest, ∀ m : ℕ,
        Tendsto (fun ε => pastedCov ε t (compactApprox φ m) s (compactApprox ψ m))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (openAICov223 t (compactApprox φ m) s (compactApprox ψ m)))
  /-- The covariance [O, (2.23)] is continuous along the approximation of the tests ([O, Proposition 2.5]). -/
  openAICovApproxConverges :
    ∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T →
      ∀ φ ψ : AdmissibleTest,
        Tendsto (fun m => openAICov223 t (compactApprox φ m) s (compactApprox ψ m))
          atTop (nhds (openAICov223 t φ s ψ))
  /-- The error of the approximation tends to zero, and it bounds the change of the pasted covariance for all small `ε`. -/
  compactCutoffApproximation :
    ∀ q : AdmissibleTest, Tendsto (compactApproxErr q) atTop (nhds 0)
  pastedCovApproxUniform :
    ∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T →
      ∀ φ ψ : AdmissibleTest,
        ∃ C_cov ε_cov : ℝ, 0 ≤ C_cov ∧ 0 < ε_cov ∧
          ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ ε_cov →
            |pastedCov ε t φ s ψ - pastedCov ε t (compactApprox φ m) s (compactApprox ψ m)| ≤
              C_cov * (compactApproxErr φ m + compactApproxErr ψ m)
  /-- The passage from compactly supported tests to all tests (2.2). -/
  extendFddFromCovConvergence :
    PastedCompactFddLimit →
    (∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T →
      ∀ φ ψ : AdmissibleTest,
        Tendsto (fun ε => pastedCov ε t φ s ψ) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (openAICov223 t φ s ψ))) →
    PastedExtendedFddLimit ∧
      ∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T →
        ∀ φ ψ : AdmissibleTest, limitJointCov t φ s ψ = openAICov223 t φ s ψ
  /-- The event `E_ε` has probability at most `C ε^{1+η}` ([O, Proposition 7.1]; see Remark 2.3). -/
  discrepancyRate :
    ∃ C_E ε_d : ℝ, 0 ≤ C_E ∧ 0 < ε_d ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_d →
        (jointEnergyLaw ε {p : ℝ × Bool | p.2 = true}).toReal ≤ C_E * ε ^ (1 + η)
  /-- The energy `Y / μ` has bounded moments of all orders, for small `ε`. -/
  energyMomentBound :
    ∀ p : ℝ, 1 < p →
      ∃ M_p ε_m : ℝ, 0 ≤ M_p ∧ 0 < ε_m ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε_m →
          Integrable (fun q : ℝ × Bool => |q.1| ^ p) (jointEnergyLaw ε) ∧
          (∫ q : ℝ × Bool, |q.1| ^ p ∂(jointEnergyLaw ε)) ≤ M_p
  /-- The shift of the centering is at most `C ε⁻¹ E(|Y / μ|; E_ε)`. -/
  centeringShiftByEnergy :
    ∃ C_sh ε_sh : ℝ, 0 ≤ C_sh ∧ 0 < ε_sh ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_sh →
        0 ≤ centeringShift ε ∧
        centeringShift ε ≤
          C_sh * ε⁻¹ * ∫ q in {p : ℝ × Bool | p.2 = true}, |q.1| ∂(jointEnergyLaw ε)
  /-- The passage from the pasted process to the true motion. -/
  transferToTrueMotion :
    PastedTightInJ1 →
    PastedExtendedFddLimit →
    Tendsto (fun ε => (jointEnergyLaw ε {p : ℝ × Bool | p.2 = true}).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
    Tendsto centeringShift (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
    TrueConvergesInJ1

/-- The unmarked variation `∫_{V ≥ 0} (1 + V)^d` of a record, for a real weight `d`. -/
noncomputable def KineticSystem.cumulantVar
    (K : KineticSystem) (r : ℕ) (d : ℝ) (ts : K.ObsTimes) (ε : ℝ) : ℝ :=
  ∫ V in Set.Ici (0 : ℝ), (1 + V) ^ d ∂(K.unmarkedSpeedMeasure r ts ε)

/-- The marked variation `∫_{V ≥ 0} (1 + V)^d` of a record, for a real weight `d`. -/
noncomputable def KineticSystem.markedCumulantVar
    (K : KineticSystem) (r : ℕ) (d : ℝ) (ts : K.ObsTimes) (u w ε : ℝ) : ℝ :=
  ∫ V in Set.Ici (0 : ℝ), (1 + V) ^ d ∂(K.markedSpeedMeasure r ts u w ε)

end HardSphereFluctuations
