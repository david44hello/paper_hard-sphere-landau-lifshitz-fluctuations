-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace HardSphereFluctuations

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 2 Interface: Kinetic Process on the Regular Boltzmann Lifespan -/

/-- Explicit interface separating the whole-space OpenAI (September 23, 2026) finite-dimensional
fluctuation input (Assumption 1.1: smooth probability density `f₀` with spatially summable
Gaussian bounds `∑_{a ∈ ℤ³} sup_{|x - a| ≤ 1, v} e^{2β|v|²} (f₀(x, v) + |∇_x f₀(x, v)|) < ∞`
and classical Boltzmann solution `sup_{t ∈ [0, T], x, v} e^{2β|v|²} f_t(x, v) < ∞`; compact-test
Proposition 6.2; Theorem 4.9; Lemmas 5.2-5.4; Theorem 5.1; Proposition 2.5; Proposition 7.1)
and Skorokhod/Kolmogorov path-tightness machinery from the paper's own marked-cumulant,
extended-test approximation, fourth-moment, and exact-centering coupling deductions (Section 2,
Theorem 2.1, Lemma 2.2).
For Deng-Hani-Ma version 4 (Remark 2.3), Lean verifies the two explicit arithmetic adjustments
(`dhm_v4_connection_count_threshold` and `dhm_v4_gaussian_exponent_allocation`), while the
discrepancy estimate of OpenAI Proposition 7.1 enters as the input `discrepancyRate` below. -/
structure KineticSystem where
  /-- Regular Boltzmann lifespan endpoint `T > 0`. -/
  T : ℝ
  hT : 0 < T
  /-- Gaussian velocity decay exponent `β > 0` in OpenAI Assumption 1.1. -/
  β : ℝ
  hβ : 0 < β
  /-- Discrepancy exponent `η > 0` in OpenAI Proposition 7.1 (`P(E_ε) = O(ε^{1+η})`). -/
  η : ℝ
  hη : 0 < η
  /-- Number `b` of admissible scalar tests `φ_1, ..., φ_b` in (2.2). -/
  b : ℕ
  /-- Type of finite lists of observation times in `[0, T]`. -/
  ObsTimes : Type
  /-- Type of admissible phase-space tests satisfying (2.2), including compactly supported smooth
  tests, extensions from smooth compact spatial tests to `χ_j(v) w(x)` with `w ∈ H^3(ℝ^3)`, and
  the `b` scalar tests `φ_1, ..., φ_b`. -/
  AdmissibleTest : Type
  /-- Total variation `∫ W_d d|c_r^ε|` of the `r`-th factorial cumulant on the pasted dynamics,
  indexed by `r`, real speed exponent `d ≥ 0`, observation times `ts`, and diameter `ε`. -/
  cumulantVar : ℕ → ℝ → ObsTimes → ℝ → ℝ
  /-- Marked total variation `∫ B_{I,1} W_d d|c_r^ε|` for `I = (u, w] ⊂ [0, T]`. -/
  markedCumulantVar : ℕ → ℝ → ObsTimes → ℝ → ℝ → ℝ → ℝ
  /-- Truncation remainder (speed cutoff + complexity truncation + initial tree tail) for `(r, k, A)`. -/
  truncationErr : ℕ → ℕ → ℝ → ObsTimes → ℝ → ℝ
  /-- Retained connected-diagram variation for unmarked records (complexity `K` and tail depend on `A`). -/
  retainedUnmarkedVar : ℕ → ℕ → ℝ → ObsTimes → ℝ → ℝ
  /-- Retained connected-diagram variation for marked records on `I = (u, w]` (indexed by `A`). -/
  retainedMarkedVar : ℕ → ℕ → ℝ → ObsTimes → ℝ → ℝ → ℝ → ℝ
  /-- Fourth moment `E‖X_w^ε - X_u^ε‖_H^4` of an increment on `[u, w] ⊂ [0, T]` in the pasted dynamics. -/
  fourthMomentIncrement : ℝ → ℝ → ℝ → ℝ
  /-- Discrepancy event probability `P(E_ε)` coupling pasted and true hard-sphere motions. -/
  discrepancyProb : ℝ → ℝ
  /-- Uniform normalized difference of exact microscopic centerings between pasted and true dynamics. -/
  centeringShift : ℝ → ℝ
  /-- Limiting joint covariance bilinear form `Cov(Z_t(φ), Z_s(ψ))` on `AdmissibleTest × [0, T]`
  for the limiting Gaussian process. -/
  limitJointCov : ℝ → AdmissibleTest → ℝ → AdmissibleTest → ℝ
  /-- OpenAI (2.23) covariance formula evaluated on `(t, φ)` and `(s, ψ)`. -/
  openAICov223 : ℝ → AdmissibleTest → ℝ → AdmissibleTest → ℝ
  /-- Compact-cutoff approximation error in the weighted test norm `sup (1 + |v|)^{-3} |q - q_m|`
  and OpenAI (2.18) norm for `q ∈ AdmissibleTest` at cutoff level `m`. -/
  compactApproxErr : AdmissibleTest → ℕ → ℝ
  /-- Pasted process is tight in `D([0, T], H)` (`H = H^{-5}(ℝ^6) ⊕ H^{-3}(ℝ^3)^5 ⊕ ℝ^b`) with
  continuous limits. -/
  PastedTightInJ1 : Prop
  /-- OpenAI Proposition 6.2 input: finite-dimensional Gaussian convergence of the pasted process
  on compactly supported smooth phase-space tests with covariances OpenAI (2.23). -/
  PastedCompactFddLimit : Prop
  /-- Extended finite-dimensional Gaussian convergence of the pasted process on all admissible
  tests (2.2), five spatial velocity-moment components extended to `w ∈ H^3(ℝ^3)` from smooth
  compact tests, and `b` scalar tests. -/
  PastedExtendedFddLimit : Prop
  /-- Joint convergence in law of the true hard-sphere process `ζ^ε(Ψ)` (exact microscopic centering,
  vector observable `Ψ(z) = (δ_z, χ(v) δ_x, (φ_j(z))_{j=1}^b)`) in `D([0, T], H)` with the
  Skorokhod `J_1` topology to a continuous centered Gaussian process whose phase-space component
  is the fluctuating Boltzmann field of OpenAI Theorem 1.2, whose five `H^{-3}(ℝ^3)` spatial
  components tested against `w ∈ H^3(ℝ^3)` extend that field tested against `χ_j(v) w(x)` from
  smooth compact tests, and whose `b` scalar components are the field tested against `φ_j`. -/
  TrueConvergesInJ1 : Prop
  /-- Monotonicity in real speed weight `d ≥ 0`: `(1 + V)^d ≤ (1 + V)^{⌈d⌉}` gives integer ceiling
  domination on both unmarked and marked cumulant variations uniformly in `ts, u, w`. -/
  ceilingWeightDomination :
    ∀ r : ℕ, ∀ d : ℝ, 0 ≤ d → ∀ ts : ObsTimes, ∀ u w ε : ℝ,
      0 ≤ u → u ≤ w → w ≤ T → 0 < ε →
      cumulantVar r d ts ε ≤ cumulantVar r (Nat.ceil d : ℝ) ts ε ∧
      markedCumulantVar r d ts u w ε ≤ markedCumulantVar r (Nat.ceil d : ℝ) ts u w ε
  /-- Decomposition of integer-weight cumulant variations into retained connected diagrams
  (with complexity `K` chosen after `A`) plus truncation remainder. -/
  cumulantDecomposition :
    ∀ r k : ℕ, 1 ≤ r → r ≤ 4 → ∀ A : ℝ, 0 < A →
      ∀ ts : ObsTimes, ∀ u w ε : ℝ, 0 ≤ u → u ≤ w → w ≤ T → 0 < ε →
        cumulantVar r (k : ℝ) ts ε ≤
          retainedUnmarkedVar r k A ts ε + truncationErr r k A ts ε ∧
        markedCumulantVar r (k : ℝ) ts u w ε ≤
          retainedMarkedVar r k A ts u w ε + truncationErr r k A ts ε
  /-- Input (OpenAI Theorem 4.9, exponential bound (2.4), and initial tree tail): truncation
  remainder is `O(μ^{1-r} ε^A)` uniformly in observation times `ts`. -/
  truncationBound :
    ∀ r k : ℕ, 1 ≤ r → r ≤ 4 → ∀ A : ℝ, 0 < A →
      ∃ C_tr ε_tr : ℝ, 0 ≤ C_tr ∧ 0 < ε_tr ∧
        ∀ ts : ObsTimes, ∀ ε : ℝ, 0 < ε → ε ≤ ε_tr →
          truncationErr r k A ts ε ≤ C_tr * (ε ^ 2) ^ (r - 1) * ε ^ A
  /-- Input (OpenAI Lemmas 5.2-5.4 and common time-shift chord integration (2.5)):
  retained unmarked diagrams (at complexity chosen for `A`) cost `O_A(μ^{1-r})` and retained
  marked diagrams on `I = (u, w]` cost `O_A(μ^{1-r} (w - u))`, uniformly in `ts` and `0 ≤ u ≤ w ≤ T`. -/
  retainedChordBounds :
    ∀ r k : ℕ, 1 ≤ r → r ≤ 4 → ∀ A : ℝ, 0 < A →
      ∃ C_un C_mk ε_ch : ℝ, 0 ≤ C_un ∧ 0 ≤ C_mk ∧ 0 < ε_ch ∧
        ∀ ts : ObsTimes, ∀ u w ε : ℝ, 0 ≤ u → u ≤ w → w ≤ T → 0 < ε → ε ≤ ε_ch →
          retainedUnmarkedVar r k A ts ε ≤ C_un * (ε ^ 2) ^ (r - 1) ∧
          retainedMarkedVar r k A ts u w ε ≤ C_mk * (ε ^ 2) ^ (r - 1) * (w - u)
  /-- Input (partition expansion (2.6) and Hilbert-norm pairing): the uniform marked cumulant
  bounds (2.3) imply the pasted fourth-moment increment bound `C₄ μ^{-2}(μ h + (μ h)^2)` on the
  mesh regime `h = w - u ≥ c₀ / μ = c₀ ε²` (absorbing `ε^A` into `h`). -/
  fourthMomentFromCumulants :
    (∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∀ d A : ℝ, 0 ≤ d → 0 < A →
      ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧
        ∀ ts : ObsTimes, ∀ u w ε : ℝ, 0 ≤ u → u ≤ w → w ≤ T → 0 < ε → ε ≤ ε₀ →
          cumulantVar r d ts ε ≤ C * (ε ^ 2) ^ (r - 1) ∧
          markedCumulantVar r d ts u w ε ≤ C * (ε ^ 2) ^ (r - 1) * ((w - u) + ε ^ A)) →
    ∀ c₀ : ℝ, 0 < c₀ →
      ∃ C₄ ε₁ : ℝ, 0 ≤ C₄ ∧ 0 < ε₁ ∧
        ∀ u w ε : ℝ, 0 ≤ u → w ≤ T → 0 < ε → ε ≤ ε₁ → c₀ * ε ^ 2 ≤ w - u →
          let μ := (ε ^ 2)⁻¹
          let h := w - u
          fourthMomentIncrement u w ε ≤ C₄ * μ⁻¹ ^ 2 * (μ * h + (μ * h) ^ 2)
  /-- Input (cell interpolation, Kolmogorov continuity, and fixed-time projection tightness):
  a uniform fourth-moment bound `≤ C' (w - u)^2` for `w - u ≥ c₀ ε^2` gives `PastedTightInJ1`. -/
  tightnessFromFourthMoment :
    (∃ c₀ C' ε₂ : ℝ, 0 < c₀ ∧ 0 ≤ C' ∧ 0 < ε₂ ∧
      ∀ u w ε : ℝ, 0 ≤ u → w ≤ T → 0 < ε → ε ≤ ε₂ → c₀ * ε ^ 2 ≤ w - u →
        fourthMomentIncrement u w ε ≤ C' * (w - u) ^ 2) →
    PastedTightInJ1
  /-- Input (OpenAI Proposition 6.2 & Theorem 5.1): pasted finite-dimensional convergence holds
  on compactly supported smooth phase-space tests. -/
  pastedCompactFdd : PastedCompactFddLimit
  /-- Input (Section 2.2 test approximation): every admissible test in (2.2) (including smooth
  compact spatial approximations of `χ_j(v) w(x)` and `φ_1, ..., φ_b`) is approximated by smooth
  compact cutoffs in both the weighted `(1 + |v|)^{-3}` norm and OpenAI (2.18). -/
  compactCutoffApproximation :
    ∀ q : AdmissibleTest, Tendsto (compactApproxErr q) atTop (nhds 0)
  /-- Input (OpenAI Proposition 2.5 + second-moment bound from Lemma 2.2): compact FDD convergence
  together with vanishing cutoff approximation error extends pasted FDD convergence and OpenAI
  (2.23) covariances to all admissible tests. -/
  extendFddFromCompact :
    PastedCompactFddLimit →
    (∀ q : AdmissibleTest, Tendsto (compactApproxErr q) atTop (nhds 0)) →
    PastedExtendedFddLimit ∧
      ∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T →
        ∀ φ ψ : AdmissibleTest, limitJointCov t φ s ψ = openAICov223 t φ s ψ
  /-- Input (OpenAI Proposition 7.1; Lean checks only the two DHM v4 arithmetic adjustments of
  Remark 2.3 separately): `P(E_ε) ≤ C_E ε^{1+η}` for small `ε > 0`. -/
  discrepancyRate :
    ∃ C_E ε₃ : ℝ, 0 ≤ C_E ∧ 0 < ε₃ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₃ →
        0 ≤ discrepancyProb ε ∧ discrepancyProb ε ≤ C_E * ε ^ (1 + η)
  /-- Input (exponential moment bound (2.4) and Hölder's inequality): for every `p > 1`,
  `centeringShift ε ≤ C_p ε^{-1} P(E_ε)^{1 - 1/p}` for small `ε > 0`. -/
  centeringHolderBound :
    ∀ p : ℝ, 1 < p →
      ∃ C_p ε₄ : ℝ, 0 ≤ C_p ∧ 0 < ε₄ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₄ →
          0 ≤ centeringShift ε ∧ centeringShift ε ≤ C_p * ε⁻¹ * (discrepancyProb ε) ^ (1 - 1 / p)
  /-- Input: coupling pasted and true motions transfers `J_1` convergence in `D([0, T], H)`
  once `P(E_ε) → 0` and `centeringShift ε → 0`. -/
  transferToTrueMotion :
    PastedTightInJ1 →
    PastedExtendedFddLimit →
    Tendsto discrepancyProb (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
    Tendsto centeringShift (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
    TrueConvergesInJ1

/-! ### Section 3 Interface: Linearized Hard-Sphere Operator and Fluxes -/

/-- Explicit interface for the linearized hard-sphere Boltzmann operator `L = λ - K` on
weighted Gaussian spaces `L²(M^b)` (Section 3, Lemma 3.1), with typed collision frequency `λ(v)`,
the quarter collision form `⟨h, L k⟩ = (1/4) ∫ B M M_* Δh Δk`, spectral gap inequality,
Fredholm operator bound, reflection invariance (from which `⟨A_{ij}, L^{-1} J_k⟩ = 0` is proved),
and exact deduction of positivity and isotropic tensor contractions (3.1)-(3.2). -/
structure CollisionOperatorSystem where
  /-- Collision frequency `λ(v) = π ∫ |v - v_*| M_* dv_*`. -/
  collisionFreq : Vec3 → ℝ
  /-- Type of functions in the form domain `L²(λ M)`. -/
  FormFn : Type
  /-- Quadratic form `⟨h, L k⟩`. -/
  dirichletForm : FormFn → FormFn → ℝ
  /-- Unscaled collision integral `∫ B M M_* Δh Δk dv dv_* dω`. -/
  collisionFormIntegral : FormFn → FormFn → ℝ
  /-- Weighted non-invariant squared norm `⟨λ |Q h|²⟩`. -/
  orthFormNormSq : FormFn → ℝ
  /-- Carleman kernel Schur/Hilbert-Schmidt truncation convergence on `L²(M^b)` (`0 < b < 2`). -/
  SchurKernelBound : ℝ → Prop
  /-- Compactness of `K` on `L²(M^b)` for `0 < b < 2`. -/
  CompactK : ℝ → Prop
  /-- Self-adjointness of `L = λ - K` on `L²(M)` on domain `λ h ∈ L²(M)`. -/
  SelfAdjointOnL2M : Prop
  /-- Operator norm bound `‖λ (L + P)^{-1}‖_{L²(M^b) → L²(M^b)} ≤ M_b` for `0 < b ≤ 1`. -/
  FredholmInverseBound : ℝ → ℝ → Prop
  /-- Symmetric bilinear pairing `⟨h, L^{-1} k⟩` on `N^⊥ ⊂ L²(M)`. -/
  invPairing : (Vec3 → ℝ) → (Vec3 → ℝ) → ℝ
  /-- Input (hemisphere integration `π ∫ |v - v_*| M_* dv_*`): `λ(v)` is comparable to `m(v)`. -/
  freqComparable :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ v : Vec3, c₁ * weightM v ≤ collisionFreq v ∧ collisionFreq v ≤ c₂ * weightM v
  /-- Input (Carleman kernel (3.3) Schur test and Hilbert-Schmidt truncation): for `0 < b < 2`,
  kernel truncations converge in operator norm, yielding compactness of `K` on `L²(M^b)`. -/
  schurKernel : ∀ b : ℝ, 0 < b → b < 2 → SchurKernelBound b
  compactFromSchur : ∀ b : ℝ, 0 < b → b < 2 → SchurKernelBound b → CompactK b
  /-- Input (particle exchange and collision reversal): the Dirichlet form equals `(1/4)` times
  the symmetric collision integral `∫ B M M_* Δh Δk`, and `L = λ - K` is self-adjoint as a
  bounded symmetric perturbation of `λ`. -/
  collisionFormSymmetric : ∀ h k : FormFn, collisionFormIntegral h k = collisionFormIntegral k h
  dirichletQuarterIdentity : ∀ h k : FormFn, dirichletForm h k = (1 / 4 : ℝ) * collisionFormIntegral h k
  selfAdjointFromBoundedSymm : CompactK 1 → SelfAdjointOnL2M
  /-- Input (compactness + `ker L = N`): compactness at `b = 1` and self-adjointness yield a
  strict spectral gap `∃ c₀ > 0, ∀ h, c₀ * ⟨λ |Q h|²⟩ ≤ ⟨h, L h⟩`. -/
  spectralGapFromCompact :
    CompactK 1 → SelfAdjointOnL2M →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ h : FormFn, c₀ * orthFormNormSq h ≤ dirichletForm h h
  /-- Input (Fredholm alternative on `L²(M^b)` for `0 < b ≤ 1`): compactness implies a finite
  operator bound `M_b > 0` for `λ (L + P)^{-1}` on `L²(M^b)`. -/
  fredholmFromCompact :
    ∀ b : ℝ, 0 < b → b ≤ 1 → CompactK b → ∃ M_b : ℝ, 0 < M_b ∧ FredholmInverseBound b M_b
  /-- Input (`O(3)` invariance and coercivity on traceless symmetric rank-2 tensors `A_{ij}`). -/
  isotropicA :
    ∃ α_A : ℝ, 0 < α_A ∧
      ∀ i j k l : Fin 3,
        invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
          α_A * isotropicRank4 i j k l
  /-- Input (`O(3)` invariance and coercivity on vectors `J_i`). -/
  isotropicJ :
    ∃ α_J : ℝ, 0 < α_J ∧
      ∀ i j : Fin 3,
        invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) =
          α_J * kroneckerDelta i j
  /-- Input (parity `v ↦ -v` invariance and linearity of `invPairing`): reflection `v ↦ -v`
  preserves `invPairing`, and negation in the second slot negates `invPairing`.
  The vanishing `⟨A_{ij}, L^{-1} J_k⟩ = 0` is deduced in Lean from evenness of `A_{ij}` and
  oddness of `J_k`. -/
  invPairingParity :
    ∀ f g : Vec3 → ℝ,
      invPairing (fun v => f (smul3 (-1) v)) (fun v => g (smul3 (-1) v)) = invPairing f g
  invPairingNegRight :
    ∀ f g : Vec3 → ℝ, invPairing f (fun v => -(g v)) = -(invPairing f g)

/-- Kinematic viscosity `ν = (1/10) ⟨A : L^{-1} A⟩` defined by (3.1). -/
noncomputable def CollisionOperatorSystem.viscosity (O : CollisionOperatorSystem) : ℝ :=
  (1 / 10 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
    O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v i j)

/-- Thermal diffusivity `D = (1/(3c)) ⟨J · L^{-1} J⟩` defined by (3.1). -/
noncomputable def CollisionOperatorSystem.diffusivity (O : CollisionOperatorSystem) : ℝ :=
  (1 / (3 * thermalHeatCapacity)) * ∑ i : Fin 3,
    O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v i)

/-! ### Section 4 Interface: Preparing a Moving Background -/

/-- Explicit interface for the perturbative deterministic Boltzmann background
`F_κ = M + κ √M g_κ ≥ 0` around a smooth Navier-Stokes-Fourier solution `(u, θ)` on `[0, T]`
(Section 4, Theorem 4.1), using the stopped supremum norm `Y_*` up to first crossing of `1`. -/
structure BackgroundSystem where
  /-- Regular Navier-Stokes-Fourier lifespan endpoint `T > 0`. -/
  T : ℝ
  hT : 0 < T
  /-- Spatial Sobolev order `s ≥ 5`. -/
  s : ℕ
  hs : 5 ≤ s
  /-- Bootstrap constant `C_r > 0` from the `X`-energy Gronwall bound and Duhamel estimate (4.7). -/
  C_r : ℝ
  hCr : 0 < C_r
  /-- Order-one approximate-solution discrepancy constant `C_b ≥ 0` for `g^{app} - √M a = κ √M b`. -/
  C_b : ℝ
  hCb : 0 ≤ C_b
  /-- Local continuation threshold `κ₀ > 0`. -/
  κ₀ : ℝ
  hκ₀ : 0 < κ₀
  /-- Classical solution density `F_κ(t, x, v)` on `[0, T] × ℝ³ × ℝ³`. -/
  densityF : ℝ → ℝ → Vec3 → Vec3 → ℝ
  /-- Perturbation `g_κ(t, x, v)` in `F_κ = M + κ √M g_κ`. -/
  perturbationG : ℝ → ℝ → Vec3 → Vec3 → ℝ
  /-- Initial hydrodynamic amplitude `a₀(x, v) = u₀(x) · v + θ₀(x) e(v)`. -/
  initAmplitude : Vec3 → Vec3 → ℝ
  /-- Stopped supremum remainder norm `Y_* = sup_{0 ≤ t ≤ t₀} ‖g_κ(t) - g^{app}(t)‖_Y` up to
  first crossing of `1` (so `Y_* < 1` implies continuation all the way to `t₀ = T`). -/
  remainderNormY : ℝ → ℝ
  /-- Target error norm `sup_{t ≤ T, v} m(v)^4 ‖g_κ(t, ·, v) - √M(v) a(t, ·, v)‖_{H^s_x}` in (4.4). -/
  strongErrorNorm : ℝ → ℝ
  /-- `F_κ` is a classical solution of the rescaled Boltzmann equation (4.1) on `[0, T]`. -/
  SolvesBoltzmann : ℝ → Prop
  /-- Regularity `m^4 g_κ ∈ C([0, T], C_0(ℝ³_v, H^s_x))`. -/
  RegularityInC0Hs : ℝ → Prop
  /-- Input (damped Duhamel estimate (4.7) and `X`-energy Gronwall bound up to first crossing `t₀`):
  for `0 < κ ≤ κ₀`, `0 ≤ Y_* ≤ 1` and `Y_* ≤ C_r κ + (1/4) Y_* + C_r κ (Y_* + Y_*^2)`. -/
  dampedBootstrap :
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      0 ≤ remainderNormY κ ∧
      remainderNormY κ ≤ 1 ∧
      remainderNormY κ ≤
        C_r * κ + (1 / 4 : ℝ) * remainderNormY κ +
          C_r * κ * (remainderNormY κ + (remainderNormY κ) ^ 2)
  /-- Input (global triangle inequality conditioned on continuation `Y_* < 1` through `T`):
  splitting `g_κ - √M a = (g_κ - g^{app}) + κ √M b` on `[0, T]`. -/
  triangleToStrongError :
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → remainderNormY κ < 1 →
      strongErrorNorm κ ≤ remainderNormY κ + C_b * κ
  /-- Input (Gaussian-weighted positivity iteration and local Duhamel continuation): once the
  initial datum factor `1 + κ a₀ + (1/2) κ² a₀²` is everywhere positive and the stopped norm
  satisfies `Y_* < 1`, local continuation reaches `T` and `F_κ = M + κ √M g_κ` solves (4.1)
  classically on `[0, T]`, is everywhere nonnegative, matches initial datum (4.3), and has
  `m^4 g_κ ∈ C([0, T], C_0(ℝ³_v, H^s_x))`. -/
  continuationFromBootstrap :
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      (∀ x v : Vec3, 0 < secondOrderFactor κ (initAmplitude x v)) →
      remainderNormY κ < 1 →
      SolvesBoltzmann κ ∧
      RegularityInC0Hs κ ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ x v : Vec3,
        densityF κ t x v =
          unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * perturbationG κ t x v ∧
        0 ≤ densityF κ t x v) ∧
      (∀ x v : Vec3,
        densityF κ 0 x v = unitMaxwellian v * secondOrderFactor κ (initAmplitude x v))

/-! ### Section 5 Interface: Finite Clouds to the Whole-Space Fluctuation Field -/

/-- Explicit interface for the iterated dilute-gas (`d ↓ 0`) and expanding-volume (`R → ∞`)
limit (Section 5, Proposition 5.1), exposing both limit stages, both hydrodynamic and general
`1, v, |v|^2` test classes, and the explicit mild covariance identity (5.2). -/
structure VolumeSystem where
  /-- Time horizon `T > 0`. -/
  T : ℝ
  hT : 0 < T
  /-- Fixed small Knudsen number `κ > 0` from Theorem 4.1. -/
  κ : ℝ
  hκ : 0 < κ
  /-- Gaussian weight exponents `0 < b₀ < b₁ < γ/2` for the mild adjoint series. -/
  b₀ : ℝ
  b₁ : ℝ
  hb₀ : 0 < b₀
  hb₀₁ : b₀ < b₁
  /-- Mild-series collision constant `C_κ ≥ 0`. -/
  C_κ : ℝ
  hCκ : 0 ≤ C_κ
  /-- Cutoff radius threshold `R₀ > 0` and finite-cloud mass `m_R > 0`. -/
  R₀ : ℝ
  hR₀ : 0 < R₀
  cloudMass : ℝ → ℝ
  hCloudMassPos : ∀ R : ℝ, R₀ ≤ R → 0 < cloudMass R
  /-- Type of smooth Sobolev tests with coefficients of `1, v, |v|^2` in `⋂_k H^k(ℝ³)`
  (which includes the hydrodynamic tests `v · w + e φ / c`). -/
  InvariantTest : Type
  /-- Predicates identifying the hydrodynamic subclass `v · w + e φ / c`. -/
  IsHydroTest : InvariantTest → Prop
  /-- Initial-data covariance term `∫ F_{κ, 0} h_{0, t} k_{0, s} dx dv` in (5.2). -/
  initCovTerm : ℝ → InvariantTest → ℝ → InvariantTest → ℝ
  /-- Unscaled collision bracket integrand `∫ B F_κ(r) F_{κ,*}(r) Δh_{r,t} Δk_{r,s}` at time `r`. -/
  unscaledBracket : ℝ → ℝ → InvariantTest → ℝ → InvariantTest → ℝ
  /-- Whole-space limiting covariance `E[Z^κ_t(h) Z^κ_s(k)]`. -/
  wholeSpaceCov : ℝ → InvariantTest → ℝ → InvariantTest → ℝ
  /-- Stage 1 (`d ↓ 0` at fixed `R ≥ R₀`): joint convergence in law in `D([0, T])` of the
  normalized finite-cloud process `Z^{d, R, κ}` on a finite list `L` to continuous centered
  Gaussian `Z^{κ, R}`. -/
  FixedRDiluteLimit : ℝ → List InvariantTest → Prop
  /-- Stage 2 (`R → ∞`): joint convergence in law in `D([0, T])` of `Z^{κ, R}` on a finite
  list `L` to the continuous centered Gaussian whole-space process `Z^κ`. -/
  VolumeLimitInD : List InvariantTest → Prop
  /-- Input (Gaussian comparison + Theorem 2.1 on rescaled probability density): verified
  rescaling identities `μ = η m_R` and bracket prefactor `κ^{-2}` yield the `d ↓ 0` limit
  at every fixed `R ≥ R₀` and every finite test list `L`. -/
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
  /-- Input (dominated convergence of mild adjoint series + Gaussian fourth-moment tightness):
  summability of the uniform series majorant `(C_κ T)^n / n! * (1 + √(n / (b₁ - b₀)))^n` and
  all fixed-`R` kinetic limits yield the `R → ∞` convergence in `D([0, T])` to `Z^κ` with
  explicit mild covariance (5.2). -/
  volumeLimitFromSeries :
    (∀ R : ℝ, R₀ ≤ R → ∀ L : List InvariantTest, FixedRDiluteLimit R L) →
    Summable (fun n : ℕ =>
      (C_κ * T) ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / (b₁ - b₀))) ^ n) →
    (∀ L : List InvariantTest, VolumeLimitInD L) ∧
    (∀ t s : ℝ, 0 ≤ t → t ≤ T → 0 ≤ s → s ≤ T →
      ∀ h k : InvariantTest,
        wholeSpaceCov t h s k =
          initCovTerm t h s k +
          ∫ r in Set.Icc (0 : ℝ) (min t s),
            (1 / (2 * κ ^ 2)) * unscaledBracket r t h s k)

/-! ### Section 6 Interface: Diffusive Limit and Optimal Path Coupling Error -/

/-- Explicit interface for the two-weight adjoint energy estimate (Lemma 6.2), the diffusive limit
to Landau-Lifshitz Navier-Stokes-Fourier fluctuations (Theorem 6.1(a)), and the sharp
`κ √(log(1/κ))` optimal path coupling error over arbitrary couplings (Theorem 6.1(b)).
Separates `BracketTest` (`h ∈ V_ϖ`, time-indexed bracket `C^κ_s(h, h)`) from `EnergyTest`
(`f ∈ X`, uniform field variance `sup_{t ≤ T} E|Z^κ_t(f)|²`). -/
structure FluidSystem where
  /-- Time horizon `T > 0`. -/
  T : ℝ
  hT : 0 < T
  /-- Kinematic viscosity `ν > 0` and thermal diffusivity `D > 0` from Lemma 3.1. -/
  ν : ℝ
  D : ℝ
  hν : 0 < ν
  hD : 0 < D
  /-- Coercivity constant `b > 0` and error constant `C_coer ≥ 0` in (6.11). -/
  b_coer : ℝ
  C_coer : ℝ
  hb_coer : 0 < b_coer
  hC_coer : 0 ≤ C_coer
  /-- Small-`κ` threshold `κ₁ > 0` for energy, adjoint, and coupling bounds. -/
  κ₁ : ℝ
  hκ₁ : 0 < κ₁
  /-- Type of backward adjoint data `(h_t, R)` on `[0, t]` (`0 < t ≤ T`). -/
  AdjointData : Type
  /-- Type of test functions `h ∈ V_ϖ` for the instantaneous collision bracket `C^κ_s(h, h)`. -/
  BracketTest : Type
  /-- Type of test functions `f ∈ X` for the uniform field variance `sup_{t ≤ T} E|Z^κ_t(f)|²`. -/
  EnergyTest : Type
  /-- Type of finite lists of Schwartz vector/scalar test pairs `(w, φ)` tested via `H(P w, φ)`. -/
  SchwartzTestList : Type
  /-- Terminal `H_M^1` and `Q`-projected `H_ϖ` squared norms of `h_t`. -/
  termHM1Sq : AdjointData → ℝ
  termQHvarpiSq : AdjointData → ℝ
  /-- Time-integrated projected source `∫_0^t ‖P R‖_{H_M^1}^2 ds` in (6.8). -/
  intSourcePR : AdjointData → ℝ
  /-- Time-integrated complementary source `∫_0^t (‖Q R‖_{(V_M')^1}^2 + ‖Q R‖_{V_ϖ'}^2) ds` in (6.8). -/
  intSourceQR : AdjointData → ℝ
  /-- Solution supremum energy `sup_{0 ≤ s ≤ t} E_δ(h_s)` and dissipation `∫_0^t D_δ(h_s) ds`. -/
  solSupEnergy : ℝ → ℝ → AdjointData → ℝ
  solIntDiss : ℝ → ℝ → AdjointData → ℝ
  /-- Existence and uniqueness of the energy solution in `C_s X` with `∫ D_δ(h_s) < ∞`. -/
  HasUniqueEnergySol : ℝ → ℝ → AdjointData → Prop
  /-- Time-indexed instantaneous bracket `C^κ_s(h, h)` (`0 ≤ s ≤ T`) and `‖Q h‖_{V_ϖ}^2` for `h ∈ V_ϖ`. -/
  bracketVal : ℝ → ℝ → BracketTest → ℝ
  qVvarpiSq : BracketTest → ℝ
  /-- Uniform field variance `sup_{t ≤ T} E|Z^κ_t(f)|^2` and two-weight norms for `f ∈ X`. -/
  fieldVarSup : ℝ → EnergyTest → ℝ
  testHM1Sq : EnergyTest → ℝ
  testQHvarpiSq : EnergyTest → ℝ
  /-- Limiting initial white-noise intensities for Leray-projected velocity and temperature. -/
  limitInitVelIntensity : ℝ
  limitInitTempIntensity : ℝ
  /-- Limiting space-time flux noise covariance densities for stress `S_{ij}, S_{kl}` and
  heat flux `J_i, J_j`. -/
  limitStressNoiseCov : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ
  limitHeatFluxNoiseCov : Fin 3 → Fin 3 → ℝ
  /-- Law convergence of `Y^κ = (U^κ, Θ^κ)` in `C([0, T], H_{-10})` as `κ ↓ 0` (hence jointly on
  every finite Schwartz test list `L`) to the centered Gaussian mild solution `Y = (U, Θ)` of
  (6.3)-(6.4) with independent initial white noises and mutually independent flux noises `S, J`. -/
  ConvergesInCH10ToNSF : Prop
  JointSchwartzConvergence : SchwartzTestList → Prop
  InitialAndFluxNoisesIndependent : Prop
  /-- Type of arbitrary (not necessarily jointly Gaussian) couplings of `(Y^κ, Y)` at scale `κ`. -/
  Coupling : ℝ → Type
  /-- Root mean square uniform path error `(E sup_{t ≤ T} ‖Y^κ_t - Y_t‖_{-10}^2)^{1/2}`
  (expectation outside the path supremum). -/
  couplingError : ∀ κ : ℝ, Coupling κ → ℝ
  hCouplingErrorNonneg : ∀ κ : ℝ, ∀ π : Coupling κ, 0 ≤ couplingError κ π
  /-- Explicit shared isonormal coupling `π_κ^{iso}` constructed in Section 6.5. -/
  isoCoupling : ∀ κ : ℝ, Coupling κ
  /-- Per-mode Hermite mean-square supremum error `E sup_{t ≤ T} |Y^κ_{t, j} - Y_{t, j}|^2`. -/
  isoModeErrSq : ℝ → (Fin 3 → ℕ) → ℝ
  hIsoModeErrNonneg : ∀ κ : ℝ, ∀ j : Fin 3 → ℕ, 0 ≤ isoModeErrSq κ j
  /-- Expected absolute maximum increment `E D_ℓ(X)` of the limiting ground temperature mode
  `X = Θ(ψ₀)` and `E D_ℓ(X^κ)` of `X^κ = Θ^κ(ψ₀)` on `m₀ = ⌊T / ℓ⌋` intervals of length `ℓ`. -/
  fluidMaxInc : ℝ → ℝ
  kineticMaxInc : ℝ → ℝ → ℝ
  /-- Input (Section 6.1): choosing `δ > 0` with `δ C_coer ≤ b_coer / 2` absorbs the negative
  error in (6.11), closing the explicit two-weight energy inequality (6.8), Hilbert-triple
  solvability, and the bracket and field variance bounds (6.9). -/
  energyClosureFromAbsorption :
    ∀ δ : ℝ, 0 < δ → δ * C_coer ≤ b_coer / 2 →
      ∃ C_T C_br κ_e : ℝ, 0 < C_T ∧ 0 < C_br ∧ 0 < κ_e ∧ κ_e ≤ κ₁ ∧
        ∀ κ : ℝ, 0 < κ → κ ≤ κ_e →
          (∀ d : AdjointData,
            HasUniqueEnergySol δ κ d ∧
            solSupEnergy δ κ d + (κ ^ 2)⁻¹ * solIntDiss δ κ d ≤
              C_T * ((termHM1Sq d + δ * termQHvarpiSq d) +
                intSourcePR d + κ ^ 2 * intSourceQR d)) ∧
          (∀ s : ℝ, 0 ≤ s → s ≤ T → ∀ h : BracketTest,
            bracketVal κ s h ≤ C_br * (κ ^ 2)⁻¹ * qVvarpiSq h) ∧
          (∀ f : EnergyTest, fieldVarSup κ f ≤ C_T * (testHM1Sq f + δ * testQHvarpiSq f))
  /-- Input (Sections 6.2-6.4): combining Lemma 6.2, the fluctuation-dissipation factor `2` with
  equilibrium thermal intensity `1/c = 2/5` and flux intensity `2D/c = 4D/5`, and BOTH short
  (`ℓ ≤ κ²`) and long (`κ² ≤ ℓ ≤ T`) increment matching bounds yields convergence in
  `C([0, T], H_{-10})` (and on every finite Schwartz list) to the unique mild Gaussian solution
  of (6.3)-(6.4) with exact independent initial and flux noise covariances. -/
  convergenceFromEnergyAndTightness :
    (∃ δ C_T C_br κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < C_br ∧ 0 < κ_e ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_e →
        (∀ d : AdjointData,
          HasUniqueEnergySol δ κ d ∧
          solSupEnergy δ κ d + (κ ^ 2)⁻¹ * solIntDiss δ κ d ≤
            C_T * ((termHM1Sq d + δ * termQHvarpiSq d) +
              intSourcePR d + κ ^ 2 * intSourceQR d)) ∧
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
  /-- Input (Section 6.5, (6.2)): the squared `H_{-10}` error of the isonormal coupling is bounded
  by the weighted Hermite sum `∑' j, (1 + |j|)^{-10} E sup_{t ≤ T} |Y^κ_{t,j} - Y_{t,j}|^2`. -/
  isoNormBoundByHermiteSum :
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
      (couplingError κ (isoCoupling κ)) ^ 2 ≤
        ∑' j : Fin 3 → ℕ, hermiteWeight10 j * isoModeErrSq κ j
  /-- Input (Section 6.5 dyadic chaining + Hermite differentiation `N_5 ≤ C (1 + |j|)^{5/2}`):
  each mode `j ∈ ℕ₀³` has squared supremum error bounded by
  `C_mode² (1 + |j|)^5 κ² log(1/κ)` for small `κ ≤ κ_u ≤ κ₁`. -/
  isoModeDyadicBound :
    ∃ C_mode κ_u : ℝ, 0 < C_mode ∧ 0 < κ_u ∧ κ_u ≤ κ₁ ∧ κ_u ≤ (2 : ℝ)⁻¹ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_u → ∀ j : Fin 3 → ℕ,
        isoModeErrSq κ j ≤
          C_mode ^ 2 * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ)) *
            κ ^ 2 * Real.log (1 / κ)
  /-- Marginal lower-bound constants for `X = Θ(ψ₀)` and upper-bound constant for `X^κ = Θ^κ(ψ₀)`
  on `m₀ = ⌊T / ℓ⌋` disjoint intervals of length `ℓ = α κ²` (Section 6.5, (6.18)). -/
  c_bm : ℝ
  C_rem : ℝ
  C_kin : ℝ
  hc_bm : 0 < c_bm
  hC_rem : 0 ≤ C_rem
  hC_kin : 0 ≤ C_kin
  /-- Input (Section 6.5): for any coupling `π` (not necessarily Gaussian), the ground mode
  weight `(1 + |0|)^{-10} = 1` gives `E D_ℓ(X) - E D_ℓ(X^κ) ≤ 2 couplingError κ π`. -/
  marginalToCoupling :
    ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ T →
      ∀ π : Coupling κ,
        fluidMaxInc ℓ - kineticMaxInc κ ℓ ≤ 2 * couplingError κ π
  /-- Input (Section 6.5): independent Brownian increments plus `O(ℓ)` remainder and `O(ℓ/κ)`
  kinetic increments yield the marginal bounds on `m₀ = ⌊T / ℓ⌋` intervals when `κ ≤ κ₁` and
  `4 ℓ ≤ T`. -/
  marginalMaxBounds :
    ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
      let m₀ : ℝ := (Nat.floor (T / ℓ) : ℝ)
      fluidMaxInc ℓ ≥ (c_bm * Real.sqrt ℓ - C_rem * ℓ) * Real.sqrt (Real.log m₀) ∧
      kineticMaxInc κ ℓ ≤ (C_kin * (ℓ / κ)) * Real.sqrt (Real.log m₀)

/-! ### Section 7 Interface: Giant Temperature Fluctuations in the Bulk -/

/-- Explicit interface for the bulk temperature-gradient limits (Section 7, Theorem 7.1 and
Corollary 7.2) after the cloud cutoff `R` has been removed and the fluid limit Theorem 6.1
has been taken. Separates response-integral errors, projected velocity covariance * heat factors,
tightness, and rescaled second-moment convergence from the deduced path limits, spectral formulas,
and asymptotic `√t` growth. -/
structure BulkSystem where
  /-- Thermal diffusivity `D > 0` and kinematic viscosity `ν > 0`. -/
  D : ℝ
  ν : ℝ
  hD : 0 < D
  hν : 0 < ν
  /-- Nonzero constant macroscopic temperature gradient `g = ∇b(0) ≠ 0`. -/
  g : Vec3
  hg : normSq3 g ≠ 0
  /-- Diffusive-age gradient `g_α = (e^{D α Δ_x} ∇b)(0)` for `α ≥ 0` (may vanish at finite `α > 0`). -/
  g_alpha : ℝ → Vec3
  /-- At age `α = 0`, `g_0 = g`. -/
  g_alpha_zero : g_alpha 0 = g
  /-- Type of Schwartz spatial temperature test functions `φ`. -/
  Test : Type
  /-- Spatial integral `∫ φ(x) dx` of a test function. -/
  testIntegral : Test → ℝ
  /-- Equilibrium thermal variance `‖φ‖₂² / c ≥ 0` (constant in time). -/
  eqVariance : Test → ℝ
  hEqVarNonneg : ∀ φ : Test, 0 ≤ eqVariance φ
  /-- Excess temperature variance `Var(X_t(φ))` in the constant-gradient limit at time `t ≥ 0`. -/
  excessVariance : Test → ℝ → ℝ
  /-- Full temperature variance `Var(Θ_t(φ)) = eqVariance φ + excessVariance φ t` (independence
  of equilibrium and excess fields). -/
  fullVariance : Test → ℝ → ℝ
  hFullVarSplit : ∀ φ : Test, ∀ t : ℝ, 0 ≤ t → fullVariance φ t = eqVariance φ + excessVariance φ t
  /-- Asymptotic variance constant `C_g > 0` (variance of the common response at `t = 1`). -/
  C_g : ℝ
  hCg_pos : 0 < C_g
  /-- Transient response error `sup_{t ≤ T₀} ‖X^{R₀}_t(φ) - X_t(φ)‖_{L²(Ω)}` as `R₀ → ∞`. -/
  transientResponseErr : Test → ℝ → ℝ
  /-- Late-time shifted response error on mean-zero tests along `(R₀, t₀)` with `t₀ / R₀² → α`. -/
  shiftedResponseErr : Test → ℝ → ℝ → ℝ → ℝ
  /-- Transient excess spectral density `S^{ex}_{t, s}(k)` for `k ≠ 0`. -/
  transientDensity : Vec3 → ℝ → ℝ → ℝ
  /-- Stationary equal-time excess spectral density `S^{ex}(k)` for gradient `g'` and `k ≠ 0`. -/
  stationaryDensity : Vec3 → Vec3 → ℝ
  /-- Stationary space-time excess spectral density `S^{ex}(k, ω)` for gradient `g'` and `k ≠ 0`. -/
  spaceTimeDensity : Vec3 → Vec3 → ℝ → ℝ
  /-- Velocity time-Fourier multiplier `2 ν q / (ω² + ν² q²)` and causal heat modulus squared
  `(ω² + D² q²)^{-1}` whose product times `|P_k g'|²` yields the space-time spectrum. -/
  velTimeMultiplier : ℝ → ℝ → ℝ
  heatModulusSq : ℝ → ℝ → ℝ
  /-- Joint continuous-path convergence on bounded intervals as `R₀ → ∞` for a finite list `L`. -/
  TransientPathConvergence : List Test → Prop
  /-- Tightness of the transient family `(U, Θ^{R₀})` on bounded intervals. -/
  TransientTight : List Test → Prop
  /-- Stationary late-time continuous-path limit on a finite list `L` of mean-zero tests. -/
  StationaryLimitMeanZero : List Test → Prop
  /-- Simultaneous late-time stationary limit along `R₀, t₀ → ∞`, `t₀ / R₀² → α ≥ 0` on `L`. -/
  DiagonalStationaryLimit : ℝ → List Test → Prop
  /-- Tightness of the shifted late-time family on mean-zero tests. -/
  ShiftedTight : List Test → Prop
  /-- Non-existence of a stationary thermal law for test `φ`. -/
  NoStationaryLaw : Test → Prop
  /-- Finite-dimensional convergence of `A₀^{-1/4} Θ_{A₀ t}(φ)` on a finite list `L` (including
  mixed lists and integral-zero tests) to `-(∫ φ) * commonResponse t` using one common stationary
  velocity law and the negative sign. -/
  RescaledFddConverges : List Test → Prop
  /-- Path tightness of `A₀^{-1/4} Θ_{A₀ t}(φ)` on bounded intervals from Gaussian eighth moments
  and `O(h^{1/4})` increment bounds. -/
  RescaledPathTight : List Test → Prop
  /-- Joint continuous-path convergence of `A₀^{-1/4} Θ_{A₀ t}(φ)` on `L` to
  `-(∫ φ) ∫_0^t U_{t-r}(g p_{Dr}) dr` with one common stationary velocity `U`. -/
  JointParabolicPathLimit : List Test → Prop
  /-- Input (dominated convergence in (7.3)): transient response error vanishes as `R₀ → ∞`. -/
  transientErrVanishes : ∀ φ : Test, Tendsto (transientResponseErr φ) atTop (nhds 0)
  /-- Input: transient path tightness on bounded intervals. -/
  transientTight : ∀ L : List Test, TransientTight L
  /-- Input: vanishing response error + tightness yield joint path convergence as `R₀ → ∞`. -/
  transientFromErrAndTight :
    ∀ L : List Test,
      (∀ φ ∈ L, Tendsto (transientResponseErr φ) atTop (nhds 0)) →
      TransientTight L →
      TransientPathConvergence L
  /-- Input (velocity covariance `P_k exp(-ν q |(t - r) - (s - r')|)` paired with heat factors
  `exp(-D q r)` and `exp(-D q r')` in (7.3)): the transient excess spectral density at `k ≠ 0`
  is the double integral of the projected velocity covariance times the two heat factors.
  The displayed formula (7.1) is deduced in Lean by factoring `|P_k g|²` and combining exponents. -/
  transientFromVelAndHeat :
    ∀ k : Vec3, normSq3 k ≠ 0 → ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      transientDensity k t s =
        ∫ r in Set.Icc (0 : ℝ) t, ∫ r' in Set.Icc (0 : ℝ) s,
          (normSq3 (transverseProj k g) * Real.exp (-(ν * normSq3 k * |(t - r) - (s - r')|))) *
            (Real.exp (-(D * normSq3 k * r)) * Real.exp (-(D * normSq3 k * r')))
  /-- Input: for every mean-zero test (`testIntegral φ = 0`) and `α ≥ 0`, along sequences
  `R₀, t₀ → ∞` with `t₀ / R₀² → α`, the shifted response error vanishes. -/
  shiftedErrVanishes :
    ∀ φ : Test, testIntegral φ = 0 → ∀ α : ℝ, 0 ≤ α →
      ∀ Rseq tseq : ℕ → ℝ,
        Tendsto Rseq atTop atTop →
        Tendsto tseq atTop atTop →
        Tendsto (fun n => tseq n / (Rseq n) ^ 2) atTop (nhds α) →
        Tendsto (fun n => shiftedResponseErr φ (Rseq n) (tseq n) α) atTop (nhds 0)
  /-- Input: shifted path tightness on any finite list of mean-zero tests. -/
  shiftedTight : ∀ L : List Test, (∀ φ ∈ L, testIntegral φ = 0) → ShiftedTight L
  /-- Input: vanishing shifted response error + tightness yield the simultaneous diagonal limit
  along `t₀ / R₀² → α ≥ 0`. -/
  diagonalLimitFromErrAndTight :
    ∀ α : ℝ, 0 ≤ α → ∀ L : List Test, (∀ φ ∈ L, testIntegral φ = 0) →
      (∀ φ ∈ L, ∀ Rseq tseq : ℕ → ℝ,
        Tendsto Rseq atTop atTop →
        Tendsto tseq atTop atTop →
        Tendsto (fun n => tseq n / (Rseq n) ^ 2) atTop (nhds α) →
        Tendsto (fun n => shiftedResponseErr φ (Rseq n) (tseq n) α) atTop (nhds 0)) →
      ShiftedTight L →
      DiagonalStationaryLimit α L
  /-- Input: combining fixed-window transient convergence (`R₀ → ∞`) and the `α = 0` late-time
  mean-zero limit yields the iterated stationary limit on mean-zero tests. -/
  stationaryFromTransientAndDiagonalZero :
    ∀ L : List Test, (∀ φ ∈ L, testIntegral φ = 0) →
      TransientPathConvergence L →
      DiagonalStationaryLimit 0 L →
      StationaryLimitMeanZero L
  /-- Input (Section 7 Fourier transform of `e^{-ν q |r|}` and causal heat multiplier `(D q + i ω)^{-1}`):
  equal-time density is `|P_k g'|² * stationaryEqualTimeKernel D ν |k|²` and space-time density is
  `|P_k g'|² * velTimeMultiplier |k|² ω * heatModulusSq |k|² ω`. -/
  stationaryKernelRep :
    ∀ g' k : Vec3, normSq3 k ≠ 0 →
      stationaryDensity g' k =
        normSq3 (transverseProj k g') * stationaryEqualTimeKernel D ν (normSq3 k)
  spaceTimeMultiplierRep :
    ∀ g' k : Vec3, ∀ ω : ℝ, normSq3 k ≠ 0 →
      velTimeMultiplier (normSq3 k) ω = 2 * ν * normSq3 k / (ω ^ 2 + (ν * normSq3 k) ^ 2) ∧
      heatModulusSq (normSq3 k) ω = (ω ^ 2 + (D * normSq3 k) ^ 2)⁻¹ ∧
      spaceTimeDensity g' k ω =
        normSq3 (transverseProj k g') * velTimeMultiplier (normSq3 k) ω * heatModulusSq (normSq3 k) ω
  /-- Input (Corollary 7.2): rescaled excess variance converges to `C_g (∫ φ)²` after dividing
  by `√t` as `t → ∞`, for every Schwartz test `φ`. -/
  rescaledExcessVarianceLimit :
    ∀ φ : Test,
      Tendsto (fun t : ℝ => excessVariance φ t / Real.sqrt t) atTop (nhds (C_g * (testIntegral φ) ^ 2))
  /-- Input (centered Gaussianity): if `Var(Θ_t(φ)) → +∞` as `t → ∞`, then the centered Gaussian
  laws `Θ_t(φ)` fail to be tight and have no stationary limit. -/
  unboundedVarianceNoStationary :
    ∀ φ : Test,
      Tendsto (fullVariance φ) atTop atTop → NoStationaryLaw φ
  /-- Input (Corollary 7.2): parabolic scaling of the common stationary velocity law yields
  finite-dimensional convergence and Gaussian eighth-moment path tightness on every finite list
  `L` of Schwartz tests (including mixed and integral-zero lists). -/
  rescaledFdd : ∀ L : List Test, RescaledFddConverges L
  rescaledTight : ∀ L : List Test, RescaledPathTight L
  parabolicLimitFromFddAndTight :
    ∀ L : List Test, RescaledFddConverges L → RescaledPathTight L → JointParabolicPathLimit L

end HardSphereFluctuations
