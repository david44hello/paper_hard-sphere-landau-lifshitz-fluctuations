-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Basic
import HardSphereFluctuations.Proofs.CarlemanAndSpeed
import HardSphereFluctuations.Proofs.CarlemanCompact
import HardSphereFluctuations.Proofs.KineticAndVolume
import HardSphereFluctuations.Proofs.OperatorAndBackground
import HardSphereFluctuations.Proofs.CollisionInvariantsAndOperators
import HardSphereFluctuations.Proofs.ConcreteCollisionSystem
import HardSphereFluctuations.Proofs.CarlemanCollisionIdentity
import HardSphereFluctuations.Proofs.ConcreteCollisionRealization
import HardSphereFluctuations.Proofs.GaussianCoupling
import HardSphereFluctuations.Proofs.FluidAndCoupling
import HardSphereFluctuations.Proofs.GaussianPathRealization
import HardSphereFluctuations.Proofs.EquilibriumGroundMode
import HardSphereFluctuations.Proofs.EquilibriumFluidField
import HardSphereFluctuations.Proofs.BulkHeatAndPath
import HardSphereFluctuations.Proofs.BulkSpectra
import HardSphereFluctuations.Proofs.BulkSpatialFourier
import HardSphereFluctuations.Proofs.BulkGaussianResponse
import HardSphereFluctuations.Proofs.BulkFiniteScaleField
import HardSphereFluctuations.Proofs.BulkVelocityHeatIntegral
import HardSphereFluctuations.Proofs.Witnesses

@[expose] public section

/-!
# Theorems for Sections 2 to 7

The file holds three kinds of theorems.

1. Theorems about explicit objects: the linearized operator of Section 3 (Lemma 3.1), Gaussian moments, collision
   identities, Gaussian estimates, and the heat kernel and spectral integrals of Section 7.
2. Theorems that take a record `KineticSystem`, `CollisionOperatorSystem`, `VolumeSystem` or `FluidSystem`. The
   records are abstract: they hold data and laws, and the laws do not say that the data are those of the gas. The
   theorems are abstract forms of theorems of the paper. The direct theorems are in `Paper/KineticTheorem.lean`,
   `VolumeTheorem.lean`, `EnergyComplete.lean` and `FluctuationTheorem.lean`. For Lemma 3.1 they are in this file.
3. Examples: Gaussian fields and paths on the product space `(ℕ → ℝ, N(0, 1)^ℕ)`.

[O] is the reference "Hard-sphere fluctuations on the regular Boltzmann lifespan". `N` is the span of the collision
invariants `1, v₁, v₂, v₃, e`. The functions `invBasis i` are an orthonormal basis of `N` in `L²(M)`. `K_b` is the
kernel `carlemanKernel b` of (3.3). An operator on `L²(M^b)` is written on `L²(ℝ³)` with the map `h ↦ M^{b/2} h`.
-/

namespace HardSphereFluctuations

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 2: Kinetic Process on the Regular Boltzmann Lifespan -/

/-- Abstract form of Theorem 2.1. For every record `K` the proposition `K.TrueConvergesInJ1` holds, which stands for the
convergence of `ζ^ε(Ψ)` in `D([0, T], H)`. On `[0, T]` the covariance `K.limitJointCov` of the limit is equal to
`K.openAICov223`, which stands for [O, (2.23)]. The theorem for the hard-sphere gas is `kinetic_process_limit` in
`Paper/KineticTheorem.lean`. -/
theorem kin_main (K : KineticSystem) :
    K.TrueConvergesInJ1 ∧
    ∀ t s : ℝ, 0 ≤ t → t ≤ K.T → 0 ≤ s → s ≤ K.T →
      ∀ φ ψ : K.AdmissibleTest, K.limitJointCov t φ s ψ = K.openAICov223 t φ s ψ :=
  Proofs.kin_main_proof K

/-- Abstract form of Lemma 2.2, the bounds (2.3), for the measures of a record `K`. For `1 ≤ r ≤ 4`, `d ≥ 0`, `A > 0` and
small `ε` the unmarked variation is at most `C (ε²)^{r-1}` and the marked one at most `C (ε²)^{r-1} (w - u + ε^A)`.
The constants depend on neither the interval `(u, w]` nor the observation times. The theorem for the hard-sphere gas is
`marked_cumulant_bounds` in `Paper/KineticTheorem.lean`. -/
theorem kin_mark (K : KineticSystem)
    (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (d A : ℝ) (hd : 0 ≤ d) (hA : 0 < A) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ ts : K.ObsTimes, ∀ u w ε : ℝ,
        0 ≤ u → u ≤ w → w ≤ K.T → 0 < ε → ε ≤ ε₀ →
        K.cumulantVar r d ts ε ≤ C * (ε ^ 2) ^ (r - 1) ∧
        K.markedCumulantVar r d ts u w ε ≤ C * (ε ^ 2) ^ (r - 1) * ((w - u) + ε ^ A) :=
  Proofs.kin_mark_proof K r hr1 hr4 d A hd hA

/-- Remark 2.3, arithmetic for the connection count (15.8) in version 4 of the paper of Deng, Hani and Ma. If
`κ > 3/20`, `m > 2 (10⁵ + 100/δ) (1 + 2B) κ` and `S ≤ (1 + 2B) κ`, the three displayed inequalities hold. In particular
the gain `δ (m/2 - 10⁵ S) / 10 - 2 S` stays above `6/5`. -/
theorem dhm_v4_connection_count_threshold
    (δ B κ m S : ℝ)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hκ : (3 / 20 : ℝ) < κ)
    (hm : 2 * (100000 + 100 / δ) * (1 + 2 * B) * κ < m)
    (hS : S ≤ (1 + 2 * B) * κ) :
    (6 / 5 : ℝ) < 8 * (1 + 2 * B) * κ ∧
    8 * (1 + 2 * B) * κ ≤ 10 * (1 + 2 * B) * κ - 2 * S ∧
    10 * (1 + 2 * B) * κ - 2 * S < δ * ((m / 2 - 100000 * S) / 10) - 2 * S :=
  Proofs.dhm_v4_connection_count_threshold_proof δ B κ m S hδ hB hκ hm hS

/-- Remark 2.3, arithmetic for the Gaussian exponents (14.29) in version 4 of the paper of Deng, Hani and Ma. If the
outgoing energy and the remainder energy are each at most the incoming energy, the exponent `β/(80L) > 0` on both costs
at most `β/(40L)` times the incoming energy. -/
theorem dhm_v4_gaussian_exponent_allocation
    (β L E_in E_out E_rem : ℝ)
    (hβ : 0 < β) (hL : 0 < L)
    (hOut : E_out ≤ E_in) (hRem : E_rem ≤ E_in) :
    0 < β / (80 * L) ∧
    (β / (80 * L)) * E_out + (β / (80 * L)) * E_rem ≤ (β / (40 * L)) * E_in :=
  Proofs.dhm_v4_gaussian_exponent_allocation_proof β L E_in E_out E_rem hβ hL hOut hRem

/-- Section 2.1, identities for (2.5). If the positions are moved back by `s v` and the times forward by `s`, the straight
flights stay the same. The relative intercept changes by `-s (v_j - v_k)`, and the distance of the two particles
stays the same. The times `τ` with `t₀ + τ ∈ (u, w]` form the interval `(u - t₀, w - t₀]` of length `w - u`. -/
theorem affine_time_shift_invariance
    (x_j x_k v_j v_k : Vec3) (t s t₀ u w : ℝ) (huw : u ≤ w) :
    add3 (sub3 x_j (smul3 s v_j)) (smul3 (t + s) v_j) = add3 x_j (smul3 t v_j) ∧
    sub3 (sub3 x_j (smul3 s v_j)) (sub3 x_k (smul3 s v_k)) =
      sub3 (sub3 x_j x_k) (smul3 s (sub3 v_j v_k)) ∧
    normSq3 (sub3 (add3 (sub3 x_j (smul3 s v_j)) (smul3 (t + s) v_j))
                  (add3 (sub3 x_k (smul3 s v_k)) (smul3 (t + s) v_k))) =
      normSq3 (sub3 (add3 x_j (smul3 t v_j)) (add3 x_k (smul3 t v_k))) ∧
    {τ : ℝ | u < t₀ + τ ∧ t₀ + τ ≤ w} = Set.Ioc (u - t₀) (w - t₀) ∧
    (w - t₀) - (u - t₀) = w - u :=
  Proofs.affine_time_shift_invariance_proof x_j x_k v_j v_k t s t₀ u w huw

/-- Section 2.1. On a relative straight flight `x₀ + t v` there is at most one incoming contact: at most one `t` with
`|x₀ + t v| = |ε|` and `(x₀ + t v) · v < 0`. -/
theorem affine_redundant_contact_unique
    (x₀ v : Vec3) (ε t₁ t₂ : ℝ)
    (h1 : normSq3 (add3 x₀ (smul3 t₁ v)) = ε ^ 2)
    (hin1 : dot3 (add3 x₀ (smul3 t₁ v)) v < 0)
    (h2 : normSq3 (add3 x₀ (smul3 t₂ v)) = ε ^ 2)
    (hin2 : dot3 (add3 x₀ (smul3 t₂ v)) v < 0) :
    t₁ = t₂ :=
  Proofs.affine_redundant_contact_unique_proof x₀ v ε t₁ t₂ h1 hin1 h2 hin2

/-- Section 2.1, ratios of boundary to volume for Lemma 2.2. The ordered time simplex of dimension `k` has the ratio `k / τ`,
and the ball of radius `R ε` has the ratio `3 |w| / (4 R ε)`. For `p ≥ 1` links and `ε ≤ 1` the factor `ε^p` cancels the
`ε⁻¹` of the sum of these ratios. -/
theorem incoming_boundary_volume_ratio
    (τ R ε : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {m p : ℕ} (a : Fin m → ℕ) (relVel : Fin p → Vec3) :
    (∀ k : ℕ, 1 ≤ k →
      (τ ^ (k - 1) / ((k - 1).factorial : ℝ)) / (τ ^ k / (k.factorial : ℝ)) = (k : ℝ) / τ) ∧
    (∀ w : Vec3,
      (Real.pi * (R * ε) ^ 2 * norm3 w) / ((4 / 3 : ℝ) * Real.pi * (R * ε) ^ 3) =
        3 * norm3 w / (4 * R * ε)) ∧
    (1 ≤ p →
      ε ^ p * incomingBoundaryWeightRatio τ R ε a relVel ≤
        (∑ i : Fin m, (a i : ℝ) / τ) + ∑ j : Fin p, 3 * norm3 (relVel j) / (4 * R)) :=
  Proofs.incoming_boundary_volume_ratio_proof τ R ε hτ hR hε hε1 a relVel

/-- Section 2.1, the tail behind (2.4). Let `μ = ε⁻²` and let `Y ≥ 0` have the exponential moment
`E exp(a Y) ≤ exp(r μ Λ)` for `0 < ε ≤ 1`. If `C₀² ≥ (2 r Λ + 2) / a`, then
`∫_{Y > C₀² μ} (1 + Y)^m dP_ε ≤ C (ε²)^{r-1} ε^A` for `0 < ε ≤ 1`, with `C` independent of `ε`. -/
theorem speed_cutoff_tail_from_exp_moment
    {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω)
    (Y : ℝ → Ω → ℝ)
    (r m : ℕ) (a Lam A C₀ : ℝ)
    (ha : 0 < a) (hLam : 0 ≤ Lam) (hA : 0 < A)
    (hC₀ : (2 * (r : ℝ) * Lam + 2) / a ≤ C₀ ^ 2)
    (hY_nonneg : ∀ ε : ℝ, 0 < ε → ∀ ω : Ω, 0 ≤ Y ε ω)
    (hY_meas : ∀ ε : ℝ, 0 < ε → Measurable (Y ε))
    (hExpInt : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun ω => Real.exp (a * Y ε ω)) (P ε))
    (hExpBound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫ ω, Real.exp (a * Y ε ω) ∂(P ε)) ≤ Real.exp ((r : ℝ) * (ε ^ 2)⁻¹ * Lam)) :
    ∃ C_cut : ℝ, 0 < C_cut ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let μ := (ε ^ 2)⁻¹
        (∫ ω in {ω | C₀ ^ 2 * μ < Y ε ω}, (1 + Y ε ω) ^ m ∂(P ε)) ≤
          C_cut * (ε ^ 2) ^ (r - 1) * ε ^ A :=
  Proofs.speed_cutoff_tail_from_exp_moment_proof
    P Y r m a Lam A C₀ ha hLam hA hC₀ hY_nonneg hY_meas hExpInt hExpBound

/-- Section 2.1, two inequalities for (2.4) with `μ = ε⁻²`. If `A_tr ≥ A + 2(r - 1) + r d` and `0 < ε ≤ 1`, then
`μ^{r d / 2} ε^{A_tr} ≤ (ε²)^{r-1} ε^A`; this is the choice of the accuracy in [O, Theorem 4.9]. The indicator of
`Y > C₀² μ` is at most `exp(-a C₀² μ) exp(a Y)`. -/
theorem truncation_power_and_speed_cutoff
    (r : ℕ) (hr1 : 1 ≤ r) (d A A_tr ε a C₀ Y : ℝ)
    (hd : 0 ≤ d) (hAtr : A + 2 * ((r - 1 : ℕ) : ℝ) + (r : ℝ) * d ≤ A_tr)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : 0 < a) (hY : 0 ≤ Y) :
    let μ := (ε ^ 2)⁻¹
    μ ^ (((r : ℝ) * d) / 2) * ε ^ A_tr ≤ (ε ^ 2) ^ (r - 1) * ε ^ A ∧
    (if C₀ ^ 2 * μ < Y then (1 : ℝ) else 0) ≤ Real.exp (-(a * C₀ ^ 2 * μ)) * Real.exp (a * Y) :=
  Proofs.truncation_power_and_speed_cutoff_proof r hr1 d A A_tr ε a C₀ Y hd hAtr hε hε1 ha hY

/-- Section 2.1. If `∑_j |v_j|² ≤ P`, then `∑_{j < k} |v_j - v_k| ≤ n^{3/2} √P`. -/
theorem pair_speed_sum_bound
    (n : ℕ) (v : Fin n → Vec3) (P : ℝ)
    (hP : ∑ j : Fin n, normSq3 (v j) ≤ P) :
    (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (sub3 (v j) (v k)) else 0) ≤
      (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt P :=
  Proofs.pair_speed_sum_bound_proof n v P hP

/-- Section 2.2, used for (2.8). If `h ≥ c₀ / μ`, then `μ⁻² (μ h + (μ h)²) ≤ (1 + c₀⁻¹) h²`. -/
theorem fourth_moment_regime_bound
    (μ c₀ h : ℝ) (hμ : 0 < μ) (hc₀ : 0 < c₀) (hh : c₀ / μ ≤ h) :
    μ⁻¹ ^ 2 * (μ * h + (μ * h) ^ 2) ≤ (1 + c₀⁻¹) * h ^ 2 :=
  Proofs.fourth_moment_regime_bound_proof μ c₀ h hμ hc₀ hh

/-- Section 2.2, two facts for the piecewise linear interpolation. The first is the inequality that joins the bounds on
two parts of cells of length `h₀` and on the full cells between them: the sum is at most `27 C' (a + b + c)²`. The
second is the limit `⌈T / ε²⌉ C_osc ε⁴ / δ⁴ → 0` as `ε ↓ 0`, which is the union bound over the cells. -/
theorem piecewise_linear_interpolant_fourth_moment_and_union_bound
    (T C' C_osc δ : ℝ) (hT : 0 < T) (hC' : 0 ≤ C') (hCosc : 0 ≤ C_osc) (hδ : 0 < δ) :
    (∀ h₀ a b c : ℝ, 0 < h₀ → 0 ≤ a → a ≤ h₀ → 0 ≤ b → 0 ≤ c → c ≤ h₀ →
      27 * ((a / h₀) ^ 4 * (C' * h₀ ^ 2) + C' * b ^ 2 + (c / h₀) ^ 4 * (C' * h₀ ^ 2)) ≤
        27 * C' * (a + b + c) ^ 2) ∧
    Tendsto (fun ε : ℝ => (Nat.ceil (T / ε ^ 2) : ℝ) * (C_osc * (ε ^ 2) ^ 2) / δ ^ 4)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Proofs.piecewise_linear_interpolant_fourth_moment_and_union_bound_proof T C' C_osc δ hT hC' hCosc hδ

/-- Section 2.2. If `P(E_ε) ≤ C_E ε^{1+η}`, `p > (1 + η) / η` and the shift of the centering is at most
`C_p ε⁻¹ P(E_ε)^{1-1/p}`, then both the probability and the shift tend to zero as `ε ↓ 0`. -/
theorem discrepancy_centering_decay
    (η C_E C_p p : ℝ) (hη : 0 < η) (hCE : 0 ≤ C_E) (hCp : 0 ≤ C_p)
    (hp : (1 + η) / η < p)
    (P_E shift : ℝ → ℝ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hPE : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → 0 ≤ P_E ε ∧ P_E ε ≤ C_E * ε ^ (1 + η))
    (hSh : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      0 ≤ shift ε ∧ shift ε ≤ C_p * ε⁻¹ * (P_E ε) ^ (1 - 1 / p)) :
    Tendsto P_E (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto shift (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Proofs.discrepancy_centering_decay_proof η C_E C_p p hη hCE hCp hp P_E shift ε₀ hε₀ hPE hSh

/-! ### Section 3: Linearized Hard Spheres and Fluxes -/

/-- Abstract form of Lemma 3.1 and (3.1)-(3.2) for a record `O`. The first part concerns the integral `λ(v)` itself:
`c₁ m(v) ≤ λ(v) ≤ c₂ m(v)`. The other parts concern the data of the record: `K_op b` and `compactPert b` are compact
for `0 < b < 2`; the proposition `SelfAdjointOnL2M` holds; `c₀ orthFormNormSq h ≤ dirichletForm h h`; `I - compactPert b`
has a bounded inverse for `0 < b ≤ 1`; `ν > 0` and `D > 0`; and the three contractions (3.2) hold. The theorems for the
operators of the paper are `concrete_collision_operator_system_realization_unconditional` and
`concrete_unbounded_L_self_adjoint` below. -/
theorem op_lem (O : CollisionOperatorSystem) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ v : Vec3, c₁ * weightM v ≤ collisionFreq v ∧ collisionFreq v ≤ c₂ * weightM v) ∧
    (∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.K_op b) ∧ IsCompactOperator (O.compactPert b)) ∧
    O.SelfAdjointOnL2M ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ h : O.FormFn, c₀ * O.orthFormNormSq h ≤ O.dirichletForm h h) ∧
    (∀ b : ℝ, 0 < b → b ≤ 1 →
      ∃ inv : (O.L2Mb b).Carrier ≃L[ℝ] (O.L2Mb b).Carrier,
        inv.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (O.L2Mb b).Carrier - O.compactPert b) ∧
    0 < O.viscosity ∧
    0 < O.diffusivity ∧
    (∀ i j k l : Fin 3,
      O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
        O.viscosity * isotropicRank4 i j k l) ∧
    (∀ i j : Fin 3,
      O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) =
        thermalHeatCapacity * O.diffusivity * kroneckerDelta i j) ∧
    (∀ i j k : Fin 3,
      O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0) :=
  Proofs.op_lem_proof O

/-- Estimates of the kernel `K_b(v, w)` of (3.3) for `0 < b < 2`, used in Lemma 3.1.
1. The integral of `|K_b(v, w)|` over `w` is at most `C / m(v)`, and the one over `v` is at most `C / m(w)`.
2. For `R ≥ 1` the same integrals of the part of `K_b` outside `|v| ≤ R, |w| ≤ R` are at most `C / √(1 + R²)`.
3. The integral of `K_b(v, w)²` over `w` is bounded uniformly in `v`.
4. For every `R > 0` the part of `K_b` in `|v| ≤ R, |w| ≤ R` is square integrable on `ℝ³ × ℝ³`. -/
theorem carleman_kernel_schur_and_local_hs
    (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) :
    (∃ C_b : ℝ, 0 < C_b ∧
      (∀ v : Vec3, Integrable (fun w : Vec3 => |carlemanKernel b v w|) ∧
        (∫ w : Vec3, |carlemanKernel b v w|) ≤ C_b / weightM v) ∧
      (∀ w : Vec3, Integrable (fun v : Vec3 => |carlemanKernel b v w|) ∧
        (∫ v : Vec3, |carlemanKernel b v w|) ≤ C_b / weightM w)) ∧
    (∃ C_tail : ℝ, 0 < C_tail ∧ ∀ R : ℝ, 1 ≤ R →
      (∀ v : Vec3, Integrable (fun w : Vec3 => |carlemanKernelTail b R v w|) ∧
        (∫ w : Vec3, |carlemanKernelTail b R v w|) ≤ C_tail / Real.sqrt (1 + R ^ 2)) ∧
      (∀ w : Vec3, Integrable (fun v : Vec3 => |carlemanKernelTail b R v w|) ∧
        (∫ v : Vec3, |carlemanKernelTail b R v w|) ≤ C_tail / Real.sqrt (1 + R ^ 2))) ∧
    (∃ C_hs : ℝ, 0 < C_hs ∧
      (∀ v : Vec3, Integrable (fun w : Vec3 => (carlemanKernel b v w) ^ 2) ∧
        (∫ w : Vec3, (carlemanKernel b v w) ^ 2) ≤ C_hs) ∧
      (∀ R : ℝ, 0 < R →
        Integrable (fun p : Vec3 × Vec3 => (carlemanKernelTrunc b R p.1 p.2) ^ 2))) :=
  Proofs.carleman_kernel_schur_and_local_hs_proof b hb0 hb2

/-- For `0 < b < 2` the kernel `K_b` of (3.3) defines a compact operator on `L²(ℝ³)`: for every `f` the integral
`∫ K_b(v, w) f(w) dw` converges absolutely for almost every `v`, and it is the value of the operator (Lemma 3.1). -/
theorem carleman_operator_compact_on_L2
    (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) :
    ∃ K_op : L2Vec3 →L[ℝ] L2Vec3,
      IsCompactOperator K_op ∧
      ∀ f : L2Vec3,
        (∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => carlemanKernel b v w * f w)) ∧
        (K_op f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 => ∫ w : Vec3, carlemanKernel b v w * f w :=
  Proofs.carleman_operator_compact_on_L2_proof b hb0 hb2

/-- Collision invariants (used for `ker L = N` in Lemma 3.1). A continuous function `h` on `ℝ³` with
`h(v') + h(v_*') = h(v) + h(v_*)` for all `v`, `v_*` and all unit vectors `ω` lies in `N`. -/
theorem collision_invariant_characterization
    (h : Vec3 → ℝ) (hCont : Continuous h)
    (hInv : ∀ v vStar ω : Vec3, normSq3 ω = 1 →
      h (postCollisionV v vStar ω) + h (postCollisionVStar v vStar ω) = h v + h vStar) :
    ∃ (α d : ℝ) (b : Vec3), ∀ v : Vec3, h v = collisionInvariant α b d v :=
  Proofs.collision_invariant_characterization_proof h hCont hInv

/-- The operators of Lemma 3.1 on `L²(ℝ³)`, for `0 < b < 2`. There are bounded operators with these properties.
1. `K_op` is the integral operator with the kernel `K_b` of (3.3). It is compact, and symmetric if `b = 1`.
2. `P_op = ∑ᵢ ⟨φ i, ·⟩ ψ i` with `φ i = M^{1-b/2} invBasis i`, `ψ i = M^{b/2} invBasis i` and `⟨φ i, ψ j⟩ = δ_{ij}`. It is
   compact and a projection, and symmetric if `b = 1`.
3. `invFreqOp` is the multiplication by `λ⁻¹`. It is injective and symmetric.
4. `(K_op - P_op) λ⁻¹` is compact.
5. If `b ≤ 1`, the multiplication `J_b` by `M^{(1-b)/2}` is bounded and injective. It stands for `L²(M^b) ⊂ L²(M)`. -/
theorem concrete_hard_sphere_L2_operators
    (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) :
    ∃ (K_op P_op invFreqOp : L2Vec3 →L[ℝ] L2Vec3) (φ ψ : Fin 5 → L2Vec3),
      IsCompactOperator K_op ∧
      (∀ f : L2Vec3, (K_op f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
      (b = 1 → ∀ f g : L2Vec3, inner ℝ (K_op f) g = inner ℝ f (K_op g)) ∧
      (∀ i : Fin 5, (φ i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
      (∀ i : Fin 5, (ψ i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
      (∀ i j : Fin 5, inner ℝ (φ i) (ψ j) = if i = j then 1 else 0) ∧
      P_op = ∑ i : Fin 5, (innerSL ℝ (φ i)).smulRight (ψ i) ∧
      IsCompactOperator P_op ∧
      P_op.comp P_op = P_op ∧
      (b = 1 → ∀ f g : L2Vec3, inner ℝ (P_op f) g = inner ℝ f (P_op g)) ∧
      Function.Injective invFreqOp ∧
      (∀ f g : L2Vec3, inner ℝ (invFreqOp f) g = inner ℝ f (invFreqOp g)) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      IsCompactOperator ((K_op - P_op).comp invFreqOp) ∧
      (b ≤ 1 → ∃ J_b : L2Vec3 →L[ℝ] L2Vec3,
        Function.Injective J_b ∧
        ∀ f : L2Vec3, (J_b f : Vec3 → ℝ) =ᵐ[volume]
          fun v => (unitMaxwellian v) ^ ((1 - b) / 2) * f v) :=
  Proofs.concrete_hard_sphere_L2_operators_proof b hb0 hb2

/-- Null vectors of `λ - K_1`, used for `ker L = N` in Lemma 3.1. Let `f ∈ L²(ℝ³)` with `K_1 f = λ f` almost everywhere. Then
`M^{-1/2} f` is almost everywhere equal to a continuous function `h`. If `Δh = 0` for all `v`, `v_*` and unit `ω` with
`(v - v_*) · ω > 0`, then `h ∈ N` and `f = √M h` almost everywhere. -/
theorem carleman_L2_nullvector_continuous_and_in_N
    (f : L2Vec3)
    (hNull : (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * f w) =ᵐ[volume]
      fun v : Vec3 => collisionFreq v * f v) :
    ∃ h : Vec3 → ℝ,
      Continuous h ∧
      (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * f v) =ᵐ[volume] h ∧
      ((∀ v vStar ω : Vec3, normSq3 ω = 1 → 0 < dot3 (sub3 v vStar) ω →
          pairDiff h v vStar ω = 0) →
        ∃ (α d : ℝ) (b : Vec3),
          (∀ v : Vec3, h v = collisionInvariant α b d v) ∧
          (f : Vec3 → ℝ) =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * collisionInvariant α b d v) :=
  Proofs.carleman_L2_nullvector_continuous_and_in_N_proof f hNull

/-- Null vectors of `λ - K_1`, as in the previous theorem, with a weaker condition. If the integrand
`B M M_* (Δh)²` is integrable on `ℝ³ × ℝ³ × S²` with integral zero, then `h ∈ N` and `f = √M h` almost everywhere.
`carleman_three_b1_premises` proves this condition for every such `h`. -/
theorem carleman_L2_nullvector_in_N_from_collision_form
    (f : L2Vec3)
    (hNull : (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * f w) =ᵐ[volume]
      fun v : Vec3 => collisionFreq v * f v) :
    ∃ h : Vec3 → ℝ,
      Continuous h ∧
      (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * f v) =ᵐ[volume] h ∧
      ((Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
        (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0) →
        ∃ (α d : ℝ) (b : Vec3),
          (∀ v : Vec3, h v = collisionInvariant α b d v) ∧
          (f : Vec3 → ℝ) =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * collisionInvariant α b d v) :=
  Proofs.carleman_L2_nullvector_in_N_from_collision_form_proof f hNull

/-- The inverse of `(L + P) λ⁻¹` on `L²(M^b)` for `0 < b ≤ 1` (Lemma 3.1), reduced to `b = 1`. Let `T_b = (K_b - P_b) λ⁻¹`,
with the operators of `concrete_hard_sphere_L2_operators` for `b` and for `1`, whose formulas are listed again.
1. The multiplication `J_b` by `M^{(1-b)/2}` satisfies `J_b K_b = K_1 J_b`, `J_b P_b = P_1 J_b`, `J_b λ⁻¹ = λ⁻¹ J_b`, and
   so `J_b (I - T_b) = (I - T_1) J_b`.
2. If `I - T_1` is injective, then `I - T_b` is injective and invertible, and `c ‖g‖ ≤ ‖(I - T_b) g‖` with some `c > 0`.
3. Suppose that `K_1 ψ_1 i = λ ψ_1 i`, and that `B M M_* (Δh)²` is integrable with integral zero for the continuous `h`
   of every null vector of `λ - K_1`. Then `I - T_1` is injective and `I - T_b` is invertible.

`carleman_three_b1_premises` proves the hypotheses of item 3. -/
theorem concrete_weighted_fredholm_intertwining_and_inversion
    (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∃ (K_b P_b K_1 P_1 invFreqOp J_b : L2Vec3 →L[ℝ] L2Vec3) (φ_b ψ_b ψ_1 : Fin 5 → L2Vec3),
      IsCompactOperator K_b ∧ IsCompactOperator P_b ∧
      IsCompactOperator K_1 ∧ IsCompactOperator P_1 ∧
      Function.Injective invFreqOp ∧ Function.Injective J_b ∧
      (∀ f : L2Vec3, (K_b f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
      (∀ i : Fin 5, (φ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
      (∀ i : Fin 5, (ψ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
      P_b = ∑ i : Fin 5, (innerSL ℝ (φ_b i)).smulRight (ψ_b i) ∧
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧
      P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (J_b f : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 - b) / 2) * f v) ∧
      J_b.comp K_b = K_1.comp J_b ∧
      J_b.comp P_b = P_1.comp J_b ∧
      J_b.comp invFreqOp = invFreqOp.comp J_b ∧
      J_b.comp (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) =
        (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp).comp J_b ∧
      (Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) →
        Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) ∧
        IsUnit (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ g : L2Vec3,
          c * ‖g‖ ≤ ‖(ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) g‖) ∧
      (((∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume]
            fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) ∧
        (∀ u : L2Vec3, ∀ h : Vec3 → ℝ,
          (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume]
            (fun v : Vec3 => collisionFreq v * u v) →
          Continuous h →
          (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * u v) =ᵐ[volume] h →
          Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
          (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0)) →
        Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) ∧
        IsUnit (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp)) :=
  Proofs.concrete_weighted_fredholm_intertwining_and_inversion_proof b hb0 hb1

/-- The spectral gap and the inverse of `L` for `b = 1` on `L²(ℝ³)` (Lemma 3.1), under hypotheses that are listed here. Let
`K_1`, `P_1`, `λ⁻¹` and `λ^{-1/2}` be the operators with the displayed formulas, and
`S = I - λ^{-1/2} (K_1 - P_1) λ^{-1/2}`. Then `S` is symmetric. Suppose that `I - (K_1 - P_1) λ⁻¹` is injective and that
`⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩ ≥ 0` for all `w`. Then:
1. `S` is invertible, and `c₀ ‖w‖² ≤ ⟨w, S w⟩` with some `c₀ > 0`;
2. `c₀ ‖w‖² ≤ ⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩` for all `w` with `P_1 λ^{-1/2} w = 0`;
3. the operator `invLP_op = λ^{-1/2} S⁻¹ λ^{-1/2}` is symmetric, and `⟨f, invLP_op f⟩ > 0` for `f ≠ 0`;
4. if also `K_1 ψ_1 i = λ ψ_1 i`, then for every `f` with `P_1 f = 0` the function `u = invLP_op f` is the only one with
   `P_1 u = 0` and `λ u - K_1 u = f`.

The hypotheses hold by `carleman_three_b1_premises` and the previous theorem. -/
theorem concrete_L2_boltzmann_spectral_gap_and_inverse :
    ∃ (K_1 P_1 invFreqOp sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3),
      IsCompactOperator K_1 ∧ IsCompactOperator P_1 ∧
      Function.Injective invFreqOp ∧ Function.Injective sqrtInvFreqOp ∧
      sqrtInvFreqOp.comp sqrtInvFreqOp = invFreqOp ∧
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧
      P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
        fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) ∧
      let S : L2Vec3 →L[ℝ] L2Vec3 :=
        ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)
      (∀ x y : L2Vec3, inner ℝ (S x) y = inner ℝ x (S y)) ∧
      (Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) →
       (∀ w : L2Vec3, 0 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) →
       ∃ (S_equiv : L2Vec3 ≃L[ℝ] L2Vec3) (invLP_op : L2Vec3 →L[ℝ] L2Vec3) (c₀ : ℝ),
         0 < c₀ ∧
         S_equiv.toContinuousLinearMap = S ∧
         invLP_op = sqrtInvFreqOp.comp (S_equiv.symm.toContinuousLinearMap.comp sqrtInvFreqOp) ∧
         (∀ w : L2Vec3, c₀ * ‖w‖ ^ 2 ≤ inner ℝ w (S w)) ∧
         (∀ w : L2Vec3, P_1 (sqrtInvFreqOp w) = 0 →
           c₀ * ‖w‖ ^ 2 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
         (∀ f g : L2Vec3, inner ℝ (invLP_op f) g = inner ℝ f (invLP_op g)) ∧
         (∀ f : L2Vec3, f ≠ 0 → 0 < inner ℝ f (invLP_op f)) ∧
         ((∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume]
             fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) →
           ∀ f : L2Vec3, P_1 f = 0 →
             P_1 (invLP_op f) = 0 ∧
             (fun v : Vec3 => collisionFreq v * (invLP_op f : Vec3 → ℝ) v -
               ∫ w : Vec3, carlemanKernel 1 v w * (invLP_op f : Vec3 → ℝ) w) =ᵐ[volume]
               (f : Vec3 → ℝ) ∧
             ∀ u' : L2Vec3, P_1 u' = 0 →
               (fun v : Vec3 => collisionFreq v * (u' : Vec3 → ℝ) v -
                 ∫ w : Vec3, carlemanKernel 1 v w * (u' : Vec3 → ℝ) w) =ᵐ[volume]
                 (f : Vec3 → ℝ) →
               u' = invLP_op f)) :=
  Proofs.concrete_L2_boltzmann_spectral_gap_and_inverse_proof

/-- Lemma 3.1, the self-adjointness of `L = λ - K` on `L²(M)`, written on `L²(ℝ³)` with the map `h ↦ √M h`. The theorem has
no hypotheses.

There are bounded operators `K_1` and `invFreqOp` on `L²(ℝ³)`. `K_1` is compact and has the kernel `carlemanKernel 1` of
(3.3). `invFreqOp` is injective and multiplies by `λ⁻¹`. The domain of `L` is the range of `invFreqOp`, that is the set
of `u` with `λ u ∈ L²(ℝ³)`, and `L u = x - K_1 u` for `u = λ⁻¹ x`. The theorem says:
1. the domain is dense: only `y = 0` is orthogonal to it, and its closure is the whole space;
2. `⟨L u₁, u₂⟩ = ⟨u₁, L u₂⟩` for `u₁`, `u₂` in the domain;
3. for `y`, `z` in `L²(ℝ³)`, `⟨L u, y⟩ = ⟨u, z⟩` for all `u` in the domain if and only if `y` is in the domain and
   `z = L y`. So the adjoint of `L` is `L`. -/
theorem concrete_unbounded_L_self_adjoint :
    ∃ (K_1 invFreqOp : L2Vec3 →L[ℝ] L2Vec3),
      IsCompactOperator K_1 ∧
      Function.Injective invFreqOp ∧
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ y : L2Vec3, (∀ x : L2Vec3, inner ℝ (invFreqOp x) y = 0) → y = 0) ∧
      (LinearMap.range invFreqOp.toLinearMap).topologicalClosure = ⊤ ∧
      (∀ x₁ x₂ : L2Vec3,
        inner ℝ (x₁ - K_1 (invFreqOp x₁)) (invFreqOp x₂) =
          inner ℝ (invFreqOp x₁) (x₂ - K_1 (invFreqOp x₂))) ∧
      (∀ y z : L2Vec3,
        (∀ x : L2Vec3, inner ℝ (x - K_1 (invFreqOp x)) y = inner ℝ (invFreqOp x) z) ↔
          ∃ x : L2Vec3, y = invFreqOp x ∧ z = x - K_1 (invFreqOp x)) :=
  Proofs.concrete_unbounded_L_self_adjoint_proof

/-- Lemma 3.1 and (3.1)-(3.2) under three hypotheses on `K_1`. There are operators `K_1`, `P_1`, `λ⁻¹`, `λ^{-1/2}` and
functions `ψ_1 i` with the displayed formulas such that the following holds. Suppose that
1. `K_1 ψ_1 i = λ ψ_1 i`;
2. `⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩ ≥ 0` for all `w`;
3. `B M M_* (Δh)²` is integrable with integral zero for the continuous `h` of every null vector of `λ - K_1`.

Then there are a record `O` and operators with the properties that
`concrete_collision_operator_system_realization_unconditional` lists below. `carleman_three_b1_premises` proves the three
hypotheses, and the later theorem has none. The self-adjointness of `L` is not part of this statement; it is
`concrete_unbounded_L_self_adjoint`. -/
theorem concrete_collision_operator_system_realization :
    ∃ (K_1 P_1 invFreqOp sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3),
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧
      P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
        fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) ∧
      (((∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume]
            fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) ∧
        (∀ w : L2Vec3, 0 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
        (∀ u : L2Vec3, ∀ h : Vec3 → ℝ,
          (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume]
            (fun v : Vec3 => collisionFreq v * u v) →
          Continuous h →
          (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * u v) =ᵐ[volume] h →
          Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
          (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0)) →
        ∃ (O : CollisionOperatorSystem) (S_equiv : L2Vec3 ≃L[ℝ] L2Vec3)
          (invLP_op Q_print : L2Vec3 →L[ℝ] L2Vec3) (c₀ : ℝ),
          0 < c₀ ∧
          S_equiv.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp) ∧
          invLP_op = sqrtInvFreqOp.comp (S_equiv.symm.toContinuousLinearMap.comp sqrtInvFreqOp) ∧
          (∀ w : L2Vec3, sqrtInvFreqOp (Q_print w) = (ContinuousLinearMap.id ℝ L2Vec3 - P_1) (sqrtInvFreqOp w)) ∧
          (∀ w : L2Vec3, c₀ * ‖Q_print w‖ ^ 2 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
          (∀ f : Vec3 → ℝ, O.InvDomain f ↔
            MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) 2 volume) ∧
          (∀ f g : Vec3 → ℝ, ∀ fL2 gL2 : L2Vec3, O.InvDomain f → O.InvDomain g →
            (fL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * f v) →
            (gL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * g v) →
            O.invPairing f g = inner ℝ fL2 (invLP_op gL2)) ∧
          (∀ b : ℝ, (hb0 : 0 < b) → (hb2 : b < 2) →
            (∀ f : L2Vec3, ((O.conjEquiv b hb0 hb2) (O.K_op b ((O.conjEquiv b hb0 hb2).symm f)) : Vec3 → ℝ) =ᵐ[volume]
              fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
            (∃ φ_b ψ_b : Fin 5 → L2Vec3,
              (∀ i : Fin 5, (φ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
              (∀ i : Fin 5, (ψ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
              ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.P_op b)).comp
                (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap =
                  ∑ i : Fin 5, (innerSL ℝ (φ_b i)).smulRight (ψ_b i)) ∧
            ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.invFreqOp b)).comp
              (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap = invFreqOp) ∧
          (∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.K_op b) ∧ IsCompactOperator (O.compactPert b)) ∧
          (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ h : O.FormFn, c₁ * O.orthFormNormSq h ≤ O.dirichletForm h h) ∧
          (∀ b : ℝ, 0 < b → b ≤ 1 →
            ∃ inv : (O.L2Mb b).Carrier ≃L[ℝ] (O.L2Mb b).Carrier,
              inv.symm.toContinuousLinearMap =
                ContinuousLinearMap.id ℝ (O.L2Mb b).Carrier - O.compactPert b) ∧
          0 < O.viscosity ∧
          0 < O.diffusivity ∧
          (∀ i j k l : Fin 3,
            O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
              O.viscosity * isotropicRank4 i j k l) ∧
          (∀ i j : Fin 3,
            O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) =
              thermalHeatCapacity * O.diffusivity * kroneckerDelta i j) ∧
          (∀ i j k : Fin 3,
            O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0)) :=
  Proofs.concrete_collision_operator_system_realization_proof

/-- Lemma 3.1 and (3.3): the kernel `carlemanKernel b` is the kernel of the collision integral, and the form of `L` is the
collision form. The measure `dω` is the surface measure of `S²`, `B = ((v - v_*) · ω)₊`, `M_* = M(v_*)`, and
`Δh = h(v') + h(v_*') - h(v) - h(v_*)`.
1. `∫ (a · ω)₊ dω = π |a|` for all `a ∈ ℝ³`.
2. `λ(v) = ∫ π |v - w| M(w) dw` for all `v`.
3. For every real `b`, every `v` and every measurable `h` for which `∫∫ B M_* |h(v')| dv_* dω` and
   `∫∫ B M_* |h(v_*)| dv_* dω` are finite,
   `∫ K_b(v, w) M(w)^{b/2} h(w) dw = M(v)^{b/2} ∫∫ B M_* (h(v') + h(v_*') - h(v_*)) dv_* dω`.
4. For `0 < b < 2`, `f ∈ L²(ℝ³)` and a measurable `h` with `h = M^{-b/2} f` almost everywhere, the same identity holds
   for every `v`, with `f` in place of `M^{b/2} h` on the left side. No finiteness is assumed.
5. Let `K_1` and `λ^{-1/2}` be bounded operators on `L²(ℝ³)` with the kernel `carlemanKernel 1` and the multiplier
   `λ^{-1/2}`. For `w ∈ L²(ℝ³)` and a measurable `h` with `h = M^{-1/2} λ^{-1/2} w` almost everywhere, `B M M_* (Δh)²` is
   integrable and `⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩ = (1/4) ∫ B M M_* (Δh)² dv dv_* dω`. The left side is `⟨h, L h⟩`.
6. If the two operators are also symmetric, the same holds for two functions: `B M M_* Δh₁ Δh₂` is integrable and
   `⟨w₁, w₂ - λ^{-1/2} K_1 λ^{-1/2} w₂⟩ = (1/4) ∫ B M M_* Δh₁ Δh₂ dv dv_* dω`. -/
theorem carleman_pointwise_and_dirichlet_form_identity :
    (∀ a : Vec3,
      (∫ ω : UnitSphere3, max 0 (dot3 a (WithLp.ofLp ω.1)) ∂sphereMeasure3) =
        Real.pi * norm3 a) ∧
    (∀ v : Vec3,
      collisionFreq v = ∫ w : Vec3, Real.pi * norm3 (sub3 v w) * unitMaxwellian w) ∧
    (∀ (b : ℝ) (v : Vec3) (h : Vec3 → ℝ), Measurable h →
      (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
          |h (postCollisionV v vStar (WithLp.ofLp ω.1))|) ∂sphereMeasure3 ∂volume) < ⊤ →
      (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3,
        ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar *
          |h vStar|) ∂sphereMeasure3 ∂volume) < ⊤ →
      (∫ w : Vec3, carlemanKernel b v w * ((unitMaxwellian w) ^ (b / 2) * h w)) =
        (unitMaxwellian v) ^ (b / 2) *
          ∫ p : Vec3 × UnitSphere3,
            collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
              (h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
               h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - h p.1)
          ∂(volume.prod sphereMeasure3)) ∧
    (∀ (b : ℝ), 0 < b → b < 2 →
      ∀ (f : L2Vec3) (h : Vec3 → ℝ), Measurable h →
        (fun w : Vec3 => (unitMaxwellian w) ^ (-(b / 2)) * (f : Vec3 → ℝ) w) =ᵐ[volume] h →
        ∀ v : Vec3,
          (∫ w : Vec3, carlemanKernel b v w * (f : Vec3 → ℝ) w) =
            (unitMaxwellian v) ^ (b / 2) *
              ∫ p : Vec3 × UnitSphere3,
                collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 *
                  (h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) +
                   h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - h p.1)
              ∂(volume.prod sphereMeasure3)) ∧
    (∀ (K_1 sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3),
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume]
        fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) →
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
        fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) →
      ∀ (w : L2Vec3) (h : Vec3 → ℝ), Measurable h →
        (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp w : Vec3 → ℝ) v) =ᵐ[volume] h →
        Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
        inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w))) =
          (1 / 4 : ℝ) * ∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) ∧
    (∀ (K_1 sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3),
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume]
        fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) →
      (∀ f g : L2Vec3, inner ℝ (K_1 f) g = inner ℝ f (K_1 g)) →
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
        fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) →
      (∀ f g : L2Vec3, inner ℝ (sqrtInvFreqOp f) g = inner ℝ f (sqrtInvFreqOp g)) →
      ∀ (w₁ w₂ : L2Vec3) (h₁ h₂ : Vec3 → ℝ), Measurable h₁ → Measurable h₂ →
        (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp w₁ : Vec3 → ℝ) v) =ᵐ[volume] h₁ →
        (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp w₂ : Vec3 → ℝ) v) =ᵐ[volume] h₂ →
        Integrable (fun p : Vec3 × Vec3 × UnitSphere3 =>
          collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1 *
            pairDiff h₁ p.1 p.2.1 (WithLp.ofLp p.2.2.1) * pairDiff h₂ p.1 p.2.1 (WithLp.ofLp p.2.2.1))
          collisionMeasure3 ∧
        inner ℝ w₁ (w₂ - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w₂))) =
          (1 / 4 : ℝ) * ∫ p : Vec3 × Vec3 × UnitSphere3,
            collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1 *
              pairDiff h₁ p.1 p.2.1 (WithLp.ofLp p.2.2.1) * pairDiff h₂ p.1 p.2.1 (WithLp.ofLp p.2.2.1)
            ∂collisionMeasure3) :=
  ⟨Proofs.sphere_pos_dot_integral,
   Proofs.collisionFreq_eq_integral,
   fun b v h hM hFG hFE => Proofs.carleman_pointwise_identity_of_lintegral_lt_top b v h hM hFG hFE,
   fun b hb0 hb2 f h hM hEq v => Proofs.carleman_operator_eq_collision_integral_L2_proof b hb0 hb2 f h hM hEq v,
   fun K_1 sqrtInvFreqOp hK1 hS w h hM hEq =>
     Proofs.carleman_dirichlet_form_identity_proof K_1 sqrtInvFreqOp hK1 hS w h hM hEq,
   fun K_1 sqrtInvFreqOp hK1 hK1S hS hSS w₁ w₂ h₁ h₂ hM₁ hM₂ hEq₁ hEq₂ =>
     Proofs.carleman_mixed_dirichlet_form_identity_proof K_1 sqrtInvFreqOp hK1 hK1S hS hSS w₁ w₂ h₁ h₂ hM₁ hM₂ hEq₁ hEq₂⟩

/-- Three facts about `K_1` for Lemma 3.1. Let `K_1` and `λ^{-1/2}` be bounded operators on `L²(ℝ³)` with the kernel
`carlemanKernel 1` and the multiplier `λ^{-1/2}`, and let `ψ_1 i = M^{1/2} invBasis i`. Then:
1. `K_1 ψ_1 i = λ ψ_1 i` almost everywhere;
2. `⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩ ≥ 0` for all `w`;
3. if `K_1 u = λ u` and `h` is continuous with `h = M^{-1/2} u` almost everywhere, then `B M M_* (Δh)²` is integrable with
   integral zero. -/
theorem carleman_three_b1_premises
    (K_1 sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3)
    (hK1Rep : ∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume]
      fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w)
    (hψ1 : ∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume]
      fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v)
    (hSqrtInvRep : ∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
      fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) :
    (∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume]
      fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) ∧
    (∀ w : L2Vec3, 0 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
    (∀ u : L2Vec3, ∀ h : Vec3 → ℝ,
      (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume]
        (fun v : Vec3 => collisionFreq v * u v) →
      Continuous h →
      (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * u v) =ᵐ[volume] h →
      Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
      (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0) :=
  Proofs.carleman_three_b1_premises_proof K_1 sqrtInvFreqOp ψ_1 hK1Rep hψ1 hSqrtInvRep

/-- Lemma 3.1 with (3.1)-(3.3) for the linearized hard-sphere operator `L = λ - K`. The theorem has no hypotheses.

The operators act on `L²(ℝ³)`, and a function `h` in `L²(M)` is written there as `√M h`. The theorem gives the following.
1. `K_1` is the integral operator with the kernel `carlemanKernel 1` of (3.3). `P_1 = ∑ᵢ ⟨ψ_1 i, ·⟩ ψ_1 i` with
   `ψ_1 i = M^{1/2} invBasis i`. `invFreqOp` and `sqrtInvFreqOp` multiply by `λ⁻¹` and `λ^{-1/2}`.
2. The operator `S_equiv = I - λ^{-1/2} (K_1 - P_1) λ^{-1/2}` has a bounded inverse, and
   `invLP_op = λ^{-1/2} S_equiv⁻¹ λ^{-1/2}`. This is `(L + P)⁻¹`.
3. Spectral gap. `Q_print` satisfies `λ^{-1/2} Q_print w = (I - P_1) λ^{-1/2} w`, and there is `c₀ > 0` with
   `c₀ ‖Q_print w‖² ≤ ⟨w, w - λ^{-1/2} K_1 λ^{-1/2} w⟩` for all `w`. For `w = √(λ M) h` and `Q = I - P` this is
   `c₀ ⟨λ |Q h|²⟩ ≤ ⟨h, L h⟩`.

It also gives a record `O` with the following properties.
4. `O.InvDomain f` holds if and only if `√(λ M) f ∈ L²(ℝ³)`. For `f`, `g` in this domain,
   `O.invPairing f g = ⟨√M f, invLP_op (√M g)⟩`.
5. For `0 < b < 2`, carried to `L²(ℝ³)` by `O.conjEquiv b`, `O.K_op b` is the integral operator with the kernel
   `carlemanKernel b`, `O.P_op b` is `∑ᵢ ⟨φ_b i, ·⟩ ψ_b i` with `φ_b i = M^{1-b/2} invBasis i` and
   `ψ_b i = M^{b/2} invBasis i`, and `O.invFreqOp b` multiplies by `λ⁻¹`. The map `O.conjEquiv b` stands for
   `h ↦ M^{b/2} h`; the statement gives no formula for it.
6. For `0 < b < 2`, `O.K_op b` and `O.compactPert b = (O.K_op b - O.P_op b) O.invFreqOp b` are compact.
7. `c₁ O.orthFormNormSq h ≤ O.dirichletForm h h` with some `c₁ > 0`. The statement does not say what the type `O.FormFn`
   and its forms are. The gap for `L` itself is item 3.
8. For `0 < b ≤ 1`, `I - O.compactPert b`, which is `(L + P) λ⁻¹` on `L²(M^b)`, has a bounded inverse.
9. The coefficients (3.1), formed with the pairing of item 4, satisfy `ν > 0` and `D > 0`, and the three contractions
   (3.2) hold: `⟨A_{ij}, L⁻¹ A_{kl}⟩ = ν (δ_{ik} δ_{jl} + δ_{il} δ_{jk} - (2/3) δ_{ij} δ_{kl})`,
   `⟨J_i, L⁻¹ J_j⟩ = c D δ_{ij}` and `⟨A_{ij}, L⁻¹ J_k⟩ = 0`.

That the kernels are those of the collision integral is `carleman_pointwise_and_dirichlet_form_identity`. That `invLP_op`
is `L⁻¹` on functions orthogonal to `N` is in `concrete_L2_boltzmann_spectral_gap_and_inverse`. The bounds
`c₁ m ≤ λ ≤ c₂ m` are `collision_freq_comparable`, and the self-adjointness is `concrete_unbounded_L_self_adjoint`. -/
theorem concrete_collision_operator_system_realization_unconditional :
    ∃ (K_1 P_1 invFreqOp sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3)
      (O : CollisionOperatorSystem) (S_equiv : L2Vec3 ≃L[ℝ] L2Vec3)
      (invLP_op Q_print : L2Vec3 →L[ℝ] L2Vec3) (c₀ : ℝ),
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧
      P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume]
        fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) ∧
      0 < c₀ ∧
      S_equiv.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp) ∧
      invLP_op = sqrtInvFreqOp.comp (S_equiv.symm.toContinuousLinearMap.comp sqrtInvFreqOp) ∧
      (∀ w : L2Vec3, sqrtInvFreqOp (Q_print w) = (ContinuousLinearMap.id ℝ L2Vec3 - P_1) (sqrtInvFreqOp w)) ∧
      (∀ w : L2Vec3, c₀ * ‖Q_print w‖ ^ 2 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
      (∀ f : Vec3 → ℝ, O.InvDomain f ↔
        MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) 2 volume) ∧
      (∀ f g : Vec3 → ℝ, ∀ fL2 gL2 : L2Vec3, O.InvDomain f → O.InvDomain g →
        (fL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * f v) →
        (gL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * g v) →
        O.invPairing f g = inner ℝ fL2 (invLP_op gL2)) ∧
      (∀ b : ℝ, (hb0 : 0 < b) → (hb2 : b < 2) →
        (∀ f : L2Vec3, ((O.conjEquiv b hb0 hb2) (O.K_op b ((O.conjEquiv b hb0 hb2).symm f)) : Vec3 → ℝ) =ᵐ[volume]
          fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
        (∃ φ_b ψ_b : Fin 5 → L2Vec3,
          (∀ i : Fin 5, (φ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
          (∀ i : Fin 5, (ψ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
          ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.P_op b)).comp
            (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap =
              ∑ i : Fin 5, (innerSL ℝ (φ_b i)).smulRight (ψ_b i)) ∧
        ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.invFreqOp b)).comp
          (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap = invFreqOp) ∧
      (∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.K_op b) ∧ IsCompactOperator (O.compactPert b)) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ h : O.FormFn, c₁ * O.orthFormNormSq h ≤ O.dirichletForm h h) ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 →
        ∃ inv : (O.L2Mb b).Carrier ≃L[ℝ] (O.L2Mb b).Carrier,
          inv.symm.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ (O.L2Mb b).Carrier - O.compactPert b) ∧
      0 < O.viscosity ∧
      0 < O.diffusivity ∧
      (∀ i j k l : Fin 3,
        O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
          O.viscosity * isotropicRank4 i j k l) ∧
      (∀ i j : Fin 3,
        O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) =
          thermalHeatCapacity * O.diffusivity * kroneckerDelta i j) ∧
      (∀ i j k : Fin 3,
        O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0) :=
  Proofs.concrete_collision_operator_system_realization_unconditional_proof

/-- A limit of compact operators in the operator norm is compact, on a real Banach space (used in Lemma 3.1). -/
theorem compact_limit_of_compact_truncations
    (X : BanachSpaceR) (T : X.Carrier →L[ℝ] X.Carrier)
    (trunc : ℕ → X.Carrier →L[ℝ] X.Carrier)
    (hComp : ∀ n : ℕ, IsCompactOperator (trunc n))
    (hNorm : Tendsto (fun n : ℕ => ‖trunc n - T‖) atTop (nhds 0)) :
    IsCompactOperator T :=
  Proofs.compact_limit_of_compact_truncations_proof X T trunc hComp hNorm

/-- The Fredholm alternative on a real Banach space (used in Lemma 3.1): if `K` is compact and `I - K` is injective, then
`I - K` has a bounded inverse. -/
theorem fredholm_inverse_from_compact_and_injective
    (X : BanachSpaceR) (K : X.Carrier →L[ℝ] X.Carrier)
    (hK : IsCompactOperator K)
    (hInj : Function.Injective (ContinuousLinearMap.id ℝ X.Carrier - K)) :
    ∃ inv : X.Carrier ≃L[ℝ] X.Carrier,
      inv.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ X.Carrier - K :=
  Proofs.fredholm_inverse_from_compact_and_injective_proof X K hK hInj

/-- Lemma 3.1: `c₁ m(v) ≤ λ(v) ≤ c₂ m(v)` for all `v`, with positive constants, for the collision frequency
`λ(v) = π ∫ |v - v_*| M(v_*) dv_*` and `m(v) = (1 + |v|²)^{1/2}`. -/
theorem collision_freq_comparable :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ v : Vec3, c₁ * weightM v ≤ collisionFreq v ∧ collisionFreq v ≤ c₂ * weightM v :=
  Proofs.collision_freq_comparable_proof

/-- The collision form in Lemma 3.1, for any measure `μ_S` on unit vectors that is invariant under `ω ↦ -ω`. If the four
displayed products are integrable, then `∫ B M M_* h (-Δk) = (1/4) ∫ B M M_* Δh Δk`. The left side is `⟨h, L k⟩`. The
form `(1/4) ∫ B M M_* (Δh)²` is nonnegative. -/
theorem collision_quarter_form_identity
    (μ_S : Measure Vec3)
    (hAnti : MeasurePreserving (smul3 (-1)) μ_S μ_S)
    (hUnit : ∀ᵐ ω ∂μ_S, normSq3 ω = 1)
    (h k : Vec3 → ℝ)
    (hInt1 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h q.1.1 * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S))
    (hInt2 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h q.1.2 * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S))
    (hInt3 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h (postCollisionV q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S))
    (hInt4 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h (postCollisionVStar q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S)) :
    (∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h q.1.1 * (-(pairDiff k q.1.1 q.1.2 q.2)) ∂(volume.prod μ_S)) =
    (1 / 4 : ℝ) * ∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        pairDiff h q.1.1 q.1.2 q.2 * pairDiff k q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) ∧
    0 ≤ (1 / 4 : ℝ) * ∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        pairDiff h q.1.1 q.1.2 q.2 * pairDiff h q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) :=
  Proofs.collision_quarter_form_identity_proof μ_S hAnti hUnit h k hInt1 hInt2 hInt3 hInt4

/-- Two inequalities for Lemma 3.1. For `0 < b < 2` there is `a_b > 0` with `a_b (r² + x²) ≤ (b x² + (2 - b) (x - r)²) / 4`
for all real `x`, `r`; in (3.3), `x = v · n` and `x - r = w · n`. For `0 < b ≤ 1`, `M(v) ≤ M(v)^b`, so
`L²(M^b) ⊂ L²(M)`. -/
theorem carleman_kernel_exponent_bound
    (b : ℝ) (hb0 : 0 < b) :
    (b < 2 →
      ∃ a_b : ℝ, 0 < a_b ∧ ∀ x r : ℝ,
        a_b * (r ^ 2 + x ^ 2) ≤ (b * x ^ 2 + (2 - b) * (x - r) ^ 2) / 4) ∧
    (b ≤ 1 → ∀ v : Vec3, unitMaxwellian v ≤ (unitMaxwellian v) ^ b) :=
  Proofs.carleman_kernel_exponent_bound_proof b hb0

/-- The contractions (3.2) from symmetry. Let `P` be a real function of two arguments on a set of functions of `v` that
contains the components of `A` and `J` and is closed under sums, multiples and orthogonal maps of `v`. Let `P` be
symmetric, additive and homogeneous in the first argument, invariant under orthogonal maps, and positive on nonzero
functions orthogonal to `N`. Then the coefficients `ν` and `D` formed from `P` as in (3.1) are positive, and the three
formulas (3.2) hold with `P(f, g)` in place of `⟨f, L⁻¹ g⟩`. -/
theorem isotropic_tensors_from_O3
    (InvDomain : (Vec3 → ℝ) → Prop)
    (hStress : ∀ i j : Fin 3, InvDomain (fun v => tracelessStress v i j))
    (hHeat : ∀ i : Fin 3, InvDomain (fun v => heatFluxMode v i))
    (hDomAdd : ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g → InvDomain (fun v => f v + g v))
    (hDomSmul : ∀ c : ℝ, ∀ f : Vec3 → ℝ, InvDomain f → InvDomain (fun v => c * f v))
    (hDomOrth : ∀ R : Fin 3 → Fin 3 → ℝ, IsOrthogonal3 R → ∀ f : Vec3 → ℝ,
      InvDomain f → InvDomain (fun v => f (applyMat3 R v)))
    (P : (Vec3 → ℝ) → (Vec3 → ℝ) → ℝ)
    (hSymm : ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g → P f g = P g f)
    (hAdd : ∀ f₁ f₂ g : Vec3 → ℝ, InvDomain f₁ → InvDomain f₂ → InvDomain g →
      P (fun v => f₁ v + f₂ v) g = P f₁ g + P f₂ g)
    (hSmul : ∀ c : ℝ, ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g →
      P (fun v => c * f v) g = c * P f g)
    (hOrth : ∀ R : Fin 3 → Fin 3 → ℝ, IsOrthogonal3 R → ∀ f g : Vec3 → ℝ,
      InvDomain f → InvDomain g →
      P (fun v => f (applyMat3 R v)) (fun v => g (applyMat3 R v)) = P f g)
    (hPos : ∀ f : Vec3 → ℝ, InvDomain f → IsOrthToInvariants f →
      0 < gaussianExpect3D (fun v => (f v) ^ 2) → 0 < P f f) :
    let ν := (1 / 10 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      P (fun v => tracelessStress v i j) (fun v => tracelessStress v i j)
    let D := (1 / (3 * thermalHeatCapacity)) * ∑ i : Fin 3,
      P (fun v => heatFluxMode v i) (fun v => heatFluxMode v i)
    0 < ν ∧
    0 < D ∧
    (∀ i j k l : Fin 3,
      P (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
        ν * isotropicRank4 i j k l) ∧
    (∀ i j : Fin 3,
      P (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) =
        thermalHeatCapacity * D * kroneckerDelta i j) ∧
    (∀ i j k : Fin 3,
      P (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0) :=
  Proofs.isotropic_tensors_from_O3_proof
    InvDomain hStress hHeat hDomAdd hDomSmul hDomOrth P hSymm hAdd hSmul hOrth hPos

/-- Section 3. An elastic collision with a unit vector `ω` conserves momentum and energy, two equal collisions give back the
first velocities, and `Δh = 0` for every `h ∈ N`. -/
theorem elastic_collision_invariants
    (v vStar ω : Vec3) (hω : normSq3 ω = 1) :
    add3 (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) = add3 v vStar ∧
    normSq3 (postCollisionV v vStar ω) + normSq3 (postCollisionVStar v vStar ω) =
      normSq3 v + normSq3 vStar ∧
    postCollisionV (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) ω = v ∧
    postCollisionVStar (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) ω = vStar ∧
    ∀ α d : ℝ, ∀ b : Vec3,
      pairDiff (collisionInvariant α b d) v vStar ω = 0 :=
  Proofs.elastic_collision_invariants_proof v vStar ω hω

/-- Sections 3 and 4, moments of the unit Maxwellian: `⟨1⟩ = 1`, `⟨e⟩ = -1`, `⟨e²⟩ = 5/2`, `⟨v_i v_j e⟩ = 0`,
`⟨v_i v_j e²⟩ = (5/2) δ_{ij}`, and `⟨v_i v_j (u · v)²⟩ = |u|² δ_{ij} + 2 u_i u_j`. -/
theorem gaussian_moments_exact :
    gaussianExpect3D (fun _ => 1) = 1 ∧
    gaussianExpect3D energyMode = -1 ∧
    gaussianExpect3D (fun v => (energyMode v) ^ 2) = thermalHeatCapacity ∧
    (∀ i j : Fin 3, gaussianExpect3D (fun v => v i * v j * energyMode v) = 0) ∧
    (∀ i j : Fin 3,
      gaussianExpect3D (fun v => v i * v j * (energyMode v) ^ 2) =
        thermalHeatCapacity * kroneckerDelta i j) ∧
    (∀ u : Vec3, ∀ i j : Fin 3,
      gaussianExpect3D (fun v => v i * v j * (dot3 u v) ^ 2) =
        normSq3 u * kroneckerDelta i j + 2 * u i * u j) :=
  Proofs.gaussian_moments_exact_proof

/-- Sections 3 and 6, constants. `1/2 = 2 · (1/4)`, the factor between the bracket and the form of `L`; `1/c = 2/5`, the
equilibrium variance of the temperature; `2D/c = 4D/5`, the intensity of the heat flux; and
`⟨(v · b + e d) H(w, φ)⟩ = b · w + d φ`. -/
theorem bracket_eq_two_dirichlet_and_equilibrium_intensities
    (D : ℝ) (b w : Vec3) (d φ : ℝ) :
    (1 / 2 : ℝ) = 2 * (1 / 4 : ℝ) ∧
    (1 / thermalHeatCapacity = 2 / 5) ∧
    (2 * D / thermalHeatCapacity = 4 * D / 5) ∧
    gaussianExpect3D (fun v => (dot3 v b + energyMode v * d) * hydroTest w φ v) =
      dot3 b w + d * φ :=
  Proofs.bracket_eq_two_dirichlet_and_equilibrium_intensities_proof D b w d φ

/-! ### Section 4: Preparing a Moving Background -/

/-- Section 4, for the initial density (4.3). The factor `1 + κ a₀ + (1/2) κ² a₀²` is at least `1/2`. If
`a' + a_*' = a + a_*`, then `a' a_*' - a a_* = -(1/2) (a'² + a_*'² - a² - a_*²)`. -/
theorem second_order_datum_positivity_and_collision_cancel
    (κ a₀ a aStar a' aStar' : ℝ)
    (hInv : a' + aStar' = a + aStar) :
    (1 / 2 : ℝ) ≤ secondOrderFactor κ a₀ ∧
    0 < secondOrderFactor κ a₀ ∧
    a' * aStar' - a * aStar = -((1 / 2 : ℝ) * (a' ^ 2 + aStar' ^ 2 - a ^ 2 - aStar ^ 2)) :=
  Proofs.second_order_datum_positivity_and_collision_cancel_proof κ a₀ a aStar a' aStar' hInv

/-- Section 4, the fluxes of the approximate solution. Let `a = u · v + θ e` and
`b_inv = a²/2 + d · v + p - |u|²/2 - (c/2) θ²`, and let `∇u` have trace zero. Then `⟨v_i b_inv⟩ = d_i`; the momentum flux
with its viscous part from (3.2) is `u_i u_j + p δ_{ij} - ν (∂_i u_j + ∂_j u_i)`; and the heat flux is
`c (u_i θ - D ∂_i θ)`. The last three equations are the balances of mass, momentum and energy at order one. They are the
hypotheses on the time derivatives, which come from (4.2), written with zero on one side. -/
theorem chapman_enskog_flux_and_solvability
    (u d gradTheta : Vec3) (gradU : Fin 3 → Fin 3 → ℝ)
    (θ p ν D : ℝ)
    (dtTheta divD divUTheta lapTheta : ℝ) (dtU divUU gradP lapU : Vec3)
    (divD_eq : divD = dtTheta)
    (hDivFree : ∑ i : Fin 3, gradU i i = 0)
    (hMom : ∀ i : Fin 3, dtU i + divUU i + gradP i = ν * lapU i)
    (hHeat : dtTheta + divUTheta = D * lapTheta) :
    let a := fun v : Vec3 => dot3 u v + θ * energyMode v
    let b_inv := fun v : Vec3 =>
      (1 / 2 : ℝ) * (a v) ^ 2 + dot3 d v + p - (1 / 2 : ℝ) * normSq3 u -
        (thermalHeatCapacity / 2) * θ ^ 2
    (∀ i : Fin 3, gaussianExpect3D (fun v => v i * b_inv v) = d i) ∧
    (∀ i j : Fin 3,
      gaussianExpect3D (fun v => v i * v j * b_inv v) -
        ν * (∑ k : Fin 3, ∑ l : Fin 3, isotropicRank4 i j k l * gradU k l) =
        u i * u j + p * kroneckerDelta i j - ν * (gradU i j + gradU j i)) ∧
    (∀ i : Fin 3,
      gaussianExpect3D (fun v => heatFluxMode v i * b_inv v) -
        thermalHeatCapacity * D * gradTheta i =
        thermalHeatCapacity * (u i * θ - D * gradTheta i)) ∧
    (-dtTheta + divD = 0) ∧
    (∀ i : Fin 3, dtU i + (divUU i + gradP i - ν * lapU i) = 0) ∧
    (thermalHeatCapacity * dtTheta + thermalHeatCapacity * (divUTheta - D * lapTheta) = 0) :=
  Proofs.chapman_enskog_flux_and_solvability_proof
    u d gradTheta gradU θ p ν D dtTheta divD divUTheta lapTheta dtU divUU gradP lapU
    divD_eq hDivFree hMom hHeat

/-- Section 4, three elementary facts. If `E' ≤ C E + C κ²` on `[0, T]`, then `E(t) ≤ e^{C t} (E(0) + C t κ²)`. The integral
`∫_0^t (λ/κ²) e^{-(λ/κ²)(t-s)} ds` equals `1 - e^{-λ t/κ²}`, which is at most `1`. The Duhamel formula with a nonnegative
initial value and a nonnegative source gives a nonnegative value. -/
theorem gronwall_X_energy_and_duhamel_damping
    (T C κ lam : ℝ) (hT : 0 < T) (hC : 0 < C) (hκ : 0 < κ) (hlam : 0 < lam)
    (E : ℝ → ℝ)
    (hEderiv : ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∃ dE : ℝ, HasDerivAt E dE t ∧ dE ≤ C * E t + C * κ ^ 2) :
    (∀ t : ℝ, 0 ≤ t → t ≤ T →
      E t ≤ Real.exp (C * t) * (E 0 + C * t * κ ^ 2)) ∧
    (∀ t : ℝ, 0 ≤ t →
      (∫ s in Set.Icc 0 t, (lam / κ ^ 2) * Real.exp (-((lam / κ ^ 2) * (t - s)))) =
        1 - Real.exp (-((lam * t) / κ ^ 2)) ∧
      (∫ s in Set.Icc 0 t, (lam / κ ^ 2) * Real.exp (-((lam / κ ^ 2) * (t - s)))) ≤ 1) ∧
    (∀ (f₀ : ℝ) (g dam : ℝ → ℝ) (t : ℝ), 0 ≤ f₀ → 0 ≤ t →
      (∀ s ∈ Set.Icc 0 t, 0 ≤ g s) →
      0 ≤ Real.exp (-(dam t)) * f₀ + ∫ s in Set.Icc 0 t, Real.exp (-(dam t - dam s)) * g s) :=
  Proofs.gronwall_X_energy_and_duhamel_damping_proof T C κ lam hT hC hκ hlam E hEderiv

/-- Section 4, two bounds for the weight `m`: `m(v) ≤ m(v') m(v_*')` for an elastic collision, and
`m(v) e^{-a |v|²} ≤ 1 + (2a)^{-1/2}` for `a > 0`. -/
theorem gaussian_comparison_weight_bounds
    (v vStar ω : Vec3) (hω : normSq3 ω = 1) (a : ℝ) (ha : 0 < a) :
    weightM v ≤ weightM (postCollisionV v vStar ω) * weightM (postCollisionVStar v vStar ω) ∧
    weightM v * Real.exp (-(a * normSq3 v)) ≤ 1 + (2 * a) ^ (-(1 : ℝ) / 2) :=
  Proofs.gaussian_comparison_weight_bounds_proof v vStar ω hω a ha

/-- Section 4, the end of the bootstrap argument. If `0 ≤ Y ≤ 1`, `0 < κ ≤ (8 C)⁻¹` and
`Y ≤ C κ + Y/4 + C κ (Y + Y²)`, then `Y ≤ 2 C κ`. -/
theorem background_bootstrap_closure
    (C κ Y : ℝ) (hC : 0 < C) (hκpos : 0 < κ) (hκ : κ ≤ (8 * C)⁻¹)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hBoot : Y ≤ C * κ + (1 / 4 : ℝ) * Y + C * κ * (Y + Y ^ 2)) :
    Y ≤ 2 * C * κ :=
  Proofs.background_bootstrap_closure_proof C κ Y hC hκpos hκ hY0 hY1 hBoot

/-! ### Section 5: From Finite Clouds to the Whole-Space Fluctuation Field -/

/-- Abstract form of Proposition 5.1 for a record `V`. The propositions `FixedRDiluteLimit` for `R ≥ R₀` and `VolumeLimitInD`
hold for every finite list of tests; they stand for the limit `d ↓ 0` at fixed `R` and the limit `R → ∞`. The covariance
at radius `R` converges to the whole-space covariance, which has the form (5.2). The theorem for the hard-sphere gas is
`volume_limit` in `Paper/VolumeTheorem.lean`. -/
theorem vol_prop (V : VolumeSystem) :
    (∀ R : ℝ, V.R₀ ≤ R → ∀ L : List V.InvariantTest, V.FixedRDiluteLimit R L) ∧
    (∀ L : List V.InvariantTest, V.VolumeLimitInD L) ∧
    (∀ t s : ℝ, 0 ≤ t → t ≤ V.T → 0 ≤ s → s ≤ V.T →
      ∀ h k : V.InvariantTest,
        Tendsto (fun R => V.finiteCloudCov R t h s k) atTop (nhds (V.wholeSpaceCov t h s k)) ∧
        V.wholeSpaceCov t h s k =
          V.initCovTerm t h s k +
          ∫ r in Set.Icc (0 : ℝ) (min t s),
            (1 / (2 * V.κ ^ 2)) * V.unscaledBracket r t h s k) :=
  Proofs.vol_prop_proof V

/-- Section 5, the rescaling of the cloud. With `l = √(κ / m_R)`, `η = (κ d²)⁻¹`, `ε = l d` and `μ = ε⁻²` one has `μ = η m_R`, and
the factor of the bracket is `κ⁻²`. The series `∑ (C T)^n / n! · (1 + √(n / (b₁ - b₀)))^n` converges. -/
theorem volume_rescaling_identities
    (κ mR d C T b₀ b₁ : ℝ)
    (hκ : 0 < κ) (hmR : 0 < mR) (hd : 0 < d)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hb : b₀ < b₁) :
    let l := Real.sqrt (κ / mR)
    let η := (κ * d ^ 2)⁻¹
    let ε := l * d
    let μ := (ε ^ 2)⁻¹
    (μ = η * mR ∧
     mR * l ^ 3 * (l / κ) * (κ * l)⁻¹ ^ 2 = (κ ^ 2)⁻¹) ∧
    Summable (fun n : ℕ =>
      (C * T) ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / (b₁ - b₀))) ^ n) :=
  Proofs.volume_rescaling_identities_proof κ mR d C T b₀ b₁ hκ hmR hd hC hT hb

/-- Section 5, two facts. If `D_0 = 0` and `D_{k+1} ≤ D_k + r + D_{k+1}/2` for `k < N`, then `D_N ≤ 2 (2^N - 1) r`. If the terms
of a series converge as `R → ∞` and have a summable bound that does not depend on `R`, the sums converge. -/
theorem cutoff_bootstrap_and_mild_series_convergence :
    (∀ (N : ℕ) (D : ℕ → ℝ) (res : ℝ), 0 ≤ res → D 0 = 0 →
      (∀ k : ℕ, k < N → D (k + 1) ≤ D k + res + (1 / 2 : ℝ) * D (k + 1)) →
      D N ≤ ((2 : ℝ) ^ N - 1) * (2 * res)) ∧
    (∀ (R₀ : ℝ) (a : ℝ → ℕ → ℝ) (b maj : ℕ → ℝ),
      Summable maj →
      (∀ R : ℝ, R₀ ≤ R → ∀ n : ℕ, |a R n| ≤ maj n) →
      (∀ n : ℕ, Tendsto (fun R => a R n) atTop (nhds (b n))) →
      Tendsto (fun R => ∑' n : ℕ, a R n) atTop (nhds (∑' n : ℕ, b n))) :=
  Proofs.cutoff_bootstrap_and_mild_series_convergence_proof

/-! ### Section 6: The Fluctuations on the Diffusive Time Scale -/

/-- Abstract form of Lemma 6.2 for a record `F`: the energy estimate (6.8) with the two weights and the property
`HasUniqueEnergySol`, and the bounds (6.9) of the bracket and of the field variance. The constants do not depend on
`κ`. The theorem for the kinetic field is `two_weight_energy` in `Paper/EnergyComplete.lean`. -/
theorem flu_energy (F : FluidSystem) :
    ∃ δ C_T C_br κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < C_br ∧ 0 < κ_e ∧ κ_e ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_e →
        (∀ d : F.AdjointData,
          F.HasUniqueEnergySol δ κ d ∧
          (∀ τ : ℝ, 0 ≤ τ → τ ≤ F.adjTime d →
            F.eHM1 κ d τ + δ * F.eQHvarpi κ d τ ≤
              C_T * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) +
                F.intSourcePR d + κ ^ 2 * F.intSourceQR d)) ∧
          (κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 (F.adjTime d), (F.dVM1 κ d τ + δ * F.dVvarpi κ d τ) ≤
            C_T * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) +
              F.intSourcePR d + κ ^ 2 * F.intSourceQR d)) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ F.T → ∀ h : F.BracketTest,
          F.bracketVal κ s h ≤ C_br * (κ ^ 2)⁻¹ * F.qVvarpiSq h) ∧
        (∀ f : F.EnergyTest, F.fieldVarSup κ f ≤ C_T * (F.testHM1Sq f + δ * F.testQHvarpiSq f)) :=
  Proofs.flu_energy_proof F

/-- Abstract form of the convergence in Theorem 6.1 for a record `F`. The propositions `ConvergesInCH10ToNSF`,
`JointSchwartzConvergence` and `InitialAndFluxNoisesIndependent` hold. The intensities of the initial fields are `1` and
`2/5`, and the flux noises have the covariances `2ν (δ_{ik} δ_{jl} + δ_{il} δ_{jk} - (2/3) δ_{ij} δ_{kl})` and
`(4D/5) δ_{ij}`. The theorem for the kinetic field is `fluctuation_convergence` in `Paper/FluctuationTheorem.lean`. -/
theorem flu_main_convergence (F : FluidSystem) :
    F.ConvergesInCH10ToNSF ∧
    (∀ L : F.SchwartzTestList, F.JointSchwartzConvergence L) ∧
    F.InitialAndFluxNoisesIndependent ∧
    F.limitInitVelIntensity = 1 ∧
    F.limitInitTempIntensity = 2 / 5 ∧
    (∀ i j k l : Fin 3, F.limitStressNoiseCov i j k l = 2 * F.ν * isotropicRank4 i j k l) ∧
    (∀ i j : Fin 3, F.limitHeatFluxNoiseCov i j = (4 * F.D / 5) * kroneckerDelta i j) :=
  Proofs.flu_main_convergence_proof F

/-- Abstract form of the coupling error (6.5) in Theorem 6.1 for a record `F`. For small `κ`, every coupling of the two path
laws of the record (`IsPathCoupling`), Gaussian or not, has an error bound `E_sup` with root mean square at least
`c_T κ √(log(1/κ))`, and some coupling has one with root mean square at most `C_T κ √(log(1/κ))`. The theorem for the
kinetic field is `fluctuation_coupling_rate` in `Paper/FluctuationTheorem.lean`. -/
theorem flu_main_coupling_rate (F : FluidSystem) :
    ∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        (∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling F.T κ F.flPathLaw F.kinPathLaw F.fluidMaxInc F.kineticMaxInc
            Ω μ X_kin X_fl E_sup →
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ)) ∧
        (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling F.T κ F.flPathLaw F.kinPathLaw F.fluidMaxInc F.kineticMaxInc
            Ω μ X_kin X_fl E_sup ∧
          Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ) ≤ C_T * κ * Real.sqrt (Real.log (1 / κ))) :=
  Proofs.flu_main_coupling_rate_proof F

/-- Section 6.1, the step from the differential inequalities to (6.8) (Lemma 6.2, (6.8)-(6.11)). Suppose that the two
energies `e1`, `e2` satisfy the two displayed inequalities with dissipations `d1`, `d2` and sources `sP`, `sQ1`, `sQ2`.
Then `e1 + δ e2` and `κ⁻² ∫ (d1 + δ d2)` are bounded by the initial values and the sources. The constants `δ`, `C_T`,
`κ_e` depend only on `T` and the constants of the inequalities. -/
theorem two_weight_energy_gronwall_closure
    (T b_coer C_coer C_p1 C_p2 C_p3 : ℝ)
    (hT : 0 < T) (hb : 0 < b_coer) (hCcoer : 0 ≤ C_coer)
    (hCp1 : 0 ≤ C_p1) (hCp2 : 0 ≤ C_p2) (hCp3 : 0 ≤ C_p3) :
    ∃ δ C_T κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < κ_e ∧
      ∀ (κ t : ℝ) (e1 e2 d1 d2 sP sQ1 sQ2 : ℝ → ℝ),
        0 < κ → κ ≤ κ_e → 0 < t → t ≤ T →
        (∀ τ ∈ Set.Icc 0 t,
          0 ≤ e1 τ ∧ 0 ≤ e2 τ ∧ 0 ≤ d1 τ ∧ 0 ≤ d2 τ ∧ 0 ≤ sP τ ∧ 0 ≤ sQ1 τ ∧ 0 ≤ sQ2 τ) →
        IntegrableOn d1 (Set.Icc 0 t) →
        IntegrableOn d2 (Set.Icc 0 t) →
        IntegrableOn sP (Set.Icc 0 t) →
        IntegrableOn (fun τ => sQ1 τ + sQ2 τ) (Set.Icc 0 t) →
        (∀ τ ∈ Set.Icc 0 t,
          ∃ de1 de2 : ℝ,
            HasDerivAt e1 de1 τ ∧
            HasDerivAt e2 de2 τ ∧
            de1 + (2 * b_coer / κ ^ 2) * d1 τ ≤
              (C_p1 / κ) * (d1 τ + Real.sqrt (d1 τ * e1 τ)) +
              e1 τ + sP τ +
              (b_coer / (2 * κ ^ 2)) * d1 τ + (2 * κ ^ 2 / b_coer) * sQ1 τ ∧
            de2 + (1 / κ ^ 2) * d2 τ ≤
              (2 * C_coer / κ ^ 2) * d1 τ +
              (C_p2 / κ) * Real.sqrt (d2 τ * e1 τ) +
              (C_p3 / κ) * d2 τ +
              (1 / (4 * κ ^ 2)) * d2 τ + 4 * κ ^ 2 * sQ2 τ) →
        (∀ τ ∈ Set.Icc 0 t,
          e1 τ + δ * e2 τ ≤
            C_T * ((e1 0 + δ * e2 0) +
              (∫ s in Set.Icc 0 t, sP s) +
              κ ^ 2 * (∫ s in Set.Icc 0 t, (sQ1 s + sQ2 s)))) ∧
        (κ ^ 2)⁻¹ * (∫ s in Set.Icc 0 t, (d1 s + δ * d2 s)) ≤
          C_T * ((e1 0 + δ * e2 0) +
            (∫ s in Set.Icc 0 t, sP s) +
            κ ^ 2 * (∫ s in Set.Icc 0 t, (sQ1 s + sQ2 s))) :=
  Proofs.two_weight_energy_gronwall_closure_proof T b_coer C_coer C_p1 C_p2 C_p3 hT hb hCcoer hCp1 hCp2 hCp3

/-- Sections 6.2 and 6.3, algebra for (6.15) and (6.18). For collision invariants `r`, `a` the product `(r + r_*)(a + a_*)` has
the same value before and after a collision, and `r a_* + r_* a = (r + r_*)(a + a_*) - (r a + r_* a_*)`. For matrices
`G1`, `G2` of trace zero the contraction with (3.2) gives the right side of (6.18), where the term with the transposed
gradient is still present. The integrated form of (6.15) is the next theorem. -/
theorem adjoint_flux_and_limiting_bracket
    (r rStar r' rStar' a aStar a' aStar' dχ : ℝ)
    (hr : r' + rStar' = r + rStar) (ha : a' + aStar' = a + aStar)
    (ν D : ℝ) (G1 G2 : Fin 3 → Fin 3 → ℝ) (ψ1 ψ2 : Vec3)
    (hDiv1 : ∑ i : Fin 3, G1 i i = 0) (hDiv2 : ∑ i : Fin 3, G2 i i = 0) :
    ((r + rStar) * (a + aStar) * dχ - (r' + rStar') * (a' + aStar') * dχ = 0) ∧
    (r * aStar + rStar * a = (r + rStar) * (a + aStar) - (r * a + rStar * aStar)) ∧
    (2 * (ν * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        G1 i j * G2 k l * isotropicRank4 i j k l) +
      (D / thermalHeatCapacity) * (∑ i : Fin 3, ∑ j : Fin 3,
        ψ1 i * ψ2 j * kroneckerDelta i j)) =
      2 * ν * (∑ i : Fin 3, ∑ j : Fin 3, (G1 i j * G2 i j + G1 i j * G2 j i)) +
      (2 * D / thermalHeatCapacity) * dot3 ψ1 ψ2) :=
  Proofs.adjoint_flux_and_limiting_bracket_proof
    r rStar r' rStar' a aStar a' aStar' dχ hr ha ν D G1 G2 ψ1 ψ2 hDiv1 hDiv2

/-- Section 6.2, the identity (6.15) `⟨r, B_{ϖ a} χ⟩ = ⟨r a, L χ⟩` for `r, a ∈ N`, in the form
`∫ B M M_* r(v) a(v_*) Δχ = ∫ B M M_* r(v) a(v) (-Δχ)`. It holds for any measure `μ_S` on unit vectors that is invariant
under `ω ↦ -ω`, if both integrands are integrable. -/
theorem collision_invariant_flux_integral_identity
    (μ_S : Measure Vec3)
    (hAnti : MeasurePreserving (smul3 (-1)) μ_S μ_S)
    (hUnit : ∀ᵐ ω ∂μ_S, normSq3 ω = 1)
    (α_r d_r α_a d_a : ℝ) (b_r b_a : Vec3) (χ : Vec3 → ℝ)
    (hInt_rv_av : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.1 *
        pairDiff χ q.1.1 q.1.2 q.2) (volume.prod μ_S))
    (hInt_rv_astar : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.2 *
        pairDiff χ q.1.1 q.1.2 q.2) (volume.prod μ_S)) :
    (∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.2 *
        pairDiff χ q.1.1 q.1.2 q.2 ∂(volume.prod μ_S)) =
    (∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.1 *
        (-(pairDiff χ q.1.1 q.1.2 q.2)) ∂(volume.prod μ_S)) :=
  Proofs.collision_invariant_flux_integral_identity_proof
    μ_S hAnti hUnit α_r d_r α_a d_a b_r b_a χ hInt_rv_av hInt_rv_astar

/-- Section 6.2, the convection terms (6.16). For `G = ∇w` of trace zero,
`⟨r a (A : G + J · ψ / c)⟩ = (b ⊗ u + u ⊗ b) : G + (θ b + d u) · ψ`, where `r = v · b + e d` and `a = v · u + e θ`. -/
theorem invariant_flux_convection_identity
    (b u ψ : Vec3) (d θ : ℝ) (G : Fin 3 → Fin 3 → ℝ)
    (hDivFree : ∑ i : Fin 3, G i i = 0) :
    gaussianExpect3D (fun v =>
      (dot3 v b + energyMode v * d) *
      (dot3 v u + energyMode v * θ) *
      ((∑ i : Fin 3, ∑ j : Fin 3, tracelessStress v i j * G i j) +
        (∑ k : Fin 3, heatFluxMode v k * ψ k) / thermalHeatCapacity)) =
      (∑ i : Fin 3, ∑ j : Fin 3, (b i * u j + u i * b j) * G i j) +
      dot3 (add3 (smul3 θ b) (smul3 d u)) ψ :=
  Proofs.invariant_flux_convection_identity_proof b u ψ d θ G hDivFree

/-- Sections 6.4 and 6.5. From a bound of `F - M` it follows that `|√F - √M| ≤ C' κ M^{1/4}`, and that
`|√(F F₂) - √(M M₂)| ≤ C'' κ (M M₂)^{1/4}` for two such densities. The last two parts compare the bounds of the increments
over a time `ℓ`: `ℓ/κ ≤ √ℓ` for `ℓ ≤ κ²`, and `ℓ + √ℓ + κ ≤ (2 + √T) √ℓ` for `κ² ≤ ℓ ≤ T`. -/
theorem sqrt_density_comparison_and_increment_matching
    (F M a C K κ ℓ T : ℝ)
    (hF : 0 ≤ F) (hM : 0 < M) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hκ : 0 < κ) (hT : 0 ≤ T)
    (hDiff : |Real.sqrt F - Real.sqrt M| * (Real.sqrt F + Real.sqrt M) ≤
      κ * M * |a| + C * κ ^ 2 * Real.sqrt M)
    (hPoly : |a| * M ^ (1 / 4 : ℝ) ≤ K) :
    |Real.sqrt F - Real.sqrt M| ≤ (2 * K + Real.sqrt (2 * C)) * κ * M ^ (1 / 4 : ℝ) ∧
    (∀ F₂ M₂ C_M : ℝ, 0 ≤ F₂ → 0 < M₂ → 0 ≤ C_M →
      |Real.sqrt F₂ - Real.sqrt M₂| ≤ (2 * K + Real.sqrt (2 * C)) * κ * M₂ ^ (1 / 4 : ℝ) →
      Real.sqrt F ≤ C_M * M ^ (1 / 4 : ℝ) →
      Real.sqrt M₂ ≤ C_M * M₂ ^ (1 / 4 : ℝ) →
      |Real.sqrt (F * F₂) - Real.sqrt (M * M₂)| ≤
        2 * C_M * (2 * K + Real.sqrt (2 * C)) * κ * (M * M₂) ^ (1 / 4 : ℝ)) ∧
    (0 ≤ ℓ → ℓ ≤ κ ^ 2 → ℓ / κ ≤ Real.sqrt ℓ) ∧
    (κ ^ 2 ≤ ℓ → ℓ ≤ T → ℓ + Real.sqrt ℓ + κ ≤ (2 + Real.sqrt T) * Real.sqrt ℓ) :=
  Proofs.sqrt_density_comparison_and_increment_matching_proof F M a C K κ ℓ T hF hM hC hK hκ hT hDiff hPoly

/-- Section 6.5: `∑_{j ∈ ℕ³} (1 + |j|)^{-10} (1 + |j|)^5 < ∞`, used for the upper bound in the norm (6.2). -/
theorem hermite_series_summable :
    Summable (fun j : Fin 3 → ℕ =>
      hermiteWeight10 j * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ))) :=
  Proofs.hermite_series_summable_proof

/-- Section 6.5, the sum in the chaining argument. With `n = ⌈2 log₂(1/κ)⌉` and `0 < κ ≤ 1/2`,
`κ √(n + 1) + ∑_{k > n} 2^{-k/2} √(k + 1) ≤ C κ √(log(1/κ))`. -/
theorem dyadic_chaining_upper_rate :
    ∃ C_dyad : ℝ, 0 < C_dyad ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ (2 : ℝ)⁻¹ →
        let n : ℕ := Nat.ceil (2 * Real.log (1 / κ) / Real.log 2)
        κ * Real.sqrt ((n : ℝ) + 1) +
          (∑' k : ℕ, (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) *
            Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1)) ≤
          C_dyad * κ * Real.sqrt (Real.log (1 / κ)) :=
  Proofs.dyadic_chaining_upper_rate_proof

/-- Section 6.5, the lower bound of the coupling error from two hypotheses. `hMarkov` is a lower bound for a sequence
`bmUnitMax m`, which stands for `E max |Z_i|` over `m` independent standard normal variables. `hDecomp` compares the expected
largest increments of the two processes. The conclusions are `bmUnitMax m ≥ (1/2) √(log m)` for large `m`, and
`c_T κ √(log(1/κ)) ≤ (E E_sup²)^{1/2}` for small `κ` and every `IsIncrementCoupling`, Gaussian or not. -/
theorem coupling_lower_bound_core
    (T κ₁ σ_bm C_rem C_kin c_tail : ℝ)
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hσ : 0 < σ_bm) (hCrem : 0 ≤ C_rem) (hCkin : 0 ≤ C_kin)
    (hctail : 0 < c_tail)
    (ED_fl : ℝ → ℝ) (ED_kin : ℝ → ℝ → ℝ) (bmUnitMax : ℕ → ℝ) (remMaxInc : ℝ → ℝ)
    (hMarkov : ∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 1 ≤ t →
      let p : ℝ := min 1 (c_tail * t⁻¹ * Real.exp (-(t ^ 2) / 2))
      (1 - (1 - p) ^ m) * t ≤ bmUnitMax m)
    (hDecomp : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
      let m₀ : ℕ := Nat.floor (T / ℓ)
      ED_fl ℓ ≥ σ_bm * Real.sqrt ℓ * bmUnitMax m₀ - remMaxInc ℓ ∧
      remMaxInc ℓ ≤ C_rem * ℓ * Real.sqrt (Real.log (m₀ : ℝ)) ∧
      ED_kin κ ℓ ≤ C_kin * (ℓ / κ) * Real.sqrt (Real.log (m₀ : ℝ))) :
    (∃ m_min : ℕ, 2 ≤ m_min ∧ ∀ m : ℕ, m_min ≤ m →
      (1 / 2 : ℝ) * Real.sqrt (Real.log (m : ℝ)) ≤ bmUnitMax m) ∧
    (∃ c_T κ_star : ℝ, 0 < c_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsIncrementCoupling T κ ED_fl ED_kin Ω μ X_kin X_fl E_sup →
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ)) :=
  Proofs.coupling_lower_bound_core_proof
    T κ₁ σ_bm C_rem C_kin c_tail hT hκ₁ hσ hCrem hCkin hctail
    ED_fl ED_kin bmUnitMax remMaxInc hMarkov hDecomp

/-- Abstract form of the lower bound in (6.5) for the supremum itself. For every `IsPathCoupling` of the path laws of a record
`F` and small `κ`, the random variable `sup_{t ≤ T} ‖X_kin(t) - X_fl(t)‖_{-10}` is measurable and square integrable, and
its root mean square is at least `c_T κ √(log(1/κ))`. -/
theorem flu_main_coupling_rate_exact_sup (F : FluidSystem) :
    ∃ c_T κ_star : ℝ, 0 < c_T ∧ 0 < κ_star ∧ κ_star ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling F.T κ F.flPathLaw F.kinPathLaw F.fluidMaxInc F.kineticMaxInc
            Ω μ X_kin X_fl E_sup →
          let supCost : Ω → ℝ := fun ω =>
            sSup ((fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) '' Set.Icc 0 F.T)
          Measurable supCost ∧
          Integrable (fun ω => (supCost ω) ^ 2) μ ∧
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤
            Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂μ) :=
  Proofs.flu_main_coupling_rate_exact_sup_proof F

/-- Section 6.5, the upper bound in (6.5) from bounds of the coefficients. Let two random paths be continuous in the norm
(6.2). Let the difference of their coefficients with index `(j, c)` be centered Gaussian with standard deviation at most
`C (1 + |j|)^{5/2} κ`, with increments that are centered Gaussian with standard deviation at most
`C (1 + |j|)^{5/2} |t - s|^{1/2}`. Then the root mean square of `sup_{t ≤ T} ‖X_kin(t) - X_fl(t)‖_{-10}` is at most
`C_T κ √(log(1/κ))` for `0 < κ ≤ 1/2`, with `C_T` depending only on `T` and `C`. -/
theorem flu_main_coupling_rate_from_actual_gaussian_modes
    {T C_chain : ℝ} (hT : 0 < T) (hCc : 0 < C_chain) :
    ∃ C_T : ℝ, 0 < C_T ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {κ : ℝ}, 0 < κ → κ ≤ (2 : ℝ)⁻¹ →
        ∀ (X_kin X_fl : Ω → HermitePath4),
          Measurable X_kin → Measurable X_fl →
          (∀ ω : Ω, ContinuousOnH10 T (X_kin ω)) →
          (∀ ω : Ω, ContinuousOnH10 T (X_fl ω)) →
          (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc 0 T,
            let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
            ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5 * κ) ^ 2 ∧
              ProbabilityTheory.HasLaw (fun ω => X_kin ω t j c - X_fl ω t j c)
                (ProbabilityTheory.gaussianReal 0 v) μ) →
          (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
            let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
            ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5) ^ 2 * |t - s| ∧
              ProbabilityTheory.HasLaw
                (fun ω => (X_kin ω t j c - X_fl ω t j c) - (X_kin ω s j c - X_fl ω s j c))
                (ProbabilityTheory.gaussianReal 0 v) μ) →
          let supCost : Ω → ℝ := fun ω =>
            sSup ((fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) '' Set.Icc 0 T)
          Integrable (fun ω => (supCost ω) ^ 2) μ ∧
          Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂μ) ≤
            C_T * κ * Real.sqrt (Real.log (1 / κ)) :=
  Proofs.flu_main_coupling_rate_from_actual_gaussian_modes_proof hT hCc

/-- Section 6.5, short times (6.21). Let `4 ℓ ≤ T`. Let the increments of `X_fl` over `m₀ = ⌊T/ℓ⌋` intervals of length `ℓ` be `B k + R k`, with
independent `B k` of law `N(0, σ² ℓ)` and centered Gaussian `R k` of standard deviation at most `C_r ℓ`. Let the
increments of `X_kin` be centered Gaussian with standard deviation at most `C_k ℓ/κ`. Then the expected largest increment
of `X_fl` is at least `σ √ℓ` times `E max |Z_i|` over `m₀` independent standard normal variables, minus
`E max |R k|`. The last term is at most `2 C_r ℓ √(log m₀)`, and the expected largest increment of `X_kin` is at most
`2 C_k (ℓ/κ) √(log m₀)`. -/
theorem short_time_inc_decomp_from_gaussian_increments
    {Ω_fl Ω_kin : Type} [MeasurableSpace Ω_fl] [MeasurableSpace Ω_kin]
    (μ_fl : Measure Ω_fl) [IsProbabilityMeasure μ_fl]
    (μ_kin : Measure Ω_kin) [IsProbabilityMeasure μ_kin]
    {T κ ℓ σ_bm C_r C_k : ℝ}
    (hT : 0 < T) (hκ : 0 < κ) (hℓ : 0 < ℓ) (h4ℓ : 4 * ℓ ≤ T)
    (hσ : 0 < σ_bm) (hCr : 0 < C_r) (hCk : 0 < C_k)
    (X_fl : Ω_fl → ℝ → ℝ) (X_kin : Ω_kin → ℝ → ℝ)
    (B R : Fin (Nat.floor (T / ℓ)) → Ω_fl → ℝ)
    (hDecomp : ∀ ω : Ω_fl, ∀ k : Fin (Nat.floor (T / ℓ)),
      X_fl ω (((k : ℕ) : ℝ) * ℓ + ℓ) - X_fl ω (((k : ℕ) : ℝ) * ℓ) = B k ω + R k ω)
    (hB_indep : ProbabilityTheory.iIndepFun B μ_fl)
    (hB_law : ∀ k : Fin (Nat.floor (T / ℓ)),
      ProbabilityTheory.HasLaw (B k)
        (ProbabilityTheory.gaussianReal 0 ⟨σ_bm ^ 2 * ℓ, by positivity⟩) μ_fl)
    (hR_law : ∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_r * ℓ) ^ 2 ∧
      ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) μ_fl)
    (hK_law : ∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_k * (ℓ / κ)) ^ 2 ∧
      ProbabilityTheory.HasLaw
        (fun ω => X_kin ω ((((k : ℕ) : ℝ) + 1) * ℓ) - X_kin ω (((k : ℕ) : ℝ) * ℓ))
        (ProbabilityTheory.gaussianReal 0 v) μ_kin) :
    let m₀ : ℕ := Nat.floor (T / ℓ)
    let hne : (Finset.univ : Finset (Fin m₀)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.floor_pos.mpr
        (by rw [one_le_div hℓ]; linarith)))
    let remMax : ℝ := ∫ ω, (Finset.univ : Finset (Fin m₀)).sup' hne (fun k => |R k ω|) ∂μ_fl
    (∫ ω, maxAbsInc T ℓ (X_fl ω) ∂μ_fl) ≥ σ_bm * Real.sqrt ℓ * stdNormalMaxExpect m₀ - remMax ∧
    remMax ≤ (2 * C_r) * ℓ * Real.sqrt (Real.log (m₀ : ℝ)) ∧
    (∫ ω, maxAbsInc T ℓ (X_kin ω) ∂μ_kin) ≤ (2 * C_k) * (ℓ / κ) * Real.sqrt (Real.log (m₀ : ℝ)) :=
  Proofs.short_time_inc_decomp_from_gaussian_increments_proof μ_fl μ_kin hT hκ hℓ h4ℓ hσ hCr hCk
    X_fl X_kin B R hDecomp hB_indep hB_law hR_law hK_law

/-- Section 6.5, both bounds of (6.5) from hypotheses on one pair of paths for each `κ`. The pair has the given path laws and
paths that are continuous in the norm (6.2). The differences of the coefficients satisfy the Gaussian bounds of
`flu_main_coupling_rate_from_actual_gaussian_modes`, and the increments of the ground temperature mode split as in
`short_time_inc_decomp_from_gaussian_increments`. The pair need not be jointly Gaussian. Then for small `κ` the error of
this pair is at most `C_T κ √(log(1/κ))`, and the error of every `IsPathCoupling` of the same path laws is at least
`c_T κ √(log(1/κ))`. -/
theorem flu_main_coupling_rate_from_literal_gaussian_paths
    {T κ₁ C_chain σ_bm C_r C_k : ℝ}
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hCc : 0 < C_chain)
    (hσ : 0 < σ_bm) (hCr : 0 < C_r) (hCk : 0 < C_k)
    (flPathLaw : Measure HermitePath4) (kinPathLaw : ℝ → Measure HermitePath4)
    (Ω₀ : ℝ → Type) (mΩ₀ : ∀ κ : ℝ, MeasurableSpace (Ω₀ κ))
    (μ₀ : ∀ κ : ℝ, @Measure (Ω₀ κ) (mΩ₀ κ))
    (hProb₀ : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @IsProbabilityMeasure (Ω₀ κ) (mΩ₀ κ) (μ₀ κ))
    (X_kin X_fl : ∀ κ : ℝ, Ω₀ κ → HermitePath4)
    (hKinMeas : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @Measurable (Ω₀ κ) HermitePath4 (mΩ₀ κ) _ (X_kin κ))
    (hFlMeas : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @Measurable (Ω₀ κ) HermitePath4 (mΩ₀ κ) _ (X_fl κ))
    (hKinLaw : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → Measure.map (X_kin κ) (μ₀ κ) = kinPathLaw κ)
    (hFlLaw : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → Measure.map (X_fl κ) (μ₀ κ) = flPathLaw)
    (hKinCont : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ ω : Ω₀ κ, ContinuousOnH10 T (X_kin κ ω))
    (hFlCont : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ ω : Ω₀ κ, ContinuousOnH10 T (X_fl κ ω))
    (hDiffMargin : ∀ κ : ℝ, 0 < κ → κ ≤ min κ₁ (2 : ℝ)⁻¹ →
      ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc 0 T,
        let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5 * κ) ^ 2 ∧
          ProbabilityTheory.HasLaw (fun ω => X_kin κ ω t j c - X_fl κ ω t j c)
            (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ))
    (hDiffInc : ∀ κ : ℝ, 0 < κ → κ ≤ min κ₁ (2 : ℝ)⁻¹ →
      ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5) ^ 2 * |t - s| ∧
          ProbabilityTheory.HasLaw
            (fun ω => (X_kin κ ω t j c - X_fl κ ω t j c) - (X_kin κ ω s j c - X_fl κ ω s j c))
            (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ))
    (hShortTimeBlocks : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → (hℓ : 0 < ℓ) → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
      let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
      ∃ (B R : Fin (Nat.floor (T / ℓ)) → Ω₀ κ → ℝ),
        (∀ ω : Ω₀ κ, ∀ k : Fin (Nat.floor (T / ℓ)),
          X_fl κ ω (((k : ℕ) : ℝ) * ℓ + ℓ) 0 tempCoord - X_fl κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord =
            B k ω + R k ω) ∧
        ProbabilityTheory.iIndepFun B (μ₀ κ) ∧
        (∀ k : Fin (Nat.floor (T / ℓ)),
          ProbabilityTheory.HasLaw (B k)
            (ProbabilityTheory.gaussianReal 0 ⟨σ_bm ^ 2 * ℓ, mul_nonneg (sq_nonneg _) hℓ.le⟩) (μ₀ κ)) ∧
        (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_r * ℓ) ^ 2 ∧
          ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ)) ∧
        (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_k * (ℓ / κ)) ^ 2 ∧
          ProbabilityTheory.HasLaw
            (fun ω => X_kin κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) 0 tempCoord -
              X_kin κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord)
            (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ))) :
    let fluidMax : ℝ → ℝ := fun ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂flPathLaw
    let kinMax : ℝ → ℝ → ℝ := fun κ ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂(kinPathLaw κ)
    ∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
        let supCost₀ : Ω₀ κ → ℝ := fun ω =>
          sSup ((fun t => hermiteDistNeg10 (X_kin κ ω t) (X_fl κ ω t)) '' Set.Icc 0 T)
        (Integrable (fun ω => (supCost₀ ω) ^ 2) (μ₀ κ) ∧
         Real.sqrt (∫ ω, (supCost₀ ω) ^ 2 ∂(μ₀ κ)) ≤
           C_T * κ * Real.sqrt (Real.log (1 / κ))) ∧
        (∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (Y_kin Y_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax Ω μ Y_kin Y_fl E_sup →
          let supCost : Ω → ℝ := fun ω =>
            sSup ((fun t => hermiteDistNeg10 (Y_kin ω t) (Y_fl ω t)) '' Set.Icc 0 T)
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤
            Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂μ)) :=
  Proofs.flu_main_coupling_rate_from_literal_gaussian_paths_proof hT hκ₁ hCc hσ hCr hCk
    flPathLaw kinPathLaw Ω₀ mΩ₀ μ₀ hProb₀ X_kin X_fl hKinMeas hFlMeas hKinLaw hFlLaw
    hKinCont hFlCont hDiffMargin hDiffInc hShortTimeBlocks

/-- Section 6.3, the error bound (6.17) from an energy estimate. The functions stand for the terms of (6.8) for the error
`h^κ - h_0 - corrector`. Suppose that they satisfy the energy estimate, that the data have the displayed orders in `κ`,
and that the corrector is at most `C κ N₅`. Then `‖h^κ(s) - h_0(s)‖ ≤ C_strong κ N₅` for `s ≤ t`, and the `L²` norm in time
of `κ⁻¹ Q h^κ - χ` is at most `C_strong κ N₅`. The time integral is zero for `t = 0`. -/
theorem adjoint_corrector_strong_error
    {T δ C_E κ_e C_term C_PR C_QR C_corr : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hCE : 0 < C_E) (hκe : 0 < κ_e)
    (hCterm : 0 ≤ C_term) (hCPR : 0 ≤ C_PR) (hCQR : 0 ≤ C_QR) (hCcorr : 0 ≤ C_corr) :
    ∃ C_strong : ℝ, 0 < C_strong ∧
      ∀ {κ t N₅ : ℝ}, 0 < κ → κ ≤ κ_e → 0 ≤ t → t ≤ T → 0 ≤ N₅ →
      ∀ (eHM1_err eQHvarpi_err dVM1_err dVvarpi_err : ℝ → ℝ)
        (normX_diff_h0 normX_corr qDiffChiSq : ℝ → ℝ)
        (termXSq intPR intQR : ℝ),
        0 ≤ termXSq → termXSq ≤ (C_term * κ * N₅) ^ 2 →
        0 ≤ intPR → intPR ≤ (C_PR * κ * N₅) ^ 2 →
        0 ≤ intQR → intQR ≤ (C_QR * N₅) ^ 2 →
        (∀ s ∈ Set.Icc 0 t, 0 ≤ eHM1_err s ∧ 0 ≤ eQHvarpi_err s ∧
          0 ≤ dVM1_err s ∧ 0 ≤ dVvarpi_err s ∧ 0 ≤ normX_diff_h0 s ∧ 0 ≤ normX_corr s) →
        IntegrableOn dVM1_err (Set.Icc 0 t) →
        IntegrableOn dVvarpi_err (Set.Icc 0 t) →
        (∀ s ∈ Set.Icc 0 t,
          normX_diff_h0 s ≤ Real.sqrt (eHM1_err s + δ * eQHvarpi_err s) + normX_corr s ∧
          normX_corr s ≤ C_corr * κ * N₅) →
        (∀ s ∈ Set.Icc 0 t, qDiffChiSq s = (κ ^ 2)⁻¹ * dVvarpi_err s) →
        (∀ s ∈ Set.Icc 0 t,
          eHM1_err s + δ * eQHvarpi_err s ≤ C_E * (termXSq + intPR + κ ^ 2 * intQR)) →
        ((κ ^ 2)⁻¹ * ∫ s in Set.Icc 0 t, (dVM1_err s + δ * dVvarpi_err s) ≤
          C_E * (termXSq + intPR + κ ^ 2 * intQR)) →
        (∀ s ∈ Set.Icc 0 t, normX_diff_h0 s ≤ C_strong * κ * N₅) ∧
        Real.sqrt (∫ s in Set.Icc 0 t, qDiffChiSq s) ≤ C_strong * κ * N₅ ∧
        (∀ s ∈ Set.Icc 0 t,
          normX_diff_h0 s + Real.sqrt (∫ s' in Set.Icc 0 t, qDiffChiSq s') ≤
            2 * C_strong * κ * N₅) ∧
        (t = 0 → (∫ s in Set.Icc 0 t, qDiffChiSq s) = 0) :=
  Proofs.adjoint_corrector_strong_error_proof
    hT hδ hCE hκe hCterm hCPR hCQR hCcorr

/-- Section 6.5. For large `m` the expected maximum of `|Z_1|, ..., |Z_m|`, for independent standard normal variables, is at
least `(1/2) √(log m)`. -/
theorem stdNormalMaxExpect_sqrt_log_lower_bound :
    ∃ m_min : ℕ, 2 ≤ m_min ∧
      ∀ m : ℕ, m_min ≤ m →
        (1 / 2 : ℝ) * Real.sqrt (Real.log (m : ℝ)) ≤ stdNormalMaxExpect m :=
  Proofs.stdNormalMaxExpect_sqrt_log_lower_bound

/-- Section 6.5, chaining in `L²`. Let `Y` have continuous paths on `[0, T]`, let `Y_t` be centered Gaussian with variance at
most `(A κ)²`, and let `Y_t - Y_s` be centered Gaussian with variance at most `A² |t - s|`. For `0 < κ ≤ 1/2`,
`(E sup_{t ≤ T} |Y_t|²)^{1/2} ≤ C A (1 + √T) κ √(log(1/κ))` with a universal `C`. -/
theorem gaussian_process_dyadic_chaining_L2 :
    ∃ C_ch : ℝ, 0 < C_ch ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (T A κ : ℝ), 0 < T → 0 < A → 0 < κ → κ ≤ (2 : ℝ)⁻¹ →
        ∀ (Y : ℝ → Ω → ℝ),
        (∀ ω, ContinuousOn (fun t => Y t ω) (Set.Icc 0 T)) →
        (∀ t ∈ Set.Icc 0 T, ∃ v : NNReal, (v : ℝ) ≤ (A * κ) ^ 2 ∧
          ProbabilityTheory.HasLaw (Y t) (ProbabilityTheory.gaussianReal 0 v) μ) →
        (∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∃ v : NNReal, (v : ℝ) ≤ A ^ 2 * |t - s| ∧
          ProbabilityTheory.HasLaw (fun ω => Y t ω - Y s ω) (ProbabilityTheory.gaussianReal 0 v) μ) →
        let S : Ω → ℝ := fun ω => sSup ((fun t => |Y t ω|) '' Set.Icc 0 T)
        Integrable (fun ω => (S ω) ^ 2) μ ∧
        Real.sqrt (∫ ω, (S ω) ^ 2 ∂μ) ≤
          C_ch * A * (1 + Real.sqrt T) * κ * Real.sqrt (Real.log (1 / κ)) :=
  Proofs.gaussian_process_dyadic_chaining_L2_proof

/-- Section 6.5. If `X` and `Y` are continuous on `[0, T]` in the norm (6.2), then so is `X - Y`, and the function
`t ↦ ‖X(t) - Y(t)‖_{-10}` is continuous on `[0, T]`. -/
theorem continuousOnH10_sub_and_dist {T : ℝ} {X Y : HermitePath4}
    (hX : ContinuousOnH10 T X) (hY : ContinuousOnH10 T Y) :
    ContinuousOnH10 T (fun t j c => X t j c - Y t j c) ∧
    ContinuousOn (fun t => hermiteDistNeg10 (X t) (Y t)) (Set.Icc 0 T) :=
  Proofs.continuousOnH10_sub_and_dist hX hY

/-- Section 6.5, the maximum `M` of `|Z_i|` over a finite nonempty set `s` of centered Gaussian variables with variances at
most `σ²`. They need not be independent, and a variance may be zero. `E M ≤ σ √(2 log(2|s|))`,
`P(M ≥ r) ≤ 2 |s| exp(-r²/(2σ²))` for `r ≥ 0`, and `E M² ≤ 2 σ² (log(2|s|) + 1)`. -/
theorem finite_gaussian_max_upper_bound
    {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (hs : s.Nonempty) (σ : ℝ) (hσ : 0 < σ)
    (v : ι → NNReal) (hv : ∀ i ∈ s, (v i : ℝ) ≤ σ ^ 2)
    (Z : ι → Ω → ℝ)
    (hLaw : ∀ i ∈ s, ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 (v i)) μ) :
    let M : Ω → ℝ := fun ω => s.sup' hs (fun i => |Z i ω|)
    Integrable M μ ∧
    (∫ ω, M ω ∂μ) ≤ σ * Real.sqrt (2 * Real.log (2 * (s.card : ℝ))) ∧
    (∀ r : ℝ, 0 ≤ r →
      μ.real {ω | r ≤ M ω} ≤ 2 * (s.card : ℝ) * Real.exp (-(r ^ 2) / (2 * σ ^ 2))) ∧
    Integrable (fun ω => (M ω) ^ 2) μ ∧
    (∫ ω, (M ω) ^ 2 ∂μ) ≤ 2 * σ ^ 2 * (Real.log (2 * (s.card : ℝ)) + 1) :=
  Proofs.finite_gaussian_max_upper_bound_proof μ s hs σ hσ v hv Z hLaw

/-- Section 6.5. On the product space `(ℕ → ℝ, N(0, 1)^ℕ)` there is a Brownian motion on `[0, 1]` with continuous paths:
`B(0) = 0`, `B(t) - B(s)` has the law `N(0, |t - s|)`, and the increments over finitely many ordered intervals without
overlap are independent. -/
theorem brownian_motion_levy_ciesielski_exists :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
    ∃ B : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ ω, B ω ⟨0, le_rfl, zero_le_one⟩ = 0) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, Measurable (fun ω => B ω t)) ∧
      (∀ s t : Set.Icc (0 : ℝ) 1,
        ProbabilityTheory.HasLaw (fun ω => B ω t - B ω s)
          (ProbabilityTheory.gaussianReal 0 ⟨|(t : ℝ) - (s : ℝ)|, abs_nonneg _⟩) μ) ∧
      (∀ (m : ℕ) (a b : Fin m → Set.Icc (0 : ℝ) 1),
        (∀ i : Fin m, (a i : ℝ) ≤ (b i : ℝ)) →
        (∀ i j : Fin m, i < j → (b i : ℝ) ≤ (a j : ℝ)) →
        ProbabilityTheory.iIndepFun (fun (i : Fin m) (ω : ℕ → ℝ) => B ω (b i) - B ω (a i)) μ) :=
  Proofs.brownian_motion_levy_ciesielski_exists_proof

/-- Section 6.5, an example for the hypotheses of `flu_main_coupling_rate_from_literal_gaussian_paths`, with `T = 1`. It is a
model and not the law in Theorem 6.1. On `(ℕ → ℝ, N(0, 1)^ℕ)` there is a path `X_fl` whose ground temperature mode is zero
for `t ≤ 0` and has the increments of a Brownian motion on `[0, 1]`. The path `X_kin κ` has as its ground temperature mode
the average of that of `X_fl` over `[t - κ², t]`. For `0 < κ ≤ 1/2` the paths have the continuity, the Gaussian bounds and
the short-time decomposition that the theorem asks for. For small `κ` the pair is an `IsPathCoupling` with error at most
`C_T κ √(log(1/κ))`, and every `IsPathCoupling` of the same laws has error at least `c_T κ √(log(1/κ))`. -/
theorem literal_gaussian_path_coupling_realization_exists :
    let T : ℝ := 1
    let κ₁ : ℝ := (2 : ℝ)⁻¹
    let C_chain : ℝ := 2
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
    ∃ (X_fl : (ℕ → ℝ) → HermitePath4) (X_kin : ℝ → (ℕ → ℝ) → HermitePath4),
      let flPathLaw : Measure HermitePath4 := μ.map X_fl
      let kinPathLaw : ℝ → Measure HermitePath4 := fun κ => μ.map (X_kin κ)
      let fluidMax : ℝ → ℝ := fun ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂flPathLaw
      let kinMax : ℝ → ℝ → ℝ := fun κ ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂(kinPathLaw κ)
      (∀ ω, ∀ t ≤ (0 : ℝ), X_fl ω t 0 tempCoord = 0) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ProbabilityTheory.HasLaw (fun ω => X_fl ω t 0 tempCoord - X_fl ω s 0 tempCoord)
          (ProbabilityTheory.gaussianReal 0 ⟨|t - s|, abs_nonneg _⟩) μ) ∧
      (∀ (m : ℕ) (a b : Fin m → ℝ),
        (∀ i : Fin m, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) →
        (∀ i j : Fin m, i < j → b i ≤ a j) →
        ProbabilityTheory.iIndepFun
          (fun (i : Fin m) (ω : ℕ → ℝ) =>
            X_fl ω (b i) 0 tempCoord - X_fl ω (a i) 0 tempCoord) μ) ∧
      (∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
        (∀ ω t, X_kin κ ω t 0 tempCoord =
          (1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, X_fl ω r 0 tempCoord) ∧
        Measurable (X_kin κ) ∧
        Measurable X_fl ∧
        (∀ ω, ContinuousOnH10 T (X_kin κ ω)) ∧
        (∀ ω, ContinuousOnH10 T (X_fl ω)) ∧
        (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc 0 T,
          let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
          ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5 * κ) ^ 2 ∧
            ProbabilityTheory.HasLaw (fun ω => X_kin κ ω t j c - X_fl ω t j c)
              (ProbabilityTheory.gaussianReal 0 v) μ) ∧
        (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
          let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
          ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5) ^ 2 * |t - s| ∧
            ProbabilityTheory.HasLaw
              (fun ω => (X_kin κ ω t j c - X_fl ω t j c) - (X_kin κ ω s j c - X_fl ω s j c))
              (ProbabilityTheory.gaussianReal 0 v) μ) ∧
        (∀ (ℓ : ℝ) (hℓ : 0 < ℓ), ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
          ∃ (B R : Fin (Nat.floor (T / ℓ)) → (ℕ → ℝ) → ℝ),
            (∀ ω : ℕ → ℝ, ∀ k : Fin (Nat.floor (T / ℓ)),
              X_fl ω (((k : ℕ) : ℝ) * ℓ + ℓ) 0 tempCoord -
                X_fl ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord = B k ω + R k ω) ∧
            ProbabilityTheory.iIndepFun B μ ∧
            (∀ k : Fin (Nat.floor (T / ℓ)),
              ProbabilityTheory.HasLaw (B k) (ProbabilityTheory.gaussianReal 0 ⟨ℓ, hℓ.le⟩) μ) ∧
            (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ ℓ ^ 2 ∧
              ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) μ) ∧
            (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (ℓ / κ) ^ 2 ∧
              ProbabilityTheory.HasLaw
                (fun ω => X_kin κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) 0 tempCoord -
                  X_kin κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord)
                (ProbabilityTheory.gaussianReal 0 v) μ))) ∧
      (∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧
        ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
          let supCost₀ : (ℕ → ℝ) → ℝ := fun ω =>
            sSup ((fun t => hermiteDistNeg10 (X_kin κ ω t) (X_fl ω t)) '' Set.Icc 0 T)
          IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax
            (ℕ → ℝ) μ (X_kin κ) X_fl supCost₀ ∧
          (Integrable (fun ω => (supCost₀ ω) ^ 2) μ ∧
           Real.sqrt (∫ ω, (supCost₀ ω) ^ 2 ∂μ) ≤
             C_T * κ * Real.sqrt (Real.log (1 / κ))) ∧
          (∀ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω)
            (Y_kin Y_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
            IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax Ω ν Y_kin Y_fl E_sup →
            let supCost : Ω → ℝ := fun ω =>
              sSup ((fun t => hermiteDistNeg10 (Y_kin ω t) (Y_fl ω t)) '' Set.Icc 0 T)
            c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤
              Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂ν))) :=
  ⟨Proofs.bmHermitePath, Proofs.mollBMHermitePath, Proofs.literal_gaussian_path_coupling_realization_exists_proof⟩

/-- Section 6.5, an example with the temperature of the equilibrium fluid in the ground Hermite mode, for `D > 0` and
`T = 1`. On `(ℕ → ℝ, N(0, 1)^ℕ)` there is a path `X_fl` whose ground temperature mode on `[-1/4, 1]` is a centered Gaussian
process with the covariance `(2/5) (1 + D |t - s|)^{-3/2}` (`eqGroundTempCov`), so its variance at `t = 0` is `2/5`. This
covariance `K` satisfies `K(h)² < K(2h) K(0)` for `h > 0`, so the process is not an Ornstein-Uhlenbeck process.

The path `X_kin κ` has as its ground temperature mode the average of that of `X_fl` over `[t - κ², t]`. It is a model and
not the kinetic field. For `0 < κ ≤ 1/2` the difference of the two modes has variance at most `(3D/(2c)) κ²`. Over short
intervals of length `ℓ` the increments of `X_fl` are sums of independent variables of variance `(3D/c) ℓ` and remainders
of variance at most `15 D² ℓ² / (4c)`. For small `κ` the pair is an `IsPathCoupling` with error at most
`C_T κ √(log(1/κ))`, and every `IsPathCoupling` of the same laws has error at least `c_T κ √(log(1/κ))`. For the kinetic
field, all modes and moving backgrounds the theorem is `fluctuation_coupling_rate` in `Paper/FluctuationTheorem.lean`. -/
theorem equilibrium_ground_mode_path_coupling_realization_exists
    {D : ℝ} (hD : 0 < D) :
    let T : ℝ := 1
    let κ₁ : ℝ := (2 : ℝ)⁻¹
    let σ_D : ℝ := Real.sqrt (3 * D / thermalHeatCapacity)
    let C_rem : ℝ := Real.sqrt (15 / (4 * thermalHeatCapacity)) * D
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
    ∃ (X_fl : (ℕ → ℝ) → HermitePath4) (X_kin : ℝ → (ℕ → ℝ) → HermitePath4),
      let flPathLaw : Measure HermitePath4 := μ.map X_fl
      let kinPathLaw : ℝ → Measure HermitePath4 := fun κ => μ.map (X_kin κ)
      let fluidMax : ℝ → ℝ := fun ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂flPathLaw
      let kinMax : ℝ → ℝ → ℝ := fun κ ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂(kinPathLaw κ)
      ProbabilityTheory.IsGaussianProcess
        (fun (t : Set.Icc (-(1 / 4 : ℝ)) 1) ω => X_fl ω (t : ℝ) 0 tempCoord) μ ∧
      (∀ t s : Set.Icc (-(1 / 4 : ℝ)) 1,
        Integrable (fun ω => X_fl ω (t : ℝ) 0 tempCoord) μ ∧
        (∫ ω, X_fl ω (t : ℝ) 0 tempCoord ∂μ) = 0 ∧
        Integrable (fun ω => X_fl ω (t : ℝ) 0 tempCoord * X_fl ω (s : ℝ) 0 tempCoord) μ ∧
        (∫ ω, X_fl ω (t : ℝ) 0 tempCoord * X_fl ω (s : ℝ) 0 tempCoord ∂μ) =
          eqGroundTempCov D (t : ℝ) (s : ℝ)) ∧
      (∫ ω, (X_fl ω 0 0 tempCoord) ^ 2 ∂μ) = 2 / 5 ∧
      (∀ h : ℝ, 0 < h →
        (eqGroundTempCov D h 0) ^ 2 < eqGroundTempCov D (2 * h) 0 * eqGroundTempCov D 0 0) ∧
      (∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
        (∀ ω t, X_kin κ ω t 0 tempCoord =
          (1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, X_fl ω r 0 tempCoord) ∧
        Measurable (X_kin κ) ∧
        Measurable X_fl ∧
        (∀ ω, ContinuousOnH10 T (X_kin κ ω)) ∧
        (∀ ω, ContinuousOnH10 T (X_fl ω)) ∧
        (∀ t ∈ Set.Icc 0 T,
          ∃ v : NNReal, (v : ℝ) ≤ (σ_D ^ 2 / 2) * κ ^ 2 ∧
            ProbabilityTheory.HasLaw (fun ω => X_kin κ ω t 0 tempCoord - X_fl ω t 0 tempCoord)
              (ProbabilityTheory.gaussianReal 0 v) μ) ∧
        (∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
          ∃ v : NNReal, (v : ℝ) ≤ (2 * σ_D) ^ 2 * |t - s| ∧
            ProbabilityTheory.HasLaw
              (fun ω => (X_kin κ ω t 0 tempCoord - X_fl ω t 0 tempCoord) -
                (X_kin κ ω s 0 tempCoord - X_fl ω s 0 tempCoord))
              (ProbabilityTheory.gaussianReal 0 v) μ) ∧
        (∀ (ℓ : ℝ) (hℓ : 0 < ℓ), ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
          ∃ (B R : Fin (Nat.floor (T / ℓ)) → (ℕ → ℝ) → ℝ),
            (∀ ω : ℕ → ℝ, ∀ k : Fin (Nat.floor (T / ℓ)),
              X_fl ω (((k : ℕ) : ℝ) * ℓ + ℓ) 0 tempCoord -
                X_fl ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord = B k ω + R k ω) ∧
            ProbabilityTheory.iIndepFun B μ ∧
            (∀ k : Fin (Nat.floor (T / ℓ)),
              ProbabilityTheory.HasLaw (B k)
                (ProbabilityTheory.gaussianReal 0 ⟨σ_D ^ 2 * ℓ, mul_nonneg (sq_nonneg _) hℓ.le⟩) μ) ∧
            (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_rem * ℓ) ^ 2 ∧
              ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) μ) ∧
            (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (σ_D * (ℓ / κ)) ^ 2 ∧
              ProbabilityTheory.HasLaw
                (fun ω => X_kin κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) 0 tempCoord -
                  X_kin κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord)
                (ProbabilityTheory.gaussianReal 0 v) μ))) ∧
      (∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧
        ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
          let supCost₀ : (ℕ → ℝ) → ℝ := fun ω =>
            sSup ((fun t => hermiteDistNeg10 (X_kin κ ω t) (X_fl ω t)) '' Set.Icc 0 T)
          IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax
            (ℕ → ℝ) μ (X_kin κ) X_fl supCost₀ ∧
          (Integrable (fun ω => (supCost₀ ω) ^ 2) μ ∧
           Real.sqrt (∫ ω, (supCost₀ ω) ^ 2 ∂μ) ≤
             C_T * κ * Real.sqrt (Real.log (1 / κ))) ∧
          (∀ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω)
            (Y_kin Y_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
            IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax Ω ν Y_kin Y_fl E_sup →
            let supCost : Ω → ℝ := fun ω =>
              sSup ((fun t => hermiteDistNeg10 (Y_kin ω t) (Y_fl ω t)) '' Set.Icc 0 T)
            c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤
              Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂ν))) :=
  ⟨Proofs.eqGroundHermitePath D hD, Proofs.mollEqGroundHermitePath D hD,
    Proofs.equilibrium_ground_mode_path_coupling_realization_exists_proof hD⟩

/-- Section 6, the stationary Gaussian solution `(U, Θ)` of (6.3)-(6.4) for the fluid in equilibrium, for `D > 0` and `ν > 0`,
on the product space `(ℕ → ℝ, N(0, 1)^ℕ)`. It is defined for all times `t ∈ ℝ` and all tests `w ∈ L²(ℝ³)³`, `ψ ∈ L²(ℝ³)`.
1. `ℱ` is a linear isometry on `L²(ℝ³)`. On `L¹ ∩ L²` it is `(2π)^{-3/2}` times `fourierTransform3D`.
2. Every finite linear combination of values of `U` and `Θ` is centered Gaussian.
3. `U` has the covariance `∫ Re ((P_k ℱw₁) · conj (P_k ℱw₂)) e^{-ν |k|² |t - s|} dk`. Its variance is `∑_a ‖w_a‖²` for a test
   without divergence, and `U_t(w) = 0` almost surely for a gradient `w`.
4. `Θ` has the covariance `(1/c) ∫ Re (ℱψ₁ conj ℱψ₂) e^{-D |k|² |t - s|} dk` and the variance `(1/c) ‖ψ‖²`, which is `2/5` for
   `‖ψ‖ = 1`. On `L¹ ∩ L²` the covariance is `eqCrossCovFourier`. For some `ψ₀` of norm one it is `eqGroundTempCov`.
5. `U` and `Θ` are uncorrelated. Almost surely `U_t = U_init(t) + N_U(t)` and `Θ_t = Θ_init(t) + N_Θ(t)`, and the four
   parts are independent on all finite lists of tests and times. For `t ≥ 0` the variances of `N_U(t)` and `N_Θ(t)` have the
   factors `1 - e^{-2ν|k|²t}` and `1 - e^{-2D|k|²t}`.
6. The last part is algebra in `k`: the flux covariances of Theorem 6.1, contracted with `k`, give `2ν |k|² |P_k z|²` and
   `(4D/5) |k|² |ζ|²`.

The convergence of the kinetic field to the solution for a moving background is `fluctuation_convergence` in
`Paper/FluctuationTheorem.lean`. That the kinetic field is the limit of the hard-sphere gas is `volume_limit` in
`Paper/VolumeTheorem.lean`, which takes the published results of `Defs/HardSphereInputs.lean` and
`Defs/ExpansionInputs.lean` as hypotheses. -/
theorem equilibrium_fluid_field_realization_exists
    {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
    let P_leray : Vec3 → (Fin 3 → ℂ) → Fin 3 → ℂ := fun k z a =>
      if normSq3 k = 0 then 0
      else z a - ((∑ b : Fin 3, (k b : ℂ) * z b) / (normSq3 k : ℂ)) * (k a : ℂ)
    ∃ (ℱ : Lp ℝ 2 (volume : Measure Vec3) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure Vec3))
      (U U_init N_U : ℝ → (Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) → (ℕ → ℝ) → ℝ)
      (Θ Θ_init N_Θ : ℝ → Lp ℝ 2 (volume : Measure Vec3) → (ℕ → ℝ) → ℝ),
      (∀ (φ : Vec3 → ℝ), Integrable φ volume → ∀ (hφ2 : MemLp φ 2 volume),
        (ℱ (hφ2.toLp φ) : Vec3 → ℂ) =ᵐ[volume]
          fun k : Vec3 => (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * fourierTransform3D φ k) ∧
      (∀ (m₁ m₂ : ℕ) (t₁ : Fin m₁ → ℝ) (ws : Fin m₁ → Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (c₁ : Fin m₁ → ℝ)
         (t₂ : Fin m₂ → ℝ) (ψs : Fin m₂ → Lp ℝ 2 (volume : Measure Vec3)) (c₂ : Fin m₂ → ℝ),
        ∃ v : NNReal,
          ProbabilityTheory.HasLaw
            (fun ω => (∑ i : Fin m₁, c₁ i * U (t₁ i) (ws i) ω) +
                      (∑ j : Fin m₂, c₂ j * Θ (t₂ j) (ψs j) ω))
            (ProbabilityTheory.gaussianReal 0 v) μ) ∧
      (∀ (t s : ℝ) (w₁ w₂ : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)),
        Integrable (U t w₁) μ ∧
        (∫ ω, U t w₁ ω ∂μ) = 0 ∧
        Integrable (fun ω => U t w₁ ω * U s w₂ ω) μ ∧
        (∫ ω, U t w₁ ω * U s w₂ ω ∂μ) =
          ∫ k : Vec3,
            (∑ a : Fin 3,
              (P_leray k (fun b => ℱ (w₁ b) k) a *
                starRingEnd ℂ (P_leray k (fun b => ℱ (w₂ b) k) a)).re) *
              Real.exp (-(ν * normSq3 k * |t - s|))) ∧
      (∀ (t : ℝ) (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)),
        (∀ᵐ k : Vec3 ∂volume, (∑ a : Fin 3, (k a : ℂ) * ℱ (w a) k) = 0) →
        (∫ ω, (U t w ω) ^ 2 ∂μ) = ∑ a : Fin 3, ‖w a‖ ^ 2) ∧
      (∀ (t : ℝ) (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (ζ : Vec3 → ℂ),
        (∀ᵐ k : Vec3 ∂volume, ∀ a : Fin 3, ℱ (w a) k = (k a : ℂ) * ζ k) →
        (∫ ω, (U t w ω) ^ 2 ∂μ) = 0 ∧ (∀ᵐ ω ∂μ, U t w ω = 0)) ∧
      (∀ (t s : ℝ) (ψ₁ ψ₂ : Lp ℝ 2 (volume : Measure Vec3)),
        Integrable (Θ t ψ₁) μ ∧
        (∫ ω, Θ t ψ₁ ω ∂μ) = 0 ∧
        Integrable (fun ω => Θ t ψ₁ ω * Θ s ψ₂ ω) μ ∧
        (∫ ω, Θ t ψ₁ ω * Θ s ψ₂ ω ∂μ) =
          (1 / thermalHeatCapacity) *
            ∫ k : Vec3, (ℱ ψ₁ k * starRingEnd ℂ (ℱ ψ₂ k)).re *
              Real.exp (-(D * normSq3 k * |t - s|))) ∧
      (∀ (t : ℝ) (ψ : Lp ℝ 2 (volume : Measure Vec3)),
        (∫ ω, (Θ t ψ ω) ^ 2 ∂μ) = (1 / thermalHeatCapacity) * ‖ψ‖ ^ 2 ∧
        (‖ψ‖ = 1 → (∫ ω, (Θ t ψ ω) ^ 2 ∂μ) = 2 / 5)) ∧
      (∀ (t s : ℝ) (φ₁ φ₂ : Vec3 → ℝ),
         Integrable φ₁ volume → ∀ (h2₁ : MemLp φ₁ 2 volume),
         Integrable φ₂ volume → ∀ (h2₂ : MemLp φ₂ 2 volume),
        (∫ ω, Θ t (h2₁.toLp φ₁) ω * Θ s (h2₂.toLp φ₂) ω ∂μ) =
          eqCrossCovFourier D
            (fun k => (fourierTransform3D φ₁ k * starRingEnd ℂ (fourierTransform3D φ₂ k)).re) t s) ∧
      (∃ ψ₀ : Lp ℝ 2 (volume : Measure Vec3), ‖ψ₀‖ = 1 ∧
        ∀ t s : ℝ, (∫ ω, Θ t ψ₀ ω * Θ s ψ₀ ω ∂μ) = eqGroundTempCov D t s) ∧
      (∀ (t s : ℝ) (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (ψ : Lp ℝ 2 (volume : Measure Vec3)),
        (∫ ω, U t w ω * Θ s ψ ω ∂μ) = 0) ∧
      (∀ (t : ℝ) (w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3)) (ψ : Lp ℝ 2 (volume : Measure Vec3)),
        (∀ᵐ ω ∂μ, U t w ω = U_init t w ω + N_U t w ω) ∧
        (∀ᵐ ω ∂μ, Θ t ψ ω = Θ_init t ψ ω + N_Θ t ψ ω)) ∧
      (∀ (m : Fin 4 → ℕ)
         (tU0 : Fin (m 0) → ℝ) (wU0 : Fin (m 0) → Fin 3 → Lp ℝ 2 (volume : Measure Vec3))
         (tT0 : Fin (m 1) → ℝ) (ψT0 : Fin (m 1) → Lp ℝ 2 (volume : Measure Vec3))
         (tUF : Fin (m 2) → ℝ) (wUF : Fin (m 2) → Fin 3 → Lp ℝ 2 (volume : Measure Vec3))
         (tTF : Fin (m 3) → ℝ) (ψTF : Fin (m 3) → Lp ℝ 2 (volume : Measure Vec3)),
        let X : ∀ b : Fin 4, (ℕ → ℝ) → Fin (m b) → ℝ := fun b ω =>
          match b with
          | ⟨0, _⟩ => fun i => U_init (tU0 i) (wU0 i) ω
          | ⟨1, _⟩ => fun i => Θ_init (tT0 i) (ψT0 i) ω
          | ⟨2, _⟩ => fun i => N_U (tUF i) (wUF i) ω
          | ⟨3, _⟩ => fun i => N_Θ (tTF i) (ψTF i) ω
        ProbabilityTheory.iIndepFun X μ) ∧
      (∀ (t : ℝ), 0 ≤ t →
        (∀ w : Fin 3 → Lp ℝ 2 (volume : Measure Vec3),
          Integrable (U_init t w) μ ∧ (∫ ω, U_init t w ω ∂μ) = 0 ∧
          Integrable (N_U t w) μ ∧ (∫ ω, N_U t w ω ∂μ) = 0 ∧
          (∫ ω, (N_U t w ω) ^ 2 ∂μ) =
            ∫ k : Vec3, (∑ a : Fin 3, ‖P_leray k (fun b => ℱ (w b) k) a‖ ^ 2) *
              (1 - Real.exp (-(2 * ν * normSq3 k * t)))) ∧
        (∀ ψ : Lp ℝ 2 (volume : Measure Vec3),
          Integrable (Θ_init t ψ) μ ∧ (∫ ω, Θ_init t ψ ω ∂μ) = 0 ∧
          Integrable (N_Θ t ψ) μ ∧ (∫ ω, N_Θ t ψ ω ∂μ) = 0 ∧
          (∫ ω, (N_Θ t ψ ω) ^ 2 ∂μ) =
            (1 / thermalHeatCapacity) *
              ∫ k : Vec3, ‖ℱ ψ k‖ ^ 2 * (1 - Real.exp (-(2 * D * normSq3 k * t))))) ∧
      (∀ (k : Vec3) (z : Fin 3 → ℂ) (ζ : ℂ),
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          P_leray k z a * (k b : ℂ) * starRingEnd ℂ (P_leray k z c) * (k d : ℂ) *
            ((2 * ν * isotropicRank4 a b c d : ℝ) : ℂ)) =
          ((2 * ν * normSq3 k * (∑ a : Fin 3, ‖P_leray k z a‖ ^ 2) : ℝ) : ℂ) ∧
        (∑ a : Fin 3, ∑ b : Fin 3,
          ((k a : ℂ) * ζ) * starRingEnd ℂ ((k b : ℂ) * ζ) *
            (((2 * D / thermalHeatCapacity) * kroneckerDelta a b : ℝ) : ℂ)) =
          (((4 * D / 5) * normSq3 k * ‖ζ‖ ^ 2 : ℝ) : ℂ)) :=
  Proofs.equilibrium_fluid_field_realization_exists_proof hD hν

/-! ### Section 7: Giant Temperature Fluctuations in the Bulk -/

section SmoothPotentialStmt
open scoped ContDiff
/-- Section 7. For every `g ∈ ℝ³` there is a smooth function `b` with compact support and `∇b(0) = g`. Its gradient is smooth with
compact support too. -/
theorem smooth_compact_temperature_potential_exists (g : Vec3) :
    ∃ b : Vec3 → ℝ,
      ContDiff ℝ ∞ b ∧
      ContDiff ℝ ∞ (gradScalar3D b) ∧
      HasCompactSupport b ∧
      HasCompactSupport (gradScalar3D b) ∧
      gradScalar3D b 0 = g :=
  ⟨Proofs.smoothCompactPotential g, Proofs.smoothCompactPotential_properties g⟩
end SmoothPotentialStmt

/-- Corollary 7.2, a scaling limit of the heat flow. Let `φ ∈ L¹(ℝ³)`, `φ_A(y) = A^{3/2} φ(√A y)` and `a > 0`. Then
`‖p_a * φ_A‖_{L²} ≤ (8π a)^{-3/4} ‖φ‖_{L¹}`, and `p_a * φ_A → (∫ φ) p_a` in `L²` as `A → ∞`. -/
theorem heat_kernel_scaling_L2_approx
    {a : ℝ} (ha : 0 < a) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    (∀ A : ℝ, 0 < A →
      Integrable (fun x : Vec3 => (heatConv3D a (phiRescaled3D A φ) x) ^ 2) volume ∧
      Real.sqrt (∫ x : Vec3, (heatConv3D a (phiRescaled3D A φ) x) ^ 2) ≤
        (8 * Real.pi * a) ^ (-((3 : ℝ) / 4)) * ∫ z : Vec3, |φ z|) ∧
    (∀ A : ℝ, 0 < A →
      Integrable (fun x : Vec3 =>
        (heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) ^ 2) volume) ∧
    Tendsto (fun A : ℝ =>
        ∫ x : Vec3, (heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) ^ 2)
      atTop (nhds 0) :=
  Proofs.heat_kernel_scaling_L2_approx_proof ha φ hφ

/-- Corollary 7.2, the same limit integrated in time: `∫_0^t ‖p_{Dr} * φ_A - (∫ φ) p_{Dr}‖_{L²} dr → 0` as `A → ∞`, for `D, t > 0`
and `φ ∈ L¹(ℝ³)`. The bound `(8π D r)^{-3/4}` is integrable on `(0, t)` with integral `(8π D)^{-3/4} · 4 t^{1/4}`. -/
theorem heat_kernel_time_integrated_L2_approx
    {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    IntegrableOn (fun r : ℝ => (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) (Set.Ioo (0 : ℝ) t) ∧
    (∫ r in Set.Ioo (0 : ℝ) t, (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) =
      (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * (4 * t ^ ((1 : ℝ) / 4)) ∧
    Tendsto (fun A : ℝ =>
        ∫ r in Set.Ioo (0 : ℝ) t,
          Real.sqrt (∫ x : Vec3,
            (heatConv3D (D * r) (phiRescaled3D A φ) x -
             (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2))
      atTop (nhds 0) :=
  Proofs.heat_kernel_time_integrated_L2_approx_proof hD ht φ hφ

/-- Corollary 7.2, increments of the heat kernel in time.
1. `∫ p_a p_b = (4π(a + b))^{-3/2}`.
2. `‖p_{a+d} - p_a‖²_{L²}` has the displayed formula and is at most `(15/4) (4π)^{-3/2} d² (2a)^{-7/2}`.
3. `∫_0^h ‖p_{Dr}‖ dr + ∫_h^∞ ‖p_{D(r+h)} - p_{Dr}‖ dr ≤ C h^{1/4}`. With `p_{Dr} * φ_A` in place of `p_{Dr}` the bound is
   `C ‖φ‖_{L¹} h^{1/4}` for all `A > 0`. The constant depends on `D` only. -/
theorem heat_kernel_time_increment_L2_bound :
    (∀ a b : ℝ, 0 < a → 0 < b →
      (∫ x : Vec3, heatKernel3D a x * heatKernel3D b x) =
        (4 * Real.pi * (a + b)) ^ (-((3 : ℝ) / 2))) ∧
    (∀ a d : ℝ, 0 < a → 0 ≤ d →
      (∫ x : Vec3, (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2) =
        (4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)) +
        (4 * Real.pi * (2 * a + 2 * d)) ^ (-((3 : ℝ) / 2)) -
        2 * (4 * Real.pi * (2 * a + d)) ^ (-((3 : ℝ) / 2)) ∧
      (∫ x : Vec3, (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2) ≤
        (15 / 4 : ℝ) * (4 * Real.pi) ^ (-((3 : ℝ) / 2)) * d ^ 2 * (2 * a) ^ (-((7 : ℝ) / 2))) ∧
    (∀ D : ℝ, 0 < D → ∃ C_inc : ℝ, 0 < C_inc ∧ ∀ h : ℝ, 0 < h →
      (∫ r in Set.Ioo (0 : ℝ) h, Real.sqrt (∫ x : Vec3, (heatKernel3D (D * r) x) ^ 2)) +
      (∫ r in Set.Ioi h, Real.sqrt (∫ x : Vec3, (heatKernel3D (D * (r + h)) x - heatKernel3D (D * r) x) ^ 2)) ≤
        C_inc * h ^ ((1 : ℝ) / 4) ∧
      ∀ (φ : Vec3 → ℝ), Integrable φ volume → ∀ A : ℝ, 0 < A →
        (∫ r in Set.Ioo (0 : ℝ) h,
          Real.sqrt (∫ x : Vec3, (heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2)) +
        (∫ r in Set.Ioi h,
          Real.sqrt (∫ x : Vec3,
            (heatConv3D (D * (r + h)) (phiRescaled3D A φ) x -
             heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2)) ≤
          C_inc * (∫ z : Vec3, |φ z|) * h ^ ((1 : ℝ) / 4)) :=
  Proofs.heat_kernel_time_increment_L2_bound_proof

/-- Theorem 7.1, decay of `Δ e^{Dr Δ} φ` in `L²`, written with a function `phiHatSq` in place of `|φ̂|²`. If `phiHatSq` is
nonnegative and bounded and `|k|⁴ phiHatSq` is integrable, the norm is at most `C (1 + r)^{-7/4}`. If also
`phiHatSq(k) ≤ C₀ |k|²`, it is at most `C (1 + r)^{-9/4}`. -/
theorem laplacian_heat_decay_L2
    {D M : ℝ} (hD : 0 < D) (hM : 0 ≤ M)
    (phiHatSq : Vec3 → ℝ)
    (hNonneg : ∀ k : Vec3, 0 ≤ phiHatSq k)
    (hBound : ∀ k : Vec3, phiHatSq k ≤ M)
    (hIntLap : Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * phiHatSq k) volume) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) volume ∧
      Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) *
        ∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤
        C * (1 + r) ^ (-((7 : ℝ) / 4))) ∧
    (∀ C₀ : ℝ, 0 ≤ C₀ → (∀ k : Vec3, phiHatSq k ≤ C₀ * normSq3 k) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ r : ℝ, 0 ≤ r →
        Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤
          C' * (1 + r) ^ (-((9 : ℝ) / 4))) :=
  Proofs.laplacian_heat_decay_L2_proof hD hM phiHatSq hNonneg hBound hIntLap

/-- Theorem 7.1, the background gradient. If the components of a continuous field `∇b` are at most `M`, then so are those of
`(e^{Dτ Δ} ∇b)(x)`. If `R → ∞` and `t₀ / R² → α ≥ 0`, then `(e^{D (t₀ + s)/R² Δ} ∇b)(x / R) → (e^{Dα Δ} ∇b)(0)`. The choice
`t₀ = 0`, `α = 0` is the limit at fixed times. -/
theorem bulk_macroscopic_gradient_limit
    {D M : ℝ} (hD : 0 < D) (hM : 0 ≤ M)
    (gradB : Vec3 → Vec3) (hCont : Continuous gradB)
    (hBound : ∀ y : Vec3, ∀ i : Fin 3, |gradB y i| ≤ M) :
    (∀ τ : ℝ, 0 ≤ τ → ∀ x : Vec3, ∀ i : Fin 3,
      |heatEvolvedGradAt D τ gradB x i| ≤ M) ∧
    (∀ (α s : ℝ), 0 ≤ α → ∀ (x : Vec3) (Rseq tseq : ℕ → ℝ),
      Tendsto Rseq atTop atTop →
      Tendsto (fun n => tseq n / (Rseq n) ^ 2) atTop (nhds α) →
      ∀ i : Fin 3,
        Tendsto (fun n =>
          heatEvolvedGradAt D ((tseq n + s) / (Rseq n) ^ 2) gradB (smul3 (Rseq n)⁻¹ x) i)
          atTop (nhds (heatEvolvedGrad D α gradB i))) :=
  Proofs.bulk_macroscopic_gradient_limit_proof hD hM gradB hCont hBound

/-- Corollary 7.2, the covariance `C(t, s)` of the limit process (`bulkTwoTimeCov`), for `g ≠ 0` and `t, s ≥ 0`.
1. The density `S^{ex}_{t,s}(k)` of (7.1) is integrable, and `C` is symmetric and nonnegative.
2. `C(t, t) = C_g √t`.
3. The excess covariance of two tests at the times `A t`, `A s`, divided by `√A`, converges to `ρ(0) C(t, s)` as `A → ∞`.
   Here `ρ` stands for `Re (φ̂ conj ψ̂)` and is bounded, measurable and continuous at `0`.
4. `C(t, s) ≤ |g|² (4π min(D, ν) (s - t))^{-3/2} t s` for `t < s`, and `C(t, 1) / √t → 0` as `t ↓ 0`.
5. `C(t, 1) < (1/2) C_g √t` for some `t` in `(0, 1/2)`. So the limit process has not the covariance of `Z t^{1/4}` with one
   Gaussian variable `Z`, nor that of a fractional Brownian motion with `H = 1/4`. -/
theorem bulk_two_time_parabolic_covariance_scaling
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) :
    (∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g t s) volume ∧
      bulkTwoTimeCov D ν g t s = bulkTwoTimeCov D ν g s t ∧
      0 ≤ bulkTwoTimeCov D ν g t s) ∧
    (∀ t : ℝ, 0 ≤ t →
      bulkTwoTimeCov D ν g t t = bulkVarianceConstant D ν g * Real.sqrt t) ∧
    (∀ (t s : ℝ) (phiPsiHatRe : Vec3 → ℝ), 0 ≤ t → 0 ≤ s →
      Measurable phiPsiHatRe →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ k : Vec3, |phiPsiHatRe k| ≤ M) →
      ContinuousAt phiPsiHatRe 0 →
      Tendsto (fun A : ℝ => A ^ (-((1 : ℝ) / 2)) * excessCrossCovFourier D ν g phiPsiHatRe (A * t) (A * s))
        atTop (nhds (phiPsiHatRe 0 * bulkTwoTimeCov D ν g t s))) ∧
    (∀ t s : ℝ, 0 ≤ t → t < s →
      bulkTwoTimeCov D ν g t s ≤
        normSq3 g * (4 * Real.pi * min D ν * (s - t)) ^ (-((3 : ℝ) / 2)) * (t * s)) ∧
    Tendsto (fun t : ℝ => bulkTwoTimeCov D ν g t 1 / Real.sqrt t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    (∃ t ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ),
      bulkTwoTimeCov D ν g t 1 < (1 / 2 : ℝ) * bulkVarianceConstant D ν g * Real.sqrt t) :=
  Proofs.bulk_two_time_parabolic_covariance_scaling_proof D ν g hD hν hg

/-- Theorem 7.1, Plancherel's formula for `p_a * φ`, its gradient and its Laplacian, for `a > 0` and `φ ∈ L¹(ℝ³)`. The squared
`L²` norms are `(2π)^{-3}` times the integrals of `|φ̂|² e^{-2a|k|²}` with the factors `1`, `|k|²` and `|k|⁴`. -/
theorem spatial_heat_plancherel_identities
    {a : ℝ} (ha : 0 < a) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    (Integrable (fun x : Vec3 => (heatConv3D a φ x) ^ 2) volume ∧
      Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume ∧
      (∫ x : Vec3, (heatConv3D a φ x) ^ 2) =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) ∧
    (Integrable (fun x : Vec3 => normSq3 (gradScalar3D (heatConv3D a φ) x)) volume ∧
      Integrable (fun k : Vec3 => normSq3 k * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume ∧
      (∫ x : Vec3, normSq3 (gradScalar3D (heatConv3D a φ) x)) =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, normSq3 k * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) ∧
    (Integrable (fun x : Vec3 => (laplacian3D (heatConv3D a φ) x) ^ 2) volume ∧
      Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume ∧
      (∫ x : Vec3, (laplacian3D (heatConv3D a φ) x) ^ 2) =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) :=
  ⟨Proofs.heatConv3D_L2_eq_fourier_plancherel ha φ hφ,
   Proofs.gradHeatConv3D_L2_eq_fourier_plancherel ha φ hφ,
   Proofs.laplacianHeatConv3D_L2_eq_fourier_plancherel ha φ hφ⟩

/-- Theorem 7.1, decay of the heat flow in `L²` for `φ ∈ L¹(ℝ³)` and `r > 0`.
1. If `φ` has integral zero, `|x| φ` is integrable and `φ̂ ∈ L²`, then `‖p_{Dr} * φ‖ ≤ C (1 + r)^{-5/4}`.
2. If `|k|² φ̂ ∈ L²`, then `‖Δ(p_{Dr} * φ)‖ ≤ C (1 + r)^{-7/4}`. If also `φ` has integral zero and `|x| φ` is integrable, the
   bound is `C (1 + r)^{-9/4}`. -/
theorem spatial_heat_and_laplacian_decay_L2
    {D : ℝ} (hD : 0 < D) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    (((∫ x : Vec3, φ x) = 0) →
      Integrable (fun x : Vec3 => norm3 x * |φ x|) volume →
      Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
        Integrable (fun x : Vec3 => (heatConv3D (D * r) φ x) ^ 2) volume ∧
        Real.sqrt (∫ x : Vec3, (heatConv3D (D * r) φ x) ^ 2) ≤ C * (1 + r) ^ (-((5 : ℝ) / 4))) ∧
    (Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2) volume →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
        Integrable (fun x : Vec3 => (laplacian3D (heatConv3D (D * r) φ) x) ^ 2) volume ∧
        Real.sqrt (∫ x : Vec3, (laplacian3D (heatConv3D (D * r) φ) x) ^ 2) ≤
          C * (1 + r) ^ (-((7 : ℝ) / 4))) ∧
      ((∫ x : Vec3, φ x) = 0 →
        Integrable (fun x : Vec3 => norm3 x * |φ x|) volume →
        ∃ C' : ℝ, 0 ≤ C' ∧ ∀ r : ℝ, 0 < r →
          Real.sqrt (∫ x : Vec3, (laplacian3D (heatConv3D (D * r) φ) x) ^ 2) ≤
            C' * (1 + r) ^ (-((9 : ℝ) / 4)))) :=
  ⟨fun hMZ hFM hL2 => Proofs.spatial_mean_zero_heat_decay_L2_proof hD φ hφ hMZ hFM hL2,
   fun hIL => Proofs.spatial_laplacian_heat_decay_L2_proof hD φ hφ hIL⟩

/-- Corollary 7.2, the scaling limit of the excess covariance for two tests `φ, ψ ∈ L¹(ℝ³)`. The function `Re (φ̂ conj ψ̂)` is
continuous, at most `‖φ‖_{L¹} ‖ψ‖_{L¹}`, and equal to `(∫ φ)(∫ ψ)` at `k = 0`. The excess covariance at the times `A t`,
`A s`, divided by `√A`, converges to `(∫ φ)(∫ ψ) C(t, s)` as `A → ∞`, with `C = bulkTwoTimeCov`. -/
theorem spatial_bulk_two_time_covariance_scaling
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (φ ψ : Vec3 → ℝ) (hφ : Integrable φ volume) (hψ : Integrable ψ volume) :
    let phiPsiHatRe : Vec3 → ℝ := fun k =>
      (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re
    Continuous phiPsiHatRe ∧
    (∀ k : Vec3, |phiPsiHatRe k| ≤ (∫ x : Vec3, |φ x|) * (∫ x : Vec3, |ψ x|)) ∧
    phiPsiHatRe 0 = (∫ x : Vec3, φ x) * (∫ x : Vec3, ψ x) ∧
    Tendsto (fun A : ℝ =>
        A ^ (-((1 : ℝ) / 2)) * excessCrossCovFourier D ν g phiPsiHatRe (A * t) (A * s))
      atTop (nhds ((∫ x : Vec3, φ x) * (∫ x : Vec3, ψ x) * bulkTwoTimeCov D ν g t s)) :=
  Proofs.spatial_bulk_two_time_covariance_scaling_proof D ν g hD hν hg t s ht hs φ ψ hφ hψ

/-- Corollary 7.2, convergence at one time. If the `L²(Ω)` norm of an error `err A` is at most
`A^{-1/4} C_eq + C_U ∫_0^t ‖p_{Dr} * φ_A - (∫ φ) p_{Dr}‖_{L²} dr` for `A ≥ 1`, then it tends to zero as `A → ∞`. -/
theorem parabolic_pointwise_L2_from_heat_approx
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (err : ℝ → Ω → ℝ)
    (hErrSqInt : ∀ A : ℝ, 1 ≤ A → Integrable (fun ω => (err A ω) ^ 2) μ)
    (hBound : ∃ C_eq C_U : ℝ, 0 ≤ C_eq ∧ 0 ≤ C_U ∧ ∀ A : ℝ, 1 ≤ A →
      Real.sqrt (∫ ω, (err A ω) ^ 2 ∂μ) ≤
        A ^ (-((1 : ℝ) / 4)) * C_eq +
        C_U * ∫ r in Set.Ioo (0 : ℝ) t,
          Real.sqrt (∫ x : Vec3,
            (heatConv3D (D * r) (phiRescaled3D A φ) x -
             (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2)) :
    Tendsto (fun A : ℝ => ∫ ω, (err A ω) ^ 2 ∂μ) atTop (nhds 0) :=
  Proofs.parabolic_pointwise_L2_from_heat_approx_proof μ hD ht φ hφ err hErrSqInt hBound

/-- Theorem 7.1: `|φ̂(k)|² ≤ (∫ |x| |φ(x)| dx)² |k|²` for `φ ∈ L¹(ℝ³)` with integral zero and finite first moment. -/
theorem mean_zero_fourier_first_moment_bound
    (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hMeanZero : (∫ x : Vec3, φ x) = 0)
    (hFirstMom : Integrable (fun x : Vec3 => norm3 x * |φ x|) volume) (k : Vec3) :
    ‖∫ x : Vec3, Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)‖ ^ 2 ≤
      (∫ x : Vec3, norm3 x * |φ x|) ^ 2 * normSq3 k :=
  Proofs.mean_zero_fourier_first_moment_bound φ hφ hMeanZero hFirstMom k

/-- Theorem 7.1, decay of `e^{Dr Δ} φ` in `L²`, written with a function `phiHatSq` in place of `|φ̂|²`. If `phiHatSq` is
nonnegative and integrable and `phiHatSq(k) ≤ C₀ |k|²`, the norm is at most `C (1 + r)^{-5/4}`. -/
theorem mean_zero_heat_decay_L2
    {D C₀ : ℝ} (hD : 0 < D) (hC₀ : 0 ≤ C₀)
    (phiHatSq : Vec3 → ℝ)
    (hNonneg : ∀ k : Vec3, 0 ≤ phiHatSq k)
    (hInt : Integrable phiHatSq volume)
    (hZeroOrder : ∀ k : Vec3, phiHatSq k ≤ C₀ * normSq3 k) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : ℝ, 0 ≤ r →
        Integrable (fun k : Vec3 => phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) volume ∧
        Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤
          C * (1 + r) ^ (-((5 : ℝ) / 4)) :=
  Proofs.mean_zero_heat_decay_L2_proof hD hC₀ phiHatSq hNonneg hInt hZeroOrder

/-- Section 7, (7.1)-(7.2): `∫_0^∞ ∫_0^∞ exp(-D q (r + r') - ν q |r - r'|) dr' dr = (D (D + ν) q²)⁻¹` for `D, ν, q > 0`. The case
`D = ν` is included. -/
theorem bulk_equal_time_double_integral
    (D ν q : ℝ) (hD : 0 < D) (hν : 0 < ν) (hq : 0 < q) :
    stationaryEqualTimeKernel D ν q = (D * (D + ν) * q ^ 2)⁻¹ :=
  Proofs.bulk_equal_time_double_integral_proof D ν q hD hν hq

/-- Section 7, (7.2): `(2π)⁻¹ ∫ S^{ex}(k, ω) dω = S^{ex}(k)` for `D, ν > 0` and `k ≠ 0`. The case `D = ν` is included. -/
theorem bulk_dynamic_to_static_integral
    (D ν : ℝ) (k g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hk : normSq3 k ≠ 0) :
    (2 * Real.pi)⁻¹ * ∫ ω : ℝ, dynamicExcessSpectrum D ν k g ω =
      stationaryExcessSpectrum D ν k g :=
  Proofs.bulk_dynamic_to_static_integral_proof D ν k g hD hν hk

/-- Section 7, (7.1)-(7.2), with `q = |k|² > 0`. The Fourier transform of `e^{-νq|r|}` in time is `2νq / (ω² + (νq)²)`. The
multiplier `∫_0^∞ e^{-Dqr} e^{-iωr} dr` has the squared modulus `(ω² + (Dq)²)⁻¹`. The density `2νq e^{-2νqr}` on `(0, ∞)` has
integral one. The density `S^{ex}_{t,t}(k)` converges to `S^{ex}(k)` as `t → ∞`. -/
theorem bulk_time_fourier_and_heat_multipliers
    (D ν : ℝ) (k g : Vec3) (ω : ℝ) (hD : 0 < D) (hν : 0 < ν) (hk : normSq3 k ≠ 0) :
    let q := normSq3 k
    (∫ r : ℝ, Real.exp (-(ν * q * |r|)) * Real.cos (ω * r)) =
      2 * ν * q / (ω ^ 2 + (ν * q) ^ 2) ∧
    ((∫ r in Set.Ioi (0 : ℝ), Real.exp (-(D * q * r)) * Real.cos (ω * r)) ^ 2 +
     (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(D * q * r)) * Real.sin (ω * r)) ^ 2) =
      (ω ^ 2 + (D * q) ^ 2)⁻¹ ∧
    (∫ r in Set.Ioi (0 : ℝ), 2 * ν * q * Real.exp (-(2 * ν * q * r))) = 1 ∧
    Tendsto (fun t : ℝ => transientExcessSpectrum D ν k g t t) atTop
      (nhds (stationaryExcessSpectrum D ν k g)) :=
  Proofs.bulk_time_fourier_and_heat_multipliers_proof D ν k g ω hD hν hk

/-- Section 7 and Remark 7.3. `|P_k g|² = |g|² - (k · g)²/|k|²`, which is zero for `g` parallel to `k` and equal to `|g|²` for `g`
orthogonal to `k`. The density `S^{ex}` at `k/2` is `16` times that at `k`. The last part is the identity
`|k|² sin²θ / |k|⁶ = sin²θ / |k|⁴`, for the comparison with Ortiz de Zárate and Sengers. -/
theorem bulk_angular_and_wavelength_scaling
    (D ν : ℝ) (k g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hk : normSq3 k ≠ 0) :
    normSq3 (transverseProj k g) = normSq3 g - (dot3 k g) ^ 2 / normSq3 k ∧
    0 ≤ normSq3 (transverseProj k g) ∧
    (∀ c : ℝ, g = smul3 c k → stationaryExcessSpectrum D ν k g = 0) ∧
    (dot3 k g = 0 → normSq3 (transverseProj k g) = normSq3 g) ∧
    stationaryExcessSpectrum D ν (smul3 (1 / 2 : ℝ) k) g =
      16 * stationaryExcessSpectrum D ν k g ∧
    (∀ sinSq : ℝ, normSq3 k * sinSq / (normSq3 k) ^ 3 = sinSq / (normSq3 k) ^ 2) :=
  Proofs.bulk_angular_and_wavelength_scaling_proof D ν k g hD hν hk

/-- Corollary 7.2: the constant `C_g = (2π)^{-3} ∫ S^{ex}_{1,1}(k) dk` is finite and positive for `D, ν > 0` and `g ≠ 0`. -/
theorem bulk_variance_constant_pos_and_finite
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) :
    Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g 1 1) ∧
    0 < bulkVarianceConstant D ν g :=
  Proofs.bulk_variance_constant_pos_and_finite_proof D ν g hD hν hg

/-- Corollary 7.2, growth of the excess variance. It is written with a function `phiHatSq` in place of `|φ̂|²`, which is
nonnegative, measurable, bounded and continuous at `0`. The excess variance at time `t`, divided by `√t`, converges to
`C_g phiHatSq(0)` as `t → ∞`. -/
theorem bulk_excess_variance_scaling_limit
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (phiHatSq : Vec3 → ℝ)
    (hNonneg : ∀ k : Vec3, 0 ≤ phiHatSq k)
    (hMeas : Measurable phiHatSq)
    (hBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : Vec3, phiHatSq k ≤ M)
    (hCont : ContinuousAt phiHatSq 0) :
    Tendsto (fun t : ℝ => excessVarianceFourier D ν g phiHatSq t / Real.sqrt t) atTop
      (nhds (bulkVarianceConstant D ν g * phiHatSq 0)) :=
  Proofs.bulk_excess_variance_scaling_limit_proof D ν g hD hν hg phiHatSq hNonneg hMeas hBound hCont

/-- Theorem 7.1 and Corollary 7.2, elementary integrals. `(1 + r)^{-5/4}` and `(1 + r)^{-7/4}` are integrable on `(0, ∞)`;
`∫_0^h r^{-3/4} dr = 4 h^{1/4}`; `h ∫_h^∞ r^{-7/4} dr = (4/3) h^{1/4}`; and `A₀^{-1/4} min(1, √(A₀ h)) ≤ h^{1/4}`. -/
theorem bulk_heat_decay_and_parabolic_increments
    (h A₀ : ℝ) (hh : 0 < h) (hA₀ : 0 < A₀) :
    IntegrableOn (fun r : ℝ => (1 + r) ^ (-(5 : ℝ) / 4)) (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn (fun r : ℝ => (1 + r) ^ (-(7 : ℝ) / 4)) (Set.Ioi (0 : ℝ)) ∧
    (∫ r in Set.Ioc (0 : ℝ) h, r ^ (-(3 : ℝ) / 4)) = 4 * h ^ ((1 : ℝ) / 4) ∧
    h * (∫ r in Set.Ioi h, r ^ (-(7 : ℝ) / 4)) = (4 / 3 : ℝ) * h ^ ((1 : ℝ) / 4) ∧
    A₀ ^ (-(1 : ℝ) / 4) * min 1 (Real.sqrt (A₀ * h)) ≤ h ^ ((1 : ℝ) / 4) :=
  Proofs.bulk_heat_decay_and_parabolic_increments_proof h A₀ hh hA₀

/-- Corollary 7.2. If the variance `v(t)` tends to infinity, the law `N(0, v(t))` gives to every interval `[-M, M]` a mass that
tends to zero. So these laws are not tight. -/
theorem gaussian_unbounded_variance_not_tight
    (v : ℝ → ℝ) (hv : Tendsto v atTop atTop) (M : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun t : ℝ => centeredGaussianBallProb (v t) M) atTop (nhds 0) :=
  Proofs.gaussian_unbounded_variance_not_tight_proof v hv M hM

/-- Corollary 7.2, one response for all tests. Let `Θ_t(φ) = Θ_eq(φ, t) - (∫ φ) R_t + E(φ, t)`. Suppose that the second moment of
`Θ_eq(φ, t)` is bounded in `t`, and that those of `R_t` and `E(φ, t)`, divided by `√t`, tend to `C_g` and to zero. Then
`t^{-1/4} (Θ_t(φ) + (∫ φ) R_t) → 0` in mean square. The scaled mixed moment of `Θ_t(φ)` and `R_t` tends to `-C_g ∫ φ`, and that
of `Θ_t(φ₁)` and `Θ_t(φ₂)` tends to `C_g (∫ φ₁)(∫ φ₂)`. `testInt φ` stands for `∫ φ`. -/
theorem bulk_common_response_cross_covariance_transfer
    {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (C_g : ℝ)
    (testInt : Test → ℝ)
    (Θ Θ_eq E : Test → ℝ → Ω → ℝ) (R : ℝ → Ω → ℝ)
    (hDecomp : ∀ φ t ω, Θ φ t ω = Θ_eq φ t ω - testInt φ * R t ω + E φ t ω)
    (hR2 : ∀ t, Integrable (fun ω => (R t ω) ^ 2) μ)
    (hEq2 : ∀ φ t, Integrable (fun ω => (Θ_eq φ t ω) ^ 2) μ)
    (hE2 : ∀ φ t, Integrable (fun ω => (E φ t ω) ^ 2) μ)
    (hCrossREq : ∀ φ t, Integrable (fun ω => R t ω * Θ_eq φ t ω) μ)
    (hCrossRE : ∀ φ t, Integrable (fun ω => R t ω * E φ t ω) μ)
    (hCrossEqE : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * E φ₂ t ω) μ)
    (hCrossEqEq : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * Θ_eq φ₂ t ω) μ)
    (hCrossEE : ∀ φ₁ φ₂ t, Integrable (fun ω => E φ₁ t ω * E φ₂ t ω) μ)
    (hEqBound : ∀ φ, ∃ M_eq : ℝ, 0 ≤ M_eq ∧ ∀ t, 0 < t → (∫ ω, (Θ_eq φ t ω) ^ 2 ∂μ) ≤ M_eq)
    (hRLim : Tendsto (fun t : ℝ => (∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds C_g))
    (hELim : ∀ φ, Tendsto (fun t : ℝ => (∫ ω, (E φ t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds 0)) :
    (∀ φ : Test,
      Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ t ω + testInt φ * (t ^ (-(1 : ℝ) / 4) * R t ω)) ^ 2 ∂μ)
        atTop (nhds 0)) ∧
    (∀ φ : Test,
      Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ t ω) * (t ^ (-(1 : ℝ) / 4) * R t ω) ∂μ)
        atTop (nhds (-(C_g * testInt φ)))) ∧
    (∀ φ₁ φ₂ : Test,
      Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ₁ t ω) * (t ^ (-(1 : ℝ) / 4) * Θ φ₂ t ω) ∂μ)
        atTop (nhds (C_g * testInt φ₁ * testInt φ₂))) :=
  Proofs.bulk_common_response_cross_covariance_transfer_proof
    μ C_g testInt Θ Θ_eq E R hDecomp hR2 hEq2 hE2 hCrossREq hCrossRE
    hCrossEqE hCrossEqEq hCrossEE hEqBound hRLim hELim

/-- Corollary 7.2, the previous theorem for a probability measure and centered fields that respect differences of tests. The
scaled fields are integrable and centered, so the limits are limits of covariances. If `∫ φ₁ = ∫ φ₂`, the variance of
`t^{-1/4} (Θ_t(φ₁) - Θ_t(φ₂))` tends to zero. -/
theorem bulk_common_response_centered_linear_covariance
    {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C_g : ℝ)
    (testSub : Test → Test → Test)
    (testInt : Test → ℝ)
    (hTestIntSub : ∀ φ₁ φ₂, testInt (testSub φ₁ φ₂) = testInt φ₁ - testInt φ₂)
    (Θ Θ_eq E : Test → ℝ → Ω → ℝ) (R : ℝ → Ω → ℝ)
    (hLinearSub : ∀ φ₁ φ₂ t ω, Θ (testSub φ₁ φ₂) t ω = Θ φ₁ t ω - Θ φ₂ t ω)
    (hIntΘ : ∀ φ t, Integrable (Θ φ t) μ)
    (hIntR : ∀ t, Integrable (R t) μ)
    (hCenteredΘ : ∀ φ t, (∫ ω, Θ φ t ω ∂μ) = 0)
    (hCenteredR : ∀ t, (∫ ω, R t ω ∂μ) = 0)
    (hDecomp : ∀ φ t ω, Θ φ t ω = Θ_eq φ t ω - testInt φ * R t ω + E φ t ω)
    (hR2 : ∀ t, Integrable (fun ω => (R t ω) ^ 2) μ)
    (hEq2 : ∀ φ t, Integrable (fun ω => (Θ_eq φ t ω) ^ 2) μ)
    (hE2 : ∀ φ t, Integrable (fun ω => (E φ t ω) ^ 2) μ)
    (hCrossREq : ∀ φ t, Integrable (fun ω => R t ω * Θ_eq φ t ω) μ)
    (hCrossRE : ∀ φ t, Integrable (fun ω => R t ω * E φ t ω) μ)
    (hCrossEqE : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * E φ₂ t ω) μ)
    (hCrossEqEq : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * Θ_eq φ₂ t ω) μ)
    (hCrossEE : ∀ φ₁ φ₂ t, Integrable (fun ω => E φ₁ t ω * E φ₂ t ω) μ)
    (hEqBound : ∀ φ, ∃ M_eq : ℝ, 0 ≤ M_eq ∧ ∀ t, 0 < t → (∫ ω, (Θ_eq φ t ω) ^ 2 ∂μ) ≤ M_eq)
    (hRLim : Tendsto (fun t : ℝ => (∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds C_g))
    (hELim : ∀ φ, Tendsto (fun t : ℝ => (∫ ω, (E φ t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds 0)) :
    (∀ φ t, Integrable (fun ω => t ^ (-(1 : ℝ) / 4) * Θ φ t ω) μ ∧
      (∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ t ω) ∂μ) = 0) ∧
    (∀ t, Integrable (fun ω => t ^ (-(1 : ℝ) / 4) * R t ω) μ ∧
      (∫ ω, (t ^ (-(1 : ℝ) / 4) * R t ω) ∂μ) = 0) ∧
    (∀ φ₁ φ₂ : Test,
      Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ₁ t ω - (∫ ω', t ^ (-(1 : ℝ) / 4) * Θ φ₁ t ω' ∂μ)) *
             (t ^ (-(1 : ℝ) / 4) * Θ φ₂ t ω - (∫ ω', t ^ (-(1 : ℝ) / 4) * Θ φ₂ t ω' ∂μ)) ∂μ)
        atTop (nhds (C_g * testInt φ₁ * testInt φ₂))) ∧
    (∀ φ₁ φ₂ : Test, testInt φ₁ = testInt φ₂ →
      Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * (Θ φ₁ t ω - Θ φ₂ t ω)) ^ 2 ∂μ)
        atTop (nhds 0)) :=
  Proofs.bulk_common_response_centered_linear_covariance_proof
    μ C_g testSub testInt hTestIntSub Θ Θ_eq E R hLinearSub hIntΘ hIntR
    hCenteredΘ hCenteredR hDecomp hR2 hEq2 hE2 hCrossREq hCrossRE
    hCrossEqE hCrossEqEq hCrossEE hEqBound hRLim hELim

/-- Corollary 7.2, convergence of paths from two hypotheses. Suppose that `X_A(t, j) + (∫ φ_j) R(t) → 0` in mean square for all
`t` and `j`, and that the eighth moments of the increments of this sum are at most `C |t - s|²` for all `A`. Then `X_A`
converges in distribution in `C([0, T₀])`, jointly for the finite list of tests, to `-(∫ φ_j) R`. -/
theorem bulk_parabolic_common_response_tendstoInDistribution
    {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T₀ : ℝ} (hT₀ : 0 < T₀) (L : List Test) (testInt : Test → ℝ)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    (X_C : ℝ → Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))
    (R_C : Ω → C(Set.Icc (0 : ℝ) T₀, ℝ))
    (hMeasC : ∀ A : ℝ, AEMeasurable (X_C A) μ)
    (hPtL2Int : ∀ A : ℝ, ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2) μ)
    (hPtL2 : ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Tendsto (fun A : ℝ => ∫ ω, (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2 ∂μ)
        atTop (nhds 0))
    (hMom8 : ∃ C₈ : ℝ, 0 ≤ C₈ ∧ ∀ A : ℝ, ∀ j : Fin L.length, ∀ s t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω =>
        ((X_C A ω t j + testInt (L.get j) * R_C ω t) -
         (X_C A ω s j + testInt (L.get j) * R_C ω s)) ^ 8) μ ∧
      (∫ ω, ((X_C A ω t j + testInt (L.get j) * R_C ω t) -
         (X_C A ω s j + testInt (L.get j) * R_C ω s)) ^ 8 ∂μ) ≤
        C₈ * |(t : ℝ) - (s : ℝ)| ^ 2) :
    let Xlim_C : Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun ω =>
      ⟨fun t j => -(testInt (L.get j)) * R_C ω t,
        continuous_pi fun _j => continuous_const.mul (R_C ω).continuous⟩
    TendstoInDistribution X_C atTop Xlim_C (fun _ => μ) μ :=
  Proofs.bulk_parabolic_common_response_tendstoInDistribution_proof
    μ hT₀ L testInt X_C R_C hMeasC hPtL2Int hPtL2 hMom8

/-- Corollary 7.2, the previous theorem with Gaussian increments. The increments of `X_A(t, j) + (∫ φ_j) R(t)` are centered
Gaussian with standard deviation at most `C |t - s|^{1/4}`. The hypotheses are needed for `A ≥ 1` only, and the statement
uses `X_1` in place of `X_A` for `A < 1`. -/
theorem bulk_parabolic_gaussian_tendstoInDistribution
    {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T₀ : ℝ} (hT₀ : 0 < T₀) (L : List Test) (testInt : Test → ℝ)
    [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    (X_C : ℝ → Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))
    (R_C : Ω → C(Set.Icc (0 : ℝ) T₀, ℝ))
    (hMeasC : ∀ A : ℝ, 1 ≤ A → AEMeasurable (X_C A) μ)
    (hPtL2Int : ∀ A : ℝ, 1 ≤ A → ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Integrable (fun ω => (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2) μ)
    (hPtL2 : ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀,
      Tendsto (fun A : ℝ => ∫ ω, (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2 ∂μ)
        atTop (nhds 0))
    (hGaussInc : ∃ C_inc : ℝ, 0 < C_inc ∧ ∀ A : ℝ, 1 ≤ A → ∀ j : Fin L.length,
      ∀ s t : Set.Icc (0 : ℝ) T₀, ∃ v : NNReal,
        (v : ℝ) ≤ C_inc ^ 2 * Real.sqrt |(t : ℝ) - (s : ℝ)| ∧
        ProbabilityTheory.HasLaw
          (fun ω => (X_C A ω t j + testInt (L.get j) * R_C ω t) -
            (X_C A ω s j + testInt (L.get j) * R_C ω s))
          (ProbabilityTheory.gaussianReal 0 v) μ) :
    let Xlim_C : Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun ω =>
      ⟨fun t j => -(testInt (L.get j)) * R_C ω t,
        continuous_pi fun _j => continuous_const.mul (R_C ω).continuous⟩
    let X_ext : ℝ → Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun A =>
      if 1 ≤ A then X_C A else X_C 1
    TendstoInDistribution X_ext atTop Xlim_C (fun _ => μ) μ :=
  Proofs.bulk_parabolic_gaussian_tendstoInDistribution_proof
    μ hT₀ L testInt X_C R_C hMeasC hPtL2Int hPtL2 hGaussInc

/-- Corollary 7.2, existence of the limit process. For `D, ν, T₀ > 0` and `g ≠ 0` there is on `(ℕ → ℝ, N(0, 1)^ℕ)` a centered
Gaussian process `R` with continuous paths on `[0, T₀]` and the covariance `bulkTwoTimeCov`, the integral of (7.1) over `k`.
Its variance is `C_g √t`, which is positive for `t > 0`, and `R(0) = 0` almost surely. -/
theorem bulk_gaussian_common_response_exists
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
    ∃ R : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ),
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
        AEMeasurable R μ) ∧
      ProbabilityTheory.IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) T₀) ω => R ω t) μ ∧
      (∀ (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ),
        ∃ v : NNReal,
          (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
            cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧
          ProbabilityTheory.HasLaw (fun ω => ∑ i : Fin m, cs i * R ω (ts i))
            (ProbabilityTheory.gaussianReal 0 v) μ) ∧
      (∀ t s : Set.Icc (0 : ℝ) T₀,
        Integrable (fun ω => R ω t) μ ∧
        (∫ ω, R ω t ∂μ) = 0 ∧
        Integrable (fun ω => R ω t * R ω s) μ ∧
        (∫ ω, R ω t * R ω s ∂μ) = bulkTwoTimeCov D ν g (t : ℝ) (s : ℝ) ∧
        (∫ ω, (R ω t) ^ 2 ∂μ) = bulkVarianceConstant D ν g * Real.sqrt (t : ℝ) ∧
        (0 < (t : ℝ) → 0 < ∫ ω, (R ω t) ^ 2 ∂μ)) ∧
      (∀ᵐ ω ∂μ, R ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ = 0) :=
  ⟨Proofs.bulkGaussianCommonResponse D ν g hD hν hg T₀,
    Proofs.bulk_gaussian_common_response_exists_proof hD hν hg hT₀⟩

/-- Corollary 7.2, the scaled temperature and its limit on one probability space, for `D, ν, T₀ > 0` and `g ≠ 0`. Let `L` be a
finite list of tests with `φ`, `|φ̂|²` and `|k| |φ̂|²` integrable. On `(ℕ → ℝ, N(0, 1)^ℕ)` there are `R` and `X_A` with
continuous paths on `[0, T₀]` and the following properties.
1. `R` is the centered Gaussian process of `bulk_gaussian_common_response_exists`.
2. For every `A > 0`, `X_A` is centered Gaussian, also jointly with `R`. Its covariance is `A^{-1/2}` times the sum of the
   equilibrium and the excess covariance at the times `A t`, `A s`. At `t = 0` its variance is `A^{-1/2}` times the
   equilibrium variance.
3. The `L²(Ω)` norm of `X_A(t, j) + (∫ φ_j) R(t)` is at most `A^{-1/4}` times the root of the equilibrium variance plus
   `|g| ∫_0^t ‖p_{Dr} * φ_A - (∫ φ) p_{Dr}‖_{L²} dr` with `φ = φ_j`. It tends to zero as `A → ∞`.
4. The increments of this sum are centered Gaussian with variance at most `C² √|t - s|` and eighth moment at most
   `C₈ |t - s|²`, uniformly in `A`.
5. `X_A` converges in distribution in `C([0, T₀])` to `-(∫ φ_j) R`, jointly for the list. -/
theorem bulk_finite_scale_coupled_gaussian_exists
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    (L : List (Vec3 → ℝ))
    (hL : ∀ φ ∈ L, Integrable φ volume ∧
      Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2) volume ∧
      Integrable (fun k : Vec3 => Real.sqrt (normSq3 k) * ‖fourierTransform3D φ k‖ ^ 2) volume) :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
    ∃ (R : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ))
      (X : ℝ → (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ)),
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
        AEMeasurable R μ) ∧
      ProbabilityTheory.IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) T₀) ω => R ω t) μ ∧
      (∀ (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ),
        ∃ v : NNReal,
          (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
            cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧
          ProbabilityTheory.HasLaw (fun ω => ∑ i : Fin m, cs i * R ω (ts i))
            (ProbabilityTheory.gaussianReal 0 v) μ) ∧
      (∀ᵐ ω ∂μ, R ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ = 0) ∧
      (∀ A : ℝ, 0 < A →
        (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
           [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))],
          AEMeasurable (X A) μ) ∧
        ProbabilityTheory.IsGaussianProcess
          (fun (p : Set.Icc (0 : ℝ) T₀ × Fin L.length) ω => X A ω p.1 p.2) μ ∧
        (∀ (m r : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (js : Fin m → Fin L.length) (cs : Fin m → ℝ)
           (ss : Fin r → Set.Icc (0 : ℝ) T₀) (ds : Fin r → ℝ),
          ∃ v : NNReal,
            ProbabilityTheory.HasLaw (fun ω => (∑ i : Fin m, cs i * X A ω (ts i) (js i)) +
                (∑ k : Fin r, ds k * R ω (ss k)))
              (ProbabilityTheory.gaussianReal 0 v) μ) ∧
        (∀ (i j : Fin L.length) (t s : Set.Icc (0 : ℝ) T₀),
          Integrable (fun ω => X A ω t i) μ ∧
          (∫ ω, X A ω t i ∂μ) = 0 ∧
          Integrable (fun ω => X A ω t i * X A ω s j) μ ∧
          (∫ ω, X A ω t i * X A ω s j ∂μ) =
            A ^ (-((1 : ℝ) / 2)) *
              (eqCrossCovFourier D
                (fun k => (fourierTransform3D (L.get i) k *
                  starRingEnd ℂ (fourierTransform3D (L.get j) k)).re)
                (A * (t : ℝ)) (A * (s : ℝ)) +
               excessCrossCovFourier D ν g
                (fun k => (fourierTransform3D (L.get i) k *
                  starRingEnd ℂ (fourierTransform3D (L.get j) k)).re)
                (A * (t : ℝ)) (A * (s : ℝ)))) ∧
        (∀ (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀),
          (∫ ω, (X A ω t j) ^ 2 ∂μ) =
            A ^ (-((1 : ℝ) / 2)) *
              (eqVarianceFourier (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) +
               excessVarianceFourier D ν g (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) (A * (t : ℝ)))) ∧
        (∀ (j : Fin L.length),
          (∫ ω, (X A ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ j) ^ 2 ∂μ) =
            A ^ (-((1 : ℝ) / 2)) * eqVarianceFourier (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) ∧
          (0 < eqVarianceFourier (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2) →
            0 < ∫ ω, (X A ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ j) ^ 2 ∂μ)) ∧
        (∀ (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀),
          Real.sqrt (∫ ω, (X A ω t j + (∫ z : Vec3, L.get j z) * R ω t) ^ 2 ∂μ) ≤
            A ^ (-((1 : ℝ) / 4)) * Real.sqrt (eqVarianceFourier (fun k => ‖fourierTransform3D (L.get j) k‖ ^ 2)) +
            norm3 g * ∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
              Real.sqrt (∫ x : Vec3,
                (heatConv3D (D * r) (phiRescaled3D A (L.get j)) x -
                 (∫ z : Vec3, L.get j z) * heatKernel3D (D * r) x) ^ 2))) ∧
      (∀ (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀),
        Tendsto (fun A : ℝ =>
          ∫ ω, (X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) ^ 2 ∂μ) atTop (nhds 0)) ∧
      (∃ C_inc : ℝ, 0 < C_inc ∧ ∀ (A : ℝ), 0 < A → ∀ (j : Fin L.length) (s t : Set.Icc (0 : ℝ) T₀),
        ∃ v : NNReal,
          (v : ℝ) ≤ C_inc ^ 2 * Real.sqrt |(t : ℝ) - (s : ℝ)| ∧
          ProbabilityTheory.HasLaw (fun ω =>
            (X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) -
            (X A ω s j + (∫ x : Vec3, L.get j x) * R ω s))
            (ProbabilityTheory.gaussianReal 0 v) μ) ∧
      (∃ C₈ : ℝ, 0 ≤ C₈ ∧ ∀ (A : ℝ), 0 < A → ∀ (j : Fin L.length) (s t : Set.Icc (0 : ℝ) T₀),
        Integrable (fun ω =>
          ((X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) -
           (X A ω s j + (∫ x : Vec3, L.get j x) * R ω s)) ^ 8) μ ∧
        (∫ ω, ((X A ω t j + (∫ x : Vec3, L.get j x) * R ω t) -
           (X A ω s j + (∫ x : Vec3, L.get j x) * R ω s)) ^ 8 ∂μ) ≤
          C₈ * |(t : ℝ) - (s : ℝ)| ^ 2) ∧
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))],
        let Xlim_C : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun ω =>
          ⟨fun t j => -(∫ x : Vec3, L.get j x) * R ω t,
            continuous_pi fun _j => continuous_const.mul (R ω).continuous⟩
        TendstoInDistribution X atTop Xlim_C (fun _ => μ) μ) :=
  ⟨Proofs.bulkCoupledCommonResponse D ν g hD hν hg T₀,
    Proofs.bulkCoupledParabolicField D ν g hD hν hg L hL T₀,
    Proofs.bulk_finite_scale_coupled_gaussian_exists_proof hD hν hg hT₀ L hL⟩

/-- Theorem 7.1 and Corollary 7.2, the velocity, the temperature and the limit process on one probability space, for
`D, ν, T₀ > 0` and `g ≠ 0`. The space is `(ℕ → ℝ, N(0, 1)^ℕ)`, and all finite linear combinations of the fields below are
centered Gaussian.
1. `U(w, s)` is the stationary velocity with the covariance `solenoidalVelCrossCov`. `U_phys A` is the velocity with this
   covariance at the times `A t`, `A s`, and `U_phys 1 = U`. Both vanish on tests whose Fourier transform is parallel to `k`.
2. `R` is the process of `bulk_gaussian_common_response_exists`, and `R_t = ∫_0^t U(p_{Dr} g, t - r) dr` almost surely, as a
   Bochner integral in `L²(Ω)`. Its covariance with `U(w, s)` is `velRespCrossCov`, which is zero at `t = 0` and positive for
   `w = p_b g`, `b > 0`, `t > 0`.
3. `Θ_eq` is the equilibrium part of the scaled temperature. It is orthogonal to `U`, `U_phys` and `Θ_ex`. The excess part is
   `Θ_ex(φ, t) = -∫_0^t U((p_{Dr} * φ_A) g, t - r) dr`. The covariance of `Θ_eq + Θ_ex` with `U_phys` is
   `-A^{-1/4} velTempMixedCrossCov` at the times `A t`, `A u`, and that of two tests is `A^{-1/2}` times the sum of the
   equilibrium and the excess covariance at the times `A t`, `A s`.
4. For every finite list of admissible tests, `Θ_eq + Θ_ex` has a version with continuous paths on `[0, T₀]`, and it converges
   in distribution to `-(∫ φ_j) R` as `A → ∞`. -/
theorem bulk_stationary_velocity_heat_integral_exists
    {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
    ∃ (U : (Vec3 → Vec3) → ℝ → Lp ℝ 2 μ)
      (U_phys : ℝ → (Vec3 → Vec3) → ℝ → Lp ℝ 2 μ)
      (R : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ))
      (Θ_eq : ℝ → (Vec3 → ℝ) → ℝ → Lp ℝ 2 μ)
      (Θ_ex : ℝ → (Vec3 → ℝ) → ℝ → Lp ℝ 2 μ)
      (X_path : ∀ (L : List (Vec3 → ℝ)), (∀ φ ∈ L, AdmissibleScalarProbe φ) →
        ℝ → (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ)),
      (∀ (nU nP nEq nEx nR : ℕ)
         (cU : Fin nU → ℝ) (wU : Fin nU → Vec3 → Vec3) (sU : Fin nU → ℝ)
         (cP : Fin nP → ℝ) (AP : Fin nP → ℝ) (wP : Fin nP → Vec3 → Vec3) (sP : Fin nP → ℝ)
         (cEq : Fin nEq → ℝ) (AEq : Fin nEq → ℝ) (φEq : Fin nEq → Vec3 → ℝ) (tEq : Fin nEq → ℝ)
         (cEx : Fin nEx → ℝ) (AEx : Fin nEx → ℝ) (φEx : Fin nEx → Vec3 → ℝ) (tEx : Fin nEx → ℝ)
         (cR : Fin nR → ℝ) (tR : Fin nR → Set.Icc (0 : ℝ) T₀),
        let S : Lp ℝ 2 μ :=
          (∑ i : Fin nU, cU i • U (wU i) (sU i)) +
          (∑ i : Fin nP, cP i • U_phys (AP i) (wP i) (sP i)) +
          (∑ i : Fin nEq, cEq i • Θ_eq (AEq i) (φEq i) (tEq i)) +
          (∑ i : Fin nEx, cEx i • Θ_ex (AEx i) (φEx i) (tEx i)) +
          (∑ i : Fin nR, cR i • (∫ r in Set.Ioo (0 : ℝ) (tR i : ℝ),
            U (fun x α => heatKernel3D (D * r) x * g α) ((tR i : ℝ) - r)))
        ProbabilityTheory.HasLaw (S : (ℕ → ℝ) → ℝ)
          (ProbabilityTheory.gaussianReal 0 ⟨‖S‖ ^ 2, sq_nonneg _⟩) μ) ∧
      (∀ (w₁ w₂ : Vec3 → Vec3), AdmissibleVecProbe w₁ → AdmissibleVecProbe w₂ → ∀ t s : ℝ,
        inner ℝ (U w₁ t) (U w₂ s) = solenoidalVelCrossCov ν w₁ w₂ t s) ∧
      (∀ (w : Vec3 → Vec3) (s : ℝ), U_phys 1 w s = U w s) ∧
      (∀ (A : ℝ), 0 < A → ∀ (w₁ w₂ : Vec3 → Vec3), AdmissibleVecProbe w₁ → AdmissibleVecProbe w₂ →
        ∀ t s : ℝ,
          inner ℝ (U_phys A w₁ t) (U_phys A w₂ s) = solenoidalVelCrossCov ν w₁ w₂ (A * t) (A * s)) ∧
      (∀ (w : Vec3 → Vec3), AdmissibleVecProbe w →
        (∀ k : Vec3, ∃ c : ℂ, ∀ α : Fin 3, fourierTransform3D (fun x => w x α) k = c * (k α : ℂ)) →
        (∀ s : ℝ, U w s = 0) ∧ (∀ A : ℝ, 0 < A → ∀ s : ℝ, U_phys A w s = 0)) ∧
      (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))]
         [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))],
        AEMeasurable R μ) ∧
      ProbabilityTheory.IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) T₀) ω => R ω t) μ ∧
      (∀ (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ),
        ∃ v : NNReal,
          (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m,
            cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧
          ProbabilityTheory.HasLaw (fun ω => ∑ i : Fin m, cs i * R ω (ts i))
            (ProbabilityTheory.gaussianReal 0 v) μ) ∧
      (∀ᵐ ω ∂μ, R ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ = 0) ∧
      (∀ t : Set.Icc (0 : ℝ) T₀,
        IntegrableOn (fun r : ℝ => U (fun x α => heatKernel3D (D * r) x * g α) ((t : ℝ) - r))
          (Set.Ioo (0 : ℝ) (t : ℝ)) ∧
        ((∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
            U (fun x α => heatKernel3D (D * r) x * g α) ((t : ℝ) - r) : Lp ℝ 2 μ) : (ℕ → ℝ) → ℝ)
          =ᵐ[μ] (fun ω => R ω t)) ∧
      (∀ (w : Vec3 → Vec3), AdmissibleVecProbe w → ∀ (t : Set.Icc (0 : ℝ) T₀) (s : ℝ),
        Integrable (fun ω => R ω t * (U w s : (ℕ → ℝ) → ℝ) ω) μ ∧
        (∫ ω, R ω t * (U w s : (ℕ → ℝ) → ℝ) ω ∂μ) = velRespCrossCov D ν g w (t : ℝ) s ∧
        (∫ ω, R ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ * (U w s : (ℕ → ℝ) → ℝ) ω ∂μ) = 0) ∧
      (∀ (b : ℝ), 0 < b → ∀ (t : Set.Icc (0 : ℝ) T₀), 0 < (t : ℝ) → ∀ s : ℝ,
        0 < ∫ ω, R ω t * (U (fun x α => heatKernel3D b x * g α) s : (ℕ → ℝ) → ℝ) ω ∂μ) ∧
      (∀ (A : ℝ), 0 < A → ∀ (φ ψ : Vec3 → ℝ), AdmissibleScalarProbe φ → AdmissibleScalarProbe ψ →
        ∀ (w : Vec3 → Vec3), AdmissibleVecProbe w →
        ∀ (t s : Set.Icc (0 : ℝ) T₀) (u : ℝ),
          inner ℝ (Θ_eq A φ (t : ℝ)) (U w u) = 0 ∧
          inner ℝ (Θ_eq A φ (t : ℝ)) (U_phys A w u) = 0 ∧
          inner ℝ (Θ_eq A φ (t : ℝ)) (Θ_ex A ψ (s : ℝ)) = 0 ∧
          IntegrableOn (fun r : ℝ =>
            U (fun x α => heatConv3D (D * r) (phiRescaled3D A φ) x * g α) ((t : ℝ) - r))
            (Set.Ioo (0 : ℝ) (t : ℝ)) ∧
          Θ_ex A φ (t : ℝ) = -(∫ r in Set.Ioo (0 : ℝ) (t : ℝ),
            U (fun x α => heatConv3D (D * r) (phiRescaled3D A φ) x * g α) ((t : ℝ) - r)) ∧
          inner ℝ (Θ_eq A φ (t : ℝ) + Θ_ex A φ (t : ℝ)) (U_phys A w u) =
            -(A ^ (-((1 : ℝ) / 4))) * velTempMixedCrossCov D ν g φ w (A * (t : ℝ)) (A * u) ∧
          inner ℝ (Θ_eq A φ 0 + Θ_ex A φ 0) (U_phys A w u) = 0 ∧
          inner ℝ (Θ_eq A φ (t : ℝ) + Θ_ex A φ (t : ℝ)) (Θ_eq A ψ (s : ℝ) + Θ_ex A ψ (s : ℝ)) =
            A ^ (-((1 : ℝ) / 2)) *
              (eqCrossCovFourier D
                (fun k => (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re)
                (A * (t : ℝ)) (A * (s : ℝ)) +
               excessCrossCovFourier D ν g
                (fun k => (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re)
                (A * (t : ℝ)) (A * (s : ℝ)))) ∧
      (∀ (L : List (Vec3 → ℝ)) (hL : ∀ φ ∈ L, AdmissibleScalarProbe φ),
        (∀ (A : ℝ), 0 < A →
          (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
             [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))],
            AEMeasurable (X_path L hL A) μ) ∧
          (∀ (j : Fin L.length) (t : Set.Icc (0 : ℝ) T₀),
            (fun ω => X_path L hL A ω t j) =ᵐ[μ]
              ((Θ_eq A (L.get j) (t : ℝ) + Θ_ex A (L.get j) (t : ℝ) : Lp ℝ 2 μ) : (ℕ → ℝ) → ℝ))) ∧
        (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
           [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))],
          let Xlim_C : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun ω =>
            ⟨fun t j => -(∫ x : Vec3, L.get j x) * R ω t,
              continuous_pi fun _j => continuous_const.mul (R ω).continuous⟩
          TendstoInDistribution (X_path L hL) atTop Xlim_C (fun _ => μ) μ)) :=
  Proofs.bulk_stationary_velocity_heat_integral_exists_proof hD hν hg hT₀

/-! ### The records have instances -/

/-- Each of the four records has an instance, so no theorem that assumes one of them is vacuous. The instances are abstract
models. They do not construct the gas or the fluid fields. -/
theorem interfaces_nonvacuous :
    Nonempty KineticSystem ∧
    Nonempty CollisionOperatorSystem ∧
    Nonempty VolumeSystem ∧
    Nonempty FluidSystem :=
  Proofs.interfaces_nonvacuous_proof

end HardSphereFluctuations
