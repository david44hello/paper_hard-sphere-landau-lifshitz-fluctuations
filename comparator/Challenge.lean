-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.AnalysisCore
public import HardSphereFluctuations.Defs.PaperInterfaces
public import HardSphereFluctuations.Defs.RestFluid
public import HardSphereFluctuations.Defs.Background
public import HardSphereFluctuations.Defs.KineticField
public import HardSphereFluctuations.Defs.EnergySolution
public import HardSphereFluctuations.Defs.KineticBackground
public import HardSphereFluctuations.Defs.Cutoff
public import HardSphereFluctuations.Defs.FluctuatingFluid
public import HardSphereFluctuations.Defs.HardSphereGas
public import HardSphereFluctuations.Defs.HardSphereInputs
public import HardSphereFluctuations.Defs.ExpansionInputs
public import HardSphereFluctuations.Defs.VolumeLimit
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

namespace HardSphereFluctuations

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 2: Kinetic Process on the Regular Boltzmann Lifespan -/

theorem kin_main (K : KineticSystem) : K.TrueConvergesInJ1 ∧ ∀ t s : ℝ, 0 ≤ t → t ≤ K.T → 0 ≤ s → s ≤ K.T →
      ∀ φ ψ : K.AdmissibleTest, K.limitJointCov t φ s ψ = K.openAICov223 t φ s ψ := by sorry

theorem kin_mark (K : KineticSystem) (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (d A : ℝ) (hd : 0 ≤ d) (hA : 0 < A) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ts : K.ObsTimes, ∀ u w ε : ℝ, 0 ≤ u → u ≤ w → w ≤ K.T → 0 < ε → ε ≤ ε₀ → K.cumulantVar r d ts ε ≤ C * (ε ^ 2) ^ (r - 1) ∧
        K.markedCumulantVar r d ts u w ε ≤ C * (ε ^ 2) ^ (r - 1) * ((w - u) + ε ^ A) := by sorry

/-! ### Theorem 2.1 and Lemma 2.2 for the hard-sphere gas -/

section
open scoped ENNReal InnerProductSpace
open ProbabilityTheory Set

theorem kinetic_process_limit {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j))
    (hHS : HardSphereFlowExists) (hPD : PastedFlowExists) (hGT : GaussianTarget) (h51 : SharpCumulantLimits)
    (h62 : PastedGaussianLimit) (h71 : DiscrepancyBound)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hKE : KineticEnvelope) (hIF : IndependentFactors)
    (hIC : InitialCumulants) (hST : StoppedSumBound) (hCB : CoarseHistoryBound)
    [MeasurableSpace C(Icc (0 : ℝ) T, KineticSpace b)] [BorelSpace C(Icc (0 : ℝ) T, KineticSpace b)] :
    (∀ ε : ℝ, 0 < ε → IsProbabilityMeasure (grandCanonicalLaw ε f₀)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂(grandCanonicalLaw ε f₀),
      IsCadlag (fieldPath ε T f₀ (hardSphereDynamics ε T) (kineticObservable φ) ω)) ∧
    ∃ (Q : Measure C(Icc (0 : ℝ) T, KineticSpace b)) (_ : IsProbabilityMeasure Q),
      IsCenteredGaussianFamily Q univ
        (fun p q : Icc (0 : ℝ) T × PhaseHs 5 × (Fin 5 → Hs 3) × (Fin b → ℝ) =>
          fluctuationCov f (p.1, kineticTestFn φ p.2.1 p.2.2.1 p.2.2.2)
            (q.1, kineticTestFn φ q.2.1 q.2.2.1 q.2.2.2))
        (fun p x => ⟪x p.1, KineticSpace.mk p.2.1 p.2.2.1 p.2.2.2⟫_ℝ) ∧
      ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {ε : ι → ℝ}, (∀ i, 0 < ε i) → Tendsto ε l (𝓝 0) →
        ∀ [∀ i, IsProbabilityMeasure (grandCanonicalLaw (ε i) f₀)],
          TendstoInDistribution
            (fun i ω => CadlagPath.ofFun
              (fieldPath (ε i) T f₀ (hardSphereDynamics (ε i) T) (kineticObservable φ) ω)) l
            CadlagPath.ofContinuous (fun i => grandCanonicalLaw (ε i) f₀) Q := by sorry

theorem marked_cumulant_bounds {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) (hPD : PastedFlowExists)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hKE : KineticEnvelope) (hIF : IndependentFactors)
    (hIC : InitialCumulants) (hST : StoppedSumBound) (hCB : CoarseHistoryBound) :
    ∀ᶠ Γ : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      ∀ (r : ℕ) (hr : 1 ≤ r), r ≤ 4 → ∀ d A : ℝ, 0 ≤ d → 0 < A → ∀ m : ℕ,
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc 0 ε₀, ∀ u w : ℝ, 0 ≤ u → u ≤ w → w ≤ T →
          ∀ obs : Fin m → ℝ, (∀ k, obs k ∈ Icc 0 T) →
            ∫⁻ q, ENNReal.ofReal (speedWeight d q)
                ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤
              ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹) ∧
            ∫⁻ q, ENNReal.ofReal ((q ⟨0, hr⟩).2.2 * speedWeight d q)
                ∂(markedCumulant ε T f₀ (pastedDynamics ε T Γ L) u w obs r).totalVariation ≤
              ENNReal.ofReal (C * (activity ε ^ (r - 1))⁻¹ * (w - u + ε ^ A)) := by sorry

theorem kineticObservable_apply {b : ℕ} (φ : Fin b → Phase → ℝ) (g : PhaseHs 5) (w : Fin 5 → Hs 3)
    (c : Fin b → ℝ) (z : Phase) :
    ⟪kineticObservable φ z, KineticSpace.mk g w c⟫_ℝ =
      g.eval z + ∑ j, velocityMoment z.2 j * (w j).eval z.1 + ∑ j, c j * φ j z := by sorry

theorem kineticObservable_sum_integrable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j))
    (hHS : HardSphereFlowExists) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (particleSum (hardSphereDynamics ε T) (kineticObservable φ) t) (grandCanonicalLaw ε f₀) := by sorry

end

/-! ### The covariance of Theorem 2.1 -/

section
open Set

theorem kineticTestFn_isGrowthTest {b : ℕ} {φ : Fin b → Phase → ℝ} (hφ : ∀ j, IsFieldTest (φ j)) (g : PhaseHs 5)
    (w : Fin 5 → Hs 3) (c : Fin b → ℝ) {a : ℝ} (ha : 0 < a) : IsGrowthTest a (kineticTestFn φ g w c) := by sorry

theorem backwardEvolution_converges {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) {a : ℝ} (ha : a ∈ Ico 0 β) {h : Phase → ℝ} (hh : IsGrowthTest a h)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ r ∈ Icc 0 t, ∀ z : Phase,
      (∀ n, Integrable (fun p : Vec3 × UnitSphere3 =>
        collisionKernelB z.2 p.1 (WithLp.ofLp p.2.1) * f r z.1 p.1 * testDiff (backwardTerm f t h n r) z p)
        ((volume : Measure Vec3).prod sphereMeasure3)) ∧
      (∀ n, IntegrableOn (fun s => backwardCollision (f s) (backwardTerm f t h n s) (z.1 + (s - r) • z.2, z.2))
        (Ioo r t)) ∧
      Summable fun n => backwardTerm f t h n r z := by sorry

theorem fluctuationCov_integrable {β T : ℝ} {f₀ : Vec3 → Vec3 → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ}
    (hf : IsRegularBoltzmannFlow β T f₀ f) (hKE : KineticEnvelope) {a : ℝ} (ha : a ∈ Ico 0 (β / 2))
    {h k : Phase → ℝ} (hh : IsGrowthTest a h) (hk : IsGrowthTest a k) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) :
    Integrable (fun z : Phase => f 0 z.1 z.2 * backwardPropagator f 0 t h z * backwardPropagator f 0 s k z) ∧
    (∀ r ∈ Ioo 0 (min t s), Integrable (fun q : Phase × Vec3 × UnitSphere3 =>
      collisionKernelB q.1.2 q.2.1 (WithLp.ofLp q.2.2.1) * f r q.1.1 q.1.2 * f r q.1.1 q.2.1 *
        testDiff (backwardPropagator f r t h) q.1 q.2 * testDiff (backwardPropagator f r s k) q.1 q.2)
      ((volume : Measure Phase).prod ((volume : Measure Vec3).prod sphereMeasure3))) ∧
    IntegrableOn (fun r => noiseCovariance (f r) (backwardPropagator f r t h) (backwardPropagator f r s k))
      (Ioo 0 (min t s)) := by sorry

end

theorem dhm_v4_connection_count_threshold (δ B κ m S : ℝ) (hδ : 0 < δ) (hB : 0 ≤ B) (hκ : (3 / 20 : ℝ) < κ)
    (hm : 2 * (100000 + 100 / δ) * (1 + 2 * B) * κ < m) (hS : S ≤ (1 + 2 * B) * κ) : (6 / 5 : ℝ) < 8 * (1 + 2 * B) * κ ∧ 8 * (1 + 2 * B) * κ ≤ 10 * (1 + 2 * B) * κ - 2 * S ∧
    10 * (1 + 2 * B) * κ - 2 * S < δ * ((m / 2 - 100000 * S) / 10) - 2 * S := by sorry

theorem dhm_v4_gaussian_exponent_allocation (β L E_in E_out E_rem : ℝ) (hβ : 0 < β) (hL : 0 < L) (hOut : E_out ≤ E_in) (hRem : E_rem ≤ E_in) : 0 < β / (80 * L) ∧
    (β / (80 * L)) * E_out + (β / (80 * L)) * E_rem ≤ (β / (40 * L)) * E_in := by sorry

theorem affine_time_shift_invariance (x_j x_k v_j v_k : Vec3) (t s t₀ u w : ℝ) (huw : u ≤ w) : add3 (sub3 x_j (smul3 s v_j)) (smul3 (t + s) v_j) = add3 x_j (smul3 t v_j) ∧
    sub3 (sub3 x_j (smul3 s v_j)) (sub3 x_k (smul3 s v_k)) = sub3 (sub3 x_j x_k) (smul3 s (sub3 v_j v_k)) ∧ normSq3 (sub3 (add3 (sub3 x_j (smul3 s v_j)) (smul3 (t + s) v_j))
                  (add3 (sub3 x_k (smul3 s v_k)) (smul3 (t + s) v_k))) = normSq3 (sub3 (add3 x_j (smul3 t v_j)) (add3 x_k (smul3 t v_k))) ∧
    {τ : ℝ | u < t₀ + τ ∧ t₀ + τ ≤ w} = Set.Ioc (u - t₀) (w - t₀) ∧ (w - t₀) - (u - t₀) = w - u := by sorry

theorem affine_redundant_contact_unique (x₀ v : Vec3) (ε t₁ t₂ : ℝ) (h1 : normSq3 (add3 x₀ (smul3 t₁ v)) = ε ^ 2)
    (hin1 : dot3 (add3 x₀ (smul3 t₁ v)) v < 0) (h2 : normSq3 (add3 x₀ (smul3 t₂ v)) = ε ^ 2) (hin2 : dot3 (add3 x₀ (smul3 t₂ v)) v < 0) : t₁ = t₂ := by sorry

theorem incoming_boundary_volume_ratio (τ R ε : ℝ) (hτ : 0 < τ) (hR : 0 < R) (hε : 0 < ε) (hε1 : ε ≤ 1) {m p : ℕ} (a : Fin m → ℕ) (relVel : Fin p → Vec3) : (∀ k : ℕ, 1 ≤ k →
      (τ ^ (k - 1) / ((k - 1).factorial : ℝ)) / (τ ^ k / (k.factorial : ℝ)) = (k : ℝ) / τ) ∧ (∀ w : Vec3,
      (Real.pi * (R * ε) ^ 2 * norm3 w) / ((4 / 3 : ℝ) * Real.pi * (R * ε) ^ 3) = 3 * norm3 w / (4 * R * ε)) ∧ (1 ≤ p → ε ^ p * incomingBoundaryWeightRatio τ R ε a relVel ≤
        (∑ i : Fin m, (a i : ℝ) / τ) + ∑ j : Fin p, 3 * norm3 (relVel j) / (4 * R)) := by sorry

theorem speed_cutoff_tail_from_exp_moment {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω) (Y : ℝ → Ω → ℝ) (r m : ℕ) (a Lam A C₀ : ℝ) (ha : 0 < a) (hLam : 0 ≤ Lam) (hA : 0 < A)
    (hC₀ : (2 * (r : ℝ) * Lam + 2) / a ≤ C₀ ^ 2) (hY_nonneg : ∀ ε : ℝ, 0 < ε → ∀ ω : Ω, 0 ≤ Y ε ω) (hY_meas : ∀ ε : ℝ, 0 < ε → Measurable (Y ε)) (hExpInt : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (fun ω => Real.exp (a * Y ε ω)) (P ε)) (hExpBound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∫ ω, Real.exp (a * Y ε ω) ∂(P ε)) ≤ Real.exp ((r : ℝ) * (ε ^ 2)⁻¹ * Lam)) :
    ∃ C_cut : ℝ, 0 < C_cut ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let μ := (ε ^ 2)⁻¹
        (∫ ω in {ω | C₀ ^ 2 * μ < Y ε ω}, (1 + Y ε ω) ^ m ∂(P ε)) ≤ C_cut * (ε ^ 2) ^ (r - 1) * ε ^ A := by sorry

theorem truncation_power_and_speed_cutoff (r : ℕ) (hr1 : 1 ≤ r) (d A A_tr ε a C₀ Y : ℝ) (hd : 0 ≤ d) (hAtr : A + 2 * ((r - 1 : ℕ) : ℝ) + (r : ℝ) * d ≤ A_tr)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : 0 < a) (hY : 0 ≤ Y) :
    let μ := (ε ^ 2)⁻¹
    μ ^ (((r : ℝ) * d) / 2) * ε ^ A_tr ≤ (ε ^ 2) ^ (r - 1) * ε ^ A ∧ (if C₀ ^ 2 * μ < Y then (1 : ℝ) else 0) ≤ Real.exp (-(a * C₀ ^ 2 * μ)) * Real.exp (a * Y) := by sorry

theorem pair_speed_sum_bound (n : ℕ) (v : Fin n → Vec3) (P : ℝ) (hP : ∑ j : Fin n, normSq3 (v j) ≤ P) : (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (sub3 (v j) (v k)) else 0) ≤
      (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt P := by sorry

theorem fourth_moment_regime_bound (μ c₀ h : ℝ) (hμ : 0 < μ) (hc₀ : 0 < c₀) (hh : c₀ / μ ≤ h) : μ⁻¹ ^ 2 * (μ * h + (μ * h) ^ 2) ≤ (1 + c₀⁻¹) * h ^ 2 := by sorry

theorem piecewise_linear_interpolant_fourth_moment_and_union_bound (T C' C_osc δ : ℝ) (hT : 0 < T) (hC' : 0 ≤ C') (hCosc : 0 ≤ C_osc) (hδ : 0 < δ) :
    (∀ h₀ a b c : ℝ, 0 < h₀ → 0 ≤ a → a ≤ h₀ → 0 ≤ b → 0 ≤ c → c ≤ h₀ →
      27 * ((a / h₀) ^ 4 * (C' * h₀ ^ 2) + C' * b ^ 2 + (c / h₀) ^ 4 * (C' * h₀ ^ 2)) ≤ 27 * C' * (a + b + c) ^ 2) ∧
    Tendsto (fun ε : ℝ => (Nat.ceil (T / ε ^ 2) : ℝ) * (C_osc * (ε ^ 2) ^ 2) / δ ^ 4) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry

theorem discrepancy_centering_decay (η C_E C_p p : ℝ) (hη : 0 < η) (hCE : 0 ≤ C_E) (hCp : 0 ≤ C_p) (hp : (1 + η) / η < p) (P_E shift : ℝ → ℝ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hPE : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → 0 ≤ P_E ε ∧ P_E ε ≤ C_E * ε ^ (1 + η)) (hSh : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      0 ≤ shift ε ∧ shift ε ≤ C_p * ε⁻¹ * (P_E ε) ^ (1 - 1 / p)) : Tendsto P_E (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧ Tendsto shift (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry

theorem op_lem (O : CollisionOperatorSystem) : (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ v : Vec3, c₁ * weightM v ≤ collisionFreq v ∧ collisionFreq v ≤ c₂ * weightM v) ∧
    (∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.K_op b) ∧ IsCompactOperator (O.compactPert b)) ∧
    O.SelfAdjointOnL2M ∧ (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ h : O.FormFn, c₀ * O.orthFormNormSq h ≤ O.dirichletForm h h) ∧
    (∀ b : ℝ, 0 < b → b ≤ 1 → ∃ inv : (O.L2Mb b).Carrier ≃L[ℝ] (O.L2Mb b).Carrier, inv.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (O.L2Mb b).Carrier - O.compactPert b) ∧ 0 < O.viscosity ∧ 0 < O.diffusivity ∧
    (∀ i j k l : Fin 3, O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) = O.viscosity * isotropicRank4 i j k l) ∧ (∀ i j : Fin 3,
      O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) = thermalHeatCapacity * O.diffusivity * kroneckerDelta i j) ∧ (∀ i j k : Fin 3,
      O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0) := by sorry

theorem carleman_kernel_schur_and_local_hs (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) : (∃ C_b : ℝ, 0 < C_b ∧ (∀ v : Vec3, Integrable (fun w : Vec3 => |carlemanKernel b v w|) ∧
        (∫ w : Vec3, |carlemanKernel b v w|) ≤ C_b / weightM v) ∧ (∀ w : Vec3, Integrable (fun v : Vec3 => |carlemanKernel b v w|) ∧
        (∫ v : Vec3, |carlemanKernel b v w|) ≤ C_b / weightM w)) ∧ (∃ C_tail : ℝ, 0 < C_tail ∧ ∀ R : ℝ, 1 ≤ R →
      (∀ v : Vec3, Integrable (fun w : Vec3 => |carlemanKernelTail b R v w|) ∧ (∫ w : Vec3, |carlemanKernelTail b R v w|) ≤ C_tail / Real.sqrt (1 + R ^ 2)) ∧
      (∀ w : Vec3, Integrable (fun v : Vec3 => |carlemanKernelTail b R v w|) ∧
        (∫ v : Vec3, |carlemanKernelTail b R v w|) ≤ C_tail / Real.sqrt (1 + R ^ 2))) ∧ (∃ C_hs : ℝ, 0 < C_hs ∧
      (∀ v : Vec3, Integrable (fun w : Vec3 => (carlemanKernel b v w) ^ 2) ∧ (∫ w : Vec3, (carlemanKernel b v w) ^ 2) ≤ C_hs) ∧ (∀ R : ℝ, 0 < R →
        Integrable (fun p : Vec3 × Vec3 => (carlemanKernelTrunc b R p.1 p.2) ^ 2))) := by sorry

theorem carleman_operator_compact_on_L2 (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) : ∃ K_op : L2Vec3 →L[ℝ] L2Vec3, IsCompactOperator K_op ∧ ∀ f : L2Vec3,
        (∀ᵐ v : Vec3 ∂volume, Integrable (fun w : Vec3 => carlemanKernel b v w * f w)) ∧
        (K_op f : Vec3 → ℝ) =ᵐ[volume] fun v : Vec3 => ∫ w : Vec3, carlemanKernel b v w * f w := by sorry

theorem collision_invariant_characterization (h : Vec3 → ℝ) (hCont : Continuous h) (hInv : ∀ v vStar ω : Vec3, normSq3 ω = 1 →
      h (postCollisionV v vStar ω) + h (postCollisionVStar v vStar ω) = h v + h vStar) : ∃ (α d : ℝ) (b : Vec3), ∀ v : Vec3, h v = collisionInvariant α b d v := by sorry

theorem concrete_hard_sphere_L2_operators (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) : ∃ (K_op P_op invFreqOp : L2Vec3 →L[ℝ] L2Vec3) (φ ψ : Fin 5 → L2Vec3), IsCompactOperator K_op ∧
      (∀ f : L2Vec3, (K_op f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧ (b = 1 → ∀ f g : L2Vec3, inner ℝ (K_op f) g = inner ℝ f (K_op g)) ∧
      (∀ i : Fin 5, (φ i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
      (∀ i : Fin 5, (ψ i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧ (∀ i j : Fin 5, inner ℝ (φ i) (ψ j) = if i = j then 1 else 0) ∧
      P_op = ∑ i : Fin 5, (innerSL ℝ (φ i)).smulRight (ψ i) ∧ IsCompactOperator P_op ∧ P_op.comp P_op = P_op ∧
      (b = 1 → ∀ f g : L2Vec3, inner ℝ (P_op f) g = inner ℝ f (P_op g)) ∧ Function.Injective invFreqOp ∧ (∀ f g : L2Vec3, inner ℝ (invFreqOp f) g = inner ℝ f (invFreqOp g)) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      IsCompactOperator ((K_op - P_op).comp invFreqOp) ∧ (b ≤ 1 → ∃ J_b : L2Vec3 →L[ℝ] L2Vec3, Function.Injective J_b ∧ ∀ f : L2Vec3, (J_b f : Vec3 → ℝ) =ᵐ[volume]
          fun v => (unitMaxwellian v) ^ ((1 - b) / 2) * f v) := by sorry

theorem carleman_L2_nullvector_continuous_and_in_N (f : L2Vec3) (hNull : (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * f w) =ᵐ[volume]
      fun v : Vec3 => collisionFreq v * f v) : ∃ h : Vec3 → ℝ, Continuous h ∧ (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * f v) =ᵐ[volume] h ∧
      ((∀ v vStar ω : Vec3, normSq3 ω = 1 → 0 < dot3 (sub3 v vStar) ω → pairDiff h v vStar ω = 0) → ∃ (α d : ℝ) (b : Vec3), (∀ v : Vec3, h v = collisionInvariant α b d v) ∧
          (f : Vec3 → ℝ) =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * collisionInvariant α b d v) := by sorry

theorem carleman_L2_nullvector_in_N_from_collision_form (f : L2Vec3) (hNull : (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * f w) =ᵐ[volume]
      fun v : Vec3 => collisionFreq v * f v) : ∃ h : Vec3 → ℝ, Continuous h ∧ (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * f v) =ᵐ[volume] h ∧
      ((Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧ (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0) →
        ∃ (α d : ℝ) (b : Vec3), (∀ v : Vec3, h v = collisionInvariant α b d v) ∧
          (f : Vec3 → ℝ) =ᵐ[volume] fun v => Real.sqrt (unitMaxwellian v) * collisionInvariant α b d v) := by sorry

theorem concrete_weighted_fredholm_intertwining_and_inversion (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∃ (K_b P_b K_1 P_1 invFreqOp J_b : L2Vec3 →L[ℝ] L2Vec3) (φ_b ψ_b ψ_1 : Fin 5 → L2Vec3),
      IsCompactOperator K_b ∧ IsCompactOperator P_b ∧ IsCompactOperator K_1 ∧ IsCompactOperator P_1 ∧ Function.Injective invFreqOp ∧ Function.Injective J_b ∧
      (∀ f : L2Vec3, (K_b f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
      (∀ i : Fin 5, (φ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
      (∀ i : Fin 5, (ψ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧ P_b = ∑ i : Fin 5, (innerSL ℝ (φ_b i)).smulRight (ψ_b i) ∧
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧ P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (J_b f : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 - b) / 2) * f v) ∧
      J_b.comp K_b = K_1.comp J_b ∧ J_b.comp P_b = P_1.comp J_b ∧ J_b.comp invFreqOp = invFreqOp.comp J_b ∧
      J_b.comp (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) = (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp).comp J_b ∧
      (Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) → Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) ∧
        IsUnit (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ g : L2Vec3, c * ‖g‖ ≤ ‖(ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp) g‖) ∧
      (((∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume] fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) ∧ (∀ u : L2Vec3, ∀ h : Vec3 → ℝ,
          (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume] (fun v : Vec3 => collisionFreq v * u v) →
          Continuous h → (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * u v) =ᵐ[volume] h → Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
          (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0)) → Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) ∧
        IsUnit (ContinuousLinearMap.id ℝ L2Vec3 - (K_b - P_b).comp invFreqOp)) := by sorry

theorem concrete_L2_boltzmann_spectral_gap_and_inverse : ∃ (K_1 P_1 invFreqOp sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3),
      IsCompactOperator K_1 ∧ IsCompactOperator P_1 ∧ Function.Injective invFreqOp ∧ Function.Injective sqrtInvFreqOp ∧ sqrtInvFreqOp.comp sqrtInvFreqOp = invFreqOp ∧
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧ P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) ∧
      let S : L2Vec3 →L[ℝ] L2Vec3 := ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp)
      (∀ x y : L2Vec3, inner ℝ (S x) y = inner ℝ x (S y)) ∧ (Function.Injective (ContinuousLinearMap.id ℝ L2Vec3 - (K_1 - P_1).comp invFreqOp) →
       (∀ w : L2Vec3, 0 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) → ∃ (S_equiv : L2Vec3 ≃L[ℝ] L2Vec3) (invLP_op : L2Vec3 →L[ℝ] L2Vec3) (c₀ : ℝ), 0 < c₀ ∧
         S_equiv.toContinuousLinearMap = S ∧ invLP_op = sqrtInvFreqOp.comp (S_equiv.symm.toContinuousLinearMap.comp sqrtInvFreqOp) ∧
         (∀ w : L2Vec3, c₀ * ‖w‖ ^ 2 ≤ inner ℝ w (S w)) ∧ (∀ w : L2Vec3, P_1 (sqrtInvFreqOp w) = 0 → c₀ * ‖w‖ ^ 2 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
         (∀ f g : L2Vec3, inner ℝ (invLP_op f) g = inner ℝ f (invLP_op g)) ∧ (∀ f : L2Vec3, f ≠ 0 → 0 < inner ℝ f (invLP_op f)) ∧
         ((∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume] fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) → ∀ f : L2Vec3, P_1 f = 0 → P_1 (invLP_op f) = 0 ∧
             (fun v : Vec3 => collisionFreq v * (invLP_op f : Vec3 → ℝ) v - ∫ w : Vec3, carlemanKernel 1 v w * (invLP_op f : Vec3 → ℝ) w) =ᵐ[volume] (f : Vec3 → ℝ) ∧
             ∀ u' : L2Vec3, P_1 u' = 0 → (fun v : Vec3 => collisionFreq v * (u' : Vec3 → ℝ) v - ∫ w : Vec3, carlemanKernel 1 v w * (u' : Vec3 → ℝ) w) =ᵐ[volume] (f : Vec3 → ℝ) →
               u' = invLP_op f)) := by sorry

theorem concrete_unbounded_L_self_adjoint : ∃ (K_1 invFreqOp : L2Vec3 →L[ℝ] L2Vec3), IsCompactOperator K_1 ∧ Function.Injective invFreqOp ∧
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧ (∀ y : L2Vec3, (∀ x : L2Vec3, inner ℝ (invFreqOp x) y = 0) → y = 0) ∧
      (LinearMap.range invFreqOp.toLinearMap).topologicalClosure = ⊤ ∧ (∀ x₁ x₂ : L2Vec3, inner ℝ (x₁ - K_1 (invFreqOp x₁)) (invFreqOp x₂) =
          inner ℝ (invFreqOp x₁) (x₂ - K_1 (invFreqOp x₂))) ∧ (∀ y z : L2Vec3, (∀ x : L2Vec3, inner ℝ (x - K_1 (invFreqOp x)) y = inner ℝ (invFreqOp x) z) ↔
          ∃ x : L2Vec3, y = invFreqOp x ∧ z = x - K_1 (invFreqOp x)) := by sorry

theorem concrete_collision_operator_system_realization : ∃ (K_1 P_1 invFreqOp sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3),
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧ P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) ∧
      (((∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume] fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) ∧
        (∀ w : L2Vec3, 0 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧ (∀ u : L2Vec3, ∀ h : Vec3 → ℝ,
          (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume] (fun v : Vec3 => collisionFreq v * u v) →
          Continuous h → (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * u v) =ᵐ[volume] h → Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
          (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0)) →
        ∃ (O : CollisionOperatorSystem) (S_equiv : L2Vec3 ≃L[ℝ] L2Vec3) (invLP_op Q_print : L2Vec3 →L[ℝ] L2Vec3) (c₀ : ℝ), 0 < c₀ ∧ S_equiv.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp) ∧
          invLP_op = sqrtInvFreqOp.comp (S_equiv.symm.toContinuousLinearMap.comp sqrtInvFreqOp) ∧
          (∀ w : L2Vec3, sqrtInvFreqOp (Q_print w) = (ContinuousLinearMap.id ℝ L2Vec3 - P_1) (sqrtInvFreqOp w)) ∧
          (∀ w : L2Vec3, c₀ * ‖Q_print w‖ ^ 2 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧ (∀ f : Vec3 → ℝ, O.InvDomain f ↔
            MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) 2 volume) ∧
          (∀ f g : Vec3 → ℝ, ∀ fL2 gL2 : L2Vec3, O.InvDomain f → O.InvDomain g → (fL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * f v) →
            (gL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * g v) → O.invPairing f g = inner ℝ fL2 (invLP_op gL2)) ∧ (∀ b : ℝ, (hb0 : 0 < b) → (hb2 : b < 2) →
            (∀ f : L2Vec3, ((O.conjEquiv b hb0 hb2) (O.K_op b ((O.conjEquiv b hb0 hb2).symm f)) : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
            (∃ φ_b ψ_b : Fin 5 → L2Vec3, (∀ i : Fin 5, (φ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
              (∀ i : Fin 5, (ψ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
              ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.P_op b)).comp
                (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap = ∑ i : Fin 5, (innerSL ℝ (φ_b i)).smulRight (ψ_b i)) ∧
            ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.invFreqOp b)).comp (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap = invFreqOp) ∧
          (∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.K_op b) ∧ IsCompactOperator (O.compactPert b)) ∧
          (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ h : O.FormFn, c₁ * O.orthFormNormSq h ≤ O.dirichletForm h h) ∧ (∀ b : ℝ, 0 < b → b ≤ 1 → ∃ inv : (O.L2Mb b).Carrier ≃L[ℝ] (O.L2Mb b).Carrier,
              inv.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ (O.L2Mb b).Carrier - O.compactPert b) ∧ 0 < O.viscosity ∧ 0 < O.diffusivity ∧
          (∀ i j k l : Fin 3, O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) = O.viscosity * isotropicRank4 i j k l) ∧
          (∀ i j : Fin 3, O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) = thermalHeatCapacity * O.diffusivity * kroneckerDelta i j) ∧
          (∀ i j k : Fin 3, O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0)) := by sorry

theorem carleman_pointwise_and_dirichlet_form_identity :
    (∀ a : Vec3, (∫ ω : UnitSphere3, max 0 (dot3 a (WithLp.ofLp ω.1)) ∂sphereMeasure3) = Real.pi * norm3 a) ∧
    (∀ v : Vec3, collisionFreq v = ∫ w : Vec3, Real.pi * norm3 (sub3 v w) * unitMaxwellian w) ∧
    (∀ (b : ℝ) (v : Vec3) (h : Vec3 → ℝ), Measurable h →
      (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar * |h (postCollisionV v vStar (WithLp.ofLp ω.1))|) ∂sphereMeasure3 ∂volume) < ⊤ →
      (∫⁻ vStar : Vec3, ∫⁻ ω : UnitSphere3, ENNReal.ofReal (collisionKernelB v vStar (WithLp.ofLp ω.1) * unitMaxwellian vStar * |h vStar|) ∂sphereMeasure3 ∂volume) < ⊤ →
      (∫ w : Vec3, carlemanKernel b v w * ((unitMaxwellian w) ^ (b / 2) * h w)) = (unitMaxwellian v) ^ (b / 2) * ∫ p : Vec3 × UnitSphere3, collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * (h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) + h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - h p.1) ∂(volume.prod sphereMeasure3)) ∧
    (∀ (b : ℝ), 0 < b → b < 2 → ∀ (f : L2Vec3) (h : Vec3 → ℝ), Measurable h →
      (fun w : Vec3 => (unitMaxwellian w) ^ (-(b / 2)) * (f : Vec3 → ℝ) w) =ᵐ[volume] h →
      ∀ v : Vec3, (∫ w : Vec3, carlemanKernel b v w * (f : Vec3 → ℝ) w) = (unitMaxwellian v) ^ (b / 2) * ∫ p : Vec3 × UnitSphere3, collisionKernelB v p.1 (WithLp.ofLp p.2.1) * unitMaxwellian p.1 * (h (postCollisionV v p.1 (WithLp.ofLp p.2.1)) + h (postCollisionVStar v p.1 (WithLp.ofLp p.2.1)) - h p.1) ∂(volume.prod sphereMeasure3)) ∧
    (∀ (K_1 sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3),
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) →
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) →
      ∀ (w : L2Vec3) (h : Vec3 → ℝ), Measurable h →
        (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp w : Vec3 → ℝ) v) =ᵐ[volume] h →
        Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧
        inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w))) = (1 / 4 : ℝ) * ∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) ∧
    (∀ (K_1 sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3),
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) →
      (∀ f g : L2Vec3, inner ℝ (K_1 f) g = inner ℝ f (K_1 g)) →
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) →
      (∀ f g : L2Vec3, inner ℝ (sqrtInvFreqOp f) g = inner ℝ f (sqrtInvFreqOp g)) →
      ∀ (w₁ w₂ : L2Vec3) (h₁ h₂ : Vec3 → ℝ), Measurable h₁ → Measurable h₂ →
        (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp w₁ : Vec3 → ℝ) v) =ᵐ[volume] h₁ →
        (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * (sqrtInvFreqOp w₂ : Vec3 → ℝ) v) =ᵐ[volume] h₂ →
        Integrable (fun p : Vec3 × Vec3 × UnitSphere3 => collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1 * pairDiff h₁ p.1 p.2.1 (WithLp.ofLp p.2.2.1) * pairDiff h₂ p.1 p.2.1 (WithLp.ofLp p.2.2.1)) collisionMeasure3 ∧
        inner ℝ w₁ (w₂ - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w₂))) = (1 / 4 : ℝ) * ∫ p : Vec3 × Vec3 × UnitSphere3, collisionKernelB p.1 p.2.1 (WithLp.ofLp p.2.2.1) * unitMaxwellian p.1 * unitMaxwellian p.2.1 * pairDiff h₁ p.1 p.2.1 (WithLp.ofLp p.2.2.1) * pairDiff h₂ p.1 p.2.1 (WithLp.ofLp p.2.2.1) ∂collisionMeasure3) := by sorry

theorem carleman_three_b1_premises
    (K_1 sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3)
    (hK1Rep : ∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w)
    (hψ1 : ∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v)
    (hSqrtInvRep : ∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) :
    (∀ i : Fin 5, (K_1 (ψ_1 i) : Vec3 → ℝ) =ᵐ[volume] fun v => collisionFreq v * (ψ_1 i : Vec3 → ℝ) v) ∧
    (∀ w : L2Vec3, 0 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
    (∀ u : L2Vec3, ∀ h : Vec3 → ℝ,
      (fun v : Vec3 => ∫ w : Vec3, carlemanKernel 1 v w * u w) =ᵐ[volume] (fun v : Vec3 => collisionFreq v * u v) →
      Continuous h → (fun v : Vec3 => (unitMaxwellian v) ^ (-(1 : ℝ) / 2) * u v) =ᵐ[volume] h →
      Integrable (collisionDirichletIntegrand h) collisionMeasure3 ∧ (∫ p, collisionDirichletIntegrand h p ∂collisionMeasure3) = 0) := by sorry

theorem concrete_collision_operator_system_realization_unconditional :
    ∃ (K_1 P_1 invFreqOp sqrtInvFreqOp : L2Vec3 →L[ℝ] L2Vec3) (ψ_1 : Fin 5 → L2Vec3)
      (O : CollisionOperatorSystem) (S_equiv : L2Vec3 ≃L[ℝ] L2Vec3) (invLP_op Q_print : L2Vec3 →L[ℝ] L2Vec3) (c₀ : ℝ),
      (∀ f : L2Vec3, (K_1 f : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel 1 v w * f w) ∧
      (∀ i : Fin 5, (ψ_1 i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ ((1 : ℝ) / 2) * invBasis i v) ∧
      P_1 = ∑ i : Fin 5, (innerSL ℝ (ψ_1 i)).smulRight (ψ_1 i) ∧
      (∀ f : L2Vec3, (invFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (collisionFreq v)⁻¹ * f v) ∧
      (∀ f : L2Vec3, (sqrtInvFreqOp f : Vec3 → ℝ) =ᵐ[volume] fun v => (Real.sqrt (collisionFreq v))⁻¹ * f v) ∧
      0 < c₀ ∧
      S_equiv.toContinuousLinearMap = ContinuousLinearMap.id ℝ L2Vec3 - sqrtInvFreqOp.comp ((K_1 - P_1).comp sqrtInvFreqOp) ∧
      invLP_op = sqrtInvFreqOp.comp (S_equiv.symm.toContinuousLinearMap.comp sqrtInvFreqOp) ∧
      (∀ w : L2Vec3, sqrtInvFreqOp (Q_print w) = (ContinuousLinearMap.id ℝ L2Vec3 - P_1) (sqrtInvFreqOp w)) ∧
      (∀ w : L2Vec3, c₀ * ‖Q_print w‖ ^ 2 ≤ inner ℝ w (w - sqrtInvFreqOp (K_1 (sqrtInvFreqOp w)))) ∧
      (∀ f : Vec3 → ℝ, O.InvDomain f ↔ MemLp (fun v : Vec3 => Real.sqrt (collisionFreq v) * Real.sqrt (unitMaxwellian v) * f v) 2 volume) ∧
      (∀ f g : Vec3 → ℝ, ∀ fL2 gL2 : L2Vec3, O.InvDomain f → O.InvDomain g →
        (fL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * f v) →
        (gL2 : Vec3 → ℝ) =ᵐ[volume] (fun v => Real.sqrt (unitMaxwellian v) * g v) →
        O.invPairing f g = inner ℝ fL2 (invLP_op gL2)) ∧
      (∀ b : ℝ, (hb0 : 0 < b) → (hb2 : b < 2) →
        (∀ f : L2Vec3, ((O.conjEquiv b hb0 hb2) (O.K_op b ((O.conjEquiv b hb0 hb2).symm f)) : Vec3 → ℝ) =ᵐ[volume] fun v => ∫ w : Vec3, carlemanKernel b v w * f w) ∧
        (∃ φ_b ψ_b : Fin 5 → L2Vec3,
          (∀ i : Fin 5, (φ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (1 - b / 2) * invBasis i v) ∧
          (∀ i : Fin 5, (ψ_b i : Vec3 → ℝ) =ᵐ[volume] fun v => (unitMaxwellian v) ^ (b / 2) * invBasis i v) ∧
          ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.P_op b)).comp (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap = ∑ i : Fin 5, (innerSL ℝ (φ_b i)).smulRight (ψ_b i)) ∧
        ((O.conjEquiv b hb0 hb2).toContinuousLinearMap.comp (O.invFreqOp b)).comp (O.conjEquiv b hb0 hb2).symm.toContinuousLinearMap = invFreqOp) ∧
      (∀ b : ℝ, 0 < b → b < 2 → IsCompactOperator (O.K_op b) ∧ IsCompactOperator (O.compactPert b)) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ h : O.FormFn, c₁ * O.orthFormNormSq h ≤ O.dirichletForm h h) ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 → ∃ inv : (O.L2Mb b).Carrier ≃L[ℝ] (O.L2Mb b).Carrier, inv.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ (O.L2Mb b).Carrier - O.compactPert b) ∧
      0 < O.viscosity ∧ 0 < O.diffusivity ∧
      (∀ i j k l : Fin 3, O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) = O.viscosity * isotropicRank4 i j k l) ∧
      (∀ i j : Fin 3, O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) = thermalHeatCapacity * O.diffusivity * kroneckerDelta i j) ∧
      (∀ i j k : Fin 3, O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0) := by sorry

theorem compact_limit_of_compact_truncations (X : BanachSpaceR) (T : X.Carrier →L[ℝ] X.Carrier)
    (trunc : ℕ → X.Carrier →L[ℝ] X.Carrier) (hComp : ∀ n : ℕ, IsCompactOperator (trunc n)) (hNorm : Tendsto (fun n : ℕ => ‖trunc n - T‖) atTop (nhds 0)) :
    IsCompactOperator T := by sorry

theorem fredholm_inverse_from_compact_and_injective (X : BanachSpaceR) (K : X.Carrier →L[ℝ] X.Carrier)
    (hK : IsCompactOperator K) (hInj : Function.Injective (ContinuousLinearMap.id ℝ X.Carrier - K)) : ∃ inv : X.Carrier ≃L[ℝ] X.Carrier,
      inv.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ X.Carrier - K := by sorry

theorem collision_freq_comparable : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ v : Vec3, c₁ * weightM v ≤ collisionFreq v ∧ collisionFreq v ≤ c₂ * weightM v := by sorry

theorem collision_quarter_form_identity (μ_S : Measure Vec3) (hAnti : MeasurePreserving (smul3 (-1)) μ_S μ_S)
    (hUnit : ∀ᵐ ω ∂μ_S, normSq3 ω = 1) (h k : Vec3 → ℝ) (hInt1 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h q.1.1 * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S)) (hInt2 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h q.1.2 * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S)) (hInt3 : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 * h (postCollisionV q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S))
    (hInt4 : Integrable (fun q : (Vec3 × Vec3) × Vec3 => collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h (postCollisionVStar q.1.1 q.1.2 q.2) * pairDiff k q.1.1 q.1.2 q.2) (volume.prod μ_S)) :
    (∫ q : (Vec3 × Vec3) × Vec3, collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        h q.1.1 * (-(pairDiff k q.1.1 q.1.2 q.2)) ∂(volume.prod μ_S)) = (1 / 4 : ℝ) * ∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 * pairDiff h q.1.1 q.1.2 q.2 * pairDiff k q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) ∧
    0 ≤ (1 / 4 : ℝ) * ∫ q : (Vec3 × Vec3) × Vec3, collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        pairDiff h q.1.1 q.1.2 q.2 * pairDiff h q.1.1 q.1.2 q.2 ∂(volume.prod μ_S) := by sorry

theorem carleman_kernel_exponent_bound (b : ℝ) (hb0 : 0 < b) : (b < 2 → ∃ a_b : ℝ, 0 < a_b ∧ ∀ x r : ℝ, a_b * (r ^ 2 + x ^ 2) ≤ (b * x ^ 2 + (2 - b) * (x - r) ^ 2) / 4) ∧
    (b ≤ 1 → ∀ v : Vec3, unitMaxwellian v ≤ (unitMaxwellian v) ^ b) := by sorry

theorem isotropic_tensors_from_O3 (InvDomain : (Vec3 → ℝ) → Prop) (hStress : ∀ i j : Fin 3, InvDomain (fun v => tracelessStress v i j))
    (hHeat : ∀ i : Fin 3, InvDomain (fun v => heatFluxMode v i)) (hDomAdd : ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g → InvDomain (fun v => f v + g v))
    (hDomSmul : ∀ c : ℝ, ∀ f : Vec3 → ℝ, InvDomain f → InvDomain (fun v => c * f v)) (hDomOrth : ∀ R : Fin 3 → Fin 3 → ℝ, IsOrthogonal3 R → ∀ f : Vec3 → ℝ,
      InvDomain f → InvDomain (fun v => f (applyMat3 R v))) (P : (Vec3 → ℝ) → (Vec3 → ℝ) → ℝ) (hSymm : ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g → P f g = P g f)
    (hAdd : ∀ f₁ f₂ g : Vec3 → ℝ, InvDomain f₁ → InvDomain f₂ → InvDomain g → P (fun v => f₁ v + f₂ v) g = P f₁ g + P f₂ g)
    (hSmul : ∀ c : ℝ, ∀ f g : Vec3 → ℝ, InvDomain f → InvDomain g → P (fun v => c * f v) g = c * P f g) (hOrth : ∀ R : Fin 3 → Fin 3 → ℝ, IsOrthogonal3 R → ∀ f g : Vec3 → ℝ,
      InvDomain f → InvDomain g → P (fun v => f (applyMat3 R v)) (fun v => g (applyMat3 R v)) = P f g) (hPos : ∀ f : Vec3 → ℝ, InvDomain f → IsOrthToInvariants f →
      0 < gaussianExpect3D (fun v => (f v) ^ 2) → 0 < P f f) :
    let ν := (1 / 10 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
      P (fun v => tracelessStress v i j) (fun v => tracelessStress v i j)
    let D := (1 / (3 * thermalHeatCapacity)) * ∑ i : Fin 3,
      P (fun v => heatFluxMode v i) (fun v => heatFluxMode v i)
    0 < ν ∧ 0 < D ∧ (∀ i j k l : Fin 3, P (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
        ν * isotropicRank4 i j k l) ∧ (∀ i j : Fin 3, P (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) = thermalHeatCapacity * D * kroneckerDelta i j) ∧ (∀ i j k : Fin 3,
      P (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0) := by sorry

theorem elastic_collision_invariants (v vStar ω : Vec3) (hω : normSq3 ω = 1) : add3 (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) = add3 v vStar ∧
    normSq3 (postCollisionV v vStar ω) + normSq3 (postCollisionVStar v vStar ω) = normSq3 v + normSq3 vStar ∧
    postCollisionV (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) ω = v ∧
    postCollisionVStar (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) ω = vStar ∧ ∀ α d : ℝ, ∀ b : Vec3, pairDiff (collisionInvariant α b d) v vStar ω = 0 := by sorry

theorem gaussian_moments_exact : gaussianExpect3D (fun _ => 1) = 1 ∧ gaussianExpect3D energyMode = -1 ∧ gaussianExpect3D (fun v => (energyMode v) ^ 2) = thermalHeatCapacity ∧
    (∀ i j : Fin 3, gaussianExpect3D (fun v => v i * v j * energyMode v) = 0) ∧ (∀ i j : Fin 3,
      gaussianExpect3D (fun v => v i * v j * (energyMode v) ^ 2) = thermalHeatCapacity * kroneckerDelta i j) ∧
    (∀ u : Vec3, ∀ i j : Fin 3, gaussianExpect3D (fun v => v i * v j * (dot3 u v) ^ 2) = normSq3 u * kroneckerDelta i j + 2 * u i * u j) := by sorry

theorem bracket_eq_two_dirichlet_and_equilibrium_intensities (D : ℝ) (b w : Vec3) (d φ : ℝ) :
    (1 / 2 : ℝ) = 2 * (1 / 4 : ℝ) ∧ (1 / thermalHeatCapacity = 2 / 5) ∧ (2 * D / thermalHeatCapacity = 4 * D / 5) ∧
    gaussianExpect3D (fun v => (dot3 v b + energyMode v * d) * hydroTest w φ v) = dot3 b w + d * φ := by sorry

/-! ### Theorem 4.1 for the hard-sphere Boltzmann equation -/

section
open scoped ZeroAtInfty
open Set

theorem hard_sphere_coefficients :
    (∀ i j : Fin 3, ∃ χ, IsLinearizedInverse χ (fun v => tracelessStress v i j)) ∧
    (∀ i : Fin 3, ∃ χ, IsLinearizedInverse χ (fun v => heatFluxMode v i)) ∧
    (∀ f χ₁ χ₂ : Vec3 → ℝ, IsLinearizedInverse χ₁ f → IsLinearizedInverse χ₂ f →
      χ₁ =ᵐ[volume] χ₂) ∧
    0 < hardSphereViscosity ∧ 0 < hardSphereDiffusivity := by sorry

theorem background_theorem {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p)
    {s : ℕ} (hs : 5 ≤ s) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ F g : ℝ → Vec3 → Vec3 → ℝ,
      IsClassicalBoltzmannSolution κ T F ∧
      (∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F t x v) ∧
      (∀ x v : Vec3, F 0 x v =
        unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
      (∀ t ∈ Icc 0 T, ∀ x v : Vec3,
        F t x v = unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * g t x v) ∧
      (∀ t ∈ Icc 0 T, ∀ v : Vec3, ∃ r : Hs s,
        (∀ x : Vec3, r.eval x =
          g t x v - Real.sqrt (unitMaxwellian v) * hydroAmplitude (u t x) (θ t x) v) ∧
        weightM v ^ 4 * ‖r‖ ≤ C * κ) ∧
      ∃ G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs s)), ∀ (t : Icc (0 : ℝ) T) (x v : Vec3),
        (G t v).eval x = weightM v ^ 4 * g t x v := by sorry

theorem background_theorem_uniform {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ (κ₁ : ℝ) (F g : ℝ → ℝ → Vec3 → Vec3 → ℝ), 0 < κ₁ ∧
      (∀ κ : ℝ, 0 < κ → κ ≤ κ₁ →
        IsClassicalBoltzmannSolution κ T (F κ) ∧
        (∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F κ t x v) ∧
        (∀ x v : Vec3, F κ 0 x v =
          unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
        (∀ t ∈ Icc 0 T, ∀ x v : Vec3,
          F κ t x v = unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * g κ t x v)) ∧
      ∀ s : ℕ, 5 ≤ s → ∃ κ₀ C : ℝ, 0 < κ₀ ∧ κ₀ ≤ κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        (∀ t ∈ Icc 0 T, ∀ v : Vec3, ∃ r : Hs s,
          (∀ x : Vec3, r.eval x =
            g κ t x v - Real.sqrt (unitMaxwellian v) * hydroAmplitude (u t x) (θ t x) v) ∧
          weightM v ^ 4 * ‖r‖ ≤ C * κ) ∧
        ∃ G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs s)), ∀ (t : Icc (0 : ℝ) T) (x v : Vec3),
          (G t v).eval x = weightM v ^ 4 * g κ t x v := by sorry

theorem background_unique {κ T C : ℝ} (hκ : 0 < κ) (hT : 0 < T) {F₁ F₂ : ℝ → Vec3 → Vec3 → ℝ}
    (h₁ : IsClassicalBoltzmannSolution κ T F₁) (h₂ : IsClassicalBoltzmannSolution κ T F₂)
    (hb₁ : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F₁ t x v| ≤ C * Real.sqrt (unitMaxwellian v))
    (hb₂ : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |F₂ t x v| ≤ C * Real.sqrt (unitMaxwellian v))
    (h0 : ∀ x v : Vec3, F₁ 0 x v = F₂ 0 x v) :
    ∀ t ∈ Icc 0 T, ∀ x v : Vec3, F₁ t x v = F₂ t x v := by sorry

end

theorem second_order_datum_positivity_and_collision_cancel (κ a₀ a aStar a' aStar' : ℝ)
    (hInv : a' + aStar' = a + aStar) : (1 / 2 : ℝ) ≤ secondOrderFactor κ a₀ ∧ 0 < secondOrderFactor κ a₀ ∧
    a' * aStar' - a * aStar = -((1 / 2 : ℝ) * (a' ^ 2 + aStar' ^ 2 - a ^ 2 - aStar ^ 2)) := by sorry

theorem chapman_enskog_flux_and_solvability (u d gradTheta : Vec3) (gradU : Fin 3 → Fin 3 → ℝ) (θ p ν D : ℝ) (dtTheta divD divUTheta lapTheta : ℝ) (dtU divUU gradP lapU : Vec3)
    (divD_eq : divD = dtTheta) (hDivFree : ∑ i : Fin 3, gradU i i = 0) (hMom : ∀ i : Fin 3, dtU i + divUU i + gradP i = ν * lapU i) (hHeat : dtTheta + divUTheta = D * lapTheta) :
    let a := fun v : Vec3 => dot3 u v + θ * energyMode v
    let b_inv := fun v : Vec3 =>
      (1 / 2 : ℝ) * (a v) ^ 2 + dot3 d v + p - (1 / 2 : ℝ) * normSq3 u - (thermalHeatCapacity / 2) * θ ^ 2
    (∀ i : Fin 3, gaussianExpect3D (fun v => v i * b_inv v) = d i) ∧
    (∀ i j : Fin 3, gaussianExpect3D (fun v => v i * v j * b_inv v) - ν * (∑ k : Fin 3, ∑ l : Fin 3, isotropicRank4 i j k l * gradU k l) =
        u i * u j + p * kroneckerDelta i j - ν * (gradU i j + gradU j i)) ∧ (∀ i : Fin 3, gaussianExpect3D (fun v => heatFluxMode v i * b_inv v) -
        thermalHeatCapacity * D * gradTheta i = thermalHeatCapacity * (u i * θ - D * gradTheta i)) ∧ (-dtTheta + divD = 0) ∧
    (∀ i : Fin 3, dtU i + (divUU i + gradP i - ν * lapU i) = 0) ∧ (thermalHeatCapacity * dtTheta + thermalHeatCapacity * (divUTheta - D * lapTheta) = 0) := by sorry

theorem gronwall_X_energy_and_duhamel_damping (T C κ lam : ℝ) (hT : 0 < T) (hC : 0 < C) (hκ : 0 < κ) (hlam : 0 < lam)
    (E : ℝ → ℝ) (hEderiv : ∀ t : ℝ, 0 ≤ t → t ≤ T → ∃ dE : ℝ, HasDerivAt E dE t ∧ dE ≤ C * E t + C * κ ^ 2) :
    (∀ t : ℝ, 0 ≤ t → t ≤ T → E t ≤ Real.exp (C * t) * (E 0 + C * t * κ ^ 2)) ∧ (∀ t : ℝ, 0 ≤ t → (∫ s in Set.Icc 0 t, (lam / κ ^ 2) * Real.exp (-((lam / κ ^ 2) * (t - s)))) =
        1 - Real.exp (-((lam * t) / κ ^ 2)) ∧ (∫ s in Set.Icc 0 t, (lam / κ ^ 2) * Real.exp (-((lam / κ ^ 2) * (t - s)))) ≤ 1) ∧
    (∀ (f₀ : ℝ) (g dam : ℝ → ℝ) (t : ℝ), 0 ≤ f₀ → 0 ≤ t → (∀ s ∈ Set.Icc 0 t, 0 ≤ g s) →
      0 ≤ Real.exp (-(dam t)) * f₀ + ∫ s in Set.Icc 0 t, Real.exp (-(dam t - dam s)) * g s) := by sorry

theorem gaussian_comparison_weight_bounds (v vStar ω : Vec3) (hω : normSq3 ω = 1) (a : ℝ) (ha : 0 < a) :
    weightM v ≤ weightM (postCollisionV v vStar ω) * weightM (postCollisionVStar v vStar ω) ∧ weightM v * Real.exp (-(a * normSq3 v)) ≤ 1 + (2 * a) ^ (-(1 : ℝ) / 2) := by sorry

theorem background_bootstrap_closure (C κ Y : ℝ) (hC : 0 < C) (hκpos : 0 < κ) (hκ : κ ≤ (8 * C)⁻¹)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (hBoot : Y ≤ C * κ + (1 / 4 : ℝ) * Y + C * κ * (Y + Y ^ 2)) : Y ≤ 2 * C * κ := by sorry

theorem vol_prop (V : VolumeSystem) : (∀ R : ℝ, V.R₀ ≤ R → ∀ L : List V.InvariantTest, V.FixedRDiluteLimit R L) ∧
    (∀ L : List V.InvariantTest, V.VolumeLimitInD L) ∧ (∀ t s : ℝ, 0 ≤ t → t ≤ V.T → 0 ≤ s → s ≤ V.T →
      ∀ h k : V.InvariantTest, Tendsto (fun R => V.finiteCloudCov R t h s k) atTop (nhds (V.wholeSpaceCov t h s k)) ∧
        V.wholeSpaceCov t h s k = V.initCovTerm t h s k + ∫ r in Set.Icc (0 : ℝ) (min t s), (1 / (2 * V.κ ^ 2)) * V.unscaledBracket r t h s k) := by sorry

/-! ### Proposition 5.1 for the hard-sphere gas -/

section
open scoped ENNReal
open ProbabilityTheory Set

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
              Tendsto R l atTop → TendstoInDistribution (fun _ x => x) l (fun x => x) (fun i => QR (R i)) Q := by sorry

theorem hydroTest_isInvariantTest {w : Vec3 → Vec3} {φ : Vec3 → ℝ} (hw : ∀ i, IsSobolevSmooth fun x => w x i)
    (hφ : IsSobolevSmooth φ) : IsInvariantTest fun x v => hydroTest (w x) (φ x) v := by sorry

theorem volume_limit_isKineticField {κ T : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {m : ℕ} {h : Fin m → Vec3 → Vec3 → ℝ}
    (hh : ∀ j, IsInvariantTest (h j)) [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)]
    [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] {Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)} [IsProbabilityMeasure Q]
    (hQ : IsCenteredGaussianFamily Q univ
      (fun p q : Icc (0 : ℝ) T × Fin m => kineticCov κ F (p.1, h p.2) (q.1, h q.2)) (fun p x => x p.1 p.2))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ}
    (hZ : IsKineticField κ T F μ Z) {X : Ω → C(Icc (0 : ℝ) T, Fin m → ℝ)}
    (hX : IsPathVersion μ T (fun j t => Z (t, h j)) X) : μ.map X = Q := by sorry

theorem cloud_rescaling {κ d T : ℝ} (hκ : 0 < κ) (hd : 0 < d) {G : Vec3 → Vec3 → ℝ}
    (hm : 0 < cloudMass G) :
    (cloudLaw κ d G).map (dilateConfig (cloudScale κ G)) =
        grandCanonicalLaw (cloudScale κ G * d) (scaledDatum κ (cloudScale κ G) G) ∧
      ∀ (h : Vec3 → Vec3 → ℝ), ∀ t ∈ Icc 0 T, ∀ ω : Config,
        cloudField κ T d G (fun z => h z.1 z.2) t ω = Real.sqrt (cloudMass G) *
          centeredField (cloudScale κ G * d) (scaledDatum κ (cloudScale κ G) G)
            (hardSphereDynamics (cloudScale κ G * d) (cloudScale κ G * (T / κ)))
            (scaledObs (cloudScale κ G) fun z => h z.1 z.2) (cloudScale κ G * (t / κ))
            (dilateConfig (cloudScale κ G) ω) := by sorry

theorem cloudSum_integrable (hHS : HardSphereFlowExists) {κ d T : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hT : 0 < T)
    {G : Vec3 → Vec3 → ℝ} (hG : Measurable fun z : Phase => G z.1 z.2) {A γ R : ℝ} (hγ : 0 < γ)
    (hGb : ∀ x v, 0 ≤ G x v ∧ G x v ≤ A * Real.exp (-(γ * normSq3 v))) (hGs : ∀ x v, R < norm3 x → G x v = 0)
    {h : Vec3 → Vec3 → ℝ} (hh : IsInvariantTest h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (cloudSum κ T d (fun z : Phase => h z.1 z.2) t) (cloudLaw κ d G) := by sorry

end

/-! ### The spatial cutoff of Section 5 -/

section
open scoped ZeroAtInfty
open Set

theorem exists_isCutoffProfile : ∃ ρ : Vec3 → ℝ, IsCutoffProfile ρ := by sorry

theorem cutoff_background {κ T A : ℝ} (hκ : 0 < κ) (hT : 0 < T) {F : ℝ → Vec3 → Vec3 → ℝ}
    (hF : IsDecayingBackground κ T A F) {ρ : Vec3 → ℝ} (hρ : IsCutoffProfile ρ) :
    ∃ (γ C R₀ : ℝ) (FR : ℝ → ℝ → Vec3 → Vec3 → ℝ), 0 < γ ∧ 0 < R₀ ∧
      (∀ R : ℝ, R₀ ≤ R → IsClassicalBoltzmannSolution κ T (FR R) ∧
        (∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ FR R t x v) ∧
        (∀ x v : Vec3, FR R 0 x v = cutoffAt ρ R x * F 0 x v) ∧
        ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |FR R t x v| ≤ C * Real.exp (-(γ * normSq3 v))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
        Real.exp (γ * normSq3 v) * |FR R t x v - cutoffAt ρ R x * F t x v| ≤ ε := by sorry

theorem background_isDecaying {κ T : ℝ} {s : ℕ} (hs : 5 ≤ s) {F g : ℝ → Vec3 → Vec3 → ℝ}
    (hF : IsClassicalBoltzmannSolution κ T F)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ F t x v)
    (hexp : ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      F t x v = unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * g t x v)
    (G : C(Icc (0 : ℝ) T, C₀(Vec3, Hs s)))
    (hG : ∀ (t : Icc (0 : ℝ) T) (x v : Vec3), (G t v).eval x = weightM v ^ 4 * g t x v) :
    ∃ A : ℝ, IsDecayingBackground κ T A F := by sorry

theorem cutoff_background_of_fluid {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ (A : ℝ) (F : ℝ → Vec3 → Vec3 → ℝ),
      IsDecayingBackground κ T A F ∧
      (∀ x v : Vec3, F 0 x v =
        unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
      ∀ ρ : Vec3 → ℝ, IsCutoffProfile ρ → ∃ (γ C R₀ : ℝ) (FR : ℝ → ℝ → Vec3 → Vec3 → ℝ), 0 < γ ∧ 0 < R₀ ∧
        (∀ R : ℝ, R₀ ≤ R → IsClassicalBoltzmannSolution κ T (FR R) ∧
          (∀ t ∈ Icc 0 T, ∀ x v : Vec3, 0 ≤ FR R t x v) ∧
          (∀ x v : Vec3, FR R 0 x v = cutoffAt ρ R x * F 0 x v) ∧
          ∀ t ∈ Icc 0 T, ∀ x v : Vec3, |FR R t x v| ≤ C * Real.exp (-(γ * normSq3 v))) ∧
        ∀ ε : ℝ, 0 < ε → ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
          Real.exp (γ * normSq3 v) * |FR R t x v - cutoffAt ρ R x * F t x v| ≤ ε := by sorry

end

theorem volume_rescaling_identities (κ mR d C T b₀ b₁ : ℝ) (hκ : 0 < κ) (hmR : 0 < mR) (hd : 0 < d) (hC : 0 ≤ C) (hT : 0 ≤ T) (hb : b₀ < b₁) :
    let l := Real.sqrt (κ / mR)
    let η := (κ * d ^ 2)⁻¹
    let ε := l * d
    let μ := (ε ^ 2)⁻¹
    (μ = η * mR ∧ mR * l ^ 3 * (l / κ) * (κ * l)⁻¹ ^ 2 = (κ ^ 2)⁻¹) ∧ Summable (fun n : ℕ =>
      (C * T) ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / (b₁ - b₀))) ^ n) := by sorry

theorem cutoff_bootstrap_and_mild_series_convergence : (∀ (N : ℕ) (D : ℕ → ℝ) (res : ℝ), 0 ≤ res → D 0 = 0 →
      (∀ k : ℕ, k < N → D (k + 1) ≤ D k + res + (1 / 2 : ℝ) * D (k + 1)) → D N ≤ ((2 : ℝ) ^ N - 1) * (2 * res)) ∧
    (∀ (R₀ : ℝ) (a : ℝ → ℕ → ℝ) (b maj : ℕ → ℝ), Summable maj → (∀ R : ℝ, R₀ ≤ R → ∀ n : ℕ, |a R n| ≤ maj n) → (∀ n : ℕ, Tendsto (fun R => a R n) atTop (nhds (b n))) →
      Tendsto (fun R => ∑' n : ℕ, a R n) atTop (nhds (∑' n : ℕ, b n))) := by sorry

theorem flu_energy (F : FluidSystem) : ∃ δ C_T C_br κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < C_br ∧ 0 < κ_e ∧ κ_e ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_e → (∀ d : F.AdjointData, F.HasUniqueEnergySol δ κ d ∧ (∀ τ : ℝ, 0 ≤ τ → τ ≤ F.adjTime d → F.eHM1 κ d τ + δ * F.eQHvarpi κ d τ ≤
              C_T * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) + F.intSourcePR d + κ ^ 2 * F.intSourceQR d)) ∧
          (κ ^ 2)⁻¹ * ∫ τ in Set.Icc 0 (F.adjTime d), (F.dVM1 κ d τ + δ * F.dVvarpi κ d τ) ≤
            C_T * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) + F.intSourcePR d + κ ^ 2 * F.intSourceQR d)) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ F.T → ∀ h : F.BracketTest, F.bracketVal κ s h ≤ C_br * (κ ^ 2)⁻¹ * F.qVvarpiSq h) ∧
        (∀ f : F.EnergyTest, F.fieldVarSup κ f ≤ C_T * (F.testHM1Sq f + δ * F.testQHvarpiSq f)) := by sorry

/-! ### The background of Section 6 -/

section
open Set
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

theorem fluctuation_background {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ κ₀ G C_F C : ℝ, 0 < κ₀ ∧ 0 ≤ G ∧ 0 ≤ C_F ∧ 0 ≤ C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ F g : ℝ → Vec3 → Vec3 → ℝ,
        IsClassicalBoltzmannSolution κ T F ∧
        (∀ x v : Vec3, F 0 x v =
          unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
        IsTheorem41Background T G C_F κ F g ∧
        ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
          (1 + norm3 v) ^ 4 * |g t x v - halfMaxwellian v * hydroAmplitude (u t x) (θ t x) v| ≤ C * κ ∧
          ∀ j : Fin 3, (1 + norm3 v) ^ 4 * |gradX (g t) j x v -
            halfMaxwellian v * gradX (fun y w => hydroAmplitude (u t y) (θ t y) w) j x v| ≤ C * κ := by sorry

end

/-! ### Lemma 6.2 for functions of `(s, x, v)` -/

section
open scoped ENNReal
open ProbabilityTheory
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

theorem adjoint_two_weight_energy {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F)
    (hLions : LionsTripleInput) :
    ∃ δ κ₀ C : ℝ, 0 < δ ∧ 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ F g : ℝ → Vec3 → Vec3 → ℝ, IsTheorem41Background T G C_F κ F g →
      (∀ t : ℝ, 0 < t → t ≤ T → ∀ (f : Vec3 → Vec3 → ℝ) (R : ℝ → Vec3 → Vec3 → ℝ),
        Measurable (Function.uncurry f) → IsMeasurableOn t R →
        (adjointEnergy δ f + adjointSourceCost κ t R < ⊤ →
          (∃ h, IsEnergySolution κ t δ F f R h) ∧
          ∀ h h', IsEnergySolution κ t δ F f R h → IsEnergySolution κ t δ F f R h' →
            ∀ s ∈ Set.Icc (0 : ℝ) t, Function.uncurry (h s) =ᵐ[phaseVol] Function.uncurry (h' s)) ∧
        ∀ h, IsEnergySolution κ t δ F f R h →
          (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
              ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
            ENNReal.ofReal C * (adjointEnergy δ f + adjointSourceCost κ t R)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ h : Vec3 → Vec3 → ℝ, Measurable (Function.uncurry h) →
        weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h) < ⊤ →
        Integrable (bracketDensity (F s) h h)
            (phaseVol.prod ((volume : Measure Vec3).prod sphereMeasure3)) ∧
          ENNReal.ofReal (instantBracket κ (F s) h h) ≤ ENNReal.ofReal (C * (κ ^ 2)⁻¹) *
            weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ), IsKineticField κ T F μ Z →
        ∃ Z' : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ,
          IsCenteredGaussianFamily μ (finiteEnergyTests T δ) (energyCov κ δ F) Z' ∧
          (∀ p, p.1 ∈ Set.Icc (0 : ℝ) T → IsKineticTest p.2 → Z' p =ᵐ[μ] Z p) ∧
          (∀ p ∈ finiteEnergyTests T δ,
            ∫⁻ ω, ENNReal.ofReal (Z' p ω ^ 2) ∂μ ≤ ENNReal.ofReal C * adjointEnergy δ p.2) ∧
          ∀ (t : ℝ) (f : Vec3 → Vec3 → ℝ) (φ : ℕ → Vec3 → Vec3 → ℝ),
            (t, f) ∈ finiteEnergyTests T δ → (∀ n, IsKineticTest (φ n)) →
            Tendsto (fun n => adjointEnergy δ fun x v => φ n x v - f x v) atTop (𝓝 0) →
            Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((Z (t, φ n) ω - Z' (t, f) ω) ^ 2) ∂μ)
              atTop (𝓝 0) := by sorry

theorem exists_kineticField {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F)
    (hLions : LionsTripleInput) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ F g : ℝ → Vec3 → Vec3 → ℝ,
      IsTheorem41Background T G C_F κ F g →
      ∃ Z : ℝ × (Vec3 → Vec3 → ℝ) → (ℕ → ℝ) → ℝ,
        IsKineticField κ T F (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) Z := by sorry

theorem adjoint_energy_for_background {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p)
    (hLions : LionsTripleInput) :
    ∃ δ κ₀ C : ℝ, 0 < δ ∧ 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ F : ℝ → Vec3 → Vec3 → ℝ,
      IsClassicalBoltzmannSolution κ T F ∧
      (∀ x v : Vec3, F 0 x v =
        unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
      (∀ t : ℝ, 0 < t → t ≤ T → ∀ (f : Vec3 → Vec3 → ℝ) (R : ℝ → Vec3 → Vec3 → ℝ),
        Measurable (Function.uncurry f) → IsMeasurableOn t R →
        adjointEnergy δ f + adjointSourceCost κ t R < ⊤ →
          ∃ h, IsEnergySolution κ t δ F f R h ∧
            (∀ h', IsEnergySolution κ t δ F f R h' →
              ∀ s ∈ Set.Icc (0 : ℝ) t, Function.uncurry (h s) =ᵐ[phaseVol] Function.uncurry (h' s)) ∧
            (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
                ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
              ENNReal.ofReal C * (adjointEnergy δ f + adjointSourceCost κ t R)) ∧
      ∃ Z Z' : ℝ × (Vec3 → Vec3 → ℝ) → (ℕ → ℝ) → ℝ,
        IsKineticField κ T F (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) Z ∧
        IsCenteredGaussianFamily (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
          (finiteEnergyTests T δ) (energyCov κ δ F) Z' ∧
        (∀ q, q.1 ∈ Set.Icc (0 : ℝ) T → IsKineticTest q.2 →
          Z' q =ᵐ[Measure.infinitePi fun _ : ℕ => gaussianReal 0 1] Z q) ∧
        ∀ q ∈ finiteEnergyTests T δ,
          ∫⁻ ω, ENNReal.ofReal (Z' q ω ^ 2) ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) ≤
            ENNReal.ofReal C * adjointEnergy δ q.2 := by sorry

end

/-! ### Lemma 6.2 -/

section
open scoped ENNReal
open ProbabilityTheory
open HardSphereFluctuations.Lemma62 HardSphereFluctuations.Lemma62.Assembly

theorem two_weight_energy {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F) :
    ∃ δ κ₀ C : ℝ, 0 < δ ∧ 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ F g : ℝ → Vec3 → Vec3 → ℝ, IsTheorem41Background T G C_F κ F g →
      (∀ t : ℝ, 0 < t → t ≤ T → ∀ (f : Vec3 → Vec3 → ℝ) (R : ℝ → Vec3 → Vec3 → ℝ),
        Measurable (Function.uncurry f) → IsMeasurableOn t R →
        (adjointEnergy δ f + adjointSourceCost κ t R < ⊤ →
          (∃ h, IsEnergySolution κ t δ F f R h) ∧
          ∀ h h', IsEnergySolution κ t δ F f R h → IsEnergySolution κ t δ F f R h' →
            ∀ s ∈ Set.Icc (0 : ℝ) t, Function.uncurry (h s) =ᵐ[phaseVol] Function.uncurry (h' s)) ∧
        ∀ h, IsEnergySolution κ t δ F f R h →
          (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
              ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
            ENNReal.ofReal C * (adjointEnergy δ f + adjointSourceCost κ t R)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, ∀ h : Vec3 → Vec3 → ℝ, Measurable (Function.uncurry h) →
        weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h) < ⊤ →
        Integrable (bracketDensity (F s) h h)
            (phaseVol.prod ((volume : Measure Vec3).prod sphereMeasure3)) ∧
          ENNReal.ofReal (instantBracket κ (F s) h h) ≤ ENNReal.ofReal (C * (κ ^ 2)⁻¹) *
            weightedSqNorm (fun v => collisionFreq v * halfMaxwellian v) (projOrthXV h)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ), IsKineticField κ T F μ Z →
        ∃ Z' : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ,
          IsCenteredGaussianFamily μ (finiteEnergyTests T δ) (energyCov κ δ F) Z' ∧
          (∀ p, p.1 ∈ Set.Icc (0 : ℝ) T → IsKineticTest p.2 → Z' p =ᵐ[μ] Z p) ∧
          (∀ p ∈ finiteEnergyTests T δ,
            ∫⁻ ω, ENNReal.ofReal (Z' p ω ^ 2) ∂μ ≤ ENNReal.ofReal C * adjointEnergy δ p.2) ∧
          ∀ (t : ℝ) (f : Vec3 → Vec3 → ℝ) (φ : ℕ → Vec3 → Vec3 → ℝ),
            (t, f) ∈ finiteEnergyTests T δ → (∀ n, IsKineticTest (φ n)) →
            Tendsto (fun n => adjointEnergy δ fun x v => φ n x v - f x v) atTop (𝓝 0) →
            Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal ((Z (t, φ n) ω - Z' (t, f) ω) ^ 2) ∂μ)
              atTop (𝓝 0) := by sorry

theorem kineticField_exists {T G C_F : ℝ} (hT : 0 < T) (hG : 0 ≤ G) (hCF : 0 ≤ C_F) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ F g : ℝ → Vec3 → Vec3 → ℝ,
      IsTheorem41Background T G C_F κ F g →
      ∃ Z : ℝ × (Vec3 → Vec3 → ℝ) → (ℕ → ℝ) → ℝ,
        IsKineticField κ T F (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) Z := by sorry

theorem two_weight_energy_for_background {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ δ κ₀ C : ℝ, 0 < δ ∧ 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ F : ℝ → Vec3 → Vec3 → ℝ,
      IsClassicalBoltzmannSolution κ T F ∧
      (∀ x v : Vec3, F 0 x v =
        unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v)) ∧
      (∀ t : ℝ, 0 < t → t ≤ T → ∀ (f : Vec3 → Vec3 → ℝ) (R : ℝ → Vec3 → Vec3 → ℝ),
        Measurable (Function.uncurry f) → IsMeasurableOn t R →
        adjointEnergy δ f + adjointSourceCost κ t R < ⊤ →
          ∃ h, IsEnergySolution κ t δ F f R h ∧
            (∀ h', IsEnergySolution κ t δ F f R h' →
              ∀ s ∈ Set.Icc (0 : ℝ) t, Function.uncurry (h s) =ᵐ[phaseVol] Function.uncurry (h' s)) ∧
            (⨆ s ∈ Set.Icc (0 : ℝ) t, adjointEnergy δ (h s)) +
                ENNReal.ofReal (κ ^ 2)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) t, adjointDissipation δ (h s) ≤
              ENNReal.ofReal C * (adjointEnergy δ f + adjointSourceCost κ t R)) ∧
      ∃ Z Z' : ℝ × (Vec3 → Vec3 → ℝ) → (ℕ → ℝ) → ℝ,
        IsKineticField κ T F (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) Z ∧
        IsCenteredGaussianFamily (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
          (finiteEnergyTests T δ) (energyCov κ δ F) Z' ∧
        (∀ q, q.1 ∈ Set.Icc (0 : ℝ) T → IsKineticTest q.2 →
          Z' q =ᵐ[Measure.infinitePi fun _ : ℕ => gaussianReal 0 1] Z q) ∧
        ∀ q ∈ finiteEnergyTests T δ,
          ∫⁻ ω, ENNReal.ofReal (Z' q ω ^ 2) ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) ≤
            ENNReal.ofReal C * adjointEnergy δ q.2 := by sorry

end

/-! ### Theorem 6.1 -/

section
open scoped ENNReal
open ProbabilityTheory Set
open HardSphereFluctuations.Lemma62.Assembly

variable {T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}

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
    TendstoInDistribution X l X' μ μ' := by sorry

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
    TendstoInDistribution V l V' μ μ' := by sorry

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
          couplingError (μ.map X) (μ'.map X') ≤ ENNReal.ofReal (C * κ * Real.sqrt (Real.log (1 / κ))) := by sorry

theorem fluctuation_fields_exist (hT : 0 < T)
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℝ × FluidTest → Ω → ℝ) (X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10)),
      IsFluctuatingFluid hardSphereViscosity hardSphereDiffusivity T u θ μ Y ∧ IsFieldPath μ T Y X) ∧
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → (∃ F, IsFluidBackground κ T u θ F) ∧
      ∀ F, IsFluidBackground κ T u θ F →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ) (X : Ω → C(Icc (0 : ℝ) T, HermiteNeg10)),
          IsKineticField κ T F μ Z ∧ IsFieldPath μ T (hydroField Z) X := by sorry

end

/-! ### The definitions of the fluid field in Theorem 6.1 -/

section
open scoped ENNReal
open ProbabilityTheory Set
open HardSphereFluctuations.Lemma62.Assembly

variable {ν D T : ℝ} {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}

theorem backward_fluid_wellposed (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p) {t : ℝ}
    (ht : t ∈ Icc 0 T) (f : FluidTest) :
    IsBackwardFluid ν D u θ t (lerayField f.w) f.φ (backwardFluid ν D u θ t f) ∧
      ∀ z, IsBackwardFluid ν D u θ t (lerayField f.w) f.φ z → ∀ s ∈ Icc 0 t,
        z.w s = (backwardFluid ν D u θ t f).w s ∧ z.φ s = (backwardFluid ν D u θ t f).φ s := by sorry

theorem fluid_cov_integrable (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T) (hq' : q'.1 ∈ Icc 0 T) :
    Integrable (fun x : Vec3 => dot3 ((backwardFluid ν D u θ q.1 q.2).w 0 x) ((backwardFluid ν D u θ q'.1 q'.2).w 0 x) +
      1 / thermalHeatCapacity * ((backwardFluid ν D u θ q.1 q.2).φ 0 x * (backwardFluid ν D u θ q'.1 q'.2).φ 0 x)) ∧
    Integrable (fun y : ℝ × Vec3 =>
        fluxNoiseIntegrand ν D (backwardFluid ν D u θ q.1 q.2) (backwardFluid ν D u θ q'.1 q'.2) y.1 y.2)
      ((volume.restrict (Ioo (0 : ℝ) (min q.1 q'.1))).prod volume) := by sorry

theorem fluid_cov_simple (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T u θ p)
    {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T) (hq' : q'.1 ∈ Icc 0 T) :
    fluidCov ν D u θ q q' =
      fluidInitialCov (backwardFluid ν D u θ q.1 q.2) (backwardFluid ν D u θ q'.1 q'.2) +
        2 * ∫ s in Ioo (0 : ℝ) (min q.1 q'.1), ∫ x : Vec3,
          (ν * ∑ i : Fin 3, dot3 (gradScalar3D (fun y => (backwardFluid ν D u θ q.1 q.2).w s y i) x)
              (gradScalar3D (fun y => (backwardFluid ν D u θ q'.1 q'.2).w s y i) x) +
            D / thermalHeatCapacity * dot3 (gradScalar3D ((backwardFluid ν D u θ q.1 q.2).φ s) x)
              (gradScalar3D ((backwardFluid ν D u θ q'.1 q'.2).φ s) x)) := by sorry

theorem fluid_cov_rest (hν : 0 < ν) (hD : 0 < D) (hfluid : IsStrongFluidSolution ν D T (fun _ _ => 0) θ p)
    {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T) (hq' : q'.1 ∈ Icc 0 T) :
    fluidCov ν D (fun _ _ => 0) θ q q' = restFluidCov D ν θ q q' := by sorry

theorem hermite_space_norm :
    (∀ j k : Fin 3 → ℕ, ∫ x : Vec3, hermiteFn3 j x * hermiteFn3 k x = if j = k then 1 else 0) ∧
      ∀ y : HermiteNeg10, ‖y‖ ^ 2 =
        ∑' j : Fin 3 → ℕ, hermiteWeight10 j * ∑ c : Fin 4, hermiteCoord y (j, c) ^ 2 := by sorry

end

/-! ### From the particles to the fluid, and the gas at rest -/

section
open scoped ENNReal
open ProbabilityTheory Set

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
              (fun p x => x p.1 p.2) := by sorry

theorem hydroKineticTest_isInvariantTest (f : FluidTest) : IsInvariantTest (hydroKineticTest f) := by sorry

theorem rest_isStrongFluidSolution {ν D : ℝ} (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    IsStrongFluidSolution ν D T (fun _ _ => 0) (restTemperature D b L) (fun _ _ => 0) := by sorry

theorem rest_fluidCov {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {q q' : ℝ × FluidTest} (hq : q.1 ∈ Icc 0 T)
    (hq' : q'.1 ∈ Icc 0 T) :
    fluidCov ν D (fun _ _ => 0) (restTemperature D b L) q q' = restFluidCov D ν (restTemperature D b L) q q' := by sorry

theorem equilibrium_thermal_variance {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) {t : ℝ} (ht : 0 ≤ t)
    (φ : SchwartzMap Vec3 ℝ) :
    fluidCov ν D (fun _ _ => 0) (fun _ _ => 0) (t, FluidTest.ofTemp φ) (t, FluidTest.ofTemp φ) =
      2 / 5 * ∫ x : Vec3, φ x ^ 2 := by sorry

end

theorem flu_main_convergence (F : FluidSystem) : F.ConvergesInCH10ToNSF ∧ (∀ L : F.SchwartzTestList, F.JointSchwartzConvergence L) ∧ F.InitialAndFluxNoisesIndependent ∧
    F.limitInitVelIntensity = 1 ∧ F.limitInitTempIntensity = 2 / 5 ∧ (∀ i j k l : Fin 3, F.limitStressNoiseCov i j k l = 2 * F.ν * isotropicRank4 i j k l) ∧
    (∀ i j : Fin 3, F.limitHeatFluxNoiseCov i j = (4 * F.D / 5) * kroneckerDelta i j) := by sorry

theorem flu_main_coupling_rate (F : FluidSystem) : ∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ F.κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        (∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling F.T κ F.flPathLaw F.kinPathLaw F.fluidMaxInc F.kineticMaxInc Ω μ X_kin X_fl E_sup →
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ)) ∧
        (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling F.T κ F.flPathLaw F.kinPathLaw F.fluidMaxInc F.kineticMaxInc Ω μ X_kin X_fl E_sup ∧
          Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ) ≤ C_T * κ * Real.sqrt (Real.log (1 / κ))) := by sorry

theorem two_weight_energy_gronwall_closure (T b_coer C_coer C_p1 C_p2 C_p3 : ℝ)
    (hT : 0 < T) (hb : 0 < b_coer) (hCcoer : 0 ≤ C_coer) (hCp1 : 0 ≤ C_p1) (hCp2 : 0 ≤ C_p2) (hCp3 : 0 ≤ C_p3) :
    ∃ δ C_T κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < κ_e ∧ ∀ (κ t : ℝ) (e1 e2 d1 d2 sP sQ1 sQ2 : ℝ → ℝ), 0 < κ → κ ≤ κ_e → 0 < t → t ≤ T → (∀ τ ∈ Set.Icc 0 t,
          0 ≤ e1 τ ∧ 0 ≤ e2 τ ∧ 0 ≤ d1 τ ∧ 0 ≤ d2 τ ∧ 0 ≤ sP τ ∧ 0 ≤ sQ1 τ ∧ 0 ≤ sQ2 τ) →
        IntegrableOn d1 (Set.Icc 0 t) → IntegrableOn d2 (Set.Icc 0 t) → IntegrableOn sP (Set.Icc 0 t) →
        IntegrableOn (fun τ => sQ1 τ + sQ2 τ) (Set.Icc 0 t) → (∀ τ ∈ Set.Icc 0 t, ∃ de1 de2 : ℝ, HasDerivAt e1 de1 τ ∧
            HasDerivAt e2 de2 τ ∧ de1 + (2 * b_coer / κ ^ 2) * d1 τ ≤ (C_p1 / κ) * (d1 τ + Real.sqrt (d1 τ * e1 τ)) +
              e1 τ + sP τ + (b_coer / (2 * κ ^ 2)) * d1 τ + (2 * κ ^ 2 / b_coer) * sQ1 τ ∧ de2 + (1 / κ ^ 2) * d2 τ ≤
              (2 * C_coer / κ ^ 2) * d1 τ + (C_p2 / κ) * Real.sqrt (d2 τ * e1 τ) + (C_p3 / κ) * d2 τ +
              (1 / (4 * κ ^ 2)) * d2 τ + 4 * κ ^ 2 * sQ2 τ) → (∀ τ ∈ Set.Icc 0 t, e1 τ + δ * e2 τ ≤
            C_T * ((e1 0 + δ * e2 0) + (∫ s in Set.Icc 0 t, sP s) + κ ^ 2 * (∫ s in Set.Icc 0 t, (sQ1 s + sQ2 s)))) ∧
        (κ ^ 2)⁻¹ * (∫ s in Set.Icc 0 t, (d1 s + δ * d2 s)) ≤ C_T * ((e1 0 + δ * e2 0) + (∫ s in Set.Icc 0 t, sP s) + κ ^ 2 * (∫ s in Set.Icc 0 t, (sQ1 s + sQ2 s))) := by sorry

theorem adjoint_flux_and_limiting_bracket (r rStar r' rStar' a aStar a' aStar' dχ : ℝ)
    (hr : r' + rStar' = r + rStar) (ha : a' + aStar' = a + aStar) (ν D : ℝ) (G1 G2 : Fin 3 → Fin 3 → ℝ) (ψ1 ψ2 : Vec3)
    (hDiv1 : ∑ i : Fin 3, G1 i i = 0) (hDiv2 : ∑ i : Fin 3, G2 i i = 0) : ((r + rStar) * (a + aStar) * dχ - (r' + rStar') * (a' + aStar') * dχ = 0) ∧
    (r * aStar + rStar * a = (r + rStar) * (a + aStar) - (r * a + rStar * aStar)) ∧
    (2 * (ν * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, G1 i j * G2 k l * isotropicRank4 i j k l) +
      (D / thermalHeatCapacity) * (∑ i : Fin 3, ∑ j : Fin 3, ψ1 i * ψ2 j * kroneckerDelta i j)) = 2 * ν * (∑ i : Fin 3, ∑ j : Fin 3, (G1 i j * G2 i j + G1 i j * G2 j i)) +
      (2 * D / thermalHeatCapacity) * dot3 ψ1 ψ2) := by sorry

theorem collision_invariant_flux_integral_identity (μ_S : Measure Vec3) (hAnti : MeasurePreserving (smul3 (-1)) μ_S μ_S) (hUnit : ∀ᵐ ω ∂μ_S, normSq3 ω = 1)
    (α_r d_r α_a d_a : ℝ) (b_r b_a : Vec3) (χ : Vec3 → ℝ) (hInt_rv_av : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 * collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.1 *
        pairDiff χ q.1.1 q.1.2 q.2) (volume.prod μ_S)) (hInt_rv_astar : Integrable (fun q : (Vec3 × Vec3) × Vec3 =>
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 * collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.2 *
        pairDiff χ q.1.1 q.1.2 q.2) (volume.prod μ_S)) : (∫ q : (Vec3 × Vec3) × Vec3, collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 *
        collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.2 * pairDiff χ q.1.1 q.1.2 q.2 ∂(volume.prod μ_S)) = (∫ q : (Vec3 × Vec3) × Vec3,
      collisionKernelB q.1.1 q.1.2 q.2 * unitMaxwellian q.1.1 * unitMaxwellian q.1.2 * collisionInvariant α_r b_r d_r q.1.1 * collisionInvariant α_a b_a d_a q.1.1 *
        (-(pairDiff χ q.1.1 q.1.2 q.2)) ∂(volume.prod μ_S)) := by sorry

theorem invariant_flux_convection_identity (b u ψ : Vec3) (d θ : ℝ) (G : Fin 3 → Fin 3 → ℝ)
    (hDivFree : ∑ i : Fin 3, G i i = 0) : gaussianExpect3D (fun v => (dot3 v b + energyMode v * d) *
      (dot3 v u + energyMode v * θ) * ((∑ i : Fin 3, ∑ j : Fin 3, tracelessStress v i j * G i j) + (∑ k : Fin 3, heatFluxMode v k * ψ k) / thermalHeatCapacity)) =
      (∑ i : Fin 3, ∑ j : Fin 3, (b i * u j + u i * b j) * G i j) + dot3 (add3 (smul3 θ b) (smul3 d u)) ψ := by sorry

theorem sqrt_density_comparison_and_increment_matching (F M a C K κ ℓ T : ℝ) (hF : 0 ≤ F) (hM : 0 < M) (hC : 0 ≤ C) (hK : 0 ≤ K) (hκ : 0 < κ) (hT : 0 ≤ T)
    (hDiff : |Real.sqrt F - Real.sqrt M| * (Real.sqrt F + Real.sqrt M) ≤ κ * M * |a| + C * κ ^ 2 * Real.sqrt M) (hPoly : |a| * M ^ (1 / 4 : ℝ) ≤ K) :
    |Real.sqrt F - Real.sqrt M| ≤ (2 * K + Real.sqrt (2 * C)) * κ * M ^ (1 / 4 : ℝ) ∧ (∀ F₂ M₂ C_M : ℝ, 0 ≤ F₂ → 0 < M₂ → 0 ≤ C_M →
      |Real.sqrt F₂ - Real.sqrt M₂| ≤ (2 * K + Real.sqrt (2 * C)) * κ * M₂ ^ (1 / 4 : ℝ) → Real.sqrt F ≤ C_M * M ^ (1 / 4 : ℝ) → Real.sqrt M₂ ≤ C_M * M₂ ^ (1 / 4 : ℝ) →
      |Real.sqrt (F * F₂) - Real.sqrt (M * M₂)| ≤ 2 * C_M * (2 * K + Real.sqrt (2 * C)) * κ * (M * M₂) ^ (1 / 4 : ℝ)) ∧ (0 ≤ ℓ → ℓ ≤ κ ^ 2 → ℓ / κ ≤ Real.sqrt ℓ) ∧
    (κ ^ 2 ≤ ℓ → ℓ ≤ T → ℓ + Real.sqrt ℓ + κ ≤ (2 + Real.sqrt T) * Real.sqrt ℓ) := by sorry

theorem hermite_series_summable : Summable (fun j : Fin 3 → ℕ => hermiteWeight10 j * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ))) := by sorry

theorem dyadic_chaining_upper_rate : ∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ κ : ℝ, 0 < κ → κ ≤ (2 : ℝ)⁻¹ →
        let n : ℕ := Nat.ceil (2 * Real.log (1 / κ) / Real.log 2)
        κ * Real.sqrt ((n : ℝ) + 1) + (∑' k : ℕ, (2 : ℝ) ^ (-(((n + 1 + k : ℕ) : ℝ) / 2)) * Real.sqrt (((n + 1 + k : ℕ) : ℝ) + 1)) ≤
          C_dyad * κ * Real.sqrt (Real.log (1 / κ)) := by sorry

theorem coupling_lower_bound_core (T κ₁ σ_bm C_rem C_kin c_tail : ℝ) (hT : 0 < T) (hκ₁ : 0 < κ₁) (hσ : 0 < σ_bm) (hCrem : 0 ≤ C_rem) (hCkin : 0 ≤ C_kin) (hctail : 0 < c_tail)
    (ED_fl : ℝ → ℝ) (ED_kin : ℝ → ℝ → ℝ) (bmUnitMax : ℕ → ℝ) (remMaxInc : ℝ → ℝ) (hMarkov : ∀ m : ℕ, 2 ≤ m → ∀ t : ℝ, 1 ≤ t →
      let p : ℝ := min 1 (c_tail * t⁻¹ * Real.exp (-(t ^ 2) / 2))
      (1 - (1 - p) ^ m) * t ≤ bmUnitMax m) (hDecomp : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
      let m₀ : ℕ := Nat.floor (T / ℓ)
      ED_fl ℓ ≥ σ_bm * Real.sqrt ℓ * bmUnitMax m₀ - remMaxInc ℓ ∧ remMaxInc ℓ ≤ C_rem * ℓ * Real.sqrt (Real.log (m₀ : ℝ)) ∧
      ED_kin κ ℓ ≤ C_kin * (ℓ / κ) * Real.sqrt (Real.log (m₀ : ℝ))) : (∃ m_min : ℕ, 2 ≤ m_min ∧ ∀ m : ℕ, m_min ≤ m → (1 / 2 : ℝ) * Real.sqrt (Real.log (m : ℝ)) ≤ bmUnitMax m) ∧
    (∃ c_T κ_star : ℝ, 0 < c_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ_star → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
          (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ), IsIncrementCoupling T κ ED_fl ED_kin Ω μ X_kin X_fl E_sup →
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (∫ ω, (E_sup ω) ^ 2 ∂μ)) := by sorry

theorem flu_main_coupling_rate_exact_sup (F : FluidSystem) : ∃ c_T κ_star : ℝ, 0 < c_T ∧ 0 < κ_star ∧ κ_star ≤ F.κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X_kin X_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling F.T κ F.flPathLaw F.kinPathLaw F.fluidMaxInc F.kineticMaxInc Ω μ X_kin X_fl E_sup →
          let supCost : Ω → ℝ := fun ω =>
            sSup ((fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) '' Set.Icc 0 F.T)
          Measurable supCost ∧ Integrable (fun ω => (supCost ω) ^ 2) μ ∧
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂μ) := by sorry

theorem flu_main_coupling_rate_from_actual_gaussian_modes {T C_chain : ℝ} (hT : 0 < T) (hCc : 0 < C_chain) : ∃ C_T : ℝ, 0 < C_T ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {κ : ℝ}, 0 < κ → κ ≤ (2 : ℝ)⁻¹ → ∀ (X_kin X_fl : Ω → HermitePath4),
          Measurable X_kin → Measurable X_fl → (∀ ω : Ω, ContinuousOnH10 T (X_kin ω)) → (∀ ω : Ω, ContinuousOnH10 T (X_fl ω)) → (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc 0 T,
            let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
            ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5 * κ) ^ 2 ∧ ProbabilityTheory.HasLaw (fun ω => X_kin ω t j c - X_fl ω t j c) (ProbabilityTheory.gaussianReal 0 v) μ) →
          (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
            let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
            ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5) ^ 2 * |t - s| ∧ ProbabilityTheory.HasLaw (fun ω => (X_kin ω t j c - X_fl ω t j c) - (X_kin ω s j c - X_fl ω s j c))
                (ProbabilityTheory.gaussianReal 0 v) μ) →
          let supCost : Ω → ℝ := fun ω =>
            sSup ((fun t => hermiteDistNeg10 (X_kin ω t) (X_fl ω t)) '' Set.Icc 0 T)
          Integrable (fun ω => (supCost ω) ^ 2) μ ∧ Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂μ) ≤
            C_T * κ * Real.sqrt (Real.log (1 / κ)) := by sorry

theorem short_time_inc_decomp_from_gaussian_increments {Ω_fl Ω_kin : Type} [MeasurableSpace Ω_fl] [MeasurableSpace Ω_kin]
    (μ_fl : Measure Ω_fl) [IsProbabilityMeasure μ_fl] (μ_kin : Measure Ω_kin) [IsProbabilityMeasure μ_kin]
    {T κ ℓ σ_bm C_r C_k : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hℓ : 0 < ℓ) (h4ℓ : 4 * ℓ ≤ T) (hσ : 0 < σ_bm) (hCr : 0 < C_r) (hCk : 0 < C_k) (X_fl : Ω_fl → ℝ → ℝ) (X_kin : Ω_kin → ℝ → ℝ)
    (B R : Fin (Nat.floor (T / ℓ)) → Ω_fl → ℝ) (hDecomp : ∀ ω : Ω_fl, ∀ k : Fin (Nat.floor (T / ℓ)), X_fl ω (((k : ℕ) : ℝ) * ℓ + ℓ) - X_fl ω (((k : ℕ) : ℝ) * ℓ) = B k ω + R k ω)
    (hB_indep : ProbabilityTheory.iIndepFun B μ_fl) (hB_law : ∀ k : Fin (Nat.floor (T / ℓ)),
      ProbabilityTheory.HasLaw (B k) (ProbabilityTheory.gaussianReal 0 ⟨σ_bm ^ 2 * ℓ, by positivity⟩) μ_fl)
    (hR_law : ∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_r * ℓ) ^ 2 ∧ ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) μ_fl)
    (hK_law : ∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_k * (ℓ / κ)) ^ 2 ∧
      ProbabilityTheory.HasLaw (fun ω => X_kin ω ((((k : ℕ) : ℝ) + 1) * ℓ) - X_kin ω (((k : ℕ) : ℝ) * ℓ)) (ProbabilityTheory.gaussianReal 0 v) μ_kin) :
    let m₀ : ℕ := Nat.floor (T / ℓ)
    let hne : (Finset.univ : Finset (Fin m₀)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.floor_pos.mpr (by rw [one_le_div hℓ]; linarith)))
    let remMax : ℝ := ∫ ω, (Finset.univ : Finset (Fin m₀)).sup' hne (fun k => |R k ω|) ∂μ_fl
    (∫ ω, maxAbsInc T ℓ (X_fl ω) ∂μ_fl) ≥ σ_bm * Real.sqrt ℓ * stdNormalMaxExpect m₀ - remMax ∧ remMax ≤ (2 * C_r) * ℓ * Real.sqrt (Real.log (m₀ : ℝ)) ∧
    (∫ ω, maxAbsInc T ℓ (X_kin ω) ∂μ_kin) ≤ (2 * C_k) * (ℓ / κ) * Real.sqrt (Real.log (m₀ : ℝ)) := by sorry

theorem flu_main_coupling_rate_from_literal_gaussian_paths {T κ₁ C_chain σ_bm C_r C_k : ℝ}
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hCc : 0 < C_chain) (hσ : 0 < σ_bm) (hCr : 0 < C_r) (hCk : 0 < C_k) (flPathLaw : Measure HermitePath4) (kinPathLaw : ℝ → Measure HermitePath4)
    (Ω₀ : ℝ → Type) (mΩ₀ : ∀ κ : ℝ, MeasurableSpace (Ω₀ κ)) (μ₀ : ∀ κ : ℝ, @Measure (Ω₀ κ) (mΩ₀ κ)) (hProb₀ : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @IsProbabilityMeasure (Ω₀ κ) (mΩ₀ κ) (μ₀ κ))
    (X_kin X_fl : ∀ κ : ℝ, Ω₀ κ → HermitePath4) (hKinMeas : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @Measurable (Ω₀ κ) HermitePath4 (mΩ₀ κ) _ (X_kin κ))
    (hFlMeas : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → @Measurable (Ω₀ κ) HermitePath4 (mΩ₀ κ) _ (X_fl κ)) (hKinLaw : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → Measure.map (X_kin κ) (μ₀ κ) = kinPathLaw κ)
    (hFlLaw : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → Measure.map (X_fl κ) (μ₀ κ) = flPathLaw) (hKinCont : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ ω : Ω₀ κ, ContinuousOnH10 T (X_kin κ ω))
    (hFlCont : ∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → ∀ ω : Ω₀ κ, ContinuousOnH10 T (X_fl κ ω))
    (hDiffMargin : ∀ κ : ℝ, 0 < κ → κ ≤ min κ₁ (2 : ℝ)⁻¹ → ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc 0 T,
        let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5 * κ) ^ 2 ∧ ProbabilityTheory.HasLaw (fun ω => X_kin κ ω t j c - X_fl κ ω t j c) (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ))
    (hDiffInc : ∀ κ : ℝ, 0 < κ → κ ≤ min κ₁ (2 : ℝ)⁻¹ → ∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
        let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
        ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5) ^ 2 * |t - s| ∧ ProbabilityTheory.HasLaw (fun ω => (X_kin κ ω t j c - X_fl κ ω t j c) - (X_kin κ ω s j c - X_fl κ ω s j c))
            (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ)) (hShortTimeBlocks : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → (hℓ : 0 < ℓ) → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
      let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
      ∃ (B R : Fin (Nat.floor (T / ℓ)) → Ω₀ κ → ℝ), (∀ ω : Ω₀ κ, ∀ k : Fin (Nat.floor (T / ℓ)),
          X_fl κ ω (((k : ℕ) : ℝ) * ℓ + ℓ) 0 tempCoord - X_fl κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord = B k ω + R k ω) ∧ ProbabilityTheory.iIndepFun B (μ₀ κ) ∧
        (∀ k : Fin (Nat.floor (T / ℓ)), ProbabilityTheory.HasLaw (B k) (ProbabilityTheory.gaussianReal 0 ⟨σ_bm ^ 2 * ℓ, mul_nonneg (sq_nonneg _) hℓ.le⟩) (μ₀ κ)) ∧
        (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_r * ℓ) ^ 2 ∧ ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ)) ∧
        (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (C_k * (ℓ / κ)) ^ 2 ∧ ProbabilityTheory.HasLaw (fun ω => X_kin κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) 0 tempCoord -
              X_kin κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord) (ProbabilityTheory.gaussianReal 0 v) (μ₀ κ))) :
    let fluidMax : ℝ → ℝ := fun ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂flPathLaw
    let kinMax : ℝ → ℝ → ℝ := fun κ ℓ => ∫ p, maxAbsInc T ℓ (fun t => p t 0 tempCoord) ∂(kinPathLaw κ)
    ∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        let _ : MeasurableSpace (Ω₀ κ) := mΩ₀ κ
        let supCost₀ : Ω₀ κ → ℝ := fun ω => sSup ((fun t => hermiteDistNeg10 (X_kin κ ω t) (X_fl κ ω t)) '' Set.Icc 0 T)
        (Integrable (fun ω => (supCost₀ ω) ^ 2) (μ₀ κ) ∧ Real.sqrt (∫ ω, (supCost₀ ω) ^ 2 ∂(μ₀ κ)) ≤ C_T * κ * Real.sqrt (Real.log (1 / κ))) ∧
        (∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Y_kin Y_fl : Ω → HermitePath4) (E_sup : Ω → ℝ),
          IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax Ω μ Y_kin Y_fl E_sup →
          let supCost : Ω → ℝ := fun ω => sSup ((fun t => hermiteDistNeg10 (Y_kin ω t) (Y_fl ω t)) '' Set.Icc 0 T)
          c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂μ)) := by sorry

theorem adjoint_corrector_strong_error {T δ C_E κ_e C_term C_PR C_QR C_corr : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hCE : 0 < C_E) (hκe : 0 < κ_e)
    (hCterm : 0 ≤ C_term) (hCPR : 0 ≤ C_PR) (hCQR : 0 ≤ C_QR) (hCcorr : 0 ≤ C_corr) : ∃ C_strong : ℝ, 0 < C_strong ∧ ∀ {κ t N₅ : ℝ}, 0 < κ → κ ≤ κ_e → 0 ≤ t → t ≤ T → 0 ≤ N₅ →
      ∀ (eHM1_err eQHvarpi_err dVM1_err dVvarpi_err : ℝ → ℝ) (normX_diff_h0 normX_corr qDiffChiSq : ℝ → ℝ)
        (termXSq intPR intQR : ℝ), 0 ≤ termXSq → termXSq ≤ (C_term * κ * N₅) ^ 2 → 0 ≤ intPR → intPR ≤ (C_PR * κ * N₅) ^ 2 → 0 ≤ intQR → intQR ≤ (C_QR * N₅) ^ 2 →
        (∀ s ∈ Set.Icc 0 t, 0 ≤ eHM1_err s ∧ 0 ≤ eQHvarpi_err s ∧ 0 ≤ dVM1_err s ∧ 0 ≤ dVvarpi_err s ∧ 0 ≤ normX_diff_h0 s ∧ 0 ≤ normX_corr s) →
        IntegrableOn dVM1_err (Set.Icc 0 t) → IntegrableOn dVvarpi_err (Set.Icc 0 t) → (∀ s ∈ Set.Icc 0 t,
          normX_diff_h0 s ≤ Real.sqrt (eHM1_err s + δ * eQHvarpi_err s) + normX_corr s ∧
          normX_corr s ≤ C_corr * κ * N₅) → (∀ s ∈ Set.Icc 0 t, qDiffChiSq s = (κ ^ 2)⁻¹ * dVvarpi_err s) →
        (∀ s ∈ Set.Icc 0 t, eHM1_err s + δ * eQHvarpi_err s ≤ C_E * (termXSq + intPR + κ ^ 2 * intQR)) →
        ((κ ^ 2)⁻¹ * ∫ s in Set.Icc 0 t, (dVM1_err s + δ * dVvarpi_err s) ≤ C_E * (termXSq + intPR + κ ^ 2 * intQR)) → (∀ s ∈ Set.Icc 0 t, normX_diff_h0 s ≤ C_strong * κ * N₅) ∧
        Real.sqrt (∫ s in Set.Icc 0 t, qDiffChiSq s) ≤ C_strong * κ * N₅ ∧ (∀ s ∈ Set.Icc 0 t,
          normX_diff_h0 s + Real.sqrt (∫ s' in Set.Icc 0 t, qDiffChiSq s') ≤ 2 * C_strong * κ * N₅) ∧ (t = 0 → (∫ s in Set.Icc 0 t, qDiffChiSq s) = 0) := by sorry

theorem stdNormalMaxExpect_sqrt_log_lower_bound : ∃ m_min : ℕ, 2 ≤ m_min ∧ ∀ m : ℕ, m_min ≤ m → (1 / 2 : ℝ) * Real.sqrt (Real.log (m : ℝ)) ≤ stdNormalMaxExpect m := by sorry

theorem gaussian_process_dyadic_chaining_L2 : ∃ C_ch : ℝ, 0 < C_ch ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (T A κ : ℝ), 0 < T → 0 < A → 0 < κ → κ ≤ (2 : ℝ)⁻¹ → ∀ (Y : ℝ → Ω → ℝ), (∀ ω, ContinuousOn (fun t => Y t ω) (Set.Icc 0 T)) →
        (∀ t ∈ Set.Icc 0 T, ∃ v : NNReal, (v : ℝ) ≤ (A * κ) ^ 2 ∧ ProbabilityTheory.HasLaw (Y t) (ProbabilityTheory.gaussianReal 0 v) μ) →
        (∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∃ v : NNReal, (v : ℝ) ≤ A ^ 2 * |t - s| ∧ ProbabilityTheory.HasLaw (fun ω => Y t ω - Y s ω) (ProbabilityTheory.gaussianReal 0 v) μ) →
        let S : Ω → ℝ := fun ω => sSup ((fun t => |Y t ω|) '' Set.Icc 0 T)
        Integrable (fun ω => (S ω) ^ 2) μ ∧ Real.sqrt (∫ ω, (S ω) ^ 2 ∂μ) ≤ C_ch * A * (1 + Real.sqrt T) * κ * Real.sqrt (Real.log (1 / κ)) := by sorry

theorem continuousOnH10_sub_and_dist {T : ℝ} {X Y : HermitePath4} (hX : ContinuousOnH10 T X) (hY : ContinuousOnH10 T Y) : ContinuousOnH10 T (fun t j c => X t j c - Y t j c) ∧
    ContinuousOn (fun t => hermiteDistNeg10 (X t) (Y t)) (Set.Icc 0 T) := by sorry

theorem finite_gaussian_max_upper_bound {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι) (hs : s.Nonempty) (σ : ℝ) (hσ : 0 < σ)
    (v : ι → NNReal) (hv : ∀ i ∈ s, (v i : ℝ) ≤ σ ^ 2) (Z : ι → Ω → ℝ) (hLaw : ∀ i ∈ s, ProbabilityTheory.HasLaw (Z i) (ProbabilityTheory.gaussianReal 0 (v i)) μ) :
    let M : Ω → ℝ := fun ω => s.sup' hs (fun i => |Z i ω|)
    Integrable M μ ∧ (∫ ω, M ω ∂μ) ≤ σ * Real.sqrt (2 * Real.log (2 * (s.card : ℝ))) ∧ (∀ r : ℝ, 0 ≤ r →
      μ.real {ω | r ≤ M ω} ≤ 2 * (s.card : ℝ) * Real.exp (-(r ^ 2) / (2 * σ ^ 2))) ∧ Integrable (fun ω => (M ω) ^ 2) μ ∧
    (∫ ω, (M ω) ^ 2 ∂μ) ≤ 2 * σ ^ 2 * (Real.log (2 * (s.card : ℝ)) + 1) := by sorry

theorem brownian_motion_levy_ciesielski_exists :
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
  ∃ B : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ), (∀ ω, B ω ⟨0, le_rfl, zero_le_one⟩ = 0) ∧ (∀ t : Set.Icc (0 : ℝ) 1, Measurable (fun ω => B ω t)) ∧ (∀ s t : Set.Icc (0 : ℝ) 1,
  ProbabilityTheory.HasLaw (fun ω => B ω t - B ω s) (ProbabilityTheory.gaussianReal 0 ⟨|(t : ℝ) - (s : ℝ)|, abs_nonneg _⟩) μ) ∧ (∀ (m : ℕ) (a b : Fin m → Set.Icc (0 : ℝ) 1),
  (∀ i : Fin m, (a i : ℝ) ≤ (b i : ℝ)) → (∀ i j : Fin m, i < j → (b i : ℝ) ≤ (a j : ℝ)) → ProbabilityTheory.iIndepFun (fun (i : Fin m) (ω : ℕ → ℝ) => B ω (b i) - B ω (a i)) μ) := by sorry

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
  (∀ ω, ∀ t ≤ (0 : ℝ), X_fl ω t 0 tempCoord = 0) ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ProbabilityTheory.HasLaw (fun ω => X_fl ω t 0 tempCoord - X_fl ω s 0 tempCoord)
  (ProbabilityTheory.gaussianReal 0 ⟨|t - s|, abs_nonneg _⟩) μ) ∧ (∀ (m : ℕ) (a b : Fin m → ℝ), (∀ i : Fin m, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) → (∀ i j : Fin m, i < j → b i ≤ a j) →
  ProbabilityTheory.iIndepFun (fun (i : Fin m) (ω : ℕ → ℝ) =>
  X_fl ω (b i) 0 tempCoord - X_fl ω (a i) 0 tempCoord) μ) ∧ (∀ κ : ℝ, 0 < κ → κ ≤ κ₁ → (∀ ω t, X_kin κ ω t 0 tempCoord = (1 / κ ^ 2) * ∫ r in (t - κ ^ 2)..t, X_fl ω r 0 tempCoord) ∧
  Measurable (X_kin κ) ∧ Measurable X_fl ∧ (∀ ω, ContinuousOnH10 T (X_kin κ ω)) ∧ (∀ ω, ContinuousOnH10 T (X_fl ω)) ∧ (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ t ∈ Set.Icc 0 T,
  let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
  ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5 * κ) ^ 2 ∧ ProbabilityTheory.HasLaw (fun ω => X_kin κ ω t j c - X_fl ω t j c) (ProbabilityTheory.gaussianReal 0 v) μ) ∧
  (∀ (j : Fin 3 → ℕ) (c : Fin 4), ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
  let N5 : ℝ := (1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ ((5 : ℝ) / 2)
  ∃ v : NNReal, (v : ℝ) ≤ (C_chain * N5) ^ 2 * |t - s| ∧ ProbabilityTheory.HasLaw (fun ω => (X_kin κ ω t j c - X_fl ω t j c) - (X_kin κ ω s j c - X_fl ω s j c))
  (ProbabilityTheory.gaussianReal 0 v) μ) ∧ (∀ (ℓ : ℝ) (hℓ : 0 < ℓ), ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T → ∃ (B R : Fin (Nat.floor (T / ℓ)) → (ℕ → ℝ) → ℝ),
  (∀ ω : ℕ → ℝ, ∀ k : Fin (Nat.floor (T / ℓ)), X_fl ω (((k : ℕ) : ℝ) * ℓ + ℓ) 0 tempCoord - X_fl ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord = B k ω + R k ω) ∧ ProbabilityTheory.iIndepFun B μ ∧
  (∀ k : Fin (Nat.floor (T / ℓ)), ProbabilityTheory.HasLaw (B k) (ProbabilityTheory.gaussianReal 0 ⟨ℓ, hℓ.le⟩) μ) ∧ (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ ℓ ^ 2 ∧
  ProbabilityTheory.HasLaw (R k) (ProbabilityTheory.gaussianReal 0 v) μ) ∧ (∀ k : Fin (Nat.floor (T / ℓ)), ∃ v : NNReal, (v : ℝ) ≤ (ℓ / κ) ^ 2 ∧ ProbabilityTheory.HasLaw
  (fun ω => X_kin κ ω ((((k : ℕ) : ℝ) + 1) * ℓ) 0 tempCoord - X_kin κ ω (((k : ℕ) : ℝ) * ℓ) 0 tempCoord) (ProbabilityTheory.gaussianReal 0 v) μ))) ∧
  (∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
  let supCost₀ : (ℕ → ℝ) → ℝ := fun ω =>
    sSup ((fun t => hermiteDistNeg10 (X_kin κ ω t) (X_fl ω t)) '' Set.Icc 0 T)
  IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax (ℕ → ℝ) μ (X_kin κ) X_fl supCost₀ ∧
  (Integrable (fun ω => (supCost₀ ω) ^ 2) μ ∧ Real.sqrt (∫ ω, (supCost₀ ω) ^ 2 ∂μ) ≤ C_T * κ * Real.sqrt (Real.log (1 / κ))) ∧ (∀ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω)
  (Y_kin Y_fl : Ω → HermitePath4) (E_sup : Ω → ℝ), IsPathCoupling T κ flPathLaw kinPathLaw fluidMax kinMax Ω ν Y_kin Y_fl E_sup →
  let supCost : Ω → ℝ := fun ω =>
    sSup ((fun t => hermiteDistNeg10 (Y_kin ω t) (Y_fl ω t)) '' Set.Icc 0 T)
  c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂ν))) := by sorry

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
              Real.sqrt (∫ ω, (supCost ω) ^ 2 ∂ν))) := by sorry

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
          (((4 * D / 5) * normSq3 k * ‖ζ‖ ^ 2 : ℝ) : ℂ)) := by sorry

/-! ### Theorem 7.1 and Corollary 7.2 for the Gaussian solution at rest -/

section
open scoped NNReal
open ProbabilityTheory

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
    TendstoInDistribution X l X' μ μ' := by sorry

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
    TendstoInDistribution X l X' μ μ' := by sorry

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
    TendstoInDistribution X l X' μ μ' := by sorry

theorem bulk_stationary_densities {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3) :
    (∀ k : Vec3, k ≠ 0 →
      Integrable (fun ω : ℝ => dynamicExcessSpectrum D ν k g ω) ∧
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, dynamicExcessSpectrum D ν k g ω = stationaryExcessSpectrum D ν k g) ∧
    (∀ f₁ f₂ : FluidTest, f₁.MeanZero → f₂.MeanZero →
      Integrable (fun k : Vec3 => testPairHat f₁.φ f₂.φ k * stationaryExcessSpectrum D ν k g) ∧
      stationaryExcessCov D ν g f₁.φ f₂.φ 0 =
        (2 * Real.pi) ^ (-(3 : ℝ)) *
          ∫ k : Vec3, testPairHat f₁.φ f₂.φ k * stationaryExcessSpectrum D ν k g) := by sorry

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
          ((∀ j, (f j).MeanZero) → ∃ X, IsPathVersion μ T (fun j t => Yst (t, f j)) X) := by sorry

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
      Tendsto (fun t : ℝ => μ.real {ω | |Y (t, FluidTest.ofTemp φ) ω| ≤ M}) atTop (𝓝 0)) := by sorry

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
          C(Set.Icc (0 : ℝ) T, Fin m → ℝ))) μ μ' := by sorry

theorem bulk_response_integrable {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) (g : Vec3)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ} (hU : IsStationaryVelocity ν μ U) (t : ℝ) :
    IntegrableOn (fun r : ℝ => U (t - r) (fun x a => heatKernel3D (D * r) x * g a))
      (Set.Ioo (0 : ℝ) t) := by sorry

theorem rest_fluid_velocity_cov {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (w₁ w₂ : Fin 3 → SchwartzMap Vec3 ℝ) :
    restFluidCov D ν (restTemperature D b R) (t, ⟨w₁, 0⟩) (s, ⟨w₂, 0⟩) =
      solenoidalVelCrossCov ν (fun x a => w₁ a x) (fun x a => w₂ a x) t s := by sorry

theorem rest_fluid_cov_integrable {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {b : Vec3 → ℝ}
    (hb : IsSmoothScalar3D b) (hbc : HasCompactSupport b) {R : ℝ} (hR : 0 < R) {p q : ℝ × FluidTest}
    (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) :
    Integrable (restInitialIntegrand D ν (restTemperature D b R) p q) ∧
    (∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) (min p.1 q.1))),
      Integrable (restNoiseIntegrand D ν (restTemperature D b R) p q s)) ∧
    IntegrableOn (restNoiseDensity D ν (restTemperature D b R) p q)
      (Set.Ioo (0 : ℝ) (min p.1 q.1)) := by sorry

theorem bulk_response_exists {D ν : ℝ} (hD : 0 < D) (hν : 0 < ν) {g : Vec3} (hg : g ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (U : ℝ → (Vec3 → Vec3) → Lp ℝ 2 μ), IsStationaryVelocity ν μ U ∧
      ∀ (T : ℝ), 0 < T → ∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T, ℝ))]
        [BorelSpace (C(Set.Icc (0 : ℝ) T, ℝ))], ∃ V, IsHeatResponse D g μ U T V := by sorry

theorem hard_sphere_bulk_fields_exist {b : Vec3 → ℝ} (hb : IsSmoothScalar3D b)
    (hbc : HasCompactSupport b) (g : Vec3) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Y : ℝ → ℝ × FluidTest → Ω → ℝ) (Ytr Yst : ℝ × FluidTest → Ω → ℝ),
      (∀ R, 0 < R → IsRestFluidSolution hardSphereDiffusivity hardSphereViscosity
        (restTemperature hardSphereDiffusivity b R) μ (Y R)) ∧
      IsCenteredGaussianFamily μ {p | 0 ≤ p.1}
        (transientCov hardSphereDiffusivity hardSphereViscosity g) Ytr ∧
      IsCenteredGaussianFamily μ {p | p.2.MeanZero}
        (stationaryCov hardSphereDiffusivity hardSphereViscosity g) Yst := by sorry

theorem hard_sphere_variance_growth {g : Vec3} (hg : g ≠ 0)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℝ × FluidTest → Ω → ℝ)
    (hY : IsCenteredGaussianFamily μ {p | 0 ≤ p.1}
      (transientCov hardSphereDiffusivity hardSphereViscosity g) Y)
    (φ : SchwartzMap Vec3 ℝ) :
    0 < bulkVarianceConstant hardSphereDiffusivity hardSphereViscosity g ∧
    Tendsto (fun t : ℝ => (∫ ω, Y (t, FluidTest.ofTemp φ) ω ^ 2 ∂μ) / Real.sqrt t) atTop
      (𝓝 (bulkVarianceConstant hardSphereDiffusivity hardSphereViscosity g *
        (∫ x : Vec3, φ x) ^ 2)) := by sorry

end

section
open scoped ContDiff
theorem smooth_compact_temperature_potential_exists (g : Vec3) : ∃ b : Vec3 → ℝ, ContDiff ℝ ∞ b ∧
      ContDiff ℝ ∞ (gradScalar3D b) ∧ HasCompactSupport b ∧ HasCompactSupport (gradScalar3D b) ∧ gradScalar3D b 0 = g := by sorry
end

theorem heat_kernel_scaling_L2_approx {a : ℝ} (ha : 0 < a) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    (∀ A : ℝ, 0 < A → Integrable (fun x : Vec3 => (heatConv3D a (phiRescaled3D A φ) x) ^ 2) volume ∧ Real.sqrt (∫ x : Vec3, (heatConv3D a (phiRescaled3D A φ) x) ^ 2) ≤
        (8 * Real.pi * a) ^ (-((3 : ℝ) / 4)) * ∫ z : Vec3, |φ z|) ∧ (∀ A : ℝ, 0 < A → Integrable (fun x : Vec3 =>
        (heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) ^ 2) volume) ∧
    Tendsto (fun A : ℝ => ∫ x : Vec3, (heatConv3D a (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D a x) ^ 2) atTop (nhds 0) := by sorry

theorem heat_kernel_time_integrated_L2_approx {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    IntegrableOn (fun r : ℝ => (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) (Set.Ioo (0 : ℝ) t) ∧ (∫ r in Set.Ioo (0 : ℝ) t, (8 * Real.pi * (D * r)) ^ (-((3 : ℝ) / 4))) =
      (8 * Real.pi * D) ^ (-((3 : ℝ) / 4)) * (4 * t ^ ((1 : ℝ) / 4)) ∧ Tendsto (fun A : ℝ => ∫ r in Set.Ioo (0 : ℝ) t,
          Real.sqrt (∫ x : Vec3, (heatConv3D (D * r) (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2)) atTop (nhds 0) := by sorry

theorem heat_kernel_time_increment_L2_bound : (∀ a b : ℝ, 0 < a → 0 < b → (∫ x : Vec3, heatKernel3D a x * heatKernel3D b x) = (4 * Real.pi * (a + b)) ^ (-((3 : ℝ) / 2))) ∧
    (∀ a d : ℝ, 0 < a → 0 ≤ d → (∫ x : Vec3, (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2) =
        (4 * Real.pi * (2 * a)) ^ (-((3 : ℝ) / 2)) + (4 * Real.pi * (2 * a + 2 * d)) ^ (-((3 : ℝ) / 2)) - 2 * (4 * Real.pi * (2 * a + d)) ^ (-((3 : ℝ) / 2)) ∧
      (∫ x : Vec3, (heatKernel3D (a + d) x - heatKernel3D a x) ^ 2) ≤ (15 / 4 : ℝ) * (4 * Real.pi) ^ (-((3 : ℝ) / 2)) * d ^ 2 * (2 * a) ^ (-((7 : ℝ) / 2))) ∧
    (∀ D : ℝ, 0 < D → ∃ C_inc : ℝ, 0 < C_inc ∧ ∀ h : ℝ, 0 < h → (∫ r in Set.Ioo (0 : ℝ) h, Real.sqrt (∫ x : Vec3, (heatKernel3D (D * r) x) ^ 2)) +
      (∫ r in Set.Ioi h, Real.sqrt (∫ x : Vec3, (heatKernel3D (D * (r + h)) x - heatKernel3D (D * r) x) ^ 2)) ≤ C_inc * h ^ ((1 : ℝ) / 4) ∧
      ∀ (φ : Vec3 → ℝ), Integrable φ volume → ∀ A : ℝ, 0 < A → (∫ r in Set.Ioo (0 : ℝ) h, Real.sqrt (∫ x : Vec3, (heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2)) +
        (∫ r in Set.Ioi h, Real.sqrt (∫ x : Vec3, (heatConv3D (D * (r + h)) (phiRescaled3D A φ) x -
             heatConv3D (D * r) (phiRescaled3D A φ) x) ^ 2)) ≤ C_inc * (∫ z : Vec3, |φ z|) * h ^ ((1 : ℝ) / 4)) := by sorry

theorem laplacian_heat_decay_L2 {D M : ℝ} (hD : 0 < D) (hM : 0 ≤ M) (phiHatSq : Vec3 → ℝ) (hNonneg : ∀ k : Vec3, 0 ≤ phiHatSq k) (hBound : ∀ k : Vec3, phiHatSq k ≤ M)
    (hIntLap : Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * phiHatSq k) volume) : (∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) volume ∧
      Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤ C * (1 + r) ^ (-((7 : ℝ) / 4))) ∧
    (∀ C₀ : ℝ, 0 ≤ C₀ → (∀ k : Vec3, phiHatSq k ≤ C₀ * normSq3 k) → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ r : ℝ, 0 ≤ r →
        Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, (normSq3 k) ^ 2 * phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤ C' * (1 + r) ^ (-((9 : ℝ) / 4))) := by sorry

theorem bulk_macroscopic_gradient_limit {D M : ℝ} (hD : 0 < D) (hM : 0 ≤ M) (gradB : Vec3 → Vec3) (hCont : Continuous gradB) (hBound : ∀ y : Vec3, ∀ i : Fin 3, |gradB y i| ≤ M) :
    (∀ τ : ℝ, 0 ≤ τ → ∀ x : Vec3, ∀ i : Fin 3, |heatEvolvedGradAt D τ gradB x i| ≤ M) ∧ (∀ (α s : ℝ), 0 ≤ α → ∀ (x : Vec3) (Rseq tseq : ℕ → ℝ), Tendsto Rseq atTop atTop →
      Tendsto (fun n => tseq n / (Rseq n) ^ 2) atTop (nhds α) → ∀ i : Fin 3, Tendsto (fun n => heatEvolvedGradAt D ((tseq n + s) / (Rseq n) ^ 2) gradB (smul3 (Rseq n)⁻¹ x) i)
          atTop (nhds (heatEvolvedGrad D α gradB i))) := by sorry

theorem bulk_two_time_parabolic_covariance_scaling (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) :
    (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g t s) volume ∧
      bulkTwoTimeCov D ν g t s = bulkTwoTimeCov D ν g s t ∧ 0 ≤ bulkTwoTimeCov D ν g t s) ∧ (∀ t : ℝ, 0 ≤ t → bulkTwoTimeCov D ν g t t = bulkVarianceConstant D ν g * Real.sqrt t) ∧
    (∀ (t s : ℝ) (phiPsiHatRe : Vec3 → ℝ), 0 ≤ t → 0 ≤ s → Measurable phiPsiHatRe → (∃ M : ℝ, 0 ≤ M ∧ ∀ k : Vec3, |phiPsiHatRe k| ≤ M) → ContinuousAt phiPsiHatRe 0 →
      Tendsto (fun A : ℝ => A ^ (-((1 : ℝ) / 2)) * excessCrossCovFourier D ν g phiPsiHatRe (A * t) (A * s)) atTop (nhds (phiPsiHatRe 0 * bulkTwoTimeCov D ν g t s))) ∧
    (∀ t s : ℝ, 0 ≤ t → t < s → bulkTwoTimeCov D ν g t s ≤ normSq3 g * (4 * Real.pi * min D ν * (s - t)) ^ (-((3 : ℝ) / 2)) * (t * s)) ∧
    Tendsto (fun t : ℝ => bulkTwoTimeCov D ν g t 1 / Real.sqrt t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    (∃ t ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ), bulkTwoTimeCov D ν g t 1 < (1 / 2 : ℝ) * bulkVarianceConstant D ν g * Real.sqrt t) := by sorry

theorem spatial_heat_plancherel_identities
    {a : ℝ} (ha : 0 < a) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) :
    (Integrable (fun x : Vec3 => (heatConv3D a φ x) ^ 2) volume ∧
      Integrable (fun k : Vec3 => ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume ∧
      (∫ x : Vec3, (heatConv3D a φ x) ^ 2) = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) ∧
    (Integrable (fun x : Vec3 => normSq3 (gradScalar3D (heatConv3D a φ) x)) volume ∧
      Integrable (fun k : Vec3 => normSq3 k * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume ∧
      (∫ x : Vec3, normSq3 (gradScalar3D (heatConv3D a φ) x)) = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, normSq3 k * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) ∧
    (Integrable (fun x : Vec3 => (laplacian3D (heatConv3D a φ) x) ^ 2) volume ∧
      Integrable (fun k : Vec3 => (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) volume ∧
      (∫ x : Vec3, (laplacian3D (heatConv3D a φ) x) ^ 2) = (2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, (normSq3 k) ^ 2 * ‖fourierTransform3D φ k‖ ^ 2 * Real.exp (-(2 * a * normSq3 k))) := by sorry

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
        Real.sqrt (∫ x : Vec3, (laplacian3D (heatConv3D (D * r) φ) x) ^ 2) ≤ C * (1 + r) ^ (-((7 : ℝ) / 4))) ∧
      ((∫ x : Vec3, φ x) = 0 → Integrable (fun x : Vec3 => norm3 x * |φ x|) volume →
        ∃ C' : ℝ, 0 ≤ C' ∧ ∀ r : ℝ, 0 < r →
          Real.sqrt (∫ x : Vec3, (laplacian3D (heatConv3D (D * r) φ) x) ^ 2) ≤ C' * (1 + r) ^ (-((9 : ℝ) / 4)))) := by sorry

theorem spatial_bulk_two_time_covariance_scaling
    (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (φ ψ : Vec3 → ℝ) (hφ : Integrable φ volume) (hψ : Integrable ψ volume) :
    let phiPsiHatRe : Vec3 → ℝ := fun k => (fourierTransform3D φ k * starRingEnd ℂ (fourierTransform3D ψ k)).re
    Continuous phiPsiHatRe ∧
    (∀ k : Vec3, |phiPsiHatRe k| ≤ (∫ x : Vec3, |φ x|) * (∫ x : Vec3, |ψ x|)) ∧
    phiPsiHatRe 0 = (∫ x : Vec3, φ x) * (∫ x : Vec3, ψ x) ∧
    Tendsto (fun A : ℝ => A ^ (-((1 : ℝ) / 2)) * excessCrossCovFourier D ν g phiPsiHatRe (A * t) (A * s))
      atTop (nhds ((∫ x : Vec3, φ x) * (∫ x : Vec3, ψ x) * bulkTwoTimeCov D ν g t s)) := by sorry

theorem parabolic_pointwise_L2_from_heat_approx {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t) (φ : Vec3 → ℝ) (hφ : Integrable φ volume) (err : ℝ → Ω → ℝ) (hErrSqInt : ∀ A : ℝ, 1 ≤ A → Integrable (fun ω => (err A ω) ^ 2) μ)
    (hBound : ∃ C_eq C_U : ℝ, 0 ≤ C_eq ∧ 0 ≤ C_U ∧ ∀ A : ℝ, 1 ≤ A → Real.sqrt (∫ ω, (err A ω) ^ 2 ∂μ) ≤
        A ^ (-((1 : ℝ) / 4)) * C_eq + C_U * ∫ r in Set.Ioo (0 : ℝ) t, Real.sqrt (∫ x : Vec3,
            (heatConv3D (D * r) (phiRescaled3D A φ) x - (∫ z : Vec3, φ z) * heatKernel3D (D * r) x) ^ 2)) : Tendsto (fun A : ℝ => ∫ ω, (err A ω) ^ 2 ∂μ) atTop (nhds 0) := by sorry

theorem mean_zero_fourier_first_moment_bound (φ : Vec3 → ℝ) (hφ : Integrable φ volume)
    (hMeanZero : (∫ x : Vec3, φ x) = 0) (hFirstMom : Integrable (fun x : Vec3 => norm3 x * |φ x|) volume) (k : Vec3) :
    ‖∫ x : Vec3, Complex.exp (-(Complex.I * (dot3 k x : ℂ))) * (φ x : ℂ)‖ ^ 2 ≤ (∫ x : Vec3, norm3 x * |φ x|) ^ 2 * normSq3 k := by sorry

theorem mean_zero_heat_decay_L2 {D C₀ : ℝ} (hD : 0 < D) (hC₀ : 0 ≤ C₀) (phiHatSq : Vec3 → ℝ) (hNonneg : ∀ k : Vec3, 0 ≤ phiHatSq k) (hInt : Integrable phiHatSq volume)
    (hZeroOrder : ∀ k : Vec3, phiHatSq k ≤ C₀ * normSq3 k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
        Integrable (fun k : Vec3 => phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) volume ∧
        Real.sqrt ((2 * Real.pi) ^ (-(3 : ℝ)) * ∫ k : Vec3, phiHatSq k * Real.exp (-(2 * D * r * normSq3 k))) ≤ C * (1 + r) ^ (-((5 : ℝ) / 4)) := by sorry

theorem bulk_equal_time_double_integral (D ν q : ℝ) (hD : 0 < D) (hν : 0 < ν) (hq : 0 < q) : stationaryEqualTimeKernel D ν q = (D * (D + ν) * q ^ 2)⁻¹ := by sorry

theorem bulk_dynamic_to_static_integral (D ν : ℝ) (k g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hk : normSq3 k ≠ 0) : (2 * Real.pi)⁻¹ * ∫ ω : ℝ, dynamicExcessSpectrum D ν k g ω =
      stationaryExcessSpectrum D ν k g := by sorry

theorem bulk_time_fourier_and_heat_multipliers (D ν : ℝ) (k g : Vec3) (ω : ℝ) (hD : 0 < D) (hν : 0 < ν) (hk : normSq3 k ≠ 0) :
    let q := normSq3 k
    (∫ r : ℝ, Real.exp (-(ν * q * |r|)) * Real.cos (ω * r)) = 2 * ν * q / (ω ^ 2 + (ν * q) ^ 2) ∧ ((∫ r in Set.Ioi (0 : ℝ), Real.exp (-(D * q * r)) * Real.cos (ω * r)) ^ 2 +
     (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(D * q * r)) * Real.sin (ω * r)) ^ 2) = (ω ^ 2 + (D * q) ^ 2)⁻¹ ∧ (∫ r in Set.Ioi (0 : ℝ), 2 * ν * q * Real.exp (-(2 * ν * q * r))) = 1 ∧
    Tendsto (fun t : ℝ => transientExcessSpectrum D ν k g t t) atTop (nhds (stationaryExcessSpectrum D ν k g)) := by sorry

theorem bulk_angular_and_wavelength_scaling (D ν : ℝ) (k g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hk : normSq3 k ≠ 0) :
    normSq3 (transverseProj k g) = normSq3 g - (dot3 k g) ^ 2 / normSq3 k ∧ 0 ≤ normSq3 (transverseProj k g) ∧ (∀ c : ℝ, g = smul3 c k → stationaryExcessSpectrum D ν k g = 0) ∧
    (dot3 k g = 0 → normSq3 (transverseProj k g) = normSq3 g) ∧ stationaryExcessSpectrum D ν (smul3 (1 / 2 : ℝ) k) g = 16 * stationaryExcessSpectrum D ν k g ∧
    (∀ sinSq : ℝ, normSq3 k * sinSq / (normSq3 k) ^ 3 = sinSq / (normSq3 k) ^ 2) := by sorry

theorem bulk_variance_constant_pos_and_finite (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) :
    Integrable (fun k : Vec3 => transientExcessSpectrum D ν k g 1 1) ∧ 0 < bulkVarianceConstant D ν g := by sorry

theorem bulk_excess_variance_scaling_limit (D ν : ℝ) (g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0)
    (phiHatSq : Vec3 → ℝ) (hNonneg : ∀ k : Vec3, 0 ≤ phiHatSq k) (hMeas : Measurable phiHatSq)
    (hBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : Vec3, phiHatSq k ≤ M) (hCont : ContinuousAt phiHatSq 0) : Tendsto (fun t : ℝ => excessVarianceFourier D ν g phiHatSq t / Real.sqrt t) atTop
      (nhds (bulkVarianceConstant D ν g * phiHatSq 0)) := by sorry

theorem bulk_heat_decay_and_parabolic_increments (h A₀ : ℝ) (hh : 0 < h) (hA₀ : 0 < A₀) : IntegrableOn (fun r : ℝ => (1 + r) ^ (-(5 : ℝ) / 4)) (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn (fun r : ℝ => (1 + r) ^ (-(7 : ℝ) / 4)) (Set.Ioi (0 : ℝ)) ∧ (∫ r in Set.Ioc (0 : ℝ) h, r ^ (-(3 : ℝ) / 4)) = 4 * h ^ ((1 : ℝ) / 4) ∧
    h * (∫ r in Set.Ioi h, r ^ (-(7 : ℝ) / 4)) = (4 / 3 : ℝ) * h ^ ((1 : ℝ) / 4) ∧ A₀ ^ (-(1 : ℝ) / 4) * min 1 (Real.sqrt (A₀ * h)) ≤ h ^ ((1 : ℝ) / 4) := by sorry

theorem gaussian_unbounded_variance_not_tight (v : ℝ → ℝ) (hv : Tendsto v atTop atTop) (M : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun t : ℝ => centeredGaussianBallProb (v t) M) atTop (nhds 0) := by sorry

theorem bulk_common_response_cross_covariance_transfer {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) (C_g : ℝ)
    (testInt : Test → ℝ) (Θ Θ_eq E : Test → ℝ → Ω → ℝ) (R : ℝ → Ω → ℝ) (hDecomp : ∀ φ t ω, Θ φ t ω = Θ_eq φ t ω - testInt φ * R t ω + E φ t ω)
    (hR2 : ∀ t, Integrable (fun ω => (R t ω) ^ 2) μ) (hEq2 : ∀ φ t, Integrable (fun ω => (Θ_eq φ t ω) ^ 2) μ) (hE2 : ∀ φ t, Integrable (fun ω => (E φ t ω) ^ 2) μ)
    (hCrossREq : ∀ φ t, Integrable (fun ω => R t ω * Θ_eq φ t ω) μ) (hCrossRE : ∀ φ t, Integrable (fun ω => R t ω * E φ t ω) μ)
    (hCrossEqE : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * E φ₂ t ω) μ) (hCrossEqEq : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * Θ_eq φ₂ t ω) μ)
    (hCrossEE : ∀ φ₁ φ₂ t, Integrable (fun ω => E φ₁ t ω * E φ₂ t ω) μ) (hEqBound : ∀ φ, ∃ M_eq : ℝ, 0 ≤ M_eq ∧ ∀ t, 0 < t → (∫ ω, (Θ_eq φ t ω) ^ 2 ∂μ) ≤ M_eq)
    (hRLim : Tendsto (fun t : ℝ => (∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds C_g))
    (hELim : ∀ φ, Tendsto (fun t : ℝ => (∫ ω, (E φ t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds 0)) : (∀ φ : Test,
      Tendsto (fun t : ℝ => ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ t ω + testInt φ * (t ^ (-(1 : ℝ) / 4) * R t ω)) ^ 2 ∂μ) atTop (nhds 0)) ∧ (∀ φ : Test, Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ t ω) * (t ^ (-(1 : ℝ) / 4) * R t ω) ∂μ) atTop (nhds (-(C_g * testInt φ)))) ∧
    (∀ φ₁ φ₂ : Test, Tendsto (fun t : ℝ => ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ₁ t ω) * (t ^ (-(1 : ℝ) / 4) * Θ φ₂ t ω) ∂μ) atTop (nhds (C_g * testInt φ₁ * testInt φ₂))) := by sorry

theorem bulk_common_response_centered_linear_covariance {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (C_g : ℝ)
    (testSub : Test → Test → Test) (testInt : Test → ℝ) (hTestIntSub : ∀ φ₁ φ₂, testInt (testSub φ₁ φ₂) = testInt φ₁ - testInt φ₂) (Θ Θ_eq E : Test → ℝ → Ω → ℝ) (R : ℝ → Ω → ℝ)
    (hLinearSub : ∀ φ₁ φ₂ t ω, Θ (testSub φ₁ φ₂) t ω = Θ φ₁ t ω - Θ φ₂ t ω) (hIntΘ : ∀ φ t, Integrable (Θ φ t) μ)
    (hIntR : ∀ t, Integrable (R t) μ) (hCenteredΘ : ∀ φ t, (∫ ω, Θ φ t ω ∂μ) = 0)
    (hCenteredR : ∀ t, (∫ ω, R t ω ∂μ) = 0) (hDecomp : ∀ φ t ω, Θ φ t ω = Θ_eq φ t ω - testInt φ * R t ω + E φ t ω)
    (hR2 : ∀ t, Integrable (fun ω => (R t ω) ^ 2) μ) (hEq2 : ∀ φ t, Integrable (fun ω => (Θ_eq φ t ω) ^ 2) μ) (hE2 : ∀ φ t, Integrable (fun ω => (E φ t ω) ^ 2) μ)
    (hCrossREq : ∀ φ t, Integrable (fun ω => R t ω * Θ_eq φ t ω) μ) (hCrossRE : ∀ φ t, Integrable (fun ω => R t ω * E φ t ω) μ)
    (hCrossEqE : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * E φ₂ t ω) μ) (hCrossEqEq : ∀ φ₁ φ₂ t, Integrable (fun ω => Θ_eq φ₁ t ω * Θ_eq φ₂ t ω) μ)
    (hCrossEE : ∀ φ₁ φ₂ t, Integrable (fun ω => E φ₁ t ω * E φ₂ t ω) μ) (hEqBound : ∀ φ, ∃ M_eq : ℝ, 0 ≤ M_eq ∧ ∀ t, 0 < t → (∫ ω, (Θ_eq φ t ω) ^ 2 ∂μ) ≤ M_eq)
    (hRLim : Tendsto (fun t : ℝ => (∫ ω, (R t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds C_g))
    (hELim : ∀ φ, Tendsto (fun t : ℝ => (∫ ω, (E φ t ω) ^ 2 ∂μ) / Real.sqrt t) atTop (nhds 0)) :
    (∀ φ t, Integrable (fun ω => t ^ (-(1 : ℝ) / 4) * Θ φ t ω) μ ∧ (∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ t ω) ∂μ) = 0) ∧
    (∀ t, Integrable (fun ω => t ^ (-(1 : ℝ) / 4) * R t ω) μ ∧ (∫ ω, (t ^ (-(1 : ℝ) / 4) * R t ω) ∂μ) = 0) ∧ (∀ φ₁ φ₂ : Test, Tendsto (fun t : ℝ =>
        ∫ ω, (t ^ (-(1 : ℝ) / 4) * Θ φ₁ t ω - (∫ ω', t ^ (-(1 : ℝ) / 4) * Θ φ₁ t ω' ∂μ)) * (t ^ (-(1 : ℝ) / 4) * Θ φ₂ t ω - (∫ ω', t ^ (-(1 : ℝ) / 4) * Θ φ₂ t ω' ∂μ)) ∂μ)
        atTop (nhds (C_g * testInt φ₁ * testInt φ₂))) ∧ (∀ φ₁ φ₂ : Test, testInt φ₁ = testInt φ₂ → Tendsto (fun t : ℝ => ∫ ω, (t ^ (-(1 : ℝ) / 4) * (Θ φ₁ t ω - Θ φ₂ t ω)) ^ 2 ∂μ)
        atTop (nhds 0)) := by sorry

theorem bulk_parabolic_common_response_tendstoInDistribution {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T₀ : ℝ} (hT₀ : 0 < T₀) (L : List Test) (testInt : Test → ℝ) [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))] [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    (X_C : ℝ → Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ)) (R_C : Ω → C(Set.Icc (0 : ℝ) T₀, ℝ)) (hMeasC : ∀ A : ℝ, AEMeasurable (X_C A) μ)
    (hPtL2Int : ∀ A : ℝ, ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀, Integrable (fun ω => (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2) μ)
    (hPtL2 : ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀, Tendsto (fun A : ℝ => ∫ ω, (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2 ∂μ) atTop (nhds 0))
    (hMom8 : ∃ C₈ : ℝ, 0 ≤ C₈ ∧ ∀ A : ℝ, ∀ j : Fin L.length, ∀ s t : Set.Icc (0 : ℝ) T₀, Integrable (fun ω => ((X_C A ω t j + testInt (L.get j) * R_C ω t) -
         (X_C A ω s j + testInt (L.get j) * R_C ω s)) ^ 8) μ ∧ (∫ ω, ((X_C A ω t j + testInt (L.get j) * R_C ω t) - (X_C A ω s j + testInt (L.get j) * R_C ω s)) ^ 8 ∂μ) ≤
        C₈ * |(t : ℝ) - (s : ℝ)| ^ 2) :
    let Xlim_C : Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun ω =>
      ⟨fun t j => -(testInt (L.get j)) * R_C ω t, continuous_pi fun _j => continuous_const.mul (R_C ω).continuous⟩
    TendstoInDistribution X_C atTop Xlim_C (fun _ => μ) μ := by sorry

theorem bulk_parabolic_gaussian_tendstoInDistribution {Ω Test : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T₀ : ℝ} (hT₀ : 0 < T₀) (L : List Test) (testInt : Test → ℝ) [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))] [BorelSpace (C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ))]
    (X_C : ℝ → Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ)) (R_C : Ω → C(Set.Icc (0 : ℝ) T₀, ℝ)) (hMeasC : ∀ A : ℝ, 1 ≤ A → AEMeasurable (X_C A) μ)
    (hPtL2Int : ∀ A : ℝ, 1 ≤ A → ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀, Integrable (fun ω => (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2) μ)
    (hPtL2 : ∀ j : Fin L.length, ∀ t : Set.Icc (0 : ℝ) T₀, Tendsto (fun A : ℝ => ∫ ω, (X_C A ω t j + testInt (L.get j) * R_C ω t) ^ 2 ∂μ) atTop (nhds 0))
    (hGaussInc : ∃ C_inc : ℝ, 0 < C_inc ∧ ∀ A : ℝ, 1 ≤ A → ∀ j : Fin L.length, ∀ s t : Set.Icc (0 : ℝ) T₀, ∃ v : NNReal, (v : ℝ) ≤ C_inc ^ 2 * Real.sqrt |(t : ℝ) - (s : ℝ)| ∧
        ProbabilityTheory.HasLaw (fun ω => (X_C A ω t j + testInt (L.get j) * R_C ω t) - (X_C A ω s j + testInt (L.get j) * R_C ω s)) (ProbabilityTheory.gaussianReal 0 v) μ) :
    let Xlim_C : Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun ω =>
      ⟨fun t j => -(testInt (L.get j)) * R_C ω t, continuous_pi fun _j => continuous_const.mul (R_C ω).continuous⟩
    let X_ext : ℝ → Ω → C(Set.Icc (0 : ℝ) T₀, Fin L.length → ℝ) := fun A =>
      if 1 ≤ A then X_C A else X_C 1
    TendstoInDistribution X_ext atTop Xlim_C (fun _ => μ) μ := by sorry

theorem bulk_gaussian_common_response_exists {D ν : ℝ} {g : Vec3} (hD : 0 < D) (hν : 0 < ν) (hg : normSq3 g ≠ 0) {T₀ : ℝ} (hT₀ : 0 < T₀) :
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.gaussianReal 0 1)
  ∃ R : (ℕ → ℝ) → C(Set.Icc (0 : ℝ) T₀, ℝ), (∀ [MeasurableSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))] [BorelSpace (C(Set.Icc (0 : ℝ) T₀, ℝ))], AEMeasurable R μ) ∧
  ProbabilityTheory.IsGaussianProcess (fun (t : Set.Icc (0 : ℝ) T₀) ω => R ω t) μ ∧ (∀ (m : ℕ) (ts : Fin m → Set.Icc (0 : ℝ) T₀) (cs : Fin m → ℝ), ∃ v : NNReal,
  (v : ℝ) = ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * bulkTwoTimeCov D ν g (ts i : ℝ) (ts j : ℝ) ∧ ProbabilityTheory.HasLaw (fun ω => ∑ i : Fin m, cs i * R ω (ts i))
  (ProbabilityTheory.gaussianReal 0 v) μ) ∧ (∀ t s : Set.Icc (0 : ℝ) T₀, Integrable (fun ω => R ω t) μ ∧ (∫ ω, R ω t ∂μ) = 0 ∧ Integrable (fun ω => R ω t * R ω s) μ ∧
  (∫ ω, R ω t * R ω s ∂μ) = bulkTwoTimeCov D ν g (t : ℝ) (s : ℝ) ∧ (∫ ω, (R ω t) ^ 2 ∂μ) = bulkVarianceConstant D ν g * Real.sqrt (t : ℝ) ∧ (0 < (t : ℝ) → 0 < ∫ ω, (R ω t) ^ 2 ∂μ)) ∧
  (∀ᵐ ω ∂μ, R ω ⟨0, ⟨le_rfl, hT₀.le⟩⟩ = 0) := by sorry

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
        TendstoInDistribution X atTop Xlim_C (fun _ => μ) μ) := by sorry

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
          TendstoInDistribution (X_path L hL) atTop Xlim_C (fun _ => μ) μ)) := by sorry

theorem interfaces_nonvacuous :
    Nonempty KineticSystem ∧
    Nonempty CollisionOperatorSystem ∧
    Nonempty VolumeSystem ∧
    Nonempty FluidSystem := by sorry

end HardSphereFluctuations
