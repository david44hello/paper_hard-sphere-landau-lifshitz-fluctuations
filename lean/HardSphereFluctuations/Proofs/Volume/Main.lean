-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Proofs.Volume.CovarianceScaling
public import HardSphereFluctuations.Proofs.Volume.FirstLimit
public import HardSphereFluctuations.Proofs.Volume.Increments
public import HardSphereFluctuations.Proofs.Volume.RegularFlow
public import HardSphereFluctuations.Paper.BackgroundTheorem
public import HardSphereFluctuations.Paper.CutoffBackground

@[expose] public section

/-!
# Proposition 5.1 from its pieces
-/

namespace HardSphereFluctuations.Proofs.Volume

open scoped BigOperators ENNReal Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Set Filter

/-! ### The background -/

lemma sqrt_unitMaxwellian_le (v : Vec3) : Real.sqrt (unitMaxwellian v) ≤ Real.exp (-(1 / 4 * normSq3 v)) := by
  refine (Lemma62.MildEvolution.MildEstimatesAux.halfMaxwellian_le_exp v).trans (le_of_eq ?_)
  congr 1
  ring

/-- A background of Theorem 4.1 with small `κ` has the properties that the cutoff needs. -/
theorem isDecaying_of_isFluidBackground {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → (∃ F, IsFluidBackground κ T u θ F) ∧
      ∀ F : ℝ → Vec3 → Vec3 → ℝ, IsFluidBackground κ T u θ F → ∃ A : ℝ, IsDecayingBackground κ T A F := by
  obtain ⟨κ₀, hκ₀, h⟩ := cutoff_background_of_fluid hT hfluid
  refine ⟨κ₀, hκ₀, fun κ hκ hle => ?_⟩
  obtain ⟨A, F', hF', hinit, -⟩ := h κ hκ hle
  refine ⟨⟨F', hF'.solution, hinit, A, hF'.bound⟩, fun F hF => ?_⟩
  obtain ⟨C, hC⟩ := hF.bounded
  have hs : ∀ v : Vec3, 0 ≤ Real.sqrt (unitMaxwellian v) := fun v => Real.sqrt_nonneg _
  have heq : ∀ t ∈ Icc 0 T, ∀ x v : Vec3, F t x v = F' t x v :=
    background_unique (C := max C A) hκ hT hF.classical hF'.solution
      (fun t ht x v => (hC t ht x v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hs v)))
      (fun t ht x v => (hF'.bound t ht x v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hs v)))
      (fun x v => (hF.initial x v).trans (hinit x v).symm)
  refine ⟨A, hF.classical, fun t ht x v => ?_, fun t ht x v => ?_, fun t ht x v j => ?_, fun ε hε => ?_⟩
  · rw [heq t ht]; exact hF'.nonneg t ht x v
  · rw [heq t ht]; exact hF'.bound t ht x v
  · have e : (fun y => F t y v) = fun y => F' t y v := funext fun y => heq t ht y v
    rw [e]; exact hF'.grad_bound t ht x v j
  · obtain ⟨R₀, hR₀⟩ := hF'.decay ε hε
    exact ⟨R₀, fun t ht x hx v => by rw [heq t ht]; exact hR₀ t ht x hx v⟩

/-- The solutions with a cutoff and the background are Gaussian densities with common constants. -/
theorem exists_common_density {κ T A₀ : ℝ} (hκ : 0 < κ) (hT : 0 < T) {F : ℝ → Vec3 → Vec3 → ℝ}
    (hF : IsDecayingBackground κ T A₀ F) {ρ : Vec3 → ℝ} (hρ : IsCutoffProfile ρ) :
    ∃ (γ A R₀ : ℝ) (FR : ℝ → ℝ → Vec3 → Vec3 → ℝ), 0 < γ ∧ 0 ≤ A ∧ 0 < R₀ ∧ IsGaussianDensity T γ A F ∧
      (∀ R : ℝ, R₀ ≤ R → IsClassicalBoltzmannSolution κ T (FR R) ∧ FR R 0 = cutoffDatum ρ R (F 0) ∧
        IsGaussianDensity T γ A (FR R)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
        Real.exp (γ * normSq3 v) * |FR R t x v - cutoffAt ρ R x * F t x v| ≤ ε := by
  obtain ⟨γ, C, R₀, FR, hγ, hR₀, hFR, hconv⟩ := cutoff_background hκ hT hF hρ
  have hn : ∀ v : Vec3, 0 ≤ normSq3 v := normSq3_nonneg'
  have hexp : ∀ {a b : ℝ} (v : Vec3), a ≤ b → Real.exp (-(b * normSq3 v)) ≤ Real.exp (-(a * normSq3 v)) :=
    fun v hab => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hab (hn v)))
  refine ⟨min γ (1 / 4), max 0 (max C A₀), R₀, FR, lt_min hγ (by norm_num), le_max_left _ _, hR₀, ?_, ?_, ?_⟩
  · refine ⟨hF.solution.continuousOn, hF.nonneg, fun t ht x v => ?_⟩
    calc F t x v ≤ A₀ * Real.sqrt (unitMaxwellian v) := (le_abs_self _).trans (hF.bound t ht x v)
      _ ≤ max 0 (max C A₀) * Real.sqrt (unitMaxwellian v) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Real.sqrt_nonneg _)
      _ ≤ max 0 (max C A₀) * Real.exp (-(min γ (1 / 4) * normSq3 v)) :=
          mul_le_mul_of_nonneg_left ((sqrt_unitMaxwellian_le v).trans (hexp v (min_le_right _ _)))
            (le_max_left _ _)
  · intro R hR
    obtain ⟨h1, h2, h3, h4⟩ := hFR R hR
    refine ⟨h1, funext fun x => funext fun v => h3 x v, h1.continuousOn, h2, fun t ht x v => ?_⟩
    calc FR R t x v ≤ C * Real.exp (-(γ * normSq3 v)) := (le_abs_self _).trans (h4 t ht x v)
      _ ≤ max 0 (max C A₀) * Real.exp (-(γ * normSq3 v)) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
      _ ≤ max 0 (max C A₀) * Real.exp (-(min γ (1 / 4) * normSq3 v)) :=
          mul_le_mul_of_nonneg_left (hexp v (min_le_left _ _)) (le_max_left _ _)
  · intro ε hε
    obtain ⟨R₁, h1, h2⟩ := hconv ε hε
    refine ⟨R₁, h1, fun R hR t ht x v => (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans (h2 R hR t ht x v)⟩
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (hn v))

/-- The solutions with a cutoff converge to the background at every point. -/
theorem cutoff_tendsto {T γ R₀ : ℝ} (hγ : 0 < γ) {F : ℝ → Vec3 → Vec3 → ℝ} {FR : ℝ → ℝ → Vec3 → Vec3 → ℝ}
    {ρ : Vec3 → ℝ} (hρ : IsCutoffProfile ρ)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
      Real.exp (γ * normSq3 v) * |FR R t x v - cutoffAt ρ R x * F t x v| ≤ ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x v : Vec3) : Tendsto (fun R => FR R t x v) atTop (𝓝 (F t x v)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₁, -, h⟩ := hconv (ε / 2) (half_pos hε)
  refine ⟨max R₁ (max 1 (norm3 x)), fun R hR => ?_⟩
  have hR1 : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR2 : 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR3 : norm3 x ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hRpos : 0 < R := by linarith
  have hcut : cutoffAt ρ R x = 1 := by
    refine hρ.eq_one _ ?_
    have e : norm3 (R⁻¹ • x) = R⁻¹ * norm3 x := by
      have e1 : normSq3 (R⁻¹ • x) = R⁻¹ ^ 2 * normSq3 x := by
        simp only [normSq3, dot3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [norm3, e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hRpos).le]
      rfl
    rw [e, inv_mul_le_iff₀ hRpos, mul_one]
    exact hR3
  have h1 := h R hR1 t ht x v
  rw [hcut, one_mul] at h1
  have h2 : (1 : ℝ) ≤ Real.exp (γ * normSq3 v) := Real.one_le_exp (mul_nonneg hγ.le (normSq3_nonneg' v))
  rw [Real.dist_eq]
  have h3 : |FR R t x v - F t x v| ≤ Real.exp (γ * normSq3 v) * |FR R t x v - F t x v| :=
    le_mul_of_one_le_left (abs_nonneg _) h2
  linarith

/-! ### The proposition -/

section Fields

variable {κ T γ A : ℝ} {m : ℕ} {h : Fin m → Vec3 → Vec3 → ℝ}

/-- One constant for the increments of all tests of a finite list and all densities. -/
theorem exists_list_increment (hκ : 0 < κ) (hγ : 0 < γ) (hA : 0 ≤ A) (hh : ∀ j, IsInvariantTest (h j)) :
    ∃ K : ℝ, ∀ G : ℝ → Vec3 → Vec3 → ℝ, IsGaussianDensity T γ A G → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ j,
      ‖cloudFeature κ G t (h j) - cloudFeature κ G s (h j)‖ ≤ K * |t - s| := by
  choose K hK0 hK using fun j => exists_cloudFeature_increment (T := T) hκ hγ hA (hh j)
  refine ⟨∑ j, K j, fun G hG s hs t ht j => (hK j G hG s hs t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_univ j)) (abs_nonneg _)

/-- The covariance (5.2) of the tests is an inner product. -/
theorem cov_eq_inner (hκ : 0 < κ) (hγ : 0 < γ) (hA : 0 ≤ A) (hh : ∀ j, IsInvariantTest (h j))
    {G : ℝ → Vec3 → Vec3 → ℝ} (hG : IsGaussianDensity T γ A G) :
    (fun p q : Icc (0 : ℝ) T × Fin m => kineticCov κ G (p.1, h p.2) (q.1, h q.2)) =
      fun p q => ⟪cloudFeature κ G p.1 (h p.2), cloudFeature κ G q.1 (h q.2)⟫_ℝ := by
  funext p q
  obtain ⟨C, hC⟩ := IsInvariantTest.slowGrowth (hh p.2) (b := γ / 4) (by positivity)
  obtain ⟨C', hC'⟩ := IsInvariantTest.slowGrowth (hh q.2) (b := γ / 4) (by positivity)
  exact kineticCov_eq_inner hκ hA (by positivity) (by linarith) hG hC hC' p.1.2 q.1.2

/-- The limit `d ↓ 0` at a fixed cutoff, with the covariance (5.2) for the cutoff solution. -/
theorem cutoff_first_limit {κ T R γ A : ℝ} (hκ : 0 < κ) (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
    (hfluid : IsStrongFluidSolution hardSphereViscosity hardSphereDiffusivity T u θ p) {F₀ : Vec3 → Vec3 → ℝ}
    (h0 : ∀ x v : Vec3, F₀ x v = unitMaxwellian v * secondOrderFactor κ (hydroAmplitude (u 0 x) (θ 0 x) v))
    {ρ : Vec3 → ℝ} (hρ : IsCutoffProfile ρ) (hR : 0 < R) {F : ℝ → Vec3 → Vec3 → ℝ}
    (hF : IsClassicalBoltzmannSolution κ T F) (hinit : F 0 = cutoffDatum ρ R F₀) (hγ : 0 < γ) (hA : 0 ≤ A)
    (hG : IsGaussianDensity T γ A F)
    (hHS : HardSphereFlowExists) (hPD : PastedFlowExists) (hGT : GaussianTarget) (h51 : SharpCumulantLimits)
    (h62 : PastedGaussianLimit) (h71 : DiscrepancyBound)
    (hTR : TruncatedFlowRegular) (hAP : AutonomousPartition) (hKE : KineticEnvelope) (hIF : IndependentFactors)
    (hIC : InitialCumulants) (hST : StoppedSumBound) (hCB : CoarseHistoryBound) {m : ℕ} {h : Fin m → Vec3 → Vec3 → ℝ}
    (hh : ∀ j, IsInvariantTest (h j)) [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)]
    [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] :
    (∀ d : ℝ, 0 < d → IsProbabilityMeasure (cloudLaw κ d (cutoffDatum ρ R F₀)) ∧
      ∀ᵐ ω ∂(cloudLaw κ d (cutoffDatum ρ R F₀)), IsCadlag (cloudPath κ T d (cutoffDatum ρ R F₀) h ω)) ∧
    ∃ (Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)) (_ : IsProbabilityMeasure Q),
      IsGaussianPathLaw Q (fun p q => kineticCov κ F (p.1, h p.2) (q.1, h q.2)) ∧
      ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {d : ι → ℝ}, (∀ i, 0 < d i) → Tendsto d l (𝓝 0) →
        ∀ [∀ i, IsProbabilityMeasure (cloudLaw κ (d i) (cutoffDatum ρ R F₀))],
          TendstoInDistribution (fun i ω => CadlagPath.ofFun (cloudPath κ T (d i) (cutoffDatum ρ R F₀) h ω)) l
            CadlagPath.ofContinuous (fun i => cloudLaw κ (d i) (cutoffDatum ρ R F₀)) Q := by
  have hu := hfluid.smooth_velocity
  have hθ := hfluid.smooth_temperature
  have hm := (cloudMass_pos (κ := κ) hR hρ hu hθ h0).2
  obtain ⟨β, hβ⟩ := scaledFlow_isRegular hκ hT hR hρ hu hθ h0 hF hinit hγ hG
  rw [hinit] at hβ
  obtain ⟨h1, h2, Q, hQ, hQG, hlim⟩ := cloud_first_limit hκ hm hβ hHS hPD hGT h51 h62 h71 hTR hAP hKE hIF hIC hST hCB hh
  refine ⟨fun d hd => ⟨h1 d hd, h2 d hd⟩, Q, hQ, ?_, hlim⟩
  have e := funext fun p : Icc (0 : ℝ) T × Fin m => funext fun q : Icc (0 : ℝ) T × Fin m =>
    fluctuationCov_scaled hκ (cloudScale_pos hκ hm) (cloudMass_mul_scale_sq hκ hm) hγ hA hG (hh p.2) (hh q.2)
      p.1.2 q.1.2
  rw [← e]
  exact hQG

end Fields

theorem volume_limit_proof {T : ℝ} (hT : 0 < T) {u : ℝ → Vec3 → Vec3} {θ p : ℝ → Vec3 → ℝ}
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
              Tendsto R l atTop → TendstoInDistribution (fun _ x => x) l (fun x => x) (fun i => QR (R i)) Q := by
  obtain ⟨κ₀, hκ₀, hdec⟩ := isDecaying_of_isFluidBackground hT hfluid
  refine ⟨κ₀, hκ₀, fun κ hκ hle => ⟨(hdec κ hκ hle).1, fun F hF ρ hρ => ?_⟩⟩
  obtain ⟨A₀, hA₀⟩ := (hdec κ hκ hle).2 F hF
  obtain ⟨γ, A, R₀, FR, hγ, hA, hR₀, hFd, hFR, hconv⟩ := exists_common_density hκ hT hA₀ hρ
  refine ⟨γ, A, R₀, FR, hγ, hR₀, fun R hR => ⟨(hFR R hR).1, (hFR R hR).2.1, fun t ht x v =>
    ⟨(hFR R hR).2.2.nonneg t ht x v, (hFR R hR).2.2.bound t ht x v⟩⟩, hconv, fun m h hh _ _ => ?_⟩
  -- the limit `d ↓ 0`
  have hfirst := fun (R : ℝ) (hR : R₀ ≤ R) => cutoff_first_limit hκ hT hfluid hF.initial hρ (hR₀.trans_le hR)
    (hFR R hR).1 (hFR R hR).2.1 hγ hA (hFR R hR).2.2 hHS hPD hGT h51 h62 h71 hTR hAP hKE hIF hIC hST hCB hh
  have hprob := fun R hR => (hfirst R hR).1
  choose QR' hQR' hG' hlim' using fun R hR => (hfirst R hR).2
  refine ⟨hprob, ?_⟩
  -- the features and the Gaussian law for the whole space
  obtain ⟨K, hK⟩ := exists_list_increment (T := T) hκ hγ hA hh
  have : TopologicalSpace.SeparableSpace Lemma62.FunctionSolutions.FieldFeaturesAux.FeatureSpace :=
    Lemma62.FunctionSolutions.FieldFeaturesAux.separableSpace_featureSpace
  obtain ⟨Q, hQ, hQG⟩ := exists_gaussianPathLaw hT (fun t j => cloudFeature κ F t (h j)) (hK F hFd)
  classical
  set QR : ℝ → Measure C(Icc (0 : ℝ) T, Fin m → ℝ) := fun R => if hR : R₀ ≤ R then QR' R hR else Q with hQRdef
  have hQR : ∀ R (hR : R₀ ≤ R), QR R = QR' R hR := fun R hR => dite_eq_left hR
  have hQRp : ∀ R, IsProbabilityMeasure (QR R) := by
    intro R
    by_cases hR : R₀ ≤ R
    · rw [hQR R hR]; exact hQR' R hR
    · have e : QR R = Q := dite_eq_right hR
      rw [e]; exact hQ
  have hQRG : ∀ R, R₀ ≤ R → IsGaussianPathLaw (QR R)
      fun p q => kineticCov κ (FR R) (p.1, h p.2) (q.1, h q.2) := by
    intro R hR
    rw [hQR R hR]
    exact hG' R hR
  refine ⟨QR, hQRp, Q, hQ, fun R hR => ⟨hQRG R hR, ?_⟩, ?_, ?_⟩
  · intro ι l _ d hd hd0 _
    have := hQR' R hR
    simp only [hQR R hR]
    exact hlim' R hR hd hd0
  · rw [cov_eq_inner hκ hγ hA hh hFd]
    exact hQG
  · intro ι l _ R hR hRl
    refine gaussianPathLaw_tendsto hT (Φ := fun i t j => cloudFeature κ (FR (R i)) t (h j))
      (Φ' := fun t j => cloudFeature κ F t (h j)) (fun t ht j => ?_) (fun i => hK _ (hFR (R i) (hR i)).2.2)
      (hK F hFd) (fun i => ?_) hQG
    · obtain ⟨C, hC⟩ := IsInvariantTest.slowGrowth (hh j) (b := γ / 4) (by positivity)
      exact cloudFeature_tendsto hκ hA (fun i => (hFR (R i) (hR i)).2.2) hFd
        (fun s hs x v => (cutoff_tendsto hγ hρ hconv hs x v).comp hRl) (by positivity) (by linarith) hC ht
    · rw [← cov_eq_inner hκ hγ hA hh (hFR (R i) (hR i)).2.2]
      exact hQRG (R i) (hR i)

theorem volume_limit_isKineticField_proof {κ T : ℝ} {F : ℝ → Vec3 → Vec3 → ℝ} {m : ℕ}
    {h : Fin m → Vec3 → Vec3 → ℝ} (hh : ∀ j, IsInvariantTest (h j))
    [MeasurableSpace C(Icc (0 : ℝ) T, Fin m → ℝ)] [BorelSpace C(Icc (0 : ℝ) T, Fin m → ℝ)]
    {Q : Measure C(Icc (0 : ℝ) T, Fin m → ℝ)} [IsProbabilityMeasure Q]
    (hQ : IsCenteredGaussianFamily Q univ
      (fun p q : Icc (0 : ℝ) T × Fin m => kineticCov κ F (p.1, h p.2) (q.1, h q.2)) (fun p x => x p.1 p.2))
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℝ × (Vec3 → Vec3 → ℝ) → Ω → ℝ}
    (hZ : IsKineticField κ T F μ Z) {X : Ω → C(Icc (0 : ℝ) T, Fin m → ℝ)}
    (hX : IsPathVersion μ T (fun j t => Z (t, h j)) X) : μ.map X = Q :=
  gaussianPathLaw_eq_map (C := fun p q => kineticCov κ F (p.1, h p.2) (q.1, h q.2))
    (fun n x c hx => hZ n (fun i => ((x i).1, h (x i).2)) c fun i =>
      ⟨hx i, IsInvariantTest.isKineticTest (hh (x i).2)⟩) hX hQ

end HardSphereFluctuations.Proofs.Volume
