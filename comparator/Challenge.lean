-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.PaperInterfaces

@[expose] public section

namespace HardSphereFluctuations

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 2: Kinetic Process on the Regular Boltzmann Lifespan -/

theorem kin_main (K : KineticSystem) :
    K.TrueConvergesInJ1 ∧
    ∀ t s : ℝ, 0 ≤ t → t ≤ K.T → 0 ≤ s → s ≤ K.T →
      ∀ φ ψ : K.AdmissibleTest, K.limitJointCov t φ s ψ = K.openAICov223 t φ s ψ := by
  sorry

theorem kin_mark (K : KineticSystem)
    (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (d A : ℝ) (hd : 0 ≤ d) (hA : 0 < A) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ ts : K.ObsTimes, ∀ u w ε : ℝ,
        0 ≤ u → u ≤ w → w ≤ K.T → 0 < ε → ε ≤ ε₀ →
        K.cumulantVar r d ts ε ≤ C * (ε ^ 2) ^ (r - 1) ∧
        K.markedCumulantVar r d ts u w ε ≤ C * (ε ^ 2) ^ (r - 1) * ((w - u) + ε ^ A) := by
  sorry

theorem dhm_v4_connection_count_threshold
    (δ B κ m S : ℝ)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hκ : (3 / 20 : ℝ) < κ)
    (hm : 2 * (100000 + 100 / δ) * (1 + 2 * B) * κ < m)
    (hS : S ≤ (1 + 2 * B) * κ) :
    (6 / 5 : ℝ) < 8 * (1 + 2 * B) * κ ∧
    8 * (1 + 2 * B) * κ ≤ 10 * (1 + 2 * B) * κ - 2 * S ∧
    10 * (1 + 2 * B) * κ - 2 * S < δ * ((m / 2 - 100000 * S) / 10) - 2 * S := by
  sorry

theorem dhm_v4_gaussian_exponent_allocation
    (β L E_in E_out E_rem : ℝ)
    (hβ : 0 < β) (hL : 0 < L)
    (hOut : E_out ≤ E_in) (hRem : E_rem ≤ E_in) :
    0 < β / (80 * L) ∧
    (β / (80 * L)) * E_out + (β / (80 * L)) * E_rem ≤ (β / (40 * L)) * E_in := by
  sorry

theorem affine_time_shift_invariance
    (x_j x_k v_j v_k : Vec3) (t s t₀ u w : ℝ) (huw : u ≤ w) :
    add3 (sub3 x_j (smul3 s v_j)) (smul3 (t + s) v_j) = add3 x_j (smul3 t v_j) ∧
    sub3 (sub3 x_j (smul3 s v_j)) (sub3 x_k (smul3 s v_k)) =
      sub3 (sub3 x_j x_k) (smul3 s (sub3 v_j v_k)) ∧
    normSq3 (sub3 (add3 (sub3 x_j (smul3 s v_j)) (smul3 (t + s) v_j))
                  (add3 (sub3 x_k (smul3 s v_k)) (smul3 (t + s) v_k))) =
      normSq3 (sub3 (add3 x_j (smul3 t v_j)) (add3 x_k (smul3 t v_k))) ∧
    {τ : ℝ | u < t₀ + τ ∧ t₀ + τ ≤ w} = Set.Ioc (u - t₀) (w - t₀) ∧
    (w - t₀) - (u - t₀) = w - u := by
  sorry

theorem pair_speed_sum_bound
    (n : ℕ) (v : Fin n → Vec3) (P : ℝ)
    (hP : ∑ j : Fin n, normSq3 (v j) ≤ P) :
    (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (sub3 (v j) (v k)) else 0) ≤
      (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt P := by
  sorry

theorem fourth_moment_regime_bound
    (μ c₀ h : ℝ) (hμ : 0 < μ) (hc₀ : 0 < c₀) (hh : c₀ / μ ≤ h) :
    μ⁻¹ ^ 2 * (μ * h + (μ * h) ^ 2) ≤ (1 + c₀⁻¹) * h ^ 2 := by
  sorry

theorem discrepancy_centering_decay
    (η C_E C_p p : ℝ) (hη : 0 < η) (hCE : 0 ≤ C_E) (hCp : 0 ≤ C_p)
    (hp : (1 + η) / η < p)
    (P_E shift : ℝ → ℝ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hPE : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → 0 ≤ P_E ε ∧ P_E ε ≤ C_E * ε ^ (1 + η))
    (hSh : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      0 ≤ shift ε ∧ shift ε ≤ C_p * ε⁻¹ * (P_E ε) ^ (1 - 1 / p)) :
    Tendsto P_E (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto shift (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  sorry

/-! ### Section 3: Linearized Hard Spheres and Fluxes -/

theorem op_lem (O : CollisionOperatorSystem) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ v : Vec3, c₁ * weightM v ≤ O.collisionFreq v ∧ O.collisionFreq v ≤ c₂ * weightM v) ∧
    (∀ b : ℝ, 0 < b → b < 2 → O.CompactK b) ∧
    O.SelfAdjointOnL2M ∧
    (∀ h k : O.FormFn, O.dirichletForm h k = (1 / 4 : ℝ) * O.collisionFormIntegral h k) ∧
    (∀ h k : O.FormFn, O.dirichletForm h k = O.dirichletForm k h) ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ h : O.FormFn, c₀ * O.orthFormNormSq h ≤ O.dirichletForm h h) ∧
    (∀ b : ℝ, 0 < b → b ≤ 1 → ∃ M_b : ℝ, 0 < M_b ∧ O.FredholmInverseBound b M_b) ∧
    0 < O.viscosity ∧
    0 < O.diffusivity ∧
    (∀ i j k l : Fin 3,
      O.invPairing (fun v => tracelessStress v i j) (fun v => tracelessStress v k l) =
        O.viscosity * isotropicRank4 i j k l) ∧
    (∀ i j : Fin 3,
      O.invPairing (fun v => heatFluxMode v i) (fun v => heatFluxMode v j) =
        thermalHeatCapacity * O.diffusivity * kroneckerDelta i j) ∧
    (∀ i j k : Fin 3,
      O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0) := by
  sorry

theorem elastic_collision_invariants
    (v vStar ω : Vec3) (hω : normSq3 ω = 1) :
    add3 (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) = add3 v vStar ∧
    normSq3 (postCollisionV v vStar ω) + normSq3 (postCollisionVStar v vStar ω) =
      normSq3 v + normSq3 vStar ∧
    postCollisionV (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) ω = v ∧
    postCollisionVStar (postCollisionV v vStar ω) (postCollisionVStar v vStar ω) ω = vStar ∧
    ∀ α d : ℝ, ∀ b : Vec3,
      pairDiff (collisionInvariant α b d) v vStar ω = 0 := by
  sorry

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
        normSq3 u * kroneckerDelta i j + 2 * u i * u j) := by
  sorry

theorem bracket_eq_two_dirichlet_and_equilibrium_intensities
    (D : ℝ) (b w : Vec3) (d φ : ℝ) :
    (1 / 2 : ℝ) = 2 * (1 / 4 : ℝ) ∧
    (1 / thermalHeatCapacity = 2 / 5) ∧
    (2 * D / thermalHeatCapacity = 4 * D / 5) ∧
    gaussianExpect3D (fun v => (dot3 v b + energyMode v * d) * hydroTest w φ v) =
      dot3 b w + d * φ := by
  sorry

theorem invariant_flux_convection_identity
    (b u ψ : Vec3) (d θ : ℝ) (G : Fin 3 → Fin 3 → ℝ)
    (hDivFree : ∑ i : Fin 3, G i i = 0) :
    gaussianExpect3D (fun v =>
      (dot3 v b + energyMode v * d) *
      (dot3 v u + energyMode v * θ) *
      ((∑ i : Fin 3, ∑ j : Fin 3, tracelessStress v i j * G i j) +
        (∑ k : Fin 3, heatFluxMode v k * ψ k) / thermalHeatCapacity)) =
      (∑ i : Fin 3, ∑ j : Fin 3, (b i * u j + u i * b j) * G i j) +
      dot3 (add3 (smul3 θ b) (smul3 d u)) ψ := by
  sorry

/-! ### Section 4: Preparing a Moving Background -/

theorem bg_thm (B : BackgroundSystem) :
    ∃ C_Ts κ_star : ℝ, 0 < C_Ts ∧ 0 < κ_star ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        B.SolvesBoltzmann κ ∧
        B.RegularityInC0Hs κ ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ B.T → ∀ x v : Vec3,
          B.densityF κ t x v =
            unitMaxwellian v + κ * Real.sqrt (unitMaxwellian v) * B.perturbationG κ t x v ∧
          0 ≤ B.densityF κ t x v) ∧
        (∀ x v : Vec3,
          B.densityF κ 0 x v = unitMaxwellian v * secondOrderFactor κ (B.initAmplitude x v)) ∧
        B.strongErrorNorm κ ≤ C_Ts * κ := by
  sorry

theorem second_order_datum_positivity_and_collision_cancel
    (κ a₀ a aStar a' aStar' : ℝ)
    (hInv : a' + aStar' = a + aStar) :
    (1 / 2 : ℝ) ≤ secondOrderFactor κ a₀ ∧
    0 < secondOrderFactor κ a₀ ∧
    a' * aStar' - a * aStar = -((1 / 2 : ℝ) * (a' ^ 2 + aStar' ^ 2 - a ^ 2 - aStar ^ 2)) := by
  sorry

theorem background_bootstrap_closure
    (C κ Y : ℝ) (hC : 0 < C) (hκpos : 0 < κ) (hκ : κ ≤ (8 * C)⁻¹)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hBoot : Y ≤ C * κ + (1 / 4 : ℝ) * Y + C * κ * (Y + Y ^ 2)) :
    Y ≤ 2 * C * κ := by
  sorry

/-! ### Section 5: From Finite Clouds to the Whole-Space Fluctuation Field -/

theorem vol_prop (V : VolumeSystem) :
    (∀ R : ℝ, V.R₀ ≤ R → ∀ L : List V.InvariantTest, V.FixedRDiluteLimit R L) ∧
    (∀ L : List V.InvariantTest, V.VolumeLimitInD L) ∧
    (∀ t s : ℝ, 0 ≤ t → t ≤ V.T → 0 ≤ s → s ≤ V.T →
      ∀ h k : V.InvariantTest,
        V.wholeSpaceCov t h s k =
          V.initCovTerm t h s k +
          ∫ r in Set.Icc (0 : ℝ) (min t s),
            (1 / (2 * V.κ ^ 2)) * V.unscaledBracket r t h s k) := by
  sorry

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
      (C * T) ^ n / (n.factorial : ℝ) * (1 + Real.sqrt ((n : ℝ) / (b₁ - b₀))) ^ n) := by
  sorry

/-! ### Section 6: The Fluctuations on the Diffusive Time Scale -/

theorem flu_energy (F : FluidSystem) :
    ∃ δ C_T C_br κ_e : ℝ, 0 < δ ∧ 0 < C_T ∧ 0 < C_br ∧ 0 < κ_e ∧ κ_e ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_e →
        (∀ d : F.AdjointData,
          F.HasUniqueEnergySol δ κ d ∧
          F.solSupEnergy δ κ d + (κ ^ 2)⁻¹ * F.solIntDiss δ κ d ≤
            C_T * ((F.termHM1Sq d + δ * F.termQHvarpiSq d) +
              F.intSourcePR d + κ ^ 2 * F.intSourceQR d)) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ F.T → ∀ h : F.BracketTest,
          F.bracketVal κ s h ≤ C_br * (κ ^ 2)⁻¹ * F.qVvarpiSq h) ∧
        (∀ f : F.EnergyTest, F.fieldVarSup κ f ≤ C_T * (F.testHM1Sq f + δ * F.testQHvarpiSq f)) := by
  sorry

theorem flu_main_convergence (F : FluidSystem) :
    F.ConvergesInCH10ToNSF ∧
    (∀ L : F.SchwartzTestList, F.JointSchwartzConvergence L) ∧
    F.InitialAndFluxNoisesIndependent ∧
    F.limitInitVelIntensity = 1 ∧
    F.limitInitTempIntensity = 2 / 5 ∧
    (∀ i j k l : Fin 3, F.limitStressNoiseCov i j k l = 2 * F.ν * isotropicRank4 i j k l) ∧
    (∀ i j : Fin 3, F.limitHeatFluxNoiseCov i j = (4 * F.D / 5) * kroneckerDelta i j) := by
  sorry

theorem flu_main_coupling_rate (F : FluidSystem) :
    ∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        (∀ π : F.Coupling κ, c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ F.couplingError κ π) ∧
        (∃ π : F.Coupling κ, F.couplingError κ π ≤ C_T * κ * Real.sqrt (Real.log (1 / κ))) := by
  sorry

theorem sqrt_density_comparison_and_increment_matching
    (F M a C K κ ℓ T : ℝ)
    (hF : 0 ≤ F) (hM : 0 < M) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hκ : 0 < κ) (hT : 0 ≤ T)
    (hDiff : |Real.sqrt F - Real.sqrt M| * (Real.sqrt F + Real.sqrt M) ≤
      κ * M * |a| + C * κ ^ 2 * Real.sqrt M)
    (hPoly : |a| * M ^ (1 / 4 : ℝ) ≤ K) :
    |Real.sqrt F - Real.sqrt M| ≤ (2 * K + Real.sqrt (2 * C)) * κ * M ^ (1 / 4 : ℝ) ∧
    (0 ≤ ℓ → ℓ ≤ κ ^ 2 → ℓ / κ ≤ Real.sqrt ℓ) ∧
    (κ ^ 2 ≤ ℓ → ℓ ≤ T → ℓ + Real.sqrt ℓ + κ ≤ (2 + Real.sqrt T) * Real.sqrt ℓ) := by
  sorry

theorem hermite_series_summable :
    Summable (fun j : Fin 3 → ℕ =>
      hermiteWeight10 j * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ))) := by
  sorry

theorem coupling_lower_bound_core
    (T κ₁ c_bm C_rem C_kin : ℝ)
    (hT : 0 < T) (hκ₁ : 0 < κ₁) (hcbm : 0 < c_bm) (hCrem : 0 ≤ C_rem) (hCkin : 0 ≤ C_kin)
    (Coupling : ℝ → Type)
    (err : ∀ κ : ℝ, Coupling κ → ℝ)
    (ED_fl : ℝ → ℝ) (ED_kin : ℝ → ℝ → ℝ)
    (hTri : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ T →
      ∀ π : Coupling κ, ED_fl ℓ - ED_kin κ ℓ ≤ 2 * err κ π)
    (hMarg : ∀ κ ℓ : ℝ, 0 < κ → κ ≤ κ₁ → 0 < ℓ → ℓ ≤ κ ^ 2 → 4 * ℓ ≤ T →
      let m₀ : ℝ := (Nat.floor (T / ℓ) : ℝ)
      ED_fl ℓ ≥ (c_bm * Real.sqrt ℓ - C_rem * ℓ) * Real.sqrt (Real.log m₀) ∧
      ED_kin κ ℓ ≤ (C_kin * (ℓ / κ)) * Real.sqrt (Real.log m₀)) :
    ∃ c_T κ_star : ℝ, 0 < c_T ∧ 0 < κ_star ∧ κ_star ≤ κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        ∀ π : Coupling κ, c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ err κ π := by
  sorry

/-! ### Section 7: Giant Temperature Fluctuations in the Bulk -/

theorem bulk_main_transient (B : BulkSystem) :
    (∀ L : List B.Test, B.TransientPathConvergence L) ∧
    (∀ k : Vec3, normSq3 k ≠ 0 → ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      B.transientDensity k t s = transientExcessSpectrum B.D B.ν k B.g t s) ∧
    (∀ k : Vec3, ∀ c t s : ℝ, normSq3 k ≠ 0 → 0 ≤ t → 0 ≤ s →
      B.g = smul3 c k → B.transientDensity k t s = 0) := by
  sorry

theorem bulk_main_stationary (B : BulkSystem) :
    (∀ L : List B.Test, (∀ φ ∈ L, B.testIntegral φ = 0) → B.StationaryLimitMeanZero L) ∧
    (∀ k : Vec3, normSq3 k ≠ 0 →
      B.stationaryDensity B.g k = stationaryExcessSpectrum B.D B.ν k B.g) ∧
    (∀ k : Vec3, ∀ ω : ℝ, normSq3 k ≠ 0 →
      B.spaceTimeDensity B.g k ω = dynamicExcessSpectrum B.D B.ν k B.g ω) ∧
    (∀ k : Vec3, normSq3 k ≠ 0 →
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, B.spaceTimeDensity B.g k ω =
        B.stationaryDensity B.g k) ∧
    (∀ k : Vec3, normSq3 k ≠ 0 →
      B.stationaryDensity B.g (smul3 (1 / 2 : ℝ) k) =
        16 * B.stationaryDensity B.g k) := by
  sorry

theorem bulk_main_diagonal (B : BulkSystem) (α : ℝ) (hα : 0 ≤ α) :
    (∀ L : List B.Test, (∀ φ ∈ L, B.testIntegral φ = 0) → B.DiagonalStationaryLimit α L) ∧
    B.g_alpha 0 = B.g ∧
    (∀ k : Vec3, normSq3 k ≠ 0 →
      B.stationaryDensity (B.g_alpha α) k =
        stationaryExcessSpectrum B.D B.ν k (B.g_alpha α)) ∧
    (∀ k : Vec3, ∀ ω : ℝ, normSq3 k ≠ 0 →
      B.spaceTimeDensity (B.g_alpha α) k ω =
        dynamicExcessSpectrum B.D B.ν k (B.g_alpha α) ω) := by
  sorry

theorem bulk_growth (B : BulkSystem) :
    0 < B.C_g ∧
    (∀ φ : B.Test,
      Tendsto (fun t : ℝ => B.fullVariance φ t / Real.sqrt t) atTop
        (nhds (B.C_g * (B.testIntegral φ) ^ 2))) ∧
    (∀ φ : B.Test, B.testIntegral φ ≠ 0 →
      Tendsto (B.fullVariance φ) atTop atTop ∧ B.NoStationaryLaw φ) ∧
    (∀ L : List B.Test, B.JointParabolicPathLimit L) := by
  sorry

theorem bulk_equal_time_double_integral
    (D ν q : ℝ) (hD : 0 < D) (hν : 0 < ν) (hq : 0 < q) :
    stationaryEqualTimeKernel D ν q = (D * (D + ν) * q ^ 2)⁻¹ := by
  sorry

theorem bulk_dynamic_to_static_integral
    (D ν : ℝ) (k g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hk : normSq3 k ≠ 0) :
    (2 * Real.pi)⁻¹ * ∫ ω : ℝ, dynamicExcessSpectrum D ν k g ω =
      stationaryExcessSpectrum D ν k g := by
  sorry

theorem bulk_angular_and_wavelength_scaling
    (D ν : ℝ) (k g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hk : normSq3 k ≠ 0) :
    normSq3 (transverseProj k g) = normSq3 g - (dot3 k g) ^ 2 / normSq3 k ∧
    0 ≤ normSq3 (transverseProj k g) ∧
    (∀ c : ℝ, g = smul3 c k → stationaryExcessSpectrum D ν k g = 0) ∧
    (dot3 k g = 0 → normSq3 (transverseProj k g) = normSq3 g) ∧
    stationaryExcessSpectrum D ν (smul3 (1 / 2 : ℝ) k) g =
      16 * stationaryExcessSpectrum D ν k g ∧
    (∀ sinSq : ℝ, normSq3 k * sinSq / (normSq3 k) ^ 3 = sinSq / (normSq3 k) ^ 2) := by
  sorry

/-! ### Non-vacuity Consistency Witnesses -/

theorem interfaces_nonvacuous :
    Nonempty KineticSystem ∧
    Nonempty CollisionOperatorSystem ∧
    Nonempty BackgroundSystem ∧
    Nonempty VolumeSystem ∧
    Nonempty FluidSystem ∧
    Nonempty BulkSystem := by
  sorry

end HardSphereFluctuations
