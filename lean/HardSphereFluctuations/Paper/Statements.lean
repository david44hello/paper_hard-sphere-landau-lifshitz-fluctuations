-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Defs.CoreSpaces
public import HardSphereFluctuations.Defs.PaperInterfaces
import HardSphereFluctuations.Proofs.KineticAndVolume
import HardSphereFluctuations.Proofs.OperatorAndBackground
import HardSphereFluctuations.Proofs.FluidAndCoupling
import HardSphereFluctuations.Proofs.BulkSpectra
import HardSphereFluctuations.Proofs.Witnesses

@[expose] public section

namespace HardSphereFluctuations

open scoped BigOperators
open Filter Topology MeasureTheory

/-! ### Section 2: Kinetic Process on the Regular Boltzmann Lifespan -/

/-- Theorem 2.1: Joint path convergence of the centered hard-sphere fluctuation process
`ζ^ε(Ψ)` in `D([0, T], H)` with the Skorokhod `J_1` topology on any regular Boltzmann interval
in the whole-space OpenAI (September 23, 2026) setting, with joint covariances OpenAI (2.23) on
all admissible phase-space, velocity-moment, and scalar tests. -/
theorem kin_main (K : KineticSystem) :
    K.TrueConvergesInJ1 ∧
    ∀ t s : ℝ, 0 ≤ t → t ≤ K.T → 0 ≤ s → s ≤ K.T →
      ∀ φ ψ : K.AdmissibleTest, K.limitJointCov t φ s ψ = K.openAICov223 t φ s ψ :=
  Proofs.kin_main_proof K

/-- Lemma 2.2: Marked and unmarked factorial cumulant total variation bounds (2.3) on a short
interval `I = (u, w] ⊂ [0, T]` for `1 ≤ r ≤ 4`, real `d ≥ 0`, and `A > 0`, uniformly in
intervals and observation times. -/
theorem kin_mark (K : KineticSystem)
    (r : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (d A : ℝ) (hd : 0 ≤ d) (hA : 0 < A) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ ts : K.ObsTimes, ∀ u w ε : ℝ,
        0 ≤ u → u ≤ w → w ≤ K.T → 0 < ε → ε ≤ ε₀ →
        K.cumulantVar r d ts ε ≤ C * (ε ^ 2) ^ (r - 1) ∧
        K.markedCumulantVar r d ts u w ε ≤ C * (ε ^ 2) ^ (r - 1) * ((w - u) + ε ^ A) :=
  Proofs.kin_mark_proof K r hr1 hr4 d A hd hA

/-- Remark 2.3(1): Deng-Hani-Ma version 4 (15.8) connection-count revision and enlarged
auxiliary threshold `R₀^{aux} = 2 (10^5 + 100/δ)(1 + 2B)` preserving the discrepancy gain
`> 6/5` in OpenAI Proposition 7.5(iv) and Lemma 7.8. -/
theorem dhm_v4_connection_count_threshold
    (δ B κ m S : ℝ)
    (hδ : 0 < δ) (hB : 0 ≤ B) (hκ : (3 / 20 : ℝ) < κ)
    (hm : 2 * (100000 + 100 / δ) * (1 + 2 * B) * κ < m)
    (hS : S ≤ (1 + 2 * B) * κ) :
    (6 / 5 : ℝ) < 8 * (1 + 2 * B) * κ ∧
    8 * (1 + 2 * B) * κ ≤ 10 * (1 + 2 * B) * κ - 2 * S ∧
    10 * (1 + 2 * B) * κ - 2 * S < δ * ((m / 2 - 100000 * S) / 10) - 2 * S :=
  Proofs.dhm_v4_connection_count_threshold_proof δ B κ m S hδ hB hκ hm hS

/-- Remark 2.3(2): Deng-Hani-Ma version 4 (14.29) Gaussian exponent allocation at a fixed root,
retaining `β/(80L) > 0` for both marked output and remainder input with combined cost at most
`β/(40L)` times total incoming energy by energy conservation. -/
theorem dhm_v4_gaussian_exponent_allocation
    (β L E_in E_out E_rem : ℝ)
    (hβ : 0 < β) (hL : 0 < L)
    (hOut : E_out ≤ E_in) (hRem : E_rem ≤ E_in) :
    0 < β / (80 * L) ∧
    (β / (80 * L)) * E_out + (β / (80 * L)) * E_rem ≤ (β / (40 * L)) * E_in :=
  Proofs.dhm_v4_gaussian_exponent_allocation_proof β L E_in E_out E_rem hβ hL hOut hRem

/-- Section 2.1 (2.5): Common time-shift invariance of affine straight flights, relative initial
intercept translation `y_{jk} ↦ y_{jk} - s(v_j - v_k)`, contact-distance preservation, and
chord length `w - u`. -/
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

/-- Section 2.1: Pair-speed Cauchy-Schwarz bound `∑_{j < k} |v_j - v_k| ≤ n^{3/2} √P`
for `∑_j |v_j|² ≤ P`. -/
theorem pair_speed_sum_bound
    (n : ℕ) (v : Fin n → Vec3) (P : ℝ)
    (hP : ∑ j : Fin n, normSq3 (v j) ≤ P) :
    (∑ j : Fin n, ∑ k : Fin n, if j < k then norm3 (sub3 (v j) (v k)) else 0) ≤
      (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt P :=
  Proofs.pair_speed_sum_bound_proof n v P hP

/-- Section 2.2 (2.7): Fourth-moment increment scaling `μ^{-2}(μ h + (μ h)^2) ≤ (1 + c₀^{-1}) h^2`
for `h ≥ c₀ / μ`. -/
theorem fourth_moment_regime_bound
    (μ c₀ h : ℝ) (hμ : 0 < μ) (hc₀ : 0 < c₀) (hh : c₀ / μ ≤ h) :
    μ⁻¹ ^ 2 * (μ * h + (μ * h) ^ 2) ≤ (1 + c₀⁻¹) * h ^ 2 :=
  Proofs.fourth_moment_regime_bound_proof μ c₀ h hμ hc₀ hh

/-- Section 2.2: Exact-centering discrepancy decay `ε^{-1} P(E_ε)^{1 - 1/p} → 0` as `ε ↓ 0`
when `P(E_ε) ≤ C_E ε^{1 + η}` and `p > (1 + η) / η`. -/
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

/-- Lemma 3.1: Properties of the linearized hard-sphere operator `L = λ - K` (frequency
comparability, compactness on `L²(M^b)`, self-adjointness and quarter collision-form identity
`⟨h, L k⟩ = (1/4) ∫ B M M_* Δh Δk`, spectral gap on `L²(M)`, Fredholm inverse bound on
`L²(M^b)`), strict positivity of `ν` and `D` in (3.1), and isotropic tensor contractions (3.2)
with parity vanishing `⟨A_{ij}, L^{-1} J_k⟩ = 0` deduced from reflection invariance. -/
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
      O.invPairing (fun v => tracelessStress v i j) (fun v => heatFluxMode v k) = 0) :=
  Proofs.op_lem_proof O

/-- Section 3: Elastic hard-sphere momentum and energy conservation, involution, and vanishing
of `Δh` on the collision invariant space `N = span{1, v₁, v₂, v₃, e}`. -/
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

/-- Sections 3 and 4: Exact three-dimensional unit-Maxwellian moments `⟨1⟩ = 1`, `⟨e⟩ = -1`,
`⟨e²⟩ = 5/2`, `⟨v_i v_j e⟩ = 0`, `⟨v_i v_j e²⟩ = (5/2) δ_{ij}`, and
`⟨v_i v_j (u · v)²⟩ = |u|² δ_{ij} + 2 u_i u_j`. -/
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

/-- Sections 3 and 6: Fluctuation-dissipation factor `2` (`1/2 = 2 * 1/4`), equilibrium thermal
variance `1/c = 2/5`, thermal flux intensity `2D/c = 4D/5`, and duality
`⟨(v · b + e d) H(w, φ)⟩ = b · w + d φ`. -/
theorem bracket_eq_two_dirichlet_and_equilibrium_intensities
    (D : ℝ) (b w : Vec3) (d φ : ℝ) :
    (1 / 2 : ℝ) = 2 * (1 / 4 : ℝ) ∧
    (1 / thermalHeatCapacity = 2 / 5) ∧
    (2 * D / thermalHeatCapacity = 4 * D / 5) ∧
    gaussianExpect3D (fun v => (dot3 v b + energyMode v * d) * hydroTest w φ v) =
      dot3 b w + d * φ :=
  Proofs.bracket_eq_two_dirichlet_and_equilibrium_intensities_proof D b w d φ

/-- Section 6.2 (6.13): Exact hydrodynamic convection identity
`⟨r a T_v h₀⟩ = (b ⊗ u + u ⊗ b) : ∇w + (θ b + d u) · ∇φ` for divergence-free `∇w`. -/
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

/-! ### Section 4: Preparing a Moving Background -/

/-- Theorem 4.1: Existence, nonnegativity, perturbation decomposition `F_κ = M + κ √M g_κ`,
initial datum match (4.3), strong weighted `O(κ)` approximation (4.4), and
`C([0, T], C_0(ℝ³_v, H^s_x))` regularity of the moving Boltzmann background. -/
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
        B.strongErrorNorm κ ≤ C_Ts * κ :=
  Proofs.bg_thm_proof B

/-- Section 4 (4.3): Strict positivity `1 + κ a₀ + (1/2) κ² a₀² ≥ 1/2 > 0` of the second-order
initial background factor and exact quadratic collision cancellation
`a' a_*' - a a_* = -(1/2) Δ(a²)` for collision-invariant `a`. -/
theorem second_order_datum_positivity_and_collision_cancel
    (κ a₀ a aStar a' aStar' : ℝ)
    (hInv : a' + aStar' = a + aStar) :
    (1 / 2 : ℝ) ≤ secondOrderFactor κ a₀ ∧
    0 < secondOrderFactor κ a₀ ∧
    a' * aStar' - a * aStar = -((1 / 2 : ℝ) * (a' ^ 2 + aStar' ^ 2 - a ^ 2 - aStar ^ 2)) :=
  Proofs.second_order_datum_positivity_and_collision_cancel_proof κ a₀ a aStar a' aStar' hInv

/-- Section 4: Bootstrap closure `Y_* ≤ C κ + (1/4) Y_* + C κ (Y_* + Y_*²) ⇒ Y_* ≤ 2 C κ`
for `0 ≤ Y_* ≤ 1` and `0 < κ ≤ (8 C)^{-1}`. -/
theorem background_bootstrap_closure
    (C κ Y : ℝ) (hC : 0 < C) (hκpos : 0 < κ) (hκ : κ ≤ (8 * C)⁻¹)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hBoot : Y ≤ C * κ + (1 / 4 : ℝ) * Y + C * κ * (Y + Y ^ 2)) :
    Y ≤ 2 * C * κ :=
  Proofs.background_bootstrap_closure_proof C κ Y hC hκpos hκ hY0 hY1 hBoot

/-! ### Section 5: From Finite Clouds to the Whole-Space Fluctuation Field -/

/-- Proposition 5.1: Both iterated limits (`d ↓ 0` at fixed large `R` and `R → ∞`) in `D([0, T])`
jointly on any finite list of smooth `1, v, |v|^2` tests (including `v · w + e φ / c`), yielding
continuous centered Gaussian whole-space processes `Z^κ(h)` with explicit mild covariance (5.2). -/
theorem vol_prop (V : VolumeSystem) :
    (∀ R : ℝ, V.R₀ ≤ R → ∀ L : List V.InvariantTest, V.FixedRDiluteLimit R L) ∧
    (∀ L : List V.InvariantTest, V.VolumeLimitInD L) ∧
    (∀ t s : ℝ, 0 ≤ t → t ≤ V.T → 0 ≤ s → s ≤ V.T →
      ∀ h k : V.InvariantTest,
        V.wholeSpaceCov t h s k =
          V.initCovTerm t h s k +
          ∫ r in Set.Icc (0 : ℝ) (min t s),
            (1 / (2 * V.κ ^ 2)) * V.unscaledBracket r t h s k) :=
  Proofs.vol_prop_proof V

/-- Section 5: Exact finite-cloud rescaling identities (`μ = η m_R`, bracket prefactor `κ^{-2}`)
and summability of the mild-adjoint series majorant `∑ (C T)^n / n! * (1 + √(n / (b₁ - b₀)))^n`. -/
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

/-! ### Section 6: The Fluctuations on the Diffusive Time Scale -/

/-- Lemma 6.2: Explicit two-weight adjoint energy estimate (6.8) with both `H_M^1` and `δ H_ϖ`
weights and projected/complementary source powers, unique energy solution, time-indexed bracket
bound for `h ∈ V_ϖ`, and uniform field variance bound (6.9) for `f ∈ X`. -/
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
        (∀ f : F.EnergyTest, F.fieldVarSup κ f ≤ C_T * (F.testHM1Sq f + δ * F.testQHvarpiSq f)) :=
  Proofs.flu_energy_proof F

/-- Theorem 6.1(a): Convergence in law of `Y^κ = (U^κ, Θ^κ)` in `C([0, T], H_{-10})` (hence
jointly on every finite list of Schwartz tests) as `κ ↓ 0` to the centered Gaussian Landau-Lifshitz
Navier-Stokes-Fourier solution `Y = (U, Θ)` of (6.3)-(6.4), with independent initial white noises
(intensities `1` and `2/5`) and independent space-time flux noises `S` (`2 ν isotropicRank4`)
and `J` (`(4 D / 5) δ_{ij}`). -/
theorem flu_main_convergence (F : FluidSystem) :
    F.ConvergesInCH10ToNSF ∧
    (∀ L : F.SchwartzTestList, F.JointSchwartzConvergence L) ∧
    F.InitialAndFluxNoisesIndependent ∧
    F.limitInitVelIntensity = 1 ∧
    F.limitInitTempIntensity = 2 / 5 ∧
    (∀ i j k l : Fin 3, F.limitStressNoiseCov i j k l = 2 * F.ν * isotropicRank4 i j k l) ∧
    (∀ i j : Fin 3, F.limitHeatFluxNoiseCov i j = (4 * F.D / 5) * kroneckerDelta i j) :=
  Proofs.flu_main_convergence_proof F

/-- Theorem 6.1(b): Sharp order `κ √(log(1/κ))` for the optimal root mean square uniform path
coupling error (6.5) in `H_{-10}` over all (not necessarily Gaussian) couplings, deducing the
upper bound from Hermite series summation and the lower bound from short-time marginals. -/
theorem flu_main_coupling_rate (F : FluidSystem) :
    ∃ c_T C_T κ_star : ℝ, 0 < c_T ∧ 0 < C_T ∧ 0 < κ_star ∧ κ_star ≤ F.κ₁ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ_star →
        (∀ π : F.Coupling κ, c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ F.couplingError κ π) ∧
        (∃ π : F.Coupling κ, F.couplingError κ π ≤ C_T * κ * Real.sqrt (Real.log (1 / κ))) :=
  Proofs.flu_main_coupling_rate_proof F

/-- Sections 6.4 and 6.5: Square-root density comparison `|√F - √M| ≤ C' κ M^{1/4}` and
short/long increment matching across `ℓ ≤ κ²` and `ℓ ≥ κ²`. -/
theorem sqrt_density_comparison_and_increment_matching
    (F M a C K κ ℓ T : ℝ)
    (hF : 0 ≤ F) (hM : 0 < M) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hκ : 0 < κ) (hT : 0 ≤ T)
    (hDiff : |Real.sqrt F - Real.sqrt M| * (Real.sqrt F + Real.sqrt M) ≤
      κ * M * |a| + C * κ ^ 2 * Real.sqrt M)
    (hPoly : |a| * M ^ (1 / 4 : ℝ) ≤ K) :
    |Real.sqrt F - Real.sqrt M| ≤ (2 * K + Real.sqrt (2 * C)) * κ * M ^ (1 / 4 : ℝ) ∧
    (0 ≤ ℓ → ℓ ≤ κ ^ 2 → ℓ / κ ≤ Real.sqrt ℓ) ∧
    (κ ^ 2 ≤ ℓ → ℓ ≤ T → ℓ + Real.sqrt ℓ + κ ≤ (2 + Real.sqrt T) * Real.sqrt ℓ) :=
  Proofs.sqrt_density_comparison_and_increment_matching_proof F M a C K κ ℓ T hF hM hC hK hκ hT hDiff hPoly

/-- Section 6.5: Three-dimensional Hermite weight summability
`∑_{j ∈ ℕ₀³} (1 + |j|)^{-10} (1 + |j|)^5 < ∞` closing the `H_{-10}` upper coupling bound. -/
theorem hermite_series_summable :
    Summable (fun j : Fin 3 → ℕ =>
      hermiteWeight10 j * ((1 + ((j 0 + j 1 + j 2 : ℕ) : ℝ)) ^ (5 : ℕ))) :=
  Proofs.hermite_series_summable_proof

/-- Section 6.5: Unconditional sharp coupling lower-bound deduction `c_T κ √(log(1/κ))` over
arbitrary (possibly non-Gaussian) couplings from short-time marginal increment bounds. -/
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
        ∀ π : Coupling κ, c_T * κ * Real.sqrt (Real.log (1 / κ)) ≤ err κ π :=
  Proofs.coupling_lower_bound_core_proof T κ₁ c_bm C_rem C_kin hT hκ₁ hcbm hCrem hCkin Coupling err ED_fl ED_kin hTri hMarg

/-! ### Section 7: Giant Temperature Fluctuations in the Bulk -/

/-- Theorem 7.1(a): Transient bulk limit as `R₀ → ∞` on every finite list of Schwartz tests,
with excess temperature spectral density (7.1) at every `k ≠ 0`, vanishing along `k ∥ g`. -/
theorem bulk_main_transient (B : BulkSystem) :
    (∀ L : List B.Test, B.TransientPathConvergence L) ∧
    (∀ k : Vec3, normSq3 k ≠ 0 → ∀ t s : ℝ, 0 ≤ t → 0 ≤ s →
      B.transientDensity k t s = transientExcessSpectrum B.D B.ν k B.g t s) ∧
    (∀ k : Vec3, ∀ c t s : ℝ, normSq3 k ≠ 0 → 0 ≤ t → 0 ≤ s →
      B.g = smul3 c k → B.transientDensity k t s = 0) :=
  Proofs.bulk_main_transient_proof B

/-- Theorem 7.1(b): Stationary late-time bulk limit on mean-zero tests with excess equal-time and
space-time spectral densities (7.2) at every `k ≠ 0`, exact dynamic-to-static frequency
integration (for all `D > 0, ν > 0` including `D = ν`), and factor-16 wavelength doubling. -/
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
        16 * B.stationaryDensity B.g k) :=
  Proofs.bulk_main_stationary_proof B

/-- Theorem 7.1(c): Simultaneous late-time stationary bulk limit on mean-zero tests along
`R₀, t₀ → ∞` with `t₀ / R₀² → α ∈ [0, ∞)` and diffusive-age gradient `g_α` (`g_0 = g`,
allowing `g_α = 0` at finite `α > 0`). -/
theorem bulk_main_diagonal (B : BulkSystem) (α : ℝ) (hα : 0 ≤ α) :
    (∀ L : List B.Test, (∀ φ ∈ L, B.testIntegral φ = 0) → B.DiagonalStationaryLimit α L) ∧
    B.g_alpha 0 = B.g ∧
    (∀ k : Vec3, normSq3 k ≠ 0 →
      B.stationaryDensity (B.g_alpha α) k =
        stationaryExcessSpectrum B.D B.ν k (B.g_alpha α)) ∧
    (∀ k : Vec3, ∀ ω : ℝ, normSq3 k ≠ 0 →
      B.spaceTimeDensity (B.g_alpha α) k ω =
        dynamicExcessSpectrum B.D B.ν k (B.g_alpha α) ω) :=
  Proofs.bulk_main_diagonal_proof B α hα

/-- Corollary 7.2: Asymptotic variance growth `Var(Θ_t(φ)) / √t → C_g (∫ φ)²` (`0 < C_g < ∞`),
forcing unbounded variance and non-existence of a stationary thermal law whenever `∫ φ ≠ 0`,
together with the joint parabolic path limit `A₀^{-1/4} Θ_{A₀ t}(φ) → -(∫ φ) ∫_0^t U_{t-r}(g p_{Dr}) dr`
quantified over every finite list of Schwartz tests (including mixed and integral-zero lists). -/
theorem bulk_growth (B : BulkSystem) :
    0 < B.C_g ∧
    (∀ φ : B.Test,
      Tendsto (fun t : ℝ => B.fullVariance φ t / Real.sqrt t) atTop
        (nhds (B.C_g * (B.testIntegral φ) ^ 2))) ∧
    (∀ φ : B.Test, B.testIntegral φ ≠ 0 →
      Tendsto (B.fullVariance φ) atTop atTop ∧ B.NoStationaryLaw φ) ∧
    (∀ L : List B.Test, B.JointParabolicPathLimit L) :=
  Proofs.bulk_growth_proof B

/-- Section 7 (7.1)-(7.2): Exact equal-time double integral
`∫_0^∞ ∫_0^∞ exp(-D q (r + r') - ν q |r - r'|) dr' dr = (D (D + ν) q²)^{-1}` for all
`D > 0`, `ν > 0`, `q > 0` (including `D = ν`). -/
theorem bulk_equal_time_double_integral
    (D ν q : ℝ) (hD : 0 < D) (hν : 0 < ν) (hq : 0 < q) :
    stationaryEqualTimeKernel D ν q = (D * (D + ν) * q ^ 2)⁻¹ :=
  Proofs.bulk_equal_time_double_integral_proof D ν q hD hν hq

/-- Section 7 (7.2): Exact dynamic-to-static frequency integral
`(2π)^{-1} ∫_{-∞}^∞ S^{ex}(k, ω) dω = S^{ex}(k)` for all `D > 0`, `ν > 0`, `k ≠ 0`
(including `D = ν`). -/
theorem bulk_dynamic_to_static_integral
    (D ν : ℝ) (k g : Vec3) (hD : 0 < D) (hν : 0 < ν) (hk : normSq3 k ≠ 0) :
    (2 * Real.pi)⁻¹ * ∫ ω : ℝ, dynamicExcessSpectrum D ν k g ω =
      stationaryExcessSpectrum D ν k g :=
  Proofs.bulk_dynamic_to_static_integral_proof D ν k g hD hν hk

/-- Section 7 and Remark 7.3: Transverse angular projection `|P_k g|² = |g|² - (k · g)² / |k|²`,
vanishing parallel to `g`, maximization transverse to `g`, factor-16 wavelength doubling, and
Ortiz de Zarate-Sengers `|k|² sin² θ / |k|⁶ = sin² θ / |k|⁴` normalization. -/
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

/-! ### Non-vacuity Consistency Witnesses -/

/-- Abstract consistency witnesses confirming every paper interface structure is inhabited
(establishes logical non-vacuity of the interfaces only, not physical realization). -/
theorem interfaces_nonvacuous :
    Nonempty KineticSystem ∧
    Nonempty CollisionOperatorSystem ∧
    Nonempty BackgroundSystem ∧
    Nonempty VolumeSystem ∧
    Nonempty FluidSystem ∧
    Nonempty BulkSystem :=
  Proofs.interfaces_nonvacuous_proof

end HardSphereFluctuations
