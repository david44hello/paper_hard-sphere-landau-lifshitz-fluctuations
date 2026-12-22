# What to Read

This is a guide to the Lean 4 formalization of *Newtonian Hard Spheres Generate Landau–Lifshitz Fluid Noise and Giant Temperature Fluctuations*. It says which file holds what, what is proved without outside results, what is proved from published results, and how the library is checked.

To check the six theorems that `lake comparator` compares, read `RegistryChallenge.lean`. It contains everything that their statements use. To check all main theorems, read their statements in `Paper/` and the definitions in `Defs/` that the statements use. The statements also use the definitions in `Lemma62/AdjointCommon.lean`. Everything else in `Lemma62/` and all of `Proofs/` is proof, and Lean checks it.

## Directory Map

- `HardSphereFluctuations/Defs/` — Definitions:
  - `CoreSpaces.lean`: the space `ℝ³`, the elastic collision of hard spheres, the unit Maxwellian `M(v)`, the energy mode `e(v) = (|v|² - 5)/2`, the heat capacity `c = 5/2`, the collision frequency `λ(v) = π ∫ |v - v_*| M(v_*) dv_*`, the traceless stress `A_{ij}`, the heat flux `J_i`, the hydrodynamic test `H(w, φ)`, the Hermite weight `(1 + |j|)^{-10}`, the largest increment `maxAbsInc`, the gradient after the heat flow `heatEvolvedGrad`, the equilibrium variance as a Fourier integral `eqVarianceFourier`, the spectra of Section 7 (`P_k g`, the density (7.1), the two densities (7.2), `bulkVarianceConstant`, `excessVarianceFourier`), and the probability of an interval under a centered Gaussian law `centeredGaussianBallProb`.
  - `AnalysisCore.lean`: `BanachSpaceR`, the space `L²(ℝ³)` (`L2Vec3 := Lp ℝ 2 volume`), the orthonormal basis `invBasis` of the collision invariants, `tempCoord := 3`, `HermiteState4`, `HermitePath4`, `hermiteNormNeg10Sq`, `hermiteDistNeg10`, `ContinuousOnH10`, `stdNormalTailConst`, `stdNormalMaxExpect`, the Carleman kernel (3.3) `carlemanKernel` with its truncation to a ball of velocities and the rest, `gradScalar3D`, `heatKernel3D`, `phiRescaled3D`, `heatConv3D`, `UnitSphere3`, `sphereMeasure3`, `collisionMeasure3`, `collisionDirichletIntegrand`, `fourierTransform3D`, and `laplacian3D`.
  - `KineticInterfaces.lean`: the record `KineticSystem` (Section 2).
  - `OperatorBackgroundInterfaces.lean`: the record `CollisionOperatorSystem` (Section 3).
  - `Sobolev.lean`: the space `H^s(ℝ³)` of real functions (`Hs`), given by the Fourier transform, and the value of an element at a point (`Hs.eval`).
  - `Background.lean`: the hard-sphere collision integral, classical solutions of the Boltzmann equation (4.1), the viscosity and the heat diffusivity (3.1) of the gas, and strong solutions of the fluid system (4.2).
  - `Cutoff.lean`: the spatial cutoff `ρ_R` of Section 5, and the properties of the background that its comparison uses.
  - `KineticField.lean`: the backward evolution as the explicit free-flight series, the covariance (5.2), and the kinetic field `Z^κ` (`IsKineticField`).
  - `EnergySolution.lean`: the norms of Lemma 6.2 with values in `[0, ∞]`, and energy solutions of the adjoint equation.
  - `KineticBackground.lean`: the hypotheses `LionsTripleInput` and `IsTheorem41Background`. Both are proved: the first by `lions_triple_input` in `Proofs/LionsTheorem.lean`, the second by `fluctuation_background` for the solution of Theorem 4.1.
  - `FluctuatingFluid.lean`: the objects of Theorem 6.1 for a background `(u, θ)` that may move: the tests `H(ℙ w, φ)`, the backward equations (6.12)–(6.13), the covariance of the Gaussian solution of (6.3)–(6.4), the space `𝓗₋₁₀` with the norm (6.2), paths in this space, and the optimal coupling error.
  - `PathSpace.lean`: the space `D([0, T], E)` with the Skorokhod `J₁` topology.
  - `KineticSpace.lean`: the Hilbert space `𝓗 = H⁻⁵(ℝ⁶) ⊕ H⁻³(ℝ³)⁵ ⊕ ℝᵇ` of Theorem 2.1, the Dirac masses in it, the tests (2.2) and the observable `Ψ`.
  - `HardSphereGas.lean`: the grand-canonical law (2.1), the motion of the spheres, the pasted dynamics, the centered field `ζ^ε`, the assumption on the Boltzmann solution, the covariance (2.23) of [O], and the records and factorial cumulants of Lemma 2.2.
  - `HardSphereInputs.lean` and `ExpansionInputs.lean`: the 13 published results that Theorem 2.1, Lemma 2.2 and Proposition 5.1 take as hypotheses, and the objects of the collision expansion that the second file needs.
  - `CollisionDiagram.lean`: diagrams of collision histories, used in `ExpansionInputs.lean`.
  - `VolumeLimit.lean`: the law (5.1) of a finite cloud, its field, the tests of Proposition 5.1, and the rescaling to the units of Section 2.
  - `FluidBulkInterfaces.lean`: the records `VolumeSystem` (Section 5) and `FluidSystem` (Section 6), the couplings `IsIncrementCoupling` and `IsPathCoupling`, the covariance `eqGroundTempCov` (Section 6), and the covariances of Section 7: `bulkTwoTimeCov`, `eqCrossCovFourier`, `excessCrossCovFourier`, `heatEvolvedGradAt`, `transverseProjC`, `solenoidalVelCrossCov` and `velTempMixedCrossCov`.
  - `RestFluid.lean`: the Gaussian solution of (6.3)–(6.4) for `u = 0` and `θ(s) = e^{D s Δ} θ₀`, defined with the backward tests of (6.12)–(6.13), and the covariances of the limit fields in Theorem 7.1 and Corollary 7.2.
  - `PaperInterfaces.lean`: imports the files with the four records and has no definitions of its own.
- `HardSphereFluctuations/Paper/KineticTheorem.lean` — Theorem 2.1 and Lemma 2.2 for the hard-sphere gas (4 theorems).
- `HardSphereFluctuations/Paper/KineticCovariance.lean` — The series and integrals in the covariance of Theorem 2.1 converge (3 theorems).
- `HardSphereFluctuations/Paper/VolumeTheorem.lean` — Proposition 5.1 for the hard-sphere gas (5 theorems).
- `HardSphereFluctuations/Paper/BackgroundTheorem.lean` — Theorem 4.1 for the hard-sphere Boltzmann equation (4 theorems).
- `HardSphereFluctuations/Paper/FluctuationTheorem.lean` — Theorem 6.1, the existence of its fields, and checks of its definitions (9 theorems).
- `HardSphereFluctuations/Paper/FluidLimit.lean` — Proposition 5.1 and Theorem 6.1 in one statement, the gas at rest, and the thermal variance at equilibrium (5 theorems).
- `HardSphereFluctuations/Paper/EnergyComplete.lean` — Lemma 6.2, the existence of the kinetic field, and Lemma 6.2 for the solution of Theorem 4.1, without an outside input (3 theorems).
- `HardSphereFluctuations/Paper/EnergyTheorem.lean` and `EnergyForBackground.lean` — The same three statements with Lions' theorem as a hypothesis (3 theorems).
- `HardSphereFluctuations/Paper/FluctuationBackground.lean` — The background of Section 6 with (6.1) (1 theorem).
- `HardSphereFluctuations/Paper/CutoffBackground.lean` — The spatial cutoff at fixed `κ`, the first step of the proof of Proposition 5.1 (4 theorems).
- `HardSphereFluctuations/Paper/BulkTheorems.lean` — Theorem 7.1 and Corollary 7.2 for the Gaussian solution (11 theorems).
- `HardSphereFluctuations/Paper/HardSphereBulk.lean` — Two statements of Section 7 for the coefficients of the hard-sphere gas (2 theorems).
- `HardSphereFluctuations/Lemma62/` — The proof of Lemma 6.2. `AdjointCommon.lean` also holds definitions that its statement uses: the weights, the projections, the bracket (6.7), and the structure behind `LionsTripleInput`. The proof of Theorem 4.1 uses some of these modules.
- `HardSphereFluctuations/Paper/Statements.lean` — The other 97 theorems of `CLAIM_MAP.tsv`.
- `HardSphereFluctuations/Proofs/` — Proofs. The folder `Kinetic/` belongs to `KineticTheorem.lean` and `KineticCovariance.lean`, the folder `Volume/` to `VolumeTheorem.lean`, the folder `FluidLimit/` to `FluidLimit.lean`, the folder `Background/` to `BackgroundTheorem.lean`, the folder `Fluctuation/` to `FluctuationTheorem.lean`, the folder `Cutoff/` to `CutoffBackground.lean`, and the folder `BulkField/` to `BulkTheorems.lean`. `LionsTheorem.lean` with the folder `LionsTheorem/` proves Lions' existence theorem. The other modules (`CarlemanAndSpeed.lean`, `CarlemanCompact.lean`, `KineticAndVolume.lean`, `OperatorAndBackground.lean`, `CollisionInvariantsAndOperators.lean`, `ConcreteCollisionSystem.lean`, `CarlemanCollisionIdentity.lean`, `ConcreteCollisionRealization.lean`, `GaussianCoupling.lean`, `FluidAndCoupling.lean`, `GaussianPathRealization.lean`, `EquilibriumGroundMode.lean`, `EquilibriumFluidField.lean`, `BulkHeatAndPath.lean`, `BulkSpectra.lean`, `BulkSpatialFourier.lean`, `BulkGaussianResponse.lean`, `BulkFiniteScaleField.lean`, `BulkVelocityHeatIntegral.lean`, `Witnesses.lean`) belong to `Statements.lean`.
- `CLAIM_MAP.tsv`, `AUDIT.md`, `AUDIT_NOTES.md`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS` — The claim map, the axiom reports of Lean (written by `scripts/audit.py`), notes on scope, a file that prints the statements and the axioms of `particles_to_fluid` and of the theorems in the table "The nine main theorems" of `README.md`, and checksums of the definitions and statements.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `formalization.yaml` — Six theorems with all their definitions in one file that imports only Mathlib, the file that takes their proofs from the library, the configuration for `lake comparator`, and the description for the registry.

## Theorem 2.1 and Lemma 2.2 (7 Theorems)

The gas is a random number of hard spheres of diameter `ε` with the law (2.1). A motion (`IsSphereMotion`) is free flight with an elastic collision at each incoming contact that the collision rule accepts. The rule of the hard spheres accepts every incoming contact, and the rule of the pasted motion rejects some. The velocities at a collision time are the outgoing ones.

- `kinetic_process_limit` (Theorem 2.1): the law (2.1) is a probability law, the paths of `ζ^ε(Ψ)` lie almost surely in `D([0, T], 𝓗)`, and they converge in law to a centered Gaussian process with continuous paths, along every sequence `ε → 0`. The covariance is (2.23) of [O], tested with all of `H⁵(ℝ⁶) ⊕ H³(ℝ³)⁵ ⊕ ℝᵇ`.
- `marked_cumulant_bounds` (Lemma 2.2): the bounds (2.3) for `1 ≤ r ≤ 4`, all `d ≥ 0` and `A > 0`, and small `ε`. The constants depend on neither the interval nor the observation times. The words "`Γ` large and then `L` large" are `∀ᶠ Γ in atTop, ∀ᶠ L in atTop`.
- `kineticObservable_apply`: how `Ψ(z)` acts on a test.
- `kineticObservable_sum_integrable`: the expectation in the field `ζ^ε(Ψ)` exists.

The covariance (2.23) contains the series of the backward evolution and several integrals. A series or an integral that does not converge is 0 in Lean. Three theorems in `Paper/KineticCovariance.lean` prove that all of them converge for the tests of Theorem 2.1. Here `β` is the exponent in the regularity assumption `IsRegularBoltzmannFlow`.

- `kineticTestFn_isGrowthTest`: the tests of Theorem 2.1 lie in the space `E⁰_a` of [O, (2.18)] for every `a > 0`.
- `backwardEvolution_converges`: for tests in `E⁰_a` with `0 ≤ a < β` the integrals and the series in the backward evolution converge at every point.
- `fluctuationCov_integrable`: for tests in `E⁰_a` with `0 ≤ a < β / 2` the integrals in (2.23) converge. It takes the published result `KineticEnvelope`, as Theorem 2.1 does.

The hypothesis `IsRegularBoltzmannFlow` is the regularity assumption of the paper. The other hypotheses are published results. `README.md` lists them with their sources.

## Proposition 5.1 (5 Theorems)

The gas is the finite cloud (5.1) of spheres of diameter `d`. It moves up to the physical time `t / κ`. The background is the solution of Theorem 4.1 for a strong solution of the fluid system (4.2).

- `volume_limit` (Proposition 5.1): the solutions `F_R` for the data `ρ_R F(0)`, the limit `d → 0` at fixed `R ≥ R₀` in `D([0, T])`, and the limit `R → ∞`, jointly for every finite list of tests. The covariances of the limits are (5.2) for `F_R` and for `F`. The published results are the 13 of Theorem 2.1.
- `hydroTest_isInvariantTest`: the tests `v · w + e φ / c` are among the tests of the proposition.
- `volume_limit_isKineticField`: the limit is the kinetic field `Z^κ` of Lemma 6.2 and Theorem 6.1.
- `cloud_rescaling`: the law (5.1) and its field in the units of Section 2.
- `cloudSum_integrable`: the expectation in the field of the cloud exists.

The paragraph of the paper after the proof of Proposition 5.1 is not formalized. It says that the volume limit also holds for the projected momentum and temperature paths in the space `𝓗₋₁₀` of Theorem 6.1.

## Theorem 4.1 (4 Theorems)

The theorems concern the collision integral over `ℝ³ × S²` and the coefficients (3.1) of the hard-sphere gas. No record enters. The strong solution `(u, θ, p)` of the fluid system (4.2) on the closed interval `[0, T]` is a hypothesis, as in the paper. The words "bounded in all spatial Sobolev norms" are read as follows: `u`, `θ` and `p` are continuously differentiable curves in every `H^n`. "Classical" means continuous derivatives in `t` and `x`. Derivatives in `v`, which the paper mentions in its proof, are not stated.

- `background_theorem`: for every integer `s ≥ 5` and small `κ` the Boltzmann equation has a nonnegative classical solution `F = M + κ √M g` with the initial density (4.3), the bound (4.4), and `m⁴ g` continuous in `C₀(ℝ³_v, H^s_x)`.
- `background_theorem_uniform`: one solution serves all orders `s`.
- `background_unique`: the solution is unique among the classical solutions with `|F| ≤ C √M`.
- `hard_sphere_coefficients`: `L⁻¹` exists on the components of `A` and `J` and is unique up to null sets, and `ν > 0`, `D > 0`.

## Lemma 6.2 and Theorem 6.1 (13 Theorems)

These theorems take no record and no outside result as a hypothesis. The kinetic field `Z^κ` is the centered Gaussian field with the covariance (5.2). That it is the limit of the gas is Proposition 5.1 (`volume_limit`).

**Lemma 6.2** (`Paper/EnergyComplete.lean`), for every background with the properties `IsTheorem41Background` and small `κ`:

- `two_weight_energy`: every terminal value and source of finite cost have an energy solution, unique up to null sets, with the estimate (6.8). The bracket has the first bound of (6.9), and the kinetic field extends to all tests of finite energy with the second one.
- `kineticField_exists`: the kinetic field exists.
- `two_weight_energy_for_background`: both for a classical solution of (4.1) with the initial density (4.3). `fluctuation_background` (`Paper/FluctuationBackground.lean`) derives `IsTheorem41Background` from Theorem 4.1, with constants that do not depend on `κ`, and proves (6.1).

**Theorem 6.1** (`Paper/FluctuationTheorem.lean`). The hypotheses are `T > 0` and a strong solution `(u, θ, p)` of the fluid system (4.2) on `[0, T]` with the coefficients of the hard-sphere gas. The first three theorems hold for every solution of Theorem 4.1 (`IsFluidBackground`), every Gaussian field with the covariances of the paper, and all their paths.

- `fluctuation_convergence`: the projected momentum and temperature fields `Z^κ_t(H(ℙ w, φ))` converge in law in `C([0, T], 𝓗₋₁₀)` as `κ → 0`. The limit is the Gaussian solution of (6.3)–(6.4).
- `fluctuation_convergence_tests`: the joint convergence on every finite list of pairs of Schwartz tests.
- `fluctuation_coupling_rate`: the bounds `c κ √(log(1/κ))` and `C κ √(log(1/κ))` of (6.5) for the optimal coupling error, over all couplings, jointly Gaussian or not.
- `fluctuation_fields_exist`: the Gaussian solution exists with paths in `C([0, T], 𝓗₋₁₀)`. For small `κ` the solution of Theorem 4.1 exists, and its kinetic field exists with such paths.

The other five theorems check the definitions. The first four hold for all `ν, D > 0`.

- `backward_fluid_wellposed`: the backward equations (6.12)–(6.13) have a solution that is bounded in all spatial Sobolev norms, and `w` and `φ` are unique.
- `fluid_cov_integrable`: the integrals in the covariance of the Gaussian solution converge.
- `fluid_cov_simple`: this covariance in the form of (6.18).
- `fluid_cov_rest`: for a strong solution with `u = 0` it is the covariance with which Theorem 7.1 starts.
- `hermite_space_norm`: the Hermite functions are orthonormal in `L²(ℝ³)`, and the norm of `𝓗₋₁₀` is (6.2).

## From the Particles to the Fluid (5 Theorems)

`Paper/FluidLimit.lean` puts Proposition 5.1 and Theorem 6.1 together and connects them to the gas at rest of Section 7.

- `particles_to_fluid`: for the finite cloud (5.1), first `d → 0` at fixed `R ≥ R₀(κ)`, then `R → ∞`, then `κ → 0`. The limit is the Gaussian solution of (6.3)–(6.4), tested with any finite list of pairs of Schwartz functions. The hypotheses are those of `volume_limit`.
- `hydroKineticTest_isInvariantTest`: the tests `H(ℙ w, φ)` of Theorem 6.1 are tests of Proposition 5.1.
- `rest_isStrongFluidSolution`: `u = 0`, `p = 0` and `θ(t) = e^{D t Δ} θ₀` with `θ₀(x) = L b(x / L)` is a strong solution of (4.2) on every interval `[0, T]`, for every smooth `b` with compact support. So the hypothesis "strong solution" of Theorems 4.1 and 6.1 and of Proposition 5.1 can be satisfied.
- `rest_fluidCov`: for this background the limit in Theorem 6.1 has the covariance with which Theorem 7.1 starts.
- `equilibrium_thermal_variance`: at equilibrium (`u = 0`, `θ = 0`) the limit temperature, tested with `φ`, has the variance `(2/5) ∫ φ²`.

## The Spatial Cutoff of Section 5 (4 Theorems)

The first step of the proof of Proposition 5.1 (`Paper/CutoffBackground.lean`). It concerns the Boltzmann equation, and the motion of the particles does not enter. `volume_limit` contains the result.

- `exists_isCutoffProfile`: a cutoff `ρ` exists.
- `cutoff_background`: for large `R` the equation (4.1) with the datum `ρ_R F(0)` has a nonnegative classical solution `F_R` on the whole interval `[0, T]` of `F`, with a Gaussian bound, and `e^{γ|v|²} |F_R - ρ_R F| → 0` uniformly as `R → ∞`.
- `background_isDecaying` and `cutoff_background_of_fluid`: the solution of Theorem 4.1 has the properties that `cutoff_background` needs, so the cutoff applies to it.

## Theorem 7.1 and Corollary 7.2 (13 Theorems)

The paper takes the limits of Proposition 5.1 and Theorem 6.1 first, and these give the Gaussian solution of the fluid equations (6.3)–(6.4). The theorems here start from that solution, for `u = 0`. `bulk_transient_limit` and `bulk_diagonal_limit` take the temperature profile `R b(x / R)`. `bulk_stationary_limit`, `bulk_variance_growth` and `bulk_parabolic_limit` take the limit field of `bulk_transient_limit`, which has a constant gradient `g`. They hold for every probability space, every such field and every version with continuous paths. `particles_to_fluid` obtains the Gaussian solution as the limit of the gas, and `rest_fluidCov` proves that for this background it has the covariance from which the theorems here start. No single theorem joins the limits from the gas to the limits of this section.

- `bulk_transient_limit`: the limit `R → ∞` on every finite list of Schwartz tests in continuous paths, with the excess density (7.1).
- `bulk_stationary_limit`: the late-time limit for the constant gradient `g`, on temperature tests of integral zero.
- `bulk_diagonal_limit`: the same limit along `R, t₀ → ∞` with `t₀ / R² → α`, with `g` replaced by `g_α`.
- `bulk_stationary_densities`: the two densities (7.2) and the relation between them.
- `bulk_fields_exist`: all fields in these limits exist, with continuous paths.
- `bulk_variance_growth`: for `g ≠ 0` the variance divided by `√t` tends to `C_g |∫ φ|²` with `0 < C_g < ∞`. If also `∫ φ ≠ 0`, the variance grows without bound, and the law of this temperature has no limit as `t → ∞` (in the paper: no stationary thermal law).
- `bulk_parabolic_limit`: for `g ≠ 0` the scaling limit of `A^{-1/4} Θ_{A t}(φ)` in continuous paths, with one stationary velocity for all tests.
- `bulk_response_integrable` and `bulk_response_exists`: the integral in this limit converges in `L²(Ω)`, and the limit exists with continuous paths.
- `rest_fluid_cov_integrable` and `rest_fluid_velocity_cov`: the integrals in the covariance of the Gaussian solution converge, and its velocity part is the stationary solenoidal velocity.
- `hard_sphere_bulk_fields_exist` and `hard_sphere_variance_growth`: the existence of the fields and the growth of the variance for the coefficients `ν` and `D` of the hard-sphere gas. The other theorems hold for all `ν, D > 0`.

## Supporting Proofs (88 Theorems and 1 Consistency Witness)

The 88 supporting theorems assume none of the four records. Each statement contains all its hypotheses.

1. **Section 2 (11 theorems).** Estimates for the proofs of Lemma 2.2 and Theorem 2.1, and the arithmetic of Remark 2.3.
   - `speed_cutoff_tail_from_exp_moment`, `dhm_v4_connection_count_threshold`, `dhm_v4_gaussian_exponent_allocation`, `affine_time_shift_invariance`, `affine_redundant_contact_unique`, `incoming_boundary_volume_ratio`, `truncation_power_and_speed_cutoff`, `pair_speed_sum_bound`, `fourth_moment_regime_bound`, `piecewise_linear_interpolant_fourth_moment_and_union_bound`, and `discrepancy_centering_decay`.
2. **Section 3 (22 theorems).** Lemma 3.1 and the steps of its proof for the hard-sphere collision operator on `L²(ℝ³)`.
   - `carleman_kernel_schur_and_local_hs`, `carleman_operator_compact_on_L2`, `collision_invariant_characterization`, `concrete_hard_sphere_L2_operators`, `carleman_L2_nullvector_continuous_and_in_N`, `carleman_L2_nullvector_in_N_from_collision_form`, `concrete_weighted_fredholm_intertwining_and_inversion`, `concrete_L2_boltzmann_spectral_gap_and_inverse`, `concrete_unbounded_L_self_adjoint`, `concrete_collision_operator_system_realization`, `carleman_pointwise_and_dirichlet_form_identity`, `carleman_three_b1_premises`, `concrete_collision_operator_system_realization_unconditional`, `compact_limit_of_compact_truncations`, `fredholm_inverse_from_compact_and_injective`, `collision_freq_comparable`, `collision_quarter_form_identity`, `carleman_kernel_exponent_bound`, `isotropic_tensors_from_O3`, `elastic_collision_invariants`, `gaussian_moments_exact`, and `bracket_eq_two_dirichlet_and_equilibrium_intensities`.
3. **Section 4 (5 theorems).** Single steps of the proof of Theorem 4.1: positivity of the initial density, the fluxes of the approximate solution, and the estimates that close the argument.
   - `second_order_datum_positivity_and_collision_cancel`, `chapman_enskog_flux_and_solvability`, `gronwall_X_energy_and_duhamel_damping`, `gaussian_comparison_weight_bounds`, and `background_bootstrap_closure`.
4. **Section 5 (2 theorems).** The rescaling identities for the finite cloud, and two convergence arguments for the limit `R → ∞`.
   - `volume_rescaling_identities` and `cutoff_bootstrap_and_mild_series_convergence`.
5. **Section 6 (20 theorems).** Single steps of the proofs of Lemma 6.2 and Theorem 6.1, and Gaussian models of the fields and paths.
   - `two_weight_energy_gronwall_closure`, `adjoint_flux_and_limiting_bracket`, `collision_invariant_flux_integral_identity`, `invariant_flux_convection_identity`, `adjoint_corrector_strong_error`, `sqrt_density_comparison_and_increment_matching`, `hermite_series_summable`, `dyadic_chaining_upper_rate`, `stdNormalMaxExpect_sqrt_log_lower_bound`, `gaussian_process_dyadic_chaining_L2`, `flu_main_coupling_rate_from_actual_gaussian_modes`, `short_time_inc_decomp_from_gaussian_increments`, `flu_main_coupling_rate_from_literal_gaussian_paths`, `continuousOnH10_sub_and_dist`, `coupling_lower_bound_core`, `finite_gaussian_max_upper_bound`, `brownian_motion_levy_ciesielski_exists`, `literal_gaussian_path_coupling_realization_exists`, `equilibrium_ground_mode_path_coupling_realization_exists`, and `equilibrium_fluid_field_realization_exists`.
6. **Section 7 and Remark 7.3 (28 theorems).** Estimates for the heat kernel, the integrals behind (7.1), (7.2) and `C_g`, and Gaussian processes with the covariances of Section 7.
   - `smooth_compact_temperature_potential_exists`, `heat_kernel_scaling_L2_approx`, `heat_kernel_time_integrated_L2_approx`, `heat_kernel_time_increment_L2_bound`, `laplacian_heat_decay_L2`, `bulk_macroscopic_gradient_limit`, `bulk_two_time_parabolic_covariance_scaling`, `spatial_heat_plancherel_identities`, `spatial_heat_and_laplacian_decay_L2`, `spatial_bulk_two_time_covariance_scaling`, `parabolic_pointwise_L2_from_heat_approx`, `mean_zero_fourier_first_moment_bound`, `mean_zero_heat_decay_L2`, `bulk_equal_time_double_integral`, `bulk_dynamic_to_static_integral`, `bulk_time_fourier_and_heat_multipliers`, `bulk_angular_and_wavelength_scaling`, `bulk_variance_constant_pos_and_finite`, `bulk_excess_variance_scaling_limit`, `bulk_heat_decay_and_parabolic_increments`, `gaussian_unbounded_variance_not_tight`, `bulk_common_response_cross_covariance_transfer`, `bulk_common_response_centered_linear_covariance`, `bulk_parabolic_common_response_tendstoInDistribution`, `bulk_parabolic_gaussian_tendstoInDistribution`, `bulk_gaussian_common_response_exists`, `bulk_finite_scale_coupled_gaussian_exists`, and `bulk_stationary_velocity_heat_integral_exists`.
7. **Consistency (1 theorem).** `interfaces_nonvacuous`: each of the four records has an instance. The instances are abstract models, so this says only that the assumptions of a record do not contradict each other. It does not construct the gas or the fluid fields.

## Theorems Proved from Named Hypotheses (`PROVED GIVEN`, 18 Theorems)

**From published results (7 theorems):** `kinetic_process_limit`, `marked_cumulant_bounds`, `volume_limit`, `particles_to_fluid`, the two theorems that the expectations exist, `kineticObservable_sum_integrable` and `cloudSum_integrable`, and `fluctuationCov_integrable`. The status column of `CLAIM_MAP.tsv` names the results that each statement takes.

**From a record (8 theorems):** `kin_main` and `kin_mark` (`KineticSystem`), `op_lem` (`CollisionOperatorSystem`), `vol_prop` (`VolumeSystem`), and `flu_energy`, `flu_main_convergence`, `flu_main_coupling_rate` and `flu_main_coupling_rate_exact_sup` (`FluidSystem`). These are older abstract forms. `README.md` says which theorems replace them, and `AUDIT_NOTES.md` says what each record contains.

**From Lions' theorem (3 theorems):** `adjoint_two_weight_energy`, `exists_kineticField` and `adjoint_energy_for_background` are the three theorems of `Paper/EnergyComplete.lean` with the hypothesis `LionsTripleInput`. `lions_triple_input` in `Proofs/LionsTheorem.lean` proves this hypothesis. The paper sketches a Galerkin argument for the existence. The proof in Lean takes another way: a density argument and the energy estimate.

## How the Release Is Checked

From a fresh checkout of `lean/`, `bash scripts/check.sh` compares the checksums in `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean files for forbidden constructs, builds the library with `lake --no-cache build`, and checks that Lean's `#print axioms` reports on all 151 theorems in `CLAIM_MAP.tsv` match `AUDIT.md` and use only `propext`, `Classical.choice` and `Quot.sound`. The script does not delete an earlier `.lake/build`. Use a fresh checkout for a build from empty.

`RegistryChallenge.lean` states six of the theorems without proofs. Its definitions are copies of those in `Defs/`, with shorter comments, and the comparator checks that both agree term by term. The lines `local instance ..._proof_N` serve only this purpose. Most of them are the instance `Nat.AtLeastTwo` behind a numeral such as `2` or `3`, under the name that Lean gives it in the corresponding file of the library. Two others name standard facts of Mathlib about measures in the same way. To compare the library with the six statements, run:

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config=comparator.json
lake comparator --paranoid --config=comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
