# What to Read

This guide summarizes the Lean 4 formalization of *Nonequilibrium fluctuations from Newtonian hard spheres to stochastic fluid dynamics* (*Newtonian Hard Spheres Generate Landau–Lifshitz Fluid Noise and Giant Temperature Fluctuations*), what is proved unconditionally in Mathlib, what enters as explicit external hypotheses, and how the release is checked.

## Directory Map

- `HardSphereFluctuations/Defs/CoreSpaces.lean` — Concrete Euclidean (`ℝ³`), elastic hard-sphere collision, unit Maxwellian `M(v)`, energy mode `e(v) = (|v|² - 5)/2`, heat capacity `c = 5/2`, traceless stress `A_{ij}`, heat flux `J_i`, hydrodynamic test `H(w, φ)`, Hermite weight `(1 + |j|)^{-10}`, and bulk spectral definitions (`P_k g`, transient kernel, stationary equal-time and space-time spectra).
- `HardSphereFluctuations/Defs/PaperInterfaces.lean` — Explicit, source-referenced interfaces (`KineticSystem`, `CollisionOperatorSystem`, `BackgroundSystem`, `VolumeSystem`, `FluidSystem`, `BulkSystem`) separating external kinetic and analytic inputs from the paper's deductions.
- `HardSphereFluctuations/Paper/Statements.lean` — All 32 mapped theorem declarations corresponding to `CLAIM_MAP.tsv`.
- `HardSphereFluctuations/Proofs/` — Five proof modules (`KineticAndVolume.lean`, `OperatorAndBackground.lean`, `FluidAndCoupling.lean`, `BulkSpectra.lean`, `Witnesses.lean`), imported privately by `Statements.lean`.
- `CLAIM_MAP.tsv`, `AUDIT.md`, `AUDIT_NOTES.md`, `PrintAxioms.lean`, `FROZEN_STATEMENTS_SHA256SUMS` — Claim mapping, machine-generated kernel axiom audit, scope notes, standalone axiom probe, and frozen statement digests.
- `../comparator/` — Independent `Challenge.lean` and `comparator.json` for `lake comparator`.

## What Is Proved Unconditionally (19 Mathlib Theorems + 1 Witness Theorem)

1. **Kinetic bounds and Deng–Hani–Ma v4 arithmetic (Section 2):**
   - `dhm_v4_connection_count_threshold` and `dhm_v4_gaussian_exponent_allocation` verify the exact arithmetic behind Remark 2.3(1)–(2) for Deng–Hani–Ma v4 (15.8) and (14.29) (arithmetic only; the underlying tree/cluster estimates remain external).
   - `affine_time_shift_invariance`, `pair_speed_sum_bound`, `fourth_moment_regime_bound`, and `discrepancy_centering_decay` prove the affine straight-flight time shift (2.5) and chord length `w - u`, the Cauchy–Schwarz pair-speed bound `n^{3/2} √P`, the fourth-moment mesh bound (2.7), and the Hölder discrepancy decay `ε^{-1} P(E_ε)^{1 - 1/p} → 0` for `p > (1 + η)/η`.
2. **Collision invariants, 3D Gaussian moments, and hydrodynamic fluxes (Sections 3, 4, 6):**
   - `elastic_collision_invariants` proves momentum and energy conservation, involution of the post-collision map, and vanishing of `Δh` on `span{1, v₁, v₂, v₃, e}`.
   - `gaussian_moments_exact`, `bracket_eq_two_dirichlet_and_equilibrium_intensities`, and `invariant_flux_convection_identity` evaluate all three-dimensional unit-Maxwellian integrals directly via iterated Lebesgue integration, proving `⟨1⟩ = 1`, `⟨e⟩ = -1`, `⟨e²⟩ = 5/2`, `⟨v_i v_j e⟩ = 0`, `⟨v_i v_j e²⟩ = (5/2) δ_{ij}`, `⟨v_i v_j (u · v)²⟩ = |u|² δ_{ij} + 2 u_i u_j`, the fluctuation-dissipation factor `2` (`1/2 = 2 · 1/4`), equilibrium intensities `2/5` and `4D/5`, duality `⟨(v · b + e d) H(w, φ)⟩ = b · w + d φ`, and the convection identity (6.13) for divergence-free `∇w`.
3. **Background positivity, bootstrap, and cloud rescaling (Sections 4 and 5):**
   - `second_order_datum_positivity_and_collision_cancel` proves `1 + κ a₀ + (1/2) κ² a₀² ≥ 1/2 > 0` and `a' a_*' - a a_* = -(1/2) Δ(a²)` for collision-invariant `a`.
   - `background_bootstrap_closure` proves the stopped-norm closure `Y_* ≤ 2 C κ`.
   - `volume_rescaling_identities` proves `μ = η m_R`, the bracket prefactor `κ^{-2}`, and summability of the mild-adjoint series majorant `∑ (C T)^n / n! · (1 + √(n / (b₁ - b₀)))^n`.
4. **Square-root comparison, Hermite summability, and sharp coupling lower bound (Section 6):**
   - `sqrt_density_comparison_and_increment_matching` proves `|√F - √M| ≤ (2K + √(2C)) κ M^{1/4}` and both short (`ℓ ≤ κ²`) and long (`κ² ≤ ℓ ≤ T`) increment matching bounds.
   - `hermite_series_summable` proves `∑_{j ∈ ℕ₀³} (1 + |j|)^{-10} (1 + |j|)^5 < ∞`.
   - `coupling_lower_bound_core` proves the sharp `c_T κ √(log(1/κ))` lower bound over arbitrary (possibly non-Gaussian) couplings from short-time marginal increment bounds.
5. **Exact bulk spectral integrals and scaling laws (Section 7 and Remark 7.3):**
   - `bulk_equal_time_double_integral` evaluates `∫_0^∞ ∫_0^∞ exp(-D q (r + r') - ν q |r - r'|) dr' dr = (D (D + ν) q²)^{-1}` for all `D > 0, ν > 0, q > 0`, including `D = ν`.
   - `bulk_dynamic_to_static_integral` evaluates `(2π)^{-1} ∫_{-∞}^∞ S^{ex}(k, ω) dω = S^{ex}(k)` for all `D > 0, ν > 0, k ≠ 0`, including `D = ν`.
   - `bulk_angular_and_wavelength_scaling` proves `|P_k g|² = |g|² - (k · g)² / |k|² ≥ 0`, vanishing parallel to `g`, maximization transverse to `g`, factor-16 wavelength doubling `S^{ex}(k/2) = 16 S^{ex}(k)`, and the Ortiz de Zárate–Sengers normalization `|k|² sin² θ / |k|⁶ = sin² θ / |k|⁴`.
6. **Logical consistency (`interfaces_nonvacuous`):** Exhibits abstract inhabited instances for all six interface structures (logical non-vacuity only, not physical realization).

## What Is Conditional (`PROVED GIVEN`, 12 Main Results)

All nine numbered statements (12 declarations counting parts) are proved using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) conditional on the six explicit structure hypotheses (`KineticSystem`, `CollisionOperatorSystem`, `BackgroundSystem`, `VolumeSystem`, `FluidSystem`, `BulkSystem`), which package both external results and unformalized analytic/physical steps of the paper:
- **Theorem 2.1 (`kin_main`) and Lemma 2.2 (`kin_mark`)** given `KineticSystem` (whole-space OpenAI, September 23, 2026 inputs; concrete gas dynamics, cutoff/chord diagram bounds, compact-to-admissible test extension, interpolation, Kolmogorov continuity, and projection-tail tightness external).
- **Lemma 3.1 (`op_lem`)** given `CollisionOperatorSystem` (frequency comparability, Schur-kernel compactness, quarter collision-form representation, Fredholm inversion, `O(3)` isotropy, and parity reflection invariance external; `invPairing` is totalized outside `N^⊥ ⊂ L²(M)` and may vanish there; positivity `ν, D > 0`, tensor contractions (3.2), and parity vanishing `⟨A_{ij}, L^{-1} J_k⟩ = 0` deduced in Lean).
- **Theorem 4.1 (`bg_thm`)** given `BackgroundSystem` (smooth NSF background, damped Duhamel/Gronwall estimate up to first crossing `t₀ ≤ T`, and local positivity/continuation external; initial positivity and bootstrap closure deduced in Lean).
- **Proposition 5.1 (`vol_prop`)** given `VolumeSystem` (Gaussian comparison, fixed-`R` kinetic limit, dominated convergence of the mild adjoint series, and fourth-moment tightness external; rescaling identities and series summability deduced in Lean).
- **Lemma 6.2 (`flu_energy`), Theorem 6.1(a) (`flu_main_convergence`), and Theorem 6.1(b) (`flu_main_coupling_rate`)** given `FluidSystem` (two-weight energy/Hilbert-triple closure, dual NSF drift and noise identification, per-mode dyadic chaining, and marginal Gaussian maxima external; `δ`-absorption, equilibrium intensities, short/long increment matching, Hermite summation, and arbitrary-coupling lower bound deduced in Lean).
- **Theorem 7.1(a)–(c) (`bulk_main_transient`, `bulk_main_stationary`, `bulk_main_diagonal`) and Corollary 7.2 (`bulk_growth`)** given `BulkSystem` (dominated convergence of response integrals, tightness, common parabolic response identification, and rescaled excess second-moment limit external; exponent combination for (7.1), exact equal-time and frequency integrals for (7.2) including `D = ν` and possible `g_α = 0`, asymptotic `Var(Θ_t(φ)) / √t → C_g (∫ φ)²`, divergence/non-stationarity for `∫ φ ≠ 0`, and joint parabolic path convergence on all finite Schwartz lists deduced in Lean).

## How the Release Is Checked

From a fresh checkout of `lean/`, running `bash scripts/check.sh` verifies frozen statement hashes, scans all Lean files for forbidden constructs, builds the library from empty with `lake --no-cache build`, and verifies that Lean's `#print axioms` reports on all 32 declarations in `CLAIM_MAP.tsv` match `AUDIT.md` and use only `propext`, `Classical.choice`, and `Quot.sound` (note that `scripts/check.sh` does not delete prior local `.lake/build` outputs on an already-built working tree; use a fresh checkout for a build from empty). All five proof modules build with peak single-threaded memory around 2.0 GiB RSS, well within standard 7 GB runners.

To run `lake comparator`, create a disposable copy of `lean/`, overlay `comparator/Challenge.lean`, `comparator/comparator.json`, and `comparator/lakefile.toml` at the root of that copy (exposing both `HardSphereFluctuations` and `Challenge` alongside the pinned `lake-manifest.json`), and run:

```bash
lake comparator --config=comparator.json
lake comparator --paranoid --config=comparator.json
```

Independent kernel verification on Lean `v4.35.0` (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) distinguishes native module replay from `lake comparator` export comparison, and distinguishes verification configurations from individual export kernel invocations (**4 configurations: 1 native module replay plus 3 `lake comparator` modes totaling 11 export kernel invocations across all 32 targets**):

- **Native replay scope (1 configuration):** `lake env leanchecker` replayed all nine library modules directly (split-file inventory: 660 safe entries with 640 distinct names [20 repeated equation-lemma entries], 0 `unsafe`/`partial` compiler helpers skipped; no whole-library export claimed).
- **Export comparison scope (`lake comparator` on all 32 targets, 3 configurations / 11 export kernel invocations):**
  - Standard mode (`comparator.json`, 2 invocations): Lean default kernel and bundled `nanoda` accepted (`Your solution is okay!`).
  - Paranoid mode (`--paranoid --config=comparator.json`, 7 invocations): Lean default kernel, `leanchecker-paranoid --silent --from-export`, `lean4lean` (47,569 declarations), bundled `nanoda` (invoked twice by paranoid mode), `con-leche` (47,572 declarations, `--verified`), and `con-ron` (47,572 declarations, `--verified`) all accepted (`Your solution is okay!`).
  - Standalone `nanoda 0.4.32` mode (`enable_nanoda: false` with `external_kernels` pointing to `nanoda 0.4.32`, 2 invocations): Lean default kernel and standalone `nanoda 0.4.32` accepted (`Your solution is okay!`). Bundled and standalone `nanoda` are separate invocations of one implementation.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
