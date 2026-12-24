<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-22-000173](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000173&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 22, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard-sphere-landau-lifshitz-fluctuations/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations).

All nine main theorems of the paper are proved here about the paper's own objects: the hard-sphere gas with its real motion, the Boltzmann equation, and the Gaussian fields. These are Theorems 2.1, 4.1, 6.1 and 7.1, Lemmas 2.2, 3.1 and 6.2, Proposition 5.1 and Corollary 7.2. No step of the paper's own proofs is assumed.

Three of them, Theorem 2.1, Lemma 2.2 and Proposition 5.1, use published results about the gas and its Boltzmann equation. These results are 13 named hypotheses, listed [below](#the-published-results-that-are-hypotheses). Lean does not prove them.

Six of the theorems are stated again in [RegistryChallenge.lean](RegistryChallenge.lean), with all their definitions in one file that imports only Mathlib: `particles_to_fluid`, `rest_isStrongFluidSolution`, `rest_fluidCov`, `bulk_transient_limit`, `bulk_variance_growth` and `hard_sphere_coefficients`. `lake comparator` checks the library against them. `particles_to_fluid` takes the 13 published results as hypotheses, and the other five take none.

[CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists 151 Lean theorems and the part of the paper that each one belongs to. Of these, 133 have the status `PROVED`: the statement contains all its hypotheses, and none of them is a record or an input named below. The other 18 have the status `PROVED GIVEN`, followed by the names of the inputs or of a record. An input is a named hypothesis. A record is a Lean structure whose fields are assumed. [AUDIT.md](AUDIT.md) lists the axioms that Lean reports for each theorem.

## The nine main theorems

| Result | Theorem in Lean | File in `Paper/` | Hypotheses besides those of the paper |
| --- | --- | --- | --- |
| Theorem 2.1 | `kinetic_process_limit` | `KineticTheorem.lean` | 13 published results |
| Lemma 2.2 | `marked_cumulant_bounds` | `KineticTheorem.lean` | 8 of them |
| Lemma 3.1 | `concrete_collision_operator_system_realization_unconditional`, `collision_freq_comparable`, `concrete_unbounded_L_self_adjoint`, `carleman_pointwise_and_dirichlet_form_identity` | `Statements.lean` | none |
| Theorem 4.1 | `background_theorem` | `BackgroundTheorem.lean` | none |
| Proposition 5.1 | `volume_limit` | `VolumeTheorem.lean` | the same 13 published results |
| Theorem 6.1 | `fluctuation_convergence`, `fluctuation_convergence_tests`, `fluctuation_coupling_rate` | `FluctuationTheorem.lean` | none |
| Lemma 6.2 | `two_weight_energy` | `EnergyComplete.lean` | none |
| Theorem 7.1 | `bulk_transient_limit`, `bulk_stationary_limit`, `bulk_diagonal_limit`, `bulk_stationary_densities` | `BulkTheorems.lean` | none |
| Corollary 7.2 | `bulk_variance_growth`, `bulk_parabolic_limit` | `BulkTheorems.lean` | none |

`particles_to_fluid` in `Paper/FluidLimit.lean` puts Proposition 5.1 and Theorem 6.1 together. It starts from the moving hard spheres. First their diameter tends to zero at a fixed cutoff radius `R ≥ R₀(κ)`, then `R` tends to infinity, then `κ` tends to zero. The limit is the Gaussian solution of the fluid equations (6.3)–(6.4), tested with any finite list of pairs of Schwartz functions. The hypotheses are those of Proposition 5.1: a strong solution of the fluid system (4.2) and the same 13 published results.

Two theorems in the same file connect this to Theorem 7.1, which starts from the gas at rest (`u = 0`). `rest_isStrongFluidSolution` proves that the heat flow of the initial temperature is a strong solution of the fluid system (4.2). So the theorems that take a strong solution as a hypothesis apply to the temperature profiles of Section 7. `rest_fluidCov` proves that for this background the limit in Theorem 6.1 has the covariance with which Theorem 7.1 starts. `equilibrium_thermal_variance` is the statement of the abstract that at equilibrium the thermal variance is `2/5` for every Schwartz test of unit norm in `L²(ℝ³)`.

- **Theorem 2.1.** The gas starts from the grand-canonical law (2.1) and moves by elastic collisions. The centered field `ζ^ε(Ψ)` converges in law in `D([0, T], 𝓗)` with the Skorokhod `J₁` topology to a continuous centered Gaussian process with the covariance (2.23) of [O].
- **Lemma 2.2.** The two bounds (2.3) for the factorial cumulants of the particle records in the pasted dynamics. The published results concern particles without records. The passage to the records is proved.
- **Lemma 3.1** for the hard-sphere operator, written on `L²(ℝ³)` after multiplication by a power of the Maxwellian. `collision_freq_comparable` gives the size of the collision frequency, `concrete_unbounded_L_self_adjoint` the self-adjointness, and `carleman_pointwise_and_dirichlet_form_identity` the quadratic form. The compactness, the spectral gap, the inverse, and the tensors (3.2) are in `concrete_collision_operator_system_realization_unconditional`.
- **Theorem 4.1** for the hard-sphere Boltzmann equation (4.1). `background_theorem` is the theorem as printed, for one Sobolev order `s ≥ 5`. `background_theorem_uniform` gives one solution for all orders, `background_unique` proves uniqueness, and `hard_sphere_coefficients` proves that the viscosity and the heat diffusivity (3.1) of the gas are well defined and positive.
  - The strong solution of the fluid system (4.2) on a closed interval `[0, T]` is a hypothesis, as in the paper.
  - "Classical" means continuous derivatives in `t` and `x`. Derivatives in `v`, which the paper mentions in its proof, are not stated.
- **Proposition 5.1.** The gas is the finite cloud (5.1), observed at the physical time `t / κ`. The background is the solution of Theorem 4.1, so the strong solution of (4.2) is a hypothesis here too. First the diameter tends to zero at a fixed cutoff radius `R ≥ R₀`, then `R → ∞`. The bound `R₀` depends on `κ`, the background and the cutoff. The limit is the Gaussian field `Z^κ` with the covariance (5.2), tested with any finite list of the tests in the proposition. `volume_limit_isKineticField` proves that this is the field `Z^κ` of Section 6.
- **Theorem 6.1.** The hypotheses are `T > 0` and a strong solution of the fluid system (4.2) on `[0, T]` with the coefficients of the gas. The background velocity `u` need not be zero.
  - `fluctuation_convergence`: the projected momentum and temperature fields of `Z^κ` converge in law in `C([0, T], 𝓗₋₁₀)`, as `κ → 0`, to the Gaussian solution of (6.3)–(6.4). `fluctuation_convergence_tests` is the joint convergence on finite lists of Schwartz tests.
  - `fluctuation_coupling_rate`: the bounds (6.5) for the optimal coupling error, over all couplings.
  - These theorems hold for every solution of Theorem 4.1, every Gaussian field with the covariances of the paper, and all their paths. `fluctuation_fields_exist` proves that all of these exist. Those that depend on `κ` exist for small `κ`.
- **Lemma 6.2** as printed, for functions of `(s, x, v)`: existence and uniqueness of energy solutions for all data of finite cost, the estimate (6.8), and (6.9) for the kinetic field `Z^κ`. `two_weight_energy_for_background` states the result for a classical solution of (4.1) with the initial density (4.3). The proof uses Lions' existence theorem for coercive forms in a Hilbert triple, and `Proofs/LionsTheorem.lean` proves that theorem.
- **Theorem 7.1** starts from the Gaussian solution of the fluid equations (6.3)–(6.4) at rest (`u = 0`). Its late-time limit and **Corollary 7.2** start from the limit field with a constant gradient. `Defs/RestFluid.lean` writes down this solution as the paper defines it. The theorems hold for all `ν, D > 0`. `Paper/HardSphereBulk.lean` states the existence of the fields and the growth of the variance for the coefficients of the hard-sphere gas.

The other rows of the claim map are the older abstract forms [below](#older-abstract-forms), the spatial cutoff of Section 5 (`Paper/CutoffBackground.lean`), the arithmetic of Remark 2.3, the formulas of Remark 7.3, the existence of the fields, checks of the definitions, and single steps of Sections 2 to 7.

## The published results that are hypotheses

[O] is OpenAI, *Hard-sphere fluctuations on the regular Boltzmann lifespan*, September 23, 2026. It is a preprint. [DHM] is Deng, Hani and Ma, arXiv:2408.07818, version 3. Lean does not prove these results. Each one is a proposition with a name in `Defs/HardSphereInputs.lean` (the first six) or `Defs/ExpansionInputs.lean` (the other seven), about the objects defined there. They enter Theorem 2.1, Lemma 2.2, Proposition 5.1 and `particles_to_fluid`. Two of them also enter other theorems. `HardSphereFlowExists` enters `kineticObservable_sum_integrable` and `cloudSum_integrable`, which prove that the expectations in the two centered fields exist. `KineticEnvelope` enters `fluctuationCov_integrable`, which proves that the integrals in the covariance of Theorem 2.1 converge.

| Name | What it says | Source | Used in |
| --- | --- | --- | --- |
| `HardSphereFlowExists` | For almost every initial configuration the motion of the hard spheres exists on `[0, T]`, with finitely many collisions, each between two spheres, and at each time it is an almost everywhere measurable function of the configuration. | Alexander, thesis, Berkeley 1975, as stated in [DHM, Proposition 1.2] | 2.1, 5.1 |
| `PastedFlowExists` | The same holds for the pasted motion, from almost every configuration, overlaps allowed. This motion ignores a collision that would break one of two caps, and it starts to count anew in each time slab. | [O, Section 3.1], from [DHM, Definition 4.3, Proposition 4.5 and Appendix A] | 2.1, 2.2, 5.1 |
| `GaussianTarget` | The centered Gaussian field with the covariance (2.23) exists, is linear in the test, and is bounded in mean square by the norm of the test. | [O, Proposition 2.5] | 2.1, 5.1 |
| `SharpCumulantLimits` | The factorial cumulant of order `r` of the pasted gas, for the phase points at finitely many times, has total variation at most `C_r μ^{1-r}`, and for `r = 1, 2` the rescaled cumulants converge. | [O, Theorem 5.1] | 2.1, 5.1 |
| `PastedGaussianLimit` | For smooth tests with compact support, finite sums of the centered field of the pasted gas at given times converge in law to a Gaussian variable. | [O, Proposition 6.2] | 2.1, 5.1 |
| `DiscrepancyBound` | The real motion and the pasted motion from the same configuration differ at some time with probability at most `C ε^{1+η}`, with `η > 0`. | [O, Proposition 7.1] | 2.1, 5.1 |
| `TruncatedFlowRegular` | On one time slab the capped motion exists for almost every configuration, and no two incoming contacts happen at the same time. At each fixed time the preimages of null sets under the motion are null sets. | [O, Section 3.1], from [DHM, Definition 4.3 and Proposition 4.5] | 2.1, 2.2, 5.1 |
| `AutonomousPartition` | For almost every configuration exactly one partition of the particles into clusters has the summand one in (4.2) of [O], and each cluster moves as if it were alone. | [O, Lemma 4.1] | 2.1, 2.2, 5.1 |
| `KineticEnvelope` | The solution of the Boltzmann equation has a Gaussian bound in the velocity that is summable in space, uniformly in time. | [O, Lemma 3.1, (3.3)] | 2.1, 2.2, 5.1 |
| `IndependentFactors` | The one-particle densities of the expansion at the slab interfaces differ from the Boltzmann solution by at most a power of `ε`. | [O, Proposition 4.5, (4.16)] | 2.1, 2.2, 5.1 |
| `InitialCumulants` | The cumulants of the initial law are bounded by sums over trees of links. A link has the weight 1 between nearby particles, plus a small constant for every pair. | [O, Proposition 2.1 (i), (ii)] | 2.1, 2.2, 5.1 |
| `StoppedSumBound` | The part of the expansion in which too many clusters are linked in one slab is exponentially small in the particle cap. | [O, (4.24)], in the proof of Lemma 4.8 | 2.1, 2.2, 5.1 |
| `CoarseHistoryBound` | The sum of the positive integrals of all collision histories with `n` contacts and complexity `ρ` is at most `C^n τ^{n/10} ε^{cρ} \|log ε\|^{C₁ρ}`, up to constants and a factor `ε^{-r/81}` for `r` designated particles. | [O, Theorem 3.3 (a), (3.10)] with [O, Lemma 3.4 (iii)] | 2.1, 2.2, 5.1 |

Three of these hypotheses are not printed in this form. `CoarseHistoryBound` puts two printed statements of [O] together, Theorem 3.3 (a) and Lemma 3.4 (iii). `StoppedSumBound` is an estimate from inside the proof of Lemma 4.8 of [O]. The clause on null sets in `TruncatedFlowRegular` follows from (4.4) of [DHM]. The largest speed and the collision mark of Lemma 2.2 occur in none of the 13. `AUDIT_NOTES.md` says where a hypothesis differs in form from the text of its source.

## Older abstract forms

Eight theorems of `Paper/Statements.lean` rest on a record: `kin_main` and `kin_mark` (`KineticSystem`), `op_lem` (`CollisionOperatorSystem`), `vol_prop` (`VolumeSystem`), and `flu_energy`, `flu_main_convergence`, `flu_main_coupling_rate` and `flu_main_coupling_rate_exact_sup` (`FluidSystem`). They are abstract forms of the main theorems, and some fields of their records are steps of the paper's own proofs. The theorems in the table above replace them. They do not use them, with one exception: the proof of Lemma 3.1 builds a `CollisionOperatorSystem` from the hard-sphere operator, without any hypothesis, and applies `op_lem` to it.

Three more theorems, `adjoint_two_weight_energy`, `exists_kineticField` and `adjoint_energy_for_background`, are Lemma 6.2 with Lions' theorem as the explicit hypothesis `LionsTripleInput`. `lions_triple_input` in `Proofs/LionsTheorem.lean` proves this hypothesis, and `Paper/EnergyComplete.lean` puts the two together.

## What is not formalized

- The proofs of the 13 published results above.
- The existence of strong solutions of the fluid system (4.2) for general initial data. It is a hypothesis of Theorems 4.1 and 6.1 and of Proposition 5.1, as in the paper. For the gas at rest `rest_isStrongFluidSolution` proves it.
- The paragraph after the proof of Proposition 5.1. It says that the volume limit also holds for the projected momentum and temperature paths in the space `𝓗₋₁₀` of Theorem 6.1. `volume_limit` and `particles_to_fluid` are about finite lists of tests.
- Two other descriptions of the limit field in the proof of Proposition 5.1: as a sum of two isonormal integrals, and as the solution of a weak evolution equation with a driving noise. Lean describes the field by its covariance (5.2), and this determines its law.
- One statement that joins the limits of Section 7 to the limits that start from the particles. In Section 7 the scale `R` of the temperature profile tends to infinity, and so does the starting time `t₀`. These limits are separate theorems. Theorem 7.1 starts from the Gaussian solution with which `particles_to_fluid` ends, for the gas at rest (`rest_fluidCov`).

[WHAT_TO_READ.md](WHAT_TO_READ.md) is a guide to the files. [AUDIT_NOTES.md](AUDIT_NOTES.md) describes the scope of the theorems, the hypotheses and the contents of the records.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain`) and run from the `lean/` directory:

```bash
bash scripts/check.sh
```

The script accepts only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. When every check passes, it exits 0 and ends with:

```text
Audited 151 distinct declarations across 151 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To compare the library with the six statements of `RegistryChallenge.lean`, which `check.sh` does not build, run in the same folder:

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config=comparator.json
```

It ends with `Your solution is okay!`. The `export` line puts `nanoda_bin`, a checker that comes with Lean, on the `PATH`. `lake comparator` also needs `bubblewrap`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
