# Newtonian Hard Spheres Generate Landau–Lifshitz Fluid Noise and Giant Temperature Fluctuations: Lean proofs

Dave Goel

Hard spheres move by Newton's laws and collide. Only the initial state is random: the number of the spheres, their positions and their velocities. This repository contains Lean 4 proofs for the paper *Newtonian Hard Spheres Generate Landau–Lifshitz Fluid Noise and Giant Temperature Fluctuations* ([doi:10.5281/zenodo.25439911](https://doi.org/10.5281/zenodo.25439911)). `lake comparator` checks six statements: the way from the spheres to a fluid with random stresses and heat fluxes, and the growth of the temperature fluctuations in a gas at rest with a temperature gradient.

**What is assumed.** The first theorem below takes 13 published results as hypotheses. Most of them come from one preprint. Lean does not prove them, and [lean/README.md](lean/README.md#the-published-results-that-are-hypotheses) lists each one with its source. The other five theorems take no published result as a hypothesis.

## The six compared theorems

1. **`particles_to_fluid` (Proposition 5.1 and Theorem 6.1, one after the other).** Start with a finite cloud of moving hard spheres and test their fluctuations with any finite list of smooth, rapidly decaying functions. First the diameter of the spheres tends to zero, then the size of the cloud to infinity, then the Knudsen number `κ` to zero. The limit is the Gaussian solution of the Landau–Lifshitz equations (6.3)–(6.4) around a given strong solution of the incompressible Navier–Stokes–Fourier system (4.2). That strong solution is a hypothesis, as in the paper.
2. **`rest_isStrongFluidSolution`.** For the gas at rest, the heat flow of a smooth temperature profile with compact support is such a strong solution.
3. **`rest_fluidCov`.** For the gas at rest, the limit in the first theorem has the covariance with which Section 7 of the paper starts.
4. **`bulk_transient_limit` (Theorem 7.1, first part).** When the scale of the temperature profile tends to infinity, the fields converge to a Gaussian field with a constant temperature gradient. Its excess temperature fluctuations have the spectral density (7.1).
5. **`bulk_variance_growth` (Corollary 7.2).** For the limit field with a constant gradient `g ≠ 0`, the variance of the temperature tested with `φ` at time `t`, divided by `√t`, tends to `C_g |∫ φ|²` with `0 < C_g < ∞`. If `∫ φ ≠ 0`, the variance grows without bound, and the law of this temperature has no limit as `t → ∞` (in the paper: no stationary thermal law).
6. **`hard_sphere_coefficients`.** The viscosity and the heat diffusivity of the gas, defined by (3.1), are well defined and positive.

## What is proved but not compared

The library in `lean/` has 151 theorems. Among them, but not among the six, are Theorems 2.1, 4.1 and 6.1, Lemmas 2.2, 3.1 and 6.2, Proposition 5.1, the late-time limits of Theorem 7.1 and the scaling limit of Corollary 7.2. Theorem 2.1 and Proposition 5.1 take the same 13 published results as hypotheses, and Lemma 2.2 takes 8 of them. The paper is at <https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations>.

## Files

- [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean): the six statements with all their definitions in one file. It imports only Mathlib and leaves the proofs open.
- [lean/RegistrySolution.lean](lean/RegistrySolution.lean) and [lean/comparator.json](lean/comparator.json): the proofs from the library, and the configuration with which `lake comparator` checks them against the statements. It permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- [lean/formalization.yaml](lean/formalization.yaml): the description for the registry.
- [lean/README.md](lean/README.md): the library, the hypotheses, and how to check the proofs. Lean and Mathlib have version `v4.35.0`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
