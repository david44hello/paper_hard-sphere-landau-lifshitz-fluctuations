# Newtonian Hard Spheres Generate Landau-Lifshitz Fluid Noise and Giant Temperature Fluctuations

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v3
**Permanent record:** https://mathpreprints.org/MLOAL.KXDAX
**Zenodo DOI (v3):** https://doi.org/10.5281/zenodo.25545057
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25439911
**Palomar entry:** https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000173&version=1
**Timestamp proofs:** https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/main/timestamps

[Read the v3 paper](paper/hard_sphere_landau_lifshitz_fluctuations_v3.pdf) · [v3 LaTeX source](paper/hard_sphere_landau_lifshitz_fluctuations_v3.tex)

## Abstract

We derive the evolution of fluctuations of a three-dimensional gas of elastic hard spheres away from equilibrium, starting from grand-canonical whole-space dynamics centered by the exact microscopic mean. On every regular Boltzmann interval with Gaussian velocity control for a smooth probability datum having spatially summable Gaussian bounds on both the density and its spatial gradient, we upgrade the finite-dimensional fluctuation theorem to joint path convergence of the phase-space field and the mass, momentum, and energy densities. A common translation of collision times controls short intervals even for recollisions with no independent time coordinate. In successive low-density, large-volume (removing the spatial cloud cutoff R first), and diffusive limits, we derive the Landau-Lifshitz momentum and temperature fluctuations along smooth nonlinear incompressible Navier-Stokes-Fourier flows with localized, well-prepared data; the collision law determines both transport coefficients and both flux noises, with equilibrium thermal variance 2/5 on any test of unit spatial L^2 norm. For the final Gaussian kinetic-to-fluid limit we establish the sharp order kappa sqrt(log(1/kappa)) for the optimal root mean square uniform path error in a negative Hermite norm, where kappa is the Knudsen number. Finally, letting an expanding bulk temperature-gradient scale R_0 -> infinity after the cloud cutoff R has been removed, we derive the transient and stationary spectra of giant temperature fluctuations on mean-zero tests - including the inverse fourth power |k|^(-4) and angular dependence vanishing for wave vectors parallel to the gradient - together with a growing Gaussian limit whose variance scales as sqrt(t) for tests of nonzero integral. No simultaneous particle-to-fluid rate, imposed heat bath, or global fluid smoothness is claimed.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/v3/lean (six registry theorems checked with `lake comparator` using `nanoda` 0.4.32; all 151 library statements built and checked for axioms with Lean; Palomar entry: https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000173&version=1). All 9 numbered results (Theorems 2.1, 4.1, 6.1, and 7.1, Lemmas 2.2, 3.1, and 6.2, Proposition 5.1, and Corollary 7.2) are proved for the paper's own objects using only Lean's three standard axioms (no step of this paper's own proofs is assumed for the nine numbered results): 133 of 151 statements (including Lemma 3.1, Theorem 4.1, Theorem 6.1, Lemma 6.2, Theorem 7.1, and Corollary 7.2) are proved without outside results under the hypotheses in their statements (for Theorems 4.1 and 6.1 a strong solution of (4.2), as in the paper), and 18 take further inputs: 7 (including Theorem 2.1, Proposition 5.1, and the chain of limits, taking 13 cited results from OpenAI (September 23, 2026), Deng–Hani–Ma, and Alexander's hard-sphere flow theorem — three of them in a form derived from the printed text, see the Lean README; Lemma 2.2 takes 8 of them) are proved from those named external results passed as theorem inputs (not formalized in Lean, and not custom Lean axioms); the other 11 are older forms not needed as assumptions for the nine results (3 take Lions' theorem, which the library proves, and 8 take abstract records, some of whose fields are steps of this paper). The limits are taken sequentially (Section 7 is not joined to the particle chain in a single theorem, though `rest_fluidCov` matches their interface), equilibrium thermal variance is formalized for Schwartz tests, and the remark after Proposition 5.1 on negative-Hermite paths in the volume limit is not formalized in Lean.

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | Manifest: [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v1/SHA256SUMS.txt) (`2 files: tag-time SHA256SUMS, v1 PDF`) | RFC 3161 (DigiCert): `2026-12-20 05:33:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980885** (`2026-12-20 05:50:32 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v2/SHA256SUMS.txt) (27 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:56:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980929** (`2026-12-20 13:23:47 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v3/SHA256SUMS.txt) (539 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 22:12:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981239** (`2026-12-22 22:53:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
