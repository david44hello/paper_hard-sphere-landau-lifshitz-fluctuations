# Newtonian Hard Spheres Generate Landau-Lifshitz Fluid Noise and Giant Temperature Fluctuations

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 20, 2026 UTC; mathematics unchanged since `v1`, Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25450961](https://doi.org/10.5281/zenodo.25450961) · [Zenodo (`v1`): 10.5281/zenodo.25439912](https://doi.org/10.5281/zenodo.25439912) · [Latest version (Zenodo): 10.5281/zenodo.25439911](https://doi.org/10.5281/zenodo.25439911)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/v2) · [`v1`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/v1) · **Lean 4 formalization:** [`lean/`](lean/) (verified with `lake comparator` using `nanoda 0.4.32`, zero custom axioms; see [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv)) · **Cryptographic timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/main/timestamps)

[Read the v2 paper](paper/hard_sphere_landau_lifshitz_fluctuations_v2.pdf) · [v2 LaTeX source](paper/hard_sphere_landau_lifshitz_fluctuations_v2.tex) · [Lean formalization](lean/README.md)

## Summary

We derive the evolution of fluctuations of a three-dimensional gas of elastic hard spheres away from equilibrium, starting from grand-canonical whole-space dynamics centered by the exact microscopic mean. On every regular Boltzmann interval with Gaussian velocity control for a smooth probability datum having spatially summable Gaussian bounds on both the density and its spatial gradient, we upgrade the finite-dimensional fluctuation theorem to joint path convergence of the phase-space field and the mass, momentum, and energy densities. A common translation of collision times controls short intervals even for recollisions with no independent time coordinate. In successive low-density, large-volume (removing the spatial cloud cutoff R first), and diffusive limits, we derive the Landau–Lifshitz momentum and temperature fluctuations along smooth nonlinear incompressible Navier–Stokes–Fourier flows with localized, well-prepared data; the collision law determines both transport coefficients and both flux noises, with equilibrium thermal variance 2/5 on any test of unit spatial L² norm. For the final Gaussian kinetic-to-fluid limit we establish the sharp order κ √(log(1/κ)) for the optimal root mean square uniform path error in a negative Hermite norm, where κ is the Knudsen number. Finally, letting an expanding bulk temperature-gradient scale R₀ → ∞ after the cloud cutoff R has been removed, we derive the transient and stationary spectra of giant temperature fluctuations on mean-zero tests, including the inverse fourth power |k|⁻⁴ and angular dependence vanishing for wave vectors parallel to the gradient, together with a growing Gaussian limit whose variance scales as √t for tests of nonzero integral. No simultaneous particle-to-fluid rate, imposed heat bath, or global fluid smoothness is claimed. Key deductions and supporting results are verified in Lean.

## Contents

- `paper/hard_sphere_landau_lifshitz_fluctuations_v2.pdf` — Version `v2` preprint (20 pages, US Letter, `amsart`; version `v1` is preserved at tag `v1`)
- `paper/hard_sphere_landau_lifshitz_fluctuations_v2.tex` — Standalone LaTeX source for version `v2`
- `lean/` — Lean 4 formalization (`Lean 4.35.0`, 32 mapped declarations, zero custom axioms)
- `comparator/` — Independent `lake comparator` challenge file and configuration (`nanoda 0.4.32`)
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)

## License and Rights

The Lean 4 formalization under `lean/` and `comparator/` is licensed under the Apache License 2.0 (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)). All rights are reserved for the preprint PDF and LaTeX source (`paper/hard_sphere_landau_lifshitz_fluctuations_v2.*`, and version `v1` at tag `v1`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | Manifest: [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (`2 files: tag-time SHA256SUMS, v1 PDF`) | RFC 3161 (DigiCert): `2026-12-20 05:33:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980885** (`2026-12-20 05:50:32 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (27 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:56:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980929** (`2026-12-20 13:23:47 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
