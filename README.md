# Newtonian Hard Spheres Generate Landau-Lifshitz Fluid Noise and Giant Temperature Fluctuations

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (First version: December 20, 2026 UTC; Lean formalization forthcoming; polished version of paper forthcoming)  
**Preprint:** [Zenodo (`v1`): 10.5281/zenodo.25439912](https://doi.org/10.5281/zenodo.25439912) · [Latest version (Zenodo): 10.5281/zenodo.25439911](https://doi.org/10.5281/zenodo.25439911)  
**GitHub release tag:** `v1`

[Read the v1 paper](paper/hard_sphere_landau_lifshitz_fluctuations_v1.pdf) · [v1 LaTeX source](paper/hard_sphere_landau_lifshitz_fluctuations_v1.tex)

## Summary

We derive the evolution of fluctuations of a three-dimensional gas of elastic hard spheres away from equilibrium, starting from grand-canonical whole-space dynamics centered by the exact microscopic mean. On every regular Boltzmann interval with Gaussian velocity control for a smooth probability datum having spatially summable Gaussian bounds on both the density and its spatial gradient, we upgrade the finite-dimensional fluctuation theorem to joint path convergence of the phase-space field and the mass, momentum, and energy densities. A common translation of collision times controls short intervals even for recollisions with no independent time coordinate. In successive low-density, large-volume (removing the spatial cloud cutoff R first), and diffusive limits, we derive the Landau–Lifshitz momentum and temperature fluctuations along smooth nonlinear incompressible Navier–Stokes–Fourier flows with localized, well-prepared data; the collision law determines both transport coefficients and both flux noises, with equilibrium thermal variance 2/5 on any test of unit spatial L² norm. For the final Gaussian kinetic-to-fluid limit we establish the sharp order κ √(log(1/κ)) for the optimal root mean square uniform path error in a negative Hermite norm, where κ is the Knudsen number. Finally, letting an expanding bulk temperature-gradient scale R₀ → ∞ after the cloud cutoff R has been removed, we derive the transient and stationary spectra of giant temperature fluctuations on mean-zero tests, including the inverse fourth power |k|⁻⁴ and angular dependence vanishing for wave vectors parallel to the gradient, together with a growing Gaussian limit whose variance scales as √t for tests of nonzero integral. No simultaneous particle-to-fluid rate, imposed heat bath, or global fluid smoothness is claimed.

## Files

- `paper/hard_sphere_landau_lifshitz_fluctuations_v1.pdf` — Version v1 preprint (20 pages, US Letter)
- `paper/hard_sphere_landau_lifshitz_fluctuations_v1.tex` — Standalone LaTeX source (`amsart`) for version v1

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 05:33:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980885** (`2026-12-20 05:50:32 UTC`)

The tag-time `SHA256SUMS` manifest certified by each proof is preserved verbatim at its release tag.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
