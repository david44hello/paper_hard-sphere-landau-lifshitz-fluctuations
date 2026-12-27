# Newtonian Hard Spheres Generate Landau-Lifshitz Fluid Noise and Giant Temperature Fluctuations

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/MLOAL.KXDAX  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25688829  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25439911  
**Hexagon Math:** https://hexagonmath.org/2612.06257

## Abstract

A gas of elastic hard spheres obeys Newton's laws and is random only at time zero. At equilibrium, its fluctuations are known to follow the fluctuating hydrodynamics of Landau and Lifshitz. We prove this for a gas with a slow flow and small temperature differences. In the limit of low density, as long as the Boltzmann equation has a regular solution, the phase-space fluctuations converge as random paths to a solution of the fluctuating Boltzmann equation. In successive limits of large volume and small Knudsen number, the fluctuations of the divergence-free momentum and of the temperature satisfy the Landau-Lifshitz equations around smooth solutions of the incompressible Navier-Stokes-Fourier equations. We also find the exact order of the error in the last limit. In a gas at rest with a temperature gradient, the temperature fluctuations become giant: for a wide temperature profile at late times, the excess of their spectrum over equilibrium grows like |k|^{-4} at small wave vectors k != 0, as predicted in 1982, and vanishes for k along the gradient.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/tree/main/lean

## Contents

- `paper/hard_sphere_landau_lifshitz_fluctuations_v5.pdf`: the paper (v5, 34 pages).
- `paper/hard_sphere_landau_lifshitz_fluctuations_v5.tex`: its LaTeX source.
- `paper/fig1_giant_fluctuations.pdf, paper/fig2_time_shift.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | Manifest: [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v1/SHA256SUMS.txt) (`2 files: tag-time SHA256SUMS, v1 PDF`) | RFC 3161 (DigiCert): `2026-12-20 05:33:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980885** (`2026-12-20 05:50:32 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v2/SHA256SUMS.txt) (27 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:56:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980929** (`2026-12-20 13:23:47 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v3/SHA256SUMS.txt) (539 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 22:12:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981239** (`2026-12-22 22:53:33 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 21:03:51 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981347** (`2026-12-23 21:18:57 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 14:30:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981851** (`2026-12-27 14:38:25 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
