# Lean 4 Formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hard-sphere-landau-lifshitz-fluctuations).

This folder formalizes Theorems 2.1, 4.1, 6.1, and 7.1, Proposition 5.1, Lemmas 2.2, 3.1, and 6.2, Corollary 7.2, and Remarks 2.3 and 7.3 of the paper, together with unconditional Mathlib proofs of the core kinetic time-shift, pair-speed, discrepancy-decay, elastic-collision, three-dimensional Gaussian-moment, moving-background positivity and bootstrap, finite-cloud rescaling and series-summability, optimal non-Gaussian coupling lower-bound, and bulk spectral-integral deductions. The formalization uses Lean's three standard axioms with no custom axioms; external kinetic and analytic inputs (OpenAI, September 23, 2026, together with Deng–Hani–Ma v3/v4, classical PDE, Fredholm, Sobolev, Gaussian, and Skorokhod foundations) enter explicitly as structure hypotheses.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof guide, scope of each claim, external inputs, and verification record.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain`) and run from the `lean/` directory:

```bash
bash scripts/check.sh
```

The command exits 0 and ends with:

```text
Audited 32 distinct declarations across 32 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
