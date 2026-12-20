# Comparator Challenge

This folder holds the independent statement challenge (`Challenge.lean`) and configuration (`comparator.json`) for checking all 32 declarations in `../lean/` with `lake comparator`.

## Modes Checked

From a workspace exposing both `HardSphereFluctuations` and `Challenge` (using `comparator/lakefile.toml` and `comparator/comparator.json`, with `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`):

- **Standard mode:** `lake comparator --config=comparator.json` (Lean default kernel and bundled `nanoda`).
- **Paranoid mode:** `lake comparator --paranoid --config=comparator.json` (Lean default kernel, Lean paranoid kernel, `lean4lean`, bundled `nanoda`, `con-leche`, and `con-ron`).
- **Standalone `nanoda 0.4.32` mode:** configure `"external_kernels": { "nanoda": ["<path-to-nanoda-0.4.32>"] }` with `enable_nanoda` omitted or `false`, and run `lake comparator --config=<config>`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
