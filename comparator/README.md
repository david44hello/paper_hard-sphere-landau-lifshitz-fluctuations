# Comparator Challenge

`Challenge.lean` states all 151 theorems of [CLAIM_MAP.tsv](../lean/CLAIM_MAP.tsv) without proofs. With the configuration `comparator.json`, `lake comparator` checks that `../lean/` proves exactly these statements, that no axioms beyond `propext`, `Classical.choice` and `Quot.sound` are used, and that the proofs pass the kernel.

The definitions are not repeated here. `Challenge.lean` imports them from `../lean/HardSphereFluctuations/Defs/`, so they have to be read there. The published results that Theorem 2.1, Lemma 2.2 and Proposition 5.1 take as hypotheses are among these definitions, in `HardSphereInputs.lean` and `ExpansionInputs.lean`. The definitions for Lemma 6.2 also use `../lean/HardSphereFluctuations/Lemma62/AdjointCommon.lean`.

## How to run

`lake comparator` needs `bubblewrap`. From the root of the repository, make a copy of `lean/` that also holds the three files of this folder:

```bash
cp -r lean ../comparison
cp comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml ../comparison/
cd ../comparison
lake exe cache get
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config=comparator.json
lake comparator --paranoid --config=comparator.json
```

The `export` line is needed because `lake comparator` looks for `nanoda_bin` on the `PATH`. Each of the two comparisons exits 0 and prints `Your solution is okay!`.

- **Standard mode** uses Lean's default kernel and the `nanoda` that comes with Lean.
- **Paranoid mode** also uses the other checkers that come with Lean: `leanchecker-paranoid`, `lean4lean`, `con-leche` and `con-ron`.
- **Another version of `nanoda`** can be used in standard mode. Remove `enable_nanoda` from a copy of `comparator.json` and add `"external_kernels": {"nanoda": ["<path to nanoda_bin>"]}`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
