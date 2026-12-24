<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000281](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000281&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_tight-frame-zones/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization

The paper is named on the [front page of this repository](../README.md).

All ten numbered results of the paper are proved here, with no assumed result from the literature. On the unit sphere in real Euclidean space of dimension at least two, take closed zones with unit poles. Write Φ for the sum of their half-widths and one inradius for each antipodal pair of uncovered components. The conjecture says Φ ≥ π/2. The general conjecture remains open.

## The compared theorems

Fourteen theorems of the namespace `TightFrameZones` are compared with [RegistryChallenge.lean](RegistryChallenge.lean), which repeats every definition that they use and imports only Mathlib.

| Result of the paper | Theorem in Lean | File in `TightFrameZones/Paper/` |
| --- | --- | --- |
| Theorem 1.1 and Corollary 2.1 | `tight_frame_common_width` | `StatementsF.lean` |
| Theorem 2.2 | `theorem_2_2` | `Statements.lean` |
| Theorem 3.1 | `theorem_3_1_exists`, `theorem_3_1`, `theorem_3_1_rank` | `StatementsB.lean` |
| Proposition 3.2 | `proposition_3_2`, `lune_inradius` | `StatementsB.lean` |
| Lemma 4.1 | `lemma_4_1_final`, `lemma_4_1_loss` | `StatementsB.lean` |
| Proposition 4.2 | `proposition_4_2`, `proposition_4_2_equators` | `StatementsB.lean` |
| Theorem 5.1 | `theorem_5_1` | `StatementsD.lean` |
| Lemma 6.1 | `lemma_6_1` | `StatementsC.lean` |
| Theorem 6.2 | `theorem_6_2` | `StatementsD.lean` |

The [source-to-theorem map](CLAIM_MAP.tsv) lists 164 theorems with the printed claims that they cover. The other 150 have the role `support`. Seven of them are the parts of `tight_frame_common_width`. The rest are further claims of the paper and steps of its proofs.

## The files

- `TightFrameZones/Defs/All.lean` has every definition of the 14 statements. `RegistryChallenge.lean` repeats them word for word.
- `TightFrameZones/` has the other definitions, the statements and the proofs for this paper.
- `SphericalZones/` is the Lean library of the earlier paper by the same author on up to four zones, [tag v2.01 of its repository](https://github.com/david44hello/paper_spherical-zone-inradius/tree/v2.01/lean). Its statements and proofs are the same. Its definitions of zones, components and inradii now stand in `TightFrameZones/Defs/All.lean`.

The [proof guide](WHAT_TO_READ.md) explains the definitions and the proofs. The [audit notes](AUDIT_NOTES.md) describe how the statements model the paper, where a Lean proof takes another route than the printed one, and what is not formalized.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash, Python 3 and GNU coreutils. In this directory run

```sh
bash scripts/check.sh
```

Lake uses the toolchain and the dependencies that are pinned in this directory. The command checks the statement hashes, builds both libraries and the two comparison files, and prints the axioms of each theorem in the map. The 14 open proof warnings in `RegistryChallenge.lean` are deliberate. A successful run ends with

```text
Verified 164 mapped declarations, including all 14 compared theorems.
```

To compare the library with the 14 statements, run in the same directory

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config=comparator.json
```

It ends with `Your solution is okay!`. The `export` line puts `nanoda_bin`, a checker that comes with Lean, on the `PATH`. `lake comparator` also needs `bubblewrap`.

`bash scripts/kernel_replay.sh` replays both libraries with Lean's kernel and gives one export of them to six checkers. It is a longer, separate check.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
