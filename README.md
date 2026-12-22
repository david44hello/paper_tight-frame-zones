# Equal-width tight-frame cases and spectral bounds for the spherical zone–inradius conjecture: Lean proofs

Dave Goel

Take closed zones around great spheres of the unit sphere. Do their angular widths and the inradii of all uncovered components together add up to at least π? This is the spherical zone–inradius conjecture. In half-widths, with one inradius for each antipodal pair of components, it says Φ ≥ π/2. This repository contains Lean 4 proofs of all ten numbered results of the paper *Equal-width tight-frame cases and spectral bounds for the spherical zone–inradius conjecture* ([doi:10.5281/zenodo.25128820](https://doi.org/10.5281/zenodo.25128820)). No result from the literature is assumed. The general conjecture remains open.

## The compared theorems

`lake comparator` checks 14 theorems against [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean), a file that states them with all their definitions and imports only Mathlib. The unit poles of the zones lie in a real Euclidean space of dimension at least two.

1. **Theorem 1.1 and Corollary 2.1** (`tight_frame_common_width`). Let `n` poles form a tight frame of rank `d`, with excess `q = n − d` and one common half-width `α` with `0 ≤ α ≤ π/2`. Then Φ ≥ π/2 if `d ≥ 9` and `n ≤ 5d/4`, if `q = 2` and `n ≥ 10`, or if `q = 3` and `n ≥ 13`. For `1 ≤ a < (1 + √5)/2` it holds if `n ≤ ad` and `d ≥ (π/(2 g(a − 1)))²`, where `g(ρ) = 1/(1 + ρ) − ρ`. For `n ≥ 3` there are two explicit lower bounds on Φ.
2. **Theorem 2.2** (`theorem_2_2`). For `n ≥ 4` poles that span the space, with one common half-width, a lower bound on Φ in terms of the frame operator and the projection onto the kernel of the pole matrix. The poles need not form a tight frame.
3. **Theorem 3.1** (`theorem_3_1_exists`, `theorem_3_1`, `theorem_3_1_rank`). If the conjecture fails, take the least number `n` of zones for which it fails. Then Φ has a minimizer among all choices of `n` unit poles in `ℝⁿ` and half-widths in `[0, π/2]`, and among the minimizers one with the fewest components. Every such choice has positive half-widths, `n ≥ 5`, at least 3 and fewer than `n` antipodal pairs of components, and poles of rank at least 3 and less than `n`.
4. **Proposition 3.2** (`proposition_3_2`, `lune_inradius`). In a counterexample with the fewest zones, an upper bound for the inradii inside the intersection of two open caps, and the inradius of this intersection.
5. **Lemma 4.1** (`lemma_4_1_final`, `lemma_4_1_loss`). Take a ball inside a cell of some of the zones, and let the other zones cut it. The inradii of the components in this cell add up to at least the sum of the radii of the pieces, and this sum is at least the radius of the ball minus the half-widths of the cutting zones. The second bound needs positive half-widths, a cell of at least two zones, and at most three cutting zones or a counterexample with the fewest zones.
6. **Proposition 4.2** (`proposition_4_2`, `proposition_4_2_equators`). Explicit lower bounds for the radii of the pieces, for any number of cuts with linearly independent directions.
7. **Theorem 5.1** (`theorem_5_1`). Two lower bounds on Φ from a basis of the poles and a matching on it, for unequal half-widths. The rank of the poles is at least two and less than `n`, and the half-widths lie strictly between 0 and π/2. The bounds hold if the excess is at most three, or in a counterexample with the fewest zones.
8. **Lemma 6.1** (`lemma_6_1`). The mean of the inverse Gram matrices under volume sampling is at most an explicit matrix.
9. **Theorem 6.2** (`theorem_6_2`). The bounds of Theorem 5.1 averaged over the bases of a spanning subfamily, under the same conditions.

The library in `lean/` proves 150 further theorems. Seven are the parts of `tight_frame_common_width`. The others are further claims of the paper, among them its examples and many single steps of its proofs. They are not compared. The [map](lean/CLAIM_MAP.tsv) names the printed claim for each theorem.

## Files

- [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean): the 14 statements with all their definitions. It leaves the proofs open.
- [lean/RegistrySolution.lean](lean/RegistrySolution.lean) and [lean/comparator.json](lean/comparator.json): the proofs from the library, and the configuration for `lake comparator`. It permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- [lean/README.md](lean/README.md): the library, a guide to its files, and how to check the proofs. Lean and Mathlib have version `v4.35.0`.
- [lean/formalization.yaml](lean/formalization.yaml): the description for the registry.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
