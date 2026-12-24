# A guide to the statements and the proofs

Start with [the 14 compared statements](RegistryChallenge.lean). The file imports only Mathlib. All its definitions are the same, word for word, as in [Defs/All.lean](TightFrameZones/Defs/All.lean), which the library uses.

## The definitions

**Zones, components and inradii** (namespace `SphericalZones`). A point of the unit sphere is uncovered when it lies strictly outside every closed zone. A component is a connected component of the uncovered set. Its inradius is the supremum of the radii of open spherical balls contained in it, with zero included. `L` is π/2.

**The functional Φ.** `PhiAtLeast u β c` first says that there are finitely many components. Then it says, for every finite set that lists the components exactly once, that the half-widths plus half the sum of the inradii are at least `c`. Opposite components are distinct and have equal inradii, so this is the printed Φ with one inradius per antipodal pair. `componentBound u β` is the case `c = π/2`, written over all components with the bound π. `total u β` is Φ as a sum over sign patterns. `phiEq_total` in [Proofs/Bridge.lean](TightFrameZones/Proofs/Bridge.lean) proves that it equals Φ for `n ≥ 1` unit poles in dimension at least two with half-widths in `[0, π/2]`.

**Poles.** `poleRank` is the rank `d`, the dimension of the span of the poles. `TightFrame` is the tight-frame identity on this span. `excessRatio` is `ρ = (n − d)/d`, and `g(ρ) = 1/(1 + ρ) − ρ`. `frameMatrix` is the frame operator `F = UU^T`, `kernelProjection` is `P = I − U^T F⁻¹ U`, and `meanSupError` is the mean `E‖Ps‖_∞` over uniform signs.

**First failures** (Section 3). `Fails n` says that some `n` zones with positive half-widths violate the inequality. `FirstFailure` is a violation with the fewest zones. `IsSelected` is a minimizer of Φ among `n` unit poles in `ℝ^n` with half-widths in `[0, π/2]`, with the fewest components.

**Cuts** (Section 4). `parentCell` is the cell `Q` of the zones in `S`, `hits` the set `W` of the other zones that meet the ball `A(p, r)`, `pieceRadius` the number `b_s(A)` and `pieceSum` the sum `R(A)`.

**Bases** (Sections 5 and 6). `sub u S` is the subfamily of the poles in `S`, `omitted` and `maxWidth` are `e_S` and `b_S`, `farc` is `f(t) = arcsin(t^{-1/2})`, `moment` is `A_τ(K, w)` of equation (15), `avgTau` the mean over the product choices, `volProb` the probability `p_S`, and `kernelK` the matrix `K_R`.

The other definition files hold what only the supporting theorems use: [Frame](TightFrameZones/Defs/Frame.lean), [Cuts](TightFrameZones/Defs/Cuts.lean), [Basis](TightFrameZones/Defs/Basis.lean) and [Matching](TightFrameZones/Defs/Matching.lean).

## Theorem 1.1 and Corollary 2.1

`tight_frame_common_width` in [Paper/StatementsF.lean](TightFrameZones/Paper/StatementsF.lean) is the conjunction of seven statements in [Paper/Statements.lean](TightFrameZones/Paper/Statements.lean) and is proved from them. Their proofs are in [Proofs/Reversal.lean](TightFrameZones/Proofs/Reversal.lean) and [Proofs/Main.lean](TightFrameZones/Proofs/Main.lean). [Proofs/Bridge.lean](TightFrameZones/Proofs/Bridge.lean) turns lower bounds on the sum over sign patterns into statements about components.

The argument starts from a sign pattern that maximizes the norm `t` of the signed sum of the poles. Reversing one sign at a time gives `n` further sign patterns. They are distinct sign pairs because `n ≥ 3`. For each one, moving the center against the reversed pole gives a lower bound on its zero-width radius. At a common width, Φ is at least the sum of the zero-width radii of any `n` distinct sign pairs (an absent chamber counts with radius zero), and this gives `Φ ≥ √d g(ρ)`. Corollary 2.1 uses the original sign pair, whose zero-width radius is at least `1/t`, together with the `n − 1` largest reversal radii. In Lean the proof works at the given half-width `α`: it uses `α` plus the radius of a sign pattern at that width, which is at least the zero-width radius. The numerical cases then follow by arithmetic.

## Theorem 2.2

`theorem_2_2` in [Paper/Statements.lean](TightFrameZones/Paper/Statements.lean) combines two proved statements. [Proofs/ProjWitness.lean](TightFrameZones/Proofs/ProjWitness.lean) averages over all sign patterns `s`, with weights proportional to `‖F⁻¹Us‖`, the norm of the proposed center before normalization, and uses the concavity of sine to give `Φ ≥ n arcsin([1 − E‖Ps‖_∞]_+/√T)`, where `T = tr F⁻¹`. [Proofs/ProjError.lean](TightFrameZones/Proofs/ProjError.lean) bounds `E‖Ps‖_∞` by `√(μq)`, from the second moment of `Ps` and Cauchy–Schwarz, and by `√(2μ log(2n))`, from the exponential moment.

## Theorem 3.1

The statements are in [Paper/StatementsB.lean](TightFrameZones/Paper/StatementsB.lean). [Proofs/Select.lean](TightFrameZones/Proofs/Select.lean) proves the existence of the selected minimum and all its properties except the bound `d < n`. The bounds `n ≥ 5` and `m ≥ 3` come from the four-zone theorem and the two-pair theorem of the library `SphericalZones`. [Proofs/Rank31.lean](TightFrameZones/Proofs/Rank31.lean) proves `d < n`: if the poles were independent, some displacement of them would strictly shrink every cell. The printed proof varies the Gram matrix instead. Its steps are separate theorems, see Section 4 of the [audit notes](AUDIT_NOTES.md).

## Proposition 3.2

[Proofs/Lune.lean](TightFrameZones/Proofs/Lune.lean) first proves that in a first failure any two poles are farther apart than the sum of their half-widths, in both orientations (`first_failure_separated`). Then it computes the inradius of the lune (`lune_inradius`) and replaces the two zones by a single one, which gives `proposition_3_2`.

## Section 4: cutting an inscribed ball

[Proofs/Pieces.lean](TightFrameZones/Proofs/Pieces.lean) proves Lemma 4.1. The pieces of the ball lie in distinct final cells, which gives `lemma_4_1_final`. An auxiliary zone around the center of the ball turns the piece radii into the radii of an arrangement with one zone more than there are cuts. The four-zone theorem or the premise of a first failure applies to it, and this gives `lemma_4_1_loss`. [Proofs/Cuts.lean](TightFrameZones/Proofs/Cuts.lean) proves both parts of Proposition 4.2 by walking from the center in an explicit direction.

## Theorem 5.1, Lemma 6.1 and Theorem 6.2

[Proofs/BasisBound.lean](TightFrameZones/Proofs/BasisBound.lean) proves equation (12), the bound from a basis of poles. [Proofs/Matched.lean](TightFrameZones/Proofs/Matched.lean) averages it over the signs with prescribed products on the matching, with Jensen's inequality and Cauchy–Schwarz, and this gives `theorem_5_1`. [Proofs/Volume.lean](TightFrameZones/Proofs/Volume.lean) proves Lemma 6.1 with Cauchy–Binet and Cramer's rule. [Proofs/VolumeBound.lean](TightFrameZones/Proofs/VolumeBound.lean) averages over the bases as well and proves `theorem_6_2`.

## The rest of the library

The other files `Paper/Statements*.lean` state further claims of Sections 1 to 7: the low-rank and simplex cases, the ranges in Figure 1, several parent cells (Section 4.2), two nearly parallel pairs (Section 5.3), and the examples of Sections 6 and 7. Some proof steps of the paper are stated as separate theorems, also where the main Lean proof takes another route. The [map](CLAIM_MAP.tsv) gives the printed claim for each theorem.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
