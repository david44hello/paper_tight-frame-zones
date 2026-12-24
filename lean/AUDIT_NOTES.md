# Audit notes

These notes describe what the Lean files state, how they model the paper, and what they leave out. The paper is *Equal-width tight-frame cases and spectral bounds for the spherical zone–inradius conjecture* by Dave Goel. Its numbering is that of version 1.00. Lean 4 v4.35.0 and Mathlib v4.35.0 are pinned in this directory.

## 1. What is compared and what is not

Fourteen theorems are compared with [RegistryChallenge.lean](RegistryChallenge.lean). Together they state all ten numbered results of the paper: Theorem 1.1 with Corollary 2.1, Theorem 2.2, Theorem 3.1, Proposition 3.2, Lemma 4.1, Proposition 4.2, Theorem 5.1, Lemma 6.1 and Theorem 6.2. The comment of each theorem names all its hypotheses.

- `tight_frame_common_width` (Theorem 1.1 and Corollary 2.1) is the conjunction of seven statements of the library and is proved from them. The seven also appear in the map with the role `support`. They are the parts of this theorem, not further conclusions. Part (iii) is the bound in the proof of Corollary 2.1.
- Theorem 3.1 is three theorems: the existence of the selected minimum, its properties, and the bound `d < n`.
- `lune_inradius` is the last sentence of Proposition 3.2. It is stated for any two poles that are separated as in a first failure. In a first failure this separation follows from `proposition_3_2`, applied to `u_b` and to `-u_b`, because the middle term there is positive. The library also proves it directly (`first_failure_separated`).
- Lemma 4.1, its second assertion included, and Proposition 4.2 are two theorems each.

Every other theorem in the [map](CLAIM_MAP.tsv) has the role `support`. The build proves each one, and the check prints its axioms. None of them is compared with a separately written statement.

## 2. Modelling choices

- Φ adds the half-widths and one inradius for each antipodal pair of
  components. `PhiAtLeast u β c` states `Φ ≥ c`. It includes the finiteness
  of the set of components, and it quantifies over every finite set listing
  the components exactly once. `componentBound u β` is the printed
  inequality `Φ ≥ L` with `L = π/2`, written over all components with the
  bound π. The library proves that the sum over pairs is half the sum over
  all components.
- The poles lie in `ℝ^D` with `D ≥ 2`. The pole rank `d` is the dimension of
  their span, which may be a proper subspace. A tight frame means
  `∑ ⟨u_i, x⟩² = (n/d)‖x‖²` for every `x` in the span. For given half-widths
  the radii depend only on the Gram matrix (`radius_gram_invariant`), so working in
  `ℝ^D` instead of `ℝ^d` loses no generality.
- Theorem 1.1, Corollary 2.1 and Theorem 2.2 also
  allow `α = 0`, extending the paper's initial convention of positive
  half-widths. The bounds on Φ in Sections 5 and 6 keep the paper's standing
  hypotheses: half-widths in `(0, π/2)` and either excess at most three or a
  first failure.
- Three definitions are written without the usual notation: the tight-frame condition uses the coordinate form
  `∑ k, x k * u i k` of the scalar product `⟪u i, x⟫`, and `PhiAtLeast` and the
  mean error use the numeral `((2 : ℕ) : ℝ)`. Each is definitionally equal to
  its form with `⟪u i, x⟫` and `2`; [Proofs/DefsForm.lean](TightFrameZones/Proofs/DefsForm.lean)
  states these equalities.
- Theorem 1.1's last assertion is stated both with the explicit threshold
  from its proof and in the printed form "for d sufficiently large in terms
  of a". The statement asks for `1 ≤ a`. Since `n ≥ d`, smaller `a` would
  make the hypothesis `n ≤ ad` impossible.
- Theorem 3.1 speaks about the least number `n` of zones for which the inequality fails, over all dimensions. In Lean, `h : ∃ n, Fails n` is the hypothesis that it fails at all, and `Nat.find h` is this least number. The minimum is taken over `n` unit poles in `ℝ^n`, as in the paper. The number of components is `2m`, so the bounds on `m` read `6 ≤ 2m < 2n`.
- A first failure has poles in some `ℝ^D` with `D ≥ 2`, half-widths in `(0, π/2]`, and no violation with fewer zones in any dimension.
- Lemma 6.1 and Theorem 6.2 are stated for poles that span `ℝ^D`, so there `d = D`. The paper writes the frame operator in coordinates on the span of the poles, which is the same. Theorem 5.1 allows poles that span a proper subspace.
- In Lemma 6.1 the vectors need not have length one. The inequality between matrices is stated through their quadratic forms.
- In Proposition 4.2 the angles `a_i` and the tangent vectors `v_i` are given, with the equation `u_i = p sin a_i + v_i cos a_i` as a hypothesis. As in the paper, `a_i ≥ 0` means that the cutting poles point to the side of `p`. A change of the sign of a pole does not change its zone. The least eigenvalue of `H` in the second assertion is the smallest Rayleigh quotient of `H`.
- The first assertion of Lemma 4.1 and Proposition 4.2 allow half-widths in `[0, π/2]`. Inequality (9) of Lemma 4.1 asks for half-widths in `(0, π/2]` and for at least two zones in `S`, as in the paper.

## 3. What the compared proofs use

No theorem takes a result from the literature as a hypothesis. The proofs use Mathlib and the library `SphericalZones` of the earlier paper on up to four zones, which is part of this package and is proved in the same build.

- **Without the four-zone theorem and the two-pair theorem:** `tight_frame_common_width`, `theorem_2_2`, `theorem_3_1_exists`, `proposition_3_2`, `lune_inradius`, `lemma_4_1_final`, `proposition_4_2`, `proposition_4_2_equators` and `lemma_6_1`. They use at most basic facts of `SphericalZones` about cells, signed radii, the reversal of signs and the merging of two zones. `lemma_6_1` uses no theorem of that library.
- **With both theorems:** `theorem_3_1` and `theorem_3_1_rank` (`up_to_four` and `at_most_two_pairs`), and `lemma_4_1_loss`, `theorem_5_1` and `theorem_6_2` (`four_sign_bound` and `two_pair_bound`, the forms with sign patterns). The paper uses the four-zone theorem at the same places.

`tight_frame_common_width` uses the proof files `Bridge`, `Main` and `Reversal` and nine theorems of `SphericalZones` directly: `components_image`, `inradius_eq_radius`, `le_radius_of_fits`, `oriented_unit`, `radius_neg_sign`, `radius_nonneg`, `reverseSigns_ne`, `reverseSigns_reverseSigns` and `sum_live_radius`. `theorem_2_2` uses the proof files `Bridge`, `ProjError` and `ProjWitness` and seven of them: `components_image`, `inradius_eq_radius`, `le_radius_of_fits`, `oriented_unit`, `radius_add_le`, `radius_nonneg` and `sum_live_radius`.

## 4. Where a Lean proof takes another route

In each case below, the result is proved, and the printed steps are also
stated and proved as separate lemmas, except where a note says otherwise.

1. Theorem 1.1, the linear bound. The main proof uses an upper frame
   estimate and a one-sided bound on inner products after sign changes.
   The printed steps are `tight_frame_inner_le`, `tight_frame_op_norm` and
   `reversal_chain`.
2. Theorem 3.1, the rank assertion. The main proof moves poles along
   tangent directions. The printed Gram-variation argument is stated as
   standalone lemmas, from `gram_variation_admissible` to `charge_upper`.
   Their application to the selected minimizer is a deduction, not a
   separate statement.
3. Lemma 4.1. The main proof needs only that each auxiliary radius is at
   most the corresponding piece radius. `auxiliary_cells_are_pieces`,
   `pieces_distinct_cells` and `auxiliary_zone_total` state the printed
   identification.
4. The block bound (19). The main proof bounds two dual vectors directly.
   `block_cross_norm`, `schur_complement_bound` and `inverse_block_bound`
   state the printed matrix steps.
5. Lemma 6.1. The main proof evaluates the minor sum directly.
   `det_coeff_minors`, `adj_coeff_kernelK` and `gram_frame_eigen` state the
   printed coefficient argument.
6. The simplex case of Section 2.2 for `n ≥ 5`. `excess_one_common_width`
   has its own proof. `simplex_common_width_via_chambers` follows the
   printed route through the empty cap and the chamber bound.
7. Theorem 3.1, the selection. Lean chooses the least component count with
   the well-ordering of the natural numbers, and extends the conjecture to
   zero widths by widening every half-width instead of by continuity. The
   printed claims are `components_ncard_le` (at most `2^n` components) and
   `zero_width_extension`.
8. The two-center bound of Section 4.2. `two_centers` is proved
   algebraically; `two_centers_normalized` and `cos_or_sin_ge` state the
   printed steps.
9. Theorem 5.1. Its proof gets convexity and monotonicity of
   `f(t) = arcsin(t^{-1/2})` by composing convex functions;
   `farc_deriv` states the printed derivative.
10. The Section 6 examples. The proof of the simplex example bounds `Z`
    directly, and the subfamily example uses `sin 0.39 < 0.39`;
    `simplex_17_numerics` and `farc_32_5` state the printed values.
11. Lemma 6.1, the coefficient of `t^{d−1}`. `adj_coeff_kernelK` is proved
    from `det_coeff_minors` and the minor identity, not by the printed
    eigenvector computation. The eigenvalue facts that computation uses
    are `gram_frame_eigen`.

## 5. What is not formalized

All ten numbered results are proved. The following steps of printed proofs are not separate theorems, or only in part. They concern the printed proof of `d < n` in Theorem 3.1. The Lean proof of this bound takes another route and does not need them.

1. "A smooth upper bound": `local_inverse_bound` gives a local inverse with its strict derivative at one point and the printed directional derivatives. That the bound is smooth on a neighbourhood of the Gram matrix, and its full matrix differential, are not stated.
2. "The stationarity identity": `stationarity_box` is stated for abstract smooth bounds. That the actual sum of the bounds has a local minimum at the Gram matrix of the selected minimizer is not a separate theorem. The same holds for the application of the other Gram-variation lemmas to this minimizer.
3. The positivity `∑_s p_s > 0` is immediate from one sign pattern with `h_s > 0` and is not a theorem of its own.

The open questions, the history and the citations of earlier work in the paper are not claims of this formalization.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
