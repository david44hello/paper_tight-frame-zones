/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Cuts
public import TightFrameZones.Proofs.Rank31
public import TightFrameZones.Proofs.Lune
public import TightFrameZones.Proofs.Pieces
public import TightFrameZones.Proofs.Charge
public import TightFrameZones.Proofs.Simplex
public import TightFrameZones.Proofs.Select
public import TightFrameZones.Proofs.Kernel
public import TightFrameZones.Proofs.Intro
public import TightFrameZones.Proofs.Pale
public import TightFrameZones.Defs.Cuts
public import SphericalZones.Four.Cut

/-! # Statements of the tight-frame paper, second part: introduction, the rest of Section 2,
Section 3 (first failures) and Section 4 (cutting an inscribed ball) -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Introduction -/

/-- §1: one zone of half-width `α` with `0 ≤ α ≤ L` has `Φ = L`. -/
theorem one_zone_equality (hD : 2 ≤ D) (u : Fin 1 → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin 1 → ℝ) (hb : 0 ≤ β 0) (hL : β 0 ≤ L) :
    PhiEq u β L :=
  one_zone_equality_proved hD u hu β hb hL

/-- §1: for a covering the inequality is the zone theorem. -/
theorem covering_case (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (hcov : uncovered u β = ∅) :
    componentBound u β :=
  covering_case_proved hD hn u hu β hb hL hcov

/-- §1: for one pair of cells and `B < L` the union of the zones lies in a zone of half-width
`B`, and the inequality holds. -/
theorem one_pair_case (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L)
    (hm : (components u β).ncard ≤ 2) (hB : ∑ i, β i < L) :
    (∃ x : Vec D, ‖x‖ = 1 ∧ ∀ i, zone u β i ⊆ {y | ‖y‖ = 1 ∧ |⟪x, y⟫| ≤ sin (∑ j, β j)}) ∧
      componentBound u β :=
  one_pair_case_proved hD hn u hu β hb hL hm hB

/-- §1: at zero widths the closures of the cells (chambers) cover the sphere, and the
inequality holds. -/
theorem zero_width_case (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) :
    (∀ x : Vec D, ‖x‖ = 1 → ∃ C ∈ components u (fun _ => 0), x ∈ closure C) ∧
      componentBound u (fun _ => 0) :=
  zero_width_case_proved hD hn u hu

/-! ## Section 2: low rank, the simplex, the kernel projection -/

/-- §2.1: rank one gives nested zones. -/
theorem rank_one_nested (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (h1 : poleRank u = 1) :
    ∀ i j, zone u β i ⊆ zone u β j ∨ zone u β j ⊆ zone u β i :=
  rank_one_nested_proved u hu β hb hL h1

/-- §2.1 and Figure 1: the inequality holds for poles of rank at most two (the circle). -/
theorem low_rank_case (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (h2 : poleRank u ≤ 2) :
    componentBound u β :=
  low_rank_case_proved hD hn u hu β hb hL h2

/-- §2.2: a tight frame of excess one satisfies the inequality at every common width. -/
theorem excess_one_common_width (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hq : n = poleRank u + 1) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) :=
  excess_one_common_width_proved hD u hu htf hq α hα hαL

/-- Figure 1, the pale ranges, for tight frames: excess one at every rank, and rank two at every
excess, at every common width. -/
theorem figure_1_pale (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hpale : n = poleRank u + 1 ∨ poleRank u = 2)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) :=
  figure_1_pale_proved hD hn u hu htf hpale α hα hαL

/-- §2.2: an open cap of radius `L/n` misses all `n` great spheres; it lies in one chamber, so
`H(s) ≥ L/n` for that sign pair. -/
theorem empty_cap (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ (e : Signs n) (x : Vec D), ‖x‖ = 1 ∧ openCap x (L / n) ⊆ cell u (fun _ => 0) e ∧
      L / n ≤ chamberRadius u e :=
  empty_cap_proved hD hn u hu

/-- §2.2: for a centered regular simplex the signs of every chamber are mixed, because the
vertices sum to zero. -/
theorem simplex_mixed_signs (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (hs : RegularSimplex u)
    (hn : 2 ≤ n) (e : Signs n) (hne : (cell u (fun _ => 0) e).Nonempty) :
    (∃ i, e i = true) ∧ ∃ j, e j = false :=
  simplex_mixed_signs_proved u hu hs hn e hne

/-- §2.2: every permutation of the vertices of a centered regular simplex is realized by an
orthogonal transformation. -/
theorem simplex_orthogonal (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (hs : RegularSimplex u)
    (σ : Equiv.Perm (Fin n)) :
    ∃ T : Vec D ≃ₗᵢ[ℝ] Vec D, ∀ i, T (u i) = u (σ i) :=
  simplex_orthogonal_proved u hu hs σ

/-- §2.2: so permuting a sign pattern does not change its zero-width radius. -/
theorem simplex_permutation (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hs : RegularSimplex u) (σ : Equiv.Perm (Fin n)) (e : Signs n) :
    chamberRadius u (e ∘ σ) = chamberRadius u e :=
  simplex_permutation_proved hn u hu hs σ e

/-- §2.2: the orbit counts: `C(n,k) ≥ n` for `1 ≤ k < n/2`, and in the balanced case
`C(n,n/2)/2 ≥ C(n,2)/2 ≥ n`, for `n ≥ 5`. -/
theorem simplex_orbit_count (n : ℕ) (hn : 5 ≤ n) :
    (∀ k, 1 ≤ k → 2 * k < n → n ≤ n.choose k) ∧
      (Even n → (n.choose 2 : ℝ) / 2 ≤ (n.choose (n / 2) : ℝ) / 2 ∧
        (n : ℝ) ≤ (n.choose 2 : ℝ) / 2) :=
  simplex_orbit_count_proved n hn

/-- §2.2: for the simplex with `n ≥ 5`, a chamber with mixed signs has `n` distinct sign pairs
in its orbit, all with the same radius. -/
theorem simplex_n_pairs (hD : 2 ≤ D) (hn : 5 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hs : RegularSimplex u) (e : Signs n) (hmix : (∃ i, e i = true) ∧ ∃ j, e j = false) :
    ∃ T : Finset (Signs n), T.card = n ∧ PairFree T ∧
      ∀ e' ∈ T, (∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ) ∧ chamberRadius u e' = chamberRadius u e :=
  simplex_n_pairs_proved hD hn u hu hs e hmix

/-- §2.4: for spanning poles `P` is the orthogonal projection onto `ker U`, of rank `q`, and
`U^T F⁻¹ U s = s - Ps` is the closest vector to `s` in the row space of `U`. -/
theorem kernel_projection_facts (u : Fin n → Vec D)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) :
    kernelProjection u * kernelProjection u = kernelProjection u ∧
      (kernelProjection u).transpose = kernelProjection u ∧
      (∀ v, (poleMatrix u).mulVec ((kernelProjection u).mulVec v) = 0) ∧
      (∀ v, (poleMatrix u).mulVec v = 0 → (kernelProjection u).mulVec v = v) ∧
      Matrix.rank (kernelProjection u) = n - D ∧
      (∀ s, s - (kernelProjection u).mulVec s = (poleMatrix u).transpose.mulVec
        ((frameMatrix u)⁻¹.mulVec ((poleMatrix u).mulVec s))) ∧
      ∀ (s : Fin n → ℝ) (y : Fin D → ℝ),
        (kernelProjection u).mulVec s ⬝ᵥ (kernelProjection u).mulVec s ≤
          (s - (poleMatrix u).transpose.mulVec y) ⬝ᵥ (s - (poleMatrix u).transpose.mulVec y) :=
  kernel_projection_facts_proved u hspan

/-- After Theorem 2.2, for poles that span the space: with `q` and `C` fixed, `μ ≤ C/n` and `T ≤ C
n`, the inequality holds at every common half-width for all large `n`, without requiring `F` to be
scalar. -/
theorem theorem_2_2_large_n (C : ℝ) (hC : 0 < C) (q : ℕ) :
    ∃ N : ℕ, ∀ (D n : ℕ) (u : Fin n → Vec D), 2 ≤ D → (∀ i, ‖u i‖ = 1) →
      Submodule.span ℝ (Set.range u) = ⊤ → n = D + q →
      (⨆ i, kernelProjection u i i) ≤ C / n → (frameMatrix u)⁻¹.trace ≤ C * n → N ≤ n →
      ∀ α : ℝ, 0 ≤ α → α ≤ L → componentBound u (common n α) :=
  theorem_2_2_large_n_proved C hC q

/-! ## Section 3: where a first failure could occur -/

open Classical in
/-- Theorem 3.1, existence. Suppose that `Φ ≥ L` fails for some arrangement (`Fails`: unit poles in
some `ℝ^D`, `D ≥ 2`, half-widths in `(0, L]`), and let `n` be the least number of zones for which it
fails. Then among all `n` unit poles in `ℝ^n` with half-widths in `[0, L]` the minimum of `Φ` is
attained, and some minimizer has the fewest components. -/
theorem theorem_3_1_exists (h : ∃ n, Fails n) :
    ∃ (u : Fin (Nat.find h) → Vec (Nat.find h)) (β : Fin (Nat.find h) → ℝ), IsSelected u β :=
  theorem_3_1_exists_proved h

open Classical in
/-- Theorem 3.1. Suppose that `Φ ≥ L` fails for some arrangement, let `n` be the least number of
zones for which it fails, and take any selection as in `theorem_3_1_exists`. It has `Φ < L`,
positive half-widths, `n ≥ 5`, `3 ≤ m < n` and `3 ≤ d`. Here `d` is the rank of the poles and `m`
the number of antipodal pairs of cells. The statement counts components, so it reads `6 ≤ 2m < 2n`.
The bound `d < n` is `theorem_3_1_rank`. -/
theorem theorem_3_1 (h : ∃ n, Fails n) (u : Fin (Nat.find h) → Vec (Nat.find h))
    (β : Fin (Nat.find h) → ℝ) (hsel : IsSelected u β) :
    total u β < L ∧ (∀ i, 0 < β i) ∧ 5 ≤ Nat.find h ∧ 6 ≤ (components u β).ncard ∧
      (components u β).ncard < 2 * Nat.find h ∧ 3 ≤ poleRank u :=
  theorem_3_1_proved h u β hsel

open Classical in
/-- Theorem 3.1, the rank. Under the hypotheses of `theorem_3_1` every such selection has `d < n`.
-/
theorem theorem_3_1_rank (h : ∃ n, Fails n) (u : Fin (Nat.find h) → Vec (Nat.find h))
    (β : Fin (Nat.find h) → ℝ) (hsel : IsSelected u β) :
    poleRank u < Nat.find h :=
  theorem_3_1_rank_proved h u β hsel

open Classical in
/-- After Theorem 3.1: at five zones the selected minimum has `m, d ∈ {3, 4}`, so its excess is
one or two. -/
theorem five_zones_selected (h : ∃ n, Fails n) (h5 : Nat.find h = 5)
    (u : Fin (Nat.find h) → Vec (Nat.find h)) (β : Fin (Nat.find h) → ℝ)
    (hsel : IsSelected u β) :
    (∃ m ∈ ({3, 4} : Finset ℕ), (components u β).ncard = 2 * m) ∧
      poleRank u ∈ ({3, 4} : Finset ℕ) ∧ 5 - poleRank u ∈ ({1, 2} : Finset ℕ) :=
  five_zones_selected_proved h h5 u β hsel

/-- Equation (6), from the four-zone paper's Lemma 2.1: cutting a cell by a zone of half-width
`b` gives children with `r ≤ b + r₊ + r₋`. -/
theorem cut_one {m : ℕ} (hm : 1 ≤ m) (u : Fin (m + 1) → Vec D) (β : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) (hu : ‖u k‖ = 1) (hb : ∀ i, 0 ≤ β i) (e : Signs m) :
    radius (u ∘ k.succAbove) (β ∘ k.succAbove) e ≤
      β k + (radius u β (Four.extendSign k e true) + radius u β (Four.extendSign k e false)) :=
  cut_one_proved hm u β k hu hb e

/-- Theorem 3.1, last step: `sin²(a+b) - sin² a - sin² b = 2 sin a sin b cos(a+b) ≥ 0` for
`a, b ≥ 0`, `a + b ≤ L`. -/
theorem sin_sq_superadditive (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ L) :
    sin (a + b) ^ 2 - sin a ^ 2 - sin b ^ 2 = 2 * sin a * sin b * cos (a + b) ∧
      0 ≤ 2 * sin a * sin b * cos (a + b) :=
  sin_sq_superadditive_proved a b ha hb hab

/-- Theorem 3.1, "counting each angle once": a nonnegative array with column sums one and row sums
at most one, and angles `β_i, r_s ≥ 0` with total at most `Φ ≤ L`, satisfies `∑ A_si sin²(β_i + r_s)
≤ sin² Φ` (Birkhoff–von Neumann). -/
theorem charge_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : ι → κ → ℝ) (hA : ∀ s i, 0 ≤ A s i) (hcol : ∀ i, ∑ s, A s i = 1)
    (hrow : ∀ s, ∑ i, A s i ≤ 1) (β : κ → ℝ) (r : ι → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hr : ∀ s, 0 ≤ r s) (Φ : ℝ) (hsum : ∑ i, β i + ∑ s, r s ≤ Φ) (hΦ : Φ ≤ L) :
    ∑ s, ∑ i, A s i * sin (β i + r s) ^ 2 ≤ sin Φ ^ 2 :=
  charge_bound_proved A hA hcol hrow β r hβ hr Φ hsum hΦ

/-- Proposition 3.2, first step: in a first failure any two poles are farther apart than the sum
of their half-widths, in both orientations. -/
theorem first_failure_separated (u : Fin n → Vec D) (β : Fin n → ℝ) (hff : FirstFailure u β)
    (a b : Fin n) (hab : a ≠ b) :
    β a + β b < angle (u a) (u b) ∧ β a + β b < angle (u a) (-u b) :=
  first_failure_separated_proved u β hff a b hab

/-- Proposition 3.2, the right side. Let `D ≥ 2`, unit poles and `0 ≤ β i ≤ L`, and let `β a + β b`
be smaller than the angles between `u a` and `u b` and between `u a` and `-u b`. This holds in a
first failure (`first_failure_separated` in the library). Then the lune `W` has the inradius `(δ - β
a - β b)/2`, where `δ` is the angle between `u a` and `-u b`. -/
theorem lune_inradius (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (a b : Fin n)
    (hsep : β a + β b < angle (u a) (u b) ∧ β a + β b < angle (u a) (-u b)) :
    inradius (lune u β a b) = (angle (u a) (-u b) - β a - β b) / 2 :=
  lune_inradius_proved hD u hu β hb hL a b hsep

/-- Proposition 3.2. In a first failure let `a ≠ b` be two zones, let `W` be the intersection of the
open caps on the positive sides of `u a` and `u b`, and let `δ` be the angle between `u a` and `-u
b`. Then `0 < L - Φ + ∑_{K ⊆ W} r(K) ≤ (δ - β a - β b)/2`, where `K` runs over the components inside
`W`. The other orientations follow when the sign of a pole is changed. That the right side is the
inradius of `W` is `lune_inradius`. -/
theorem proposition_3_2 (u : Fin n → Vec D) (β : Fin n → ℝ) (hff : FirstFailure u β)
    (a b : Fin n) (hab : a ≠ b) :
    (components u β).Finite ∧
      ∀ (C CW : Finset (Set (Vec D))), (C : Set (Set (Vec D))) = components u β →
        (CW : Set (Set (Vec D))) = {K ∈ components u β | K ⊆ lune u β a b} →
        0 < L - ((∑ i, β i) + (∑ K ∈ C, inradius K) / 2) + ∑ K ∈ CW, inradius K ∧
        L - ((∑ i, β i) + (∑ K ∈ C, inradius K) / 2) + ∑ K ∈ CW, inradius K ≤
          (angle (u a) (-u b) - β a - β b) / 2 :=
  proposition_3_2_proved u β hff a b hab

/-! ## Section 4: cutting an inscribed ball -/

/-- Lemma 4.1, first assertion. Let `D ≥ 2`, `n ≥ 1`, unit poles and `0 ≤ β i ≤ L`. Let the open
ball `A` of center `p` and radius `0 < r < L` lie in the cell `Q` of the zones in `S` with the
orientation `e`, and let `W` be the set of zones outside `S` that meet `A`. Then there are finitely
many components, and the inradii of the components inside `Q` sum to at least `R(A)`. -/
theorem lemma_4_1_final (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L)
    (hA : openCap p r ⊆ parentCell u β S e) :
    (components u β).Finite ∧
      ∀ C : Finset (Set (Vec D)),
        (C : Set (Set (Vec D))) = {K ∈ components u β | K ⊆ parentCell u β S e} →
        pieceSum u β (hits u β S p r) p r ≤ ∑ K ∈ C, inradius K :=
  lemma_4_1_final_proved hD hn u hu β hb hL S e p hp r hr hrL hA

/-- Lemma 4.1, inequality (9). Let `D ≥ 2`, unit poles, `0 < β i ≤ L`, and let `S` have at least two
zones. Let the open ball `A` of center `p` and radius `0 < r < L` lie in the cell `Q` of the zones
in `S` with the orientation `e`, and let `W` be the set of zones outside `S` that meet `A`. If `W`
has at most three zones or the arrangement is a first failure, then `R(A) ≥ [r - ∑_{i ∈ W} β i]_+`.
-/
theorem lemma_4_1_loss (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : 2 ≤ S.card) (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r)
    (hrL : r < L) (hA : openCap p r ⊆ parentCell u β S e)
    (hcase : (hits u β S p r).card ≤ 3 ∨ FirstFailure u β) :
    pos (r - ∑ i ∈ hits u β S p r, β i) ≤ pieceSum u β (hits u β S p r) p r :=
  lemma_4_1_loss_proved hD u hu β hb hL S hS e p hp r hr hrL hA hcase

/-- Proposition 4.2. Let `D ≥ 2`, unit poles and `0 ≤ β i ≤ L`. Let the open ball `A` of center `p`
and radius `0 < r < L` lie in the cell `Q` of the zones in `S` with the orientation `e`, and let `W`
be the set of zones outside `S` that meet `A`. Let `W` be nonempty, and for `i ∈ W` let `u i = p sin
a_i + v_i cos a_i` with `0 ≤ a_i < L` and linearly independent unit vectors `v_i` orthogonal to `p`.
Let `H` be their Gram matrix. For a sign vector `s` on `W` put `λ_s = (sᵀ H⁻¹ s)^(-1/2)`, `t_i =
(sin r / r) λ_s cos a_i`, and `c_i = sin a_i cos r` if `s_i = +`, `c_i = -sin a_i` if `s_i = -`.
Then `b_s(A) ≥ [min_{i ∈ W} (t_i r + c_i - β i)/(1 + t_i)]_+`. -/
theorem proposition_4_2 (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L)
    (hA : openCap p r ⊆ parentCell u β S e) (a : Fin n → ℝ) (v : Fin n → Vec D)
    (hW : (hits u β S p r).Nonempty)
    (ha : ∀ i ∈ hits u β S p r, 0 ≤ a i ∧ a i < L)
    (hv : ∀ i ∈ hits u β S p r, ‖v i‖ = 1 ∧ ⟪v i, p⟫ = 0)
    (hdec : ∀ i ∈ hits u β S p r, u i = sin (a i) • p + cos (a i) • v i)
    (hind : LinearIndependent ℝ (fun i : hits u β S p r => v i))
    (s : hits u β S p r → Bool) :
    pos (⨅ i : hits u β S p r,
        (sin r / r * ((fun j => if s j then (1 : ℝ) else -1) ⬝ᵥ
            (Matrix.of fun j k : hits u β S p r => ⟪v j, v k⟫)⁻¹.mulVec
              (fun j => if s j then (1 : ℝ) else -1)) ^ (-(1 / 2 : ℝ)) * cos (a i) * r +
          (if s i then sin (a i) * cos r else -sin (a i)) - β i) /
        (1 + sin r / r * ((fun j => if s j then (1 : ℝ) else -1) ⬝ᵥ
            (Matrix.of fun j k : hits u β S p r => ⟪v j, v k⟫)⁻¹.mulVec
              (fun j => if s j then (1 : ℝ) else -1)) ^ (-(1 / 2 : ℝ)) * cos (a i))) ≤
      pieceRadius u β (hits u β S p r) p r (extendW (hits u β S p r) s) :=
  proposition_4_2_proved hD u hu β hb hL S e p hp r hr hrL hA a v hW ha hv hdec hind s

/-- Proposition 4.2, second assertion. Let `D ≥ 2`, unit poles and `0 ≤ β i ≤ L`. Let the open ball
`A` of center `p` and radius `0 < r < L` lie in the cell `Q` of the zones in `S` with the
orientation `e`, and let `W` be the set of zones outside `S` that meet `A`. Let `W` have `k ≥ 1`
zones whose poles are orthogonal to `p` and linearly independent, with Gram matrix `H`, and let `β i
≤ b` on `W`. Then `R(A) ≥ 2^k [t r - b]_+ / (1 + t)` with `t = (sin r / r) √(λ_min(H)/k)`. -/
theorem proposition_4_2_equators (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L)
    (hA : openCap p r ⊆ parentCell u β S e) (hW : (hits u β S p r).Nonempty)
    (hperp : ∀ i ∈ hits u β S p r, ⟪u i, p⟫ = 0)
    (hind : LinearIndependent ℝ (fun i : hits u β S p r => u i))
    (b : ℝ) (hβb : ∀ i ∈ hits u β S p r, β i ≤ b) :
    2 ^ (hits u β S p r).card *
        pos (sin r / r * Real.sqrt (lamMin (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫) /
          (hits u β S p r).card) * r - b) /
        (1 + sin r / r * Real.sqrt (lamMin (Matrix.of fun j k : hits u β S p r => ⟪u j, u k⟫) /
          (hits u β S p r).card)) ≤
      pieceSum u β (hits u β S p r) p r :=
  proposition_4_2_equators_proved hD u hu β hb hL S e p hp r hr hrL hA hW hperp hind b hβb

/-- After Proposition 4.2: three zones meeting `A` with equators through `p` at right angles,
`r ≤ π/6` and half-widths at most `r/5` give `t ≥ √3/π > 0.55` and pieces of total inradius
more than `1.8 r`. -/
theorem three_orthogonal_cuts (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hr6 : r ≤ π / 6)
    (hA : openCap p r ⊆ parentCell u β S e) (hk : (hits u β S p r).card = 3)
    (hperp : ∀ i ∈ hits u β S p r, ⟪u i, p⟫ = 0)
    (horth : ∀ i ∈ hits u β S p r, ∀ j ∈ hits u β S p r, i ≠ j → ⟪u i, u j⟫ = 0)
    (hβ : ∀ i ∈ hits u β S p r, β i ≤ r / 5) :
    Real.sqrt 3 / π ≤ sin r / r * Real.sqrt (1 / 3) ∧ 0.55 < Real.sqrt 3 / π ∧
      1.8 * r < pieceSum u β (hits u β S p r) p r :=
  three_orthogonal_cuts_proved hD u hu β hb hL S e p hp r hr hr6 hA hk hperp horth hβ

end TightFrameZones
