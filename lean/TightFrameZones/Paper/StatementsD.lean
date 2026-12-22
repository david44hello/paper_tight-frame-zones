/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Examples6
public import TightFrameZones.Proofs.VolumeBound
public import TightFrameZones.Proofs.Matched
public import TightFrameZones.Proofs.Pairs
public import TightFrameZones.Proofs.Plane
public import TightFrameZones.Proofs.Theory3
public import TightFrameZones.Defs.Matching
public import SphericalZones.Four.Cut

/-! # Statements of the tight-frame paper, fourth part: Theorem 5.1, two nearly parallel pairs
(Section 5.3), Theorem 6.2 and its examples, the active set in Theorem 3.1, and the discussion -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Section 5.2: keeping selected signs together -/

/-- §5.2, after (15): `A_τ(K, w)` is the mean quadratic form of `(w_i s_i)_i` over the uniform
signs with the prescribed products `s_i s_j = τ_ij` on the edges (`K` symmetric). -/
theorem moment_mean {d : ℕ} (M : Matching d) (τ : M.edges → Bool)
    (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.transpose = K) (w : Fin d → ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
        signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1),
      ∑ i, ∑ j, K i j * (w i * signVec s i) * (w j * signVec s j)) /
      (Finset.univ.filter (fun s : Signs d => ∀ e : M.edges,
        signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1)).card =
      moment M τ K w :=
  moment_mean_proved M τ K hK w

/-- Theorem 5.1. Let `D ≥ 2`, unit poles of rank `d` with `2 ≤ d < n`, `0 < β i < L`, and let (i) `n
- d ≤ 3` or (ii) the arrangement be a first failure. Let `S` be a basis, so `d` linearly independent
poles, `M` a matching on `S` and `K = G_S⁻¹`. Put `B = ∑ β i`, let `e_S` be the sum of the
half-widths outside `S`, `b_S` the largest one in `S`, and `X_τ`, `Y_τ`, `Z_τ` the moments `A_τ(K,
w)` for `w = 1`, `sin β`, `cos β`. With `f(t) = arcsin(t^(-1/2))` and the uniform mean `E_τ` over
the product choices, `Φ ≥ B + 2^(d-1) E_τ[f(X_τ) - b_S - e_S]_+` and `Φ ≥ B + 2^(d-1) E_τ[[1 -
√Y_τ]_+² / √Z_τ - e_S]_+`. -/
theorem theorem_5_1 (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (hd : 2 ≤ poleRank u)
    (hnd : poleRank u < n) (S : Finset (Fin n)) (hS : S.card = poleRank u)
    (hind : LinearIndependent ℝ (sub u S)) (hcase : n - poleRank u ≤ 3 ∨ FirstFailure u β)
    (M : Matching S.card) :
    PhiAtLeast u β ((∑ i, β i) + 2 ^ (S.card - 1) * avgTau M (fun τ =>
        pos (farc (moment M τ (gram (sub u S))⁻¹ 1) - maxWidth β S - omitted β S))) ∧
      PhiAtLeast u β ((∑ i, β i) + 2 ^ (S.card - 1) * avgTau M (fun τ =>
        pos (pos (1 - Real.sqrt (moment M τ (gram (sub u S))⁻¹ fun k => sin (sub β S k))) ^ 2 /
          Real.sqrt (moment M τ (gram (sub u S))⁻¹ fun k => cos (sub β S k)) -
            omitted β S))) :=
  theorem_5_1_proved hD u hu β hb hL hd hnd S hS hind hcase M

/-! ## Section 5.3: two nearly parallel pairs -/

/-- §5.3: five equal half-widths in rank four, a basis split into two matched pairs, and
`X_* = min_τ X_τ`: `Φ ≥ 5α + 2[f(X_*) - 2α]_+ ≥ 2 f(X_*) + α`; a violation therefore requires
`α < π/10` and `X_* > csc²((L - α)/2) = 2/(1 - sin α)` (18). -/
theorem two_pairs (hD : 2 ≤ D) (u : Fin 5 → Vec D) (hu : ∀ i, ‖u i‖ = 1) (hd : poleRank u = 4)
    (α : ℝ) (hα : 0 < α) (hαL : α < L) (S : Finset (Fin 5)) (hS : S.card = 4)
    (hind : LinearIndependent ℝ (sub u S)) (M : Matching S.card) (hM : M.edges.card = 2)
    (Xs : ℝ) (hXs : ∃ τ, Xs = moment M τ (gram (sub u S))⁻¹ 1)
    (hmin : ∀ τ, Xs ≤ moment M τ (gram (sub u S))⁻¹ 1) :
    PhiAtLeast u (common 5 α) (5 * α + 2 * pos (farc Xs - 2 * α)) ∧
      2 * farc Xs + α ≤ 5 * α + 2 * pos (farc Xs - 2 * α) ∧
      (¬ componentBound u (common 5 α) →
        α < π / 10 ∧ 1 / sin ((L - α) / 2) ^ 2 < Xs) ∧
      1 / sin ((L - α) / 2) ^ 2 = 2 / (1 - sin α) :=
  two_pairs_proved hD u hu hd α hα hαL S hS hind M hM Xs hXs hmin

/-- §5.3: for a pair of unit vectors with correlation `c`, `|c| < 1`, the smaller signed quadratic
form of the inverse Gram matrix is `2(1 - |c|)/(1 - c²) = 2/(1 + |c|)`. -/
theorem pair_quadratic (c : ℝ) (hc : |c| < 1) :
    min (![1, 1] ⬝ᵥ (!![1, c; c, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.mulVec ![1, 1])
        (![1, -1] ⬝ᵥ (!![1, c; c, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.mulVec ![1, -1]) =
      2 * (1 - |c|) / (1 - c ^ 2) ∧ 2 * (1 - |c|) / (1 - c ^ 2) = 2 / (1 + |c|) :=
  pair_quadratic_proved c hc

/-- Equation (19): for poles `v₀, v₁` and `v₂, v₃` forming a basis, with within-pair inner products
`c₁, c₂` and `cos γ` the largest inner product of unit vectors of the two spans,
`X_* ≤ (2/(1+|c₁|) + 2/(1+|c₂|)) / sin² γ` for the matching of the two pairs; the right side stays at most `4/sin²γ` while
`tr(G_S⁻¹) ≥ 2/(1 - c₁²)`. -/
theorem block_bound (v : Fin 4 → Vec D) (hv : ∀ i, ‖v i‖ = 1) (hind : LinearIndependent ℝ v)
    (M : Matching 4) (hM : M.edges = {(0, 1), (2, 3)}) (cosγ : ℝ)
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v 0, v 1}, ∃ y ∈ Submodule.span ℝ {v 2, v 3},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ) :
    (∃ τ : M.edges → Bool, moment M τ (gram v)⁻¹ 1 ≤
      (2 / (1 + |⟪v 0, v 1⟫|) + 2 / (1 + |⟪v 2, v 3⟫|)) / (1 - cosγ ^ 2)) ∧
      (2 / (1 + |⟪v 0, v 1⟫|) + 2 / (1 + |⟪v 2, v 3⟫|)) / (1 - cosγ ^ 2) ≤ 4 / (1 - cosγ ^ 2) ∧
      2 / (1 - ⟪v 0, v 1⟫ ^ 2) ≤ (gram v)⁻¹.trace :=
  block_bound_proved v hv hind M hM cosγ hγ

/-! ## Section 6: Theorem 6.2 and its examples -/

/-- Theorem 6.2. Let `n > D ≥ 2` unit poles span `ℝ^D`, `0 < β i < L`, and let (i) `n - D ≤ 3` or
(ii) the arrangement be a first failure. Let `R` be a subfamily that spans `ℝ^D`, `M` a matching on
`R` and `K = K_R` as in `lemma_6_1`. Let `b̄` be the mean of the largest half-width in `S` over
volume sampling of `D`-subsets `S` of `R`, and let `ē` be the sum of the half-widths outside `R` and
of `(1 - u_iᵀ F_R⁻¹ u_i) β i` over `i ∈ R`. With `B`, `f`, `E_τ` and the moments as in
`theorem_5_1`, `Φ ≥ B + 2^(D-1) E_τ[f(X_τ) - b̄ - ē]_+` and `Φ ≥ B + 2^(D-1) E_τ[[1 - √Y_τ]_+² /
√Z_τ - ē]_+`. -/
theorem theorem_6_2 (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i < L) (hnd : D < n)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hcase : n - D ≤ 3 ∨ FirstFailure u β)
    (R : Finset (Fin n)) (hR : Submodule.span ℝ (Set.range (sub u R)) = ⊤)
    (M : Matching R.card) :
    PhiAtLeast u β ((∑ i, β i) + 2 ^ (D - 1) * avgTau M (fun τ =>
        pos (farc (moment M τ (kernelK (sub u R)) 1) -
          (∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin R.card)),
            volProb (sub u R) S * maxWidth (sub β R) S) -
          (omitted β R + ∑ k, (1 - (fun l => sub u R k l) ⬝ᵥ
            (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) * sub β R k)))) ∧
      PhiAtLeast u β ((∑ i, β i) + 2 ^ (D - 1) * avgTau M (fun τ =>
        pos (pos (1 - Real.sqrt (moment M τ (kernelK (sub u R)) fun k => sin (sub β R k))) ^ 2 /
            Real.sqrt (moment M τ (kernelK (sub u R)) fun k => cos (sub β R k)) -
          (omitted β R + ∑ k, (1 - (fun l => sub u R k l) ⬝ᵥ
            (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) * sub β R k)))) :=
  theorem_6_2_proved hD u hu β hb hL hnd hspan hcase R hR M

/-- Equation (24), for poles that span the space with `2 ≤ D < n` and a common half-width `0 < α <
L`, under (i) `n - D ≤ 3` or (ii) a first failure: the full frame and the empty matching give `Φ ≥
nα + 2^{D-1} [arcsin (1/√((q+1) tr F⁻¹)) - (q+1)α]_+`. -/
theorem plain_bound (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hnd : D < n) (α : ℝ) (hα : 0 < α)
    (hαL : α < L) (hcase : n - D ≤ 3 ∨ FirstFailure u (common n α)) :
    PhiAtLeast u (common n α) (n * α + 2 ^ (D - 1) *
      pos (arcsin (1 / Real.sqrt ((((n : ℝ) - D) + 1) * (frameMatrix u)⁻¹.trace)) -
        (((n : ℝ) - D) + 1) * α)) :=
  plain_bound_proved hD u hu hspan hnd α hα hαL hcase

/-- §6, five poles of rank four: if `0 < α ≤ 0.092` and `Φ < L`, then `8 f(2 tr F⁻¹) < L + 11α`,
`tr F⁻¹ > 4.966`, `λ_min(F) < 0.8055` and `‖F - (5/4) I‖ > 0.4445`. -/
theorem five_poles_rank_four (u : Fin 5 → Vec 4) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (α : ℝ) (hα : 0 < α) (hα' : α ≤ 0.092)
    (hviol : ¬ componentBound u (common 5 α)) :
    8 * farc (2 * (frameMatrix u)⁻¹.trace) < L + 11 * α ∧ 4.966 < (frameMatrix u)⁻¹.trace ∧
      lamMin (frameMatrix u) < 0.8055 ∧
      ∃ x : Fin 4 → ℝ, ∑ k, x k ^ 2 = 1 ∧
        0.4445 < |x ⬝ᵥ (frameMatrix u - (5 / 4 : ℝ) • 1).mulVec x| :=
  five_poles_rank_four_of plain_bound_proved u hu hspan α hα hα' hviol

/-- §6: averaging over the products of a matching keeps the mean `E_τ X_τ = tr K_R`, and a nonzero
matched entry of `K_R` makes `E_τ f(X_τ) > f(tr K_R)`, so the bound strictly increases whenever
its positive part is nonzero. -/
theorem matching_improvement {m : ℕ} (V : Fin m → Vec D) (hV : ∀ i, ‖V i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) (M : Matching m)
    (hM : ∃ e ∈ M.edges, kernelK V e.1 e.2 ≠ 0) :
    avgTau M (fun τ => moment M τ (kernelK V) 1) = (kernelK V).trace ∧
      farc (kernelK V).trace < avgTau M (fun τ => farc (moment M τ (kernelK V) 1)) ∧
      ∀ c : ℝ, c < farc (kernelK V).trace →
        pos (farc (kernelK V).trace - c) <
          avgTau M (fun τ => pos (farc (moment M τ (kernelK V) 1) - c)) :=
  matching_improvement_of lemma_6_1_proved volume_sampling_probs_proved V hV hspan M hM

/-- §6: six unit vertices of a regular simplex in `ℝ⁵` with half-widths `17°, 1°, 1°, 1°, 1°, 1°`:
the empty-matching test (23) gives a value above `1.66 > L` that bounds `Φ`, so the inequality
holds; the empty-matching test (22) gives less than `1.13`. -/
theorem simplex_17_example (u : Fin 6 → Vec 5) (hu : ∀ i, ‖u i‖ = 1) (hs : RegularSimplex u)
    (β : Fin 6 → ℝ) (hβ0 : β 0 = 17 * π / 180) (hβ : ∀ i, i ≠ 0 → β i = π / 180) :
    1.66 < (∑ i, β i) + 2 ^ 4 * pos (pos (1 - Real.sqrt (∑ i, (kernelK u) i i * sin (β i) ^ 2)) ^ 2 /
        Real.sqrt (∑ i, (kernelK u) i i * cos (β i) ^ 2) -
          ∑ k, (1 - (fun l => u k l) ⬝ᵥ (frameMatrix u)⁻¹.mulVec (fun l => u k l)) * β k) ∧
      PhiAtLeast u β ((∑ i, β i) + 2 ^ 4 * pos (pos (1 - Real.sqrt (∑ i, (kernelK u) i i *
        sin (β i) ^ 2)) ^ 2 / Real.sqrt (∑ i, (kernelK u) i i * cos (β i) ^ 2) -
          ∑ k, (1 - (fun l => u k l) ⬝ᵥ (frameMatrix u)⁻¹.mulVec (fun l => u k l)) * β k)) ∧
      componentBound u β ∧
      (∑ i, β i) + 2 ^ 4 * pos (farc (kernelK u).trace -
        (∑ S ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 6)), volProb u S * maxWidth β S) -
        ∑ k, (1 - (fun l => u k l) ⬝ᵥ (frameMatrix u)⁻¹.mulVec (fun l => u k l)) * β k) < 1.13 :=
  simplex_17_example_of theorem_6_2_proved u hu hs β hβ0 hβ

/-- §6, a subfamily in a first failure: five simplex poles in `ℝ⁴` at half-width `4°` and ten
further poles at `0.1°` are never a first failure. -/
theorem subfamily_example (u : Fin 15 → Vec 4) (hu : ∀ i, ‖u i‖ = 1)
    (hs : ∀ i j : Fin 15, i < 5 → j < 5 → i ≠ j → ⟪u i, u j⟫ = -1 / 4) (β : Fin 15 → ℝ)
    (hβ5 : ∀ i : Fin 15, i < 5 → β i = 4 * π / 180) (hβ10 : ∀ i : Fin 15, 5 ≤ i → β i = π / 1800) :
    ¬ FirstFailure u β :=
  subfamily_example_of theorem_6_2_proved u hu hs β hβ5 hβ10

/-! ## Section 3: the active set at a maximizing center -/

/-- Theorem 3.1, "a smooth upper bound": for poles that span the space, at a maximizing center `x`
of a sign pattern whose angles `β_i + h` lie in `(0, L)`, `x` is a nonzero nonnegative combination
of the active signed poles. -/
theorem active_combination (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (hspan : Submodule.span ℝ (Set.range u) = ⊤) (β : Fin n → ℝ)
    (e : Signs n) (x : Vec D) (hx : ‖x‖ = 1)
    (hmax : ∀ y : Vec D, ‖y‖ = 1 → clearance u β e y ≤ clearance u β e x)
    (hang : ∀ i, 0 < β i + clearance u β e x ∧ β i + clearance u β e x < L) :
    ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧
      (∀ i, a i ≠ 0 → ⟪oriented u e i, x⟫ = sin (β i + clearance u β e x)) ∧
      ∃ c : ℝ, 0 < c ∧ x = c • ∑ i, a i • oriented u e i :=
  active_combination_proved hD hn u hu hspan β e x hx hmax hang

/-! ## Section 7: discussion -/

/-- §7: deleting a zone whose deletion raises the radius sum (over the two children) in at most one
parent pair cannot happen in a first failure: each raise is at most the deleted half-width (6), so
the smaller arrangement would violate the inequality. -/
theorem deletion_implication {m : ℕ} (u : Fin (m + 1) → Vec D) (β : Fin (m + 1) → ℝ)
    (hff : FirstFailure u β) (k : Fin (m + 1))
    (hraise : (Finset.univ.filter fun e : Signs m =>
      radius u β (Four.extendSign k e true) + radius u β (Four.extendSign k e false) <
        radius (u ∘ k.succAbove) (β ∘ k.succAbove) e).card ≤ 2) :
    False :=
  deletion_implication_proved u β hff k hraise

/-- §7: in `ℝ³`, `n - 1 ≥ 2` equatorial poles equally spaced modulo antipodes with half-width
`(L - 2ε)/(n-1)` and a vertical pole with half-width `δ` give `Φ - L ≤ 2ε + δ`, although
`U U^T = diag((n-1)/2, (n-1)/2, 1)` and the third singular value of `U` is one. -/
theorem plane_example (n : ℕ) (hn : 3 ≤ n) (ε δ : ℝ) (hε : 0 < ε) (hε' : 2 * ε < L)
    (hδ : 0 < δ) (hδ' : δ < L) :
    let u : Fin n → Vec 3 := fun i => if (i : ℕ) < n - 1 then
      !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
      else !₂[0, 0, 1]
    let β : Fin n → ℝ := fun i => if (i : ℕ) < n - 1 then (L - 2 * ε) / ((n : ℝ) - 1) else δ
    (components u β).Finite ∧
      (∀ C : Finset (Set (Vec 3)), (C : Set (Set (Vec 3))) = components u β →
        (∑ i, β i) + (∑ K ∈ C, inradius K) / 2 - L ≤ 2 * ε + δ) ∧
      frameMatrix u = Matrix.diagonal ![((n : ℝ) - 1) / 2, ((n : ℝ) - 1) / 2, 1] ∧
      lamMin (frameMatrix u) = 1 :=
  plane_example_proved n hn ε δ hε hε' hδ hδ'

end TightFrameZones
