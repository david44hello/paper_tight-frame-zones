/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.StepsH4
public import TightFrameZones.Proofs.StepsH5
public import TightFrameZones.Proofs.StepsH2
public import TightFrameZones.Proofs.StepsH1
public import TightFrameZones.Proofs.StepsH3
public import TightFrameZones.Paper.Statements
public import TightFrameZones.Paper.StatementsB
public import TightFrameZones.Paper.StatementsC
public import TightFrameZones.Paper.StatementsD
public import TightFrameZones.Paper.StatementsE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Printed steps, deductions and the missing parts of partial claims

Rows for printed proof steps whose Lean proof takes another route or is not stated, the missing
parts of claims that earlier rows cover only in part, the two unstated assertions of the plane
example, direct links for claims deduced from earlier rows, and general facts used inside proofs.
Each docstring names the printed claim it covers. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Section 1 and Figure 1 -/

/-- Figure 1 caption: the starting ranks `d₀ = 8, 10, 13, 15, 17` for `q = 2,…,6` lie below
every rank allowed by the quarter-rank condition `d ≥ 9`, `n = d + q ≤ 5d/4`. -/
theorem figure_1_improves_quarter (q d₀ : ℕ)
    (hq : (q, d₀) ∈ ({(2, 8), (3, 10), (4, 13), (5, 15), (6, 17)} : Finset (ℕ × ℕ)))
    (d : ℕ) (hd : 9 ≤ d) (hquarter : 4 * (d + q) ≤ 5 * d) :
    d₀ < d :=
  figure_1_improves_quarter_proved q d₀ hq d hd hquarter

/-- §1: for one pair of cells and `B < L`, the two polar caps of the enclosing zone, of
radius `L - B` about `±x`, lie in the two (distinct) cells and give the lower bound `L - B` on both
inradii. -/
theorem one_pair_polar_caps (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L)
    (hm : (components u β).ncard ≤ 2) (hB : ∑ i, β i < L) :
    ∃ x : Vec D, ‖x‖ = 1 ∧ ∃ C ∈ components u β, ∃ C' ∈ components u β, C ≠ C' ∧
      openCap x (L - ∑ i, β i) ⊆ C ∧ openCap (-x) (L - ∑ i, β i) ⊆ C' ∧
      L - ∑ i, β i ≤ inradius C ∧ L - ∑ i, β i ≤ inradius C' :=
  one_pair_polar_caps_proved hD hn u hu β hb hL hm hB

/-! ## Theorem 1.1: the printed frame and projection steps -/

/-- Proof of Theorem 1.1: for a tight frame, `|P_ij| ≤ √(P_ii P_jj) = q/n` for `i ≠ j`,
hence `|u_i^T u_j| ≤ q/d = ρ`. -/
theorem tight_frame_inner_le (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (htf : TightFrame u)
    (i j : Fin n) (hij : i ≠ j) :
    |tightComplement u i j| ≤ Real.sqrt (tightComplement u i i * tightComplement u j j) ∧
      Real.sqrt (tightComplement u i i * tightComplement u j j) = ((n : ℝ) - poleRank u) / n ∧
      |⟪u i, u j⟫| ≤ excessRatio u :=
  tight_frame_inner_le_proved u hu htf i j hij

/-- Proof of Theorem 1.1: for a tight frame `‖U‖_op = √(n/d)`: `‖U c‖² ≤ (n/d)‖c‖²` with
equality for some `c ≠ 0`; on a sign vector this gives `t² ≤ n²/d`. -/
theorem tight_frame_op_norm (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (htf : TightFrame u)
    (hn : 1 ≤ n) :
    (∀ c : Fin n → ℝ, ‖∑ i, c i • u i‖ ^ 2 ≤ (n : ℝ) / poleRank u * ∑ i, c i ^ 2) ∧
      (∃ c : Fin n → ℝ, c ≠ 0 ∧ ‖∑ i, c i • u i‖ ^ 2 = (n : ℝ) / poleRank u * ∑ i, c i ^ 2) ∧
      ∀ e : Signs n, ‖∑ i, signVec e i • u i‖ ^ 2 ≤ (n : ℝ) ^ 2 / poleRank u :=
  tight_frame_op_norm_proved u hu htf hn

/-- Proof of Theorem 1.1, for a tight frame with `n ≥ 3` and every common half-width: reorient to
maximize `t = ‖∑ s_i u_i‖` at `e₀`; the `n` reversals `e₀` with the `i`th sign flipped satisfy `Φ ≥
∑_i H_i ≥ (n/t - ρt)/(1+ρ) ≥ √d g(ρ)`. -/
theorem reversal_chain (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hn : 3 ≤ n) (e₀ : Signs n)
    (hmax : ∀ e : Signs n, ‖∑ i, signVec e i • u i‖ ≤ ‖∑ i, signVec e₀ i • u i‖) :
    (∀ α : ℝ, 0 ≤ α → α ≤ L → PhiAtLeast u (common n α)
      (∑ i, chamberRadius u (Function.update e₀ i (!e₀ i)))) ∧
    ((n : ℝ) / ‖∑ i, signVec e₀ i • u i‖ - excessRatio u * ‖∑ i, signVec e₀ i • u i‖) /
        (1 + excessRatio u) ≤ ∑ i, chamberRadius u (Function.update e₀ i (!e₀ i)) ∧
    Real.sqrt (poleRank u) * g (excessRatio u) ≤
      ((n : ℝ) / ‖∑ i, signVec e₀ i • u i‖ - excessRatio u * ‖∑ i, signVec e₀ i • u i‖) /
        (1 + excessRatio u) :=
  reversal_chain_proved hD u hu htf hn e₀ hmax

/-- General fact used in the proofs of Theorem 1.1 and Proposition 4.2:
`arcsin x ≥ x` for `0 ≤ x ≤ 1`. -/
theorem le_arcsin_self (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ arcsin x :=
  le_arcsin_self_proved x hx hx1

/-! ## Section 2: clearances, chambers and the simplex -/

/-- §2.1: the signed clearance of zone `i` is the allowed cap radius minus the
distance to the signed pole: `arcsin(s_i u_i^T x) - β_i = L - β_i - dist(x, s_i u_i)`. -/
theorem clearance_eq_cap_distance (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (e : Signs n) (x : Vec D) (hx : ‖x‖ = 1) (i : Fin n) :
    arcsin ⟪oriented u e i, x⟫ - β i = L - β i - angle x (oriented u e i) :=
  clearance_eq_cap_distance_proved u hu β e x hx i

/-- §2.2: raising every half-width to `α` subtracts exactly `α` from each signed
clearance and from its maximum `h_s`. -/
theorem clearance_common_shift (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (α : ℝ)
    (e : Signs n) :
    (∀ x : Vec D, clearance u (common n α) e x = clearance u (fun _ => 0) e x - α) ∧
      maxClearance u (common n α) e = maxClearance u (fun _ => 0) e - α :=
  clearance_common_shift_proved hD hn u α e

/-- §2.2: for the simplex, a chamber pattern with `k` positive signs, `2k ≠ n`: its orbit
under permutations has `C(n,k)` members, contains no reversed pair (so `C(n,k)` sign pairs), and all
have the same radius. -/
theorem simplex_orbit_pairs_unbalanced (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hs : RegularSimplex u) (e : Signs n)
    (hk : 2 * (Finset.univ.filter fun i => e i = true).card ≠ n) :
    (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ).card =
        n.choose (Finset.univ.filter fun i => e i = true).card ∧
      PairFree (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ) ∧
      ∀ e' ∈ (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ),
        chamberRadius u e' = chamberRadius u e :=
  simplex_orbit_pairs_unbalanced_proved hn u hu hs e hk

/-- §2.2: in the balanced case `2k = n` the orbit is closed under reversal and consists
of `C(n,n/2)/2` sign pairs of equal radius: a pair-free half `T` with `2|T| = C(n,n/2)`. -/
theorem simplex_orbit_pairs_balanced (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hs : RegularSimplex u) (e : Signs n)
    (hk : 2 * (Finset.univ.filter fun i => e i = true).card = n) :
    ∃ T ⊆ (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ),
      PairFree T ∧ 2 * T.card = n.choose (n / 2) ∧
      ∀ e' ∈ (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ),
        (e' ∈ T ∨ reverseSigns e' ∈ T) ∧ chamberRadius u e' = chamberRadius u e :=
  simplex_orbit_pairs_balanced_proved hn u hu hs e hk

/-- §2.2: "in either case (3) proves (1)": for the centered regular simplex with `n ≥ 5`,
the empty cap, the orbit and the chamber bound (3) give the inequality at every common width. -/
theorem simplex_common_width_via_chambers (hD : 2 ≤ D) (hn : 5 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (hs : RegularSimplex u) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) :=
  simplex_common_width_via_chambers_proved hD hn u hu hs α hα hαL

/-! ## Theorem 2.2: printed intermediate assertions and general facts -/

/-- General fact in the proof of Theorem 2.2: `2^{n-1} ≥ n^{3/2}` for `n ≥ 4`. -/
theorem two_pow_ge_rpow (m : ℕ) (hm : 4 ≤ m) :
    (m : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 ^ (m - 1) :=
  two_pow_ge_rpow_proved m hm

/-- Proof of Theorem 2.2: for weights `w_s ≥ 0` with `∑ w_s ≤ 1`, radii `r_s ≥ 0` and
`0 ≤ α`, `α + r_s ≤ L`, the weighted angle `m = α + ∑ w_s r_s` lies in `[0, L]`. -/
theorem weighted_angle_mem {ι : Type*} [Fintype ι] (w r : ι → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hw1 : ∑ s, w s ≤ 1) (hr : ∀ s, 0 ≤ r s) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L)
    (hαr : ∀ s, α + r s ≤ L) :
    0 ≤ α + ∑ s, w s * r s ∧ α + ∑ s, w s * r s ≤ L :=
  weighted_angle_mem_proved w r hw hw1 hr α hα hαL hαr

/-- General fact in the proof of Theorem 2.2: `cosh v ≤ e^{v²/2}`. -/
theorem cosh_le_exp_half_sq' (v : ℝ) : Real.cosh v ≤ Real.exp (v ^ 2 / 2) :=
  cosh_le_exp_half_sq'_proved v

/-- Proof of Theorem 2.2: a symmetric idempotent matrix with maximum diagonal entry
`μ = 0` is zero (each row's sum of squares is its diagonal entry); here for `P` of spanning poles. -/
theorem kernelProjection_eq_zero (u : Fin n → Vec D)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hμ : ∀ i, kernelProjection u i i ≤ 0) :
    kernelProjection u = 0 :=
  kernelProjection_eq_zero_proved u hspan hμ

/-! ## Section 3: Proposition 3.2 -/

/-- Proof of Proposition 3.2: let `δ` be the angle between `u_a` and `-u_b`, let the poles be
separated as in a first failure, and put `t = (δ - β_a - β_b)/2`. The closed balls of radii `L - β_a
- t` and `L - β_b - t` about the positive poles have radii summing to `π - δ`; they touch at a point
of the joining arc and their open interiors are disjoint. With `γ = β_a + β_b + t`, `2γ = δ + β_a +
β_b < π`. -/
theorem lune_touching_balls (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (a b : Fin n)
    (hsep : β a + β b < angle (u a) (u b) ∧ β a + β b < angle (u a) (-u b)) :
    (L - β a - (angle (u a) (-u b) - β a - β b) / 2) +
        (L - β b - (angle (u a) (-u b) - β a - β b) / 2) = π - angle (u a) (-u b) ∧
      (∃ x : Vec D, ‖x‖ = 1 ∧
        angle (u a) x = L - β a - (angle (u a) (-u b) - β a - β b) / 2 ∧
        angle (u b) x = L - β b - (angle (u a) (-u b) - β a - β b) / 2) ∧
      openCap (u a) (L - β a - (angle (u a) (-u b) - β a - β b) / 2) ∩
        openCap (u b) (L - β b - (angle (u a) (-u b) - β a - β b) / 2) = ∅ ∧
      2 * (β a + β b + (angle (u a) (-u b) - β a - β b) / 2) < π :=
  lune_touching_balls_proved hD u hu β hb hL a b hsep

/-- After Theorem 3.1: Proposition 3.2 rules out, in a first failure, a cell in the lune whose
inball is the largest allowed by its two walls: every such cell has inradius `< (δ - β_a - β_b)/2`,
where `δ` is the angle between `u_a` and `-u_b`. -/
theorem lune_cell_lt (u : Fin n → Vec D) (β : Fin n → ℝ) (hff : FirstFailure u β)
    (a b : Fin n) (hab : a ≠ b) (K : Set (Vec D)) (hK : K ∈ components u β)
    (hKW : K ⊆ lune u β a b) :
    inradius K < (angle (u a) (-u b) - β a - β b) / 2 :=
  lune_cell_lt_proved u β hff a b hab K hK hKW

/-! ## Section 4: the auxiliary zone, three cuts, several parent cells -/

/-- Proof of Lemma 4.1 and Figure 2 caption: a positive `b_s(A)` is the
inradius of the piece of `A = A(p, r)` on the indicated sides; pieces with different sides meet
different final cells, and (when `A` lies in an `S`-cell with `S` nonempty) never antipodal ones. -/
theorem pieces_distinct_cells (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (hS : S.Nonempty) (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r)
    (hrL : r < L) (hA : openCap p r ⊆ parentCell u β S e) (W : Finset (Fin n)) :
    (∀ s : Signs n, pieceRadius u β W p r s =
      inradius {x | x ∈ openCap p r ∧ ∀ i ∈ W, sin (β i) < ⟪oriented u s i, x⟫}) ∧
    ∀ (s s' : Signs n) (K K' : Set (Vec D)), K ∈ components u β → K' ∈ components u β →
      ({x | x ∈ openCap p r ∧ ∀ i ∈ W, sin (β i) < ⟪oriented u s i, x⟫} ∩ K).Nonempty →
      ({x | x ∈ openCap p r ∧ ∀ i ∈ W, sin (β i) < ⟪oriented u s' i, x⟫} ∩ K').Nonempty →
      (K = K' → ∀ i ∈ W, s i = s' i) ∧ K' ≠ (fun x => -x) '' K :=
  pieces_distinct_cells_proved hD u hu β hb hL S hS e p hp r hr hrL hA W

/-- Proof of Lemma 4.1 and Figure 2 caption: the auxiliary zone of pole `p`
and half-width `L - r` has complementary caps `A = A(p, r)` and `-A`; added to the zones in `W` it
gives an arrangement whose functional is `∑_{i ∈ W} β_i + (L - r) + R(A)`: choosing the cap about
`p` counts each antipodal pair of auxiliary cells exactly once. -/
theorem auxiliary_zone_total (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (W : Finset (Fin n)) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L) :
    (∀ x : Vec D, ‖x‖ = 1 → (sin (L - r) < ⟪p, x⟫ ↔ x ∈ openCap p r)) ∧
      (∀ x : Vec D, ‖x‖ = 1 → (sin (L - r) < ⟪-p, x⟫ ↔ x ∈ openCap (-p) r)) ∧
      total (Fin.cons p (sub u W) : Fin (W.card + 1) → Vec D)
          (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) =
        (∑ i ∈ W, β i) + (L - r) + pieceSum u β W p r :=
  auxiliary_zone_total_proved u hu β W p hp r hr hrL

/-- Proof of Lemma 4.1 and Figure 2 caption: each choice of sides `t` on `W`
gives the auxiliary cell on the positive side of `p`, which is exactly the piece of `A = A(p, r)` on
those sides, and its radius is the inradius of that piece (distinct choices whose piece is
nonempty, the surviving choices, give distinct auxiliary components by `cells_are_sign_regions`;
two choices with empty pieces give the same empty cell). -/
theorem auxiliary_cells_are_pieces (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (hD : 2 ≤ D) (W : Finset (Fin n)) (p : Vec D)
    (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hrL : r < L) (t : Signs W.card) :
    cell (Fin.cons p (sub u W) : Fin (W.card + 1) → Vec D)
        (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) (Fin.cons true t) =
      {x | x ∈ openCap p r ∧ ∀ k, sin (sub β W k) < ⟪oriented (sub u W) t k, x⟫} ∧
    radius (Fin.cons p (sub u W) : Fin (W.card + 1) → Vec D)
        (Fin.cons (L - r) (sub β W) : Fin (W.card + 1) → ℝ) (Fin.cons true t) =
      inradius {x | x ∈ openCap p r ∧ ∀ k, sin (sub β W k) < ⟪oriented (sub u W) t k, x⟫} :=
  auxiliary_cells_are_pieces_proved u hu β hb hL hD W p hp r hr hrL t

/-- §4.1: with three orthogonal equatorial cuts, `r ≤ π/6` and half-widths at most `r/5`, the eight
pieces total at least `8 (0.55 - 0.2) r / 1.55`, which exceeds `1.8 r`. -/
theorem three_cuts_intermediate (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    (e : Signs n) (p : Vec D) (hp : ‖p‖ = 1) (r : ℝ) (hr : 0 < r) (hr6 : r ≤ π / 6)
    (hA : openCap p r ⊆ parentCell u β S e) (hk : (hits u β S p r).card = 3)
    (hperp : ∀ i ∈ hits u β S p r, ⟪u i, p⟫ = 0)
    (horth : ∀ i ∈ hits u β S p r, ∀ j ∈ hits u β S p r, i ≠ j → ⟪u i, u j⟫ = 0)
    (hβ : ∀ i ∈ hits u β S p r, β i ≤ r / 5) :
    8 * ((0.55 - 0.2) * r / 1.55) ≤ pieceSum u β (hits u β S p r) p r ∧
      1.8 * r < 8 * ((0.55 - 0.2) * r / 1.55) :=
  three_cuts_intermediate_proved hD u hu β hb hL S e p hp r hr hr6 hA hk hperp horth hβ

/-- §4.2: balls in distinct antipodal pairs of `S`-cells count disjoint sets of final
pairs: the final cells in `Q_j ∪ -Q_j` and in `Q_k ∪ -Q_k` are different for `j ≠ k`. -/
theorem packing_disjoint (u : Fin n → Vec D) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ L) (S : Finset (Fin n))
    {m : ℕ} (e : Fin m → Signs n)
    (hdist : ∀ j k, j ≠ k → ¬ (∀ i ∈ S, e j i = e k i) ∧ ¬ (∀ i ∈ S, e j i = !(e k i)))
    (j k : Fin m) (hjk : j ≠ k) :
    Disjoint {K ∈ components u β | K ⊆ parentCell u β S (e j) ∨
        K ⊆ parentCell u β S (reverseSigns (e j))}
      {K ∈ components u β | K ⊆ parentCell u β S (e k) ∨
        K ⊆ parentCell u β S (reverseSigns (e k))} :=
  packing_disjoint_proved u β hb hL S e hdist j k hjk

/-! ## Section 4.2: two centers -/

/-- §4.2, the case split behind `two_centers_trig`: for `0 ≤ γ ≤ π/2` and every `φ`,
`|cos φ| ≥ sin(γ/2)` or `|sin φ| ≥ cos(γ/2)`. -/
theorem cos_or_sin_ge (γ φ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ ≤ π / 2) :
    sin (γ / 2) ≤ |cos φ| ∨ cos (γ / 2) ≤ |sin φ| :=
  cos_or_sin_ge_proved γ φ hγ hγ'

/-- §4.2, the printed route of `two_centers`: a unit vector `w` of the plane `V` of two unit
centers at angle `γ ≤ π/2` has `|⟪w, p₁⟫| + |⟪w, p₂⟫| ≥ sin γ` (applied to the normalized projection
of `u` when it is nonzero, then `arcsin y ≥ y`). -/
theorem two_centers_normalized (p₁ p₂ w : Vec D) (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1)
    (hind : LinearIndependent ℝ ![p₁, p₂]) (hacute : 0 ≤ ⟪p₁, p₂⟫)
    (hw : w ∈ Submodule.span ℝ {p₁, p₂}) (hw1 : ‖w‖ = 1) :
    sin (angle p₁ p₂) ≤ |⟪w, p₁⟫| + |⟪w, p₂⟫| :=
  two_centers_normalized_proved p₁ p₂ w hp₁ hp₂ hind hacute hw hw1

/-! ## Section 5 -/

/-- §5.1: the center `U_S G_S⁻¹ s / |s|_S` is a unit vector with every signed scalar
product `1/|s|_S`, where `|s|_S² = s^T G_S⁻¹ s`. -/
theorem simple_center_formula {d : ℕ} (v : Fin d → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (hd : 1 ≤ d) (s : Signs d) :
    ‖(Real.sqrt (signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s)))⁻¹ •
        ∑ i, ((gram v)⁻¹.mulVec (signVec s)) i • v i‖ = 1 ∧
      ∀ i, ⟪oriented v s i, (Real.sqrt (signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s)))⁻¹ •
        ∑ k, ((gram v)⁻¹.mulVec (signVec s)) k • v k⟫ =
        1 / Real.sqrt (signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s)) :=
  simple_center_formula_proved v hv hind hd s

/-- §5.1: the half-angle identity `(1 - sin β)/cos β = tan((L - β)/2)`, and
`tan((L - β)/2) < L - β`, for `0 ≤ β < L`. -/
theorem half_angle_tan (b : ℝ) (h0 : 0 ≤ b) (h1 : b < L) :
    (1 - sin b) / cos b = tan ((L - b) / 2) ∧ tan ((L - b) / 2) < L - b :=
  half_angle_tan_proved b h0 h1

/-- §5.2: the mean of the quadratic form `s^T G_S⁻¹ s` of (13) over all signs is
`tr(G_S⁻¹)`. -/
theorem quadratic_mean_trace {d : ℕ} (v : Fin d → Vec D) :
    (∑ s : Signs d, signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s)) / 2 ^ d = (gram v)⁻¹.trace :=
  quadratic_mean_trace_proved v

/-- Proof of Theorem 5.1: `f(t) = arcsin(t^{-1/2})` has derivative
`f'(t) = -1/(2t√(t-1))` for `t > 1`, which is negative and increasing. -/
theorem farc_deriv (t : ℝ) (ht : 1 < t) :
    HasDerivAt farc (-1 / (2 * t * Real.sqrt (t - 1))) t ∧
      -1 / (2 * t * Real.sqrt (t - 1)) < 0 ∧
      StrictMonoOn (fun t : ℝ => -1 / (2 * t * Real.sqrt (t - 1))) (Ioi 1) :=
  farc_deriv_proved t ht

/-- §5.3: with blocks `G₁ = G(v₀,v₁)`, `G₂ = G(v₂,v₃)` and cross block `D`, and `cos γ` the
largest inner product of unit vectors of the two spans, `‖G₁^{-1/2} D G₂^{-1/2}‖_op = cos γ`, in
square-root-free form: `|a^T D b| ≤ cos γ √(a^T G₁ a) √(b^T G₂ b)` with equality for some
`a^T G₁ a = b^T G₂ b = 1`. -/
theorem block_cross_norm (v : Fin 4 → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (cosγ : ℝ)
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v 0, v 1}, ∃ y ∈ Submodule.span ℝ {v 2, v 3},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ) :
    (∀ a b : Fin 2 → ℝ,
      |a ⬝ᵥ (Matrix.of fun i j : Fin 2 => ⟪![v 0, v 1] i, ![v 2, v 3] j⟫).mulVec b| ≤
        cosγ * Real.sqrt (a ⬝ᵥ (gram ![v 0, v 1]).mulVec a) *
          Real.sqrt (b ⬝ᵥ (gram ![v 2, v 3]).mulVec b)) ∧
    ∃ a b : Fin 2 → ℝ, a ⬝ᵥ (gram ![v 0, v 1]).mulVec a = 1 ∧
      b ⬝ᵥ (gram ![v 2, v 3]).mulVec b = 1 ∧
      a ⬝ᵥ (Matrix.of fun i j : Fin 2 => ⟪![v 0, v 1] i, ![v 2, v 3] j⟫).mulVec b = cosγ :=
  block_cross_norm_proved v hv hind cosγ hγ

/-- §5.3: the first Schur complement satisfies `G₁ - D G₂⁻¹ D^T ⪰ sin²γ G₁`. -/
theorem schur_complement_bound (v : Fin 4 → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (cosγ : ℝ)
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v 0, v 1}, ∃ y ∈ Submodule.span ℝ {v 2, v 3},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ) (a : Fin 2 → ℝ) :
    (1 - cosγ ^ 2) * (a ⬝ᵥ (gram ![v 0, v 1]).mulVec a) ≤
      a ⬝ᵥ (gram ![v 0, v 1] -
        (Matrix.of fun i j : Fin 2 => ⟪![v 0, v 1] i, ![v 2, v 3] j⟫) * (gram ![v 2, v 3])⁻¹ *
          (Matrix.of fun i j : Fin 2 => ⟪![v 0, v 1] i, ![v 2, v 3] j⟫).transpose).mulVec a :=
  schur_complement_bound_proved v hv hind cosγ hγ a

/-- §5.3: the diagonal blocks of `G_S⁻¹` satisfy `(G_S⁻¹)_{kk} ⪯ G_k⁻¹ / sin²γ` in
positive semidefinite order, for both pairs. -/
theorem inverse_block_bound (v : Fin 4 → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (cosγ : ℝ)
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v 0, v 1}, ∃ y ∈ Submodule.span ℝ {v 2, v 3},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ) (a : Fin 2 → ℝ) :
    (1 - cosγ ^ 2) * (a ⬝ᵥ (Matrix.of fun i j : Fin 2 =>
        (gram v)⁻¹ (![0, 1] i) (![0, 1] j)).mulVec a) ≤ a ⬝ᵥ (gram ![v 0, v 1])⁻¹.mulVec a ∧
      (1 - cosγ ^ 2) * (a ⬝ᵥ (Matrix.of fun i j : Fin 2 =>
        (gram v)⁻¹ (![2, 3] i) (![2, 3] j)).mulVec a) ≤ a ⬝ᵥ (gram ![v 2, v 3])⁻¹.mulVec a :=
  inverse_block_bound_proved v hv hind cosγ hγ a

/-- §5.3: for fixed `γ > 0`, every such basis has a product choice with `X_τ ≤ 4/sin²γ`
(the right side of (19) is at most `4/sin²γ`), while along any bases with `|c₁| → 1` the trace
`tr(G_S⁻¹)` diverges. -/
theorem block_bound_limit (cosγ : ℝ) (hγ1 : cosγ ^ 2 < 1) (v : ℕ → Fin 4 → Vec D)
    (hv : ∀ k i, ‖v k i‖ = 1) (hind : ∀ k, LinearIndependent ℝ (v k))
    (hγ : ∀ k, IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v k 0, v k 1},
      ∃ y ∈ Submodule.span ℝ {v k 2, v k 3}, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ)
    (M : Matching 4) (hM : M.edges = {(0, 1), (2, 3)})
    (hc : Tendsto (fun k => |⟪v k 0, v k 1⟫|) atTop (𝓝 1)) :
    (∀ k, ∃ τ : M.edges → Bool, moment M τ (gram (v k))⁻¹ 1 ≤ 4 / (1 - cosγ ^ 2)) ∧
      Tendsto (fun k => (gram (v k))⁻¹.trace) atTop atTop :=
  block_bound_limit_proved cosγ hγ1 v hv hind hγ M hM hc

/-- §5.3: if the right side of (19) is at most `2/(1 - sin α)`, then (18) rules out a
violation: five equal half-widths `α` in rank four satisfy the inequality. -/
theorem block_bound_rules_out (hD : 2 ≤ D) (u : Fin 5 → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hd : poleRank u = 4) (α : ℝ) (hα : 0 < α) (hαL : α < L) (S : Finset (Fin 5))
    (hS : S.card = 4) (hind : LinearIndependent ℝ (sub u S)) (cosγ : ℝ)
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {sub u S ⟨0, by omega⟩, sub u S ⟨1, by omega⟩},
      ∃ y ∈ Submodule.span ℝ {sub u S ⟨2, by omega⟩, sub u S ⟨3, by omega⟩},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ)
    (hsmall : (2 / (1 + |⟪sub u S ⟨0, by omega⟩, sub u S ⟨1, by omega⟩⟫|) +
        2 / (1 + |⟪sub u S ⟨2, by omega⟩, sub u S ⟨3, by omega⟩⟫|)) / (1 - cosγ ^ 2) ≤
      2 / (1 - sin α)) :
    componentBound u (common 5 α) :=
  block_bound_rules_out_proved hD u hu hd α hα hαL S hS hind cosγ hγ hsmall

/-! ## Lemma 6.1: the coefficient proof -/

/-- Proof of Lemma 6.1: in `det(I + tG + z x x^T)` (outer variable `z`, inner `t`),
the coefficient of `z t^{d-1}` is `∑_{|S|=d} x_S^T adj(G_S) x_S`, singular subsets included. -/
theorem det_coeff_minors (hD : 1 ≤ D) {m : ℕ} (V : Fin m → Vec D) (x : Fin m → ℝ) :
    ((Matrix.det ((1 : Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℝ))) +
        Matrix.of (fun i j => Polynomial.C (Polynomial.X * Polynomial.C (gram V i j))) +
        Matrix.of (fun i j => Polynomial.X * Polynomial.C (Polynomial.C (x i * x j))))).coeff 1).coeff
          (D - 1) =
      ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
        sub x S ⬝ᵥ (Matrix.adjugate (gram (sub V S))).mulVec (sub x S) :=
  det_coeff_minors_proved hD V x

/-- Proof of Lemma 6.1: the coefficient of `z` is `x^T adj(I + tG) x`, and for spanning
poles its coefficient of `t^{d-1}` is `(det F_R) x^T K_R x` (the eigen-computation). -/
theorem adj_coeff_kernelK (hD : 1 ≤ D) {m : ℕ} (V : Fin m → Vec D)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) (x : Fin m → ℝ) :
    (Matrix.det ((1 : Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℝ))) +
        Matrix.of (fun i j => Polynomial.C (Polynomial.X * Polynomial.C (gram V i j))) +
        Matrix.of (fun i j => Polynomial.X * Polynomial.C (Polynomial.C (x i * x j))))).coeff 1 =
      (fun i => Polynomial.C (x i)) ⬝ᵥ (Matrix.adjugate ((1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) +
        Matrix.of (fun i j => Polynomial.X * Polynomial.C (gram V i j)))).mulVec
          (fun i => Polynomial.C (x i)) ∧
    ((fun i => Polynomial.C (x i)) ⬝ᵥ (Matrix.adjugate ((1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) +
        Matrix.of (fun i j => Polynomial.X * Polynomial.C (gram V i j)))).mulVec
          (fun i => Polynomial.C (x i))).coeff (D - 1) =
      (frameMatrix V).det * (x ⬝ᵥ (kernelK V).mulVec x) :=
  adj_coeff_kernelK_proved hD V hspan x

/-- Proof of Lemma 6.1: for spanning poles the positive eigenvalues of `G = V^T V` are
those of `F_R = V V^T`, with multiplicity (equal eigenspace dimensions), and `G x = λ x` with
`λ > 0` gives `V^T F_R⁻² V x = x/λ`. -/
theorem gram_frame_eigen {m : ℕ} (V : Fin m → Vec D)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) :
    (∀ lam : ℝ, 0 < lam →
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (gram V)) lam) =
        Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (frameMatrix V)) lam)) ∧
    ∀ (lam : ℝ) (x : Fin m → ℝ), 0 < lam → (gram V).mulVec x = lam • x →
      ((poleMatrix V).transpose * ((frameMatrix V)⁻¹ * (frameMatrix V)⁻¹) *
        poleMatrix V).mulVec x = lam⁻¹ • x :=
  gram_frame_eigen_proved V hspan

/-! ## Section 6: examples -/

/-- §6 five poles: general fact `λ_min(F) ≤ d / tr F⁻¹` for spanning poles (here
`d = 4` gives `λ_min ≤ 4/tr F⁻¹`). -/
theorem lamMin_le_div_trace {m : ℕ} (hD : 1 ≤ D) (V : Fin m → Vec D)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) :
    lamMin (frameMatrix V) ≤ D / (frameMatrix V)⁻¹.trace :=
  lamMin_le_div_trace_proved hD V hspan

/-- §6 five poles: if `0 < α ≤ 0.092` and `Φ < L`, then `‖F - (5/4) I‖_op > 0.4445`:
some unit `x` has `‖(F - (5/4) I) x‖ > 0.4445`. -/
theorem five_poles_op_norm (u : Fin 5 → Vec 4) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (α : ℝ) (hα : 0 < α) (hα' : α ≤ 0.092)
    (hviol : ¬ componentBound u (common 5 α)) :
    ∃ x : Fin 4 → ℝ, ∑ k, x k ^ 2 = 1 ∧
      0.4445 < Real.sqrt (∑ k, ((frameMatrix u - (5 / 4 : ℝ) • 1).mulVec x k) ^ 2) :=
  five_poles_op_norm_proved u hu hspan α hα hα' hviol

/-- §6: averaging over the products of any matching keeps the mean: with `w = 1`,
`E_τ X_τ = tr K`; for `K = K_R` this is `E_τ X_τ = tr K_R`. -/
theorem moment_avg_trace {d : ℕ} (M : Matching d) (K : Matrix (Fin d) (Fin d) ℝ) :
    avgTau M (fun τ => moment M τ K 1) = K.trace :=
  moment_avg_trace_proved M K

/-- §6 simplex example: `K_R` has diagonal `25/18`, `tr K_R = 25/3`,
`Z = 25/3 - Y`, `b̄ + ē = 18°`, `f(25/3) < 0.36`, and the right side of (22) is less than
`B + 16(0.36 - π/10) < 1.13`. -/
theorem simplex_17_numerics (u : Fin 6 → Vec 5) (hu : ∀ i, ‖u i‖ = 1) (hs : RegularSimplex u)
    (β : Fin 6 → ℝ) (hβ0 : β 0 = 17 * π / 180) (hβ : ∀ i, i ≠ 0 → β i = π / 180) :
    (∀ i, kernelK u i i = 25 / 18) ∧ (kernelK u).trace = 25 / 3 ∧
    ∑ i, kernelK u i i * cos (β i) ^ 2 = 25 / 3 - ∑ i, kernelK u i i * sin (β i) ^ 2 ∧
    (∑ S ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 6)), volProb u S * maxWidth β S) +
        ∑ k, (1 - (fun l => u k l) ⬝ᵥ (frameMatrix u)⁻¹.mulVec (fun l => u k l)) * β k = π / 10 ∧
    farc (25 / 3) < 0.36 ∧
    (∑ i, β i) + 2 ^ 4 * pos (farc (kernelK u).trace -
        (∑ S ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 6)), volProb u S * maxWidth β S) -
        ∑ k, (1 - (fun l => u k l) ⬝ᵥ (frameMatrix u)⁻¹.mulVec (fun l => u k l)) * β k) <
      (∑ i, β i) + 16 * (0.36 - π / 10) ∧
    (∑ i, β i) + 16 * (0.36 - π / 10) < 1.13 :=
  simplex_17_numerics_proved u hu hs β hβ0 hβ

/-- §6 subfamily example: `f(32/5) > √(5/32) > 0.39`. -/
theorem farc_32_5 : Real.sqrt (5 / 32) < farc (32 / 5) ∧ 0.39 < Real.sqrt (5 / 32) :=
  farc_32_5_proved

/-! ## Section 7 -/

/-- §7: a positive answer to the deletion question gives a four-zone violation, which
cannot exist; so if every violating minimum selected as in Theorem 3.1 at `n = 5` has a zone
whose deletion raises the radius sum in at most one parent pair, five zones never fail. -/
theorem deletion_answer_settles_five
    (hans : ∀ (u : Fin 5 → Vec 5) (β : Fin 5 → ℝ), IsSelected u β → ¬ componentBound u β →
      ∃ k : Fin 5, (Finset.univ.filter fun e : Signs 4 =>
        radius u β (Four.extendSign k e true) + radius u β (Four.extendSign k e false) <
          radius (u ∘ k.succAbove) (β ∘ k.succAbove) e).card ≤ 2) :
    ¬ Fails 5 :=
  deletion_answer_settles_five_proved hans

/-- §7: at unequal widths a bound by the unweighted poles alone can fail. In the plane
example, for each `n ≥ 3` and `c > 0` there are `ε` and `δ` with `0 < δ < (L - 2ε)/(n - 1)`
such that `Φ - L < c · λ_min(UU^T)`. The widths depend on `c`. The companion row `plane_example`
gives `λ_min(UU^T) = σ₃(U)² = 1`. -/
theorem plane_no_sigma_bound (n : ℕ) (hn : 3 ≤ n) (c : ℝ) (hc : 0 < c) :
    ∃ ε δ : ℝ, 0 < ε ∧ 2 * ε < L ∧ 0 < δ ∧ δ < (L - 2 * ε) / ((n : ℝ) - 1) ∧
      let u : Fin n → Vec 3 := fun i => if (i : ℕ) < n - 1 then
        !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
        else !₂[0, 0, 1]
      let β : Fin n → ℝ := fun i => if (i : ℕ) < n - 1 then (L - 2 * ε) / ((n : ℝ) - 1) else δ
      (components u β).Finite ∧
        ∀ C : Finset (Set (Vec 3)), (C : Set (Set (Vec 3))) = components u β →
          (∑ i, β i) + (∑ K ∈ C, inradius K) / 2 - L < c * lamMin (frameMatrix u) :=
  plane_no_sigma_bound_proved n hn c hc

/-- §7 example: on the equator the `N = n - 1` equatorial zones of half-width `(L - 2ε)/N` leave
exactly the open arcs of length `4ε/N` centered at `π/2 + (j + 1/2)π/N`. -/
theorem plane_equator_arcs (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : 2 * ε < L)
    (θ : ℝ) :
    (∀ i : ℕ, i < n - 1 → sin ((L - 2 * ε) / ((n : ℝ) - 1)) <
        |cos (θ - (i : ℝ) * π / ((n : ℝ) - 1))|) ↔
      ∃ j : ℤ, |θ - (π / 2 + ((j : ℝ) + 1 / 2) * π / ((n : ℝ) - 1))| < 2 * ε / ((n : ℝ) - 1) :=
  plane_equator_arcs_proved n hn ε hε hε' θ

/-- §7 example: the cells of the `N = n - 1` equatorial zones alone have inradius exactly
`2ε/N` (projection to the equator). -/
theorem plane_equator_cells (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : 2 * ε < L) :
    ∀ K ∈ components (fun i : Fin (n - 1) =>
        !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0])
        (fun _ => (L - 2 * ε) / ((n : ℝ) - 1)),
      inradius K = 2 * ε / ((n : ℝ) - 1) :=
  plane_equator_cells_proved n hn ε hε hε'

/-- §7: in the limit `δ → 0` of the example the weighted frame matrix loses its
transverse column: it tends to `diag(N w²/2, N w²/2, 0)`. -/
theorem plane_weighted_limit (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) :
    Tendsto (fun δ : ℝ => frameMatrix (fun i : Fin n =>
        (if (i : ℕ) < n - 1 then (L - 2 * ε) / ((n : ℝ) - 1) else δ) •
        (if (i : ℕ) < n - 1 then
          !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0]
        else !₂[0, 0, 1])))
      (𝓝 0)
      (𝓝 (Matrix.diagonal ![((n : ℝ) - 1) * ((L - 2 * ε) / ((n : ℝ) - 1)) ^ 2 / 2,
        ((n : ℝ) - 1) * ((L - 2 * ε) / ((n : ℝ) - 1)) ^ 2 / 2, 0])) :=
  plane_weighted_limit_proved n hn ε

end TightFrameZones
