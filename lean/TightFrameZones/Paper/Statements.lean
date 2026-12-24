/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Minimum
public import TightFrameZones.Proofs.Kernel
public import TightFrameZones.Defs.Frame
public import SphericalZones.Antipodes
public import TightFrameZones.Proofs.Main
public import TightFrameZones.Proofs.Chambers
public import TightFrameZones.Proofs.Basics
public import TightFrameZones.Proofs.Clearance
public import TightFrameZones.Proofs.Gram
public import TightFrameZones.Proofs.Projection
public import TightFrameZones.Proofs.ProjWitness
public import TightFrameZones.Proofs.ProjError

/-! # Statements of the tight-frame paper: Sections 1 and 2

Each theorem is one claim of the paper, named by its number. `componentBound u β` is the
printed inequality `Φ ≥ L` (it counts every component, so the bound reads `π`);
`PhiAtLeast u β c` is `Φ ≥ c`. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Theorem 1.1 -/

/-- Theorem 1.1, first assertion: tight-frame poles, a common half-width, `d ≥ 9` and
`n ≤ 5d/4` give the inequality. -/
theorem theorem_1_1 (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hd : 9 ≤ poleRank u) (hn : 4 * n ≤ 5 * poleRank u)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) :=
  theorem_1_1_proved hD u hu htf hd hn α hα hαL

/-- Theorem 1.1, inequality `Φ ≥ √d g(ρ)` with `ρ = q/d`, for every tight frame with `n ≥ 3`
and every common half-width. -/
theorem theorem_1_1_linear (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hn : 3 ≤ n) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiAtLeast u (common n α) (Real.sqrt (poleRank u) * g (excessRatio u)) :=
  theorem_1_1_linear_proved hD u hu htf hn α hα hαL

/-- Theorem 1.1, last assertion with the threshold from its proof: for `1 ≤ a < (1+√5)/2`,
`n ≤ a d` and `d ≥ (L / g(a-1))²` give the inequality at every common half-width. -/
theorem theorem_1_1_threshold (a : ℝ) (ha : 1 ≤ a) (ha' : a < (1 + Real.sqrt 5) / 2)
    (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (htf : TightFrame u)
    (hna : (n : ℝ) ≤ a * poleRank u) (hd : (L / g (a - 1)) ^ 2 ≤ poleRank u)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) :=
  theorem_1_1_threshold_proved a ha ha' hD u hu htf hna hd α hα hαL

/-- Theorem 1.1, last assertion: for every fixed `1 ≤ a < (1+√5)/2` there is a rank `d₀`,
depending on `a` alone, beyond which `n ≤ a d` gives the inequality at every common width. -/
theorem theorem_1_1_asymptotic (a : ℝ) (ha : 1 ≤ a) (ha' : a < (1 + Real.sqrt 5) / 2) :
    ∃ d₀ : ℕ, ∀ (D n : ℕ) (u : Fin n → Vec D), 2 ≤ D → (∀ i, ‖u i‖ = 1) → TightFrame u →
      d₀ ≤ poleRank u → (n : ℝ) ≤ a * poleRank u →
      ∀ α : ℝ, 0 ≤ α → α ≤ L → componentBound u (common n α) :=
  theorem_1_1_asymptotic_proved a ha ha'

/-! ## Corollary 2.1 and Figure 1 -/

/-- The bound in the proof of Corollary 2.1: for a tight frame with `n ≥ 3` and every common
half-width, `Φ ≥ (√d/n)(1 + (n-1) g(q/d))`. -/
theorem corollary_2_1_bound (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hn : 3 ≤ n) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiAtLeast u (common n α)
      (Real.sqrt (poleRank u) / n * (1 + ((n : ℝ) - 1) * g (excessRatio u))) :=
  corollary_2_1_bound_proved hD u hu htf hn α hα hαL

/-- Corollary 2.1, excess two: tight frames with `q = 2` and `n ≥ 10`, every common width. -/
theorem corollary_2_1_q2 (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hq : n = poleRank u + 2) (hn : 10 ≤ n)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) :=
  corollary_2_1_q2_proved hD u hu htf hq hn α hα hαL

/-- Corollary 2.1, excess three: tight frames with `q = 3` and `n ≥ 13`, every common width. -/
theorem corollary_2_1_q3 (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hq : n = poleRank u + 3) (hn : 13 ≤ n)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) :=
  corollary_2_1_q3_proved hD u hu htf hq hn α hα hαL

/-- Figure 1, the dark ranges, for tight frames: excess `q` and every rank from the starting rank
`d₀`, for `(q, d₀) = (2,8), (3,10), (4,13), (5,15), (6,17)`, at every common width. -/
theorem figure_1_ranges (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (q d₀ : ℕ)
    (hq : (q, d₀) ∈ ({(2, 8), (3, 10), (4, 13), (5, 15), (6, 17)} : Finset (ℕ × ℕ)))
    (hqn : n = poleRank u + q) (hd : d₀ ≤ poleRank u)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    componentBound u (common n α) :=
  figure_1_ranges_proved hD u hu htf q d₀ hq hqn hd α hα hαL

/-- The right side of the linear bound at `(q,d) = (4,13), (5,15), (6,17)`; each exceeds `11/7`. -/
theorem linear_values :
    Real.sqrt 13 * g (4 / 13) = 101 / (17 * Real.sqrt 13) ∧
    Real.sqrt 15 * g (5 / 15) = 5 * Real.sqrt 15 / 12 ∧
    Real.sqrt 17 * g (6 / 17) = 151 / (23 * Real.sqrt 17) ∧
    11 / 7 < 101 / (17 * Real.sqrt 13) ∧ 11 / 7 < 5 * Real.sqrt 15 / 12 ∧
    11 / 7 < 151 / (23 * Real.sqrt 17) :=
  linear_values_proved 

/-- For fixed `q ≥ 0`, `√d g(q/d)` increases with `d` (for all real `d > 0`; the paper states it
once `g(q/d) > 0`). -/
theorem sqrt_mul_g_strictMono (q : ℝ) (hq : 0 ≤ q) :
    StrictMonoOn (fun d : ℝ => Real.sqrt d * g (q / d)) (Ioi 0) :=
  sqrt_mul_g_strictMono_proved q hq

/-! ## Section 2.1: cells and clearances -/

/-- §2.1: each sign region is connected, and the cells (components) are exactly the nonempty
sign regions, one sign pattern each. -/
theorem cells_are_sign_regions (hn : 1 ≤ n) (u : Fin n → Vec D) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    (∀ e, IsPreconnected (cell u β e)) ∧
      Set.BijOn (cell u β) {e | (cell u β e).Nonempty} (components u β) :=
  cells_are_sign_regions_proved hn u β hb hL

/-- §2.1: an open ball of radius `r > 0` about `x` lies in the cell of `s` exactly when
`dist(x, s_i u_i) + r ≤ L - β_i` for every `i`. -/
theorem ball_in_cell_iff (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (e : Signs n) (x : Vec D)
    (hx : ‖x‖ = 1) (r : ℝ) (hr : 0 < r) :
    openCap x r ⊆ cell u β e ↔ ∀ i, angle x (oriented u e i) + r ≤ L - β i :=
  ball_in_cell_iff_proved hD u hu β hb hL e x hx r hr

/-- §2.1: the inradius formula `r_s = [h_s]_+`, with the maximum `h_s` attained. -/
theorem inradius_formula (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L)
    (e : Signs n) :
    (∃ x : Vec D, ‖x‖ = 1 ∧ clearance u β e x = maxClearance u β e) ∧
      inradius (cell u β e) = pos (maxClearance u β e) ∧
      radius u β e = pos (maxClearance u β e) :=
  inradius_formula_proved hD hn u hu β hb hL e

/-- §2.1: the positive parts depend only on the Gram matrix and the widths: two pole families
with the same Gram matrix, in any ambient dimensions at least two, have the same radii. -/
theorem radius_gram_invariant {D' : ℕ} (hD : 2 ≤ D) (hD' : 2 ≤ D') (hn : 1 ≤ n)
    (u : Fin n → Vec D) (u' : Fin n → Vec D') (hu : ∀ i, ‖u i‖ = 1) (hu' : ∀ i, ‖u' i‖ = 1)
    (hG : ∀ i j, ⟪u i, u j⟫ = ⟪u' i, u' j⟫) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ L) (e : Signs n) :
    radius u β e = radius u' β e :=
  radius_gram_invariant_proved hD hD' hn u u' hu hu' hG β hb hL e

/-- §2.1: opposite sign patterns have equal radii, `r_{-s} = r_s`. -/
theorem opposite_radius (u : Fin n → Vec D) (β : Fin n → ℝ) (e : Signs n) :
    radius u β (reverseSigns e) = radius u β e :=
  opposite_radius_proved u β e

/-! ## Section 2.2: how many chambers suffice -/

/-- §2.2: raising every half-width to `α` subtracts `α` from each signed clearance, so
`r_s = [H(s) - α]_+`. -/
theorem common_width_radius (hn : 1 ≤ n) (u : Fin n → Vec D) (α : ℝ) (hα : 0 ≤ α)
    (e : Signs n) :
    radius u (common n α) e = pos (chamberRadius u e - α) :=
  common_width_radius_proved hn u α hα e

/-- Equation (3), the identity `Φ = nα + ∑_s [H(s) - α]_+` over sign pairs (half the sum over all
sign patterns). -/
theorem chambers_identity (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiEq u (common n α) (n * α + (∑ e : Signs n, pos (chamberRadius u e - α)) / 2) :=
  chambers_identity_proved hD hn u hu α hα hαL

/-- Equation (3), the inequality `Φ ≥ ∑_{s ∈ T} H(s)` for any set `T` of at most `n` sign pairs. -/
theorem chambers_bound (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L)
    (T : Finset (Signs n)) (hT : T.card ≤ n) (hpair : PairFree T) :
    PhiAtLeast u (common n α) (∑ e ∈ T, chamberRadius u e) :=
  chambers_bound_proved hD hn u hu α hα hαL T hT hpair

/-- §2.2: the minimum of `Φ` over `0 ≤ α ≤ L` is the sum of the `n` largest values of `H(s)`. -/
theorem chambers_minimum (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) :
    (∀ α : ℝ, 0 ≤ α → α ≤ L → PhiAtLeast u (common n α) (topChamberSum u)) ∧
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ L ∧ PhiEq u (common n α) (topChamberSum u) :=
  chambers_minimum_proved hD hn u hu

/-- §2.2: for a tight frame, `P = I - (d/n) U^T U` is an orthogonal projection of rank `q`
with constant diagonal `q/n`. -/
theorem tight_complement_projection (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hn : 1 ≤ n) :
    tightComplement u * tightComplement u = tightComplement u ∧
      (tightComplement u).transpose = tightComplement u ∧
      Matrix.rank (tightComplement u) = n - poleRank u ∧
      ∀ i, tightComplement u i i = ((n : ℝ) - poleRank u) / n :=
  tight_complement_projection_proved u hu htf hn

/-- §2.2: a tight frame of excess one is a centered regular simplex up to changes of signs:
the reoriented Gram matrix has off-diagonal entries `-1/(n-1)`. -/
theorem excess_one_simplex (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (htf : TightFrame u)
    (hq : n = poleRank u + 1) (hn : 2 ≤ n) :
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i j, i ≠ j → ε i * ε j * ⟪u i, u j⟫ = -1 / ((n : ℝ) - 1) :=
  excess_one_simplex_proved u hu htf hq hn

/-! ## Theorem 2.2 -/

/-- Theorem 2.2 (projection estimate). Let `n ≥ 4` unit poles span `ℝ^D`, `D ≥ 2`, and let all
half-widths be `α ∈ [0, L]`. With the frame operator `F`, the projection `P` onto the kernel of the
pole matrix and uniform random signs `s`, `Φ ≥ n arcsin([1 - E‖Ps‖_∞]_+ / √(tr F⁻¹))`, and `E‖Ps‖_∞
≤ min(√(μ (n - D)), √(2 μ log(2n)))` with `μ = max_i P_ii`. The poles need not form a tight frame.
-/
theorem theorem_2_2 (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hn : 4 ≤ n)
    (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiAtLeast u (common n α)
        (n * arcsin (pos (1 - meanSupError u) / Real.sqrt (frameMatrix u)⁻¹.trace)) ∧
      meanSupError u ≤
        min (Real.sqrt ((⨆ i, kernelProjection u i i) * ((n : ℝ) - D)))
          (Real.sqrt (2 * (⨆ i, kernelProjection u i i) * Real.log (2 * n))) :=
  ⟨theorem_2_2_phi_proved hD u hu hspan hn α hα hαL, theorem_2_2_error_proved hD u hu hspan hn⟩

/-- The example after Theorem 2.2, under its hypotheses: if `μ ≤ C/n` and `T ≤ C n` with `C > 0`,
then `Φ ≥ (√n - √(C q))/√C` once `n ≥ max(4, C q)`. -/
theorem theorem_2_2_example (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (C : ℝ) (hC : 0 < C)
    (hμ : (⨆ i, kernelProjection u i i) ≤ C / n) (hT : (frameMatrix u)⁻¹.trace ≤ C * n)
    (hn4 : 4 ≤ n) (hnq : C * ((n : ℝ) - D) ≤ n) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiAtLeast u (common n α)
      ((Real.sqrt n - Real.sqrt (C * ((n : ℝ) - D))) / Real.sqrt C) :=
  theorem_2_2_example_proved hD u hu hspan C hC hμ hT hn4 hnq α hα hαL

end TightFrameZones
