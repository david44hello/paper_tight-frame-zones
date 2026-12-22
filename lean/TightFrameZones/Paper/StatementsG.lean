/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.GramVariation
public import TightFrameZones.Proofs.GramZones
public import TightFrameZones.Proofs.GramCalculus
public import TightFrameZones.Proofs.GramAlgebra
public import TightFrameZones.Defs.Frame
public import TightFrameZones.Defs.Cuts
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Theorem 3.1: the printed route through the Gram variation, as standalone steps

Each row states one printed step of the proof of Theorem 3.1 under its own local hypotheses.
No row assumes a first failure, a minimizer or a selected counterexample of full rank; the
admissibility row assumes, as printed, a positive definite Gram matrix, and the contact rows assume
spanning poles. Applying the rows to the selected minimizer is a deduction, not a separate
statement. Each docstring names a witness showing that the hypotheses can hold. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones Filter Topology
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Existence of the minimum -/

/-- Theorem 3.1, "each `h_s` is continuous by maximization over a fixed compact sphere": for a
fixed sign pattern, `h_s = maxClearance` is jointly continuous in the poles and the half-widths.
There are no hypotheses: the signed clearance is continuous in all its arguments. -/
theorem maxClearance_continuous (e : Signs n) :
    Continuous fun p : (Fin n → Vec D) × (Fin n → ℝ) => maxClearance p.1 p.2 e :=
  maxClearance_continuous_proved e

/-- Theorem 3.1, "the integer `m` takes only finitely many values": for `n ≥ 1` zones with
half-widths in `[0, L]` the set of components is finite with at most `2^n` members.
(Any family satisfies the hypotheses.) -/
theorem components_ncard_le (hn : 1 ≤ n) (u : Fin n → Vec D) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    (components u β).Finite ∧ (components u β).ncard ≤ 2 ^ n :=
  components_ncard_le_proved hn u β hb hL

/-- Theorem 3.1, "the conjecture at the smaller count extends to zero widths": if `m ≥ 1` zones
never fail with positive half-widths, every family of `m` zones with half-widths in `[0, L]`
satisfies the inequality. (The hypothesis holds for `m ≤ 4` by the four-zone theorem.) -/
theorem zero_width_extension {m : ℕ} (hm : 1 ≤ m) (hno : ¬ Fails m) (hD : 2 ≤ D)
    (u : Fin m → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin m → ℝ) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ L) :
    componentBound u β :=
  zero_width_extension_proved hm hno hD u hu β hb hL

/-! ## The Gram variation -/

/-- Theorem 3.1, "all symmetric matrices with zero diagonal are admissible infinitesimal
variations of `G`": if `G` is positive definite with unit diagonal and `H` is symmetric with zero
diagonal, then for every small `t` the matrix `G + tH` is the Gram matrix of `n` unit vectors
`U(t)` in `ℝ^n`, with `U` continuous at `t = 0`. (Witness: `G = 1` and any such `H`.) -/
theorem gram_variation_admissible (G H : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (hG1 : ∀ i, G i i = 1) (hH : H.IsSymm) (hH0 : ∀ i, H i i = 0) :
    ∃ U : ℝ → (Fin n → Vec n), ContinuousAt U 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (∀ i, ‖U t i‖ = 1) ∧ gram (U t) = G + t • H :=
  gram_variation_admissible_proved G H hG hG1 hH hH0

/-! ## A smooth upper bound -/

/-- Theorem 3.1, "a smooth upper bound", the contact data, for poles that span the space: at a
maximizing center `x` of a sign pattern whose angles `β_i + r` (`r` the clearance at `x`) lie in
`(0, L)`, after rescaling `x = ∑ a_i s_i u_i` with `a ≥ 0` vanishing off the active set. Then `‖∑
a_i s_i u_i‖ = 1`, i.e. `vᵀ G v = 1` with `v_i = a_i s_i`, and `f(t) = ∑ a_i sin(β_i + t)` has `f(r)
= 1`, `f'(r) > 0`. (Witness: the coordinate poles of the plane, half-widths `π/8`, `x` on the
diagonal, `r = π/8`.) -/
theorem contact_combination (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (hspan : Submodule.span ℝ (Set.range u) = ⊤) (β : Fin n → ℝ)
    (e : Signs n) (x : Vec D) (hx : ‖x‖ = 1)
    (hmax : ∀ y : Vec D, ‖y‖ = 1 → clearance u β e y ≤ clearance u β e x)
    (hang : ∀ i, 0 < β i + clearance u β e x ∧ β i + clearance u β e x < L) :
    ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧
      (∀ i, a i ≠ 0 → ⟪oriented u e i, x⟫ = sin (β i + clearance u β e x)) ∧
      x = ∑ i, a i • oriented u e i ∧ ‖∑ i, a i • oriented u e i‖ = 1 ∧
      ∑ i, a i * sin (β i + clearance u β e x) = 1 ∧
      0 < ∑ i, a i * cos (β i + clearance u β e x) :=
  contact_combination_proved hD hn u hu hspan β e x hx hmax hang

/-- Theorem 3.1, "evaluating the same linear combination at a new maximizing center":
`f_s(h_s(G')) ≤ √(v_sᵀ G' v_s)`. For any unit poles `u` (the varied family), half-widths in
`[0, L]`, a sign pattern `e` and coefficients `a ≥ 0`, if the angles `β_i + h` with
`h = maxClearance u β e` are at least `-L` (the printed case has them in `(0, L)`), then
`∑ a_i sin(β_i + h) ≤ ‖∑ a_i s_i u_i‖`. (Equality in the witness of `contact_combination`.) -/
theorem clearance_upper_bound (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L)
    (e : Signs n) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hang : ∀ i, -L ≤ β i + maxClearance u β e) :
    ∑ i, a i * sin (β i + maxClearance u β e) ≤ ‖∑ i, a i • oriented u e i‖ :=
  clearance_upper_bound_proved hD hn u hu β hb hL e a ha hang

/-- Theorem 3.1, "inverting `f_s` locally gives a smooth upper bound `b_s`": let
`f(t) = ∑ a_i sin(β_i + t)` with `f(r) = 1` and `f'(r) = ∑ a_i cos(β_i + r) > 0`. There is a
local inverse `b` of `f` near `1` with `b(1) = r`: `f(b(y)) = y` for `y` near `1`, `b(f(t)) = t`
for `t` near `r`, and `b` has strict derivative `1/f'(r)` at `1`. For `(y, h)` near `(1, r)`,
`f(h) ≤ y` gives `h ≤ b(y)`; and along `vᵀ(G + τH)v = 1 + τc` (`c = vᵀHv`) the bound
`b(√(1 + τc))` has derivative `c / (2 f'(r))` at `τ = 0`, the printed `D b_s(G)[H]`.
(Witness: `a = (1/√2, 1/√2)`, `β = (π/8, π/8)`, `r = π/8`, where `f'(r) = 1`.) -/
theorem local_inverse_bound (a β : Fin n → ℝ) (r : ℝ)
    (hf : ∑ i, a i * sin (β i + r) = 1) (hf' : 0 < ∑ i, a i * cos (β i + r)) :
    ∃ b : ℝ → ℝ, b 1 = r ∧
      (∀ᶠ y in 𝓝 (1 : ℝ), ∑ i, a i * sin (β i + b y) = y) ∧
      (∀ᶠ t in 𝓝 r, b (∑ i, a i * sin (β i + t)) = t) ∧
      HasStrictDerivAt b (∑ i, a i * cos (β i + r))⁻¹ 1 ∧
      (∀ c : ℝ, HasDerivAt (fun τ => b (Real.sqrt (1 + τ * c)))
        (c / (2 * ∑ i, a i * cos (β i + r))) 0) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (1, r), ∑ i, a i * sin (β i + p.2) ≤ p.1 → p.2 ≤ b p.1 :=
  local_inverse_bound_proved a β r hf hf'

/-! ## The stationarity identity -/

/-- Theorem 3.1, "the sum has a local minimum at `G` ... its directional derivative is the
maximum ... all these directional derivatives are nonnegative", along one direction `τ`: smooth
bounds `φ_s` with derivatives `c_s` at `0`, where `φ_s(0) = 0` for `s ∈ Z`. The bound sum
`F = ∑_{s ∉ Z} φ_s + ∑_{s ∈ Z} [φ_s]_+` has right derivative `M = ∑_{s ∉ Z} c_s + ∑_{s ∈ Z} [c_s]_+`
at `0`, and `M` is the maximum of `∑ t_s c_s` over the box (`t_s = 1` off `Z`, `0 ≤ t_s ≤ 1` on
`Z`). If `Ψ` (the radius sum) has a local minimum at `0` and `Ψ ≤ F` near `0` with equality at `0`,
then `M ≥ 0`, so some `t` in the box has `∑ t_s c_s ≥ 0`.
(Witness: `φ = (1 - τ/2, τ)`, `Z` the second index, `Ψ(τ) = 1 + |τ|/2`, `t = (1, 1/2)`.) -/
theorem stationarity_box {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Finset ι)
    (φ : ι → ℝ → ℝ) (c : ι → ℝ)
    (hφ : ∀ s, HasDerivAt (φ s) (c s) 0) (hZ : ∀ s ∈ Z, φ s 0 = 0) :
    HasDerivWithinAt (fun τ => ∑ s, if s ∈ Z then pos (φ s τ) else φ s τ)
        (∑ s, if s ∈ Z then pos (c s) else c s) (Ici 0) 0 ∧
      IsGreatest {x | ∃ t : ι → ℝ, (∀ s, s ∉ Z → t s = 1) ∧ (∀ s ∈ Z, 0 ≤ t s ∧ t s ≤ 1) ∧
        x = ∑ s, t s * c s} (∑ s, if s ∈ Z then pos (c s) else c s) ∧
      ∀ Ψ : ℝ → ℝ, (∀ᶠ τ in 𝓝 (0 : ℝ), Ψ 0 ≤ Ψ τ) →
        (∀ᶠ τ in 𝓝 (0 : ℝ), Ψ τ ≤ ∑ s, if s ∈ Z then pos (φ s τ) else φ s τ) →
        Ψ 0 = (∑ s, if s ∈ Z then pos (φ s 0) else φ s 0) →
        0 ≤ ∑ s, (if s ∈ Z then pos (c s) else c s) ∧
          ∃ t : ι → ℝ, (∀ s, s ∉ Z → t s = 1) ∧ (∀ s ∈ Z, 0 ≤ t s ∧ t s ≤ 1) ∧
            0 ≤ ∑ s, t s * c s :=
  stationarity_box_proved Z φ c hφ hZ

/-- Theorem 3.1, "otherwise strict separation gives a zero-diagonal `H` with negative
derivative": vectors `v_s`, weights `q_s` and a set `Z` of signs. If for every symmetric `H` with
zero diagonal some `t` in the box (`t_s = 1` off `Z`, `0 ≤ t_s ≤ 1` on `Z`) has
`∑_s t_s q_s v_sᵀ H v_s ≥ 0`, then one `t` in the box makes `∑_s t_s q_s v_s v_sᵀ` diagonal.
(Witness: the two rows `(1, 1)/√2`, `(1, -1)/√2`, `q = (1, 2)`, `Z` the second: `t = (1, 1/2)`.) -/
theorem offdiag_stationary {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (Z : Finset ι)
    (q : ι → ℝ) (v : ι → κ → ℝ)
    (h : ∀ H : Matrix κ κ ℝ, H.IsSymm → (∀ i, H i i = 0) →
      ∃ t : ι → ℝ, (∀ s, s ∉ Z → t s = 1) ∧ (∀ s ∈ Z, 0 ≤ t s ∧ t s ≤ 1) ∧
        0 ≤ ∑ s, t s * q s * (v s ⬝ᵥ H.mulVec (v s))) :
    ∃ t : ι → ℝ, (∀ s, s ∉ Z → t s = 1) ∧ (∀ s ∈ Z, 0 ≤ t s ∧ t s ≤ 1) ∧
      ∀ i j, i ≠ j → ∑ s, t s * q s * v s i * v s j = 0 :=
  offdiag_stationary_proved Z q v h

/-- Theorem 3.1, "the second identity follows by taking the trace against `G`": if
`∑_s p_s v_s v_sᵀ = diag(D)`, `G` has unit diagonal and `v_sᵀ G v_s = 1` for every `s`, then
`∑_i D_i = ∑_s p_s`. (Witness: `v_1 = (1, 1)/√2`, `v_2 = (1, -1)/√2`, `p = D = (1/2, 1/2)`,
`G = 1`; these are the contact vectors of the plane witness of `contact_combination`.) -/
theorem diag_trace_identity {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (v : ι → κ → ℝ) (D : κ → ℝ)
    (hdiag : ∀ i j, ∑ s, p s * v s i * v s j = if i = j then D i else 0)
    (G : Matrix κ κ ℝ) (hG1 : ∀ i, G i i = 1) (hv : ∀ s, v s ⬝ᵥ G.mulVec (v s) = 1) :
    ∑ i, D i = ∑ s, p s :=
  diag_trace_identity_proved p v D hdiag G hG1 hv

/-! ## Counting each angle once -/

/-- Theorem 3.1, "discard zero weights and zero diagonal entries ... `O` has orthonormal columns
... the contact equalities give `√p_s = ∑_i |O_si| sin(β_i + r_s) √D_i`": weights `p ≥ 0` and
vectors `v_s` with `∑_s p_s v_s v_sᵀ = diag(D)`. On the retained columns `D_i > 0` the matrix
`O_si = √p_s v_si / √D_i` has orthonormal columns; a column with `D_i = 0` has `v_si = 0` in
every row with `p_s > 0`; and each contact equality `∑_i |v_si| sin θ_si = 1` gives
`√p_s = ∑_{D_i > 0} |O_si| sin θ_si √D_i`. (Witness: as for `diag_trace_identity`, `θ = π/4`.) -/
theorem orthonormal_contact {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (hp : ∀ s, 0 ≤ p s) (v : ι → κ → ℝ) (D : κ → ℝ)
    (hdiag : ∀ i j, ∑ s, p s * v s i * v s j = if i = j then D i else 0) :
    (∀ i j : {i // 0 < D i},
      ∑ s, (√(p s) * v s i / √(D i)) * (√(p s) * v s j / √(D j)) = if i = j then 1 else 0) ∧
    (∀ s i, D i = 0 → 0 < p s → v s i = 0) ∧
    ∀ (θ : ι → κ → ℝ) (s : ι), ∑ i, |v s i| * sin (θ s i) = 1 →
      √(p s) = ∑ i : {i // 0 < D i}, |√(p s) * v s i / √(D i)| * sin (θ s i) * √(D i) :=
  orthonormal_contact_proved p hp v D hdiag

/-- Theorem 3.1, eq. (7): with the data of `orthonormal_contact`, the contact equalities and
`∑_i D_i = ∑_s p_s > 0`, Cauchy–Schwarz gives `1 ≤ ∑_{s,i} O_si² sin² θ_si` over the retained
columns. (Witness: as for `orthonormal_contact`, where equality holds.) -/
theorem charge_lower {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ) (hp : ∀ s, 0 ≤ p s) (v : ι → κ → ℝ) (D : κ → ℝ)
    (hdiag : ∀ i j, ∑ s, p s * v s i * v s j = if i = j then D i else 0) (θ : ι → κ → ℝ)
    (hcontact : ∀ s, ∑ i, |v s i| * sin (θ s i) = 1) (htrace : ∑ i, D i = ∑ s, p s)
    (hpos : 0 < ∑ s, p s) :
    1 ≤ ∑ s, ∑ i : {i // 0 < D i}, (√(p s) * v s i / √(D i)) ^ 2 * sin (θ s i) ^ 2 :=
  charge_lower_proved p hp v D hdiag θ hcontact htrace hpos

/-- Theorem 3.1, "the array `(O_si²)` has column sums one and row sums at most one", for any `O`
with orthonormal columns (rows may outnumber columns). (Witness: any orthogonal matrix.) -/
theorem orthonormal_columns_sums {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (O : ι → κ → ℝ) (horth : ∀ i j, ∑ s, O s i * O s j = if i = j then 1 else 0) :
    (∀ i, ∑ s, O s i ^ 2 = 1) ∧ ∀ s, ∑ i, O s i ^ 2 ≤ 1 :=
  orthonormal_columns_sums_proved O horth

/-- Theorem 3.1, the closing estimate in non-vacuous form: for `O` with orthonormal columns and
angles `β_i, r_s ≥ 0` with `∑ β_i + ∑ r_s ≤ Φ ≤ L`, `∑ O_si² sin²(β_i + r_s) ≤ sin² Φ`, and
`sin² Φ < 1` when `Φ < L`; with `charge_lower` this is the printed contradiction.
(Witness: `O = 1` of size two, both widths and both radii `π/16`, `Φ = π/4`.) -/
theorem charge_upper {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (O : ι → κ → ℝ) (horth : ∀ i j, ∑ s, O s i * O s j = if i = j then 1 else 0)
    (β : κ → ℝ) (r : ι → ℝ) (hβ : ∀ i, 0 ≤ β i) (hr : ∀ s, 0 ≤ r s) (Φ : ℝ)
    (hsum : ∑ i, β i + ∑ s, r s ≤ Φ) (hΦ : Φ ≤ L) :
    ∑ s, ∑ i, O s i ^ 2 * sin (β i + r s) ^ 2 ≤ sin Φ ^ 2 ∧ (Φ < L → sin Φ ^ 2 < 1) :=
  charge_upper_proved O horth β r hβ hr Φ hsum hΦ

end TightFrameZones
