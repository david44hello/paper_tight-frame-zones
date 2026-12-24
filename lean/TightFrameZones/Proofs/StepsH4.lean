/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TightFrameZones.Defs.Matching
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TightFrameZones.Proofs.Matched
import TightFrameZones.Proofs.Select
import TightFrameZones.Proofs.Theory3
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Freeze 5 proofs (StepsH4), helper h5block -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Two pairs: blocks of the Gram matrix (helpers partly copied from `Proofs/Pairs.lean`) -/

/-- `z_w = ∑ (G⁻¹ w)_i v_i`. -/
private def zvec {d : ℕ} (v : Fin d → Vec D) (w : Fin d → ℝ) : Vec D :=
  ∑ i, ((gram v)⁻¹.mulVec w) i • v i

/-- Pairing a combination of the `v i` with `v j` applies the Gram matrix. -/
private lemma inner_sum_smul {d : ℕ} (v : Fin d → Vec D) (c : Fin d → ℝ) (j : Fin d) :
    ⟪v j, ∑ i, c i • v i⟫ = (gram v).mulVec c j := by
  simp only [inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, gram, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The Gram matrix of independent vectors is invertible. -/
private lemma gram_det_isUnit {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v) :
    IsUnit (gram v).det := by
  have h : (Matrix.gram ℝ v).det ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hind
  exact isUnit_iff_ne_zero.mpr h

/-- `⟪v_j, z_w⟫ = w_j`. -/
private lemma inner_zvec {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v)
    (w : Fin d → ℝ) (j : Fin d) : ⟪v j, zvec v w⟫ = w j := by
  rw [zvec, inner_sum_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (gram_det_isUnit hind), Matrix.one_mulVec]

/-- `‖z_w‖² = w ⬝ G⁻¹ w`. -/
private lemma norm_zvec_sq {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v)
    (w : Fin d → ℝ) : ‖zvec v w‖ ^ 2 = w ⬝ᵥ (gram v)⁻¹.mulVec w := by
  rw [← real_inner_self_eq_norm_sq]
  have h1 : ⟪zvec v w, zvec v w⟫ = ∑ i, ((gram v)⁻¹.mulVec w) i * ⟪v i, zvec v w⟫ := by
    show ⟪∑ i, ((gram v)⁻¹.mulVec w) i • v i, zvec v w⟫ = _
    simp only [sum_inner, real_inner_smul_left]
  rw [h1, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_zvec hind, mul_comm]

/-- If `x` pairs with every `w j` as `z_c` does, then `⟪x, z_c⟫ = ‖z_c‖²`. -/
private lemma inner_zvec_eq {d : ℕ} {w : Fin d → Vec D} (hind : LinearIndependent ℝ w)
    (x : Vec D) (c : Fin d → ℝ) (hc : ∀ j, ⟪w j, x⟫ = c j) :
    ⟪x, zvec w c⟫ = ‖zvec w c‖ ^ 2 := by
  have h1 : ⟪x, zvec w c⟫ = ∑ j, ((gram w)⁻¹.mulVec c) j * c j := by
    simp only [zvec, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm, hc]
  have h2 : ⟪zvec w c, zvec w c⟫ = ∑ j, ((gram w)⁻¹.mulVec c) j * c j := by
    show ⟪∑ j, ((gram w)⁻¹.mulVec c) j • w j, zvec w c⟫ = _
    simp only [sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_zvec hind]
  rw [← real_inner_self_eq_norm_sq, h1, h2]

/-- The defining property of `cos γ`: `|⟪x, y⟫| ≤ cos γ ‖x‖ ‖y‖` across the two spans. -/
private lemma abs_inner_le_of_ub {V1 V2 : Submodule ℝ (Vec D)} {C : ℝ}
    (hC : C ∈ upperBounds {t | ∃ x ∈ V1, ∃ y ∈ V2, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫})
    {x y : Vec D} (hx : x ∈ V1) (hy : y ∈ V2) : |⟪x, y⟫| ≤ C * (‖x‖ * ‖y‖) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hunit : ∀ z : Vec D, 0 < ‖z‖ → ‖‖z‖⁻¹ • z‖ = 1 := fun z hz => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hz.ne']
  have key : ∀ y' ∈ V2, ‖y'‖ = ‖y‖ → ⟪x, y'⟫ ≤ C * (‖x‖ * ‖y‖) := by
    intro y' hy' hn
    have h := hC ⟨‖x‖⁻¹ • x, V1.smul_mem _ hx, ‖y'‖⁻¹ • y', V2.smul_mem _ hy', hunit x hxn,
      hunit y' (hn ▸ hyn), rfl⟩
    rw [real_inner_smul_left, real_inner_smul_right, hn, ← mul_assoc, ← mul_inv,
      inv_mul_le_iff₀ (by positivity)] at h
    linarith
  refine abs_le.mpr ⟨?_, key y hy rfl⟩
  have h := key (-y) (V2.neg_mem hy) (norm_neg y)
  rw [inner_neg_right] at h
  linarith

/-- `w = x + y` with `w ⟂ y`, `⟪w, x⟫² ≤ q ‖x‖²` and angle `cos γ = C` between `x` and `y`:
then `‖w‖² ≤ q / (1 - C²)`. -/
private lemma norm_sq_le_of_orth {x y : Vec D} {C q : ℝ} (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hq : 0 ≤ q) (hang : |⟪x, y⟫| ≤ C * (‖x‖ * ‖y‖)) (horth : ⟪x + y, y⟫ = 0)
    (hcs : ⟪x + y, x⟫ ^ 2 ≤ q * ‖x‖ ^ 2) : ‖x + y‖ ^ 2 ≤ q / (1 - C ^ 2) := by
  have hX := norm_nonneg x
  have hY := norm_nonneg y
  rw [inner_add_left, real_inner_self_eq_norm_sq] at horth
  rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm] at hcs
  rw [norm_add_sq_real]
  have hP : ⟪x, y⟫ = -‖y‖ ^ 2 := by linarith
  rw [hP] at hcs hang ⊢
  rw [abs_neg, abs_of_nonneg (sq_nonneg _)] at hang
  -- `‖y‖ ≤ C ‖x‖`
  have hYX : ‖y‖ ≤ C * ‖x‖ := by
    by_contra hlt
    rw [not_le] at hlt
    have hYpos : 0 < ‖y‖ := lt_of_le_of_lt (mul_nonneg hC0 hX) hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hYpos]
  have hYX2 : ‖y‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hY hYX 2
  have hden : 0 < 1 - C ^ 2 := by nlinarith
  have hW : (1 - C ^ 2) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := by nlinarith
  rw [le_div_iff₀ hden]
  rcases eq_or_lt_of_le (sq_nonneg ‖x‖) with h0 | hpos
  · rw [← h0] at hW ⊢
    nlinarith
  · have hWnn : 0 ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := le_trans (by positivity) hW
    have h1 : ‖x‖ ^ 2 * ((‖x‖ ^ 2 + 2 * -‖y‖ ^ 2 + ‖y‖ ^ 2) * (1 - C ^ 2)) ≤ ‖x‖ ^ 2 * q := by
      nlinarith [mul_le_mul_of_nonneg_left hW hWnn]
    exact le_of_mul_le_mul_left h1 hpos

/-- `0 ≤ cos γ < 1`: the spans of two disjoint pairs of independent vectors meet only at `0`. -/
private lemma cos_bounds {v : Fin 4 → Vec D} (hind : LinearIndependent ℝ v) {C : ℝ}
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v 0, v 1}, ∃ y ∈ Submodule.span ℝ {v 2, v 3},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} C) : 0 ≤ C ∧ C < 1 := by
  obtain ⟨x, hx, y, hy, hx1, hy1, hC⟩ := hγ.1
  have hneg := hγ.2 ⟨x, hx, -y, Submodule.neg_mem _ hy, hx1, by rw [norm_neg, hy1], rfl⟩
  rw [inner_neg_right, ← hC] at hneg
  refine ⟨by linarith, lt_of_le_of_ne ?_ ?_⟩
  · have := real_inner_le_norm x y
    rw [hx1, hy1, mul_one, ← hC] at this
    exact this
  · intro h1
    have hxy : x = y := by
      have h : ‖x - y‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hx1, hy1, ← hC, h1]
        norm_num
      exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h))
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨c, e, hce⟩ := Submodule.mem_span_pair.mp hy
    have hsum : ∑ i, ![a, b, -c, -e] i • v i = 0 := by
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, neg_smul]
      calc a • v 0 + b • v 1 + -(c • v 2) + -(e • v 3)
          = (a • v 0 + b • v 1) - (c • v 2 + e • v 3) := by abel
        _ = 0 := by rw [hab, hce, hxy, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hind _ hsum
    have ha : a = 0 := h0 0
    have hb : b = 0 := h0 1
    rw [ha, hb, zero_smul, zero_smul, add_zero] at hab
    rw [← hab, norm_zero] at hx1
    exact zero_ne_one hx1

/-- `‖p - ⟪p, q⟫ q‖² = 1 - ⟪p, q⟫²` for unit vectors. -/
private lemma norm_sub_smul_sq {p q : Vec D} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p - ⟪p, q⟫ • q‖ ^ 2 = 1 - ⟪p, q⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hp,
    hq]
  ring

/-- Two independent unit vectors have `⟪v₀, v₁⟫² < 1`. -/
private lemma one_sub_sq_pos {v : Fin 4 → Vec D} (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) : 0 < 1 - ⟪v 0, v 1⟫ ^ 2 := by
  rw [← norm_sub_smul_sq (hv 0) (hv 1)]
  refine pow_pos (norm_pos_iff.mpr fun h => ?_) 2
  have hsum : ∑ i, ![1, -⟪v 0, v 1⟫, 0, 0] i • v i = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, neg_smul, one_smul, zero_smul,
      add_zero]
    rw [← sub_eq_add_neg, h]
  have h0 := Fintype.linearIndependent_iff.mp hind _ hsum 0
  exact one_ne_zero h0

/-- A form with an inner-product matrix is the inner product of the two combinations. -/
private lemma dot_inner_mat {m k : ℕ} (w : Fin m → Vec D) (w' : Fin k → Vec D)
    (a : Fin m → ℝ) (b : Fin k → ℝ) :
    a ⬝ᵥ (Matrix.of fun i j => ⟪w i, w' j⟫).mulVec b = ⟪∑ i, a i • w i, ∑ j, b j • w' j⟫ := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- `a^T G a = ‖∑ a_i w_i‖²`. -/
private lemma dot_gram {m : ℕ} (w : Fin m → Vec D) (a : Fin m → ℝ) :
    a ⬝ᵥ (gram w).mulVec a = ‖∑ i, a i • w i‖ ^ 2 := by
  rw [gram, dot_inner_mat, real_inner_self_eq_norm_sq]

/-- A combination of a pair lies in its span. -/
private lemma pair_mem (a : Fin 2 → ℝ) (p q : Vec D) :
    ∑ i, a i • ![p, q] i ∈ Submodule.span ℝ {p, q} := by
  rw [Fin.sum_univ_two]
  exact Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩

/-- The combination with coefficients `![a₀, a₁]`. -/
private lemma sum_pair (a0 a1 : ℝ) (p q : Vec D) :
    ∑ i, ![a0, a1] i • ![p, q] i = a0 • p + a1 • q := by
  simp [Fin.sum_univ_two]

/-- Two distinct members of an independent family are independent. -/
private lemma lin_pair {v : Fin 4 → Vec D} (hind : LinearIndependent ℝ v) {i j : Fin 4}
    (hij : i ≠ j) : LinearIndependent ℝ ![v i, v j] := by
  have hinj : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have h := hind.comp _ hinj
  convert h using 1
  funext k
  fin_cases k <;> rfl

/-- The projection bound: `⟪x, z⟫ = ‖z‖²` and `|⟪x, z⟫| ≤ C ‖x‖ ‖z‖` give `‖z‖² ≤ C² ‖x‖²`. -/
private lemma sq_le_of_proj {x z : Vec D} {C : ℝ} (hC0 : 0 ≤ C) (hxz : ⟪x, z⟫ = ‖z‖ ^ 2)
    (hang : |⟪x, z⟫| ≤ C * (‖x‖ * ‖z‖)) : ‖z‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
  rw [hxz, abs_of_nonneg (sq_nonneg _)] at hang
  have hz := norm_nonneg z
  have hx := norm_nonneg x
  have h1 : ‖z‖ ≤ C * ‖x‖ := by
    rcases eq_or_lt_of_le hz with h0 | hpos
    · rw [← h0]
      positivity
    · nlinarith
  have h2 : ‖z‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := pow_le_pow_left₀ hz h1 2
  linarith [h2, show (C * ‖x‖) ^ 2 = C ^ 2 * ‖x‖ ^ 2 by ring]

/-- `(1 - C²) ‖w‖² ≤ ‖z‖²` for `w = x + y` (`x ∈ V₁`, `y ∈ V₂`) with `w ⟂ V₂` and `w` pairing
with `p₀, p₁` as `z` does. -/
private lemma inv_core {p0 p1 p2 p3 w z : Vec D} {C a0 a1 a2 a3 : ℝ} (hC0 : 0 ≤ C)
    (hC1 : C < 1)
    (hang : |⟪a0 • p0 + a1 • p1, a2 • p2 + a3 • p3⟫| ≤
      C * (‖a0 • p0 + a1 • p1‖ * ‖a2 • p2 + a3 • p3‖))
    (hw : w = (a0 • p0 + a1 • p1) + (a2 • p2 + a3 • p3))
    (h0 : ⟪p0, w⟫ = ⟪p0, z⟫) (h1 : ⟪p1, w⟫ = ⟪p1, z⟫) (h2 : ⟪p2, w⟫ = 0) (h3 : ⟪p3, w⟫ = 0) :
    (1 - C ^ 2) * ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have horth : ⟪w, a2 • p2 + a3 • p3⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm p2 w,
      real_inner_comm p3 w, h2, h3]
    ring
  have hpair : ⟪w, a0 • p0 + a1 • p1⟫ = ⟪z, a0 • p0 + a1 • p1⟫ := by
    simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm p0 w, real_inner_comm p1 w, real_inner_comm p0 z, real_inner_comm p1 z,
      h0, h1]
  have hcs : ⟪w, a0 • p0 + a1 • p1⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖a0 • p0 + a1 • p1‖ ^ 2 := by
    have h := real_inner_mul_inner_self_le z (a0 • p0 + a1 • p1)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    rw [hpair, sq ⟪z, a0 • p0 + a1 • p1⟫]
    exact h
  have hden : 0 < 1 - C ^ 2 := by nlinarith
  subst hw
  have h := norm_sq_le_of_orth hC0 hC1 (sq_nonneg ‖z‖) hang horth hcs
  rw [le_div_iff₀ hden] at h
  linarith

/-- `z_c` split along the two pairs. -/
private lemma zvec_split (v : Fin 4 → Vec D) (c : Fin 4 → ℝ) :
    zvec v c = (((gram v)⁻¹.mulVec c) 0 • v 0 + ((gram v)⁻¹.mulVec c) 1 • v 1) +
      (((gram v)⁻¹.mulVec c) 2 • v 2 + ((gram v)⁻¹.mulVec c) 3 • v 3) := by
  rw [zvec, Fin.sum_univ_four]
  abel

theorem block_cross_norm_proved (v : Fin 4 → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (cosγ : ℝ)
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v 0, v 1}, ∃ y ∈ Submodule.span ℝ {v 2, v 3},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ) :
    (∀ a b : Fin 2 → ℝ,
      |a ⬝ᵥ (Matrix.of fun i j : Fin 2 => ⟪![v 0, v 1] i, ![v 2, v 3] j⟫).mulVec b| ≤
        cosγ * Real.sqrt (a ⬝ᵥ (gram ![v 0, v 1]).mulVec a) *
          Real.sqrt (b ⬝ᵥ (gram ![v 2, v 3]).mulVec b)) ∧
    ∃ a b : Fin 2 → ℝ, a ⬝ᵥ (gram ![v 0, v 1]).mulVec a = 1 ∧
      b ⬝ᵥ (gram ![v 2, v 3]).mulVec b = 1 ∧
      a ⬝ᵥ (Matrix.of fun i j : Fin 2 => ⟪![v 0, v 1] i, ![v 2, v 3] j⟫).mulVec b = cosγ := by
  have _hv := hv
  have _hind := hind
  refine ⟨fun a b => ?_, ?_⟩
  · -- with `x = a₀ v₀ + a₁ v₁`, `y = b₀ v₂ + b₁ v₃`: `a^T D b = ⟪x, y⟫`, `a^T G₁ a = ‖x‖²`
    rw [dot_inner_mat, dot_gram, dot_gram, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _), mul_assoc]
    exact abs_inner_le_of_ub hγ.2 (pair_mem a _ _) (pair_mem b _ _)
  · -- the greatest element is attained by unit vectors of the two spans
    obtain ⟨x, hx, y, hy, hx1, hy1, hC⟩ := hγ.1
    obtain ⟨a0, a1, rfl⟩ := Submodule.mem_span_pair.mp hx
    obtain ⟨b0, b1, rfl⟩ := Submodule.mem_span_pair.mp hy
    refine ⟨![a0, a1], ![b0, b1], ?_, ?_, ?_⟩
    · rw [dot_gram, sum_pair, hx1, one_pow]
    · rw [dot_gram, sum_pair, hy1, one_pow]
    · rw [dot_inner_mat, sum_pair, sum_pair, hC]

theorem schur_complement_bound_proved (v : Fin 4 → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (cosγ : ℝ)
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v 0, v 1}, ∃ y ∈ Submodule.span ℝ {v 2, v 3},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ) (a : Fin 2 → ℝ) :
    (1 - cosγ ^ 2) * (a ⬝ᵥ (gram ![v 0, v 1]).mulVec a) ≤
      a ⬝ᵥ (gram ![v 0, v 1] -
        (Matrix.of fun i j : Fin 2 => ⟪![v 0, v 1] i, ![v 2, v 3] j⟫) * (gram ![v 2, v 3])⁻¹ *
          (Matrix.of fun i j : Fin 2 => ⟪![v 0, v 1] i, ![v 2, v 3] j⟫).transpose).mulVec a := by
  have _hv := hv
  obtain ⟨hC0, -⟩ := cos_bounds hind hγ
  have hind' : LinearIndependent ℝ ![v 2, v 3] := lin_pair hind (by decide)
  set Dm := Matrix.of fun i j : Fin 2 => ⟪![v 0, v 1] i, ![v 2, v 3] j⟫ with hDm
  -- `a^T D G₂⁻¹ D^T a = c^T G₂⁻¹ c` with `c = D^T a`, `c_j = ⟪v_{2+j}, x⟫`, `x = ∑ a_i v_i`
  have hq : a ⬝ᵥ (Dm * (gram ![v 2, v 3])⁻¹ * Dm.transpose).mulVec a =
      Matrix.vecMul a Dm ⬝ᵥ (gram ![v 2, v 3])⁻¹.mulVec (Matrix.vecMul a Dm) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose]
  have hc : ∀ j, ⟪![v 2, v 3] j, ∑ i, a i • ![v 0, v 1] i⟫ = Matrix.vecMul a Dm j := fun j => by
    simp only [hDm, Matrix.vecMul, dotProduct, Matrix.of_apply, inner_sum, real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  -- `z = proj_{V₂} x` has `‖z‖² = c^T G₂⁻¹ c` and `‖z‖ ≤ cos γ ‖x‖`
  have hz2 := norm_zvec_sq hind' (Matrix.vecMul a Dm)
  have hxz := inner_zvec_eq hind' _ _ hc
  have hzmem : zvec ![v 2, v 3] (Matrix.vecMul a Dm) ∈ Submodule.span ℝ {v 2, v 3} :=
    pair_mem _ _ _
  have hsq := sq_le_of_proj hC0 hxz (abs_inner_le_of_ub hγ.2 (pair_mem a _ _) hzmem)
  rw [Matrix.sub_mulVec, dotProduct_sub, hq, ← hz2, dot_gram]
  nlinarith [hsq]

theorem inverse_block_bound_proved (v : Fin 4 → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (cosγ : ℝ)
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v 0, v 1}, ∃ y ∈ Submodule.span ℝ {v 2, v 3},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ) (a : Fin 2 → ℝ) :
    (1 - cosγ ^ 2) * (a ⬝ᵥ (Matrix.of fun i j : Fin 2 =>
        (gram v)⁻¹ (![0, 1] i) (![0, 1] j)).mulVec a) ≤ a ⬝ᵥ (gram ![v 0, v 1])⁻¹.mulVec a ∧
      (1 - cosγ ^ 2) * (a ⬝ᵥ (Matrix.of fun i j : Fin 2 =>
        (gram v)⁻¹ (![2, 3] i) (![2, 3] j)).mulVec a) ≤ a ⬝ᵥ (gram ![v 2, v 3])⁻¹.mulVec a := by
  have _hv := hv
  obtain ⟨hC0, hC1⟩ := cos_bounds hind hγ
  have h01 : LinearIndependent ℝ ![v 0, v 1] := lin_pair hind (by decide)
  have h23 : LinearIndependent ℝ ![v 2, v 3] := lin_pair hind (by decide)
  -- the angle bound for the two parts of `z_c`
  have hang : ∀ c : Fin 4 → ℝ,
      |⟪((gram v)⁻¹.mulVec c) 0 • v 0 + ((gram v)⁻¹.mulVec c) 1 • v 1,
        ((gram v)⁻¹.mulVec c) 2 • v 2 + ((gram v)⁻¹.mulVec c) 3 • v 3⟫| ≤
      cosγ * (‖((gram v)⁻¹.mulVec c) 0 • v 0 + ((gram v)⁻¹.mulVec c) 1 • v 1‖ *
        ‖((gram v)⁻¹.mulVec c) 2 • v 2 + ((gram v)⁻¹.mulVec c) 3 • v 3‖) := fun c =>
    abs_inner_le_of_ub hγ.2 (Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩)
      (Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩)
  have e0 : ⟪v 0, zvec ![v 0, v 1] a⟫ = a 0 := inner_zvec h01 a 0
  have e1 : ⟪v 1, zvec ![v 0, v 1] a⟫ = a 1 := inner_zvec h01 a 1
  have e2 : ⟪v 2, zvec ![v 2, v 3] a⟫ = a 0 := inner_zvec h23 a 0
  have e3 : ⟪v 3, zvec ![v 2, v 3] a⟫ = a 1 := inner_zvec h23 a 1
  constructor
  · -- `w = z_{(a, 0)}`: the `(1,1)` block of `G⁻¹` is `‖w‖²`, and `G₁⁻¹` is `‖z₁‖²`
    have hq : ‖zvec v ![a 0, a 1, 0, 0]‖ ^ 2 = a ⬝ᵥ (Matrix.of fun i j : Fin 2 =>
        (gram v)⁻¹ (![0, 1] i) (![0, 1] j)).mulVec a := by
      rw [norm_zvec_sq hind]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [← hq, ← norm_zvec_sq h01]
    refine inv_core hC0 hC1 (hang _) (zvec_split v _) ?_ ?_ ?_ ?_
    · simp [inner_zvec hind, e0]
    · simp [inner_zvec hind, e1]
    · simp [inner_zvec hind]
    · simp [inner_zvec hind]
  · -- `w = z_{(0, a)}`, the same with the pairs exchanged
    have hq : ‖zvec v ![0, 0, a 0, a 1]‖ ^ 2 = a ⬝ᵥ (Matrix.of fun i j : Fin 2 =>
        (gram v)⁻¹ (![2, 3] i) (![2, 3] j)).mulVec a := by
      rw [norm_zvec_sq hind]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [← hq, ← norm_zvec_sq h23]
    have hw2 : zvec v ![0, 0, a 0, a 1] =
        (((gram v)⁻¹.mulVec ![0, 0, a 0, a 1]) 2 • v 2 +
          ((gram v)⁻¹.mulVec ![0, 0, a 0, a 1]) 3 • v 3) +
        (((gram v)⁻¹.mulVec ![0, 0, a 0, a 1]) 0 • v 0 +
          ((gram v)⁻¹.mulVec ![0, 0, a 0, a 1]) 1 • v 1) := by
      rw [zvec_split, add_comm]
    refine inv_core hC0 hC1 ?_ hw2 ?_ ?_ ?_ ?_
    · rw [real_inner_comm, mul_comm (‖_‖)]
      exact hang _
    · simp [inner_zvec hind, e2]
    · simp [inner_zvec hind, e3]
    · simp [inner_zvec hind]
    · simp [inner_zvec hind]

theorem block_bound_limit_proved (cosγ : ℝ) (hγ1 : cosγ ^ 2 < 1) (v : ℕ → Fin 4 → Vec D)
    (hv : ∀ k i, ‖v k i‖ = 1) (hind : ∀ k, LinearIndependent ℝ (v k))
    (hγ : ∀ k, IsGreatest {t | ∃ x ∈ Submodule.span ℝ {v k 0, v k 1},
      ∃ y ∈ Submodule.span ℝ {v k 2, v k 3}, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ)
    (M : Matching 4) (hM : M.edges = {(0, 1), (2, 3)})
    (hc : Tendsto (fun k => |⟪v k 0, v k 1⟫|) atTop (𝓝 1)) :
    (∀ k, ∃ τ : M.edges → Bool, moment M τ (gram (v k))⁻¹ 1 ≤ 4 / (1 - cosγ ^ 2)) ∧
      Tendsto (fun k => (gram (v k))⁻¹.trace) atTop atTop := by
  have _hγ1 := hγ1
  have hB := fun k => block_bound_proved (v k) (hv k) (hind k) M hM cosγ (hγ k)
  refine ⟨fun k => ?_, ?_⟩
  · -- the right side of (19) is at most `4 / sin²γ`
    obtain ⟨⟨τ, hτ⟩, h4, -⟩ := hB k
    exact ⟨τ, hτ.trans h4⟩
  · -- `tr G⁻¹ ≥ 2 / (1 - c₁²)` and `1 - c₁² → 0⁺`
    have hpos : ∀ k, 0 < 1 - ⟪v k 0, v k 1⟫ ^ 2 := fun k => one_sub_sq_pos (hv k) (hind k)
    have hlim : Tendsto (fun k => 1 - ⟪v k 0, v k 1⟫ ^ 2) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hpos⟩
      have h := (hc.pow 2).const_sub 1
      simp only [sq_abs, one_pow, sub_self] at h
      exact h
    have hdiv : Tendsto (fun k => 2 / (1 - ⟪v k 0, v k 1⟫ ^ 2)) atTop atTop := by
      simp only [div_eq_mul_inv]
      exact hlim.inv_tendsto_nhdsGT_zero.const_mul_atTop (by norm_num)
    exact tendsto_atTop_mono (fun k => (hB k).2.2) hdiv

/-- The matching `{(0,1), (2,3)}` on `Fin 4`. -/
private def pairMatching : Matching 4 :=
  ⟨{(0, 1), (2, 3)}, by decide, by decide⟩

/-- The block bound on a family indexed by `Fin m`, `m = 4`. -/
private lemma block_on_card {m : ℕ} (hm : m = 4) (w : Fin m → Vec D) (hw : ∀ i, ‖w i‖ = 1)
    (hind : LinearIndependent ℝ w) (C : ℝ)
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {w ⟨0, by omega⟩, w ⟨1, by omega⟩},
      ∃ y ∈ Submodule.span ℝ {w ⟨2, by omega⟩, w ⟨3, by omega⟩},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} C) :
    ∃ M : Matching m, M.edges.card = 2 ∧ ∃ τ : M.edges → Bool, moment M τ (gram w)⁻¹ 1 ≤
      (2 / (1 + |⟪w ⟨0, by omega⟩, w ⟨1, by omega⟩⟫|) +
        2 / (1 + |⟪w ⟨2, by omega⟩, w ⟨3, by omega⟩⟫|)) / (1 - C ^ 2) := by
  subst hm
  exact ⟨pairMatching, by decide, (block_bound_proved w hw hind pairMatching rfl C hγ).1⟩

theorem block_bound_rules_out_proved (hD : 2 ≤ D) (u : Fin 5 → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hd : poleRank u = 4) (α : ℝ) (hα : 0 < α) (hαL : α < L) (S : Finset (Fin 5))
    (hS : S.card = 4) (hind : LinearIndependent ℝ (sub u S)) (cosγ : ℝ)
    (hγ : IsGreatest {t | ∃ x ∈ Submodule.span ℝ {sub u S ⟨0, by omega⟩, sub u S ⟨1, by omega⟩},
      ∃ y ∈ Submodule.span ℝ {sub u S ⟨2, by omega⟩, sub u S ⟨3, by omega⟩},
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ t = ⟪x, y⟫} cosγ)
    (hsmall : (2 / (1 + |⟪sub u S ⟨0, by omega⟩, sub u S ⟨1, by omega⟩⟫|) +
        2 / (1 + |⟪sub u S ⟨2, by omega⟩, sub u S ⟨3, by omega⟩⟫|)) / (1 - cosγ ^ 2) ≤
      2 / (1 - sin α)) :
    componentBound u (common 5 α) := by
  by_contra hviol
  -- some product choice has `X_τ ≤ 2 / (1 - sin α)`
  obtain ⟨M, hM, τ, hτ⟩ := block_on_card hS (sub u S) (fun i => hu _) hind cosγ hγ
  have hτ' := le_trans hτ hsmall
  -- the smallest `X_τ`; a violation forces `2 / (1 - sin α) < X_*`
  obtain ⟨τ0, -, hτ0⟩ := Finset.exists_min_image Finset.univ
    (fun τ => moment M τ (gram (sub u S))⁻¹ 1) ⟨τ, Finset.mem_univ _⟩
  have h := (two_pairs_proved hD u hu hd α hα hαL S hS hind M hM _ ⟨τ0, rfl⟩
    (fun τ' => hτ0 τ' (Finset.mem_univ _))).2.2
  have hlt := (h.1 hviol).2
  rw [h.2] at hlt
  have := hτ0 τ (Finset.mem_univ _)
  linarith

/-! ## The simplex example (helpers copied from `Proofs/Examples6.lean`) -/

private lemma inner_eq_sum (x y : Vec D) : ⟪x, y⟫ = ∑ k, x k * y k := by
  simp [PiLp.inner_apply, mul_comm]

/-- `(t^{-1/2})² = t⁻¹` for `t > 0`. -/
private lemma rpow_neg_half_sq {t : ℝ} (ht : 0 < t) : (t ^ (-(1 / 2 : ℝ))) ^ 2 = t⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  norm_num [Real.rpow_neg_one]

private lemma rpow_neg_half_pos {t : ℝ} (ht : 0 < t) : 0 < t ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_pos_of_pos ht _

/-- The determinant of `(1 - b) I + b J`. -/
private lemma det_ite {c : ℕ} {b : ℝ} (hb : 1 - b ≠ 0) :
    (Matrix.of fun k l : Fin c => if k = l then (1 : ℝ) else b).det =
      (1 - b) ^ c * (1 + c * (b / (1 - b))) := by
  have hM : (Matrix.of fun k l : Fin c => if k = l then (1 : ℝ) else b) =
      (1 - b) • (1 + Matrix.replicateCol Unit (fun _ => b / (1 - b)) *
        Matrix.replicateRow Unit (fun _ : Fin c => (1 : ℝ))) := by
    ext k l
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, smul_eq_mul]
    split_ifs <;> field_simp <;> ring
  rw [hM, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
  simp [dotProduct]

private lemma gram_eq_mul {m : ℕ} (V : Fin m → Vec D) :
    gram V = (poleMatrix V).transpose * poleMatrix V := by
  ext i j
  simp [gram, poleMatrix, Matrix.mul_apply, inner_eq_sum]

private lemma frame_transpose {m : ℕ} (V : Fin m → Vec D) :
    (frameMatrix V).transpose = frameMatrix V := by
  rw [frameMatrix, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Equality in the frame potential bound: `‖F‖² = (tr F)² / D` forces `F = c I`. -/
private lemma frame_eq_smul {m : ℕ} (V : Fin m → Vec D) (c : ℝ)
    (htr : ∑ i, gram V i i = c * D) (hfp : ∑ i, ∑ j, gram V i j ^ 2 = c ^ 2 * D) :
    frameMatrix V = c • 1 := by
  set P := poleMatrix V
  have hG := gram_eq_mul V
  have hFF : (frameMatrix V * frameMatrix V).trace = c ^ 2 * D := by
    have h1 : frameMatrix V * frameMatrix V = P * (P.transpose * P * P.transpose) := by
      simp only [frameMatrix, P, Matrix.mul_assoc]
    have h2 : P.transpose * P * P.transpose * P = gram V * gram V := by
      rw [hG]
      simp only [P, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2, ← hfp]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gram, Matrix.of_apply, sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (V i) (V j)]
  have hF : (frameMatrix V).trace = c * D := by
    rw [frameMatrix, Matrix.trace_mul_comm, ← hG, ← htr]
    rfl
  set Q := frameMatrix V - c • 1 with hQ
  have hQQ : (Q.conjTranspose * Q).trace = 0 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQ, Matrix.transpose_sub, frame_transpose,
      Matrix.transpose_smul, Matrix.transpose_one, sub_mul, mul_sub, mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hFF, hF,
      smul_eq_mul]
    ring
  have h0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 hQQ
  rw [hQ, sub_eq_zero] at h0
  exact h0

private lemma frame_inv_eq {m : ℕ} {V : Fin m → Vec D} {c : ℝ} (hc : c ≠ 0)
    (hF : frameMatrix V = c • 1) : (frameMatrix V)⁻¹ = c⁻¹ • 1 := by
  rw [hF]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- `K_R` for a frame `F = c I`. -/
private lemma kernelK_eq {m : ℕ} {V : Fin m → Vec D} {c : ℝ} (hc : c ≠ 0)
    (hF : frameMatrix V = c • 1) :
    kernelK V = (c⁻¹ * D) • (1 - c⁻¹ • gram V) + (c⁻¹ * c⁻¹) • gram V := by
  rw [kernelK, frame_inv_eq hc hF, gram_eq_mul]
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, smul_smul, mul_one]

private lemma kernelK_diag {m : ℕ} {V : Fin m → Vec D} {c : ℝ} (hc : c ≠ 0)
    (hF : frameMatrix V = c • 1) (hV : ∀ i, ‖V i‖ = 1) (i : Fin m) :
    kernelK V i i = c⁻¹ * D * (1 - c⁻¹) + c⁻¹ * c⁻¹ := by
  rw [kernelK_eq hc hF]
  simp [gram, hV]

private lemma leverage_eq {m : ℕ} {V : Fin m → Vec D} {c : ℝ} (hc : c ≠ 0)
    (hF : frameMatrix V = c • 1) (hV : ∀ i, ‖V i‖ = 1) (k : Fin m) :
    (fun l => V k l) ⬝ᵥ (frameMatrix V)⁻¹.mulVec (fun l => V k l) = c⁻¹ := by
  rw [frame_inv_eq hc hF, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h : ∑ l, V k l * V k l = 1 := by
    rw [← inner_eq_sum, real_inner_self_eq_norm_sq, hV k, one_pow]
  simp only [dotProduct, h, mul_one]

private lemma frame_det_eq {m : ℕ} {V : Fin m → Vec D} {c : ℝ} (hF : frameMatrix V = c • 1) :
    (frameMatrix V).det = c ^ D := by
  rw [hF, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

/-- The Gram matrix of a subfamily of a family with Gram matrix `(1 - b) I + b J`. -/
private lemma gram_sub_eq {m : ℕ} {V : Fin m → Vec D} {b : ℝ}
    (hV : ∀ i j, ⟪V i, V j⟫ = if i = j then 1 else b) (S : Finset (Fin m)) :
    gram (sub V S) = Matrix.of fun k l => if k = l then (1 : ℝ) else b := by
  ext k l
  simp only [gram, sub, Matrix.of_apply, hV, (S.orderEmbOfFin rfl).injective.eq_iff]

private lemma sum_ite_sq {m : ℕ} (b : ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, (if i = j then (1 : ℝ) else b) ^ 2 =
      m + ((m : ℝ) ^ 2 - m) * b ^ 2 := by
  have h : ∀ i j : Fin m, (if i = j then (1 : ℝ) else b) ^ 2 =
      b ^ 2 + (if i = j then 1 - b ^ 2 else 0) := fun i j => by
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `farc t < x` from `t^{-1/2} < sin x`. -/
private lemma farc_lt {x t : ℝ} (hx : x ∈ Ioc (-(π / 2)) (π / 2)) (h : t ^ (-(1 / 2 : ℝ)) < sin x) :
    farc t < x :=
  (arcsin_lt_iff_lt_sin' hx).2 h

private lemma maxWidth_le {β : Fin n → ℝ} {S : Finset (Fin n)} (hS : S.Nonempty) {c : ℝ}
    (h : ∀ i ∈ S, β i ≤ c) : maxWidth β S ≤ c := by
  have : Nonempty S := hS.to_subtype
  exact ciSup_le fun i => h i.1 i.2

private lemma le_maxWidth (β : Fin n → ℝ) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    β i ≤ maxWidth β S :=
  le_ciSup (f := fun j : S => β j) (Set.finite_range _).bddAbove ⟨i, hi⟩

/-- The frame data of `m` unit poles with Gram matrix `(1 + 1/D) I - (1/D) J` (a simplex). -/
private lemma simplex_frame {m : ℕ} {V : Fin m → Vec D} (hm : (m : ℝ) = D + 1) (hD : 0 < D)
    (hV : ∀ i j, ⟪V i, V j⟫ = if i = j then 1 else -1 / (D : ℝ)) :
    frameMatrix V = ((D + 1) / D : ℝ) • 1 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine frame_eq_smul _ _ ?_ ?_
  · simp only [gram, Matrix.of_apply, hV, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hm]
    field_simp
  · simp only [gram, Matrix.of_apply, hV]
    rw [sum_ite_sq, hm]
    field_simp
    ring

theorem simplex_17_numerics_proved (u : Fin 6 → Vec 5) (hu : ∀ i, ‖u i‖ = 1) (hs : RegularSimplex u)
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
    (∑ i, β i) + 16 * (0.36 - π / 10) < 1.13 := by
  have hπ := Real.pi_lt_d4
  have hπ' := Real.pi_gt_d4
  -- the simplex frame: `F = (6/5) I`, `K_ii = 25/18`, `u_kᵀ F⁻¹ u_k = 5/6`
  have hug : ∀ i j, ⟪u i, u j⟫ = if i = j then 1 else -1 / ((5 : ℕ) : ℝ) := fun i j => by
    split_ifs with h
    · rw [h, real_inner_self_eq_norm_sq, hu, one_pow]
    · rw [hs i j h]
      norm_num
  have hF : frameMatrix u = (6 / 5 : ℝ) • 1 := by
    rw [simplex_frame (by norm_num) (by norm_num) hug]
    norm_num
  have hK : ∀ i, kernelK u i i = 25 / 18 := fun i => by
    rw [kernelK_diag (by norm_num) hF hu]
    norm_num
  have hlev : ∀ k, (fun l => u k l) ⬝ᵥ (frameMatrix u)⁻¹.mulVec (fun l => u k l) = 5 / 6 :=
    fun k => by
      rw [leverage_eq (by norm_num) hF hu]
      norm_num
  -- the widths: `B = 22°`, `ē = 22°/6`
  have hB : ∑ i, β i = 22 * π / 180 := by
    simp only [Fin.sum_univ_six, hβ0, hβ 1 (by decide), hβ 2 (by decide), hβ 3 (by decide),
      hβ 4 (by decide), hβ 5 (by decide)]
    ring
  have hE : ∑ k, (1 - (fun l => u k l) ⬝ᵥ (frameMatrix u)⁻¹.mulVec (fun l => u k l)) * β k =
      22 * π / 1080 := by
    simp only [hlev]
    rw [← Finset.mul_sum, hB]
    ring
  -- `b̄`: each basis has probability `1/6` and largest width `17°` or `1°`
  have hbbar : ∑ S ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 6)),
      volProb u S * maxWidth β S = 86 * π / 1080 := by
    have hterm : ∀ S ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 6)),
        volProb u S * maxWidth β S =
          1 / 6 * (if (0 : Fin 6) ∈ S then 17 * π / 180 else π / 180) := by
      intro S hS
      have hS5 : S.card = 5 := (Finset.mem_powersetCard.1 hS).2
      have hne : S.Nonempty := Finset.card_pos.1 (by rw [hS5]; norm_num)
      have hvol : volProb u S = 1 / 6 := by
        rw [volProb, gram_sub_eq hug S, det_ite (by norm_num), frame_det_eq hF, hS5]
        norm_num
      rw [hvol]
      congr 1
      split_ifs with h0
      · refine le_antisymm (maxWidth_le hne fun i _ => ?_) ?_
        · by_cases hi : i = 0
          · rw [hi, hβ0]
          · rw [hβ i hi]
            linarith [pi_pos]
        · rw [← hβ0]
          exact le_maxWidth β h0
      · refine le_antisymm (maxWidth_le hne fun i hi => ?_) ?_
        · exact le_of_eq (hβ i fun h => h0 (h ▸ hi))
        · obtain ⟨i, hi⟩ := hne
          rw [← hβ i fun h => h0 (h ▸ hi)]
          exact le_maxWidth β hi
    rw [Finset.sum_congr rfl hterm]
    have hc1 : ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 6))).filter
        (fun S => (0 : Fin 6) ∈ S)).card = 5 := by decide
    have hc2 : ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 6))).filter
        (fun S => (0 : Fin 6) ∉ S)).card = 1 := by decide
    rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, hc1, hc2]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have htr : (kernelK u).trace = 25 / 3 := by
    simp only [Matrix.trace, Matrix.diag_apply, hK, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hfarc : farc (25 / 3) < 0.36 := by
    refine farc_lt ⟨by linarith, by linarith⟩ ?_
    have hy := rpow_neg_half_pos (t := 25 / 3) (by norm_num)
    have hy2 := rpow_neg_half_sq (t := 25 / 3) (by norm_num)
    have hsin := Real.sin_gt_sub_cube (x := 0.36) (by norm_num)
    norm_num at hy2 hsin
    nlinarith
  refine ⟨hK, htr, ?_, ?_, hfarc, ?_, ?_⟩
  · -- `Z = ∑ K_ii (1 - sin² β_i) = tr K - Y`
    simp only [hK]
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    simp only [← mul_add, cos_sq_add_sin_sq, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · rw [hbbar, hE]
    ring
  · rw [htr, hbbar, hE]
    have hp : pos (farc (25 / 3) - 86 * π / 1080 - 22 * π / 1080) < 0.36 - π / 10 :=
      max_lt (by linarith) (by linarith)
    rw [show (2 : ℝ) ^ 4 = 16 by norm_num]
    linarith
  · rw [hB]
    linarith

/-! ## Section 7: deletion settles five zones -/

/-- The printed inequality gives `L ≤ total` (copied from `Proofs/Theory3.lean`). -/
private lemma le_total_of_componentBound (hD : 2 ≤ D) (hn : 1 ≤ n) {u : Fin n → Vec D}
    {β : Fin n → ℝ} (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L)
    (h : componentBound u β) : L ≤ total u β := by
  obtain ⟨fin, hs⟩ := phiEq_total hD hn hu hb hL
  have h2 := h.2 fin.toFinset (by simp)
  have h3 := hs fin.toFinset (by simp)
  unfold SphericalZones.L
  linarith

/-- A selected minimizer at count `N = 5` with `Φ < L` is a first failure, which the deletion
answer rules out. -/
private lemma settle_core {N : ℕ} (hN : N = 5) (u : Fin N → Vec N) (β : Fin N → ℝ)
    (hsel : IsSelected u β) (hlt : total u β < L) (hpos : ∀ i, 0 < β i)
    (hmin : ∀ m < N, ¬ Fails m)
    (hans : ∀ (u : Fin 5 → Vec 5) (β : Fin 5 → ℝ), IsSelected u β → ¬ componentBound u β →
      ∃ k : Fin 5, (Finset.univ.filter fun e : Signs 4 =>
        radius u β (Four.extendSign k e true) + radius u β (Four.extendSign k e false) <
          radius (u ∘ k.succAbove) (β ∘ k.succAbove) e).card ≤ 2) : False := by
  subst hN
  have hu := hsel.1.1
  have hβ : ∀ i, 0 < β i ∧ β i ≤ L := fun i => ⟨hpos i, (hsel.1.2.1 i).2⟩
  have hnot : ¬ componentBound u β := fun h => by
    have := le_total_of_componentBound (by norm_num) (by norm_num) hu (fun i => (hpos i).le)
      (fun i => (hβ i).2) h
    linarith
  obtain ⟨k, hk⟩ := hans u β hsel hnot
  exact deletion_implication_proved (m := 4) u β ⟨by norm_num, by norm_num, hu, hβ, hnot, hmin⟩
    k hk

theorem deletion_answer_settles_five_proved
    (hans : ∀ (u : Fin 5 → Vec 5) (β : Fin 5 → ℝ), IsSelected u β → ¬ componentBound u β →
      ∃ k : Fin 5, (Finset.univ.filter fun e : Signs 4 =>
        radius u β (Four.extendSign k e true) + radius u β (Four.extendSign k e false) <
          radius (u ∘ k.succAbove) (β ∘ k.succAbove) e).card ≤ 2) :
    ¬ Fails 5 := by
  classical
  intro h5
  have h : ∃ n, Fails n := ⟨5, h5⟩
  -- Theorem 3.1: a selected minimizer at the first failing count, which is `5`
  obtain ⟨u, β, hsel⟩ := theorem_3_1_exists_proved h
  obtain ⟨hlt, hpos, h5le, -⟩ := theorem_3_1_proved h u β hsel
  exact settle_core (le_antisymm (Nat.find_min' h h5) h5le) u β hsel hlt hpos
    (fun m hm => Nat.find_min h hm) hans

/-! ## Section 7: the equatorial zones of the plane example -/

/-- A point avoids the closed `w`-neighbourhoods of the lattice `h ℤ` iff it lies within
`h/2 - w` of a midpoint `(j + 1/2) h`. -/
private lemma lattice_gap {h w x : ℝ} (hh : 0 < h) :
    (∀ l : ℤ, w < |x - l * h|) ↔ ∃ j : ℤ, |x - (j + 1 / 2) * h| < h / 2 - w := by
  constructor
  · intro hl
    refine ⟨⌊x / h⌋, ?_⟩
    have e1 : (⌊x / h⌋ : ℝ) * h ≤ x := (le_div_iff₀ hh).mp (Int.floor_le (x / h))
    have e2 : x < ((⌊x / h⌋ : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x / h))
    have hA := hl ⌊x / h⌋
    have hB := hl (⌊x / h⌋ + 1)
    push_cast at hB
    rw [abs_of_nonneg (by linarith)] at hA
    rw [abs_of_neg (by linarith)] at hB
    rw [abs_lt]
    constructor <;> linarith
  · rintro ⟨j, hj⟩ l
    -- `|(j + 1/2) - l| ≥ 1/2`
    have hk : (1 : ℝ) / 2 ≤ |((j - l : ℤ) : ℝ) + 1 / 2| := by
      rcases le_or_gt 0 (j - l) with hp | hn
      · have : (0 : ℝ) ≤ ((j - l : ℤ) : ℝ) := by exact_mod_cast hp
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have : ((j - l : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show j - l ≤ -1 by omega)
        rw [abs_of_neg (by linarith)]
        linarith
    have hjl : h / 2 ≤ |((j : ℝ) + 1 / 2) * h - l * h| := by
      rw [show ((j : ℝ) + 1 / 2) * h - l * h = (((j - l : ℤ) : ℝ) + 1 / 2) * h by push_cast; ring,
        abs_mul, abs_of_pos hh]
      nlinarith
    have htri := abs_add_le (((j : ℝ) + 1 / 2) * h - x) (x - l * h)
    rw [show ((j : ℝ) + 1 / 2) * h - x + (x - l * h) = ((j : ℝ) + 1 / 2) * h - l * h by ring,
      abs_sub_comm (((j : ℝ) + 1 / 2) * h) x] at htri
    linarith

/-- `sin a < |cos ψ|` iff `ψ` lies within `π/2 - a` of a multiple of `π` (`0 ≤ a ≤ π/2`). -/
private lemma sin_lt_abs_cos_iff {a ψ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2) :
    sin a < |cos ψ| ↔ ∃ k : ℤ, |ψ - k * π| < π / 2 - a := by
  have key : ∀ k : ℤ, |cos ψ| = |cos (ψ - k * π)| := fun k => by
    rw [cos_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hsa : sin a = cos (π / 2 - a) := (cos_pi_div_two_sub a).symm
  constructor
  · intro h
    -- the nearest multiple of `π`
    refine ⟨round (ψ / π), ?_⟩
    have hφb : |ψ - round (ψ / π) * π| ≤ π / 2 := by
      have hr := abs_sub_round (ψ / π)
      rw [show ψ - (round (ψ / π) : ℝ) * π = (ψ / π - round (ψ / π)) * π by
        rw [sub_mul, div_mul_cancel₀ _ pi_pos.ne'], abs_mul, abs_of_pos pi_pos]
      nlinarith [pi_pos]
    rw [key (round (ψ / π)), ← cos_abs (ψ - round (ψ / π) * π),
      abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (ψ - round (ψ / π) * π)],
        hφb⟩), hsa] at h
    by_contra hge
    rw [not_lt] at hge
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) hge
    linarith
  · rintro ⟨k, hk⟩
    rw [key k, hsa]
    have hc : cos (π / 2 - a) < cos |ψ - k * π| :=
      cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hk
    rw [cos_abs] at hc
    exact hc.trans_le (le_abs_self _)

/-- The equator crossing for `N` zones of half-width `w = (L - 2ε)/N` at the angles `iπ/N`. -/
private lemma arcs_core {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε' : 2 * ε < L) (θ : ℝ) :
    (∀ i : ℕ, i < N → sin ((L - 2 * ε) / N) < |cos (θ - (i : ℝ) * π / N)|) ↔
      ∃ j : ℤ, |θ - (π / 2 + ((j : ℝ) + 1 / 2) * π / N)| < 2 * ε / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL2 : L = π / 2 := rfl
  have hw0 : 0 ≤ (L - 2 * ε) / N := div_nonneg (by linarith) hNr.le
  have hw1 : (L - 2 * ε) / N ≤ π / 2 :=
    (div_le_self (by linarith) hN1).trans (by linarith)
  have hgap : π / N / 2 - (L - 2 * ε) / N = 2 * ε / N := by
    rw [hL2]
    ring
  -- one zone: `ψ` avoids the `w`-neighbourhoods of `π/2 + π ℤ`
  have hone : ∀ ψ, sin ((L - 2 * ε) / N) < |cos ψ| ↔
      ∀ l : ℤ, (L - 2 * ε) / N < |ψ - π / 2 - l * π| := fun ψ => by
    rw [sin_lt_abs_cos_iff hw0 hw1, lattice_gap pi_pos]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      rw [show ψ - π / 2 - (((k - 1 : ℤ) : ℝ) + 1 / 2) * π = ψ - k * π by push_cast; ring]
      exact hk
    · rintro ⟨j, hj⟩
      refine ⟨j + 1, ?_⟩
      rw [show ψ - ((j + 1 : ℤ) : ℝ) * π = ψ - π / 2 - ((j : ℝ) + 1 / 2) * π by push_cast; ring]
      exact hj
  -- all zones: `θ - π/2` avoids the neighbourhoods of the lattice `(π/N) ℤ`
  have hall : (∀ i : ℕ, i < N → sin ((L - 2 * ε) / N) < |cos (θ - (i : ℝ) * π / N)|) ↔
      ∀ l : ℤ, (L - 2 * ε) / N < |(θ - π / 2) - l * (π / N)| := by
    simp only [hone]
    constructor
    · intro h l
      have hNz : (0 : ℤ) < N := by exact_mod_cast hN
      have hr0 : 0 ≤ l % N := Int.emod_nonneg l hNz.ne'
      have hr1 : l % N < N := Int.emod_lt_of_pos l hNz
      have hi : (((l % N).toNat : ℕ) : ℤ) = l % N := Int.toNat_of_nonneg hr0
      have hiN : (l % N).toNat < N := by omega
      have hl : (l : ℝ) = (((l % N).toNat : ℕ) : ℝ) + N * ((l / N : ℤ) : ℝ) := by
        have hz : l = (((l % N).toNat : ℕ) : ℤ) + N * (l / N) := by
          rw [hi]
          exact (Int.emod_add_mul_ediv l N).symm
        exact_mod_cast hz
      have := h _ hiN (l / N)
      rw [show θ - π / 2 - (l : ℝ) * (π / N) =
          θ - (((l % N).toNat : ℕ) : ℝ) * π / N - π / 2 - ((l / N : ℤ) : ℝ) * π by
        rw [hl]
        field_simp
        ring]
      exact this
    · intro h i _ k
      have := h (i + N * k)
      rw [show θ - (i : ℝ) * π / N - π / 2 - (k : ℝ) * π =
          θ - π / 2 - (((i + N * k : ℤ)) : ℝ) * (π / N) by
        push_cast
        field_simp
        ring]
      exact this
  rw [hall, lattice_gap (div_pos pi_pos hNr), hgap]
  refine exists_congr fun j => ?_
  rw [show θ - π / 2 - ((j : ℝ) + 1 / 2) * (π / N) = θ - (π / 2 + ((j : ℝ) + 1 / 2) * π / N) by
    ring]

theorem plane_equator_arcs_proved (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : 2 * ε < L)
    (θ : ℝ) :
    (∀ i : ℕ, i < n - 1 → sin ((L - 2 * ε) / ((n : ℝ) - 1)) <
        |cos (θ - (i : ℝ) * π / ((n : ℝ) - 1))|) ↔
      ∃ j : ℤ, |θ - (π / 2 + ((j : ℝ) + 1 / 2) * π / ((n : ℝ) - 1))| < 2 * ε / ((n : ℝ) - 1) := by
  have hN : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h := arcs_core (N := n - 1) (by omega) hε hε' θ
  rw [hN] at h
  exact h

/-- The equatorial direction at angle `t`. -/
private def eqDir (t : ℝ) : Vec 3 := !₂[cos t, sin t, 0]

/-- The equatorial angle `θ_k = kπ/N`. -/
private def eqAngle (N k : ℕ) : ℝ := (k : ℝ) * π / N

/-- The `N` equatorial poles. -/
private def eqPole (N : ℕ) (i : Fin N) : Vec 3 := eqDir (eqAngle N i)

private lemma inner_vec3 (a b c : ℝ) (x : Vec 3) :
    ⟪!₂[a, b, c], x⟫ = a * x 0 + b * x 1 + c * x 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

private lemma inner_eqDir (t : ℝ) (x : Vec 3) : ⟪eqDir t, x⟫ = cos t * x 0 + sin t * x 1 := by
  rw [eqDir, inner_vec3]
  ring

private lemma eqDir_inner_eqDir (s t : ℝ) : ⟪eqDir s, eqDir t⟫ = cos (s - t) := by
  rw [inner_eqDir, eqDir, cos_sub]
  simp

private lemma eqDir_unit (t : ℝ) : ‖eqDir t‖ = 1 := by
  have h : ‖eqDir t‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, eqDir_inner_eqDir, sub_self, cos_zero]
  nlinarith [norm_nonneg (eqDir t)]

private lemma eq_pole_unit {N : ℕ} : ∀ i : Fin N, ‖eqPole N i‖ = 1 := fun _ => eqDir_unit _

private lemma inner_oriented (u : Fin n → Vec D) (e : Signs n) (a b : Fin n) :
    ⟪oriented u e a, oriented u e b⟫ = if e a = e b then ⟪u a, u b⟫ else -⟪u a, u b⟫ := by
  unfold oriented
  cases e a <;> cases e b <;> simp

/-- `⟪o_i, y⟫ = σ_i ⟪u_i, y⟫` with the sign `σ_i = ±1` of `e i`. -/
private lemma inner_oriented_left (u : Fin n → Vec D) (e : Signs n) (i : Fin n) (y : Vec D) :
    ⟪oriented u e i, y⟫ = (if e i then 1 else -1) * ⟪u i, y⟫ := by
  unfold oriented
  split_ifs <;> simp

/-- Unit vectors with inner product `-cos φ` are at angle `π - φ`. -/
private lemma angle_eq_of_inner {a b : Vec D} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {φ : ℝ}
    (h0 : 0 ≤ φ) (hπ : φ ≤ π) (h : ⟪a, b⟫ = -cos φ) : angle a b = π - φ := by
  unfold angle
  rw [ha, hb, mul_one, div_one, h, arccos_neg, arccos_cos h0 hπ]

/-- Every sign pattern has two oriented poles at angle `π - π/N`: a sign change between
consecutive poles, or else the first and last poles with equal signs. -/
private lemma eq_exists_pair {N : ℕ} (hN : 2 ≤ N) (e : Signs N) :
    ∃ a b : Fin N, ⟪oriented (eqPole N) e a, oriented (eqPole N) e b⟫ = -cos (π / N) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  by_cases h : ∃ (k : ℕ) (hk : k + 1 < N), e ⟨k, by omega⟩ ≠ e ⟨k + 1, hk⟩
  · -- a sign change between the consecutive poles `k` and `k + 1`
    obtain ⟨k, hk, hne⟩ := h
    refine ⟨⟨k, by omega⟩, ⟨k + 1, hk⟩, ?_⟩
    rw [inner_oriented, eqPole, eqPole, eqDir_inner_eqDir]
    simp only [hne, ↓reduceIte, neg_inj]
    show cos ((k : ℝ) * π / N - ((k + 1 : ℕ) : ℝ) * π / N) = cos (π / N)
    rw [show (k : ℝ) * π / N - ((k + 1 : ℕ) : ℝ) * π / N = -(π / N) by push_cast; ring, cos_neg]
  · -- no sign change: the poles `0` and `N - 1` carry the same sign
    push Not at h
    have hall : ∀ k (hk : k < N), e ⟨k, hk⟩ = e ⟨0, by omega⟩ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => rw [← h k hk, ih (by omega)]
    refine ⟨⟨0, by omega⟩, ⟨N - 1, by omega⟩, ?_⟩
    rw [inner_oriented, eqPole, eqPole, eqDir_inner_eqDir]
    simp only [(hall (N - 1) (by omega)).symm, ↓reduceIte]
    show cos (((0 : ℕ) : ℝ) * π / N - ((N - 1 : ℕ) : ℝ) * π / N) = -cos (π / N)
    rw [show ((0 : ℕ) : ℝ) * π / N - ((N - 1 : ℕ) : ℝ) * π / N = -(π - π / N) by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring]
    rw [cos_neg, cos_pi_sub]

/-- Each sign pattern has radius at most `2ε/N`. -/
private lemma eq_radius_le {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (e : Signs N) :
    radius (eqPole N) (fun _ => (L - 2 * ε) / N) e ≤ 2 * ε / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply radius_le_of_forall (by positivity)
  intro x r _ hf
  obtain ⟨a, b, hab⟩ := eq_exists_pair hN e
  have hφ : π / N ≤ π := div_le_self pi_pos.le (by exact_mod_cast (show 1 ≤ N by omega))
  have hang := angle_eq_of_inner (oriented_unit eq_pole_unit e a)
    (oriented_unit eq_pole_unit e b) (by positivity) hφ hab
  -- the triangle inequality for angles through the center `x`
  have htri := angle_le_angle_add_angle (oriented (eqPole N) e a) x (oriented (eqPole N) e b)
  rw [hang, angle_comm (oriented (eqPole N) e a) x] at htri
  have h1 : angle x (oriented (eqPole N) e a) + (L - 2 * ε) / N + r ≤ L := hf.2 a
  have h2 : angle x (oriented (eqPole N) e b) + (L - 2 * ε) / N + r ≤ L := hf.2 b
  unfold L at h1 h2
  have hw : 2 * ((π / 2 - 2 * ε) / N) = π / N - 2 * (2 * ε / N) := by field_simp
  linarith

/-- With a sign `σ = ±1`: `σ c ≤ |c|`. -/
private lemma sign_le_abs {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * c ≤ |c| := by
  rcases hσ with rfl | rfl
  · rw [one_mul]
    exact le_abs_self c
  · rw [neg_one_mul]
    exact neg_le_abs c

/-- Two signs agree when both make `A` positive; then `σ B = (-1)^k B`. -/
private lemma sign_match {σ A B T : ℝ} (k : ℤ) (hσ : σ = 1 ∨ σ = -1) (hA : 0 < σ * A)
    (hA' : 0 < (-1) ^ k * A) (hB : T ≤ (-1) ^ k * B) : T ≤ σ * B := by
  rcases Int.even_or_odd k with hk | hk
  · rw [hk.neg_one_zpow] at hA' hB
    rcases hσ with rfl | rfl <;> linarith
  · rw [hk.neg_one_zpow] at hA' hB
    rcases hσ with rfl | rfl <;> linarith

/-- Polar form of the equatorial part of a unit vector. -/
private lemma polar_form {x : Vec 3} (hx : ‖x‖ = 1) :
    ∃ ρ θ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ∀ t, ⟪eqDir t, x⟫ = ρ * cos (θ - t) := by
  set z : ℂ := ⟨x 0, x 1⟩ with hz
  refine ⟨‖z‖, Complex.arg z, norm_nonneg z, ?_, fun t => ?_⟩
  · have h1 : ‖z‖ ^ 2 = x 0 * x 0 + x 1 * x 1 := by
      rw [Complex.sq_norm, hz, Complex.normSq_mk]
    have h2 := inner_eq_sum x x
    rw [real_inner_self_eq_norm_sq, Fin.sum_univ_three, hx] at h2
    nlinarith [norm_nonneg z, mul_self_nonneg (x 2)]
  · have h0 : ‖z‖ * cos (Complex.arg z) = x 0 := Complex.norm_mul_cos_arg z
    have h1 : ‖z‖ * sin (Complex.arg z) = x 1 := Complex.norm_mul_sin_arg z
    rw [inner_eqDir, ← h0, ← h1, cos_sub]
    ring

/-- A nonempty cell contains the cap of radius `2ε/N` about the middle of its equatorial arc. -/
private lemma eq_radius_ge {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε' : 2 * ε < L)
    {e : Signs N} {x : Vec 3} (hx : x ∈ cell (eqPole N) (fun _ => (L - 2 * ε) / N) e) :
    2 * ε / N ≤ radius (eqPole N) (fun _ => (L - 2 * ε) / N) e := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL2 : L = π / 2 := rfl
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = π / N := ⟨_, rfl⟩
  have hhpos : 0 < h := hh ▸ div_pos pi_pos hNr
  have hπh : π = N * h := by
    rw [hh]
    field_simp
  have hhle : 2 * h ≤ π := by
    rw [hπh]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hhpos.le
  have hθi : ∀ i : Fin N, eqAngle N i = ((i : ℕ) : ℝ) * h := fun i => by
    rw [eqAngle, hh, mul_div_assoc]
  have hgap : 2 * ε / N < h / 2 := by
    have : h / 2 - 2 * ε / N = (π / 2 - 2 * ε) / N := by
      rw [hh]
      ring
    have : 0 < (π / 2 - 2 * ε) / N := div_pos (by linarith) hNr
    linarith
  have hwh : (L - 2 * ε) / N + 2 * ε / N = h / 2 := by
    rw [hh, hL2]
    ring
  have hsw : 0 ≤ sin ((L - 2 * ε) / N) :=
    sin_nonneg_of_nonneg_of_le_pi (div_nonneg (by linarith) hNr.le)
      ((div_le_self (by linarith) (by exact_mod_cast (show 1 ≤ N by omega))).trans
        (by linarith [pi_pos]))
  obtain ⟨hx1, hxs⟩ := hx
  obtain ⟨ρ, θ, hρ0, hρ1, hρ⟩ := polar_form hx1
  -- the signs `σ_i`: `ρ σ_i cos (θ - θ_i) > sin w`
  have hσ : ∀ i : Fin N, (if e i then (1 : ℝ) else -1) = 1 ∨ (if e i then (1 : ℝ) else -1) = -1 :=
    fun i => by split_ifs <;> simp
  have hpos : ∀ i : Fin N, sin ((L - 2 * ε) / N) <
      ρ * ((if e i then (1 : ℝ) else -1) * cos (θ - eqAngle N i)) := fun i => by
    have := hxs i
    rw [inner_oriented_left, eqPole, hρ, mul_left_comm] at this
    exact this
  have hsig : ∀ i : Fin N, 0 < (if e i then (1 : ℝ) else -1) * cos (θ - eqAngle N i) :=
    fun i => pos_of_mul_pos_right (hsw.trans_lt (hpos i)) hρ0
  -- the equatorial angle `θ` lies within `2ε/N` of a gap middle `m`
  have harc : ∀ i : ℕ, i < N → sin ((L - 2 * ε) / N) < |cos (θ - (i : ℝ) * π / N)| :=
    fun i hi => by
      have h1 := hpos ⟨i, hi⟩
      have h3 := sign_le_abs (c := cos (θ - eqAngle N (⟨i, hi⟩ : Fin N))) (hσ ⟨i, hi⟩)
      have h4 := mul_le_of_le_one_left (hsig ⟨i, hi⟩).le hρ1
      show sin ((L - 2 * ε) / N) < |cos (θ - eqAngle N (⟨i, hi⟩ : Fin N))|
      linarith
  obtain ⟨j, hj⟩ := (arcs_core (by omega) hε hε' θ).mp harc
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = π / 2 + ((j : ℝ) + 1 / 2) * h := ⟨_, rfl⟩
  have hjm : |θ - m| < 2 * ε / N := by
    rw [hm, hh, ← mul_div_assoc]
    exact hj
  -- at the middle `m`: `σ_i cos (m - θ_i) ≥ sin (h/2)`
  have hinner_c : ∀ i : Fin N, ⟪eqDir m, oriented (eqPole N) e i⟫ =
      (if e i then (1 : ℝ) else -1) * cos (m - eqAngle N i) := fun i => by
    rw [real_inner_comm, inner_oriented_left, real_inner_comm, eqPole, eqDir_inner_eqDir]
  have hcos : ∀ i : Fin N, cos (π / 2 - h / 2) ≤ ⟪eqDir m, oriented (eqPole N) e i⟫ := by
    intro i
    obtain ⟨l, hl⟩ : ∃ l : ℤ, l = j - ((i : ℕ) : ℤ) := ⟨_, rfl⟩
    have hNz : (0 : ℤ) < N := by exact_mod_cast (show 0 < N by omega)
    have hr0 : (0 : ℝ) ≤ ((l % N : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg l hNz.ne'
    have hr1 : ((l % N : ℤ) : ℝ) + 1 ≤ N := by
      exact_mod_cast (show l % N + 1 ≤ N by have := Int.emod_lt_of_pos l hNz; omega)
    have hlr : ((l % N : ℤ) : ℝ) + N * ((l / N : ℤ) : ℝ) = (j : ℝ) - ((i : ℕ) : ℝ) := by
      have hz : l % N + N * (l / N) = j - ((i : ℕ) : ℤ) := by
        rw [Int.emod_add_mul_ediv, hl]
      exact_mod_cast hz
    -- `m - θ_i - kπ = (r + 1/2) h - π/2` with `k = q + 1`
    have hA : |m - eqAngle N i - ((l / N + 1 : ℤ) : ℝ) * π| ≤ π / 2 - h / 2 := by
      have e1 : m - eqAngle N i - ((l / N + 1 : ℤ) : ℝ) * π =
          (((l % N : ℤ) : ℝ) + 1 / 2) * h - π / 2 := by
        rw [hm, hθi]
        push_cast
        linear_combination (-h) * hlr + (-((l / N : ℤ) : ℝ)) * hπh
      rw [e1, abs_le]
      have := mul_nonneg hr0 hhpos.le
      have := mul_le_mul_of_nonneg_right hr1 hhpos.le
      constructor <;> nlinarith
    have hB : |θ - eqAngle N i - ((l / N + 1 : ℤ) : ℝ) * π| < π / 2 := by
      have htri := abs_add_le (m - eqAngle N i - ((l / N + 1 : ℤ) : ℝ) * π) (θ - m)
      rw [show m - eqAngle N i - ((l / N + 1 : ℤ) : ℝ) * π + (θ - m) =
        θ - eqAngle N i - ((l / N + 1 : ℤ) : ℝ) * π by ring] at htri
      linarith
    have hcB : 0 < (-1) ^ (l / N + 1) * cos (θ - eqAngle N i) := by
      rw [← cos_sub_int_mul_pi]
      exact cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hB).1], by linarith [(abs_lt.mp hB).2]⟩
    have hcA : cos (π / 2 - h / 2) ≤ (-1) ^ (l / N + 1) * cos (m - eqAngle N i) := by
      rw [← cos_sub_int_mul_pi, ← cos_abs (m - eqAngle N i - ((l / N + 1 : ℤ) : ℝ) * π)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hA
    rw [hinner_c]
    exact sign_match (l / N + 1) (hσ i) (hsig i) hcB hcA
  -- so the cap of radius `2ε/N` about `eqDir m` fits in the cell
  refine le_radius_of_fits (by omega) (x := eqDir m) ⟨eqDir_unit m, fun i => ?_⟩
  have hangle : angle (eqDir m) (oriented (eqPole N) e i) ≤ π / 2 - h / 2 := by
    unfold angle
    rw [eqDir_unit, oriented_unit eq_pole_unit e i, mul_one, div_one]
    calc arccos ⟪eqDir m, oriented (eqPole N) e i⟫ ≤ arccos (cos (π / 2 - h / 2)) :=
          arccos_le_arccos (hcos i)
      _ = π / 2 - h / 2 := arccos_cos (by linarith) (by linarith [pi_pos])
  show angle (eqDir m) (oriented (eqPole N) e i) + (L - 2 * ε) / N + 2 * ε / N ≤ L
  linarith

/-- The cells of the `N` equatorial zones all have inradius `2ε/N`. -/
private lemma cells_core {N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε' : 2 * ε < L) :
    ∀ K ∈ components (eqPole N) (fun _ => (L - 2 * ε) / N), inradius K = 2 * ε / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : ∀ _ : Fin N, (0 : ℝ) ≤ (L - 2 * ε) / N := fun _ => div_nonneg (by linarith) hNr.le
  have hL : ∀ _ : Fin N, (L - 2 * ε) / N ≤ L := fun _ =>
    (div_le_self (by linarith) (by exact_mod_cast (show 1 ≤ N by omega))).trans (by linarith)
  intro K hK
  obtain ⟨e, he, rfl⟩ := (components_image (by omega) eq_pole_unit hb hL).surjOn hK
  rw [inradius_eq_radius (by norm_num) eq_pole_unit hb hL]
  obtain ⟨x, hx⟩ := (mem_live_iff (by omega) eq_pole_unit hb hL).mp he
  exact le_antisymm (eq_radius_le hN hε e) (eq_radius_ge hN hε hε' hx)

theorem plane_equator_cells_proved (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε' : 2 * ε < L) :
    ∀ K ∈ components (fun i : Fin (n - 1) =>
        !₂[cos (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), sin (((i : ℕ) : ℝ) * π / ((n : ℝ) - 1)), 0])
        (fun _ => (L - 2 * ε) / ((n : ℝ) - 1)),
      inradius K = 2 * ε / ((n : ℝ) - 1) := by
  have hN : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [← hN]
  exact cells_core (by omega) hε hε'

end TightFrameZones
