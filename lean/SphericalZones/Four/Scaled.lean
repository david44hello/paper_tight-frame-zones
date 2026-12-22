/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Opposite
public import SphericalZones.Four.Narrow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scaled wall inequalities and the three weights of a split -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b p : Fin 4 → ℝ} {i j k l : Fin 4}
    {x y u : Vec d} {r t : ℝ}

def scaled (x : Vec d) (r : ℝ) := (cos r)⁻¹ • x

theorem Selected.radius_ltL (h : Selected v b) (e : Signs 4) :
    radius v b e < L := by
  have he := radius_add_le (u := v) (e := e) (fun i => (h.ltL i).le) 0
  linarith [h.pos 0]

theorem Selected.bound_tan (h : Selected v b) (hij : b i ≤ b j) :
    tan (b i) ≤ tan (b j) := by
  rcases hij.eq_or_lt with heq | hlt
  · rw [heq]
  · exact (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (h.pos i).le (h.ltL j) hlt).le

theorem scaled_gap (ht : 0 < cos t) (hr : 0 < cos r) (u x : Vec d) :
    ⟪u, x⟫ - sin (t + r) =
    cos t * cos r * (⟪scaled u t, scaled x r⟫ - (tan t + tan r)) := by
  rw [scaled, scaled, real_inner_smul_left, real_inner_smul_right,
    Real.sin_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp

theorem scaled_le (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (ht : 0 < t) (hr : 0 < r)
    (hl : t + r ≤ L) :
    angle x u + t + r ≤ L ↔ tan t + tan r ≤ ⟪scaled u t, scaled x r⟫ := by
  have ht' := cos_pos_of_width ht (by linarith)
  have hr' := cos_pos_of_width hr (by linarith)
  rw [add_assoc, ← angle_side_le_iff hx hu (add_pos ht hr).le hl,
    ← sub_nonneg, scaled_gap ht' hr', mul_nonneg_iff_of_pos_left (mul_pos ht' hr'), sub_nonneg]

theorem scaled_lt (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (ht : 0 < t) (hr : 0 < r)
    (hl : t + r ≤ L) :
    angle x u + t + r < L ↔ tan t + tan r < ⟪scaled u t, scaled x r⟫ := by
  have ht' := cos_pos_of_width ht (by linarith)
  have hr' := cos_pos_of_width hr (by linarith)
  rw [add_assoc, ← angle_side_iff hx hu (add_pos ht hr).le hl,
    ← sub_pos, scaled_gap ht' hr', mul_pos_iff_of_pos_left (mul_pos ht' hr'), sub_pos]

theorem scaled_eq (ht : 0 < cos t) (hr : 0 < cos r) (u x : Vec d) :
    ⟪u, x⟫ = sin (t + r) ↔ ⟪scaled u t, scaled x r⟫ = tan t + tan r := by
  rw [← sub_eq_zero, scaled_gap ht hr, mul_eq_zero, or_iff_right (mul_pos ht hr).ne', sub_eq_zero]

@[simp] theorem scaled_neg (x : Vec d) (r : ℝ) : scaled (-x) r = -scaled x r := by
  simp [scaled]

namespace Frame
variable (F : Frame v b p)

theorem match_edges (q : Quad i j k l) :
    F.W k l = F.W i j ∧ F.W j l = F.W i k ∧ F.W j k = F.W i l :=
  ⟨(F.opposite q).symm, (F.opposite q.swapMiddle).symm,
    (F.opposite q.swapRight.swapMiddle).symm⟩

def shiftAmount (i j k l : Fin 4) (r : ℝ) : ℝ :=
  (F.W i k + F.W i l - F.W i j) * tan r / (2 * F.W i j)

theorem row_k (q : Quad i j k l) (X : Vec d) :
    F.γ k * ⟪X, F.c k⟫ = F.W i k * ⟪pole v b i, X⟫ +
      F.W i l * ⟪pole v b j, X⟫ + F.W i j * ⟪pole v b l, X⟫ := by
  have he := congrArg (fun y : Vec d => ⟪y, X⟫) (F.row_pole k)
  simp only [sum_inner, real_inner_smul_left] at he
  rw [q.sum, F.diag, zero_mul, add_zero, F.symm k i, F.symm k j,
    (F.match_edges q).2.2, (F.match_edges q).1, real_inner_comm X (F.c k)] at he
  exact he.symm

theorem row_l (q : Quad i j k l) (X : Vec d) :
    F.γ l * ⟪X, F.c l⟫ = F.W i l * ⟪pole v b i, X⟫ +
      F.W i k * ⟪pole v b j, X⟫ + F.W i j * ⟪pole v b k, X⟫ :=
  F.row_k q.swapRight X

theorem balance (q : Quad i j k l) (X : Vec d) :
    F.γ i * ⟪pole v b i, X⟫ + F.γ j * ⟪pole v b j, X⟫ +
      F.γ k * ⟪pole v b k, X⟫ + F.γ l * ⟪pole v b l, X⟫ = 0 := by
  have he := congrArg (fun y : Vec d => ⟪y, X⟫) F.null
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at he
  rwa [q.sum] at he

def data (q : Quad i j k l) (hr : 0 < r) (hrL : r < L) : SplitData where
  A := tan (b i)
  B := tan (b j)
  K := tan (b k)
  O := tan (b l)
  P := F.W i k
  Q := F.W i l
  W := F.W i j
  gA := F.γ i
  gB := F.γ j
  gK := F.γ k
  gO := F.γ l
  z := tan r
  h := F.shiftAmount i j k l r
  ppos := F.off q.ik
  qpos := F.off q.il
  wpos := F.off q.ij
  zpos := Real.tan_pos_of_pos_of_lt_pi_div_two hr hrL
  ptri := (F.triangle q.swapMiddle).trans_eq (add_comm _ _)
  qtri := (F.triangle q.swapRight.swapMiddle).trans_eq (add_comm _ _)
  wtri := F.triangle q
  rowA := by
    have he := F.row_width i
    rw [q.sum, F.diag, zero_mul, zero_add] at he
    exact he.symm
  rowB := by
    have he := F.row_width j
    rw [q.sum, F.diag, zero_mul, add_zero, F.symm j i,
      (F.match_edges q).2.2, (F.match_edges q).2.1] at he
    exact he.symm
  rowK := by
    have he := F.row_width k
    rw [q.sum, F.diag, zero_mul, add_zero, F.symm k i, F.symm k j,
      (F.match_edges q).2.2, (F.match_edges q).1] at he
    exact he.symm
  rowO := by
    have he := F.row_width l
    rw [q.sum, F.diag, zero_mul, add_zero, F.symm l i, F.symm l j, F.symm l k,
      (F.match_edges q).2.1, (F.match_edges q).1] at he
    exact he.symm
  shift := by
    unfold shiftAmount
    exact mul_div_cancel₀ _ (mul_pos (by norm_num) (F.off q.ij)).ne'

end Frame
end SphericalZones.Four
