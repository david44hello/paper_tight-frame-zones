/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Scaled
public import SphericalZones.Four.TwoWall
import Mathlib.Tactic.Linarith

/-! # Restoring the deleted constraint -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b p a : Fin 4 → ℝ} {e : Signs 4}
    {i j k l : Fin 4} {x y : Vec d} {r : ℝ}

/-- A strict improvement on all walls except the deleted one. -/
structure Trial (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (e : Signs 4) (k : Fin 4)
    (y : Vec d) (r : ℝ) : Prop where
  unit : ‖y‖ = 1
  strict : ∀ i, i ≠ k → angle y (oriented v e i) + b i + r < L

theorem Trial.required (t : Trial v b e k y r) (h : Selected v b)
    (ha : Contact v b e x r a) (hr : 0 ≤ r) :
    0 < a k ∧ L ≤ angle y (oriented v e k) + b k + r := by
  have forbid (hs : a k ≠ 0 → angle y (oriented v e k) + b k + r < L) : False := by
    apply ha.no_improvement t.unit.le
    intro m hm
    have hl : b m + r ≤ L := by linarith [ha.fit.2 m, angle_nonneg x (oriented v e m)]
    apply (angle_side_iff t.unit (oriented_unit h.unit e m) (add_nonneg (h.pos m).le hr) hl).mpr
    rw [← add_assoc]
    by_cases he : m = k
    · subst m
      exact hs hm
    · exact t.strict m he
  exact ⟨lt_of_le_of_ne (ha.nonneg k) fun he => forbid fun hn => (hn he.symm).elim,
    le_of_not_gt fun hlt => forbid fun _ => hlt⟩

theorem Selected.radius_add_width (h : Selected v b) (e : Signs 4) (i : Fin 4) :
    b i + radius v b e ≤ L := by
  rw [add_comm]
  exact radius_add_le (fun j => (h.ltL j).le) i

namespace Frame
variable (F : Frame v b p)

theorem vertex_boundary (hli : l ≠ i) :
    L ≤ angle (F.c l) (v i) + b i := by
  have ht := (F.contact l).tight F.base.unit (fun m => (F.base.pos m).le) le_rfl
    (F.support l i hli.symm).ne'
  simp [oriented, singleMinus, hli.symm] at ht
  by_contra! hlt
  have h' := (angle_side_iff (F.unit l) (F.base.unit i) (F.base.pos i).le
    (F.base.ltL i).le).mpr hlt
  exact h'.ne ht.symm

theorem vertex_projection (hli : l ≠ i) (hy : ‖y‖ = 1) (hr : 0 < r) (hrL : r < L)
    (hbetter : angle y (v i) + b i + r < L) :
    ⟪scaled y r, F.c l⟫ ≤ 1 := by
  have htri := angle_le_angle_add_angle (F.c l) y (v i)
  rw [angle_comm (F.c l) y] at htri
  have hle : r ≤ angle y (F.c l) := by linarith [F.vertex_boundary hli]
  rw [scaled, real_inner_smul_left, inner_eq_cos_angle_of_norm_eq_one hy (F.unit l),
    ← div_eq_inv_mul, div_le_iff₀ (cos_pos_of_width hr hrL), one_mul]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hr.le (angle_le_pi _ _) hle

theorem restoration (q : Quad i j k l) (hr : 0 < r) (hrL : r < L)
    (ha : Contact v b (splitSign k l) x r a)
    (t : Trial v b (splitSign k l) k y r) :
    F.shiftAmount i j k l r < tan (b k) := by
  have hi : angle y (v i) + b i + r < L := by
    simpa [oriented, splitSign, q.ik, q.il] using t.strict i q.ik
  have hj : angle y (v j) + b j + r < L := by
    simpa [oriented, splitSign, q.jk, q.jl] using t.strict j q.jk
  have hk : L ≤ angle y (-v k) + b k + r := by
    simpa [oriented, splitSign] using (t.required F.base.toSelected ha hr.le).2
  have hl (m) : b m + r ≤ L := by
    linarith [ha.fit.2 m, angle_nonneg x (oriented v (splitSign k l) m)]
  let X := scaled y r
  have hdi : tan (b i) + tan r < ⟪pole v b i, X⟫ :=
    (scaled_lt (F.base.unit i) t.unit (F.base.pos i) hr (hl i)).mp hi
  have hdj : tan (b j) + tan r < ⟪pole v b j, X⟫ :=
    (scaled_lt (F.base.unit j) t.unit (F.base.pos j) hr (hl j)).mp hj
  have hdk : -(tan (b k) + tan r) ≤ ⟪pole v b k, X⟫ := by
    have hh := mt (scaled_lt (show ‖-v k‖ = 1 by simp [F.base.unit]) t.unit
      (F.base.pos k) hr (hl k)).mpr hk.not_gt
    rw [scaled_neg, inner_neg_left] at hh
    exact neg_le.mp (le_of_not_gt hh)
  have hproj : ⟪X, F.c l⟫ ≤ 1 := F.vertex_projection q.il.symm t.unit hr hrL hi
  have hu := mul_le_mul_of_nonneg_left hproj (F.pos l).le
  rw [F.row_l q, mul_one] at hu
  have hdata := (F.data q hr hrL).rowO
  change F.γ l = F.W i l * tan (b i) + F.W i k * tan (b j) + F.W i j * tan (b k) at hdata
  unfold shiftAmount
  rw [div_lt_iff₀ (mul_pos (by norm_num) (F.off q.ij))]
  linarith only [hu, hdata, mul_lt_mul_of_pos_left hdi (F.off q.il),
    mul_lt_mul_of_pos_left hdj (F.off q.ik), mul_le_mul_of_nonneg_left hdk (F.off q.ij).le]

end Frame
end SphericalZones.Four
