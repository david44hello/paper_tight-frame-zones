/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Faces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Opposite edges have equal weights

All four diagonal cofactors of the symmetric zero-diagonal weight matrix
coincide because its negative inverse has diagonal one. We expand one
column at a time so that the calculation is independent of index order.
-/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

theorem cofactor_identity {a b c d e f x y z : ℝ}
    (h₀ : a*x + b*y + c*z = -1)
    (h₁ : a + d*y + e*z = 0)
    (h₂ : b + d*x + f*z = 0)
    (h₃ : c + e*x + f*y = 0) :
    2*d*e*f + (a*f)^2 + (b*e)^2 + (c*d)^2 =
      2*(a*f*b*e + a*f*c*d + b*e*c*d) := by
  have hx : 2*d*e*x = a*f - b*e - c*d := by
    linear_combination e*h₂ + d*h₃ - f*h₁
  have hy : 2*d*f*y = b*e - a*f - c*d := by
    linear_combination f*h₁ + d*h₃ - e*h₂
  have hz : 2*e*f*z = c*d - a*f - b*e := by
    linear_combination f*h₁ + e*h₂ - d*h₃
  linear_combination 2*d*e*f*h₀ - a*f*hx - b*e*hy - c*d*hz

namespace Frame
variable {v : Fin 4 → Vec d} {b p : Fin 4 → ℝ} (F : Frame v b p) {i j k l : Fin 4}

theorem cofactor (q : Quad i j k l) :
    2 * F.W j k * F.W j l * F.W k l +
      (F.W i j * F.W k l)^2 + (F.W i k * F.W j l)^2 + (F.W i l * F.W j k)^2 =
    2 * (F.W i j * F.W k l * F.W i k * F.W j l +
      F.W i j * F.W k l * F.W i l * F.W j k + F.W i k * F.W j l * F.W i l * F.W j k) := by
  have h₀ := F.inverse i i
  have h₁ := F.inverse j i
  have h₂ := F.inverse k i
  have h₃ := F.inverse l i
  rw [q.sum] at h₀ h₁ h₂ h₃
  simp only [F.diag, zero_mul, zero_add, add_zero, mul_one, F.base.faceGram_self,
    F.symm j i, F.symm k i, F.symm l i, F.symm k j, F.symm l j, F.symm l k,
    ite_eq_right q.ij.symm, ite_eq_right q.ik.symm, ite_eq_right q.il.symm] at h₀ h₁ h₂ h₃
  exact cofactor_identity h₀ h₁ h₂ h₃

theorem minor_eq (q : Quad i j k l) : F.W j k * F.W j l = F.W i k * F.W i l := by
  have h₁ := F.cofactor q
  have h₂ := F.cofactor q.swapLeft
  rw [F.symm j i] at h₂
  apply mul_right_cancel₀ (F.off q.kl).ne'
  linarith only [h₁, h₂]

theorem opposite (q : Quad i j k l) : F.W i j = F.W k l := by
  have h₁ := F.minor_eq q
  have h₂ := F.minor_eq q.swapMiddle
  have h₃ := F.minor_eq q.swapRight.swapMiddle
  rw [F.symm k j] at h₂
  rw [F.symm l j, F.symm l k] at h₃
  apply (sq_eq_sq₀ (F.off q.ij).le (F.off q.kl).le).mp
  apply mul_right_cancel₀ (mul_pos (F.off q.ik) (F.off q.il)).ne'
  calc
    _ = (F.W i j * F.W i l) * (F.W i j * F.W i k) := by ring
    _ = (F.W j k * F.W k l) * (F.W j l * F.W k l) := by rw [h₂, h₃]
    _ = _ := by rw [← h₁]; ring

/-- The three off-index poles have unit projections in the tangent plane
at the ghost vertex. -/
theorem tangent_norm (hij : i ≠ j) :
    ‖pole v b j - tan (b j) • F.c i‖ = 1 := by
  have h := F.base.faceGram_self j
  rw [faceGram, real_inner_self_eq_norm_sq] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sub_sq_real, real_inner_smul_right, F.face_eq hij, norm_smul, F.unit,
    Real.norm_eq_abs, abs_of_pos (F.base.tan_pos j)]
  linarith

theorem tangent_balance (i : Fin 4) :
    ∑ j, F.W i j • (pole v b j - tan (b j) • F.c i) = 0 := by
  simp_rw [smul_sub, ← mul_smul, Finset.sum_sub_distrib, F.row_pole,
    ← Finset.sum_smul, F.row_width, sub_self]

theorem triangle (q : Quad i j k l) : F.W i j ≤ F.W i k + F.W i l := by
  have h := F.tangent_balance i
  rw [q.sum, F.diag, zero_smul, zero_add, add_assoc, ← eq_neg_iff_add_eq_zero] at h
  have hnorm := (congrArg (fun y : Vec d => ‖y‖) h).trans_le ((norm_neg _).trans_le (norm_add_le _ _))
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (F.off q.ij),
    abs_of_pos (F.off q.ik), abs_of_pos (F.off q.il), F.tangent_norm q.ij,
    F.tangent_norm q.ik, F.tangent_norm q.il, mul_one] using hnorm

end Frame
end SphericalZones.Four
