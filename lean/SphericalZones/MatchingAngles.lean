/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The three matching angles and the inverse face Gram matrix -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

namespace MatchingAngles
open Matrix

variable {a b c t A B C : ℝ}

theorem sine_relation (h : A+B+C = L) :
    sin A^2 + sin B^2 + sin C^2 + 2*(sin A*sin B*sin C) = 1 := by
  have he : sin C = cos A*cos B - sin A*sin B := by
    rw [show C = π/2 - (A+B) by unfold L at h; linarith,Real.sin_pi_div_two_sub,Real.cos_add]
  rw [he]
  linear_combination cos B ^ 2 * (Real.sin_sq_add_cos_sq A) +
    (1 - sin A ^ 2) * (Real.sin_sq_add_cos_sq B)

def ell (a t : ℝ) := t / (a^2+t)
def weight (a t : ℝ) := 1 - ell a t

theorem product_id (ha : 0 < a) (ht : 0 < t) : ell a t * (a^2+t) = t :=
  div_mul_cancel₀ _ (by positivity)

theorem ell_sum (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : a*b*c = t)
    (h : a^2+b^2+c^2+2*t = 1) : ell a t + ell b t + ell c t = 1 := by
  have hp : 0 < t := ht ▸ mul_pos (mul_pos ha hb) hc
  apply mul_right_cancel₀ (by positivity : (a^2+t)*(b^2+t)*(c^2+t) ≠ 0)
  linear_combination (b^2+t)*(c^2+t)*(product_id ha hp) +
    (a^2+t)*(c^2+t)*(product_id hb hp) + (a^2+t)*(b^2+t)*(product_id hc hp) +
    t^2*h - (a*b*c+t)*ht

theorem weight_range (ha : 0 < a) (ht : 0 < t) : 0 < weight a t ∧ weight a t < 1 := by
  unfold weight ell
  constructor
  · apply sub_pos.mpr
    exact (div_lt_one (by positivity : 0 < a^2+t)).mpr (by nlinarith)
  · exact sub_lt_self _ (by positivity)

theorem weight_ratio (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ell a (a*b*c) / weight a (a*b*c) = b*c/a := by
  have ht := mul_pos (mul_pos ha hb) hc
  have hw := (weight_range ha ht).1
  rw [div_eq_div_iff hw.ne' ha.ne']
  unfold weight ell
  field_simp
  ring

theorem diagonal (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (h : a^2 + b^2 + c^2 + 2*t = 1) (hs : ell a t + ell b t + ell c t = 1) :
    weight a t * (2*a^2-1) + weight b t * (2*b^2-1) + weight c t * (2*c^2-1) = -8*t := by
  unfold weight
  linear_combination 2*h + (1+2*t)*hs -
    2*(product_id ha ht) - 2*(product_id hb ht) - 2*(product_id hc ht)

theorem off_diagonal (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (h : a^2 + b^2 + c^2 + 2*t = 1) (hs : ell a t + ell b t + ell c t = 1) :
    weight a t + weight b t * (2*c^2-1) + weight c t * (2*b^2-1) = 0 := by
  unfold weight
  linear_combination 2*ell a t*h + (1-2*(b^2+c^2+t))*hs -
    2*(product_id ha ht) + 2*(product_id hb ht) + 2*(product_id hc ht)

def pattern (d a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![d,a,b,c; a,d,c,b; b,c,d,a; c,b,a,d]

theorem pattern_multiply {p q r k : ℝ}
    (hd : p*a+q*b+r*c = k) (h₁ : p+q*c+r*b = 0)
    (h₂ : q+p*c+r*a = 0) (h₃ : r+p*b+q*a = 0) :
    pattern 0 p q r * pattern 1 a b c = k • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,pattern,Fin.sum_univ_succ,Matrix.one_apply] <;> linarith

theorem inverse (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : a*b*c = t)
    (h : a^2+b^2+c^2+2*t = 1) :
    pattern 0 (weight a t) (weight b t) (weight c t) =
      (-8*t) • (pattern 1 (2*a^2-1) (2*b^2-1) (2*c^2-1))⁻¹ := by
  have hp : 0 < t := ht ▸ mul_pos (mul_pos ha hb) hc
  have hs := ell_sum ha hb hc ht h
  have hmul := pattern_multiply (diagonal ha hb hc hp h hs)
    (off_diagonal ha hb hc hp h hs)
    (off_diagonal hb ha hc hp (by linarith) (by linarith))
    (off_diagonal hc ha hb hp (by linarith) (by linarith))
  have hne : -8*t ≠ 0 := mul_ne_zero (by norm_num) hp.ne'
  have hi := Matrix.inv_eq_left_inv (A := pattern 1 (2*a^2-1) (2*b^2-1) (2*c^2-1))
    (B := (-8*t)⁻¹ • pattern 0 (weight a t) (weight b t) (weight c t))
    (by rw [Matrix.smul_mul,hmul,inv_smul_smul₀ hne])
  rw [hi,smul_inv_smul₀ hne]

end MatchingAngles
end SphericalZones
