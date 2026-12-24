/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Split
import Mathlib.Tactic.Linarith

/-! # Deletion preserves the optimal radius in a dominated split -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b p a : Fin 4 → ℝ} {i j k l : Fin 4}
    {x y : Vec d} {r : ℝ}

namespace Frame
variable (F : Frame v b p)

theorem strict_rows (ha : Contact v b (splitSign k l) x r a)
    (hr : 0 < r) (hrL : r < L) (hk : 0 < a k) (hl : a l = 0) :
    F.γ k * (F.γ l * ⟪scaled x r, F.c l⟫) < F.γ l * (F.γ k * ⟪scaled x r, F.c k⟫) := by
  let ξ := fun m => coeff (splitSign k l) a m * cos (b m) / cos r
  have hξ : ∑ m, ξ m • pole v b m = scaled x r := ha.scaled_expansion F.base.toSelected
  have hk' : ξ k < 0 := by
    unfold ξ
    simp only [coeff, splitSign, ne_eq, not_true_eq_false, false_and, decide_false,
      Bool.false_eq_true, ite_false]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) (F.base.cos_pos k))
      (cos_pos_of_width hr hrL)
  have hl' : ξ l = 0 := by simp [ξ, coeff, hl]
  rw [F.reconstruct l hξ, F.reconstruct k hξ, hl', sub_zero]
  linarith only [mul_neg_of_pos_of_neg (F.pos l) hk']

theorem strict_multiplier (q : Quad i j k l) (hr : 0 < r) (hrL : r < L)
    (ha : Contact v b (splitSign k l) x r a)
    (hi : 0 < a i) (hj : 0 < a j) (hk : 0 < a k) (hl : a l = 0) :
    (F.data q hr hrL).E / 2 <
      F.γ k * (tan (b k) - F.shiftAmount i j k l r) -
      F.γ l * (tan (b l) - F.shiftAmount i j k l r) := by
  let X := scaled x r
  have hei : ⟪pole v b i, X⟫ = tan (b i) + tan r := by
    have hh := ha.eq_scaled F.base.toSelected hr hrL hi.ne'
    simp [oriented, splitSign, q.ik, q.il] at hh
    exact hh
  have hej : ⟪pole v b j, X⟫ = tan (b j) + tan r := by
    have hh := ha.eq_scaled F.base.toSelected hr hrL hj.ne'
    simp [oriented, splitSign, q.jk, q.jl] at hh
    exact hh
  have hek : ⟪pole v b k, X⟫ = -(tan (b k) + tan r) := by
    have hh := ha.eq_scaled F.base.toSelected hr hrL hk.ne'
    simp [oriented, splitSign] at hh
    exact neg_eq_iff_eq_neg.mp hh
  have hbal := F.balance q X
  rw [hei, hej, hek, mul_neg, ← sub_eq_add_neg] at hbal
  have hlt := F.strict_rows ha hr hrL hk hl
  change F.γ k * (F.γ l * ⟪X, F.c l⟫) < F.γ l * (F.γ k * ⟪X, F.c k⟫) at hlt
  rw [F.row_l q, F.row_k q, hei, hej, hek, mul_neg, ← sub_eq_add_neg] at hlt
  exact (F.data q hr hrL).multiplier (D := ⟪pole v b l, X⟫) hbal hlt

include F in
/-- If k is narrowest and its partner is no wider than the second
opposite wall, a ball cannot improve on the three retained walls. -/
theorem no_trial (q : Quad i j k l) (hki : b k ≤ b i) (hkl : b k ≤ b l)
    (hlj : b l ≤ b j) (t : Trial v b (splitSign k l) k y (radius v b (splitSign k l))) :
    False := by
  have h := F.base
  have hr := h.split_live q
  have hrL := h.radius_ltL (splitSign k l)
  have hf := feasible_of_pos (by decide) hr
  obtain ⟨x, a, ha⟩ := contact_at_radius (by decide) h.unit h.pos hf
  have hrest := F.restoration q hr hrL ha t
  have h₁ := h.bound_tan hki
  have h₂ := h.bound_tan hkl
  have h₃ := h.bound_tan hlj
  have he := (F.data q hr hrL).E_nonneg hrest h₂ h₁ h₃
  obtain ⟨a', ha', hl⟩ := F.omit_partner q hr hrL ha t he
  have hk := (t.required h.toSelected ha' hr.le).1
  obtain ⟨hi, hj⟩ := h.both_positive q ha' hl
  have hlt := F.strict_multiplier q hr hrL ha' hi hj hk hl
  exact hlt.not_ge ((F.data q hr hrL).narrow hrest h₁ (h₂.trans h₃) h₂)

end Frame
end SphericalZones.Four
