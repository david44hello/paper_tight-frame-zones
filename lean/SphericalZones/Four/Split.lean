/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Restore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The case of four simultaneous equalities -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b p a : Fin 4 → ℝ} {e : Signs 4}
    {i j k l : Fin 4} {x y : Vec d} {r : ℝ}

theorem Contact.eq_scaled (h : Selected v b) (ha : Contact v b e x r a)
    (hr : 0 < r) (hrL : r < L) {m : Fin 4} (hm : a m ≠ 0) :
    ⟪scaled (oriented v e m) (b m), scaled x r⟫ = tan (b m) + tan r :=
  (scaled_eq (h.cos_pos m) (cos_pos_of_width hr hrL) _ _).mp
    (ha.tight h.unit (fun i => (h.pos i).le) hr.le hm)

theorem Contact.le_scaled (h : Selected v b) (ha : Contact v b e x r a)
    (hr : 0 < r) (m : Fin 4) :
    tan (b m) + tan r ≤ ⟪scaled (oriented v e m) (b m), scaled x r⟫ := by
  have hl : b m + r ≤ L := by linarith [ha.fit.2 m, angle_nonneg x (oriented v e m)]
  exact (scaled_le (oriented_unit h.unit e m) ha.fit.1 (h.pos m) hr hl).mp (ha.fit.2 m)

theorem Contact.scaled_expansion (h : Selected v b) (ha : Contact v b e x r a) :
    ∑ m, (coeff e a m * cos (b m) / cos r) • pole v b m = scaled x r := by
  rw [scaled, ← ha.signed_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [pole, ← mul_smul, ← mul_smul]
  congr 1
  rw [div_eq_mul_inv]
  have hc := (h.cos_pos m).ne'
  calc
    _ = (cos (b m) * (cos (b m))⁻¹) * ((cos r)⁻¹ * coeff e a m) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hc, one_mul]

namespace Frame
variable (F : Frame v b p)

theorem full_contact (q : Quad i j k l) (hr : 0 < r) (hrL : r < L)
    (ha : Contact v b (splitSign k l) x r a) (hk : a k ≠ 0) (hl : a l ≠ 0)
    (he : 0 ≤ (F.data q hr hrL).E) :
    ∀ m, ⟪oriented v (splitSign k l) m, x⟫ = sin (b m + r) := by
  let X := scaled x r
  have hdi : tan (b i) + tan r ≤ ⟪pole v b i, X⟫ := by
    simpa [oriented, splitSign, q.ik, q.il, X, pole, scaled] using ha.le_scaled F.base.toSelected hr i
  have hdj : tan (b j) + tan r ≤ ⟪pole v b j, X⟫ := by
    simpa [oriented, splitSign, q.jk, q.jl, X, pole, scaled] using ha.le_scaled F.base.toSelected hr j
  have hdk : -⟪pole v b k, X⟫ = tan (b k) + tan r := by
    have ht := ha.eq_scaled F.base.toSelected hr hrL hk
    simp [oriented, splitSign, scaled_neg] at ht
    exact ht
  have hdl : -⟪pole v b l, X⟫ = tan (b l) + tan r := by
    have ht := ha.eq_scaled F.base.toSelected hr hrL hl
    simp [oriented, splitSign, scaled_neg] at ht
    exact ht
  have hbal := F.balance q X
  change 0 ≤ F.γ i * (tan (b i) + tan r) + F.γ j * (tan (b j) + tan r) -
    F.γ k * (tan (b k) + tan r) - F.γ l * (tan (b l) + tan r) at he
  rw [← hdk, ← hdl] at he
  have hei : ⟪pole v b i, X⟫ = tan (b i) + tan r := by
    apply le_antisymm _ hdi
    apply le_of_mul_le_mul_left _ (F.pos i)
    linarith only [hbal, he, mul_le_mul_of_nonneg_left hdj (F.pos j).le]
  have hej : ⟪pole v b j, X⟫ = tan (b j) + tan r := by
    apply le_antisymm _ hdj
    apply le_of_mul_le_mul_left _ (F.pos j)
    linarith only [hbal, he, mul_le_mul_of_nonneg_left hdi (F.pos i).le]
  intro m
  apply (scaled_eq (F.base.cos_pos m) (cos_pos_of_width hr hrL) _ _).mpr
  rcases q.exhaust m with hm | hm | hm | hm
  · rw [hm, show oriented v (splitSign k l) i = v i by simp [oriented, splitSign, q.ik, q.il]]
    exact hei
  · rw [hm, show oriented v (splitSign k l) j = v j by simp [oriented, splitSign, q.jk, q.jl]]
    exact hej
  · rw [hm]
    exact ha.eq_scaled F.base.toSelected hr hrL hk
  · rw [hm]
    exact ha.eq_scaled F.base.toSelected hr hrL hl

/-- If a trial ball improves the three retained walls, a zero weight on the
deleted wall would already contradict the trial. Hence the other negative
wall may be omitted even in the all-tight case. -/
theorem omit_partner (q : Quad i j k l) (hr : 0 < r) (hrL : r < L)
    (ha : Contact v b (splitSign k l) x r a)
    (t : Trial v b (splitSign k l) k y r)
    (he : 0 ≤ (F.data q hr hrL).E) :
    ∃ a', Contact v b (splitSign k l) x r a' ∧ a' l = 0 := by
  by_cases hl : a l = 0
  · exact ⟨a, ha, hl⟩
  have hk := (t.required F.base.toSelected ha hr.le).1.ne'
  have ht := F.full_contact q hr hrL ha hk hl he
  obtain ⟨a', ha', m, hm, hm'⟩ := F.base.shift ha ht ⟨k, by simp [splitSign]⟩
  have hmk : m ≠ k := by
    rintro rfl
    exact (t.required F.base.toSelected ha' hr.le).1.ne' hm'
  have hml : m = l := by
    by_contra hh
    simp [splitSign, hmk, hh] at hm
  exact ⟨a', ha', hml ▸ hm'⟩

end Frame
end SphericalZones.Four
