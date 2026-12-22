/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
import Mathlib.Tactic.Linarith

/-! # Signed inradii and antipodal symmetry -/
@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e : Signs n}
    {x : Vec d} {r s : ℝ}

def reverseSigns (e : Signs n) : Signs n := fun i => !(e i)

@[simp] theorem reverseSigns_reverseSigns (e : Signs n) :
    reverseSigns (reverseSigns e) = e := by
  funext i
  simp [reverseSigns]

theorem reverseSigns_ne (hn : 1 ≤ n) (e : Signs n) : reverseSigns e ≠ e := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp [reverseSigns] at h0

@[simp] theorem oriented_reverse (u : Fin n → Vec d) (e : Signs n) (i : Fin n) :
    oriented u (reverseSigns e) i = -oriented u e i := by
  unfold oriented reverseSigns
  cases e i <;> simp

theorem oriented_unit (hu : ∀ i, ‖u i‖ = 1) (e : Signs n) (i : Fin n) :
    ‖oriented u e i‖ = 1 := by
  unfold oriented
  split <;> simp [hu]

theorem Fits.mono (h : Fits u β e x r) (hs : s ≤ r) : Fits u β e x s :=
  ⟨h.1, fun i => (add_le_add_right hs _).trans (h.2 i)⟩

theorem Fits.reverse (h : Fits u β e x r) : Fits u β (reverseSigns e) (-x) r := by
  refine ⟨by simpa using h.1, fun i => ?_⟩
  rw [oriented_reverse, angle_neg_neg]
  exact h.2 i

theorem radius_neg_sign (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    radius u β (reverseSigns e) = radius u β e := by
  unfold radius
  congr 1
  ext r
  change (_ ∨ _ ∧ ∃ _, _) ↔ (_ ∨ _ ∧ ∃ _, _)
  constructor
  · rintro (hz | ⟨hr, x, hx⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨hr, -x, by simpa using hx.reverse⟩
  · rintro (hz | ⟨hr, x, hx⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨hr, -x, hx.reverse⟩

theorem radius_nonneg (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    0 ≤ radius u β e := by
  apply Real.sSup_nonneg
  rintro r (hr | hr)
  · exact hr.ge
  · exact hr.1.le

theorem radius_le_of_forall (hs : 0 ≤ s)
    (bound : ∀ x r, 0 < r → Fits u β e x r → r ≤ s) :
    radius u β e ≤ s := by
  apply csSup_le
  · exact ⟨0, Or.inl rfl⟩
  · rintro t (rfl | ⟨ht, x, hx⟩)
    · exact hs
    · exact bound x t ht hx

theorem le_radius_of_fits (hn : 1 ≤ n) (h : Fits u β e x r) :
    r ≤ radius u β e := by
  by_cases hr : 0 < r
  · unfold radius
    refine le_csSup ?_ ?_
    swap
    · exact Or.inr ⟨hr, x, h⟩
    let i : Fin n := ⟨0, hn⟩
    refine ⟨max 0 (L - β i), ?_⟩
    rintro t (rfl | ⟨_, y, hy⟩)
    · exact le_max_left _ _
    · apply le_max_of_le_right
      linarith [hy.2 i, angle_nonneg y (oriented u e i)]
  · exact (le_of_not_gt hr).trans (radius_nonneg _ _ _)

theorem radius_pos_iff (hn : 1 ≤ n) :
    0 < radius u β e ↔ ∃ x r, 0 < r ∧ Fits u β e x r := by
  constructor
  · intro hr
    by_contra h
    apply hr.not_ge
    exact radius_le_of_forall le_rfl fun x r hpos hfit => (h ⟨x, r, hpos, hfit⟩).elim
  · rintro ⟨x, r, hr, hfit⟩
    exact hr.trans_le (le_radius_of_fits hn hfit)

theorem radius_add_le (hb : ∀ i, β i ≤ L) (i : Fin n) :
    radius u β e + β i ≤ L := by
  apply le_sub_iff_add_le.mp
  apply radius_le_of_forall (sub_nonneg.mpr (hb i))
  intro y t _ h
  linarith [h.2 i, angle_nonneg y (oriented u e i)]

theorem width_sum_le_total (u : Fin n → Vec d) (β : Fin n → ℝ) :
    (∑ i, β i) ≤ total u β :=
  le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg
    (fun e _ => radius_nonneg u β e)) (by norm_num))

end SphericalZones
