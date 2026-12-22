/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Auxiliary
import Mathlib.Tactic.Linarith

/-! # A two-wall radial certificate implies the zone inequality -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b a : Fin 4 → ℝ} {e : Signs 4} {x : Vec d}
    {i j k l : Fin 4} {r : ℝ}

theorem Quad.complete (hkl : k ≠ l) : ∃ i j, Quad i j k l := by
  have hs : ({k, l} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    simp [hkl]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  have ht : ({i, k, l} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    simp [hi.1, hi.2, hkl]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  exact ⟨i, j, Ne.symm hj.1, hi.1, hi.2, hj.2.1, hj.2.2, hkl⟩

theorem two_positive_walls (two : TwoPairBound) (hd : 2 ≤ d) (q : Quad i j k l)
    (hu : ∀ m, ‖v m‖ = 1) (hb : ∀ m, 0 ≤ b m) (hr : 0 ≤ r)
    (ha : Contact v b allPlus x r a) (hk : a k = 0) (hl : a l = 0) :
    L ≤ total v b := by
  have hother : 0 ≤ b k + b l + ∑ s : Signs 2, radius v b (sibling i k l s) :=
    add_nonneg (add_nonneg (hb k) (hb l)) (Finset.sum_nonneg fun _ _ => radius_nonneg _ _ _)
  have hc : L - b i ≤ b j + (r + (b k + b l + ∑ s : Signs 2, radius v b (sibling i k l s))) := by
    apply cut_bound (hu i) (hu j) (sub_le_self _ (hb i)) (hb j) hr hother
    · intro y t _ hy hi hj
      apply ha.bound_on_support hu hb hr hy
      intro m hm
      rcases q.exhaust m with he | he | he | he
      · simp [oriented, allPlus, he]
        linarith
      · simpa [oriented, allPlus, he] using hj
      · exact (hm (he.symm ▸ hk)).elim
      · exact (hm (he.symm ▸ hl)).elim
    · intro y t _ hy hi hj
      exact auxiliary_bound two hd q hu hb hy (by linarith) hj
  have hle := siblings_le q v b
  rw [q.sum] at hle
  linarith [le_radius_of_fits (by decide) ha.fit]

/-- This applies before imposing any pattern on the other cells and
does not assume the arrangement minimizes the total. -/
theorem two_wall_bound (two : TwoPairBound) (hd : 2 ≤ d)
    (hu : ∀ m, ‖v m‖ = 1) (hb : ∀ m, 0 ≤ b m) (hr : 0 ≤ r)
    (ha : Contact v b e x r a) (hkl : k ≠ l) (hk : a k = 0) (hl : a l = 0) :
    L ≤ total v b := by
  obtain ⟨i, j, q⟩ := Quad.complete hkl
  have h : Contact (oriented v e) b allPlus x r a := by
    refine ⟨⟨ha.fit.1, ?_⟩, ha.nonneg, ha.sum, ?_⟩
    · simpa [oriented, allPlus] using ha.fit.2
    · simpa [oriented, allPlus] using ha.radial
  rw [← total_change v b e]
  exact two_positive_walls two hd q (oriented_unit hu e) hb hr h hk hl

theorem Selected.other_coeff_pos (h : Selected v b) (two : TwoPairBound) (hd : 2 ≤ d)
    (hr : 0 ≤ r) (ha : Contact v b e x r a) (hk : a k = 0) (hlk : l ≠ k) : 0 < a l := by
  refine lt_of_le_of_ne (ha.nonneg l) fun hl => h.small.not_ge ?_
  exact two_wall_bound two hd h.unit (fun m => (h.pos m).le) hr ha hlk hl.symm hk

end SphericalZones.Four
