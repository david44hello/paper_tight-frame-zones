/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Subball
import Mathlib.Tactic.Linarith

/-! # Excluding a two-wall certificate after the sign census

For the other base orientation, cut first by one of the two remaining
walls. The all-positive triple has zero inradius, so only one child needs
the second cut.
-/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b p a : Fin 4 → ℝ} {x : Vec d}
    {i j k l : Fin 4} {r : ℝ}

theorem Circuit.other_pair_bound (h : Circuit v b p) (q : Quad i j k l) (hx : ‖x‖ = 1)
    (hj : angle x (v j) + b j + r ≤ L) (hk : angle x (v k) + b k + r ≤ L) :
    r ≤ b i + (0 + (b l + (0 + radius v b (splitSign i l)))) := by
  have hr : r ≤ L := by linarith [h.pos j, angle_nonneg x (v j)]
  apply cut_bound hx (h.unit i) hr (h.pos i).le le_rfl
    (add_nonneg (h.pos l).le (add_nonneg le_rfl (radius_nonneg _ _ _)))
  · intro y t _ hy hsub hi
    apply h.triple_bound l hy
    intro m hm
    rcases q.exhaust m with he | he | he | he
    · rwa [he]
    · rw [he]
      exact retain _ hj hsub
    · rw [he]
      exact retain _ hk hsub
    · exact (hm he).elim
  · intro y t _ hy hsub hi
    have hyt := retain _ hj hsub
    have hyk := retain _ hk hsub
    have ht : t ≤ L := by linarith [h.pos j, angle_nonneg y (v j)]
    apply cut_bound hy (h.unit l) ht (h.pos l).le le_rfl (radius_nonneg _ _ _)
    · intro z s _ hz hsub' hl
      have hf : Fits v b (singleMinus i) z s := by
        refine ⟨hz, fun m => ?_⟩
        rcases q.exhaust m with he | he | he | he
        · simpa [he, oriented, singleMinus] using retain _ hi hsub'
        · simpa [he, oriented, singleMinus, q.ij.symm] using retain _ hyt hsub'
        · simpa [he, oriented, singleMinus, q.ik.symm] using retain _ hyk hsub'
        · simpa [he, oriented, singleMinus, q.il.symm] using hl
      exact (le_radius_of_fits (by decide) hf).trans_eq (h.all_ghosts i).2
    · intro z s _ hz hsub' hl
      exact le_radius_of_fits (by decide) (fits_split q.swapLeft.swapMiddle hz
        (retain _ hyt hsub') (retain _ hyk hsub') (retain _ hi hsub') hl)

theorem Circuit.no_cross_pair (h : Circuit v b p) (q : Quad i j k l)
    (ha : Contact v b (splitSign k l) x (radius v b (splitSign k l)) a)
    (hi : a i = 0) (hl : a l = 0) : False := by
  have hjL : L - b j ≤ L := sub_le_self _ (h.pos j).le
  have hcut : L - b j ≤ b k +
      ((b i + (0 + (b l + (0 + radius v b (splitSign i l))))) +
      radius v b (splitSign k l)) := by
    have hnon := radius_nonneg v b (splitSign i l)
    apply cut_bound (h.unit j) (h.unit k) hjL (h.pos k).le
      (by linarith [h.pos i, h.pos l]) (radius_nonneg _ _ _)
    · intro y t _ hy hj hk
      exact h.other_pair_bound q hy (by linarith) hk
    · intro y t _ hy hj hk
      apply ha.bound_on_support h.unit (fun m => (h.pos m).le) (radius_nonneg _ _ _) hy
      intro m hm
      rcases q.exhaust m with he | he | he | he
      · exact (hm (he.symm ▸ hi)).elim
      · rw [he]
        simp [oriented, splitSign, q.jk, q.jl]
        linarith
      · simpa [he, oriented, splitSign] using hk
      · exact (hm (he.symm ▸ hl)).elim
  have hne : splitSign k l ≠ splitSign i l := by
    intro he
    simpa [splitSign, q.ik, q.il] using congrFun he i
  have hrev : splitSign k l ≠ reverseSigns (splitSign i l) := by
    intro he
    simpa [splitSign, reverseSigns] using congrFun he l
  have hsum := pair_sum_le_total v b hne hrev
  rw [q.sum] at hsum
  linarith [h.small]

theorem Circuit.both_positive (h : Circuit v b p) (q : Quad i j k l)
    (ha : Contact v b (splitSign k l) x (radius v b (splitSign k l)) a)
    (hl : a l = 0) : 0 < a i ∧ 0 < a j := by
  exact ⟨lt_of_le_of_ne (ha.nonneg i) fun he => h.no_cross_pair q ha he.symm hl,
    lt_of_le_of_ne (ha.nonneg j) fun he => h.no_cross_pair q.swapLeft ha he.symm hl⟩

end SphericalZones.Four
