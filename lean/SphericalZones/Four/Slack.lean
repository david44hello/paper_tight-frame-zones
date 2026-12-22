/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Uniqueness
public import SphericalZones.Four.Deletion
import Mathlib.Tactic.Linarith

/-! # The narrowest wall is strictly slack in two splits -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b p a : Fin 4 → ℝ} {e : Signs 4}
    {i j k l : Fin 4} {x y : Vec d} {r : ℝ}

/-- If no strict improvement is possible after deletion, a radial
certificate for the remaining walls extends by a zero coefficient. -/
theorem omitted_contact (hu : ∀ i, ‖v i‖ = 1) (hb : ∀ i, 0 < b i)
    (hr : 0 ≤ r) (hf : Fits v b e x r) (hn : ∀ y, ¬ Trial v b e k y r) :
    ∃ c, Contact v b e x r c ∧ c k = 0 := by
  have best : Best (v ∘ k.succAbove) (b ∘ k.succAbove) (dropSign k e) x r := by
    refine ⟨⟨hf.1, fun m => hf.2 (k.succAbove m)⟩, ?_⟩
    intro y t ht
    by_contra! hlt
    apply hn y
    exact ⟨ht.1, fun m hm => by linarith [parent_fit ht m hm]⟩
  obtain ⟨a, ha⟩ := contact_exists (by decide) (fun m => hu (k.succAbove m))
    (fun m => hb (k.succAbove m)) hr best
  let c : Fin 4 → ℝ := k.insertNth (α := fun _ => ℝ) 0 a
  have hz : c k = 0 := Fin.insertNth_apply_same _ _ _
  have he (m) : c (k.succAbove m) = a m := Fin.insertNth_apply_succAbove _ _ _ _
  refine ⟨c, ⟨hf, ?_, ?_, ?_⟩, hz⟩
  · rw [Fin.forall_iff_succAbove k]
    exact ⟨hz.ge, fun m => by rw [he]; exact ha.nonneg m⟩
  · rw [Fin.sum_univ_succAbove _ k, hz, zero_mul, zero_add]
    simp_rw [he]
    exact ha.sum
  · rw [Fin.sum_univ_succAbove _ k, hz, zero_smul, zero_add]
    simp_rw [he]
    exact ha.radial

theorem Circuit.supported_improves (h : Circuit v b p) (hr : 0 < radius v b e)
    (ha : Contact v b e x (radius v b e) a) (hk : 0 < a k) :
    ∃ y, Trial v b e k y (radius v b e) := by
  by_contra! hn
  obtain ⟨c, hc, hc0⟩ := omitted_contact h.unit h.pos hr.le ha.fit hn
  exact hk.ne' ((congrFun (h.unique_contact hr ha hc) k).trans hc0)

theorem Circuit.slack_of_zero (h : Circuit v b p) (two : TwoPairBound) (hd : 2 ≤ d)
    (hr : 0 < radius v b e) (ha : Contact v b e x (radius v b e) a) (hk : a k = 0) :
    sin (b k + radius v b e) < ⟪oriented v e k, x⟫ := by
  obtain ⟨l, hl, hs, _⟩ := h.three_tight two hd hr ha
  by_cases he : k = l
  · rwa [he]
  · exact ((h.other_coeff_pos two hd hr.le ha hl he).ne' hk).elim

namespace Frame
variable (F : Frame v b p)

/-- Restoration is strict for every supported negative wall. The split
orientation can be reversed to put any specified wall on this side. -/
theorem supported_restoration (q : Quad i j k l)
    (ha : Contact v b (splitSign k l) x (radius v b (splitSign k l)) a) (hk : 0 < a k) :
    F.shiftAmount i j k l (radius v b (splitSign k l)) < tan (b k) := by
  have hr := F.base.split_live q
  obtain ⟨y, ht⟩ := F.base.supported_improves hr ha hk
  exact F.restoration q hr (F.base.radius_ltL _) ha ht

include F in
/-- A least-width wall with a slack partner cannot itself carry positive
weight. No comparison between the two opposite widths is required. -/
theorem narrow_not_lone (q : Quad i j k l) (hki : b k ≤ b i) (hkj : b k ≤ b j)
    (hkl : b k ≤ b l)
    (ha : Contact v b (splitSign k l) x (radius v b (splitSign k l)) a)
    (hl : a l = 0) : a k = 0 := by
  by_contra hk
  have hkp := (ha.nonneg k).lt_of_ne (Ne.symm hk)
  have hrest := F.supported_restoration q ha hkp
  obtain ⟨hi, hj⟩ := F.base.both_positive q ha hl
  have hr := F.base.split_live q
  have hrL := F.base.radius_ltL (splitSign k l)
  have hm := F.strict_multiplier q hr hrL ha hi hj hkp hl
  exact hm.not_ge ((F.data q hr hrL).narrow hrest
    (F.base.bound_tan hki) (F.base.bound_tan hkj) (F.base.bound_tan hkl))

include F in
theorem dominated_slack (two : TwoPairBound) (hd : 2 ≤ d) (q : Quad i j k l)
    (hki : b k ≤ b i) (hkl : b k ≤ b l) (hlj : b l ≤ b j)
    (hx : Fits v b (splitSign k l) x (radius v b (splitSign k l))) :
    sin (b k + radius v b (splitSign k l)) < ⟪oriented v (splitSign k l) k, x⟫ := by
  have hr := F.base.split_live q
  obtain ⟨a, ha, hk⟩ := omitted_contact F.base.unit F.base.pos hr.le hx
    (fun _ => F.no_trial q hki hkl hlj)
  exact F.base.slack_of_zero two hd hr ha hk

include F in
/-- With i, j, k, l in increasing width order, i has strict slack in
the two splits in which its partner is j or k. -/
theorem narrow_slack_twice (two : TwoPairBound) (hd : 2 ≤ d) (q : Quad i j k l)
    (hij : b i ≤ b j) (hjk : b j ≤ b k) (hkl : b k ≤ b l)
    (hx : Fits v b (splitSign i j) x (radius v b (splitSign i j)))
    (hy : Fits v b (splitSign i k) y (radius v b (splitSign i k))) :
    sin (b i + radius v b (splitSign i j)) < ⟪oriented v (splitSign i j) i, x⟫ ∧
    sin (b i + radius v b (splitSign i k)) < ⟪oriented v (splitSign i k) i, y⟫ :=
  ⟨F.dominated_slack two hd q.exchange (hij.trans hjk) hij (hjk.trans hkl) hx,
    F.dominated_slack two hd q.swapMiddle.exchange hij (hij.trans hjk) hkl hy⟩

end Frame
end SphericalZones.Four
