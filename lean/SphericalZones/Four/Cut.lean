/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Radius
public import SphericalZones.Four.Arc
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! # Cutting an inball and deleting a wall -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {u : Fin (n + 1) → Vec d} {β : Fin (n + 1) → ℝ}
    {x : Vec d} {r : ℝ} {k : Fin (n + 1)} {e : Signs n}

/-- Insert the cutting side in a sign of the arrangement with wall k removed. -/
def extendSign (k : Fin (n + 1)) (e : Signs n) (b : Bool) : Signs (n + 1) :=
  k.insertNth (α := fun _ => Bool) b e

def childSum (u : Fin (n + 1) → Vec d) (β : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) (e : Signs n) : ℝ :=
  radius u β (extendSign k e true) + radius u β (extendSign k e false)

theorem childSum_nonneg (u : Fin (n + 1) → Vec d) (β : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) (e : Signs n) : 0 ≤ childSum u β k e :=
  add_nonneg (radius_nonneg _ _ _) (radius_nonneg _ _ _)

theorem fits_extend_iff (b : Bool) :
    Fits u β (extendSign k e b) x r ↔
      Fits (u ∘ k.succAbove) (β ∘ k.succAbove) e x r ∧
      angle x (if b then u k else -u k) + β k + r ≤ L := by
  simp only [Fits, Fin.forall_iff_succAbove k, oriented, extendSign,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.comp_apply]
  tauto

/-- Move a fitting ball's center towards the selected pole. A positive lower
bound forces the two centers to be closer than a half turn. -/
theorem child_lower_bound (hu : ‖u k‖ = 1) (hb : 0 ≤ β k) (hr : r ≤ L)
    (hf : Fits (u ∘ k.succAbove) (β ∘ k.succAbove) e x r) (b : Bool) :
    min r (min (L - β k) ((r + L - angle x (if b then u k else -u k) - β k) / 2)) ≤
      radius u β (extendSign k e b) := by
  let y := if b then u k else -u k
  let t := min r (min (L - β k) ((r + L - angle x y - β k) / 2))
  change t ≤ _
  rcases le_or_gt t 0 with ht | ht
  · exact ht.trans (radius_nonneg _ _ _)
  have ht₁ : t ≤ r := min_le_left _ _
  have ht₂ : t ≤ L - β k := (min_le_right _ _).trans (min_le_left _ _)
  have ht₃ : t ≤ (r + L - angle x y - β k) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hy : ‖y‖ = 1 := by unfold y; split <;> simp [hu]
  obtain ⟨z, hz, hzx, hzy, -⟩ := joining_arc hf.1 hy (sub_nonneg.mpr ht₁)
    (sub_nonneg.mpr ht₂) (by linarith) (by unfold L at *; linarith)
  apply le_radius_of_fits (Nat.succ_pos n) (x := z)
  rw [fits_extend_iff]
  refine ⟨⟨hz, fun i => ?_⟩, ?_⟩
  · linarith [hf.2 i, angle_le_angle_add_angle z x (oriented (u ∘ k.succAbove) e i)]
  · change angle z y + β k + t ≤ L
    linarith

/-- The loss to a single cut is at most its half-width. -/
theorem cut (hn : 1 ≤ n) (hu : ‖u k‖ = 1) (hb : ∀ i, 0 ≤ β i) (e : Signs n) :
    radius (u ∘ k.succAbove) (β ∘ k.succAbove) e ≤ β k + childSum u β k e := by
  apply radius_le_of_forall (add_nonneg (hb k) (childSum_nonneg _ _ _ _))
  intro x r _ hf
  let i : Fin n := ⟨0, hn⟩
  have hr : r ≤ L := by
    have hh := hf.2 i
    simp only [Function.comp_apply] at hh
    linarith [hb (k.succAbove i), angle_nonneg x (oriented (u ∘ k.succAbove) e i)]
  have h₁ := child_lower_bound hu (hb k) hr hf true
  have h₂ := child_lower_bound hu (hb k) hr hf false
  simp only [Bool.false_eq_true, ite_false, ite_true, angle_neg_right] at h₁ h₂
  have hp := radius_nonneg u β (extendSign k e true)
  have hm := radius_nonneg u β (extendSign k e false)
  have hk := hb k
  unfold childSum
  rw [min_le_iff, min_le_iff] at h₁ h₂
  unfold L at *
  rcases h₁ with h | h | h <;> rcases h₂ with h' | h' | h' <;> linarith

theorem sum_children (u : Fin (n + 1) → Vec d) (β : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) :
    ∑ e : Signs n, childSum u β k e = ∑ a : Signs (n + 1), radius u β a := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Bool) k) (radius u β),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [childSum, Finset.sum_add_distrib]
  rfl

/-- Outside at most two parent signs, the original children already account
for their parent's entire radius. Charge one half-width for each exception. -/
theorem delete_of_exceptions (hn : 1 ≤ n) (hu : ‖u k‖ = 1) (hb : ∀ i, 0 ≤ β i)
    (bad : Finset (Signs n)) (hbad : bad.card ≤ 2)
    (hgood : ∀ e, e ∉ bad → radius (u ∘ k.succAbove) (β ∘ k.succAbove) e ≤ childSum u β k e) :
    total (u ∘ k.succAbove) (β ∘ k.succAbove) ≤ total u β := by
  classical
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (e : Signs n) _ =>
    show radius (u ∘ k.succAbove) (β ∘ k.succAbove) e ≤
      (if e ∈ bad then β k else 0) + childSum u β k e from by
        split
        · exact cut hn hu hb e
        · rw [zero_add]
          exact hgood e ‹_›)
  rw [Finset.sum_add_distrib, sum_children, ← Finset.sum_filter] at hsum
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul] at hsum
  have hc : (bad.card : ℝ) ≤ 2 := by exact_mod_cast hbad
  unfold total
  rw [Fin.sum_univ_succAbove β k]
  simp only [Function.comp_apply] at *
  linarith [mul_le_mul_of_nonneg_right hc (hb k)]

theorem delete_zero (hn : 1 ≤ n) (hu : ‖u k‖ = 1) (hb : ∀ i, 0 ≤ β i) (hk : β k = 0) :
    total (u ∘ k.succAbove) (β ∘ k.succAbove) ≤ total u β := by
  apply delete_of_exceptions hn hu hb ∅ (by simp)
  intro e _
  simpa [hk] using cut hn hu hb e

end SphericalZones.Four
