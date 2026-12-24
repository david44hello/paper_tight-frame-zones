/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Subball
public import SphericalZones.Four.Orientation
import Mathlib.Tactic.Linarith

/-! # An auxiliary zone for the two-wall observation

Count each antipodal pair by its representative at a fixed wall. Inside
a base inball the remaining two walls are handled by the three-zone bound.
-/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

def positiveSigns (i : Fin n) : Finset (Signs n) :=
  Finset.univ.filter fun e => e i = true

@[simp] theorem mem_positiveSigns {i : Fin n} {e : Signs n} :
    e ∈ positiveSigns i ↔ e i = true := by simp [positiveSigns]

theorem positive_sum (v : Fin n → Vec d) (b : Fin n → ℝ) (i : Fin n) :
    (∑ e, radius v b e) / 2 = ∑ e ∈ positiveSigns i, radius v b e := by
  let N := Finset.univ.filter fun e : Signs n => ¬ e i = true
  have hrev : ∑ e ∈ positiveSigns i, radius v b e = ∑ e ∈ N, radius v b e := by
    apply Finset.sum_bij' (fun e _ => reverseSigns e) (fun e _ => reverseSigns e)
    · intro e he
      simpa [N, reverseSigns] using he
    · intro e he
      simpa [N, reverseSigns] using he
    · exact fun _ _ => reverseSigns_reverseSigns _
    · exact fun _ _ => reverseSigns_reverseSigns _
    · exact fun _ _ => (radius_neg_sign _ _ _).symm
  have hs : ∑ e ∈ positiveSigns i, radius v b e + ∑ e ∈ N, radius v b e =
      ∑ e, radius v b e :=
    Finset.sum_filter_add_sum_filter_not _ (fun e : Signs n => e i = true) _
  linarith

theorem positive_sum_zero (v : Fin (n + 1) → Vec d) (b : Fin (n + 1) → ℝ) :
    (∑ e, radius v b e) / 2 = ∑ s : Signs n, radius v b (extendSign 0 s true) := by
  rw [positive_sum v b 0]
  symm
  apply Finset.sum_bij (fun s _ => extendSign 0 s true)
  · intro s _
    simp [extendSign]
  · intro s _ t _ he
    funext i
    simpa [extendSign] using congrFun he ((0 : Fin (n + 1)).succAbove i)
  · intro e he
    refine ⟨e ∘ (0 : Fin (n + 1)).succAbove, Finset.mem_univ _, ?_⟩
    rw [← mem_positiveSigns.mp he]
    exact Fin.insertNth_self_removeNth _ _
  · exact fun _ _ => rfl

variable {v : Fin 4 → Vec d} {b : Fin 4 → ℝ} {i j k l : Fin 4}
    {x y : Vec d} {r R : ℝ}

/-- The base walls take opposite signs. The last two bits vary freely. -/
def sibling (i k l : Fin 4) (s : Signs 2) : Signs 4 := fun m =>
  if m = i then true else if m = k then s 0 else if m = l then s 1 else false

theorem sibling_injective (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) :
    Function.Injective (sibling i k l) := by
  intro s t he
  funext m
  fin_cases m
  · simpa [sibling, hik.symm] using congrFun he k
  · simpa [sibling, hil.symm, hkl.symm] using congrFun he l

theorem siblings_le (q : Quad i j k l) (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) :
    (∑ m, b m) + radius v b allPlus + (∑ s : Signs 2, radius v b (sibling i k l s)) ≤
    total v b := by
  let S := Finset.univ.image (sibling i k l)
  have hsub : insert allPlus S ⊆ positiveSigns i := by
    intro e he
    rw [mem_positiveSigns]
    rcases Finset.mem_insert.mp he with rfl | h
    · rfl
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp h
      simp [sibling]
  have hnot : allPlus ∉ S := by
    intro h
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
    simpa [allPlus, sibling, q.ij.symm, q.jk, q.jl] using congrFun hs j
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := radius v b) hsub
    (fun e _ _ => radius_nonneg _ _ _)
  rw [Finset.sum_insert hnot] at hle
  unfold S at hle
  rw [Finset.sum_image (sibling_injective q.ik q.il q.kl).injOn] at hle
  rw [total, positive_sum v b i, add_assoc]
  exact add_le_add le_rfl hle

theorem auxiliary_bound (two : TwoPairBound) (hd : 2 ≤ d) (q : Quad i j k l)
    (hu : ∀ m, ‖v m‖ = 1) (hb : ∀ m, 0 ≤ b m) (hx : ‖x‖ = 1)
    (hi : angle x (v i) + b i + R ≤ L) (hj : angle x (-v j) + b j + R ≤ L) :
    R ≤ b k + b l + ∑ s : Signs 2, radius v b (sibling i k l s) := by
  let u : Fin 3 → Vec d := ![x, v k, v l]
  let β : Fin 3 → ℝ := ![L - R, b k, b l]
  have hunit : ∀ m, ‖u m‖ = 1 := by intro m; fin_cases m <;> simp [u, hx, hu]
  have hpos : ∀ m, 0 ≤ β m := by
    intro m
    fin_cases m
    · change 0 ≤ L - R
      linarith [hb i, angle_nonneg x (v i)]
    · exact hb _
    · exact hb _
  have hsum := up_to_three_closed two hd (by decide : 1 ≤ 3) (by decide) hunit hpos
  rw [total, positive_sum_zero, Fin.sum_univ_succ, Fin.sum_univ_two] at hsum
  change L ≤ (L - R + (b k + b l)) + ∑ s : Signs 2, radius u β (extendSign 0 s true) at hsum
  have hle (s : Signs 2) : radius u β (extendSign 0 s true) ≤ radius v b (sibling i k l s) := by
    apply radius_le_of_forall (radius_nonneg _ _ _)
    intro y t _ hf
    have hx' := hf.2 0
    have hk := hf.2 1
    have hl := hf.2 2
    change angle y x + (L - R) + t ≤ L at hx'
    change angle y (if s 0 then v k else -v k) + b k + t ≤ L at hk
    change angle y (if s 1 then v l else -v l) + b l + t ≤ L at hl
    have hsub : angle y x + t ≤ R := by linarith
    apply le_radius_of_fits (by decide) (x := y)
    refine ⟨hf.1, fun m => ?_⟩
    rcases q.exhaust m with he | he | he | he
    · simpa [he, oriented, sibling] using retain _ hi hsub
    · simpa [he, oriented, sibling, q.ij.symm, q.jk, q.jl] using retain _ hj hsub
    · simpa [he, oriented, sibling, q.ik.symm] using hk
    · simpa [he, oriented, sibling, q.il.symm, q.kl.symm] using hl
  linarith [Finset.sum_le_sum (s := Finset.univ) (fun s _ => hle s)]

end SphericalZones.Four
