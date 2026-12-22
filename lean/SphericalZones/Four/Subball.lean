/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Signs
import Mathlib.Tactic.Linarith

/-! # Cutting a prescribed ball and bounding supported faces -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {x y v : Vec d} {r s b A B : ℝ}

theorem retain (v : Vec d) (h : angle x v + b + r ≤ L) (hsub : angle y x + s ≤ r) :
    angle y v + b + s ≤ L := by
  linarith [angle_le_angle_add_angle y x v]

/-- The cut lemma applied to the cap of pole x and angular radius r.
The two bounds need only hold for positive-radius subballs. -/
theorem cut_bound (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (hr : r ≤ L) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ y : Vec d, ∀ t : ℝ, 0 < t → ‖y‖ = 1 → angle y x + t ≤ r →
        angle y v + b + t ≤ L → t ≤ A)
    (hm : ∀ y : Vec d, ∀ t : ℝ, 0 < t → ‖y‖ = 1 → angle y x + t ≤ r →
        angle y (-v) + b + t ≤ L → t ≤ B) : r ≤ b + (A + B) := by
  let u : Fin 2 → Vec d := ![v, x]
  let β : Fin 2 → ℝ := ![b, L - r]
  let e : Signs 1 := fun _ => true
  have hβ : ∀ i, 0 ≤ β i := by
    intro i
    fin_cases i
    · exact hb
    · exact sub_nonneg.mpr hr
  have hf : Fits (u ∘ (0 : Fin 2).succAbove) (β ∘ (0 : Fin 2).succAbove) e x r := by
    refine ⟨hx, fun i => ?_⟩
    fin_cases i
    change angle x x + (L - r) + r ≤ L
    rw [angle_self (norm_ne_zero_iff.mp (by simp [hx]))]
    linarith
  have hcut := cut (n := 1) (k := 0) (u := u) (by decide) hv hβ e
  apply (le_radius_of_fits (by decide) hf).trans
  apply hcut.trans
  apply add_le_add le_rfl
  unfold childSum
  apply add_le_add
  · apply radius_le_of_forall hA
    intro y t ht hy
    rw [fits_extend_iff] at hy
    have h := hy.1.2 0
    change angle y x + (L - r) + t ≤ L at h
    exact hp y t ht hy.1.1 (by linarith) hy.2
  · apply radius_le_of_forall hB
    intro y t ht hy
    rw [fits_extend_iff] at hy
    have h := hy.1.2 0
    change angle y x + (L - r) + t ≤ L at h
    exact hm y t ht hy.1.1 (by linarith) hy.2

variable {u : Fin 4 → Vec d} {β p a : Fin 4 → ℝ} {e f : Signs 4} {i j k l : Fin 4}

theorem Contact.bound_on_support (h : Contact u β e x r a)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i) (hr : 0 ≤ r) (hy : ‖y‖ = 1)
    (hs : ∀ i, a i ≠ 0 → angle y (oriented u e i) + β i + s ≤ L) : s ≤ r := by
  by_contra! hlt
  apply h.no_improvement hy.le
  intro m hm
  have hl : β m + r ≤ L := by linarith [h.fit.2 m, angle_nonneg x (oriented u e m)]
  apply (angle_side_iff hy (oriented_unit hu e m) (add_nonneg (hb m) hr) hl).mpr
  linarith [hs m hm]

theorem Circuit.triple_bound (h : Circuit u β p) (k : Fin 4) (hy : ‖y‖ = 1)
    (hs : ∀ i, i ≠ k → angle y (u i) + β i + s ≤ L) : s ≤ 0 := by
  obtain ⟨x, a, ha, hk, -⟩ := h.face_contact k
  apply ha.bound_on_support h.unit (fun m => (h.pos m).le) le_rfl hy
  intro i hi
  have hne : i ≠ k := by rintro rfl; exact hi hk
  simpa [oriented, singleMinus, hne] using hs i hne

theorem pair_sum_le_total (u : Fin 4 → Vec d) (β : Fin 4 → ℝ) (hne : e ≠ f)
    (hrev : e ≠ reverseSigns f) :
    (∑ i, β i) + radius u β e + radius u β f ≤ total u β := by
  classical
  have hrev' : reverseSigns e ≠ f := by
    intro h
    exact hrev (by rw [← h, reverseSigns_reverseSigns])
  have hrev'' : reverseSigns e ≠ reverseSigns f := by
    intro h
    exact hne ((Function.LeftInverse.injective reverseSigns_reverseSigns) h)
  have h₁ := reverseSigns_ne (by decide : 1 ≤ 4) e
  have h₂ := reverseSigns_ne (by decide : 1 ≤ 4) f
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := radius u β)
    (Finset.subset_univ {e, reverseSigns e, f, reverseSigns f})
    (fun i _ _ => radius_nonneg _ _ _)
  simp [hne, hrev, hrev', hrev'', Ne.symm h₁, Ne.symm h₂, radius_neg_sign] at hs
  unfold total
  linarith

theorem fits_split (q : Quad i j k l) (hy : ‖y‖ = 1)
    (hi : angle y (u i) + β i + s ≤ L) (hj : angle y (u j) + β j + s ≤ L)
    (hk : angle y (-u k) + β k + s ≤ L) (hl : angle y (-u l) + β l + s ≤ L) :
    Fits u β (splitSign k l) y s := by
  refine ⟨hy, fun m => ?_⟩
  rcases q.exhaust m with rfl | rfl | rfl | rfl
  · simpa [oriented, splitSign, q.ik, q.il] using hi
  · simpa [oriented, splitSign, q.jk, q.jl] using hj
  · simpa [oriented, splitSign] using hk
  · simpa [oriented, splitSign] using hl

end SphericalZones.Four
