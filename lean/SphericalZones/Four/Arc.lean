/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Definitions
import Mathlib.Tactic.Linarith

/-! # Subdividing a short great-circle arc -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

open NormedSpace
open scoped NNReal

/-- A weighted chord never crosses the origin when its unit endpoints are not antipodes. -/
theorem chord_ne_zero {x y : Vec d} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hπ : angle x y < π) (t : ℝ) :
    (1 - t) • x + t • y ≠ 0 := by
  have hcos := Real.strictAntiOn_cos
    (show angle x y ∈ Icc 0 π from ⟨angle_nonneg _ _, hπ.le⟩)
    (show π ∈ Icc (0 : ℝ) π from ⟨Real.pi_pos.le, le_rfl⟩) hπ
  rw [Real.cos_pi, ← inner_eq_cos_angle_of_norm_eq_one hx hy] at hcos
  intro heq
  have h := congrArg (fun z => ⟪z, x + y⟫) heq
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_zero_left,
    real_inner_self_eq_norm_sq, hx, hy, real_inner_comm x y] at h
  linarith

/-- The two angular allowances overlap on the shorter arc. The witness lies in
the prescribed plane, even when the ambient sphere has higher dimension. -/
theorem joining_arc {x y : Vec d} {A B : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : angle x y ≤ A + B) (hπ : angle x y < π) :
    ∃ z : Vec d, ‖z‖ = 1 ∧ angle z x ≤ A ∧ angle z y ≤ B ∧
      z ∈ Submodule.span ℝ {x, y} := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by simp [hy])
  by_cases ha : angle x y ≤ A
  · exact ⟨y, hy, by rwa [angle_comm], by rwa [angle_self hy0],
      Submodule.subset_span (by simp)⟩
  let c : ℝ → Vec d := fun t => (1 - t) • x + t • y
  have hc (t : ℝ) : c t ≠ 0 := chord_ne_zero hx hy hπ t
  have cont : Continuous (fun t => angle x (c t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (continuousAt_angle (x := (x, c t)) hx0 (hc t)).comp
      (f := fun s => (x, c s)) (by unfold c; fun_prop)
  obtain ⟨t, ht, htA⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    cont.continuousOn (show A ∈ Icc (angle x (c 0)) (angle x (c 1)) by
      simpa [c, angle_self hx0] using And.intro hA (le_of_not_ge ha))
  change angle x (c t) = A at htA
  have hsplit : angle x y = angle x (c t) + angle (c t) y := by
    apply (angle_eq_angle_add_angle_iff (hc t)).2
    right
    rw [Submodule.mem_span_pair]
    exact ⟨⟨1 - t, sub_nonneg.mpr ht.2⟩, ⟨t, ht.1⟩, rfl⟩
  refine ⟨normalize (c t), norm_normalize_eq_one_iff.mpr (hc t), ?_, ?_, ?_⟩
  · rw [angle_normalize_left, angle_comm, htA]
  · rw [angle_normalize_left]
    linarith
  · apply Submodule.smul_mem
    rw [Submodule.mem_span_pair]
    exact ⟨1 - t, t, rfl⟩

end SphericalZones.Four
