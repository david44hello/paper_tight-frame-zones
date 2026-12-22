/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Plane
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # Parametrizing a great circle and interpolating supporting inequalities -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

structure Frame (d : ℕ) where
  a : Vec d
  b : Vec d
  ha : ‖a‖ = 1
  hb : ‖b‖ = 1
  orth : ⟪a,b⟫ = 0

namespace Frame
variable (F : Frame d) {s t r k : ℝ}

def plane := Submodule.span ℝ ({F.a,F.b} : Set (Vec d))
def pt (t : ℝ) := cos t • F.a + sin t • F.b

theorem pt_mem (t : ℝ) : F.pt t ∈ F.plane :=
  Submodule.mem_span_pair.mpr ⟨cos t,sin t,rfl⟩

theorem continuous_pt : Continuous F.pt := by unfold pt; fun_prop

@[simp] theorem pt_zero : F.pt 0 = F.a := by simp [pt]
@[simp] theorem pt_add_pi (s : ℝ) : F.pt (s + π) = -F.pt s := by
  simp [pt,add_comm]

theorem dot (s t : ℝ) : ⟪F.pt s,F.pt t⟫ = cos (t-s) := by
  simp only [pt, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, F.ha, F.hb,
    real_inner_comm F.a F.b, F.orth, cos_sub]
  ring

@[simp] theorem unit (s : ℝ) : ‖F.pt s‖ = 1 := by
  have h := F.dot s s
  rw [real_inner_self_eq_norm_sq,sub_self,cos_zero] at h
  nlinarith [norm_nonneg (F.pt s)]

theorem angle_pt (hst : s ≤ t) (h : t - s ≤ π) : angle (F.pt s) (F.pt t) = t - s := by
  apply Real.strictAntiOn_cos.injOn ⟨angle_nonneg _ _,angle_le_pi _ _⟩ ⟨sub_nonneg.mpr hst,h⟩
  rw [← inner_eq_cos_angle_of_norm_eq_one (F.unit s) (F.unit t),F.dot]

theorem perp (s : ℝ) : ⟪F.pt s,F.pt (s+L)⟫ = 0 := by
  rw [F.dot,add_sub_cancel_left,L,cos_pi_div_two]

theorem resolve (hx : x ∈ F.plane) (s : ℝ) :
    x = ⟪F.pt s,x⟫ • F.pt s + ⟪F.pt (s+L),x⟫ • F.pt (s+L) := by
  obtain ⟨c,d,rfl⟩ := Submodule.mem_span_pair.mp hx
  simp only [pt, L, cos_add_pi_div_two, sin_add_pi_div_two, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, F.ha, F.hb,
    real_inner_comm F.a F.b, F.orth]
  have h := Real.sin_sq_add_cos_sq s
  conv_lhs => rw [← one_smul ℝ (c • F.a + d • F.b), ← h]
  module

theorem rotate (s t : ℝ) : F.pt (s+t) = cos t • F.pt s + sin t • F.pt (s+L) := by
  simp only [pt, L, cos_add, sin_add, cos_pi_div_two, sin_pi_div_two]
  module

theorem param (s : ℝ) (hx : x ∈ F.plane) (hn : ‖x‖ = 1) :
    ∃ t, F.pt t = x ∧ |t-s| = angle (F.pt s) x := by
  let θ := angle (F.pt s) x
  have hθ : 0 ≤ θ := angle_nonneg _ _
  have hh := F.resolve hx s
  rw [inner_eq_cos_angle_of_norm_eq_one (F.unit s) hn] at hh
  let k := ⟪F.pt (s+L),x⟫
  change x = cos θ • F.pt s + k • F.pt (s+L) at hh
  have hs : k^2 = sin θ ^ 2 := by
    have h := congrArg (fun v : Vec d => ‖v‖^2) hh
    simp only [hn,norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      F.perp,norm_smul,Real.norm_eq_abs,F.unit,mul_one,sq_abs] at h
    linarith [Real.sin_sq_add_cos_sq θ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hk | hk
  · refine ⟨s+θ,?_,by rw [add_sub_cancel_left,abs_of_nonneg hθ]⟩
    rw [F.rotate,← hk]
    exact hh.symm
  · refine ⟨s + -θ,?_,by rw [add_sub_cancel_left,abs_neg,abs_of_nonneg hθ]⟩
    rw [F.rotate,cos_neg,sin_neg,← hk]
    exact hh.symm

theorem interpolate (x : Vec d) (s r t : ℝ) :
    sin (t-s) * ⟪x,F.pt r⟫ = sin (t-r) * ⟪x,F.pt s⟫ + sin (r-s) * ⟪x,F.pt t⟫ := by
  simp only [pt,inner_add_right,real_inner_smul_right,Real.sin_sub]
  ring

theorem pos_between (hst : t - s ≤ π) (hr : r ∈ Icc s t)
    (hs : 0 < ⟪x,F.pt s⟫) (ht : 0 < ⟪x,F.pt t⟫) : 0 < ⟪x,F.pt r⟫ := by
  rcases hr.1.eq_or_lt with he|h₁
  · exact he ▸ hs
  rcases hr.2.eq_or_lt with he|h₂
  · exact he.symm ▸ ht
  have h₃ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₂) (by linarith)
  have h₄ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₁) (by linarith)
  have hpos := (F.interpolate x s r t).symm ▸ add_pos (mul_pos h₃ hs) (mul_pos h₄ ht)
  exact pos_of_mul_pos_right hpos (Real.sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr (hr.1.trans hr.2)) hst)

theorem le_between (hπ : t - s < π) (hr : r ∈ Icc s t) (hk : 0 ≤ k)
    (hs : k ≤ ⟪x,F.pt s⟫) (ht : k ≤ ⟪x,F.pt t⟫) : k ≤ ⟪x,F.pt r⟫ := by
  rcases hr.1.eq_or_lt with he|h₁
  · exact he ▸ hs
  rcases hr.2.eq_or_lt with he|h₂
  · exact he.symm ▸ ht
  have h₃ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₂) (by linarith)
  have h₄ := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₁) (by linarith)
  have hsum := Real.sin_add_le_sin_add_sin h₃.le h₄.le
  rw [show t-r+(r-s) = t-s by ring] at hsum
  apply le_of_mul_le_mul_left _ (Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < t-s) hπ)
  rw [F.interpolate]
  linarith only [mul_le_mul_of_nonneg_right hsum hk,mul_le_mul_of_nonneg_left hs h₃.le,
    mul_le_mul_of_nonneg_left ht h₄.le]

end Frame
end SphericalZones
