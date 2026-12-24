/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Facets
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith

/-! # Testing a cap on a subspace containing its center and pole -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

variable {W : Submodule ℝ (Vec d)} {v w a b : Vec d}

theorem proj_inner (y : Vec d) (hx : x ∈ W) :
    ⟪x,W.starProjection y⟫ = ⟪x,y⟫ := by
  have h := Submodule.starProjection_inner_eq_zero y x hx
  rw [inner_sub_left, real_inner_comm x y, real_inner_comm x (W.starProjection y)] at h
  linarith

/-- Start at the orthogonal projection and travel along a line perpendicular to
the center, choosing the direction that does not increase the pole coordinate. -/
theorem plane_test (hy : ‖y‖ = 1) (hx : x ∈ W) (hv : v ∈ W)
    (hw : w ∈ W) (h0 : w ≠ 0) (hperp : ⟪x,w⟫ = 0) :
    ∃ p ∈ W, ‖p‖ = 1 ∧ ⟪x,p⟫ = ⟪x,y⟫ ∧ ⟪v,p⟫ ≤ ⟪v,y⟫ := by
  have haveDir : ∃ t ∈ W, ‖t‖ = 1 ∧ ⟪x,t⟫ = 0 ∧ ⟪v,t⟫ ≤ 0 := by
    have hw' : normalize w ∈ W := W.smul_mem _ hw
    have ho : ⟪x,normalize w⟫ = 0 := by rw [NormedSpace.normalize,real_inner_smul_right,hperp,mul_zero]
    rcases le_total ⟪v,normalize w⟫ 0 with h | h
    · exact ⟨_,hw',norm_normalize h0,ho,h⟩
    · exact ⟨_,W.neg_mem hw',by simp [norm_normalize h0],by simp [ho],by simpa using h⟩
  obtain ⟨t,ht,ht1,hxt,hvt⟩ := haveDir
  let q := W.starProjection y
  have hq : ‖q‖ ≤ 1 := (W.norm_starProjection_apply_le y).trans_eq hy
  let g : ℝ → ℝ := fun s => ‖q + s • t‖
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : g 0 ≤ 1 := by simpa [g] using hq
  have hg2 : 1 ≤ g 2 := by
    have h := norm_sub_le (q + (2 : ℝ) • t) q
    rw [add_sub_cancel_left,norm_smul,ht1,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    unfold g
    linarith
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2) hg.continuousOn
    (show (1:ℝ) ∈ Icc (g 0) (g 2) from ⟨hg0,hg2⟩)
  refine ⟨q + s • t,W.add_mem (W.starProjection_apply_mem _) (W.smul_mem _ ht),he,?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,hxt,mul_zero,add_zero]
    exact proj_inner y hx
  · rw [inner_add_right,real_inner_smul_right,show ⟪v,q⟫ = ⟪v,y⟫ from proj_inner y hv]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs.1 hvt)

theorem cap_from_plane {r k : ℝ} (hx : ‖x‖ = 1) (hxw : x ∈ W) (hv : v ∈ W)
    (hw : w ∈ W) (h0 : w ≠ 0) (hperp : ⟪x,w⟫ = 0)
    (h : ∀ p ∈ openCap x r, p ∈ W → k ≤ ⟪v,p⟫)
    (hy : y ∈ openCap x r) : k ≤ ⟪v,y⟫ := by
  obtain ⟨p,hp,hp1,hxp,hvp⟩ := plane_test hy.1 hxw hv hw h0 hperp
  apply le_trans _ hvp
  apply h p _ hp
  refine ⟨hp1,?_⟩
  have hθ : angle x p = angle x y := by
    apply Real.strictAntiOn_cos.injOn ⟨angle_nonneg _ _,angle_le_pi _ _⟩
      ⟨angle_nonneg _ _,angle_le_pi _ _⟩
    rwa [← inner_eq_cos_angle_of_norm_eq_one hx hp1,← inner_eq_cos_angle_of_norm_eq_one hx hy.1]
  exact hθ.trans_lt hy.2

theorem exists_plane_dir (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ⟪a,b⟫ ^ 2 < 1) (hxa : 0 < ⟪a,x⟫) :
    ∃ w ∈ Submodule.span ℝ {a,b}, w ≠ 0 ∧ ⟪x,w⟫ = 0 := by
  let W := Submodule.span ℝ ({a,b} : Set (Vec d))
  have hw : ⟪a,x⟫ • b - ⟪b,x⟫ • a ∈ W :=
    W.sub_mem (W.smul_mem _ (Submodule.subset_span (by simp)))
      (W.smul_mem _ (Submodule.subset_span (by simp)))
  refine ⟨_,hw,?_,?_⟩
  · intro hz
    have h₁ := congrArg (fun z : Vec d => ⟪a,z⟫) hz
    have h₂ := congrArg (fun z : Vec d => ⟪b,z⟫) hz
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      ha, hb, inner_zero_right, real_inner_comm a b] at h₁ h₂
    have hneg := mul_pos hxa (sub_pos.mpr hc)
    linarith only [hneg,h₂,congrArg (fun r : ℝ => r * ⟪a,b⟫) h₁]
  · rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm b x, real_inner_comm a x]
    ring

end SphericalZones
