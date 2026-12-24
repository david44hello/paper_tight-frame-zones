/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Walk
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # Planar active centers with no restriction on the number of cells -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

variable {W : Submodule ℝ (Vec d)}

theorem frame_extends (hd : 2 ≤ d) (hW : Module.finrank ℝ W ≤ 2)
    (hx : x ∈ W) (hx1 : ‖x‖ = 1) : ∃ F : Frame d, F.a = x ∧ W ≤ F.plane := by
  let X := Submodule.span ℝ ({x} : Set (Vec d))
  have sub (F : Frame d) (h : F.a = x) : X ≤ F.plane := by
    apply Submodule.span_le.mpr
    intro v hv
    apply Submodule.subset_span
    simp only [Set.mem_singleton_iff] at hv
    simp [h,hv]
  by_cases h : W ≤ X
  · obtain ⟨v,hv,ho,-⟩ := unit_decomposition hd hx1 hx1
    exact ⟨⟨x,v,hx1,hv,ho⟩,rfl,h.trans (sub _ rfl)⟩
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (show ¬(W : Set (Vec d)) ⊆ X from h)
  let z := y - ⟪x,y⟫ • x
  have hz : z ∈ W := W.sub_mem hy (W.smul_mem _ hx)
  have hz0 : z ≠ 0 := by
    intro hzero
    apply hy'
    rw [show y = ⟪x,y⟫ • x from sub_eq_zero.mp hzero]
    exact X.smul_mem _ (Submodule.mem_span_singleton_self _)
  have ho : ⟪x,normalize z⟫ = 0 := by
    rw [NormedSpace.normalize,real_inner_smul_right]
    simp [z,inner_sub_right,real_inner_smul_right,hx1]
  let F : Frame d := ⟨x,normalize z,hx1,norm_normalize hz0,ho⟩
  have hFW : F.plane ≤ W := by
    apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|hv
    · exact hx
    rw [Set.mem_singleton_iff.mp hv]
    exact W.smul_mem _ hz
  have hyF : y ∈ F.plane := by
    apply Submodule.mem_span_pair.mpr
    refine ⟨⟪x,y⟫,‖z‖,?_⟩
    change ⟪x,y⟫ • x + ‖z‖ • normalize z = y
    rw [norm_smul_normalize]
    unfold z
    abel
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx1])
  have hr : 2 ≤ Module.finrank ℝ F.plane := by
    by_contra! hlt
    have hrX : Module.finrank ℝ X = 1 := finrank_span_singleton hx0
    have heq := Submodule.eq_of_le_of_finrank_le (sub F rfl) (by omega)
    exact hy' (heq.symm ▸ hyF)
  exact ⟨F,rfl,(Submodule.eq_of_le_of_finrank_le hFW (hW.trans hr)).ge⟩

/-- An active center of maximum norm gives a point on its trace by radial normalization. -/
theorem radial_facet (h0 : ∀ f, ‖center u β f‖ < 1) (h : center u β e ≠ 0)
    (hmax : ∀ f ∈ activeSigns u β, ‖center u β f‖ ≤ ‖center u β e‖) :
    normalize (center u β e) ∈ facet u β e := by
  let v := center u β e
  have hv : ‖normalize v‖ = 1 := norm_normalize h
  have hdist : ‖normalize v - v‖ = 1 - ‖v‖ := by
    have hh : normalize v - v = (1-‖v‖) • normalize v := by
      rw [sub_smul,one_smul,norm_smul_normalize]
    rw [hh,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (h0 e)),hv,mul_one]
  refine ⟨hv,active_determines h0 _ ?_⟩
  intro f hf
  apply (norm_add_le _ _).trans
  change ‖normalize v - v‖ + ‖center u β f‖ ≤ 1
  rw [hdist]
  unfold v
  linarith [hmax f hf]

/-- Planar active centers, including the line case, for any number of zones. -/
theorem planar_opening (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hB : ∑ i, β i < L) (hm : MergeFree u β)
    (hdim : Module.finrank ℝ W ≤ 2) (hW : ∀ e, Active u β e → center u β e ∈ W) :
    L ≤ total u β := by
  have h0 := hm.center_lt_one hb hB
  obtain ⟨f,hf⟩ := active_exists hn hu h0
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image (activeSigns u β)
    (fun g => ‖center u β g‖) ⟨f,mem_activeSigns.mpr hf⟩
  have ha := mem_activeSigns.mp he
  have hx := radial_facet h0 (ha.center_ne_zero hn hu hb hB) hmax
  obtain ⟨F,hF,hsub⟩ := frame_extends hd hdim
    (show normalize (center u β e) ∈ W from W.smul_mem _ (hW e ha)) hx.1
  have D : TraceData u β F := ⟨hd,hn,hu,hb,hB,hm,fun g hg => hsub (hW g hg)⟩
  exact D.opening_of_point (s := 0) ha (by rw [F.pt_zero,hF]; exact hx)

end SphericalZones
