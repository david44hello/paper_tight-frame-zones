/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.PlanarExit
public import SphericalZones.Four.Midpoint
public import SphericalZones.Four.Contact
import Mathlib.Tactic.Linarith

/-! # Equality in the distance estimate at a geodesic midpoint -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

open Four

theorem midpoint_extreme (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h₁ : angle x z < L) (h₂ : angle y z < L)
    (heq : angle (normalize (x+y)) z = (angle x z + angle y z)/2) :
    |angle x z - angle y z| = angle x y := by
  have hm := (angle_midpoint_le hx hy hz h₁ h₂).1
  have hcos := congrArg Real.cos heq
  rw [← inner_eq_cos_angle_of_norm_eq_one hm hz] at hcos
  have he : ⟪x+y,z⟫ = ‖x+y‖ * cos ((angle x z + angle y z)/2) := by
    rw [← hcos,← real_inner_smul_left,norm_smul_normalize]
  rw [inner_add_left,inner_eq_cos_angle_of_norm_eq_one hx hz,
    inner_eq_cos_angle_of_norm_eq_one hy hz,Real.cos_add_cos,chord_length hx hy] at he
  unfold L at h₁ h₂
  have h₃ := angle_nonneg x z
  have h₄ := angle_nonneg y z
  have hp : 0 < cos ((angle x z + angle y z)/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  have hh : |(angle x z - angle y z) / 2| = angle x y / 2 := by
    apply Real.strictAntiOn_cos.injOn
      ⟨abs_nonneg _,by rw [abs_le]; constructor <;> linarith [pi_pos]⟩
      ⟨by linarith [angle_nonneg x y],by linarith [angle_le_pi x y,pi_pos]⟩
    rw [Real.cos_abs]
    apply mul_right_cancel₀ hp.ne'
    linarith only [he]
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  linarith

theorem on_meridian (F : Frame d) {a θ : ℝ} (h₀ : 0 < θ) (hπ : θ < π)
    (hz : ‖z‖ = 1) (h₁ : ⟪F.a,z⟫ = cos a) (h₂ : ⟪F.pt θ,z⟫ = cos (θ-a)) : F.pt a = z := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h₀ hπ
  rw [Frame.pt,inner_add_left,real_inner_smul_left,real_inner_smul_left,h₁,Real.cos_sub] at h₂
  have hb : ⟪F.b,z⟫ = sin a := by
    apply mul_left_cancel₀ hs.ne'
    linarith
  apply eq_of_unit_inner (F.unit _) hz.le
  rw [Frame.pt,inner_add_left,real_inner_smul_left,real_inner_smul_left,h₁,hb]
  linarith [Real.sin_sq_add_cos_sq a]

theorem endpoint_on_meridian (F : Frame d) {θ : ℝ} (h₀ : 0 < θ) (hπ : θ < π)
    (hz : ‖z‖ = 1) (heq : |angle F.a z - angle (F.pt θ) z| = θ) :
    F.pt (angle F.a z) = z ∨ F.pt (-angle F.a z) = z := by
  have ha := inner_eq_cos_angle_of_norm_eq_one F.ha hz
  have hb := inner_eq_cos_angle_of_norm_eq_one (F.unit θ) hz
  rcases le_total (angle (F.pt θ) z) (angle F.a z) with h|h
  · left
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at heq
    apply on_meridian F h₀ hπ hz ha
    rw [hb,show θ-angle F.a z = -angle (F.pt θ) z by linarith,Real.cos_neg]
  · right
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at heq
    apply on_meridian F h₀ hπ hz (by rw [Real.cos_neg,ha])
    rw [hb,show θ- -angle F.a z = angle (F.pt θ) z by linarith]

theorem midpoint_same_center (hd : 2 ≤ d) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hu : ∀ i, ‖u i‖ = 1) (hβ : ∀ i, 0 < β i) (hπ : angle x y < π)
    (sep : ∀ i j, i ≠ j → β i + β j < angle (u i) (u j))
    {S : Finset (Fin n)} (hS : 3 ≤ S.card)
    (h : ∀ i ∈ S, |angle x (u i) - angle y (u i)| = angle x y)
    (hshift : ∀ i ∈ S, ∀ j ∈ S, angle x (u i) - angle x (u j) = β j - β i)
    (hsmall : ∀ i, β i < L) : x = y := by
  classical
  by_contra hne
  have hθ : 0 < angle x y := by
    by_contra! hn
    have hh := norm_sub_eq_abs_sub_norm_of_angle_eq_zero (le_antisymm hn (angle_nonneg _ _))
    rw [hx,hy,sub_self,abs_zero] at hh
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp hh))
  obtain ⟨w,hw,ho,he⟩ := unit_decomposition hd hy hx
  let F : Frame d := ⟨x,w,hx,hw,ho⟩
  have he' : F.pt (angle x y) = y := by rw [angle_comm]; exact he.symm
  have halts (i) (hi : i ∈ S) : F.pt (angle x (u i)) = u i ∨ F.pt (-angle x (u i)) = u i := by
    apply endpoint_on_meridian F hθ hπ (hu i)
    rw [he']
    exact h i hi
  have unique (σ : ℝ → ℝ) (hσ : ∀ a b, |σ a - σ b| = |a-b|) :
      (S.filter fun i => F.pt (σ (angle x (u i))) = u i).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro i j hi hj
    obtain ⟨hi,hei⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hej⟩ := Finset.mem_filter.mp hj
    by_contra hne'
    have hlt := sep i j hne'
    have hgap := hshift j hj i hi
    have hb : |β i - β j| ≤ β i + β j := abs_le.mpr
      ⟨by linarith [hβ i],by linarith [hβ j]⟩
    have hdist : |σ (angle x (u j)) - σ (angle x (u i))| ≤ π := by
      rw [hσ,hgap]
      have hiL := hsmall i
      have hjL := hsmall j
      unfold L at hiL hjL
      linarith
    have hdist' := F.angle_abs hdist
    rw [hei,hej,hσ,hgap] at hdist'
    linarith
  let P := fun i => F.pt (angle x (u i)) = u i
  have h₁ : (S.filter P).card ≤ 1 := unique id (fun _ _ => rfl)
  have h₂ : (S.filter fun i => ¬ P i).card ≤ 1 := by
    apply le_trans _ (unique Neg.neg (by intro a b; rw [neg_sub_neg,abs_sub_comm]))
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hni⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,(halts i hi).resolve_left hni⟩
  have hc := Finset.card_filter_add_card_filter_not (s := S) P
  omega

end SphericalZones
