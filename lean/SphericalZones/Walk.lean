/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.PlanarExit
public import SphericalZones.SignPath
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # Angular cost of crossing between two planar facets -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

namespace TraceData
variable {F : Frame d} {s t r : ℝ} {g : Signs n} (D : TraceData u β F)

/-- A supporting direction at a boundary point forces every direction on its
short arc to another normal there to have the same contact point. -/
theorem corner (hs : F.pt s ∈ facet u β e) (_ht : F.pt t ∈ facet u β f)
    (hr : F.pt r ∈ facet u β g) (hπ : t - s < π) (h : r ∈ Icc s t)
    (heq : F.pt s - center u β e = F.pt t - center u β f) :
    F.pt s - center u β e = F.pt r - center u β g := by
  let w := (F.pt r - center u β g) - (F.pt s - center u β e)
  have h₁ : ‖F.pt s + w‖ ≤ 1 := by
    rw [show F.pt s + w = F.pt r - center u β g + center u β e by unfold w; abel]
    exact hr.2 e
  have h₂ : ‖F.pt t + w‖ ≤ 1 := by
    rw [show F.pt t + w = F.pt r - center u β g + center u β f by unfold w; rw [heq]; abel]
    exact hr.2 f
  have h₃ : ‖F.pt r - w‖ ≤ 1 := by
    rw [show F.pt r - w = F.pt s - center u β e + center u β g by unfold w; abel]
    exact hs.2 g
  have one (a : ℝ) (ha : ‖F.pt a + w‖ ≤ 1) : 0 ≤ ⟪-w,F.pt a⟫ := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [norm_add_sq_real,F.unit,real_inner_comm w] at hh
    rw [inner_neg_left]
    nlinarith [sq_nonneg ‖w‖]
  have hh := F.le_between hπ h le_rfl (one s h₁) (one t h₂)
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) h₃ 2
  rw [norm_sub_sq_real,F.unit,real_inner_comm w] at h₄
  rw [inner_neg_left] at hh
  have hz : ‖w‖ = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

include D

theorem jump_cost (hst : s ≤ t) (hπ : t-s ≤ π)
    (heq : F.pt s - center u β e = F.pt t - center u β f) :
    t-s ≤ 2 * changeWidth β e f := by
  have hc : F.pt s - F.pt t = (2:ℝ) • signedSum u β e (changes e f) := by
    rw [changes,← center_sub_eq]
    rw [sub_eq_iff_eq_add.mp heq]
    abel
  have hw := D.free e (changes e f)
  have hnorm := norm_sub_sq_real (F.pt s) (F.pt t)
  rw [hc,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
    F.unit,F.unit,F.dot] at hnorm
  have hB := (subset_width_le D.pos (changes e f)).trans D.small.le
  have hp : 0 ≤ ∑ i ∈ changes e f, β i := Finset.sum_nonneg fun i _ => (D.pos i).le
  unfold L at hB
  unfold changeWidth
  apply (Real.strictAntiOn_cos.le_iff_ge
    ⟨mul_nonneg zero_le_two hp,by linarith⟩ ⟨sub_nonneg.mpr hst,hπ⟩).mp
  rw [Real.cos_two_mul_eq_one_sub]
  linarith only [hnorm,pow_le_pow_left₀ (norm_nonneg _) hw 2]

theorem dot_pos (hs : F.pt s ∈ facet u β e) (i : Fin n) :
    0 < ⟪oriented u e i,F.pt s⟫ :=
  (small_sin_pos (D.pos i) ((width_le_subset D.pos (Finset.mem_univ i)).trans D.small.le)).trans_le
    (facet_side D.unit D.pos D.small hs i)

theorem no_return (hs : F.pt s ∈ facet u β e) (hr : F.pt r ∈ facet u β f)
    (ht : F.pt t ∈ facet u β g) (hπ : t-s ≤ π) (h : r ∈ Icc s t) :
    ∀ i, e i = g i → f i = g i := by
  intro i hi
  have hor : oriented u e i = oriented u g i := by simp [oriented,hi]
  have h₁ := D.dot_pos hs i
  rw [hor] at h₁
  have h₂ := F.pos_between hπ h h₁ (D.dot_pos ht i)
  have h₃ := D.dot_pos hr i
  by_contra hne
  have hneg : oriented u f i = -oriented u g i := by
    unfold oriented
    cases hf : f i <;> cases hg : g i <;> simp [hf,hg] at hne ⊢
  rw [hneg,inner_neg_left] at h₃
  linarith

/-- Follow successive exits until the target is in the current trace or at
the same corner. Each full jump strictly decreases the remaining sign count. -/
theorem walk (he : Active u β e) (hs : F.pt s ∈ facet u β e)
    (ht : F.pt t ∈ facet u β g) (hst : s ≤ t) (hπ : t-s < π) :
    t-s ≤ 2 * changeWidth β e g + 2 * pathSum u β e g := by
  suffices ∀ k : ℕ, ∀ (e : Signs n) (s : ℝ), (changes e g).card ≤ k →
      Active u β e → F.pt s ∈ facet u β e → s ≤ t → t-s < π →
      t-s ≤ 2 * changeWidth β e g + 2 * pathSum u β e g from
    this _ e s le_rfl he hs hst hπ
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro e s hk he hs hst hπ
    obtain ⟨r,j,f,hsr,hrcost,hj,hjπ,hf,hne,hr,hf',hy⟩ := D.next_facet he hs
    have hstart := pathSum_start u β e g
    rcases le_or_gt t r with hrt | hrt
    · have hw : 0 ≤ changeWidth β e g := Finset.sum_nonneg fun i _ => (D.pos i).le
      linarith
    rcases le_or_gt t (r+j) with htr | htr
    · have hcorner := corner hr hf' ht (by linarith) ⟨hrt.le,htr⟩ hy
      have hcost := D.jump_cost hrt.le (by linarith) hcorner
      linarith
    have hsplit := D.no_return hs hf' ht hπ.le ⟨by linarith,htr.le⟩
    obtain ⟨hlt,hpath⟩ := pathSum_step u β hne hsplit
    have hind := ih _ (hlt.trans_le hk) f (r+j) le_rfl hf hf' htr.le (by linarith)
    have hcost := D.jump_cost (by linarith : r ≤ r+j) (by linarith) hy
    linarith only [hrcost,changeWidth_split β hsplit,hpath,hind,hcost]

omit D in
theorem reverse_facet (hs : F.pt s ∈ facet u β e) :
    F.pt (s+π) ∈ facet u β (reverseSigns e) := by
  refine ⟨F.unit _,fun f => ?_⟩
  have hh := hs.2 (reverseSigns f)
  rw [center_reverse] at hh
  rw [F.pt_add_pi,center_reverse,show -F.pt s - -center u β e + center u β f =
    -(F.pt s - center u β e + -center u β f) by abel,norm_neg]
  exact hh

theorem opening_of_point (he : Active u β e) (hs : F.pt s ∈ facet u β e) :
    L ≤ total u β := by
  obtain ⟨r,j,f,_,_,hj,hjπ,hf,hne,hr,hf',hy⟩ := D.next_facet he hs
  have hw := D.walk hf hf' (reverse_facet hr) (by linarith) (by linarith)
  have hcost := D.jump_cost (by linarith : r ≤ r+j) (by linarith) hy
  have hspl := changeWidth_split β (e := e) (f := f) (g := reverseSigns e)
    (by intro i h; simp [reverseSigns] at h)
  rw [changeWidth_reverse] at hspl
  unfold L total
  linarith only [hw,hcost,hspl,pathSum_half u β hne]

end TraceData
end SphericalZones
