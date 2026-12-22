/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Frame
public import SphericalZones.PairGeometry
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # Leaving a planar facet at its first active constraint -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

theorem Frame.angle_abs (F : Frame d) {s t : ℝ} (h : |t-s| ≤ π) :
    angle (F.pt s) (F.pt t) = |t-s| := by
  rcases le_total s t with hst|hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h ⊢
    exact F.angle_pt hst h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hts)] at h ⊢
    rw [angle_comm]
    exact F.angle_pt hts h

theorem Frame.jump (F : Frame d) (φ ρ : ℝ) :
    F.pt (φ+ρ) - F.pt (φ+ρ+(π-2*ρ)) = (2:ℝ) • (cos ρ • F.pt φ) := by
  rw [show φ+ρ+(π-2*ρ) = φ + -ρ + π by ring, F.pt_add_pi, F.rotate φ ρ,
    F.rotate φ (-ρ),cos_neg,sin_neg]
  module

structure TraceData (u : Fin n → Vec d) (β : Fin n → ℝ) (F : Frame d) : Prop where
  dim : 2 ≤ d
  count : 1 ≤ n
  unit : ∀ i, ‖u i‖ = 1
  pos : ∀ i, 0 < β i
  small : ∑ i, β i < L
  free : MergeFree u β
  planar : ∀ e, Active u β e → center u β e ∈ F.plane

namespace TraceData
variable {F : Frame d} {s t r : ℝ} (D : TraceData u β F)

include D

theorem norm_lt (e : Signs n) : ‖center u β e‖ < 1 :=
  D.free.center_lt_one D.pos D.small e

/-- On the circle a second active ball cuts a cap centered at parameter φ.
At its forward endpoint one may switch balls without changing the boundary point. -/
theorem constraint (he : Active u β e) (hs : F.pt s ∈ facet u β e)
    (hf : Active u β f) (hne : f ≠ e) :
    ∃ φ ρ : ℝ, 0 < ρ ∧ ρ < L ∧ |φ-s| ≤ ρ ∧
      F.pt (φ+ρ) - F.pt (φ+ρ+(π-2*ρ)) = center u β e - center u β f ∧
      ∀ p : Vec d, ‖p‖ = 1 → angle p (F.pt φ) ≤ ρ →
        ‖p - center u β e + center u β f‖ ≤ 1 := by
  let a := (1/2:ℝ) • (center u β e - center u β f)
  have heq : center u β e - center u β f = (2:ℝ) • a := by unfold a; module
  have ha : a ≠ 0 := by
    intro h
    apply hne
    exact (facet_center_unique D.unit D.pos D.small hs
      (sub_eq_zero.mp (by rw [heq,h,smul_zero]))).symm
  have h1 : ‖a‖ < 1 := by
    have h := norm_sub_le (center u β e) (center u β f)
    rw [heq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    linarith [D.norm_lt e,D.norm_lt f]
  have hp := norm_pos_iff.mpr ha
  let ρ := arccos ‖a‖
  have hr : 0 < ρ := Real.arccos_pos.mpr h1
  have hrL : ρ < L := Real.arccos_lt_pi_div_two.mpr hp
  have hcos : cos ρ = ‖a‖ := Real.cos_arccos (by linarith) h1.le
  have hW : a ∈ F.plane := F.plane.smul_mem _ (F.plane.sub_mem (D.planar e he) (D.planar f hf))
  have hu := norm_normalize ha
  obtain ⟨φ,hφ,hφs⟩ := F.param s (show normalize a ∈ F.plane from F.plane.smul_mem _ hW) hu
  have heq' : center u β e - center u β f = (2:ℝ) • (‖a‖ • normalize a) := by
    rwa [norm_smul_normalize]
  refine ⟨φ,ρ,hr,hrL,?_,?_,?_⟩
  · rw [hφs]
    apply (Real.strictAntiOn_cos.le_iff_ge ⟨hr.le,by unfold L at *; linarith [Real.pi_pos]⟩
      ⟨angle_nonneg (F.pt s) (normalize a),angle_le_pi _ _⟩).mp
    rw [hcos,← inner_eq_cos_angle_of_norm_eq_one (F.unit s) hu, real_inner_comm (normalize a)]
    exact (ball_iff_unit (F.unit s) hu hp heq').mp (hs.2 f)
  · rw [F.jump,hφ,hcos,norm_smul_normalize,← heq]
  · intro p hpn hang
    rw [hφ] at hang
    exact (ball_iff_unit hpn hu hp heq').mpr (cap_dot hu hpn hrL.le hcos.ge hang)

/-- The first exit supplies an inscribed ball and a jump to a neighboring facet. -/
theorem next_facet (he : Active u β e) (hs : F.pt s ∈ facet u β e) :
    ∃ (t j : ℝ) (f : Signs n), s ≤ t ∧ t-s ≤ 2*radius u β e ∧
      0 < j ∧ j < π ∧ Active u β f ∧ f ≠ e ∧ F.pt t ∈ facet u β e ∧
      F.pt (t+j) ∈ facet u β f ∧ F.pt t - center u β e = F.pt (t+j) - center u β f := by
  classical
  let S := (activeSigns u β).erase e
  have H (g : ↥S) := D.constraint he hs (mem_activeSigns.mp (Finset.mem_erase.mp g.property).2)
    (Finset.mem_erase.mp g.property).1
  choose φ ρ hh using H
  let rev : ↥S := ⟨reverseSigns e,Finset.mem_erase.mpr
    ⟨reverseSigns_ne D.count e,mem_activeSigns.mpr he.reverse⟩⟩
  obtain ⟨f,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun g => φ g + ρ g)
    ⟨rev,Finset.mem_univ _⟩
  let t := φ f + ρ f
  let m := (s+t)/2
  let r := (t-s)/2
  have hst : s ≤ t := by
    unfold t
    linarith [(abs_le.mp (hh f).2.2.1).1]
  have hr : 0 ≤ r := by unfold r; linarith
  have hsub (p : Vec d) (hp : ‖p‖ = 1) (hdist : angle (F.pt m) p ≤ r) :
      p ∈ facet u β e := by
    refine ⟨hp,active_determines D.norm_lt _ ?_⟩
    intro g hg
    by_cases hg' : g = e
    · rw [hg',sub_add_cancel,hp]
    let k : ↥S := ⟨g,Finset.mem_erase.mpr ⟨hg',hg⟩⟩
    have ht : t ≤ φ k + ρ k := hmin k (Finset.mem_univ _)
    have hφ : φ k - s ≤ ρ k := (abs_le.mp (hh k).2.2.1).2
    have hgap : |φ k - m| ≤ ρ k - r := by
      unfold m r
      rw [abs_le]
      constructor <;> linarith
    have hπ : |φ k - m| ≤ π := by
      have hL := (hh k).2.1
      unfold L at hL
      linarith [Real.pi_pos]
    apply (hh k).2.2.2.2 p hp
    have ht' := angle_le_angle_add_angle p (F.pt m) (F.pt (φ k))
    rw [F.angle_abs hπ,angle_comm p (F.pt m)] at ht'
    linarith
  have hrad : t-s ≤ 2*radius u β e := by
    rcases hr.eq_or_lt with h | h
    · unfold r at h
      linarith [radius_nonneg u β e]
    have hfit := facet_fits (e := e) D.dim D.unit D.pos D.small (F.unit m) h
      (fun p hp => hsub p hp.1 hp.2.le)
    have hr' := le_radius_of_fits D.count hfit
    unfold r at hr'
    linarith
  have ht1 : F.pt t ∈ facet u β e := by
    apply hsub _ (F.unit t)
    have hL := (hh f).2.1
    unfold L at hL
    have ht' : t-s < π := by unfold t; linarith [(abs_le.mp (hh f).2.2.1).2]
    rw [F.angle_pt (by unfold m; linarith : m ≤ t) (by unfold m; linarith)]
    unfold r m
    linarith
  let j := π-2*ρ f
  have hj : 0 < j := by unfold j; have hl := (hh f).2.1; unfold L at hl; linarith
  have hjπ : j < π := by unfold j; linarith [(hh f).1]
  have heq : F.pt t - center u β e = F.pt (t+j) - center u β f := by
    have hh' : F.pt t - F.pt (t+j) = center u β e - center u β f := (hh f).2.2.2.1
    rw [sub_eq_iff_eq_add.mp hh']
    abel
  refine ⟨t,j,f,hst,hrad,hj,hjπ,mem_activeSigns.mp (Finset.mem_erase.mp f.property).2,
    (Finset.mem_erase.mp f.property).1,ht1,⟨F.unit _,?_⟩,heq⟩
  rw [← heq]
  exact ht1.2

end TraceData
end SphericalZones
