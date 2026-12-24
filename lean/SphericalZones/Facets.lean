/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.SignedSums
public import SphericalZones.Bridge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # The translated balls and their spherical facets -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

def inAll (u : Fin n → Vec d) (β : Fin n → ℝ) (y : Vec d) : Prop :=
  ∀ f, ‖y + center u β f‖ ≤ 1

def facet (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) : Set (Vec d) :=
  {p | ‖p‖ = 1 ∧ inAll u β (p - center u β e)}

def Active (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) : Prop :=
  ∃ x r, ‖x‖ = 1 ∧ 0 < r ∧ openCap x r ⊆ facet u β e

theorem cap_self (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) : x ∈ openCap x r :=
  ⟨hx, by rwa [angle_self (norm_ne_zero_iff.mp (by simp [hx]) : x ≠ 0)]⟩

theorem chord_le_angle (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ ≤ angle x y := by
  have hsq := norm_sub_sq_real x y
  rw [hx, hy, inner_eq_cos_angle_of_norm_eq_one hx hy] at hsq
  nlinarith [angle_nonneg x y, Real.one_sub_sq_div_two_le_cos (x := angle x y)]

theorem ball_iff_halfspace (hx : ‖x‖ = 1) {v w a : Vec d} (ha : v - w = (2 : ℝ) • a) :
    ‖x - v + w‖ ≤ 1 ↔ ‖a‖ ^ 2 ≤ ⟪a,x⟫ := by
  have he : x - v + w = x - (2 : ℝ) • a := by rw [← ha]; abel
  rw [he]
  have hs := norm_sub_sq_real x ((2 : ℝ) • a)
  rw [hx, real_inner_smul_right, real_inner_comm a x, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  constructor <;> intro h <;> nlinarith [norm_nonneg (x - (2 : ℝ) • a)]

theorem facet_subset_sum (h : x ∈ facet u β e) (J : Finset (Fin n)) :
    ‖signedSum u β e J‖ ^ 2 ≤ ⟪signedSum u β e J, x⟫ :=
  (ball_iff_halfspace h.1 (center_flip u β e J)).mp (h.2 (flipOn e J))

theorem facet_side (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i)
    (hB : ∑ i, β i < L) (h : x ∈ facet u β e) (i : Fin n) :
    sin (β i) ≤ ⟪oriented u e i,x⟫ := by
  have hi := width_le_subset hb (Finset.mem_univ i)
  have hs := small_sin_pos (hb i) (hi.trans hB.le)
  have hj := facet_subset_sum h {i}
  rw [signedSum, Finset.sum_singleton, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    oriented_unit hu, mul_one, real_inner_smul_left, pow_two] at hj
  exact le_of_mul_le_mul_left hj hs

/-- A spherical open ball even weakly on one side has the full clearance. -/
theorem closed_cap_bound {v : Vec d} {r P : ℝ} (hd : 2 ≤ d) (hx : ‖x‖ = 1)
    (hv : ‖v‖ = 1) (hr : 0 < r) (hP : 0 ≤ P) (hπ : P < π)
    (h : ∀ y ∈ openCap x r, cos P ≤ ⟪v,y⟫) :
    angle x v + r ≤ P := by
  have hθ : angle x v ≤ P := by
    apply (Real.strictAntiOn_cos.le_iff_ge ⟨hP,hπ.le⟩ ⟨angle_nonneg x v,angle_le_pi x v⟩).mp
    rw [← inner_eq_cos_angle_of_norm_eq_one hx hv, real_inner_comm v x]
    exact h x (cap_self hx hr)
  by_contra! hbig
  obtain ⟨a,hPa,ha⟩ := exists_between (lt_min hπ hbig)
  obtain ⟨z,hz,hvz,hxz⟩ := extend_meridian hd hx hv (hθ.trans hPa.le) (lt_min_iff.mp ha).1.le
  have hbad := h z ⟨hz,by linarith [(lt_min_iff.mp ha).2]⟩
  rw [hvz] at hbad
  exact (Real.strictAntiOn_cos ⟨hP,hπ.le⟩
    ⟨hP.trans hPa.le,(lt_min_iff.mp ha).1.le⟩ hPa).not_ge hbad

theorem facet_fits {r : ℝ} (hd : 2 ≤ d) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hB : ∑ i, β i < L)
    (hx : ‖x‖ = 1) (hr : 0 < r) (h : openCap x r ⊆ facet u β e) :
    Fits u β e x r := by
  refine ⟨hx,fun i => ?_⟩
  have hi : β i ≤ L := (width_le_subset hb (Finset.mem_univ i)).trans hB.le
  have ha := closed_cap_bound hd hx (oriented_unit hu e i) hr (sub_nonneg.mpr hi)
    (by unfold L; linarith [Real.pi_pos,hb i]) (fun y hy => by
      rw [L, Real.cos_pi_div_two_sub]
      exact facet_side hu hb hB (h hy) i)
  linarith

theorem Active.live (h : Active u β e) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hB : ∑ i, β i < L) :
    e ∈ liveSigns u β := by
  obtain ⟨x,r,hx,hr,hs⟩ := h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hr.trans_le (le_radius_of_fits hn (facet_fits hd hu hb hB hx hr hs))⟩

theorem Active.nonempty (h : Active u β e) : (facet u β e).Nonempty := by
  obtain ⟨x,r,hx,hr,hs⟩ := h
  exact ⟨x,hs (cap_self hx hr)⟩

theorem Active.reverse (h : Active u β e) : Active u β (reverseSigns e) := by
  obtain ⟨x,r,hx,hr,hs⟩ := h
  refine ⟨-x,r,by simpa using hx,hr,?_⟩
  intro p hp
  have hneg : -p ∈ openCap x r :=
    ⟨by simpa using hp.1, by simpa only [angle_neg_left, angle_neg_right] using hp.2⟩
  refine ⟨hp.1,fun f => ?_⟩
  have hh := (hs hneg).2 (reverseSigns f)
  rw [center_reverse] at hh ⊢
  rwa [show p - -center u β e + center u β f = -(-p - center u β e + -center u β f) by abel,
    norm_neg]

theorem facet_center_unique (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i)
    (hB : ∑ i, β i < L) (h : x ∈ facet u β e) (he : center u β e = center u β f) : e = f := by
  have hf : x ∈ facet u β f := ⟨h.1, by rw [← he]; exact h.2⟩
  funext i
  by_contra hi
  have ho : oriented u f i = -oriented u e i := by
    unfold oriented
    cases he : e i <;> cases hf : f i <;> simp_all only [Bool.false_eq_true, ite_false,
      ite_true, neg_neg, not_true_eq_false]
  have hs := facet_side hu hb hB hf i
  rw [ho,inner_neg_left] at hs
  have hiL := (width_le_subset hb (Finset.mem_univ i)).trans hB.le
  linarith [facet_side hu hb hB h i, small_sin_pos (hb i) hiL]

theorem Active.center_ne_zero (h : Active u β e) (hn : 1 ≤ n)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i) (hB : ∑ i, β i < L) :
    center u β e ≠ 0 := by
  intro he
  obtain ⟨p,hp⟩ := h.nonempty
  apply (reverseSigns_ne hn e).symm
  apply facet_center_unique hu hb hB hp
  rw [center_reverse, he, neg_zero]

end SphericalZones
