/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Active
public import SphericalZones.Gram
public import SphericalZones.Four.Arc
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # Fitting a cap against one or two antipodal pairs of balls -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

variable {a b v w p : Vec d} {A B P Q : ℝ}

theorem ball_iff_unit (hp : ‖p‖ = 1) (ha : ‖a‖ = 1) (hA : 0 < A)
    (he : v - w = (2 : ℝ) • (A • a)) :
    ‖p - v + w‖ ≤ 1 ↔ A ≤ ⟪a,p⟫ := by
  rw [ball_iff_halfspace hp he, norm_smul, ha, Real.norm_eq_abs, abs_of_pos hA,
    mul_one, pow_two, real_inner_smul_left,mul_le_mul_iff_right₀ hA]

theorem cap_dot (ha : ‖a‖ = 1) (hp : ‖p‖ = 1) (hP : P ≤ L)
    (hA : A ≤ cos P) (hangle : angle p a ≤ P) : A ≤ ⟪a,p⟫ := by
  rw [real_inner_comm p a,inner_eq_cos_angle_of_norm_eq_one hp ha]
  exact hA.trans (Real.strictAntiOn_cos.antitoneOn ⟨angle_nonneg p a, angle_le_pi p a⟩
    ⟨(angle_nonneg p a).trans hangle, by unfold L at *; linarith [Real.pi_pos]⟩ hangle)

/-- The four displayed inequalities suffice for membership in the entire intersection. -/
def Controls (u : Fin n → Vec d) (β : Fin n → ℝ) (v w : Vec d) :=
  ∀ y, ‖y + v‖ ≤ 1 → ‖y + -v‖ ≤ 1 → ‖y + w‖ ≤ 1 → ‖y + -w‖ ≤ 1 → inAll u β y

theorem Controls.swap (h : Controls u β v w) : Controls u β w v :=
  fun y ha hb hc hd => h y hc hd ha hb

theorem single_radius (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hB : ∑ i, β i < L) (hm : MergeFree u β) (he : Active u β e)
    (hc : Controls u β (center u β e) (center u β e)) :
    L - ∑ i, β i ≤ radius u β e := by
  let v := center u β e
  let a := normalize v
  have hv : v ≠ 0 := he.center_ne_zero hn hu hb hB
  have ha : ‖a‖ = 1 := norm_normalize hv
  have hA : ‖v‖ ≤ cos (L - ∑ i, β i) := by
    rw [L,cos_pi_div_two_sub]
    exact hm e Finset.univ
  have hp : L - ∑ i, β i ≤ L := sub_le_self _ (Finset.sum_nonneg fun i _ => (hb i).le)
  apply le_radius_of_fits hn (x := a)
  apply facet_fits hd hu hb hB ha (sub_pos.mpr hB)
  intro p h
  have h₁ : ‖p - v + v‖ ≤ 1 := by rw [sub_add_cancel,h.1]
  have h₂ : ‖p - v + -v‖ ≤ 1 := by
    have hv' : v - -v = (2 : ℝ) • (‖v‖ • a) := by
      rw [show ‖v‖ • a = v from norm_smul_normalize v,two_smul,sub_neg_eq_add]
    apply (ball_iff_unit h.1 ha (norm_pos_iff.mpr hv) hv').mpr
    exact cap_dot ha h.1 hp hA (by rw [angle_comm]; exact h.2.le)
  exact ⟨h.1,hc _ h₁ h₂ h₁ h₂⟩

/-- The neighboring active sign provides a witness on the other facet. -/
theorem neighbor_witness (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hA : 0 < A) (hB : 0 < B)
    (hv : center u β e = A • a + B • b) (hw : center u β f = A • a - B • b)
    (hf : Active u β f) : ∃ x, ‖x‖ = 1 ∧ A ≤ ⟪a,x⟫ ∧ ⟪b,x⟫ ≤ -B := by
  obtain ⟨x,hx⟩ := hf.nonempty
  have h₁ : center u β f - center u β (reverseSigns e) = (2 : ℝ) • (A • a) := by
    rw [center_reverse,hw,hv]; module
  have h₂ : center u β f - center u β e = (2 : ℝ) • (B • -b) := by
    rw [hw,hv]; module
  have hnb : ‖-b‖ = 1 := by simpa using hb
  have hs := (ball_iff_unit hx.1 hnb hB h₂).mp (hx.2 e)
  rw [inner_neg_left] at hs
  exact ⟨x,hx.1,(ball_iff_unit hx.1 ha hA h₁).mp (hx.2 _),by linarith⟩

theorem paired_radius (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hB' : ∑ i, β i < L)
    (ha : ‖a‖ = 1) (hb' : ‖b‖ = 1) (hA : 0 < A) (hB : 0 < B)
    (hv : center u β e = A • a + B • b) (hw : center u β f = A • a - B • b)
    (hf : Active u β f) (hc : Controls u β (center u β e) (center u β f))
    (hP : P ≤ L) (hQ : Q ≤ L) (hPa : A ≤ cos P) (hQb : B ≤ cos Q) :
    min P (min Q ((P+Q-angle a b)/2)) ≤ radius u β e := by
  let r := min P (min Q ((P+Q-angle a b)/2))
  rcases le_or_gt r 0 with hr | hr
  · exact hr.trans (radius_nonneg _ _ _)
  have hrP : r ≤ P := min_le_left _ _
  have hrQ : r ≤ Q := (min_le_right _ _).trans (min_le_left _ _)
  have hrθ : r ≤ (P+Q-angle a b)/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨z,hz,hza,hzb,hzW⟩ := Four.joining_arc ha hb' (sub_nonneg.mpr hrP)
    (sub_nonneg.mpr hrQ) (by linarith) (by unfold L at hP hQ; linarith)
  have hadj (p) (hp : p ∈ openCap z r) : A ≤ ⟪a,p⟫ ∧ B ≤ ⟪b,p⟫ := by
    have hdist : angle p z < r := (angle_comm p z).trans_lt hp.2
    exact ⟨cap_dot ha hp.1 hP hPa (by linarith [angle_le_angle_add_angle p z a]),
      cap_dot hb' hp.1 hQ hQb (by linarith [angle_le_angle_add_angle p z b])⟩
  obtain ⟨x,hx,hxa,hxb⟩ := neighbor_witness ha hb' hA hB hv hw hf
  apply le_radius_of_fits hn (x := z)
  apply facet_fits hd hu hb hB' hz hr
  intro p hp
  refine ⟨hp.1,hc _ ?_ ?_ ?_ ?_⟩
  · rw [sub_add_cancel,hp.1]
  · refine (ball_iff_halfspace hp.1 (a := center u β e) ?_).mpr
      (opposite_cap ha hb' hA hB hv hx hxa hxb hz hzW hr hadj hp)
    rw [sub_neg_eq_add,two_smul]
  · refine (ball_iff_unit hp.1 hb' hB ?_).mpr (hadj p hp).2
    rw [hv,hw]; module
  · refine (ball_iff_unit hp.1 ha hA ?_).mpr (hadj p hp).1
    rw [hv,hw]; module

theorem paired_sum (hd : 2 ≤ d) (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hB' : ∑ i, β i < L)
    (ha : ‖a‖ = 1) (hb' : ‖b‖ = 1) (hA : 0 < A) (hB : 0 < B)
    (hv : center u β e = A • a + B • b) (hw : center u β f = A • a - B • b)
    (he : Active u β e) (hf : Active u β f) (hc : Controls u β (center u β e) (center u β f))
    (hP : P ≤ L) (hQ : Q ≤ L) (hPa : A ≤ cos P) (hQb : B ≤ cos Q) :
    P + Q - L ≤ radius u β e + radius u β f := by
  have h₁ := paired_radius hd hn hu hb hB' ha hb' hA hB hv hw hf hc hP hQ hPa hQb
  have hw' : center u β f = A • a + B • -b := by rw [hw,smul_neg,sub_eq_add_neg]
  have hv' : center u β e = A • a - B • -b := by rw [hv,smul_neg,sub_neg_eq_add]
  have h₂ := paired_radius hd hn hu hb hB' ha (by simpa using hb' : ‖-b‖ = 1)
    hA hB hw' hv' he hc.swap hP hQ hPa hQb
  rw [angle_neg_right] at h₂
  rw [min_le_iff, min_le_iff] at h₁ h₂
  have h₃ := radius_nonneg u β e
  have h₄ := radius_nonneg u β f
  unfold L at *
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;> linarith

end SphericalZones
