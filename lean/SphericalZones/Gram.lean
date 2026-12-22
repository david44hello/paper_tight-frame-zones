/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Plane
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The opposite ball in a configuration of two active pairs -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

variable {a b v p : Vec d} {A B c : ℝ}

theorem gram_le (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x : Vec d) :
    ⟪a,x⟫^2 + ⟪b,x⟫^2 - 2*⟪a,b⟫*⟪a,x⟫*⟪b,x⟫ ≤ (1-⟪a,b⟫^2)*‖x‖^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (a - ⟪a,b⟫ • b) (x - ⟪b,x⟫ • b)) 2
  rw [sq_abs, mul_pow, norm_sub_sq_real, norm_sub_sq_real] at h
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, ha, hb, mul_one, sq_abs, real_inner_self_eq_norm_sq,
    real_inner_comm b x] at h
  linarith only [h]

theorem gram_eq (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : x ∈ Submodule.span ℝ {a,b}) :
    ⟪a,x⟫^2 + ⟪b,x⟫^2 - 2*⟪a,b⟫*⟪a,x⟫*⟪b,x⟫ = (1-⟪a,b⟫^2)*‖x‖^2 := by
  obtain ⟨r,s,rfl⟩ := Submodule.mem_span_pair.mp h
  simp only [norm_add_sq_real, inner_add_right, real_inner_smul_right,real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, ha, hb, mul_one, sq_abs,
    real_inner_comm a b]
  ring

theorem combo_norm (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (A B : ℝ) :
    ‖A • a + B • b‖ ^ 2 = A^2 + B^2 + 2*⟪a,b⟫*A*B := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, ha, hb, mul_one, sq_abs,
    real_inner_smul_right,real_inner_smul_left]
  ring

/-- A point on the adjacent facet bounds the norm of the first center. -/
theorem gram_witness (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : 0 < ⟪a,b⟫)
    (hA : 0 < A) (hB : 0 < B) (hx : ‖x‖ = 1) (hxa : A ≤ ⟪a,x⟫) (hxb : ⟪b,x⟫ ≤ -B) :
    ‖A • a + B • b‖^2 ≤ 1 - ⟪a,b⟫^2 := by
  have hg := gram_le ha hb x
  rw [hx,one_pow,mul_one] at hg
  rw [combo_norm ha hb]
  have hb' : B ≤ -⟪b,x⟫ := by linarith
  have hm := mul_le_mul hxa hb' hB.le (hA.le.trans hxa)
  linarith only [hg,pow_le_pow_left₀ hA.le hxa 2,pow_le_pow_left₀ hB.le hb' 2,
    mul_le_mul_of_nonneg_left hm hc.le]

theorem gram_box {s t : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c)
    (hs : -c*B ≤ s) (ht : -c*A ≤ t) (hl : A*s+B*t ≤ 0) :
    s^2 + t^2 - 2*c*s*t ≤ c^2 * (A^2+B^2+2*c*A*B) := by
  have hs' : |s| ≤ c*B := by
    rw [abs_le]
    refine ⟨by linarith,le_of_mul_le_mul_left ?_ hA⟩
    linarith only [hl,mul_le_mul_of_nonneg_left ht hB.le]
  have ht' : |t| ≤ c*A := by
    rw [abs_le]
    refine ⟨by linarith,le_of_mul_le_mul_left ?_ hB⟩
    linarith only [hl,mul_le_mul_of_nonneg_left hs hA.le]
  have hm : -(s*t) ≤ c*B*(c*A) := (neg_le_abs (s*t)).trans (by
    rw [abs_mul]
    exact mul_le_mul hs' ht' (abs_nonneg t) (mul_pos hc hB).le)
  have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs' 2
  have ht2 := pow_le_pow_left₀ (abs_nonneg _) ht' 2
  rw [sq_abs] at hs2 ht2
  linarith only [hs2,ht2,mul_le_mul_of_nonneg_left hm hc.le]

/-- On the spanning circle the two adjacent constraints imply the opposite one.
Use y = p - v and compare its exact Gram value to the bound inside the box. -/
theorem opposite_plane (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < ⟪a,b⟫) (hv : v = A • a + B • b)
    (hw : ‖v‖^2 ≤ 1 - ⟪a,b⟫^2) (hp : ‖p‖ = 1) (hpW : p ∈ Submodule.span ℝ {a,b})
    (hpa : A ≤ ⟪a,p⟫) (hpb : B ≤ ⟪b,p⟫) : ‖v‖^2 ≤ ⟪v,p⟫ := by
  have hv2 : ‖v‖^2 = A^2+B^2+2*⟪a,b⟫*A*B := hv ▸ combo_norm ha hb A B
  have hD : 0 < 1 - ⟪a,b⟫^2 := by
    apply lt_of_lt_of_le _ hw
    rw [hv2]
    positivity
  have hvW : v ∈ Submodule.span ℝ {a,b} := Submodule.mem_span_pair.mpr ⟨A,B,hv.symm⟩
  by_contra! hbad
  have hy : 1 - ‖v‖^2 < ‖p - v‖^2 := by
    rw [norm_sub_sq_real, hp, real_inner_comm v p]
    linarith
  have hs : -⟪a,b⟫*B ≤ ⟪a,p - v⟫ := by
    rw [inner_sub_right,hv,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,ha]
    linarith
  have ht : -⟪a,b⟫*A ≤ ⟪b,p - v⟫ := by
    rw [inner_sub_right,hv,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hb,real_inner_comm a b]
    linarith
  have hl : A*⟪a,p - v⟫ + B*⟪b,p - v⟫ ≤ 0 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← hv,
      inner_sub_right,real_inner_self_eq_norm_sq]
    exact sub_nonpos.mpr hbad.le
  have hbox := gram_box hA hB hc hs ht hl
  rw [← hv2, gram_eq ha hb (Submodule.sub_mem _ hpW hvW)] at hbox
  linarith only [mul_lt_mul_of_pos_left hy hD, hbox,hw]

/-- A full cap satisfying the adjacent constraints satisfies the opposite
constraint too. For nonpositive cross term, simply add the two inequalities. -/
theorem opposite_cap {r : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hA : 0 < A) (hB : 0 < B) (hv : v = A • a + B • b)
    (hx : ‖x‖ = 1) (hxa : A ≤ ⟪a,x⟫) (hxb : ⟪b,x⟫ ≤ -B)
    (hz : ‖z‖ = 1) (hzW : z ∈ Submodule.span ℝ {a,b}) (hr : 0 < r)
    (hadj : ∀ p ∈ openCap z r, A ≤ ⟪a,p⟫ ∧ B ≤ ⟪b,p⟫)
    (hp : p ∈ openCap z r) : ‖v‖^2 ≤ ⟪v,p⟫ := by
  rcases le_or_gt ⟪a,b⟫ 0 with hc | hc
  · rw [hv,combo_norm ha hb,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left (hadj p hp).1 hA.le,
      mul_le_mul_of_nonneg_left (hadj p hp).2 hB.le,
      mul_nonpos_of_nonpos_of_nonneg hc (mul_pos hA hB).le]
  have hw := gram_witness ha hb hc hA hB hx hxa hxb
  have hc' : ⟪a,b⟫^2 < 1 := by
    have hv' : 0 < ‖A • a + B • b‖ ^ 2 := by rw [combo_norm ha hb]; positivity
    linarith
  rw [← hv] at hw
  obtain ⟨w,hwW,hw0,hzw⟩ := exists_plane_dir ha hb hc' (hA.trans_le (hadj z (cap_self hz hr)).1)
  have hvW : v ∈ Submodule.span ℝ {a,b} := Submodule.mem_span_pair.mpr ⟨A,B,hv.symm⟩
  refine cap_from_plane hz hzW hvW hwW hw0 hzw ?_ hp
  exact fun q hq hqW => opposite_plane ha hb hA hB hc hv hw hq.1 hqW (hadj q hq).1 (hadj q hq).2

end SphericalZones
