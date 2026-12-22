/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Cells
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith

/-! # Angular clearance and inscribed spherical balls -/
@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e : Signs n}
  {x y v : Vec d} {r b : ℝ}

theorem angle_side_iff (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (hb : 0 ≤ b) (hL : b ≤ L) :
    sin b < ⟪v, x⟫ ↔ angle x v + b < L := by
  have h1 : angle x v ∈ Icc (0 : ℝ) π := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have h2 : L - b ∈ Icc (0 : ℝ) π :=
    ⟨sub_nonneg.mpr hL, by unfold L; linarith [Real.pi_pos]⟩
  rw [← lt_sub_iff_add_lt, ← Real.strictAntiOn_cos.lt_iff_gt h2 h1,
    real_inner_comm x v, inner_eq_cos_angle_of_norm_eq_one hx hv]
  simp [L, Real.cos_pi_div_two_sub]

private theorem orthogonal_unit (hd : 2 ≤ d) (hv : ‖v‖ = 1) :
    ∃ y : Vec d, ‖y‖ = 1 ∧ ⟪v,y⟫ = 0 := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by simp [hv])
  let _ : Fact (Module.finrank ℝ (Vec d) = d - 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hdim : 0 < Module.finrank ℝ (Submodule.span ℝ {v})ᗮ := by
    rw [Submodule.finrank_orthogonal_span_singleton (n := d - 1) hv0]
    omega
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
  have hw0 : (w : Vec d) ≠ 0 := fun h => hw (Subtype.ext h)
  exact ⟨normalize (w : Vec d), norm_normalize hw0,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (Submodule.smul_mem _ _ w.property)⟩

/-- Resolve a unit vector into the pole and a perpendicular meridian, even at a pole. -/
theorem unit_decomposition (hd : 2 ≤ d) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) :
    ∃ y : Vec d, ‖y‖ = 1 ∧ ⟪v,y⟫ = 0 ∧
      x = cos (angle x v) • v + sin (angle x v) • y := by
  let θ := angle x v
  let w := x - cos θ • v
  have horth : ⟪v,w⟫ = 0 := by
    rw [show w = x - cos θ • v from rfl, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv, real_inner_comm x v, inner_eq_cos_angle_of_norm_eq_one hx hv]
    simp [θ]
  have hw : ‖w‖ = sin θ := by
    have he : x = cos θ • v + w := by simp [w]
    have hn := congrArg (fun z : Vec d => ‖z‖ ^ 2) he
    rw [hx, norm_add_sq_real, norm_smul, hv, real_inner_smul_left, horth,
      Real.norm_eq_abs, mul_one, sq_abs] at hn
    have hp : 0 ≤ sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
      (angle_nonneg _ _) (angle_le_pi _ _)
    nlinarith [Real.sin_sq_add_cos_sq θ, norm_nonneg w]
  suffices ∃ y : Vec d, ‖y‖ = 1 ∧ ⟪v,y⟫ = 0 ∧ sin θ • y = w by
    obtain ⟨y, hy, hperp, he⟩ := this
    refine ⟨y, hy, hperp, ?_⟩
    change x = cos θ • v + sin θ • y
    rw [he]
    simp [w]
  rw [← hw]
  by_cases hw0 : w = 0
  · obtain ⟨y,hy,ho⟩ := orthogonal_unit hd hv
    exact ⟨y,hy,ho,by simp [hw0]⟩
  · exact ⟨normalize w, norm_normalize hw0, by
      rw [NormedSpace.normalize, real_inner_smul_right, horth, mul_zero], norm_smul_normalize w⟩

/-- Extend the meridian to angular distance a from the pole. -/
theorem extend_meridian (hd : 2 ≤ d) (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    {a : ℝ} (ha : angle x v ≤ a) (hap : a ≤ π) :
    ∃ z : Vec d, ‖z‖ = 1 ∧ ⟪v,z⟫ = cos a ∧ angle x z = a - angle x v := by
  obtain ⟨y,hy,ho,he⟩ := unit_decomposition hd hx hv
  let z := cos a • v + sin a • y
  have hz : ‖z‖ = 1 := by
    have hs : ‖z‖ ^ 2 = 1 := by
      unfold z
      rw [norm_add_sq_real, norm_smul, norm_smul, hv, hy, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, ho]
      linarith [Real.sin_sq_add_cos_sq a]
    nlinarith [norm_nonneg z]
  have hvz : ⟪v,z⟫ = cos a := by
    simp [z, inner_add_right, real_inner_smul_right, hv, ho]
  have hyz : ⟪y,z⟫ = sin a := by
    have hyo : ⟪y,v⟫ = 0 := by rw [real_inner_comm, ho]
    simp [z, inner_add_right, real_inner_smul_right, hy, hyo]
  refine ⟨z,hz,hvz,?_⟩
  apply Real.strictAntiOn_cos.injOn ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨sub_nonneg.mpr ha, sub_le_self _ (angle_nonneg x v) |>.trans hap⟩
  rw [← inner_eq_cos_angle_of_norm_eq_one hx hz, Real.cos_sub]
  conv_lhs => rw [he, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvz, hyz]
  ring

theorem cap_fits_iff (hd : 2 ≤ d) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) (hx : ‖x‖ = 1) (hr : 0 < r) :
    openCap x r ⊆ cell u β e ↔ Fits u β e x r := by
  constructor
  · intro h
    have hself : x ∈ openCap x r :=
      ⟨hx, by rwa [angle_self (norm_ne_zero_iff.mp (by simp [hx]) : x ≠ 0)]⟩
    refine ⟨hx, fun i => ?_⟩
    have hv := oriented_unit hu e i
    have hθ := (angle_side_iff hx hv (hb i) (hL i)).mp ((h hself).2 i)
    have hlim : L - β i ≤ π := by unfold L; linarith [Real.pi_pos, hb i]
    obtain ⟨z,hz,hvz,hdist⟩ := extend_meridian hd hx hv (lt_sub_iff_add_lt.mpr hθ).le hlim
    by_contra! hbig
    have hh := (h (show z ∈ openCap x r from ⟨hz,by linarith⟩)).2 i
    rw [hvz, L, cos_pi_div_two_sub] at hh
    exact (lt_irrefl _) hh
  · rintro ⟨_,h⟩ z ⟨hz,hz'⟩
    refine ⟨hz, fun i => (angle_side_iff hz (oriented_unit hu e i) (hb i) (hL i)).mpr ?_⟩
    linarith [h i, angle_le_angle_add_angle z x (oriented u e i), angle_comm z x]

end SphericalZones
