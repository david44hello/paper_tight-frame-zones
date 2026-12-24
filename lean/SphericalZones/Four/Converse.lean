/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Barycentric
public import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering the four ghost signs from an inscribed tetrahedron -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

open NormedSpace Filter Topology
namespace Inscribed
variable {c : Fin 4 → Vec 3} {P : Fin 4 → ℝ} (h : Inscribed c P)

/-- The affine coordinate functions give the normals of the opposite faces. -/
def basis (h : Inscribed c P) : AffineBasis (Fin 4) ℝ (Vec 3) :=
  ⟨c, h.independent, h.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [Vec])⟩

theorem coord_origin (i : Fin 4) : h.basis.coord i 0 = P i := by
  have he := h.basis.coord_apply_combination_of_mem (Finset.mem_univ i) h.sum
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h.sum] at he
  change h.basis.coord i (∑ j, P j • c j) = P i at he
  rwa [h.origin] at he

def normal (i : Fin 4) : Vec 3 :=
  (-(P i)⁻¹) • (InnerProductSpace.toDual ℝ (Vec 3)).symm
    (LinearMap.toContinuousLinearMap (h.basis.coord i).linear)

theorem normal_inner (i j : Fin 4) :
    ⟪h.normal i, c j⟫ = 1 - (if i = j then 1 else 0) / P i := by
  have he := (h.basis.coord i).linear_apply_vsub (h.basis j) 0
  rw [h.basis.coord_apply, h.coord_origin] at he
  simp only [vsub_eq_sub, sub_zero] at he
  rw [normal, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  change -(P i)⁻¹ * (h.basis.coord i).linear (h.basis j) = _
  rw [he]
  have hp := (h.pos i).ne'
  field_simp
  ring

theorem normal_neg (i : Fin 4) : ⟪h.normal i, c i⟫ < -1 := by
  rw [h.normal_inner, ite_eq_left (rfl : i = i)]
  have hlt : 2 < 1 / P i := (lt_div_iff₀ (h.pos i)).mpr (by linarith [h.half i])
  linarith

theorem normal_large (i : Fin 4) : 1 < ‖h.normal i‖ := by
  have he := real_inner_le_norm (h.normal i) (-c i)
  rw [inner_neg_right, norm_neg, h.unit, mul_one] at he
  linarith [h.normal_neg i]

include h in
theorem test_vertices {x y : Vec 3} (he : ∀ i, ⟪x, c i⟫ = ⟪y, c i⟫) : x = y := by
  have hh : ⟪x - y, x - y⟫ = 0 := by
    let f := fun i => h.basis.coord i (x - y)
    have hsum : ∑ i, f i • c i = x - y := h.basis.linear_combination_coord_eq_self (x - y)
    calc
      _ = ⟪x - y, ∑ i, f i • c i⟫ := by rw [hsum]
      _ = 0 := by simp [inner_sum, real_inner_smul_right, inner_sub_left, he]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

theorem normal_expansion {w : Fin 4 → ℝ} (hw : ∑ i, w i = 1) (j : Fin 4) :
    ⟪∑ i, w i • h.normal i, c j⟫ = 1 - w j / P j := by
  rw [sum_inner]
  simp_rw [real_inner_smul_left, h.normal_inner, mul_sub, mul_one, Finset.sum_sub_distrib, hw]
  rw [Finset.sum_eq_single j]
  · simp [div_eq_mul_inv]
  · intro i _ hij
    simp [hij]
  · simp

theorem normal_null : ∑ i, P i • h.normal i = 0 := by
  apply h.test_vertices
  intro j
  rw [h.normal_expansion h.sum, div_self (h.pos j).ne', sub_self, inner_zero_left]

theorem reconstruct (i : Fin 4) : ∑ j, faceWeight c P i j • h.normal j = c i := by
  apply h.test_vertices
  intro j
  rw [h.normal_expansion (h.face_weight_sum i), faceWeight, mul_div_cancel_left₀ _ (h.pos j).ne',
    sub_sub_cancel]

def direction (i : Fin 4) := normalize (h.normal i)
def halfWidth (i : Fin 4) := arcsin ‖h.normal i‖⁻¹

theorem direction_unit (i : Fin 4) : ‖h.direction i‖ = 1 :=
  norm_normalize_eq_one_iff.mpr (norm_ne_zero_iff.mp (by linarith [h.normal_large i]))

theorem width (i : Fin 4) : h.halfWidth i ∈ Ioo (0 : ℝ) L :=
  ⟨arcsin_pos.mpr (inv_pos.mpr (by linarith [h.normal_large i])),
    arcsin_lt_pi_div_two.mpr (inv_lt_one_of_one_lt₀ (h.normal_large i))⟩

theorem width_sin (i : Fin 4) : sin (h.halfWidth i) = ‖h.normal i‖⁻¹ :=
  Real.sin_arcsin (by have hpos := inv_pos.mpr (zero_lt_one.trans (h.normal_large i)); linarith)
    (inv_lt_one_of_one_lt₀ (h.normal_large i)).le

theorem direction_inner (i j : Fin 4) :
    ⟪h.direction i, c j⟫ = sin (h.halfWidth i) * ⟪h.normal i, c j⟫ := by
  rw [direction, NormedSpace.normalize, real_inner_smul_left, h.width_sin]

theorem singleton_fit (i : Fin 4) : Fits h.direction h.halfWidth (singleMinus i) (c i) 0 := by
  apply fits_of_inner h.direction_unit (h.unit i) (fun j => by simpa using (show h.halfWidth j ∈ Icc (0 : ℝ) L from ⟨(h.width j).1.le, (h.width j).2.le⟩))
  intro j
  rw [add_zero]
  by_cases he : j = i
  · subst j
    simp only [oriented, singleMinus, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ite_false, inner_neg_left, h.direction_inner]
    have hp : 0 < sin (h.halfWidth i) := by
      rw [h.width_sin]
      exact inv_pos.mpr (zero_lt_one.trans (h.normal_large i))
    linarith [mul_lt_mul_of_pos_left (h.normal_neg i) hp]
  · simp [oriented, singleMinus, he, h.direction_inner, h.normal_inner]

theorem singleton_contact (i : Fin 4) :
    Contact h.direction h.halfWidth (singleMinus i) (c i) 0
      (fun j => faceWeight c P i j * ‖h.normal j‖) := by
  refine ⟨h.singleton_fit i, ?_, ?_, ?_⟩
  · intro j
    apply mul_nonneg _ (norm_nonneg _)
    by_cases hij : i = j
    · subst j
      exact (h.weight_diag i).ge
    · exact (h.weight_pos hij).le
  · apply Eq.trans _ (h.face_weight_sum i)
    apply Finset.sum_congr rfl
    intro j _
    rw [add_zero, h.width_sin, mul_assoc,
      mul_inv_cancel₀ (zero_lt_one.trans (h.normal_large j)).ne', mul_one]
  · apply Eq.trans _ (h.reconstruct i)
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · simp [hji, h.weight_diag]
    · simp [oriented, singleMinus, hji, direction, mul_smul, norm_smul_normalize]

theorem singleton_ghost (i : Fin 4) : Ghost h.direction h.halfWidth (singleMinus i) := by
  refine ⟨⟨c i, h.singleton_fit i⟩, le_antisymm ?_ (radius_nonneg _ _ _)⟩
  apply radius_le_of_forall le_rfl
  intro x r _ hx
  exact (h.singleton_contact i).bound_on_support h.direction_unit (fun j => (h.width j).1.le)
    le_rfl hx.1 fun j _ => hx.2 j

theorem all_plus_infeasible : ¬Feasible h.direction h.halfWidth allPlus := by
  rintro ⟨x, hx⟩
  have hle (i) : 1 ≤ ⟪h.normal i, x⟫ := by
    have hi := fit_inner h.direction_unit (fun j => (h.width j).1.le) le_rfl hx i
    simp only [oriented, allPlus, ite_true, add_zero, h.width_sin, direction,
      NormedSpace.normalize, real_inner_smul_left] at hi
    exact (le_mul_iff_one_le_right (inv_pos.mpr (zero_lt_one.trans (h.normal_large i)))).mp hi
  have hh : ∑ i, P i ≤ ⟪∑ i, P i • h.normal i, x⟫ := by
    rw [sum_inner]
    apply Finset.sum_le_sum
    intro i _
    rw [real_inner_smul_left]
    exact le_mul_of_one_le_right (h.pos i).le (hle i)
  rw [h.sum, h.normal_null, inner_zero_left] at hh
  exact zero_lt_one.not_ge hh

theorem recovered_normal (i : Fin 4) :
    faceNormal h.direction h.halfWidth i = h.normal i := by
  rw [faceNormal, h.width_sin, inv_inv, direction, norm_smul_normalize]

include h in
/-- Any inscribed tetrahedron with positive barycentric coordinates for
the origin defines four unit poles and positive half-widths. The four
singleton signs are ghosts with the given vertices as their centers. -/
theorem converse :
    ∃ (v : Fin 4 → Vec 3) (b : Fin 4 → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, b i ∈ Ioo (0 : ℝ) L) ∧
      (∀ i j, ⟪faceNormal v b i, c j⟫ = 1 - (if i = j then 1 else 0) / P i) ∧
      (∀ i, ∑ j, faceWeight c P i j • faceNormal v b j = c i) ∧
      (∀ i, Fits v b (singleMinus i) (c i) 0 ∧ Ghost v b (singleMinus i)) ∧
      ¬Feasible v b allPlus := by
  refine ⟨h.direction, h.halfWidth, h.direction_unit, h.width, ?_, ?_,
    fun i => ⟨h.singleton_fit i, h.singleton_ghost i⟩, h.all_plus_infeasible⟩
  · intro i j
    rw [h.recovered_normal, h.normal_inner]
  · intro i
    simp_rw [h.recovered_normal, h.reconstruct]

end Inscribed
end SphericalZones.Four
