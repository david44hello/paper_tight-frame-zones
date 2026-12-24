/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Faces
public import SphericalZones.Four.Support
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Barycentric coordinates and the face equations -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

/-- Four unit vertices forming a tetrahedron around the origin in their
affine span, with the origin's barycentric coordinates. -/
structure Inscribed (c : Fin 4 → Vec d) (P : Fin 4 → ℝ) : Prop where
  unit : ∀ i, ‖c i‖ = 1
  independent : AffineIndependent ℝ c
  pos : ∀ i, 0 < P i
  sum : ∑ i, P i = 1
  origin : ∑ i, P i • c i = 0

variable {c : Fin 4 → Vec d} {P : Fin 4 → ℝ} {i j : Fin 4}

theorem Inscribed.half (h : Inscribed c P) (i : Fin 4) : P i < 1 / 2 := by
  have hne : ∃ j, j ≠ i ∧ c i + c j ≠ 0 := by
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨k, l, q⟩ := Quad.complete hj
    by_contra! hh
    have hkl := add_left_cancel ((hh k q.il).trans (hh l q.jl).symm)
    exact q.ij (h.independent.injective hkl)
  let f := fun j => P j * (1 + ⟪c i, c j⟫)
  have hsum : ∑ j, f j = 1 := by
    simp only [f, mul_add, mul_one, ← real_inner_smul_right,
      Finset.sum_add_distrib, h.sum, ← inner_sum, h.origin, inner_zero_right, add_zero]
  have he (j) : ‖c i + c j‖ ^ 2 = 2 * (1 + ⟪c i, c j⟫) := by
    rw [norm_add_sq_real, h.unit, h.unit]
    ring
  have hrest : 0 < ∑ j ∈ Finset.univ.erase i, f j := by
    apply Finset.sum_pos'
    · intro j _
      exact mul_nonneg (h.pos j).le (by linarith [he j, sq_nonneg ‖c i + c j‖])
    · obtain ⟨j, hj, hne'⟩ := hne
      refine ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, mul_pos (h.pos j) ?_⟩
      linarith [he j, sq_pos_of_pos (norm_pos_iff.mpr hne')]
  have hi : f i = 2 * P i := by
    rw [show f i = P i * (1 + ⟪c i, c i⟫) from rfl, real_inner_self_eq_norm_sq, h.unit]
    ring
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hi] at hsum
  linarith

def faceWeight (c : Fin 4 → Vec d) (P : Fin 4 → ℝ) (i j : Fin 4) :=
  P j * (1 - ⟪c i, c j⟫)

theorem Inscribed.face_weight_sum (h : Inscribed c P) (i : Fin 4) :
    ∑ j, faceWeight c P i j = 1 := by
  simp only [faceWeight, mul_sub, mul_one, ← real_inner_smul_right,
    Finset.sum_sub_distrib, h.sum, ← inner_sum, h.origin, inner_zero_right, sub_zero]

theorem Inscribed.weight_diag (h : Inscribed c P) (i : Fin 4) :
    faceWeight c P i i = 0 := by simp [faceWeight, h.unit]

theorem Inscribed.weight_pos (h : Inscribed c P) (hij : i ≠ j) : 0 < faceWeight c P i j := by
  have hne := sub_ne_zero.mpr (h.independent.injective.ne hij)
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [norm_sub_sq_real, h.unit, h.unit] at hp
  exact mul_pos (h.pos _) (by linarith)

variable {v : Fin 4 → Vec d} {b p : Fin 4 → ℝ}

def faceNormal (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (i : Fin 4) :=
  (sin (b i))⁻¹ • v i

namespace Frame
variable (F : Frame v b p)

def bary (i : Fin 4) := F.γ i * tan (b i)

theorem bary_pos (i : Fin 4) : 0 < F.bary i := mul_pos (F.pos i) (F.base.tan_pos i)

theorem bary_pole (i : Fin 4) :
    F.bary i • faceNormal v b i = F.γ i • pole v b i := by
  unfold bary pole faceNormal
  rw [Real.tan_eq_sin_div_cos, ← mul_smul, ← mul_smul]
  congr 1
  have hc := (F.base.cos_pos i).ne'
  have hs := (Real.sin_pos_of_pos_of_lt_pi (F.base.pos i)
    (by have hl := F.base.ltL i; unfold L at hl; linarith [Real.pi_pos])).ne'
  field_simp

theorem bary_null : ∑ i, F.bary i • faceNormal v b i = 0 := by
  simp_rw [F.bary_pole, F.null]

theorem bary_incidence (i j : Fin 4) :
    F.bary j * ⟪faceNormal v b j, F.c i⟫ = F.bary j - if i = j then 1 else 0 := by
  rw [← real_inner_smul_left, F.bary_pole, real_inner_smul_left, bary]
  by_cases hij : i = j
  · subst j
    have hh := F.gap i i
    simp at hh ⊢
    linarith
  · rw [F.face_eq hij, ite_eq_right hij, sub_zero]

theorem face_equations (i j : Fin 4) :
    ⟪faceNormal v b j, F.c i⟫ = 1 - (if i = j then 1 else 0) / F.bary j := by
  apply mul_left_cancel₀ (F.bary_pos j).ne'
  rw [F.bary_incidence, mul_sub, mul_one, mul_div_cancel₀ _ (F.bary_pos j).ne']

theorem bary_origin : ∑ i, F.bary i • F.c i = 0 := by
  calc
    _ = ∑ i, ∑ j, (tan (b i) * F.W j i) • pole v b j := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [F.symm _ i, mul_smul, ← Finset.smul_sum, F.row_pole, bary, mul_comm (F.γ i)]
      rw [mul_smul, smul_comm]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Eq.trans _ F.null
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [mul_comm (tan _) _, ← Finset.sum_smul, F.row_width]

theorem affine : AffineIndependent ℝ F.c := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs i
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hs
  have hz : F.bary i * ⟪faceNormal v b i, ∑ j, w j • F.c j⟫ = 0 := by simp [hs]
  rw [inner_sum, Finset.mul_sum] at hz
  have he (j) : F.bary i * ⟪faceNormal v b i, w j • F.c j⟫ =
      w j * (F.bary i - if j = i then 1 else 0) := by
    rw [real_inner_smul_right, mul_left_comm, F.bary_incidence]
  simp_rw [he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw] at hz
  simpa [mul_ite] using hz

theorem inscribed : Inscribed F.c F.bary :=
  ⟨F.unit, F.affine, F.bary_pos, F.norm, F.bary_origin⟩

theorem vertex_expansion (i : Fin 4) :
    ∑ j, faceWeight F.c F.bary i j • faceNormal v b j = F.c i := by
  apply smul_right_injective (Vec d) (F.pos i).ne'
  dsimp only
  rw [Finset.smul_sum, ← F.row_pole]
  apply Finset.sum_congr rfl
  intro j _
  rw [faceWeight, mul_comm (F.bary j), mul_smul, F.bary_pole, F.weight_eq]
  rw [mul_right_comm, mul_smul, mul_smul]

theorem negative_slack (i : Fin 4) : sin (b i) < ⟪-v i, F.c i⟫ := by
  have hp := F.bary_pos i
  have hlt := F.inscribed.half i
  have hs := Real.sin_pos_of_pos_of_lt_pi (F.base.pos i)
    (by have hl := F.base.ltL i; unfold L at hl; linarith [Real.pi_pos])
  have he := F.bary_incidence i i
  rw [ite_eq_left (rfl : i = i), faceNormal, real_inner_smul_left, ← div_eq_inv_mul,
    ← mul_div_assoc, div_eq_iff hs.ne'] at he
  rw [inner_neg_left]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith [mul_lt_mul_of_pos_right hlt hs]

end Frame
end SphericalZones.Four
