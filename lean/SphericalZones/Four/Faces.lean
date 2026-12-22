/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Signs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scaled faces of the ghost tetrahedron

The radial weights at the four ghosts give the inverse Gram matrix directly.
-/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b p : Fin 4 → ℝ} {i j : Fin 4}

theorem cos_pos_of_width {t : ℝ} (ht : 0 < t) (hl : t < L) : 0 < cos t :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hl⟩

theorem Selected.cos_pos (h : Selected v b) (i : Fin 4) : 0 < cos (b i) :=
  cos_pos_of_width (h.pos i) (h.ltL i)

theorem Selected.tan_pos (h : Selected v b) (i : Fin 4) : 0 < tan (b i) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (h.pos i) (h.ltL i)

def pole (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (i : Fin 4) : Vec d :=
  (cos (b i))⁻¹ • v i

def faceGram (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ⟪pole v b i, pole v b j⟫ - tan (b i) * tan (b j)

theorem faceGram_comm (v : Fin 4 → Vec d) (b : Fin 4 → ℝ) (i j : Fin 4) :
    faceGram v b i j = faceGram v b j i := by
  rw [faceGram, faceGram, real_inner_comm, mul_comm]

theorem Selected.faceGram_self (h : Selected v b) (i : Fin 4) :
    faceGram v b i i = 1 := by
  have hc := (h.cos_pos i).ne'
  rw [faceGram, pole, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h.unit i, Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq (b i)]

/-- Scaled positive dependence together with the four singleton contact systems. -/
structure Frame (v : Fin 4 → Vec d) (b p : Fin 4 → ℝ) where
  base : Circuit v b p
  c : Fin 4 → Vec d
  a : Fin 4 → Fin 4 → ℝ
  contact : ∀ i, Contact v b (singleMinus i) (c i) 0 (a i)
  omitted : ∀ i, a i i = 0
  support : ∀ i j, j ≠ i → 0 < a i j
  γ : Fin 4 → ℝ
  pos : ∀ i, 0 < γ i
  norm : ∑ i, γ i * tan (b i) = 1
  null : ∑ i, γ i • pole v b i = 0

theorem Circuit.frame (h : Circuit v b p) : Nonempty (Frame v b p) := by
  choose c a ha hzero hpos using h.face_contact
  let S := ∑ i, p i * sin (b i)
  have hs : 0 < S := Finset.sum_pos (fun i _ => mul_pos (h.weights i)
    (Real.sin_pos_of_pos_of_lt_pi (h.pos i)
      (by have hi := h.ltL i; unfold L at hi; linarith [Real.pi_pos]))) Finset.univ_nonempty
  let γ := fun i => p i * cos (b i) / S
  refine ⟨⟨h, c, a, ha, hzero, hpos, γ, fun i =>
    div_pos (mul_pos (h.weights i) (h.cos_pos i)) hs, ?_, ?_⟩⟩
  · calc
      _ = ∑ i, p i * sin (b i) / S := by
        apply Finset.sum_congr rfl
        intro i _
        unfold γ
        rw [Real.tan_eq_sin_div_cos]
        have hc := (h.cos_pos i).ne'
        field_simp
      _ = 1 := by rw [← Finset.sum_div]; exact div_self hs.ne'
  · calc
      _ = S⁻¹ • ∑ i, p i • v i := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        unfold pole γ
        rw [← mul_smul, ← mul_smul]
        congr 1
        have hc := (h.cos_pos i).ne'
        field_simp
      _ = 0 := by rw [h.relation, smul_zero]

namespace Frame
variable (F : Frame v b p)

def W (i j : Fin 4) : ℝ := F.γ i * (F.a i j * cos (b j))

@[simp] theorem diag (i : Fin 4) : F.W i i = 0 := by simp [W, F.omitted]

theorem off (hij : i ≠ j) : 0 < F.W i j :=
  mul_pos (F.pos i) (mul_pos (F.support i j hij.symm) (F.base.cos_pos j))

theorem unit (i : Fin 4) : ‖F.c i‖ = 1 := (F.contact i).fit.1

theorem face_eq (hij : i ≠ j) : ⟪pole v b j, F.c i⟫ = tan (b j) := by
  have ht := (F.contact i).tight F.base.unit (fun k => (F.base.pos k).le) le_rfl
    (F.support i j hij.symm).ne'
  simp only [oriented, singleMinus, decide_eq_true_eq, ite_eq_left hij.symm, add_zero] at ht
  rw [pole, real_inner_smul_left, ht, Real.tan_eq_sin_div_cos, div_eq_inv_mul]

theorem row_width (i : Fin 4) : ∑ j, F.W i j * tan (b j) = F.γ i := by
  calc
    _ = F.γ i * ∑ j, F.a i j * sin (b j + 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [W, add_zero, ← Real.tan_mul_cos (F.base.cos_pos j).ne']
      ring
    _ = _ := by rw [(F.contact i).sum, mul_one]

theorem row_pole (i : Fin 4) : ∑ j, F.W i j • pole v b j = F.γ i • F.c i := by
  rw [← (F.contact i).radial, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : j = i
  · simp [hij, F.omitted]
  · simp only [oriented, singleMinus, decide_eq_true_eq, ite_eq_left hij, pole, W]
    rw [← mul_smul, ← mul_smul]
    congr 1
    have hc := (F.base.cos_pos j).ne'
    field_simp

theorem gap (i j : Fin 4) :
    F.γ i * (⟪pole v b j, F.c i⟫ - tan (b j)) = if i = j then -1 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left (rfl : i = i)]
    have hsum : ∑ k, F.γ k * (⟪pole v b k, F.c i⟫ - tan (b k)) = -1 := by
      simp_rw [mul_sub, ← real_inner_smul_left]
      rw [Finset.sum_sub_distrib, ← sum_inner, F.null, inner_zero_left, F.norm, zero_sub]
    rw [Finset.sum_eq_single i] at hsum
    · exact hsum
    · intro k _ hki
      simp [F.face_eq hki.symm]
    · simp
  · rw [F.face_eq hij, sub_self, mul_zero, ite_eq_right hij]

/-- Testing a spatial expansion against a ghost vertex recovers its omitted
coefficient. -/
theorem reconstruct (i : Fin 4) {ξ : Fin 4 → ℝ} {X : Vec d}
    (he : ∑ j, ξ j • pole v b j = X) :
    F.γ i * ⟪X, F.c i⟫ = F.γ i * (∑ j, ξ j * tan (b j)) - ξ i := by
  have he' : ∑ j, ξ j * (F.γ i * (⟪pole v b j, F.c i⟫ - tan (b j))) = -ξ i := by
    simp_rw [F.gap i]
    simp [mul_ite]
  rw [← he, sum_inner]
  simp_rw [real_inner_smul_left]
  have conv (j) : ξ j * (F.γ i * (⟪pole v b j, F.c i⟫ - tan (b j))) =
      F.γ i * (ξ j * ⟪pole v b j, F.c i⟫) - F.γ i * (ξ j * tan (b j)) := by ring
  simp_rw [conv, Finset.sum_sub_distrib, ← Finset.mul_sum] at he'
  linarith

theorem weight_eq (i j : Fin 4) : F.W i j = F.γ i * F.γ j * (1 - ⟪F.c i, F.c j⟫) := by
  have he := F.reconstruct j (F.row_pole i)
  rw [F.row_width, real_inner_smul_left] at he
  linarith

theorem symm (i j : Fin 4) : F.W i j = F.W j i := by
  rw [F.weight_eq, F.weight_eq j, real_inner_comm, mul_comm (F.γ i)]

theorem inverse (i j : Fin 4) :
    ∑ k, F.W i k * faceGram v b k j = if i = j then -1 else 0 := by
  simp only [faceGram, mul_sub, ← real_inner_smul_left, Finset.sum_sub_distrib, ← sum_inner,
    F.row_pole]
  rw [real_inner_smul_left]
  have hh : ∑ k, F.W i k * (tan (b k) * tan (b j)) = F.γ i * tan (b j) := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, F.row_width]
  rw [hh, real_inner_comm, ← mul_sub]
  by_cases hij : i = j
  · subst j
    exact F.gap i i
  · rw [F.face_eq hij, sub_self, mul_zero, ite_eq_right hij]

end Frame
end SphericalZones.Four
