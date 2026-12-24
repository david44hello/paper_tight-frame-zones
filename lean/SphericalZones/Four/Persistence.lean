/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Converse
public import SphericalZones.TetraQuad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # All three quadrilateral pairs persist in the tetrahedral construction -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real NormedSpace
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ} {c v : Fin 4 → Vec d} {P b : Fin 4 → ℝ} {i j k l : Fin 4}

namespace Inscribed

/-- Positive multiples of distinct unit vertices give strict triangle inequality. -/
theorem weighted_edge_lt (h : Inscribed c P) (hkl : k ≠ l) :
    ‖P k • c k + P l • c l‖ < P k + P l := by
  have hp := mul_pos (h.pos k) (h.weight_pos hkl)
  unfold faceWeight at hp
  have hs : ‖P k • c k + P l • c l‖ ^ 2 < (P k + P l) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, h.unit, h.unit, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (h.pos k), abs_of_pos (h.pos l)]
    linarith only [hp]
  exact lt_of_pow_lt_pow_left₀ 2 (add_pos (h.pos k) (h.pos l)).le hs

/-- The two weighted edges of an opposite pair are negatives of one another.
Normalizing the second gives strict clearance on both sides, even when the
two pairs of barycentric coordinates have the same sum. -/
theorem split_live_of_faces (h : Inscribed c P) (q : Quad i j k l)
    (hu : ∀ m, ‖v m‖ = 1) (hb : ∀ m, 0 < b m) (hL : ∀ m, b m ≤ L)
    (he : ∀ m n, ⟪faceNormal v b m, c n⟫ = 1 - (if m = n then 1 else 0) / P m) :
    0 < radius v b (splitSign k l) := by
  let y := P k • c k + P l • c l
  have hy : y = -(P i • c i + P j • c j) := by
    have hz := h.origin
    rw [q.sum, add_assoc (P i • c i + P j • c j)] at hz
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
  have hpos (m) (hmk : m ≠ k) (hml : m ≠ l) :
      ⟪faceNormal v b m, y⟫ = P k + P l := by
    simp [y, inner_add_right, real_inner_smul_right, he, hmk, hml]
  have hneg (m) (hmi : m ≠ i) (hmj : m ≠ j) :
      -⟪faceNormal v b m, y⟫ = P i + P j := by
    rw [hy]
    simp [inner_add_right, real_inner_smul_right, he, hmi, hmj]
  have hy₀ : y ≠ 0 := by
    intro hz
    have hi := hpos i q.ik q.il
    rw [hz, inner_zero_right] at hi
    exact (add_pos (h.pos k) (h.pos l)).ne' hi.symm
  have h₁ : ‖y‖ < P k + P l := h.weighted_edge_lt q.kl
  have h₂ : ‖y‖ < P i + P j := by rw [hy, norm_neg]; exact h.weighted_edge_lt q.ij
  have hside (m : Fin 4) :
      ‖y‖ < (sin (b m))⁻¹ * ⟪oriented v (splitSign k l) m, y⟫ := by
    have hplus (a) (hak : a ≠ k) (hal : a ≠ l) :
        ‖y‖ < (sin (b a))⁻¹ * ⟪v a, y⟫ := by
      rw [← real_inner_smul_left]
      exact h₁.trans_eq (hpos a hak hal).symm
    have hminus (a) (hai : a ≠ i) (haj : a ≠ j) :
        ‖y‖ < (sin (b a))⁻¹ * ⟪-v a, y⟫ := by
      rw [inner_neg_left, mul_neg, ← real_inner_smul_left]
      exact h₂.trans_eq (hneg a hai haj).symm
    rcases q.exhaust m with rfl | rfl | rfl | rfl
    · simpa [oriented, splitSign, q.ik, q.il] using hplus _ q.ik q.il
    · simpa [oriented, splitSign, q.jk, q.jl] using hplus _ q.jk q.jl
    · simpa [oriented, splitSign] using hminus _ q.ik.symm q.jk.symm
    · simpa [oriented, splitSign] using hminus _ q.il.symm q.jl.symm
  apply (radius_pos_iff_cell (by decide) hu (fun m => (hb m).le) hL).mpr
  refine ⟨normalize y, norm_normalize hy₀, fun m => ?_⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi (hb m)
    (by have hl := hL m; unfold L at hl; linarith [Real.pi_pos])
  rw [NormedSpace.normalize, real_inner_smul_right, lt_inv_mul_iff₀ (norm_pos_iff.mpr hy₀),
    mul_comm]
  exact (lt_inv_mul_iff₀ hs).mp (hside m)

/-- The face normals constructed from any inscribed tetrahedron yield
positive radii on every two-against-two split. -/
theorem split_live {c : Fin 4 → Vec 3} (h : Inscribed c P) (q : Quad i j k l) :
    0 < radius h.direction h.halfWidth (splitSign k l) := by
  apply h.split_live_of_faces q h.direction_unit (fun m => (h.width m).1)
    (fun m => (h.width m).2.le)
  intro m n
  rw [h.recovered_normal, h.normal_inner]

/-- The regular tetrahedron has equal origin weights. -/
theorem of_regular (h : Tetra.Regular c) : Inscribed c (fun _ => 1 / 4) := by
  refine ⟨h.unit, ?_, fun _ => by norm_num, by norm_num, ?_⟩
  · rw [affineIndependent_iff_of_fintype]
    intro w hw hs j
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hs
    have hz : ⟪∑ i, w i • c i, c j⟫ = 0 := by rw [hs, inner_zero_left]
    rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      real_inner_smul_left, real_inner_self_eq_norm_sq, h.unit] at hz
    have he : ∑ i ∈ Finset.univ.erase j, ⟪w i • c i, c j⟫ =
        (∑ i ∈ Finset.univ.erase j, w i) * (-(1/3)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_smul_left, h.dot _ _ (Finset.mem_erase.mp hi).1]
    rw [he, Finset.sum_erase_eq_sub (Finset.mem_univ _), hw] at hz
    linarith
  · rw [← Finset.smul_sum, h.sum_zero, smul_zero]

theorem regular_witness : Inscribed Tetra.poles (fun _ => 1 / 4) :=
  of_regular Tetra.poles_regular

end Inscribed
end SphericalZones.Four
