/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Tetra
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The tetrahedral split signs and an explicit realization -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

namespace Tetra
open Four
variable {v : Fin 4 → Vec d} {i j k l : Fin 4}

theorem Regular.edge (h : Regular v) (q : Quad i j k l) : ‖v i + v j‖ = 2*c := by
  have hnorm := norm_add_sq_real (v i) (v j)
  rw [h.unit,h.unit,h.dot i j q.ij] at hnorm
  nlinarith [c_sq,c_pos,norm_nonneg (v i + v j)]

theorem Regular.quad_inner (h : Regular v) (q : Quad i j k l) (m : Fin 4) :
    ⟪oriented v (splitSign k l) m,v i + v j⟫ = 2/3 := by
  rcases q.exhaust m with rfl|rfl|rfl|rfl
  · simp [oriented,splitSign,q.ik,q.il,inner_add_right,h.unit,h.dot _ _ q.ij]
    norm_num
  · simp [oriented,splitSign,q.jk,q.jl,inner_add_right,h.unit,h.dot _ _ q.ij.symm]
    norm_num
  · simp [oriented,splitSign,inner_add_right,h.dot _ _ q.ik.symm,h.dot _ _ q.jk.symm]
    norm_num
  · simp [oriented,splitSign,inner_add_right,h.dot _ _ q.il.symm,h.dot _ _ q.jl.symm]
    norm_num

theorem Regular.quad_fit (h : Regular v) (q : Quad i j k l) :
    Fits v 0 (splitSign k l) (normalize (v i + v j)) quad := by
  have hp : 0 < ‖v i + v j‖ := by rw [h.edge q]; linarith [c_pos]
  refine fits_of_inner h.unit (norm_normalize (norm_pos_iff.mp hp))
    (fun _ => by simpa using And.intro quad_pos.le quad_le) ?_
  intro m
  rw [Pi.zero_apply,zero_add,sin_quad,NormedSpace.normalize,real_inner_smul_right,
    h.quad_inner q,le_inv_mul_iff₀ hp,h.edge q]
  linarith [c_sq]

theorem Regular.quadrilateral (h : Regular v) (q : Quad i j k l) :
    radius v 0 (splitSign k l) = quad := by
  refine le_antisymm ?_ (le_radius_of_fits (by decide) (h.quad_fit q))
  apply average_bound h.unit quad_pos.le quad_le
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
  have hsum : ∑ m, oriented v (splitSign k l) m = (2:ℝ) • (v i + v j) := by
    have hz := h.sum_zero
    rw [q.sum] at hz
    rw [q.sum]
    simp only [oriented,splitSign,decide_eq_true_eq,q.ik,q.il,q.jk,q.jl,ne_eq,not_true_eq_false,
      not_false_eq_true, true_and, false_and, and_false, ite_true, ite_false]
    rw [show v l = -(v i + v j + v k) from eq_neg_of_add_eq_zero_left (by rw [add_comm,hz])]
    rw [two_smul]
    abel
  rw [hsum,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),h.edge q,sin_quad]
  norm_num
  linarith

def corners : Fin 4 → Vec 3 :=
  ![!₂[1,1,1],!₂[1,-1,-1],!₂[-1,1,-1],!₂[-1,-1,1]]

/-- A regular tetrahedron on the unit sphere in three-dimensional space. -/
def poles (i : Fin 4) : Vec 3 := c • corners i

theorem poles_regular : Regular poles := by
  have hc (i j : Fin 4) : ⟪corners i,corners j⟫ = if i = j then 3 else -1 := by
    fin_cases i <;> fin_cases j <;>
      simp only [EuclideanSpace.inner_eq_star_dotProduct] <;>
      norm_num [corners,dotProduct,Fin.sum_univ_succ]
  have h (i j : Fin 4) : ⟪poles i,poles j⟫ = if i = j then 1 else -(1/3) := by
    rw [poles,poles,real_inner_smul_left,real_inner_smul_right,hc,← mul_assoc,← sq,c_sq]
    split <;> norm_num
  constructor
  · intro i
    have hh := h i i
    simp only [ite_true,real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (poles i)]
  · exact fun i j hij => by simpa [hij] using h i j

end Tetra
end SphericalZones
