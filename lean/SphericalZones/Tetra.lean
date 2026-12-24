/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Signs
public import SphericalZones.Bridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # The triangle and quadrilateral clearances of a regular tetrahedron -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

namespace Tetra
open Four

def c : ℝ := 1 / √3
def tri : ℝ := arcsin (1/3)
def quad : ℝ := arcsin c

theorem c_pos : 0 < c := by unfold c; positivity
theorem c_sq : c ^ 2 = 1/3 := by
  unfold c
  rw [div_pow,Real.sq_sqrt (by norm_num),one_pow]

theorem c_lt_one : c < 1 := by nlinarith [c_sq]
theorem third_lt_c : 1/3 < c := by nlinarith [c_pos,c_sq]
theorem tri_pos : 0 < tri := Real.arcsin_pos.mpr (by norm_num)
theorem quad_pos : 0 < quad := Real.arcsin_pos.mpr c_pos
theorem tri_le : tri ≤ L := Real.arcsin_le_pi_div_two _
theorem quad_le : quad ≤ L := Real.arcsin_le_pi_div_two _
theorem sin_tri : sin tri = 1/3 := Real.sin_arcsin (by norm_num) (by norm_num)
theorem sin_quad : sin quad = c := Real.sin_arcsin (by linarith [c_pos]) c_lt_one.le

theorem tri_lt_quad : tri < quad := by
  apply (Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [tri_pos,pi_pos],tri_le⟩
    ⟨by linarith [quad_pos,pi_pos],quad_le⟩).mp
  rw [sin_tri,sin_quad]
  exact third_lt_c

theorem angle_identity : tri + 2*quad = L := by
  have h₁ : 2*quad ∈ Icc (0:ℝ) π := by
    have h := quad_le
    unfold L at h
    constructor <;> linarith [quad_pos]
  have h₂ : L-tri ∈ Icc (0:ℝ) π :=
    ⟨sub_nonneg.mpr tri_le,by unfold L; linarith [tri_pos,pi_pos]⟩
  have h : 2*quad = L-tri := by
    apply Real.strictAntiOn_cos.injOn h₁ h₂
    rw [Real.cos_two_mul_eq_one_sub,sin_quad,c_sq,L,cos_pi_div_two_sub,sin_tri]
    norm_num
  linarith

structure Regular (v : Fin 4 → Vec d) : Prop where
  unit : ∀ i, ‖v i‖ = 1
  dot : ∀ i j, i ≠ j → ⟪v i,v j⟫ = -(1/3)

variable {v : Fin 4 → Vec d} {s : Signs 4} {t : ℝ}

theorem average_bound (hv : ∀ i, ‖v i‖ = 1)
    (h₀ : 0 ≤ t) (hL : t ≤ L) {S : Finset (Fin 4)} (hS : S.Nonempty)
    (h : ‖∑ i ∈ S, oriented v s i‖ ≤ S.card * sin t) :
    radius v 0 s ≤ t := by
  apply radius_le_of_forall h₀
  intro y r _ hy
  by_contra! hr
  have hlt : ∀ i, sin t < ⟪oriented v s i,y⟫ := by
    intro i
    apply (angle_side_iff hy.1 (oriented_unit hv s i) h₀ hL).mpr
    have hi := hy.2 i
    simp only [Pi.zero_apply] at hi
    linarith
  have hsum := Finset.sum_lt_sum_of_nonempty hS (fun i _ => hlt i)
  rw [Finset.sum_const,nsmul_eq_mul,← sum_inner] at hsum
  have hnorm := real_inner_le_norm (∑ i ∈ S, oriented v s i) y
  rw [hy.1,mul_one] at hnorm
  exact hsum.not_ge (hnorm.trans h)

theorem Regular.sum_zero (h : Regular v) : ∑ i, v i = 0 := by
  have hi (i : Fin 4) : ⟪v i, ∑ j, v j⟫ = 0 := by
    rw [inner_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      real_inner_self_eq_norm_sq,h.unit]
    have hsum : ∑ j ∈ Finset.univ.erase i, ⟪v i,v j⟫ =
        ∑ _j ∈ Finset.univ.erase i, (-(1/3) : ℝ) := by
      exact Finset.sum_congr rfl fun j hj => h.dot _ _ (Finset.mem_erase.mp hj).1.symm
    rw [hsum]
    norm_num [Finset.card_erase_of_mem]
  have hzero : ⟪∑ i, v i, ∑ j, v j⟫ = 0 := by rw [sum_inner]; simp [hi]
  exact inner_self_eq_zero.mp hzero

theorem Regular.empty (h : Regular v) : radius v 0 allPlus = 0 := by
  apply le_antisymm _ (radius_nonneg _ _ _)
  apply average_bound h.unit le_rfl (by unfold L; positivity)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
  simp [oriented,allPlus,h.sum_zero]

theorem Regular.triangle_fit (h : Regular v) (i : Fin 4) :
    Fits v 0 (singleMinus i) (-v i) tri := by
  apply fits_of_inner h.unit (by simpa using h.unit i)
    (fun _ => by simpa using And.intro tri_pos.le tri_le)
  intro j
  by_cases hji : j = i
  · subst j; simp [oriented,singleMinus,h.unit,sin_tri]; norm_num
  · simp [oriented,singleMinus,hji,h.dot j i hji,sin_tri]

theorem Regular.triangle (h : Regular v) (i : Fin 4) :
    radius v 0 (singleMinus i) = tri := by
  have hc : (Finset.univ.erase i).card = 3 := by simp [Finset.card_erase_of_mem]
  refine le_antisymm ?_ (le_radius_of_fits (by decide) (h.triangle_fit i))
  apply average_bound h.unit tri_pos.le tri_le (Finset.card_pos.mp (by rw [hc]; decide))
  have he : ∑ j ∈ Finset.univ.erase i, oriented v (singleMinus i) j =
      ∑ j ∈ Finset.univ.erase i, v j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [oriented,singleMinus,(Finset.mem_erase.mp hj).1]
  rw [he,Finset.sum_erase_eq_sub (Finset.mem_univ i),h.sum_zero,zero_sub,norm_neg,h.unit,hc,sin_tri]
  norm_num

end Tetra
end SphericalZones
