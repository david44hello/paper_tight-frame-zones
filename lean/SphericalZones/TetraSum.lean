/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.TetraQuad
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-! # Exact objective and counts for tetrahedral poles under equal widening -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

namespace Tetra
open Four
variable {v : Fin 4 → Vec d} {b : ℝ}

def patterns : Fin 8 → Signs 4 :=
  ![allPlus,singleMinus 0,singleMinus 1,singleMinus 2,singleMinus 3,
    splitSign 0 1,splitSign 0 2,splitSign 0 3]

def row (p : Bool × Fin 8) : Signs 4 :=
  if p.1 then patterns p.2 else reverseSigns (patterns p.2)

theorem row_bijective : Function.Bijective row := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · change ∀ a b : Bool × Fin 8, row a = row b → a = b
    decide
  · simp [Signs]

theorem sum_patterns {M : Type} [AddCommMonoid M] (v : Fin 4 → Vec d) (b : ℝ) (f : ℝ → M) :
    ∑ s, f (radius v (fun _ => b) s) =
      2 • ∑ i, f (radius v (fun _ => b) (patterns i)) := by
  rw [← (Equiv.ofBijective row row_bijective).sum_comp (fun s => f (radius v (fun _ => b) s)),
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp [Equiv.ofBijective_apply,row,radius_neg_sign,two_nsmul]

theorem Regular.weighted {M : Type} [AddCommMonoid M] (h : Regular v) (hb : 0 ≤ b) (f : ℝ → M) :
    ∑ s, f (radius v (fun _ => b) s) =
      2 • (f 0 + 4 • f (max 0 (tri-b)) + 3 • f (max 0 (quad-b))) := by
  have hq₁ := h.quadrilateral (show Quad 2 3 0 1 by constructor <;> decide)
  have hq₂ := h.quadrilateral (show Quad 1 3 0 2 by constructor <;> decide)
  have hq₃ := h.quadrilateral (show Quad 1 2 0 3 by constructor <;> decide)
  have he (s) : radius v (fun _ => b) s = max 0 (radius v 0 s - b) := by
    have hw : widen (0 : Fin 4 → ℝ) b = fun _ => b := by ext; simp [widen]
    rw [← hw,radius_widen (by decide) v 0 s hb]
  rw [sum_patterns]
  congr 1
  simp [Fin.sum_univ_succ,patterns,he,h.empty,h.triangle,hq₁,hq₂,hq₃,max_eq_left (neg_nonpos.mpr hb)]
  abel

theorem Regular.objective (h : Regular v) (hb : 0 ≤ b) :
    total v (fun _ => b) = 4*b + 4*max 0 (tri-b) + 3*max 0 (quad-b) := by
  have hs := h.weighted hb id
  simp only [id_eq,nsmul_eq_mul] at hs
  rw [total,hs]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem Regular.count (h : Regular v) (hb : 0 ≤ b) :
    liveCount v (fun _ => b) = if b < tri then 14 else if b < quad then 6 else 0 := by
  classical
  have hs := h.weighted hb (fun r => if 0 < r then (1:ℕ) else 0)
  simp only [lt_max_iff,lt_self_iff_false,false_or,sub_pos,ite_false,← Finset.sum_filter,
    Finset.sum_const,smul_eq_mul,mul_one] at hs
  unfold liveCount liveSigns
  split_ifs at hs ⊢ <;> first | omega | linarith [tri_lt_quad]

theorem Regular.minimum (h : Regular v) (hb : 0 ≤ b) :
    total v (fun _ => tri) = L + quad ∧
    total v (fun _ => tri) ≤ total v (fun _ => b) ∧
    liveCount v (fun _ => tri) = 6 := by
  simp only [h.count tri_pos.le,lt_self_iff_false,ite_false,tri_lt_quad,ite_true]
  rw [h.objective tri_pos.le,h.objective hb,sub_self,max_self,
    max_eq_right (sub_nonneg.mpr tri_lt_quad.le)]
  refine ⟨by linarith [angle_identity],?_,trivial⟩
  rcases le_total b tri with hb'|hb'
  · linarith [le_max_right (0 : ℝ) (tri-b),le_max_right (0 : ℝ) (quad-b)]
  · linarith [le_max_left (0 : ℝ) (tri-b),le_max_right (0 : ℝ) (quad-b)]

end Tetra
end SphericalZones
