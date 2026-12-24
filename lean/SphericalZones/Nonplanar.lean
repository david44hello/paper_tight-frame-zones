/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.ActiveRank
public import SphericalZones.Four.Matching
import Mathlib.Tactic.Linarith

/-! # Four orthogonal poles can have four-dimensional active span -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

theorem strict_shift {a b : Vec d} (h : ‖a‖ = ‖b‖) (h₀ : 0 < ‖a‖) (h₁ : ‖a‖ < 1)
    (hne : a ≠ b) : ‖normalize a - a + b‖ < 1 := by
  have hd := norm_sub_sq_real a b
  rw [← h] at hd
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hlt : ‖a-b‖^2 < 2 * ⟪normalize a,a-b⟫ := by
    apply lt_of_mul_lt_mul_left _ h₀.le
    rw [← mul_assoc,mul_comm ‖a‖ (2 : ℝ),mul_assoc,← real_inner_smul_left,norm_smul_normalize,
      inner_sub_right,real_inner_self_eq_norm_sq]
    linarith [mul_lt_mul_of_pos_right h₁ hp]
  rw [show normalize a - a + b = normalize a - (a-b) by abel]
  have hs := norm_sub_sq_real (normalize a) (a-b)
  rw [norm_normalize (norm_pos_iff.mp h₀)] at hs
  nlinarith

theorem all_active_of_equal (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i)
    (hB : ∑ i, β i < L) (h : MergeFree u β) (heq : ∀ e f, ‖center u β e‖ = ‖center u β f‖)
    (e : Signs n) (hp : 0 < ‖center u β e‖) : Active u β e := by
  have h0 := h.center_lt_one hb hB
  have hh := radial_facet h0 (norm_pos_iff.mp hp) (fun f _ => (heq f e).le)
  refine active_of_tight (A := Finset.univ) (y := normalize (center u β e) - center u β e)
    (fun _ h f => h f (Finset.mem_univ _)) (by rw [sub_add_cancel]; exact hh.1) ?_
  intro f hf
  exact strict_shift (heq e f) hp (h0 e) (fun he => (Finset.mem_erase.mp hf).1
    (facet_center_unique hu hb hB hh he).symm)

theorem orthogonal_norm (ho : Orthonormal ℝ u) (β : Fin n → ℝ) (e : Signs n) (J : Finset (Fin n)) :
    ‖signedSum u β e J‖ ^ 2 = ∑ i ∈ J, sin (β i)^2 := by
  have hd (i j) (hij : i ≠ j) : ⟪oriented u e i,oriented u e j⟫ = 0 := by
    unfold oriented
    split <;> split <;> simp [ho.2 hij]
  rw [signedSum,← real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
      oriented_unit ho.1]
    ring
  · intro j _ hji
    rw [real_inner_smul_left,real_inner_smul_right,hd i j hji.symm,mul_zero,mul_zero]

theorem orthogonal_free (ho : Orthonormal ℝ u) (hb : ∀ i, 0 < β i) (hB : ∑ i, β i < L) :
    MergeFree u β := by
  intro e J
  have hJ := (subset_width_le hb J).trans hB.le
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (Finset.sum_nonneg (s := J) fun i _ => (hb i).le)
    (by unfold L at *; linarith [Real.pi_pos])
  rw [← sq_le_sq₀ (norm_nonneg _) hs,orthogonal_norm ho]
  exact Four.sin_sq_sum_le J β (fun i => (hb i).le) hJ

theorem four_nonplanar :
    ∃ (v : Fin 4 → Vec 4) (b : Fin 4 → ℝ), (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 < b i) ∧
      (∑ i, b i) < L ∧ MergeFree v b ∧ Module.finrank ℝ (activeSpan v b) = 4 := by
  let v : Fin 4 → Vec 4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let b : Fin 4 → ℝ := fun _ => π/12
  have ho : Orthonormal ℝ v := (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal
  have hb : ∀ i, 0 < b i := fun _ => by unfold b; positivity
  have hB : ∑ i, b i < L := by simp [b,L]; linarith [Real.pi_pos]
  have h := orthogonal_free ho hb hB
  have hnorm (e : Signs 4) : ‖center v b e‖^2 = ∑ i, sin (b i)^2 := orthogonal_norm ho b e _
  have heq (e f) : ‖center v b e‖ = ‖center v b f‖ := by
    nlinarith [hnorm e,hnorm f,norm_nonneg (center v b e),norm_nonneg (center v b f)]
  have hs (i) := small_sin_pos (hb i) ((width_le_subset hb (Finset.mem_univ i)).trans hB.le)
  have act (e) : Active v b e := by
    apply all_active_of_equal ho.1 hb hB h heq
    have hpos := Finset.sum_pos (s := Finset.univ) (fun i _ => sq_pos_of_pos (hs i))
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
    nlinarith [hnorm e,norm_nonneg (center v b e)]
  have hspan : Submodule.span ℝ (Set.range v) ≤ activeSpan v b := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let e : Signs 4 := fun _ => true
    have hdiff := (activeSpan v b).sub_mem (active_in_span (act e))
      (active_in_span (act (flipOn e {i})))
    rw [center_flip,signedSum,Finset.sum_singleton,show oriented v e i = v i from rfl,
      smul_smul] at hdiff
    exact (Submodule.smul_mem_iff _ (mul_pos zero_lt_two (hs i)).ne').mp hdiff
  refine ⟨v,b,ho.1,hb,hB,h,?_⟩
  have ht : Submodule.span ℝ (Set.range v) = ⊤ := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq
  rw [ht] at hspan
  rw [top_unique hspan]
  simp

end SphericalZones
