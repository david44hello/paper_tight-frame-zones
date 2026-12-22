/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Stationarity
public import SphericalZones.Four.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniqueness from the radial component of the first variation -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b p a a' : Fin 4 → ℝ} {e : Signs 4}
    {x y : Vec d} {r : ℝ}

/-- Every nonzero dependence has full support and one sign. -/
theorem Circuit.relation_sign (h : Circuit v b p) (d' : Fin 4 → ℝ)
    (hs : ∑ i, d' i • v i = 0) (hne : ∃ i, d' i ≠ 0) :
    (∀ i, 0 < d' i) ∨ (∀ i, d' i < 0) := by
  let ρ : Signs 4 := fun i => decide (0 ≤ d' i)
  have he : ∑ i, |d' i| • oriented v ρ i = 0 := by
    apply Eq.trans _ hs
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ d' i
    · simp [oriented, ρ, hi, abs_of_nonneg hi]
    · simp [oriented, ρ, hi, abs_of_neg (lt_of_not_ge hi)]
  obtain ⟨i, hi⟩ := hne
  have hp : ∃ i, 0 < |d' i| := ⟨i, abs_pos.mpr hi⟩
  have hn := infeasible_of_sum h.toSelected (fun j => abs_nonneg (d' j)) hp he
  have hall := positive_dependence (h.orient ρ) (fun j => abs_nonneg (d' j)) hp he
  by_cases h₁ : ρ = allPlus
  · left
    intro j
    have hj : 0 ≤ d' j := by simpa [ρ, allPlus] using congrFun h₁ j
    exact lt_of_le_of_ne hj (Ne.symm (abs_pos.mp (hall j)))
  · have h₂ : ρ = reverseSigns allPlus := by
      by_contra h₂
      exact hn (h.feasible h₁ h₂)
    right
    intro j
    have hj : ¬0 ≤ d' j := by simpa [ρ, allPlus, reverseSigns] using congrFun h₂ j
    exact lt_of_not_ge hj

theorem Circuit.mixed (h : Circuit v b p) (he : Feasible v b e) :
    (∃ i, e i = true) ∧ ∃ j, e j = false := by
  constructor
  · by_contra! hn
    have heq : e = reverseSigns allPlus := by funext i; simp [reverseSigns, allPlus, hn i]
    rw [heq] at he
    exact h.missing (reverse_feasible_iff.mp he)
  · by_contra! hn
    have heq : e = allPlus := by funext i; simp [allPlus, hn i]
    exact h.missing (heq ▸ he)

def signedMass (b : Fin 4 → ℝ) (e : Signs 4) (r : ℝ) (a : Fin 4 → ℝ) : ℝ :=
  ∑ i, coeff e a i * cos (b i + r)

theorem Contact.delta_cos (h : Selected v b) (ha : Contact v b e x r a) (hr : 0 ≤ r)
    (i : Fin 4) : 0 < cos (b i + r) :=
  cos_pos_of_width (add_pos_of_pos_of_nonneg (h.pos i) hr)
    ((add_le_add le_rfl (le_radius_of_fits (by decide) ha.fit)).trans_lt (h.strict_add e i))

theorem Contact.mass_abs (h : Selected v b) (ha : Contact v b e x r a) (hr : 0 ≤ r) :
    |signedMass b e r a| ≤ contactMass b a r := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_coeff e ha.nonneg, abs_of_pos (ha.delta_cos h hr i)]

/-- The center component reads the signed angular mass. -/
theorem Contact.radial_rate (h : Selected v b) (ha : Contact v b e x r a) (hr : 0 ≤ r) :
    contactMass b a r * ⟪force v b e x r a, x⟫ = sin r * signedMass b e r a := by
  rw [force, real_inner_smul_left, mul_inv_cancel_left₀ (ha.mass_pos h hr).ne',
    sum_inner, signedMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ha.fit.1]
  by_cases hi : a i = 0
  · simp [coeff, hi]
  have htrig : sin (b i + r) * cos r - cos (b i + r) * sin r = sin (b i) := by
    rw [← Real.sin_sub, add_sub_cancel_right]
  have ht := ha.tight h.unit (fun j => (h.pos j).le) hr hi
  cases hei : e i
  · simp [coeff, oriented, hei] at ht ⊢
    have hneg : ⟪v i, x⟫ = -sin (b i + r) := by linarith
    rw [hneg]
    linarith only [congrArg (fun t => a i * t) htrig]
  · simp [coeff, oriented, hei] at ht ⊢
    rw [ht]
    linarith only [congrArg (fun t => a i * t) htrig]

theorem Contact.radial_bound (h : Selected v b) (ha : Contact v b e x r a)
    (hr : 0 ≤ r) (hrL : r < L) : |⟪force v b e x r a, x⟫| ≤ sin r := by
  have hm := ha.mass_pos h hr
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hr (by unfold L at hrL; linarith [Real.pi_pos])
  apply le_of_mul_le_mul_left _ hm
  have he := congrArg (fun t : ℝ => |t|) (ha.radial_rate h hr)
  simp only [abs_mul, abs_of_pos hm, abs_of_nonneg hs] at he
  rw [he, mul_comm (contactMass _ _ _)]
  exact mul_le_mul_of_nonneg_left (ha.mass_abs h hr) hs

theorem mass_change_strict (hpos : ∃ i, e i = true) (hneg : ∃ j, e j = false)
    (hc : ∀ i, 0 < cos (b i + r)) (hd : ∀ i, coeff e a i < coeff e a' i) :
    |contactMass b a' r - contactMass b a r| <
      signedMass b e r a' - signedMass b e r a := by
  have hstep (i : Fin 4) :
      |a' i * cos (b i + r) - a i * cos (b i + r)| =
        coeff e a' i * cos (b i + r) - coeff e a i * cos (b i + r) := by
    have hlt := mul_lt_mul_of_pos_right (hd i) (hc i)
    cases hi : e i <;> simp [coeff, hi] at hlt ⊢
    · rw [abs_of_neg (by linarith)]
      ring
    · exact hlt.le
  unfold contactMass signedMass
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply abs_lt.mpr
  constructor
  · rw [neg_lt, ← Finset.sum_neg_distrib]
    apply Finset.sum_lt_sum
    · intro i _
      exact (neg_le_abs _).trans_eq (hstep i)
    · obtain ⟨i, hi⟩ := hpos
      refine ⟨i, Finset.mem_univ _, ?_⟩
      have ht := mul_lt_mul_of_pos_right (hd i) (hc i)
      simp [coeff, hi] at ht ⊢
      linarith
  · apply Finset.sum_lt_sum
    · intro i _
      exact (le_abs_self _).trans_eq (hstep i)
    · obtain ⟨j, hj⟩ := hneg
      refine ⟨j, Finset.mem_univ _, ?_⟩
      have ht := mul_lt_mul_of_pos_right (hd j) (hc j)
      simp [coeff, hj] at ht ⊢
      linarith

end SphericalZones.Four
