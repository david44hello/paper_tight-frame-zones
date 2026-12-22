/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Dependence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniqueness of contact weights and exactly three tight walls -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

variable {v : Fin 4 → Vec d} {b p a a' : Fin 4 → ℝ} {e : Signs 4}
    {x y : Vec d} {r : ℝ}

theorem Contact.reverse (ha : Contact v b e x r a) : Contact v b (reverseSigns e) (-x) r a := by
  refine ⟨ha.fit.reverse, ha.nonneg, ha.sum, ?_⟩
  simp only [oriented_reverse, smul_neg, Finset.sum_neg_distrib, ha.radial]

theorem Circuit.no_larger_coeff (h : Circuit v b p) (hr : 0 < radius v b e)
    (ha : Contact v b e x (radius v b e) a) (ha' : Contact v b e x (radius v b e) a')
    (hd : ∀ i, coeff e a i < coeff e a' i) : False := by
  have hV := h.unique_rate (ha.upper_rate h.toSelected fun hz => (hr.ne' hz).elim)
    (ha'.upper_rate h.toSelected fun hz => (hr.ne' hz).elim)
  have hmix := h.mixed (feasible_of_pos (by decide) hr)
  have hlt := mass_change_strict hmix.1 hmix.2 (ha.delta_cos h.toSelected hr.le) hd
  have hrL : radius v b e < L := by linarith [h.strict_add e 0, h.pos 0]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hr (by unfold L at hrL; linarith [Real.pi_pos])
  have hrad := ha'.radial_rate h.toSelected hr.le
  rw [← hV] at hrad
  have he : (contactMass b a' (radius v b e) - contactMass b a (radius v b e)) *
      ⟪force v b e x (radius v b e) a, x⟫ =
      sin (radius v b e) * (signedMass b e (radius v b e) a' - signedMass b e (radius v b e) a) := by
    rw [sub_mul, hrad, ha.radial_rate h.toSelected hr.le, mul_sub]
  have hub := mul_le_mul_of_nonneg_left (ha.radial_bound h.toSelected hr.le hrL)
    (abs_nonneg (contactMass b a' (radius v b e) - contactMass b a (radius v b e)))
  rw [← abs_mul, he] at hub
  have hh := (le_abs_self _).trans hub
  linarith only [hh, mul_lt_mul_of_pos_left hlt hsin]

/-- Any two normalized radial representations of the same live center
coincide. The center component of the boost already distinguishes them. -/
theorem Circuit.unique_contact (h : Circuit v b p) (hr : 0 < radius v b e)
    (ha : Contact v b e x (radius v b e) a)
    (ha' : Contact v b e x (radius v b e) a') : a = a' := by
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let f := fun m => coeff e a' m - coeff e a m
  have hs : ∑ m, f m • v m = 0 := by
    simp only [f, sub_smul, Finset.sum_sub_distrib, ha.signed_sum, ha'.signed_sum, sub_self]
  have hne' : f i ≠ 0 := by
    intro he
    have hc := congrArg abs (sub_eq_zero.mp he : coeff e a' i = coeff e a i)
    rw [abs_coeff e ha'.nonneg, abs_coeff e ha.nonneg] at hc
    exact hi hc.symm
  rcases h.relation_sign f hs ⟨i, hne'⟩ with hp | hn
  · exact h.no_larger_coeff hr ha ha' (fun i => sub_pos.mp (hp i))
  · exact h.no_larger_coeff hr ha' ha (fun i => sub_neg.mp (hn i))

theorem Circuit.unique_center (h : Circuit v b p) (hr : 0 ≤ r)
    (ha : Contact v b e x r a) (hy : Fits v b e y r) : x = y :=
  ha.determine hy.1.le fun i _ => fit_inner h.unit (fun j => (h.pos j).le) hr hy i

theorem Circuit.not_all_tight (h : Circuit v b p) (two : TwoPairBound) (hd : 2 ≤ d)
    (hr : 0 < radius v b e) (ha : Contact v b e x (radius v b e) a) :
    ¬ ∀ i, ⟪oriented v e i, x⟫ = sin (b i + radius v b e) := by
  intro ht
  obtain ⟨⟨i, hi⟩, hn⟩ := h.mixed (feasible_of_pos (by decide) hr)
  obtain ⟨c, hc, j, hj, hcj⟩ := h.shift ha ht hn
  have ht' (k) : ⟪oriented v (reverseSigns e) k, -x⟫ = sin (b k + radius v b e) := by
    simp [oriented_reverse, ht]
  obtain ⟨f, hf, k, hk, hfk⟩ := h.shift ha.reverse ht' ⟨i, by simp [reverseSigns, hi]⟩
  have hf' : Contact v b e x (radius v b e) f := by
    simpa only [reverseSigns_reverseSigns, neg_neg] using hf.reverse
  have hkj : k ≠ j := by rintro rfl; simp [reverseSigns, hj] at hk
  have heq := h.unique_contact hr hc hf'
  have hck := h.other_coeff_pos two hd hr.le hc hcj hkj
  exact hck.ne' ((congrFun heq k).trans hfk)

/-- At every live sign of the candidate exactly three inequalities are
tight. Each has positive coefficient and the fourth has strict slack. -/
theorem Circuit.three_tight (h : Circuit v b p) (two : TwoPairBound) (hd : 2 ≤ d)
    (hr : 0 < radius v b e) (ha : Contact v b e x (radius v b e) a) :
    ∃ k, a k = 0 ∧ sin (b k + radius v b e) < ⟪oriented v e k, x⟫ ∧
      ∀ i, i ≠ k → 0 < a i ∧ ⟪oriented v e i, x⟫ = sin (b i + radius v b e) := by
  obtain ⟨k, hk⟩ := not_forall.mp (h.not_all_tight two hd hr ha)
  have hf := fit_inner h.unit (fun j => (h.pos j).le) hr.le ha.fit k
  have hz : a k = 0 := by
    by_contra hn
    exact hk (ha.tight h.unit (fun j => (h.pos j).le) hr.le hn)
  refine ⟨k, hz, lt_of_le_of_ne hf (Ne.symm hk), fun i hi => ?_⟩
  have hp := h.other_coeff_pos two hd hr.le ha hz hi
  exact ⟨hp, ha.tight h.unit (fun j => (h.pos j).le) hr.le hp.ne'⟩

end SphericalZones.Four
