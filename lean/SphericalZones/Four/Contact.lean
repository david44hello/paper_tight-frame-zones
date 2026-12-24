/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Four.Extreme
public import SphericalZones.Cap
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Radial contact certificates from projection onto a convex hull -/

@[expose] public section
noncomputable section
namespace SphericalZones.Four

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {d n : ℕ}

open NormedSpace

/-- A closest convex combination, with its supporting inequalities. -/
theorem nearest_combo {I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : I → E) :
    ∃ (x : E) (p : I → ℝ), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∑ i, p i • v i = x ∧ ∀ i, ‖x‖ ^ 2 ≤ ⟪x, v i⟫ := by
  classical
  let K := convexHull ℝ (range v)
  have mem (i : I) : v i ∈ K := subset_convexHull ℝ _ (mem_range_self i)
  have ne : K.Nonempty := ⟨_, mem (Classical.arbitrary I)⟩
  have hc : IsCompact K := (finite_range v).isCompact_convexHull ℝ
  have hv : Convex ℝ K := convex_convexHull _ _
  obtain ⟨x, hx, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ne hc.isComplete hv 0
  have bound (i : I) : ‖x‖ ^ 2 ≤ ⟪x, v i⟫ := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero hv hx).mp hmin (v i) (mem i)
    simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  unfold K at hx
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw, hw1, he⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at he
  refine ⟨x, fun i => if i ∈ s then w i else 0, ?_, ?_, ?_, bound⟩
  · intro i
    change 0 ≤ if i ∈ s then w i else 0
    split <;> [exact hw i ‹_›; exact le_rfl]
  · rw [← Finset.sum_filter]
    simpa using hw1
  · simp only [ite_smul, zero_smul, ← Finset.sum_filter]
    simpa using he

variable {x y v : Vec d} {u : Fin n → Vec d} {β : Fin n → ℝ} {e : Signs n}
    {r s : ℝ}

theorem angle_side_le_iff (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (hs : 0 ≤ s) (hL : s ≤ L) :
    sin s ≤ ⟪v, x⟫ ↔ angle x v + s ≤ L := by
  have h₁ : angle x v ∈ Icc (0 : ℝ) π := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have h₂ : L - s ∈ Icc (0 : ℝ) π :=
    ⟨sub_nonneg.mpr hL, by unfold L; linarith [Real.pi_pos]⟩
  rw [← le_sub_iff_add_le, ← Real.strictAntiOn_cos.le_iff_ge h₂ h₁,
    real_inner_comm x v, inner_eq_cos_angle_of_norm_eq_one hx hv]
  simp [L, Real.cos_pi_div_two_sub]

theorem fit_inner (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 ≤ β i)
    (hr : 0 ≤ r) (hf : Fits u β e x r) (i : Fin n) :
    sin (β i + r) ≤ ⟪oriented u e i, x⟫ := by
  have hi := hf.2 i
  have hl : β i + r ≤ L := by linarith [angle_nonneg x (oriented u e i)]
  exact (angle_side_le_iff hf.1 (oriented_unit hu e i) (add_nonneg (hb i) hr) hl).mpr
    (by linarith)

theorem fits_of_inner (hu : ∀ i, ‖u i‖ = 1) (hx : ‖x‖ = 1)
    (hb : ∀ i, β i + r ∈ Icc (0 : ℝ) L)
    (hi : ∀ i, sin (β i + r) ≤ ⟪oriented u e i, x⟫) : Fits u β e x r := by
  refine ⟨hx, fun i => ?_⟩
  rw [add_assoc]
  exact (angle_side_le_iff hx (oriented_unit hu e i) (hb i).1 (hb i).2).mp (hi i)

theorem no_strict_fit (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (h : Best u β e x r) (hb : ∀ i, β i + r ∈ Icc (0 : ℝ) L)
    (hy : ‖y‖ = 1) (hi : ∀ i, sin (β i + r) < ⟪oriented u e i, y⟫) : False := by
  let f := fun i => L - (angle y (oriented u e i) + β i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image _ f hne
  have hf : Fits u β e y (f i) := by
    refine ⟨hy, fun j => ?_⟩
    exact le_sub_iff_add_le'.mp (hmin j (Finset.mem_univ _))
  have hlt := (angle_side_iff hy (oriented_unit hu e i) (hb i).1 (hb i).2).mp (hi i)
  have hh := h.upper hf
  unfold f at hh
  linarith

/-- A normalized positive radial combination of tight signed poles. -/
structure Contact (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n)
    (x : Vec d) (r : ℝ) (a : Fin n → ℝ) : Prop where
  fit : Fits u β e x r
  nonneg : ∀ i, 0 ≤ a i
  sum : ∑ i, a i * sin (β i + r) = 1
  radial : ∑ i, a i • oriented u e i = x

theorem eq_of_unit_inner (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) (h : 1 ≤ ⟪x, y⟫) : x = y := by
  have hn : ‖x - y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hx]
    nlinarith [norm_nonneg y, sq_nonneg ‖x - y‖, norm_sub_sq_real x y]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

theorem contact_exists (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hr : 0 ≤ r) (h : Best u β e x r) :
    ∃ a, Contact u β e x r a := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let q := fun i => sin (β i + r)
  let v := fun i => (q i)⁻¹ • oriented u e i
  have hl (i : Fin n) : β i + r ∈ Icc (0 : ℝ) L := by
    exact ⟨add_nonneg (hb i).le hr, by linarith [h.fit.2 i, angle_nonneg x (oriented u e i)]⟩
  have hq (i : Fin n) : 0 < q i := Real.sin_pos_of_pos_of_lt_pi
    (add_pos_of_pos_of_nonneg (hb i) hr)
    (by have hi := (hl i).2; unfold L at hi; linarith [Real.pi_pos])
  obtain ⟨y, p, hp, hp1, hpy, hmin⟩ := nearest_combo v
  let a := fun i => p i / q i
  have ha (i) : 0 ≤ a i := div_nonneg (hp i) (hq i).le
  have hsum : ∑ i, a i * sin (β i + r) = 1 := by
    change ∑ i, p i / q i * q i = 1
    apply Eq.trans _ hp1
    exact Finset.sum_congr rfl fun i _ => div_mul_cancel₀ _ (hq i).ne'
  have hrad : ∑ i, a i • oriented u e i = y := by
    simpa only [a, v, div_eq_mul_inv, mul_smul] using hpy
  have hy : ‖y‖ ≤ 1 := by
    by_contra! hbig
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    apply no_strict_fit hn hu h hl (NormedSpace.norm_normalize hy0)
    intro i
    have hi := hmin i
    unfold v at hi
    rw [real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ (hq i), real_inner_comm] at hi
    rw [NormedSpace.normalize, real_inner_smul_right, ← div_eq_inv_mul, lt_div_iff₀ (by linarith)]
    exact lt_of_lt_of_le (by
      change q i * ‖y‖ < ‖y‖ ^ 2 * q i
      rw [mul_comm (q i)]
      exact mul_lt_mul_of_pos_right (by nlinarith) (hq i)) hi
  have hxy : 1 ≤ ⟪x, y⟫ := by
    rw [real_inner_comm, ← hrad, sum_inner, ← hsum]
    apply Finset.sum_le_sum
    intro i _
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (fit_inner hu (fun j => (hb j).le) hr h.fit i) (ha i)
  exact ⟨a, h.fit, ha, hsum, hrad.trans (eq_of_unit_inner h.fit.1 hy hxy).symm⟩

variable {a : Fin n → ℝ}

theorem Contact.tight (h : Contact u β e x r a) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 ≤ β i) (hr : 0 ≤ r) {i : Fin n} (hi : a i ≠ 0) :
    ⟪oriented u e i, x⟫ = sin (β i + r) := by
  have ht : ∑ j, a j * (⟪oriented u e j, x⟫ - sin (β j + r)) = 0 := by
    simp_rw [mul_sub, ← real_inner_smul_left]
    rw [Finset.sum_sub_distrib, ← sum_inner, h.radial, h.sum, real_inner_self_eq_norm_sq, h.fit.1]
    norm_num
  have hp := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (fun j _ => mul_nonneg (h.nonneg j) (sub_nonneg.mpr (fit_inner hu hb hr h.fit j)))
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hp.mp ht i (Finset.mem_univ i))).resolve_left hi)

theorem Contact.some_pos (h : Contact u β e x r a) : ∃ i, 0 < a i := by
  by_contra! hn
  have hz (i) := le_antisymm (hn i) (h.nonneg i)
  have hs := h.sum
  simp [hz] at hs

/-- At the certified radius even the supported inequalities alone determine
the center uniquely in the closed unit ball. -/
theorem Contact.determine (h : Contact u β e x r a) (hy : ‖y‖ ≤ 1)
    (hs : ∀ i, a i ≠ 0 → sin (β i + r) ≤ ⟪oriented u e i, y⟫) : x = y := by
  apply eq_of_unit_inner h.fit.1 hy
  rw [← h.radial, sum_inner, ← h.sum]
  apply Finset.sum_le_sum
  intro i _
  rw [real_inner_smul_left]
  by_cases ha : a i = 0
  · simp [ha]
  · exact mul_le_mul_of_nonneg_left (hs i ha) (h.nonneg i)

theorem Contact.no_improvement (h : Contact u β e x r a) (hy : ‖y‖ ≤ 1)
    (hs : ∀ i, a i ≠ 0 → sin (β i + r) < ⟪oriented u e i, y⟫) : False := by
  have hlt : 1 < ⟪x, y⟫ := by
    rw [← h.radial, sum_inner, ← h.sum]
    apply Finset.sum_lt_sum
    · intro i _
      rw [real_inner_smul_left]
      by_cases ha : a i = 0
      · simp [ha]
      · exact mul_le_mul_of_nonneg_left (hs i ha).le (h.nonneg i)
    · obtain ⟨i, hi⟩ := h.some_pos
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [real_inner_smul_left]
      exact mul_lt_mul_of_pos_left (hs i hi.ne') hi
  have ht := real_inner_le_norm x y
  rw [h.fit.1, one_mul] at ht
  exact hlt.not_ge (ht.trans hy)

theorem contact_at_radius (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (hb : ∀ i, 0 < β i) (hf : Feasible u β e) :
    ∃ x a, Contact u β e x (radius u β e) a := by
  obtain ⟨x, hx⟩ : ∃ x, Best u β e x (radius u β e) := by
    rcases (radius_nonneg u β e).eq_or_lt with hz | hp
    · obtain ⟨x, hx⟩ := hf
      rw [← hz]
      exact ⟨x, best_zero_of_fit hn hx hz.symm⟩
    · exact best_of_live hn hu hp
  exact ⟨x, contact_exists hn hu hb (radius_nonneg _ _ _) hx⟩

end SphericalZones.Four
