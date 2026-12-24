/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Basics
public import TightFrameZones.Proofs.Clearance
public import TightFrameZones.Proofs.Theory3
public import TightFrameZones.Defs.Cuts
import SphericalZones.Statements
import SphericalZones.Four.Selection

/-! # Theorem 3.1, the Gram variation: the zone steps

The finite range of the component count, the extension to zero widths at a count that never
fails, the contact data at a maximizing center, and the bound obtained by evaluating the same
linear combination at a new maximizing center. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-- At most `2^n` components: they are the nonempty sign regions. -/
theorem components_ncard_le_proved (hn : 1 ≤ n) (u : Fin n → Vec D) (β : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L) :
    (components u β).Finite ∧ (components u β).ncard ≤ 2 ^ n := by
  have hbij := (cells_are_sign_regions_proved hn u β hb hL).2
  rw [← hbij.image_eq]
  refine ⟨(Set.toFinite _).image _, ?_⟩
  calc (cell u β '' {e | (cell u β e).Nonempty}).ncard
      ≤ {e : Signs n | (cell u β e).Nonempty}.ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ (Set.univ : Set (Signs n)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = 2 ^ n := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Zero widths at a count that never fails: a violation, widened by a small `t > 0`, would be a
violation with positive half-widths. -/
theorem zero_width_extension_proved {m : ℕ} (hm : 1 ≤ m) (hno : ¬ Fails m) (hD : 2 ≤ D)
    (u : Fin m → Vec D) (hu : ∀ i, ‖u i‖ = 1) (β : Fin m → ℝ) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ L) :
    componentBound u β := by
  refine (sign_bridge u β hD hm hu hb hL).2.2.mpr ?_
  by_contra! hlt
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨t, ht0, hmt⟩ : ∃ t : ℝ, 0 < t ∧ (m : ℝ) * t = (L - total u β) / 2 :=
    ⟨(L - total u β) / (2 * m), div_pos (by linarith) (by positivity), by field_simp⟩
  have htle : t ≤ (L - total u β) / 2 := hmt ▸ le_mul_of_one_le_left ht0.le hm1
  have hwpos : ∀ i, 0 < Four.widen β t i := fun i => by
    simp only [Four.widen]
    linarith [hb i]
  have hwL : ∀ i, Four.widen β t i ≤ L := fun i => by
    simp only [Four.widen]
    linarith [Four.width_le_total u hb i]
  have htot := Four.total_widen_le hm u β ht0.le
  refine hno ⟨hm, D, u, Four.widen β t, hD, hu, fun i => ⟨hwpos i, hwL i⟩, fun hc => ?_⟩
  have := (sign_bridge u _ hD hm hu (fun i => (hwpos i).le) hwL).2.2.mp hc
  linarith

/-- The contact data at a maximizing center, in rescaled form. -/
theorem contact_combination_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (hspan : Submodule.span ℝ (Set.range u) = ⊤) (β : Fin n → ℝ)
    (e : Signs n) (x : Vec D) (hx : ‖x‖ = 1)
    (hmax : ∀ y : Vec D, ‖y‖ = 1 → clearance u β e y ≤ clearance u β e x)
    (hang : ∀ i, 0 < β i + clearance u β e x ∧ β i + clearance u β e x < L) :
    ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧
      (∀ i, a i ≠ 0 → ⟪oriented u e i, x⟫ = sin (β i + clearance u β e x)) ∧
      x = ∑ i, a i • oriented u e i ∧ ‖∑ i, a i • oriented u e i‖ = 1 ∧
      ∑ i, a i * sin (β i + clearance u β e x) = 1 ∧
      0 < ∑ i, a i * cos (β i + clearance u β e x) := by
  obtain ⟨a, ha0, hact, c, hc, hxc⟩ :=
    active_combination_proved hD hn u hu hspan β e x hx hmax hang
  set r := clearance u β e x with hr
  set a' : Fin n → ℝ := fun i => c * a i with ha'
  have ha'0 : ∀ i, 0 ≤ a' i := fun i => mul_nonneg hc.le (ha0 i)
  have hact' : ∀ i, a' i ≠ 0 → ⟪oriented u e i, x⟫ = sin (β i + r) := fun i hi =>
    hact i fun h => hi (by simp [ha', h])
  have hx' : x = ∑ i, a' i • oriented u e i := by
    rw [hxc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
  have hsin : ∑ i, a' i * sin (β i + r) = 1 := by
    have h1 : ⟪x, x⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hx]
      norm_num
    calc ∑ i, a' i * sin (β i + r) = ∑ i, a' i * ⟪oriented u e i, x⟫ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : a' i = 0
          · simp [hi]
          · rw [hact' i hi]
      _ = ⟪∑ i, a' i • oriented u e i, x⟫ := by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
      _ = 1 := by rw [← hx', h1]
  have hcos : 0 < ∑ i, a' i * cos (β i + r) := by
    have hcpos : ∀ i, 0 < cos (β i + r) := fun i => by
      have h2 := (hang i).2
      unfold L at h2
      exact cos_pos_of_mem_Ioo ⟨by linarith [(hang i).1, pi_pos], h2⟩
    obtain ⟨j, hj⟩ : ∃ j, a' j ≠ 0 := by
      by_contra! hall
      have h0 : ∑ i, a' i * sin (β i + r) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hall i]
      linarith
    refine Finset.sum_pos' (fun i _ => mul_nonneg (ha'0 i) (hcpos i).le)
      ⟨j, Finset.mem_univ _, ?_⟩
    exact mul_pos (lt_of_le_of_ne (ha'0 j) (Ne.symm hj)) (hcpos j)
  exact ⟨a', ha'0, hact', hx', by rw [← hx', hx], hsin, hcos⟩

/-- `f_s(h_s(G')) ≤ √(v_sᵀ G' v_s)`: evaluate the same nonnegative combination at a maximizing
center of the varied family. -/
theorem clearance_upper_bound_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D)
    (hu : ∀ i, ‖u i‖ = 1) (β : Fin n → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i ≤ L)
    (e : Signs n) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hang : ∀ i, -L ≤ β i + maxClearance u β e) :
    ∑ i, a i * sin (β i + maxClearance u β e) ≤ ‖∑ i, a i • oriented u e i‖ := by
  obtain ⟨⟨x, hx, hxeq⟩, -, -⟩ := inradius_formula_proved hD hn u hu β hb hL e
  have hle : ∀ i, maxClearance u β e ≤ arcsin ⟪oriented u e i, x⟫ - β i := fun i => by
    rw [← hxeq]
    unfold clearance
    exact ciInf_le (Set.finite_range _).bddBelow i
  have hin : ∀ i, |⟪oriented u e i, x⟫| ≤ 1 := fun i => by
    have h := abs_real_inner_le_norm (oriented u e i) x
    rwa [oriented_unit hu e i, hx, one_mul] at h
  have hsin : ∀ i, sin (β i + maxClearance u β e) ≤ ⟪oriented u e i, x⟫ := fun i => by
    obtain ⟨h1, h2⟩ := abs_le.mp (hin i)
    have h3 := hang i
    unfold L at h3
    calc sin (β i + maxClearance u β e) ≤ sin (arcsin ⟪oriented u e i, x⟫) :=
          sin_le_sin_of_le_of_le_pi_div_two h3 (arcsin_le_pi_div_two _) (by linarith [hle i])
      _ = ⟪oriented u e i, x⟫ := sin_arcsin h1 h2
  calc ∑ i, a i * sin (β i + maxClearance u β e)
      ≤ ∑ i, a i * ⟪oriented u e i, x⟫ :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsin i) (ha i)
    _ = ⟪∑ i, a i • oriented u e i, x⟫ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
    _ ≤ ‖∑ i, a i • oriented u e i‖ * ‖x‖ := real_inner_le_norm _ _
    _ = ‖∑ i, a i • oriented u e i‖ := by rw [hx, mul_one]

end TightFrameZones
