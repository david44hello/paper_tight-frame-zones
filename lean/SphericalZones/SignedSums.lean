/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Radius
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Signed sums and the direction of a merge -/

@[expose] public section
noncomputable section
namespace SphericalZones

open Real Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace BigOperators
variable {d n : ℕ} {u : Fin n → Vec d} {β : Fin n → ℝ} {e f : Signs n}
  {J : Finset (Fin n)} {x y z : Vec d}

def signedSum (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) (J : Finset (Fin n)) :=
  ∑ i ∈ J, sin (β i) • oriented u e i

def center (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :=
  signedSum u β e Finset.univ

def MergeFree (u : Fin n → Vec d) (β : Fin n → ℝ) : Prop :=
  ∀ e J, ‖signedSum u β e J‖ ≤ sin (∑ i ∈ J, β i)

def flipOn (e : Signs n) (J : Finset (Fin n)) : Signs n :=
  fun i => if i ∈ J then !(e i) else e i

@[simp] theorem center_reverse (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) :
    center u β (reverseSigns e) = -center u β e := by
  simp [center, signedSum, Finset.sum_neg_distrib]

theorem center_sub_eq (u : Fin n → Vec d) (β : Fin n → ℝ) (e f : Signs n) :
    center u β e - center u β f =
      (2 : ℝ) • signedSum u β e (Finset.univ.filter fun i => e i ≠ f i) := by
  simp only [center, signedSum, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold oriented
  cases e i <;> cases f i <;> simp [two_smul, sub_eq_add_neg]

theorem center_flip (u : Fin n → Vec d) (β : Fin n → ℝ) (e : Signs n) (J : Finset (Fin n)) :
    center u β e - center u β (flipOn e J) = (2 : ℝ) • signedSum u β e J := by
  rw [center_sub_eq]
  congr 2
  ext i
  by_cases h : i ∈ J <;> simp [flipOn, h]

theorem subset_width_le (hb : ∀ i, 0 < β i) (J : Finset (Fin n)) :
    ∑ i ∈ J, β i ≤ ∑ i, β i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hb i).le)

theorem width_le_subset (hb : ∀ i, 0 < β i) {i : Fin n} (hi : i ∈ J) :
    β i ≤ ∑ j ∈ J, β j :=
  Finset.single_le_sum (f := β) (fun j _ => (hb j).le) hi

theorem small_sin_pos {b : ℝ} (hb : 0 < b) (hL : b ≤ L) : 0 < sin b :=
  Real.sin_pos_of_pos_of_lt_pi hb (by unfold L at *; linarith [Real.pi_pos])

theorem small_sin_lt_one {b : ℝ} (hb : 0 ≤ b) (hL : b < L) : sin b < 1 := by
  rw [← Real.sin_pi_div_two]
  exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hL.le⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩ hL

theorem MergeFree.center_lt_one (h : MergeFree u β) (hb : ∀ i, 0 < β i)
    (hL : ∑ i, β i < L) (e : Signs n) : ‖center u β e‖ < 1 :=
  (h e Finset.univ).trans_lt (small_sin_lt_one (Finset.sum_nonneg fun i _ => (hb i).le) hL)

theorem merge_identity (t b η : ℝ) :
    t^2 + sin b ^ 2 - sin η ^ 2 - 2*t*sin b*cos η =
      (t - sin (b + η)) * (t - sin (b - η)) := by
  rw [Real.sin_add, Real.sin_sub]
  linear_combination (sin η)^2 * (Real.sin_sq_add_cos_sq b) -
    (sin b)^2 * (Real.sin_sq_add_cos_sq η)

/-- The scalar estimate also works when the merge criterion is attained exactly. -/
theorem merge_angle {w v : Vec d} {α b : ℝ} (hv : ‖v‖ = 1)
    (hb : 0 < b) (hba : b ≤ α) (hL : α ≤ L) (ht : sin α ≤ ‖w‖)
    (hrest : ‖w - sin b • v‖ ≤ sin (α - b)) :
    angle (normalize w) v ≤ α - b := by
  have ha := hb.trans_le hba
  have ht' := (small_sin_pos ha hL).trans_le ht
  have hs := small_sin_pos hb (hba.trans hL)
  have hsecond : sin (b - (α - b)) ≤ ‖w‖ := by
    unfold L at hL
    exact (Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.pi_pos], hL⟩ (by linarith)).trans ht
  have hprod := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hsecond)
  have hid := merge_identity ‖w‖ b (α - b)
  rw [show b + (α - b) = α by ring] at hid
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hrest 2
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hv,
    mul_one, real_inner_smul_right, ← cos_angle_mul_norm_mul_norm, hv] at hsq
  rw [angle_normalize_left]
  apply (Real.strictAntiOn_cos.le_iff_ge
    ⟨sub_nonneg.mpr hba, by unfold L at *; linarith [Real.pi_pos]⟩
    ⟨angle_nonneg w v, angle_le_pi w v⟩).mp
  apply le_of_mul_le_mul_left _ (mul_pos ht' hs)
  linarith only [hsq, hprod, hid]

/-- A minimal violating set for a fixed sign gives a strictly smaller family. -/
theorem exists_merge (hu : ∀ i, ‖u i‖ = 1) (hb : ∀ i, 0 < β i)
    (hB : ∑ i, β i < L) (h : ¬ MergeFree u β) :
    ∃ (e : Signs n) (J : Finset (Fin n)) (z : Vec d), 1 < J.card ∧ ‖z‖ = 1 ∧
      ∀ i ∈ J, angle z (oriented u e i) ≤ (∑ j ∈ J, β j) - β i := by
  classical
  unfold MergeFree at h
  push Not at h
  obtain ⟨e, J₀, h₀⟩ := h
  let bad := Finset.univ.filter (fun J => sin (∑ i ∈ J, β i) < ‖signedSum u β e J‖)
  obtain ⟨J,hJ,hmin⟩ := Finset.exists_min_image bad Finset.card
    ⟨J₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀⟩⟩
  have ht := (Finset.mem_filter.mp hJ).2
  have hL := (subset_width_le hb J).trans hB.le
  have hne : J.Nonempty := by
    by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn, signedSum] at ht
  have hcard : 1 < J.card := by
    by_contra! h1
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (le_antisymm h1 (Finset.card_pos.mpr hne))
    simp only [Finset.sum_singleton] at hL
    simp [signedSum, norm_smul, Real.norm_eq_abs, oriented_unit hu,
      abs_of_pos (small_sin_pos (hb i) hL)] at ht
  obtain ⟨j,hj⟩ := hne
  have hpos := (small_sin_pos ((hb j).trans_le (width_le_subset hb hj)) hL).trans ht
  refine ⟨e,J,normalize (signedSum u β e J),hcard,norm_normalize (norm_pos_iff.mp hpos),?_⟩
  intro i hi
  apply merge_angle (oriented_unit hu e i) (hb i) (width_le_subset hb hi) hL ht.le
  have hsmall : ‖signedSum u β e (J.erase i)‖ ≤ sin (∑ j ∈ J.erase i, β j) := by
    by_contra! hbad
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩))
  simpa only [signedSum, Finset.sum_erase_eq_sub hi] using hsmall

end SphericalZones
