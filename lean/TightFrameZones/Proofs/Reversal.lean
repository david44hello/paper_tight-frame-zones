/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import SphericalZones.Radius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Common widths with tight-frame poles: reversing one sign

The printed route of the main theorem: a signed sum of maximum norm, and for each pole one explicit
center for the sign pattern that reverses just that pole. Everything is stated for the sign-pattern
functional `total`; the bridge to connected components is proved separately. -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {N n : ℕ} {u : Fin n → Vec N}

/-! ## A ball from lower bounds on the signed products -/

theorem angle_le_arccos_of_le {x v : Vec N} {c : ℝ} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (h : c ≤ ⟪v, x⟫) : angle x v ≤ arccos c := by
  have hxv : angle x v = arccos ⟪v, x⟫ := by
    simp [angle, hx, hv, real_inner_comm]
  rw [hxv]
  exact arccos_le_arccos h

/-- At common half-width `α`, a unit point whose signed products are at least `c` is the center
of an open ball of radius `arcsin c - α` inside the signed cell. -/
theorem fits_of_le_inner {e : Signs n} {x : Vec N} {c α : ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hx : ‖x‖ = 1) (h : ∀ i, c ≤ ⟪oriented u e i, x⟫) :
    Fits u (fun _ => α) e x (arcsin c - α) := by
  refine ⟨hx, fun i => ?_⟩
  have h1 := angle_le_arccos_of_le hx (oriented_unit hu e i) (h i)
  rw [arccos_eq_pi_div_two_sub_arcsin] at h1
  show angle x (oriented u e i) + α + (arcsin c - α) ≤ π / 2
  linarith

/-- The half-width plus the signed radius is at least any nonnegative lower bound `c` of the
signed products at some unit point. -/
theorem le_width_add_radius {e : Signs n} {x : Vec N} {c α : ℝ} (hn : 1 ≤ n)
    (hu : ∀ i, ‖u i‖ = 1) (hx : ‖x‖ = 1) (hc : 0 ≤ c)
    (h : ∀ i, c ≤ ⟪oriented u e i, x⟫) :
    c ≤ α + radius u (fun _ => α) e := by
  have hc1 : c ≤ 1 := by
    have h0 := (h ⟨0, hn⟩).trans (real_inner_le_norm _ _)
    rwa [oriented_unit hu, hx, one_mul] at h0
  have hs : c ≤ arcsin c := by
    have h2 := sin_le (arcsin_nonneg.mpr hc)
    rwa [sin_arcsin (by linarith) hc1] at h2
  have hr := le_radius_of_fits hn (fits_of_le_inner (α := α) hu hx h)
  linarith

/-! ## Counting chosen sign patterns once -/

/-- A set of sign patterns with no antipodal pair counts each of its radii once in `total`. -/
theorem width_add_sum_radius_le (u : Fin n → Vec N) (β : Fin n → ℝ) (T : Finset (Signs n))
    (hT : ∀ e ∈ T, reverseSigns e ∉ T) :
    (∑ i, β i) + ∑ e ∈ T, radius u β e ≤ total u β := by
  classical
  have hdisj : Disjoint T (T.image reverseSigns) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he'
    exact hT f hf he
  have himg : ∑ e ∈ T.image reverseSigns, radius u β e = ∑ e ∈ T, radius u β e := by
    rw [Finset.sum_image fun a _ b _ hab => by simpa using congrArg reverseSigns hab]
    exact Finset.sum_congr rfl fun e _ => radius_neg_sign u β e
  have hsub : ∑ e ∈ T ∪ T.image reverseSigns, radius u β e ≤ ∑ e : Signs n, radius u β e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun e _ _ => radius_nonneg u β e
  rw [Finset.sum_union hdisj, himg] at hsub
  unfold total
  linarith

/-- Equation (3) in the form used: at most `n` antipode-free patterns, common half-width. -/
theorem sum_width_add_radius_le (u : Fin n → Vec N) {α : ℝ} (hα : 0 ≤ α)
    (T : Finset (Signs n)) (hT : ∀ e ∈ T, reverseSigns e ∉ T) (hcard : T.card ≤ n) :
    ∑ e ∈ T, (α + radius u (fun _ => α) e) ≤ total u (fun _ => α) := by
  have h := width_add_sum_radius_le u (fun _ => α) T hT
  have hc : (T.card : ℝ) * α ≤ n * α :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hα
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-! ## Upper frame bounds -/

/-- The upper frame bound with constant `κ`. -/
def FrameBound (w : Fin n → Vec N) (κ : ℝ) : Prop :=
  ∀ c : Fin n → ℝ, ‖∑ i, c i • w i‖ ^ 2 ≤ κ * ∑ i, c i ^ 2

/-- Tightness on the pole span gives the upper frame bound. -/
theorem frameBound_of_tight {κ : ℝ} (hκ : 0 ≤ κ)
    (ht : ∀ x ∈ Submodule.span ℝ (Set.range u), ∑ i, ⟪u i, x⟫ ^ 2 = κ * ‖x‖ ^ 2) :
    FrameBound u κ := by
  intro c
  have hmem : ∑ i, c i • u i ∈ Submodule.span ℝ (Set.range u) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hyy : ‖∑ i, c i • u i‖ ^ 2 = ∑ i, c i * ⟪u i, ∑ j, c j • u j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [real_inner_smul_left]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c fun i => ⟪u i, ∑ j, c j • u j⟫
  rw [← hyy, ht _ hmem] at hcs
  rcases (sq_nonneg ‖∑ i, c i • u i‖).lt_or_eq with hpos | hzero
  · have h2 : ‖∑ i, c i • u i‖ ^ 2 * ‖∑ i, c i • u i‖ ^ 2 ≤
        (κ * ∑ i, c i ^ 2) * ‖∑ i, c i • u i‖ ^ 2 := by
      calc ‖∑ i, c i • u i‖ ^ 2 * ‖∑ i, c i • u i‖ ^ 2
          = (‖∑ i, c i • u i‖ ^ 2) ^ 2 := by ring
        _ ≤ (∑ i, c i ^ 2) * (κ * ‖∑ i, c i • u i‖ ^ 2) := hcs
        _ = (κ * ∑ i, c i ^ 2) * ‖∑ i, c i • u i‖ ^ 2 := by ring
    exact le_of_mul_le_mul_right h2 hpos
  · rw [← hzero]
    exact mul_nonneg hκ (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The real sign of a Boolean. -/
def signValue (b : Bool) : ℝ := if b then 1 else -1

theorem signValue_sq (b : Bool) : signValue b ^ 2 = 1 := by
  cases b <;> norm_num [signValue]

theorem oriented_eq_smul (w : Fin n → Vec N) (e : Signs n) (i : Fin n) :
    oriented w e i = signValue (e i) • w i := by
  unfold oriented signValue
  by_cases h : e i <;> simp [h]

/-- Changing signs of the poles keeps the frame bound. -/
theorem FrameBound.reorient {w : Fin n → Vec N} {κ : ℝ} (hF : FrameBound w κ) (e : Signs n) :
    FrameBound (oriented w e) κ := by
  intro c
  have h := hF fun i => c i * signValue (e i)
  have h1 : ∑ i, c i • oriented w e i = ∑ i, (c i * signValue (e i)) • w i := by
    simp only [oriented_eq_smul, smul_smul]
  have h2 : ∑ i, (c i * signValue (e i)) ^ 2 = ∑ i, c i ^ 2 := by
    simp only [mul_pow, signValue_sq, mul_one]
  rw [h1]
  rw [h2] at h
  exact h

/-- Two distinct unit vectors of a frame with constant `κ` have scalar product at most `κ - 1`. -/
theorem FrameBound.inner_le {w : Fin n → Vec N} {κ : ℝ} (hF : FrameBound w κ)
    (hw : ∀ i, ‖w i‖ = 1) {i j : Fin n} (hij : i ≠ j) : ⟪w i, w j⟫ ≤ κ - 1 := by
  classical
  let c : Fin n → ℝ := fun k => if k = i ∨ k = j then 1 else 0
  have hsum : ∑ k, c k • w k = w i + w j := by
    rw [Fintype.sum_eq_add i j hij]
    · simp [c]
    · intro k hk
      simp [c, hk.1, hk.2]
  have hsq : ∑ k, c k ^ 2 = 2 := by
    rw [Fintype.sum_eq_add i j hij]
    · norm_num [c]
    · intro k hk
      simp [c, hk.1, hk.2]
  have h := hF c
  rw [hsum, hsq, norm_add_sq_real, hw i, hw j] at h
  linarith

/-! ## Reversing one sign -/

/-- Reverse the `i`th sign. -/
def flipAt (e : Signs n) (i : Fin n) : Signs n := fun j => if j = i then !(e j) else e j

theorem oriented_flipAt (w : Fin n → Vec N) (e : Signs n) (i j : Fin n) :
    oriented w (flipAt e i) j = if j = i then -oriented w e j else oriented w e j := by
  unfold flipAt oriented
  by_cases hj : j = i
  · subst hj
    by_cases he : e j <;> simp [he]
  · simp [hj]

theorem sum_oriented_flipAt (w : Fin n → Vec N) (e : Signs n) (i : Fin n) :
    ∑ j, oriented w (flipAt e i) j = ∑ j, oriented w e j - (2 : ℝ) • oriented w e i := by
  classical
  have hterm : ∀ j, oriented w (flipAt e i) j =
      oriented w e j - if j = i then (2 : ℝ) • oriented w e j else 0 := by
    intro j
    rw [oriented_flipAt]
    by_cases hj : j = i
    · rw [ite_eq_left hj, ite_eq_left hj, two_smul]
      abel
    · rw [ite_eq_right hj, ite_eq_right hj, sub_zero]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

theorem flipAt_injective (e : Signs n) : Function.Injective (flipAt e) := by
  intro i j hij
  by_contra hne
  have h := congrFun hij i
  simp only [flipAt, ite_eq_right hne] at h
  cases hb : e i <;> simp [hb] at h

theorem exists_ne_ne_of_three_le (hn : 3 ≤ n) (i j : Fin n) : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
    intro k _
    by_cases hk : k = i
    · simp [hk]
    · simp [h k hk]
  have h1 := Finset.card_le_card hsub
  have h2 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem exists_ne_of_two_le (hn : 2 ≤ n) (i : Fin n) : ∃ k : Fin n, k ≠ i := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have := h0.trans h1.symm
  simp [Fin.ext_iff] at this

/-- For `n ≥ 3` no reversed pattern is the antipode of another (or of itself). -/
theorem reverse_flipAt_ne_flipAt (hn : 3 ≤ n) (e : Signs n) (i j : Fin n) :
    reverseSigns (flipAt e i) ≠ flipAt e j := by
  obtain ⟨k, hki, hkj⟩ := exists_ne_ne_of_three_le hn i j
  intro h
  have hk := congrFun h k
  simp only [reverseSigns, flipAt, ite_eq_right hki, ite_eq_right hkj] at hk
  cases hb : e k <;> simp [hb] at hk

theorem self_ne_flipAt (e : Signs n) (i : Fin n) : e ≠ flipAt e i := by
  intro h
  have hi := congrFun h i
  simp only [flipAt] at hi
  cases hb : e i <;> simp [hb] at hi

theorem reverse_ne_flipAt (hn : 2 ≤ n) (e : Signs n) (i : Fin n) :
    reverseSigns e ≠ flipAt e i := by
  obtain ⟨k, hk⟩ := exists_ne_of_two_le hn i
  intro h
  have h1 := congrFun h k
  simp only [reverseSigns, flipAt, ite_eq_right hk] at h1
  cases hb : e k <;> simp [hb] at h1

theorem reverse_flipAt_ne (hn : 2 ≤ n) (e : Signs n) (i : Fin n) :
    reverseSigns (flipAt e i) ≠ e := by
  obtain ⟨k, hk⟩ := exists_ne_of_two_le hn i
  intro h
  have h1 := congrFun h k
  simp only [reverseSigns, flipAt, ite_eq_right hk] at h1
  cases hb : e k <;> simp [hb] at h1

/-! ## The signed sum of maximum norm and the centers -/

section Centers
variable {o : Fin n → Vec N} {κ : ℝ}

/-- Maximality against one reversal gives `a_i ≥ 1`. -/
theorem one_le_inner_of_max (hou : ∀ i, ‖o i‖ = 1)
    (hmax : ∀ i, ‖∑ j, o j - (2 : ℝ) • o i‖ ≤ ‖∑ j, o j‖) (i : Fin n) :
    1 ≤ ⟪o i, ∑ j, o j⟫ := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hmax i) 2
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hou i, real_inner_comm] at h2
  norm_num at h2
  linarith

theorem sum_inner_sum (o : Fin n → Vec N) : ∑ i, ⟪o i, ∑ j, o j⟫ = ‖∑ j, o j‖ ^ 2 := by
  rw [← sum_inner, real_inner_self_eq_norm_sq]

theorem norm_sum_sq_le (hF : FrameBound o κ) : ‖∑ j, o j‖ ^ 2 ≤ κ * n := by
  have h := hF fun _ => 1
  simpa using h

/-- The coefficient `c_i = (1 + a_i)/(1 + ρ)`, with `1 + ρ = κ`. -/
def coef (o : Fin n → Vec N) (κ : ℝ) (i : Fin n) : ℝ := (1 + ⟪o i, ∑ k, o k⟫) / κ

/-- The center `w_i = v - c_i u_i`. -/
def ctr (o : Fin n → Vec N) (κ : ℝ) (i : Fin n) : Vec N := ∑ k, o k - coef o κ i • o i

/-- The common lower bound `b_i = (1 - ρ a_i)/(1 + ρ)`. -/
def bval (o : Fin n → Vec N) (κ : ℝ) (i : Fin n) : ℝ := (1 - (κ - 1) * ⟪o i, ∑ k, o k⟫) / κ

theorem coef_nonneg (hκ : 1 ≤ κ) (ha : ∀ j, 1 ≤ ⟪o j, ∑ k, o k⟫) (i : Fin n) :
    0 ≤ coef o κ i :=
  div_nonneg (by linarith [ha i]) (by linarith)

/-- The reversed scalar product at the center equals `b_i`. -/
theorem inner_neg_ctr (hou : ∀ i, ‖o i‖ = 1) (hκ : 1 ≤ κ) (i : Fin n) :
    ⟪-o i, ctr o κ i⟫ = bval o κ i := by
  have hκ0 : κ ≠ 0 := by linarith
  unfold ctr bval coef
  rw [inner_neg_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hou i]
  field_simp
  ring

/-- The other scalar products at the center are at least `b_i`. -/
theorem bval_le_inner_ctr (hou : ∀ i, ‖o i‖ = 1) (hF : FrameBound o κ) (hκ : 1 ≤ κ)
    (ha : ∀ j, 1 ≤ ⟪o j, ∑ k, o k⟫) {i j : Fin n} (hji : j ≠ i) :
    bval o κ i ≤ ⟪o j, ctr o κ i⟫ := by
  have hκ0 : κ ≠ 0 := by linarith
  have hc := coef_nonneg hκ ha i
  have hij := hF.inner_le hou hji
  have h1 : ⟪o j, ctr o κ i⟫ = ⟪o j, ∑ k, o k⟫ - coef o κ i * ⟪o j, o i⟫ := by
    unfold ctr
    rw [inner_sub_right, real_inner_smul_right]
  have hb : bval o κ i = 1 - coef o κ i * (κ - 1) := by
    unfold bval coef
    field_simp
    ring
  rw [h1, hb]
  have := mul_le_mul_of_nonneg_left hij hc
  linarith [ha j]

/-- The center is no longer than the signed sum. -/
theorem norm_ctr_le (hou : ∀ i, ‖o i‖ = 1) (hκ : 1 ≤ κ)
    (ha : ∀ j, 1 ≤ ⟪o j, ∑ k, o k⟫) (i : Fin n) :
    ‖ctr o κ i‖ ≤ ‖∑ k, o k‖ := by
  have hc := coef_nonneg hκ ha i
  have hsq : ‖ctr o κ i‖ ^ 2 =
      ‖∑ k, o k‖ ^ 2 - 2 * coef o κ i * ⟪o i, ∑ k, o k⟫ + coef o κ i ^ 2 := by
    unfold ctr
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, hou i, real_inner_comm,
      Real.norm_eq_abs, abs_of_nonneg hc]
    ring
  have hc2 : coef o κ i ≤ 2 * ⟪o i, ∑ k, o k⟫ := by
    unfold coef
    rw [div_le_iff₀ (by linarith)]
    nlinarith [ha i]
  have hle : ‖ctr o κ i‖ ^ 2 ≤ ‖∑ k, o k‖ ^ 2 := by
    rw [hsq]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hle

end Centers

/-- The radius bound for one reversed pattern: `α + radius ≥ [b_i]_+ / t`. -/
theorem reversal_radius (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1) {o : Fin n → Vec N} {κ α : ℝ}
    (hou : ∀ j, ‖o j‖ = 1) (hF : FrameBound o κ) (hκ : 1 ≤ κ) (hα : 0 ≤ α)
    (ha : ∀ j, 1 ≤ ⟪o j, ∑ k, o k⟫) {f : Signs n} {i : Fin n}
    (hf : ∀ j, oriented u f j = if j = i then -o j else o j) :
    max (bval o κ i) 0 / ‖∑ k, o k‖ ≤ α + radius u (fun _ => α) f := by
  have hrad := radius_nonneg u (fun _ => α) f
  rcases le_or_gt (bval o κ i) 0 with hb | hb
  · rw [max_eq_right hb, zero_div]
    linarith
  · rw [max_eq_left hb.le]
    have hneg := inner_neg_ctr hou hκ i
    have hall : ∀ j, bval o κ i ≤ ⟪oriented u f j, ctr o κ i⟫ := by
      intro j
      rw [hf j]
      by_cases hj : j = i
      · subst hj
        rw [ite_eq_left rfl, hneg]
      · rw [ite_eq_right hj]
        exact bval_le_inner_ctr hou hF hκ ha hj
    have hw0 : ctr o κ i ≠ 0 := by
      intro h0
      rw [h0, inner_zero_right] at hneg
      linarith
    have hwpos : 0 < ‖ctr o κ i‖ := norm_pos_iff.mpr hw0
    have hwle := norm_ctr_le hou hκ ha i
    have htpos : 0 < ‖∑ k, o k‖ := hwpos.trans_le hwle
    have hx : ‖‖ctr o κ i‖⁻¹ • ctr o κ i‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hw0
    apply le_width_add_radius hn hu hx (div_nonneg hb.le htpos.le)
    intro j
    have h1 : ⟪oriented u f j, ‖ctr o κ i‖⁻¹ • ctr o κ i⟫ =
        ⟪oriented u f j, ctr o κ i⟫ / ‖ctr o κ i‖ := by
      rw [real_inner_smul_right, div_eq_inv_mul]
    rw [h1]
    calc bval o κ i / ‖∑ k, o k‖ ≤ bval o κ i / ‖ctr o κ i‖ :=
          div_le_div_of_nonneg_left hb.le hwpos hwle
      _ ≤ ⟪oriented u f j, ctr o κ i⟫ / ‖ctr o κ i‖ :=
          div_le_div_of_nonneg_right (hall j) hwpos.le

/-- The construction behind Theorem 1.1 and Corollary 2.1: the maximizing signs `e₀`, the norm
`t` of their signed sum, the all-positive bound `1/t`, and the `n` reversal bounds. -/
theorem reversal_core (hn : 3 ≤ n) (hu : ∀ i, ‖u i‖ = 1) {κ α : ℝ}
    (hF : FrameBound u κ) (hα : 0 ≤ α) :
    ∃ e₀ : Signs n, ∃ t : ℝ, 0 < t ∧ t ^ 2 ≤ κ * n ∧ 1 ≤ κ ∧
      1 / t ≤ α + radius u (fun _ => α) e₀ ∧
      ∃ b : Fin n → ℝ, κ * ∑ i, b i = n - (κ - 1) * t ^ 2 ∧
        ∀ i, max (b i) 0 / t ≤ α + radius u (fun _ => α) (flipAt e₀ i) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨e₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun e : Signs n => ‖∑ i, oriented u e i‖) Finset.univ_nonempty
  have hou := oriented_unit hu e₀
  have hFo := hF.reorient e₀
  have hmax' : ∀ i, ‖∑ j, oriented u e₀ j - (2 : ℝ) • oriented u e₀ i‖ ≤
      ‖∑ j, oriented u e₀ j‖ := by
    intro i
    have h := hmax (flipAt e₀ i) (Finset.mem_univ _)
    rwa [sum_oriented_flipAt] at h
  have ha := one_le_inner_of_max hou hmax'
  have hsum := sum_inner_sum (oriented u e₀)
  have hle := norm_sum_sq_le hFo
  have hnt : (n : ℝ) ≤ ‖∑ j, oriented u e₀ j‖ ^ 2 := by
    rw [← hsum]
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => ha i
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hκ : 1 ≤ κ := by
    have h1 : (n : ℝ) * 1 ≤ n * κ := by linarith
    exact le_of_mul_le_mul_left h1 hn0
  have htpos : 0 < ‖∑ j, oriented u e₀ j‖ := by
    by_contra h0
    have h00 : ‖∑ j, oriented u e₀ j‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [h00] at hnt
    linarith
  refine ⟨e₀, ‖∑ j, oriented u e₀ j‖, htpos, hle, hκ, ?_, bval (oriented u e₀) κ, ?_, ?_⟩
  · have hv0 : ∑ j, oriented u e₀ j ≠ 0 := norm_pos_iff.mp htpos
    apply le_width_add_radius hn1 hu (norm_smul_inv_norm (𝕜 := ℝ) hv0) (by positivity)
    intro j
    rw [real_inner_smul_right, one_div]
    exact le_mul_of_one_le_right (inv_nonneg.mpr htpos.le) (ha j)
  · have hκ0 : κ ≠ 0 := by linarith
    have hone : ∑ _i : Fin n, (1 : ℝ) = n := by simp
    simp only [bval]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hone]
    field_simp
  · intro i
    exact reversal_radius hn1 hu hou hFo hκ hα ha (oriented_flipAt u e₀ i)

/-- Summing the `n` reversal bounds. -/
theorem reversal_sum_bound (hn : 3 ≤ n) (hu : ∀ i, ‖u i‖ = 1) {κ α : ℝ}
    (hF : FrameBound u κ) (hα : 0 ≤ α) :
    ∃ t : ℝ, 0 < t ∧ t ^ 2 ≤ κ * n ∧ 1 ≤ κ ∧
      (n - (κ - 1) * t ^ 2) / (κ * t) ≤ total u (fun _ => α) := by
  classical
  obtain ⟨e₀, t, ht, ht2, hκ, -, b, hb, hflip⟩ := reversal_core hn hu hF hα
  refine ⟨t, ht, ht2, hκ, ?_⟩
  have hκ0 : κ ≠ 0 := by linarith
  have hT : ∀ e ∈ Finset.univ.image (flipAt e₀),
      reverseSigns e ∉ Finset.univ.image (flipAt e₀) := by
    intro e he he'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp he'
    exact reverse_flipAt_ne_flipAt hn e₀ i j hj.symm
  have hcard : (Finset.univ.image (flipAt e₀)).card ≤ n := by
    rw [Finset.card_image_of_injective _ (flipAt_injective e₀)]
    simp
  have hsum := sum_width_add_radius_le u hα _ hT hcard
  rw [Finset.sum_image fun i _ j _ h => flipAt_injective e₀ h] at hsum
  have hb' : (n - (κ - 1) * t ^ 2) / (κ * t) = ∑ i, b i / t := by
    rw [← Finset.sum_div, ← hb]
    field_simp
  rw [hb']
  calc ∑ i, b i / t ≤ ∑ i, max (b i) 0 / t := Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_right (le_max_left _ _) ht.le
    _ ≤ ∑ i, (α + radius u (fun _ => α) (flipAt e₀ i)) :=
        Finset.sum_le_sum fun i _ => hflip i
    _ ≤ total u (fun _ => α) := hsum

/-! ## From the norm bound to the rank form -/

/-- Tightness forces a positive rank parameter once there is a pole. -/
theorem rank_pos_of_tight {d : ℕ} (hn : 1 ≤ n) (hu : ∀ i, ‖u i‖ = 1)
    (htight : ∀ x ∈ Submodule.span ℝ (Set.range u), ∑ i, ⟪u i, x⟫ ^ 2 = (n / d : ℝ) * ‖x‖ ^ 2) :
    0 < d := by
  by_contra h0
  have hd : d = 0 := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  have h := htight (u i₀) (Submodule.subset_span ⟨i₀, rfl⟩)
  rw [hd, Nat.cast_zero, div_zero, zero_mul] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h i₀
    (Finset.mem_univ _)
  rw [real_inner_self_eq_norm_sq, hu i₀] at h0
  norm_num at h0

/-- The two consequences of `t^2 ≤ (n/d) n` used in the main theorem and its corollary. -/
theorem rank_bounds_of_norm {d : ℕ} {t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (ht2 : t ^ 2 ≤ (n / d : ℝ) * n) (hκ : 1 ≤ (n / d : ℝ)) :
    √(d : ℝ) / n ≤ 1 / t ∧
      √(d : ℝ) * (1 / (1 + ((n : ℝ) - d) / d) - ((n : ℝ) - d) / d) ≤
        (n - ((n / d : ℝ) - 1) * t ^ 2) / ((n / d : ℝ) * t) := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hD.ne'
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg n)
    rw [this, zero_div] at hκ
    linarith
  set κ : ℝ := (n : ℝ) / d with hκdef
  have hκ0 : 0 < κ := by linarith
  have hκne : κ ≠ 0 := hκ0.ne'
  have hsD : 0 < √(d : ℝ) := Real.sqrt_pos.mpr hD
  have hsq : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hD.le
  have hnκ : (n : ℝ) = κ * d := by rw [hκdef]; field_simp
  have htD : t * √(d : ℝ) ≤ n := by
    have h2 : (t * √(d : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow, hsq]
      calc t ^ 2 * d ≤ (κ * n) * d := mul_le_mul_of_nonneg_right ht2 hD.le
        _ = (n : ℝ) ^ 2 := by rw [hnκ]; ring
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (mul_pos ht hsD).le, Real.sqrt_sq (Nat.cast_nonneg _)] at h3
  have htk : t ≤ κ * √(d : ℝ) := by
    have h3 : t * √(d : ℝ) ≤ κ * √(d : ℝ) * √(d : ℝ) := by
      calc t * √(d : ℝ) ≤ n := htD
        _ = κ * √(d : ℝ) * √(d : ℝ) := by rw [mul_assoc, ← sq, hsq, hnκ]
    exact le_of_mul_le_mul_right h3 hsD
  constructor
  · rw [div_le_div_iff₀ hn0 ht]
    linarith
  · have hρ : 0 ≤ κ - 1 := by linarith
    have hρdef : ((n : ℝ) - d) / d = κ - 1 := by rw [hκdef]; field_simp
    have h1ρ : 1 + ((n : ℝ) - d) / d = κ := by rw [hρdef]; ring
    rw [h1ρ, hρdef, le_div_iff₀ (mul_pos hκ0 ht)]
    have e1 : √(d : ℝ) * (1 / κ - (κ - 1)) * (κ * t) =
        t * √(d : ℝ) - (κ - 1) * (κ * √(d : ℝ) * t) := by
      field_simp
    rw [e1]
    have h2 : (κ - 1) * t ^ 2 ≤ (κ - 1) * (κ * √(d : ℝ) * t) := by
      apply mul_le_mul_of_nonneg_left _ hρ
      rw [sq]
      exact mul_le_mul_of_nonneg_right htk ht.le
    linarith

/-- Theorem 1.1, the linear bound (2): `Φ ≥ √d · g(q/d)` for a tight frame and `n ≥ 3`. -/
theorem linear_bound {d : ℕ} {α : ℝ} (hn : 3 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (hα : 0 ≤ α)
    (htight : ∀ x ∈ Submodule.span ℝ (Set.range u), ∑ i, ⟪u i, x⟫ ^ 2 = (n / d : ℝ) * ‖x‖ ^ 2) :
    √(d : ℝ) * (1 / (1 + ((n : ℝ) - d) / d) - ((n : ℝ) - d) / d) ≤ total u (fun _ => α) := by
  have hd := rank_pos_of_tight (by omega) hu htight
  have hF := frameBound_of_tight (by positivity) htight
  obtain ⟨t, ht, ht2, hκ, h⟩ := reversal_sum_bound hn hu hF hα
  exact (rank_bounds_of_norm hd ht ht2 hκ).2.trans h

/-- Dropping a smallest term keeps at least the fraction `(n-1)/n` of a sum of `n` reals. -/
theorem exists_drop_min (hn : 1 ≤ n) (Y : Fin n → ℝ) :
    ∃ i₀ : Fin n, ((n : ℝ) - 1) / n * ∑ i, Y i ≤ ∑ i ∈ Finset.univ.erase i₀, Y i := by
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ Y
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨i₀, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : (n : ℝ) * Y i₀ ≤ ∑ i, Y i := by
    have h := Finset.card_nsmul_le_sum Finset.univ Y (Y i₀) fun i _ => hmin i (Finset.mem_univ _)
    simpa using h
  have herase : ∑ i ∈ Finset.univ.erase i₀, Y i = ∑ i, Y i - Y i₀ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    ring
  rw [herase, div_mul_eq_mul_div, div_le_iff₀ hn0]
  linarith

/-- The bound in the proof of Corollary 2.1: the all-positive pattern and the largest `n - 1`
reversal radii give `Φ ≥ (√d/n) (1 + (n-1) g(q/d))`. -/
theorem plus_one_bound {d : ℕ} {α : ℝ} (hn : 3 ≤ n) (hu : ∀ i, ‖u i‖ = 1) (hα : 0 ≤ α)
    (htight : ∀ x ∈ Submodule.span ℝ (Set.range u), ∑ i, ⟪u i, x⟫ ^ 2 = (n / d : ℝ) * ‖x‖ ^ 2) :
    √(d : ℝ) / n * (1 + ((n : ℝ) - 1) * (1 / (1 + ((n : ℝ) - d) / d) - ((n : ℝ) - d) / d)) ≤
      total u (fun _ => α) := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hd := rank_pos_of_tight (by omega) hu htight
  have hF := frameBound_of_tight (by positivity) htight
  obtain ⟨e₀, t, ht, ht2, hκ, h0, b, hb, hflip⟩ := reversal_core hn hu hF hα
  have hκ0 : (n / d : ℝ) ≠ 0 := by linarith
  obtain ⟨hpos, hlin⟩ := rank_bounds_of_norm hd ht ht2 hκ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- the sum of all reversal terms
  have hYsum : √(d : ℝ) * (1 / (1 + ((n : ℝ) - d) / d) - ((n : ℝ) - d) / d) ≤
      ∑ i, (α + radius u (fun _ => α) (flipAt e₀ i)) := by
    refine hlin.trans ?_
    have hb' : (n - ((n / d : ℝ) - 1) * t ^ 2) / ((n / d : ℝ) * t) = ∑ i, b i / t := by
      rw [← Finset.sum_div, ← hb]
      field_simp
    rw [hb']
    exact Finset.sum_le_sum fun i _ =>
      (div_le_div_of_nonneg_right (le_max_left _ _) ht.le).trans (hflip i)
  -- drop the smallest reversal term
  obtain ⟨i₀, hdrop⟩ := exists_drop_min (by omega : 1 ≤ n)
    (fun i => α + radius u (fun _ => α) (flipAt e₀ i))
  -- the chosen patterns
  let T : Finset (Signs n) := insert e₀ ((Finset.univ.erase i₀).image (flipAt e₀))
  have hnotin : e₀ ∉ (Finset.univ.erase i₀).image (flipAt e₀) := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact self_ne_flipAt e₀ i hi.symm
  have hT : ∀ e ∈ T, reverseSigns e ∉ T := by
    intro e he he'
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Finset.mem_insert.mp he' with h | h
      · exact reverseSigns_ne (by omega) e h
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
        exact reverse_ne_flipAt hn2 e j hj.symm
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
      rcases Finset.mem_insert.mp he' with h | h
      · exact reverse_flipAt_ne hn2 e₀ i h
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
        exact reverse_flipAt_ne_flipAt hn e₀ i j hj.symm
  have hinj : Set.InjOn (flipAt e₀) ↑(Finset.univ.erase i₀) :=
    fun i _ j _ h => flipAt_injective e₀ h
  have hcard : T.card ≤ n := by
    rw [Finset.card_insert_of_notMem hnotin, Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hsum := sum_width_add_radius_le u hα T hT hcard
  rw [Finset.sum_insert hnotin, Finset.sum_image hinj] at hsum
  -- assemble
  have hcoef : 0 ≤ ((n : ℝ) - 1) / n := by
    apply div_nonneg _ hn0.le
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have key : √(d : ℝ) / n *
      (1 + ((n : ℝ) - 1) * (1 / (1 + ((n : ℝ) - d) / d) - ((n : ℝ) - d) / d)) =
      √(d : ℝ) / n + ((n : ℝ) - 1) / n *
        (√(d : ℝ) * (1 / (1 + ((n : ℝ) - d) / d) - ((n : ℝ) - d) / d)) := by
    field_simp
  rw [key]
  have := mul_le_mul_of_nonneg_left hYsum hcoef
  linarith

end TightFrameZones
