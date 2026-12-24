/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Section 5.1: two choices of center -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ### The point `z_w = U G⁻¹ w` of the span of independent unit vectors -/

/-- `z_w = ∑ (G⁻¹ w)_i v_i`. -/
private def zvec {d : ℕ} (v : Fin d → Vec D) (w : Fin d → ℝ) : Vec D :=
  ∑ i, ((gram v)⁻¹.mulVec w) i • v i

/-- Pairing a combination of the `v i` with `v j` applies the Gram matrix. -/
private lemma inner_sum_smul {d : ℕ} (v : Fin d → Vec D) (c : Fin d → ℝ) (j : Fin d) :
    ⟪v j, ∑ i, c i • v i⟫ = (gram v).mulVec c j := by
  simp only [inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, gram, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The Gram matrix of independent vectors is invertible. -/
private lemma gram_det_isUnit {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v) :
    IsUnit (gram v).det := by
  have h : (Matrix.gram ℝ v).det ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hind
  exact isUnit_iff_ne_zero.mpr h

/-- `⟪v_j, z_w⟫ = w_j`. -/
private lemma inner_zvec {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v)
    (w : Fin d → ℝ) (j : Fin d) : ⟪v j, zvec v w⟫ = w j := by
  rw [zvec, inner_sum_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (gram_det_isUnit hind), Matrix.one_mulVec]

/-- `‖z_w‖² = w ⬝ G⁻¹ w`. -/
private lemma norm_zvec_sq {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v)
    (w : Fin d → ℝ) : ‖zvec v w‖ ^ 2 = w ⬝ᵥ (gram v)⁻¹.mulVec w := by
  rw [← real_inner_self_eq_norm_sq]
  have h1 : ⟪zvec v w, zvec v w⟫ = ∑ i, ((gram v)⁻¹.mulVec w) i * ⟪v i, zvec v w⟫ := by
    show ⟪∑ i, ((gram v)⁻¹.mulVec w) i • v i, zvec v w⟫ = _
    simp only [sum_inner, real_inner_smul_left]
  rw [h1, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_zvec hind, mul_comm]

/-- `|w|_S = ‖z_w‖`. -/
private lemma sqrt_form {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v)
    (w : Fin d → ℝ) : Real.sqrt (w ⬝ᵥ (gram v)⁻¹.mulVec w) = ‖zvec v w‖ := by
  rw [← norm_zvec_sq hind, Real.sqrt_sq (norm_nonneg _)]

/-- `|w_i| ≤ |w|_S`, by pairing `z_w` with the unit vector `v_i`. -/
private lemma abs_le_norm_zvec {d : ℕ} {v : Fin d → Vec D} (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (w : Fin d → ℝ) (i : Fin d) : |w i| ≤ ‖zvec v w‖ := by
  have h := abs_real_inner_le_norm (v i) (zvec v w)
  rwa [inner_zvec hind, hv i, one_mul] at h

private lemma abs_le_sqrt_form {d : ℕ} {v : Fin d → Vec D} (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (w : Fin d → ℝ) (i : Fin d) :
    |w i| ≤ Real.sqrt (w ⬝ᵥ (gram v)⁻¹.mulVec w) := by
  rw [sqrt_form hind]
  exact abs_le_norm_zvec hv hind w i

/-! ### Signs -/

private lemma abs_signVec {d : ℕ} (s : Signs d) (i : Fin d) : |signVec s i| = 1 := by
  unfold signVec
  cases s i <;> simp

private lemma signVec_mul_self {d : ℕ} (s : Signs d) (i : Fin d) :
    signVec s i * signVec s i = 1 := by
  unfold signVec
  cases s i <;> simp

private lemma inner_oriented {d : ℕ} (v : Fin d → Vec D) (s : Signs d) (i : Fin d)
    (y : Vec D) : ⟪oriented v s i, y⟫ = signVec s i * ⟪v i, y⟫ := by
  unfold oriented signVec
  cases s i <;> simp

private lemma inner_oriented_zvec {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v)
    (s : Signs d) (w : Fin d → ℝ) (i : Fin d) :
    ⟪oriented v s i, zvec v w⟫ = signVec s i * w i := by
  rw [inner_oriented, inner_zvec hind]

/-! ### From a center to a lower bound on the radius -/

/-- A nonzero point of norm at most one, with nonnegative signed scalar products whose arcsines
are at least `β_i + r`, gives `r ≤ radius`: normalizing only increases those scalar products. -/
private lemma le_radius_of_point {d : ℕ} {v : Fin d → Vec D} (hv : ∀ i, ‖v i‖ = 1)
    (hd : 1 ≤ d) {β : Fin d → ℝ} {s : Signs d} {y : Vec D} {r : ℝ} (hy : y ≠ 0)
    (hy1 : ‖y‖ ≤ 1) (hpos : ∀ i, 0 ≤ ⟪oriented v s i, y⟫)
    (h : ∀ i, β i + r ≤ arcsin ⟪oriented v s i, y⟫) : r ≤ radius v β s := by
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨x, hx⟩ : ∃ x : Vec D, x = ‖y‖⁻¹ • y := ⟨_, rfl⟩
  have hx1 : ‖x‖ = 1 := by
    rw [hx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny.ne']
  refine le_radius_of_fits hd ⟨hx1, fun i => ?_⟩
  have hoi : ‖oriented v s i‖ = 1 := oriented_unit hv s i
  -- normalizing can only increase a nonnegative scalar product
  have hge : ⟪oriented v s i, y⟫ ≤ ⟪x, oriented v s i⟫ := by
    have hc : ⟪y, oriented v s i⟫ = ⟪oriented v s i, y⟫ := real_inner_comm _ _
    rw [hx, real_inner_smul_left, hc]
    exact le_mul_of_one_le_left (hpos i) ((one_le_inv₀ hny).mpr hy1)
  have hang : angle x (oriented v s i) = π / 2 - arcsin ⟪x, oriented v s i⟫ := by
    rw [angle, hx1, hoi, mul_one, div_one, arccos_eq_pi_div_two_sub_arcsin]
  have hmono := monotone_arcsin hge
  have hLpi : L = π / 2 := rfl
  rw [hang]
  linarith [h i]

/-! ### Elementary trigonometry -/

/-- `tan x < 2x` on `(0, π/4]`: `sin x < x ≤ 2x - x³ ≤ 2x cos x`. -/
private lemma tan_lt_two_mul_aux (x : ℝ) (hx : 0 < x) (hx' : x ≤ π / 4) : tan x < 2 * x := by
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hx1 : x ≤ 1 := by linarith [pi_le_four]
  rw [tan_eq_sin_div_cos, div_lt_iff₀ hc]
  nlinarith [sin_lt hx, mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := x)) hx.le,
    mul_nonneg hx.le (mul_nonneg (sub_nonneg.2 hx1) (add_pos one_pos hx).le)]

/-- The half-angle formula `(1 - sin β) / cos β = tan ((L - β) / 2)`. -/
private lemma half_angle {b : ℝ} (h0 : 0 ≤ b) (h1 : b < L) :
    (1 - sin b) / cos b = tan ((L - b) / 2) := by
  have hLpi : L = π / 2 := rfl
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (L - b) / 2 := ⟨_, rfl⟩
  rw [← hθ]
  have hb : b = π / 2 - 2 * θ := by rw [hθ, hLpi]; ring
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [hb, sin_pi_div_two_sub, cos_pi_div_two_sub, cos_two_mul, sin_two_mul, tan_eq_sin_div_cos,
    div_eq_div_iff (mul_pos (mul_pos two_pos hs) hc).ne' hc.ne']
  linear_combination (-2 * cos θ) * sin_sq_add_cos_sq θ

/-! ### The sensitive radius `ρ = [1 - |a|_S]_+ / |b|_S` -/

/-- If `ρ = [1 - A]_+ / B` is positive then `B > 0`, `A < 1` and `ρ B = 1 - A`. -/
private lemma rho_facts {A B : ℝ} (h : 0 < pos (1 - A) / B) (hB0 : 0 ≤ B) :
    0 < B ∧ A < 1 ∧ pos (1 - A) / B * B = 1 - A ∧ pos (1 - A) = 1 - A := by
  have hB : 0 < B := by
    rcases hB0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', div_zero] at h
      exact absurd h (lt_irrefl 0)
  have hnum : 0 < pos (1 - A) := by
    have := mul_pos h hB
    rwa [div_mul_cancel₀ _ hB.ne'] at this
  have hA : A < 1 := by
    unfold pos at hnum
    rcases lt_max_iff.mp hnum with h1 | h1 <;> linarith
  have hpe : pos (1 - A) = 1 - A := max_eq_left (by linarith)
  exact ⟨hB, hA, by rw [div_mul_cancel₀ _ hB.ne', hpe], hpe⟩

/-- `ρ ≤ (1 - sin β_i) / cos β_i = tan ((L - β_i) / 2) < L - β_i`. -/
private lemma steps_core {d : ℕ} {v : Fin d → Vec D} (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) {β : Fin d → ℝ} (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i < L)
    {s : Signs d} {a b : Fin d → ℝ} (ha : ∀ i, a i = signVec s i * sin (β i))
    (hb' : ∀ i, b i = signVec s i * cos (β i)) (i : Fin d)
    (hρ : 0 < pos (1 - ‖zvec v a‖) / ‖zvec v b‖) :
    pos (1 - ‖zvec v a‖) / ‖zvec v b‖ ≤ tan ((L - β i) / 2) ∧
      tan ((L - β i) / 2) < L - β i := by
  have hLpi : L = π / 2 := rfl
  obtain ⟨-, -, -, hpe⟩ := rho_facts hρ (norm_nonneg _)
  have hsin : 0 ≤ sin (β i) :=
    sin_nonneg_of_nonneg_of_le_pi (hb i) (by linarith [hL i, pi_pos])
  have hcos : 0 < cos (β i) := cos_pos_of_mem_Ioo ⟨by linarith [hb i, pi_pos], by linarith [hL i]⟩
  -- each coordinate is at most the inverse-Gram norm
  have hA : sin (β i) ≤ ‖zvec v a‖ := by
    have h := abs_le_norm_zvec hv hind a i
    rwa [ha, abs_mul, abs_signVec, one_mul, abs_of_nonneg hsin] at h
  have hB : cos (β i) ≤ ‖zvec v b‖ := by
    have h := abs_le_norm_zvec hv hind b i
    rwa [hb', abs_mul, abs_signVec, one_mul, abs_of_nonneg hcos.le] at h
  refine ⟨?_, ?_⟩
  · rw [hpe, ← half_angle (hb i) (hL i)]
    exact div_le_div₀ (by linarith [sin_le_one (β i)]) (by linarith) hcos hB
  · have h := tan_lt_two_mul_aux ((L - β i) / 2) (by linarith [hL i]) (by linarith [hb i])
    linarith

/-- The center `z = U G⁻¹ (a cos ρ + b sin ρ)` has `‖z‖ ≤ 1` and signed scalar products
`sin (β_i + ρ)`; normalizing it shows `ρ ≤ radius`. -/
private lemma bound_core {d : ℕ} {v : Fin d → Vec D} (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (hd : 1 ≤ d) {β : Fin d → ℝ} (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i < L) {s : Signs d} {a b : Fin d → ℝ} (ha : ∀ i, a i = signVec s i * sin (β i))
    (hb' : ∀ i, b i = signVec s i * cos (β i)) :
    pos (1 - ‖zvec v a‖) / ‖zvec v b‖ ≤ radius v β s := by
  have hρ0 : 0 ≤ pos (1 - ‖zvec v a‖) / ‖zvec v b‖ :=
    div_nonneg (le_max_right _ _) (norm_nonneg _)
  rcases hρ0.lt_or_eq with hρ | hρ
  swap
  · rw [← hρ]
    exact radius_nonneg _ _ _
  have hstep : ∀ i, pos (1 - ‖zvec v a‖) / ‖zvec v b‖ < L - β i := fun i =>
    (steps_core hv hind hb hL ha hb' i hρ).1.trans_lt (steps_core hv hind hb hL ha hb' i hρ).2
  obtain ⟨-, -, hρB, -⟩ := rho_facts hρ (norm_nonneg _)
  set ρ := pos (1 - ‖zvec v a‖) / ‖zvec v b‖ with hρdef
  have hLpi : L = π / 2 := rfl
  have hρL : ρ < π / 2 := by linarith [hstep ⟨0, hd⟩, hb ⟨0, hd⟩]
  have hcρ : 0 ≤ cos ρ := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hρL⟩).le
  have hsρ : 0 ≤ sin ρ := sin_nonneg_of_nonneg_of_le_pi hρ.le (by linarith [pi_pos])
  obtain ⟨y, hy⟩ : ∃ y : Vec D, y = cos ρ • zvec v a + sin ρ • zvec v b := ⟨_, rfl⟩
  -- signed scalar products: `s_i ⟪v_i, y⟫ = sin β_i cos ρ + cos β_i sin ρ`
  have hyi : ∀ i, ⟪oriented v s i, y⟫ = sin (β i + ρ) := by
    intro i
    rw [hy, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_oriented_zvec hind, inner_oriented_zvec hind, ha, hb', sin_add]
    linear_combination (sin (β i) * cos ρ + cos (β i) * sin ρ) * signVec_mul_self s i
  -- the triangle inequality for the inverse-Gram norm, with `ρ B = 1 - A`
  have hyn : ‖y‖ ≤ 1 := by
    rw [hy]
    calc ‖cos ρ • zvec v a + sin ρ • zvec v b‖
        ≤ ‖cos ρ • zvec v a‖ + ‖sin ρ • zvec v b‖ := norm_add_le _ _
      _ = cos ρ * ‖zvec v a‖ + sin ρ * ‖zvec v b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hcρ, Real.norm_of_nonneg hsρ]
      _ ≤ 1 * ‖zvec v a‖ + ρ * ‖zvec v b‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (cos_le_one ρ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (sin_le hρ.le) (norm_nonneg _))
      _ = 1 := by rw [hρB]; ring
  have hsinpos : ∀ i, 0 < sin (β i + ρ) := fun i =>
    sin_pos_of_pos_of_lt_pi (by linarith [hb i]) (by linarith [hstep i, pi_pos])
  have hy0 : y ≠ 0 := by
    intro h0
    have h := hyi ⟨0, hd⟩
    rw [h0, inner_zero_right] at h
    linarith [hsinpos ⟨0, hd⟩]
  refine le_radius_of_point hv hd hy0 hyn (fun i => by rw [hyi i]; exact (hsinpos i).le)
    (fun i => ?_)
  rw [hyi i, arcsin_sin (by linarith [hb i, pi_pos]) (by linarith [hstep i])]

/-! ### The theorems -/

theorem simple_center_proved (hD : 2 ≤ D) {d : ℕ} (v : Fin d → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (hd : 1 ≤ d) (β : Fin d → ℝ) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i ≤ L) (s : Signs d) :
    1 ≤ signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s) ∧
      (∃ x : Vec D, ‖x‖ = 1 ∧ ∀ i, ⟪oriented v s i, x⟫ =
        1 / Real.sqrt (signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s))) ∧
      pos (farc (signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s)) - ⨆ i, β i) ≤ radius v β s := by
  -- the dimension and width hypotheses are not needed for this bound
  have _ := hD
  have _ := hb
  have _ := hL
  -- the center `z_s` has every signed scalar product equal to one
  have hz : ∀ i, ⟪oriented v s i, zvec v (signVec s)⟫ = 1 := fun i => by
    rw [inner_oriented_zvec hind, signVec_mul_self]
  have hN : 1 ≤ ‖zvec v (signVec s)‖ := by
    have h := abs_le_norm_zvec hv hind (signVec s) ⟨0, hd⟩
    rwa [abs_signVec] at h
  have hNpos : 0 < ‖zvec v (signVec s)‖ := by linarith
  rw [← norm_zvec_sq hind, Real.sqrt_sq (norm_nonneg _)]
  -- the normalized center `x = z_s / |s|_S`
  obtain ⟨x, hx⟩ : ∃ x : Vec D, x = ‖zvec v (signVec s)‖⁻¹ • zvec v (signVec s) := ⟨_, rfl⟩
  have hx1 : ‖x‖ = 1 := by
    rw [hx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hNpos.ne']
  have hxi : ∀ i, ⟪oriented v s i, x⟫ = ‖zvec v (signVec s)‖⁻¹ := fun i => by
    rw [hx, real_inner_smul_right, hz, mul_one]
  have hf : farc (‖zvec v (signVec s)‖ ^ 2) = arcsin ‖zvec v (signVec s)‖⁻¹ := by
    rw [farc, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨by nlinarith, ⟨x, hx1, fun i => by rw [hxi, one_div]⟩, ?_⟩
  rw [hf]
  -- `Fits` with `r = f(|s|_S²) - max β`, since `β_i ≤ max β`
  have hx0 : x ≠ 0 := by
    rw [← norm_ne_zero_iff, hx1]
    exact one_ne_zero
  refine max_le (le_radius_of_point hv hd hx0 hx1.le (fun i => by rw [hxi]; positivity)
    (fun i => ?_)) (radius_nonneg _ _ _)
  rw [hxi]
  linarith [le_ciSup (Finite.bddAbove_range β) i]

theorem sensitive_bound_proved (hD : 2 ≤ D) {d : ℕ} (v : Fin d → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (hd : 1 ≤ d) (β : Fin d → ℝ) (hb : ∀ i, 0 ≤ β i)
    (hL : ∀ i, β i < L) (s : Signs d) :
    pos (1 - Real.sqrt ((fun i => signVec s i * sin (β i)) ⬝ᵥ
        (gram v)⁻¹.mulVec (fun i => signVec s i * sin (β i)))) /
      Real.sqrt ((fun i => signVec s i * cos (β i)) ⬝ᵥ
        (gram v)⁻¹.mulVec (fun i => signVec s i * cos (β i))) ≤ radius v β s := by
  have _ := hD
  rw [sqrt_form hind, sqrt_form hind]
  exact bound_core hv hind hd hb hL (fun _ => rfl) (fun _ => rfl)

theorem sensitive_steps_proved {d : ℕ} (v : Fin d → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (β : Fin d → ℝ) (hb : ∀ i, 0 ≤ β i) (hL : ∀ i, β i < L)
    (s : Signs d) :
    (∀ (w : Fin d → ℝ) (i : Fin d), |w i| ≤ Real.sqrt (w ⬝ᵥ (gram v)⁻¹.mulVec w)) ∧
      ∀ i, 0 < pos (1 - Real.sqrt ((fun i => signVec s i * sin (β i)) ⬝ᵥ
          (gram v)⁻¹.mulVec (fun i => signVec s i * sin (β i)))) /
        Real.sqrt ((fun i => signVec s i * cos (β i)) ⬝ᵥ
          (gram v)⁻¹.mulVec (fun i => signVec s i * cos (β i))) →
      pos (1 - Real.sqrt ((fun i => signVec s i * sin (β i)) ⬝ᵥ
          (gram v)⁻¹.mulVec (fun i => signVec s i * sin (β i)))) /
        Real.sqrt ((fun i => signVec s i * cos (β i)) ⬝ᵥ
          (gram v)⁻¹.mulVec (fun i => signVec s i * cos (β i))) ≤ tan ((L - β i) / 2) ∧
      tan ((L - β i) / 2) < L - β i := by
  refine ⟨abs_le_sqrt_form hv hind, fun i hρ => ?_⟩
  rw [sqrt_form hind, sqrt_form hind] at hρ ⊢
  exact steps_core hv hind hb hL (fun _ => rfl) (fun _ => rfl) i hρ

theorem tan_lt_two_mul_proved (x : ℝ) (hx : 0 < x) (hx' : x ≤ π / 4) : tan x < 2 * x :=
  tan_lt_two_mul_aux x hx hx'

end TightFrameZones
