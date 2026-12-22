/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Defs.Frame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Theorem 2.2, second assertion: `D ≤ min(√(μ q), √(2 μ log(2n)))` -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators Matrix

variable {D n : ℕ}

/-! ## Sums over independent uniform signs -/

private lemma card_signs : (Fintype.card (Signs n) : ℝ) = 2 ^ n := by
  simp [Signs]

private lemma signVec_mul_self (e : Signs n) (j : Fin n) : signVec e j * signVec e j = 1 := by
  unfold signVec; split <;> norm_num

/-- `∑_s s_j s_l = 2^n δ_jl`: flipping the sign at `j` negates every term when `j ≠ l`. -/
private lemma sum_signVec_mul (j l : Fin n) :
    ∑ e : Signs n, signVec e j * signVec e l = if j = l then (2 : ℝ) ^ n else 0 := by
  split_ifs with hjl
  · subst hjl
    simp [signVec_mul_self]
  · have hinv : Function.Involutive fun e : Signs n => Function.update e j (!e j) :=
      fun e => by simp
    let σ : Equiv.Perm (Signs n) := hinv.toPerm _
    have hneg : ∀ e, signVec (σ e) j * signVec (σ e) l = -(signVec e j * signVec e l) := by
      intro e
      simp only [σ, Function.Involutive.coe_toPerm, signVec, Function.update_self,
        Function.update_of_ne (Ne.symm hjl)]
      cases e j <;> cases e l <;> norm_num
    have h := Equiv.sum_comp σ (fun e => signVec e j * signVec e l)
    simp only [hneg, Finset.sum_neg_distrib] at h
    linarith

/-- Second moment: `∑_s (∑_j c_j s_j)² = 2^n ∑_j c_j²`. -/
private lemma sum_sq_signs (c : Fin n → ℝ) :
    ∑ e : Signs n, (∑ j, c j * signVec e j) ^ 2 = 2 ^ n * ∑ j, c j ^ 2 := by
  calc ∑ e : Signs n, (∑ j, c j * signVec e j) ^ 2
      = ∑ j, ∑ l, c j * c l * ∑ e : Signs n, signVec e j * signVec e l := by
        simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e _ => by ring
    _ = 2 ^ n * ∑ j, c j ^ 2 := by
        simp only [sum_signVec_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- Moment generating function: `∑_s exp(∑_j c_j s_j) = 2^n ∏_j cosh c_j ≤ 2^n exp(∑ c_j²/2)`. -/
private lemma sum_exp_signs_le (c : Fin n → ℝ) :
    ∑ e : Signs n, exp (∑ j, c j * signVec e j) ≤ 2 ^ n * exp ((∑ j, c j ^ 2) / 2) := by
  -- the sum over independent signs factorizes
  have hfac : ∑ e : Signs n, exp (∑ j, c j * signVec e j) =
      ∏ j, ∑ b : Bool, exp (c j * if b then 1 else -1) := by
    rw [Fintype.prod_sum]
    simp only [Real.exp_sum, signVec]
  rw [hfac]
  calc ∏ j, ∑ b : Bool, exp (c j * if b then 1 else -1)
      ≤ ∏ j : Fin n, (2 * exp (c j ^ 2 / 2)) := by
        refine Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => (exp_pos _).le)
          (fun j _ => ?_)
        have h := Real.cosh_le_exp_half_sq (c j)
        rw [Real.cosh_eq] at h
        simp
        linarith
    _ = 2 ^ n * exp ((∑ j, c j ^ 2) / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_div]

/-! ## The frame operator and the kernel projection -/

/-- `F = U Uᵀ` is invertible when the poles span: `F x = 0` forces `Uᵀ x = 0`, so `x ⊥ u_i`. -/
private lemma frameMatrix_det_ne_zero {u : Fin n → Vec D}
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) : (frameMatrix u).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hx0
  -- `xᵀ F x = ‖Uᵀ x‖²`
  have hUx : (poleMatrix u)ᵀ *ᵥ x = 0 := by
    have h1 : x ⬝ᵥ (frameMatrix u *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [frameMatrix, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose] at h1
    exact dotProduct_self_eq_zero.1 h1
  -- the vector `x` is orthogonal to every pole, hence to the whole space
  set w : Vec D := WithLp.toLp 2 x with hw_def
  have hw : ∀ i, ⟪u i, w⟫ = 0 := fun i => by
    have h := congrFun hUx i
    simpa [Matrix.mulVec, dotProduct, poleMatrix, PiLp.inner_apply, hw_def, mul_comm] using h
  have hle : Submodule.span ℝ (Set.range u) ≤ LinearMap.ker (innerₛₗ ℝ w) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp [real_inner_comm, hw i]
  have hmem : w ∈ LinearMap.ker (innerₛₗ ℝ w) := hle (hspan ▸ Submodule.mem_top)
  have hw0 : w = 0 := by simpa using hmem
  simpa [hw_def] using hw0

private lemma frameMatrix_isUnit {u : Fin n → Vec D} (hdet : (frameMatrix u).det ≠ 0) :
    IsUnit (frameMatrix u).det :=
  isUnit_iff_ne_zero.2 hdet

/-- `P` is symmetric. -/
private lemma kernelProjection_transpose (u : Fin n → Vec D) :
    (kernelProjection u)ᵀ = kernelProjection u := by
  have hF : (frameMatrix u)ᵀ = frameMatrix u := by
    simp [frameMatrix, Matrix.transpose_mul]
  simp [kernelProjection, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hF, Matrix.mul_assoc]

/-- `P` is idempotent: with `K = Uᵀ F⁻¹ U`, `K² = Uᵀ F⁻¹ F F⁻¹ U = K`. -/
private lemma kernelProjection_mul_self {u : Fin n → Vec D} (hdet : (frameMatrix u).det ≠ 0) :
    kernelProjection u * kernelProjection u = kernelProjection u := by
  have hinv := Matrix.nonsing_inv_mul _ (frameMatrix_isUnit hdet)
  have hKK : (poleMatrix u)ᵀ * (frameMatrix u)⁻¹ * poleMatrix u *
      ((poleMatrix u)ᵀ * (frameMatrix u)⁻¹ * poleMatrix u) =
      (poleMatrix u)ᵀ * (frameMatrix u)⁻¹ * poleMatrix u := by
    calc _ = (poleMatrix u)ᵀ * ((frameMatrix u)⁻¹ * frameMatrix u) * (frameMatrix u)⁻¹ *
          poleMatrix u := by
          simp only [frameMatrix, Matrix.mul_assoc]
      _ = _ := by rw [hinv, Matrix.mul_one]
  unfold kernelProjection
  rw [sub_mul, mul_sub, mul_sub, hKK]
  simp

/-- `trace P = n - D`, since `trace (Uᵀ F⁻¹ U) = trace (U Uᵀ F⁻¹) = D`. -/
private lemma kernelProjection_trace {u : Fin n → Vec D} (hdet : (frameMatrix u).det ≠ 0) :
    (kernelProjection u).trace = (n : ℝ) - D := by
  have hmul := Matrix.mul_nonsing_inv _ (frameMatrix_isUnit hdet)
  unfold kernelProjection
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show poleMatrix u * (poleMatrix u)ᵀ = frameMatrix u from rfl, hmul]
  simp

/-! ## A symmetric idempotent matrix acting on sign vectors -/

section Projector

variable {P : Matrix (Fin n) (Fin n) ℝ}

/-- `P_ii = ∑_k P_ik²` for a symmetric idempotent `P`. -/
private lemma diag_eq_sum_sq (hT : Pᵀ = P) (hP : P * P = P) (i : Fin n) :
    P i i = ∑ k, P i k ^ 2 := by
  have hsym : ∀ a b, P a b = P b a := fun a b => by
    simpa using congrFun (congrFun hT b) a
  conv_lhs => rw [← hP]
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [hsym k i, sq]

/-- `(Pv)_i² ≤ P_ii ‖Pv‖²`: Cauchy-Schwarz with the row `P e_i`, as `Pv = P(Pv)`. -/
private lemma mulVec_sq_le (hT : Pᵀ = P) (hP : P * P = P) (v : Fin n → ℝ) (i : Fin n) :
    (P *ᵥ v) i ^ 2 ≤ P i i * ∑ k, (P *ᵥ v) k ^ 2 := by
  have h : (P *ᵥ v) i = ∑ k, P i k * (P *ᵥ v) k := by
    conv_lhs => rw [← hP, ← Matrix.mulVec_mulVec]
    rfl
  rw [h, diag_eq_sum_sq hT hP i]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private lemma diag_le_iSup (i : Fin n) : P i i ≤ ⨆ k, P k k :=
  le_ciSup (f := fun k => P k k) (Finite.bddAbove_range _) i

private lemma iSup_diag_nonneg (hT : Pᵀ = P) (hP : P * P = P) (hn : 0 < n) :
    0 ≤ ⨆ k, P k k := by
  have h0 : 0 ≤ P ⟨0, hn⟩ ⟨0, hn⟩ := by
    rw [diag_eq_sum_sq hT hP]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h0.trans (diag_le_iSup _)

/-- `‖Pv‖_∞ ≤ √(μ ‖Pv‖²)`. -/
private lemma supNorm_le (hT : Pᵀ = P) (hP : P * P = P) (hn : 0 < n) (v : Fin n → ℝ) :
    supNorm (P *ᵥ v) ≤ Real.sqrt ((⨆ k, P k k) * ∑ k, (P *ᵥ v) k ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ciSup_le fun i => Real.abs_le_sqrt <| (mulVec_sq_le hT hP v i).trans <|
    mul_le_mul_of_nonneg_right (diag_le_iSup i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `E ‖Ps‖² = trace P`. -/
private lemma sum_sq_mulVec (hT : Pᵀ = P) (hP : P * P = P) :
    ∑ e : Signs n, ∑ k, (P *ᵥ signVec e) k ^ 2 = 2 ^ n * P.trace := by
  rw [Finset.sum_comm, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_sq_signs (fun j => P k j), Matrix.diag_apply, diag_eq_sum_sq hT hP k]

/-- First estimate: `D ≤ √(μ trace P)`, averaging `‖Ps‖_∞ ≤ √μ ‖Ps‖` by Cauchy-Schwarz. -/
private lemma bound_trace (hT : Pᵀ = P) (hP : P * P = P) (hn : 0 < n) :
    (∑ e : Signs n, supNorm (P *ᵥ signVec e)) / 2 ^ n ≤
      Real.sqrt ((⨆ k, P k k) * P.trace) := by
  have hμ := iSup_diag_nonneg hT hP hn
  have hQ : ∀ e : Signs n, 0 ≤ (⨆ k, P k k) * ∑ k, (P *ᵥ signVec e) k ^ 2 := fun e =>
    mul_nonneg hμ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Cauchy-Schwarz over the `2^n` sign patterns
  have hcs : (∑ e : Signs n, Real.sqrt ((⨆ k, P k k) * ∑ k, (P *ᵥ signVec e) k ^ 2)) ^ 2 ≤
      2 ^ n * ((⨆ k, P k k) * (2 ^ n * P.trace)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
      (fun e : Signs n => Real.sqrt ((⨆ k, P k k) * ∑ k, (P *ᵥ signVec e) k ^ 2))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_signs] at h
    rwa [Finset.sum_congr rfl (fun e _ => Real.sq_sqrt (hQ e)), ← Finset.mul_sum,
      sum_sq_mulVec hT hP] at h
  calc (∑ e : Signs n, supNorm (P *ᵥ signVec e)) / 2 ^ n
      ≤ (∑ e : Signs n, Real.sqrt ((⨆ k, P k k) * ∑ k, (P *ᵥ signVec e) k ^ 2)) / 2 ^ n := by
        gcongr with e
        exact supNorm_le hT hP hn _
    _ ≤ Real.sqrt ((⨆ k, P k k) * P.trace) := by
        refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
        rw [div_pow, div_le_iff₀ (by positivity)]
        exact hcs.trans_eq (by ring)

/-- `exp (t ‖v‖_∞) ≤ ∑_i (exp (t v_i) + exp (-t v_i))`. -/
private lemma exp_supNorm_le (hn : 0 < n) (v : Fin n → ℝ) (t : ℝ) :
    exp (t * supNorm v) ≤ ∑ i, (exp (t * v i) + exp (-t * v i)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |v i|)
  rw [supNorm, ← hi]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => by positivity) (Finset.mem_univ i))
  rcases abs_cases (v i) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [exp_pos (-t * v i)]
  · rw [mul_neg, ← neg_mul]
    linarith [exp_pos (t * v i)]

private lemma mul_mulVec_apply (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (v : Fin n → ℝ)
    (i : Fin n) : t * (P *ᵥ v) i = ∑ j, (t * P i j) * v j := by
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- `E exp (t (Ps)_i) ≤ exp (t² P_ii / 2)`. -/
private lemma sum_exp_coord_le (hT : Pᵀ = P) (hP : P * P = P) (t : ℝ) (i : Fin n) :
    ∑ e : Signs n, exp (t * (P *ᵥ signVec e) i) ≤ 2 ^ n * exp (t ^ 2 * P i i / 2) := by
  have hsq : ∑ j, (t * P i j) ^ 2 = t ^ 2 * P i i := by
    rw [diag_eq_sum_sq hT hP i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simpa only [mul_mulVec_apply, hsq] using sum_exp_signs_le (fun j => t * P i j)

/-- `E exp (t ‖Ps‖_∞) ≤ 2n exp (t² μ / 2)`, summed over the `2^n` patterns. -/
private lemma sum_exp_supNorm_le (hT : Pᵀ = P) (hP : P * P = P) (hn : 0 < n) (t : ℝ) :
    ∑ e : Signs n, exp (t * supNorm (P *ᵥ signVec e)) ≤
      2 * n * 2 ^ n * exp (t ^ 2 * (⨆ k, P k k) / 2) := by
  have hcoord : ∀ (s : ℝ) (i : Fin n), ∑ e : Signs n, exp (s * (P *ᵥ signVec e) i) ≤
      2 ^ n * exp (s ^ 2 * (⨆ k, P k k) / 2) := fun s i =>
    (sum_exp_coord_le hT hP s i).trans (by gcongr; exact diag_le_iSup i)
  calc ∑ e : Signs n, exp (t * supNorm (P *ᵥ signVec e))
      ≤ ∑ e : Signs n, ∑ i, (exp (t * (P *ᵥ signVec e) i) +
          exp (-t * (P *ᵥ signVec e) i)) :=
        Finset.sum_le_sum fun e _ => exp_supNorm_le hn _ t
    _ = ∑ i, (∑ e : Signs n, exp (t * (P *ᵥ signVec e) i) +
          ∑ e : Signs n, exp (-t * (P *ᵥ signVec e) i)) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib]
    _ ≤ ∑ _i : Fin n, (2 ^ n * exp (t ^ 2 * (⨆ k, P k k) / 2) +
          2 ^ n * exp (t ^ 2 * (⨆ k, P k k) / 2)) := by
        refine Finset.sum_le_sum fun i _ => add_le_add (hcoord t i) ?_
        simpa only [neg_sq] using hcoord (-t) i
    _ = 2 * n * 2 ^ n * exp (t ^ 2 * (⨆ k, P k k) / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Jensen: `t D ≤ log E exp (t ‖Ps‖_∞) ≤ log (2n) + t² μ / 2`. -/
private lemma mgf_bound (hT : Pᵀ = P) (hP : P * P = P) (hn : 0 < n) (t : ℝ) :
    t * ((∑ e : Signs n, supNorm (P *ᵥ signVec e)) / 2 ^ n) ≤
      Real.log (2 * n) + t ^ 2 * (⨆ k, P k k) / 2 := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have h2n : (0 : ℝ) < 2 * n := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 hn
    linarith
  have hw : ∑ _e : Signs n, 1 / (2 : ℝ) ^ n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_signs]
    field_simp
  have hJ := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Signs n => 1 / (2 : ℝ) ^ n)
    (p := fun e => t * supNorm (P *ᵥ signVec e)) (fun _ _ => by positivity) hw
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log h2n]
  calc exp (t * ((∑ e : Signs n, supNorm (P *ᵥ signVec e)) / 2 ^ n))
      = exp (1 / 2 ^ n * (t * ∑ e : Signs n, supNorm (P *ᵥ signVec e))) := by
        congr 1; ring
    _ ≤ 1 / 2 ^ n * ∑ e : Signs n, exp (t * supNorm (P *ᵥ signVec e)) := hJ
    _ ≤ 1 / 2 ^ n * (2 * n * 2 ^ n * exp (t ^ 2 * (⨆ k, P k k) / 2)) := by
        gcongr
        exact sum_exp_supNorm_le hT hP hn t
    _ = 2 * n * exp (t ^ 2 * (⨆ k, P k k) / 2) := by
        field_simp

/-- Second estimate: `D ≤ √(2 μ log (2n))`, with `t = √(2 log(2n)/μ)`; if `μ = 0` then `P = 0`. -/
private lemma bound_log (hT : Pᵀ = P) (hP : P * P = P) (hn : 0 < n) :
    (∑ e : Signs n, supNorm (P *ᵥ signVec e)) / 2 ^ n ≤
      Real.sqrt (2 * (⨆ k, P k k) * Real.log (2 * n)) := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hL : 0 < Real.log (2 * n) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.log_pos (by linarith)
  rcases (iSup_diag_nonneg hT hP hn).eq_or_lt with h0 | hpos
  · -- `μ = 0`: every `‖Ps‖_∞` vanishes
    refine le_trans ?_ (Real.sqrt_nonneg _)
    rw [div_le_iff₀ hN, zero_mul]
    refine Finset.sum_nonpos fun e _ => (supNorm_le hT hP hn _).trans ?_
    rw [← h0, zero_mul, Real.sqrt_zero]
  · set μ := ⨆ k, P k k
    set L := Real.log (2 * n)
    set t := Real.sqrt (2 * L / μ) with ht_def
    have hμ0 : μ ≠ 0 := hpos.ne'
    have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
    have ht2 : t ^ 2 * μ / 2 = L := by
      rw [ht_def, Real.sq_sqrt (by positivity)]
      field_simp
    have hkey := mgf_bound hT hP hn t
    rw [ht2] at hkey
    -- `√(2 μ L) · t = 2 L`
    have hprod : Real.sqrt (2 * μ * L) * t = 2 * L := by
      rw [ht_def, ← Real.sqrt_mul (by positivity),
        show 2 * μ * L * (2 * L / μ) = (2 * L) ^ 2 by field_simp,
        Real.sqrt_sq (by positivity)]
    refine le_of_mul_le_mul_right ?_ ht
    rw [hprod, mul_comm]
    linarith

end Projector

theorem theorem_2_2_error_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hn : 4 ≤ n) :
    meanSupError u ≤
      min (Real.sqrt ((⨆ i, kernelProjection u i i) * ((n : ℝ) - D)))
        (Real.sqrt (2 * (⨆ i, kernelProjection u i i) * Real.log (2 * n))) := by
  -- the unit norms and `D ≥ 2` are not needed; `n ≥ 4` is used only as `n > 0`
  have _ := hD
  have _ := hu
  have hdet := frameMatrix_det_ne_zero hspan
  have hT := kernelProjection_transpose u
  have hP := kernelProjection_mul_self hdet
  have hn0 : 0 < n := by omega
  refine le_min ?_ ?_
  · rw [← kernelProjection_trace hdet]
    exact bound_trace hT hP hn0
  · exact bound_log hT hP hn0

end TightFrameZones
