/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TightFrameZones.Proofs.ProjWitness
import TightFrameZones.Proofs.ProjError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Linarith

/-! # Section 2.4: the kernel projection and the examples after Theorem 2.2 -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ### The frame operator `F = U Uᵀ` and the kernel projection `P = 1 - Uᵀ F⁻¹ U` -/

section KernelFacts

open scoped Matrix

/-- `F = U Uᵀ` is invertible when the poles span: `F x = 0` forces `Uᵀ x = 0`, so `x ⊥ u_i`. -/
private lemma frame_det_ne_zero {u : Fin n → Vec D}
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

private lemma frame_isUnit {u : Fin n → Vec D} (hdet : (frameMatrix u).det ≠ 0) :
    IsUnit (frameMatrix u).det :=
  isUnit_iff_ne_zero.2 hdet

/-- `P` is symmetric. -/
private lemma kernel_transpose (u : Fin n → Vec D) :
    (kernelProjection u)ᵀ = kernelProjection u := by
  have hF : (frameMatrix u)ᵀ = frameMatrix u := by
    simp [frameMatrix, Matrix.transpose_mul]
  simp [kernelProjection, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hF, Matrix.mul_assoc]

/-- `P` is idempotent: with `K = Uᵀ F⁻¹ U`, `K² = Uᵀ F⁻¹ F F⁻¹ U = K`. -/
private lemma kernel_mul_self {u : Fin n → Vec D} (hdet : (frameMatrix u).det ≠ 0) :
    kernelProjection u * kernelProjection u = kernelProjection u := by
  have hinv := Matrix.nonsing_inv_mul _ (frame_isUnit hdet)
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
private lemma kernel_trace {u : Fin n → Vec D} (hdet : (frameMatrix u).det ≠ 0) :
    (kernelProjection u).trace = (n : ℝ) - D := by
  have hmul := Matrix.mul_nonsing_inv _ (frame_isUnit hdet)
  unfold kernelProjection
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show poleMatrix u * (poleMatrix u)ᵀ = frameMatrix u from rfl, hmul]
  simp

/-- An idempotent real square matrix has rank equal to its trace. -/
private lemma rank_eq_trace_of_idem {P : Matrix (Fin n) (Fin n) ℝ} (h : P * P = P) :
    (P.rank : ℝ) = P.trace := by
  have he : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ he).trace, Matrix.rank,
    Matrix.toLin'_apply']

/-- `U P = 0`: `U Uᵀ F⁻¹ U = F F⁻¹ U = U`. -/
private lemma pole_mul_kernel {u : Fin n → Vec D} (hdet : (frameMatrix u).det ≠ 0) :
    poleMatrix u * kernelProjection u = 0 := by
  have hmul := Matrix.mul_nonsing_inv _ (frame_isUnit hdet)
  have hUK : poleMatrix u * ((poleMatrix u)ᵀ * (frameMatrix u)⁻¹ * poleMatrix u) =
      poleMatrix u := by
    calc _ = poleMatrix u * (poleMatrix u)ᵀ * (frameMatrix u)⁻¹ * poleMatrix u := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [show poleMatrix u * (poleMatrix u)ᵀ = frameMatrix u from rfl, hmul,
            Matrix.one_mul]
  unfold kernelProjection
  rw [Matrix.mul_sub, Matrix.mul_one, hUK, sub_self]

/-- `s - P s = Uᵀ F⁻¹ U s`. -/
private lemma sub_kernel_mulVec (u : Fin n → Vec D) (s : Fin n → ℝ) :
    s - kernelProjection u *ᵥ s =
      (poleMatrix u)ᵀ *ᵥ ((frameMatrix u)⁻¹ *ᵥ (poleMatrix u *ᵥ s)) := by
  unfold kernelProjection
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- Pythagoras: if `a ⬝ b = 0` then `a ⬝ a ≤ (a + b) ⬝ (a + b)`. -/
private lemma dot_le_of_orth {a b : Fin n → ℝ} (h : a ⬝ᵥ b = 0) :
    a ⬝ᵥ a ≤ (a + b) ⬝ᵥ (a + b) := by
  have hb : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg fun i _ => mul_self_nonneg (b i)
  rw [add_dotProduct, dotProduct_add, dotProduct_add, h, dotProduct_comm b a, h]
  linarith

/-- `‖P s‖² ≤ ‖s - Uᵀ y‖²`: `s - Uᵀ y = P s + Uᵀ (F⁻¹ U s - y)`, and `U (P s) = 0`. -/
private lemma kernel_pythagoras {u : Fin n → Vec D} (hdet : (frameMatrix u).det ≠ 0)
    (s : Fin n → ℝ) (y : Fin D → ℝ) :
    kernelProjection u *ᵥ s ⬝ᵥ kernelProjection u *ᵥ s ≤
      (s - (poleMatrix u)ᵀ *ᵥ y) ⬝ᵥ (s - (poleMatrix u)ᵀ *ᵥ y) := by
  have hsplit : s - (poleMatrix u)ᵀ *ᵥ y = kernelProjection u *ᵥ s +
      (poleMatrix u)ᵀ *ᵥ ((frameMatrix u)⁻¹ *ᵥ (poleMatrix u *ᵥ s) - y) := by
    rw [Matrix.mulVec_sub, ← sub_kernel_mulVec u s]
    abel
  have horth : kernelProjection u *ᵥ s ⬝ᵥ
      (poleMatrix u)ᵀ *ᵥ ((frameMatrix u)⁻¹ *ᵥ (poleMatrix u *ᵥ s) - y) = 0 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      pole_mul_kernel hdet, Matrix.zero_mulVec, zero_dotProduct]
  rw [hsplit]
  exact dot_le_of_orth horth

/-! ### The diagonal of `P` against `T = trace F⁻¹` -/

/-- `∑_{k,i} M_ki² = trace F⁻¹` for `M = F⁻¹ U`, since `M Mᵀ = F⁻¹ F F⁻¹`. -/
private lemma frobenius_eq_trace {u : Fin n → Vec D} (hdet : (frameMatrix u).det ≠ 0) :
    ∑ k, ∑ i, ((frameMatrix u)⁻¹ * poleMatrix u) k i ^ 2 = (frameMatrix u)⁻¹.trace := by
  set G := (frameMatrix u)⁻¹
  set M := G * poleMatrix u
  have hMM : M * M.transpose = G.transpose := by
    calc M * M.transpose = G * (poleMatrix u * (poleMatrix u).transpose) * G.transpose := by
          simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = G.transpose := by
          rw [show poleMatrix u * (poleMatrix u).transpose = frameMatrix u from rfl,
            Matrix.nonsing_inv_mul _ (frame_isUnit hdet), Matrix.one_mul]
  rw [← Matrix.trace_transpose G, ← hMM]
  simp [Matrix.trace, Matrix.mul_apply, sq]

/-- Cauchy-Schwarz with `‖u_i‖ = 1`: `(1 - P_ii)² = (u_iᵀ M_i)² ≤ ∑_k M_ki²`, `M = F⁻¹ U`. -/
private lemma one_sub_diag_sq_le {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1) (i : Fin n) :
    (1 - kernelProjection u i i) ^ 2 ≤ ∑ k, ((frameMatrix u)⁻¹ * poleMatrix u) k i ^ 2 := by
  have hK : 1 - kernelProjection u i i =
      ∑ k, poleMatrix u k i * ((frameMatrix u)⁻¹ * poleMatrix u) k i := by
    unfold kernelProjection
    rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_sub_cancel, Matrix.mul_assoc,
      Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
  have hU : ∑ k, poleMatrix u k i ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (u i)
    rw [hu i, one_pow] at h
    simpa [poleMatrix] using h.symm
  rw [hK]
  calc _ ≤ (∑ k, poleMatrix u k i ^ 2) * ∑ k, ((frameMatrix u)⁻¹ * poleMatrix u) k i ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [hU, one_mul]

/-- `(1 - P_ii)² ≤ T` for every pole. -/
private lemma one_sub_diag_sq_le_trace {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    (hdet : (frameMatrix u).det ≠ 0) (i : Fin n) :
    (1 - kernelProjection u i i) ^ 2 ≤ (frameMatrix u)⁻¹.trace := by
  rw [← frobenius_eq_trace hdet, Finset.sum_comm]
  refine (one_sub_diag_sq_le hu i).trans ?_
  exact Finset.single_le_sum (f := fun j => ∑ k, ((frameMatrix u)⁻¹ * poleMatrix u) k j ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i)

/-- `∑_i (1 - P_ii) = D`. -/
private lemma sum_one_sub_diag {u : Fin n → Vec D} (hdet : (frameMatrix u).det ≠ 0) :
    ∑ i, (1 - kernelProjection u i i) = D := by
  have htr : ∑ i, kernelProjection u i i = (n : ℝ) - D := kernel_trace hdet
  rw [Finset.sum_sub_distrib, htr]
  simp

/-- `T = trace F⁻¹ > 0`: otherwise every `1 - P_ii` vanishes, against `∑_i (1 - P_ii) = D ≥ 1`. -/
private lemma trace_inv_pos {u : Fin n → Vec D} (hD : 1 ≤ D) (hu : ∀ i, ‖u i‖ = 1)
    (hdet : (frameMatrix u).det ≠ 0) : 0 < (frameMatrix u)⁻¹.trace := by
  refine lt_of_not_ge fun hT => ?_
  have h0 : ∀ i ∈ Finset.univ, 1 - kernelProjection u i i = 0 := fun i _ => by
    have h := one_sub_diag_sq_le_trace hu hdet i
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm (h.trans hT) (sq_nonneg _))
  have hsum := sum_one_sub_diag hdet
  rw [Finset.sum_eq_zero h0] at hsum
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  linarith

end KernelFacts

theorem kernel_projection_facts_proved (u : Fin n → Vec D)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) :
    kernelProjection u * kernelProjection u = kernelProjection u ∧
      (kernelProjection u).transpose = kernelProjection u ∧
      (∀ v, (poleMatrix u).mulVec ((kernelProjection u).mulVec v) = 0) ∧
      (∀ v, (poleMatrix u).mulVec v = 0 → (kernelProjection u).mulVec v = v) ∧
      Matrix.rank (kernelProjection u) = n - D ∧
      (∀ s, s - (kernelProjection u).mulVec s = (poleMatrix u).transpose.mulVec
        ((frameMatrix u)⁻¹.mulVec ((poleMatrix u).mulVec s))) ∧
      ∀ (s : Fin n → ℝ) (y : Fin D → ℝ),
        (kernelProjection u).mulVec s ⬝ᵥ (kernelProjection u).mulVec s ≤
          (s - (poleMatrix u).transpose.mulVec y) ⬝ᵥ (s - (poleMatrix u).transpose.mulVec y) := by
  have hdet := frame_det_ne_zero hspan
  have hP := kernel_mul_self hdet
  refine ⟨hP, kernel_transpose u, fun v => ?_, fun v hv => ?_, ?_, sub_kernel_mulVec u,
    kernel_pythagoras hdet⟩
  · -- `U (P v) = (U P) v = 0`
    rw [Matrix.mulVec_mulVec, pole_mul_kernel hdet, Matrix.zero_mulVec]
  · -- `v - P v = Uᵀ F⁻¹ (U v) = 0`
    have h := sub_kernel_mulVec u v
    rw [hv, Matrix.mulVec_zero, Matrix.mulVec_zero] at h
    exact (sub_eq_zero.1 h).symm
  · -- `rank P = trace P = n - D`
    have h := (rank_eq_trace_of_idem hP).trans (kernel_trace hdet)
    have h2 : ((kernelProjection u).rank : ℝ) + D = n := by linarith
    have h3 : (kernelProjection u).rank + D = n := by exact_mod_cast h2
    omega

/-! ### The example after Theorem 2.2 -/

/-- `Φ ≥ c` and `c' ≤ c` give `Φ ≥ c'`. -/
private lemma phiAtLeast_mono {u : Fin n → Vec D} {β : Fin n → ℝ} {c c' : ℝ}
    (h : PhiAtLeast u β c) (hc : c' ≤ c) : PhiAtLeast u β c' :=
  ⟨h.1, fun K hK => hc.trans (h.2 K hK)⟩

/-- `min(y, π/2) ≤ arcsin y` for `y ≥ 0`: `sin x ≤ x` below `1`, and `arcsin = π/2` above. -/
private lemma min_le_arcsin {y : ℝ} (hy : 0 ≤ y) : min y (π / 2) ≤ arcsin y := by
  rcases le_or_gt y 1 with h1 | h1
  · calc min y (π / 2) ≤ y := min_le_left _ _
      _ = sin (arcsin y) := (sin_arcsin (by linarith) h1).symm
      _ ≤ arcsin y := sin_le (arcsin_nonneg.2 hy)
  · rw [arcsin_of_one_le h1.le]
    exact min_le_right _ _

/-- The hypotheses force `C n ≥ 4/9`: `(1 - P_ii)² ≤ T ≤ C n` and `P_ii ≤ μ ≤ C/n`. -/
private lemma four_ninths_le {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1)
    (hdet : (frameMatrix u).det ≠ 0) {C : ℝ} (hC : 0 < C)
    (hμ : (⨆ i, kernelProjection u i i) ≤ C / n) (hT : (frameMatrix u)⁻¹.trace ≤ C * n)
    (hn4 : 4 ≤ n) : 4 / 9 ≤ C * n := by
  have i0 : Fin n := ⟨0, by omega⟩
  have hsq := (one_sub_diag_sq_le_trace hu hdet i0).trans hT
  have hdiag : kernelProjection u i0 i0 ≤ C / n :=
    (le_ciSup (f := fun k => kernelProjection u k k) (Finite.bddAbove_range _) i0).trans hμ
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hCn : C / n ≤ C / 4 := div_le_div_of_nonneg_left hC.le (by norm_num) hn
  refine le_of_not_gt fun hlt => ?_
  have hC9 : C < 1 / 9 := by nlinarith
  nlinarith

/-- `a² ((1 - b/a) / (c a)) = (a - b) / c`. -/
private lemma bound_identity {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    a * a * ((1 - b / a) / (c * a)) = (a - b) / c := by
  field_simp

/-- The example after Theorem 2.2 (proved here, restated below in the paper's order). -/
private lemma example_bound (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (C : ℝ) (hC : 0 < C)
    (hμ : (⨆ i, kernelProjection u i i) ≤ C / n) (hT : (frameMatrix u)⁻¹.trace ≤ C * n)
    (hn4 : 4 ≤ n) (hnq : C * ((n : ℝ) - D) ≤ n) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiAtLeast u (common n α)
      ((Real.sqrt n - Real.sqrt (C * ((n : ℝ) - D))) / Real.sqrt C) := by
  have hdet := frame_det_ne_zero hspan
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hsC : 0 < √C := Real.sqrt_pos.2 hC
  -- the excess `q = n - D = trace P = rank P` is nonnegative
  have hq0 : 0 ≤ (n : ℝ) - D := by
    rw [← kernel_trace hdet, ← rank_eq_trace_of_idem (kernel_mul_self hdet)]
    positivity
  have hT0 := trace_inv_pos (by omega) hu hdet
  have hCn := four_ninths_le hu hdet hC hμ hT hn4
  -- `D̄ ≤ √(μ q) ≤ √(C q) / √n`
  have hDbar : meanSupError u ≤ √(C * ((n : ℝ) - D)) / √(n : ℝ) := by
    refine ((theorem_2_2_error_proved hD u hu hspan hn4).trans (min_le_left _ _)).trans ?_
    rw [← Real.sqrt_div' _ hn0.le]
    refine Real.sqrt_le_sqrt ?_
    calc (⨆ i, kernelProjection u i i) * ((n : ℝ) - D) ≤ C / n * ((n : ℝ) - D) :=
          mul_le_mul_of_nonneg_right hμ hq0
      _ = C * ((n : ℝ) - D) / n := by ring
  -- `a = 1 - √(C q)/√n ∈ [0, 1]` and `a ≤ [1 - D̄]_+`
  have hb0 : 0 ≤ √(C * ((n : ℝ) - D)) / √(n : ℝ) := by positivity
  have ha0 : 0 ≤ 1 - √(C * ((n : ℝ) - D)) / √(n : ℝ) := by
    rw [sub_nonneg, div_le_one hsn]
    exact Real.sqrt_le_sqrt hnq
  have ha : 1 - √(C * ((n : ℝ) - D)) / √(n : ℝ) ≤ pos (1 - meanSupError u) :=
    le_trans (by linarith) (le_max_left _ _)
  -- `√T ≤ √(C n) = √C √n`
  have hTle : √(frameMatrix u)⁻¹.trace ≤ √C * √(n : ℝ) := by
    rw [← Real.sqrt_mul hC.le]
    exact Real.sqrt_le_sqrt hT
  -- `y₀ = a / (√C √n) ≤ y = [1 - D̄]_+ / √T`, and `0 ≤ y₀ ≤ 3/2 < π/2`
  have hy : (1 - √(C * ((n : ℝ) - D)) / √(n : ℝ)) / (√C * √(n : ℝ)) ≤
      pos (1 - meanSupError u) / √(frameMatrix u)⁻¹.trace :=
    div_le_div₀ (le_max_right _ _) ha (Real.sqrt_pos.2 hT0) hTle
  have hy0 : 0 ≤ (1 - √(C * ((n : ℝ) - D)) / √(n : ℝ)) / (√C * √(n : ℝ)) := by positivity
  have h23 : 2 / 3 ≤ √C * √(n : ℝ) := by
    rw [← Real.sqrt_mul hC.le]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hy0π : (1 - √(C * ((n : ℝ) - D)) / √(n : ℝ)) / (√C * √(n : ℝ)) ≤ π / 2 := by
    calc _ ≤ 1 / (2 / 3) := div_le_div₀ (by norm_num) (by linarith) (by norm_num) h23
      _ ≤ π / 2 := by linarith [Real.pi_gt_three]
  -- `y₀ ≤ arcsin y`
  have harc : (1 - √(C * ((n : ℝ) - D)) / √(n : ℝ)) / (√C * √(n : ℝ)) ≤
      arcsin (pos (1 - meanSupError u) / √(frameMatrix u)⁻¹.trace) :=
    calc _ = min ((1 - √(C * ((n : ℝ) - D)) / √(n : ℝ)) / (√C * √(n : ℝ))) (π / 2) :=
          (min_eq_left hy0π).symm
      _ ≤ min (pos (1 - meanSupError u) / √(frameMatrix u)⁻¹.trace) (π / 2) :=
          min_le_min hy le_rfl
      _ ≤ _ := min_le_arcsin (hy0.trans hy)
  -- `n y₀ = (√n - √(C q)) / √C`, and the first assertion of Theorem 2.2
  refine phiAtLeast_mono (theorem_2_2_phi_proved hD u hu hspan hn4 α hα hαL) ?_
  calc (√(n : ℝ) - √(C * ((n : ℝ) - D))) / √C
      = √(n : ℝ) * √(n : ℝ) *
          ((1 - √(C * ((n : ℝ) - D)) / √(n : ℝ)) / (√C * √(n : ℝ))) :=
        (bound_identity hsn hsC).symm
    _ = n * ((1 - √(C * ((n : ℝ) - D)) / √(n : ℝ)) / (√C * √(n : ℝ))) := by
        rw [Real.mul_self_sqrt hn0.le]
    _ ≤ n * arcsin (pos (1 - meanSupError u) / √(frameMatrix u)⁻¹.trace) :=
        mul_le_mul_of_nonneg_left harc hn0.le

theorem theorem_2_2_large_n_proved (C : ℝ) (hC : 0 < C) (q : ℕ) :
    ∃ N : ℕ, ∀ (D n : ℕ) (u : Fin n → Vec D), 2 ≤ D → (∀ i, ‖u i‖ = 1) →
      Submodule.span ℝ (Set.range u) = ⊤ → n = D + q →
      (⨆ i, kernelProjection u i i) ≤ C / n → (frameMatrix u)⁻¹.trace ≤ C * n → N ≤ n →
      ∀ α : ℝ, 0 ≤ α → α ≤ L → componentBound u (common n α) := by
  -- `√N ≥ √(C q) + 2 √C` makes the bound of the example at least `2 ≥ π/2 = L`
  refine ⟨⌈(√(C * q) + 2 * √C) ^ 2⌉₊ + 4, ?_⟩
  intro D n u hD hu hspan hnq hμ hT hN α hα hαL
  have hq : (n : ℝ) - D = q := by
    rw [hnq]
    push_cast
    ring
  have hn4 : 4 ≤ n := by omega
  have hsC : 0 < √C := Real.sqrt_pos.2 hC
  have hbig : (√(C * q) + 2 * √C) ^ 2 ≤ n := by
    have h1 := Nat.le_ceil ((√(C * q) + 2 * √C) ^ 2)
    have h2 : ((⌈(√(C * q) + 2 * √C) ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (show ⌈(√(C * q) + 2 * √C) ^ 2⌉₊ ≤ n by omega)
    linarith
  have hsn : √(C * q) + 2 * √C ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le hbig
  have hCq : C * q ≤ n := by
    have hsq := Real.sq_sqrt (show 0 ≤ C * q by positivity)
    nlinarith [Real.sqrt_nonneg (C * q)]
  have hex := example_bound hD u hu hspan C hC hμ hT hn4 (by rw [hq]; exact hCq)
    α hα hαL
  rw [hq] at hex
  refine componentBound_of_phiAtLeast (phiAtLeast_mono hex ?_)
  have hL : L ≤ 2 := by
    unfold L
    linarith [Real.pi_le_four]
  rw [le_div_iff₀ hsC]
  nlinarith

theorem theorem_2_2_example_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (C : ℝ) (hC : 0 < C)
    (hμ : (⨆ i, kernelProjection u i i) ≤ C / n) (hT : (frameMatrix u)⁻¹.trace ≤ C * n)
    (hn4 : 4 ≤ n) (hnq : C * ((n : ℝ) - D) ≤ n) (α : ℝ) (hα : 0 ≤ α) (hαL : α ≤ L) :
    PhiAtLeast u (common n α)
      ((Real.sqrt n - Real.sqrt (C * ((n : ℝ) - D))) / Real.sqrt C) :=
  example_bound hD u hu hspan C hC hμ hT hn4 hnq α hα hαL

end TightFrameZones
