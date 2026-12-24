/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Matching
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import TightFrameZones.Proofs.Pairs

/-! # Section 6 examples, from Theorem 6.2, (24), Lemma 6.1 and Cauchy-Binet taken as hypotheses -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open scoped RealInnerProductSpace BigOperators
open scoped Matrix

variable {D n : ℕ}

/-! ### Elementary bounds and bookkeeping -/

private lemma inner_eq_sum (x y : Vec D) : ⟪x, y⟫ = ∑ k, x k * y k := by
  simp [PiLp.inner_apply, mul_comm]

/-- `cos x ≤ 1 - x²/2 + x⁴/24` for `x ≥ 0`. -/
private lemma cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f (t : ℝ) : ℝ := 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hderiv (t : ℝ) : deriv f t = sin t - (t - t ^ 3 / 6) := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv]
    linarith [sin_ge_sub_cube (le_of_lt ht)]
  have h := hmono (by simp) hx hx
  simp only [f] at h
  norm_num at h
  linarith

/-- `sin x ≤ x - x³/6 + x⁵/120` for `x ≥ 0`. -/
private lemma sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120 - sin t
  have hderiv (t : ℝ) : deriv f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    rw [hderiv]
    linarith [cos_le_quartic (le_of_lt ht)]
  have h := hmono (by simp) hx hx
  simp only [f] at h
  norm_num at h
  linarith

/-- `(t^{-1/2})² = t⁻¹` for `t > 0`. -/
private lemma rpow_neg_half_sq {t : ℝ} (ht : 0 < t) : (t ^ (-(1 / 2 : ℝ))) ^ 2 = t⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  norm_num [Real.rpow_neg_one]

private lemma rpow_neg_half_pos {t : ℝ} (ht : 0 < t) : 0 < t ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_pos_of_pos ht _

/-- With the empty matching there is a single product choice. -/
private lemma avgTau_empty {d : ℕ} (f : ((Matching.empty d).edges → Bool) → ℝ)
    (τ0 : (Matching.empty d).edges → Bool) : avgTau (Matching.empty d) f = f τ0 := by
  have hall : ∀ τ : (Matching.empty d).edges → Bool, τ = τ0 := fun τ =>
    funext fun e => absurd e.2 (Finset.notMem_empty _)
  have hcard : (Matching.empty d).edges.card = 0 := Finset.card_empty
  unfold avgTau
  rw [hcard, pow_zero, div_one, Fintype.sum_eq_single τ0 (fun τ h => absurd (hall τ) h)]

private lemma moment_empty {d : ℕ} (τ : (Matching.empty d).edges → Bool)
    (K : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) :
    moment (Matching.empty d) τ K w = ∑ i, K i i * w i ^ 2 := by
  have : IsEmpty (Matching.empty d).edges := ⟨fun e => Finset.notMem_empty _ e.2⟩
  simp [moment]

/-- Reading a family along `S` in increasing order and summing gives the sum over `S`. -/
private lemma sum_orderEmb (g : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ k : Fin S.card, g (S.orderEmbOfFin rfl k) = ∑ i ∈ S, g i := by
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S rfl]
  rw [Finset.sum_image fun a _ b _ h => (S.orderEmbOfFin rfl).injective h]

/-- The determinant of `(1 - b) I + b J`. -/
private lemma det_ite {c : ℕ} {b : ℝ} (hb : 1 - b ≠ 0) :
    (Matrix.of fun k l : Fin c => if k = l then (1 : ℝ) else b).det =
      (1 - b) ^ c * (1 + c * (b / (1 - b))) := by
  have hM : (Matrix.of fun k l : Fin c => if k = l then (1 : ℝ) else b) =
      (1 - b) • (1 + Matrix.replicateCol Unit (fun _ => b / (1 - b)) *
        Matrix.replicateRow Unit (fun _ : Fin c => (1 : ℝ))) := by
    ext k l
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, smul_eq_mul]
    split_ifs <;> field_simp <;> ring
  rw [hM, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin]
  simp [dotProduct]

/-! ### Frame operator facts -/

private lemma frame_quad (u : Fin n → Vec D) (x : Fin D → ℝ) :
    x ⬝ᵥ frameMatrix u *ᵥ x = (poleMatrix u).transpose *ᵥ x ⬝ᵥ (poleMatrix u).transpose *ᵥ x := by
  rw [frameMatrix, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma frame_quad_nonneg (u : Fin n → Vec D) (x : Fin D → ℝ) :
    0 ≤ x ⬝ᵥ frameMatrix u *ᵥ x := by
  rw [frame_quad]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- If the poles span, `Uᵀ x = 0` forces `x = 0`. -/
private lemma eq_zero_of_poleT {u : Fin n → Vec D} (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    {x : Fin D → ℝ} (h : (poleMatrix u).transpose *ᵥ x = 0) : x = 0 := by
  set w : Vec D := WithLp.toLp 2 x with hw_def
  have hw : ∀ i, ⟪u i, w⟫ = 0 := fun i => by
    have h := congrFun h i
    simpa [Matrix.mulVec, dotProduct, poleMatrix, PiLp.inner_apply, hw_def, mul_comm] using h
  have hle : Submodule.span ℝ (Set.range u) ≤ LinearMap.ker (innerₛₗ ℝ w) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp [real_inner_comm, hw i]
  have hmem : w ∈ LinearMap.ker (innerₛₗ ℝ w) := hle (hspan ▸ Submodule.mem_top)
  have hw0 : w = 0 := by simpa using hmem
  simpa [hw_def] using hw0

private lemma frame_quad_pos {u : Fin n → Vec D} (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    {x : Fin D → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ frameMatrix u *ᵥ x := by
  refine lt_of_le_of_ne (frame_quad_nonneg u x) fun h => hx (eq_zero_of_poleT hspan ?_)
  rw [frame_quad] at h
  exact dotProduct_self_eq_zero.1 h.symm

private lemma frame_det_ne {u : Fin n → Vec D} (hspan : Submodule.span ℝ (Set.range u) = ⊤) :
    (frameMatrix u).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h := frame_quad_pos hspan hx0
  rw [hx, dotProduct_zero] at h
  exact lt_irrefl _ h

/-- The diagonal entry `(F⁻¹)_kk` is `zᵀ F z = z_k` for `z = F⁻¹ e_k`. -/
private lemma inv_diag {F : Matrix (Fin D) (Fin D) ℝ} (hF : IsUnit F.det) (k : Fin D) :
    F⁻¹ *ᵥ Pi.single k 1 ⬝ᵥ F *ᵥ (F⁻¹ *ᵥ Pi.single k 1) = F⁻¹ k k ∧
      (F⁻¹ *ᵥ Pi.single k 1) k = F⁻¹ k k ∧ F *ᵥ (F⁻¹ *ᵥ Pi.single k 1) = Pi.single k 1 := by
  have hFz : F *ᵥ (F⁻¹ *ᵥ Pi.single k 1) = Pi.single k 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hF, Matrix.one_mulVec]
  have hz : (F⁻¹ *ᵥ Pi.single k 1) k = F⁻¹ k k := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  refine ⟨?_, hz, hFz⟩
  rw [hFz, dotProduct_single, hz, mul_one]

/-- `zᵀ F z ≥ μ |z|²` from the Rayleigh bound on unit vectors. -/
private lemma quad_ge_of_unit {F : Matrix (Fin D) (Fin D) ℝ} {μ : ℝ}
    (h : ∀ x : Fin D → ℝ, ∑ k, x k ^ 2 = 1 → μ ≤ x ⬝ᵥ F *ᵥ x) (z : Fin D → ℝ) (hz : z ≠ 0) :
    μ * ∑ k, z k ^ 2 ≤ z ⬝ᵥ F *ᵥ z := by
  set s := ∑ k, z k ^ 2 with hs
  have hspos : 0 < s := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hz
    have hk' : z k ≠ 0 := hk
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk')))
      (Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ k))
  set r := Real.sqrt s with hr
  have hrpos : 0 < r := Real.sqrt_pos.2 hspos
  have hunit : ∑ k, (r⁻¹ • z) k ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hs]
    rw [inv_pow, hr, Real.sq_sqrt hspos.le, inv_mul_cancel₀ hspos.ne']
  have h1 := h _ hunit
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  have hr2 : r ^ 2 = s := by rw [hr, Real.sq_sqrt hspos.le]
  have : μ * r ^ 2 ≤ z ⬝ᵥ F *ᵥ z := by
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
    calc μ * r ^ 2 ≤ r ^ 2 * (r⁻¹ * (r⁻¹ * (z ⬝ᵥ F *ᵥ z))) := by linarith
      _ = z ⬝ᵥ F *ᵥ z := by field_simp
  rwa [hr2] at this

/-- A lower bound on `Φ` and a violation give `c < L`. -/
private lemma lt_L_of_phi {u : Fin n → Vec D} {β : Fin n → ℝ} {c : ℝ} (h : PhiAtLeast u β c)
    (hv : ¬ componentBound u β) : c < L := by
  by_contra hge
  exact hv (componentBound_of_phiAtLeast ⟨h.1, fun C hC => le_trans (not_lt.1 hge) (h.2 C hC)⟩)

/-! ### Frames with Gram matrix `(1 - b) I + b J` -/

private lemma gram_eq_mul {m : ℕ} (V : Fin m → Vec D) :
    gram V = (poleMatrix V).transpose * poleMatrix V := by
  ext i j
  simp [gram, poleMatrix, Matrix.mul_apply, inner_eq_sum]

private lemma frame_transpose {m : ℕ} (V : Fin m → Vec D) :
    (frameMatrix V).transpose = frameMatrix V := by
  rw [frameMatrix, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Equality in the frame potential bound: `‖F‖² = (tr F)² / D` forces `F = c I`. -/
private lemma frame_eq_smul {m : ℕ} (V : Fin m → Vec D) (c : ℝ)
    (htr : ∑ i, gram V i i = c * D) (hfp : ∑ i, ∑ j, gram V i j ^ 2 = c ^ 2 * D) :
    frameMatrix V = c • 1 := by
  set P := poleMatrix V
  have hG := gram_eq_mul V
  have hFF : (frameMatrix V * frameMatrix V).trace = c ^ 2 * D := by
    have h1 : frameMatrix V * frameMatrix V = P * (P.transpose * P * P.transpose) := by
      simp only [frameMatrix, P, Matrix.mul_assoc]
    have h2 : P.transpose * P * P.transpose * P = gram V * gram V := by
      rw [hG]
      simp only [P, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, h2, ← hfp]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gram, Matrix.of_apply, sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (V i) (V j)]
  have hF : (frameMatrix V).trace = c * D := by
    rw [frameMatrix, Matrix.trace_mul_comm, ← hG, ← htr]
    rfl
  set Q := frameMatrix V - c • 1 with hQ
  have hQQ : (Q.conjTranspose * Q).trace = 0 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQ, Matrix.transpose_sub, frame_transpose,
      Matrix.transpose_smul, Matrix.transpose_one, sub_mul, mul_sub, mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hFF, hF,
      smul_eq_mul]
    ring
  have h0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 hQQ
  rw [hQ, sub_eq_zero] at h0
  exact h0

private lemma frame_inv_eq {m : ℕ} {V : Fin m → Vec D} {c : ℝ} (hc : c ≠ 0)
    (hF : frameMatrix V = c • 1) : (frameMatrix V)⁻¹ = c⁻¹ • 1 := by
  rw [hF]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- `K_R` for a frame `F = c I`. -/
private lemma kernelK_eq {m : ℕ} {V : Fin m → Vec D} {c : ℝ} (hc : c ≠ 0)
    (hF : frameMatrix V = c • 1) :
    kernelK V = (c⁻¹ * D) • (1 - c⁻¹ • gram V) + (c⁻¹ * c⁻¹) • gram V := by
  rw [kernelK, frame_inv_eq hc hF, gram_eq_mul]
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, smul_smul, mul_one]

private lemma kernelK_diag {m : ℕ} {V : Fin m → Vec D} {c : ℝ} (hc : c ≠ 0)
    (hF : frameMatrix V = c • 1) (hV : ∀ i, ‖V i‖ = 1) (i : Fin m) :
    kernelK V i i = c⁻¹ * D * (1 - c⁻¹) + c⁻¹ * c⁻¹ := by
  rw [kernelK_eq hc hF]
  simp [gram, hV]

private lemma leverage_eq {m : ℕ} {V : Fin m → Vec D} {c : ℝ} (hc : c ≠ 0)
    (hF : frameMatrix V = c • 1) (hV : ∀ i, ‖V i‖ = 1) (k : Fin m) :
    (fun l => V k l) ⬝ᵥ (frameMatrix V)⁻¹.mulVec (fun l => V k l) = c⁻¹ := by
  rw [frame_inv_eq hc hF, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h : ∑ l, V k l * V k l = 1 := by
    rw [← inner_eq_sum, real_inner_self_eq_norm_sq, hV k, one_pow]
  simp only [dotProduct, h, mul_one]

private lemma frame_det_eq {m : ℕ} {V : Fin m → Vec D} {c : ℝ} (hF : frameMatrix V = c • 1) :
    (frameMatrix V).det = c ^ D := by
  rw [hF, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

/-- The Gram matrix of a subfamily of a family with Gram matrix `(1 - b) I + b J`. -/
private lemma gram_sub_eq {m : ℕ} {V : Fin m → Vec D} {b : ℝ}
    (hV : ∀ i j, ⟪V i, V j⟫ = if i = j then 1 else b) (S : Finset (Fin m)) :
    gram (sub V S) = Matrix.of fun k l => if k = l then (1 : ℝ) else b := by
  ext k l
  simp only [gram, sub, Matrix.of_apply, hV, (S.orderEmbOfFin rfl).injective.eq_iff]

private lemma sum_ite_sq {m : ℕ} (b : ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, (if i = j then (1 : ℝ) else b) ^ 2 =
      m + ((m : ℝ) ^ 2 - m) * b ^ 2 := by
  have h : ∀ i j : Fin m, (if i = j then (1 : ℝ) else b) ^ 2 =
      b ^ 2 + (if i = j then 1 - b ^ 2 else 0) := fun i j => by
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A frame `F = c I` with `c ≠ 0` spans. -/
private lemma span_top_of_frame {m : ℕ} {V : Fin m → Vec D} {c : ℝ} (hc : c ≠ 0)
    (hF : frameMatrix V = c • 1) : Submodule.span ℝ (Set.range V) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hFk : ∀ k l, ∑ i, V i k * V i l = c * (if k = l then 1 else 0) := fun k l => by
    have := congrFun (congrFun hF k) l
    simpa [frameMatrix, poleMatrix, Matrix.mul_apply, Matrix.one_apply] using this
  have hx : x = ∑ i, (c⁻¹ * ⟪V i, x⟫) • V i := by
    ext k
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      inner_eq_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h : ∀ i, ∑ j, c⁻¹ * (V j i * x i) * V j k = c⁻¹ * x i * ∑ j, V j i * V j k :=
      fun i => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h, hFk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `x < farc t` from `sin x < t^{-1/2}`. -/
private lemma lt_farc {x t : ℝ} (hx : x ∈ Ico (-(π / 2)) (π / 2)) (h : sin x < t ^ (-(1 / 2 : ℝ))) :
    x < farc t :=
  (lt_arcsin_iff_sin_lt' hx).2 h

/-- `farc t < x` from `t^{-1/2} < sin x`. -/
private lemma farc_lt {x t : ℝ} (hx : x ∈ Ioc (-(π / 2)) (π / 2)) (h : t ^ (-(1 / 2 : ℝ)) < sin x) :
    farc t < x :=
  (arcsin_lt_iff_lt_sin' hx).2 h

private lemma maxWidth_le {β : Fin n → ℝ} {S : Finset (Fin n)} (hS : S.Nonempty) {c : ℝ}
    (h : ∀ i ∈ S, β i ≤ c) : maxWidth β S ≤ c := by
  have : Nonempty S := hS.to_subtype
  exact ciSup_le fun i => h i.1 i.2

private lemma le_maxWidth (β : Fin n → ℝ) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    β i ≤ maxWidth β S :=
  le_ciSup (f := fun j : S => β j) (Set.finite_range _).bddAbove ⟨i, hi⟩

private lemma le_pos (a : ℝ) : a ≤ pos a := le_max_left a 0

/-- Sums along the full family read in increasing order. -/
private lemma sum_sub_univ (x : Fin n → ℝ) (g : ℝ → ℝ) :
    ∑ k, g (sub x (Finset.univ : Finset (Fin n)) k) = ∑ i, g (x i) :=
  sum_orderEmb (fun i => g (x i)) Finset.univ

/-- The frame data of `m` unit poles with Gram matrix `(1 + 1/D) I - (1/D) J` (a simplex). -/
private lemma simplex_frame {m : ℕ} {V : Fin m → Vec D} (hm : (m : ℝ) = D + 1) (hD : 0 < D)
    (hV : ∀ i j, ⟪V i, V j⟫ = if i = j then 1 else -1 / (D : ℝ)) :
    frameMatrix V = ((D + 1) / D : ℝ) • 1 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine frame_eq_smul _ _ ?_ ?_
  · simp only [gram, Matrix.of_apply, hV, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hm]
    field_simp
  · simp only [gram, Matrix.of_apply, hV]
    rw [sum_ite_sq, hm]
    field_simp
    ring

/-! ### Section 6: averaging over the products of a matching -/

private lemma avgTau_eq {d : ℕ} (M : Matching d) (f : (M.edges → Bool) → ℝ) :
    avgTau M f = ∑ τ, ((2 : ℝ) ^ M.edges.card)⁻¹ • f τ := by
  unfold avgTau
  rw [Finset.sum_div]
  simp only [smul_eq_mul, div_eq_inv_mul]

private lemma card_tau {d : ℕ} (M : Matching d) :
    ((Finset.univ : Finset (M.edges → Bool)).card : ℝ) = 2 ^ M.edges.card := by
  simp [Finset.card_univ]

private lemma avgTau_mono {d : ℕ} (M : Matching d) {f g : (M.edges → Bool) → ℝ}
    (h : ∀ τ, f τ ≤ g τ) : avgTau M f ≤ avgTau M g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ _ => h τ) (by positivity)

private lemma avgTau_sub_const {d : ℕ} (M : Matching d) (f : (M.edges → Bool) → ℝ) (c : ℝ) :
    avgTau M (fun τ => f τ - c) = avgTau M f - c := by
  unfold avgTau
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_tau]
  field_simp

/-- The sign `±1` of one product averages to zero. -/
private lemma sum_tau_sign {d : ℕ} (M : Matching d) (e : M.edges) :
    ∑ τ : M.edges → Bool, (if τ e then (1 : ℝ) else -1) = 0 := by
  let σ : (M.edges → Bool) → (M.edges → Bool) := fun τ => Function.update τ e (!τ e)
  have hσ : Function.Involutive σ := fun τ => by
    funext e'
    by_cases h : e' = e
    · subst h
      simp [σ]
    · simp [σ, Function.update_of_ne h]
  have h1 := Equiv.sum_comp (hσ.toPerm σ) (fun τ => if τ e then (1 : ℝ) else -1)
  have h2 : ∀ τ, (if σ τ e then (1 : ℝ) else -1) = -(if τ e then 1 else -1) := fun τ => by
    simp only [σ, Function.update_self]
    cases τ e <;> simp
  have h1' : ∑ τ : M.edges → Bool, (if σ τ e then (1 : ℝ) else -1) =
      ∑ τ : M.edges → Bool, (if τ e then (1 : ℝ) else -1) := h1
  have h3 : ∑ τ : M.edges → Bool, (if σ τ e then (1 : ℝ) else -1) =
      -∑ τ : M.edges → Bool, (if τ e then (1 : ℝ) else -1) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun τ _ => h2 τ
  linarith

/-- `E_τ A_τ(K, 1) = tr K`: the edge terms average to zero. -/
private lemma avgTau_moment {d : ℕ} (M : Matching d) (K : Matrix (Fin d) (Fin d) ℝ) :
    avgTau M (fun τ => moment M τ K 1) = K.trace := by
  unfold avgTau moment
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_tau, ← Finset.mul_sum,
    Finset.sum_comm]
  have h0 : ∀ e : M.edges, ∑ τ : M.edges → Bool,
      (if τ e then (1 : ℝ) else -1) * K e.1.1 e.1.2 = 0 := fun e => by
    rw [← Finset.sum_mul, sum_tau_sign, zero_mul]
  simp only [Pi.one_apply, one_pow, mul_one, h0, Finset.sum_const_zero, mul_zero, add_zero]
  rw [mul_div_cancel_left₀ _ (by positivity)]
  rfl

/-- `K_R` is symmetric. -/
private lemma kernelK_transpose {m : ℕ} (V : Fin m → Vec D) :
    (kernelK V).transpose = kernelK V := by
  have hFi : ((frameMatrix V)⁻¹).transpose = (frameMatrix V)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, frame_transpose]
  simp only [kernelK, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose, hFi, Matrix.mul_assoc]

/-- `y_i² ≤ yᵀ G⁻¹ y` for an invertible Gram matrix of unit vectors. -/
private lemma sq_le_quad_inv {k : ℕ} (W : Fin k → Vec D) (hW : ∀ i, ‖W i‖ = 1)
    (hdet : (gram W).det ≠ 0) (y : Fin k → ℝ) (i : Fin k) :
    y i ^ 2 ≤ y ⬝ᵥ (gram W)⁻¹.mulVec y := by
  set z := (gram W)⁻¹ *ᵥ y with hz
  have hGz : gram W *ᵥ z = y := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  set a : Vec D := ∑ j, z j • W j with ha
  -- `⟪w_i, a⟫ = (G z)_i = y_i`
  have hinner : ∀ i, ⟪W i, a⟫ = y i := fun i => by
    rw [← hGz, ha, inner_sum]
    simp only [inner_smul_right, Matrix.mulVec, dotProduct, gram, Matrix.of_apply, mul_comm]
  -- `|a|² = yᵀ z`
  have haa : ⟪a, a⟫ = y ⬝ᵥ z := by
    have h : ⟪a, a⟫ = ⟪∑ j, z j • W j, a⟫ := rfl
    rw [h, sum_inner]
    simp only [real_inner_smul_left, hinner, dotProduct, mul_comm]
  have hcs := abs_real_inner_le_norm (W i) a
  rw [hW i, one_mul] at hcs
  calc y i ^ 2 = |⟪W i, a⟫| ^ 2 := by rw [sq_abs, hinner]
    _ ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = y ⬝ᵥ z := by rw [← real_inner_self_eq_norm_sq, haa]

/-! ### A sign pattern consistent with given products -/

private lemma edge_eq_of_meet' {d : ℕ} (M : Matching d) {e f : Fin d × Fin d}
    (he : e ∈ M.edges) (hf : f ∈ M.edges)
    (h : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) : e = f := by
  by_contra hne
  have := M.disjoint e he f hf hne
  tauto

/-- `+` everywhere except the second end of each edge with `τ = -1`. -/
private def baseSigns {d : ℕ} (M : Matching d) (τ : M.edges → Bool) : Signs d :=
  fun k => !(decide (∃ e : M.edges, e.1.2 = k ∧ τ e = false))

private lemma baseSigns_consistent {d : ℕ} (M : Matching d) (τ : M.edges → Bool) (e : M.edges) :
    signVec (baseSigns M τ) e.1.1 * signVec (baseSigns M τ) e.1.2 = if τ e then 1 else -1 := by
  have hlt : e.1.1 < e.1.2 := M.lt e.1 e.2
  have h1 : baseSigns M τ e.1.1 = true := by
    simp only [baseSigns, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
    intro f hf _
    have := edge_eq_of_meet' M f.2 e.2 (Or.inr (Or.inr (Or.inl hf)))
    rw [this] at hf
    exact absurd hf (ne_of_gt hlt)
  have h2 : baseSigns M τ e.1.2 = τ e := by
    cases hτ : τ e
    · simp only [baseSigns, Bool.not_eq_false', decide_eq_true_eq]
      exact ⟨e, rfl, hτ⟩
    · simp only [baseSigns, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and]
      intro f hf hfτ
      have hfe : f = e := Subtype.ext (edge_eq_of_meet' M f.2 e.2 (Or.inr (Or.inr (Or.inr hf))))
      rw [hfe, hτ] at hfτ
      exact Bool.noConfusion hfτ
  unfold signVec
  rw [h1, h2]
  cases τ e <;> simp

/-- Every sign pattern has `sᵀ K s ≥ 1`: by Lemma 6.1 and `|s|_S² ≥ 1` on each basis. -/
private lemma one_le_quad_sign {m : ℕ} (V : Fin m → Vec D) (hV : ∀ i, ‖V i‖ = 1) (hD : 0 < D)
    (h61 : ∀ x : Fin m → ℝ, ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
          volProb V S * (sub x S ⬝ᵥ (gram (sub V S))⁻¹.mulVec (sub x S)) ≤
        x ⬝ᵥ (kernelK V).mulVec x)
    (hp : (∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)), volProb V S) = 1 ∧
      ∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)), 0 ≤ volProb V S)
    (s : Signs m) : 1 ≤ signVec s ⬝ᵥ (kernelK V).mulVec (signVec s) := by
  have hterm : ∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
      volProb V S ≤ volProb V S * (sub (signVec s) S ⬝ᵥ
        (gram (sub V S))⁻¹.mulVec (sub (signVec s) S)) := by
    intro S hS
    rcases (hp.2 S hS).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    have hdet : (gram (sub V S)).det ≠ 0 := fun h0 => by
      rw [volProb, h0, zero_div] at hpos
      exact lt_irrefl _ hpos
    have hS : S.card = D := (Finset.mem_powersetCard.1 hS).2
    have hq := sq_le_quad_inv (sub V S) (fun k => hV _) hdet (sub (signVec s) S) ⟨0, hS ▸ hD⟩
    have h1 : sub (signVec s) S ⟨0, hS ▸ hD⟩ ^ 2 = 1 := by
      simp only [sub, signVec]
      split_ifs <;> norm_num
    rw [h1] at hq
    nlinarith
  calc (1 : ℝ) = ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)), volProb V S :=
        hp.1.symm
    _ ≤ _ := Finset.sum_le_sum hterm
    _ ≤ _ := h61 _

/-- `farc` is strictly convex on `[1, ∞)`: its derivative `-(1/2) t^{-3/2} / √(1 - 1/t)`
increases. -/
private lemma farc_strictConvexOn : StrictConvexOn ℝ (Set.Ici 1) farc := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 1)
  · have : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ici 1) :=
      continuousOn_id.rpow_const fun x hx =>
        Or.inl (ne_of_gt (zero_lt_one.trans_le (Set.mem_Ici.1 hx)))
    exact Real.continuous_arcsin.comp_continuousOn this
  rw [interior_Ici]
  have hd : ∀ t ∈ Set.Ioi (1 : ℝ), deriv farc t =
      1 / √(1 - (t ^ (-(1 / 2 : ℝ))) ^ 2) * (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) := by
    intro t ht
    have ht1 : 1 < t := ht
    have hy := rpow_neg_half_pos (t := t) (by linarith)
    have hy1 : t ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht1 (by norm_num)
    have h : HasDerivAt farc (1 / √(1 - (t ^ (-(1 / 2 : ℝ))) ^ 2) *
        (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1))) t :=
      (Real.hasDerivAt_arcsin (by linarith) hy1.ne).comp t
        (Real.hasDerivAt_rpow_const (Or.inl (by linarith)))
    exact h.deriv
  intro a ha b hb hab
  have ha1 : 1 < a := ha
  rw [hd a ha, hd b hb, rpow_neg_half_sq (by linarith), rpow_neg_half_sq (by linarith)]
  -- numerators decrease, denominators increase
  have hA : b ^ (-(1 / 2 : ℝ) - 1) < a ^ (-(1 / 2 : ℝ) - 1) :=
    Real.rpow_lt_rpow_of_neg (by linarith) hab (by norm_num)
  have hA0 : 0 < b ^ (-(1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos (by linarith) _
  have hinv : b⁻¹ < a⁻¹ := inv_strictAnti₀ (by linarith) hab
  have hBa0 : 0 < 1 - a⁻¹ := by
    have : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha1
    linarith
  have hB : √(1 - a⁻¹) < √(1 - b⁻¹) := Real.sqrt_lt_sqrt hBa0.le (by linarith)
  have hB0 : 0 < √(1 - a⁻¹) := Real.sqrt_pos.2 hBa0
  have key : b ^ (-(1 / 2 : ℝ) - 1) / √(1 - b⁻¹) < a ^ (-(1 / 2 : ℝ) - 1) / √(1 - a⁻¹) := by
    rw [div_lt_div_iff₀ (by linarith) hB0]
    nlinarith [mul_lt_mul_of_pos_right hA hB0, mul_lt_mul_of_pos_left hB (hA0.trans hA)]
  have e1 : ∀ x y : ℝ, 1 / y * (-(1 / 2) * x) = -(1 / 2) * (x / y) := fun x y => by ring
  rw [e1, e1]
  linarith

/-! ## The four examples -/

theorem five_poles_rank_four_of
    (h_plain_bound : ∀ {D n : ℕ} (_hD : 2 ≤ D) (u : Fin n → Vec D) (_hu : ∀ i, ‖u i‖ = 1)
    (_hspan : Submodule.span ℝ (Set.range u) = ⊤) (_hnd : D < n) (α : ℝ) (_hα : 0 < α)
    (_hαL : α < L) (_hcase : n - D ≤ 3 ∨ FirstFailure u (common n α)), PhiAtLeast u (common n α) (n * α + 2 ^ (D - 1) *
      pos (arcsin (1 / Real.sqrt ((((n : ℝ) - D) + 1) * (frameMatrix u)⁻¹.trace)) -
        (((n : ℝ) - D) + 1) * α)))
    (u : Fin 5 → Vec 4) (hu : ∀ i, ‖u i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (α : ℝ) (hα : 0 < α) (hα' : α ≤ 0.092)
    (hviol : ¬ componentBound u (common 5 α)) :
    8 * farc (2 * (frameMatrix u)⁻¹.trace) < L + 11 * α ∧ 4.966 < (frameMatrix u)⁻¹.trace ∧
      lamMin (frameMatrix u) < 0.8055 ∧
      ∃ x : Fin 4 → ℝ, ∑ k, x k ^ 2 = 1 ∧
        0.4445 < |x ⬝ᵥ (frameMatrix u - (5 / 4 : ℝ) • 1).mulVec x| := by
  have hπ := Real.pi_lt_d4
  have hπ' := Real.pi_gt_d4
  -- the plain bound (24) with `n = 5`, `D = 4`
  have hαL : α < L := by unfold L; linarith
  have hlt := lt_L_of_phi (h_plain_bound (D := 4) (n := 5) (by norm_num) u hu hspan (by norm_num)
    α hα hαL (Or.inl (by norm_num))) hviol
  simp only [Nat.cast_ofNat, Nat.reduceSub] at hlt
  rw [show ((5 : ℝ) - 4 + 1) = 2 by norm_num] at hlt
  set F := frameMatrix u with hFdef
  set T := F⁻¹.trace with hTdef
  have hdet : IsUnit F.det := isUnit_iff_ne_zero.2 (frame_det_ne hspan)
  -- `T > 0`: each diagonal entry of `F⁻¹` is a positive quadratic form
  have hdiag_pos : ∀ k, 0 < F⁻¹ k k := fun k => by
    obtain ⟨h1, -, h3⟩ := inv_diag hdet k
    rw [← h1]
    refine frame_quad_pos hspan fun h0 => ?_
    have := congrFun h3 k
    rw [h0, Matrix.mulVec_zero] at this
    simp at this
  have hTpos : 0 < T := Finset.sum_pos (fun k _ => hdiag_pos k) Finset.univ_nonempty
  have hfarc : farc (2 * T) = arcsin (1 / Real.sqrt (2 * T)) := by
    rw [farc, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity), one_div ((2 * T) ^ (1 / 2 : ℝ))]
  have h1 : 8 * farc (2 * T) < L + 11 * α := by
    rw [hfarc]
    have hpos := le_max_left (arcsin (1 / √(2 * T)) - 2 * α) 0
    unfold pos at hlt
    linarith
  refine ⟨h1, ?_⟩
  -- `T > 4.966`
  have hy := rpow_neg_half_pos (t := 2 * T) (by positivity)
  have harc : arcsin ((2 * T) ^ (-(1 / 2 : ℝ))) < 0.32285 := by
    have : 8 * farc (2 * T) < 2.5828 := by unfold L at h1; linarith
    unfold farc at this
    linarith
  have hsin : (2 * T) ^ (-(1 / 2 : ℝ)) < 0.3173 := by
    rw [arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩] at harc
    have := sin_le_quintic (x := 0.32285) (by norm_num)
    norm_num at this
    linarith
  have hsq : (2 * T)⁻¹ < 0.3173 ^ 2 := by
    rw [← rpow_neg_half_sq (by positivity)]
    exact pow_lt_pow_left₀ hsin hy.le (by norm_num)
  have hT : 4.966 < T := by
    have h2T : 0 < 2 * T := by positivity
    have := mul_lt_mul_of_pos_right hsq h2T
    rw [inv_mul_cancel₀ h2T.ne'] at this
    norm_num at this
    linarith
  refine ⟨hT, ?_⟩
  -- `λ_min ≤ 4 / T`
  have hne : Nonempty {x : Fin 4 → ℝ // ∑ i, x i ^ 2 = 1} :=
    ⟨⟨Pi.single 0 1, by simp [Fin.sum_univ_four]⟩⟩
  have hbdd : BddBelow (Set.range fun x : {x : Fin 4 → ℝ // ∑ i, x i ^ 2 = 1} =>
      x.1 ⬝ᵥ F.mulVec x.1) := ⟨0, by rintro _ ⟨x, rfl⟩; exact frame_quad_nonneg u x.1⟩
  have hlam : lamMin F < 0.8055 := by
    by_contra hge
    have hge' : (0.8055 : ℝ) ≤ lamMin F := not_lt.1 hge
    have hR : ∀ x : Fin 4 → ℝ, ∑ k, x k ^ 2 = 1 → (0.8055 : ℝ) ≤ x ⬝ᵥ F *ᵥ x :=
      fun x hx => hge'.trans (ciInf_le hbdd ⟨x, hx⟩)
    have hk : ∀ k, F⁻¹ k k ≤ 1 / 0.8055 := fun k => by
      obtain ⟨h1, h2, h3⟩ := inv_diag hdet k
      set z := F⁻¹ *ᵥ Pi.single k 1
      have hz0 : z ≠ 0 := fun h0 => by
        have := congrFun h3 k
        rw [h0, Matrix.mulVec_zero] at this
        simp at this
      have hq := quad_ge_of_unit hR z hz0
      have hzk : z k ^ 2 ≤ ∑ i, z i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ k)
      rw [h1] at hq
      rw [h2] at hzk
      have := hdiag_pos k
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have hsum : T ≤ 4 * (1 / 0.8055) := by
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
      simpa [hTdef, Matrix.trace] using this
    norm_num at hsum
    linarith
  refine ⟨hlam, ?_⟩
  -- the Rayleigh vector of `λ_min`
  obtain ⟨⟨x, hx⟩, hxF⟩ := exists_lt_of_ciInf_lt hlam
  refine ⟨x, hx, ?_⟩
  have hxx : x ⬝ᵥ x = 1 := by
    rw [← hx]
    simp [dotProduct, sq]
  have heq : x ⬝ᵥ (F - (5 / 4 : ℝ) • 1).mulVec x = x ⬝ᵥ F *ᵥ x - 5 / 4 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      hxx, smul_eq_mul, mul_one]
  rw [heq, abs_of_neg (by linarith)]
  linarith

theorem simplex_17_example_of
    (h_theorem_6_2 : ∀ {D n : ℕ} (_hD : 2 ≤ D) (u : Fin n → Vec D) (_hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (_hb : ∀ i, 0 < β i) (_hL : ∀ i, β i < L) (_hnd : D < n)
    (_hspan : Submodule.span ℝ (Set.range u) = ⊤) (_hcase : n - D ≤ 3 ∨ FirstFailure u β)
    (R : Finset (Fin n)) (_hR : Submodule.span ℝ (Set.range (sub u R)) = ⊤)
    (M : Matching R.card), PhiAtLeast u β ((∑ i, β i) + 2 ^ (D - 1) * avgTau M (fun τ =>
        pos (farc (moment M τ (kernelK (sub u R)) 1) -
          (∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin R.card)),
            volProb (sub u R) S * maxWidth (sub β R) S) -
          (omitted β R + ∑ k, (1 - (fun l => sub u R k l) ⬝ᵥ
            (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) * sub β R k)))) ∧
      PhiAtLeast u β ((∑ i, β i) + 2 ^ (D - 1) * avgTau M (fun τ =>
        pos (pos (1 - Real.sqrt (moment M τ (kernelK (sub u R)) fun k => sin (sub β R k))) ^ 2 /
            Real.sqrt (moment M τ (kernelK (sub u R)) fun k => cos (sub β R k)) -
          (omitted β R + ∑ k, (1 - (fun l => sub u R k l) ⬝ᵥ
            (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) * sub β R k)))))
    (u : Fin 6 → Vec 5) (hu : ∀ i, ‖u i‖ = 1) (hs : RegularSimplex u)
    (β : Fin 6 → ℝ) (hβ0 : β 0 = 17 * π / 180) (hβ : ∀ i, i ≠ 0 → β i = π / 180) :
    1.66 < (∑ i, β i) + 2 ^ 4 * pos (pos (1 - Real.sqrt (∑ i, (kernelK u) i i * sin (β i) ^ 2)) ^ 2 /
        Real.sqrt (∑ i, (kernelK u) i i * cos (β i) ^ 2) -
          ∑ k, (1 - (fun l => u k l) ⬝ᵥ (frameMatrix u)⁻¹.mulVec (fun l => u k l)) * β k) ∧
      PhiAtLeast u β ((∑ i, β i) + 2 ^ 4 * pos (pos (1 - Real.sqrt (∑ i, (kernelK u) i i *
        sin (β i) ^ 2)) ^ 2 / Real.sqrt (∑ i, (kernelK u) i i * cos (β i) ^ 2) -
          ∑ k, (1 - (fun l => u k l) ⬝ᵥ (frameMatrix u)⁻¹.mulVec (fun l => u k l)) * β k)) ∧
      componentBound u β ∧
      (∑ i, β i) + 2 ^ 4 * pos (farc (kernelK u).trace -
        (∑ S ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 6)), volProb u S * maxWidth β S) -
        ∑ k, (1 - (fun l => u k l) ⬝ᵥ (frameMatrix u)⁻¹.mulVec (fun l => u k l)) * β k) < 1.13 := by
  have hπ := Real.pi_lt_d4
  have hπ' := Real.pi_gt_d4
  -- the simplex frame: `F = (6/5) I`, `K_ii = 25/18`, `u_kᵀ F⁻¹ u_k = 5/6`
  have hug : ∀ i j, ⟪u i, u j⟫ = if i = j then 1 else -1 / ((5 : ℕ) : ℝ) := fun i j => by
    split_ifs with h
    · rw [h, real_inner_self_eq_norm_sq, hu, one_pow]
    · rw [hs i j h]
      norm_num
  have hF : frameMatrix u = (6 / 5 : ℝ) • 1 := by
    rw [simplex_frame (by norm_num) (by norm_num) hug]
    norm_num
  have hK : ∀ i, kernelK u i i = 25 / 18 := fun i => by
    rw [kernelK_diag (by norm_num) hF hu]
    norm_num
  have hlev : ∀ k, (fun l => u k l) ⬝ᵥ (frameMatrix u)⁻¹.mulVec (fun l => u k l) = 5 / 6 :=
    fun k => by
      rw [leverage_eq (by norm_num) hF hu]
      norm_num
  -- the same for the subfamily `R = univ` read in increasing order
  have hVg : ∀ k l, ⟪sub u Finset.univ k, sub u Finset.univ l⟫ =
      if k = l then 1 else -1 / ((5 : ℕ) : ℝ) := fun k l => by
    simp only [sub, hug, (Finset.univ.orderEmbOfFin rfl).injective.eq_iff]
  have hVn : ∀ k, ‖sub u Finset.univ k‖ = 1 := fun k => hu _
  have hF' : frameMatrix (sub u Finset.univ) = (6 / 5 : ℝ) • 1 := by
    rw [simplex_frame (by simp; norm_num) (by norm_num) hVg]
    norm_num
  have hK' : ∀ k, kernelK (sub u Finset.univ) k k = 25 / 18 := fun k => by
    rw [kernelK_diag (by norm_num) hF' hVn]
    norm_num
  have hlev' : ∀ k, (fun l => sub u Finset.univ k l) ⬝ᵥ
      (frameMatrix (sub u Finset.univ))⁻¹.mulVec (fun l => sub u Finset.univ k l) = 5 / 6 :=
    fun k => by
      rw [leverage_eq (by norm_num) hF' hVn]
      norm_num
  -- the widths
  have hB : ∑ i, β i = 22 * π / 180 := by
    simp only [Fin.sum_univ_six, hβ0, hβ 1 (by decide), hβ 2 (by decide), hβ 3 (by decide),
      hβ 4 (by decide), hβ 5 (by decide)]
    ring
  have hbpos : ∀ i, 0 < β i := fun i => by
    by_cases h : i = 0
    · rw [h, hβ0]; positivity
    · rw [hβ i h]; positivity
  have hbL : ∀ i, β i < L := fun i => by
    unfold L
    by_cases h : i = 0
    · rw [h, hβ0]; linarith
    · rw [hβ i h]; linarith
  have hE : ∑ k, (1 - 5 / 6) * β k = 22 * π / 1080 := by
    rw [← Finset.mul_sum, hB]
    ring
  -- bound (23) from Theorem 6.2 with `R = univ` and the empty matching
  have h62 := (h_theorem_6_2 (D := 5) (n := 6) (by norm_num) u hu β hbpos hbL (by norm_num)
    (span_top_of_frame (by norm_num) hF) (Or.inl (by norm_num)) Finset.univ
    (span_top_of_frame (by norm_num) hF') (Matching.empty _)).2
  rw [avgTau_empty _ fun _ => true] at h62
  simp only [moment_empty, hK', hlev', Nat.reduceSub] at h62
  rw [sum_sub_univ β (fun t => 25 / 18 * sin t ^ 2), sum_sub_univ β (fun t => 25 / 18 * cos t ^ 2),
    sum_sub_univ β (fun t => (1 - 5 / 6) * t)] at h62
  have homit : omitted β (Finset.univ : Finset (Fin 6)) = 0 := by simp [omitted]
  rw [homit, zero_add] at h62
  simp only [hK, hlev]
  -- the moments `Y`, `Z`
  set Y := ∑ i, 25 / 18 * sin (β i) ^ 2 with hY
  set Z := ∑ i, 25 / 18 * cos (β i) ^ 2 with hZ
  have hπ2 : π ^ 2 < 9.8697 := by nlinarith [Real.pi_pos]
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun i _ => by positivity
  have hY1 : Y < 0.354 ^ 2 := by
    have h0 := Real.sin_sq_le_sq (x := 17 * π / 180)
    have h1 := Real.sin_sq_le_sq (x := π / 180)
    have hYv : Y = 25 / 18 * (sin (17 * π / 180) ^ 2 + 5 * sin (π / 180) ^ 2) := by
      simp only [hY, Fin.sum_univ_six, hβ0, hβ 1 (by decide), hβ 2 (by decide), hβ 3 (by decide),
        hβ 4 (by decide), hβ 5 (by decide)]
      ring
    rw [hYv]
    nlinarith
  have hZ1 : Z ≤ 25 / 3 := by
    have : Z ≤ ∑ _i : Fin 6, 25 / 18 * (1 : ℝ) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (cos_sq_le_one _) (by norm_num)
    simp at this
    linarith
  have hZ0 : 0 < Z := by
    have hc : 0 < cos (β 0) := by
      rw [hβ0]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h0 : 0 < 25 / 18 * cos (β 0) ^ 2 := by positivity
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun i => 25 / 18 * cos (β i) ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ 0))
  have hsY : √Y < 0.354 := (Real.sqrt_lt' (by norm_num)).2 hY1
  have hsZ : √Z < 2.89 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have hsZ0 : 0 < √Z := Real.sqrt_pos.2 hZ0
  have hsY0 : 0 ≤ √Y := Real.sqrt_nonneg _
  have hq : 0.1444 < pos (1 - √Y) ^ 2 / √Z := by
    rw [pos, max_eq_left (by linarith), lt_div_iff₀ hsZ0]
    nlinarith
  have ha : 1.66 < ∑ i, β i + 2 ^ 4 * pos (pos (1 - √Y) ^ 2 / √Z - ∑ k, (1 - 5 / 6) * β k) := by
    have := le_pos (pos (1 - √Y) ^ 2 / √Z - ∑ k, (1 - 5 / 6) * β k)
    rw [hB, hE] at *
    nlinarith
  have hb : PhiAtLeast u β (∑ i, β i + 2 ^ 4 * pos (pos (1 - √Y) ^ 2 / √Z -
      ∑ k, (1 - 5 / 6) * β k)) := h62
  refine ⟨ha, hb, componentBound_of_phiAtLeast ⟨hb.1, fun C hC => le_trans ?_ (hb.2 C hC)⟩, ?_⟩
  · unfold L
    linarith
  -- bound (22): `tr K = 25/3`, `f(25/3) < 0.36`, `b̄ + ē = 18°`
  have htr : (kernelK u).trace = 25 / 3 := by
    simp only [Matrix.trace, Matrix.diag_apply, hK, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hfarc : farc (25 / 3) < 0.36 := by
    refine farc_lt ⟨by linarith, by linarith⟩ ?_
    have hy := rpow_neg_half_pos (t := 25 / 3) (by norm_num)
    have hy2 := rpow_neg_half_sq (t := 25 / 3) (by norm_num)
    have hsin := Real.sin_gt_sub_cube (x := 0.36) (by norm_num)
    norm_num at hy2 hsin
    nlinarith
  have hbbar : 86 * π / 1080 ≤ ∑ S ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 6)),
      volProb u S * maxWidth β S := by
    have hterm : ∀ S ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 6)),
        1 / 6 * (if (0 : Fin 6) ∈ S then 17 * π / 180 else π / 180) ≤
          volProb u S * maxWidth β S := by
      intro S hS
      have hS5 : S.card = 5 := (Finset.mem_powersetCard.1 hS).2
      have hvol : volProb u S = 1 / 6 := by
        rw [volProb, gram_sub_eq hug S, det_ite (by norm_num), frame_det_eq hF, hS5]
        norm_num
      rw [hvol]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      split_ifs with h0
      · rw [← hβ0]
        exact le_maxWidth β h0
      · obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [hS5]; norm_num)
        have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
        rw [← hβ i hi0]
        exact le_maxWidth β hi
    have hc1 : ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 6))).filter
        (fun S => (0 : Fin 6) ∈ S)).card = 5 := by decide
    have hc2 : ((Finset.powersetCard 5 (Finset.univ : Finset (Fin 6))).filter
        (fun S => (0 : Fin 6) ∉ S)).card = 1 := by decide
    calc 86 * π / 1080 = ∑ S ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 6)),
          1 / 6 * (if (0 : Fin 6) ∈ S then 17 * π / 180 else π / 180) := by
          rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const, hc1, hc2]
          simp only [nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := Finset.sum_le_sum hterm
  rw [htr, hB, hE]
  have hp : pos (farc (25 / 3) - ∑ S ∈ Finset.powersetCard 5 (Finset.univ : Finset (Fin 6)),
      volProb u S * maxWidth β S - 22 * π / 1080) ≤ 0.36 - π / 10 :=
    max_le (by linarith) (by linarith)
  linarith

theorem subfamily_example_of
    (h_theorem_6_2 : ∀ {D n : ℕ} (_hD : 2 ≤ D) (u : Fin n → Vec D) (_hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (_hb : ∀ i, 0 < β i) (_hL : ∀ i, β i < L) (_hnd : D < n)
    (_hspan : Submodule.span ℝ (Set.range u) = ⊤) (_hcase : n - D ≤ 3 ∨ FirstFailure u β)
    (R : Finset (Fin n)) (_hR : Submodule.span ℝ (Set.range (sub u R)) = ⊤)
    (M : Matching R.card), PhiAtLeast u β ((∑ i, β i) + 2 ^ (D - 1) * avgTau M (fun τ =>
        pos (farc (moment M τ (kernelK (sub u R)) 1) -
          (∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin R.card)),
            volProb (sub u R) S * maxWidth (sub β R) S) -
          (omitted β R + ∑ k, (1 - (fun l => sub u R k l) ⬝ᵥ
            (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) * sub β R k)))) ∧
      PhiAtLeast u β ((∑ i, β i) + 2 ^ (D - 1) * avgTau M (fun τ =>
        pos (pos (1 - Real.sqrt (moment M τ (kernelK (sub u R)) fun k => sin (sub β R k))) ^ 2 /
            Real.sqrt (moment M τ (kernelK (sub u R)) fun k => cos (sub β R k)) -
          (omitted β R + ∑ k, (1 - (fun l => sub u R k l) ⬝ᵥ
            (frameMatrix (sub u R))⁻¹.mulVec (fun l => sub u R k l)) * sub β R k)))))
    (u : Fin 15 → Vec 4) (hu : ∀ i, ‖u i‖ = 1)
    (hs : ∀ i j : Fin 15, i < 5 → j < 5 → i ≠ j → ⟪u i, u j⟫ = -1 / 4) (β : Fin 15 → ℝ)
    (hβ5 : ∀ i : Fin 15, i < 5 → β i = 4 * π / 180) (hβ10 : ∀ i : Fin 15, 5 ≤ i → β i = π / 1800) :
    ¬ FirstFailure u β := by
  intro hff
  have hπ := Real.pi_lt_d4
  have hπ' := Real.pi_gt_d4
  -- `R`: the five simplex poles
  obtain ⟨R, hRdef⟩ : ∃ R : Finset (Fin 15), R = Finset.univ.filter (fun i => i < 5) := ⟨_, rfl⟩
  have hRcard : R.card = 5 := by rw [hRdef]; decide
  have hR5 : ∀ i ∈ R, i < 5 := by
    rw [hRdef]
    simp
  have hmemR : ∀ k : Fin R.card, R.orderEmbOfFin rfl k < 5 := fun k =>
    hR5 _ (R.orderEmbOfFin_mem rfl k)
  have hVn : ∀ k, ‖sub u R k‖ = 1 := fun k => hu _
  have hVg : ∀ k l, ⟪sub u R k, sub u R l⟫ = if k = l then 1 else -1 / 4 := by
    intro k l
    split_ifs with h
    · rw [h, real_inner_self_eq_norm_sq, hVn, one_pow]
    · exact hs _ _ (hmemR k) (hmemR l) fun h' => h ((R.orderEmbOfFin rfl).injective h')
  -- `F_R = (5/4) I`
  have hFR : frameMatrix (sub u R) = (5 / 4 : ℝ) • 1 := by
    refine frame_eq_smul _ _ ?_ ?_
    · simp only [gram, Matrix.of_apply, hVg, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, hRcard]
      norm_num
    · simp only [gram, Matrix.of_apply, hVg]
      rw [sum_ite_sq, hRcard]
      norm_num
  have hspanR : Submodule.span ℝ (Set.range (sub u R)) = ⊤ := span_top_of_frame (by norm_num) hFR
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ := by
    rw [eq_top_iff, ← hspanR]
    exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)
  -- the widths
  have hb : ∀ i, 0 < β i := fun i => by
    rcases lt_or_ge i 5 with h | h
    · rw [hβ5 i h]; positivity
    · rw [hβ10 i h]; positivity
  have hL : ∀ i, β i < L := fun i => by
    unfold L
    rcases lt_or_ge i 5 with h | h
    · rw [hβ5 i h]; linarith
    · rw [hβ10 i h]; linarith
  -- Theorem 6.2, bound (22), at the supposed first failure
  have h62 := (h_theorem_6_2 (D := 4) (n := 15) (by norm_num) u hu β hb hL (by norm_num) hspan
    (Or.inr hff) R hspanR (Matching.empty R.card)).1
  have hlt := lt_L_of_phi h62 hff.2.2.2.2.1
  rw [avgTau_empty _ fun _ => true] at hlt
  simp only [moment_empty, kernelK_diag (by norm_num) hFR hVn, leverage_eq (by norm_num) hFR hVn,
    Pi.one_apply, one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hRcard] at hlt
  -- `B = 21π/180`
  have hB : ∑ i, β i = 21 * π / 180 := by
    have h1 : ∀ i, β i = if i < 5 then 4 * π / 180 else π / 1800 := fun i => by
      split_ifs with h
      · exact hβ5 i h
      · exact hβ10 i (not_lt.1 h)
    have hc1 : (Finset.univ.filter (fun i : Fin 15 => i < 5)).card = 5 := by decide
    have hc2 : (Finset.univ.filter (fun i : Fin 15 => ¬ i < 5)).card = 10 := by decide
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      hc1, hc2, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  -- the omitted zones: `e_R = 10 · 0.1°`
  have hom : omitted β R = 10 * (π / 1800) := by
    have hc : (Finset.univ.filter (· ∉ R)).card = 10 := by rw [hRdef]; decide
    rw [omitted, Finset.sum_congr rfl fun i hi => hβ10 i ?_, Finset.sum_const, hc, nsmul_eq_mul]
    · push_cast
      ring
    · rw [hRdef] at hi
      simpa using hi
  have hsubβ : ∀ k, sub β R k = 4 * π / 180 := fun k => hβ5 _ (hmemR k)
  -- `b̄ ≤ 4°`: each basis has probability `1/5` and largest width `4°`
  have hbbar : ∑ S ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin R.card)),
      volProb (sub u R) S * maxWidth (sub β R) S ≤ 4 * π / 180 := by
    have hterm : ∀ S ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin R.card)),
        volProb (sub u R) S * maxWidth (sub β R) S ≤ 1 / 5 * (4 * π / 180) := by
      intro S hS
      have hS4 : S.card = 4 := (Finset.mem_powersetCard.1 hS).2
      have hvol : volProb (sub u R) S = 1 / 5 := by
        rw [volProb, gram_sub_eq hVg S, det_ite (by norm_num), frame_det_eq hFR, hS4]
        norm_num
      have hne : S.Nonempty := Finset.card_pos.1 (by rw [hS4]; norm_num)
      rw [hvol]
      exact mul_le_mul_of_nonneg_left (maxWidth_le hne fun i _ => (hsubβ i).le) (by norm_num)
    have hcard : (Finset.powersetCard 4 (Finset.univ : Finset (Fin R.card))).card = 5 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hRcard]
      rfl
    calc _ ≤ ∑ S ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin R.card)),
          1 / 5 * (4 * π / 180) := Finset.sum_le_sum hterm
      _ = 4 * π / 180 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        ring
  -- `f(32/5) > 0.39`
  have hfarc : 0.39 < farc (32 / 5) := by
    refine lt_farc ⟨by linarith, by linarith⟩ ?_
    have hy := rpow_neg_half_pos (t := 32 / 5) (by norm_num)
    have hy2 := rpow_neg_half_sq (t := 32 / 5) (by norm_num)
    have hsin := Real.sin_lt (x := 0.39) (by norm_num)
    norm_num at hy2
    nlinarith
  rw [hB, hom] at hlt
  simp only [hsubβ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hRcard] at hlt
  unfold pos at hlt
  norm_num at hlt
  have hm := le_max_left (farc (32 / 5) - ∑ S ∈ Finset.powersetCard 4 (Finset.univ :
    Finset (Fin R.card)), volProb (sub u R) S * maxWidth (sub β R) S -
      (10 * (π / 1800) + 5 * (1 / 5 * (4 * π / 180)))) 0
  unfold L at hlt
  linarith

theorem matching_improvement_of
    (h_lemma_6_1 : ∀ {D _n : ℕ} {m : ℕ} (V : Fin m → Vec D) (_hspan : Submodule.span ℝ (Set.range V) = ⊤), (∀ x : Fin m → ℝ,
      ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
          volProb V S * (sub x S ⬝ᵥ (gram (sub V S))⁻¹.mulVec (sub x S)) ≤
        x ⬝ᵥ (kernelK V).mulVec x) ∧
      ((∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
          LinearIndependent ℝ (sub V S)) →
        ∀ x : Fin m → ℝ,
          ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
              volProb V S * (sub x S ⬝ᵥ (gram (sub V S))⁻¹.mulVec (sub x S)) =
            x ⬝ᵥ (kernelK V).mulVec x) ∧
      (kernelK V).trace = ((m : ℝ) - D + 1) * (frameMatrix V)⁻¹.trace) 
    (h_volume_sampling_probs : ∀ {D _n : ℕ} {m : ℕ} (V : Fin m → Vec D)
    (_hspan : Submodule.span ℝ (Set.range V) = ⊤), (∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)), volProb V S) = 1 ∧
      ∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
        0 ≤ volProb V S ∧ (0 < volProb V S ↔ LinearIndependent ℝ (sub V S)))
    {m : ℕ} (V : Fin m → Vec D) (hV : ∀ i, ‖V i‖ = 1)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) (M : Matching m)
    (hM : ∃ e ∈ M.edges, kernelK V e.1 e.2 ≠ 0) :
    avgTau M (fun τ => moment M τ (kernelK V) 1) = (kernelK V).trace ∧
      farc (kernelK V).trace < avgTau M (fun τ => farc (moment M τ (kernelK V) 1)) ∧
      ∀ c : ℝ, c < farc (kernelK V).trace →
        pos (farc (kernelK V).trace - c) <
          avgTau M (fun τ => pos (farc (moment M τ (kernelK V) 1) - c)) := by
  obtain ⟨e, he, hKe⟩ := hM
  set K := kernelK V with hKdef
  have hmean := avgTau_moment M K
  -- the dimension is positive: unit vectors exist
  have hD : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h
      have := hV e.1
      rw [EuclideanSpace.norm_eq] at this
      simp at this
    · exact h
  -- `X_τ ≥ 1`: `X_τ` is the mean of `sᵀ K s` over the consistent sign patterns
  have hX1 : ∀ τ, 1 ≤ moment M τ K 1 := by
    intro τ
    rw [← moment_mean_proved M τ K (kernelK_transpose V) 1]
    set C := Finset.univ.filter (fun s : Signs m => ∀ e : M.edges,
        signVec s e.1.1 * signVec s e.1.2 = if τ e then 1 else -1) with hC
    have hCpos : (0 : ℝ) < C.card := by
      exact_mod_cast Finset.card_pos.2 ⟨baseSigns M τ, by
        simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]
        exact baseSigns_consistent M τ⟩
    rw [le_div_iff₀ hCpos, one_mul]
    have hq : ∀ s ∈ C, (1 : ℝ) ≤ ∑ i, ∑ j, K i j * ((1 : Fin m → ℝ) i * signVec s i) *
        ((1 : Fin m → ℝ) j * signVec s j) := fun s _ => by
      have h := one_le_quad_sign V hV hD ((h_lemma_6_1 (_n := 0) V hspan).1)
        ⟨(h_volume_sampling_probs (_n := 0) V hspan).1,
          fun S hS => ((h_volume_sampling_probs (_n := 0) V hspan).2 S hS).1⟩ s
      refine h.trans (le_of_eq ?_)
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.one_apply, one_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    calc (C.card : ℝ) = ∑ _s ∈ C, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum hq
  -- two choices differing on the edge `e` give different moments
  set e0 : M.edges := ⟨e, he⟩
  set τ1 : M.edges → Bool := fun _ => true
  set τ2 : M.edges → Bool := Function.update τ1 e0 false
  have hdiff : moment M τ1 K 1 - moment M τ2 K 1 = 4 * K e.1 e.2 := by
    unfold moment
    have h : ∑ e' : M.edges, ((if τ1 e' then (1 : ℝ) else -1) * K e'.1.1 e'.1.2 *
        (1 : Fin m → ℝ) e'.1.1 * (1 : Fin m → ℝ) e'.1.2 - (if τ2 e' then (1 : ℝ) else -1) *
          K e'.1.1 e'.1.2 * (1 : Fin m → ℝ) e'.1.1 * (1 : Fin m → ℝ) e'.1.2) = 2 * K e.1 e.2 := by
      rw [Finset.sum_eq_single e0]
      · simp [τ1, τ2, e0]
        ring
      · intro b _ hb
        simp [τ2, Function.update_of_ne hb]
      · simp
    rw [Finset.sum_sub_distrib] at h
    linarith [h]
  have hne : moment M τ1 K 1 ≠ moment M τ2 K 1 := fun h => by
    rw [h, sub_self] at hdiff
    exact hKe (by linarith)
  -- strict Jensen for the strictly convex `f` on `[1, ∞)`
  have hw : ∑ _τ : M.edges → Bool, ((2 : ℝ) ^ M.edges.card)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, card_tau, mul_inv_cancel₀ (by positivity)]
  have hJ := farc_strictConvexOn.map_sum_lt (t := Finset.univ)
    (w := fun _ => ((2 : ℝ) ^ M.edges.card)⁻¹) (p := fun τ => moment M τ K 1)
    (fun _ _ => by positivity) hw (fun τ _ => hX1 τ)
    ⟨τ1, Finset.mem_univ _, τ2, Finset.mem_univ _, hne⟩
  rw [← avgTau_eq, ← avgTau_eq, hmean] at hJ
  refine ⟨hmean, hJ, fun c hc => ?_⟩
  rw [pos, max_eq_left (by linarith)]
  calc farc K.trace - c < avgTau M (fun τ => farc (moment M τ K 1)) - c := by linarith
    _ = avgTau M (fun τ => farc (moment M τ K 1) - c) := (avgTau_sub_const M _ c).symm
    _ ≤ _ := avgTau_mono M fun τ => le_pos _

end TightFrameZones
