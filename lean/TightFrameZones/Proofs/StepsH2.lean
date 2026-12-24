/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.DefsForm
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TightFrameZones.Defs.Matching
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TightFrameZones.Proofs.Projection
import TightFrameZones.Proofs.Reversal
import TightFrameZones.Proofs.CensusB
import TightFrameZones.Proofs.Simplex
import TightFrameZones.Proofs.Intro
import TightFrameZones.Proofs.Kernel
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Freeze 5 proofs (StepsH2), helper h5frame -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ### Helpers: pole rank, polarization, sign vectors -/

/-- The span of `n` poles has dimension at most `n`. -/
private lemma h2_poleRank_le (u : Fin n → Vec D) : poleRank u ≤ n := by
  have h := finrank_range_le_card (R := ℝ) u
  rwa [Fintype.card_fin] at h

/-- With at least one unit pole, the pole rank is positive. -/
private lemma h2_poleRank_pos {u : Fin n → Vec D} (hu : ∀ i, ‖u i‖ = 1) (hn : 1 ≤ n) :
    0 < poleRank u := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [poleRank, Submodule.finrank_eq_zero, Submodule.span_eq_bot] at h
  have h1 := hu ⟨0, hn⟩
  rw [h _ (Set.mem_range_self _), norm_zero] at h1
  exact zero_ne_one h1

/-- The polarized tight-frame identity on the span. -/
private lemma h2_tight_polar {u : Fin n → Vec D} (htf : TightFrame u) {x y : Vec D}
    (hx : x ∈ Submodule.span ℝ (Set.range u)) (hy : y ∈ Submodule.span ℝ (Set.range u)) :
    ∑ i, ⟪u i, x⟫ * ⟪u i, y⟫ = ((n : ℝ) / poleRank u) * ⟪x, y⟫ := by
  have hxy := htf.inner_sq (Submodule.add_mem _ hx hy)
  have hsq : ∑ i, ⟪u i, x + y⟫ ^ 2 =
      ∑ i, ⟪u i, x⟫ ^ 2 + 2 * ∑ i, ⟪u i, x⟫ * ⟪u i, y⟫ + ∑ i, ⟪u i, y⟫ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_add_right]; ring
  rw [hsq, htf.inner_sq hx, htf.inner_sq hy, norm_add_sq_real] at hxy
  linear_combination hxy / 2

/-- For `x` in the span, `c_i = ⟪u_i, x⟫` attains the frame bound: `‖U c‖² = (n/d) ‖c‖²`. -/
private lemma h2_frame_eq {u : Fin n → Vec D} (htf : TightFrame u) (x : Vec D)
    (hx : x ∈ Submodule.span ℝ (Set.range u)) :
    ‖∑ i, ⟪u i, x⟫ • u i‖ ^ 2 = (n : ℝ) / poleRank u * ∑ i, ⟪u i, x⟫ ^ 2 := by
  have hmem : ∀ k, u k ∈ Submodule.span ℝ (Set.range u) :=
    fun k => Submodule.subset_span ⟨k, rfl⟩
  -- `⟪u_k, U c⟫ = (n/d) c_k`
  have hk : ∀ k, ⟪u k, ∑ i, ⟪u i, x⟫ • u i⟫ = (n : ℝ) / poleRank u * ⟪u k, x⟫ := fun k => by
    rw [inner_sum]
    simp only [real_inner_smul_right]
    calc ∑ i, ⟪u i, x⟫ * ⟪u k, u i⟫ = ∑ i, ⟪u i, x⟫ * ⟪u i, u k⟫ :=
          Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (u i) (u k)]
      _ = (n : ℝ) / poleRank u * ⟪x, u k⟫ := h2_tight_polar htf hx (hmem k)
      _ = (n : ℝ) / poleRank u * ⟪u k, x⟫ := by rw [real_inner_comm (u k) x]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [real_inner_smul_left, hk]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma h2_signVec_sq (e : Signs n) (i : Fin n) : signVec e i ^ 2 = 1 := by
  unfold signVec
  cases e i <;> simp

private lemma h2_signVec_smul (u : Fin n → Vec D) (e : Signs n) (i : Fin n) :
    signVec e i • u i = oriented u e i := by
  unfold signVec oriented
  cases e i <;> simp

private lemma h2_update_eq_flipAt (e : Signs n) (i : Fin n) :
    Function.update e i (!e i) = flipAt e i := by
  funext j
  by_cases hj : j = i <;> simp [flipAt, hj]

/-! ### The reversal chain -/

/-- Raising every half-width from `0` to `α ≥ 0` lowers a radius by at most `α`. -/
private lemma h2_radius_zero_le (hn : 1 ≤ n) (u : Fin n → Vec D) {α : ℝ} (hα : 0 ≤ α)
    (f : Signs n) : chamberRadius u f ≤ α + radius u (fun _ => α) f := by
  unfold chamberRadius
  apply radius_le_of_forall (add_nonneg hα (radius_nonneg _ _ _))
  intro x r _ hfit
  have h : Fits u (fun _ => α) f x (r - α) := by
    refine ⟨hfit.1, fun i => ?_⟩
    have h0 : angle x (oriented u f i) + 0 + r ≤ L := hfit.2 i
    show angle x (oriented u f i) + α + (r - α) ≤ L
    linarith
  have := le_radius_of_fits hn h
  linarith

/-- The `n` reversals of `e₀` count once each in `total` at common width `α`. -/
private lemma h2_sum_chamber_le_total (hn : 3 ≤ n) (u : Fin n → Vec D) {α : ℝ} (hα : 0 ≤ α)
    (e₀ : Signs n) : ∑ i, chamberRadius u (flipAt e₀ i) ≤ total u (common n α) := by
  classical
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
  exact (Finset.sum_le_sum fun i _ => h2_radius_zero_le (by omega) u hα (flipAt e₀ i)).trans hsum

/-- The sum of the lower bounds `b_i` of the reversal centers. -/
private lemma h2_sum_bval (o : Fin n → Vec D) (κ : ℝ) :
    ∑ i, bval o κ i = (n - (κ - 1) * ‖∑ j, o j‖ ^ 2) / κ := by
  have hone : ∑ _i : Fin n, (1 : ℝ) = n := by simp
  simp only [bval]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_inner_sum o, hone]

/-- The reversal bound at the given maximizing signs `e₀`, at zero width. -/
private lemma h2_reversal_core (hn : 3 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) {κ : ℝ}
    (hF : FrameBound u κ) (e₀ : Signs n)
    (hmax : ∀ e : Signs n, ‖∑ i, oriented u e i‖ ≤ ‖∑ i, oriented u e₀ i‖) :
    0 < ‖∑ i, oriented u e₀ i‖ ∧ ‖∑ i, oriented u e₀ i‖ ^ 2 ≤ κ * n ∧ 1 ≤ κ ∧
      (n - (κ - 1) * ‖∑ i, oriented u e₀ i‖ ^ 2) / (κ * ‖∑ i, oriented u e₀ i‖) ≤
        ∑ i, chamberRadius u (flipAt e₀ i) := by
  have hn1 : 1 ≤ n := by omega
  have hou := oriented_unit hu e₀
  have hFo := hF.reorient e₀
  -- maximality against each single reversal gives `a_i ≥ 1`
  have hmax' : ∀ i, ‖∑ j, oriented u e₀ j - (2 : ℝ) • oriented u e₀ i‖ ≤
      ‖∑ j, oriented u e₀ j‖ := fun i => by
    have h := hmax (flipAt e₀ i)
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
  refine ⟨htpos, hle, hκ, ?_⟩
  -- sum the `n` reversal radii
  have hb : (n - (κ - 1) * ‖∑ i, oriented u e₀ i‖ ^ 2) / (κ * ‖∑ i, oriented u e₀ i‖) =
      ∑ i, bval (oriented u e₀) κ i / ‖∑ i, oriented u e₀ i‖ := by
    rw [← Finset.sum_div, h2_sum_bval, div_div]
  rw [hb]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := reversal_radius hn1 hu hou hFo hκ le_rfl ha (oriented_flipAt u e₀ i)
  rw [zero_add] at h
  exact (div_le_div_of_nonneg_right (le_max_left _ _) htpos.le).trans h

/-- `(N/t - ρ t)/(1 + ρ) = (N - (κ - 1) t²)/(κ t)` with `ρ = (N - d)/d`, `κ = N/d`. -/
private lemma h2_chain_eq {N d t : ℝ} (hd : 0 < d) (ht : 0 < t) (hN : 0 < N) :
    (N / t - (N - d) / d * t) / (1 + (N - d) / d) = (N - (N / d - 1) * t ^ 2) / (N / d * t) := by
  have hρ : (N - d) / d = N / d - 1 := by rw [sub_div, div_self hd.ne']
  have h1 : 1 + (N / d - 1) = N / d := by ring
  have hd' := hd.ne'
  have ht' := ht.ne'
  have hN' := hN.ne'
  rw [hρ, h1]
  field_simp

/-! ### Linear algebra: the Gram matrix and the frame operator -/

/-- `z_w = ∑ (G⁻¹ w)_i v_i`. -/
private def h2_zvec {d : ℕ} (v : Fin d → Vec D) (w : Fin d → ℝ) : Vec D :=
  ∑ i, ((gram v)⁻¹.mulVec w) i • v i

private lemma h2_inner_sum_smul {d : ℕ} (v : Fin d → Vec D) (c : Fin d → ℝ) (j : Fin d) :
    ⟪v j, ∑ i, c i • v i⟫ = (gram v).mulVec c j := by
  simp only [inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, gram, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma h2_gram_det_isUnit {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v) :
    IsUnit (gram v).det := by
  have h : (Matrix.gram ℝ v).det ≠ 0 := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hind
  exact isUnit_iff_ne_zero.mpr h

private lemma h2_inner_zvec {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v)
    (w : Fin d → ℝ) (j : Fin d) : ⟪v j, h2_zvec v w⟫ = w j := by
  rw [h2_zvec, h2_inner_sum_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (h2_gram_det_isUnit hind), Matrix.one_mulVec]

private lemma h2_norm_zvec_sq {d : ℕ} {v : Fin d → Vec D} (hind : LinearIndependent ℝ v)
    (w : Fin d → ℝ) : ‖h2_zvec v w‖ ^ 2 = w ⬝ᵥ (gram v)⁻¹.mulVec w := by
  rw [← real_inner_self_eq_norm_sq]
  have h1 : ⟪h2_zvec v w, h2_zvec v w⟫ =
      ∑ i, ((gram v)⁻¹.mulVec w) i * ⟪v i, h2_zvec v w⟫ := by
    show ⟪∑ i, ((gram v)⁻¹.mulVec w) i • v i, h2_zvec v w⟫ = _
    simp only [sum_inner, real_inner_smul_left]
  rw [h1, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [h2_inner_zvec hind, mul_comm]

private lemma h2_abs_signVec {d : ℕ} (s : Signs d) (i : Fin d) : |signVec s i| = 1 := by
  unfold signVec
  cases s i <;> simp

private lemma h2_signVec_mul_self {d : ℕ} (s : Signs d) (i : Fin d) :
    signVec s i * signVec s i = 1 := by
  unfold signVec
  cases s i <;> simp

private lemma h2_inner_oriented {d : ℕ} (v : Fin d → Vec D) (s : Signs d) (i : Fin d)
    (y : Vec D) : ⟪oriented v s i, y⟫ = signVec s i * ⟪v i, y⟫ := by
  unfold oriented signVec
  cases s i <;> simp

/-- `Fᵀ`-quadratic form: `xᵀ F x = |Uᵀ x|²`. -/
private lemma h2_frame_quad (u : Fin n → Vec D) (x : Fin D → ℝ) :
    x ⬝ᵥ (frameMatrix u).mulVec x =
      (poleMatrix u).transpose.mulVec x ⬝ᵥ (poleMatrix u).transpose.mulVec x := by
  rw [frameMatrix, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma h2_frame_quad_nonneg (u : Fin n → Vec D) (x : Fin D → ℝ) :
    0 ≤ x ⬝ᵥ (frameMatrix u).mulVec x := by
  rw [h2_frame_quad]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- If the poles span, `Uᵀ x = 0` forces `x = 0`. -/
private lemma h2_eq_zero_of_poleT {u : Fin n → Vec D}
    (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    {x : Fin D → ℝ} (h : (poleMatrix u).transpose.mulVec x = 0) : x = 0 := by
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

private lemma h2_frame_quad_pos {u : Fin n → Vec D}
    (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    {x : Fin D → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (frameMatrix u).mulVec x := by
  refine lt_of_le_of_ne (h2_frame_quad_nonneg u x) fun h => hx (h2_eq_zero_of_poleT hspan ?_)
  rw [h2_frame_quad] at h
  exact dotProduct_self_eq_zero.1 h.symm

private lemma h2_frame_det_ne {u : Fin n → Vec D} (hspan : Submodule.span ℝ (Set.range u) = ⊤) :
    (frameMatrix u).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h := h2_frame_quad_pos hspan hx0
  rw [hx, dotProduct_zero] at h
  exact lt_irrefl _ h

/-- The diagonal entry `(F⁻¹)_kk` is `zᵀ F z = z_k` for `z = F⁻¹ e_k`. -/
private lemma h2_inv_diag {F : Matrix (Fin D) (Fin D) ℝ} (hF : IsUnit F.det) (k : Fin D) :
    F⁻¹.mulVec (Pi.single k 1) ⬝ᵥ F.mulVec (F⁻¹.mulVec (Pi.single k 1)) = F⁻¹ k k ∧
      (F⁻¹.mulVec (Pi.single k 1)) k = F⁻¹ k k ∧
      F.mulVec (F⁻¹.mulVec (Pi.single k 1)) = Pi.single k 1 := by
  have hFz : F.mulVec (F⁻¹.mulVec (Pi.single k 1)) = Pi.single k 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hF, Matrix.one_mulVec]
  have hz : (F⁻¹.mulVec (Pi.single k 1)) k = F⁻¹ k k := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  refine ⟨?_, hz, hFz⟩
  rw [hFz, dotProduct_single, hz, mul_one]

/-- `zᵀ F z ≥ μ |z|²` from the Rayleigh bound on unit vectors. -/
private lemma h2_quad_ge_of_unit {F : Matrix (Fin D) (Fin D) ℝ} {μ : ℝ}
    (h : ∀ x : Fin D → ℝ, ∑ k, x k ^ 2 = 1 → μ ≤ x ⬝ᵥ F.mulVec x) (z : Fin D → ℝ)
    (hz : z ≠ 0) : μ * ∑ k, z k ^ 2 ≤ z ⬝ᵥ F.mulVec z := by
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
  have : μ * r ^ 2 ≤ z ⬝ᵥ F.mulVec z := by
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
    calc μ * r ^ 2 ≤ r ^ 2 * (r⁻¹ * (r⁻¹ * (z ⬝ᵥ F.mulVec z))) := by linarith
      _ = z ⬝ᵥ F.mulVec z := by field_simp
  rwa [hr2] at this

/-! ### The rows -/

theorem tight_frame_inner_le_proved (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (htf : TightFrame u)
    (i j : Fin n) (hij : i ≠ j) :
    |tightComplement u i j| ≤ Real.sqrt (tightComplement u i i * tightComplement u j j) ∧
      Real.sqrt (tightComplement u i i * tightComplement u j j) = ((n : ℝ) - poleRank u) / n ∧
      |⟪u i, u j⟫| ≤ excessRatio u := by
  have hn : 1 ≤ n := Fin.pos i
  obtain ⟨hPP, hT, -, hdiag⟩ := tight_complement_projection_proved u hu htf hn
  set P := tightComplement u with hP
  have hsym : ∀ a b, P a b = P b a := fun a b => congrFun (congrFun hT b) a
  -- `P = Pᵀ P`: each entry is a scalar product of two columns
  have hent : ∀ a b, P a b = ∑ k, P k a * P k b := fun a b => by
    have h := congrFun (congrFun hPP a) b
    rw [Matrix.mul_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym a k]
  have hcol : ∀ a, ∑ k, P k a ^ 2 = P a a := fun a => by
    rw [hent a a]
    exact Finset.sum_congr rfl fun k _ => sq _
  -- Cauchy-Schwarz on the columns `i` and `j`
  have hcs : P i j ^ 2 ≤ P i i * P j j := by
    have h : (∑ k, P k i * P k j) ^ 2 ≤ (∑ k, P k i ^ 2) * ∑ k, P k j ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    rwa [← hent i j, hcol i, hcol j] at h
  have hd0 : (0 : ℝ) < poleRank u := by exact_mod_cast h2_poleRank_pos hu hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hdn : (poleRank u : ℝ) ≤ n := by exact_mod_cast h2_poleRank_le u
  have hval : Real.sqrt (P i i * P j j) = ((n : ℝ) - poleRank u) / n := by
    rw [hdiag i, hdiag j, ← sq, Real.sqrt_sq (div_nonneg (by linarith) hn0.le)]
  refine ⟨Real.abs_le_sqrt hcs, hval, ?_⟩
  -- off the diagonal `P_ij = -(d/n) ⟪u_i, u_j⟫`
  have hne : P i j = -((poleRank u : ℝ) / n * ⟪u i, u j⟫) := by
    simp [hP, tightComplement, gram, Matrix.one_apply_ne hij]
  have h1 : |P i j| ≤ ((n : ℝ) - poleRank u) / n := hval ▸ Real.abs_le_sqrt hcs
  rw [hne, abs_neg, abs_mul, abs_of_pos (div_pos hd0 hn0)] at h1
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have h2 : (poleRank u : ℝ) * |⟪u i, u j⟫| ≤ (n : ℝ) - poleRank u := by
    have h3 := mul_le_mul_of_nonneg_left h1 hn0.le
    have e1 : (n : ℝ) * ((poleRank u : ℝ) / n * |⟪u i, u j⟫|) = poleRank u * |⟪u i, u j⟫| := by
      field_simp
    have e2 : (n : ℝ) * (((n : ℝ) - poleRank u) / n) = (n : ℝ) - poleRank u := by
      field_simp
    linarith
  unfold excessRatio
  rw [le_div_iff₀ hd0]
  linarith

theorem tight_frame_op_norm_proved (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1) (htf : TightFrame u)
    (hn : 1 ≤ n) :
    (∀ c : Fin n → ℝ, ‖∑ i, c i • u i‖ ^ 2 ≤ (n : ℝ) / poleRank u * ∑ i, c i ^ 2) ∧
      (∃ c : Fin n → ℝ, c ≠ 0 ∧ ‖∑ i, c i • u i‖ ^ 2 = (n : ℝ) / poleRank u * ∑ i, c i ^ 2) ∧
      ∀ e : Signs n, ‖∑ i, signVec e i • u i‖ ^ 2 ≤ (n : ℝ) ^ 2 / poleRank u := by
  have hd0 : (0 : ℝ) < poleRank u := by exact_mod_cast h2_poleRank_pos hu hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hF : FrameBound u ((n : ℝ) / poleRank u) := frameBound_of_tight (div_nonneg hn0 hd0.le) htf
  have hmem : u ⟨0, hn⟩ ∈ Submodule.span ℝ (Set.range u) := Submodule.subset_span ⟨_, rfl⟩
  refine ⟨fun c => hF c, ⟨fun i => ⟪u i, u ⟨0, hn⟩⟫, fun h0 => ?_,
    h2_frame_eq htf _ hmem⟩, fun e => ?_⟩
  · -- the coefficient at the pole itself is `⟪u₀, u₀⟫ = 1`
    have h1 : ⟪u ⟨0, hn⟩, u ⟨0, hn⟩⟫ = 0 := congrFun h0 ⟨0, hn⟩
    rw [real_inner_self_eq_norm_sq, hu] at h1
    norm_num at h1
  · -- on a sign vector `‖c‖² = n`
    have h := hF (signVec e)
    have hs : ∑ i, signVec e i ^ 2 = n := by
      rw [Finset.sum_congr rfl fun i _ => h2_signVec_sq e i]
      simp
    rw [hs] at h
    calc ‖∑ i, signVec e i • u i‖ ^ 2 ≤ (n : ℝ) / poleRank u * n := h
      _ = (n : ℝ) ^ 2 / poleRank u := by ring

theorem reversal_chain_proved (hD : 2 ≤ D) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (htf : TightFrame u) (hn : 3 ≤ n) (e₀ : Signs n)
    (hmax : ∀ e : Signs n, ‖∑ i, signVec e i • u i‖ ≤ ‖∑ i, signVec e₀ i • u i‖) :
    (∀ α : ℝ, 0 ≤ α → α ≤ L → PhiAtLeast u (common n α)
      (∑ i, chamberRadius u (Function.update e₀ i (!e₀ i)))) ∧
    ((n : ℝ) / ‖∑ i, signVec e₀ i • u i‖ - excessRatio u * ‖∑ i, signVec e₀ i • u i‖) /
        (1 + excessRatio u) ≤ ∑ i, chamberRadius u (Function.update e₀ i (!e₀ i)) ∧
    Real.sqrt (poleRank u) * g (excessRatio u) ≤
      ((n : ℝ) / ‖∑ i, signVec e₀ i • u i‖ - excessRatio u * ‖∑ i, signVec e₀ i • u i‖) /
        (1 + excessRatio u) := by
  have hn1 : 1 ≤ n := by omega
  simp only [h2_signVec_smul] at hmax ⊢
  simp only [h2_update_eq_flipAt]
  have hdpos := h2_poleRank_pos hu hn1
  have hd0 : (0 : ℝ) < poleRank u := by exact_mod_cast hdpos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hF : FrameBound u ((n : ℝ) / poleRank u) :=
    frameBound_of_tight (div_nonneg hn0.le hd0.le) htf
  -- the chain `∑ H_i ≥ (n - ρ t²)/((1+ρ) t)` at the given maximizer `e₀`
  obtain ⟨ht, ht2, hκ, hchain⟩ := h2_reversal_core hn u hu hF e₀ hmax
  have heq := h2_chain_eq hd0 ht hn0
  refine ⟨fun α hα hαL => ?_, ?_, ?_⟩
  · -- `Φ ≥ total ≥ ∑ H_i`
    exact phiAtLeast_of_le_total (β := common n α) hD hn1 hu (fun _ => hα) (fun _ => hαL)
      (h2_sum_chamber_le_total hn u hα e₀)
  · unfold excessRatio
    rw [heq]
    exact hchain
  · -- `t² ≤ n²/d` gives the rank form
    have h := (rank_bounds_of_norm (d := poleRank u) hdpos ht ht2 hκ).2
    unfold excessRatio g
    rw [heq]
    exact h

theorem simplex_orbit_pairs_unbalanced_proved (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hs : RegularSimplex u) (e : Signs n)
    (hk : 2 * (Finset.univ.filter fun i => e i = true).card ≠ n) :
    (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ).card =
        n.choose (Finset.univ.filter fun i => e i = true).card ∧
      PairFree (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ) ∧
      ∀ e' ∈ (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ),
        chamberRadius u e' = chamberRadius u e := by
  obtain ⟨hcard, hne, -⟩ := simplex_orbit_size_proved e
  refine ⟨hcard, fun e' he' hrev => ?_, fun e' he' => ?_⟩
  · -- reversal changes the number of positive signs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' hrev
    obtain ⟨σ, rfl⟩ := he'
    obtain ⟨τ, hτ⟩ := hrev
    exact hne hk σ τ hτ
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
    obtain ⟨σ, rfl⟩ := he'
    exact simplex_permutation_proved hn u hu hs σ e

theorem simplex_orbit_pairs_balanced_proved (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (hs : RegularSimplex u) (e : Signs n)
    (hk : 2 * (Finset.univ.filter fun i => e i = true).card = n) :
    ∃ T ⊆ (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ),
      PairFree T ∧ 2 * T.card = n.choose (n / 2) ∧
      ∀ e' ∈ (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ),
        (e' ∈ T ∨ reverseSigns e' ∈ T) ∧ chamberRadius u e' = chamberRadius u e := by
  classical
  obtain ⟨hcard, -, hrev⟩ := simplex_orbit_size_proved e
  set O := (Finset.univ.filter fun e' : Signs n => ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ)
    with hO
  have i₀ : Fin n := ⟨0, by omega⟩
  have hmemO : ∀ f, f ∈ O ↔ ∃ σ : Equiv.Perm (Fin n), f = e ∘ σ := fun f => by simp [hO]
  -- the balanced orbit is closed under reversal
  have hrevO : ∀ f ∈ O, reverseSigns f ∈ O := fun f hf => by
    obtain ⟨σ, rfl⟩ := (hmemO f).mp hf
    obtain ⟨τ, hτ⟩ := hrev hk σ
    exact (hmemO _).mpr ⟨τ, hτ⟩
  -- `T`: the patterns of the orbit with first sign `true`
  refine ⟨O.filter fun f => f i₀ = true, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro f hf hf'
    rw [Finset.mem_filter] at hf hf'
    have h := hf'.2
    simp [reverseSigns, hf.2] at h
  · -- reversal is a bijection between the two halves of the orbit
    have hsplit : (O.filter fun f => f i₀ = true).card +
        (O.filter fun f => ¬ f i₀ = true).card = O.card :=
      Finset.card_filter_add_card_filter_not _
    have hbij : (O.filter fun f => ¬ f i₀ = true).card =
        (O.filter fun f => f i₀ = true).card := by
      refine Finset.card_nbij' reverseSigns reverseSigns (fun f hf => ?_) (fun f hf => ?_)
        (fun f _ => reverseSigns_reverseSigns f) (fun f _ => reverseSigns_reverseSigns f)
      · rw [Finset.mem_coe, Finset.mem_filter] at hf ⊢
        exact ⟨hrevO f hf.1, by simpa [reverseSigns] using hf.2⟩
      · rw [Finset.mem_coe, Finset.mem_filter] at hf ⊢
        exact ⟨hrevO f hf.1, by simp [reverseSigns, hf.2]⟩
    have hk2 : (Finset.univ.filter fun i => e i = true).card = n / 2 := by omega
    rw [← hk2, ← hcard, ← hsplit, hbij]
    omega
  · intro f hf
    refine ⟨?_, ?_⟩
    · by_cases h : f i₀ = true
      · exact Or.inl (Finset.mem_filter.mpr ⟨hf, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hrevO f hf, by simpa [reverseSigns] using h⟩)
    · obtain ⟨σ, rfl⟩ := (hmemO f).mp hf
      exact simplex_permutation_proved hn u hu hs σ e

theorem one_pair_polar_caps_proved (hD : 2 ≤ D) (hn : 1 ≤ n) (u : Fin n → Vec D) (hu : ∀ i, ‖u i‖ = 1)
    (β : Fin n → ℝ) (hb : ∀ i, 0 < β i) (hL : ∀ i, β i ≤ L)
    (hm : (components u β).ncard ≤ 2) (hB : ∑ i, β i < L) :
    ∃ x : Vec D, ‖x‖ = 1 ∧ ∃ C ∈ components u β, ∃ C' ∈ components u β, C ≠ C' ∧
      openCap x (L - ∑ i, β i) ⊆ C ∧ openCap (-x) (L - ∑ i, β i) ⊆ C' ∧
      L - ∑ i, β i ≤ inradius C ∧ L - ∑ i, β i ≤ inradius C' := by
  have hb0 : ∀ i, 0 ≤ β i := fun i => (hb i).le
  obtain ⟨⟨x, hx, hzone⟩, -⟩ := one_pair_case_proved hD hn u hu β hb hL hm hB
  set B := ∑ i, β i
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => hb0 i
  have hr : 0 < L - B := sub_pos.mpr hB
  -- membership in the cap about `x` is `sin B < ⟪x, y⟫`
  have hcap : ∀ y, y ∈ openCap x (L - B) ↔ ‖y‖ = 1 ∧ sin B < ⟪x, y⟫ := fun y => by
    refine ⟨fun hy => ⟨hy.1, (angle_side_iff hy.1 hx hB0 hB.le).mpr ?_⟩, fun hy => ⟨hy.1, ?_⟩⟩
    · rw [angle_comm]
      linarith [hy.2]
    · have h := (angle_side_iff hy.1 hx hB0 hB.le).mp hy.2
      rw [angle_comm] at h
      linarith
  -- the cap avoids every zone, since the zones lie in the enclosing zone about `x`
  have hcapU : openCap x (L - B) ⊆ uncovered u β := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := (hcap y).mp hy
    refine ⟨hy1, fun i => ?_⟩
    by_contra hle
    have h1 := (hzone i ⟨hy1, not_lt.mp hle⟩).2
    linarith [le_abs_self ⟪x, y⟫]
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hx
    exact zero_ne_one hx
  have hxcap : x ∈ openCap x (L - B) := ⟨hx, by rwa [angle_self hx0]⟩
  -- the cap is the cell of one zone of half-width `B`, hence preconnected
  have hpre : IsPreconnected (openCap x (L - B)) := by
    have heq : openCap x (L - B) = cell (fun _ : Fin 1 => x) (fun _ => B) (fun _ => true) := by
      ext y
      rw [hcap y]
      exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 0⟩⟩
    rw [heq]
    exact cell_preconnected le_rfl (fun _ => hB0) (fun _ => hB.le) _
  obtain ⟨e, he⟩ := exists_cell_of_uncovered (hcapU hxcap)
  have hsubC : openCap x (L - B) ⊆ cell u β e := by
    rw [← component_eq_cell hn hb0 hL he]
    exact hpre.subset_connectedComponentIn hxcap hcapU
  have hfit : Fits u β e x (L - B) := (cap_fits_iff hD hu hb0 hL hx hr).mp hsubC
  -- the opposite cap lies in the opposite cell
  have hmx : ‖-x‖ = 1 := by rw [norm_neg, hx]
  have hmem' : -x ∈ cell u β (reverseSigns e) := by
    refine ⟨hmx, fun i => ?_⟩
    rw [oriented_reverse, inner_neg_neg]
    exact he.2 i
  have hfit' : Fits u β (reverseSigns e) (-x) (L - B) := hfit.reverse
  refine ⟨x, hx, cell u β e, ⟨x, hcapU hxcap, component_eq_cell hn hb0 hL he⟩,
    cell u β (reverseSigns e),
    ⟨-x, cell_uncovered u β _ hmem', component_eq_cell hn hb0 hL hmem'⟩, fun heq => ?_,
    hsubC, (cap_fits_iff hD hu hb0 hL hmx hr).mpr hfit', ?_, ?_⟩
  · have h2 : x ∈ cell u β (reverseSigns e) := by
      rw [← heq]
      exact he
    exact reverseSigns_ne hn e (cell_sign_unique hb0 hL he h2).symm
  · rw [inradius_eq_radius hD hu hb0 hL]
    exact le_radius_of_fits hn hfit
  · rw [inradius_eq_radius hD hu hb0 hL]
    exact le_radius_of_fits hn hfit'

theorem kernelProjection_eq_zero_proved (u : Fin n → Vec D)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤) (hμ : ∀ i, kernelProjection u i i ≤ 0) :
    kernelProjection u = 0 := by
  obtain ⟨hPP, hT, -⟩ := kernel_projection_facts_proved u hspan
  set P := kernelProjection u
  have hsym : ∀ a b, P a b = P b a := fun a b => congrFun (congrFun hT b) a
  -- `P = P²` and `P = Pᵀ`: each diagonal entry is the sum of squares of its row
  have hdiag : ∀ a, P a a = ∑ k, P a k ^ 2 := fun a => by
    have h := congrFun (congrFun hPP a) a
    rw [Matrix.mul_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => by rw [sq, hsym k a]
  ext a b
  have hz : P a a = 0 := le_antisymm (hμ a) (by rw [hdiag a]; positivity)
  have h0 := hdiag a
  rw [hz] at h0
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (P a k)).mp h0.symm b
    (Finset.mem_univ _)
  simpa using h

theorem simple_center_formula_proved {d : ℕ} (v : Fin d → Vec D) (hv : ∀ i, ‖v i‖ = 1)
    (hind : LinearIndependent ℝ v) (hd : 1 ≤ d) (s : Signs d) :
    ‖(Real.sqrt (signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s)))⁻¹ •
        ∑ i, ((gram v)⁻¹.mulVec (signVec s)) i • v i‖ = 1 ∧
      ∀ i, ⟪oriented v s i, (Real.sqrt (signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s)))⁻¹ •
        ∑ k, ((gram v)⁻¹.mulVec (signVec s)) k • v k⟫ =
        1 / Real.sqrt (signVec s ⬝ᵥ (gram v)⁻¹.mulVec (signVec s)) := by
  -- the center `z_s` has every signed scalar product equal to one
  have hz : ∀ i, ⟪oriented v s i, h2_zvec v (signVec s)⟫ = 1 := fun i => by
    rw [h2_inner_oriented, h2_inner_zvec hind, h2_signVec_mul_self]
  have hN : 1 ≤ ‖h2_zvec v (signVec s)‖ := by
    have h := abs_real_inner_le_norm (v ⟨0, hd⟩) (h2_zvec v (signVec s))
    rwa [h2_inner_zvec hind, hv, one_mul, h2_abs_signVec] at h
  have hNpos : 0 < ‖h2_zvec v (signVec s)‖ := by linarith
  -- `|s|_S = ‖z_s‖`
  have hzdef : (∑ i, ((gram v)⁻¹.mulVec (signVec s)) i • v i) = h2_zvec v (signVec s) := rfl
  rw [hzdef, ← h2_norm_zvec_sq hind, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨?_, fun i => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hNpos.ne']
  · rw [real_inner_smul_right, hz, mul_one, one_div]

theorem lamMin_le_div_trace_proved {m : ℕ} (hD : 1 ≤ D) (V : Fin m → Vec D)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) :
    lamMin (frameMatrix V) ≤ D / (frameMatrix V)⁻¹.trace := by
  set F := frameMatrix V
  have hdet : IsUnit F.det := isUnit_iff_ne_zero.2 (h2_frame_det_ne hspan)
  -- each diagonal entry of `F⁻¹` is a positive quadratic form
  have hdiag_pos : ∀ k, 0 < F⁻¹ k k := fun k => by
    obtain ⟨h1, -, h3⟩ := h2_inv_diag hdet k
    rw [← h1]
    refine h2_frame_quad_pos hspan fun h0 => ?_
    have := congrFun h3 k
    rw [h0, Matrix.mulVec_zero] at this
    simp at this
  have hTpos : 0 < F⁻¹.trace :=
    Finset.sum_pos (fun k _ => hdiag_pos k) ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  -- `λ_min` is a lower bound of the Rayleigh quotients, and is nonnegative
  have hne : Nonempty {x : Fin D → ℝ // ∑ i, x i ^ 2 = 1} := by
    refine ⟨⟨Pi.single ⟨0, hD⟩ 1, ?_⟩⟩
    rw [Finset.sum_eq_single ⟨0, hD⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hbdd : BddBelow (Set.range fun x : {x : Fin D → ℝ // ∑ i, x i ^ 2 = 1} =>
      x.1 ⬝ᵥ F.mulVec x.1) := ⟨0, by rintro _ ⟨x, rfl⟩; exact h2_frame_quad_nonneg V x.1⟩
  have hR : ∀ x : Fin D → ℝ, ∑ k, x k ^ 2 = 1 → lamMin F ≤ x ⬝ᵥ F.mulVec x :=
    fun x hx => ciInf_le hbdd ⟨x, hx⟩
  have hlam0 : 0 ≤ lamMin F := le_ciInf fun x => h2_frame_quad_nonneg V x.1
  -- `λ_min (F⁻¹)_kk ≤ 1`, from `z = F⁻¹ e_k`: `λ z_k² ≤ λ |z|² ≤ zᵀ F z = z_k`
  have hk : ∀ k, lamMin F * F⁻¹ k k ≤ 1 := fun k => by
    obtain ⟨h1, h2, h3⟩ := h2_inv_diag hdet k
    have hz0 : F⁻¹.mulVec (Pi.single k 1) ≠ 0 := fun h0 => by
      have := congrFun h3 k
      rw [h0, Matrix.mulVec_zero] at this
      simp at this
    have hq := h2_quad_ge_of_unit hR _ hz0
    have hzk : (F⁻¹.mulVec (Pi.single k 1)) k ^ 2 ≤ ∑ i, (F⁻¹.mulVec (Pi.single k 1)) i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ k)
    rw [h1] at hq
    rw [h2] at hzk
    have h4 : lamMin F * F⁻¹ k k ^ 2 ≤ F⁻¹ k k :=
      (mul_le_mul_of_nonneg_left hzk hlam0).trans hq
    have hpos := hdiag_pos k
    nlinarith
  -- summing over `k`: `λ_min tr F⁻¹ ≤ D`
  have hsum : lamMin F * F⁻¹.trace ≤ D := by
    have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h
    rw [Matrix.trace, Finset.mul_sum]
    exact h
  rw [le_div_iff₀ hTpos]
  exact hsum

theorem two_centers_normalized_proved (p₁ p₂ w : Vec D) (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1)
    (hind : LinearIndependent ℝ ![p₁, p₂]) (hacute : 0 ≤ ⟪p₁, p₂⟫)
    (hw : w ∈ Submodule.span ℝ {p₁, p₂}) (hw1 : ‖w‖ = 1) :
    sin (angle p₁ p₂) ≤ |⟪w, p₁⟫| + |⟪w, p₂⟫| := by
  -- independence and acuteness are not needed: `|⟪p₁, p₂⟫| ≤ 1` suffices
  have _ := hind
  have _ := hacute
  -- write `w = a p₁ + b p₂` and `c = ⟪p₁, p₂⟫`
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hw
  have e11 : ⟪p₁, p₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp₁, one_pow]
  have e22 : ⟪p₂, p₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp₂, one_pow]
  have e21 : ⟪p₂, p₁⟫ = ⟪p₁, p₂⟫ := real_inner_comm p₁ p₂
  have hx : ⟪w, p₁⟫ = a + b * ⟪p₁, p₂⟫ := by
    rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left, e11, e21]
    ring
  have hy : ⟪w, p₂⟫ = a * ⟪p₁, p₂⟫ + b := by
    rw [← hab, inner_add_left, real_inner_smul_left, real_inner_smul_left, e22]
    ring
  have hww : ‖w‖ ^ 2 = a ^ 2 + 2 * a * b * ⟪p₁, p₂⟫ + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← hab]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      e11, e22, e21]
    ring
  -- `sin² γ = 1 - c²` and `|c| ≤ 1`
  have hsin2 : sin (angle p₁ p₂) ^ 2 = 1 - ⟪p₁, p₂⟫ ^ 2 := by
    have hcos : cos (angle p₁ p₂) = ⟪p₁, p₂⟫ := by rw [cos_angle, hp₁, hp₂, mul_one, div_one]
    have h := sin_sq_add_cos_sq (angle p₁ p₂)
    rw [hcos] at h
    linarith
  have hc1 : |⟪p₁, p₂⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm p₁ p₂
    rwa [hp₁, hp₂, one_mul] at h
  -- `sin² γ = x² - 2cxy + y² ≤ (|x| + |y|)²` with `x = ⟪w, p₁⟫`, `y = ⟪w, p₂⟫`
  have hcxy : -(⟪p₁, p₂⟫ * (⟪w, p₁⟫ * ⟪w, p₂⟫)) ≤ |⟪w, p₁⟫| * |⟪w, p₂⟫| := by
    calc -(⟪p₁, p₂⟫ * (⟪w, p₁⟫ * ⟪w, p₂⟫))
        ≤ |⟪p₁, p₂⟫ * (⟪w, p₁⟫ * ⟪w, p₂⟫)| := neg_le_abs _
      _ = |⟪p₁, p₂⟫| * (|⟪w, p₁⟫| * |⟪w, p₂⟫|) := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (|⟪w, p₁⟫| * |⟪w, p₂⟫|) := mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = |⟪w, p₁⟫| * |⟪w, p₂⟫| := one_mul _
  have hsq : sin (angle p₁ p₂) ^ 2 ≤ (|⟪w, p₁⟫| + |⟪w, p₂⟫|) ^ 2 := by
    have e : sin (angle p₁ p₂) ^ 2 =
        ⟪w, p₁⟫ ^ 2 - 2 * (⟪p₁, p₂⟫ * (⟪w, p₁⟫ * ⟪w, p₂⟫)) + ⟪w, p₂⟫ ^ 2 := by
      have hw2 : ‖w‖ ^ 2 = 1 := by rw [hw1, one_pow]
      rw [hsin2, hx, hy]
      rw [hww] at hw2
      linear_combination (⟪p₁, p₂⟫ ^ 2 - 1) * hw2
    rw [e, add_sq, sq_abs, sq_abs]
    linarith
  exact (pow_le_pow_iff_left₀ (sin_angle_nonneg p₁ p₂) (by positivity) two_ne_zero).mp hsq

end TightFrameZones
