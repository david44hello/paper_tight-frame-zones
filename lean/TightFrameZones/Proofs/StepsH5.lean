/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TightFrameZones.Defs.Matching
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TightFrameZones.Proofs.Minor

/-! # Freeze 5 proofs (StepsH5), helper h5coef -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry Filter Topology
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Determinant algebra over a commutative ring -/

section Algebra

open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `A` with `u_i v` added to each row `i ∈ s`. -/
private def addRows (A : Matrix ι ι R) (u v : ι → R) (s : Finset ι) : Matrix ι ι R :=
  A + Matrix.of fun i j => if i ∈ s then u i * v j else 0

/-- Adding `u_i v` to the rows in `s` adds `∑_{i ∈ s} u_i det(A with row i replaced by v)`. -/
private lemma det_addRows (u v : ι → R) (s : Finset ι) : ∀ A : Matrix ι ι R,
    (addRows A u v s).det = A.det + ∑ i ∈ s, u i * (A.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    intro A
    have h0 : addRows A u v ∅ = A := by ext i j; simp [addRows]
    simp [h0]
  | insert a s ha ih =>
    intro A
    -- the new row `a` is `A a + u a • v`; split it by linearity
    have hB : addRows A u v (insert a s) = (addRows A u v s).updateRow a (A a + u a • v) := by
      ext i j
      by_cases hi : i = a
      · subst hi; simp [addRows, ha]
      · simp [addRows, hi]
    have hBa : (addRows A u v s).updateRow a (A a) = addRows A u v s := by
      ext i j
      by_cases hi : i = a
      · subst hi; simp [addRows, ha]
      · simp [hi]
    have hBv : (addRows A u v s).updateRow a v = addRows (A.updateRow a v) u v s := by
      ext i j
      by_cases hi : i = a
      · subst hi; simp [addRows, ha]
      · simp [addRows, hi]
    -- two rows equal to `v` give a zero determinant
    have hz : ∀ i ∈ s, u i * ((A.updateRow a v).updateRow i v).det = 0 := by
      intro i hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [det_zero_of_row_eq hia (by rw [updateRow_self, updateRow_ne (Ne.symm hia),
        updateRow_self]), mul_zero]
    rw [hB, det_updateRow_add, det_updateRow_smul, hBa, hBv, ih, ih, Finset.sum_eq_zero hz,
      Finset.sum_insert ha]
    ring

/-- The matrix determinant lemma in adjugate form: `det(A + u vᵀ) = det A + vᵀ adj(A) u`. -/
private lemma det_add_rankOne (A : Matrix ι ι R) (u v : ι → R) :
    (A + Matrix.of fun i j => u i * v j).det = A.det + v ⬝ᵥ A.adjugate *ᵥ u := by
  have h := det_addRows u v Finset.univ A
  have hu : addRows A u v Finset.univ = A + Matrix.of fun i j => u i * v j := by
    ext i j; simp [addRows]
  rw [hu] at h
  rw [h]
  congr 1
  -- Cramer: `(adj A)ᵀ v` lists the determinants with one row replaced by `v`
  have hcol : (adjugate A)ᵀ *ᵥ v = fun r => (A.updateRow r v).det := by
    rw [adjugate_transpose, ← cramer_eq_adjugate_mulVec]
    funext r
    rw [cramer_apply, updateCol_transpose, det_transpose]
  rw [dotProduct_mulVec, ← mulVec_transpose, hcol]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `det(I + N)` is the sum of all principal minors of `N`. -/
private lemma det_one_add_sum (N : Matrix ι ι R) :
    (1 + N).det = ∑ s : Finset ι, (N.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  rw [add_comm]
  change detRowAlternating ((fun i => N i) + fun i => (1 : Matrix ι ι R) i) = _
  rw [AlternatingMap.map_add_univ]
  exact Finset.sum_congr rfl fun s _ => det_piecewise_one_eq_submatrix_det N s

omit [DecidableEq ι] in
/-- A ring map commutes with the quadratic form `yᵀ B y`. -/
private lemma map_quad {S : Type*} [CommRing S] (f : R →+* S) (B : Matrix ι ι R) (y : ι → R) :
    (fun i => f (y i)) ⬝ᵥ B.map f *ᵥ (fun i => f (y i)) = f (y ⬝ᵥ B *ᵥ y) := by
  simp [dotProduct, mulVec, map_sum, map_mul]

/-- `det(A + z y yᵀ) = det A + z yᵀ adj(A) y`, with `A` constant in `z`. -/
private lemma det_C_add_rankOne (A : Matrix ι ι R) (y : ι → R) :
    (A.map C + Matrix.of fun i j => (X : R[X]) * C (y i * y j)).det =
      C A.det + C (y ⬝ᵥ A.adjugate *ᵥ y) * X := by
  have hrank : (Matrix.of fun i j => (X : R[X]) * C (y i * y j)) =
      Matrix.of fun i j => C (y i) * (X * C (y j)) := by
    refine Matrix.ext fun i j => ?_
    change (X : R[X]) * C (y i * y j) = C (y i) * (X * C (y j))
    rw [map_mul]; ring
  have hdet : (A.map C).det = C A.det := (RingHom.map_det C A).symm
  have hadj : (A.map C).adjugate = A.adjugate.map C := (RingHom.map_adjugate C A).symm
  have hv : (fun j => (X : R[X]) * C (y j)) = (X : R[X]) • fun j => C (y j) := by
    funext j; simp
  rw [hrank, det_add_rankOne, hdet, hadj, hv, smul_dotProduct, map_quad, smul_eq_mul, mul_comm]

end Algebra

/-! ## The coefficient of `z t^{k}` in `det(t G + z y yᵀ)` -/

section Coeff

open Matrix
open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `yᵀ adj(t G) y = t^{|ι|-1} yᵀ adj(G) y`. -/
private lemma quad_adj_X_smul (G : Matrix ι ι ℝ) (y : ι → ℝ) :
    (fun i => C (y i)) ⬝ᵥ (Matrix.of fun i j => (X : ℝ[X]) * C (G i j)).adjugate *ᵥ
        (fun i => C (y i)) =
      C (y ⬝ᵥ G.adjugate *ᵥ y) * X ^ (Fintype.card ι - 1) := by
  have hX : (Matrix.of fun i j => (X : ℝ[X]) * C (G i j)) = (X : ℝ[X]) • G.map C := by
    ext i j; simp
  have hadj : (G.map C).adjugate = G.adjugate.map (C : ℝ →+* ℝ[X]) :=
    (RingHom.map_adjugate C G).symm
  rw [hX, adjugate_smul, hadj, smul_mulVec, dotProduct_smul, map_quad, smul_eq_mul, mul_comm]

/-- The matrix `t G + z y yᵀ` (outer variable `z`, inner variable `t`). -/
private def coefMat (G : Matrix ι ι ℝ) (y : ι → ℝ) : Matrix ι ι ℝ[X][X] :=
  Matrix.of (fun i j => C (X * C (G i j))) + Matrix.of (fun i j => X * C (C (y i * y j)))

omit [Fintype ι] [DecidableEq ι] in
private lemma coefMat_eq (G : Matrix ι ι ℝ) (y : ι → ℝ) :
    coefMat G y = (Matrix.of fun i j => (X : ℝ[X]) * C (G i j)).map C +
      Matrix.of fun i j => (X : ℝ[X][X]) * C ((fun k => C (y k)) i * (fun k => C (y k)) j) := by
  ext i j; simp [coefMat]

/-- The coefficient of `z t^k` in `det(t G + z y yᵀ)` is `yᵀ adj(G) y` at `k = |ι| - 1`. -/
private lemma coefMat_coeff (G : Matrix ι ι ℝ) (y : ι → ℝ) (k : ℕ) :
    ((coefMat G y).det.coeff 1).coeff k =
      if k = Fintype.card ι - 1 then y ⬝ᵥ G.adjugate *ᵥ y else 0 := by
  rw [coefMat_eq, det_C_add_rankOne, coeff_add, coeff_C, coeff_C_mul_X]
  simp only [one_ne_zero, ↓reduceIte, zero_add]
  rw [quad_adj_X_smul, coeff_C_mul_X_pow]

/-- The quadratic form of a principal submatrix, read in the order of `sub`. -/
private lemma quad_reindex {m : ℕ} (V : Fin m → Vec D) (x : Fin m → ℝ) (S : Finset (Fin m)) :
    (fun i : S => x i) ⬝ᵥ ((gram V).submatrix (Subtype.val : S → Fin m) Subtype.val).adjugate *ᵥ
        (fun i : S => x i) =
      sub x S ⬝ᵥ (gram (sub V S)).adjugate *ᵥ sub x S := by
  let e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  have he : ∀ k, ((e k : S) : Fin m) = S.orderEmbOfFin rfl k := fun k =>
    Finset.coe_orderIsoOfFin_apply S rfl k
  have hx : sub x S = (fun i : S => x i) ∘ e := by
    funext k; simp [sub, he]
  have hG : gram (sub V S) =
      ((gram V).submatrix (Subtype.val : S → Fin m) Subtype.val).submatrix e e := by
    ext a b; simp [gram, sub, he]
  have hw : ((fun i : S => x i) ∘ e) ∘ e.symm = fun i : S => x i := by
    funext i; simp
  rw [hx, hG, adjugate_submatrix_equiv_self, submatrix_mulVec_equiv, hw]
  simp only [dotProduct, Function.comp_apply]
  exact (e.sum_comp _).symm

/-- `1 + tG + z x xᵀ` with the statement's entries. -/
private lemma one_add_coefMat {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    (1 : Matrix (Fin m) (Fin m) ℝ[X][X]) + Matrix.of (fun i j => C (X * C (G i j))) +
        Matrix.of (fun i j => X * C (C (x i * x j))) = 1 + coefMat G x := by
  rw [add_assoc]; rfl

/-- The coefficient of `z` in `det(I + tG + z x xᵀ)` is `xᵀ adj(I + tG) x`. -/
private lemma coeff_one_det {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    (Matrix.det ((1 : Matrix (Fin m) (Fin m) ℝ[X][X]) + Matrix.of (fun i j => C (X * C (G i j))) +
        Matrix.of (fun i j => X * C (C (x i * x j))))).coeff 1 =
      (fun i => C (x i)) ⬝ᵥ (adjugate ((1 : Matrix (Fin m) (Fin m) ℝ[X]) +
        Matrix.of (fun i j => X * C (G i j)))).mulVec (fun i => C (x i)) := by
  have hM : (1 : Matrix (Fin m) (Fin m) ℝ[X][X]) + Matrix.of (fun i j => C (X * C (G i j))) +
      Matrix.of (fun i j => X * C (C (x i * x j))) =
      ((1 : Matrix (Fin m) (Fin m) ℝ[X]) + Matrix.of (fun i j => X * C (G i j))).map C +
        Matrix.of fun i j => (X : ℝ[X][X]) *
          C ((fun k => C (x k)) i * (fun k => C (x k)) j) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [one_apply_ne h]
  rw [hM, det_C_add_rankOne, coeff_add, coeff_C, coeff_C_mul_X]
  simp

end Coeff

open Matrix
open Polynomial

theorem det_coeff_minors_proved (hD : 1 ≤ D) {m : ℕ} (V : Fin m → Vec D) (x : Fin m → ℝ) :
    ((Matrix.det ((1 : Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℝ))) +
        Matrix.of (fun i j => Polynomial.C (Polynomial.X * Polynomial.C (gram V i j))) +
        Matrix.of (fun i j => Polynomial.X * Polynomial.C (Polynomial.C (x i * x j))))).coeff 1).coeff
          (D - 1) =
      ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
        sub x S ⬝ᵥ (Matrix.adjugate (gram (sub V S))).mulVec (sub x S) := by
  -- expand `det(I + N)` into principal minors and read off each coefficient
  rw [one_add_coefMat, det_one_add_sum, finsetSum_coeff, finsetSum_coeff]
  have hterm : ∀ s : Finset (Fin m),
      (((coefMat (gram V) x).submatrix (Subtype.val : s → Fin m) Subtype.val).det.coeff 1).coeff
          (D - 1) =
        if s.card = D then sub x s ⬝ᵥ (gram (sub V s)).adjugate *ᵥ sub x s else 0 := by
    intro s
    have hsub : (coefMat (gram V) x).submatrix (Subtype.val : s → Fin m) Subtype.val =
        coefMat ((gram V).submatrix Subtype.val Subtype.val) (fun i : s => x i) := rfl
    rw [hsub, coefMat_coeff, Fintype.card_coe]
    by_cases hs : s.card = D
    · simp [hs, quad_reindex]
    · simp only [hs, ↓reduceIte]
      split_ifs with h1
      · -- only the empty minor has the right `t`-degree besides `|s| = D`; its form vanishes
        have : IsEmpty s := Fintype.card_eq_zero_iff.1 (by rw [Fintype.card_coe]; omega)
        simp [dotProduct]
      · rfl
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.sum_filter]
  congr 1
  ext s
  simp [Finset.mem_powersetCard]

theorem adj_coeff_kernelK_proved (hD : 1 ≤ D) {m : ℕ} (V : Fin m → Vec D)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) (x : Fin m → ℝ) :
    (Matrix.det ((1 : Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℝ))) +
        Matrix.of (fun i j => Polynomial.C (Polynomial.X * Polynomial.C (gram V i j))) +
        Matrix.of (fun i j => Polynomial.X * Polynomial.C (Polynomial.C (x i * x j))))).coeff 1 =
      (fun i => Polynomial.C (x i)) ⬝ᵥ (Matrix.adjugate ((1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) +
        Matrix.of (fun i j => Polynomial.X * Polynomial.C (gram V i j)))).mulVec
          (fun i => Polynomial.C (x i)) ∧
    ((fun i => Polynomial.C (x i)) ⬝ᵥ (Matrix.adjugate ((1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) +
        Matrix.of (fun i j => Polynomial.X * Polynomial.C (gram V i j)))).mulVec
          (fun i => Polynomial.C (x i))).coeff (D - 1) =
      (frameMatrix V).det * (x ⬝ᵥ (kernelK V).mulVec x) := by
  refine ⟨coeff_one_det (gram V) x, ?_⟩
  -- the coefficient of `t^{D-1}` is the minor sum, which equation (21) evaluates
  rw [← coeff_one_det (gram V) x, det_coeff_minors_proved hD V x]
  exact (minor_identity_proved V hspan x).1

/-- `G = Uᵀ U` for the pole matrix `U`. -/
private lemma gram_eq_pole {m : ℕ} (V : Fin m → Vec D) :
    gram V = (poleMatrix V)ᵀ * poleMatrix V := by
  ext a b
  simp [gram, poleMatrix, Matrix.mul_apply, PiLp.inner_apply, mul_comm]

/-- `x ↦ U x` embeds the `λ`-eigenspace of `Uᵀ U` into that of `U Uᵀ` for `λ ≠ 0`. -/
private lemma finrank_eigen_le {p q : ℕ} (U : Matrix (Fin p) (Fin q) ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (Uᵀ * U)) lam) ≤
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (U * Uᵀ)) lam) := by
  have hmaps : ∀ x ∈ Module.End.eigenspace (Matrix.toLin' (Uᵀ * U)) lam,
      Matrix.toLin' U x ∈ Module.End.eigenspace (Matrix.toLin' (U * Uᵀ)) lam := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hx ⊢
    rw [Matrix.toLin'_apply, mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, hx, mulVec_smul]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (Matrix.toLin' U).restrict hmaps) ((injective_iff_map_eq_zero _).2 fun x hx0 => ?_)
  have hx := x.2
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hx
  have hU : U *ᵥ (x : Fin q → ℝ) = 0 := by
    simpa using congrArg Subtype.val hx0
  -- `λ x = Uᵀ U x = 0`
  have hzero : lam • (x : Fin q → ℝ) = 0 := by
    rw [← hx, ← mulVec_mulVec, hU, mulVec_zero]
  exact Subtype.ext ((smul_eq_zero.1 hzero).resolve_left hlam)

theorem gram_frame_eigen_proved {m : ℕ} (V : Fin m → Vec D)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) :
    (∀ lam : ℝ, 0 < lam →
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (gram V)) lam) =
        Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (frameMatrix V)) lam)) ∧
    ∀ (lam : ℝ) (x : Fin m → ℝ), 0 < lam → (gram V).mulVec x = lam • x →
      ((poleMatrix V).transpose * ((frameMatrix V)⁻¹ * (frameMatrix V)⁻¹) *
        poleMatrix V).mulVec x = lam⁻¹ • x := by
  have hG := gram_eq_pole V
  have hF : frameMatrix V = poleMatrix V * (poleMatrix V)ᵀ := rfl
  refine ⟨fun lam hlam => ?_, fun lam x hlam hx => ?_⟩
  · -- `V` and `Vᵀ` intertwine the two eigenspaces in both directions
    have h1 := finrank_eigen_le (poleMatrix V) hlam.ne'
    have h2 := finrank_eigen_le (poleMatrix V)ᵀ hlam.ne'
    rw [transpose_transpose] at h2
    rw [hG, hF]
    exact le_antisymm h1 h2
  · have hdet : IsUnit (frameMatrix V).det :=
      isUnit_iff_ne_zero.2 (VolumeSampling.frame_det_ne_zero_of_span hspan)
    -- `w = V x` is a `λ`-eigenvector of `F`, so `F⁻¹ w = w / λ`
    have hw : frameMatrix V *ᵥ (poleMatrix V *ᵥ x) = lam • (poleMatrix V *ᵥ x) := by
      rw [hF, mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, ← hG, hx, mulVec_smul]
    have hinv : (frameMatrix V)⁻¹ *ᵥ (poleMatrix V *ᵥ x) = lam⁻¹ • (poleMatrix V *ᵥ x) := by
      have h1 : (frameMatrix V)⁻¹ *ᵥ (frameMatrix V *ᵥ (poleMatrix V *ᵥ x)) =
          poleMatrix V *ᵥ x := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
      rw [hw, mulVec_smul] at h1
      rw [← smul_right_inj hlam.ne', smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
      exact h1
    -- `Vᵀ F⁻² V x = λ⁻² G x = x / λ`
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hinv, mulVec_smul, hinv,
      mulVec_smul, mulVec_smul, mulVec_mulVec, ← hG, hx, smul_smul, smul_smul]
    congr 1
    field_simp

end TightFrameZones
