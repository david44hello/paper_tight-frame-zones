/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import TightFrameZones.Proofs.Bridge
public import TightFrameZones.Defs.Basis
public import SphericalZones.Four.Cut
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Section 6: volume sampling and Lemma 6.1 -/

@[expose] public section
noncomputable section
namespace TightFrameZones

open Real Set SphericalZones InnerProductGeometry
open Matrix hiding gram
open scoped RealInnerProductSpace BigOperators

variable {D n : ℕ}

/-! ## Cauchy–Binet -/

/-- `det U_S` for a `D`-subset `S` read in increasing order; zero for subsets of another size. -/
private def minorDet {m : ℕ} (A : Matrix (Fin D) (Fin m) ℝ) (S : Finset (Fin m)) : ℝ :=
  if h : S.card = D then (A.submatrix id (S.orderEmbOfFin h)).det else 0

private lemma minorDet_of_card {m : ℕ} (A : Matrix (Fin D) (Fin m) ℝ) {S : Finset (Fin m)}
    (h : S.card = D) : minorDet A S = (A.submatrix id (S.orderEmbOfFin h)).det := by
  simp [minorDet, h]

/-- Expanding `det (A Bᵀ)` over all maps `p : Fin D → Fin m` (multilinearity in columns). -/
private lemma det_mul_transpose_expand {m : ℕ} (A B : Matrix (Fin D) (Fin m) ℝ) :
    (A * Bᵀ).det = ∑ p : Fin D → Fin m, (∏ i, B i (p i)) * (A.submatrix id p).det := by
  simp only [det_apply', mul_apply, transpose_apply, Finset.prod_univ_sum, Finset.mul_sum,
    Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, Finset.prod_mul_distrib]
  ring

/-- The terms of a fixed subset `S`: the maps `p = e_S ∘ τ` with `τ` a permutation. -/
private lemma minorDet_mul_eq_sum {m : ℕ} (A B : Matrix (Fin D) (Fin m) ℝ) {S : Finset (Fin m)}
    (h : S.card = D) :
    minorDet A S * minorDet B S = ∑ τ : Equiv.Perm (Fin D),
      (∏ i, B i (S.orderEmbOfFin h (τ i))) * (A.submatrix id (S.orderEmbOfFin h ∘ τ)).det := by
  rw [minorDet_of_card A h, minorDet_of_card B h, ← det_transpose (B.submatrix id _),
    det_apply' (B.submatrix id (S.orderEmbOfFin h))ᵀ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hA : (A.submatrix id (S.orderEmbOfFin h ∘ τ)).det =
      Equiv.Perm.sign τ * (A.submatrix id (S.orderEmbOfFin h)).det := by
    rw [← det_permute']
    rfl
  rw [hA]
  simp only [transpose_apply, submatrix_apply, id]
  ring

private lemma card_of_mem_product {m : ℕ} {x : Finset (Fin m) × Equiv.Perm (Fin D)}
    (hx : x ∈ Finset.powersetCard D Finset.univ ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin D)))) :
    x.1.card = D :=
  (Finset.mem_powersetCard.1 (Finset.mem_product.1 hx).1).2

/-- Injective maps `Fin D → Fin m` are exactly `e_S ∘ τ`, uniquely. -/
private lemma sum_injective_eq {m : ℕ} (g : (Fin D → Fin m) → ℝ) :
    ∑ p ∈ Finset.univ.filter Function.Injective, g p =
      ∑ x ∈ Finset.powersetCard D Finset.univ ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin D))),
        (if h : x.1.card = D then g (x.1.orderEmbOfFin h ∘ x.2) else 0) := by
  symm
  refine Finset.sum_bij (fun x hx => x.1.orderEmbOfFin (card_of_mem_product hx) ∘ x.2)
    ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (x.1.orderEmbOfFin (card_of_mem_product hx)).injective.comp x.2.injective⟩
  · rintro ⟨S, τ⟩ hx ⟨S', τ'⟩ hx' hxy
    have hr : ∀ (T : Finset (Fin m)) (hT : T.card = D) (σ : Equiv.Perm (Fin D)),
        Set.range (T.orderEmbOfFin hT ∘ σ) = (T : Set (Fin m)) := fun T hT σ => by
      rw [σ.surjective.range_comp, Finset.range_orderEmbOfFin]
    have hS : S = S' := by
      have h1 := hr S (card_of_mem_product hx) τ
      have h2 := hr S' (card_of_mem_product hx') τ'
      simp only at hxy
      rw [hxy, h2] at h1
      exact_mod_cast h1.symm
    subst hS
    have hτ : τ = τ' := Equiv.ext fun i =>
      (S.orderEmbOfFin (card_of_mem_product hx)).injective (congrFun hxy i)
    rw [hτ]
  · intro p hp
    have hinj : Function.Injective p := (Finset.mem_filter.1 hp).2
    have hS : (Finset.univ.image p).card = D := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hmem : ∀ i, p i ∈ Set.range ((Finset.univ.image p).orderEmbOfFin hS) := fun i => by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem p (Finset.mem_univ i))
    choose f hf using hmem
    have hfinj : Function.Injective f := fun a b hab => hinj (by rw [← hf a, ← hf b, hab])
    refine ⟨(Finset.univ.image p, Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)),
      Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩,
        Finset.mem_univ _⟩, ?_⟩
    funext i
    exact hf i
  · intro x hx
    simp [card_of_mem_product hx]

/-- **Cauchy–Binet**: `det (A Bᵀ) = ∑_{|S| = D} det A_S det B_S`. -/
private lemma cauchy_binet {m : ℕ} (A B : Matrix (Fin D) (Fin m) ℝ) :
    (A * Bᵀ).det = ∑ S ∈ Finset.powersetCard D Finset.univ, minorDet A S * minorDet B S := by
  have hfilter : ∑ p ∈ Finset.univ.filter Function.Injective,
      (∏ i, B i (p i)) * (A.submatrix id p).det =
      ∑ p : Fin D → Fin m, (∏ i, B i (p i)) * (A.submatrix id p).det := by
    refine Finset.sum_filter_of_ne fun p _ hp => ?_
    by_contra hinj
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hinj
    exact hp (by rw [det_zero_of_column_eq hne fun k => by simp [hab], mul_zero])
  rw [det_mul_transpose_expand, ← hfilter, sum_injective_eq, Finset.sum_product]
  refine Finset.sum_congr rfl fun S hS => ?_
  have h := (Finset.mem_powersetCard.1 hS).2
  rw [minorDet_mul_eq_sum A B h]
  exact Finset.sum_congr rfl fun τ _ => by simp [h]

/-! ## Subfamilies as column submatrices -/

/-- `G_S = U_Sᵀ U_S` for any reindexing of columns. -/
private lemma gram_comp_eq {m k : ℕ} (V : Fin m → Vec D) (e : Fin k → Fin m) :
    gram (V ∘ e) = ((poleMatrix V).submatrix id e)ᵀ * (poleMatrix V).submatrix id e := by
  ext a b
  simp [gram, poleMatrix, mul_apply, PiLp.inner_apply, mul_comm]

private lemma updateRow_submatrix {m k : ℕ} (A : Matrix (Fin D) (Fin m) ℝ) (r : Fin D)
    (x : Fin m → ℝ) (e : Fin k → Fin m) :
    (A.updateRow r x).submatrix id e = (A.submatrix id e).updateRow r (x ∘ e) := by
  ext a b
  by_cases hab : a = r
  · subst hab
    simp
  · simp [hab]

/-- `det G_S = (det U_S)²`. -/
private lemma det_gram_sub {m : ℕ} (V : Fin m → Vec D) {S : Finset (Fin m)} (h : S.card = D) :
    (gram (sub V S)).det = minorDet (poleMatrix V) S ^ 2 := by
  have key : ∀ (k : ℕ) (e : Fin k → Fin m) (hk : k = D),
      (gram (V ∘ e)).det = ((poleMatrix V).submatrix id (e ∘ Fin.cast hk.symm)).det ^ 2 := by
    intro k e hk
    subst hk
    rw [gram_comp_eq, det_mul, det_transpose, sq]
    rfl
  rw [minorDet_of_card _ h]
  exact key S.card (S.orderEmbOfFin rfl) h

/-- Cramer: `vᵀ adj(Pᵀ P) v = ∑_r det(P with row r replaced by v)²`. -/
private lemma dot_adjugate_square (P : Matrix (Fin D) (Fin D) ℝ) (v : Fin D → ℝ) :
    v ⬝ᵥ adjugate (Pᵀ * P) *ᵥ v = ∑ r, (P.updateRow r v).det ^ 2 := by
  have hcol : (adjugate P)ᵀ *ᵥ v = fun r => (P.updateRow r v).det := by
    rw [adjugate_transpose, ← cramer_eq_adjugate_mulVec]
    funext r
    rw [cramer_apply, updateCol_transpose, det_transpose]
  rw [adjugate_mul_distrib, ← adjugate_transpose, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, hcol]
  simp [dotProduct, sq]

/-- `x_Sᵀ adj(G_S) x_S = ∑_r (det of U_S with row r replaced by x_S)²`. -/
private lemma quad_sub {m : ℕ} (V : Fin m → Vec D) (x : Fin m → ℝ) {S : Finset (Fin m)}
    (h : S.card = D) :
    sub x S ⬝ᵥ adjugate (gram (sub V S)) *ᵥ sub x S =
      ∑ r, minorDet ((poleMatrix V).updateRow r x) S ^ 2 := by
  have key : ∀ (k : ℕ) (e : Fin k → Fin m) (hk : k = D),
      (x ∘ e) ⬝ᵥ adjugate (gram (V ∘ e)) *ᵥ (x ∘ e) =
        ∑ r, (((poleMatrix V).updateRow r x).submatrix id (e ∘ Fin.cast hk.symm)).det ^ 2 := by
    intro k e hk
    subst hk
    rw [gram_comp_eq, dot_adjugate_square]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [updateRow_submatrix]
    rfl
  simp only [minorDet_of_card _ h]
  exact key S.card (S.orderEmbOfFin rfl) h

/-! ## Multilinearity of the minors in one row -/

private lemma minorDet_updateRow_add {m : ℕ} (A : Matrix (Fin D) (Fin m) ℝ) (r : Fin D)
    (u v : Fin m → ℝ) (S : Finset (Fin m)) :
    minorDet (A.updateRow r (u + v)) S =
      minorDet (A.updateRow r u) S + minorDet (A.updateRow r v) S := by
  by_cases h : S.card = D
  · simp only [minorDet_of_card _ h, updateRow_submatrix]
    rw [show (u + v) ∘ ⇑(S.orderEmbOfFin h) = u ∘ ⇑(S.orderEmbOfFin h) + v ∘ ⇑(S.orderEmbOfFin h)
      from rfl, det_updateRow_add]
  · simp [minorDet, h]

private lemma minorDet_updateRow_smul {m : ℕ} (A : Matrix (Fin D) (Fin m) ℝ) (r : Fin D)
    (c : ℝ) (u : Fin m → ℝ) (S : Finset (Fin m)) :
    minorDet (A.updateRow r (c • u)) S = c * minorDet (A.updateRow r u) S := by
  by_cases h : S.card = D
  · simp only [minorDet_of_card _ h, updateRow_submatrix]
    rw [show (c • u) ∘ ⇑(S.orderEmbOfFin h) = c • (u ∘ ⇑(S.orderEmbOfFin h)) from rfl,
      det_updateRow_smul]
  · simp [minorDet, h]

/-- Replacing row `r` by the combination `Aᵀ y` of all rows multiplies the minor by `y r`. -/
private lemma minorDet_updateRow_mulVec {m : ℕ} (A : Matrix (Fin D) (Fin m) ℝ) (r : Fin D)
    (y : Fin D → ℝ) (S : Finset (Fin m)) :
    minorDet (A.updateRow r (Aᵀ *ᵥ y)) S = y r * minorDet A S := by
  by_cases h : S.card = D
  · simp only [minorDet_of_card _ h, updateRow_submatrix]
    have hcomb : (Aᵀ *ᵥ y) ∘ S.orderEmbOfFin h =
        ∑ k, y k • (A.submatrix id (S.orderEmbOfFin h)) k := by
      funext a
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hcomb, det_updateRow_sum, smul_eq_mul]
  · simp [minorDet, h]

/-! ## A rank-one perturbation of one row -/

private lemma sum_sq_comb {ι : Type*} (s : Finset ι) (a d : ι → ℝ) (α β : ℝ) :
    ∑ i ∈ s, (α * a i + β * d i) * (α * a i + β * d i) =
      α ^ 2 * ∑ i ∈ s, a i * a i + 2 * α * β * ∑ i ∈ s, a i * d i +
        β ^ 2 * ∑ i ∈ s, d i * d i := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `det (F + c e_r e_rᵀ) = det F (1 + c F⁻¹_rr)` (matrix determinant lemma). -/
private lemma det_add_diag_single {F : Matrix (Fin D) (Fin D) ℝ} (hF : IsUnit F.det) (r : Fin D)
    (c : ℝ) :
    (F + Matrix.of fun a b => if a = r ∧ b = r then c else 0).det =
      F.det * (1 + c * F⁻¹ r r) := by
  have hrank : (Matrix.of fun a b => if a = r ∧ b = r then c else 0) =
      replicateCol Unit (Pi.single r c) * replicateRow Unit (Pi.single r (1 : ℝ)) := by
    ext a b
    by_cases ha : a = r <;> by_cases hb : b = r <;>
      simp [mul_apply, replicateCol_apply, replicateRow_apply, ha, hb]
  rw [hrank, det_add_replicateCol_mul_replicateRow hF,
    det_unique (1 + replicateRow Unit (Pi.single r (1 : ℝ)) * F⁻¹ *
      replicateCol Unit (Pi.single r c)),
    ← replicateRow_vecMul,
    Matrix.add_apply, one_apply_eq, replicateRow_mul_replicateCol_apply]
  simp [dotProduct, vecMul, Pi.single_apply, mul_comm]

/-- With `U w = 0`, adding `t w` to row `r` of `U` changes `U Uᵀ` only at `(r, r)`. -/
private lemma frame_updateRow_mul {m : ℕ} (U : Matrix (Fin D) (Fin m) ℝ) (r : Fin D)
    (w : Fin m → ℝ) (hw : U *ᵥ w = 0) (t : ℝ) :
    U.updateRow r (U r + t • w) * (U.updateRow r (U r + t • w))ᵀ =
      U * Uᵀ + Matrix.of fun a b => if a = r ∧ b = r then t ^ 2 * (w ⬝ᵥ w) else 0 := by
  have hUw : ∀ a, ∑ k, U a k * w k = 0 := fun a => congrFun hw a
  have hrow : ∀ a k, U.updateRow r (U r + t • w) a k =
      U a k + (if a = r then t else 0) * w k := by
    intro a k
    by_cases ha : a = r
    · subst ha
      simp
    · simp [ha]
  ext a b
  have hexp : ∀ k, (U a k + (if a = r then t else 0) * w k) *
      (U b k + (if b = r then t else 0) * w k) =
      U a k * U b k + (if b = r then t else 0) * (U a k * w k) +
        (if a = r then t else 0) * (U b k * w k) +
        ((if a = r then t else 0) * (if b = r then t else 0)) * (w k * w k) := fun k => by ring
  simp only [mul_apply, transpose_apply, hrow, Matrix.add_apply, of_apply, hexp,
    Finset.sum_add_distrib, ← Finset.mul_sum, hUw, mul_zero, add_zero]
  by_cases ha : a = r <;> by_cases hb : b = r <;>
    simp [ha, hb, dotProduct, sq]

/-- With `U w = 0`: `∑_S det U_S det U_S^{r←w} = 0` and
`∑_S (det U_S^{r←w})² = det F · |w|² · F⁻¹_rr`. -/
private lemma sums_updateRow_kernel {m : ℕ} (U : Matrix (Fin D) (Fin m) ℝ)
    (hF : IsUnit (U * Uᵀ).det) (r : Fin D) (w : Fin m → ℝ) (hw : U *ᵥ w = 0) :
    ∑ S ∈ Finset.powersetCard D Finset.univ, minorDet U S * minorDet (U.updateRow r w) S = 0 ∧
      ∑ S ∈ Finset.powersetCard D Finset.univ,
          minorDet (U.updateRow r w) S * minorDet (U.updateRow r w) S =
        (U * Uᵀ).det * ((w ⬝ᵥ w) * (U * Uᵀ)⁻¹ r r) := by
  -- compare `det (U_t U_tᵀ)` by Cauchy–Binet and by the determinant lemma at `t = ± 1`
  have ht : ∀ t : ℝ, (U * Uᵀ).det * (1 + t ^ 2 * (w ⬝ᵥ w) * (U * Uᵀ)⁻¹ r r) =
      1 ^ 2 * ∑ S ∈ Finset.powersetCard D Finset.univ, minorDet U S * minorDet U S +
        2 * 1 * t * ∑ S ∈ Finset.powersetCard D Finset.univ,
          minorDet U S * minorDet (U.updateRow r w) S +
        t ^ 2 * ∑ S ∈ Finset.powersetCard D Finset.univ,
          minorDet (U.updateRow r w) S * minorDet (U.updateRow r w) S := by
    intro t
    have hmin : ∀ S, minorDet (U.updateRow r (U r + t • w)) S =
        1 * minorDet U S + t * minorDet (U.updateRow r w) S := fun S => by
      rw [minorDet_updateRow_add, minorDet_updateRow_smul, updateRow_eq_self, one_mul]
    rw [← det_add_diag_single hF, ← frame_updateRow_mul U r w hw t,
      cauchy_binet (U.updateRow r (U r + t • w)) (U.updateRow r (U r + t • w))]
    simp only [hmin]
    exact sum_sq_comb _ _ _ _ _
  have h1 := ht 1
  have h2 := ht (-1)
  rw [← cauchy_binet U U] at h1 h2
  constructor
  · linear_combination (-1 / 4 : ℝ) * h1 + (1 / 4 : ℝ) * h2
  · linear_combination (-1 / 2 : ℝ) * h1 + (-1 / 2 : ℝ) * h2

/-! ## The frame operator and the kernel `K_R` -/

/-- `F = U Uᵀ` is invertible when the poles span: `F x = 0` forces `Uᵀ x = 0`, so `x ⊥ u_i`. -/
private lemma frame_det_ne_zero {m : ℕ} {V : Fin m → Vec D}
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) : (frameMatrix V).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hx0
  have hUx : (poleMatrix V)ᵀ *ᵥ x = 0 := by
    have h1 : x ⬝ᵥ (frameMatrix V *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [frameMatrix, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose] at h1
    exact dotProduct_self_eq_zero.1 h1
  set w : Vec D := WithLp.toLp 2 x with hw_def
  have hw : ∀ i, ⟪V i, w⟫ = 0 := fun i => by
    have h := congrFun hUx i
    simpa [Matrix.mulVec, dotProduct, poleMatrix, PiLp.inner_apply, hw_def, mul_comm] using h
  have hle : Submodule.span ℝ (Set.range V) ≤ LinearMap.ker (innerₛₗ ℝ w) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp [real_inner_comm, hw i]
  have hmem : w ∈ LinearMap.ker (innerₛₗ ℝ w) := hle (hspan ▸ Submodule.mem_top)
  have hw0 : w = 0 := by simpa using hmem
  simpa [hw_def] using hw0

/-- `det F = ∑_S (det U_S)² > 0`. -/
private lemma frame_det_pos {m : ℕ} {V : Fin m → Vec D}
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) : 0 < (frameMatrix V).det := by
  have hnn : 0 ≤ (frameMatrix V).det := by
    rw [frameMatrix, cauchy_binet]
    exact Finset.sum_nonneg fun S _ => mul_self_nonneg _
  exact lt_of_le_of_ne hnn (frame_det_ne_zero hspan).symm

/-- `tr K_R = T_R (m - D) + tr(F⁻² F) = (m - D + 1) T_R`. -/
private lemma trace_kernelK {m : ℕ} (V : Fin m → Vec D) (hF : IsUnit (frameMatrix V).det) :
    (kernelK V).trace = ((m : ℝ) - D + 1) * (frameMatrix V)⁻¹.trace := by
  have hmul : poleMatrix V * (poleMatrix V)ᵀ * (frameMatrix V)⁻¹ = 1 := mul_nonsing_inv _ hF
  have h1 : ((poleMatrix V)ᵀ * (frameMatrix V)⁻¹ * poleMatrix V).trace = D := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hmul, trace_one, Fintype.card_fin]
  have h2 : ((poleMatrix V)ᵀ * ((frameMatrix V)⁻¹ * (frameMatrix V)⁻¹) * poleMatrix V).trace =
      (frameMatrix V)⁻¹.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  rw [kernelK, trace_add, trace_smul, trace_sub, trace_one, Fintype.card_fin, h1, h2, smul_eq_mul]
  ring

/-- `xᵀ K x = T |w|² + |y|²` for `y = F⁻¹ U x` and `w = x - Uᵀ y ∈ ker U`. -/
private lemma quad_kernel {m : ℕ} (U : Matrix (Fin D) (Fin m) ℝ) (Fi : Matrix (Fin D) (Fin D) ℝ)
    (hFi : Fiᵀ = Fi) (c : ℝ) (x w : Fin m → ℝ) (y : Fin D → ℝ) (hy : y = Fi *ᵥ (U *ᵥ x))
    (hw : w = x - Uᵀ *ᵥ y) (hUw : U *ᵥ w = 0) :
    x ⬝ᵥ (c • (1 - Uᵀ * Fi * U) + Uᵀ * (Fi * Fi) * U) *ᵥ x = c * (w ⬝ᵥ w) + y ⬝ᵥ y := by
  have hKx : (c • (1 - Uᵀ * Fi * U) + Uᵀ * (Fi * Fi) * U) *ᵥ x = c • w + Uᵀ *ᵥ (Fi *ᵥ y) := by
    simp only [add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]
    rw [← hy, ← hw]
  have hT : ∀ (v : Fin m → ℝ) (z : Fin D → ℝ), v ⬝ᵥ Uᵀ *ᵥ z = (U *ᵥ v) ⬝ᵥ z := fun v z => by
    rw [dotProduct_mulVec, vecMul_transpose]
  have hxw : x ⬝ᵥ w = w ⬝ᵥ w := by
    have hx : x = Uᵀ *ᵥ y + w := by
      rw [hw]
      abel
    rw [hx, add_dotProduct, dotProduct_comm (Uᵀ *ᵥ y), hT, hUw, zero_dotProduct, zero_add]
  have hyy : (U *ᵥ x) ⬝ᵥ (Fi *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hFi, ← hy]
  rw [hKx, dotProduct_add, dotProduct_smul, smul_eq_mul, hxw, hT, hyy]

/-- The coefficient identity (21): `∑_{|S| = D} x_Sᵀ adj(G_S) x_S = det F · xᵀ K x`. -/
private lemma sum_quad_eq {m : ℕ} (V : Fin m → Vec D) (hF : IsUnit (frameMatrix V).det)
    (x : Fin m → ℝ) :
    ∑ S ∈ Finset.powersetCard D Finset.univ, sub x S ⬝ᵥ adjugate (gram (sub V S)) *ᵥ sub x S =
      (frameMatrix V).det * (x ⬝ᵥ kernelK V *ᵥ x) := by
  have hFU : frameMatrix V = poleMatrix V * (poleMatrix V)ᵀ := rfl
  obtain ⟨y, hy⟩ : ∃ y, y = (frameMatrix V)⁻¹ *ᵥ (poleMatrix V *ᵥ x) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x - (poleMatrix V)ᵀ *ᵥ y := ⟨_, rfl⟩
  have hUw : poleMatrix V *ᵥ w = 0 := by
    rw [hw, mulVec_sub, mulVec_mulVec, hy, mulVec_mulVec, ← hFU, mul_nonsing_inv _ hF,
      one_mulVec, sub_self]
  have hx : x = (poleMatrix V)ᵀ *ᵥ y + w := by
    rw [hw]
    abel
  have hFiT : ((frameMatrix V)⁻¹)ᵀ = (frameMatrix V)⁻¹ := by
    rw [transpose_nonsing_inv, frameMatrix, transpose_mul, transpose_transpose]
  have hK : x ⬝ᵥ kernelK V *ᵥ x = (frameMatrix V)⁻¹.trace * (w ⬝ᵥ w) + y ⬝ᵥ y :=
    quad_kernel (poleMatrix V) _ hFiT _ x w y hy hw hUw
  -- one row `r` at a time
  have hrow : ∀ r, ∑ S ∈ Finset.powersetCard D Finset.univ,
      minorDet ((poleMatrix V).updateRow r x) S ^ 2 =
      (frameMatrix V).det * (y r ^ 2 + (w ⬝ᵥ w) * (frameMatrix V)⁻¹ r r) := by
    intro r
    obtain ⟨h0, h1⟩ := sums_updateRow_kernel (poleMatrix V) hF r w hUw
    have hmin : ∀ S, minorDet ((poleMatrix V).updateRow r x) S ^ 2 =
        (y r * minorDet (poleMatrix V) S + 1 * minorDet ((poleMatrix V).updateRow r w) S) *
        (y r * minorDet (poleMatrix V) S + 1 * minorDet ((poleMatrix V).updateRow r w) S) := by
      intro S
      rw [sq, hx, minorDet_updateRow_add, minorDet_updateRow_mulVec, one_mul]
    rw [Finset.sum_congr rfl fun S _ => hmin S, sum_sq_comb, h0, h1, ← cauchy_binet, ← hFU]
    ring
  calc ∑ S ∈ Finset.powersetCard D Finset.univ, sub x S ⬝ᵥ adjugate (gram (sub V S)) *ᵥ sub x S
      = ∑ S ∈ Finset.powersetCard D Finset.univ, ∑ r,
          minorDet ((poleMatrix V).updateRow r x) S ^ 2 :=
        Finset.sum_congr rfl fun S hS => quad_sub V x (Finset.mem_powersetCard.1 hS).2
    _ = ∑ r, ∑ S ∈ Finset.powersetCard D Finset.univ,
          minorDet ((poleMatrix V).updateRow r x) S ^ 2 := Finset.sum_comm
    _ = ∑ r, (frameMatrix V).det * (y r ^ 2 + (w ⬝ᵥ w) * (frameMatrix V)⁻¹ r r) :=
        Finset.sum_congr rfl fun r _ => hrow r
    _ = (frameMatrix V).det * (x ⬝ᵥ kernelK V *ᵥ x) := by
        rw [← Finset.mul_sum, hK, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [dotProduct, trace, diag_apply, sq]
        ring

/-! ## The four statements -/

theorem volume_sampling_probs_proved {m : ℕ} (V : Fin m → Vec D)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) :
    (∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)), volProb V S) = 1 ∧
      ∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
        0 ≤ volProb V S ∧ (0 < volProb V S ↔ LinearIndependent ℝ (sub V S)) := by
  have hdet := frame_det_ne_zero hspan
  have hpos := frame_det_pos hspan
  refine ⟨?_, fun S _ => ⟨?_, ?_⟩⟩
  · -- Cauchy–Binet: `∑_S det G_S = det F`
    have hsumG : ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
        (gram (sub V S)).det = (frameMatrix V).det := by
      rw [frameMatrix, cauchy_binet]
      exact Finset.sum_congr rfl fun S hS => by
        rw [det_gram_sub V (Finset.mem_powersetCard.1 hS).2, sq]
    simp only [volProb]
    rw [← Finset.sum_div, hsumG, div_self hdet]
  · exact div_nonneg (Matrix.posSemidef_gram ℝ (sub V S)).det_nonneg hpos.le
  · have hnn : 0 ≤ (gram (sub V S)).det := (Matrix.posSemidef_gram ℝ (sub V S)).det_nonneg
    rw [volProb, div_pos_iff_of_pos_right hpos, ← Matrix.det_gram_ne_zero_iff_linearIndependent]
    exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne hnn (Ne.symm h)⟩

theorem lemma_6_1_proved {m : ℕ} (V : Fin m → Vec D) (hspan : Submodule.span ℝ (Set.range V) = ⊤) :
    (∀ x : Fin m → ℝ,
      ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
          volProb V S * (sub x S ⬝ᵥ (gram (sub V S))⁻¹.mulVec (sub x S)) ≤
        x ⬝ᵥ (kernelK V).mulVec x) ∧
      ((∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
          LinearIndependent ℝ (sub V S)) →
        ∀ x : Fin m → ℝ,
          ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
              volProb V S * (sub x S ⬝ᵥ (gram (sub V S))⁻¹.mulVec (sub x S)) =
            x ⬝ᵥ (kernelK V).mulVec x) ∧
      (kernelK V).trace = ((m : ℝ) - D + 1) * (frameMatrix V)⁻¹.trace := by
  have hdet := frame_det_ne_zero hspan
  have hunit : IsUnit (frameMatrix V).det := isUnit_iff_ne_zero.2 hdet
  have hpos := frame_det_pos hspan
  -- each term is `x_Sᵀ adj(G_S) x_S / det F` for a basis and `0` otherwise
  have hterm : ∀ (S : Finset (Fin m)) (x : Fin m → ℝ),
      volProb V S * (sub x S ⬝ᵥ (gram (sub V S))⁻¹.mulVec (sub x S)) =
        if (gram (sub V S)).det = 0 then 0
        else (sub x S ⬝ᵥ adjugate (gram (sub V S)) *ᵥ sub x S) / (frameMatrix V).det := by
    intro S x
    rw [volProb, inv_def, Ring.inverse_eq_inv, smul_mulVec, dotProduct_smul, smul_eq_mul]
    split_ifs with h0
    · simp [h0]
    · field_simp
  -- singular subsets contribute `x_Sᵀ adj(G_S) x_S ≥ 0` to the full sum
  have hq : ∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)), ∀ x : Fin m → ℝ,
      0 ≤ sub x S ⬝ᵥ adjugate (gram (sub V S)) *ᵥ sub x S := fun S hS x => by
    rw [quad_sub V x (Finset.mem_powersetCard.1 hS).2]
    exact Finset.sum_nonneg fun r _ => sq_nonneg _
  have hsum : ∀ x : Fin m → ℝ, ∑ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
      (sub x S ⬝ᵥ adjugate (gram (sub V S)) *ᵥ sub x S) / (frameMatrix V).det =
        x ⬝ᵥ (kernelK V).mulVec x := fun x => by
    rw [← Finset.sum_div, sum_quad_eq V hunit x, mul_div_cancel_left₀ _ hdet]
  refine ⟨fun x => ?_, fun hli x => ?_, trace_kernelK V hunit⟩
  · rw [← hsum x]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [hterm S x]
    split_ifs
    · exact div_nonneg (hq S hS x) hpos.le
    · exact le_rfl
  · rw [← hsum x]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hne : (gram (sub V S)).det ≠ 0 :=
      Matrix.det_gram_ne_zero_iff_linearIndependent.2 (hli S hS)
    simp [hterm S x, hne]

theorem lemma_6_1_example_proved :
    (∀ S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)),
      LinearIndependent ℝ (sub (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1] : Fin 3 → Vec 2) S) →
      (gram (sub (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1] : Fin 3 → Vec 2) S))⁻¹.trace = 2) ∧
      (kernelK (![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1] : Fin 3 → Vec 2)).trace = 3 := by
  set V3 : Fin 3 → Vec 2 := ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
    EuclideanSpace.single 1 1] with hV3
  have hval : ∀ i, V3 i = EuclideanSpace.single 0 1 ∨ V3 i = EuclideanSpace.single 1 1 := by
    intro i
    fin_cases i <;> simp [hV3]
  -- `F = diag(2, 1)`
  have hF : frameMatrix V3 = !![2, 0; 0, 1] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hV3, frameMatrix, poleMatrix, mul_apply, Fin.sum_univ_three, one_add_one_eq_two]
  have hFinv : (frameMatrix V3)⁻¹ = !![1 / 2, 0; 0, 1] := by
    rw [hF]
    apply inv_eq_left_inv
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two]
  have hunit : IsUnit (frameMatrix V3).det := by
    rw [hF, det_fin_two_of]
    norm_num
  refine ⟨fun S hS hli => ?_, ?_⟩
  · -- a basis consists of `e₁` and `e₂`, so `G_S = I`
    have hcard := (Finset.mem_powersetCard.1 hS).2
    have hG : gram (sub V3 S) = 1 := by
      ext a b
      rw [one_apply]
      by_cases hab : a = b
      · subst hab
        rcases hval (S.orderEmbOfFin rfl a) with h | h <;> simp [gram, sub, h]
      · have hne : sub V3 S a ≠ sub V3 S b := fun h => hab (hli.injective h)
        rcases hval (S.orderEmbOfFin rfl a) with h1 | h1 <;>
          rcases hval (S.orderEmbOfFin rfl b) with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · simp [gram, sub, h1, h2, hab, EuclideanSpace.inner_single_left]
        · simp [gram, sub, h1, h2, hab, EuclideanSpace.inner_single_left]
        · exact absurd (h1.trans h2.symm) hne
    rw [hG, inv_one, trace_one, Fintype.card_fin, hcard]
    norm_num
  · -- `tr K = (3 - 2 + 1) tr F⁻¹ = 2 · 3/2`
    rw [trace_kernelK V3 hunit, hFinv, trace_fin_two_of]
    norm_num

theorem omission_probability_proved {m : ℕ} (V : Fin m → Vec D)
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) (i : Fin m) :
    (∑ S ∈ (Finset.powersetCard D (Finset.univ : Finset (Fin m))).filter (i ∉ ·), volProb V S) =
        (frameMatrix V - Matrix.of fun k l => V i k * V i l).det / (frameMatrix V).det ∧
      (frameMatrix V - Matrix.of fun k l => V i k * V i l).det / (frameMatrix V).det =
        1 - (fun k => V i k) ⬝ᵥ (frameMatrix V)⁻¹.mulVec (fun k => V i k) := by
  have hdet := frame_det_ne_zero hspan
  have hunit : IsUnit (frameMatrix V).det := isUnit_iff_ne_zero.2 hdet
  -- `F - u_i u_iᵀ = U' U'ᵀ` for `U'` the pole matrix with column `i` set to zero
  have hU' : (poleMatrix V).updateCol i 0 * ((poleMatrix V).updateCol i 0)ᵀ =
      frameMatrix V - Matrix.of fun k l => V i k * V i l := by
    ext k l
    have hterm : ∀ j, (poleMatrix V).updateCol i 0 k j * (poleMatrix V).updateCol i 0 l j =
        poleMatrix V k j * poleMatrix V l j -
          if j = i then poleMatrix V k j * poleMatrix V l j else 0 := by
      intro j
      by_cases hj : j = i <;> simp [hj]
    simp only [mul_apply, transpose_apply, hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, Matrix.sub_apply, of_apply, frameMatrix]
    simp [poleMatrix]
  -- the minors of `U'` are those of `U` for subsets omitting `i`, and zero otherwise
  have hminor : ∀ S ∈ Finset.powersetCard D (Finset.univ : Finset (Fin m)),
      minorDet ((poleMatrix V).updateCol i 0) S * minorDet ((poleMatrix V).updateCol i 0) S =
        if i ∉ S then (gram (sub V S)).det else 0 := by
    intro S hS
    have h := (Finset.mem_powersetCard.1 hS).2
    rw [det_gram_sub V h, minorDet_of_card _ h, sq, minorDet_of_card _ h]
    by_cases hi : i ∈ S
    · obtain ⟨a, ha⟩ : i ∈ Set.range (S.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]
        exact hi
      have hz : (((poleMatrix V).updateCol i 0).submatrix id (S.orderEmbOfFin h)).det = 0 :=
        det_eq_zero_of_column_eq_zero a fun k => by simp [ha]
      simp [hi, hz]
    · have hsub : ((poleMatrix V).updateCol i 0).submatrix id (S.orderEmbOfFin h) =
          (poleMatrix V).submatrix id (S.orderEmbOfFin h) := by
        ext k a
        have hne : S.orderEmbOfFin h a ≠ i := fun he =>
          hi (he ▸ Finset.orderEmbOfFin_mem S h a)
        simp [hne]
      simp [hi, hsub]
  refine ⟨?_, ?_⟩
  · simp only [volProb]
    rw [← Finset.sum_div, Finset.sum_filter, ← hU', cauchy_binet]
    exact congrArg (· / (frameMatrix V).det) (Finset.sum_congr rfl hminor).symm
  · -- the matrix determinant lemma
    have hrank : frameMatrix V - Matrix.of (fun k l => V i k * V i l) =
        frameMatrix V +
          replicateCol Unit (-fun k => V i k) * replicateRow Unit (fun k => V i k) := by
      ext k l
      simp [mul_apply, sub_eq_add_neg]
    rw [hrank, det_add_replicateCol_mul_replicateRow hunit,
      det_unique (1 + replicateRow Unit (fun k => V i k) * (frameMatrix V)⁻¹ *
        replicateCol Unit (-fun k => V i k)),
      ← replicateRow_vecMul, Matrix.add_apply, one_apply_eq, replicateRow_mul_replicateCol_apply,
      dotProduct_neg, ← dotProduct_mulVec, mul_div_cancel_left₀ _ hdet]
    ring

/-! ## Public forms of the adjugate identity (21), used by `Proofs/Minor.lean` -/

namespace VolumeSampling

/-- `F = U Uᵀ` is invertible when the poles span. -/
theorem frame_det_ne_zero_of_span {m : ℕ} {V : Fin m → Vec D}
    (hspan : Submodule.span ℝ (Set.range V) = ⊤) : (frameMatrix V).det ≠ 0 :=
  frame_det_ne_zero hspan

/-- Equation (21): `∑_{|S| = D} x_Sᵀ adj(G_S) x_S = det F · xᵀ K_R x`. -/
theorem adjugate_form_sum {m : ℕ} (V : Fin m → Vec D) (hF : IsUnit (frameMatrix V).det)
    (x : Fin m → ℝ) :
    ∑ S ∈ Finset.powersetCard D Finset.univ,
        sub x S ⬝ᵥ (Matrix.adjugate (gram (sub V S))).mulVec (sub x S) =
      (frameMatrix V).det * (x ⬝ᵥ (kernelK V).mulVec x) :=
  sum_quad_eq V hF x

/-- Each term of (21) is a sum of squared minors (Cramer's rule), hence nonnegative. -/
theorem adjugate_form_nonneg {m : ℕ} (V : Fin m → Vec D) (x : Fin m → ℝ) {S : Finset (Fin m)}
    (h : S.card = D) : 0 ≤ sub x S ⬝ᵥ (Matrix.adjugate (gram (sub V S))).mulVec (sub x S) := by
  rw [quad_sub V x h]
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

end VolumeSampling

end TightFrameZones
